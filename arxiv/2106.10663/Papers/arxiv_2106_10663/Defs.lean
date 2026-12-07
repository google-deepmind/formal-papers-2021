module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.Convex.Conjugate

/-!
# Core Definitions for Geodesic Centroidal Tessellations and Hamilton–Jacobi Systems

Foundational definitions for the geodesic control metric $d_C$, its support Hamiltonian
$H(x, p) = \sup_{q \in C(x)} \langle p, q \rangle$, Crandall–Lions viscosity sub- and
supersolutions of the eikonal equation $H(x, Du) = 1$, geodesic Voronoi tessellations, geodesic
centroidal Voronoi tessellations (GCVTs), geodesic power diagrams, and the coupled Hamilton–Jacobi
systems characterizing GCVTs and capacity-constrained geodesic centroidal power diagrams.

## Main declarations

* `IsAdmissibleControlField`, `IsCentrallySymmetricControl`: standing regularity hypotheses on
  the control-set field $x \mapsto C(x) \subset \mathbb{R}^d$ (`ConvexBody`).
* `IsControlTraj`, `geodesicDist`: differential-inclusion trajectories $\dot{X}(t) \in C(X(t))$
  and minimum-time geodesic distance $d_C(x, y)$.
* `supportHamiltonian`: support Hamiltonian $H(x, p) = \sup_{q \in C(x)} \langle p, q \rangle$.
* `IsHJViscositySubsolOn`, `IsHJViscositySupersolOn`, `IsHJViscositySolOn`,
  `IsEikonalValueSol`: Crandall–Lions viscosity predicates for $H(x, Du) = 1$.
* `geodesicVoronoiCell`, `geodesicVoronoiCellTarget`, `kMeansGeodesicEnergy`, `IsGCVT`,
  `IsGCVTHJSolution`: geodesic Voronoi diagrams, $K$-means functional $\mathcal{I}_C$, GCVTs,
  and the coupled HJ system for GCVTs.
* `geodesicPowerCell`, `capacityConstrainedCost`, `powerDualFunctional`, `IsGCVTPowerDiagram`,
  `powerSaddleLagrangian`, `IsGCPDHJSolution`: geodesic power diagrams, capacity-constrained
  dual and saddle functionals, geodesic centroidal power diagrams, and the $2K$-parameter HJ
  system.

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`):

* Section 2: `IsAdmissibleControlField`, `IsControlTraj`,
  `geodesicDist` (`\eqref{eq:gendist_dist}`), `kMeansGeodesicEnergy`
  (`\eqref{eq:gendist_functional}`), `geodesicVoronoiCell` (`\eqref{eq:gendist_GVD}`),
  `IsGCVT` (Definition 2.1, `\eqref{eq:gcvt_def}`), `supportHamiltonian`,
  `IsHJViscositySubsolOn`, `IsHJViscositySupersolOn`, `IsEikonalValueSol`
  (`\eqref{eq:gendist_HJ}`), `IsGCVTHJSolution` (`\eqref{eq:gendist_MFG}`).
* Section 3: `geodesicPowerCell` (`\eqref{eq:pw_def}`),
  `capacityConstrainedCost`, `powerDualFunctional` (`\eqref{eq:pw_reg_func}`),
  `IsGCVTPowerDiagram` (Definition 3.1), `powerSaddleLagrangian`, `IsGCPDHJSolution`
  (`\eqref{eq:pw_MFG_CPD}`).

## Formalization notes

None in the definitions collected here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section ControlAndMetric

/-- Admissibility conditions on a set-valued control field
`C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))`:
compactness, convexity, and nonemptiness are encoded in `ConvexBody`, while `(L, δ)`-admissibility
asserts `0 < L`, `0 < δ`, `0 ∈ C x` for all `x`, Hausdorff Lipschitz continuity
`dist (C x) (C y) ≤ L * dist x y`, and uniform ball inclusion `Metric.closedBall 0 δ ⊆ C x`. -/
def IsAdmissibleControlField {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (L δ : ℝ) : Prop :=
  0 < L ∧ 0 < δ ∧
    (∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ C x) ∧
    (∀ x y, dist (C x) (C y) ≤ L * dist x y) ∧
    (∀ x, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
      (C x : Set (EuclideanSpace ℝ (Fin d))))

/-- Unfolding lemma for `IsAdmissibleControlField`. -/
lemma isAdmissibleControlField_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (L δ : ℝ) :
    IsAdmissibleControlField C L δ =
      (0 < L ∧ 0 < δ ∧
        (∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ C x) ∧
        (∀ x y, dist (C x) (C y) ≤ L * dist x y) ∧
        (∀ x, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
          (C x : Set (EuclideanSpace ℝ (Fin d))))) := rfl

/-- Characterization lemma for `IsAdmissibleControlField`. -/
@[simp, grind =]
lemma isAdmissibleControlField_iff {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (L δ : ℝ) :
    IsAdmissibleControlField C L δ ↔
      0 < L ∧ 0 < δ ∧
        (∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ C x) ∧
        (∀ x y, dist (C x) (C y) ≤ L * dist x y) ∧
        (∀ x, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
          (C x : Set (EuclideanSpace ℝ (Fin d)))) := Iff.rfl

/-- Central symmetry of a control-set field: `-q ∈ C x` whenever `q ∈ C x`. -/
def IsCentrallySymmetricControl {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x q, q ∈ C x → -q ∈ C x

/-- Unfolding lemma for `IsCentrallySymmetricControl`. -/
lemma isCentrallySymmetricControl_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))) :
    IsCentrallySymmetricControl C = (∀ x q, q ∈ C x → -q ∈ C x) := rfl

/-- Characterization lemma for `IsCentrallySymmetricControl`. -/
@[simp, grind =]
lemma isCentrallySymmetricControl_iff {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))) :
    IsCentrallySymmetricControl C ↔ ∀ x q, q ∈ C x → -q ∈ C x := Iff.rfl

/-- Admissible piecewise-differentiable Lipschitz trajectory `X : ℝ → EuclideanSpace ℝ (Fin d)`
joining `x` to `y` on `[0, T]` (`0 ≤ T`) with velocity `v t ∈ C (X t)` outside a finite set of
corner times `S : Finset ℝ`. -/
def IsControlTraj {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ T ∧ X 0 = x ∧ X T = y ∧ ContinuousOn X (Set.Icc 0 T) ∧
    ∃ (S : Finset ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ t ∈ Set.Icc 0 T \ (S : Set ℝ), HasDerivAt X (v t) t ∧ v t ∈ C (X t)) ∧
      ∃ M : NNReal, LipschitzOnWith M X (Set.Icc 0 T)

/-- Unfolding lemma for `IsControlTraj`. -/
lemma isControlTraj_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsControlTraj C x y T X =
      (0 ≤ T ∧ X 0 = x ∧ X T = y ∧ ContinuousOn X (Set.Icc 0 T) ∧
        ∃ (S : Finset ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d)),
          (∀ t ∈ Set.Icc 0 T \ (S : Set ℝ), HasDerivAt X (v t) t ∧ v t ∈ C (X t)) ∧
          ∃ M : NNReal, LipschitzOnWith M X (Set.Icc 0 T)) := rfl

/-- Characterization lemma for `IsControlTraj`. -/
@[simp, grind =]
lemma isControlTraj_iff {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsControlTraj C x y T X ↔
      0 ≤ T ∧ X 0 = x ∧ X T = y ∧ ContinuousOn X (Set.Icc 0 T) ∧
        ∃ (S : Finset ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d)),
          (∀ t ∈ Set.Icc 0 T \ (S : Set ℝ), HasDerivAt X (v t) t ∧ v t ∈ C (X t)) ∧
          ∃ M : NNReal, LipschitzOnWith M X (Set.Icc 0 T) := Iff.rfl

/-- Minimum-time geodesic distance `d_C(x, y)` induced by the differential inclusion
`X'(t) ∈ C(X(t))`. -/
def geodesicDist {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {T : ℝ | ∃ X, IsControlTraj C x y T X}

/-- Defining formula for `geodesicDist`. -/
lemma geodesicDist_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    geodesicDist C x y = sInf {T : ℝ | ∃ X, IsControlTraj C x y T X} := rfl

/-- Support Hamiltonian `H(x, p) = sup_{q ∈ C(x)} ⟪p, q⟫` associated to the control field `C`. -/
def supportHamiltonian {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun q ↦ ⟪p, q⟫) '' (C x : Set (EuclideanSpace ℝ (Fin d))))

/-- Defining formula for `supportHamiltonian`. -/
lemma supportHamiltonian_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x p : EuclideanSpace ℝ (Fin d)) :
    supportHamiltonian C x p =
      sSup ((fun q ↦ ⟪p, q⟫) '' (C x : Set (EuclideanSpace ℝ (Fin d)))) := rfl

end ControlAndMetric

section ViscosityHJ

/-- Crandall–Lions viscosity subsolution of `H(x, Du) = 1` on `U`: `u` is continuous on `U` and
whenever `u - φ` has a local maximum at `x₀ ∈ U` with `φ` differentiable at `x₀`,
`H x₀ (gradient φ x₀) ≤ 1`. -/
def IsHJViscositySubsolOn {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u U ∧
    ∀ x₀ ∈ U, ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      DifferentiableAt ℝ φ x₀ →
      IsLocalMax (fun x ↦ u x - φ x) x₀ →
      H x₀ (gradient φ x₀) ≤ 1

/-- Unfolding lemma for `IsHJViscositySubsolOn`. -/
lemma isHJViscositySubsolOn_def {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHJViscositySubsolOn H U u =
      (ContinuousOn u U ∧
        ∀ x₀ ∈ U, ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
          DifferentiableAt ℝ φ x₀ →
          IsLocalMax (fun x ↦ u x - φ x) x₀ →
          H x₀ (gradient φ x₀) ≤ 1) := rfl

/-- Characterization lemma for `IsHJViscositySubsolOn`. -/
@[simp, grind =]
lemma isHJViscositySubsolOn_iff {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHJViscositySubsolOn H U u ↔
      ContinuousOn u U ∧
        ∀ x₀ ∈ U, ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
          DifferentiableAt ℝ φ x₀ →
          IsLocalMax (fun x ↦ u x - φ x) x₀ →
          H x₀ (gradient φ x₀) ≤ 1 := Iff.rfl

/-- Crandall–Lions viscosity supersolution of `H(x, Du) = 1` on `U`: `u` is continuous on `U` and
whenever `u - φ` has a local minimum at `x₀ ∈ U` with `φ` differentiable at `x₀`,
`1 ≤ H x₀ (gradient φ x₀)`. -/
def IsHJViscositySupersolOn {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u U ∧
    ∀ x₀ ∈ U, ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      DifferentiableAt ℝ φ x₀ →
      IsLocalMin (fun x ↦ u x - φ x) x₀ →
      1 ≤ H x₀ (gradient φ x₀)

/-- Unfolding lemma for `IsHJViscositySupersolOn`. -/
lemma isHJViscositySupersolOn_def {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHJViscositySupersolOn H U u =
      (ContinuousOn u U ∧
        ∀ x₀ ∈ U, ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
          DifferentiableAt ℝ φ x₀ →
          IsLocalMin (fun x ↦ u x - φ x) x₀ →
          1 ≤ H x₀ (gradient φ x₀)) := rfl

/-- Characterization lemma for `IsHJViscositySupersolOn`. -/
@[simp, grind =]
lemma isHJViscositySupersolOn_iff {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHJViscositySupersolOn H U u ↔
      ContinuousOn u U ∧
        ∀ x₀ ∈ U, ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
          DifferentiableAt ℝ φ x₀ →
          IsLocalMin (fun x ↦ u x - φ x) x₀ →
          1 ≤ H x₀ (gradient φ x₀) := Iff.rfl

/-- Crandall–Lions viscosity solution of `H(x, Du) = 1` on `U`. -/
def IsHJViscositySolOn {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsHJViscositySubsolOn H U u ∧ IsHJViscositySupersolOn H U u

/-- Unfolding lemma for `IsHJViscositySolOn`. -/
lemma isHJViscositySolOn_def {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHJViscositySolOn H U u =
      (IsHJViscositySubsolOn H U u ∧ IsHJViscositySupersolOn H U u) := rfl

/-- Characterization lemma for `IsHJViscositySolOn`. -/
@[simp, grind =]
lemma isHJViscositySolOn_iff {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHJViscositySolOn H U u ↔
      IsHJViscositySubsolOn H U u ∧ IsHJViscositySupersolOn H U u := Iff.rfl

/-- Viscosity solution `u` of the Dirichlet eikonal problem `H(x, Du) = 1`, `u(y) = -ω` on `ℝ^d`:
`u` is continuous on `ℝ^d`, satisfies `u(y) = -ω`, is a viscosity subsolution on `ℝ^d` and a
viscosity supersolution on `ℝ^d \ {y}`, and is coercive (`u(x) → +∞` as `‖x‖ → ∞`). -/
def IsEikonalValueSol {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous u ∧
    u y = -ω ∧
    IsHJViscositySubsolOn (supportHamiltonian C) Set.univ u ∧
    IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y} u ∧
    Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin d))) Filter.atTop

/-- Unfolding lemma for `IsEikonalValueSol`. -/
lemma isEikonalValueSol_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEikonalValueSol C y ω u =
      (Continuous u ∧
        u y = -ω ∧
        IsHJViscositySubsolOn (supportHamiltonian C) Set.univ u ∧
        IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y} u ∧
        Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin d))) Filter.atTop) := rfl

/-- Characterization lemma for `IsEikonalValueSol`. -/
@[simp, grind =]
lemma isEikonalValueSol_iff {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEikonalValueSol C y ω u ↔
      Continuous u ∧
        u y = -ω ∧
        IsHJViscositySubsolOn (supportHamiltonian C) Set.univ u ∧
        IsHJViscositySupersolOn (supportHamiltonian C) {x | x ≠ y} u ∧
        Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin d))) Filter.atTop := Iff.rfl

end ViscosityHJ

section GCVTAndPower

/-- Geodesic Voronoi cell `V(y_k) = {x ∈ Ω : d_C(y_k, x) = min_j d_C(y_j, x)}` restricted to
`Ω`, defined via `ProbabilityTheory.genVoronoiCellSet`. -/
def geodesicVoronoiCell {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x g ↦ geodesicDist C g x) y k

/-- Defining formula for `geodesicVoronoiCell`. -/
lemma geodesicVoronoiCell_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    geodesicVoronoiCell C Ω y k =
      Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x g ↦ geodesicDist C g x) y k := rfl

/-- Membership characterization for `geodesicVoronoiCell`. -/
@[simp, grind =]
lemma mem_geodesicVoronoiCell_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geodesicVoronoiCell C Ω y k ↔
      x ∈ Ω ∧ ∀ j : Fin K, geodesicDist C (y k) x ≤ geodesicDist C (y j) x := Iff.rfl

/-- Geodesic Voronoi cell `{x ∈ Ω : d_C(x, y_k) = min_j d_C(x, y_j)}` using distance-to-generator
`d_C(x, y_k)`. -/
def geodesicVoronoiCellTarget {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x g ↦ geodesicDist C x g) y k

/-- Defining formula for `geodesicVoronoiCellTarget`. -/
lemma geodesicVoronoiCellTarget_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    geodesicVoronoiCellTarget C Ω y k =
      Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x g ↦ geodesicDist C x g) y k := rfl

/-- Membership characterization for `geodesicVoronoiCellTarget`. -/
@[simp, grind =]
lemma mem_geodesicVoronoiCellTarget_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geodesicVoronoiCellTarget C Ω y k ↔
      x ∈ Ω ∧ ∀ j : Fin K, geodesicDist C x (y k) ≤ geodesicDist C x (y j) := Iff.rfl

/-- Weighted measure `π(dx) = ρ(x) dx` on `Ω` with density `ρ : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def densityMeasure {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Defining formula for `densityMeasure`. -/
lemma densityMeasure_def {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure Ω ρ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl

/-- Geodesic $K$-means energy functional
`ℐ_C(y_1, ..., y_K) = ∑_k ∫_{V(y_k)} d_C(x, y_k)^2 ρ(x) dx`, expressed via
`ProbabilityTheory.continuousGenCVTEnergy`. -/
def kMeansGeodesicEnergy {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.continuousGenCVTEnergy
    (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C x g ^ 2)
    (geodesicVoronoiCell C Ω y) y

/-- Defining formula for `kMeansGeodesicEnergy`. -/
lemma kMeansGeodesicEnergy_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansGeodesicEnergy C Ω ρ y =
      ∑ k : Fin K, ∫ x in geodesicVoronoiCell C Ω y k,
        geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ) := rfl

/-- $L^1$ geodesic Voronoi energy functional
`ℐ_{C,1}(y_1, ..., y_K) = ∑_k ∫_{V(y_k)} d_C(y_k, x) ρ(x) dx` associated with Definition 2.1
(`\eqref{eq:gcvt_def}`) and the coupled Hamilton–Jacobi system `\eqref{eq:gendist_MFG}`. -/
def l1GeodesicVoronoiEnergy {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.continuousGenCVTEnergy
    (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x)
    (geodesicVoronoiCell C Ω y) y

/-- Defining formula for `l1GeodesicVoronoiEnergy`. -/
lemma l1GeodesicVoronoiEnergy_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    l1GeodesicVoronoiEnergy C Ω ρ y =
      ∑ k : Fin K, ∫ x in geodesicVoronoiCell C Ω y k,
        geodesicDist C (y k) x ∂(densityMeasure Ω ρ) := rfl

/-- Geodesic centroidal Voronoi tessellation (GCVT) predicate: each generator `y k` lies in
`V(y_k)` and minimizes `z ↦ ∫_{V(y_k)} d_C(z, x) ρ(x) dx` over `z ∈ V(y_k)`
(`ProbabilityTheory.IsExpectedGenCentroid`). -/
def IsGCVT {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : Fin K,
    ProbabilityTheory.IsExpectedGenCentroid
      (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x)
      (geodesicVoronoiCell C Ω y k) (geodesicVoronoiCell C Ω y k) (y k)

/-- Unfolding lemma for `IsGCVT`. -/
lemma isGCVT_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsGCVT C Ω ρ y =
      (∀ k : Fin K,
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x)
          (geodesicVoronoiCell C Ω y k) (geodesicVoronoiCell C Ω y k) (y k)) := rfl

/-- Characterization lemma for `IsGCVT`. -/
@[simp, grind =]
lemma isGCVT_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsGCVT C Ω ρ y ↔
      ∀ k : Fin K,
        y k ∈ geodesicVoronoiCell C Ω y k ∧
        ∀ z ∈ geodesicVoronoiCell C Ω y k,
          ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ) ≤
            ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C z x ∂(densityMeasure Ω ρ) :=
  Iff.rfl

/-- Coupled Hamilton–Jacobi system characterizing GCVTs: for each `k`, `u k` solves the eikonal
problem `H(x, Du_k) = 1`, `u_k(μ_k) = 0`, `S k = {x ∈ Ω : u_k(x) = min_j u_j(x)}`, and `μ_k ∈ S k`
minimizes `y ↦ ∫_{S k} u_y(x) ρ(x) dx` over `y ∈ S k`. -/
def IsGCVTHJSolution {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k : Fin K,
    IsEikonalValueSol C (μ k) 0 (u k) ∧
    S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
    ProbabilityTheory.IsExpectedGenCentroid
      (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x) (S k) (S k) (μ k)

/-- Unfolding lemma for `IsGCVTHJSolution`. -/
lemma isGCVTHJSolution_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsGCVTHJSolution C Ω ρ u μ S =
      (∀ k : Fin K,
        IsEikonalValueSol C (μ k) 0 (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x) (S k) (S k) (μ k)) := rfl

/-- Characterization lemma for `IsGCVTHJSolution`. -/
@[simp, grind =]
lemma isGCVTHJSolution_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsGCVTHJSolution C Ω ρ u μ S ↔
      ∀ k : Fin K,
        IsEikonalValueSol C (μ k) 0 (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x) (S k) (S k) (μ k) := Iff.rfl

/-- Squared-distance ($L^2$) geodesic centroidal Voronoi tessellation predicate corresponding to
the geodesic $K$-means energy `\eqref{eq:gendist_functional}` and Remark 2.2
(`\eqref{centroids}`): each generator `y k` lies in `V(y_k)` and minimizes
`z ↦ ∫_{V(y_k)} d_C(x, z)^2 ρ(x) dx` over `z ∈ V(y_k)`. -/
def IsL2GCVT {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : Fin K,
    ProbabilityTheory.IsExpectedGenCentroid
      (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C x g ^ 2)
      (geodesicVoronoiCell C Ω y k) (geodesicVoronoiCell C Ω y k) (y k)

/-- Unfolding lemma for `IsL2GCVT`. -/
lemma isL2GCVT_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsL2GCVT C Ω ρ y =
      (∀ k : Fin K,
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C x g ^ 2)
          (geodesicVoronoiCell C Ω y k) (geodesicVoronoiCell C Ω y k) (y k)) := rfl

/-- Characterization lemma for `IsL2GCVT`. -/
@[simp, grind =]
lemma isL2GCVT_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsL2GCVT C Ω ρ y ↔
      ∀ k : Fin K,
        y k ∈ geodesicVoronoiCell C Ω y k ∧
        ∀ z ∈ geodesicVoronoiCell C Ω y k,
          ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x (y k) ^ 2 ∂(densityMeasure Ω ρ) ≤
            ∫ x in geodesicVoronoiCell C Ω y k, geodesicDist C x z ^ 2 ∂(densityMeasure Ω ρ) :=
  Iff.rfl

/-- Squared-distance ($L^2$) coupled Hamilton–Jacobi system corresponding to
`kMeansGeodesicEnergy` (`\eqref{eq:gendist_functional}`): `u k` solves `H(x, Du_k) = 1`,
`u_k(μ_k) = 0`, `S k = {x ∈ Ω : u_k(x) = min_j u_j(x)}`, and `μ_k ∈ S k` minimizes
`y ↦ ∫_{S k} u_y(x)^2 ρ(x) dx` over `y ∈ S k` under central symmetry. -/
def IsL2GCVTHJSolution {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k : Fin K,
    IsEikonalValueSol C (μ k) 0 (u k) ∧
    S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
    ProbabilityTheory.IsExpectedGenCentroid
      (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C x g ^ 2) (S k) (S k) (μ k)

/-- Unfolding lemma for `IsL2GCVTHJSolution`. -/
lemma isL2GCVTHJSolution_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsL2GCVTHJSolution C Ω ρ u μ S =
      (∀ k : Fin K,
        IsEikonalValueSol C (μ k) 0 (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C x g ^ 2) (S k) (S k) (μ k)) := rfl

/-- Characterization lemma for `IsL2GCVTHJSolution`. -/
@[simp, grind =]
lemma isL2GCVTHJSolution_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsL2GCVTHJSolution C Ω ρ u μ S ↔
      ∀ k : Fin K,
        IsEikonalValueSol C (μ k) 0 (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C x g ^ 2) (S k) (S k) (μ k) := Iff.rfl

/-- Geodesic power diagram cell
`V(y_k, w_k) = {x ∈ Ω : d_C(y_k, x) - w_k = min_j (d_C(y_j, x) - w_j)}`. -/
def geodesicPowerCell {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω ∩ ProbabilityTheory.genVoronoiCellSet
    (fun x (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 x - p.2)
    (fun j ↦ (y j, w j)) k

/-- Defining formula for `geodesicPowerCell`. -/
lemma geodesicPowerCell_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) (k : Fin K) :
    geodesicPowerCell C Ω y w k =
      Ω ∩ ProbabilityTheory.genVoronoiCellSet
        (fun x (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 x - p.2)
        (fun j ↦ (y j, w j)) k := rfl

/-- Membership characterization for `geodesicPowerCell`. -/
@[simp, grind =]
lemma mem_geodesicPowerCell_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geodesicPowerCell C Ω y w k ↔
      x ∈ Ω ∧ ∀ j : Fin K, geodesicDist C (y k) x - w k ≤ geodesicDist C (y j) x - w j :=
  Iff.rfl

/-- Canonical tie-breaking geodesic Voronoi partition of `Ω` (`[NeZero K]`): assigns each
`x ∈ Ω` to the smallest index `k` minimizing `d_C(y_k, x)`. -/
def geodesicVoronoiPartition {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω ∩ (ProbabilityTheory.genVoronoiAssign (fun x g ↦ geodesicDist C g x) y ⁻¹' {k})

/-- Defining formula for `geodesicVoronoiPartition`. -/
lemma geodesicVoronoiPartition_def {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    geodesicVoronoiPartition C Ω y k =
      Ω ∩ (ProbabilityTheory.genVoronoiAssign (fun x g ↦ geodesicDist C g x) y ⁻¹' {k}) := rfl

/-- Membership characterization for `geodesicVoronoiPartition`. -/
@[simp, grind =]
lemma mem_geodesicVoronoiPartition_iff {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geodesicVoronoiPartition C Ω y k ↔
      x ∈ Ω ∧ ProbabilityTheory.genVoronoiAssign (fun u g ↦ geodesicDist C g u) y x = k :=
  Iff.rfl

/-- Canonical tie-breaking geodesic power diagram partition of `Ω` (`[NeZero K]`): assigns each
`x ∈ Ω` to the smallest index `k` minimizing `d_C(y_k, x) - w_k`. -/
def geodesicPowerPartition {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω ∩
    (ProbabilityTheory.genVoronoiAssign
      (fun x (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 x - p.2)
      (fun j ↦ (y j, w j)) ⁻¹' {k})

/-- Defining formula for `geodesicPowerPartition`. -/
lemma geodesicPowerPartition_def {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) (k : Fin K) :
    geodesicPowerPartition C Ω y w k =
      Ω ∩
        (ProbabilityTheory.genVoronoiAssign
          (fun x (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 x - p.2)
          (fun j ↦ (y j, w j)) ⁻¹' {k}) := rfl

/-- Membership characterization for `geodesicPowerPartition`. -/
@[simp, grind =]
lemma mem_geodesicPowerPartition_iff {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ geodesicPowerPartition C Ω y w k ↔
      x ∈ Ω ∧
        ProbabilityTheory.genVoronoiAssign
          (fun u (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 u - p.2)
          (fun j ↦ (y j, w j)) x = k := Iff.rfl

/-- Total transport cost `Q(R_1, ..., R_K) = ∑_i ∫_{R_i} d_C(y_i, x) dπ(x)` for a family of
regions `R : Fin K → Set (EuclideanSpace ℝ (Fin d))`. -/
def capacityConstrainedCost {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i : Fin K, ∫ x in R i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ)

/-- Defining formula for `capacityConstrainedCost`. -/
lemma capacityConstrainedCost_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    capacityConstrainedCost C Ω ρ y R =
      ∑ i : Fin K, ∫ x in R i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ) := rfl

/-- Dual concave functional
`ℱ(w) = ∑_i ∫_{R_i(y, w)} d_C(y_i, x) dπ(x) - ∑_i w_i (π.real (R_i(y, w)) - c_i)` defined on
the disjoint tie-broken geodesic power partition `R_i(y, w) = geodesicPowerPartition C Ω y w i`. -/
def powerDualFunctional {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (c w : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K,
    ∫ x in geodesicPowerPartition C Ω y w i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ) -
    ∑ i : Fin K, w i * ((densityMeasure Ω ρ).real (geodesicPowerPartition C Ω y w i) - c i)

/-- Defining formula for `powerDualFunctional`. -/
lemma powerDualFunctional_def {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (c w : Fin K → ℝ) :
    powerDualFunctional C Ω ρ y c w =
      ∑ i : Fin K,
        ∫ x in geodesicPowerPartition C Ω y w i, geodesicDist C (y i) x ∂(densityMeasure Ω ρ) -
      ∑ i : Fin K, w i * ((densityMeasure Ω ρ).real (geodesicPowerPartition C Ω y w i) - c i) := rfl

/-- Geodesic centroidal power diagram predicate (Definition 3.1): each generator `y k` is a
geodesic centroid of its power cell `V(y_k, w_k)`. -/
def IsGCVTPowerDiagram {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) : Prop :=
  ∀ k : Fin K,
    ProbabilityTheory.IsExpectedGenCentroid
      (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x)
      (geodesicPowerCell C Ω y w k) (geodesicPowerCell C Ω y w k) (y k)

/-- Unfolding lemma for `IsGCVTPowerDiagram`. -/
lemma isGCVTPowerDiagram_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) :
    IsGCVTPowerDiagram C Ω ρ y w =
      (∀ k : Fin K,
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x)
          (geodesicPowerCell C Ω y w k) (geodesicPowerCell C Ω y w k) (y k)) := rfl

/-- Characterization lemma for `IsGCVTPowerDiagram`. -/
@[simp, grind =]
lemma isGCVTPowerDiagram_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d))
    (w : Fin K → ℝ) :
    IsGCVTPowerDiagram C Ω ρ y w ↔
      ∀ k : Fin K,
        y k ∈ geodesicPowerCell C Ω y w k ∧
        ∀ z ∈ geodesicPowerCell C Ω y w k,
          ∫ x in geodesicPowerCell C Ω y w k, geodesicDist C (y k) x ∂(densityMeasure Ω ρ) ≤
            ∫ x in geodesicPowerCell C Ω y w k, geodesicDist C z x ∂(densityMeasure Ω ρ) :=
  Iff.rfl

/-- Lagrangian saddle functional `𝒢(y, w)` characterizing capacity-constrained geodesic
centroidal power diagrams. -/
def powerSaddleLagrangian {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c y : Fin K → ℝ) (yPts : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  powerDualFunctional C Ω ρ yPts c y

/-- Defining formula for `powerSaddleLagrangian`. -/
lemma powerSaddleLagrangian_def {d K : ℕ} [NeZero K]
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c w : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin d)) :
    powerSaddleLagrangian C Ω ρ c w y = powerDualFunctional C Ω ρ y c w := rfl

/-- Coupled Hamilton–Jacobi system characterizing capacity-constrained geodesic centroidal
power diagrams: `H(x, Du_k) = 1`, `u_k(μ_k) = -ω_k`, `S k = {x ∈ Ω : u_k(x) = min_j u_j(x)}`,
centroid optimality of `μ_k` on `S k`, and capacity realization `π.real (S k) = c k`. -/
def IsGCPDHJSolution {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin K → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (ω : Fin K → ℝ)
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k : Fin K,
    IsEikonalValueSol C (μ k) (ω k) (u k) ∧
    S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
    ProbabilityTheory.IsExpectedGenCentroid
      (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x) (S k) (S k) (μ k) ∧
    (densityMeasure Ω ρ).real (S k) = c k

/-- Unfolding lemma for `IsGCPDHJSolution`. -/
lemma isGCPDHJSolution_def {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin K → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (ω : Fin K → ℝ)
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsGCPDHJSolution C Ω ρ c u μ ω S =
      (∀ k : Fin K,
        IsEikonalValueSol C (μ k) (ω k) (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x) (S k) (S k) (μ k) ∧
        (densityMeasure Ω ρ).real (S k) = c k) := rfl

/-- Characterization lemma for `IsGCPDHJSolution`. -/
@[simp, grind =]
lemma isGCPDHJSolution_iff {d K : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin K → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (ω : Fin K → ℝ)
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsGCPDHJSolution C Ω ρ c u μ ω S ↔
      ∀ k : Fin K,
        IsEikonalValueSol C (μ k) (ω k) (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        ProbabilityTheory.IsExpectedGenCentroid
          (densityMeasure Ω ρ) (fun x g ↦ geodesicDist C g x) (S k) (S k) (μ k) ∧
        (densityMeasure Ω ρ).real (S k) = c k := Iff.rfl

/-- Section 5 (`\eqref{semi_lag_scheme}`) semi-Lagrangian Bellman operator
`T_h[U](x) = inf_{α ∈ C(x)} U(x - h • α)` (corresponding to `L(x, α) = I_{C(x)}(α)`). -/
def semiLagrangianStep {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d))))

/-- Defining formula for `semiLagrangianStep`. -/
lemma semiLagrangianStep_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    semiLagrangianStep C h U x =
      sInf ((fun α ↦ U (x - h • α)) '' (C x : Set (EuclideanSpace ℝ (Fin d)))) := rfl

end GCVTAndPower

end Papers.arxiv_2106_10663
