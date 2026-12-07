module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions for Mixed Nonlinear Boundary Elliptic Problems in the Half-Space

Formalizes the geometric domains, mixed Neumann and Dirichlet–Neumann nonlinear boundary value
problems in $\mathbb{R}^N_+$ ($N \ge 2$), the stability quadratic form $Q_u$, stability, stability
outside a compact set, Morse index, rescaled solutions $u^\tau$, and the monotonicity energy
$E(u, \tau)$ from Mtiri–Selmi–Zaidi (`arXiv:2107.04999`).

## Main declarations

* `Papers.arxiv_2107_04999.upperHalfSpace`, `Papers.arxiv_2107_04999.closedUpperHalfSpace`,
  `Papers.arxiv_2107_04999.sigmaOne`, `Papers.arxiv_2107_04999.sigmaTwo`: the upper half-space
  $\mathbb{R}^N_+ = \{x_N > 0\}$ and its boundary half-hyperplanes $\Sigma_1 = \{x_N = 0, x_1 > 0\}$
  and $\Sigma_2 = \{x_N = 0, x_1 < 0\}$.
* `Papers.arxiv_2107_04999.IsMixedNeumannSol`,
  `Papers.arxiv_2107_04999.IsMixedDirichletSol`,
  `Papers.arxiv_2107_04999.IsHalfSpaceMixedSol`: classical $C^2(\overline{\mathbb{R}^N_+})$
  solutions of the semilinear elliptic equation $-\Delta u + \lambda u = |u|^{p-1} u$ with mixed
  boundary conditions on $\Sigma_1$ and $\Sigma_2$.
* `Papers.arxiv_2107_04999.stabilityForm`, `Papers.arxiv_2107_04999.IsStableSol`,
  `Papers.arxiv_2107_04999.IsStableOutsideCompact`,
  `Papers.arxiv_2107_04999.HasMorseIndexEq`: linearized quadratic form $Q_u(\varphi)$,
  stability, stability outside a compact set, and Morse index.
* `Papers.arxiv_2107_04999.rescaledSol`, `Papers.arxiv_2107_04999.monotonicityEnergy`,
  `Papers.arxiv_2107_04999.bulkMonotonicityEnergy`: rescaled family $u^\tau$ and monotonicity
  energies $E(u, \tau)$ and $E_2(u, \tau)$.

## Source correspondence

From `main.tex`:

* Eq. (1.2) — `IsMixedNeumannSol`.
* Eq. (1.3) — `IsMixedDirichletSol`.
* Definition 1.1 — `stabilityForm`, `IsStableSol`, `IsStableOutsideCompact`,
  `HasMorseIndexEq`.
* Eqs. (1.8) and (3.4) — `rescaledSol`, `monotonicityEnergy`, `bulkMonotonicityEnergy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Papers.arxiv_2107_04999

/-! ### Coordinate Indices and Half-Space Domains -/

/-- The first coordinate index `0 : Fin N` when `2 ≤ N`. -/
@[expose] def firstIdx {N : ℕ} (hN : 2 ≤ N) : Fin N := ⟨0, by omega⟩

/-- The last coordinate index `N - 1 : Fin N` when `2 ≤ N`. -/
@[expose] def lastIdx {N : ℕ} (hN : 2 ≤ N) : Fin N := ⟨N - 1, by omega⟩

/-- The first and last coordinate indices are distinct when `2 ≤ N`. -/
lemma firstIdx_ne_lastIdx {N : ℕ} (hN : 2 ≤ N) : firstIdx hN ≠ lastIdx hN := by
  simp only [firstIdx, lastIdx, ne_eq, Fin.mk.injEq]
  omega

/-- The open upper half-space $\mathbb{R}^N_+ = \{x \in \mathbb{R}^N \mid x_N > 0\}$. -/
@[expose] def upperHalfSpace {N : ℕ} (hN : 2 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 0 < x (lastIdx hN)}

/-- The closed upper half-space
$\overline{\mathbb{R}^N_+} = \{x \in \mathbb{R}^N \mid x_N \ge 0\}$. -/
@[expose] def closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 0 ≤ x (lastIdx hN)}

/-- The boundary hyperplane $\partial \mathbb{R}^N_+ = \{x \in \mathbb{R}^N \mid x_N = 0\}$. -/
@[expose] def flatBoundary {N : ℕ} (hN : 2 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x (lastIdx hN) = 0}

/-- The nonlinear boundary half-hyperplane
$\Sigma_1 = \{x \in \mathbb{R}^N \mid x_N = 0, x_1 > 0\}$. -/
@[expose] def sigmaOne {N : ℕ} (hN : 2 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x (lastIdx hN) = 0 ∧ 0 < x (firstIdx hN)}

/-- The homogeneous boundary half-hyperplane
$\Sigma_2 = \{x \in \mathbb{R}^N \mid x_N = 0, x_1 < 0\}$. -/
@[expose] def sigmaTwo {N : ℕ} (hN : 2 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) < 0}

/-- Inward unit normal $e_N$ to $\mathbb{R}^N_+$ along $\{x_N = 0\}$. -/
@[expose] def inwardUnitNormal {N : ℕ} (hN : 2 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single (lastIdx hN) 1

/-- Outward unit normal $\nu = -e_N$ to $\mathbb{R}^N_+$ along $\{x_N = 0\}$. -/
@[expose] def outwardUnitNormal {N : ℕ} (hN : 2 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  -inwardUnitNormal hN

/-- Open half-ball $B_R^+ = B(0, R) \cap \mathbb{R}^N_+$. -/
@[expose] def halfBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 R ∩ upperHalfSpace hN

/-- Curved upper hemisphere $\partial B_R^+ = \partial B(0, R) \cap \mathbb{R}^N_+$. -/
@[expose] def halfSphere {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.sphere 0 R ∩ upperHalfSpace hN

/-- Open upper half-annulus $A_R^+ = \{x \in \mathbb{R}^N_+ \mid R < \|x\| < 2R\}$. -/
@[expose] def halfAnnulus {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ upperHalfSpace hN | R < ‖x‖ ∧ ‖x‖ < 2 * R}

/-- Flat boundary disk $\Sigma_1 \cap B_R$. -/
@[expose] def sigmaOneBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 R ∩ sigmaOne hN

/-- Flat boundary sphere $\Sigma_1 \cap \partial B_R$. -/
@[expose] def sigmaOneSphere {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.sphere 0 R ∩ sigmaOne hN

@[simp, grind =]
lemma mem_upperHalfSpace_iff {N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ upperHalfSpace hN ↔ 0 < x (lastIdx hN) := Iff.rfl

@[simp, grind =]
lemma mem_closedUpperHalfSpace_iff {N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ closedUpperHalfSpace hN ↔ 0 ≤ x (lastIdx hN) := Iff.rfl

@[simp, grind =]
lemma mem_flatBoundary_iff {N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ flatBoundary hN ↔ x (lastIdx hN) = 0 := Iff.rfl

@[simp, grind =]
lemma mem_sigmaOne_iff {N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ sigmaOne hN ↔ x (lastIdx hN) = 0 ∧ 0 < x (firstIdx hN) := Iff.rfl

@[simp, grind =]
lemma mem_sigmaTwo_iff {N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ sigmaTwo hN ↔ x (lastIdx hN) = 0 ∧ x (firstIdx hN) < 0 := Iff.rfl

lemma isOpen_upperHalfSpace {N : ℕ} (hN : 2 ≤ N) : IsOpen (upperHalfSpace hN) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hN)).continuous

lemma isClosed_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) : IsClosed (closedUpperHalfSpace hN) :=
  isClosed_le continuous_const (EuclideanSpace.proj (lastIdx hN)).continuous

lemma upperHalfSpace_subset_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) :
    upperHalfSpace hN ⊆ closedUpperHalfSpace hN :=
  fun _ hx ↦ le_of_lt ((mem_upperHalfSpace_iff hN).mp hx)

lemma sigmaOne_subset_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) :
    sigmaOne hN ⊆ closedUpperHalfSpace hN :=
  fun _ hx ↦ le_of_eq ((mem_sigmaOne_iff hN).mp hx).1.symm

lemma sigmaTwo_subset_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) :
    sigmaTwo hN ⊆ closedUpperHalfSpace hN :=
  fun _ hx ↦ le_of_eq ((mem_sigmaTwo_iff hN).mp hx).1.symm

@[simp]
lemma norm_inwardUnitNormal {N : ℕ} (hN : 2 ≤ N) : ‖inwardUnitNormal hN‖ = 1 := by
  simp [inwardUnitNormal]

@[simp]
lemma norm_outwardUnitNormal {N : ℕ} (hN : 2 ≤ N) : ‖outwardUnitNormal hN‖ = 1 := by
  simp [outwardUnitNormal]

lemma inner_inwardUnitNormal {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, inwardUnitNormal hN⟫_ℝ = x (lastIdx hN) := by
  simp [inwardUnitNormal, EuclideanSpace.inner_single_right]

lemma upperHalfSpace_eq_setOf_inner_pos {N : ℕ} (hN : 2 ≤ N) :
    upperHalfSpace hN = {x | 0 < ⟪x, inwardUnitNormal hN⟫_ℝ} := by
  ext x
  simp [inner_inwardUnitNormal]

lemma closedUpperHalfSpace_eq_setOf_inner_nonneg {N : ℕ} (hN : 2 ≤ N) :
    closedUpperHalfSpace hN = {x | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} := by
  ext x
  simp [inner_inwardUnitNormal]

lemma flatBoundary_eq_setOf_inner_zero {N : ℕ} (hN : 2 ≤ N) :
    flatBoundary hN = {x | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} := by
  ext x
  simp [inner_inwardUnitNormal]

lemma upperHalfSpace_def {N : ℕ} (hN : 2 ≤ N) :
    upperHalfSpace hN = {x | 0 < x (lastIdx hN)} := by rfl

lemma closedUpperHalfSpace_def {N : ℕ} (hN : 2 ≤ N) :
    closedUpperHalfSpace hN = {x | 0 ≤ x (lastIdx hN)} := by rfl

lemma flatBoundary_def {N : ℕ} (hN : 2 ≤ N) :
    flatBoundary hN = {x | x (lastIdx hN) = 0} := by rfl

lemma sigmaOne_def {N : ℕ} (hN : 2 ≤ N) :
    sigmaOne hN = {x | x (lastIdx hN) = 0 ∧ 0 < x (firstIdx hN)} := by rfl

lemma sigmaTwo_def {N : ℕ} (hN : 2 ≤ N) :
    sigmaTwo hN = {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) < 0} := by rfl

lemma inwardUnitNormal_def {N : ℕ} (hN : 2 ≤ N) :
    inwardUnitNormal hN = EuclideanSpace.single (lastIdx hN) 1 := by rfl

lemma outwardUnitNormal_def {N : ℕ} (hN : 2 ≤ N) :
    outwardUnitNormal hN = -inwardUnitNormal hN := by rfl

lemma halfBall_def {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    halfBall hN R = Metric.ball 0 R ∩ upperHalfSpace hN := by rfl

lemma halfSphere_def {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    halfSphere hN R = Metric.sphere 0 R ∩ upperHalfSpace hN := by rfl

lemma halfAnnulus_def {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    halfAnnulus hN R = {x ∈ upperHalfSpace hN | R < ‖x‖ ∧ ‖x‖ < 2 * R} := by rfl

lemma sigmaOneBall_def {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    sigmaOneBall hN R = Metric.ball 0 R ∩ sigmaOne hN := by rfl

lemma sigmaOneSphere_def {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    sigmaOneSphere hN R = Metric.sphere 0 R ∩ sigmaOne hN := by rfl

@[simp, grind =]
lemma mem_halfBall_iff {N : ℕ} (hN : 2 ≤ N) {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ halfBall hN R ↔ ‖x‖ < R ∧ 0 < x (lastIdx hN) := by
  simp [halfBall, dist_zero_right]

@[simp, grind =]
lemma mem_halfSphere_iff {N : ℕ} (hN : 2 ≤ N) {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ halfSphere hN R ↔ ‖x‖ = R ∧ 0 < x (lastIdx hN) := by
  simp [halfSphere]

@[simp, grind =]
lemma mem_halfAnnulus_iff {N : ℕ} (hN : 2 ≤ N) {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ halfAnnulus hN R ↔ 0 < x (lastIdx hN) ∧ R < ‖x‖ ∧ ‖x‖ < 2 * R := by
  simp [halfAnnulus]

@[simp, grind =]
lemma mem_sigmaOneBall_iff {N : ℕ} (hN : 2 ≤ N) {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ sigmaOneBall hN R ↔ ‖x‖ < R ∧ x (lastIdx hN) = 0 ∧ 0 < x (firstIdx hN) := by
  simp [sigmaOneBall, dist_zero_right]

@[simp, grind =]
lemma mem_sigmaOneSphere_iff {N : ℕ} (hN : 2 ≤ N) {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ sigmaOneSphere hN R ↔ ‖x‖ = R ∧ x (lastIdx hN) = 0 ∧ 0 < x (firstIdx hN) := by
  simp [sigmaOneSphere]

/-! ### Classical Solutions of the Mixed Boundary Value Problems -/

/-- Outward normal derivative $\frac{\partial u}{\partial \nu}(x)$ along $\{x_N = 0\}$, computed
intrinsically on the closed upper half-space $\overline{\mathbb{R}^N_+}$. -/
def outwardNormalDeriv {N : ℕ} (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderivWithin ℝ u (closedUpperHalfSpace hN) x (outwardUnitNormal hN)

lemma outwardNormalDeriv_def {N : ℕ} (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    outwardNormalDeriv hN u x =
      fderivWithin ℝ u (closedUpperHalfSpace hN) x (outwardUnitNormal hN) := by rfl

/-- Classical $C^2(\overline{\mathbb{R}^N_+})$ solution of the mixed nonlinear Neumann problem
$-\Delta u + \lambda u = |u|^{p-1} u$ in $\mathbb{R}^N_+$,
$\frac{\partial u}{\partial \nu} = |u|^{q-1} u$ on $\Sigma_1$, and
$\frac{\partial u}{\partial \nu} = 0$ on $\Sigma_2$. -/
@[expose] def IsMixedNeumannSol {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (closedUpperHalfSpace hN) ∧
  (∀ x ∈ upperHalfSpace hN, -Δ u x + lam * u x = |u x| ^ (p - 1) * u x) ∧
  (∀ x ∈ sigmaOne hN, outwardNormalDeriv hN u x = |u x| ^ (q - 1) * u x) ∧
  (∀ x ∈ sigmaTwo hN, outwardNormalDeriv hN u x = 0)

/-- Classical $C^2(\overline{\mathbb{R}^N_+})$ solution of the mixed nonlinear Dirichlet–Neumann
problem $-\Delta u + \lambda u = |u|^{p-1} u$ in $\mathbb{R}^N_+$,
$\frac{\partial u}{\partial \nu} = |u|^{q-1} u$ on $\Sigma_1$, and
$u = 0$ on $\Sigma_2$. -/
@[expose] def IsMixedDirichletSol {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (closedUpperHalfSpace hN) ∧
  (∀ x ∈ upperHalfSpace hN, -Δ u x + lam * u x = |u x| ^ (p - 1) * u x) ∧
  (∀ x ∈ sigmaOne hN, outwardNormalDeriv hN u x = |u x| ^ (q - 1) * u x) ∧
  (∀ x ∈ sigmaTwo hN, u x = 0)

/-- A classical $C^2(\overline{\mathbb{R}^N_+})$ solution of either the mixed Neumann problem or
the mixed Dirichlet–Neumann problem. -/
@[expose] def IsHalfSpaceMixedSol {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsMixedNeumannSol hN p q lam u ∨ IsMixedDirichletSol hN p q lam u

lemma IsMixedNeumannSol_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsMixedNeumannSol hN p q lam u ↔
      ContDiffOn ℝ 2 u (closedUpperHalfSpace hN) ∧
      (∀ x ∈ upperHalfSpace hN, -Δ u x + lam * u x = |u x| ^ (p - 1) * u x) ∧
      (∀ x ∈ sigmaOne hN, outwardNormalDeriv hN u x = |u x| ^ (q - 1) * u x) ∧
      (∀ x ∈ sigmaTwo hN, outwardNormalDeriv hN u x = 0) := Iff.rfl

lemma IsMixedDirichletSol_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsMixedDirichletSol hN p q lam u ↔
      ContDiffOn ℝ 2 u (closedUpperHalfSpace hN) ∧
      (∀ x ∈ upperHalfSpace hN, -Δ u x + lam * u x = |u x| ^ (p - 1) * u x) ∧
      (∀ x ∈ sigmaOne hN, outwardNormalDeriv hN u x = |u x| ^ (q - 1) * u x) ∧
      (∀ x ∈ sigmaTwo hN, u x = 0) := Iff.rfl

lemma IsHalfSpaceMixedSol_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsHalfSpaceMixedSol hN p q lam u ↔
      IsMixedNeumannSol hN p q lam u ∨ IsMixedDirichletSol hN p q lam u := Iff.rfl

lemma IsHalfSpaceMixedSol.contDiffOn {N : ℕ} {hN : 2 ≤ N} {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u) :
    ContDiffOn ℝ 2 u (closedUpperHalfSpace hN) :=
  hu.elim (fun h ↦ h.1) (fun h ↦ h.1)

lemma IsHalfSpaceMixedSol.pde_eq {N : ℕ} {hN : 2 ≤ N} {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ upperHalfSpace hN) :
    -Δ u x + lam * u x = |u x| ^ (p - 1) * u x :=
  hu.elim (fun h ↦ h.2.1 x hx) (fun h ↦ h.2.1 x hx)

lemma IsHalfSpaceMixedSol.sigmaOne_eq {N : ℕ} {hN : 2 ≤ N} {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sigmaOne hN) :
    outwardNormalDeriv hN u x = |u x| ^ (q - 1) * u x :=
  hu.elim (fun h ↦ h.2.2.1 x hx) (fun h ↦ h.2.2.1 x hx)

/-! ### Admissible Test Functions, Stability Quadratic Form, and Morse Index -/

/-- Support of $\varphi$ restricted to the closed upper half-space $\overline{\mathbb{R}^N_+}$. -/
@[expose] def halfSpaceSupport {N : ℕ} (hN : 2 ≤ N) (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  closure {x ∈ closedUpperHalfSpace hN | phi x ≠ 0}

lemma halfSpaceSupport_def {N : ℕ} (hN : 2 ≤ N) (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    halfSpaceSupport hN phi = closure {x ∈ closedUpperHalfSpace hN | phi x ≠ 0} := by rfl

/-- Admissible test function $\varphi \in C^1_c(\overline{\mathbb{R}^N_+})$ for the mixed Neumann
problem. -/
@[expose] def IsNeumannTestFun {N : ℕ} (hN : 2 ≤ N) (phi : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 1 phi (closedUpperHalfSpace hN) ∧ IsCompact (halfSpaceSupport hN phi)

lemma IsNeumannTestFun_def {N : ℕ} (hN : 2 ≤ N) (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsNeumannTestFun hN phi ↔
      ContDiffOn ℝ 1 phi (closedUpperHalfSpace hN) ∧ IsCompact (halfSpaceSupport hN phi) :=
  Iff.rfl

/-- Admissible test function $\varphi \in C^1_c(\overline{\mathbb{R}^N_+} \setminus \mathcal{K})$
for the mixed Neumann problem outside a set $\mathcal{K}$. -/
@[expose] def IsNeumannTestFunOutside {N : ℕ} (hN : 2 ≤ N) (K : Set (EuclideanSpace ℝ (Fin N)))
    (phi : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsNeumannTestFun hN phi ∧ Disjoint (halfSpaceSupport hN phi) K

lemma IsNeumannTestFunOutside_def {N : ℕ} (hN : 2 ≤ N) (K : Set (EuclideanSpace ℝ (Fin N)))
    (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsNeumannTestFunOutside hN K phi ↔
      IsNeumannTestFun hN phi ∧ Disjoint (halfSpaceSupport hN phi) K := Iff.rfl

/-- Admissible test function $\varphi \in C^1_c(\mathbb{R}^N_+ \cup \Sigma_1)$ for the mixed
Dirichlet–Neumann problem. -/
@[expose] def IsDirichletTestFun {N : ℕ} (hN : 2 ≤ N) (phi : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsNeumannTestFun hN phi ∧ halfSpaceSupport hN phi ⊆ upperHalfSpace hN ∪ sigmaOne hN

lemma IsDirichletTestFun_def {N : ℕ} (hN : 2 ≤ N) (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDirichletTestFun hN phi ↔
      IsNeumannTestFun hN phi ∧ halfSpaceSupport hN phi ⊆ upperHalfSpace hN ∪ sigmaOne hN :=
  Iff.rfl

/-- Admissible test function
$\varphi \in C^1_c((\mathbb{R}^N_+ \cup \Sigma_1) \setminus \mathcal{K})$
for the mixed Dirichlet–Neumann problem outside a set $\mathcal{K}$. -/
@[expose] def IsDirichletTestFunOutside {N : ℕ} (hN : 2 ≤ N) (K : Set (EuclideanSpace ℝ (Fin N)))
    (phi : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsDirichletTestFun hN phi ∧ Disjoint (halfSpaceSupport hN phi) K

lemma IsDirichletTestFunOutside_def {N : ℕ} (hN : 2 ≤ N) (K : Set (EuclideanSpace ℝ (Fin N)))
    (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDirichletTestFunOutside hN K phi ↔
      IsDirichletTestFun hN phi ∧ Disjoint (halfSpaceSupport hN phi) K := Iff.rfl

/-- The linearized stability quadratic form
$$Q_u(\varphi) = \int_{\mathbb{R}^N_+} |\nabla \varphi|^2 - q \int_{\Sigma_1} |u|^{q-1} \varphi^2
+ \lambda \int_{\mathbb{R}^N_+} \varphi^2 - p \int_{\mathbb{R}^N_+} |u|^{p-1} \varphi^2.$$ -/
def stabilityForm {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u phi : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  (∫ x in upperHalfSpace hN, ‖gradient phi x‖ ^ 2) -
    q * (∫ x in sigmaOne hN, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1]) +
    lam * (∫ x in upperHalfSpace hN, phi x ^ 2) -
    p * (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * phi x ^ 2)

lemma stabilityForm_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    stabilityForm hN p q lam u phi =
      (∫ x in upperHalfSpace hN, ‖gradient phi x‖ ^ 2) -
        q * (∫ x in sigmaOne hN, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1]) +
        lam * (∫ x in upperHalfSpace hN, phi x ^ 2) -
        p * (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * phi x ^ 2) := by rfl

/-- Stability of a classical solution $u$ of the mixed Neumann or Dirichlet–Neumann problem. -/
@[expose] def IsStableSol {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (IsMixedNeumannSol hN p q lam u ∧
    ∀ phi, IsNeumannTestFun hN phi → 0 ≤ stabilityForm hN p q lam u phi) ∨
  (IsMixedDirichletSol hN p q lam u ∧
    ∀ phi, IsDirichletTestFun hN phi → 0 ≤ stabilityForm hN p q lam u phi)

lemma IsStableSol_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsStableSol hN p q lam u ↔
      (IsMixedNeumannSol hN p q lam u ∧
        ∀ phi, IsNeumannTestFun hN phi → 0 ≤ stabilityForm hN p q lam u phi) ∨
      (IsMixedDirichletSol hN p q lam u ∧
        ∀ phi, IsDirichletTestFun hN phi → 0 ≤ stabilityForm hN p q lam u phi) := Iff.rfl

/-- Stability of a classical solution $u$ outside a compact set $\mathcal{K}$. -/
@[expose] def IsStableOutsideCompact {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (K : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsCompact K ∧
  ((IsMixedNeumannSol hN p q lam u ∧
      ∀ phi, IsNeumannTestFunOutside hN K phi → 0 ≤ stabilityForm hN p q lam u phi) ∨
    (IsMixedDirichletSol hN p q lam u ∧
      ∀ phi, IsDirichletTestFunOutside hN K phi → 0 ≤ stabilityForm hN p q lam u phi))

lemma IsStableOutsideCompact_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (K : Set (EuclideanSpace ℝ (Fin N))) :
    IsStableOutsideCompact hN p q lam u K ↔
      IsCompact K ∧
      ((IsMixedNeumannSol hN p q lam u ∧
          ∀ phi, IsNeumannTestFunOutside hN K phi → 0 ≤ stabilityForm hN p q lam u phi) ∨
        (IsMixedDirichletSol hN p q lam u ∧
          ∀ phi, IsDirichletTestFunOutside hN K phi → 0 ≤ stabilityForm hN p q lam u phi)) :=
  Iff.rfl

/-- A classical solution $u$ has Morse index equal to $K \in \mathbb{N}$: $K$ is the maximal
dimension of a linear subspace of admissible test functions on which $Q_u$ is negative definite. -/
@[expose] def HasMorseIndexEq {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (K : ℕ) : Prop :=
  (IsMixedNeumannSol hN p q lam u ∧
    (∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
      Module.finrank ℝ X = K ∧
      (∀ phi ∈ X, IsNeumannTestFun hN phi) ∧
      (∀ phi ∈ X, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∧
    ∀ M : ℕ, K < M → ¬∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
      Module.finrank ℝ Y = M ∧
      (∀ phi ∈ Y, IsNeumannTestFun hN phi) ∧
      (∀ phi ∈ Y, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∨
  (IsMixedDirichletSol hN p q lam u ∧
    (∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
      Module.finrank ℝ X = K ∧
      (∀ phi ∈ X, IsDirichletTestFun hN phi) ∧
      (∀ phi ∈ X, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∧
    ∀ M : ℕ, K < M → ¬∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
      Module.finrank ℝ Y = M ∧
      (∀ phi ∈ Y, IsDirichletTestFun hN phi) ∧
      (∀ phi ∈ Y, phi ≠ 0 → stabilityForm hN p q lam u phi < 0))

lemma HasMorseIndexEq_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (K : ℕ) :
    HasMorseIndexEq hN p q lam u K ↔
      (IsMixedNeumannSol hN p q lam u ∧
        (∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
          Module.finrank ℝ X = K ∧
          (∀ phi ∈ X, IsNeumannTestFun hN phi) ∧
          (∀ phi ∈ X, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∧
        ∀ M : ℕ, K < M → ¬∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
          Module.finrank ℝ Y = M ∧
          (∀ phi ∈ Y, IsNeumannTestFun hN phi) ∧
          (∀ phi ∈ Y, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∨
      (IsMixedDirichletSol hN p q lam u ∧
        (∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
          Module.finrank ℝ X = K ∧
          (∀ phi ∈ X, IsDirichletTestFun hN phi) ∧
          (∀ phi ∈ X, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∧
        ∀ M : ℕ, K < M → ¬∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
          Module.finrank ℝ Y = M ∧
          (∀ phi ∈ Y, IsDirichletTestFun hN phi) ∧
          (∀ phi ∈ Y, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) := Iff.rfl

lemma IsStableSol.isHalfSpaceMixedSol {N : ℕ} {hN : 2 ≤ N} {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsStableSol hN p q lam u) :
    IsHalfSpaceMixedSol hN p q lam u :=
  hu.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

lemma IsStableOutsideCompact.isHalfSpaceMixedSol {N : ℕ} {hN : 2 ≤ N} {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hu : IsStableOutsideCompact hN p q lam u K) :
    IsHalfSpaceMixedSol hN p q lam u :=
  hu.2.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

lemma IsStableSol.isStableOutsideCompact_empty {N : ℕ} {hN : 2 ≤ N} {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsStableSol hN p q lam u) :
    IsStableOutsideCompact hN p q lam u ∅ := by
  refine ⟨isCompact_empty, ?_⟩
  rcases hu with ⟨hsol, hst⟩ | ⟨hsol, hst⟩
  · exact Or.inl ⟨hsol, fun phi hphi ↦ hst phi hphi.1⟩
  · exact Or.inr ⟨hsol, fun phi hphi ↦ hst phi hphi.1⟩

/-! ### Rescaled Solutions and Monotonicity Energies -/

/-- Rescaled family $u^\tau(x) = \tau^{\frac{2}{p-1}} u(\tau x)$ for $\tau > 0$. -/
@[expose] def rescaledSol {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  tau ^ (2 / (p - 1)) * u (tau • x)

@[simp, grind =]
lemma rescaledSol_apply {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rescaledSol p u tau x = tau ^ (2 / (p - 1)) * u (tau • x) := by rfl

/-- Interior and flat-boundary energy $E_2(u, \tau)$ without the spherical boundary term. -/
@[expose] def bulkMonotonicityEnergy {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (tau : ℝ) : ℝ :=
  (∫ x in halfBall hN 1,
    (1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
      lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
      1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1))) -
  tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
    (∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1])

lemma bulkMonotonicityEnergy_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (tau : ℝ) :
    bulkMonotonicityEnergy hN p q lam u tau =
      (∫ x in halfBall hN 1,
        (1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
          lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
          1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1))) -
      tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
        (∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]) := by rfl

/-- The full monotonicity energy $E(u, \tau)$ on $B_1^+$. -/
@[expose] def monotonicityEnergy {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (tau : ℝ) : ℝ :=
  bulkMonotonicityEnergy hN p q lam u tau +
    1 / (p - 1) * (∫ x in halfSphere hN 1, |rescaledSol p u tau x| ^ 2 ∂μHE[N - 1])

lemma monotonicityEnergy_def {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (tau : ℝ) :
    monotonicityEnergy hN p q lam u tau =
      bulkMonotonicityEnergy hN p q lam u tau +
        1 / (p - 1) * (∫ x in halfSphere hN 1, |rescaledSol p u tau x| ^ 2 ∂μHE[N - 1]) := by rfl

/-! ### Non-Vacuity Witnesses on the Zero Solution -/

/-- The zero function solves the mixed Neumann problem for all `p > 1` and `q > 1`. -/
theorem zero_isMixedNeumannSol {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ} (hp : 1 < p) (hq : 1 < q) :
    IsMixedNeumannSol hN p q lam 0 := by
  refine ⟨contDiffOn_const, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    simp [TauCeti.laplacian_eq_traceL, Real.zero_rpow hp0]
  · have hq0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    simp [outwardNormalDeriv, fderivWithin_zero, Real.zero_rpow hq0]
  · simp [outwardNormalDeriv, fderivWithin_zero]

/-- The zero function solves the mixed Dirichlet–Neumann problem for all `p > 1` and `q > 1`. -/
theorem zero_isMixedDirichletSol {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ} (hp : 1 < p) (hq : 1 < q) :
    IsMixedDirichletSol hN p q lam 0 := by
  refine ⟨contDiffOn_const, fun x _ ↦ ?_, fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
  · have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    simp [TauCeti.laplacian_eq_traceL, Real.zero_rpow hp0]
  · have hq0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    simp [outwardNormalDeriv, fderivWithin_zero, Real.zero_rpow hq0]

/-- The zero function is a stable solution for all `p > 1`, `q > 1`, and `0 ≤ lam`. -/
theorem zero_isStableSol {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 ≤ lam) :
    IsStableSol hN p q lam 0 := by
  refine Or.inl ⟨zero_isMixedNeumannSol hN hp hq, fun phi _ ↦ ?_⟩
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hq0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  simp only [stabilityForm, Pi.zero_apply, abs_zero, Real.zero_rpow hp0, Real.zero_rpow hq0,
    zero_mul, integral_zero, mul_zero, sub_zero]
  have h1 : 0 ≤ ∫ x in upperHalfSpace hN, ‖gradient phi x‖ ^ 2 :=
    setIntegral_nonneg (isOpen_upperHalfSpace hN).measurableSet fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in upperHalfSpace hN, phi x ^ 2 :=
    setIntegral_nonneg (isOpen_upperHalfSpace hN).measurableSet fun _ _ ↦ sq_nonneg _
  positivity

end Papers.arxiv_2107_04999
