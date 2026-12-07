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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Core Definitions for `arxiv-2106.00953`

This module defines the shared torus carriers, differential operators, velocity fields, and
Eulerian effective diffusivity definitions for our formalization of Zhongjian Wang, Jack Xin,
and Zhiwen Zhang (2021), *"Convergence analysis of a Lagrangian numerical scheme in computing
effective diffusivity of 3D time-dependent flows"* (`arXiv:2106.00953v1`):

1. **Space-time torus carriers, mean-zero predicate & sup-norm API**: `SpaceTimeTorus d`,
   `spaceTimeLift`, `spaceTimeEquiv`, `spaceTimeHomeo`, `spaceTimeRealEquiv`,
   `IsSmoothSpaceTime`, `IsMeanZeroSpace`, and `supNorm`.
2. **Velocity fields & Hamiltonian generators**: `GeneralVelocityField d` (smooth, spatial
   mean-zero, divergence-free), `VelocityField d` (coordinate-decoupled smooth periodic
   velocity fields matching the splitting hypotheses), and `VelocityField.ofSeparableHamiltonian`.
3. **Kolmogorov differential operators & Eulerian effective diffusivity**: `partialTau`,
   `partialSpace`, `laplacianSpace`, `kolmogorovOp` ($\mathcal{L}$), splitting operators
   `splitOp1`–`splitOp4` ($\mathcal{L}_1$–$\mathcal{L}_4$), `eulerDiffusivity` (`(108)`), and
   `eulerDiffusivitySym` (symmetrized gradient representation).

## Main declarations

* `Papers.«arxiv-2106.00953».SpaceTimeTorus`, `Papers.«arxiv-2106.00953».spaceTimeLift`,
  `Papers.«arxiv-2106.00953».IsSmoothSpaceTime`, `Papers.«arxiv-2106.00953».IsMeanZeroSpace`,
  `Papers.«arxiv-2106.00953».supNorm`
* `Papers.«arxiv-2106.00953».GeneralVelocityField`, `Papers.«arxiv-2106.00953».VelocityField`,
  `Papers.«arxiv-2106.00953».VelocityField.ofSeparableHamiltonian`
* `Papers.«arxiv-2106.00953».kolmogorovOp`, `Papers.«arxiv-2106.00953».eulerDiffusivity`,
  `Papers.«arxiv-2106.00953».eulerDiffusivitySym`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Eqns. `(4)` (`Def_EffectiveDiffusivity_Euler`), `(6)` (`CellProblem_EffectiveDiffusivity2`).
* Eqns. `(9)`–`(12)` (`eqn:particleSDE`, `eqn:divfree`, `eqn:meanzero`,
  `eqn:Hamiltonian_system`).
* Eqns. `(17)`–`(20)` (`HamiltonianFlowOperator`, `eqn:flowpde`, `eqn:operatorflow`).

## Formalization notes

* Eqn. `(6)` (`CellProblem_EffectiveDiffusivity2`) omits the factor $D_0 = \sigma^2 / 2$ in
  front of $\langle \nabla \boldsymbol\chi \otimes \nabla \boldsymbol\chi \rangle_p$ and
  symmetrization for off-diagonal entries; `eulerDiffusivitySym` restores the factor $D_0$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Space-Time Torus Carriers, Smoothness, and Sup-Norm API -/

section TorusAndSupNorm

/-- The space-time periodic domain $\mathbb{T} \times \mathbb{T}^d = (\mathbb{R}/\mathbb{Z})
\times (\mathbb{R}/\mathbb{Z})^d$. -/
abbrev SpaceTimeTorus (d : ℕ) : Type := UnitAddCircle × UnitAddTorus (Fin d)

/-- Canonical quotient lift from $\mathbb{R} \times \mathbb{R}^d$ to `SpaceTimeTorus d`. -/
def spaceTimeLift {d : ℕ} (τ : ℝ) (x : Fin d → ℝ) : SpaceTimeTorus d :=
  ((τ : UnitAddCircle), fun i ↦ (x i : UnitAddCircle))

/-- Definitional unfolding of `spaceTimeLift`. -/
theorem spaceTimeLift_def {d : ℕ} :
    (spaceTimeLift (d := d) : ℝ → (Fin d → ℝ) → SpaceTimeTorus d) =
      fun (τ : ℝ) (x : Fin d → ℝ) ↦ ((τ : UnitAddCircle), fun i ↦ (x i : UnitAddCircle)) := by
  rfl

/-- Evaluation of `spaceTimeLift`. -/
@[simp] theorem spaceTimeLift_apply {d : ℕ} (τ : ℝ) (x : Fin d → ℝ) :
    spaceTimeLift τ x = ((τ : UnitAddCircle), fun i ↦ (x i : UnitAddCircle)) := by
  rfl

/-- Continuity of `spaceTimeLift`. -/
@[fun_prop] theorem continuous_spaceTimeLift {d : ℕ} :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ spaceTimeLift p.1 p.2) := by
  simp only [spaceTimeLift_def]
  exact Continuous.prodMk (AddCircle.continuous_mk' 1 |>.comp continuous_fst)
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp
      continuous_snd))

/-- Measurability of `spaceTimeLift`. -/
@[fun_prop] theorem measurable_spaceTimeLift {d : ℕ} :
    Measurable (fun p : ℝ × (Fin d → ℝ) ↦ spaceTimeLift p.1 p.2) :=
  continuous_spaceTimeLift.measurable

/-- Additive group isomorphism identifying `SpaceTimeTorus d` with `UnitAddTorus (Fin (d + 1))`
by placing time `τ` at coordinate `0`. -/
def spaceTimeEquiv (d : ℕ) : SpaceTimeTorus d ≃+ UnitAddTorus (Fin (d + 1)) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  left_inv p := Prod.ext rfl (by ext i; simp)
  right_inv z := Fin.cons_self_tail z
  map_add' p q := by
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp

/-- Forward evaluation of `spaceTimeEquiv`. -/
@[simp] theorem spaceTimeEquiv_apply {d : ℕ} (p : SpaceTimeTorus d) :
    spaceTimeEquiv d p = Fin.cons p.1 p.2 := by
  rfl

/-- Inverse evaluation of `spaceTimeEquiv`. -/
@[simp] theorem spaceTimeEquiv_symm_apply {d : ℕ} (z : UnitAddTorus (Fin (d + 1))) :
    (spaceTimeEquiv d).symm z = (z 0, Fin.tail z) := by
  rfl

/-- Homeomorphism underlying `spaceTimeEquiv`. -/
def spaceTimeHomeo (d : ℕ) : SpaceTimeTorus d ≃ₜ UnitAddTorus (Fin (d + 1)) where
  toEquiv := (spaceTimeEquiv d).toEquiv
  continuous_toFun := continuous_pi fun k ↦
    Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) k
  continuous_invFun :=
    ((continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ))

/-- Forward evaluation of `spaceTimeHomeo`. -/
@[simp] theorem spaceTimeHomeo_apply {d : ℕ} (p : SpaceTimeTorus d) :
    spaceTimeHomeo d p = Fin.cons p.1 p.2 := by
  rfl

/-- Inverse evaluation of `spaceTimeHomeo`. -/
@[simp] theorem spaceTimeHomeo_symm_apply {d : ℕ} (z : UnitAddTorus (Fin (d + 1))) :
    (spaceTimeHomeo d).symm z = (z 0, Fin.tail z) := by
  rfl

/-- Continuous linear equivalence between $\mathbb{R} \times \mathbb{R}^d$ and
$\mathbb{R}^{d+1}$ via `Fin.cons`. -/
def spaceTimeRealEquiv (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃L[ℝ] (Fin (d + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  map_add' p q := by ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
  map_smul' c p := by ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
  left_inv p := Prod.ext rfl (by ext i; simp)
  right_inv z := Fin.cons_self_tail z
  continuous_toFun := continuous_pi fun k ↦
    Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) k
  continuous_invFun :=
    ((continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ))

/-- Evaluation of `spaceTimeRealEquiv`. -/
@[simp] theorem spaceTimeRealEquiv_apply {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    spaceTimeRealEquiv d p = Fin.cons p.1 p.2 := by
  rfl

/-- Inverse evaluation of `spaceTimeRealEquiv`. -/
@[simp] theorem spaceTimeRealEquiv_symm_apply {d : ℕ} (z : Fin (d + 1) → ℝ) :
    (spaceTimeRealEquiv d).symm z = (z 0, Fin.tail z) := by
  rfl

/-- Smoothness predicate for functions on `SpaceTimeTorus d`: the lift to
$\mathbb{R} \times \mathbb{R}^d$ is $C^\infty$. -/
def IsSmoothSpaceTime (d : ℕ) (f : SpaceTimeTorus d → ℝ) : Prop :=
  ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) ↦ f (spaceTimeLift p.1 p.2)

/-- Definitional unfolding of `IsSmoothSpaceTime`. -/
theorem isSmoothSpaceTime_def (d : ℕ) (f : SpaceTimeTorus d → ℝ) :
    IsSmoothSpaceTime d f =
      ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) ↦ f (spaceTimeLift p.1 p.2)) := by
  rfl

/-- Unfolding characterization of `IsSmoothSpaceTime`. -/
@[simp] theorem isSmoothSpaceTime_iff {d : ℕ} {f : SpaceTimeTorus d → ℝ} :
    IsSmoothSpaceTime d f ↔
      ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) ↦ f (spaceTimeLift p.1 p.2) := by
  rfl

/-- Every smooth function on `SpaceTimeTorus d` is continuous. -/
theorem IsSmoothSpaceTime.continuous {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : Continuous f := by
  have hcd : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) ↦ f (spaceTimeLift p.1 p.2) :=
    isSmoothSpaceTime_iff.mp hf
  have hlift : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ f (spaceTimeLift p.1 p.2)) := hcd.continuous
  have h1 : IsOpenQuotientMap (fun τ : ℝ ↦ (τ : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have h2 : IsOpenQuotientMap (fun x : Fin d → ℝ ↦ fun i ↦ (x i : UnitAddCircle)) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe
  have hquot : Topology.IsQuotientMap (fun p : ℝ × (Fin d → ℝ) ↦ spaceTimeLift p.1 p.2) := by
    have h12 := (h1.prodMap h2).isQuotientMap
    change Topology.IsQuotientMap (fun p : ℝ × (Fin d → ℝ) ↦
      ((p.1 : UnitAddCircle), fun i ↦ (p.2 i : UnitAddCircle))) at h12
    simpa only [spaceTimeLift_def] using h12
  exact hquot.continuous_iff.mpr hlift

/-- Every smooth function on `SpaceTimeTorus d` is measurable. -/
theorem IsSmoothSpaceTime.measurable {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : Measurable f :=
  hf.continuous.measurable

/-- Every smooth function on `SpaceTimeTorus d` is bounded. -/
theorem IsSmoothSpaceTime.exists_abs_le {d : ℕ} {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |f p| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun p ↦ (Real.norm_eq_abs _ ▸ hM p (mem_univ p)).trans
    (le_max_left _ _)⟩

/-- Spatial zero-mean property on `SpaceTimeTorus d`: $\int_{\mathbb{T}^d} f(\tau, x)\,dx = 0$
for every $\tau \in \mathbb{T}$. -/
def IsMeanZeroSpace (d : ℕ) (f : SpaceTimeTorus d → ℝ) : Prop :=
  ∀ τ : UnitAddCircle, ∫ x : UnitAddTorus (Fin d), f (τ, x) = 0

/-- Definitional unfolding of `IsMeanZeroSpace`. -/
theorem isMeanZeroSpace_def (d : ℕ) (f : SpaceTimeTorus d → ℝ) :
    IsMeanZeroSpace d f = (∀ τ : UnitAddCircle, ∫ x : UnitAddTorus (Fin d), f (τ, x) = 0) := by
  rfl

/-- Characterization of `IsMeanZeroSpace`. -/
@[simp] theorem isMeanZeroSpace_iff {d : ℕ} {f : SpaceTimeTorus d → ℝ} :
    IsMeanZeroSpace d f ↔ ∀ τ : UnitAddCircle, ∫ x : UnitAddTorus (Fin d), f (τ, x) = 0 := by
  rfl

/-- Supremum norm $\sup_x |f(x)|$ for real-valued functions. -/
def supNorm {α : Type*} (f : α → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

/-- Definitional unfolding of `supNorm`. -/
theorem supNorm_def {α : Type*} (f : α → ℝ) :
    supNorm f = sSup (Set.range fun x ↦ |f x|) := by
  rfl

/-- Nonnegativity of `supNorm`. -/
@[simp] theorem supNorm_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ supNorm f := by
  rw [supNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Pointwise bound $|f(x)| \le \mathrm{supNorm}(f)$ for bounded `f`. -/
theorem abs_le_supNorm {α : Type*} {f : α → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : α) :
    |f x| ≤ supNorm f := by
  rw [supNorm_def]
  exact le_csSup ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ hM y⟩ ⟨x, rfl⟩

/-- Pointwise bound for continuous functions on compact spaces. -/
theorem abs_le_supNorm_of_continuous {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {f : α → ℝ} (hf : Continuous f) (x : α) : |f x| ≤ supNorm f := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact abs_le_supNorm (fun y ↦ Real.norm_eq_abs _ ▸ hM y (mem_univ y)) x

/-- Upper bound characterization of `supNorm`. -/
theorem supNorm_le {α : Type*} {f : α → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) :
    supNorm f ≤ M := by
  rw [supNorm_def]
  exact Real.sSup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ hM x) hM0

/-- `supNorm` of the zero function is `0`. -/
@[simp] theorem supNorm_zero {α : Type*} : supNorm (fun _ : α ↦ (0 : ℝ)) = 0 := by
  refine le_antisymm (supNorm_le le_rfl fun _ ↦ by simp) (supNorm_nonneg _)

/-- Scaling identity for `supNorm` on bounded functions. -/
theorem supNorm_const_mul {α : Type*} (c : ℝ) {f : α → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x|)) :
    supNorm (fun x ↦ c * f x) = |c| * supNorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨M, hM⟩ := hf
  refine le_antisymm ?_ ?_
  · refine supNorm_le (mul_nonneg hpos.le (supNorm_nonneg f)) fun x ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ ⟨x, rfl⟩) hpos.le
  · refine (le_inv_mul_iff₀ hpos).mp <|
      supNorm_le (f := f) (mul_nonneg (inv_nonneg.mpr hpos.le) (supNorm_nonneg _)) fun x ↦ ?_
    have hcf : ∀ y, |c * f y| ≤ |c| * M := fun y ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM ⟨y, rfl⟩) hpos.le
    have h1 := abs_le_supNorm hcf x
    rw [abs_mul] at h1
    exact (le_inv_mul_iff₀ hpos).mpr (by linarith)

end TorusAndSupNorm

/-! ### 2. Kolmogorov Differential Operators, Velocity Fields & Eulerian Diffusivity -/

section DifferentialAndVelocity

/-- Temporal partial derivative $\partial_\tau f(\tau, x)$ on `SpaceTimeTorus d`. -/
def partialTau {d : ℕ} (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) : ℝ :=
  deriv (fun s : ℝ ↦ f (p.1 + (s : UnitAddCircle), p.2)) 0

/-- Definitional unfolding of `partialTau`. -/
theorem partialTau_def {d : ℕ} (f : SpaceTimeTorus d → ℝ) :
    partialTau f = fun p ↦ deriv (fun s : ℝ ↦ f (p.1 + (s : UnitAddCircle), p.2)) 0 := by
  rfl

/-- Pointwise evaluation of `partialTau`. -/
@[simp] theorem partialTau_apply {d : ℕ} (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) :
    partialTau f p = deriv (fun s : ℝ ↦ f (p.1 + (s : UnitAddCircle), p.2)) 0 := by
  rfl

/-- Spatial coordinate partial derivative $\partial_{x_i} f(\tau, x)$ on `SpaceTimeTorus d`. -/
def partialSpace {d : ℕ} (i : Fin d) (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) : ℝ :=
  deriv (fun s : ℝ ↦ f (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0)) 0

/-- Definitional unfolding of `partialSpace`. -/
theorem partialSpace_def {d : ℕ} (i : Fin d) (f : SpaceTimeTorus d → ℝ) :
    partialSpace i f = fun p ↦
      deriv (fun s : ℝ ↦ f (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0)) 0 := by
  rfl

/-- Pointwise evaluation of `partialSpace`. -/
@[simp] theorem partialSpace_apply {d : ℕ} (i : Fin d) (f : SpaceTimeTorus d → ℝ)
    (p : SpaceTimeTorus d) :
    partialSpace i f p =
      deriv (fun s : ℝ ↦ f (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0)) 0 := by
  rfl

/-- Spatial Laplacian $\Delta_{\mathbf{x}} f = \sum_{i=1}^d \partial_{x_i}^2 f$ on
`SpaceTimeTorus d`. -/
def laplacianSpace {d : ℕ} (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) : ℝ :=
  ∑ i : Fin d, partialSpace i (partialSpace i f) p

/-- Definitional unfolding of `laplacianSpace`. -/
theorem laplacianSpace_def {d : ℕ} (f : SpaceTimeTorus d → ℝ) :
    laplacianSpace f = fun p ↦ ∑ i : Fin d, partialSpace i (partialSpace i f) p := by
  rfl

/-- Pointwise evaluation of `laplacianSpace`. -/
@[simp] theorem laplacianSpace_apply {d : ℕ} (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) :
    laplacianSpace f p = ∑ i : Fin d, partialSpace i (partialSpace i f) p := by
  rfl

/-- Spatial partial derivative of a function independent of coordinate `i` vanishes everywhere. -/
theorem partialSpace_eq_zero_of_indep {d : ℕ} (i : Fin d) {f : SpaceTimeTorus d → ℝ}
    (hindep : ∀ (τ : UnitAddCircle) (x y : UnitAddTorus (Fin d)),
      (∀ j ≠ i, x j = y j) → f (τ, x) = f (τ, y)) (p : SpaceTimeTorus d) :
    partialSpace i f p = 0 := by
  have hconst : (fun s : ℝ ↦ f (p.1, fun j ↦ p.2 j + if j = i then (s : UnitAddCircle) else 0)) =
      fun _ ↦ f p := funext fun s ↦ hindep p.1 _ p.2 fun j hj ↦ by simp [hj]
  rw [partialSpace_apply, hconst, deriv_const]

/-- General space-time periodic smooth divergence-free mean-zero velocity field on $\mathbb{T}
\times \mathbb{T}^d$. -/
structure GeneralVelocityField (d : ℕ) where
  /-- Velocity vector components $v_i(\tau, x)$ on the space-time unit torus. -/
  val : Fin d → SpaceTimeTorus d → ℝ
  /-- Each velocity component is $C^\infty$ on $\mathbb{T} \times \mathbb{T}^d$. -/
  smooth : ∀ i, IsSmoothSpaceTime d (val i)
  /-- Spatial incompressibility $\nabla_{\mathbf{x}} \cdot \mathbf{v} = 0$. -/
  divZero : ∀ p, ∑ i : Fin d, partialSpace i (val i) p = 0
  /-- Zero spatial mean at every time $\tau \in \mathbb{T}$. -/
  meanZero : ∀ i, IsMeanZeroSpace d (val i)

/-- Coordinate-decoupled space-time periodic velocity field ($\partial_{x_i} v_i = 0$ via
$v_i$ independent of $x_i$, smooth, and spatial mean-zero) used in splitting schemes. -/
structure VelocityField (d : ℕ) where
  /-- Velocity vector components $v_i(\tau, x)$ on the space-time unit torus. -/
  val : Fin d → SpaceTimeTorus d → ℝ
  /-- Each velocity component is $C^\infty$ on $\mathbb{T} \times \mathbb{T}^d$. -/
  smooth : ∀ i, IsSmoothSpaceTime d (val i)
  /-- Component $v_i$ does not depend on coordinate $x_i$. -/
  indepCoord : ∀ i (τ : UnitAddCircle) (x y : UnitAddTorus (Fin d)),
    (∀ j ≠ i, x j = y j) → val i (τ, x) = val i (τ, y)
  /-- Zero spatial mean $\int_{\mathbb{T}^d} v_i(\tau, x) \, \mathrm{d}x = 0$ at every $\tau$. -/
  meanZero : ∀ i, IsMeanZeroSpace d (val i)

/-- Embed a coordinate-decoupled `VelocityField d` as a `GeneralVelocityField d`. -/
def VelocityField.toGeneralVelocityField {d : ℕ} (v : VelocityField d) :
    GeneralVelocityField d where
  val := v.val
  smooth := v.smooth
  divZero p := Finset.sum_eq_zero fun i _ ↦ partialSpace_eq_zero_of_indep i (v.indepCoord i) p
  meanZero := v.meanZero

/-- In $d = 2$, `v.meanZero` implies $\int_{\mathbb{T}} v_1(\tau, x_1, x_2) \, \mathrm{d}x_2 = 0$
for all $\tau, x_1$. -/
theorem VelocityField.meanZero_coord0 (v : VelocityField 2) (τ x₁ : UnitAddCircle) :
    ∫ x₂ : UnitAddCircle, v.val 0 (τ, ![x₁, x₂]) = 0 := by
  have hint : ∀ x₁' : UnitAddCircle,
      ∫ x₂ : UnitAddCircle, v.val 0 (τ, ![x₁', x₂]) =
        ∫ x₂ : UnitAddCircle, v.val 0 (τ, ![x₁, x₂]) := fun x₁' ↦ by
    refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ v.indepCoord 0 τ _ _ ?_)
    intro j hj
    fin_cases j <;> simp_all
  have hpi : ∫ x : UnitAddTorus (Fin 2), v.val 0 (τ, x) =
      ∫ x₁' : UnitAddCircle, ∫ x₂ : UnitAddCircle, v.val 0 (τ, ![x₁', x₂]) := by
    have hcont : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        v.val 0 (τ, ![p.1, p.2])) :=
      (v.smooth 0).continuous.comp (continuous_const.prodMk
        (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd]))
    have hfub : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
        v.val 0 (τ, ![p.1, p.2])) (volume.prod volume) :=
      hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have heq := (MeasureTheory.integral_prod _ hfub).symm
    let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
      MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
    have hcomp := (hmp.integral_comp'
      (g := fun p : UnitAddCircle × UnitAddCircle ↦ v.val 0 (τ, ![p.1, p.2]))).symm
    rw [Measure.volume_eq_prod] at hcomp
    rw [← heq] at hcomp
    rw [hcomp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    congr 2; ext j; fin_cases j <;> rfl
  have hm0 : ∫ x : UnitAddTorus (Fin 2), v.val 0 (τ, x) = 0 := v.meanZero 0 τ
  simpa only [hint, integral_const, probReal_univ, one_smul] using hpi.symm.trans hm0

/-- In $d = 2$, `v.meanZero` implies $\int_{\mathbb{T}} v_2(\tau, x_1, x_2) \, \mathrm{d}x_1 = 0$
for all $\tau, x_2$. -/
theorem VelocityField.meanZero_coord1 (v : VelocityField 2) (τ x₂ : UnitAddCircle) :
    ∫ x₁ : UnitAddCircle, v.val 1 (τ, ![x₁, x₂]) = 0 := by
  have hint : ∀ x₂' : UnitAddCircle,
      ∫ x₁ : UnitAddCircle, v.val 1 (τ, ![x₁, x₂']) =
        ∫ x₁ : UnitAddCircle, v.val 1 (τ, ![x₁, x₂]) := fun x₂' ↦ by
    refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ v.indepCoord 1 τ _ _ ?_)
    intro j hj
    fin_cases j <;> simp_all
  have hpi : ∫ x : UnitAddTorus (Fin 2), v.val 1 (τ, x) =
      ∫ x₂' : UnitAddCircle, ∫ x₁ : UnitAddCircle, v.val 1 (τ, ![x₁, x₂']) := by
    have hcont : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        v.val 1 (τ, ![p.1, p.2])) :=
      (v.smooth 1).continuous.comp (continuous_const.prodMk
        (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd]))
    have hfub : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
        v.val 1 (τ, ![p.1, p.2])) (volume.prod volume) :=
      hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have heq := (MeasureTheory.integral_prod_symm _ hfub).symm
    let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
      MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
    have hcomp := (hmp.integral_comp'
      (g := fun p : UnitAddCircle × UnitAddCircle ↦ v.val 1 (τ, ![p.1, p.2]))).symm
    rw [Measure.volume_eq_prod] at hcomp
    rw [← heq] at hcomp
    rw [hcomp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    congr 2; ext j; fin_cases j <;> rfl
  have hm0 : ∫ x : UnitAddTorus (Fin 2), v.val 1 (τ, x) = 0 := v.meanZero 1 τ
  simpa only [hint, integral_const, probReal_univ, one_smul] using hpi.symm.trans hm0

/-- Construct a 2D coordinate-decoupled mean-zero velocity field from a smooth separable
Hamiltonian $H(\tau, x_1, x_2) = H_1(\tau, x_1) + H_2(\tau, x_2)$ via
$v_1 = -\partial_{x_2} H_2$ and $v_2 = \partial_{x_1} H_1$. -/
def VelocityField.ofSeparableHamiltonian (H₁ H₂ : UnitAddCircle × UnitAddCircle → ℝ)
    (hH₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ H₁ ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)))
    (hH₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ H₂ ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))) :
    VelocityField 2 where
  val
    | 0 => fun (τ, x) ↦ -deriv (fun s : ℝ ↦ H₂ (τ, x 1 + (s : UnitAddCircle))) 0
    | 1 => fun (τ, x) ↦ deriv (fun s : ℝ ↦ H₁ (τ, x 0 + (s : UnitAddCircle))) 0
  smooth i := by
    rw [isSmoothSpaceTime_iff]
    simp only [spaceTimeLift_apply]
    fin_cases i
    · have hfn : (fun p : ℝ × (Fin 2 → ℝ) ↦
          -deriv (fun s : ℝ ↦ H₂ ((p.1 : UnitAddCircle), (p.2 1 : UnitAddCircle) +
            (s : UnitAddCircle))) 0) =
          fun p : ℝ × (Fin 2 → ℝ) ↦
            -(fderiv ℝ (fun q : ℝ × ℝ ↦ H₂ ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle)))
              (p.1, p.2 1) (0, 1)) := by
        ext p
        have hd : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 1 + s)) (0, 1) 0 :=
          (hasDerivAt_const 0 p.1).prodMk ((hasDerivAt_id 0).const_add (p.2 1))
        have hcomp :=
          ((hH₂.differentiable (by decide) (p.1, p.2 1 + 0)).hasFDerivAt).comp_hasDerivAt
            (0 : ℝ) hd
        simp only [add_zero] at hcomp
        have heq : (fun s : ℝ ↦ H₂ ((p.1 : UnitAddCircle), (p.2 1 : UnitAddCircle) +
            (s : UnitAddCircle))) =
            (fun q : ℝ × ℝ ↦ H₂ ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle))) ∘
              fun s : ℝ ↦ (p.1, p.2 1 + s) := by
          ext s; simp [QuotientAddGroup.mk_add]
        rw [heq, hcomp.deriv]
      rw [hfn]
      have hfderiv : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
          fderiv ℝ (fun r : ℝ × ℝ ↦ H₂ ((r.1 : UnitAddCircle), (r.2 : UnitAddCircle))) q
            (0, 1)) :=
        ((hH₂.fderiv_right (by decide : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const)
      exact (hfderiv.comp (contDiff_fst.prodMk
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd))).neg
    · have hfn : (fun p : ℝ × (Fin 2 → ℝ) ↦
          deriv (fun s : ℝ ↦ H₁ ((p.1 : UnitAddCircle), (p.2 0 : UnitAddCircle) +
            (s : UnitAddCircle))) 0) =
          fun p : ℝ × (Fin 2 → ℝ) ↦
            fderiv ℝ (fun q : ℝ × ℝ ↦ H₁ ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle)))
              (p.1, p.2 0) (0, 1) := by
        ext p
        have hd : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 0 + s)) (0, 1) 0 :=
          (hasDerivAt_const 0 p.1).prodMk ((hasDerivAt_id 0).const_add (p.2 0))
        have hcomp :=
          ((hH₁.differentiable (by decide) (p.1, p.2 0 + 0)).hasFDerivAt).comp_hasDerivAt
            (0 : ℝ) hd
        simp only [add_zero] at hcomp
        have heq : (fun s : ℝ ↦ H₁ ((p.1 : UnitAddCircle), (p.2 0 : UnitAddCircle) +
            (s : UnitAddCircle))) =
            (fun q : ℝ × ℝ ↦ H₁ ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle))) ∘
              fun s : ℝ ↦ (p.1, p.2 0 + s) := by
          ext s; simp [QuotientAddGroup.mk_add]
        rw [heq, hcomp.deriv]
      rw [hfn]
      have hfderiv : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
          fderiv ℝ (fun r : ℝ × ℝ ↦ H₁ ((r.1 : UnitAddCircle), (r.2 : UnitAddCircle))) q
            (0, 1)) :=
        ((hH₁.fderiv_right (by decide : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const)
      exact hfderiv.comp (contDiff_fst.prodMk
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd))
  indepCoord i τ x y hxy := by
    fin_cases i
    · have hx : x 1 = y 1 := hxy 1 (by decide)
      simp [hx]
    · have hx : x 0 = y 0 := hxy 0 (by decide)
      simp [hx]
  meanZero i τ := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
    have hper_cont {H : UnitAddCircle × UnitAddCircle → ℝ}
        (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ H ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))) :
        Continuous (fun z : UnitAddCircle ↦
          deriv (fun s : ℝ ↦ H ((t : UnitAddCircle), z + (s : UnitAddCircle))) 0) := by
      have hquot : Topology.IsQuotientMap (fun u : ℝ ↦ (u : UnitAddCircle)) :=
        QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
      rw [hquot.continuous_iff]
      have hfn : (fun u : ℝ ↦ deriv (fun s : ℝ ↦ H ((t : UnitAddCircle), (u : UnitAddCircle) +
          (s : UnitAddCircle))) 0) =
          fun u : ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ H ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle)))
            (t, u) (0, 1) := by
        ext u
        have hd : HasDerivAt (fun s : ℝ ↦ (t, u + s)) (0, 1) 0 :=
          (hasDerivAt_const 0 t).prodMk ((hasDerivAt_id 0).const_add u)
        have hcomp :=
          ((hH.differentiable (by decide) (t, u + 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd
        simp only [add_zero] at hcomp
        have heq : (fun s : ℝ ↦ H ((t : UnitAddCircle), (u : UnitAddCircle) +
            (s : UnitAddCircle))) =
            (fun q : ℝ × ℝ ↦ H ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle))) ∘
              fun s : ℝ ↦ (t, u + s) := by
          ext s; simp [QuotientAddGroup.mk_add]
        rw [heq, hcomp.deriv]
      change Continuous fun u : ℝ ↦
        deriv (fun s : ℝ ↦ H ((t : UnitAddCircle), (u : UnitAddCircle) + (s : UnitAddCircle))) 0
      rw [hfn]
      have hfderiv : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
          fderiv ℝ (fun r : ℝ × ℝ ↦ H ((r.1 : UnitAddCircle), (r.2 : UnitAddCircle))) q
            (0, 1)) :=
        ((hH.fderiv_right (by decide : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const)
      exact (hfderiv.comp (contDiff_const.prodMk contDiff_id)).continuous
    have hper_int {H : UnitAddCircle × UnitAddCircle → ℝ}
        (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ H ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))) :
        ∫ z : UnitAddCircle, deriv (fun s : ℝ ↦ H ((t : UnitAddCircle), z + (s : UnitAddCircle))) 0
          = 0 := by
      let g : ℝ → ℝ := fun u ↦ H ((t : UnitAddCircle), (u : UnitAddCircle))
      have hg_cd : ContDiff ℝ ∞ g := hH.comp (contDiff_const.prodMk contDiff_id)
      have hg_deriv (u : ℝ) : deriv g u =
          deriv (fun s : ℝ ↦ H ((t : UnitAddCircle), (u : UnitAddCircle) + (s : UnitAddCircle)))
            0 := by
        have hcomp : (fun s : ℝ ↦ g (u + s)) =
            fun s : ℝ ↦ H ((t : UnitAddCircle), (u : UnitAddCircle) + (s : UnitAddCircle)) := by
          ext s; simp [g, QuotientAddGroup.mk_add]
        rw [← hcomp, deriv_comp_const_add g u 0, add_zero]
      rw [← UnitAddCircle.intervalIntegral_preimage 0]
      have hcongr : ∫ u in (0 : ℝ)..0 + 1,
          deriv (fun s : ℝ ↦ H ((t : UnitAddCircle), (u : UnitAddCircle) + (s : UnitAddCircle))) 0 =
          ∫ u in (0 : ℝ)..1, deriv g u := by
        rw [zero_add]
        exact intervalIntegral.integral_congr fun u _ ↦ (hg_deriv u).symm
      rw [hcongr, intervalIntegral.integral_deriv_eq_sub
        (fun u _ ↦ hg_cd.differentiable (by decide) u)
        ((hg_cd.continuous_deriv (by decide)).intervalIntegrable 0 1)]
      have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
      simp [g, h1]
    let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
      MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
    fin_cases i
    · have hc2 : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
          -deriv (fun s : ℝ ↦ H₂ ((t : UnitAddCircle), p.2 + (s : UnitAddCircle))) 0) :=
        ((hper_cont hH₂).comp continuous_snd).neg
      have hint : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
          -deriv (fun s : ℝ ↦ H₂ ((t : UnitAddCircle), p.2 + (s : UnitAddCircle))) 0)
          (volume.prod volume) :=
        hc2.integrable_of_hasCompactSupport (.of_compactSpace _)
      have heq : (∫ x : UnitAddTorus (Fin 2),
          -deriv (fun s : ℝ ↦ H₂ ((t : UnitAddCircle), x 1 + (s : UnitAddCircle))) 0) =
          ∫ p : UnitAddCircle × UnitAddCircle,
            -deriv (fun s : ℝ ↦ H₂ ((t : UnitAddCircle), p.2 + (s : UnitAddCircle))) 0 := by
        simpa only [e, MeasurableEquiv.piFinTwo_apply] using hmp.integral_comp'
          (g := fun p : UnitAddCircle × UnitAddCircle ↦
            -deriv (fun s : ℝ ↦ H₂ ((t : UnitAddCircle), p.2 + (s : UnitAddCircle))) 0)
      rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint]
      simp [MeasureTheory.integral_neg, hper_int hH₂]
    · have hc1 : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
          deriv (fun s : ℝ ↦ H₁ ((t : UnitAddCircle), p.1 + (s : UnitAddCircle))) 0) :=
        (hper_cont hH₁).comp continuous_fst
      have hint : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
          deriv (fun s : ℝ ↦ H₁ ((t : UnitAddCircle), p.1 + (s : UnitAddCircle))) 0)
          (volume.prod volume) :=
        hc1.integrable_of_hasCompactSupport (.of_compactSpace _)
      have heq : (∫ x : UnitAddTorus (Fin 2),
          deriv (fun s : ℝ ↦ H₁ ((t : UnitAddCircle), x 0 + (s : UnitAddCircle))) 0) =
          ∫ p : UnitAddCircle × UnitAddCircle,
            deriv (fun s : ℝ ↦ H₁ ((t : UnitAddCircle), p.1 + (s : UnitAddCircle))) 0 := by
        simpa only [e, MeasurableEquiv.piFinTwo_apply] using hmp.integral_comp'
          (g := fun p : UnitAddCircle × UnitAddCircle ↦
            deriv (fun s : ℝ ↦ H₁ ((t : UnitAddCircle), p.1 + (s : UnitAddCircle))) 0)
      rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint]
      simp [hper_int hH₁]

/-- Backward Kolmogorov operator $\mathcal{L} u = \partial_\tau u + \mathbf{v} \cdot
\nabla_{\mathbf{x}} u + \frac{\sigma^2}{2} \Delta_{\mathbf{x}} u$. -/
def kolmogorovOp {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) : ℝ :=
  partialTau f p + (∑ i : Fin d, v.val i p * partialSpace i f p) +
    (σ ^ 2 / 2) * laplacianSpace f p

/-- Definitional unfolding of `kolmogorovOp`. -/
theorem kolmogorovOp_def {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ) :
    kolmogorovOp v σ = fun f p ↦
      partialTau f p + (∑ i : Fin d, v.val i p * partialSpace i f p) +
        (σ ^ 2 / 2) * laplacianSpace f p :=
  by rfl

/-- Pointwise evaluation of `kolmogorovOp`. -/
@[simp] theorem kolmogorovOp_apply {d : ℕ} (v : GeneralVelocityField d) (σ : ℝ)
    (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) :
    kolmogorovOp v σ f p =
      partialTau f p + (∑ i : Fin d, v.val i p * partialSpace i f p) +
        (σ ^ 2 / 2) * laplacianSpace f p :=
  by rfl

/-- Splitting generator $\mathcal{L}_1 = \partial_\tau$. -/
def splitOp1 {d : ℕ} (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) : ℝ :=
  partialTau f p

/-- Definitional unfolding of `splitOp1`. -/
theorem splitOp1_def {d : ℕ} (f : SpaceTimeTorus d → ℝ) :
    splitOp1 f = partialTau f := by rfl

/-- Pointwise evaluation of `splitOp1`. -/
@[simp] theorem splitOp1_apply {d : ℕ} (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) :
    splitOp1 f p = partialTau f p := by rfl

/-- Splitting generator $\mathcal{L}_2 = v_1 \partial_{x_1}$ in 2D. -/
def splitOp2 (v : VelocityField 2) (f : SpaceTimeTorus 2 → ℝ) (p : SpaceTimeTorus 2) : ℝ :=
  v.val 0 p * partialSpace 0 f p

/-- Definitional unfolding of `splitOp2`. -/
theorem splitOp2_def (v : VelocityField 2) (f : SpaceTimeTorus 2 → ℝ) :
    splitOp2 v f = fun p ↦ v.val 0 p * partialSpace 0 f p := by rfl

/-- Pointwise evaluation of `splitOp2`. -/
@[simp] theorem splitOp2_apply (v : VelocityField 2) (f : SpaceTimeTorus 2 → ℝ)
    (p : SpaceTimeTorus 2) :
    splitOp2 v f p = v.val 0 p * partialSpace 0 f p := by rfl

/-- Splitting generator $\mathcal{L}_3 = v_2 \partial_{x_2}$ in 2D. -/
def splitOp3 (v : VelocityField 2) (f : SpaceTimeTorus 2 → ℝ) (p : SpaceTimeTorus 2) : ℝ :=
  v.val 1 p * partialSpace 1 f p

/-- Definitional unfolding of `splitOp3`. -/
theorem splitOp3_def (v : VelocityField 2) (f : SpaceTimeTorus 2 → ℝ) :
    splitOp3 v f = fun p ↦ v.val 1 p * partialSpace 1 f p := by rfl

/-- Pointwise evaluation of `splitOp3`. -/
@[simp] theorem splitOp3_apply (v : VelocityField 2) (f : SpaceTimeTorus 2 → ℝ)
    (p : SpaceTimeTorus 2) :
    splitOp3 v f p = v.val 1 p * partialSpace 1 f p := by rfl

/-- Splitting generator $\mathcal{L}_4 = \frac{\sigma^2}{2} \Delta_{\mathbf{x}}$. -/
def splitOp4 {d : ℕ} (σ : ℝ) (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) : ℝ :=
  (σ ^ 2 / 2) * laplacianSpace f p

/-- Definitional unfolding of `splitOp4`. -/
theorem splitOp4_def {d : ℕ} (σ : ℝ) (f : SpaceTimeTorus d → ℝ) :
    splitOp4 σ f = fun p ↦ (σ ^ 2 / 2) * laplacianSpace f p := by rfl

/-- Pointwise evaluation of `splitOp4`. -/
@[simp] theorem splitOp4_apply {d : ℕ} (σ : ℝ) (f : SpaceTimeTorus d → ℝ) (p : SpaceTimeTorus d) :
    splitOp4 σ f p = (σ ^ 2 / 2) * laplacianSpace f p := by rfl

/-- In 2D, $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2 + \mathcal{L}_3 + \mathcal{L}_4$. -/
theorem kolmogorovOp_eq_sum_splitOps (v : VelocityField 2) (σ : ℝ)
    (f : SpaceTimeTorus 2 → ℝ) (p : SpaceTimeTorus 2) :
    kolmogorovOp v.toGeneralVelocityField σ f p =
      splitOp1 f p + splitOp2 v f p + splitOp3 v f p + splitOp4 σ f p := by
  rw [kolmogorovOp_apply v.toGeneralVelocityField]
  simp only [VelocityField.toGeneralVelocityField, Fin.sum_univ_two, splitOp1_apply,
    splitOp2_apply v, splitOp3_apply v, splitOp4_apply]
  ring

/-- Eulerian effective diffusivity matrix `(8)`:
$D^E_{ij} = \frac{\sigma^2}{2} \delta_{ij} + \int_{\mathbb{T} \times \mathbb{T}^d}
v_i(p) \chi_j(p)\,dp$. -/
def eulerDiffusivity {d : ℕ} (v : GeneralVelocityField d)
    (χ : Fin d → SpaceTimeTorus d → ℝ) (σ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then σ ^ 2 / 2 else 0) + ∫ p : SpaceTimeTorus d, v.val i p * χ j p

/-- Definitional unfolding of `eulerDiffusivity`. -/
theorem eulerDiffusivity_def {d : ℕ} (v : GeneralVelocityField d)
    (χ : Fin d → SpaceTimeTorus d → ℝ) (σ : ℝ) :
    eulerDiffusivity v χ σ = Matrix.of fun i j ↦
      (if i = j then σ ^ 2 / 2 else 0) + ∫ p : SpaceTimeTorus d, v.val i p * χ j p :=
  by rfl

/-- Entrywise evaluation of `eulerDiffusivity`. -/
@[simp] theorem eulerDiffusivity_apply {d : ℕ} (v : GeneralVelocityField d)
    (χ : Fin d → SpaceTimeTorus d → ℝ) (σ : ℝ) (i j : Fin d) :
    eulerDiffusivity v χ σ i j =
      (if i = j then σ ^ 2 / 2 else 0) + ∫ p : SpaceTimeTorus d, v.val i p * χ j p := by
  rw [eulerDiffusivity_def v, Matrix.of_apply]

/-- Symmetrized gradient representation of Eulerian effective diffusivity (corrected form of
`(10)` with $D_0 = \sigma^2 / 2$):
$D^{E,\mathrm{sym}}_{ij} = D_0 \delta_{ij} + D_0 \int_{\mathbb{T} \times \mathbb{T}^d}
\nabla_{\mathbf{x}} \chi_i(p) \cdot \nabla_{\mathbf{x}} \chi_j(p)\,dp$. -/
def eulerDiffusivitySym {d : ℕ} (χ : Fin d → SpaceTimeTorus d → ℝ) (σ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then σ ^ 2 / 2 else 0) +
      (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
        ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p

/-- Definitional unfolding of `eulerDiffusivitySym`. -/
theorem eulerDiffusivitySym_def {d : ℕ} (χ : Fin d → SpaceTimeTorus d → ℝ) (σ : ℝ) :
    eulerDiffusivitySym χ σ = Matrix.of fun i j ↦
      (if i = j then σ ^ 2 / 2 else 0) +
        (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
          ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p := by
  rfl

/-- Entrywise evaluation of `eulerDiffusivitySym`. -/
@[simp] theorem eulerDiffusivitySym_apply {d : ℕ} (χ : Fin d → SpaceTimeTorus d → ℝ) (σ : ℝ)
    (i j : Fin d) :
    eulerDiffusivitySym χ σ i j =
      (if i = j then σ ^ 2 / 2 else 0) +
        (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d,
          ∑ k : Fin d, partialSpace k (χ i) p * partialSpace k (χ j) p := by
  rw [eulerDiffusivitySym_def, Matrix.of_apply]

end DifferentialAndVelocity

end Papers.arxiv_2106_00953
