module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danylo Malyuta, Yue Yu, Purnanand Elango, and Behçet Açıkmeşe, "Advances in Trajectory Optimization
for Space Vehicle Control", arXiv:2108.02335v2, https://arxiv.org/abs/2108.02335v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Extrema

/-!
# General Optimal Control, Homotopy, Convex OCP, SCP/PTR, and MPC (`arXiv:2108.02335`)

Lean 4 formalization of Sections 1, 2.1, 2.3, 2.4, 2.5 (mixed continuous-binary control split),
and 2.6 of Malyuta, Yu, Elango, and Açıkmeşe, *Advances in Trajectory Optimization for Space Vehicle
Control* (`arXiv:2108.02335v2`), over canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Sec 1**: `Optimization.IsOptSolution`, `Optimization.isExampleMipSet`,
  `Optimization.isExampleNlpSet`, `Optimization.example_mip_iff_example_nlp`,
  `Optimization.not_convex_exampleMipSet`, `Optimization.exampleMipSet_witnesses`.
- **Sec 2.1**: `Dynamics.continuousOCPCost`, `Dynamics.IsContinuousOCPFeasible`,
  `Dynamics.IsContinuousOCPOptimal`, `Dynamics.hybridControlSet`, `Dynamics.hybridControlEquiv`,
  `Dynamics.IsHybridOCPFeasible`, `Dynamics.doubleIntegrator_continuousOCPOptimal_witness`.
- **Sec 2.1.1**: `Optimization.linearHomotopy`, `Optimization.newtonHomotopy`,
  `Optimization.fixedPointHomotopy`, `Optimization.linear_newtonHomotopy_zero_curve`,
  `Optimization.homotopy_escape_to_infinity_witness`,
  `Optimization.homotopy_nonunique_at_one_witness`.
- **Sec 2.3**: `Optimization.convex_iff_forall_segment_iff`, `Optimization.convexOn_iff_segment`,
  `Optimization.isDiscreteConvexOCPFeasible`, `Optimization.discreteConvexOCPFeasibleSet`,
  `Optimization.discreteConvexOCPObjective`, `Optimization.convex_discreteConvexOCPFeasibleSet`,
  `Optimization.isMinOn_discreteConvexOCP_of_isLocalMinOn`,
  `Optimization.ltvDoubleIntegrator_convexOCP_witness`.
- **Sec 2.4**: `Optimization.linearizedConstraint`, `Optimization.isLinearizedConstraint`,
  `Optimization.ptrObjective`, `Optimization.isPtrSubproblemFeasible`, `Optimization.isPtrStopped`,
  `Optimization.ptrVirtualControlPenalty_eq_zero_iff`,
  `Optimization.ptr_zero_tolerance_fixed_point`,
  `Optimization.ptr_subproblem_and_fixed_point_witness`.
- **Sec 2.6**: `Optimization.ltvRollout`, `Optimization.mpcQuadCost`,
  `Optimization.mpcControlCost`, `Optimization.isMpcControlFeasible`,
  `Optimization.isMpcOptimalControl`, `Optimization.convexOn_mpcControlCost`,
  `Optimization.strictConvexOn_mpcControlCost`, `Optimization.eq_of_isMinOn_mpcControlCost`,
  `Optimization.mpcControlCost_eq_lqrFiniteCost`,
  `Optimization.mpcControlCost_eq_lqrOptimalControl_iff`,
  `Optimization.mpc_doubleIntegrator_uniqueness_witness`.

All declarations are placed inside `namespace Papers.arxiv_2108_02335`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2108_02335

/-! ### Section 1: General Optimization Formulation and MICP/NLP Overlap -/

namespace Optimization
open _root_.Optimization
section GeneralOptimization

/-- Optimal solution predicate for minimizing `J : E → ℝ` over feasible set `C : Set E`. -/
def IsOptSolution {E : Type*} (J : E → ℝ) (C : Set E) (x : E) : Prop := x ∈ C ∧ IsMinOn J C x
lemma isOptSolution_def {E : Type*} (J : E → ℝ) (C : Set E) (x : E) :
    IsOptSolution J C x = (x ∈ C ∧ IsMinOn J C x) := by rfl
@[simp, grind =] lemma isOptSolution_iff {E : Type*} {J : E → ℝ} {C : Set E} {x : E} :
    IsOptSolution J C x ↔ x ∈ C ∧ IsMinOn J C x := Iff.rfl

/-- Any local minimizer of a convex objective `J` on a convex set `C` is globally optimal. -/
theorem isOptSolution_of_isLocalMinOn_of_convexOn {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {J : E → ℝ} {C : Set E} {x : E} (hx : x ∈ C) (hloc : IsLocalMinOn J C x)
    (hJ : ConvexOn ℝ C J) : IsOptSolution J C x :=
  ⟨hx, IsMinOn.of_isLocalMinOn_of_convexOn hx hloc hJ⟩

/-- Mixed-integer feasible constraint `{0} ∪ {x ∈ ℝ | x ≥ 1}`. -/
def isExampleMipSet (x : ℝ) : Prop := x = 0 ∨ 1 ≤ x
lemma isExampleMipSet_def (x : ℝ) : isExampleMipSet x = (x = 0 ∨ 1 ≤ x) := by rfl
@[simp, grind =] lemma isExampleMipSet_iff (x : ℝ) : isExampleMipSet x ↔ x = 0 ∨ 1 ≤ x := Iff.rfl

/-- Equivalent continuous nonlinear programming constraint `0 ≤ x * (x - 1) ∧ 0 ≤ x`. -/
def isExampleNlpSet (x : ℝ) : Prop := 0 ≤ x * (x - 1) ∧ 0 ≤ x
lemma isExampleNlpSet_def (x : ℝ) : isExampleNlpSet x = (0 ≤ x * (x - 1) ∧ 0 ≤ x) := by rfl
@[simp, grind =] lemma isExampleNlpSet_iff (x : ℝ) :
    isExampleNlpSet x ↔ 0 ≤ x * (x - 1) ∧ 0 ≤ x := Iff.rfl

/-- Exact equivalence between `x ∈ {0} ∪ [1, ∞)` and `x * (x - 1) ≥ 0 ∧ x ≥ 0`. -/
theorem example_mip_iff_example_nlp (x : ℝ) : isExampleMipSet x ↔ isExampleNlpSet x := by
  rw [isExampleMipSet_iff, isExampleNlpSet_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hx)
    · norm_num
    · exact ⟨mul_nonneg (by linarith) (by linarith), by linarith⟩
  · rintro ⟨hprod, hx0⟩
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (by linarith [nonneg_of_mul_nonneg_right hprod hpos])

/-- Nonconvexity of `{x : ℝ | isExampleMipSet x}`. -/
theorem not_convex_exampleMipSet : ¬ Convex ℝ {x : ℝ | isExampleMipSet x} := by
  intro hconv
  have hmid := hconv (Or.inl rfl : (0 : ℝ) ∈ {x : ℝ | isExampleMipSet x})
    (Or.inr le_rfl : (1 : ℝ) ∈ {x : ℝ | isExampleMipSet x})
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Set.mem_ofPred_eq, smul_eq_mul, isExampleMipSet_iff] at hmid; norm_num at hmid

/-- Nonconvexity of `{x : ℝ | isExampleNlpSet x}`. -/
theorem not_convex_exampleNlpSet : ¬ Convex ℝ {x : ℝ | isExampleNlpSet x} := by
  have heq : {x : ℝ | isExampleNlpSet x} = {x : ℝ | isExampleMipSet x} := by
    ext x; exact (example_mip_iff_example_nlp x).symm
  rw [heq]; exact not_convex_exampleMipSet

/-- Concrete feasible (`0`, `1`, `2`) and infeasible (`1/2`, `-1`) witnesses for
`isExampleMipSet` and `isExampleNlpSet`. -/
theorem exampleMipSet_witnesses :
    (isExampleMipSet 0 ∧ isExampleNlpSet 0) ∧ (isExampleMipSet 1 ∧ isExampleNlpSet 1) ∧
    (isExampleMipSet 2 ∧ isExampleNlpSet 2) ∧
    (¬ isExampleMipSet (1 / 2) ∧ ¬ isExampleNlpSet (1 / 2) ∧ (0 : ℝ) ≤ (1 / 2 : ℝ)) ∧
    (¬ isExampleMipSet (-1) ∧ ¬ isExampleNlpSet (-1) ∧
      (0 : ℝ) ≤ (-1 : ℝ) * ((-1 : ℝ) - 1)) := by
  simp only [isExampleMipSet_iff, isExampleNlpSet_iff]; norm_num

end GeneralOptimization
end Optimization

/-! ### Section 2.1: Continuous-Time Bolza OCP and Mixed Continuous-Binary Controls -/

namespace Dynamics
open _root_.Dynamics
section ContinuousOCP
section Defs
variable {nx nu ng nb : ℕ}
  (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → EuclideanSpace ℝ (Fin nx))
  (L : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
  (Lf : EuclideanSpace ℝ (Fin nx) → ℝ → ℝ)
  (g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → (Fin ng → ℝ))
  (b : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ → (Fin nb → ℝ))

/-- Continuous-time Bolza cost `Lf (x tf) tf + ∫ t in 0..tf, L (x t) (u t) t`. -/
noncomputable def continuousOCPCost (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  bolzaCost (fun t y v ↦ L y v t) (fun y ↦ Lf y tf) 0 tf x u
lemma continuousOCPCost_def (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    continuousOCPCost L Lf tf x u = bolzaCost (fun t y v ↦ L y v t) (fun y ↦ Lf y tf) 0 tf x u := by
  rfl
@[simp, grind =] lemma continuousOCPCost_apply (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    continuousOCPCost L Lf tf x u = (∫ t in (0 : ℝ)..tf, L (x t) (u t) t) + Lf (x tf) tf := by
  rw [continuousOCPCost_def, bolzaCost_apply]

/-- Feasibility predicate for the continuous-time Bolza OCP on `EuclideanSpace ℝ (Fin nx)` /
`EuclideanSpace ℝ (Fin nu)`, reusing `Dynamics.IsPiecewiseAdmissibleProcess`. -/
def IsContinuousOCPFeasible (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  0 ≤ tf ∧ IsPiecewiseAdmissibleProcess (fun t y v ↦ f y v t) (fun t y v ↦ L y v t)
      Set.univ 0 tf (x 0) x u ∧
    (∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (u t) t j ≤ 0) ∧ b (x 0) (x tf) tf = 0
lemma isContinuousOCPFeasible_def (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    IsContinuousOCPFeasible f L g b tf x u =
      (0 ≤ tf ∧ IsPiecewiseAdmissibleProcess (fun t y v ↦ f y v t) (fun t y v ↦ L y v t)
        Set.univ 0 tf (x 0) x u ∧ (∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (u t) t j ≤ 0) ∧
        b (x 0) (x tf) tf = 0) := by rfl

/-- Global optimality predicate for the continuous-time Bolza OCP. -/
def IsContinuousOCPOptimal (tfStar : ℝ) (xStar : ℝ → EuclideanSpace ℝ (Fin nx))
    (uStar : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  IsContinuousOCPFeasible f L g b tfStar xStar uStar ∧
    ∀ tf x u, IsContinuousOCPFeasible f L g b tf x u →
      continuousOCPCost L Lf tfStar xStar uStar ≤ continuousOCPCost L Lf tf x u
lemma isContinuousOCPOptimal_def (tfStar : ℝ) (xStar : ℝ → EuclideanSpace ℝ (Fin nx))
    (uStar : ℝ → EuclideanSpace ℝ (Fin nu)) :
    IsContinuousOCPOptimal f L Lf g b tfStar xStar uStar =
      (IsContinuousOCPFeasible f L g b tfStar xStar uStar ∧
        ∀ tf x u, IsContinuousOCPFeasible f L g b tf x u →
          continuousOCPCost L Lf tfStar xStar uStar ≤ continuousOCPCost L Lf tf x u) := by rfl
end Defs

section Iffs
variable {nx nu ng nb : ℕ}
  {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → EuclideanSpace ℝ (Fin nx)}
  {L : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
  {Lf : EuclideanSpace ℝ (Fin nx) → ℝ → ℝ}
  {g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → (Fin ng → ℝ)}
  {b : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ → (Fin nb → ℝ)}

@[simp, grind =] lemma isContinuousOCPFeasible_iff {tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} :
    IsContinuousOCPFeasible f L g b tf x u ↔
      0 ≤ tf ∧ IsPiecewiseAdmissibleProcess (fun t y v ↦ f y v t) (fun t y v ↦ L y v t)
        Set.univ 0 tf (x 0) x u ∧ (∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (u t) t j ≤ 0) ∧
        b (x 0) (x tf) tf = 0 := Iff.rfl

@[simp, grind =] lemma isContinuousOCPOptimal_iff {tfStar : ℝ}
    {xStar : ℝ → EuclideanSpace ℝ (Fin nx)} {uStar : ℝ → EuclideanSpace ℝ (Fin nu)} :
    IsContinuousOCPOptimal f L Lf g b tfStar xStar uStar ↔
      IsContinuousOCPFeasible f L g b tfStar xStar uStar ∧
        ∀ tf x u, IsContinuousOCPFeasible f L g b tf x u →
          continuousOCPCost L Lf tfStar xStar uStar ≤ continuousOCPCost L Lf tf x u := Iff.rfl

/-- Constructor for `Dynamics.IsContinuousOCPFeasible` from everywhere-differentiable trajectories
on `[0, tf]`. -/
theorem IsContinuousOCPFeasible.of_hasDerivAt {tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} (htf : 0 ≤ tf) (hx_cont : ContinuousOn x (Set.Icc 0 tf))
    (hf_int : IntervalIntegrable (fun t ↦ f (x t) (u t) t) volume 0 tf)
    (hL_int : IntervalIntegrable (fun t ↦ L (x t) (u t) t) volume 0 tf)
    (hderiv : ∀ t ∈ Set.Icc 0 tf, HasDerivAt x (f (x t) (u t) t) t)
    (hg : ∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (u t) t j ≤ 0)
    (hb : b (x 0) (x tf) tf = 0) : IsContinuousOCPFeasible f L g b tf x u :=
  isContinuousOCPFeasible_iff.mpr ⟨htf, isPiecewiseAdmissibleProcess_iff.mpr
    ⟨rfl, hx_cont, fun _ _ ↦ Set.mem_univ _, hf_int, hL_int, ∅,
      fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht.1)⟩, hg, hb⟩
end Iffs
end ContinuousOCP

section HybridOCP

/-- Mixed continuous-binary control constraint set `{(v, ζ) | ∀ i, Optimization.IsBinary (ζ i)}`.
-/
def hybridControlSet (nc nz : ℕ) : Set (EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ)) :=
  {p | ∀ i : Fin nz, Optimization.IsBinary (p.2 i)}
lemma hybridControlSet_def (nc nz : ℕ) :
    hybridControlSet nc nz = {p | ∀ i : Fin nz, Optimization.IsBinary (p.2 i)} := by rfl
@[simp, grind =] lemma mem_hybridControlSet_iff {nc nz : ℕ}
    {p : EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ)} :
    p ∈ hybridControlSet nc nz ↔ ∀ i : Fin nz, Optimization.IsBinary (p.2 i) := Iff.rfl

/-- Nonconvexity of `hybridControlSet nc nz` whenever `0 < nz`. -/
theorem not_convex_hybridControlSet (nc nz : ℕ) (hnz : 0 < nz) :
    ¬ Convex ℝ (hybridControlSet nc nz) := by
  intro hconv
  have hp0 : ((0 : EuclideanSpace ℝ (Fin nc)), (0 : Fin nz → ℝ)) ∈ hybridControlSet nc nz :=
    fun _ ↦ Optimization.isBinary_zero
  have hp1 : ((0 : EuclideanSpace ℝ (Fin nc)), fun _ : Fin nz ↦ (1 : ℝ)) ∈
      hybridControlSet nc nz := fun _ ↦ Optimization.isBinary_one
  have h0 := (mem_hybridControlSet_iff.mp (hconv hp0 hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ⟨0, hnz⟩
  rw [Optimization.isBinary_iff] at h0
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h0; norm_num at h0

/-- Equivalence identifying `(v, ζ)` in `EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ)` with
`EuclideanSpace ℝ (Fin (nc + nz))`. -/
def hybridControlEquiv (nc nz : ℕ) :
    (EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ)) ≃ EuclideanSpace ℝ (Fin (nc + nz)) where
  toFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2)
  invFun u := (WithLp.toLp 2 (fun i : Fin nc ↦ u.ofLp (Fin.castAdd nz i)),
    fun i : Fin nz ↦ u.ofLp (Fin.natAdd nc i))
  left_inv p := by ext k <;> simp
  right_inv u := by ext k; refine Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp) k
@[simp, grind =] lemma hybridControlEquiv_apply (nc nz : ℕ)
    (p : EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ)) :
    hybridControlEquiv nc nz p = WithLp.toLp 2 (Fin.append p.1.ofLp p.2) := by rfl
@[simp, grind =] lemma hybridControlEquiv_symm_apply (nc nz : ℕ)
    (u : EuclideanSpace ℝ (Fin (nc + nz))) :
    (hybridControlEquiv nc nz).symm u =
      (WithLp.toLp 2 (fun i : Fin nc ↦ u.ofLp (Fin.castAdd nz i)),
       fun i : Fin nz ↦ u.ofLp (Fin.natAdd nc i)) := by rfl

section
variable {nx nc nz ng nb : ℕ}
  (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin nx))
  (L : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ → ℝ)
  (g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ → (Fin ng → ℝ))
  (b : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ → (Fin nb → ℝ))

/-- Feasibility predicate for a hybrid mixed continuous-binary continuous-time OCP. -/
def IsHybridOCPFeasible (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v : ℝ → EuclideanSpace ℝ (Fin nc)) (ζ : ℝ → (Fin nz → ℝ)) : Prop :=
  0 ≤ tf ∧ IsPiecewiseAdmissibleProcess (fun t y p ↦ f y p t) (fun t y p ↦ L y p t)
      (hybridControlSet nc nz) 0 tf (x 0) x (fun t ↦ (v t, ζ t)) ∧
    (∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (v t, ζ t) t j ≤ 0) ∧ b (x 0) (x tf) tf = 0
lemma isHybridOCPFeasible_def (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v : ℝ → EuclideanSpace ℝ (Fin nc)) (ζ : ℝ → (Fin nz → ℝ)) :
    IsHybridOCPFeasible f L g b tf x v ζ =
      (0 ≤ tf ∧ IsPiecewiseAdmissibleProcess (fun t y p ↦ f y p t) (fun t y p ↦ L y p t)
        (hybridControlSet nc nz) 0 tf (x 0) x (fun t ↦ (v t, ζ t)) ∧
        (∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (v t, ζ t) t j ≤ 0) ∧
        b (x 0) (x tf) tf = 0) := by rfl
end

@[simp, grind =] lemma isHybridOCPFeasible_iff {nx nc nz ng nb : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin nx)}
    {L : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ → (Fin ng → ℝ)}
    {b : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ → (Fin nb → ℝ)}
    {tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {v : ℝ → EuclideanSpace ℝ (Fin nc)} {ζ : ℝ → (Fin nz → ℝ)} :
    IsHybridOCPFeasible f L g b tf x v ζ ↔
      0 ≤ tf ∧ IsPiecewiseAdmissibleProcess (fun t y p ↦ f y p t) (fun t y p ↦ L y p t)
        (hybridControlSet nc nz) 0 tf (x 0) x (fun t ↦ (v t, ζ t)) ∧
        (∀ t ∈ Set.Icc 0 tf, ∀ j : Fin ng, g (x t) (v t, ζ t) t j ≤ 0) ∧
        b (x 0) (x tf) tf = 0 := Iff.rfl

/-- Exact bridge between a hybrid continuous-binary OCP and a continuous-time OCP on
`EuclideanSpace ℝ (Fin (nc + nz))` with appended binary polynomial inequalities. -/
theorem isHybridOCPFeasible_iff_isContinuousOCPFeasible {nx nc nz ng nb : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin nx))
    (L : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nc) × (Fin nz → ℝ) → ℝ → (Fin ng → ℝ))
    (b : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ → (Fin nb → ℝ))
    (tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v : ℝ → EuclideanSpace ℝ (Fin nc)) (ζ : ℝ → (Fin nz → ℝ)) :
    IsHybridOCPFeasible f L g b tf x v ζ ↔
      IsContinuousOCPFeasible (fun y u t ↦ f y ((hybridControlEquiv nc nz).symm u) t)
        (fun y u t ↦ L y ((hybridControlEquiv nc nz).symm u) t)
        (fun y u t ↦ Fin.append (g y ((hybridControlEquiv nc nz).symm u) t)
          (Fin.append
            (fun i : Fin nz ↦ u.ofLp (Fin.natAdd nc i) * (u.ofLp (Fin.natAdd nc i) - 1))
            (fun i : Fin nz ↦ -(u.ofLp (Fin.natAdd nc i) * (u.ofLp (Fin.natAdd nc i) - 1)))))
        b tf x (fun t ↦ hybridControlEquiv nc nz (v t, ζ t)) := by
  have hsymm : ∀ t, (hybridControlEquiv nc nz).symm (hybridControlEquiv nc nz (v t, ζ t)) =
      (v t, ζ t) := fun t ↦ (hybridControlEquiv nc nz).left_inv (v t, ζ t)
  rw [isHybridOCPFeasible_iff, isContinuousOCPFeasible_iff, isPiecewiseAdmissibleProcess_iff,
    isPiecewiseAdmissibleProcess_iff]
  simp_rw [hsymm, mem_hybridControlSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨htf, ⟨hx0, hcont, hbin, hfint, hLint, hderiv⟩, hg, hb⟩
    refine ⟨htf, ⟨hx0, hcont, fun _ _ ↦ Set.mem_univ _, hfint, hLint, hderiv⟩, fun t ht k ↦ ?_, hb⟩
    refine Fin.addCases (fun j ↦ by simpa only [Fin.append_left] using hg t ht j)
      (fun j ↦ ?_) k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;>
    · simp only [Fin.append_right, Fin.append_left, hybridControlEquiv_apply, WithLp.ofLp_toLp]
      rcases (Optimization.isBinary_iff _).mp (hbin t ht i) with h0 | h1 <;> simp [*]
  · rintro ⟨htf, ⟨hx0, hcont, _, hfint, hLint, hderiv⟩, hgapp, hb⟩
    refine ⟨htf, ⟨hx0, hcont, fun t ht i ↦ ?_, hfint, hLint, hderiv⟩, fun t ht j ↦ ?_, hb⟩
    · have h1 := hgapp t ht (Fin.natAdd ng (Fin.castAdd nz i))
      have h2 := hgapp t ht (Fin.natAdd ng (Fin.natAdd nz i))
      simp only [Fin.append_right, Fin.append_left, hybridControlEquiv_apply,
        WithLp.ofLp_toLp] at h1 h2
      have hmul : ζ t i * (ζ t i - 1) = 0 := by linarith
      rw [Optimization.isBinary_iff]; exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
    · simpa only [Fin.append_left] using hgapp t ht (Fin.castAdd (nz + nz) j)

/-- Concrete non-vacuous `ℝ^2` double-integrator continuous-time optimal control witness on
`tf = 1`: minimizing `∫ t in 0..tf, (u t 0)^2` with `|u₀| ≤ 1`, `x(0) = 0`, `x(1) = ![1/2, 1]`. -/
theorem doubleIntegrator_continuousOCPOptimal_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ →
        EuclideanSpace ℝ (Fin 2) :=
      fun x u _ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x.ofLp 1 else u.ofLp 0)
    let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun _ u _ ↦ (u.ofLp 0) ^ 2
    let Lf : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → (Fin 2 → ℝ) :=
      fun _ u _ j ↦ if j = 0 then u.ofLp 0 - 1 else -u.ofLp 0 - 1
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → (Fin 5 → ℝ) :=
      fun x0 xtf tf ↦ ![x0.ofLp 0, x0.ofLp 1, xtf.ofLp 0 - 1 / 2, xtf.ofLp 1 - 1, tf - 1]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    let xStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t ^ 2 / 2) • e0 + t • e1
    let uStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    IsContinuousOCPOptimal f L Lf g b 1 xStar uStar ∧ continuousOCPCost L Lf 1 xStar uStar = 1 := by
  intro f L Lf g b e0 e1 xStar uStar
  have hf_eq : ∀ t : ℝ, f (xStar t) (uStar t) t = t • e0 + (1 : ℝ) • e1 := fun t ↦ by
    ext i; fin_cases i <;> simp [f, xStar, uStar, e0, e1]
  have hxStar_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt xStar (f (xStar t) (uStar t) t) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert HasDerivAt.div_const (hasDerivAt_pow 2 t) 2 using 1; ring
    rw [hf_eq t]
    exact (h0.smul_const e0).add ((hasDerivAt_id t).smul_const e1)
  have hf_int_star : IntervalIntegrable (fun t ↦ f (xStar t) (uStar t) t) volume 0 1 := by
    simp_rw [hf_eq]
    exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  have hfeasStar : IsContinuousOCPFeasible f L g b 1 xStar uStar := by
    refine IsContinuousOCPFeasible.of_hasDerivAt zero_le_one (Continuous.continuousOn (by fun_prop))
      hf_int_star (by simp [L, uStar]) hxStar_deriv
      (fun t _ j ↦ by fin_cases j <;> simp [g, uStar]) ?_
    ext i; fin_cases i <;> simp [b, xStar, e0, e1]
  have hcostStar : continuousOCPCost L Lf 1 xStar uStar = 1 := by
    simp [continuousOCPCost_apply, L, Lf, uStar]
  refine ⟨⟨hfeasStar, fun tf x u hfeas ↦ ?_⟩, hcostStar⟩
  rw [hcostStar]
  obtain ⟨htf, hadm, _, hb⟩ := isContinuousOCPFeasible_iff.mp hfeas
  obtain ⟨_, hx_cont, _, hf_int, hL_int, F, hdx⟩ := isPiecewiseAdmissibleProcess_iff.mp hadm
  have htf_eq : tf = 1 := by
    have h4 := congrFun hb 4; simp only [b] at h4; change tf - 1 = 0 at h4; linarith
  subst htf_eq
  have hx0_1 : (x 0).ofLp 1 = 0 := by simpa [b] using congrFun hb 1
  have hx1_1 : (x 1).ofLp 1 = 1 := by
    have h3 := congrFun hb 3; simp only [b] at h3; change (x 1).ofLp 1 - 1 = 0 at h3; linarith
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hu_int : IntervalIntegrable (fun t ↦ (u t).ofLp 0) volume 0 1 :=
    ⟨proj1.integrable_comp hf_int.1, proj1.integrable_comp hf_int.2⟩
  have hint_f : ∫ t in (0 : ℝ)..1, f (x t) (u t) t = x 1 - x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      (by simpa using hx_cont) (fun t ht ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht; exact hdx t ht) hf_int
  have hint_u : (∫ t in (0 : ℝ)..1, (u t).ofLp 0) = 1 := by
    have hcomm := proj1.intervalIntegral_comp_comm hf_int
    change (∫ t in (0 : ℝ)..1, (u t).ofLp 0) = proj1 (∫ t in (0 : ℝ)..1, f (x t) (u t) t) at hcomm
    rw [hcomm, hint_f, map_sub]; change (x 1).ofLp 1 - (x 0).ofLp 1 = 1; rw [hx1_1, hx0_1, sub_zero]
  have hsq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ((u t).ofLp 0 - 1) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hsq_expand : (fun t ↦ ((u t).ofLp 0 - 1) ^ 2) =
      fun t ↦ ((u t).ofLp 0 ^ 2 - 2 * (u t).ofLp 0) + 1 := by ext t; ring
  have h2u_int : IntervalIntegrable (fun t ↦ 2 * (u t).ofLp 0) volume 0 1 := hu_int.const_mul 2
  rw [hsq_expand, intervalIntegral.integral_add (hL_int.sub h2u_int) intervalIntegrable_const,
    intervalIntegral.integral_sub hL_int h2u_int, intervalIntegral.integral_const_mul,
    hint_u, intervalIntegral.integral_const, smul_eq_mul] at hsq_nonneg
  dsimp only [L] at hsq_nonneg; simp only [continuousOCPCost_apply, L, Lf, add_zero]; linarith

end HybridOCP
end Dynamics

/-! ### Section 2.1.1: Root-Finding Homotopy Methods and Failure Phenomena -/

namespace Optimization
open _root_.Optimization
section Homotopy

/-- Linear homotopy `Γ(y, κ) = κ • F(y) + (1 - κ) • G(y)`. -/
def linearHomotopy {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : E → E) (y : E) (κ : ℝ) : E := κ • F y + (1 - κ) • G y
lemma linearHomotopy_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F G : E → E) (y : E) (κ : ℝ) :
    linearHomotopy F G y κ = κ • F y + (1 - κ) • G y := by rfl
@[simp, grind =] lemma linearHomotopy_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : E → E) (y : E) (κ : ℝ) : linearHomotopy F G y κ = κ • F y + (1 - κ) • G y := by rfl

/-- Newton homotopy auxiliary map `G(y) = F(y) - F(y₀)`. -/
def newtonHomotopy {E : Type*} [AddCommGroup E] (F : E → E) (y₀ y : E) : E := F y - F y₀
lemma newtonHomotopy_def {E : Type*} [AddCommGroup E] (F : E → E) (y₀ y : E) :
    newtonHomotopy F y₀ y = F y - F y₀ := by rfl
@[simp, grind =] lemma newtonHomotopy_apply {E : Type*} [AddCommGroup E] (F : E → E) (y₀ y : E) :
    newtonHomotopy F y₀ y = F y - F y₀ := by rfl

/-- Fixed-point homotopy auxiliary map `G(y) = y - y₀`. -/
def fixedPointHomotopy {E : Type*} [AddCommGroup E] (y₀ y : E) : E := y - y₀
lemma fixedPointHomotopy_def {E : Type*} [AddCommGroup E] (y₀ y : E) :
    fixedPointHomotopy y₀ y = y - y₀ := by rfl
@[simp, grind =] lemma fixedPointHomotopy_apply {E : Type*} [AddCommGroup E] (y₀ y : E) :
    fixedPointHomotopy y₀ y = y - y₀ := by rfl

theorem linearHomotopy_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : E → E) (y : E) : linearHomotopy F G y 0 = G y := by simp [linearHomotopy]
theorem linearHomotopy_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : E → E) (y : E) : linearHomotopy F G y 1 = F y := by simp [linearHomotopy]
theorem newtonHomotopy_self {E : Type*} [AddCommGroup E] (F : E → E) (y₀ : E) :
    newtonHomotopy F y₀ y₀ = 0 := by simp [newtonHomotopy]
theorem fixedPointHomotopy_self {E : Type*} [AddCommGroup E] (y₀ : E) :
    fixedPointHomotopy y₀ y₀ = 0 := by simp [fixedPointHomotopy]

/-- Closed-form continuous zero curve `γ(κ) = (1 - κ) • y₀ + κ • (A⁻¹ *ᵥ b)` for invertible
linear `F(y) = A *ᵥ y - b` under Newton homotopy. -/
theorem linear_newtonHomotopy_zero_curve {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (b y₀ : n → ℝ) :
    let F : (n → ℝ) → (n → ℝ) := fun y ↦ A *ᵥ y - b
    let γ : ℝ → (n → ℝ) := fun κ ↦ (1 - κ) • y₀ + κ • (A⁻¹ *ᵥ b)
    Continuous γ ∧ ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = y₀ ∧ γ 1 = A⁻¹ *ᵥ b ∧ F (γ 1) = 0 ∧
      ∀ (κ : ℝ) (y : n → ℝ), linearHomotopy F (newtonHomotopy F y₀) y κ = 0 ↔ y = γ κ := by
  intro F γ
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ1 : γ 1 = A⁻¹ *ᵥ b := by simp [γ]
  refine ⟨hcont, hcont.continuousOn, by simp [γ], hγ1,
    by rw [hγ1]; simp [F, mulVec_mulVec, hmul_inv], fun κ y ↦ ?_⟩
  have hlin : linearHomotopy F (newtonHomotopy F y₀) y κ =
      A *ᵥ y - ((1 - κ) • (A *ᵥ y₀) + κ • b) := by
    simp only [linearHomotopy_apply, newtonHomotopy_apply, F]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hAγ : A *ᵥ γ κ = (1 - κ) • (A *ᵥ y₀) + κ • b := by
    dsimp only [γ]; rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hmul_inv, one_mulVec]
  rw [hlin, sub_eq_zero, ← hAγ]
  exact ⟨fun h ↦ by simpa [mulVec_mulVec, hinv_mul] using congrArg (A⁻¹ *ᵥ ·) h, fun h ↦ by rw [h]⟩

/-- Homotopy failure witness (a): `F(x) = -x`, `G(x) = x - 1` has no zero at `κ = 1/2` while
`(1 - κ) / (1 - 2 * κ) → +∞` as `κ → (1/2)⁻`. -/
theorem homotopy_escape_to_infinity_witness :
    let F : ℝ → ℝ := fun x ↦ -x; let G : ℝ → ℝ := fun x ↦ x - 1
    G 1 = 0 ∧ F 0 = 0 ∧
      (∀ κ : ℝ, κ ≠ 1 / 2 → ∀ x : ℝ, linearHomotopy F G x κ = 0 ↔ x = (1 - κ) / (1 - 2 * κ)) ∧
      (¬ ∃ x : ℝ, linearHomotopy F G x (1 / 2) = 0) ∧
      Tendsto (fun κ : ℝ ↦ (1 - κ) / (1 - 2 * κ)) (𝓝[<] (1 / 2)) atTop := by
  intro F G
  refine ⟨by norm_num [G], by norm_num [F], fun κ hκ x ↦ ?_, ?_, ?_⟩
  · have hne : 1 - 2 * κ ≠ 0 := fun h ↦ hκ (by linarith)
    have heq : linearHomotopy F G x κ = (1 - 2 * κ) * x - (1 - κ) := by
      simp only [linearHomotopy_apply, F, G, smul_eq_mul]; ring
    rw [heq, sub_eq_zero]
    exact ⟨fun h ↦ eq_div_of_mul_eq hne (by linarith), fun h ↦ by rw [h]; field_simp [hne]⟩
  · rintro ⟨x, hx⟩; simp only [linearHomotopy_apply, F, G, smul_eq_mul] at hx; linarith
  · have h1 : Tendsto (fun κ : ℝ ↦ 1 - κ) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      have hc : Continuous (fun κ : ℝ ↦ 1 - κ) := continuous_const.sub continuous_id
      convert (hc.tendsto (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds; norm_num
    have h2 : Tendsto (fun κ : ℝ ↦ (1 - 2 * κ)⁻¹) (𝓝[<] (1 / 2 : ℝ)) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : Continuous (fun κ : ℝ ↦ 1 - 2 * κ) :=
          continuous_const.sub (continuous_const.mul continuous_id)
        convert (hc.tendsto (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds; norm_num
      · filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ < 1 / 2); change 0 < 1 - 2 * κ; linarith
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) h1 h2

/-- Homotopy failure witness (b): non-uniqueness at `κ = 1` for `F(x) = x ^ 2 - 1`. -/
theorem homotopy_nonunique_at_one_witness :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 - 1; let G : ℝ → ℝ := fun x ↦ x - 2
    G 2 = 0 ∧ (1 : ℝ) ≠ -1 ∧ linearHomotopy F G 1 1 = 0 ∧ linearHomotopy F G (-1) 1 = 0 := by
  intro F G
  exact ⟨by norm_num [G], by norm_num, by rw [linearHomotopy_one]; norm_num [F],
    by rw [linearHomotopy_one]; norm_num [F]⟩

end Homotopy

/-! ### Section 2.3: Convexity Characterizations and Discrete Convex Optimal Control -/

section ConvexOCP

/-- Segment characterization of set convexity. -/
theorem convex_iff_forall_segment_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} :
    Convex ℝ C ↔
      ∀ x y : E, (x ∈ C ∧ y ∈ C ↔ ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ • x + (1 - θ) • y ∈ C) := by
  rw [convex_iff_add_mem]
  refine ⟨fun h x y ↦ ⟨fun ⟨hx, hy⟩ θ hθ ↦ h hx hy hθ.1 (sub_nonneg.mpr hθ.2)
      (add_sub_cancel θ 1), fun hseg ↦ ⟨by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩,
      by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩⟩⟩,
    fun h x hx y hy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]; exact ((h x y).mp ⟨hx, hy⟩) a ⟨ha, by linarith⟩

/-- Segment characterization of `ConvexOn ℝ C f` for a real-valued function `f : E → ℝ`. -/
theorem convexOn_iff_segment {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {f : E → ℝ} :
    ConvexOn ℝ C f ↔ Convex ℝ C ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      f (θ • x + (1 - θ) • y) ≤ θ * f x + (1 - θ) * f y := by
  refine ⟨fun ⟨hC, hf⟩ ↦ ⟨hC, fun x hx y hy θ hθ ↦ by
      simpa [smul_eq_mul] using hf hx hy hθ.1 (sub_nonneg.mpr hθ.2) (add_sub_cancel θ 1)⟩,
    fun ⟨hC, hf⟩ ↦ ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; simpa [smul_eq_mul] using hf hx hy a ⟨ha, by linarith⟩

/-- Global segment characterization of `ConvexOn ℝ Set.univ f`. -/
theorem convexOn_univ_iff_segment {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} :
    ConvexOn ℝ Set.univ f ↔
      ∀ x y : E, ∀ θ ∈ Set.Icc (0 : ℝ) 1, f (θ • x + (1 - θ) • y) ≤ θ * f x + (1 - θ) * f y := by
  rw [convexOn_iff_segment]
  exact ⟨fun h x y θ hθ ↦ h.2 (Set.mem_univ x) (Set.mem_univ y) θ hθ,
    fun h ↦ ⟨convex_univ, fun x _ y _ θ hθ ↦ h x y θ hθ⟩⟩

section Defs
variable {N nx nu ng nb : ℕ}
  (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
  (d : Fin N → Fin nx → ℝ) (g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
  (B1 B2 : Matrix (Fin nb) (Fin nx) ℝ) (b0 : Fin nb → ℝ)

/-- Feasibility predicate for the discrete-time finite-horizon convex OCP. -/
def isDiscreteConvexOCPFeasible (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) : Prop :=
  (∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ∧
    (∀ k : Fin N, ∀ j : Fin ng, g k (X k.castSucc) (U k) j ≤ 0) ∧
    B1 *ᵥ X 0 + B2 *ᵥ X (Fin.last N) = b0
lemma isDiscreteConvexOCPFeasible_def (X : Fin (N + 1) → Fin nx → ℝ)
    (U : Fin N → Fin nu → ℝ) : isDiscreteConvexOCPFeasible A B d g B1 B2 b0 X U =
      ((∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ∧
        (∀ k : Fin N, ∀ j : Fin ng, g k (X k.castSucc) (U k) j ≤ 0) ∧
        B1 *ᵥ X 0 + B2 *ᵥ X (Fin.last N) = b0) := by rfl

/-- Feasible trajectory set `{(X, U) | isDiscreteConvexOCPFeasible ... X U}`. -/
def discreteConvexOCPFeasibleSet : Set ((Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)) :=
  {p | isDiscreteConvexOCPFeasible A B d g B1 B2 b0 p.1 p.2}
lemma discreteConvexOCPFeasibleSet_def :
    discreteConvexOCPFeasibleSet A B d g B1 B2 b0 =
      {p | isDiscreteConvexOCPFeasible A B d g B1 B2 b0 p.1 p.2} := by rfl

/-- Objective functional `J X U tf` of the discrete-time convex OCP for a fixed horizon `tf`. -/
def discreteConvexOCPObjective (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ)
    (tf : ℝ) (p : (Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)) : ℝ := J p.1 p.2 tf
lemma discreteConvexOCPObjective_def
    (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ)
    (tf : ℝ) (p : (Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)) :
    discreteConvexOCPObjective J tf p = J p.1 p.2 tf := by rfl
@[simp, grind =] lemma discreteConvexOCPObjective_apply
    (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ)
    (tf : ℝ) (p : (Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)) :
    discreteConvexOCPObjective J tf p = J p.1 p.2 tf := by rfl
end Defs

section Thms
variable {N nx nu ng nb : ℕ}
  {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
  {d : Fin N → Fin nx → ℝ} {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
  {B1 B2 : Matrix (Fin nb) (Fin nx) ℝ} {b0 : Fin nb → ℝ}

@[simp, grind =] lemma isDiscreteConvexOCPFeasible_iff {X : Fin (N + 1) → Fin nx → ℝ}
    {U : Fin N → Fin nu → ℝ} :
    isDiscreteConvexOCPFeasible A B d g B1 B2 b0 X U ↔
      (∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ∧
        (∀ k : Fin N, ∀ j : Fin ng, g k (X k.castSucc) (U k) j ≤ 0) ∧
        B1 *ᵥ X 0 + B2 *ᵥ X (Fin.last N) = b0 := Iff.rfl

@[simp, grind =] lemma mem_discreteConvexOCPFeasibleSet_iff
    {p : (Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)} :
    p ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0 ↔
      isDiscreteConvexOCPFeasible A B d g B1 B2 b0 p.1 p.2 := Iff.rfl

/-- Convexity of the discrete OCP feasible set when every `(x, u) ↦ g k x u j` is convex on
`Set.univ`. -/
theorem convex_discreteConvexOCPFeasibleSet
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (d : Fin N → Fin nx → ℝ) {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    (hg : ∀ k : Fin N, ∀ j : Fin ng,
      ConvexOn ℝ Set.univ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ g k q.1 q.2 j))
    (B1 B2 : Matrix (Fin nb) (Fin nx) ℝ) (b0 : Fin nb → ℝ) :
    Convex ℝ (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_discreteConvexOCPFeasibleSet_iff, isDiscreteConvexOCPFeasible_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hdyn₁, hg₁, hbc₁⟩; rcases hp₂ with ⟨hdyn₂, hg₂, hbc₂⟩
  refine ⟨fun k ↦ ?_, fun k j ↦ ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, hdyn₁ k, hdyn₂ k, mulVec_add, mulVec_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd : (a + b) * d k i = d k i := by rw [hab, one_mul]
    linarith
  · have hconv := (hg k j).2 (Set.mem_univ (p₁.1 k.castSucc, p₁.2 k))
      (Set.mem_univ (p₂.1 k.castSucc, p₂.2 k)) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
    exact hconv.trans (by nlinarith [hg₁ k j, hg₂ k j])
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]
    calc a • (B1 *ᵥ p₁.1 0) + b • (B1 *ᵥ p₂.1 0) +
          (a • (B2 *ᵥ p₁.1 (Fin.last N)) + b • (B2 *ᵥ p₂.1 (Fin.last N)))
          = a • (B1 *ᵥ p₁.1 0 + B2 *ᵥ p₁.1 (Fin.last N)) +
            b • (B1 *ᵥ p₂.1 0 + B2 *ᵥ p₂.1 (Fin.last N)) := by module
      _ = b0 := by rw [hbc₁, hbc₂, ← add_smul, hab, one_smul]

/-- Any local minimizer of `discreteConvexOCPObjective J tf` on a convex feasible set is globally
optimal. -/
theorem isMinOn_discreteConvexOCP_of_isLocalMinOn
    {J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ} {tf : ℝ}
    {pStar : (Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)}
    (hpStar : pStar ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0)
    (hloc : IsLocalMinOn (discreteConvexOCPObjective J tf)
      (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) pStar)
    (hJ : ConvexOn ℝ (discreteConvexOCPFeasibleSet A B d g B1 B2 b0)
      (discreteConvexOCPObjective J tf)) :
    IsMinOn (discreteConvexOCPObjective J tf)
      (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) pStar :=
  IsMinOn.of_isLocalMinOn_of_convexOn hpStar hloc hJ

/-- Local-to-global optimality for the discrete convex OCP from componentwise path convexity and
global convexity of `J`. -/
theorem isMinOn_discreteConvexOCP_of_convexOn_univ
    (hg : ∀ k : Fin N, ∀ j : Fin ng,
      ConvexOn ℝ Set.univ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ g k q.1 q.2 j))
    {J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ} {tf : ℝ}
    {pStar : (Fin (N + 1) → Fin nx → ℝ) × (Fin N → Fin nu → ℝ)}
    (hpStar : pStar ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0)
    (hloc : IsLocalMinOn (discreteConvexOCPObjective J tf)
      (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) pStar)
    (hJ : ConvexOn ℝ Set.univ (discreteConvexOCPObjective J tf)) :
    IsMinOn (discreteConvexOCPObjective J tf)
      (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) pStar :=
  isMinOn_discreteConvexOCP_of_isLocalMinOn hpStar hloc
    (hJ.subset (Set.subset_univ _) (convex_discreteConvexOCPFeasibleSet A B d hg B1 B2 b0))
end Thms

/-- Concrete `N = 2` LTV double-integrator convex OCP witness: `A 0 ≠ A 1`, `B 0 ≠ B 1`, convex
feasible set, optimal `(X*, U*)` with cost `1`, and suboptimal `(XAlt, UAlt)` with cost `2`. -/
theorem ltvDoubleIntegrator_convexOCP_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then (k : ℝ) + 1 else 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦
      Matrix.of fun i _ ↦ if i = 1 then (k : ℝ) + 1 else 0
    let d : Fin 2 → Fin 2 → ℝ := 0
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun _ _ u j ↦ if j = 0 then u 0 - 1 else -u 0 - 1
    let B1 : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
    let B2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else 0
    let b0 : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 0
    let J : (Fin 3 → Fin 2 → ℝ) → (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ :=
      fun _ U _ ↦ (U 0 0) ^ 2 + (U 1 0) ^ 2
    let XStar : Fin 3 → Fin 2 → ℝ := fun k i ↦
      if k = 0 then 0 else if k = 1 then (if i = 0 then 0 else 1) else (if i = 0 then 2 else 1)
    let UStar : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let XAlt : Fin 3 → Fin 2 → ℝ := fun k i ↦
      if k = 0 then 0 else if k = 1 then (if i = 0 then 0 else 1) else (if i = 0 then 2 else 3)
    let UAlt : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    A 0 ≠ A 1 ∧ B 0 ≠ B 1 ∧ Convex ℝ (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) ∧
      (XAlt, UAlt) ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0 ∧
      IsMinOn (discreteConvexOCPObjective J 1)
        (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) (XStar, UStar) ∧
      (XStar, UStar) ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0 ∧
      discreteConvexOCPObjective J 1 (XStar, UStar) = 1 ∧
      discreteConvexOCPObjective J 1 (XAlt, UAlt) = 2 := by
  intro A B d g B1 B2 b0 J XStar UStar XAlt UAlt
  have hg_conv : ∀ k : Fin 2, ∀ j : Fin 2,
      ConvexOn ℝ Set.univ (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ g k q.1 q.2 j) := fun k j ↦
    ⟨convex_univ, fun q₁ _ q₂ _ a b _ _ hab ↦ by fin_cases j <;> simp [g] <;> nlinarith⟩
  have hStar_feas : (XStar, UStar) ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0 := by
    refine ⟨fun k ↦ ?_, fun k j ↦ ?_, ?_⟩
    · fin_cases k <;> ext i <;> fin_cases i <;>
        simp [A, B, d, XStar, UStar, Matrix.mulVec, dotProduct]
      norm_num
    · fin_cases k <;> fin_cases j <;> simp [g, UStar]
    · ext i; fin_cases i <;> simp [B1, B2, b0, XStar, Matrix.mulVec, dotProduct]
  have hAlt_feas : (XAlt, UAlt) ∈ discreteConvexOCPFeasibleSet A B d g B1 B2 b0 := by
    refine ⟨fun k ↦ ?_, fun k j ↦ ?_, ?_⟩
    · fin_cases k <;> ext i <;> fin_cases i <;>
        simp [A, B, d, XAlt, UAlt, Matrix.mulVec, dotProduct] <;> norm_num
    · fin_cases k <;> fin_cases j <;> simp [g, UAlt]
    · ext i; fin_cases i <;> simp [B1, B2, b0, XAlt, Matrix.mulVec, dotProduct]
  have hmin : IsMinOn (discreteConvexOCPObjective J 1)
      (discreteConvexOCPFeasibleSet A B d g B1 B2 b0) (XStar, UStar) := by
    rintro ⟨X, U⟩ ⟨hdyn, _, hbc⟩
    have hx00 : X 0 0 = 0 := by
      simpa [B1, B2, b0, Matrix.mulVec, dotProduct] using congrFun hbc 0
    have hx01 : X 0 1 = 0 := by
      simpa [B1, B2, b0, Matrix.mulVec, dotProduct] using congrFun hbc 1
    have hx20 : X 2 0 = 2 := by
      simpa [B1, B2, b0, Matrix.mulVec, dotProduct] using congrFun hbc 2
    have hx10 : X 1 0 = 0 := by
      simpa [A, B, d, Matrix.mulVec, dotProduct, hx00, hx01] using congrFun (hdyn 0) 0
    have hx11 : X 1 1 = U 0 0 := by
      simpa [A, B, d, Matrix.mulVec, dotProduct, hx00, hx01] using congrFun (hdyn 0) 1
    have hx20_eq : X 2 0 = 2 * U 0 0 := by
      have h := congrFun (hdyn 1) 0
      simp [A, B, d, Matrix.mulVec, dotProduct, hx10, hx11] at h; linarith
    have hu0 : U 0 0 = 1 := by linarith
    dsimp only [Set.mem_ofPred_eq, J]
    rw [discreteConvexOCPObjective_apply, discreteConvexOCPObjective_apply]
    simp only [UStar, hu0, Fin.isValue, ↓reduceIte, one_ne_zero]
    nlinarith [sq_nonneg (U 1 0)]
  refine ⟨fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [A] at h01,
    fun h ↦ by have h10 := congrFun (congrFun h 1) 0; simp [B] at h10,
    convex_discreteConvexOCPFeasibleSet A B d hg_conv B1 B2 b0,
    hAlt_feas, hmin, hStar_feas, by simp [discreteConvexOCPObjective_apply, J, UStar],
    by simp [discreteConvexOCPObjective_apply, J, UAlt]; norm_num⟩

end ConvexOCP

/-! ### Section 2.4: Sequential Convex Programming / Penalized Trust Region (PTR) -/

section SCPAndPTR

section PtrDefs
variable {N nx nu ng nb : ℕ}

/-- First-order linearization of `g(x, u)_j` around `(xBar, uBar)` via `fderiv`. -/
noncomputable def linearizedConstraint (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
    (xBar X : Fin nx → ℝ) (uBar U : Fin nu → ℝ) (j : Fin ng) : ℝ :=
  g xBar uBar j + (fderiv ℝ (fun y ↦ g y uBar) xBar (X - xBar)) j +
    (fderiv ℝ (fun v ↦ g xBar v) uBar (U - uBar)) j
lemma linearizedConstraint_def (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
    (xBar X : Fin nx → ℝ) (uBar U : Fin nu → ℝ) (j : Fin ng) :
    linearizedConstraint g xBar X uBar U j =
      g xBar uBar j + (fderiv ℝ (fun y ↦ g y uBar) xBar (X - xBar)) j +
        (fderiv ℝ (fun v ↦ g xBar v) uBar (U - uBar)) j := by rfl
@[simp, grind =] lemma linearizedConstraint_apply
    {g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    {xBar X : Fin nx → ℝ} {uBar U : Fin nu → ℝ} {j : Fin ng} :
    linearizedConstraint g xBar X uBar U j =
      g xBar uBar j + (fderiv ℝ (fun y ↦ g y uBar) xBar (X - xBar)) j +
        (fderiv ℝ (fun v ↦ g xBar v) uBar (U - uBar)) j := by rfl
theorem linearizedConstraint_self (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
    (xBar : Fin nx → ℝ) (uBar : Fin nu → ℝ) (j : Fin ng) :
    linearizedConstraint g xBar xBar uBar uBar j = g xBar uBar j := by
  simp [linearizedConstraint_apply]

/-- Linearized path constraint with virtual buffer zone `α`. -/
def isLinearizedConstraint (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
    (xBar X : Fin nx → ℝ) (uBar U : Fin nu → ℝ) (α : Fin ng → ℝ) : Prop :=
  ∀ j : Fin ng, linearizedConstraint g xBar X uBar U j ≤ α j
lemma isLinearizedConstraint_def (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
    (xBar X : Fin nx → ℝ) (uBar U : Fin nu → ℝ) (α : Fin ng → ℝ) :
    isLinearizedConstraint g xBar X uBar U α =
      (∀ j : Fin ng, linearizedConstraint g xBar X uBar U j ≤ α j) := by rfl
@[simp, grind =] lemma isLinearizedConstraint_iff
    {g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    {xBar X : Fin nx → ℝ} {uBar U : Fin nu → ℝ} {α : Fin ng → ℝ} :
    isLinearizedConstraint g xBar X uBar U α ↔
      ∀ j : Fin ng, linearizedConstraint g xBar X uBar U j ≤ α j := Iff.rfl

/-- Penalized trust-region (PTR) objective
`J X U tf + wvc * ∑ k, ∑ j, max 0 (α k j) + wtr * ∑ k, η k`. -/
def ptrObjective (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ)
    (tf wvc wtr : ℝ) (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ)
    (α : Fin N → Fin ng → ℝ) (η : Fin N → ℝ) : ℝ :=
  J X U tf + wvc * (∑ k : Fin N, ∑ j : Fin ng, max 0 (α k j)) + wtr * ∑ k : Fin N, η k
lemma ptrObjective_def (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ)
    (tf wvc wtr : ℝ) (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ)
    (α : Fin N → Fin ng → ℝ) (η : Fin N → ℝ) :
    ptrObjective J tf wvc wtr X U α η =
      J X U tf + wvc * (∑ k : Fin N, ∑ j : Fin ng, max 0 (α k j)) + wtr * ∑ k : Fin N, η k := by rfl
@[simp, grind =] lemma ptrObjective_apply
    {J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ}
    {tf wvc wtr : ℝ} {X : Fin (N + 1) → Fin nx → ℝ} {U : Fin N → Fin nu → ℝ}
    {α : Fin N → Fin ng → ℝ} {η : Fin N → ℝ} :
    ptrObjective J tf wvc wtr X U α η =
      J X U tf + wvc * (∑ k : Fin N, ∑ j : Fin ng, max 0 (α k j)) + wtr * ∑ k : Fin N, η k := by rfl

/-- SCP/PTR stopping criterion at tolerance `ε`: `η_k ≤ ε` and `max 0 (α_{k,j}) ≤ ε`. -/
def isPtrStopped (ε : ℝ) (α : Fin N → Fin ng → ℝ) (η : Fin N → ℝ) : Prop :=
  ∀ k : Fin N, η k ≤ ε ∧ ∀ j : Fin ng, max 0 (α k j) ≤ ε
lemma isPtrStopped_def (ε : ℝ) (α : Fin N → Fin ng → ℝ) (η : Fin N → ℝ) :
    isPtrStopped ε α η = (∀ k : Fin N, η k ≤ ε ∧ ∀ j : Fin ng, max 0 (α k j) ≤ ε) := by rfl
@[simp, grind =] lemma isPtrStopped_iff {ε : ℝ} {α : Fin N → Fin ng → ℝ} {η : Fin N → ℝ} :
    isPtrStopped ε α η ↔ ∀ k : Fin N, η k ≤ ε ∧ ∀ j : Fin ng, max 0 (α k j) ≤ ε := Iff.rfl
end PtrDefs

section PtrFeas
variable {N nx nu ng nb : ℕ}
  (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
  (d : Fin N → Fin nx → ℝ) (g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
  (B1 B2 : Matrix (Fin nb) (Fin nx) ℝ) (b0 : Fin nb → ℝ)
  (Xbar : Fin (N + 1) → Fin nx → ℝ) (Ubar : Fin N → Fin nu → ℝ)

/-- Feasibility predicate for the SCP/PTR subproblem linearized around `(Xbar, Ubar)`. -/
def isPtrSubproblemFeasible (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ)
    (α : Fin N → Fin ng → ℝ) (η : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ∧
    (∀ k : Fin N, isLinearizedConstraint (g k) (Xbar k.castSucc) (X k.castSucc) (Ubar k) (U k)
      (α k)) ∧
    (∀ k : Fin N, ‖U k - Ubar k‖ ≤ η k) ∧ B1 *ᵥ X 0 + B2 *ᵥ X (Fin.last N) = b0
lemma isPtrSubproblemFeasible_def (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ)
    (α : Fin N → Fin ng → ℝ) (η : Fin N → ℝ) :
    isPtrSubproblemFeasible A B d g B1 B2 b0 Xbar Ubar X U α η =
      ((∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ∧
        (∀ k : Fin N, isLinearizedConstraint (g k) (Xbar k.castSucc) (X k.castSucc) (Ubar k) (U k)
          (α k)) ∧
        (∀ k : Fin N, ‖U k - Ubar k‖ ≤ η k) ∧ B1 *ᵥ X 0 + B2 *ᵥ X (Fin.last N) = b0) := by rfl
end PtrFeas

@[simp, grind =] lemma isPtrSubproblemFeasible_iff {N nx nu ng nb : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {d : Fin N → Fin nx → ℝ} {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    {B1 B2 : Matrix (Fin nb) (Fin nx) ℝ} {b0 : Fin nb → ℝ}
    {Xbar : Fin (N + 1) → Fin nx → ℝ} {Ubar : Fin N → Fin nu → ℝ}
    {X : Fin (N + 1) → Fin nx → ℝ} {U : Fin N → Fin nu → ℝ}
    {α : Fin N → Fin ng → ℝ} {η : Fin N → ℝ} :
    isPtrSubproblemFeasible A B d g B1 B2 b0 Xbar Ubar X U α η ↔
      (∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ∧
        (∀ k : Fin N, isLinearizedConstraint (g k) (Xbar k.castSucc) (X k.castSucc) (Ubar k) (U k)
          (α k)) ∧
        (∀ k : Fin N, ‖U k - Ubar k‖ ≤ η k) ∧ B1 *ᵥ X 0 + B2 *ᵥ X (Fin.last N) = b0 := Iff.rfl

/-- For `0 < wvc`, the virtual-control penalty term vanishes iff `∀ k j, α k j ≤ 0`. -/
theorem ptrVirtualControlPenalty_eq_zero_iff {N ng : ℕ} {wvc : ℝ} (hwvc : 0 < wvc)
    (α : Fin N → Fin ng → ℝ) :
    wvc * (∑ k : Fin N, ∑ j : Fin ng, max 0 (α k j)) = 0 ↔
      ∀ k : Fin N, ∀ j : Fin ng, α k j ≤ 0 := by
  rw [mul_eq_zero, or_iff_right hwvc.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)]
  refine ⟨fun h k j ↦ ?_, fun h k _ ↦ Finset.sum_eq_zero fun j _ ↦ max_eq_left (h k j)⟩
  exact max_eq_left_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_left _ _)).mp
    (h k (Finset.mem_univ k)) j (Finset.mem_univ j))

/-- For `0 ≤ wvc`, `0 ≤ wtr`, and `‖U k - Ubar k‖ ≤ η k`, `J X U tf ≤ ptrObjective ...`. -/
theorem ptrObjective_ge_cost_of_nonneg {N nx nu ng : ℕ}
    (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ)
    {tf wvc wtr : ℝ} (hwvc : 0 ≤ wvc) (hwtr : 0 ≤ wtr)
    (X : Fin (N + 1) → Fin nx → ℝ) (U Ubar : Fin N → Fin nu → ℝ)
    (α : Fin N → Fin ng → ℝ) {η : Fin N → ℝ} (hη : ∀ k : Fin N, ‖U k - Ubar k‖ ≤ η k) :
    J X U tf ≤ ptrObjective J tf wvc wtr X U α η := by
  rw [ptrObjective_apply]
  have hvc : 0 ≤ wvc * ∑ k : Fin N, ∑ j : Fin ng, max 0 (α k j) :=
    mul_nonneg hwvc (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have htr : 0 ≤ wtr * ∑ k : Fin N, η k :=
    mul_nonneg hwtr (Finset.sum_nonneg fun k _ ↦ (norm_nonneg _).trans (hη k))
  linarith

/-- Zero-tolerance fixed-point theorem (`ε = 0`): when `(X, U, α, η)` is PTR-feasible around a
dynamically consistent `(Xbar, Ubar)` with `X 0 = Xbar 0` and satisfies `isPtrStopped 0 α η`,
we have `U = Ubar`, `η = 0`, `X = Xbar`, `g k (Xbar k) (Ubar k) j ≤ 0`, exact feasibility of
`(Xbar, Ubar)`, and `ptrObjective = J Xbar Ubar tf`. -/
theorem ptr_zero_tolerance_fixed_point {N nx nu ng nb : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {d : Fin N → Fin nx → ℝ} {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    {B1 B2 : Matrix (Fin nb) (Fin nx) ℝ} {b0 : Fin nb → ℝ}
    (J : (Fin (N + 1) → Fin nx → ℝ) → (Fin N → Fin nu → ℝ) → ℝ → ℝ) (tf wvc wtr : ℝ)
    {Xbar X : Fin (N + 1) → Fin nx → ℝ} {Ubar U : Fin N → Fin nu → ℝ}
    {α : Fin N → Fin ng → ℝ} {η : Fin N → ℝ}
    (hfeas : isPtrSubproblemFeasible A B d g B1 B2 b0 Xbar Ubar X U α η)
    (hdyn_bar : ∀ k : Fin N, Xbar k.succ = A k *ᵥ Xbar k.castSucc + B k *ᵥ Ubar k + d k)
    (hx0 : X 0 = Xbar 0) (hstop : isPtrStopped 0 α η) :
    U = Ubar ∧ η = 0 ∧ X = Xbar ∧
      (∀ k : Fin N, ∀ j : Fin ng, g k (Xbar k.castSucc) (Ubar k) j ≤ 0) ∧
      isDiscreteConvexOCPFeasible A B d g B1 B2 b0 Xbar Ubar ∧
      ptrObjective J tf wvc wtr X U α η = J Xbar Ubar tf := by
  rw [isPtrSubproblemFeasible_iff] at hfeas; rw [isPtrStopped_iff] at hstop
  rcases hfeas with ⟨hdyn, hlin, htr, hbc⟩
  have hU_eq : U = Ubar := funext fun k ↦
    sub_eq_zero.mp (norm_le_zero_iff.mp ((htr k).trans (hstop k).1))
  have hη_eq : η = 0 := funext fun k ↦ le_antisymm (hstop k).1 ((norm_nonneg _).trans (htr k))
  have hX_eq : X = Xbar := funext fun k ↦ by
    induction k using Fin.induction with
    | zero => exact hx0
    | succ k ih => rw [hdyn k, hdyn_bar k, ih, hU_eq]
  have hg_feas : ∀ k : Fin N, ∀ j : Fin ng, g k (Xbar k.castSucc) (Ubar k) j ≤ 0 := fun k j ↦ by
    have hkj := hlin k j; rw [hX_eq, hU_eq, linearizedConstraint_self] at hkj
    exact hkj.trans (max_le_iff.mp ((hstop k).2 j)).2
  have hbc_bar : B1 *ᵥ Xbar 0 + B2 *ᵥ Xbar (Fin.last N) = b0 := by rwa [← hX_eq]
  have hobj_eq : ptrObjective J tf wvc wtr X U α η = J Xbar Ubar tf := by
    rw [ptrObjective_apply, hX_eq, hU_eq, hη_eq]
    have hvc0 : (∑ k : Fin N, ∑ j : Fin ng, max 0 (α k j)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
        max_eq_left (max_le_iff.mp ((hstop k).2 j)).2
    simp [hvc0]
  exact ⟨hU_eq, hη_eq, hX_eq, hg_feas, ⟨hdyn_bar, hg_feas, hbc_bar⟩, hobj_eq⟩

/-- Concrete `N = 2` steps (`3` state nodes) non-trivial SCP/PTR witness with nonconvex constraint
`1 - (u_0)^2 ≤ 0`. -/
theorem ptr_subproblem_and_fixed_point_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦
      Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let d : Fin 2 → Fin 2 → ℝ := 0
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ u _ ↦ 1 - (u 0) ^ 2
    let B1 : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
    let B2 : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else if i = 3 ∧ j = 1 then 1 else 0
    let b0 : Fin 4 → ℝ := fun i ↦ if i = 2 then 1 else 0
    let J : (Fin 3 → Fin 2 → ℝ) → (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ :=
      fun _ U _ ↦ (U 0 0) ^ 2 + (U 1 0) ^ 2
    let Xbar0 : Fin 3 → Fin 2 → ℝ := fun k i ↦
      if k = 0 then 0 else if k = 1 then (if i = 0 then 0 else 1 / 2)
      else (if i = 0 then 1 / 2 else 1)
    let Ubar0 : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let X1 : Fin 3 → Fin 2 → ℝ := fun k i ↦
      if k = 0 then 0 else if k = 1 then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 0)
    let U1 : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else -1
    let α1 : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 / 4 else 9 / 4
    let η1 : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 2 else 3 / 2
    ¬ (∀ k : Fin 2, ∀ j : Fin 1, g k (Xbar0 k.castSucc) (Ubar0 k) j ≤ 0) ∧
      isPtrSubproblemFeasible A B d g B1 B2 b0 Xbar0 Ubar0 X1 U1 α1 η1 ∧
      ¬ isPtrStopped 0 α1 η1 ∧ J X1 U1 1 < ptrObjective J 1 10 10 X1 U1 α1 η1 ∧
      isPtrSubproblemFeasible A B d g B1 B2 b0 X1 U1 X1 U1 (0 : Fin 2 → Fin 1 → ℝ)
        (0 : Fin 2 → ℝ) ∧
      isPtrStopped 0 (0 : Fin 2 → Fin 1 → ℝ) (0 : Fin 2 → ℝ) ∧
      isDiscreteConvexOCPFeasible A B d g B1 B2 b0 X1 U1 ∧
      ptrObjective J 1 10 10 X1 U1 (0 : Fin 2 → Fin 1 → ℝ) (0 : Fin 2 → ℝ) = J X1 U1 1 := by
  intro A B d g B1 B2 b0 J Xbar0 Ubar0 X1 U1 α1 η1
  have hfderiv_half : ∀ v : Fin 1 → ℝ,
      fderiv ℝ (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ 1 - (u 0) ^ 2) (fun _ ↦ 1 / 2) v =
        fun _ ↦ -(v 0) := by
    intro v
    have hproj : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) (fun _ ↦ 1 / 2) :=
      hasFDerivAt_apply 0 (fun _ ↦ 1 / 2)
    have hf0 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ (1 : ℝ) - (u 0) ^ 2)
        (-((2 * ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) (fun _ ↦ 1 / 2) := by
      convert (hasFDerivAt_const (1 : ℝ) (fun _ : Fin 1 ↦ (1 / 2 : ℝ))).sub (hproj.pow 2) using 1
      ext w; simp
    have hpi : HasFDerivAt (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ 1 - (u 0) ^ 2)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          -((2 * ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0))
        (fun _ ↦ (1 / 2 : ℝ)) := hasFDerivAt_pi.mpr fun j ↦ by fin_cases j; exact hf0
    rw [hpi.fderiv]; ext j; fin_cases j; simp
  have hdyn1 : ∀ k : Fin 2, X1 k.succ = A k *ᵥ X1 k.castSucc + B k *ᵥ U1 k + d k := fun k ↦ by
    fin_cases k <;> ext i <;> fin_cases i <;>
      simp [A, B, d, X1, U1, Matrix.mulVec, dotProduct]
  have hbc1 : B1 *ᵥ X1 0 + B2 *ᵥ X1 (Fin.last 2) = b0 := by
    ext i; fin_cases i <;> simp [B1, B2, b0, X1, Matrix.mulVec, dotProduct]
  have hlin0 : ∀ k : Fin 2, isLinearizedConstraint (g k) (Xbar0 k.castSucc) (X1 k.castSucc)
      (Ubar0 k) (U1 k) (α1 k) := by
    intro k j; fin_cases j; rw [linearizedConstraint_apply]
    have hx_const : (fun y ↦ g k y (Ubar0 k)) =
        Function.const (Fin 2 → ℝ) (fun _ : Fin 1 ↦ 1 - (Ubar0 k 0) ^ 2) := rfl
    rw [hx_const, fderiv_const]
    have hu_eq : Ubar0 k = fun _ ↦ 1 / 2 := rfl
    have hg_eq : (fun v ↦ g k (Xbar0 k.castSucc) v) =
        fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ 1 - (u 0) ^ 2 := rfl
    rw [hu_eq, hg_eq, hfderiv_half]
    fin_cases k <;> (simp [g, U1, α1]; norm_num)
  have htr0 : ∀ k : Fin 2, ‖U1 k - Ubar0 k‖ ≤ η1 k := fun k ↦ by
    have hη_nn : 0 ≤ η1 k := by
      fin_cases k
      · simp [η1]
      · simp [η1]; norm_num
    rw [pi_norm_le_iff_of_nonneg hη_nn]
    intro i; fin_cases i; fin_cases k <;> simp [U1, Ubar0, η1] <;> norm_num
  have hfeas0 : isPtrSubproblemFeasible A B d g B1 B2 b0 Xbar0 Ubar0 X1 U1 α1 η1 :=
    ⟨hdyn1, hlin0, htr0, hbc1⟩
  have hfeas1 : isPtrSubproblemFeasible A B d g B1 B2 b0 X1 U1 X1 U1 0 0 := by
    refine ⟨hdyn1, fun k j ↦ ?_, fun k ↦ by simp, hbc1⟩
    simp only [linearizedConstraint_self, Pi.zero_apply]
    fin_cases k <;> fin_cases j <;> simp [g, U1]
  have hstop1 : isPtrStopped 0 (0 : Fin 2 → Fin 1 → ℝ) (0 : Fin 2 → ℝ) := fun _ ↦ by simp
  have hfp := ptr_zero_tolerance_fixed_point J 1 10 10 hfeas1 hdyn1 rfl hstop1
  refine ⟨fun h ↦ by have h0 := h 0 0; simp [g, Ubar0] at h0; norm_num at h0,
    hfeas0, fun h ↦ by have h0 := (h 0).1; simp [η1] at h0; norm_num at h0,
    ?_, hfeas1, hstop1, hfp.2.2.2.2.1, hfp.2.2.2.2.2⟩
  rw [ptrObjective_apply]
  have hsumα : (∑ k : Fin 2, ∑ j : Fin 1, max 0 (α1 k j)) = 5 / 2 := by
    simp [α1, Fin.sum_univ_two]; norm_num
  have hsumη : (∑ k : Fin 2, η1 k) = 2 := by simp [η1, Fin.sum_univ_two]; norm_num
  rw [hsumα, hsumη]; linarith

end SCPAndPTR

/-! ### Section 2.6: Model Predictive Control (MPC) and Finite-Horizon LQR Equivalence -/

section MPC
section RolloutDefs
variable {N nx nu ng nb : ℕ}
  (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
  (d : Fin N → Fin nx → ℝ)
  (Q Qf : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
  (g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ))
  (Bf : Matrix (Fin nb) (Fin nx) ℝ) (bf : Fin nb → ℝ) (xHat : Fin nx → ℝ)

/-- Recursive auxiliary rollout on `ℕ` for LTV affine dynamics `x_{k+1} = A_k x_k + B_k u_k + d_k`.
-/
def ltvRolloutAux (U : Fin N → Fin nu → ℝ) : ℕ → Fin nx → ℝ
  | 0 => xHat
  | k + 1 => if hk : k < N then
      A ⟨k, hk⟩ *ᵥ ltvRolloutAux U k + B ⟨k, hk⟩ *ᵥ U ⟨k, hk⟩ + d ⟨k, hk⟩
    else ltvRolloutAux U k
@[simp, grind =] lemma ltvRolloutAux_eq_zero (U : Fin N → Fin nu → ℝ) :
    ltvRolloutAux A B d xHat U 0 = xHat := by rfl
lemma ltvRolloutAux_eq_succ (U : Fin N → Fin nu → ℝ) (k : ℕ) :
    ltvRolloutAux A B d xHat U (k + 1) =
      if hk : k < N then
        A ⟨k, hk⟩ *ᵥ ltvRolloutAux A B d xHat U k + B ⟨k, hk⟩ *ᵥ U ⟨k, hk⟩ + d ⟨k, hk⟩
      else ltvRolloutAux A B d xHat U k := by rfl

/-- Finite-horizon LTV state trajectory on `Fin (N + 1)` rolled out from `xHat` under `U`. -/
def ltvRollout (U : Fin N → Fin nu → ℝ) (k : Fin (N + 1)) : Fin nx → ℝ :=
  ltvRolloutAux A B d xHat U k.1
lemma ltvRollout_def (U : Fin N → Fin nu → ℝ) (k : Fin (N + 1)) :
    ltvRollout A B d xHat U k = ltvRolloutAux A B d xHat U k.1 := by rfl
@[simp, grind =] lemma ltvRollout_zero (U : Fin N → Fin nu → ℝ) :
    ltvRollout A B d xHat U 0 = xHat := by rfl
@[simp, grind =] lemma ltvRollout_succ (U : Fin N → Fin nu → ℝ) (k : Fin N) :
    ltvRollout A B d xHat U k.succ =
      A k *ᵥ ltvRollout A B d xHat U k.castSucc + B k *ᵥ U k + d k := by
  change ltvRolloutAux A B d xHat U (k.1 + 1) = _; simp [ltvRolloutAux, ltvRollout_def, k.isLt]

/-- Quadratic MPC cost `X_N ⬝ᵥ (Qf *ᵥ X_N) + ∑ k, (X_k ⬝ᵥ (Q *ᵥ X_k) + U_k ⬝ᵥ (R *ᵥ U_k))`. -/
def mpcQuadCost (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) : ℝ :=
  X (Fin.last N) ⬝ᵥ (Qf *ᵥ X (Fin.last N)) +
    ∑ k : Fin N, (X k.castSucc ⬝ᵥ (Q *ᵥ X k.castSucc) + U k ⬝ᵥ (R *ᵥ U k))
lemma mpcQuadCost_def (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) :
    mpcQuadCost Q Qf R X U = X (Fin.last N) ⬝ᵥ (Qf *ᵥ X (Fin.last N)) +
      ∑ k : Fin N, (X k.castSucc ⬝ᵥ (Q *ᵥ X k.castSucc) + U k ⬝ᵥ (R *ᵥ U k)) := by rfl
@[simp, grind =] lemma mpcQuadCost_apply (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) :
    mpcQuadCost Q Qf R X U = X (Fin.last N) ⬝ᵥ (Qf *ᵥ X (Fin.last N)) +
      ∑ k : Fin N, (X k.castSucc ⬝ᵥ (Q *ᵥ X k.castSucc) + U k ⬝ᵥ (R *ᵥ U k)) := by rfl

/-- Rolled-out MPC cost functional as a function of `U`. -/
def mpcControlCost (U : Fin N → Fin nu → ℝ) : ℝ := mpcQuadCost Q Qf R (ltvRollout A B d xHat U) U
lemma mpcControlCost_def (U : Fin N → Fin nu → ℝ) :
    mpcControlCost A B d Q Qf R xHat U = mpcQuadCost Q Qf R (ltvRollout A B d xHat U) U := by rfl
@[simp, grind =] lemma mpcControlCost_apply (U : Fin N → Fin nu → ℝ) :
    mpcControlCost A B d Q Qf R xHat U = mpcQuadCost Q Qf R (ltvRollout A B d xHat U) U := by rfl

/-- Control-space feasibility predicate for MPC (`g ≤ 0` and `Bf *ᵥ X_N = bf`). -/
def isMpcControlFeasible (U : Fin N → Fin nu → ℝ) : Prop :=
  (∀ k : Fin N, ∀ j : Fin ng, g k (ltvRollout A B d xHat U k.castSucc) (U k) j ≤ 0) ∧
    Bf *ᵥ ltvRollout A B d xHat U (Fin.last N) = bf
lemma isMpcControlFeasible_def (U : Fin N → Fin nu → ℝ) :
    isMpcControlFeasible A B d g Bf bf xHat U =
      ((∀ k : Fin N, ∀ j : Fin ng, g k (ltvRollout A B d xHat U k.castSucc) (U k) j ≤ 0) ∧
        Bf *ᵥ ltvRollout A B d xHat U (Fin.last N) = bf) := by rfl

/-- Control-space feasible set `{U | isMpcControlFeasible ... U}` for MPC. -/
def mpcFeasibleControlSet : Set (Fin N → Fin nu → ℝ) :=
  {U | isMpcControlFeasible A B d g Bf bf xHat U}
lemma mpcFeasibleControlSet_def :
    mpcFeasibleControlSet A B d g Bf bf xHat =
      {U | isMpcControlFeasible A B d g Bf bf xHat U} := by rfl

/-- Optimality predicate for the MPC control sequence problem. -/
def isMpcOptimalControl (UStar : Fin N → Fin nu → ℝ) : Prop :=
  UStar ∈ mpcFeasibleControlSet A B d g Bf bf xHat ∧
    IsMinOn (mpcControlCost A B d Q Qf R xHat) (mpcFeasibleControlSet A B d g Bf bf xHat) UStar
lemma isMpcOptimalControl_def (UStar : Fin N → Fin nu → ℝ) :
    isMpcOptimalControl A B d Q Qf R g Bf bf xHat UStar =
      (UStar ∈ mpcFeasibleControlSet A B d g Bf bf xHat ∧
        IsMinOn (mpcControlCost A B d Q Qf R xHat)
          (mpcFeasibleControlSet A B d g Bf bf xHat) UStar) := by rfl
end RolloutDefs

section RolloutIffs
variable {N nx nu ng nb : ℕ}
  {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
  {d : Fin N → Fin nx → ℝ} {Q Qf : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
  {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
  {Bf : Matrix (Fin nb) (Fin nx) ℝ} {bf : Fin nb → ℝ} {xHat : Fin nx → ℝ}

@[simp, grind =] lemma isMpcControlFeasible_iff {U : Fin N → Fin nu → ℝ} :
    isMpcControlFeasible A B d g Bf bf xHat U ↔
      (∀ k : Fin N, ∀ j : Fin ng, g k (ltvRollout A B d xHat U k.castSucc) (U k) j ≤ 0) ∧
        Bf *ᵥ ltvRollout A B d xHat U (Fin.last N) = bf := Iff.rfl

@[simp, grind =] lemma mem_mpcFeasibleControlSet_iff {U : Fin N → Fin nu → ℝ} :
    U ∈ mpcFeasibleControlSet A B d g Bf bf xHat ↔
      isMpcControlFeasible A B d g Bf bf xHat U := Iff.rfl

@[simp, grind =] lemma isMpcOptimalControl_iff {UStar : Fin N → Fin nu → ℝ} :
    isMpcOptimalControl A B d Q Qf R g Bf bf xHat UStar ↔
      UStar ∈ mpcFeasibleControlSet A B d g Bf bf xHat ∧
        IsMinOn (mpcControlCost A B d Q Qf R xHat)
          (mpcFeasibleControlSet A B d g Bf bf xHat) UStar := Iff.rfl
end RolloutIffs

private lemma dotProduct_mulVec_comm_symm {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (v w : m → ℝ) : v ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ v) := by
  calc v ⬝ᵥ (S *ᵥ w) = (v ᵥ* S) ⬝ᵥ w := dotProduct_mulVec v S w
    _ = (Sᵀ *ᵥ v) ⬝ᵥ w := by rw [← mulVec_transpose]
    _ = (S *ᵥ v) ⬝ᵥ w := by rw [hS.eq]
    _ = w ⬝ᵥ (S *ᵥ v) := dotProduct_comm _ _

private lemma quad_combo_eq {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (v₁ v₂ : m → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a • v₁ + b • v₂) ⬝ᵥ (S *ᵥ (a • v₁ + b • v₂)) =
      a * (v₁ ⬝ᵥ (S *ᵥ v₁)) + b * (v₂ ⬝ᵥ (S *ᵥ v₂)) -
        (a * b) * ((v₁ - v₂) ⬝ᵥ (S *ᵥ (v₁ - v₂))) := by
  have hb : b = 1 - a := by linarith
  subst hb
  have hsym := (dotProduct_mulVec_comm_symm hS v₁ v₂).symm
  simp_rw [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, dotProduct_add,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  ring

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.PosDef) {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv

private lemma mpcQuadCost_nonneg {N nx nu : ℕ}
    {Q Qf : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosSemidef)
    (X : Fin (N + 1) → Fin nx → ℝ) (U : Fin N → Fin nu → ℝ) : 0 ≤ mpcQuadCost Q Qf R X U := by
  rw [mpcQuadCost_apply]
  exact add_nonneg (posSemidef_quad_nonneg hQf _)
    (Finset.sum_nonneg fun k _ ↦ add_nonneg (posSemidef_quad_nonneg hQ _)
      (posSemidef_quad_nonneg hR _))

section MPCTheorems
variable {N nx nu ng nb : ℕ}
  (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
  (d : Fin N → Fin nx → ℝ)

/-- Affine combination property of `Optimization.ltvRollout` for `a + b = 1`. -/
theorem ltvRollout_affine_combo (xHat : Fin nx → ℝ) (U₁ U₂ : Fin N → Fin nu → ℝ)
    {a b : ℝ} (hab : a + b = 1) : ∀ k : Fin (N + 1),
      ltvRollout A B d xHat (a • U₁ + b • U₂) k =
        a • ltvRollout A B d xHat U₁ k + b • ltvRollout A B d xHat U₂ k := by
  intro k
  induction k using Fin.induction with
  | zero => rw [ltvRollout_zero, ltvRollout_zero, ltvRollout_zero, ← add_smul, hab, one_smul]
  | succ k ih =>
    rw [ltvRollout_succ, ltvRollout_succ, ltvRollout_succ, ih]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, smul_eq_mul]
    have hd : (a + b) * d k i = d k i := by rw [hab, one_mul]
    linarith

/-- Trajectory uniqueness for LTV dynamics on `Fin (N + 1)`. -/
theorem isLtvTrajectory_iff_eq_ltvRollout (xHat : Fin nx → ℝ) (U : Fin N → Fin nu → ℝ)
    (X : Fin (N + 1) → Fin nx → ℝ) :
    (X 0 = xHat ∧ ∀ k : Fin N, X k.succ = A k *ᵥ X k.castSucc + B k *ᵥ U k + d k) ↔
      X = ltvRollout A B d xHat U := by
  refine ⟨fun ⟨hx0, hstep⟩ ↦ funext fun k ↦ ?_, fun h ↦ ?_⟩
  · induction k using Fin.induction with
    | zero => exact hx0
    | succ k ih => rw [hstep k, ih, ltvRollout_succ]
  · subst h; exact ⟨ltvRollout_zero A B d xHat U, fun k ↦ ltvRollout_succ A B d xHat U k⟩

/-- Time-invariant homogeneous (`d = 0`) specialization of `ltvRollout`. -/
theorem ltvRollout_const_eq_controlTrajectory
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (xHat : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : Fin (N + 1)) :
    ltvRollout (fun _ ↦ A₀) (fun _ ↦ B₀) 0 xHat (fun j ↦ u j.1) k =
      Matrix.controlTrajectory A₀ B₀ xHat u k.1 := by
  induction k using Fin.induction with
  | zero => rw [ltvRollout_zero, Fin.val_zero, Matrix.controlTrajectory_zero]
  | succ k ih =>
    rw [ltvRollout_succ, Fin.val_succ, Matrix.controlTrajectory_succ, ih, Fin.val_castSucc,
      Pi.zero_apply, add_zero]

/-- Convexity of `mpcFeasibleControlSet` under convex path constraints. -/
theorem convex_mpcFeasibleControlSet {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    (hg : ∀ k : Fin N, ∀ j : Fin ng,
      ConvexOn ℝ Set.univ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ g k q.1 q.2 j))
    (Bf : Matrix (Fin nb) (Fin nx) ℝ) (bf : Fin nb → ℝ) (xHat : Fin nx → ℝ) :
    Convex ℝ (mpcFeasibleControlSet A B d g Bf bf xHat) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rw [mem_mpcFeasibleControlSet_iff, isMpcControlFeasible_iff] at hU₁ hU₂ ⊢
  refine ⟨fun k j ↦ ?_, ?_⟩
  · rw [ltvRollout_affine_combo A B d xHat U₁ U₂ hab k.castSucc]
    have hconv := (hg k j).2 (Set.mem_univ (ltvRollout A B d xHat U₁ k.castSucc, U₁ k))
      (Set.mem_univ (ltvRollout A B d xHat U₂ k.castSucc, U₂ k)) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
    exact hconv.trans (by nlinarith [hU₁.1 k j, hU₂.1 k j])
  · rw [ltvRollout_affine_combo A B d xHat U₁ U₂ hab (Fin.last N),
      mulVec_add, mulVec_smul, mulVec_smul, hU₁.2, hU₂.2, ← add_smul, hab, one_smul]

/-- Exact quadratic affine-combination curvature identity for `mpcControlCost`. -/
theorem mpcControlCost_combo_eq {Q Qf : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Q.IsSymm) (hQf : Qf.IsSymm) (hR : R.IsSymm)
    (xHat : Fin nx → ℝ) (U₁ U₂ : Fin N → Fin nu → ℝ) {a b : ℝ} (hab : a + b = 1) :
    mpcControlCost A B d Q Qf R xHat (a • U₁ + b • U₂) =
      a * mpcControlCost A B d Q Qf R xHat U₁ + b * mpcControlCost A B d Q Qf R xHat U₂ -
        (a * b) * mpcQuadCost Q Qf R
          (fun k ↦ ltvRollout A B d xHat U₁ k - ltvRollout A B d xHat U₂ k) (U₁ - U₂) := by
  let x₁ := ltvRollout A B d xHat U₁; let x₂ := ltvRollout A B d xHat U₂
  have hroll : ∀ k : Fin (N + 1),
      ltvRollout A B d xHat (a • U₁ + b • U₂) k = a • x₁ k + b • x₂ k :=
    ltvRollout_affine_combo A B d xHat U₁ U₂ hab
  simp only [mpcControlCost_apply, mpcQuadCost_apply, hroll, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply]
  rw [quad_combo_eq hQf (x₁ (Fin.last N)) (x₂ (Fin.last N)) hab]
  have hsum : (∑ k : Fin N,
      ((a • x₁ k.castSucc + b • x₂ k.castSucc) ⬝ᵥ
          (Q *ᵥ (a • x₁ k.castSucc + b • x₂ k.castSucc)) +
        (a • U₁ k + b • U₂ k) ⬝ᵥ (R *ᵥ (a • U₁ k + b • U₂ k)))) =
      ∑ k : Fin N,
        (a * (x₁ k.castSucc ⬝ᵥ (Q *ᵥ x₁ k.castSucc) + U₁ k ⬝ᵥ (R *ᵥ U₁ k)) +
          b * (x₂ k.castSucc ⬝ᵥ (Q *ᵥ x₂ k.castSucc) + U₂ k ⬝ᵥ (R *ᵥ U₂ k)) -
          (a * b) * ((x₁ k.castSucc - x₂ k.castSucc) ⬝ᵥ (Q *ᵥ (x₁ k.castSucc - x₂ k.castSucc)) +
            (U₁ k - U₂ k) ⬝ᵥ (R *ᵥ (U₁ k - U₂ k)))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [quad_combo_eq hQ (x₁ k.castSucc) (x₂ k.castSucc) hab,
        quad_combo_eq hR (U₁ k) (U₂ k) hab]; ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]; ring

/-- Convexity of `mpcControlCost` on any convex control set `C` whenever `Q`, `Qf`, `R ⪰ 0`. -/
theorem convexOn_mpcControlCost {Q Qf : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosSemidef)
    (xHat : Fin nx → ℝ) {C : Set (Fin N → Fin nu → ℝ)} (hC : Convex ℝ C) :
    ConvexOn ℝ C (mpcControlCost A B d Q Qf R xHat) := by
  refine ⟨hC, fun U₁ _ U₂ _ a b ha hb hab ↦ ?_⟩
  rw [mpcControlCost_combo_eq A B d hQ.isHermitian.isSymm hQf.isHermitian.isSymm
    hR.isHermitian.isSymm xHat U₁ U₂ hab]
  have hnn : 0 ≤ (a * b) * mpcQuadCost Q Qf R
      (fun k ↦ ltvRollout A B d xHat U₁ k - ltvRollout A B d xHat U₂ k) (U₁ - U₂) :=
    mul_nonneg (mul_nonneg ha hb) (mpcQuadCost_nonneg hQ hQf hR _ _)
  simp only [smul_eq_mul]; linarith

/-- Strict convexity of `mpcControlCost` in `(U_0, ..., U_{N-1})` on any convex set `C` whenever
`Q.PosSemidef`, `Qf.PosSemidef`, and `R.PosDef`. -/
theorem strictConvexOn_mpcControlCost
    {Q Qf : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (xHat : Fin nx → ℝ) {C : Set (Fin N → Fin nu → ℝ)} (hC : Convex ℝ C) :
    StrictConvexOn ℝ C (mpcControlCost A B d Q Qf R xHat) := by
  refine ⟨hC, fun U₁ _ U₂ _ hne a b ha hb hab ↦ ?_⟩
  rw [mpcControlCost_combo_eq A B d hQ.isHermitian.isSymm hQf.isHermitian.isSymm
    hR.posSemidef.isHermitian.isSymm xHat U₁ U₂ hab]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  have hterm_pos : 0 < (ltvRollout A B d xHat U₁ k₀.castSucc -
      ltvRollout A B d xHat U₂ k₀.castSucc) ⬝ᵥ
      (Q *ᵥ (ltvRollout A B d xHat U₁ k₀.castSucc - ltvRollout A B d xHat U₂ k₀.castSucc)) +
      (U₁ k₀ - U₂ k₀) ⬝ᵥ (R *ᵥ (U₁ k₀ - U₂ k₀)) :=
    add_pos_of_nonneg_of_pos (posSemidef_quad_nonneg hQ _)
      (posDef_quad_pos hR (sub_ne_zero.mpr hk₀))
  have hsum_pos : 0 < ∑ k : Fin N,
      ((ltvRollout A B d xHat U₁ k.castSucc - ltvRollout A B d xHat U₂ k.castSucc) ⬝ᵥ
          (Q *ᵥ (ltvRollout A B d xHat U₁ k.castSucc - ltvRollout A B d xHat U₂ k.castSucc)) +
        ((U₁ - U₂) k) ⬝ᵥ (R *ᵥ ((U₁ - U₂) k))) :=
    Finset.sum_pos' (fun k _ ↦ add_nonneg (posSemidef_quad_nonneg hQ _)
      (posSemidef_quad_nonneg hR.posSemidef _)) ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
  have hquad_pos : 0 < mpcQuadCost Q Qf R
      (fun k ↦ ltvRollout A B d xHat U₁ k - ltvRollout A B d xHat U₂ k) (U₁ - U₂) := by
    rw [mpcQuadCost_apply]; exact add_pos_of_nonneg_of_pos (posSemidef_quad_nonneg hQf _) hsum_pos
  have hgap : 0 < (a * b) * mpcQuadCost Q Qf R
      (fun k ↦ ltvRollout A B d xHat U₁ k - ltvRollout A B d xHat U₂ k) (U₁ - U₂) :=
    mul_pos (mul_pos ha hb) hquad_pos
  simp only [smul_eq_mul]; linarith
end MPCTheorems

section MPCUniquenessAndLQR
variable {N nx nu ng nb : ℕ}
  {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
  {d : Fin N → Fin nx → ℝ} {Q Qf : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}

/-- Uniqueness of the optimal MPC control trajectory on any convex feasible set `C`. -/
theorem eq_of_isMinOn_mpcControlCost (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {xHat : Fin nx → ℝ} {C : Set (Fin N → Fin nu → ℝ)} (hC : Convex ℝ C)
    {U₁ U₂ : Fin N → Fin nu → ℝ} (hU₁ : U₁ ∈ C) (hU₂ : U₂ ∈ C)
    (hmin₁ : IsMinOn (mpcControlCost A B d Q Qf R xHat) C U₁)
    (hmin₂ : IsMinOn (mpcControlCost A B d Q Qf R xHat) C U₂) : U₁ = U₂ :=
  (strictConvexOn_mpcControlCost A B d hQ hQf hR xHat hC).eq_of_isMinOn hmin₁ hmin₂ hU₁ hU₂

/-- Uniqueness of the first receding-horizon control action `u_0*` on any convex set `C`. -/
theorem eq_head_of_isMinOn_mpcControlCost (hN : 0 < N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {xHat : Fin nx → ℝ} {C : Set (Fin N → Fin nu → ℝ)} (hC : Convex ℝ C)
    {U₁ U₂ : Fin N → Fin nu → ℝ} (hU₁ : U₁ ∈ C) (hU₂ : U₂ ∈ C)
    (hmin₁ : IsMinOn (mpcControlCost A B d Q Qf R xHat) C U₁)
    (hmin₂ : IsMinOn (mpcControlCost A B d Q Qf R xHat) C U₂) : U₁ ⟨0, hN⟩ = U₂ ⟨0, hN⟩ :=
  congrFun (eq_of_isMinOn_mpcControlCost hQ hQf hR hC hU₁ hU₂ hmin₁ hmin₂) ⟨0, hN⟩

/-- Uniqueness of the optimal MPC control trajectory for `isMpcOptimalControl`. -/
theorem eq_of_isMpcOptimalControl (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {g : Fin N → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ng → ℝ)}
    (hg : ∀ k : Fin N, ∀ j : Fin ng,
      ConvexOn ℝ Set.univ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ g k q.1 q.2 j))
    {Bf : Matrix (Fin nb) (Fin nx) ℝ} {bf : Fin nb → ℝ} {xHat : Fin nx → ℝ}
    {U₁ U₂ : Fin N → Fin nu → ℝ}
    (hopt₁ : isMpcOptimalControl A B d Q Qf R g Bf bf xHat U₁)
    (hopt₂ : isMpcOptimalControl A B d Q Qf R g Bf bf xHat U₂) : U₁ = U₂ := by
  rw [isMpcOptimalControl_iff] at hopt₁ hopt₂
  exact eq_of_isMinOn_mpcControlCost hQ hQf hR
    (convex_mpcFeasibleControlSet A B d hg Bf bf xHat) hopt₁.1 hopt₂.1 hopt₁.2 hopt₂.2

/-- Exact equivalence between `mpcControlCost` (for time-invariant `d = 0`) and
`Matrix.lqrFiniteCost`. -/
theorem mpcControlCost_eq_lqrFiniteCost
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (Q Qf : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (xHat : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat (fun k : Fin N ↦ u k.1) =
      Matrix.lqrFiniteCost A₀ B₀ Q R Qf N xHat u := by
  rw [mpcControlCost_apply, mpcQuadCost_apply, Matrix.lqrFiniteCost_def, add_comm]
  congr 1
  · rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [ltvRollout_const_eq_controlTrajectory A₀ B₀ xHat u k.castSucc, Fin.val_castSucc],
      Fin.sum_univ_eq_sum_range (f := fun k ↦
        Matrix.controlTrajectory A₀ B₀ xHat u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A₀ B₀ xHat u k) +
          u k ⬝ᵥ (R *ᵥ u k))]
  · rw [ltvRollout_const_eq_controlTrajectory A₀ B₀ xHat u (Fin.last N), Fin.val_last]

/-- Global unconstrained MPC optimality of `Matrix.lqrOptimalControl` when `d = 0`. -/
theorem isMinOn_mpcControlCost_lqrOptimalControl
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (xHat : Fin nx → ℝ) :
    IsMinOn (mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat) Set.univ
      (fun k : Fin N ↦ Matrix.lqrOptimalControl A₀ B₀ Q R Qf N xHat k.1) := by
  intro U _
  let u : ℕ → Fin nu → ℝ := fun k ↦ if hk : k < N then U ⟨k, hk⟩ else 0
  have hU_eq : (fun k : Fin N ↦ u k.1) = U := funext fun k ↦ by simp [u, k.isLt]
  change mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat
      (fun k : Fin N ↦ Matrix.lqrOptimalControl A₀ B₀ Q R Qf N xHat k.1) ≤
    mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat U
  rw [← hU_eq, mpcControlCost_eq_lqrFiniteCost, mpcControlCost_eq_lqrFiniteCost]
  exact Matrix.lqrFiniteCost_lqrOptimalControl_le A₀ B₀ hQ hR hQf N xHat u

/-- Exact characterization of unconstrained MPC global minimizers via `Matrix.lqrOptimalControl`
and the Riccati feedback formula for the first MPC control when `0 < N`. -/
theorem mpcControlCost_eq_lqrOptimalControl_iff
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (xHat : Fin nx → ℝ)
    (U : Fin N → Fin nu → ℝ) :
    (IsMinOn (mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat) Set.univ U ↔
      U = fun k : Fin N ↦ Matrix.lqrOptimalControl A₀ B₀ Q R Qf N xHat k.1) ∧
      (∀ hN : 0 < N, IsMinOn (mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat)
        Set.univ U → U ⟨0, hN⟩ =
          -(Matrix.lqrGain A₀ B₀ R (Matrix.riccatiIter A₀ B₀ Q R Qf (N - 1)) *ᵥ xHat)) := by
  have hiff : IsMinOn (mpcControlCost (fun _ ↦ A₀) (fun _ ↦ B₀) 0 Q Qf R xHat) Set.univ U ↔
      U = fun k : Fin N ↦ Matrix.lqrOptimalControl A₀ B₀ Q R Qf N xHat k.1 :=
    ⟨fun hmin ↦ eq_of_isMinOn_mpcControlCost hQ hQf hR convex_univ (Set.mem_univ U)
        (Set.mem_univ _) hmin (isMinOn_mpcControlCost_lqrOptimalControl A₀ B₀ hQ hQf hR xHat),
      fun hEq ↦ hEq ▸ isMinOn_mpcControlCost_lqrOptimalControl A₀ B₀ hQ hQf hR xHat⟩
  refine ⟨hiff, fun hN hmin ↦ ?_⟩
  rw [hiff.mp hmin]; dsimp only
  rw [Matrix.lqrOptimalControl_of_lt A₀ B₀ Q R Qf N xHat hN, Matrix.lqrOptimalTrajectory_zero,
    Nat.sub_zero]
end MPCUniquenessAndLQR

/-- Explicit `N = 2` (`nx = 2`, `nu = 1`) MPC double-integrator uniqueness witness (`Q = 1`,
`Qf = 1`, `R = 1`, `xHat = ![1, 0]`): unique minimizer `U* = (![-(2 / 7)], ![1 / 7])` with cost
`19 / 7`. -/
theorem mpc_doubleIntegrator_uniqueness_witness :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let B0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let Qf : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let xHat : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let gBox : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun _ _ u j ↦ if j = 0 then u 0 - 1 else -u 0 - 1
    let Bf0 : Matrix (Fin 0) (Fin 2) ℝ := 0; let bf0 : Fin 0 → ℝ := 0
    let UStar : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then -(2 / 7) else 1 / 7
    mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat UStar = 19 / 7 ∧
      (∀ U : Fin 2 → Fin 1 → ℝ,
        mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat U =
          19 / 7 + (7 / 2) * (U 0 0 + 2 / 7) ^ 2 + 2 * (U 1 0 + U 0 0 / 2) ^ 2) ∧
      (IsMinOn (mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat) Set.univ UStar) ∧
      (∀ U, IsMinOn (mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat) Set.univ U →
        U = UStar) ∧
      (∀ k : Fin 2, UStar k = Matrix.lqrOptimalControl A0 B0 Q R Qf 2 xHat k.1) ∧
      isMpcOptimalControl (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R gBox Bf0 bf0 xHat UStar ∧
      (∀ U, isMpcOptimalControl (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R gBox Bf0 bf0 xHat U →
        U = UStar) := by
  intro A0 B0 Q Qf R xHat gBox Bf0 bf0 UStar
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hQf : Qf.PosSemidef := Matrix.PosSemidef.one; have hR : R.PosDef := Matrix.PosDef.one
  have hexpand : ∀ U : Fin 2 → Fin 1 → ℝ,
      mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat U =
        19 / 7 + (7 / 2) * (U 0 0 + 2 / 7) ^ 2 + 2 * (U 1 0 + U 0 0 / 2) ^ 2 := by
    intro U; let x := ltvRollout (fun _ ↦ A0) (fun _ ↦ B0) 0 xHat U
    have hx0 : x 0 = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := rfl
    have hx1 : x 1 = fun i : Fin 2 ↦ if i = 0 then 1 else U 0 0 := by
      have h1 := ltvRollout_succ (fun _ ↦ A0) (fun _ ↦ B0) 0 xHat U 0
      ext i; fin_cases i
      · simpa [x, hx0, A0, B0, Matrix.mulVec, dotProduct] using congrFun h1 0
      · simpa [x, hx0, A0, B0, Matrix.mulVec, dotProduct] using congrFun h1 1
    have hx2 : x (Fin.last 2) = fun i : Fin 2 ↦ if i = 0 then 1 + U 0 0 else U 0 0 + U 1 0 := by
      have h2 := ltvRollout_succ (fun _ ↦ A0) (fun _ ↦ B0) 0 xHat U 1
      ext i; fin_cases i
      · simpa [x, hx1, A0, B0, Matrix.mulVec, dotProduct] using congrFun h2 0
      · simpa [x, hx1, A0, B0, Matrix.mulVec, dotProduct] using congrFun h2 1
    rw [mpcControlCost_apply, mpcQuadCost_apply]
    change x (Fin.last 2) ⬝ᵥ (Qf *ᵥ x (Fin.last 2)) +
      ∑ k : Fin 2, (x k.castSucc ⬝ᵥ (Q *ᵥ x k.castSucc) + U k ⬝ᵥ (R *ᵥ U k)) = _
    rw [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, hx2, hx0, hx1]
    simp only [Q, Qf, R, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num; ring
  have hval : mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat UStar = 19 / 7 := by
    rw [hexpand UStar]; simp [UStar]; norm_num
  have hmin_univ : IsMinOn (mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat) Set.univ
      UStar := fun U _ ↦ by
    change mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat UStar ≤
      mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat U
    rw [hval, hexpand U]; nlinarith [sq_nonneg (U 0 0 + 2 / 7), sq_nonneg (U 1 0 + U 0 0 / 2)]
  have huniq_univ : ∀ U,
      IsMinOn (mpcControlCost (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R xHat) Set.univ U → U = UStar :=
    fun U hmin ↦ eq_of_isMinOn_mpcControlCost hQ hQf hR convex_univ (Set.mem_univ U)
      (Set.mem_univ UStar) hmin hmin_univ
  have hlqr_eq : ∀ k : Fin 2, UStar k = Matrix.lqrOptimalControl A0 B0 Q R Qf 2 xHat k.1 :=
    fun k ↦ congrFun
      ((mpcControlCost_eq_lqrOptimalControl_iff A0 B0 hQ hQf hR xHat UStar).1.mp hmin_univ) k
  have hfeasBox : UStar ∈ mpcFeasibleControlSet (fun _ ↦ A0) (fun _ ↦ B0) 0 gBox Bf0 bf0 xHat := by
    refine ⟨fun k j ↦ ?_, by ext i; exact Fin.elim0 i⟩
    fin_cases k <;> fin_cases j <;> simp [gBox, UStar] <;> norm_num
  have hoptBox : isMpcOptimalControl (fun _ ↦ A0) (fun _ ↦ B0) 0 Q Qf R gBox Bf0 bf0 xHat UStar :=
    ⟨hfeasBox, fun U _ ↦ hmin_univ (Set.mem_univ U)⟩
  have hgBox_conv : ∀ k : Fin 2, ∀ j : Fin 2,
      ConvexOn ℝ Set.univ (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ gBox k q.1 q.2 j) := fun k j ↦
    ⟨convex_univ, fun q₁ _ q₂ _ a b _ _ hab ↦ by fin_cases j <;> simp [gBox] <;> nlinarith⟩
  exact ⟨hval, hexpand, hmin_univ, huniq_univ, hlqr_eq, hoptBox, fun U hopt ↦
    eq_of_isMpcOptimalControl hQ hQf hR hgBox_conv hopt hoptBox⟩

end MPC
end Optimization

end Papers.arxiv_2108_02335
