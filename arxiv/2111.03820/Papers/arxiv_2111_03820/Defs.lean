module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import PaperLib.Optimization.FirstOrder.PerturbationResilience
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Combinatorics.CardGuessing.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Continuous

/-!
# Definitions, Assumptions, and Algorithm 1 for DPG-RR (`arXiv:2111.03820v2`)

Formalizes Sections II–III of Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, and Lihua Xie,
*Distributed stochastic proximal algorithm with random reshuffling for non-smooth finite-sum
optimization* (`arXiv:2111.03820v2`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2111_03820.proximalReal`, `Papers.arxiv_2111_03820.prox_nonexpansive_ereal`,
  `Papers.arxiv_2111_03820.prox_nonexpansive`, `Papers.arxiv_2111_03820.inexactProx`,
  `Papers.arxiv_2111_03820.inexactProxReal`: proximal operator, nonexpansiveness, and
  `ε`-inexact proximal sets.
* `Papers.arxiv_2111_03820.FiniteSumProblem`, `Papers.arxiv_2111_03820.Assumption1`,
  `Papers.arxiv_2111_03820.TimeVaryingNetwork`, `Papers.arxiv_2111_03820.Assumption2`:
  the distributed finite-sum composite optimization problem and Assumptions 1–2.
* `Papers.arxiv_2111_03820.outerIterates`, `Papers.arxiv_2111_03820.epochInner`,
  `Papers.arxiv_2111_03820.epochConsensus`, `Papers.arxiv_2111_03820.epochMean`,
  `Papers.arxiv_2111_03820.gradError`, `Papers.arxiv_2111_03820.proxError`,
  `Papers.arxiv_2111_03820.forwardDeviation`, `Papers.arxiv_2111_03820.avgOutput`,
  `Papers.arxiv_2111_03820.dpgRRMeasure`: Algorithm 1 (DPG-RR) iterates, Section IV
  auxiliary sequences, and the infinite i.i.d. uniform-permutation probability space.

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* `\eqref{part_phi}` (L490–492): `TauCeti.epsSubdifferential` (`mem_epsSubdiff_real_iff`).
* `\eqref{prox_ope}` & `Proposition \ref{prox_proposition}` (L495–505): `proximalReal`,
  `prox_nonexpansive_ereal`, `prox_nonexpansive`.
* `\eqref{inprox_def}` (L507–511): `inexactProx`, `inexactProxReal`.
* `\eqref{opti_pro}` & `Assumption \ref{f_assump}` (L516–535): `FiniteSumProblem`, `Assumption1`.
* `Assumption \ref{net_assum}` (L565–572): `TimeVaryingNetwork`, `Assumption2`.
* `\eqref{x_ji_up}`–`\eqref{xj_up}` & `Algorithm \ref{pg_rr_algo}` (L578–627):
  `innerStep`, `innerIterates`, `commMatrix`, `consensusVec`, `outerIterates`, `dpgRRMeasure`.
* Section IV notation (L680–695, L744–749): `agentMean`, `epochInner`, `epochConsensus`,
  `epochMean`, `epochInnerMean`, `epochConsensusMean`, `exactProxCenter`, `gradError`,
  `proxError`, `forwardDeviation`, `avgOutput`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream items.
-/

public section

open Filter MeasureTheory PaperLib Set Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2111_03820

/-! ### Proximal operators and `ε`-inexact proximal sets -/

section Proximal

section TopoProx

/-- Coercing a continuous real function into `EReal` preserves lower semicontinuity. -/
theorem lowerSemicontinuous_coe {H : Type*} [TopologicalSpace H] {φ : H → ℝ}
    (hφ : Continuous φ) : LowerSemicontinuous (fun z ↦ (φ z : EReal)) :=
  continuous_coe_real_ereal.comp hφ |>.lowerSemicontinuous

end TopoProx

section NormedProx

variable {H : Type*} [NormedAddCommGroup H]

/-- Real-valued proximal operator `prox_{α, φ}(x)` specializing `TauCeti.proximalMap` to a
real-valued potential `φ : H → ℝ` and scalar step size `α : ℝ`. -/
noncomputable def proximalReal (φ : H → ℝ) (α : ℝ) (x : H) : H :=
  TauCeti.proximalMap (fun z ↦ (φ z : EReal)) α.toNNReal x

/-- Definitional formula for `proximalReal`. -/
theorem proximalReal_def (φ : H → ℝ) (α : ℝ) (x : H) :
    proximalReal φ α x = TauCeti.proximalMap (fun z ↦ (φ z : EReal)) α.toNNReal x := by
  rfl

/-- Epigraph convexity for the `EReal` lift of a globally convex real-valued function. -/
theorem convex_epigraph_coe [NormedSpace ℝ H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : H × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hx₁ hx₂ ⊢
  have hle := hφ.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hle
  nlinarith

/-- Extended-real `ε`-inexact proximal set: points `xTilde` whose penalized objective lies within
`ε` of the global infimum over `H`. -/
def inexactProx (h : H → EReal) (α ε : ℝ) (x : H) : Set H :=
  {xTilde : H | h xTilde ≠ ⊥ ∧ h xTilde ≠ ⊤ ∧
    ∀ z : H, h xTilde + ((‖xTilde - x‖ ^ 2 / (2 * α) : ℝ) : EReal) ≤
      (ε : EReal) + h z + ((‖z - x‖ ^ 2 / (2 * α) : ℝ) : EReal)}

/-- Definitional formula for `inexactProx`. -/
theorem inexactProx_def (h : H → EReal) (α ε : ℝ) (x : H) :
    inexactProx h α ε x =
      {xTilde : H | h xTilde ≠ ⊥ ∧ h xTilde ≠ ⊤ ∧
        ∀ z : H, h xTilde + ((‖xTilde - x‖ ^ 2 / (2 * α) : ℝ) : EReal) ≤
          (ε : EReal) + h z + ((‖z - x‖ ^ 2 / (2 * α) : ℝ) : EReal)} := by
  rfl

/-- Membership characterization for `inexactProx`. -/
@[simp]
theorem mem_inexactProx_iff {h : H → EReal} {α ε : ℝ} {x xTilde : H} :
    xTilde ∈ inexactProx h α ε x ↔ h xTilde ≠ ⊥ ∧ h xTilde ≠ ⊤ ∧
      ∀ z : H, h xTilde + ((‖xTilde - x‖ ^ 2 / (2 * α) : ℝ) : EReal) ≤
        (ε : EReal) + h z + ((‖z - x‖ ^ 2 / (2 * α) : ℝ) : EReal) := by
  rfl

/-- Real-valued `ε`-inexact proximal set `prox_{α, φ}^ε(x)`. -/
def inexactProxReal (φ : H → ℝ) (α ε : ℝ) (x : H) : Set H :=
  {xTilde : H | ∀ z : H, φ xTilde + ‖xTilde - x‖ ^ 2 / (2 * α) ≤
    ε + φ z + ‖z - x‖ ^ 2 / (2 * α)}

/-- Definitional formula for `inexactProxReal`. -/
theorem inexactProxReal_def (φ : H → ℝ) (α ε : ℝ) (x : H) :
    inexactProxReal φ α ε x =
      {xTilde : H | ∀ z : H, φ xTilde + ‖xTilde - x‖ ^ 2 / (2 * α) ≤
        ε + φ z + ‖z - x‖ ^ 2 / (2 * α)} := by
  rfl

/-- Membership characterization for `inexactProxReal`. -/
@[simp]
theorem mem_inexactProxReal_iff {φ : H → ℝ} {α ε : ℝ} {x xTilde : H} :
    xTilde ∈ inexactProxReal φ α ε x ↔
      ∀ z : H, φ xTilde + ‖xTilde - x‖ ^ 2 / (2 * α) ≤ ε + φ z + ‖z - x‖ ^ 2 / (2 * α) := by
  rfl

/-- Real membership in `inexactProxReal` agrees with `inexactProx` on the `EReal` lift. -/
theorem mem_inexactProxReal_iff_mem_inexactProx {φ : H → ℝ} {α ε : ℝ} {x xTilde : H} :
    xTilde ∈ inexactProxReal φ α ε x ↔
      xTilde ∈ inexactProx (fun z ↦ (φ z : EReal)) α ε x := by
  simp only [mem_inexactProxReal_iff, mem_inexactProx_iff, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff,
    add_assoc]

/-- Nonnegativity of the tolerance `ε` whenever `inexactProxReal φ α ε x` is inhabited. -/
theorem nonneg_of_mem_inexactProxReal {φ : H → ℝ} {α ε : ℝ} {x xTilde : H}
    (hx : xTilde ∈ inexactProxReal φ α ε x) : 0 ≤ ε := by
  have h := hx xTilde
  linarith

end NormedProx

section InnerProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between `TauCeti.epsSubdifferential` on an `EReal`-lifted real function and the
real `ε`-subgradient inequality `∀ q, ⟪y, q - x⟫ - ε ≤ φ q - φ x`. -/
theorem mem_epsSubdiff_real_iff {φ : H → ℝ} {ε : ℝ} {x y : H} :
    y ∈ TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) ε x ↔
      ∀ q : H, ⟪y, q - x⟫ - ε ≤ φ q - φ x := by
  rw [TauCeti.mem_epsSubdifferential_coe_iff]
  refine forall_congr' fun q ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `ε = 0`, `TauCeti.subdifferential` reduces to exact inner-product subgradients. -/
theorem mem_subdiff_real_iff {φ : H → ℝ} {x y : H} :
    y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x ↔
      ∀ q : H, ⟪y, q - x⟫ ≤ φ q - φ x := by
  rw [← TauCeti.epsSubdifferential_zero]
  simpa using mem_epsSubdiff_real_iff (φ := φ) (ε := 0) (x := x) (y := y)

end InnerProx

section HilbertProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The proximal operator of a closed proper convex extended-real function `h : H → (-∞, ∞]` with
scalar `α > 0` is nonexpansive. -/
theorem prox_nonexpansive_ereal {h : H → EReal} (hh : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    {α : ℝ} (hα : 0 < α) (x xHat : H) :
    ‖TauCeti.proximalMap h α.toNNReal x - TauCeti.proximalMap h α.toNNReal xHat‖ ≤ ‖x - xHat‖ := by
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.mpr hα
  have hlip := TauCeti.lipschitzWith_proximalMap hh hconv hlsc hτ
  simpa [dist_eq_norm] using hlip.dist_le_mul x xHat

/-- Nonexpansiveness of `proximalReal φ α` for any continuous convex function `φ : H → ℝ` and
`α > 0`. -/
theorem prox_nonexpansive {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {α : ℝ} (hα : 0 < α) (x xHat : H) :
    ‖proximalReal φ α x - proximalReal φ α xHat‖ ≤ ‖x - xHat‖ :=
  prox_nonexpansive_ereal (TauCeti.isProper_coe φ) (lowerSemicontinuous_coe hcont)
    (convex_epigraph_coe hφ) hα x xHat

/-- Exact minimization characterization of `inexactProxReal` against `proximalReal`: `xTilde` lies
in `prox_{α, φ}^ε(x)` iff its penalized value is within `ε` of the value at `proximalReal φ α x`.
-/
theorem mem_inexactProxReal_iff_le_proximalReal {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hcont : Continuous φ) {α : ℝ} (hα : 0 < α) {ε : ℝ} {x xTilde : H} :
    xTilde ∈ inexactProxReal φ α ε x ↔
      φ xTilde + ‖xTilde - x‖ ^ 2 / (2 * α) ≤
        ε + (φ (proximalReal φ α x) + ‖proximalReal φ α x - x‖ ^ 2 / (2 * α)) := by
  refine ⟨fun h ↦ by linarith [h (proximalReal φ α x)], fun h z ↦ ?_⟩
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.mpr hα
  have hprox := TauCeti.apply_proximalMap_add_add_le_apply_add
    (TauCeti.isProper_coe φ) (convex_epigraph_coe hφ) (lowerSemicontinuous_coe hcont) hτ x z
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hcoe : (α.toNNReal : ℝ) = α := Real.coe_toNNReal α hα.le
  rw [hcoe, norm_sub_rev x (TauCeti.proximalMap _ _ x), norm_sub_rev x z] at hprox
  have hnn : 0 ≤ ‖z - TauCeti.proximalMap (fun z ↦ (φ z : EReal)) α.toNNReal x‖ ^ 2 / (2 * α) :=
    by positivity
  rw [proximalReal_def] at h
  linarith

end HilbertProx

end Proximal

/-! ### Finite-sum optimization problem and Assumptions 1–2 -/

section ProblemAndAssumptions

/-- Composite distributed finite-sum minimization problem over `m` agents and `n` local samples per
agent in `EuclideanSpace ℝ (Fin d)`. -/
structure FiniteSumProblem (m n d : ℕ) where
  /-- Local smooth loss functions `f_{j,i} : ℝ^d → ℝ` for agent `j` and sample `i`. -/
  fLoc : Fin m → Fin n → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Shared non-smooth convex regularizer `φ : ℝ^d → ℝ`. -/
  φ : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Component smoothness constant `L > 0`. -/
  L : ℝ
  /-- Strict upper bound `G_φ` on the norms of subgradients of `φ`. -/
  Gφ : ℝ
  /-- Strict upper bound `G_f` on the norms of local gradients `∇ f_{j,i}`. -/
  Gf : ℝ
  /-- Lower bound `F_*` on the objective function `F`. -/
  FStar : ℝ
  /-- Optimal solution `x_*` of `F`. -/
  xStar : EuclideanSpace ℝ (Fin d)

namespace FiniteSumProblem

variable {m n d : ℕ} (P : FiniteSumProblem m n d)

/-- Sample-averaged component function `f̄_i(x) = m⁻¹ ∑_j f_{j,i}(x)`. -/
noncomputable def sampleAvgFun (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, P.fLoc j i x

/-- Definitional formula for `sampleAvgFun`. -/
theorem sampleAvgFun_def (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    P.sampleAvgFun i x = (m : ℝ)⁻¹ * ∑ j : Fin m, P.fLoc j i x := by rfl

/-- Global smooth cost `f(x) = m⁻¹ ∑_j ∑_i f_{j,i}(x)`. -/
noncomputable def globalSmooth (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ i : Fin n, P.fLoc j i x

/-- Definitional formula for `globalSmooth`. -/
theorem globalSmooth_def (x : EuclideanSpace ℝ (Fin d)) :
    P.globalSmooth x = (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ i : Fin n, P.fLoc j i x := by rfl

/-- Total composite objective `F(x) = f(x) + φ(x)`. -/
noncomputable def objective (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.globalSmooth x + P.φ x

/-- Definitional formula for `objective`. -/
@[simp]
theorem objective_def (x : EuclideanSpace ℝ (Fin d)) :
    P.objective x = P.globalSmooth x + P.φ x := by rfl

/-- Decomposition of the global smooth part `f` as the sum over samples `∑_i f̄_i(x)`. -/
theorem globalSmooth_eq_sum_sampleAvgFun (x : EuclideanSpace ℝ (Fin d)) :
    P.globalSmooth x = ∑ i : Fin n, P.sampleAvgFun i x := by
  simp only [globalSmooth_def, sampleAvgFun_def]
  rw [Finset.sum_comm, Finset.mul_sum]

end FiniteSumProblem

/-- Standing optimization assumptions on `P : FiniteSumProblem m n d`: positive agent and sample
counts, global convexity of `f` and `φ`, `L`-smoothness of every `f_{j,i}`, strict norm bounds
`G_φ` on `∂φ` and `G_f` on `∇ f_{j,i}`, global lower boundedness of `F`, and existence of a
global minimizer `x_*`. -/
structure Assumption1 {m n d : ℕ} (P : FiniteSumProblem m n d) : Prop where
  /-- Positive number of agents `m ≥ 1`. -/
  hm : 0 < m
  /-- Positive number of local samples `n ≥ 1`. -/
  hn : 0 < n
  /-- Global smooth function `f` is convex. -/
  f_convex : ConvexOn ℝ Set.univ P.globalSmooth
  /-- Non-smooth regularizer `φ` is convex. -/
  φ_convex : ConvexOn ℝ Set.univ P.φ
  /-- Positivity `0 < L` of the gradient Lipschitz constant. -/
  L_pos : 0 < P.L
  /-- Each local function `f_{j,i}` has `L`-Lipschitz gradient. -/
  smooth_loc : ∀ j i, TauCeti.HasLipschitzGrad P.L (P.fLoc j i) (gradient (P.fLoc j i))
  /-- Strict norm bound `‖z‖ < G_φ` for every subgradient `z ∈ ∂φ(x)`. -/
  subgrad_bound : ∀ x z,
    z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ (P.φ y : EReal)) x → ‖z‖ < P.Gφ
  /-- Strict norm bound `‖∇ f_{j,i}(x)‖ < G_f` for every `j, i, x`. -/
  grad_bound : ∀ j i x, ‖gradient (P.fLoc j i) x‖ < P.Gf
  /-- Global lower bound `F_* ≤ F(x)`. -/
  lower_bound : ∀ x, P.FStar ≤ P.objective x
  /-- `x_*` attains the global minimum of `F`. -/
  isMin_xStar : IsMinOn P.objective Set.univ P.xStar

namespace Assumption1

variable {m n d : ℕ} {P : FiniteSumProblem m n d} (hA : Assumption1 P)

include hA

/-- Continuity of `φ` on `EuclideanSpace ℝ (Fin d)` derived from global convexity. -/
theorem continuous_phi : Continuous P.φ :=
  hA.φ_convex.locallyLipschitz.continuous

/-- Every `f_{j,i}` is Fréchet differentiable everywhere. -/
theorem differentiableAt_fLoc (j : Fin m) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (P.fLoc j i) x :=
  ((hA.smooth_loc j i).hasFDerivAt x).differentiableAt

/-- Each `f_{j,i}` has gradient `∇ f_{j,i}(x)` at every `x`. -/
theorem hasGradientAt_fLoc (j : Fin m) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (P.fLoc j i) (gradient (P.fLoc j i) x) x :=
  (hA.differentiableAt_fLoc j i x).hasGradientAt

/-- Continuity of `f_{j,i}`. -/
theorem continuous_fLoc (j : Fin m) (i : Fin n) : Continuous (P.fLoc j i) :=
  (hA.smooth_loc j i).continuous

/-- `f̄_i` is Fréchet differentiable with gradient `m⁻¹ • ∑_j ∇ f_{j,i}(x)`. -/
theorem hasGradientAt_sampleAvgFun (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (P.sampleAvgFun i) ((m : ℝ)⁻¹ • ∑ j : Fin m, gradient (P.fLoc j i) x) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin m, P.fLoc j i y)
      (∑ j : Fin m, innerSL ℝ (gradient (P.fLoc j i) x)) x :=
    HasFDerivAt.fun_sum fun j _ ↦ (hA.smooth_loc j i).hasFDerivAt x
  have hmul : HasFDerivAt (fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, P.fLoc j i y)
      ((m : ℝ)⁻¹ • ∑ j : Fin m, innerSL ℝ (gradient (P.fLoc j i) x)) x :=
    hsum.const_mul (m : ℝ)⁻¹
  have hfun : P.sampleAvgFun i = fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, P.fLoc j i y :=
    funext (P.sampleAvgFun_def i)
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  convert hmul using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_smul_left, sum_inner]

/-- Exact formula for `∇ f̄_i(x)`. -/
theorem gradient_sampleAvgFun_eq (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (P.sampleAvgFun i) x = (m : ℝ)⁻¹ • ∑ j : Fin m, gradient (P.fLoc j i) x :=
  (hA.hasGradientAt_sampleAvgFun i x).gradient

/-- Differentiability of `f̄_i`. -/
theorem differentiableAt_sampleAvgFun (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (P.sampleAvgFun i) x :=
  (hA.hasGradientAt_sampleAvgFun i x).differentiableAt

/-- Each averaged component `f̄_i` has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_sampleAvgFun (i : Fin n) :
    TauCeti.HasLipschitzGrad P.L (P.sampleAvgFun i) (gradient (P.sampleAvgFun i)) := by
  refine ⟨hA.L_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg := hA.hasGradientAt_sampleAvgFun i x
    rw [← hA.gradient_sampleAvgFun_eq i x] at hg
    refine hg.hasFDerivAt.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  · rw [hA.gradient_sampleAvgFun_eq i x, hA.gradient_sampleAvgFun_eq i y, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖∑ j : Fin m, (gradient (P.fLoc j i) x - gradient (P.fLoc j i) y)‖ ≤
        ∑ j : Fin m, P.L * ‖x - y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (hA.smooth_loc j i).lipschitz x y)
    have hsum : ∑ _j : Fin m, P.L * ‖x - y‖ = (m : ℝ) * (P.L * ‖x - y‖) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at htri
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.hm.ne'
    calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, (gradient (P.fLoc j i) x - gradient (P.fLoc j i) y)‖
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (P.L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = P.L * ‖x - y‖ := by field_simp

/-- Strict norm bound `‖∇ f̄_i(x)‖ < G_f` for each sample `i`. -/
theorem norm_gradient_sampleAvgFun_lt (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (P.sampleAvgFun i) x‖ < P.Gf := by
  rw [hA.gradient_sampleAvgFun_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ j : Fin m, gradient (P.fLoc j i) x‖ < (m : ℝ) * P.Gf := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hA.hm⟩, Finset.mem_univ _⟩
    calc ‖∑ j : Fin m, gradient (P.fLoc j i) x‖
        ≤ ∑ j : Fin m, ‖gradient (P.fLoc j i) x‖ := norm_sum_le _ _
      _ < ∑ _j : Fin m, P.Gf := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hA.grad_bound j i x
      _ = (m : ℝ) * P.Gf := by simp [Finset.sum_const, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hA.hm
  calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, gradient (P.fLoc j i) x‖
      < (m : ℝ)⁻¹ * ((m : ℝ) * P.Gf) := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hm_pos)
    _ = P.Gf := by field_simp

/-- Global gradient `∇ f(x) = ∑_i ∇ f̄_i(x)`. -/
theorem hasGradientAt_globalSmooth (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt P.globalSmooth (∑ i : Fin n, gradient (P.sampleAvgFun i) x) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, P.sampleAvgFun i y)
      (∑ i : Fin n, innerSL ℝ (gradient (P.sampleAvgFun i) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hA.hasLipschitzGrad_sampleAvgFun i).hasFDerivAt x
  have hfun : P.globalSmooth = fun y ↦ ∑ i : Fin n, P.sampleAvgFun i y :=
    funext P.globalSmooth_eq_sum_sampleAvgFun
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum,
    Finset.sum_apply, innerSL_apply_apply, sum_inner]

/-- Exact formula `∇ f(x) = ∑_i ∇ f̄_i(x)`. -/
theorem gradient_globalSmooth_eq (x : EuclideanSpace ℝ (Fin d)) :
    gradient P.globalSmooth x = ∑ i : Fin n, gradient (P.sampleAvgFun i) x :=
  (hA.hasGradientAt_globalSmooth x).gradient

/-- Differentiability of global smooth cost `f`. -/
theorem differentiableAt_globalSmooth (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ P.globalSmooth x :=
  (hA.hasGradientAt_globalSmooth x).differentiableAt

/-- Nonemptiness of the subdifferential `∂φ(x)` at every `x : ℝ^d`. -/
theorem nonempty_subdifferential_phi (x : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ (P.φ y : EReal)) x).Nonempty := by
  simpa [Optimization.hilbertSubdiff_def] using
    Optimization.nonempty_hilbertSubdiff_of_convexOn_continuous hA.φ_convex hA.continuous_phi x

/-- Positivity `0 < G_φ`. -/
theorem Gφ_pos : 0 < P.Gφ := by
  obtain ⟨z, hz⟩ := hA.nonempty_subdifferential_phi 0
  exact (norm_nonneg z).trans_lt (hA.subgrad_bound 0 z hz)

/-- Positivity `0 < G_f`. -/
theorem Gf_pos : 0 < P.Gf := by
  have j₀ : Fin m := ⟨0, hA.hm⟩
  have i₀ : Fin n := ⟨0, hA.hn⟩
  exact (norm_nonneg _).trans_lt (hA.grad_bound j₀ i₀ 0)

/-- Global `G_φ`-Lipschitz property `|φ(x) - φ(y)| ≤ G_φ * ‖x - y‖` from bounded subgradients. -/
theorem abs_phi_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    |P.φ x - P.φ y| ≤ P.Gφ * ‖x - y‖ := by
  obtain ⟨gx, hgx⟩ := hA.nonempty_subdifferential_phi x
  obtain ⟨gy, hgy⟩ := hA.nonempty_subdifferential_phi y
  have hgx' := mem_subdiff_real_iff.mp hgx
  have hgy' := mem_subdiff_real_iff.mp hgy
  have h1 : P.φ y - P.φ x ≤ P.Gφ * ‖x - y‖ := by
    have hxy := hgy' x
    have hcs : -⟪gy, x - y⟫ ≤ ‖gy‖ * ‖x - y‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-gy) (x - y)
    have hle : ‖gy‖ * ‖x - y‖ ≤ P.Gφ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (hA.subgrad_bound y gy hgy).le (norm_nonneg _)
    linarith
  have h2 : P.φ x - P.φ y ≤ P.Gφ * ‖x - y‖ := by
    have hyx := hgx' y
    have hcs : -⟪gx, y - x⟫ ≤ ‖gx‖ * ‖x - y‖ := by
      simpa [inner_neg_left, norm_neg, norm_sub_rev] using real_inner_le_norm (-gx) (y - x)
    have hle : ‖gx‖ * ‖x - y‖ ≤ P.Gφ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (hA.subgrad_bound x gx hgx).le (norm_nonneg _)
    linarith
  exact abs_sub_le_iff.mpr ⟨h2, h1⟩

/-- Fermat's optimality rule at `x_*`: `-∇ f(x_*) ∈ ∂φ(x_*)`. -/
theorem neg_gradient_globalSmooth_mem_subdiff_xStar :
    -gradient P.globalSmooth P.xStar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun y ↦ (P.φ y : EReal)) P.xStar := by
  rw [mem_subdiff_real_iff]
  intro q
  rw [inner_neg_left]
  have hf_diff := (hA.hasGradientAt_globalSmooth P.xStar).hasFDerivAt
  have hdir : HasDerivAt (fun t : ℝ ↦ P.globalSmooth (P.xStar + t • (q - P.xStar)))
      ⟪gradient P.globalSmooth P.xStar, q - P.xStar⟫ (0 : ℝ) := by
    have hpath : HasDerivAt (fun t : ℝ ↦ P.xStar + t • (q - P.xStar)) (q - P.xStar) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - P.xStar)).const_add P.xStar
    have hf0 : HasFDerivAt P.globalSmooth
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient P.globalSmooth P.xStar))
        (P.xStar + (0 : ℝ) • (q - P.xStar)) := by
      simpa [hA.gradient_globalSmooth_eq] using hf_diff
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hpath
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hmin_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      P.φ P.xStar - P.φ q ≤
        (P.globalSmooth (P.xStar + t • (q - P.xStar)) - P.globalSmooth P.xStar) / t := by
    intro t ht
    have hopt : P.globalSmooth P.xStar + P.φ P.xStar ≤
        P.globalSmooth (P.xStar + t • (q - P.xStar)) + P.φ (P.xStar + t • (q - P.xStar)) :=
      hA.isMin_xStar (Set.mem_univ _)
    have hpt : P.xStar + t • (q - P.xStar) = (1 - t) • P.xStar + t • q := by
      module
    have hconv_φ : P.φ (P.xStar + t • (q - P.xStar)) ≤ (1 - t) * P.φ P.xStar + t * P.φ q := by
      rw [hpt]
      simpa [smul_eq_mul] using
        hA.φ_convex.2 (Set.mem_univ P.xStar) (Set.mem_univ q) (sub_nonneg.mpr ht.2.le) ht.1.le
          (by ring)
    have hmul : t * (P.φ P.xStar - P.φ q) ≤
        P.globalSmooth (P.xStar + t • (q - P.xStar)) - P.globalSmooth P.xStar := by
      linarith
    exact (le_div_iff₀ ht.1).mpr (by linarith)
  have htend : Tendsto
      (fun t : ℝ ↦ (P.globalSmooth (P.xStar + t • (q - P.xStar)) -
        P.globalSmooth P.xStar) / t)
      (𝓝[>] 0) (𝓝 ⟪gradient P.globalSmooth P.xStar, q - P.xStar⟫) := by
    have hslope : HasDerivWithinAt (fun t : ℝ ↦ P.globalSmooth (P.xStar + t • (q - P.xStar)))
        ⟪gradient P.globalSmooth P.xStar, q - P.xStar⟫ (Set.Ioi 0) 0 :=
      hdir.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hslope
    have hlim : Tendsto
        (slope (fun t : ℝ ↦ P.globalSmooth (P.xStar + t • (q - P.xStar))) 0)
        (𝓝[>] 0) (𝓝 ⟪gradient P.globalSmooth P.xStar, q - P.xStar⟫) := by
      refine hslope.mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨ht, ne_of_gt ht⟩
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, div_eq_inv_mul]
  have hev : ∀ᶠ t in 𝓝[>] 0,
      P.φ P.xStar - P.φ q ≤
        (P.globalSmooth (P.xStar + t • (q - P.xStar)) - P.globalSmooth P.xStar) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hmin_t t ht
  have hle : P.φ P.xStar - P.φ q ≤ ⟪gradient P.globalSmooth P.xStar, q - P.xStar⟫ :=
    ge_of_tendsto htend hev
  linarith

/-- Consequently `‖∇ f(x_*)‖ < G_φ` at any minimizer `x_*` of `F`. -/
theorem norm_gradient_globalSmooth_xStar_lt_Gφ : ‖gradient P.globalSmooth P.xStar‖ < P.Gφ := by
  simpa using hA.subgrad_bound P.xStar (-gradient P.globalSmooth P.xStar)
    hA.neg_gradient_globalSmooth_mem_subdiff_xStar

/-- Also `‖∇ f(x)‖ < n * G_f` everywhere. -/
theorem norm_gradient_globalSmooth_lt (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient P.globalSmooth x‖ < (n : ℝ) * P.Gf := by
  rw [hA.gradient_globalSmooth_eq]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hA.hn⟩, Finset.mem_univ _⟩
  calc ‖∑ i : Fin n, gradient (P.sampleAvgFun i) x‖
      ≤ ∑ i : Fin n, ‖gradient (P.sampleAvgFun i) x‖ := norm_sum_le _ _
    _ < ∑ _i : Fin n, P.Gf := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
        hA.norm_gradient_sampleAvgFun_lt i x
    _ = (n : ℝ) * P.Gf := by simp [Finset.sum_const, nsmul_eq_mul]

end Assumption1

/-- Time-varying communication graph sequence `\mathcal{G}(t)` represented by its time-varying
weight matrices `A(t)`, positive weight lower bound `η`, and uniform connectivity period `B`. -/
structure TimeVaryingNetwork (m : ℕ) where
  /-- Time-varying communication weight matrix `A(t) ∈ ℝ^{m × m}`. -/
  adj : ℕ → Matrix (Fin m) (Fin m) ℝ
  /-- Uniform connectivity window length `B ≥ 1`. -/
  B : ℕ
  /-- Uniform positive weight lower bound `η ∈ (0, 1)`. -/
  η : ℝ

/-- Standing communication network assumptions on `N : TimeVaryingNetwork m`: `A(t)` is doubly
stochastic for every `t`, diagonal entries and positive off-diagonal entries are at least
`η ∈ (0, 1)`, and the union graph over every `B` consecutive time slots is strongly connected. -/
structure Assumption2 {m : ℕ} (N : TimeVaryingNetwork m) : Prop where
  /-- Each `A(t)` is doubly stochastic. -/
  doublyStochastic : ∀ t, N.adj t ∈ doublyStochastic ℝ (Fin m)
  /-- Positivity `0 < η`. -/
  η_pos : 0 < N.η
  /-- Upper bound `η < 1`. -/
  η_lt_one : N.η < 1
  /-- Positive self-loops `η ≤ a_{jj}(t)` for every agent `j`. -/
  diag_ge : ∀ t (j : Fin m), N.η ≤ N.adj t j j
  /-- Positive edge weights satisfy `η ≤ a_{ij}(t)` whenever `a_{ij}(t) > 0`. -/
  pos_ge : ∀ t (i j : Fin m), 0 < N.adj t i j → N.η ≤ N.adj t i j
  /-- Connectivity period `B ≥ 1`. -/
  B_pos : 1 ≤ N.B
  /-- Uniform `B`-connectivity across every window `{k, ..., k + B - 1}`. -/
  uniformlyConnected : ∀ k : ℕ,
    (Digraph.ofArcSet {(j, i) | ∃ l ∈ Finset.range N.B, 0 < N.adj (k + l) i j}).IsStronglyConnected

end ProblemAndAssumptions

/-! ### Algorithm 1 (DPG-RR) iterates and canonical probability space -/

section Algorithm

/-- Uniform coordinate average `m⁻¹ • ∑_j v j` of agent vectors `v : Fin m → E`. -/
noncomputable def agentMean {m d : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, v j

/-- Definitional formula for `agentMean`. -/
theorem agentMean_def {m d : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    agentMean v = (m : ℝ)⁻¹ • ∑ j : Fin m, v j := by rfl

/-- Total communication steps `\mathbb{T}(t)` performed before outer iteration `t`. Since epoch
`s` applies `s + 1` consensus matrices `A(\mathbb{T}(s)), ..., A(\mathbb{T}(s) + s)`,
`\mathbb{T}(t) = ∑_{s < t} (s + 1) = t * (t + 1) / 2`. -/
def commStart (t : ℕ) : ℕ := t * (t + 1) / 2

/-- Definitional formula for `commStart`. -/
theorem commStart_def (t : ℕ) : commStart t = t * (t + 1) / 2 := by rfl

/-- Initial value `commStart 0 = 0`. -/
@[simp]
theorem commStart_zero : commStart 0 = 0 := by rfl

/-- Multi-step transition matrix `\Phi(\mathbb{T}(t) + t, \mathbb{T}(t))` applied at outer epoch
`t`. -/
noncomputable def commMatrix {m : ℕ} (N : TimeVaryingNetwork m) (t : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.timeVaryingTransition N.adj (commStart t + t) (commStart t)

/-- Definitional formula for `commMatrix`. -/
theorem commMatrix_def {m : ℕ} (N : TimeVaryingNetwork m) (t : ℕ) :
    commMatrix N t = Matrix.timeVaryingTransition N.adj (commStart t + t) (commStart t) := by rfl

/-- Multi-step consensus vector `v_t` with `v_{j,t} = ∑_l λ_{jl,t} x_{l,t}^n`. -/
noncomputable def consensusVec {m d : ℕ} (N : TimeVaryingNetwork m) (t : ℕ)
    (xEnd : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin m, commMatrix N t j l • xEnd l

/-- Definitional formula for `consensusVec`. -/
theorem consensusVec_def {m d : ℕ} (N : TimeVaryingNetwork m) (t : ℕ)
    (xEnd : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    consensusVec N t xEnd j = ∑ l : Fin m, commMatrix N t j l • xEnd l := by rfl

/-- Inner stochastic gradient iterates `x_{j,t}^i` (`i = 0, ..., n`) generated from `xStart` under
permutation `σ : Equiv.Perm (Fin n)`. For `i ≥ n` the state freezes. -/
noncomputable def innerIterates {m n d : ℕ} (P : FiniteSumProblem m n d) (γ : ℝ)
    (σ : Equiv.Perm (Fin n)) (xStart : Fin m → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin m → EuclideanSpace ℝ (Fin d)
  | 0 => xStart
  | i + 1 =>
    let prev := innerIterates P γ σ xStart i
    if hi : i < n then
      fun j ↦ prev j - γ • gradient (P.fLoc j (σ ⟨i, hi⟩)) (prev j)
    else prev

/-- Base case `innerIterates ... 0 = xStart`. -/
@[simp]
theorem innerIterates_zero {m n d : ℕ} (P : FiniteSumProblem m n d) (γ : ℝ)
    (σ : Equiv.Perm (Fin n)) (xStart : Fin m → EuclideanSpace ℝ (Fin d)) :
    innerIterates P γ σ xStart 0 = xStart := by rfl

/-- Inner stochastic gradient update step for `i < n`. -/
theorem innerIterates_succ_of_lt {m n d : ℕ} (P : FiniteSumProblem m n d) (γ : ℝ)
    (σ : Equiv.Perm (Fin n)) (xStart : Fin m → EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : i < n)
    (j : Fin m) :
    innerIterates P γ σ xStart (i + 1) j =
      innerIterates P γ σ xStart i j -
        γ • gradient (P.fLoc j (σ ⟨i, hi⟩)) (innerIterates P γ σ xStart i j) := by
  simp [innerIterates, hi]

/-- Stationary step beyond `n`. -/
theorem innerIterates_succ_of_le {m n d : ℕ} (P : FiniteSumProblem m n d) (γ : ℝ)
    (σ : Equiv.Perm (Fin n)) (xStart : Fin m → EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : n ≤ i) :
    innerIterates P γ σ xStart (i + 1) = innerIterates P γ σ xStart i := by
  simp [innerIterates, Nat.not_lt.mpr hi]

/-- Distributed proximal gradient with random reshuffling (DPG-RR) outer iterates `x_{j,t}` along a
sample sequence of permutations `ω : ℕ → Equiv.Perm (Fin n)`. -/
noncomputable def outerIterates {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) : ℕ → Fin m → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    let xEnd := innerIterates P γ (ω t) (outerIterates P N γ x₀ ω t) n
    let v := consensusVec N t xEnd
    fun j ↦ proximalReal P.φ γ (v j)

/-- Initial iterate `outerIterates ... 0 = x₀`. -/
@[simp]
theorem outerIterates_zero {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) :
    outerIterates P N γ x₀ ω 0 = x₀ := by rfl

/-- Outer update step `x_{j, t+1} = prox_{γ, φ}(v_{j,t})`. -/
theorem outerIterates_succ {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ)
    (j : Fin m) :
    outerIterates P N γ x₀ ω (t + 1) j =
      proximalReal P.φ γ
        (consensusVec N t (innerIterates P γ (ω t) (outerIterates P N γ x₀ ω t) n) j) := by
  rfl

/-- Outer iterates `outerIterates ... ω t` depend only on permutations `ω s` with `s < t`. -/
theorem outerIterates_congr {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t, ω₁ s = ω₂ s) :
    outerIterates P N γ x₀ ω₁ t = outerIterates P N γ x₀ ω₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
    have ht : ω₁ t = ω₂ t := hω t (Nat.lt_succ_self t)
    ext j
    simp [outerIterates_succ, hprev, ht]

/-- Inner iterate `x_{j,t}^i` at outer epoch `t` and inner step `i`. -/
noncomputable def epochInner {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t i : ℕ) :
    Fin m → EuclideanSpace ℝ (Fin d) :=
  innerIterates P γ (ω t) (outerIterates P N γ x₀ ω t) i

/-- Definitional formula for `epochInner`. -/
theorem epochInner_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t i : ℕ) :
    epochInner P N γ x₀ ω t i = innerIterates P γ (ω t) (outerIterates P N γ x₀ ω t) i := by
  rfl

/-- Consensus iterate `v_{j,t}` at outer epoch `t`. -/
noncomputable def epochConsensus {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) : Fin m → EuclideanSpace ℝ (Fin d) :=
  consensusVec N t (epochInner P N γ x₀ ω t n)

/-- Definitional formula for `epochConsensus`. -/
theorem epochConsensus_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    epochConsensus P N γ x₀ ω t = consensusVec N t (epochInner P N γ x₀ ω t n) := by rfl

/-- Agent mean iterate `x̄_t = m⁻¹ ∑_j x_{j,t}`. -/
noncomputable def epochMean {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  agentMean (outerIterates P N γ x₀ ω t)

/-- Definitional formula for `epochMean`. -/
theorem epochMean_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    epochMean P N γ x₀ ω t = agentMean (outerIterates P N γ x₀ ω t) := by rfl

/-- Inner agent mean iterate `x̄_t^i = m⁻¹ ∑_j x_{j,t}^i`. -/
noncomputable def epochInnerMean {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  agentMean (epochInner P N γ x₀ ω t i)

/-- Definitional formula for `epochInnerMean`. -/
theorem epochInnerMean_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t i : ℕ) :
    epochInnerMean P N γ x₀ ω t i = agentMean (epochInner P N γ x₀ ω t i) := by rfl

/-- Consensus mean `v̄_t = m⁻¹ ∑_j v_{j,t}`. -/
noncomputable def epochConsensusMean {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  agentMean (epochConsensus P N γ x₀ ω t)

/-- Definitional formula for `epochConsensusMean`. -/
theorem epochConsensusMean_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    epochConsensusMean P N γ x₀ ω t = agentMean (epochConsensus P N γ x₀ ω t) := by rfl

/-- Exact centralized proximal step `z_{t+1} = prox_{γ, φ}(v̄_t)`. -/
noncomputable def exactProxCenter {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  proximalReal P.φ γ (epochConsensusMean P N γ x₀ ω t)

/-- Definitional formula for `exactProxCenter`. -/
theorem exactProxCenter_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    exactProxCenter P N γ x₀ ω t = proximalReal P.φ γ (epochConsensusMean P N γ x₀ ω t) := by
  rfl

/-- Gradient averaging error `e_t^i = m⁻¹ ∑_j (∇ f_{j, π_t^i}(x_{j,t}^i) - ∇ f_{j, π_t^i}(x̄_t^i))`.
-/
noncomputable def gradError {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ)
    (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m,
    (gradient (P.fLoc j (ω t i)) (epochInner P N γ x₀ ω t i.val j) -
      gradient (P.fLoc j (ω t i)) (epochInnerMean P N γ x₀ ω t i.val))

/-- Definitional formula for `gradError`. -/
theorem gradError_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ)
    (i : Fin n) :
    gradError P N γ x₀ ω t i =
      (m : ℝ)⁻¹ • ∑ j : Fin m,
        (gradient (P.fLoc j (ω t i)) (epochInner P N γ x₀ ω t i.val j) -
          gradient (P.fLoc j (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)) := by rfl

/-- Centralized proximal approximation error `ε_{t+1}`:
`‖x̄_{t+1} - z_{t+1}‖ * (G_φ + γ⁻¹ * ‖z_{t+1} - v̄_t‖) + (2 * γ)⁻¹ * ‖x̄_{t+1} - z_{t+1}‖^2`.
-/
noncomputable def proxError {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) : ℝ :=
  let xbarNext := epochMean P N γ x₀ ω (t + 1)
  let vbar := epochConsensusMean P N γ x₀ ω t
  let zNext := exactProxCenter P N γ x₀ ω t
  ‖xbarNext - zNext‖ * (P.Gφ + γ⁻¹ * ‖zNext - vbar‖) + ‖xbarNext - zNext‖ ^ 2 / (2 * γ)

/-- Definitional formula for `proxError`. -/
theorem proxError_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    proxError P N γ x₀ ω t =
      let xbarNext := epochMean P N γ x₀ ω (t + 1)
      let vbar := epochConsensusMean P N γ x₀ ω t
      let zNext := exactProxCenter P N γ x₀ ω t
      ‖xbarNext - zNext‖ * (P.Gφ + γ⁻¹ * ‖zNext - vbar‖) +
        ‖xbarNext - zNext‖ ^ 2 / (2 * γ) := by rfl

/-- Forward per-epoch deviation `\mathcal{V}_t = ∑_{i=0}^{n-1} ‖x̄_t^i - x̄_{t+1}‖^2`. -/
noncomputable def forwardDeviation {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) : ℝ :=
  ∑ i : Fin n, ‖epochInnerMean P N γ x₀ ω t i.val - epochMean P N γ x₀ ω (t + 1)‖ ^ 2

/-- Definitional formula for `forwardDeviation`. -/
theorem forwardDeviation_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    forwardDeviation P N γ x₀ ω t =
      ∑ i : Fin n, ‖epochInnerMean P N γ x₀ ω t i.val - epochMean P N γ x₀ ω (t + 1)‖ ^ 2 := by
  rfl

/-- Time- and agent-averaged iterate output `x̂_T = (m * T)⁻¹ ∑_{t=1}^T ∑_j x_{j,t}`. -/
noncomputable def avgOutput {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ((m : ℝ) * T)⁻¹ • ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin m, outerIterates P N γ x₀ ω t j

/-- Definitional formula for `avgOutput`. -/
theorem avgOutput_def {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m)
    (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    avgOutput P N γ x₀ ω T =
      ((m : ℝ) * T)⁻¹ • ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin m, outerIterates P N γ x₀ ω t j := by
  rfl

/-- `avgOutput` equals the average of epoch means `T⁻¹ ∑_{t=1}^T x̄_t`. -/
theorem avgOutput_eq_mean_epochMean {m n d : ℕ} (P : FiniteSumProblem m n d)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (T : ℕ) :
    avgOutput P N γ x₀ ω T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, epochMean P N γ x₀ ω t := by
  rw [avgOutput_def]
  simp only [epochMean_def, agentMean_def, ← Finset.smul_sum, smul_smul]
  congr 1
  ring

/-- Scoped discrete measurable space on `Equiv.Perm (Fin n)` inside `Papers.arxiv_2111_03820`
(avoids registering an orphan global instance on Mathlib's `Equiv.Perm`). -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Canonical product probability measure `⊗_{t ∈ ℕ} uniformPermPMF(n)` for independent uniform
random reshuffling across all outer epochs. -/
noncomputable def dpgRRMeasure (n : ℕ) : Measure (ℕ → Equiv.Perm (Fin n)) :=
  Measure.infinitePi (fun _ ↦ (ProbabilityTheory.uniformPermPMF n).toMeasure)

/-- Definitional formula for `dpgRRMeasure`. -/
theorem dpgRRMeasure_def (n : ℕ) :
    dpgRRMeasure n =
      Measure.infinitePi (fun _ ↦ (ProbabilityTheory.uniformPermPMF n).toMeasure) := by
  rfl

/-- The canonical product measure `dpgRRMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_dpgRRMeasure (n : ℕ) :
    IsProbabilityMeasure (dpgRRMeasure n) := by
  rw [dpgRRMeasure_def]
  infer_instance

end Algorithm

end Papers.arxiv_2111_03820
