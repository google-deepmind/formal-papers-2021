module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ed Bueler, "The full approximation storage
   multigrid scheme: A 1D finite element example", arXiv:2101.05408 (v3),
   https://arxiv.org/abs/2101.05408. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05408.NonlinearGaussSeidel
public import Papers.arxiv_2101_05408.TransferOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-Level FAS, Multilevel V- and F-Cycles, Work Units, and `p`-Laplacian Extension

Formalizes Sections 4, 6, 7, 8, and 9 of Ed Bueler, *The full approximation storage multigrid
scheme: A 1D finite element example* (`arXiv:2101.05408v3`):

1. **Two-level FAS equation & algorithm (Section 4)**:
   * Proto-FAS residual identity `F^h(u^h)[v] - F^h(w^h)[v] = r^h(w^h)[v]` (and linear
     specialization `F^h(w^h - u^h)[v] = -r^h(w^h)[v]` at `λ = 0`).
   * Brandt's FAS coarse-grid right-hand side `ℓ^{2h} = R'(r^h(w^h)) + F^{2h}(R w^h)`, equivalence
     of the two coarse FAS forms `F^{2h}(u^{2h}) = ℓ^{2h}` and `F^{2h}(u^{2h}) - F^{2h}(R w^h) =
     R'(r^h(w^h))`, simplification `ℓ^{2h} = F^{2h}(R u^h)`, exact-solution consistency
     `u^{2h} = R u^h`, and coarse-solution uniqueness for `λ ≤ 0`.
   * Coarse-grid correction `w^h ↦ w^h + P(u^{2h} - R w^h)`, two-level FAS cycle `fasTwoLevel`, and
     invariance of any exact discrete FE solution (`r^h(u^h) = 0`) under nonvanishing nodal
     derivatives (unconditional for `λ ≤ 0`).
2. **Dyadic mesh hierarchy, V-cycles, enhanced prolongation `P̂`, and F-cycles (Section 6)**:
   * Dyadic interior node counts `dyadicNodes N₀ k` (`m_k = 2^k m₀` subintervals, spacing
     `h_k = h₀ / 2^k`).
   * Recursive multilevel V-cycle `fasVCycle`, hierarchical derivative nondegeneracy predicate
     `FasVCycleNondegDeriv`, iterated solver `fasSolver`, enhanced prolongation
     `enhancedProlongation` (`P̂`, applying `P` followed by NGS at the new fine-mesh nodes while
     preserving all coarse-mesh nodal values), multilevel F-cycle `fasFCycle`, and exact discrete
     fixed-point theorems (guarded by `FasVCycleNondegDeriv` and unconditional for `λ ≤ 0`).
3. **Single-level NGS solver `ngsonly` (Section 7)**: fixed-point invariance (guarded and
   unconditional for `λ ≤ 0`) and a non-degenerate joint-hypothesis witness
   `exists_fas_fixedPoint_nondegenerate`.
4. **Work-unit (WU) complexity (Section 8)**: exact closed-form finite geometric sums `vcycleWU`
   and `fcycleWU`, their `K → ∞` limits (`4Z`, `3 + 2Z`, `9` WU for `F(1,1)`, and `5` WU for
   `F(1,0)`), and exact `K = 10` (`m = 2048`) rational values and two-decimal bounds (`47.96` WU
   for `12` `V(1,1)` cycles and `8.98` WU for `F(1,0)` with `Z = 3` finest-level `V(1,0)` cycles).
5. **`p`-Laplacian Liouville–Bratu extension (Section 9)**: unregularized
   `-(|u'|^{p-2} u')' - λ e^u = g` and regularized `-((|u'|^2 + ε)^{(p-2)/2} u')' - λ e^u = g`,
   with reductions to `liouvilleBratuResidual` at `p = 2` and to the unregularized operator at
   `ε = 0`.

## Main declarations

* `Papers.«arxiv-2101.05408».feWeakOp_sub_eq_feResidual`,
  `Papers.«arxiv-2101.05408».feWeakOp_zero_sub_eq_neg_feResidual`,
  `Papers.«arxiv-2101.05408».fasCoarseRhs`,
  `Papers.«arxiv-2101.05408».fasCoarseEq_iff`,
  `Papers.«arxiv-2101.05408».fasCoarseRhs_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».feResidual_fasCoarseRhs_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».eq_restriction_of_feResidual_fasCoarseRhs_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».fasCoarseCorrection`,
  `Papers.«arxiv-2101.05408».fasTwoLevel`,
  `Papers.«arxiv-2101.05408».fasTwoLevel_fixedPoint_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».fasTwoLevel_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos`.
* `Papers.«arxiv-2101.05408».dyadicNodes`,
  `Papers.«arxiv-2101.05408».dyadicElements_eq`,
  `Papers.«arxiv-2101.05408».meshStep_dyadicNodes_eq`,
  `Papers.«arxiv-2101.05408».fasVCycle`,
  `Papers.«arxiv-2101.05408».FasVCycleNondegDeriv`,
  `Papers.«arxiv-2101.05408».fasVCycleNondegDeriv_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».fasVCycle_fixedPoint_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».fasVCycle_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».fasSolver`,
  `Papers.«arxiv-2101.05408».fasSolver_fixedPoint_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».fasSolver_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».enhancedProlongation`,
  `Papers.«arxiv-2101.05408».injRestriction_enhancedProlongation`,
  `Papers.«arxiv-2101.05408».fasFCycle`.
* `Papers.«arxiv-2101.05408».ngsOnly`,
  `Papers.«arxiv-2101.05408».ngsOnly_fixedPoint_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsOnly_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».exists_fas_fixedPoint_nondegenerate`.
* `Papers.«arxiv-2101.05408».vcycleWU`,
  `Papers.«arxiv-2101.05408».vcycleWU_eq`,
  `Papers.«arxiv-2101.05408».tendsto_vcycleWU`,
  `Papers.«arxiv-2101.05408».fcycleWU`,
  `Papers.«arxiv-2101.05408».fcycleWU_eq`,
  `Papers.«arxiv-2101.05408».tendsto_fcycleWU`,
  `Papers.«arxiv-2101.05408».vcycleWU_one_one_ten_single`,
  `Papers.«arxiv-2101.05408».vcycleWU_one_zero_ten_single`,
  `Papers.«arxiv-2101.05408».fcycleWU_one_zero_ten_single`,
  `Papers.«arxiv-2101.05408».vcycleWU_one_one_ten`,
  `Papers.«arxiv-2101.05408».abs_twelve_mul_vcycleWU_one_one_ten_sub`,
  `Papers.«arxiv-2101.05408».fcycle_plus_three_vcycles_ten`,
  `Papers.«arxiv-2101.05408».abs_fcycle_plus_three_vcycles_ten_sub`.
* `Papers.«arxiv-2101.05408».pLaplacianLiouvilleBratuResidual`,
  `Papers.«arxiv-2101.05408».pLaplacianLiouvilleBratuResidual_two`,
  `Papers.«arxiv-2101.05408».regPLaplacianLiouvilleBratuResidual`,
  `Papers.«arxiv-2101.05408».regPLaplacianLiouvilleBratuResidual_two`,
  `Papers.«arxiv-2101.05408».regPLaplacianLiouvilleBratuResidual_zero`.

## Source correspondence

* `fas.tex` (`arXiv:2101.05408v3`):
  * Section 4 (`\label{sec:fastwolevel}`), Eqs. `\label{fasproto}`, `\label{faspreequation}`,
    `\label{fasell}`, `\label{fasequation}`, `\label{fasupdate}`, and pseudocode
    `\textsc{fas-twolevel}` / `\textsc{coarsesolve}`:
    `feWeakOp_sub_eq_feResidual`, `fasCoarseRhs`, `fasCoarseEq_iff`,
    `fasCoarseRhs_of_feResidual_eq_zero`, `feResidual_fasCoarseRhs_of_feResidual_eq_zero`,
    `eq_restriction_of_feResidual_fasCoarseRhs_of_lam_nonpos`, `fasCoarseCorrection`,
    `fasTwoLevel`, `fasTwoLevel_fixedPoint_of_feResidual_eq_zero`,
    `fasTwoLevel_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos`.
  * Section 6 (`\label{sec:cycles}`), Eq. `\label{enhancedprolongation}` and pseudocode
    `\textsc{fas-vcycle}`, `\textsc{fas-solver}`, `\textsc{fas-fcycle}`:
    `dyadicNodes`, `fasVCycle`, `FasVCycleNondegDeriv`,
    `fasVCycle_fixedPoint_of_feResidual_eq_zero`, `fasSolver`,
    `fasSolver_fixedPoint_of_feResidual_eq_zero`, `enhancedProlongation`,
    `injRestriction_enhancedProlongation`, `fasFCycle`.
  * Section 7 (`\label{sec:convergence}`), pseudocode `\textsc{ngsonly}`: `ngsOnly`,
    `ngsOnly_fixedPoint_of_feResidual_eq_zero`, `exists_fas_fixedPoint_nondegenerate`.
  * Section 8 (`\label{sec:performance}`), WU geometric series and `K = 10` counts:
    `vcycleWU`, `vcycleWU_eq`, `tendsto_vcycleWU`, `fcycleWU`, `fcycleWU_eq`, `tendsto_fcycleWU`,
    `vcycleWU_one_one_ten`, `abs_twelve_mul_vcycleWU_one_one_ten_sub`,
    `fcycle_plus_three_vcycles_ten`, `abs_fcycle_plus_three_vcycles_ten_sub`.
  * Section 9 (`\label{sec:extensions}`), Eq. `\label{pbratu}` and regularization:
    `pLaplacianLiouvilleBratuResidual`, `pLaplacianLiouvilleBratuResidual_two`,
    `regPLaplacianLiouvilleBratuResidual`, `regPLaplacianLiouvilleBratuResidual_two`,
    `regPLaplacianLiouvilleBratuResidual_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2101_05408

/-! ### Section 4: Two-Level FAS Equation and Algorithm -/

/-- **Proto-FAS residual identity**: if `u^h` is an exact discrete finite element solution
(`r^h(u^h) = 0`), then for any iterate `w^h` and test function `v`,
`F^h(u^h)[v] - F^h(w^h)[v] = r^h(w^h)[v]`. -/
theorem feWeakOp_sub_eq_feResidual {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (w v : unitP1Submodule N) :
    feWeakOp N lam u v - feWeakOp N lam w v = feResidual N lam ell w v := by
  have hu_v : ell v - feWeakOp N lam u v = 0 := by
    have h0 := congrFun (congrArg DFunLike.coe hu) v
    simpa [feResidual_def] using h0
  rw [feResidual_def, LinearMap.sub_apply]
  linarith

/-- **Linear error-residual specialization**: when `λ = 0` (`F^h` is linear) and `r^h(u^h) = 0`,
the algebraic error `e^h = w^h - u^h` satisfies `F^h(w^h - u^h)[v] = -r^h(w^h)[v]`. -/
theorem feWeakOp_zero_sub_eq_neg_feResidual {N : ℕ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N 0 ell u = 0) (w v : unitP1Submodule N) :
    feWeakOp N 0 (w - u) v = -feResidual N 0 ell w v := by
  have hlin : feWeakOp N 0 (w - u) v = feWeakOp N 0 w v - feWeakOp N 0 u v := by
    rw [feWeakOp_zero_eq_inner_unitP1Laplacian, feWeakOp_zero_eq_inner_unitP1Laplacian,
      feWeakOp_zero_eq_inner_unitP1Laplacian, map_sub, inner_sub_left]
  rw [hlin, ← feWeakOp_sub_eq_feResidual hu w v]
  ring

/-- Brandt's FAS coarse-mesh linear functional:
`ℓ^{2h}[v] = R'(r^h(w^h))[v] + F^{2h}(R w^h)[v]`. -/
def fasCoarseRhs (N : ℕ) (lam : ℝ)
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1)))
    (w : unitP1Submodule (2 * N + 1)) : Module.Dual ℝ (unitP1Submodule N) :=
  canonicalRestriction N (feResidual (2 * N + 1) lam ell w) + feWeakOp N lam (R w)

/-- Evaluation formula for `fasCoarseRhs`. -/
@[simp, grind =]
theorem fasCoarseRhs_apply (N : ℕ) (lam : ℝ)
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1)))
    (w : unitP1Submodule (2 * N + 1)) (v : unitP1Submodule N) :
    fasCoarseRhs N lam R ell w v =
      canonicalRestriction N (feResidual (2 * N + 1) lam ell w) v + feWeakOp N lam (R w) v := rfl

/-- **Equivalence of the two forms of Brandt's FAS equation**:
`F^{2h}(u^{2h}) = ℓ^{2h}` (zero coarse residual `r^{2h}(u^{2h}) = 0`) holds if and only if
`F^{2h}(u^{2h})[v] - F^{2h}(R w^h)[v] = R'(r^h(w^h))[v]` for all `v ∈ S^{2h}`. -/
theorem fasCoarseEq_iff (N : ℕ) (lam : ℝ)
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1)))
    (w : unitP1Submodule (2 * N + 1)) (uCoarse : unitP1Submodule N) :
    feResidual N lam (fasCoarseRhs N lam R ell w) uCoarse = 0 ↔
      ∀ v : unitP1Submodule N,
        feWeakOp N lam uCoarse v - feWeakOp N lam (R w) v =
          canonicalRestriction N (feResidual (2 * N + 1) lam ell w) v := by
  rw [LinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [feResidual_def, LinearMap.sub_apply, fasCoarseRhs_apply, LinearMap.zero_apply]
  constructor <;> intro h <;> linarith

/-- When `u^h` solves the fine-mesh problem (`r^h(u^h) = 0`), Brandt's coarse right-hand side
simplifies to `ℓ^{2h} = F^{2h}(R u^h)`. -/
theorem fasCoarseRhs_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    {ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))} {u : unitP1Submodule (2 * N + 1)}
    (hu : feResidual (2 * N + 1) lam ell u = 0) :
    fasCoarseRhs N lam R ell u = feWeakOp N lam (R u) := by
  rw [fasCoarseRhs, hu, map_zero, zero_add]

/-- **Exact-solution consistency of Brandt's FAS equation**: when `w^h = u^h` solves the fine-mesh
problem (`r^h(u^h) = 0`), `ℓ^{2h} = F^{2h}(R u^h)` and `u^{2h} = R u^h` solves the coarse FAS
equation. -/
theorem feResidual_fasCoarseRhs_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    {ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))} {u : unitP1Submodule (2 * N + 1)}
    (hu : feResidual (2 * N + 1) lam ell u = 0) :
    feResidual N lam (fasCoarseRhs N lam R ell u) (R u) = 0 := by
  rw [fasCoarseEq_iff]
  intro v
  rw [hu, map_zero, LinearMap.zero_apply, sub_self]

/-- **Uniqueness of the exact coarse FAS solution for `λ ≤ 0`**: when `λ ≤ 0` and `u^h` solves
the fine-mesh problem (`r^h(u^h) = 0`), any solution `u^{2h}` of Brandt's coarse FAS equation
`r^{2h}(u^{2h}) = 0` must equal `R u^h`. -/
theorem eq_restriction_of_feResidual_fasCoarseRhs_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    {ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))} {u : unitP1Submodule (2 * N + 1)}
    {uCoarse : unitP1Submodule N} (hu : feResidual (2 * N + 1) lam ell u = 0)
    (hc : feResidual N lam (fasCoarseRhs N lam R ell u) uCoarse = 0) :
    uCoarse = R u :=
  feResidual_eq_zero_unique_of_lam_nonpos hlam (fasCoarseRhs N lam R ell u) hc
    (feResidual_fasCoarseRhs_of_feResidual_eq_zero R hu)

/-- FAS coarse-mesh correction `w^h ↦ w^h + P(u^{2h} - R w^h)`. -/
def fasCoarseCorrection (N : ℕ)
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (w : unitP1Submodule (2 * N + 1)) (uCoarse : unitP1Submodule N) :
    unitP1Submodule (2 * N + 1) :=
  w + prolongation N (uCoarse - R w)

/-- When `u^{2h} = R w^h`, the FAS coarse-mesh correction leaves `w^h` unchanged. -/
@[simp, grind =]
theorem fasCoarseCorrection_self (N : ℕ)
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (w : unitP1Submodule (2 * N + 1)) :
    fasCoarseCorrection N R w (R w) = w := by
  simp [fasCoarseCorrection]

/-- Two-level FAS cycle (`\textsc{fas-twolevel}`): `down` forward NGS sweeps, FAS coarse RHS
assembly, `coarse` forward NGS sweeps on the coarse mesh, coarse-grid correction `w^h + P(w^{2h} -
R w^h)`, and `up` backward NGS sweeps. -/
def fasTwoLevel (N : ℕ) (lam : ℝ)
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (niters down coarse up : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1)))
    (w : unitP1Submodule (2 * N + 1)) : unitP1Submodule (2 * N + 1) :=
  let w₁ := ngsSmoothForward (2 * N + 1) lam ell niters down w
  let ellCoarse := fasCoarseRhs N lam R ell w₁
  let wCoarse := ngsSmoothForward N lam ellCoarse niters coarse (R w₁)
  let w₂ := fasCoarseCorrection N R w₁ wCoarse
  ngsSmoothBackward (2 * N + 1) lam ell niters up w₂

/-- **Two-level FAS fixed-point theorem**: every exact discrete finite element solution
(`r^h(u^h) = 0`) with nonvanishing fine and coarse nodal derivatives is a fixed point of
`fasTwoLevel`. -/
theorem fasTwoLevel_fixedPoint_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (niters down coarse up : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))} {u : unitP1Submodule (2 * N + 1)}
    (hu : feResidual (2 * N + 1) lam ell u = 0)
    (hderivFine : ∀ p : Fin (2 * N + 1), ngsScalarPhiDeriv (2 * N + 1) lam u p 0 ≠ 0)
    (hderivCoarse : ∀ p : Fin N, ngsScalarPhiDeriv N lam (R u) p 0 ≠ 0) :
    fasTwoLevel N lam R niters down coarse up ell u = u := by
  dsimp only [fasTwoLevel]
  rw [ngsSmoothForward_of_feResidual_eq_zero hu hderivFine niters down,
    ngsSmoothForward_of_feResidual_eq_zero (feResidual_fasCoarseRhs_of_feResidual_eq_zero R hu)
      hderivCoarse niters coarse,
    fasCoarseCorrection_self,
    ngsSmoothBackward_of_feResidual_eq_zero hu hderivFine niters up]

/-- For `λ ≤ 0`, every exact discrete finite element solution (`r^h(u^h) = 0`) is unconditionally
a fixed point of `fasTwoLevel`. -/
theorem fasTwoLevel_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) (R : unitP1Submodule (2 * N + 1) →ₗ[ℝ] unitP1Submodule N)
    (niters down coarse up : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))} {u : unitP1Submodule (2 * N + 1)}
    (hu : feResidual (2 * N + 1) lam ell u = 0) :
    fasTwoLevel N lam R niters down coarse up ell u = u :=
  fasTwoLevel_fixedPoint_of_feResidual_eq_zero R niters down coarse up hu
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne)
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam (R u) p 0).ne)

/-! ### Section 6: Dyadic Mesh Hierarchy, Recursive V-Cycle, `P̂`, and F-Cycle -/

/-- Number of interior nodes at level `k` of a dyadic mesh hierarchy starting from `N₀` interior
nodes (`m₀ = N₀ + 1` subintervals) at level `0`:
`N_0 = N₀`, `N_{k+1} = 2 N_k + 1`. -/
def dyadicNodes (N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀
  | k + 1 => 2 * dyadicNodes N₀ k + 1

/-- Base case `dyadicNodes N₀ 0 = N₀`. -/
@[simp, grind =]
theorem dyadicNodes_zero (N₀ : ℕ) : dyadicNodes N₀ 0 = N₀ := rfl

/-- Refinement recurrence `dyadicNodes N₀ (k + 1) = 2 * dyadicNodes N₀ k + 1`. -/
@[simp, grind =]
theorem dyadicNodes_succ (N₀ k : ℕ) :
    dyadicNodes N₀ (k + 1) = 2 * dyadicNodes N₀ k + 1 := rfl

/-- Number of subintervals `m_k = N_k + 1 = 2^k (N₀ + 1)` at hierarchy level `k`. -/
theorem dyadicElements_eq (N₀ k : ℕ) :
    dyadicNodes N₀ k + 1 = 2 ^ k * (N₀ + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc dyadicNodes N₀ (k + 1) + 1
        = 2 * (dyadicNodes N₀ k + 1) := by rw [dyadicNodes_succ]; ring
      _ = 2 * (2 ^ k * (N₀ + 1)) := by rw [ih]
      _ = 2 ^ (k + 1) * (N₀ + 1) := by ring

/-- Dyadic mesh spacing `h_k = h_0 / 2^k`. -/
theorem meshStep_dyadicNodes_eq (N₀ k : ℕ) :
    meshStep (dyadicNodes N₀ k) = meshStep N₀ / (2 : ℝ) ^ k := by
  rw [meshStep_def, meshStep_def]
  have hel : ((dyadicNodes N₀ k : ℝ) + 1) = (2 : ℝ) ^ k * ((N₀ : ℝ) + 1) := by
    exact_mod_cast dyadicElements_eq N₀ k
  rw [hel, div_div, mul_comm ((N₀ : ℝ) + 1)]

/-- Recursive multilevel FAS V-cycle (`\textsc{fas-vcycle}`) on a dyadic hierarchy rooted at
coarsest mesh `N₀` up to level `k`. -/
def fasVCycle (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up : ℕ) :
    ∀ k : ℕ, Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ k)) →
      unitP1Submodule (dyadicNodes N₀ k) → unitP1Submodule (dyadicNodes N₀ k)
  | 0, ell, w => ngsSmoothForward N₀ lam ell niters coarse w
  | k + 1, ell, w =>
    let w₁ := ngsSmoothForward (dyadicNodes N₀ (k + 1)) lam ell niters down w
    let ellCoarse := fasCoarseRhs (dyadicNodes N₀ k) lam (R k) ell w₁
    let wCoarse := fasVCycle N₀ lam R niters down coarse up k ellCoarse (R k w₁)
    let w₂ := fasCoarseCorrection (dyadicNodes N₀ k) (R k) w₁ wCoarse
    ngsSmoothBackward (dyadicNodes N₀ (k + 1)) lam ell niters up w₂

private lemma fasVCycle_succ (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up k : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ (k + 1))))
    (w : unitP1Submodule (dyadicNodes N₀ (k + 1))) :
    fasVCycle N₀ lam R niters down coarse up (k + 1) ell w =
      let w₁ := ngsSmoothForward (dyadicNodes N₀ (k + 1)) lam ell niters down w
      let ellCoarse := fasCoarseRhs (dyadicNodes N₀ k) lam (R k) ell w₁
      let wCoarse := fasVCycle N₀ lam R niters down coarse up k ellCoarse (R k w₁)
      let w₂ := fasCoarseCorrection (dyadicNodes N₀ k) (R k) w₁ wCoarse
      ngsSmoothBackward (dyadicNodes N₀ (k + 1)) lam ell niters up w₂ := rfl

/-- Nondegeneracy of the scalar Newton derivatives along a dyadic FAS V-cycle hierarchy:
at every level `j ≤ k`, all nodal derivatives `φ'_p(0)` of the restricted iterate are
nonvanishing. -/
def FasVCycleNondegDeriv (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k)) :
    ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ k) → Prop
  | 0, u => ∀ p : Fin N₀, ngsScalarPhiDeriv N₀ lam u p 0 ≠ 0
  | k + 1, u =>
    (∀ p : Fin (dyadicNodes N₀ (k + 1)),
      ngsScalarPhiDeriv (dyadicNodes N₀ (k + 1)) lam u p 0 ≠ 0) ∧
    FasVCycleNondegDeriv N₀ lam R k (R k u)

/-- Base case of `FasVCycleNondegDeriv` at level `0`. -/
theorem fasVCycleNondegDeriv_zero (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (u : unitP1Submodule N₀) :
    FasVCycleNondegDeriv N₀ lam R 0 u ↔
      ∀ p : Fin N₀, ngsScalarPhiDeriv N₀ lam u p 0 ≠ 0 := Iff.rfl

/-- Inductive step of `FasVCycleNondegDeriv` at level `k + 1`. -/
theorem fasVCycleNondegDeriv_succ (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (k : ℕ) (u : unitP1Submodule (dyadicNodes N₀ (k + 1))) :
    FasVCycleNondegDeriv N₀ lam R (k + 1) u ↔
      (∀ p : Fin (dyadicNodes N₀ (k + 1)),
        ngsScalarPhiDeriv (dyadicNodes N₀ (k + 1)) lam u p 0 ≠ 0) ∧
      FasVCycleNondegDeriv N₀ lam R k (R k u) := Iff.rfl

/-- For `λ ≤ 0`, every iterate `u` satisfies `FasVCycleNondegDeriv` at every hierarchy level `k`. -/
theorem fasVCycleNondegDeriv_of_lam_nonpos (N₀ : ℕ) {lam : ℝ} (hlam : lam ≤ 0)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k)) :
    ∀ (k : ℕ) (u : unitP1Submodule (dyadicNodes N₀ k)),
      FasVCycleNondegDeriv N₀ lam R k u
  | 0, u => fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne
  | k + 1, u =>
    ⟨fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne,
      fasVCycleNondegDeriv_of_lam_nonpos N₀ hlam R k (R k u)⟩

/-- **Multilevel FAS V-cycle fixed-point theorem**: on every hierarchy level `k`, any exact
discrete finite element solution (`r^k(u^k) = 0`) satisfying `FasVCycleNondegDeriv` is fixed by
`fasVCycle`. -/
theorem fasVCycle_fixedPoint_of_feResidual_eq_zero (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up : ℕ) :
    ∀ (k : ℕ) {ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ k))}
      {u : unitP1Submodule (dyadicNodes N₀ k)},
      feResidual (dyadicNodes N₀ k) lam ell u = 0 →
      FasVCycleNondegDeriv N₀ lam R k u →
      fasVCycle N₀ lam R niters down coarse up k ell u = u
  | 0, _, _, hu, hderiv => ngsSmoothForward_of_feResidual_eq_zero hu hderiv niters coarse
  | k + 1, ell, u, hu, hderiv => by
    rcases hderiv with ⟨hderivFine, hderivCoarse⟩
    rw [fasVCycle_succ]
    dsimp only
    rw [ngsSmoothForward_of_feResidual_eq_zero hu hderivFine niters down]
    have hcoarse : fasVCycle N₀ lam R niters down coarse up k
        (fasCoarseRhs (dyadicNodes N₀ k) lam (R k) ell u) (R k u) = R k u :=
      fasVCycle_fixedPoint_of_feResidual_eq_zero N₀ lam R niters down coarse up k
        (feResidual_fasCoarseRhs_of_feResidual_eq_zero (R k) hu) hderivCoarse
    have hcorr : fasCoarseCorrection (dyadicNodes N₀ k) (R k) u
        (fasVCycle N₀ lam R niters down coarse up k
          (fasCoarseRhs (dyadicNodes N₀ k) lam (R k) ell u) (R k u)) = u :=
      (congrArg (fasCoarseCorrection (dyadicNodes N₀ k) (R k) u) hcoarse).trans
        (fasCoarseCorrection_self (dyadicNodes N₀ k) (R k) u)
    exact (congrArg (ngsSmoothBackward (dyadicNodes N₀ (k + 1)) lam ell niters up) hcorr).trans
      (ngsSmoothBackward_of_feResidual_eq_zero hu hderivFine niters up)

/-- For `λ ≤ 0`, every exact discrete finite element solution (`r^k(u^k) = 0`) is unconditionally
fixed by `fasVCycle` at every hierarchy level `k`. -/
theorem fasVCycle_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos (N₀ : ℕ) {lam : ℝ}
    (hlam : lam ≤ 0)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up k : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ k))}
    {u : unitP1Submodule (dyadicNodes N₀ k)}
    (hu : feResidual (dyadicNodes N₀ k) lam ell u = 0) :
    fasVCycle N₀ lam R niters down coarse up k ell u = u :=
  fasVCycle_fixedPoint_of_feResidual_eq_zero N₀ lam R niters down coarse up k hu
    (fasVCycleNondegDeriv_of_lam_nonpos N₀ hlam R k u)

/-- Euclidean nodal norm `‖r‖ = (∑_p (r[ψ_p])²)^{1/2}` of a dual functional on `S^h`, used in
the stopping criteria of `\textsc{fas-solver}` and `\textsc{ngsonly}`. -/
def functionalVecNorm (M : ℕ) (r : Module.Dual ℝ (unitP1Submodule M)) : ℝ :=
  Real.sqrt (∑ p : Fin M, (r (unitP1Basis M p)) ^ 2)

/-- The zero functional has `functionalVecNorm M 0 = 0`. -/
@[simp, grind =]
theorem functionalVecNorm_zero (M : ℕ) : functionalVecNorm M 0 = 0 := by
  simp [functionalVecNorm]

/-- Bounded iteration loop stopping early once `resNorm w' < tol`. -/
def iterateWithTol {α : Type*} (step : α → α) (resNorm : α → ℝ) (tol : ℝ) :
    ℕ → α → α
  | 0, w => w
  | s + 1, w =>
    let w' := step w
    if resNorm w' < tol then w' else iterateWithTol step resNorm tol s w'

private lemma iterateWithTol_fixed {α : Type*} (step : α → α) (resNorm : α → ℝ) (tol : ℝ)
    {u : α} (hu : step u = u) (s : ℕ) :
    iterateWithTol step resNorm tol s u = u := by
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only [iterateWithTol]
    rw [hu]
    split_ifs
    · rfl
    · exact ih

/-- Iterated FAS V-cycle solver (`\textsc{fas-solver}`) executing up to `cyclemax` V-cycles on
level `K` with early relative-residual termination `‖r^K(w^K)‖ < rtol * r₀`. -/
def fasSolver (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up : ℕ) (rtol : ℝ) (cyclemax K : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ K)))
    (w : unitP1Submodule (dyadicNodes N₀ K)) : unitP1Submodule (dyadicNodes N₀ K) :=
  let r₀ := functionalVecNorm (dyadicNodes N₀ K) (feResidual (dyadicNodes N₀ K) lam ell w)
  iterateWithTol
    (fasVCycle N₀ lam R niters down coarse up K ell)
    (fun z ↦ functionalVecNorm (dyadicNodes N₀ K) (feResidual (dyadicNodes N₀ K) lam ell z))
    (rtol * r₀) cyclemax w

/-- Every exact discrete finite element solution (`r^K(u^K) = 0`) satisfying
`FasVCycleNondegDeriv` is fixed by `fasSolver`. -/
theorem fasSolver_fixedPoint_of_feResidual_eq_zero (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up : ℕ) (rtol : ℝ) (cyclemax K : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ K))}
    {u : unitP1Submodule (dyadicNodes N₀ K)}
    (hu : feResidual (dyadicNodes N₀ K) lam ell u = 0)
    (hderiv : FasVCycleNondegDeriv N₀ lam R K u) :
    fasSolver N₀ lam R niters down coarse up rtol cyclemax K ell u = u := by
  dsimp only [fasSolver]
  exact iterateWithTol_fixed _ _ _
    (fasVCycle_fixedPoint_of_feResidual_eq_zero N₀ lam R niters down coarse up K hu hderiv) cyclemax

/-- For `λ ≤ 0`, every exact discrete finite element solution (`r^K(u^K) = 0`) is unconditionally
fixed by `fasSolver`. -/
theorem fasSolver_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos (N₀ : ℕ) {lam : ℝ}
    (hlam : lam ≤ 0)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up : ℕ) (rtol : ℝ) (cyclemax K : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes N₀ K))}
    {u : unitP1Submodule (dyadicNodes N₀ K)}
    (hu : feResidual (dyadicNodes N₀ K) lam ell u = 0) :
    fasSolver N₀ lam R niters down coarse up rtol cyclemax K ell u = u :=
  fasSolver_fixedPoint_of_feResidual_eq_zero N₀ lam R niters down coarse up rtol cyclemax K hu
    (fasVCycleNondegDeriv_of_lam_nonpos N₀ hlam R K u)

/-- **Enhanced prolongation `P̂`**: applies standard prolongation `P w^{2h}` and then sweeps once
through the *new* fine-mesh nodes (even `0`-based indices `2q`) with scalar Newton–NGS updates
without modifying any coarse-mesh nodal value. -/
def enhancedProlongation (N : ℕ) (lam : ℝ)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))) (niters : ℕ)
    (w : unitP1Submodule N) : unitP1Submodule (2 * N + 1) :=
  (List.finRange (N + 1)).foldl
    (fun z q ↦ ngsPointUpdate (2 * N + 1) lam ell niters z ⟨2 * q.1, by omega⟩)
    (prolongation N w)

private lemma foldl_even_ngsPointUpdate_odd_coord {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))} {niters : ℕ}
    (qs : List (Fin (N + 1))) (z : unitP1Submodule (2 * N + 1)) (r : Fin N) :
    (unitP1CoordEquiv (2 * N + 1)).symm
        (qs.foldl (fun w q ↦ ngsPointUpdate (2 * N + 1) lam ell niters w ⟨2 * q.1, by omega⟩) z)
        ⟨2 * r.1 + 1, by omega⟩ =
      (unitP1CoordEquiv (2 * N + 1)).symm z ⟨2 * r.1 + 1, by omega⟩ := by
  induction qs generalizing z with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    refine coordEquiv_symm_ngsPointUpdate_of_ne (2 * N + 1) lam ell niters z ?_
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega

/-- **Coarse-node preservation of `P̂`**: enhanced prolongation `P̂` preserves every coarse-mesh
nodal value (`R_in (P̂ w) = w`). -/
theorem injRestriction_enhancedProlongation (N : ℕ) (lam : ℝ)
    (ell : Module.Dual ℝ (unitP1Submodule (2 * N + 1))) (niters : ℕ)
    (w : unitP1Submodule N) :
    injRestriction N (enhancedProlongation N lam ell niters w) = w := by
  have h1 : injRestriction N (enhancedProlongation N lam ell niters w) =
      injRestriction N (prolongation N w) := by
    apply (unitP1CoordEquiv N).symm.injective
    ext r
    rw [coordEquiv_symm_injRestriction_apply, coordEquiv_symm_injRestriction_apply,
      enhancedProlongation, foldl_even_ngsPointUpdate_odd_coord]
  rw [h1, injRestriction_prolongation]

/-- FAS multigrid F-cycle (`\textsc{fas-fcycle}`): solves on the coarsest level `0` from `w⁰ = 0`
and ascends levels `k = 1, …, K` via enhanced prolongation `P̂` followed by a V-cycle at each
level. -/
def fasFCycle (N₀ : ℕ) (lam : ℝ)
    (R : ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes N₀ k))
    (niters down coarse up : ℕ) (g : ℝ → ℝ) :
    ∀ k : ℕ, unitP1Submodule (dyadicNodes N₀ k)
  | 0 => ngsSmoothForward N₀ lam (feRhsFunctional N₀ g) niters coarse 0
  | k + 1 =>
    let ellNext := feRhsFunctional (dyadicNodes N₀ (k + 1)) g
    let wInit := enhancedProlongation (dyadicNodes N₀ k) lam ellNext niters
      (fasFCycle N₀ lam R niters down coarse up g k)
    fasVCycle N₀ lam R niters down coarse up (k + 1) ellNext wInit

/-! ### Section 7: Single-Level NGS Solver (`\textsc{ngsonly}`) -/

/-- Single-level nonlinear Gauss–Seidel solver (`\textsc{ngsonly}`) executing up to `cyclemax`
forward NGS sweeps with early relative-residual termination `‖r^K(w^K)‖ < rtol * r₀`. -/
def ngsOnly (M : ℕ) (lam : ℝ) (niters : ℕ) (rtol : ℝ) (cyclemax : ℕ)
    (ell : Module.Dual ℝ (unitP1Submodule M)) (w : unitP1Submodule M) : unitP1Submodule M :=
  let r₀ := functionalVecNorm M (feResidual M lam ell w)
  iterateWithTol
    (ngsSweepForward M lam ell niters)
    (fun z ↦ functionalVecNorm M (feResidual M lam ell z))
    (rtol * r₀) cyclemax w

/-- Every exact discrete finite element solution (`r^K(u^K) = 0`) with nonvanishing nodal
derivatives `φ'_p(0)` is fixed by `ngsOnly`. -/
theorem ngsOnly_fixedPoint_of_feResidual_eq_zero {M : ℕ} {lam : ℝ}
    (niters : ℕ) (rtol : ℝ) (cyclemax : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule M)} {u : unitP1Submodule M}
    (hu : feResidual M lam ell u = 0)
    (hderiv : ∀ p : Fin M, ngsScalarPhiDeriv M lam u p 0 ≠ 0) :
    ngsOnly M lam niters rtol cyclemax ell u = u := by
  dsimp only [ngsOnly]
  exact iterateWithTol_fixed _ _ _ (ngsSweepForward_of_feResidual_eq_zero hu hderiv niters) cyclemax

/-- For `λ ≤ 0`, every exact discrete finite element solution (`r^K(u^K) = 0`) is unconditionally
fixed by `ngsOnly`. -/
theorem ngsOnly_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos {M : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) (niters : ℕ) (rtol : ℝ) (cyclemax : ℕ)
    {ell : Module.Dual ℝ (unitP1Submodule M)} {u : unitP1Submodule M}
    (hu : feResidual M lam ell u = 0) :
    ngsOnly M lam niters rtol cyclemax ell u = u :=
  ngsOnly_fixedPoint_of_feResidual_eq_zero niters rtol cyclemax hu
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne)

/-- Non-degenerate joint-hypothesis witness for the multilevel FAS and NGS fixed-point theorems:
on the two-level dyadic hierarchy `N₀ = 1`, `K = 1` (`3` fine interior nodes) with `λ = -1` and
full-weighting restriction `R_fw`, there exist a nonzero fine-mesh solution `u ≠ 0` and dual
functional `ℓ` satisfying `r^1(u) = 0`, `FasVCycleNondegDeriv`, and fixed-point invariance under
`fasTwoLevel`, `fasVCycle`, `fasSolver`, and `ngsOnly`. -/
theorem exists_fas_fixedPoint_nondegenerate (niters down coarse up : ℕ) (rtol : ℝ)
    (cyclemax : ℕ) :
    ∃ (ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes 1 1)))
      (u : unitP1Submodule (dyadicNodes 1 1)),
      u ≠ 0 ∧
      feResidual (dyadicNodes 1 1) (-1) ell u = 0 ∧
      FasVCycleNondegDeriv 1 (-1) (fun k ↦ fullWeightRestriction (dyadicNodes 1 k)) 1 u ∧
      fasTwoLevel 1 (-1) (fullWeightRestriction 1) niters down coarse up ell u = u ∧
      fasVCycle 1 (-1) (fun k ↦ fullWeightRestriction (dyadicNodes 1 k))
        niters down coarse up 1 ell u = u ∧
      fasSolver 1 (-1) (fun k ↦ fullWeightRestriction (dyadicNodes 1 k))
        niters down coarse up rtol cyclemax 1 ell u = u ∧
      ngsOnly (dyadicNodes 1 1) (-1) niters rtol cyclemax ell u = u := by
  let R : ∀ k : ℕ, unitP1Submodule (dyadicNodes 1 (k + 1)) →ₗ[ℝ]
      unitP1Submodule (dyadicNodes 1 k) :=
    fun k ↦ fullWeightRestriction (dyadicNodes 1 k)
  let u : unitP1Submodule (dyadicNodes 1 1) := unitP1CoordEquiv (dyadicNodes 1 1) (fun _ ↦ 1)
  let ell : Module.Dual ℝ (unitP1Submodule (dyadicNodes 1 1)) :=
    feWeakOp (dyadicNodes 1 1) (-1) u
  have hlam : (-1 : ℝ) ≤ 0 := by norm_num
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ (unitP1CoordEquiv (dyadicNodes 1 1)).symm x ⟨0, by decide⟩) h0
    dsimp only [u] at h1
    rw [LinearEquiv.symm_apply_apply (unitP1CoordEquiv (dyadicNodes 1 1)),
      map_zero (unitP1CoordEquiv (dyadicNodes 1 1)).symm, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hres : feResidual (dyadicNodes 1 1) (-1) ell u = 0 := by
    rw [feResidual_def]
    exact sub_self ell
  have hderiv : FasVCycleNondegDeriv 1 (-1) R 1 u :=
    fasVCycleNondegDeriv_of_lam_nonpos 1 hlam R 1 u
  exact ⟨ell, u, hu_ne, hres, hderiv,
    fasTwoLevel_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos hlam (fullWeightRestriction 1)
      niters down coarse up hres,
    fasVCycle_fixedPoint_of_feResidual_eq_zero 1 (-1) R niters down coarse up 1 hres hderiv,
    fasSolver_fixedPoint_of_feResidual_eq_zero 1 (-1) R niters down coarse up rtol cyclemax 1
      hres hderiv,
    ngsOnly_fixedPoint_of_feResidual_eq_zero_of_lam_nonpos hlam niters rtol cyclemax hres⟩

/-! ### Section 8: Exact Work-Unit (WU) Complexity and `K → ∞` Limits -/

/-- Work units (WU) of a single `V(down, up)` cycle with `coarse` coarse-grid sweeps on a
`K`-level hierarchy (levels `0, …, K`), where one sweep at level `j` costs `2^{-(K - j)}` WU. -/
def vcycleWU (down up coarse K : ℕ) : ℝ :=
  (((down : ℝ) + up) * ∑ i ∈ Finset.range K, ((1 / 2 : ℝ) ^ i)) +
    (coarse : ℝ) * ((1 / 2 : ℝ) ^ K)

/-- **Closed-form geometric series for `vcycleWU`**:
`vcycleWU down up coarse K = 2 * (down + up) * (1 - (1/2)^K) + coarse * (1/2)^K`. -/
theorem vcycleWU_eq (down up coarse K : ℕ) :
    vcycleWU down up coarse K =
      2 * ((down : ℝ) + up) * (1 - (1 / 2 : ℝ) ^ K) + (coarse : ℝ) * ((1 / 2 : ℝ) ^ K) := by
  rw [vcycleWU, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

/-- **Asymptotic `K → ∞` work units for `Z` `V(down, up)` cycles**:
converges to `2 (down + up) Z`. -/
theorem tendsto_vcycleWU (down up coarse Z : ℕ) :
    Tendsto (fun K ↦ (Z : ℝ) * vcycleWU down up coarse K) atTop
      (nhds (2 * ((down : ℝ) + up) * Z)) := by
  have heq : (fun K ↦ (Z : ℝ) * vcycleWU down up coarse K) =
      fun K ↦ (Z : ℝ) * (2 * ((down : ℝ) + up) * (1 - (1 / 2 : ℝ) ^ K) +
        (coarse : ℝ) * ((1 / 2 : ℝ) ^ K)) :=
    funext fun K ↦ by rw [vcycleWU_eq]
  rw [heq]
  have hpow : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun K : ℕ ↦
      (Z : ℝ) * (2 * ((down : ℝ) + up) * (1 - (1 / 2 : ℝ) ^ K) +
        (coarse : ℝ) * ((1 / 2 : ℝ) ^ K))) atTop
      (nhds ((Z : ℝ) * (2 * ((down : ℝ) + up) * (1 - 0) + (coarse : ℝ) * 0))) := by
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)).add
        (tendsto_const_nhds.mul hpow))
  convert hlim using 2
  ring

/-- Asymptotic `K → ∞` work units for `Z` `V(1, 1)` cycles equal `4Z`. -/
theorem tendsto_vcycleWU_one_one (coarse Z : ℕ) :
    Tendsto (fun K ↦ (Z : ℝ) * vcycleWU 1 1 coarse K) atTop (nhds (4 * (Z : ℝ))) := by
  convert tendsto_vcycleWU 1 1 coarse Z using 2
  push_cast
  ring

/-- Work units (WU) of a single `F(down, up)` cycle on a `K`-level hierarchy:
`coarse` sweeps at level `0` plus, for each level `k ∈ {1, …, K}`, one enhanced prolongation `P̂`
(costing `1/2` of a level-`k` sweep) and one level-`k` `V(down, up)` cycle. -/
def fcycleWU (down up coarse K : ℕ) : ℝ :=
  (coarse : ℝ) * ((1 / 2 : ℝ) ^ K) +
    ∑ i ∈ Finset.range K,
      ((1 / 2 : ℝ) ^ (K - 1 - i)) * ((1 / 2 : ℝ) + vcycleWU down up coarse (i + 1))

private lemma fcycleWU_succ (down up coarse K : ℕ) :
    fcycleWU down up coarse (K + 1) =
      (1 / 2 : ℝ) * fcycleWU down up coarse K +
        ((1 / 2 : ℝ) + vcycleWU down up coarse (K + 1)) := by
  rw [fcycleWU, fcycleWU, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    one_mul, mul_add, Finset.mul_sum]
  have h0 : (1 / 2 : ℝ) * ((coarse : ℝ) * ((1 / 2 : ℝ) ^ K)) =
      (coarse : ℝ) * ((1 / 2 : ℝ) ^ (K + 1)) := by
    rw [pow_succ']
    ring
  rw [h0, ← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < K := Finset.mem_range.mp hi
  have hsub : K - i = (K - 1 - i) + 1 := by omega
  rw [hsub, pow_succ']
  ring

/-- **Closed-form work units for `fcycleWU`**:
`fcycleWU down up coarse K = (4 * (down + up) + 1) * (1 - (1/2)^K) +
((K + 1) * coarse - 2 * (down + up) * K) * (1/2)^K`. -/
theorem fcycleWU_eq (down up coarse K : ℕ) :
    fcycleWU down up coarse K =
      (4 * ((down : ℝ) + up) + 1) * (1 - (1 / 2 : ℝ) ^ K) +
        (((K : ℝ) + 1) * coarse - 2 * ((down : ℝ) + up) * K) * ((1 / 2 : ℝ) ^ K) := by
  induction K with
  | zero =>
    simp [fcycleWU]
  | succ K ih =>
    rw [fcycleWU_succ, ih, vcycleWU_eq]
    push_cast
    rw [pow_succ']
    ring

/-- **Asymptotic `K → ∞` work units for a single `F(down, up)` cycle**: converges to
`4 (down + up) + 1` (independent of `coarse`). -/
theorem tendsto_fcycleWU (down up coarse : ℕ) :
    Tendsto (fcycleWU down up coarse) atTop (nhds (4 * ((down : ℝ) + up) + 1)) := by
  have heq : fcycleWU down up coarse =
      fun K : ℕ ↦ (4 * ((down : ℝ) + up) + 1) * (1 - (1 / 2 : ℝ) ^ K) +
        (coarse : ℝ) * ((1 / 2 : ℝ) ^ K) +
        ((coarse : ℝ) - 2 * ((down : ℝ) + up)) * ((K : ℝ) * ((1 / 2 : ℝ) ^ K)) :=
    funext fun K ↦ by rw [fcycleWU_eq]; ring
  rw [heq]
  have hpow : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlinpow : Tendsto (fun K : ℕ ↦ (K : ℝ) * (1 / 2 : ℝ) ^ K) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun K : ℕ ↦
      (4 * ((down : ℝ) + up) + 1) * (1 - (1 / 2 : ℝ) ^ K) +
        (coarse : ℝ) * ((1 / 2 : ℝ) ^ K) +
        ((coarse : ℝ) - 2 * ((down : ℝ) + up)) * ((K : ℝ) * ((1 / 2 : ℝ) ^ K))) atTop
      (nhds ((4 * ((down : ℝ) + up) + 1) * (1 - 0) + (coarse : ℝ) * 0 +
        ((coarse : ℝ) - 2 * ((down : ℝ) + up)) * 0)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)).add
      (tendsto_const_nhds.mul hpow)).add (tendsto_const_nhds.mul hlinpow)
  convert hlim using 2
  ring

/-- A single `F(1, 1)` cycle uses `9` WU in the `K → ∞` limit. -/
theorem tendsto_fcycleWU_one_one (coarse : ℕ) :
    Tendsto (fcycleWU 1 1 coarse) atTop (nhds 9) := by
  convert tendsto_fcycleWU 1 1 coarse using 2
  push_cast
  ring

/-- A single `F(1, 0)` cycle uses `5` WU in the `K → ∞` limit. -/
theorem tendsto_fcycleWU_one_zero (coarse : ℕ) :
    Tendsto (fcycleWU 1 0 coarse) atTop (nhds 5) := by
  convert tendsto_fcycleWU 1 0 coarse using 2
  push_cast
  ring

/-- `F(1, 0)` followed by `Z - 1` additional `V(1, 0)` cycles (`Z` finest-level `V(1, 0)` cycles in
total) uses `3 + 2Z` WU in the `K → ∞` limit. -/
theorem tendsto_fcycle_plus_vcycles (coarse : ℕ) (Z : ℝ) :
    Tendsto (fun K ↦ fcycleWU 1 0 coarse K + (Z - 1) * vcycleWU 1 0 coarse K) atTop
      (nhds (3 + 2 * Z)) := by
  have h1 := tendsto_fcycleWU_one_zero coarse
  have h2 : Tendsto (fun K ↦ (Z - 1) * vcycleWU 1 0 coarse K) atTop (nhds ((Z - 1) * 2)) := by
    have hv := tendsto_vcycleWU 1 0 coarse 1
    simp only [Nat.cast_one, mul_one, one_mul, Nat.cast_zero, add_zero] at hv
    exact tendsto_const_nhds.mul hv
  convert h1.add h2 using 2
  ring

/-- Exact work units of a single `V(1, 1)` cycle on a `K = 10` mesh (`m = 2048` elements). -/
theorem vcycleWU_one_one_ten_single :
    vcycleWU 1 1 1 10 = 4093 / 1024 := by
  rw [vcycleWU_eq]
  norm_num

/-- Exact work units of a single `V(1, 0)` cycle on a `K = 10` mesh (`m = 2048` elements). -/
theorem vcycleWU_one_zero_ten_single :
    vcycleWU 1 0 1 10 = 2047 / 1024 := by
  rw [vcycleWU_eq]
  norm_num

/-- Exact work units of a single `F(1, 0)` cycle on a `K = 10` mesh (`m = 2048` elements). -/
theorem fcycleWU_one_zero_ten_single :
    fcycleWU 1 0 1 10 = 2553 / 512 := by
  rw [fcycleWU_eq]
  norm_num

/-- Exact work units of `12` `V(1, 1)` cycles on a `K = 10` mesh (`12279 / 256 = 47.96484375`). -/
theorem vcycleWU_one_one_ten :
    (12 : ℝ) * vcycleWU 1 1 1 10 = 12279 / 256 := by
  rw [vcycleWU_one_one_ten_single]
  norm_num

/-- On a `K = 10` mesh, `12` `V(1, 1)` cycles use `47.96` WU to two decimal places. -/
theorem abs_twelve_mul_vcycleWU_one_one_ten_sub :
    |(12 : ℝ) * vcycleWU 1 1 1 10 - 47.96| < 0.005 := by
  rw [vcycleWU_one_one_ten]
  norm_num

/-- Exact work units of `F(1, 0)` with `Z = 3` finest-level `V(1, 0)` cycles (`F(1, 0)` plus `2`
additional `V(1, 0)` cycles) on a `K = 10` mesh (`575 / 64 = 8.984375`). -/
theorem fcycle_plus_three_vcycles_ten :
    fcycleWU 1 0 1 10 + ((3 : ℝ) - 1) * vcycleWU 1 0 1 10 = 575 / 64 := by
  rw [fcycleWU_one_zero_ten_single, vcycleWU_one_zero_ten_single]
  norm_num

/-- On a `K = 10` mesh, `F(1, 0)` with `Z = 3` finest-level `V(1, 0)` cycles uses `8.98` WU to
two decimal places. -/
theorem abs_fcycle_plus_three_vcycles_ten_sub :
    |fcycleWU 1 0 1 10 + ((3 : ℝ) - 1) * vcycleWU 1 0 1 10 - 8.98| < 0.005 := by
  rw [fcycle_plus_three_vcycles_ten]
  norm_num

/-! ### Section 9: `p`-Laplacian Liouville–Bratu Extension and Regularization -/

/-- Unregularized `p`-Laplacian Liouville–Bratu differential residual:
`-(|u'|^{p-2} u')' - λ exp(u) - g` (`p ∈ (1, ∞)`). -/
def pLaplacianLiouvilleBratuResidual (p lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun t ↦ |deriv u t| ^ (p - 2) * deriv u t) x - lam * Real.exp (u x) - g x

/-- At `p = 2`, `pLaplacianLiouvilleBratuResidual` reduces identically to the semilinear
Liouville–Bratu operator `liouvilleBratuResidual`. -/
theorem pLaplacianLiouvilleBratuResidual_two (lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) :
    pLaplacianLiouvilleBratuResidual 2 lam g u x = liouvilleBratuResidual lam g u x := by
  rw [pLaplacianLiouvilleBratuResidual, liouvilleBratuResidual_def]
  simp only [sub_self, Real.rpow_zero, one_mul]

/-- Regularized `p`-Laplacian Liouville–Bratu differential residual:
`-((|u'|^2 + ε)^{(p-2)/2} u')' - λ exp(u) - g` (`ε > 0`, `p ∈ (1, ∞)`). -/
def regPLaplacianLiouvilleBratuResidual (p eps lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun t ↦ ((deriv u t) ^ 2 + eps) ^ ((p - 2) / 2) * deriv u t) x -
    lam * Real.exp (u x) - g x

/-- At `p = 2` (for any regularization parameter `ε`), `regPLaplacianLiouvilleBratuResidual`
reduces identically to the semilinear Liouville–Bratu operator `liouvilleBratuResidual`. -/
theorem regPLaplacianLiouvilleBratuResidual_two (eps lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) :
    regPLaplacianLiouvilleBratuResidual 2 eps lam g u x = liouvilleBratuResidual lam g u x := by
  rw [regPLaplacianLiouvilleBratuResidual, liouvilleBratuResidual_def]
  simp only [sub_self, zero_div, Real.rpow_zero, one_mul]

/-- At `ε = 0`, `regPLaplacianLiouvilleBratuResidual` coincides identically with the unregularized
`p`-Laplacian Liouville–Bratu residual `pLaplacianLiouvilleBratuResidual`. -/
theorem regPLaplacianLiouvilleBratuResidual_zero (p lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) :
    regPLaplacianLiouvilleBratuResidual p 0 lam g u x =
      pLaplacianLiouvilleBratuResidual p lam g u x := by
  rw [regPLaplacianLiouvilleBratuResidual, pLaplacianLiouvilleBratuResidual]
  have hfun : (fun t ↦ ((deriv u t) ^ 2 + 0) ^ ((p - 2) / 2) * deriv u t) =
      fun t ↦ |deriv u t| ^ (p - 2) * deriv u t := by
    funext t
    rw [add_zero, ← sq_abs (deriv u t), ← Real.rpow_natCast |deriv u t| 2,
      ← Real.rpow_mul (abs_nonneg (deriv u t)), Nat.cast_ofNat,
      mul_div_cancel₀ (p - 2) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hfun]

end Papers.arxiv_2101_05408
