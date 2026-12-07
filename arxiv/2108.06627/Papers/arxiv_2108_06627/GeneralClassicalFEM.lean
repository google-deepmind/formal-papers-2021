/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2108_06627.ClassicalFEM
public import Papers.arxiv_2108_06627.GeneralBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Classical `P¹` Finite Element Method for General Linear Boundary Conditions

Formalization of Section 2 (lines 163–216) of Baiying Dong and Zhilin Li,
*A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627) for general well-posed linear boundary
conditions (`EndpointBC`: Dirichlet, Neumann, Robin, mixed, and inhomogeneous), complementing the
homogeneous Dirichlet specialization in `Papers.arxiv_2108_06627.ClassicalFEM`:

* All-node `P¹` hat basis functions `hatBasisW1p` in `H¹(x_l, x_r)` (`j : Fin (N + 2)`).
* Free-node count `freeNodeCount bcL bcR N ∈ {N, N + 1, N + 2}` (matching `M = n - 1, n, n + 1`
  in line 200) and conforming test subspace `p1BVPTestSubmodule ⊂ bvpTestSubmodule`.
* Symmetric positive-definite tridiagonal stiffness matrix `p1BVPStiffnessMatrixSL`, discrete
  Dirichlet boundary lift `p1BVPDirichletLift`, load vector `p1BVPLoadVecSL`, and classical `P¹`
  Galerkin solution `p1BVPGalerkinSol`.
* Boundary-unconstrained nodal `P¹` interpolant `nodalP1InterpW1p` (`O(h)` `H¹`, `O(h²)` `L²` on
  `H²(x_l, x_r)`), general-BC Aubin–Nitsche duality `aubin_nitsche_sturmLiouvilleBVP_le`, and
  optimal `p1BVPGalerkinSol_convergence`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108_06627v1`), Section 2
  (Section 2, lines 163–216).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval Matrix NNReal
  Topology

section GeneralClassicalP1FEM

/-! ### 1. All-Node `P¹` Basis in `H¹(xl, xr)` and Free-Node Test Space -/

/-- All-node `P¹` hat basis function `j : Fin (N + 2)` lifted into `H¹(xl, xr)`. -/
def hatBasisW1p {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (exists_w1p_of_subdivision_hasDerivAt hlr hmesh (continuousOn_globalHatBasis hmesh j)
    (memLp_globalHatBasisDeriv xl xr mesh j)
    (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono j)).choose

theorem value_hatBasisW1p_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    (W1p.value (hatBasisW1p hlr hmesh j) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      globalHatBasis mesh j :=
  (exists_w1p_of_subdivision_hasDerivAt hlr hmesh (continuousOn_globalHatBasis hmesh j)
    (memLp_globalHatBasisDeriv xl xr mesh j)
    (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono j)).choose_spec.1

theorem gradient_hatBasisW1p_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    (W1p.gradient (hatBasisW1p hlr hmesh j) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      globalHatBasisDeriv mesh j :=
  (exists_w1p_of_subdivision_hasDerivAt hlr hmesh (continuousOn_globalHatBasis hmesh j)
    (memLp_globalHatBasisDeriv xl xr mesh j)
    (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono j)).choose_spec.2.1

@[grind =]
theorem intervalRepresentativeL_hatBasisW1p {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) (t : Icc xl xr) :
    W1p.intervalRepresentativeL hlr (hatBasisW1p hlr hmesh j) t = globalHatBasis mesh j t :=
  (exists_w1p_of_subdivision_hasDerivAt hlr hmesh (continuousOn_globalHatBasis hmesh j)
    (memLp_globalHatBasisDeriv xl xr mesh j)
    (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono j)).choose_spec.2.2.1 t

theorem leftTraceCLM_hatBasisW1p {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    leftTraceCLM hlr (hatBasisW1p hlr hmesh j) = if j = 0 then 1 else 0 := by
  rw [leftTraceCLM_apply, intervalRepresentativeL_hatBasisW1p hlr hmesh j]
  dsimp only
  rw [← hmesh.isIntervalSubdivision.apply_zero, globalHatBasis_knot hmesh.strictMono]

theorem rightTraceCLM_hatBasisW1p {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    rightTraceCLM hlr (hatBasisW1p hlr hmesh j) = if j = Fin.last (N + 1) then 1 else 0 := by
  rw [rightTraceCLM_apply, intervalRepresentativeL_hatBasisW1p hlr hmesh j]
  dsimp only
  rw [← hmesh.isIntervalSubdivision.apply_last, globalHatBasis_knot hmesh.strictMono]

/-- Interior `hatBasisW1p` coincides with `hatBasisH10`. -/
theorem hatBasisW1p_interior_eq {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) :
    hatBasisW1p hlr hmesh i.succ.castSucc = (hatBasisH10 hlr hmesh i :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
  apply W1p.ext_value
  exact Lp.ext ((value_hatBasisW1p_ae hlr hmesh i.succ.castSucc).trans
    (value_hatBasisH10_ae hlr hmesh i).symm)

/-- Number of free degrees of freedom `M ∈ {N, N + 1, N + 2}` (line 200: `n - 1, n, or n + 1`
for `n = N + 1` subintervals) determined by `bcL` and `bcR`. -/
@[expose] def freeNodeCount (bcL bcR : EndpointBC) (N : ℕ) : ℕ :=
  match bcL.isDirichlet, bcR.isDirichlet with
  | true, true => N
  | true, false => N + 1
  | false, true => N + 1
  | false, false => N + 2

/-- Starting mesh index (`1` if `bcL` is Dirichlet, `0` otherwise) for free basis functions. -/
@[expose] def freeNodeOffset (bcL : EndpointBC) : ℕ :=
  if bcL.isDirichlet then 1 else 0

theorem freeNodeCount_add_offsets (bcL bcR : EndpointBC) (N : ℕ) :
    freeNodeCount bcL bcR N + freeNodeOffset bcL + (if bcR.isDirichlet then 1 else 0) = N + 2 := by
  cases hL : bcL.isDirichlet <;> cases hR : bcR.isDirichlet <;>
    simp [freeNodeCount, freeNodeOffset, hL, hR]

/-- Order-preserving embedding of free basis indices `Fin (freeNodeCount bcL bcR N)` into
mesh nodes `Fin (N + 2)`. -/
@[expose] def freeNodeIndex (bcL bcR : EndpointBC) {N : ℕ}
    (i : Fin (freeNodeCount bcL bcR N)) : Fin (N + 2) :=
  ⟨i.1 + freeNodeOffset bcL, by
    have hsum := freeNodeCount_add_offsets bcL bcR N
    omega⟩

theorem freeNodeIndex_val (bcL bcR : EndpointBC) {N : ℕ} (i : Fin (freeNodeCount bcL bcR N)) :
    (freeNodeIndex bcL bcR i).1 = i.1 + freeNodeOffset bcL := by
  rfl

theorem strictMono_freeNodeIndex (bcL bcR : EndpointBC) (N : ℕ) :
    StrictMono (freeNodeIndex bcL bcR (N := N)) := by
  intro a b hab
  exact Fin.lt_def.2 (by simp only [freeNodeIndex_val]; exact Nat.add_lt_add_right hab _)

theorem freeNodeIndex_injective (bcL bcR : EndpointBC) (N : ℕ) :
    Function.Injective (freeNodeIndex bcL bcR (N := N)) :=
  (strictMono_freeNodeIndex bcL bcR N).injective

theorem freeNodeIndex_ne_zero_of_isDirichlet {bcL bcR : EndpointBC} {N : ℕ}
    (hL : bcL.isDirichlet = true) (i : Fin (freeNodeCount bcL bcR N)) :
    freeNodeIndex bcL bcR i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [freeNodeIndex_val, freeNodeOffset, hL, ↓reduceIte, Fin.val_zero] at hv
  omega

theorem freeNodeIndex_ne_last_of_isDirichlet {bcL bcR : EndpointBC} {N : ℕ}
    (hR : bcR.isDirichlet = true) (i : Fin (freeNodeCount bcL bcR N)) :
    freeNodeIndex bcL bcR i ≠ Fin.last (N + 1) := by
  intro h
  have hv := congrArg Fin.val h
  have hsum := freeNodeCount_add_offsets bcL bcR N
  simp only [freeNodeIndex_val, Fin.val_last, hR, ↓reduceIte] at hv hsum
  omega

theorem mem_range_freeNodeIndex_iff {bcL bcR : EndpointBC} {N : ℕ} (m : Fin (N + 2)) :
    m ∈ Set.range (freeNodeIndex bcL bcR (N := N)) ↔
      (bcL.isDirichlet = true → m ≠ 0) ∧
      (bcR.isDirichlet = true → m ≠ Fin.last (N + 1)) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun hL ↦ freeNodeIndex_ne_zero_of_isDirichlet hL i,
      fun hR ↦ freeNodeIndex_ne_last_of_isDirichlet hR i⟩
  · rintro ⟨hmL, hmR⟩
    have hsum := freeNodeCount_add_offsets bcL bcR N
    have hlo : freeNodeOffset bcL ≤ m.1 := by
      cases hL : bcL.isDirichlet
      · simp [freeNodeOffset, hL]
      · simp only [freeNodeOffset, hL, ↓reduceIte]
        exact Nat.pos_of_ne_zero fun h ↦ hmL hL (Fin.ext h)
    have hhi : m.1 - freeNodeOffset bcL < freeNodeCount bcL bcR N := by
      cases hR : bcR.isDirichlet
      · simp only [hR, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
        omega
      · simp only [hR, ↓reduceIte] at hsum
        have hne : m.1 ≠ N + 1 := fun h ↦ hmR hR (Fin.ext h)
        omega
    refine ⟨⟨m.1 - freeNodeOffset bcL, hhi⟩, Fin.ext ?_⟩
    simp only [freeNodeIndex_val]
    omega

theorem hatBasisW1p_free_mem_bvpTestSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    hatBasisW1p hlr hmesh (freeNodeIndex bcL bcR i) ∈ bvpTestSubmodule hlr bcL bcR := by
  rw [mem_bvpTestSubmodule_iff]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · rw [leftTraceCLM_hatBasisW1p hlr hmesh, ite_eq_right]
    exact freeNodeIndex_ne_zero_of_isDirichlet hL i
  · rw [rightTraceCLM_hatBasisW1p hlr hmesh, ite_eq_right]
    exact freeNodeIndex_ne_last_of_isDirichlet hR i

/-- Free `P¹` hat basis function `i : Fin (freeNodeCount bcL bcR N)` inside `bvpTestSubmodule`. -/
def hatBasisBVP {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    bvpTestSubmodule hlr bcL bcR :=
  ⟨hatBasisW1p hlr hmesh (freeNodeIndex bcL bcR i),
    hatBasisW1p_free_mem_bvpTestSubmodule hlr hmesh bcL bcR i⟩

theorem hatBasisBVP_coe {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    (hatBasisBVP hlr hmesh bcL bcR i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
      hatBasisW1p hlr hmesh (freeNodeIndex bcL bcR i) := by
  rfl

/-- Conforming `P¹` finite element test subspace `V_h ⊂ bvpTestSubmodule` of dimension
`M ∈ {N, N + 1, N + 2}`. -/
def p1BVPTestSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Submodule ℝ (bvpTestSubmodule hlr bcL bcR) :=
  Submodule.span ℝ (Set.range (hatBasisBVP hlr hmesh bcL bcR))

theorem p1BVPTestSubmodule_def {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    p1BVPTestSubmodule hlr hmesh bcL bcR =
      Submodule.span ℝ (Set.range (hatBasisBVP hlr hmesh bcL bcR)) := by
  rfl

theorem hatBasisBVP_mem_p1BVPTestSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    hatBasisBVP hlr hmesh bcL bcR i ∈ p1BVPTestSubmodule hlr hmesh bcL bcR :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Linear independence of `{hatBasisBVP ... i}` via nodal evaluation at free nodes. -/
theorem linearIndependent_hatBasisBVP {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    LinearIndependent ℝ (hatBasisBVP hlr hmesh bcL bcR) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hc_w1p : (∑ i : Fin (freeNodeCount bcL bcR N),
      c i • (hatBasisBVP hlr hmesh bcL bcR i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) = 0 := by
    have h0 := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using h0
  have hev := congrArg (fun u ↦ W1p.intervalRepresentativeL hlr u
    ⟨mesh (freeNodeIndex bcL bcR j),
      hmesh.isIntervalSubdivision.mem_Icc (freeNodeIndex bcL bcR j)⟩) hc_w1p
  simp only [map_sum, ContinuousMap.sum_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    hatBasisBVP_coe, intervalRepresentativeL_hatBasisW1p hlr hmesh,
    globalHatBasis_knot hmesh.strictMono, map_zero, ContinuousMap.zero_apply] at hev
  rw [Finset.sum_eq_single j] at hev
  · simpa only [↓reduceIte, mul_one] using hev
  · intro i _ hij
    have hne : freeNodeIndex bcL bcR i ≠ freeNodeIndex bcL bcR j :=
      fun h ↦ hij (freeNodeIndex_injective bcL bcR N h)
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hj_mem
    exact absurd (Finset.mem_univ j) hj_mem

/-- Canonical basis of `p1BVPTestSubmodule hlr hmesh bcL bcR`. -/
def p1BVPTestBasis {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Module.Basis (Fin (freeNodeCount bcL bcR N)) ℝ (p1BVPTestSubmodule hlr hmesh bcL bcR) :=
  Module.Basis.span (linearIndependent_hatBasisBVP hlr hmesh bcL bcR)

/-- Dimension `finrank ℝ V_h = freeNodeCount bcL bcR N ∈ {N, N + 1, N + 2}`. -/
theorem finrank_p1BVPTestSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Module.finrank ℝ (p1BVPTestSubmodule hlr hmesh bcL bcR) = freeNodeCount bcL bcR N := by
  rw [Module.finrank_eq_card_basis (p1BVPTestBasis hlr hmesh bcL bcR), Fintype.card_fin]

/-- Completeness of the finite-dimensional test space `p1BVPTestSubmodule`. -/
theorem completeSpace_p1BVPTestSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    CompleteSpace (p1BVPTestSubmodule hlr hmesh bcL bcR) := by
  have : FiniteDimensional ℝ (p1BVPTestSubmodule hlr hmesh bcL bcR) :=
    (p1BVPTestBasis hlr hmesh bcL bcR).finiteDimensional_of_finite
  exact FiniteDimensional.completeSpace ℝ (p1BVPTestSubmodule hlr hmesh bcL bcR)

/-! ### 2. Stiffness Matrix, Discrete Dirichlet Lift, Load Vector, and Galerkin Solution -/

/-- Discrete `P¹` Dirichlet lift `u_{D,h} ∈ H¹(x_l, x_r)` using boundary hat basis functions
at Dirichlet endpoints. -/
def p1BVPDirichletLift {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (if bcL.isDirichlet = true then bcL.dirichletVal • hatBasisW1p hlr hmesh 0 else 0) +
    (if bcR.isDirichlet = true then
      bcR.dirichletVal • hatBasisW1p hlr hmesh (Fin.last (N + 1)) else 0)

theorem p1BVPDirichletLift_def {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    p1BVPDirichletLift hlr hmesh bcL bcR =
      (if bcL.isDirichlet = true then bcL.dirichletVal • hatBasisW1p hlr hmesh 0 else 0) +
        (if bcR.isDirichlet = true then
          bcR.dirichletVal • hatBasisW1p hlr hmesh (Fin.last (N + 1)) else 0) := by
  rfl

theorem leftTraceCLM_p1BVPDirichletLift {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    leftTraceCLM hlr (p1BVPDirichletLift hlr hmesh bcL bcR) = bcL.dirichletVal := by
  have hne : Fin.last (N + 1) ≠ (0 : Fin (N + 2)) := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  rw [p1BVPDirichletLift, map_add]
  have hR : leftTraceCLM hlr (if bcR.isDirichlet = true then
      bcR.dirichletVal • hatBasisW1p hlr hmesh (Fin.last (N + 1)) else 0) = 0 := by
    split_ifs
    · simp [leftTraceCLM_hatBasisW1p hlr hmesh, hne]
    · exact map_zero _
  rw [hR, add_zero]
  cases bcL <;> simp [leftTraceCLM_hatBasisW1p hlr hmesh]

theorem rightTraceCLM_p1BVPDirichletLift {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    rightTraceCLM hlr (p1BVPDirichletLift hlr hmesh bcL bcR) = bcR.dirichletVal := by
  have hne : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
    intro h; have hv := congrArg Fin.val h; simp [Fin.val_last] at hv
  rw [p1BVPDirichletLift, map_add]
  have hL : rightTraceCLM hlr (if bcL.isDirichlet = true then
      bcL.dirichletVal • hatBasisW1p hlr hmesh 0 else 0) = 0 := by
    split_ifs
    · simp [rightTraceCLM_hatBasisW1p hlr hmesh, hne]
    · exact map_zero _
  rw [hL, zero_add]
  cases bcR <;> simp [rightTraceCLM_hatBasisW1p hlr hmesh]

/-- Classical `P¹` Sturm–Liouville BVP stiffness matrix `A_{ij} = a(φ_i, φ_j)`
(Section 2, line 208). -/
def p1BVPStiffnessMatrixSL {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    Matrix (Fin (freeNodeCount bcL bcR N)) (Fin (freeNodeCount bcL bcR N)) ℝ :=
  Matrix.of fun i j ↦
    sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq
      (hatBasisBVP hlr hmesh bcL bcR i) (hatBasisBVP hlr hmesh bcL bcR j)

theorem p1BVPStiffnessMatrixSL_isSymm {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    (p1BVPStiffnessMatrixSL hlr hmesh bcL bcR hβ hq).IsSymm := by
  ext i j
  exact sturmLiouvilleBVPBilinTest_comm hlr bcL bcR hβ hq
    (hatBasisBVP hlr hmesh bcL bcR j) (hatBasisBVP hlr hmesh bcL bcR i)

private lemma dotProduct_p1BVPStiffnessMatrixSL_mulVec {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (c : Fin (freeNodeCount bcL bcR N) → ℝ) :
    c ⬝ᵥ (p1BVPStiffnessMatrixSL hlr hmesh bcL bcR hβ hq *ᵥ c) =
      sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq
        (∑ i : Fin (freeNodeCount bcL bcR N), c i • hatBasisBVP hlr hmesh bcL bcR i)
        (∑ j : Fin (freeNodeCount bcL bcR N), c j • hatBasisBVP hlr hmesh bcL bcR j) := by
  simp only [dotProduct, Matrix.mulVec, p1BVPStiffnessMatrixSL, Matrix.of_apply, map_sum,
    map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sturmLiouvilleBVPBilinTest_comm]
  ring

/-- Positive definiteness of `p1BVPStiffnessMatrixSL` under `IsWellPosedSLBC`. -/
theorem posDef_p1BVPStiffnessMatrixSL {N : ℕ} {xl xr β₀ : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    (p1BVPStiffnessMatrixSL hlr hmesh bcL bcR hβ hq).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨p1BVPStiffnessMatrixSL_isSymm hlr hmesh bcL bcR hβ hq, fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_p1BVPStiffnessMatrixSL_mulVec]
  obtain ⟨α_coer, hα, hcoer⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ hβ₀ hβ_ge hq hq0 hbc
  have hne : ∑ i : Fin (freeNodeCount bcL bcR N), c i • hatBasisBVP hlr hmesh bcL bcR i ≠ 0 :=
    fun h0 ↦ hc (funext
      (Fintype.linearIndependent_iff.1 (linearIndependent_hatBasisBVP hlr hmesh bcL bcR) c h0))
  have hpos : 0 < α_coer * ‖(∑ i : Fin (freeNodeCount bcL bcR N),
      c i • hatBasisBVP hlr hmesh bcL bcR i).1‖ ^ 2 := by
    have hn : 0 < ‖(∑ i : Fin (freeNodeCount bcL bcR N),
        c i • hatBasisBVP hlr hmesh bcL bcR i).1‖ :=
      norm_pos_iff.mpr fun hv ↦ hne (Subtype.ext hv)
    positivity
  rw [sturmLiouvilleBVPBilinTest_apply]
  exact lt_of_lt_of_le hpos (hcoer _ (Submodule.coe_mem _))

private lemma cell_disjoint_of_far_nodes {N : ℕ} {p q : Fin (N + 2)}
    (hfar : p.val + 1 < q.val ∨ q.val + 1 < p.val) (k : Fin (N + 1)) :
    (p ≠ k.castSucc ∧ p ≠ k.succ) ∨ (q ≠ k.castSucc ∧ q ≠ k.succ) := by
  by_cases hp : p = k.castSucc ∨ p = k.succ
  · right
    rcases hp with rfl | rfl <;>
      refine ⟨fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv hfar; omega,
        fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv hfar; omega⟩
  · push Not at hp
    exact Or.inl hp

/-- Tridiagonal sparsity of `p1BVPStiffnessMatrixSL`: `A_{ij} = 0` whenever `|i - j| ≥ 2`. -/
theorem p1BVPStiffnessMatrixSL_eq_zero_of_far {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    {i j : Fin (freeNodeCount bcL bcR N)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    p1BVPStiffnessMatrixSL hlr hmesh bcL bcR hβ hq i j = 0 := by
  rw [p1BVPStiffnessMatrixSL, Matrix.of_apply, sturmLiouvilleBVPBilinTest_apply,
    sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
    hatBasisBVP_coe, hatBasisBVP_coe]
  set p := freeNodeIndex bcL bcR i
  set r := freeNodeIndex bcL bcR j
  have hfar_pr : p.val + 1 < r.val ∨ r.val + 1 < p.val := by
    change (freeNodeIndex bcL bcR i).1 + 1 < (freeNodeIndex bcL bcR j).1 ∨
      (freeNodeIndex bcL bcR j).1 + 1 < (freeNodeIndex bcL bcR i).1
    simp only [freeNodeIndex_val]
    omega
  have hbdy : bcL.robinCoeff * (leftTraceCLM hlr (hatBasisW1p hlr hmesh p) *
        leftTraceCLM hlr (hatBasisW1p hlr hmesh r)) +
      bcR.robinCoeff * (rightTraceCLM hlr (hatBasisW1p hlr hmesh p) *
        rightTraceCLM hlr (hatBasisW1p hlr hmesh r)) = 0 := by
    rw [leftTraceCLM_hatBasisW1p hlr hmesh, leftTraceCLM_hatBasisW1p hlr hmesh,
      rightTraceCLM_hatBasisW1p hlr hmesh, rightTraceCLM_hatBasisW1p hlr hmesh]
    have hp_or_r_0 : p ≠ 0 ∨ r ≠ 0 := by
      rcases hfar_pr with h | h <;>
        [right; left] <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        simp only [Fin.val_zero] at this <;> omega
    have hp_or_r_last : p ≠ Fin.last (N + 1) ∨ r ≠ Fin.last (N + 1) := by
      rcases hfar_pr with h | h <;>
        [left; right] <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        simp only [Fin.val_last] at this <;> omega
    have hL : (if p = 0 then (1 : ℝ) else 0) * (if r = 0 then 1 else 0) = 0 := by
      rcases hp_or_r_0 with h | h <;> simp [h]
    have hR : (if p = Fin.last (N + 1) then (1 : ℝ) else 0) *
        (if r = Fin.last (N + 1) then 1 else 0) = 0 := by
      rcases hp_or_r_last with h | h <;> simp [h]
    rw [hL, hR]; ring
  have hae : (fun x ↦
      β x * (W1p.gradient (hatBasisW1p hlr hmesh p) x * W1p.gradient (hatBasisW1p hlr hmesh r) x) +
      q x * (W1p.value (hatBasisW1p hlr hmesh p) x * W1p.value (hatBasisW1p hlr hmesh r) x)) =ᵐ[
      volume.restrict (Ioo xl xr)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [value_hatBasisW1p_ae hlr hmesh p, gradient_hatBasisW1p_ae hlr hmesh p,
      value_hatBasisW1p_ae hlr hmesh r, gradient_hatBasisW1p_ae hlr hmesh r,
      ae_restrict_mem measurableSet_Ioo] with x hvp hgp hvr hgr hxI
    rw [hvp, hgp, hvr, hgr]
    have hIcc : x ∈ Icc xl xr := Ioo_subset_Icc_self hxI
    rw [← hmesh.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
      mem_iUnion] at hIcc
    obtain ⟨k, hk⟩ := hIcc
    by_cases hx_open : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)
    · rcases cell_disjoint_of_far_nodes hfar_pr k with ⟨hp0, hp1⟩ | ⟨hr0, hr1⟩
      · rw [globalHatBasis_eq_zero_of_ne hmesh.strictMono hp0 hp1 hk,
          globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hp0 hp1 hx_open]; ring
      · rw [globalHatBasis_eq_zero_of_ne hmesh.strictMono hr0 hr1 hk,
          globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hr0 hr1 hx_open]; ring
    · have hnot_all : ∀ k' : Fin (N + 1), x ∉ Ioo (mesh k'.castSucc) (mesh k'.succ) := by
        intro k' hk'
        rcases lt_trichotomy k' k with hlt | rfl | hgt
        · have hle : k'.succ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr
            (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hlt)
          linarith [hmesh.strictMono.monotone hle, hk.1, hk'.2]
        · exact hx_open hk'
        · have hle : k.succ ≤ k'.castSucc := Fin.le_iff_val_le_val.mpr
            (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hgt)
          linarith [hmesh.strictMono.monotone hle, hk.2, hk'.1]
      have hd_p : globalHatBasisDeriv mesh p x = 0 := by
        rw [globalHatBasisDeriv_def]; exact Finset.sum_eq_zero fun k' _ ↦ ite_eq_right (hnot_all k')
      have hd_r : globalHatBasisDeriv mesh r x = 0 := by
        rw [globalHatBasisDeriv_def]; exact Finset.sum_eq_zero fun k' _ ↦ ite_eq_right (hnot_all k')
      rw [hd_p, hd_r, globalHatBasis_mul_eq_zero_of_far hmesh.strictMono hfar_pr x]; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_zero, hbdy, add_zero]

/-- Classical `P¹` BVP load vector `F_i = L(φ_i) - a(u_{D,h}, φ_i)` (Section 2, line 208). -/
def p1BVPLoadVecSL {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    Fin (freeNodeCount bcL bcR N) → ℝ :=
  fun i ↦
    sturmLiouvilleBVPLoad hlr bcL bcR hf (hatBasisBVP hlr hmesh bcL bcR i).1 -
      sturmLiouvilleBVPBilin hlr bcL bcR hβ hq (p1BVPDirichletLift hlr hmesh bcL bcR)
        (hatBasisBVP hlr hmesh bcL bcR i).1

/-- Homogeneous test component of the classical `P¹` BVP Galerkin solution in
`p1BVPTestSubmodule hlr hmesh bcL bcR`. -/
def p1BVPGalerkinTestSol {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    p1BVPTestSubmodule hlr hmesh bcL bcR :=
  @IsCoercive.galerkinSolution _ _ _ _
    (isCoercive_sturmLiouvilleBVPBilinTest hlr hβ hβ₀ hβ_ge hq hq0 hbc)
    (p1BVPTestSubmodule hlr hmesh bcL bcR)
    (completeSpace_p1BVPTestSubmodule hlr hmesh bcL bcR)
    (sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq (p1BVPDirichletLift hlr hmesh bcL bcR)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL)

/-- Classical `P¹` Galerkin finite element solution `u_h ∈ u_{D,h} + V_h ⊂ H¹(x_l, x_r)` for
general well-posed linear boundary conditions (Section 2, lines 164–205). -/
def p1BVPGalerkinSol {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  p1BVPDirichletLift hlr hmesh bcL bcR +
    (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1.1

theorem p1BVPGalerkinSol_sub_lift_mem {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    ∃ hmem : p1BVPGalerkinSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf -
        p1BVPDirichletLift hlr hmesh bcL bcR ∈ bvpTestSubmodule hlr bcL bcR,
      ⟨_, hmem⟩ ∈ p1BVPTestSubmodule hlr hmesh bcL bcR := by
  have h1 := (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1.2
  have h2 := (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).2
  have heq : p1BVPGalerkinSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf -
      p1BVPDirichletLift hlr hmesh bcL bcR =
      (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1.1 := by
    simp only [p1BVPGalerkinSol, add_sub_cancel_left]
  refine ⟨by rwa [heq], ?_⟩
  convert h2 using 1
  exact Subtype.ext heq

theorem p1BVPGalerkinSol_galerkin_eq {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {w : bvpTestSubmodule hlr bcL bcR}
    (hw : w ∈ p1BVPTestSubmodule hlr hmesh bcL bcR) :
    sturmLiouvilleBVPBilin hlr bcL bcR hβ hq
      (p1BVPGalerkinSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf) w.1 =
      sturmLiouvilleBVPLoad hlr bcL bcR hf w.1 := by
  have hgal := @IsCoercive.apply_galerkinSolution_eq _ _ _ _
    (isCoercive_sturmLiouvilleBVPBilinTest hlr hβ hβ₀ hβ_ge hq hq0 hbc)
    (p1BVPTestSubmodule hlr hmesh bcL bcR)
    (completeSpace_p1BVPTestSubmodule hlr hmesh bcL bcR)
    (sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq (p1BVPDirichletLift hlr hmesh bcL bcR)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL) w hw
  change sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq
      (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1 w = _ at hgal
  rw [sturmLiouvilleBVPBilinTest_apply, sub_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, sturmLiouvilleBVPLoadTest_apply] at hgal
  have hadd := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L w.1)
    (map_add (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq)
      (p1BVPDirichletLift hlr hmesh bcL bcR)
      (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1.1)
  rw [add_apply] at hadd
  change sturmLiouvilleBVPBilin hlr bcL bcR hβ hq
      (p1BVPGalerkinSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf) w.1 = _ at hadd
  linarith [hadd, hgal]

/-- Equivalence between `u_h = u_{D,h} + ∑ j, c_j • φ_j` and the linear system `A c = F`. -/
theorem sum_hatBasisBVP_eq_p1BVPGalerkinTestSol_iff_mulVec_eq
    {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (c : Fin (freeNodeCount bcL bcR N) → ℝ) :
    (∑ j : Fin (freeNodeCount bcL bcR N), c j • hatBasisBVP hlr hmesh bcL bcR j) =
        (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1 ↔
      p1BVPStiffnessMatrixSL hlr hmesh bcL bcR hβ hq *ᵥ c =
        p1BVPLoadVecSL hlr hmesh bcL bcR hβ hq hf := by
  let _ := completeSpace_p1BVPTestSubmodule hlr hmesh bcL bcR
  let hcoer := isCoercive_sturmLiouvilleBVPBilinTest hlr hβ hβ₀ hβ_ge hq hq0 hbc
  let L_rhs : StrongDual ℝ (bvpTestSubmodule hlr bcL bcR) :=
    sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq (p1BVPDirichletLift hlr hmesh bcL bcR)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL
  let s : bvpTestSubmodule hlr bcL bcR :=
    ∑ j : Fin (freeNodeCount bcL bcR N), c j • hatBasisBVP hlr hmesh bcL bcR j
  have hs_mem : s ∈ p1BVPTestSubmodule hlr hmesh bcL bcR :=
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hatBasisBVP_mem_p1BVPTestSubmodule hlr hmesh bcL bcR j)
  have hlhs : ∀ i, (p1BVPStiffnessMatrixSL hlr hmesh bcL bcR hβ hq *ᵥ c) i =
      sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq s (hatBasisBVP hlr hmesh bcL bcR i) := fun i ↦ by
    simp only [s, Matrix.mulVec, dotProduct, p1BVPStiffnessMatrixSL, Matrix.of_apply, map_sum,
      map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sturmLiouvilleBVPBilinTest_comm, mul_comm]
  constructor
  · intro hs_eq
    ext i
    have hgal := @IsCoercive.apply_galerkinSolution_eq _ _ _ _ hcoer
      (p1BVPTestSubmodule hlr hmesh bcL bcR)
      (completeSpace_p1BVPTestSubmodule hlr hmesh bcL bcR) L_rhs
      (hatBasisBVP hlr hmesh bcL bcR i)
      (hatBasisBVP_mem_p1BVPTestSubmodule hlr hmesh bcL bcR i)
    change sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq
        (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf).1
        (hatBasisBVP hlr hmesh bcL bcR i) = L_rhs (hatBasisBVP hlr hmesh bcL bcR i) at hgal
    rw [← hs_eq] at hgal
    rw [hlhs i, hgal]
    simp only [L_rhs, sub_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      sturmLiouvilleBVPLoadTest_apply, p1BVPLoadVecSL]
  · intro hmat
    have hall : ∀ w ∈ p1BVPTestSubmodule hlr hmesh bcL bcR,
        sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq s w = L_rhs w := by
      intro w hw
      rw [p1BVPTestSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨d, rfl⟩ := hw
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (d i * ·) ?_
      rw [← hlhs i, congrFun hmat i]
      simp only [L_rhs, sub_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        sturmLiouvilleBVPLoadTest_apply, p1BVPLoadVecSL]
    unfold p1BVPGalerkinTestSol
    exact congrArg Subtype.val (hcoer.eq_galerkinSolution
      (p1BVPTestSubmodule hlr hmesh bcL bcR) (u_W := ⟨s, hs_mem⟩) hall)

/-- Galerkin orthogonality of `u - u_h` against `p1BVPTestSubmodule`. -/
theorem p1BVPGalerkinSol_orthogonality {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u_w1p)
    {w : bvpTestSubmodule hlr bcL bcR}
    (hw : w ∈ p1BVPTestSubmodule hlr hmesh bcL bcR) :
    sturmLiouvilleBVPBilin hlr bcL bcR hβ hq
      (u_w1p - p1BVPGalerkinSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf) w.1 = 0 := by
  rw [isSturmLiouvilleBVPWeakSol_def] at hu
  have h1 : sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u_w1p w.1 =
      sturmLiouvilleBVPLoad hlr bcL bcR hf w.1 := by
    rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
      sturmLiouvilleBVPLoad_apply, bvpBoundaryLoad_apply]
    exact hu.2.2 w.1 w.2
  have h2 := p1BVPGalerkinSol_galerkin_eq hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf hw
  have hsub := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L w.1)
    (map_sub (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq) u_w1p
      (p1BVPGalerkinSol hlr hmesh bcL bcR hβ hβ₀ hβ_ge hq hq0 hbc hf))
  rw [sub_apply] at hsub
  linarith [hsub, h1, h2]

/-! ### 3. Boundary-Unconstrained Nodal `P¹` Interpolation in `H¹(xl, xr)` -/

/-- Global nodal `P¹` interpolant `u_h^I = ∑ j : Fin (N + 2), w (mesh j) • φ_j` in `H¹(xl, xr)`. -/
def nodalP1InterpW1p {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  ∑ j : Fin (N + 2), w (mesh j) • hatBasisW1p hlr hmesh j

theorem nodalP1InterpW1p_def {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    nodalP1InterpW1p hlr hmesh w =
      ∑ j : Fin (N + 2), w (mesh j) • hatBasisW1p hlr hmesh j := by
  rfl

theorem intervalRepresentativeL_nodalP1InterpW1p_knot {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) (m : Fin (N + 2)) :
    W1p.intervalRepresentativeL hlr (nodalP1InterpW1p hlr hmesh w)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = w (mesh m) := by
  rw [nodalP1InterpW1p_def, map_sum, ContinuousMap.sum_apply]
  simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    intervalRepresentativeL_hatBasisW1p hlr hmesh, globalHatBasis_knot hmesh.strictMono]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ m) hm

theorem sum_all_eq_sum_freeNodeIndex_add_bdy {N : ℕ} (bcL bcR : EndpointBC)
    {M : Type*} [AddCommMonoid M] (g : Fin (N + 2) → M) :
    (∑ j : Fin (N + 2), g j) =
      (∑ i : Fin (freeNodeCount bcL bcR N), g (freeNodeIndex bcL bcR i)) +
        (if bcL.isDirichlet = true then g 0 else 0) +
        (if bcR.isDirichlet = true then g (Fin.last (N + 1)) else 0) := by
  set S_free : Finset (Fin (N + 2)) := Finset.univ.image (freeNodeIndex bcL bcR (N := N))
  have himg : ∑ i : Fin (freeNodeCount bcL bcR N), g (freeNodeIndex bcL bcR i) =
      ∑ j ∈ S_free, g j :=
    (Finset.sum_image fun x _ y _ h ↦ freeNodeIndex_injective bcL bcR N h).symm
  have h0l : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_last] at this
  have hmem_iff : ∀ m, m ∈ S_free ↔
      (bcL.isDirichlet = true → m ≠ 0) ∧ (bcR.isDirichlet = true → m ≠ Fin.last (N + 1)) := by
    intro m
    simp only [S_free, Finset.mem_image, Finset.mem_univ, true_and]
    exact mem_range_freeNodeIndex_iff m
  have huniv : Finset.univ =
      S_free ∪ (if bcL.isDirichlet = true then {0} else ∅) ∪
        (if bcR.isDirichlet = true then {Fin.last (N + 1)} else ∅) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, true_iff, hmem_iff]
    by_cases hL : bcL.isDirichlet = true <;> by_cases hR : bcR.isDirichlet = true <;>
      simp only [hL, hR, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
    · by_cases hm0 : m = 0
      · exact Or.inl (Or.inr hm0)
      · by_cases hml : m = Fin.last (N + 1)
        · exact Or.inr hml
        · exact Or.inl (Or.inl ⟨fun _ ↦ hm0, fun _ ↦ hml⟩)
    · by_cases hm0 : m = 0 <;> [exact Or.inr hm0; exact Or.inl ⟨fun _ ↦ hm0, by simp⟩]
    · by_cases hml : m = Fin.last (N + 1) <;>
        [exact Or.inr hml; exact Or.inl ⟨by simp, fun _ ↦ hml⟩]
    · simp
  have hdisj1 : Disjoint S_free (if bcL.isDirichlet = true then {0} else ∅) := by
    by_cases hL : bcL.isDirichlet = true <;> simp [hL, hmem_iff]
  have hdisj2 : Disjoint (S_free ∪ (if bcL.isDirichlet = true then {0} else ∅))
      (if bcR.isDirichlet = true then {Fin.last (N + 1)} else ∅) := by
    by_cases hL : bcL.isDirichlet = true <;> by_cases hR : bcR.isDirichlet = true <;>
      simp [hL, hR, hmem_iff, h0l.symm]
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, ← himg]
  by_cases hL : bcL.isDirichlet = true <;> by_cases hR : bcR.isDirichlet = true <;>
    simp [hL, hR]

/-- When `w` matches the prescribed Dirichlet values at any Dirichlet endpoints,
`nodalP1InterpW1p hlr hmesh w - p1BVPDirichletLift hlr hmesh bcL bcR` lies in
`p1BVPTestSubmodule`. -/
theorem nodalP1InterpW1p_sub_lift_mem {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {w : ℝ → ℝ}
    (hwL : bcL.isDirichlet = true → w xl = bcL.dirichletVal)
    (hwR : bcR.isDirichlet = true → w xr = bcR.dirichletVal) :
    ∃ hmem : nodalP1InterpW1p hlr hmesh w - p1BVPDirichletLift hlr hmesh bcL bcR ∈
        bvpTestSubmodule hlr bcL bcR,
      ⟨_, hmem⟩ ∈ p1BVPTestSubmodule hlr hmesh bcL bcR := by
  let s : bvpTestSubmodule hlr bcL bcR :=
    ∑ i : Fin (freeNodeCount bcL bcR N),
      w (mesh (freeNodeIndex bcL bcR i)) • hatBasisBVP hlr hmesh bcL bcR i
  have hs_mem : s ∈ p1BVPTestSubmodule hlr hmesh bcL bcR :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (hatBasisBVP_mem_p1BVPTestSubmodule hlr hmesh bcL bcR i)
  have hs_eq : s.1 = nodalP1InterpW1p hlr hmesh w - p1BVPDirichletLift hlr hmesh bcL bcR := by
    have hsum_split : (∑ j : Fin (N + 2), w (mesh j) • hatBasisW1p hlr hmesh j) =
        s.1 + p1BVPDirichletLift hlr hmesh bcL bcR := by
      have hs_coe : s.1 = ∑ i : Fin (freeNodeCount bcL bcR N),
          w (mesh (freeNodeIndex bcL bcR i)) •
            hatBasisW1p hlr hmesh (freeNodeIndex bcL bcR i) := by
        simp [s, hatBasisBVP_coe]
      rw [sum_all_eq_sum_freeNodeIndex_add_bdy bcL bcR, ← hs_coe, p1BVPDirichletLift, add_assoc]
      congr 1; congr 1
      · split_ifs with hL
        · rw [hmesh.isIntervalSubdivision.apply_zero, hwL hL]
        · rfl
      · split_ifs with hR
        · rw [hmesh.isIntervalSubdivision.apply_last, hwR hR]
        · rfl
    rw [nodalP1InterpW1p_def, hsum_split, add_sub_cancel_right]
  refine ⟨by rw [← hs_eq]; exact s.2, ?_⟩
  convert hs_mem using 1
  exact Subtype.ext hs_eq.symm

/-- On every closed cell `[mesh k.castSucc, mesh k.succ]`, the full nodal `P¹` interpolant equals
`Real.endpointLinearInterp` without any boundary conditions. -/
theorem sum_all_hatBasis_eq_endpointLinearInterp {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    (∑ j : Fin (N + 2), w (mesh j) * globalHatBasis mesh j x) =
      Real.endpointLinearInterp (mesh k.castSucc) (mesh k.succ) w x := by
  have hk_lt := hmesh.apply_castSucc_lt_succ k
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  rw [Finset.sum_eq_add k.castSucc k.succ hne
      (fun j _ hne_j ↦ by
        rw [globalHatBasis_eq_zero_of_ne hmesh.strictMono hne_j.1 hne_j.2 hx, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [globalHatBasis_castSucc_eq hmesh.strictMono k hx,
    globalHatBasis_succ_eq hmesh.strictMono k hx, Real.endpointLinearInterp_def]
  have hden : mesh k.succ - mesh k.castSucc ≠ 0 := (sub_pos.mpr hk_lt).ne'
  field_simp [hden]
  ring

/-- On every open cell `(mesh k.castSucc, mesh k.succ)`, the derivative of the full nodal `P¹`
interpolant equals the cell secant slope without any boundary conditions. -/
theorem sum_all_hatBasisDeriv_eq_slope {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    (∑ j : Fin (N + 2), w (mesh j) * globalHatBasisDeriv mesh j x) =
      (w (mesh k.succ) - w (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc) := by
  have hk_lt := hmesh.apply_castSucc_lt_succ k
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  rw [Finset.sum_eq_add k.castSucc k.succ hne
      (fun j _ hne_j ↦ by
        rw [globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hne_j.1 hne_j.2 hx, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [globalHatBasisDeriv_castSucc_eq hmesh.strictMono k hx,
    globalHatBasisDeriv_succ_eq hmesh.strictMono k hx]
  have hden : mesh k.succ - mesh k.castSucc ≠ 0 := (sub_pos.mpr hk_lt).ne'
  field_simp [hden]
  ring

private lemma value_nodalP1InterpW1p_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    (W1p.value (nodalP1InterpW1p hlr hmesh w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin (N + 2), w (mesh j) * globalHatBasis mesh j x := by
  have hval : W1p.value (nodalP1InterpW1p hlr hmesh w) =
      ∑ j : Fin (N + 2), w (mesh j) • W1p.value (hatBasisW1p hlr hmesh j) := by
    rw [nodalP1InterpW1p, ← W1p.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p.valueL_apply]
  rw [hval]
  exact coeFn_sum_smul_ae _ _ _ (value_hatBasisW1p_ae hlr hmesh)

private lemma gradient_nodalP1InterpW1p_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    (W1p.gradient (nodalP1InterpW1p hlr hmesh w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin (N + 2), w (mesh j) * globalHatBasisDeriv mesh j x := by
  have hgrad : W1p.gradient (nodalP1InterpW1p hlr hmesh w) =
      ∑ j : Fin (N + 2), w (mesh j) • W1p.gradient (hatBasisW1p hlr hmesh j) := by
    rw [nodalP1InterpW1p, ← W1p.gradientL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p.gradientL_apply]
  rw [hgrad]
  exact coeFn_sum_smul_ae _ _ _ (gradient_hatBasisW1p_ae hlr hmesh)

private lemma wkp_two_ftc_data_bvp {xl xr : ℝ} (hlr : xl < xr)
    (W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2) :
    let w : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
    let w₁ : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hlr W (projIcc xl xr hlr.le x)
    let w₂ : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 W x 1
    (Wkp.value 2 W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] w ∧
      (W1p.gradient (Wkp.lowerOrder 1 W) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] w₁ ∧
      ContinuousOn w (Icc xl xr) ∧ ContinuousOn w₁ (Icc xl xr) ∧
      MemLp w₂ 2 (volume.restrict (Ioo xl xr)) ∧
      (∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr, w t - w s = ∫ r in s..t, w₁ r) ∧
      (∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr, w₁ t - w₁ s = ∫ r in s..t, w₂ r) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Wkp.value_lowerOrder_one]
    exact W1p.value_ae_eq_intervalRepresentativeL hlr (Wkp.lowerOrder 1 W)
  · exact Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr W
  · exact ((W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W)).continuous.comp
      continuous_projIcc).continuousOn
  · exact ((Wkp.derivIntervalRepresentativeL hlr W).continuous.comp
      continuous_projIcc).continuousOn
  · exact (Lp.memLp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      (volume.restrict (Ioo xl xr)) (Wkp.iteratedGradient 1 W))).ae_eq
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
        (μ := volume.restrict (Ioo xl xr)) (p := 2) (Wkp.iteratedGradient 1 W))
  · intro s hs t ht
    rw [projIcc_of_mem hlr.le hs, projIcc_of_mem hlr.le ht,
      ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr (Wkp.lowerOrder 1 W)
        ⟨s, hs⟩ ⟨t, ht⟩]
    have hae_Icc : (W1p.gradient (Wkp.lowerOrder 1 W) : ℝ → ℝ) =ᵐ[volume.restrict (Icc xl xr)]
        fun r ↦ Wkp.derivIntervalRepresentativeL hlr W (projIcc xl xr hlr.le r) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr W
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae_Icc] with r hr hrI
    exact hr ((uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hrI)
  · intro s hs t ht
    rw [Wkp.derivIntervalRepresentativeL_def,
      projIcc_of_mem hlr.le hs, projIcc_of_mem hlr.le ht,
      ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr (Wkp.derivW1pL xl xr 2 W)
        ⟨s, hs⟩ ⟨t, ht⟩]
    have hae_Icc : (W1p.gradient (Wkp.derivW1pL xl xr 2 W) : ℝ → ℝ) =ᵐ[volume.restrict (Icc xl xr)]
        fun r ↦ Wkp.iteratedGradient 1 W r 1 := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact Wkp.gradient_derivW1pL_ae W
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae_Icc] with r hr hrI
    exact hr ((uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hrI)

/-- Global `O(h²)` `L²` and `O(h)` `H¹`-gradient interpolation estimates for `nodalP1InterpW1p`
on arbitrary `W ∈ H²(xl, xr)` without boundary vanishing. -/
theorem norm_value_and_gradient_sub_nodalP1InterpW1p_le {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2) :
    let w : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
    ‖Wkp.value 2 W - W1p.value (nodalP1InterpW1p hlr hmesh w)‖ ≤
      subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖ ∧
    ‖W1p.gradient (Wkp.lowerOrder 1 W) - W1p.gradient (nodalP1InterpW1p hlr hmesh w)‖ ≤
      subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
  dsimp only
  set w : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
  set w₁ : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hlr W (projIcc xl xr hlr.le x)
  set w₂ : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 W x 1
  obtain ⟨hw_ae, hw₁_ae, hw_cont, hw₁_cont, hw₂_lp, hftc₁, hftc₂⟩ := wkp_two_ftc_data_bvp hlr W
  let G_norm := (Lp.memLp (Wkp.iteratedGradient 1 W)).norm.toLp _
  have hgn_norm : ‖G_norm‖ = ‖Wkp.iteratedGradient 1 W‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  have hw2_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2) ≤
      ‖Wkp.iteratedGradient 1 W‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh hw₂_lp.integrable_sq, ← hgn_norm]
    have hsq : ∫ r in Ioo xl xr, ‖Wkp.iteratedGradient 1 W r‖ ^ 2 = ‖G_norm‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (((Lp.memLp (Wkp.iteratedGradient 1 W)).norm).coeFn_toLp.mono
        fun x hx ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, sq])
    rw [← hsq]
    refine setIntegral_mono_on hw₂_lp.integrable_sq
      ((Lp.memLp (Wkp.iteratedGradient 1 W)).norm).integrable_sq measurableSet_Ioo fun x _ ↦ ?_
    have h1 : |Wkp.iteratedGradient 1 W x 1| ≤ ‖Wkp.iteratedGradient 1 W x‖ := by
      simpa [Real.norm_eq_abs] using (Wkp.iteratedGradient 1 W x).le_opNorm (1 : ℝ)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hftc_sub : ∀ (k : Fin (N + 1)),
      (∀ s ∈ Icc (mesh k.castSucc) (mesh k.succ), ∀ t ∈ Icc (mesh k.castSucc) (mesh k.succ),
        (w t - Real.endpointLinearInterp (mesh k.castSucc) (mesh k.succ) w t) -
          (w s - Real.endpointLinearInterp (mesh k.castSucc) (mesh k.succ) w s) =
          ∫ r in s..t, (w₁ r - (w (mesh k.succ) - w (mesh k.castSucc)) /
            (mesh k.succ - mesh k.castSucc))) ∧
      (∀ s ∈ Icc (mesh k.castSucc) (mesh k.succ), ∀ t ∈ Icc (mesh k.castSucc) (mesh k.succ),
        (w₁ t - (w (mesh k.succ) - w (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc)) -
          (w₁ s - (w (mesh k.succ) - w (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc)) =
          ∫ r in s..t, w₂ r) := by
    intro k
    have hk_sub := Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
    refine ⟨fun s hs t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
    · have hI : IntervalIntegrable w₁ volume s t :=
        (hw₁_cont.mono (uIcc_subset_Icc (hk_sub hs) (hk_sub ht))).intervalIntegrable
      rw [intervalIntegral.integral_sub hI intervalIntegrable_const,
        ← hftc₁ s (hk_sub hs) t (hk_sub ht), intervalIntegral.integral_const, smul_eq_mul]
      simp only [Real.endpointLinearInterp_def]
      ring
    · have hsub :
          (w₁ t - (w (mesh k.succ) - w (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc)) -
          (w₁ s - (w (mesh k.succ) - w (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc)) =
          w₁ t - w₁ s := by ring
      rw [hsub]
      exact hftc₂ s (hk_sub hs) t (hk_sub ht)
  constructor
  · have hdiff_ae : ((Wkp.value 2 W - W1p.value (nodalP1InterpW1p hlr hmesh w) :
        Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ w x - ∑ j : Fin (N + 2), w (mesh j) * globalHatBasis mesh j x := by
      filter_upwards [Lp.coeFn_sub (Wkp.value 2 W) (W1p.value (nodalP1InterpW1p hlr hmesh w)),
        hw_ae, value_nodalP1InterpW1p_ae hlr hmesh w] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hsq : ‖Wkp.value 2 W - W1p.value (nodalP1InterpW1p hlr hmesh w)‖ ^ 2 ≤
        (subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
      rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hdiff_ae]
      have hcell : ∀ k : Fin (N + 1),
          (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w x - ∑ j : Fin (N + 2), w (mesh j) * globalHatBasis mesh j x) ^ 2) ≤
          subdivisionMeshSize mesh ^ 4 *
            ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 := fun k ↦ by
        have hk_lt := hmesh.apply_castSucc_lt_succ k
        have hk_sub := Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hk_Ioo := Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hcongr : (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w x - ∑ j : Fin (N + 2), w (mesh j) * globalHatBasis mesh j x) ^ 2) =
            ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
              (w x - Real.endpointLinearInterp (mesh k.castSucc) (mesh k.succ) w x) ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [sum_all_hatBasis_eq_endpointLinearInterp hmesh w k (Ioo_subset_Icc_self hx)]
        rw [hcongr]
        refine (zero_endpoint_value_l2_sq_le hk_lt
          ((hw_cont.sub (Real.continuous_endpointLinearInterp _ _ w).continuousOn).mono hk_sub)
          (by simp [w]) (by simp [w, Real.endpointLinearInterp_right hk_lt.ne])
          (hftc_sub k).1 (hw₂_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
          (hftc_sub k).2).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (sub_nonneg.mpr hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 4)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
      exact (Finset.sum_le_sum fun k _ ↦ hcell k).trans
        ((Finset.mul_sum ..).symm.le.trans ((mul_le_mul_of_nonneg_left hw2_sum
          (pow_nonneg (subdivisionMeshSize_nonneg hmesh.strictMono.monotone) 4)).trans_eq
          (by ring)))
    rwa [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  · have hdiff_ae : ((W1p.gradient (Wkp.lowerOrder 1 W) -
        W1p.gradient (nodalP1InterpW1p hlr hmesh w) :
          Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ w₁ x - ∑ j : Fin (N + 2), w (mesh j) * globalHatBasisDeriv mesh j x := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient (Wkp.lowerOrder 1 W))
        (W1p.gradient (nodalP1InterpW1p hlr hmesh w)),
        hw₁_ae, gradient_nodalP1InterpW1p_ae hlr hmesh w] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hsq : ‖W1p.gradient (Wkp.lowerOrder 1 W) -
        W1p.gradient (nodalP1InterpW1p hlr hmesh w)‖ ^ 2 ≤
        (subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
      rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hdiff_ae]
      have hcell : ∀ k : Fin (N + 1),
          (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w₁ x - ∑ j : Fin (N + 2), w (mesh j) * globalHatBasisDeriv mesh j x) ^ 2) ≤
          subdivisionMeshSize mesh ^ 2 *
            ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 := fun k ↦ by
        have hk_lt := hmesh.apply_castSucc_lt_succ k
        have hk_sub := Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hk_Ioo := Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hcongr : (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w₁ x - ∑ j : Fin (N + 2), w (mesh j) * globalHatBasisDeriv mesh j x) ^ 2) =
            ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
              (w₁ x - (w (mesh k.succ) - w (mesh k.castSucc)) /
                (mesh k.succ - mesh k.castSucc)) ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [sum_all_hatBasisDeriv_eq_slope hmesh w k hx]
        rw [hcongr]
        refine (zero_endpoint_deriv_l2_sq_le hk_lt
          (by simp) (by simp [Real.endpointLinearInterp_right hk_lt.ne])
          ((hw₁_cont.sub continuousOn_const).mono hk_sub)
          (hftc_sub k).1 (hw₂_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
          (hftc_sub k).2).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (sub_nonneg.mpr hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 2)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
      exact (Finset.sum_le_sum fun k _ ↦ hcell k).trans
        ((Finset.mul_sum ..).symm.le.trans
          ((mul_le_mul_of_nonneg_left hw2_sum (sq_nonneg _)).trans_eq (by ring)))
    rwa [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (subdivisionMeshSize_nonneg hmesh.strictMono.monotone) (norm_nonneg _))]

/-- Global `O(h)` `H¹` interpolation estimate for `nodalP1InterpW1p` on arbitrary
`W ∈ H²(xl, xr)` without boundary vanishing. -/
theorem norm_sub_nodalP1InterpW1p_le {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2) :
    let w : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
    ‖wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w‖ ≤
      Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
  dsimp only
  set w : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
  have hh_le := subdivisionMeshSize_le_length hmesh.isIntervalSubdivision
  have hvg := norm_value_and_gradient_sub_nodalP1InterpW1p_le hlr hmesh W
  dsimp only at hvg
  have hval : ‖W1p.value (wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w)‖ ≤
      (xr - xl) * subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
    have heq : W1p.value (wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w) =
        Wkp.value 2 W - W1p.value (nodalP1InterpW1p hlr hmesh w) := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply,
        wkpOneToW1p_value_lowerOrder_one]
    rw [heq]
    calc
      ‖Wkp.value 2 W - W1p.value (nodalP1InterpW1p hlr hmesh w)‖
          ≤ subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖ := hvg.1
      _ = subdivisionMeshSize mesh * subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
          ring
      _ ≤ (xr - xl) * subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
          gcongr; exact subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hgrad : ‖W1p.gradient (wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w)‖ ≤
      subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
    have heq : W1p.gradient (wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w) =
        W1p.gradient (Wkp.lowerOrder 1 W) - W1p.gradient (nodalP1InterpW1p hlr hmesh w) := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        wkpOneToW1p_gradient_lowerOrder_one]
    rw [heq]; exact hvg.2
  have hsq : ‖wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w‖ ^ 2 ≤
      (Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
        ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    calc
      ‖W1p.value (wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w)‖ ^ 2 +
          ‖W1p.gradient (wkpOneToW1p (Wkp.lowerOrder 1 W) - nodalP1InterpW1p hlr hmesh w)‖ ^ 2
          ≤ ((xr - xl) * subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 +
              (subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hval 2)
              (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)
      _ = (1 + (xr - xl) ^ 2) * (subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
            ring
      _ = (Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
            ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (xr - xl) ^ 2 by positivity)]; ring
  rwa [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (subdivisionMeshSize_nonneg hmesh.strictMono.monotone)) (norm_nonneg _))]

/-! ### 4. General-BC Aubin–Nitsche Duality and Classical `P¹` Convergence -/

/-- **General-BC Aubin–Nitsche `L²` duality estimate** for any Galerkin-orthogonal error
`e ∈ bvpTestSubmodule` against a closed subspace `W ⊂ bvpTestSubmodule`. -/
theorem aubin_nitsche_sturmLiouvilleBVP_le {xl xr β₀ M σ_W C_reg : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q : ℝ → ℝ}
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hM : 0 ≤ M) (hbdd : ∀ x y : bvpTestSubmodule hlr bcL bcR,
      |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖)
    (hσ : 0 ≤ σ_W) (hC_reg : 0 ≤ C_reg)
    (hreg : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo xl xr)))
      (z : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      IsSturmLiouvilleBVPWeakSol hlr bcL.homogenize bcR.homogenize β q g z →
      ∃ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Z = z ∧ ‖Z‖ ≤ C_reg * ‖hg.toLp g‖)
    (W : Submodule ℝ (bvpTestSubmodule hlr bcL bcR))
    (hadj_approx : ∀ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.lowerOrder 1 Z ∈ bvpTestSubmodule hlr bcL bcR →
      ∃ w_star ∈ W, ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) - w_star.1.1‖ ≤ σ_W * ‖Z‖)
    (e : bvpTestSubmodule hlr bcL bcR)
    (horth : ∀ w ∈ W, sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq e w = 0) :
    ‖W1p.value e.1‖ ≤ M * σ_W * C_reg * ‖e‖ := by
  let g : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := W1p.value e.1
  change ‖g‖ ≤ M * σ_W * C_reg * ‖e‖
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hgpos
  · rw [← hg0]; positivity
  · obtain ⟨ψ, hψ, -⟩ := existsUnique_isSturmLiouvilleBVPWeakSol hlr hβ_inf hβ₀ hβ_ge hq hq0
      ((isWellPosedSLBC_homogenize_iff xl xr q bcL bcR).2 hbc) (Lp.memLp g)
    obtain ⟨Z, hZ_eq, hZ_norm⟩ := hreg (g : ℝ → ℝ) (Lp.memLp g) ψ hψ
    rw [isSturmLiouvilleBVPWeakSol_def] at hψ
    have hψ_mem : ψ ∈ bvpTestSubmodule hlr bcL bcR := by
      rw [mem_bvpTestSubmodule_iff]
      exact ⟨fun hL ↦ (hψ.1 (by cases bcL <;> exact hL)).trans (by simp),
        fun hR ↦ (hψ.2.1 (by cases bcR <;> exact hR)).trans (by simp)⟩
    have hZ_mem : Wkp.lowerOrder 1 Z ∈ bvpTestSubmodule hlr bcL bcR := by
      change wkpOneToW1p (Wkp.lowerOrder 1 Z) ∈ _; rw [hZ_eq]; exact hψ_mem
    obtain ⟨w_star, hw_star, happrox⟩ := hadj_approx Z hZ_mem
    let ψ_test : bvpTestSubmodule hlr bcL bcR := ⟨ψ, hψ_mem⟩
    have hpair : ‖g‖ ^ 2 =
        sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq e (ψ_test - w_star) := by
      have h1 : ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
      have h2 : ⟪g, g⟫_ℝ = ∫ x in Ioo xl xr, (g : ℝ → ℝ) x * W1p.value e.1 x := by
        rw [L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial, g])
      have he_hom : e.1 ∈ bvpTestSubmodule hlr bcL.homogenize bcR.homogenize := by
        rw [bvpTestSubmodule_homogenize]; exact e.2
      have h3 : (∫ x in Ioo xl xr, (g : ℝ → ℝ) x * W1p.value e.1 x) =
          sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq e ψ_test := by
        have hw := hψ.2.2 e.1 he_hom
        simp only [EndpointBC.robinRhs_homogenize, zero_mul, add_zero,
          EndpointBC.robinCoeff_homogenize] at hw
        rw [sturmLiouvilleBVPBilinTest_apply, sturmLiouvilleBVPBilin_comm,
          sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply]
        exact hw.symm
      rw [map_sub, horth w_star hw_star, sub_zero, h1, h2, h3]
    have hdiff_norm : ‖ψ_test - w_star‖ ≤ σ_W * ‖Z‖ := by
      change ‖ψ - w_star.1.1‖ ≤ σ_W * ‖Z‖
      have hZ_coe : wkpOneToW1p (Wkp.lowerOrder 1 Z) = ψ := hZ_eq
      rwa [← hZ_coe]
    rw [MeasureTheory.Lp.toLp_coeFn] at hZ_norm
    have hsq : ‖g‖ ^ 2 ≤ (M * σ_W * C_reg * ‖e‖) * ‖g‖ :=
      calc ‖g‖ ^ 2 = sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq e (ψ_test - w_star) := hpair
        _ ≤ |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq e (ψ_test - w_star)| := le_abs_self _
        _ ≤ M * ‖e‖ * ‖ψ_test - w_star‖ := hbdd e (ψ_test - w_star)
        _ ≤ M * ‖e‖ * (σ_W * (C_reg * ‖g‖)) :=
            mul_le_mul_of_nonneg_left
              (hdiff_norm.trans (mul_le_mul_of_nonneg_left hZ_norm hσ))
              (mul_nonneg hM (norm_nonneg _))
        _ = (M * σ_W * C_reg * ‖e‖) * ‖g‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hgpos

private lemma p1BVPGalerkinSol_h1_bound {N : ℕ} {xl xr β₀ M α_coer : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (hM : 0 < M) (hbdd : ∀ x y : bvpTestSubmodule hlr bcL bcR,
      |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖)
    (hα : 0 < α_coer) (hcoer_bd : ∀ v : bvpTestSubmodule hlr bcL bcR,
      α_coer * ‖v‖ ^ 2 ≤ sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq v v)
    (U : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2)
    (hU : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (Wkp.lowerOrder 1 U)) :
    ‖wkpOneToW1p (Wkp.lowerOrder 1 U) -
        p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf‖ ≤
      Real.sqrt (M / α_coer) *
        (Real.sqrt (1 + (xr - xl) ^ 2) * (‖Wkp.iteratedGradient 1 U‖ + 1)) *
        subdivisionMeshSize mesh := by
  let _ := completeSpace_bvpTestSubmodule hlr bcL bcR
  let _ := completeSpace_p1BVPTestSubmodule hlr hmesh bcL bcR
  let hcoer := isCoercive_sturmLiouvilleBVPBilinTest hlr hβ_inf hβ₀ hβ_ge hq hq0 hbc
  change IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (wkpOneToW1p (Wkp.lowerOrder 1 U)) at hU
  rw [isSturmLiouvilleBVPWeakSol_def] at hU
  let u₁ : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 := wkpOneToW1p (Wkp.lowerOrder 1 U)
  set C_I : ℝ := Real.sqrt (1 + (xr - xl) ^ 2) * (‖Wkp.iteratedGradient 1 U‖ + 1)
  have hu_mem : u₁ - p1BVPDirichletLift hlr hmesh bcL bcR ∈ bvpTestSubmodule hlr bcL bcR := by
    rw [mem_bvpTestSubmodule_iff]
    refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
    · rw [map_sub, hU.1 hL, leftTraceCLM_p1BVPDirichletLift hlr hmesh, sub_self]
    · rw [map_sub, hU.2.1 hR, rightTraceCLM_p1BVPDirichletLift hlr hmesh, sub_self]
  let u_test : bvpTestSubmodule hlr bcL bcR := ⟨u₁ - p1BVPDirichletLift hlr hmesh bcL bcR, hu_mem⟩
  let L_shift : StrongDual ℝ (bvpTestSubmodule hlr bcL bcR) :=
    sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq (p1BVPDirichletLift hlr hmesh bcL bcR)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL
  have hu_sol : u_test = hcoer.solutionOfFunctional L_shift := by
    refine hcoer.eq_solutionOfFunctional fun v ↦ ?_
    rw [sturmLiouvilleBVPBilinTest_apply]
    have hadd := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L v.1)
      (map_add (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq)
        (u₁ - p1BVPDirichletLift hlr hmesh bcL bcR) (p1BVPDirichletLift hlr hmesh bcL bcR))
    rw [sub_add_cancel, add_apply] at hadd
    have hvar : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq u₁ v.1 =
        sturmLiouvilleBVPLoad hlr bcL bcR hf v.1 := by
      rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
        sturmLiouvilleBVPLoad_apply, bvpBoundaryLoad_apply]
      exact hU.2.2 v.1 v.2
    have hL_v : L_shift v = sturmLiouvilleBVPLoad hlr bcL bcR hf v.1 -
        sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq
          (p1BVPDirichletLift hlr hmesh bcL bcR) v.1 := by
      dsimp only [L_shift]; rw [sub_apply _ _ v, sturmLiouvilleBVPLoadTest_apply]; rfl
    linarith [hadd, hvar, hL_v]
  have hgal_eq : (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf :
      bvpTestSubmodule hlr bcL bcR) =
      hcoer.galerkinProjector (p1BVPTestSubmodule hlr hmesh bcL bcR) u_test := by
    rw [hu_sol]
    exact hcoer.coe_galerkinSolution_eq_galerkinProjector (p1BVPTestSubmodule hlr hmesh bcL bcR)
      L_shift
  let u_rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr u₁ (projIcc xl xr hlr.le x)
  have hu_xl : bcL.isDirichlet = true → u_rep xl = bcL.dirichletVal := fun hL ↦ by
    dsimp only [u_rep]
    rw [projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le), ← leftTraceCLM_apply hlr u₁]
    exact hU.1 hL
  have hu_xr : bcR.isDirichlet = true → u_rep xr = bcR.dirichletVal := fun hR ↦ by
    dsimp only [u_rep]
    rw [projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le), ← rightTraceCLM_apply hlr u₁]
    exact hU.2.1 hR
  obtain ⟨hmem_i, hint_mem⟩ := nodalP1InterpW1p_sub_lift_mem hlr hmesh bcL bcR hu_xl hu_xr
  have hint_u : ‖u_test - ⟨_, hmem_i⟩‖ ≤ C_I * subdivisionMeshSize mesh := by
    have h1 := norm_sub_nodalP1InterpW1p_le hlr hmesh U
    dsimp only at h1
    change ‖(u₁ - p1BVPDirichletLift hlr hmesh bcL bcR) -
        (nodalP1InterpW1p hlr hmesh u_rep - p1BVPDirichletLift hlr hmesh bcL bcR)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    refine h1.trans ?_
    have hmul : Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
        ‖Wkp.iteratedGradient 1 U‖ ≤
        Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
          (‖Wkp.iteratedGradient 1 U‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (Real.sqrt_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))
    exact hmul.trans_eq (by simp only [C_I]; ring)
  have herr_eq : u₁ - p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf =
      (u_test - (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf).1).1 := by
    change u₁ - (p1BVPDirichletLift hlr hmesh bcL bcR +
        (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf).1.1) =
      (u₁ - p1BVPDirichletLift hlr hmesh bcL bcR) -
        (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf).1.1
    abel
  rw [show wkpOneToW1p (Wkp.lowerOrder 1 U) = u₁ from rfl, herr_eq]
  change ‖u_test - (p1BVPGalerkinTestSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf).1‖ ≤ _
  rw [hgal_eq]
  have hcea := hcoer.norm_sub_galerkinProjector_le_sqrt_of_bound
    (p1BVPTestSubmodule hlr hmesh bcL bcR)
    (sturmLiouvilleBVPBilinTest_comm hlr bcL bcR hβ_inf hq) hα hcoer_bd hM.le hbdd u_test
    hint_mem
  exact hcea.trans ((mul_le_mul_of_nonneg_left hint_u (Real.sqrt_nonneg _)).trans_eq (by ring))

private lemma p1BVPGalerkinSol_l2_bound {N : ℕ} {xl xr β₀ M C_reg C_H1 : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC)
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (hM : 0 < M) (hbdd : ∀ x y : bvpTestSubmodule hlr bcL bcR,
      |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖)
    (hC_reg : 0 < C_reg)
    (hreg : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo xl xr)))
      (z : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      IsSturmLiouvilleBVPWeakSol hlr bcL.homogenize bcR.homogenize β q g z →
      ∃ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Z = z ∧ ‖Z‖ ≤ C_reg * ‖hg.toLp g‖)
    (U : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2)
    (hU : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (Wkp.lowerOrder 1 U))
    (hH1_bound : ‖wkpOneToW1p (Wkp.lowerOrder 1 U) -
        p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf‖ ≤
      C_H1 * subdivisionMeshSize mesh) :
    ‖Wkp.value 2 U - W1p.value (p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge
        hq hq0 hbc hf)‖ ≤
      (M * Real.sqrt (1 + (xr - xl) ^ 2) * C_reg * C_H1) * subdivisionMeshSize mesh ^ 2 := by
  have hu_mem : wkpOneToW1p (Wkp.lowerOrder 1 U) - p1BVPDirichletLift hlr hmesh bcL bcR ∈
      bvpTestSubmodule hlr bcL bcR := by
    change IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (wkpOneToW1p (Wkp.lowerOrder 1 U)) at hU
    rw [isSturmLiouvilleBVPWeakSol_def] at hU
    rw [mem_bvpTestSubmodule_iff]
    exact ⟨fun hL ↦ by rw [map_sub, hU.1 hL, leftTraceCLM_p1BVPDirichletLift hlr hmesh, sub_self],
      fun hR ↦ by rw [map_sub, hU.2.1 hR, rightTraceCLM_p1BVPDirichletLift hlr hmesh, sub_self]⟩
  obtain ⟨hgal_mem, _⟩ := p1BVPGalerkinSol_sub_lift_mem hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0
    hbc hf
  have he_mem : wkpOneToW1p (Wkp.lowerOrder 1 U) -
      p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf ∈
      bvpTestSubmodule hlr bcL bcR := by
    rw [show wkpOneToW1p (Wkp.lowerOrder 1 U) -
          p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf =
        (wkpOneToW1p (Wkp.lowerOrder 1 U) - p1BVPDirichletLift hlr hmesh bcL bcR) -
          (p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf -
            p1BVPDirichletLift hlr hmesh bcL bcR) by abel]
    exact (bvpTestSubmodule hlr bcL bcR).sub_mem hu_mem hgal_mem
  let e : bvpTestSubmodule hlr bcL bcR := ⟨_, he_mem⟩
  set σ₀ : ℝ := Real.sqrt (1 + (xr - xl) ^ 2)
  have hσ₀ : 0 ≤ σ₀ := Real.sqrt_nonneg _
  have hAN := aubin_nitsche_sturmLiouvilleBVP_le hlr hβ_inf hβ₀ hβ_ge hq hq0 hbc hM.le hbdd
    (mul_nonneg hσ₀ (subdivisionMeshSize_nonneg hmesh.strictMono.monotone)) hC_reg.le hreg
    (p1BVPTestSubmodule hlr hmesh bcL bcR)
    (fun Z hZw ↦ by
      change wkpOneToW1p (Wkp.lowerOrder 1 Z) ∈ bvpTestSubmodule hlr bcL bcR at hZw
      rw [mem_bvpTestSubmodule_iff] at hZw
      let z_rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr
        (wkpOneToW1p (Wkp.lowerOrder 1 Z)) (projIcc xl xr hlr.le x)
      let w_star : bvpTestSubmodule hlr bcL bcR := ∑ i : Fin (freeNodeCount bcL bcR N),
        z_rep (mesh (freeNodeIndex bcL bcR i)) • hatBasisBVP hlr hmesh bcL bcR i
      have hw_star_eq : w_star.1 = nodalP1InterpW1p hlr hmesh z_rep := by
        have hw_coe : w_star.1 = ∑ i : Fin (freeNodeCount bcL bcR N),
            z_rep (mesh (freeNodeIndex bcL bcR i)) •
              hatBasisW1p hlr hmesh (freeNodeIndex bcL bcR i) := by
          simp [w_star, hatBasisBVP_coe]
        rw [nodalP1InterpW1p_def, sum_all_eq_sum_freeNodeIndex_add_bdy bcL bcR, ← hw_coe]
        have h0 : (if bcL.isDirichlet = true then
            z_rep (mesh 0) • hatBasisW1p hlr hmesh 0 else 0) = 0 := by
          split_ifs with hL
          · have hz0 : z_rep (mesh 0) = 0 := by
              dsimp only [z_rep]
              rw [hmesh.isIntervalSubdivision.apply_zero,
                projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le),
                ← leftTraceCLM_apply hlr (wkpOneToW1p (Wkp.lowerOrder 1 Z))]
              exact hZw.1 hL
            rw [hz0, zero_smul]
          · rfl
        have hl : (if bcR.isDirichlet = true then
            z_rep (mesh (Fin.last (N + 1))) • hatBasisW1p hlr hmesh (Fin.last (N + 1)) else 0) =
            0 := by
          split_ifs with hR
          · have hzr : z_rep (mesh (Fin.last (N + 1))) = 0 := by
              dsimp only [z_rep]
              rw [hmesh.isIntervalSubdivision.apply_last,
                projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le),
                ← rightTraceCLM_apply hlr (wkpOneToW1p (Wkp.lowerOrder 1 Z))]
              exact hZw.2 hR
            rw [hzr, zero_smul]
          · rfl
        rw [h0, hl, add_zero, add_zero]
      refine ⟨w_star, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (hatBasisBVP_mem_p1BVPTestSubmodule hlr hmesh bcL bcR i), ?_⟩
      rw [hw_star_eq]
      have hz_int := norm_sub_nodalP1InterpW1p_le hlr hmesh Z
      dsimp only at hz_int
      exact hz_int.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 Z)
        (mul_nonneg hσ₀ (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))))
    e (fun w hw ↦ by
      rw [sturmLiouvilleBVPBilinTest_apply]
      exact p1BVPGalerkinSol_orthogonality hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf
        (show IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f
          (wkpOneToW1p (Wkp.lowerOrder 1 U)) from hU) hw)
  have hval_eq : W1p.value e.1 = Wkp.value 2 U - W1p.value (p1BVPGalerkinSol hlr hmesh bcL bcR
      hβ_inf hβ₀ hβ_ge hq hq0 hbc hf) := by
    dsimp only [e]
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply,
      wkpOneToW1p_value_lowerOrder_one]
  rw [hval_eq] at hAN
  have hcoeff_nn : 0 ≤ M * (σ₀ * subdivisionMeshSize mesh) * C_reg :=
    mul_nonneg (mul_nonneg hM.le (mul_nonneg hσ₀
      (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))) hC_reg.le
  exact hAN.trans ((mul_le_mul_of_nonneg_left hH1_bound hcoeff_nn).trans_eq (by ring))

/-- **Classical `P¹` FEM convergence theorem for general linear boundary conditions** (Section 2,
line 214): for `U ∈ H²(x_l, x_r)` solving the Sturm–Liouville BVP under any well-posed linear
boundary conditions (`IsWellPosedSLBC`: Dirichlet, Neumann, Robin, mixed, inhomogeneous),
`‖U - u_h‖_{H¹} ≤ C_{H¹} h`, `‖U - u_h‖_e ≤ C_e h`, and `‖U - u_h‖_{L²} ≤ C_{L²} h²` with
constants independent of the mesh. -/
theorem p1BVPGalerkinSol_convergence {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (bcL bcR : EndpointBC)
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (U : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2)
    (hU : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (Wkp.lowerOrder 1 U)) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    ∃ C_H1 > 0, ∃ C_e > 0, ∃ C_L2 > 0,
      ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
        (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
        ‖wkpOneToW1p (Wkp.lowerOrder 1 U) -
            p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf‖ ≤
          C_H1 * subdivisionMeshSize mesh ∧
        sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q
          (wkpOneToW1p (Wkp.lowerOrder 1 U) -
            p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf) ≤
          C_e * subdivisionMeshSize mesh ∧
        ‖Wkp.value 2 U - W1p.value (p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge
            hq hq0 hbc hf)‖ ≤
          C_L2 * subdivisionMeshSize mesh ^ 2 := by
  dsimp only
  let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  obtain ⟨C_reg, hC_reg, hreg⟩ :=
    exists_wkp_two_of_isSturmLiouvilleBVPWeakSol hlr hβ₀ hβ_ge hβ_cd hB hq hq0 hbc
  obtain ⟨α_coer, hα, hcoer_raw⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ_inf hβ₀ hβ_ge hq hq0 hbc
  have hcoer_bd : ∀ v : bvpTestSubmodule hlr bcL bcR,
      α_coer * ‖v‖ ^ 2 ≤ sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq v v := fun v ↦ by
    rw [sturmLiouvilleBVPBilinTest_apply]; exact hcoer_raw v.1 v.2
  obtain ⟨M, hM, hM_le, hbdd⟩ : ∃ M > 0,
      ‖sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq‖ ≤ M ∧
      ∀ x y : bvpTestSubmodule hlr bcL bcR,
        |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖ := by
    refine ⟨‖sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq‖ + 1, by positivity,
      le_add_of_nonneg_right zero_le_one, fun x y ↦ ?_⟩
    rw [sturmLiouvilleBVPBilinTest_apply]
    exact ((sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq).le_opNorm₂ x.1 y.1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
        (norm_nonneg _))
  let C_H1 : ℝ := Real.sqrt (M / α_coer) *
    (Real.sqrt (1 + (xr - xl) ^ 2) * (‖Wkp.iteratedGradient 1 U‖ + 1))
  let C_e : ℝ := Real.sqrt M * C_H1
  let C_L2 : ℝ := M * Real.sqrt (1 + (xr - xl) ^ 2) * C_reg * C_H1
  refine ⟨C_H1, by positivity, C_e, by positivity, C_L2, by positivity, fun {N} {mesh} hmesh ↦ ?_⟩
  have hH1_bound := p1BVPGalerkinSol_h1_bound hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf
    hM hbdd hα hcoer_bd U hU
  refine ⟨hH1_bound, ?_, p1BVPGalerkinSol_l2_bound hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0
    hbc hf hM hbdd hC_reg hreg U hU hH1_bound⟩
  let err := wkpOneToW1p (Wkp.lowerOrder 1 U) -
    p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ hβ_ge hq hq0 hbc hf
  have hbc_un := (isWellPosedSLBC_def xl xr q bcL bcR).1 hbc
  have hsq := sturmLiouvilleBVPEnergyNorm_sq_eq hlr bcL bcR hβ_inf hq
    (fun x hx ↦ hβ₀.le.trans (hβ_ge x hx)) hq0 hbc_un.1 hbc_un.2.1 err
  have hbdd_e : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq err err ≤ M * ‖err‖ ^ 2 :=
    (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm₂ _ err err).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)))
  have he_le : sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q err ≤ Real.sqrt M * ‖err‖ :=
    le_of_sq_le_sq (by rw [hsq, mul_pow, Real.sq_sqrt hM.le]; exact hbdd_e) (by positivity)
  exact he_le.trans ((mul_le_mul_of_nonneg_left hH1_bound (Real.sqrt_nonneg _)).trans_eq
    (by simp only [C_e]; ring))

end GeneralClassicalP1FEM
end Papers.arxiv_2108_06627
end
