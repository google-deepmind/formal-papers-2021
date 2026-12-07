module

public import Papers.arxiv_2108_06627.Interpolation
public import Papers.arxiv_2108_06627.SturmLiouville

import Papers.arxiv_2108_06627.IntervalBridges
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Global `P¹` Dirichlet Finite Element Space `V_h ⊂ H¹₀(x_l, x_r)` and Classical Galerkin System

Formalization of Section 2 (lines 172–216) of Baiying Dong and Zhilin Li,
*A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627):

* Piecewise constant hat-basis derivatives (`globalHatBasisDeriv`), `H¹₀(x_l, x_r)` hat basis
  (`hatBasisH10`), and conforming `N`-dimensional subspace `p1DirichletSubmodule`.
* Symmetric positive definite tridiagonal stiffness matrix `p1StiffnessMatrixSL` and load vector
  `p1LoadVecSL`, equivalence between Galerkin projection, Dirichlet energy minimization, and
  solving `A c = F`.
* Global nodal `P¹` interpolant `nodalP1InterpH10` with `O(h)` `H¹` and `O(h²)` `L²` estimates,
  and classical `P¹` Galerkin FEM error bounds `p1GalerkinSol_convergence` (`O(h)` in `H¹` and
  energy norms, `O(h²)` in `L²` via Aubin–Nitsche duality).

## Main declarations

* `globalHatBasisDeriv`, `hatBasisH10`, `p1DirichletSubmodule`, `linearIndependent_hatBasisH10`,
  `finrank_p1DirichletSubmodule`, `completeSpace_p1DirichletSubmodule`, `p1StiffnessMatrixSL`,
  `posDef_p1StiffnessMatrixSL`, `p1StiffnessMatrixSL_eq_zero_of_far`, `p1LoadVecSL`,
  `p1GalerkinSol`, `nodalP1InterpH10`, `norm_value_sub_nodalP1InterpH10_le`,
  `norm_sub_nodalP1InterpH10_le`, `p1GalerkinSol_convergence`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 2
  (Section 2, lines 172–216).

## Formalization notes

* Section 2 (line 173 & display eqs. lines 180–185) assumes a uniform step `h` while the mesh in
  line 159 is general; all definitions and convergence estimates here are proved for arbitrary
  strict interval subdivisions `Order.IsStrictIntervalSubdivision mesh xl xr`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval Matrix NNReal
  Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Global `P¹` Dirichlet Space `V_h ⊂ H¹₀(xl, xr)` and Classical `P¹` Galerkin System -/

section ClassicalP1FEM

/-- Piecewise constant derivative of the `j`-th global `P¹` hat basis function on open cells
`(mesh k.castSucc, mesh k.succ)`, extended by `0` at nodes and outside `(xl, xr)`. -/
def globalHatBasisDeriv {N : ℕ} (mesh : Fin (N + 2) → ℝ) (j : Fin (N + 2)) (x : ℝ) : ℝ :=
  ∑ k : Fin (N + 1),
    if x ∈ Ioo (mesh k.castSucc) (mesh k.succ) then
      if j = k.castSucc then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
      else if j = k.succ then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
      else 0
    else 0

/-- Definitional unfolding of `globalHatBasisDeriv`. -/
theorem globalHatBasisDeriv_def {N : ℕ} (mesh : Fin (N + 2) → ℝ) (j : Fin (N + 2)) (x : ℝ) :
    globalHatBasisDeriv mesh j x =
      ∑ k : Fin (N + 1),
        if x ∈ Ioo (mesh k.castSucc) (mesh k.succ) then
          if j = k.castSucc then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
          else if j = k.succ then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
          else 0
        else 0 := by
  rfl

/-- Open cells `(mesh k.castSucc, mesh k.succ)` of a strictly monotone subdivision are pairwise
disjoint. -/
theorem notMem_cell_Ioo_of_ne {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : StrictMono mesh)
    {k k' : Fin (N + 1)} (hne : k' ≠ k) {x : ℝ} (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    x ∉ Ioo (mesh k'.castSucc) (mesh k'.succ) := by
  intro hx'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k'.succ ≤ k.castSucc :=
      Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hlt)
    linarith [hmono.monotone hle, hx.1, hx'.2]
  · have hle : k.succ ≤ k'.castSucc :=
      Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hgt)
    linarith [hmono.monotone hle, hx.2, hx'.1]

/-- Cellwise value of `globalHatBasisDeriv` on an open cell `(mesh k.castSucc, mesh k.succ)`. -/
theorem globalHatBasisDeriv_eq_of_mem_Ioo {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (j : Fin (N + 2)) {k : Fin (N + 1)} {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasisDeriv mesh j x =
      if j = k.castSucc then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
      else if j = k.succ then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
      else 0 := by
  rw [globalHatBasisDeriv_def, Finset.sum_eq_single k]
  · exact ite_eq_left hx
  · intro k' _ hne
    exact ite_eq_right (notMem_cell_Ioo_of_ne hmono hne hx)
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Left-endpoint hat derivative `-1 / (mesh k.succ - mesh k.castSucc)` on open cell `k`. -/
theorem globalHatBasisDeriv_castSucc_eq {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasisDeriv mesh k.castSucc x = -1 / (mesh k.succ - mesh k.castSucc) := by
  rw [globalHatBasisDeriv_eq_of_mem_Ioo hmono k.castSucc hx, ite_eq_left rfl,
    linearLagrangeShapeDeriv_zero]
  ring

/-- Right-endpoint hat derivative `1 / (mesh k.succ - mesh k.castSucc)` on open cell `k`. -/
theorem globalHatBasisDeriv_succ_eq {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasisDeriv mesh k.succ x = 1 / (mesh k.succ - mesh k.castSucc) := by
  have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
  rw [globalHatBasisDeriv_eq_of_mem_Ioo hmono k.succ hx, ite_eq_right hne, ite_eq_left rfl,
    linearLagrangeShapeDeriv_one]
  ring

/-- Non-incident hat derivatives vanish on open cell `k`. -/
theorem globalHatBasisDeriv_eq_zero_of_ne {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) {j : Fin (N + 2)} {k : Fin (N + 1)}
    (hj0 : j ≠ k.castSucc) (hj1 : j ≠ k.succ) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasisDeriv mesh j x = 0 := by
  rw [globalHatBasisDeriv_eq_of_mem_Ioo hmono j hx, ite_eq_right hj0, ite_eq_right hj1]

/-- Classical differentiability of `globalHatBasis mesh j` with derivative
`globalHatBasisDeriv mesh j` on every open cell `(mesh k.castSucc, mesh k.succ)`. -/
theorem hasDerivAt_globalHatBasis_of_mem_cell {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (j : Fin (N + 2)) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (globalHatBasis mesh j) (globalHatBasisDeriv mesh j x) x := by
  rw [globalHatBasisDeriv_eq_of_mem_Ioo hmono j hx]
  exact PaperLib.FiniteElement.hasDerivAt_hatBasis_of_mem_Ioo hmono j hx

/-- Square-integrability `MemLp (globalHatBasisDeriv mesh j) 2 (volume.restrict (Ioo xl xr))`. -/
theorem memLp_globalHatBasisDeriv {N : ℕ} (xl xr : ℝ) (mesh : Fin (N + 2) → ℝ)
    (j : Fin (N + 2)) :
    MemLp (globalHatBasisDeriv mesh j) 2 (volume.restrict (Ioo xl xr)) := by
  have hfun : globalHatBasisDeriv mesh j = fun x ↦ ∑ k : Fin (N + 1),
      (Ioo (mesh k.castSucc) (mesh k.succ)).indicator
        (fun _ ↦ if j = k.castSucc then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
          else if j = k.succ then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
          else 0) x := by
    ext x
    simp [globalHatBasisDeriv_def, Set.indicator]
  rw [hfun]
  have aux : ∀ s : Finset (Fin (N + 1)),
      MemLp (fun x ↦ ∑ k ∈ s, (Ioo (mesh k.castSucc) (mesh k.succ)).indicator
        (fun _ ↦ if j = k.castSucc then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
          else if j = k.succ then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
          else 0) x) 2 (volume.restrict (Ioo xl xr)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      refine MemLp.add ?_ ih
      by_cases hlt : mesh k.castSucc < mesh k.succ
      · exact (memLp_const _).indicator measurableSet_Ioo.nullMeasurableSet
      · simp [Ioo_eq_empty hlt]
  exact aux Finset.univ

/-- Interior `P¹` hat basis function `i : Fin N` (associated with interior node
`mesh i.succ.castSucc`) lifted into `H¹₀(xl, xr) = W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2`. -/
def hatBasisH10 {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  liftSubdivisionH10 hlr hmesh
    (continuousOn_globalHatBasis hmesh i.succ.castSucc)
    (memLp_globalHatBasisDeriv xl xr mesh i.succ.castSucc)
    (hasWeakLineDerivOn_cell_of_hasDerivAt hmesh
      (continuousOn_globalHatBasis hmesh i.succ.castSucc)
      (memLp_globalHatBasisDeriv xl xr mesh i.succ.castSucc)
      (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono i.succ.castSucc))
    (by
      rw [← hmesh.isIntervalSubdivision.apply_zero, globalHatBasis_knot hmesh.strictMono]
      exact ite_eq_right fun h ↦ by have := congrArg Fin.val h; simp at this)
    (by
      rw [← hmesh.isIntervalSubdivision.apply_last, globalHatBasis_knot hmesh.strictMono]
      exact ite_eq_right fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at this
        omega)

/-- Almost-everywhere value formula for `hatBasisH10`. -/
theorem value_hatBasisH10_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) (i : Fin N) :
    W1p.value (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[
      volume.restrict (Ioo xl xr)] globalHatBasis mesh i.succ.castSucc :=
  value_liftSubdivisionH10_ae hlr hmesh _ _ _ _ _

/-- Almost-everywhere gradient formula for `hatBasisH10`. -/
theorem gradient_hatBasisH10_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) (i : Fin N) :
    W1p.gradient (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[
      volume.restrict (Ioo xl xr)] globalHatBasisDeriv mesh i.succ.castSucc :=
  gradient_liftSubdivisionH10_ae hlr hmesh _ _ _ _ _

/-- Pointwise continuous representative formula for `hatBasisH10`. -/
@[grind =]
theorem intervalRepresentativeL_hatBasisH10 {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) (t : Icc xl xr) :
    W1p.intervalRepresentativeL hlr
      (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) t =
        globalHatBasis mesh i.succ.castSucc t :=
  intervalRepresentativeL_liftSubdivisionH10 hlr hmesh _ _ _ _ _ t

/-- Conforming `P¹` homogeneous Dirichlet finite element space `V_h ⊂ H¹₀(xl, xr)`. -/
def p1DirichletSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    Submodule ℝ (W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :=
  Submodule.span ℝ (Set.range (hatBasisH10 hlr hmesh))

/-- Definitional unfolding of `p1DirichletSubmodule`. -/
theorem p1DirichletSubmodule_def {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    p1DirichletSubmodule hlr hmesh = Submodule.span ℝ (Set.range (hatBasisH10 hlr hmesh)) := by
  rfl

/-- Each interior hat function belongs to `p1DirichletSubmodule`. -/
theorem hatBasisH10_mem_p1DirichletSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) (i : Fin N) :
    hatBasisH10 hlr hmesh i ∈ p1DirichletSubmodule hlr hmesh :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Linear independence of `{hatBasisH10 hlr hmesh i}_{i : Fin N}` via interior nodal evaluation. -/
theorem linearIndependent_hatBasisH10 {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    LinearIndependent ℝ (hatBasisH10 hlr hmesh) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrArg
    (fun u : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ↦
      W1p.intervalRepresentativeL hlr (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
        ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, intervalRepresentativeL_hatBasisH10, globalHatBasis_knot hmesh.strictMono,
    Submodule.coe_zero, map_zero, ContinuousMap.zero_apply] at hval
  rw [Finset.sum_eq_single j] at hval
  · simpa using hval
  · intro i _ hij
    have hne : i.succ.castSucc ≠ j.succ.castSucc := fun h ↦
      hij (Fin.succ_injective _ (Fin.castSucc_injective _ h))
    rw [ite_eq_right hne, mul_zero]
  · exact fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem

/-- Canonical basis of `p1DirichletSubmodule hlr hmesh` indexed by `Fin N`. -/
def p1DirichletBasis {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    Module.Basis (Fin N) ℝ (p1DirichletSubmodule hlr hmesh) :=
  Module.Basis.span (linearIndependent_hatBasisH10 hlr hmesh)

/-- The `P¹` Dirichlet space `p1DirichletSubmodule hlr hmesh` has dimension `N`. -/
theorem finrank_p1DirichletSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    Module.finrank ℝ (p1DirichletSubmodule hlr hmesh) = N := by
  rw [Module.finrank_eq_card_basis (p1DirichletBasis hlr hmesh), Fintype.card_fin]

/-- Completeness of the finite-dimensional `P¹` Dirichlet subspace `p1DirichletSubmodule`. -/
theorem completeSpace_p1DirichletSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    CompleteSpace (p1DirichletSubmodule hlr hmesh) := by
  have _ : FiniteDimensional ℝ (p1DirichletSubmodule hlr hmesh) :=
    Module.Finite.of_basis (p1DirichletBasis hlr hmesh)
  exact FiniteDimensional.completeSpace ℝ (p1DirichletSubmodule hlr hmesh)

/-- Classical `P¹` Sturm–Liouville stiffness matrix `A_{ij} = a(φ_i, φ_j)` (Section 2, line 208). -/
def p1StiffnessMatrixSL {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    sturmLiouvilleBilinH10 hβ hq (hatBasisH10 hlr hmesh i) (hatBasisH10 hlr hmesh j)

/-- Classical `P¹` Sturm–Liouville load vector `F_i = L(φ_i)` (Section 2, line 208). -/
def p1LoadVecSL {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) : Fin N → ℝ :=
  fun i ↦ sturmLiouvilleLoad hf (hatBasisH10 hlr hmesh i)

/-- Symmetry of `p1StiffnessMatrixSL`. -/
theorem p1StiffnessMatrixSL_isSymm {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    (p1StiffnessMatrixSL hlr hmesh hβ hq).IsSymm := by
  ext i j
  exact sturmLiouvilleBilinH10_comm hβ hq (hatBasisH10 hlr hmesh j) (hatBasisH10 hlr hmesh i)

private lemma dotProduct_p1StiffnessMatrixSL_mulVec {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) (c : Fin N → ℝ) :
    c ⬝ᵥ (p1StiffnessMatrixSL hlr hmesh hβ hq *ᵥ c) =
      sturmLiouvilleBilinH10 hβ hq
        (∑ i : Fin N, c i • hatBasisH10 hlr hmesh i)
        (∑ j : Fin N, c j • hatBasisH10 hlr hmesh j) := by
  simp only [dotProduct, Matrix.mulVec, p1StiffnessMatrixSL, Matrix.of_apply, map_sum,
    map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sturmLiouvilleBilinH10_comm hβ hq (hatBasisH10 hlr hmesh i)]
  ring

/-- Positive definiteness of `p1StiffnessMatrixSL` under `β ≥ β₀ > 0` and `q ≥ 0`. -/
theorem posDef_p1StiffnessMatrixSL {N : ℕ} {xl xr β₀ : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x) :
    (p1StiffnessMatrixSL hlr hmesh hβ hq).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨p1StiffnessMatrixSL_isSymm hlr hmesh hβ hq, fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_p1StiffnessMatrixSL_mulVec]
  have hne : (∑ i : Fin N, c i • hatBasisH10 hlr hmesh i) ≠ 0 := by
    intro hzero
    exact hc (funext fun i ↦ Fintype.linearIndependent_iff.mp
      (linearIndependent_hatBasisH10 hlr hmesh) c hzero i)
  have hcoer := coercive_bound_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0
    (∑ i : Fin N, c i • hatBasisH10 hlr hmesh i)
  have hpos : 0 < (β₀ / (1 + (xr - xl) ^ 2)) *
      ‖∑ i : Fin N, c i • hatBasisH10 hlr hmesh i‖ ^ 2 := by
    have hn : 0 < ‖∑ i : Fin N, c i • hatBasisH10 hlr hmesh i‖ := norm_pos_iff.mpr hne
    positivity
  linarith

/-- Whenever `|i - j| ≥ 2`, no cell `(mesh k.castSucc, mesh k.succ)` has both `i` and `j` as
endpoints. -/
theorem cell_disjoint_of_far {N : ℕ} {i j : Fin N}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (k : Fin (N + 1)) :
    (i.succ.castSucc ≠ k.castSucc ∧ i.succ.castSucc ≠ k.succ) ∨
      (j.succ.castSucc ≠ k.castSucc ∧ j.succ.castSucc ≠ k.succ) := by
  by_cases hi : i.succ.castSucc = k.castSucc ∨ i.succ.castSucc = k.succ
  · right
    rcases hi with hi0 | hi1
    · have hk : k.val = i.val + 1 := by
        have hv := congrArg Fin.val hi0
        simpa only [Fin.val_castSucc, Fin.val_succ] using hv.symm
      refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
      · have hv := congrArg Fin.val hj0
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · have hv := congrArg Fin.val hj1
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
    · have hk : k.val = i.val := by
        have hv := congrArg Fin.val hi1
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
      · have hv := congrArg Fin.val hj0
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · have hv := congrArg Fin.val hj1
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
  · push Not at hi
    exact Or.inl hi

/-- Tridiagonal sparsity of `p1StiffnessMatrixSL`: `A_{ij} = 0` whenever `|i - j| ≥ 2`. -/
theorem p1StiffnessMatrixSL_eq_zero_of_far {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    {i j : Fin N} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    p1StiffnessMatrixSL hlr hmesh hβ hq i j = 0 := by
  rw [p1StiffnessMatrixSL, Matrix.of_apply, sturmLiouvilleBilinH10_apply]
  have hae : (fun x ↦
      β x * (W1p.gradient (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x *
        W1p.gradient (hatBasisH10 hlr hmesh j : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x) +
      q x * (W1p.value (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x *
        W1p.value (hatBasisH10 hlr hmesh j : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x)) =ᵐ[
      volume.restrict (Ioo xl xr)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [value_hatBasisH10_ae hlr hmesh i, gradient_hatBasisH10_ae hlr hmesh i,
      value_hatBasisH10_ae hlr hmesh j, gradient_hatBasisH10_ae hlr hmesh j,
      ae_restrict_mem measurableSet_Ioo] with x hvi hgi hvj hgj hxI
    rw [hvi, hgi, hvj, hgj]
    have hIcc : x ∈ Icc xl xr := Ioo_subset_Icc_self hxI
    rw [← hmesh.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
      mem_iUnion] at hIcc
    obtain ⟨k, hk⟩ := hIcc
    by_cases hx_open : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)
    · rcases cell_disjoint_of_far hfar k with ⟨hi0, hi1⟩ | ⟨hj0, hj1⟩
      · rw [globalHatBasis_eq_zero_of_ne hmesh.strictMono hi0 hi1 hk,
          globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hi0 hi1 hx_open]
        ring
      · rw [globalHatBasis_eq_zero_of_ne hmesh.strictMono hj0 hj1 hk,
          globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hj0 hj1 hx_open]
        ring
    · have hnot_all : ∀ k' : Fin (N + 1), x ∉ Ioo (mesh k'.castSucc) (mesh k'.succ) := by
        intro k' hk'
        rcases lt_trichotomy k' k with hlt | rfl | hgt
        · have hle : k'.succ ≤ k.castSucc :=
            Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hlt)
          linarith [hmesh.strictMono.monotone hle, hk.1, hk'.2]
        · exact hx_open hk'
        · have hle : k.succ ≤ k'.castSucc :=
            Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hgt)
          linarith [hmesh.strictMono.monotone hle, hk.2, hk'.1]
      have hd_i : globalHatBasisDeriv mesh i.succ.castSucc x = 0 := by
        rw [globalHatBasisDeriv_def]
        exact Finset.sum_eq_zero fun k' _ ↦ ite_eq_right (hnot_all k')
      have hd_j : globalHatBasisDeriv mesh j.succ.castSucc x = 0 := by
        rw [globalHatBasisDeriv_def]
        exact Finset.sum_eq_zero fun k' _ ↦ ite_eq_right (hnot_all k')
      have hmul := globalHatBasis_mul_eq_zero_of_far hmesh.strictMono
        (by
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega : i.succ.castSucc.val + 1 < j.succ.castSucc.val ∨
            j.succ.castSucc.val + 1 < i.succ.castSucc.val) x
      rw [hd_i, hd_j]
      calc
        β x * (0 * 0) + q x * (globalHatBasis mesh i.succ.castSucc x *
            globalHatBasis mesh j.succ.castSucc x) =
            q x * (globalHatBasis mesh i.succ.castSucc x *
              globalHatBasis mesh j.succ.castSucc x) := by ring
        _ = 0 := by rw [hmul, mul_zero]
  rw [integral_congr_ae hae, MeasureTheory.integral_zero]

/-- Classical `P¹` Galerkin finite element solution `u_h ∈ V_h ⊂ H¹₀(xl, xr)`
(Section 2, lines 164–205). -/
@[expose] def p1GalerkinSol {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (@IsCoercive.galerkinSolution _ _ _ _
    (isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0)
    (p1DirichletSubmodule hlr hmesh)
    (completeSpace_p1DirichletSubmodule hlr hmesh)
    (sturmLiouvilleLoad hf) : p1DirichletSubmodule hlr hmesh)

/-- `p1GalerkinSol` lies in `p1DirichletSubmodule hlr hmesh`. -/
theorem p1GalerkinSol_mem {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    p1GalerkinSol hlr hmesh hβ hβ₀ hβ_ge hq hq0 hf ∈ p1DirichletSubmodule hlr hmesh :=
  (@IsCoercive.galerkinSolution _ _ _ _
    (isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0)
    (p1DirichletSubmodule hlr hmesh)
    (completeSpace_p1DirichletSubmodule hlr hmesh)
    (sturmLiouvilleLoad hf)).2

/-- Equivalence between `u_h = ∑ j, c_j • φ_j` solving the Galerkin equation and `A *ᵥ c = F`. -/
theorem sum_hatBasisH10_eq_p1GalerkinSol_iff_mulVec_eq {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) (c : Fin N → ℝ) :
    (∑ j : Fin N, c j • hatBasisH10 hlr hmesh j) =
        p1GalerkinSol hlr hmesh hβ hβ₀ hβ_ge hq hq0 hf ↔
      p1StiffnessMatrixSL hlr hmesh hβ hq *ᵥ c = p1LoadVecSL hlr hmesh hf := by
  let hcoer := isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0
  let _ := completeSpace_p1DirichletSubmodule hlr hmesh
  have hmem : (∑ j : Fin N, c j • hatBasisH10 hlr hmesh j) ∈ p1DirichletSubmodule hlr hmesh :=
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hatBasisH10_mem_p1DirichletSubmodule hlr hmesh j)
  constructor
  · intro heq
    ext i
    have hgal := hcoer.apply_galerkinSolution_eq (p1DirichletSubmodule hlr hmesh)
      (sturmLiouvilleLoad hf) (hatBasisH10_mem_p1DirichletSubmodule hlr hmesh i)
    change sturmLiouvilleBilinH10 hβ hq
      (p1GalerkinSol hlr hmesh hβ hβ₀ hβ_ge hq hq0 hf) (hatBasisH10 hlr hmesh i) =
      sturmLiouvilleLoad hf (hatBasisH10 hlr hmesh i) at hgal
    rw [← heq] at hgal
    simp only [Matrix.mulVec, dotProduct, p1StiffnessMatrixSL, Matrix.of_apply, p1LoadVecSL]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgal
    convert hgal using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, sturmLiouvilleBilinH10_comm]
  · intro hmat
    have hgal_eq : (⟨∑ j : Fin N, c j • hatBasisH10 hlr hmesh j, hmem⟩ :
        p1DirichletSubmodule hlr hmesh) =
        hcoer.galerkinSolution (p1DirichletSubmodule hlr hmesh) (sturmLiouvilleLoad hf) := by
      refine hcoer.eq_galerkinSolution (p1DirichletSubmodule hlr hmesh) fun w hw ↦ ?_
      rw [p1DirichletSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨d, rfl⟩ := hw
      have hrow : ∀ i : Fin N,
          (∑ j : Fin N, c j * sturmLiouvilleBilinH10 hβ hq
            (hatBasisH10 hlr hmesh j) (hatBasisH10 hlr hmesh i)) =
          sturmLiouvilleLoad hf (hatBasisH10 hlr hmesh i) := by
        intro i
        have hi := congr_fun hmat i
        simp only [Matrix.mulVec, dotProduct, p1StiffnessMatrixSL, Matrix.of_apply,
          p1LoadVecSL] at hi
        convert hi using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, sturmLiouvilleBilinH10_comm]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (d i * ·) (hrow i)
    exact congrArg Subtype.val hgal_eq

/-- Dirichlet energy minimization of `p1GalerkinSol` over `p1DirichletSubmodule`. -/
theorem p1GalerkinSol_dirichletEnergy_le {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ p1DirichletSubmodule hlr hmesh) :
    (sturmLiouvilleBilinH10 hβ hq).dirichletEnergy (sturmLiouvilleLoad hf)
        (p1GalerkinSol hlr hmesh hβ hβ₀ hβ_ge hq hq0 hf) ≤
      (sturmLiouvilleBilinH10 hβ hq).dirichletEnergy (sturmLiouvilleLoad hf) w := by
  let hcoer := isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0
  let _ := completeSpace_p1DirichletSubmodule hlr hmesh
  exact hcoer.dirichletEnergy_galerkinSolution_le (p1DirichletSubmodule hlr hmesh)
    (sturmLiouvilleBilinH10_comm hβ hq) (sturmLiouvilleLoad hf) hw

/-- Global nodal `P¹` interpolant `u_h^I = ∑ j : Fin N, w (mesh j.succ.castSucc) • φ_j` in
`p1DirichletSubmodule hlr hmesh` for functions vanishing at `xl` and `xr`. -/
def nodalP1InterpH10 {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  ∑ j : Fin N, w (mesh j.succ.castSucc) • hatBasisH10 hlr hmesh j

/-- Definitional unfolding of `nodalP1InterpH10`. -/
theorem nodalP1InterpH10_def {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    nodalP1InterpH10 hlr hmesh w =
      ∑ j : Fin N, w (mesh j.succ.castSucc) • hatBasisH10 hlr hmesh j := by
  rfl

/-- `nodalP1InterpH10` belongs to `p1DirichletSubmodule hlr hmesh`. -/
theorem nodalP1InterpH10_mem_p1DirichletSubmodule {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    nodalP1InterpH10 hlr hmesh w ∈ p1DirichletSubmodule hlr hmesh :=
  Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hatBasisH10_mem_p1DirichletSubmodule hlr hmesh j)

/-- Pointwise almost-everywhere expansion of a finite linear combination in `Lp ℝ 2 μ`. -/
theorem coeFn_sum_smul_ae {N : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : Fin N → ℝ) (f : Fin N → Lp ℝ 2 μ) (g : Fin N → α → ℝ)
    (h : ∀ j, (f j : α → ℝ) =ᵐ[μ] g j) :
    ((∑ j : Fin N, c j • f j : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ j : Fin N, c j * g j x := by
  have aux : ∀ s : Finset (Fin N),
      ((∑ j ∈ s, c j • f j : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ j ∈ s, c j * g j x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx using hx
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (c j • f j) (∑ i ∈ s, c i • f i),
        Lp.coeFn_smul (c j) (f j), h j, ih] with x ha hs hv hih
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hv, hih]
  exact aux Finset.univ

/-- On each closed cell `[mesh k.castSucc, mesh k.succ]`, the interior nodal `P¹` interpolant of a
function vanishing at `xl` and `xr` equals `Real.endpointLinearInterp`. -/
theorem sum_interior_hatBasis_eq_endpointLinearInterp {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {w : ℝ → ℝ} (hwxl : w xl = 0) (hwxr : w xr = 0) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    (∑ j : Fin N, w (mesh j.succ.castSucc) * globalHatBasis mesh j.succ.castSucc x) =
      Real.endpointLinearInterp (mesh k.castSucc) (mesh k.succ) w x := by
  have hfull : (∑ m : Fin (N + 2), w (mesh m) * globalHatBasis mesh m x) =
      ∑ j : Fin N, w (mesh j.succ.castSucc) * globalHatBasis mesh j.succ.castSucc x := by
    rw [Fin.sum_univ_succ, hmesh.isIntervalSubdivision.apply_zero, hwxl, zero_mul, zero_add,
      Fin.sum_univ_castSucc, show (Fin.last N).succ = Fin.last (N + 1) by rfl,
      hmesh.isIntervalSubdivision.apply_last, hwxr, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.castSucc_succ]
  have hne : mesh k.succ - mesh k.castSucc ≠ 0 :=
    (sub_pos.2 (hmesh.apply_castSucc_lt_succ k)).ne'
  rw [← hfull, ← Finset.sum_subset
    (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (N + 2))))]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne,
      globalHatBasis_castSucc_eq hmesh.strictMono k hx,
      globalHatBasis_succ_eq hmesh.strictMono k hx,
      Real.endpointLinearInterp_def]
    field_simp [hne]; ring
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [globalHatBasis_eq_zero_of_ne hmesh.strictMono hm.1 hm.2 hx, mul_zero]

/-- On each open cell `(mesh k.castSucc, mesh k.succ)`, the derivative of the interior nodal `P¹`
interpolant of a function vanishing at `xl` and `xr` equals the cell secant slope. -/
theorem sum_interior_hatBasisDeriv_eq_slope {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {w : ℝ → ℝ} (hwxl : w xl = 0) (hwxr : w xr = 0) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    (∑ j : Fin N, w (mesh j.succ.castSucc) * globalHatBasisDeriv mesh j.succ.castSucc x) =
      (w (mesh k.succ) - w (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc) := by
  have hfull : (∑ m : Fin (N + 2), w (mesh m) * globalHatBasisDeriv mesh m x) =
      ∑ j : Fin N, w (mesh j.succ.castSucc) * globalHatBasisDeriv mesh j.succ.castSucc x := by
    rw [Fin.sum_univ_succ, hmesh.isIntervalSubdivision.apply_zero, hwxl, zero_mul, zero_add,
      Fin.sum_univ_castSucc, show (Fin.last N).succ = Fin.last (N + 1) by rfl,
      hmesh.isIntervalSubdivision.apply_last, hwxr, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.castSucc_succ]
  rw [← hfull, ← Finset.sum_subset
    (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (N + 2))))]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne,
      globalHatBasisDeriv_castSucc_eq hmesh.strictMono k hx,
      globalHatBasisDeriv_succ_eq hmesh.strictMono k hx]
    ring
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hm.1 hm.2 hx, mul_zero]

private lemma value_nodalP1InterpH10_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    (W1p.value (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin N, w (mesh j.succ.castSucc) * globalHatBasis mesh j.succ.castSucc x := by
  have hval : (W1p.value (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
      Lp ℝ 2 (volume.restrict (Ioo xl xr))) =
      ∑ j : Fin N, w (mesh j.succ.castSucc) •
        W1p.value (hatBasisH10 hlr hmesh j : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
    rw [nodalP1InterpH10, ← W1p.valueL_apply, Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.coe_smul, map_smul, W1p.valueL_apply]
  rw [hval]
  exact coeFn_sum_smul_ae _ _ _ (value_hatBasisH10_ae hlr hmesh)

private lemma gradient_nodalP1InterpH10_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    (W1p.gradient (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin N,
        w (mesh j.succ.castSucc) * globalHatBasisDeriv mesh j.succ.castSucc x := by
  have hgrad : (W1p.gradient (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
      Lp ℝ 2 (volume.restrict (Ioo xl xr))) =
      ∑ j : Fin N, w (mesh j.succ.castSucc) •
        W1p.gradient (hatBasisH10 hlr hmesh j : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
    rw [nodalP1InterpH10, ← W1p.gradientL_apply, Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.coe_smul, map_smul, W1p.gradientL_apply]
  rw [hgrad]
  exact coeFn_sum_smul_ae _ _ _ (gradient_hatBasisH10_ae hlr hmesh)

private lemma wkp_two_ftc_data {xl xr : ℝ} (hlr : xl < xr)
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

private lemma norm_value_and_gradient_sub_nodalP1InterpH10_le {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2}
    (hW0 : Wkp.lowerOrder 1 W ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    let w : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
    ‖Wkp.value 2 W - W1p.value (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
      subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖ ∧
    ‖W1p.gradient (Wkp.lowerOrder 1 W) - W1p.gradient (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
      subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
  dsimp only
  set w : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
  set w₁ : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hlr W (projIcc xl xr hlr.le x)
  set w₂ : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 W x 1
  obtain ⟨hw_ae, hw₁_ae, hw_cont, hw₁_cont, hw₂_lp, hftc₁, hftc₂⟩ := wkp_two_ftc_data hlr W
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hW0
  rw [W1p.intervalTraceL_apply hlr (Wkp.lowerOrder 1 W)] at htr
  have hwxl : w xl = 0 := by
    rw [show w xl = W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W)
      (projIcc xl xr hlr.le xl) from rfl, projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le)]
    exact congrArg Prod.fst htr
  have hwxr : w xr = 0 := by
    rw [show w xr = W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W)
      (projIcc xl xr hlr.le xr) from rfl, projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le)]
    exact congrArg Prod.snd htr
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
  · have hdiff_ae : ((Wkp.value 2 W - W1p.value (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) : Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo xl xr)]
        fun x ↦ w x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
          globalHatBasis mesh j.succ.castSucc x := by
      filter_upwards [Lp.coeFn_sub (Wkp.value 2 W)
        (W1p.value (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)),
        hw_ae, value_nodalP1InterpH10_ae hlr hmesh w] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hsq : ‖Wkp.value 2 W - W1p.value (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
        (subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
      rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hdiff_ae]
      have hcell : ∀ k : Fin (N + 1),
          (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
              globalHatBasis mesh j.succ.castSucc x) ^ 2) ≤
          subdivisionMeshSize mesh ^ 4 *
            ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 := by
        intro k
        have hk_lt := hmesh.apply_castSucc_lt_succ k
        have hk_sub := Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hk_Ioo := Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hcongr : (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
              globalHatBasis mesh j.succ.castSucc x) ^ 2) =
            ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
              (w x - Real.endpointLinearInterp (mesh k.castSucc) (mesh k.succ) w x) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          rw [sum_interior_hatBasis_eq_endpointLinearInterp hmesh hwxl hwxr k
            (Ioo_subset_Icc_self hx)]
        rw [hcongr]
        have hloc := zero_endpoint_value_l2_sq_le hk_lt
          ((hw_cont.sub (Real.continuous_endpointLinearInterp _ _ w).continuousOn).mono hk_sub)
          (by simp [w]) (by simp [w, Real.endpointLinearInterp_right hk_lt.ne])
          (hftc_sub k).1 (hw₂_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl)) (hftc_sub k).2
        exact hloc.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 4)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
      calc
        (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
              globalHatBasis mesh j.succ.castSucc x) ^ 2)
            ≤ ∑ k : Fin (N + 1), subdivisionMeshSize mesh ^ 4 *
                ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcell k
        _ = subdivisionMeshSize mesh ^ 4 *
              ∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 := by
          rw [← Finset.mul_sum]
        _ ≤ subdivisionMeshSize mesh ^ 4 * ‖Wkp.iteratedGradient 1 W‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw2_sum
            (pow_nonneg (subdivisionMeshSize_nonneg hmesh.strictMono.monotone) 4)
        _ = (subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by ring
    rwa [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  · have hdiff_ae : ((W1p.gradient (Wkp.lowerOrder 1 W) -
        W1p.gradient (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
          Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ w₁ x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
          globalHatBasisDeriv mesh j.succ.castSucc x := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient (Wkp.lowerOrder 1 W))
        (W1p.gradient (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)),
        hw₁_ae, gradient_nodalP1InterpH10_ae hlr hmesh w] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hsq : ‖W1p.gradient (Wkp.lowerOrder 1 W) - W1p.gradient (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
        (subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
      rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hdiff_ae]
      have hcell : ∀ k : Fin (N + 1),
          (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w₁ x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
              globalHatBasisDeriv mesh j.succ.castSucc x) ^ 2) ≤
          subdivisionMeshSize mesh ^ 2 *
            ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 := by
        intro k
        have hk_lt := hmesh.apply_castSucc_lt_succ k
        have hk_sub := Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hk_Ioo := Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
          (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
        have hcongr : (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w₁ x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
              globalHatBasisDeriv mesh j.succ.castSucc x) ^ 2) =
            ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
              (w₁ x - (w (mesh k.succ) - w (mesh k.castSucc)) /
                (mesh k.succ - mesh k.castSucc)) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          rw [sum_interior_hatBasisDeriv_eq_slope hmesh hwxl hwxr k hx]
        rw [hcongr]
        have hloc := zero_endpoint_deriv_l2_sq_le hk_lt
          (by simp) (by simp [Real.endpointLinearInterp_right hk_lt.ne])
          ((hw₁_cont.sub continuousOn_const).mono hk_sub)
          (hftc_sub k).1 (hw₂_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl)) (hftc_sub k).2
        exact hloc.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr hk_lt.le) (cell_sub_le_subdivisionMeshSize mesh k) 2)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
      calc
        (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (w₁ x - ∑ j : Fin N, w (mesh j.succ.castSucc) *
              globalHatBasisDeriv mesh j.succ.castSucc x) ^ 2)
            ≤ ∑ k : Fin (N + 1), subdivisionMeshSize mesh ^ 2 *
                ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcell k
        _ = subdivisionMeshSize mesh ^ 2 *
              ∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (w₂ r) ^ 2 := by
          rw [← Finset.mul_sum]
        _ ≤ subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw2_sum (sq_nonneg _)
        _ = (subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by ring
    rwa [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (subdivisionMeshSize_nonneg hmesh.strictMono.monotone) (norm_nonneg _))]

/-- Global `O(h²)` `L²` interpolation estimate for `nodalP1InterpH10` on `H²(xl, xr) ∩ H¹₀(xl, xr)`.
-/
theorem norm_value_sub_nodalP1InterpH10_le {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2}
    (hW0 : Wkp.lowerOrder 1 W ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    let w : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
    ‖Wkp.value 2 W - W1p.value (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
      subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖ :=
  (norm_value_and_gradient_sub_nodalP1InterpH10_le hlr hmesh hW0).1

/-- Canonical coercion of `Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 1` into
`W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2`. -/
@[expose] def wkpOneToW1p {xl xr : ℝ} (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 1) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 := u

theorem wkpOneToW1p_value_lowerOrder_one {xl xr : ℝ}
    (W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2) :
    W1p.value (wkpOneToW1p (Wkp.lowerOrder 1 W)) = Wkp.value 2 W := by
  rw [wkpOneToW1p, ← Wkp.value_lowerOrder_one]

theorem wkpOneToW1p_gradient_lowerOrder_one {xl xr : ℝ}
    (W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2) :
    W1p.gradient (wkpOneToW1p (Wkp.lowerOrder 1 W)) = W1p.gradient (Wkp.lowerOrder 1 W) := by rfl

/-- Global `O(h)` `H¹` interpolation estimate for `nodalP1InterpH10` on `H²(xl, xr) ∩ H¹₀(xl, xr)`.
-/
theorem norm_sub_nodalP1InterpH10_le {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {W : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2}
    (hW0 : Wkp.lowerOrder 1 W ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    let w : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
    ‖wkpOneToW1p (Wkp.lowerOrder 1 W) -
        (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
      Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖ := by
  dsimp only
  set w : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 W) (projIcc xl xr hlr.le x)
  obtain ⟨hv, hg⟩ := norm_value_and_gradient_sub_nodalP1InterpH10_le hlr hmesh hW0
  have hv_eq : W1p.value (wkpOneToW1p (Wkp.lowerOrder 1 W) -
      (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) =
      Wkp.value 2 W - W1p.value (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, wkpOneToW1p,
      ← Wkp.value_lowerOrder_one]
  have hg_eq : W1p.gradient (wkpOneToW1p (Wkp.lowerOrder 1 W) -
      (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) =
      W1p.gradient (Wkp.lowerOrder 1 W) - W1p.gradient (nodalP1InterpH10 hlr hmesh w :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply, wkpOneToW1p]
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hh_le := subdivisionMeshSize_le_length hmesh.isIntervalSubdivision
  have hsq : ‖wkpOneToW1p (Wkp.lowerOrder 1 W) -
      (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      (Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
        ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hv_eq, hg_eq]
    have hv_sq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hg_sq := pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hh4 : subdivisionMeshSize mesh ^ 4 ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 := by
      calc
        subdivisionMeshSize mesh ^ 4 =
            subdivisionMeshSize mesh ^ 2 * subdivisionMeshSize mesh ^ 2 := by ring
        _ ≤ (xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh_nn hh_le 2) (sq_nonneg _)
    calc
      ‖Wkp.value 2 W - W1p.value (nodalP1InterpH10 hlr hmesh w :
          W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2 +
          ‖W1p.gradient (Wkp.lowerOrder 1 W) - W1p.gradient (nodalP1InterpH10 hlr hmesh w :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ^ 2
          ≤ (subdivisionMeshSize mesh ^ 2 * ‖Wkp.iteratedGradient 1 W‖) ^ 2 +
              (subdivisionMeshSize mesh * ‖Wkp.iteratedGradient 1 W‖) ^ 2 := add_le_add hv_sq hg_sq
      _ ≤ ((xr - xl) ^ 2 * subdivisionMeshSize mesh ^ 2 + subdivisionMeshSize mesh ^ 2) *
            ‖Wkp.iteratedGradient 1 W‖ ^ 2 := by nlinarith [sq_nonneg ‖Wkp.iteratedGradient 1 W‖]
      _ = (Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
            ‖Wkp.iteratedGradient 1 W‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rwa [← sq_le_sq₀ (norm_nonneg _) (by positivity)]

/-- Aubin–Nitsche `L²` duality estimate for any Galerkin-orthogonal error `e ∈ H¹₀(xl, xr)`
against a closed subspace `W ⊂ H¹₀(xl, xr)` with `H² → H¹` approximation rate `σ_W`. -/
theorem aubin_nitsche_sturmLiouville_le {xl xr β₀ M σ_W C_reg : ℝ} {β q : ℝ → ℝ}
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hM : 0 ≤ M) (hbdd : ∀ x y : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      |sturmLiouvilleBilinH10 hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖)
    (hσ : 0 ≤ σ_W) (hC_reg : 0 ≤ C_reg)
    (hreg : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo xl xr)))
      (z : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      IsSturmLiouvilleWeakSol xl xr β q g z →
      ∃ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Z = z ∧ ‖Z‖ ≤ C_reg * ‖hg.toLp g‖)
    (W : Submodule ℝ (W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2))
    (hadj_approx : ∀ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.lowerOrder 1 Z ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →
      ∃ w_star ∈ W, ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) -
        (w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤ σ_W * ‖Z‖)
    (e : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (horth : ∀ w ∈ W, sturmLiouvilleBilinH10 hβ_inf hq e w = 0) :
    ‖W1p.value e.1‖ ≤ M * σ_W * C_reg * ‖e‖ := by
  let g : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := W1p.value e.1
  change ‖g‖ ≤ M * σ_W * C_reg * ‖e‖
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hgpos
  · rw [← hg0]; positivity
  · obtain ⟨ψ, hψ, -⟩ :=
      existsUnique_isSturmLiouvilleWeakSol hβ_inf hβ₀ hβ_ge hq hq0 (Lp.memLp g)
    obtain ⟨Z, hZ_eq, hZ_norm⟩ := hreg (g : ℝ → ℝ) (Lp.memLp g) ψ hψ
    have hZ_w1p0 : Wkp.lowerOrder 1 Z ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 := by
      rw [hZ_eq]; exact (isSturmLiouvilleWeakSol_iff.1 hψ).1
    obtain ⟨w_star, hw_star, happrox⟩ := hadj_approx Z hZ_w1p0
    let ψ_h10 : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
      ⟨ψ, (isSturmLiouvilleWeakSol_iff.1 hψ).1⟩
    have hpair : ‖g‖ ^ 2 = sturmLiouvilleBilinH10 hβ_inf hq e (ψ_h10 - w_star) := by
      have h1 : ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
      have h2 : ⟪g, g⟫_ℝ = sturmLiouvilleLoad (Lp.memLp g) e := by
        rw [sturmLiouvilleLoad_def, MeasureTheory.Lp.toLp_coeFn]
      have h3 : sturmLiouvilleLoad (Lp.memLp g) e =
          sturmLiouvilleBilinH10 hβ_inf hq e ψ_h10 := by
        rw [sturmLiouvilleBilinH10_comm]
        exact (((isSturmLiouvilleWeakSol_iff_bilinH10 hβ_inf hq (Lp.memLp g)).1 hψ).2 e).symm
      rw [map_sub, horth w_star hw_star, sub_zero, h1, h2, h3]
    have hdiff_norm : ‖ψ_h10 - w_star‖ ≤ σ_W * ‖Z‖ := by
      change ‖ψ - (w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤ σ_W * ‖Z‖
      simpa only [wkpOneToW1p, hZ_eq] using happrox
    rw [MeasureTheory.Lp.toLp_coeFn] at hZ_norm
    have hsq : ‖g‖ ^ 2 ≤ (M * σ_W * C_reg * ‖e‖) * ‖g‖ := by
      calc
        ‖g‖ ^ 2 = sturmLiouvilleBilinH10 hβ_inf hq e (ψ_h10 - w_star) := hpair
        _ ≤ |sturmLiouvilleBilinH10 hβ_inf hq e (ψ_h10 - w_star)| := le_abs_self _
        _ ≤ M * ‖e‖ * ‖ψ_h10 - w_star‖ := hbdd e (ψ_h10 - w_star)
        _ ≤ M * ‖e‖ * (σ_W * (C_reg * ‖g‖)) :=
            mul_le_mul_of_nonneg_left
              (hdiff_norm.trans (mul_le_mul_of_nonneg_left hZ_norm hσ))
              (mul_nonneg hM (norm_nonneg _))
        _ = (M * σ_W * C_reg * ‖e‖) * ‖g‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hgpos

private lemma p1GalerkinSol_h1_bound {N : ℕ} {xl xr β₀ M : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (hM : 0 < M) (hbdd : ∀ x y : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      |sturmLiouvilleBilinH10 hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖)
    (U : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2)
    (hU : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.lowerOrder 1 U)) :
    let u₀ : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
      ⟨Wkp.lowerOrder 1 U, (isSturmLiouvilleWeakSol_iff.1 hU).1⟩
    ‖u₀ - p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf‖ ≤
      Real.sqrt (M / (β₀ / (1 + (xr - xl) ^ 2))) *
        (Real.sqrt (1 + (xr - xl) ^ 2) * (‖Wkp.iteratedGradient 1 U‖ + 1)) *
        subdivisionMeshSize mesh := by
  dsimp only
  let _ := completeSpace_p1DirichletSubmodule hlr hmesh
  let hcoer := isCoercive_sturmLiouvilleBilinH10 hβ_inf hq hβ₀ hβ_ge hq0
  set α : ℝ := β₀ / (1 + (xr - xl) ^ 2)
  set C_I : ℝ := Real.sqrt (1 + (xr - xl) ^ 2) * (‖Wkp.iteratedGradient 1 U‖ + 1)
  let u₀ : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    ⟨Wkp.lowerOrder 1 U, (isSturmLiouvilleWeakSol_iff.1 hU).1⟩
  have hu₀_sol : u₀ = hcoer.solutionOfFunctional (sturmLiouvilleLoad hf) :=
    hcoer.eq_solutionOfFunctional ((isSturmLiouvilleWeakSol_iff_bilinH10 hβ_inf hq hf).1 hU).2
  have hgal_eq : (p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf :
      W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
      hcoer.galerkinProjector (p1DirichletSubmodule hlr hmesh) u₀ := by
    rw [hu₀_sol]
    exact hcoer.coe_galerkinSolution_eq_galerkinProjector (p1DirichletSubmodule hlr hmesh)
      (sturmLiouvilleLoad hf)
  let u_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 U) (projIcc xl xr hlr.le x)
  have hint_u : ‖u₀ - nodalP1InterpH10 hlr hmesh u_rep‖ ≤ C_I * subdivisionMeshSize mesh := by
    have h1 := norm_sub_nodalP1InterpH10_le hlr hmesh (isSturmLiouvilleWeakSol_iff.1 hU).1
    refine h1.trans ?_
    have hmul : Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
        ‖Wkp.iteratedGradient 1 U‖ ≤
        Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh *
          (‖Wkp.iteratedGradient 1 U‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (Real.sqrt_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))
    exact hmul.trans_eq (by simp only [C_I]; ring)
  rw [hgal_eq]
  have hcea := hcoer.norm_sub_galerkinProjector_le_sqrt_of_bound (p1DirichletSubmodule hlr hmesh)
    (sturmLiouvilleBilinH10_comm hβ_inf hq) (by positivity : 0 < α)
    (coercive_bound_sturmLiouvilleBilinH10 hβ_inf hq hβ₀ hβ_ge hq0) hM.le hbdd u₀
    (nodalP1InterpH10_mem_p1DirichletSubmodule hlr hmesh u_rep)
  exact hcea.trans ((mul_le_mul_of_nonneg_left hint_u (Real.sqrt_nonneg _)).trans_eq (by ring))

private theorem p1GalerkinSol_orthogonality {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f u_w1p)
    {w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ p1DirichletSubmodule hlr hmesh) :
    sturmLiouvilleBilinH10 hβ hq
      (⟨u_w1p, (isSturmLiouvilleWeakSol_iff.1 hu).1⟩ -
        p1GalerkinSol hlr hmesh hβ hβ₀ hβ_ge hq hq0 hf) w = 0 := by
  dsimp only [p1GalerkinSol]
  have hu_eq := ((isSturmLiouvilleWeakSol_iff_bilinH10 hβ hq hf).1 hu).2 w
  have hgal := @IsCoercive.apply_galerkinSolution_eq _ _ _ _
    (isCoercive_sturmLiouvilleBilinH10 hβ hq hβ₀ hβ_ge hq0)
    (p1DirichletSubmodule hlr hmesh)
    (completeSpace_p1DirichletSubmodule hlr hmesh)
    (sturmLiouvilleLoad hf) w hw
  rw [map_sub, sub_apply, hu_eq, hgal, sub_self]

/-- **Classical `P¹` FEM convergence theorem** (Section 2, line 214): for `U ∈ H²(xl, xr)` solving
the Sturm–Liouville BVP, `‖U - u_h‖_{H¹} ≤ C_{H¹} h`, `‖U - u_h‖_e ≤ C_e h`, and
`‖U - u_h‖_{L²} ≤ C_{L²} h²` with constants independent of the mesh. -/
theorem p1GalerkinSol_convergence {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (U : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2)
    (hU : IsSturmLiouvilleWeakSol xl xr β q f (Wkp.lowerOrder 1 U)) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    ∃ C_H1 > 0, ∃ C_e > 0, ∃ C_L2 > 0,
      ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
        (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
        ‖wkpOneToW1p (Wkp.lowerOrder 1 U) -
            (p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf :
              W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
          C_H1 * subdivisionMeshSize mesh ∧
        sturmLiouvilleEnergyNorm xl xr β q
          (wkpOneToW1p (Wkp.lowerOrder 1 U) -
            (p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf :
              W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) ≤
          C_e * subdivisionMeshSize mesh ∧
        ‖Wkp.value 2 U - W1p.value (p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
          C_L2 * subdivisionMeshSize mesh ^ 2 := by
  dsimp only
  have hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  obtain ⟨C_reg, hC_reg, hreg⟩ :=
    exists_wkp_two_of_isSturmLiouvilleWeakSol hlr hβ₀ hβ_ge hβ_cd hB hq hq0
  set α : ℝ := β₀ / (1 + (xr - xl) ^ 2)
  set M : ℝ := ‖hβ_inf.toLp β‖ + ‖hq.toLp q‖ + 1
  have hM : 0 < M := by positivity
  have hM_le : ‖hβ_inf.toLp β‖ + ‖hq.toLp q‖ ≤ M := by simp only [M]; linarith
  have hbdd : ∀ x y : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      |sturmLiouvilleBilinH10 hβ_inf hq x y| ≤ M * ‖x‖ * ‖y‖ := fun x y ↦ by
    rw [sturmLiouvilleBilinH10_def]
    exact (abs_sturmLiouvilleBilin_le hβ_inf hq x.1 y.1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)) (norm_nonneg _))
  set C_I : ℝ := Real.sqrt (1 + (xr - xl) ^ 2) * (‖Wkp.iteratedGradient 1 U‖ + 1)
  set C_H1 : ℝ := Real.sqrt (M / α) * C_I
  have hC_H1 : 0 < C_H1 := by positivity
  set C_e : ℝ := Real.sqrt M * C_H1
  have hC_e : 0 < C_e := by positivity
  set σ₀ : ℝ := Real.sqrt (1 + (xr - xl) ^ 2)
  have hσ₀ : 0 < σ₀ := by positivity
  set C_L2 : ℝ := M * σ₀ * C_reg * C_H1
  have hC_L2 : 0 < C_L2 := by positivity
  refine ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, fun {N} {mesh} hmesh ↦ ?_⟩
  let u₀ : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    ⟨Wkp.lowerOrder 1 U, (isSturmLiouvilleWeakSol_iff.1 hU).1⟩
  have hH1_bound : ‖u₀ - p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf‖ ≤
      C_H1 * subdivisionMeshSize mesh :=
    p1GalerkinSol_h1_bound hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf hM hbdd U hU
  refine ⟨hH1_bound, ?_, ?_⟩
  · have he := sturmLiouvilleEnergyNorm_le_mul_norm hβ_inf hq
      (wkpOneToW1p (Wkp.lowerOrder 1 U) -
        (p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf :
          W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2))
    exact he.trans ((mul_le_mul (Real.sqrt_le_sqrt hM_le) hH1_bound
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by simp only [C_e]; ring))
  · have hAN := aubin_nitsche_sturmLiouville_le hβ_inf hβ₀ hβ_ge hq hq0 hM.le hbdd
      (mul_nonneg hσ₀.le (subdivisionMeshSize_nonneg hmesh.strictMono.monotone)) hC_reg.le hreg
      (p1DirichletSubmodule hlr hmesh)
      (fun Z hZw ↦ by
        let z_rep : ℝ → ℝ := fun x ↦
          W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
        refine ⟨nodalP1InterpH10 hlr hmesh z_rep,
          nodalP1InterpH10_mem_p1DirichletSubmodule hlr hmesh z_rep, ?_⟩
        have hz_int := norm_sub_nodalP1InterpH10_le hlr hmesh hZw
        dsimp only at hz_int
        exact hz_int.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 Z)
          (mul_nonneg hσ₀.le (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))))
      (u₀ - p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf)
      (fun w hw ↦ p1GalerkinSol_orthogonality hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf hU hw)
    have hval_eq : Wkp.value 2 U - W1p.value (p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
        W1p.value (u₀ - p1GalerkinSol hlr hmesh hβ_inf hβ₀ hβ_ge hq hq0 hf).1 := by
      rw [Submodule.coe_sub, ← W1p.valueL_apply (u₀.1 - _), map_sub, W1p.valueL_apply,
        W1p.valueL_apply, Wkp.value_lowerOrder_one]
    rw [hval_eq]
    have hcoeff_nn : 0 ≤ M * (σ₀ * subdivisionMeshSize mesh) * C_reg :=
      mul_nonneg (mul_nonneg hM.le
        (mul_nonneg hσ₀.le (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))) hC_reg.le
    exact hAN.trans ((mul_le_mul_of_nonneg_left hH1_bound hcoeff_nn).trans_eq
      (by simp only [C_L2]; ring))

end ClassicalP1FEM

end Papers.arxiv_2108_06627

end
