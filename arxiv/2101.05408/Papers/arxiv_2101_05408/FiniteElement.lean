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

public import Papers.arxiv_2101_05408.ContinuumWeakForm
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Liouville–Bratu Boundary Value Problem and 1D `P₁` Finite Element Discretization

Formalizes Section 2 of Ed Bueler, *The full approximation storage multigrid scheme: A 1D finite
element example* (`arXiv:2101.05408v3`), and re-exports Section 1 and the continuum Sobolev
`H₀¹[0, 1]` weak formulation from `Papers.«arxiv-2101.05408».ContinuumWeakForm`:

1. **Continuum BVP, MMS & `H₀¹[0, 1]` weak form (re-exported from `ContinuumWeakForm`)**:
   `-u'' - λ exp(u) = g` on `[0, 1]` with `u(0) = u(1) = 0`, manufactured solution
   `u(x) = sin(3 π x)`, weak operator `continuumWeakFunctional`, RHS functional
   `continuumRhsFunctional`, and integration-by-parts bridge
   `isWeakLiouvilleBratuSol_of_isClassical`.
2. **Uniform `P₁` space, `L²` Gram structure & exact stiffness**: nodal expansion on
   `MeasureTheory.unitP1Submodule N`, point-value recovery `u^h(x_p) = u[p]`, hat basis Kronecker
   delta and tridiagonal `L²` inner products (non-orthonormality for `N ≥ 1`), and exact
   stiffness integrals `∫₀¹ ψ_p'(x) ψ_q'(x) dx = (Matrix.poissonP1Stiffness N) p q` and
   `∫₀¹ (w^h)'(x) ψ_p'(x) dx = (Matrix.poissonP1Stiffness N *ᵥ w) p`.
3. **Discrete FE operator, quadrature, monotonicity, well-posedness & error bound**:
   right-linearity and left-nonlinearity of `F^h`, three-point stencil, composite trapezoid
   quadrature identities for `f ψ_p` and `exp(w^h) ψ_p`, RHS `ℓ^h[ψ_p] = h g(x_p)`, residual
   `r^h(w^h) = ℓ^h - F^h(w^h)`, strict monotonicity/uniqueness for `λ ≤ 0`, linear (`λ = 0`)
   existence-uniqueness, zero-RHS and non-degenerate `λ < 0` witnesses, and triangle bound
   `‖w^h - u‖ ≤ ‖w^h - u^h‖ + ‖u^h - u‖`.

## Main declarations

* Re-exported from `Papers.«arxiv-2101.05408».ContinuumWeakForm`: `liouvilleBratuResidual`,
  `IsClassicalLiouvilleBratuSol`, `mmsExactSol`, `mmsSourceTerm`,
  `isClassicalLiouvilleBratuSol_mmsExactSol`, `UnitIntervalH01`, `continuumWeakFunctional`,
  `continuumWeakOp`, `continuumRhsFunctional`, `IsWeakLiouvilleBratuSol`,
  `isWeakLiouvilleBratuSol_of_isClassical`.
* Uniform `P₁` space & `L²` Gram structure: `meshStep`, `interiorNode`, `nodalFunction`,
  `nodalFunction_toLp_eq_unitP1CoordEquiv`, `hatBasisFun_interiorNode`, `inner_unitP1HatL2_self`,
  `norm_sq_unitP1HatL2`, `inner_unitP1HatL2_adj`, `inner_unitP1HatL2_eq_zero_of_far`,
  `not_orthonormal_unitP1HatL2`, `integral_deriv_hatBasisFun_mul`,
  `integral_deriv_nodalFunction_mul_hatBasisFun`.
* Discrete FE system, quadrature & well-posedness: `poissonP1Stiffness_mulVec_apply`, `feWeakOp`,
  `feWeakOp_add_right`, `feWeakOp_smul_right`, `feWeakOp_not_add_left`,
  `feWeakOp_apply_basis_threePoint`, `feRhsFunctional`, `compositeTrapezoid_hatBasisFun`,
  `compositeTrapezoid_exp_nodalFunction_mul_hatBasisFun`, `feResidual`,
  `feResidual_eq_zero_iff_basis`, `feWeakOp_strictMono_of_lam_nonpos`,
  `feWeakOp_injective_of_lam_nonpos`, `feResidual_eq_zero_unique_of_lam_nonpos`,
  `existsUnique_feResidual_zero_eq_zero`, `exists_feResidual_eq_zero_zero_rhs`,
  `exists_feResidual_eq_zero_nondegenerate`, `numerical_error_le_algebraic_add_discretization`.

## Source correspondence

* `fas.tex` (`arXiv:2101.05408v3`):
  * Section 1 (`\label{sec:intro}`) & Section 2 (`\label{sec:femethod}`, `\label{weakform}`):
    re-exported from `ContinuumWeakForm`.
  * Section 2, Eqs. `\label{fespace}`, `\label{fesolution}`, `\label{fevector}`
    (`fas.tex:102-118`): `meshStep`, `interiorNode`, `nodalFunction`, `nodalFunction_interiorNode`,
    `nodalFunction_toLp_eq_unitP1CoordEquiv`, `hatBasisFun_interiorNode`, `inner_unitP1HatL2_self`,
    `norm_sq_unitP1HatL2`, `inner_unitP1HatL2_adj`, `inner_unitP1HatL2_eq_zero_of_far`,
    `not_orthonormal_unitP1HatL2`.
  * Section 2, Eqs. `\label{feoperator}`–`\label{feerror}` (`fas.tex:102-118, 136-148, 177, 218,
    263`): `integral_deriv_hatBasisFun_mul`, `integral_deriv_nodalFunction_mul_hatBasisFun`,
    `poissonP1Stiffness_mulVec_apply`, `feWeakOp`, `feWeakOp_add_right`, `feWeakOp_smul_right`,
    `feWeakOp_not_add_left`, `feWeakOp_apply_basis_threePoint`, `feRhsFunctional`,
    `compositeTrapezoid_hatBasisFun`, `compositeTrapezoid_exp_nodalFunction_mul_hatBasisFun`,
    `feResidual`, `feResidual_apply_basis`, `feResidual_eq_zero_iff_basis`,
    `feWeakOp_strictMono_of_lam_nonpos`, `feWeakOp_injective_of_lam_nonpos`,
    `feResidual_eq_zero_unique_of_lam_nonpos`, `existsUnique_feResidual_zero_eq_zero`,
    `exists_feResidual_eq_zero_zero_rhs`, `exists_feResidual_eq_zero_nondegenerate`,
    `numerical_error_le_algebraic_add_discretization`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_05408

/-! ### Section 2: Uniform `P₁` Mesh, Nodal Representation, and Stiffness Matrix -/

/-- Mesh width `h = 1 / (N + 1)` on `[0, 1]` with `N` interior nodes (`m = N + 1` elements). -/
def meshStep (N : ℕ) : ℝ :=
  Real.uniformMeshStep 0 1 (N + 1)

/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def (N : ℕ) : meshStep N = 1 / ((N : ℝ) + 1) := by
  rw [meshStep, Real.uniformMeshStep_def, sub_zero, Nat.cast_add, Nat.cast_one]

/-- Strict positivity of `meshStep N`. -/
theorem meshStep_pos (N : ℕ) : 0 < meshStep N :=
  Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)

/-- The `p`-th interior node `x_{p+1} = (p + 1) / (N + 1)` in `(0, 1)` for `p : Fin N`. -/
def interiorNode (N : ℕ) (p : Fin N) : ℝ :=
  Real.uniformMeshNode 0 1 (N + 1) (p.1 + 1)

/-- Definitional unfolding of `interiorNode`. -/
theorem interiorNode_def (N : ℕ) (p : Fin N) :
    interiorNode N p = ((p.1 : ℝ) + 1) / ((N : ℝ) + 1) := by
  rw [interiorNode, Real.uniformMeshNode_def, Real.uniformMeshStep_def]
  push_cast
  ring

/-- Pointwise piecewise-linear function `w^h(x) = ∑_{p=0}^{N-1} w[p] ψ_{p+1}(x)` in `S^h`
corresponding to nodal vector `w : Fin N → ℝ`. -/
def nodalFunction (N : ℕ) (w : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ p : Fin N, w p * Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) x

/-- Definitional unfolding of `nodalFunction`. -/
theorem nodalFunction_def (N : ℕ) (w : Fin N → ℝ) (x : ℝ) :
    nodalFunction N w x = ∑ p : Fin N, w p * Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) x := rfl

/-- Homogeneous Dirichlet vanishing `w^h(0) = 0`. -/
@[simp, grind =]
theorem nodalFunction_zero (N : ℕ) (w : Fin N → ℝ) : nodalFunction N w 0 = 0 := by
  rw [nodalFunction_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h0 := Real.hatBasisFun_node_of_ne (a := 0) (b := 1) zero_lt_one (Nat.succ_pos N)
    (j := p.1 + 1) (k := 0) (by omega)
  rw [Real.uniformMeshNode_zero] at h0
  rw [h0, mul_zero]

/-- Homogeneous Dirichlet vanishing `w^h(1) = 0`. -/
@[simp, grind =]
theorem nodalFunction_one (N : ℕ) (w : Fin N → ℝ) : nodalFunction N w 1 = 0 := by
  rw [nodalFunction_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h1 := Real.hatBasisFun_node_of_ne (a := 0) (b := 1) zero_lt_one (Nat.succ_pos N)
    (j := p.1 + 1) (k := N + 1) (by omega)
  rw [Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)] at h1
  rw [h1, mul_zero]

/-- Pointwise nodal identity `w^h(x_p) = w[p]` for every interior node `p : Fin N`. -/
@[simp, grind =]
theorem nodalFunction_interiorNode (N : ℕ) (w : Fin N → ℝ) (p : Fin N) :
    nodalFunction N w (interiorNode N p) = w p := by
  rw [nodalFunction_def, interiorNode, Finset.sum_eq_single p]
  · rw [Real.hatBasisFun_node_self, mul_one]
  · intro q _ hqp
    have hne : q.1 + 1 ≠ p.1 + 1 := fun h ↦ hqp (Fin.ext (Nat.succ.inj h))
    rw [Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N) hne, mul_zero]
  · exact fun hp ↦ absurd (Finset.mem_univ p) hp

/-- Continuity of `nodalFunction N w` on `ℝ`. -/
theorem continuous_nodalFunction (N : ℕ) (w : Fin N → ℝ) : Continuous (nodalFunction N w) := by
  unfold nodalFunction
  have hterm : ∀ p : Fin N,
      Continuous (fun x ↦ w p * Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) x) :=
    fun p ↦ continuous_const.mul (Real.continuous_hatBasisFun 0 1 (N + 1) (p.1 + 1))
  fun_prop

/-- Embedding `nodalFunction N w` into `UnitIntervalL2` agrees with the canonical coordinate
isomorphism `MeasureTheory.unitP1CoordEquiv N w`. -/
theorem nodalFunction_toLp_eq_unitP1CoordEquiv (N : ℕ) (w : Fin N → ℝ) :
    (memLp_unitInterval_of_continuousOn (continuous_nodalFunction N w).continuousOn).toLp
      (nodalFunction N w) = (unitP1CoordEquiv N w : UnitIntervalL2) := by
  rw [coe_unitP1CoordEquiv_apply]
  have hae : nodalFunction N w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      ((∑ p : Fin N, w p • unitP1HatL2 N p : UnitIntervalL2) : ℝ → ℝ) := by
    have hsum : ∀ s : Finset (Fin N),
        (fun x ↦ ∑ p ∈ s, w p * Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) x)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        ((∑ p ∈ s, w p • unitP1HatL2 N p : UnitIntervalL2) : ℝ → ℝ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact (Filter.EventuallyEq.of_eq rfl).trans
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        filter_upwards [ih, (memLp_unitInterval_of_continuousOn
            (Real.continuous_hatBasisFun 0 1 (N + 1) (a.1 + 1)).continuousOn).coeFn_toLp,
          Lp.coeFn_smul (w a) (unitP1HatL2 N a),
          Lp.coeFn_add (w a • unitP1HatL2 N a) (∑ p ∈ s, w p • unitP1HatL2 N p)] with
          x h1 h2 h3 h4
        rw [h4, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, unitP1HatL2_def, h2, ← h1]
    exact hsum Finset.univ
  exact Lp.ext ((memLp_unitInterval_of_continuousOn
    (continuous_nodalFunction N w).continuousOn).coeFn_toLp.trans hae)

/-- Kronecker-delta identity `ψ_{p+1}(x_q) = δ_{pq}` at interior mesh nodes. -/
@[simp, grind =]
theorem hatBasisFun_interiorNode (N : ℕ) (p q : Fin N) :
    Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) (interiorNode N q) = if p = q then 1 else 0 := by
  rw [interiorNode, Real.hatBasisFun_node zero_lt_one (Nat.succ_pos N)]
  simp [Fin.ext_iff]

/-- Self `L²(0, 1)` inner product `⟪ψ_{p+1}, ψ_{p+1}⟫ = (2 / 3) h` of an interior hat function. -/
theorem inner_unitP1HatL2_self (N : ℕ) (p : Fin N) :
    ⟪unitP1HatL2 N p, unitP1HatL2 N p⟫ = (2 / 3 : ℝ) * meshStep N := by
  rw [inner_unitP1HatL2, Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), meshStep_def, one_div, one_div, mul_inv]
  ring

/-- Squared `L²(0, 1)` norm `‖ψ_{p+1}‖² = (2 / 3) h` of an interior hat function. -/
theorem norm_sq_unitP1HatL2 (N : ℕ) (p : Fin N) :
    ‖unitP1HatL2 N p‖ ^ 2 = (2 / 3 : ℝ) * meshStep N := by
  rw [← real_inner_self_eq_norm_sq, inner_unitP1HatL2_self]

/-- Adjacent `L²(0, 1)` inner product `⟪ψ_{p+1}, ψ_{q+1}⟫ = (1 / 6) h` for `|p - q| = 1`. -/
theorem inner_unitP1HatL2_adj (N : ℕ) {p q : Fin N} (hadj : p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) :
    ⟪unitP1HatL2 N p, unitP1HatL2 N q⟫ = (1 / 6 : ℝ) * meshStep N := by
  have hpq : p.1 ≠ q.1 := by omega
  rw [inner_unitP1HatL2, Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
    ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), meshStep_def, one_div, one_div, mul_inv]
  ring

/-- Orthogonality `⟪ψ_{p+1}, ψ_{q+1}⟫ = 0` of non-adjacent hat basis functions (`|p - q| > 1`). -/
theorem inner_unitP1HatL2_eq_zero_of_far (N : ℕ) {p q : Fin N}
    (hfar : ¬(p = q ∨ p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) :
    ⟪unitP1HatL2 N p, unitP1HatL2 N q⟫ = 0 := by
  have hpq : p.1 ≠ q.1 := fun h ↦ hfar (Or.inl (Fin.ext h))
  have hadj : ¬(p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) := fun h ↦ hfar (Or.inr h)
  rw [inner_unitP1HatL2, Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), mul_zero]

/-- Non-orthonormality of the `P₁` hat basis `{ψ_{p+1}}` in `L²(0, 1)` for every `N ≥ 1`. -/
theorem not_orthonormal_unitP1HatL2 {N : ℕ} (hN : 1 ≤ N) : ¬Orthonormal ℝ (unitP1HatL2 N) := by
  intro horth
  let p : Fin N := ⟨0, hN⟩
  have hnorm : ‖unitP1HatL2 N p‖ ^ 2 = 1 := by rw [horth.1 p, one_pow]
  rw [norm_sq_unitP1HatL2] at hnorm
  have hle : meshStep N ≤ 1 := by
    rw [meshStep_def]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by positivity)
  linarith

private lemma hatBasisFun_eq_on_cell_right (N m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    Real.hatBasisFun 0 1 (N + 1) m x =
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / meshStep N := by
  have hh_pos := meshStep_pos N
  have hdiff : Real.uniformMeshNode 0 1 (N + 1) (m + 1) -
      Real.uniformMeshNode 0 1 (N + 1) m = meshStep N :=
    Real.uniformMeshNode_succ_sub 0 1 (N + 1) m
  rw [Real.hatBasisFun_def, abs_of_nonneg (sub_nonneg.mpr hx.1.le),
    show 1 - (x - Real.uniformMeshNode 0 1 (N + 1) m) / Real.uniformMeshStep 0 1 (N + 1) =
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / meshStep N by
      change 1 - (x - Real.uniformMeshNode 0 1 (N + 1) m) / meshStep N = _
      rw [eq_div_iff hh_pos.ne']
      linarith [div_mul_cancel₀ (x - Real.uniformMeshNode 0 1 (N + 1) m) hh_pos.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2.le) hh_pos.le)]

private lemma hatBasisFun_eq_on_cell_left (N m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    Real.hatBasisFun 0 1 (N + 1) (m + 1) x =
      (x - Real.uniformMeshNode 0 1 (N + 1) m) / meshStep N := by
  have hh_pos := meshStep_pos N
  have hdiff : Real.uniformMeshNode 0 1 (N + 1) (m + 1) -
      Real.uniformMeshNode 0 1 (N + 1) m = meshStep N :=
    Real.uniformMeshNode_succ_sub 0 1 (N + 1) m
  rw [Real.hatBasisFun_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2.le),
    show 1 - (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / Real.uniformMeshStep 0 1 (N + 1) =
      (x - Real.uniformMeshNode 0 1 (N + 1) m) / meshStep N by
      change 1 - (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / meshStep N = _
      rw [eq_div_iff hh_pos.ne']
      linarith [div_mul_cancel₀ (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) hh_pos.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1.le) hh_pos.le)]

private lemma hasDerivAt_hatBasisFun_on_cell (N m r : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    HasDerivAt (Real.hatBasisFun 0 1 (N + 1) r)
      (if r = m + 1 then (meshStep N)⁻¹
        else if r = m then -(meshStep N)⁻¹
        else 0) x := by
  have hnhds : Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1)) ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
  split_ifs with h1 h2
  · subst h1
    have hev : Real.hatBasisFun 0 1 (N + 1) (m + 1) =ᶠ[nhds x]
        fun t ↦ (t - Real.uniformMeshNode 0 1 (N + 1) m) / meshStep N :=
      Filter.eventuallyEq_of_mem hnhds fun t ht ↦ hatBasisFun_eq_on_cell_left N m ht
    have hd : HasDerivAt (fun t ↦ (t - Real.uniformMeshNode 0 1 (N + 1) m) / meshStep N)
        (1 / meshStep N) x := ((hasDerivAt_id' x).sub_const _).div_const _
    rw [one_div] at hd
    exact hd.congr_of_eventuallyEq hev
  · subst h2
    have hev : Real.hatBasisFun 0 1 (N + 1) r =ᶠ[nhds x]
        fun t ↦ (Real.uniformMeshNode 0 1 (N + 1) (r + 1) - t) / meshStep N :=
      Filter.eventuallyEq_of_mem hnhds fun t ht ↦ hatBasisFun_eq_on_cell_right N r ht
    have hd : HasDerivAt (fun t ↦ (Real.uniformMeshNode 0 1 (N + 1) (r + 1) - t) / meshStep N)
        ((-1) / meshStep N) x := ((hasDerivAt_id' x).const_sub _).div_const _
    rw [show (-1 : ℝ) / meshStep N = -(meshStep N)⁻¹ by ring] at hd
    exact hd.congr_of_eventuallyEq hev
  · have hev : Real.hatBasisFun 0 1 (N + 1) r =ᶠ[nhds x] fun _ ↦ 0 := by
      refine Filter.eventuallyEq_of_mem hnhds fun t ht ↦ ?_
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) r
          ((Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)).trans ht.1.le)
      · exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega)
          (ht.2.le.trans (Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)))
    exact (hasDerivAt_const (x := x) (c := (0 : ℝ))).congr_of_eventuallyEq hev

private lemma deriv_hatBasisFun_on_cell (N m r : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    deriv (Real.hatBasisFun 0 1 (N + 1) r) x =
      if r = m + 1 then (meshStep N)⁻¹
      else if r = m then -(meshStep N)⁻¹
      else 0 :=
  (hasDerivAt_hatBasisFun_on_cell N m r hx).deriv

private lemma deriv_nodalFunction_on_cell (N m : ℕ) (w : Fin N → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    deriv (nodalFunction N w) x =
      ∑ q : Fin N, w q * deriv (Real.hatBasisFun 0 1 (N + 1) (q.1 + 1)) x := by
  have hterm : ∀ q ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun y ↦ w q * Real.hatBasisFun 0 1 (N + 1) (q.1 + 1) y)
        (w q * deriv (Real.hatBasisFun 0 1 (N + 1) (q.1 + 1)) x) x := fun q _ ↦ by
    have hq := hasDerivAt_hatBasisFun_on_cell N m (q.1 + 1) hx
    rw [hq.deriv]
    exact hq.const_mul (w q)
  exact (HasDerivAt.fun_sum hterm).deriv

private lemma integral_unitInterval_of_eqOn_cells (N : ℕ) (f : ℝ → ℝ) (c : ℕ → ℝ)
    (hcongr : ∀ m : ℕ, EqOn f (fun _ ↦ c m)
      (Ioo (Real.uniformMeshNode 0 1 (N + 1) m)
        (Real.uniformMeshNode 0 1 (N + 1) (m + 1)))) :
    ∫ x in (0 : ℝ)..1, f x = ∑ m : Fin (N + 1), c m.1 * meshStep N := by
  let xNode := Real.uniformMeshNode 0 1 (N + 1)
  have hcell : ∀ m : Fin (N + 1),
      ∫ x in xNode m.1..xNode (m.1 + 1), f x = c m.1 * meshStep N := by
    intro m
    have hlt : xNode m.1 < xNode (m.1 + 1) :=
      Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N) (Nat.lt_succ_self m.1)
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (hcongr m.1), setIntegral_const,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le),
      smul_eq_mul, Real.uniformMeshNode_succ_sub]
    exact mul_comm (meshStep N) (c m.1)
  have hsum : ∫ x in (0 : ℝ)..1, f x =
      ∑ m : Fin (N + 1), ∫ x in xNode m.1..xNode (m.1 + 1), f x := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∫ x in xNode m..xNode (m + 1), f x),
      intervalIntegral.sum_integral_adjacent_intervals]
    · dsimp only [xNode]
      rw [Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)]
    · intro m _
      have hlt : xNode m < xNode (m + 1) :=
        Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N) (Nat.lt_succ_self m)
      have hconst : IntervalIntegrable (fun _ : ℝ ↦ c m) volume (xNode m) (xNode (m + 1)) :=
        intervalIntegrable_const
      refine hconst.congr_ae ?_
      rw [uIoc_of_le hlt.le]
      exact (ae_restrict_congr_set Ioo_ae_eq_Ioc).mp
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx ↦
          (hcongr m hx).symm))
  rw [hsum]
  simp_rw [hcell]

/-- **Exact stiffness integral for 1D `P₁` nodal hat basis functions**:
`∫₀¹ ψ_{p+1}'(x) ψ_{q+1}'(x) dx = (Matrix.poissonP1Stiffness N) p q`. -/
theorem integral_deriv_hatBasisFun_mul (N : ℕ) (p q : Fin N) :
    ∫ x in (0 : ℝ)..1,
      deriv (Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)) x *
        deriv (Real.hatBasisFun 0 1 (N + 1) (q.1 + 1)) x =
      Matrix.poissonP1Stiffness N p q := by
  have hh_pos := meshStep_pos N
  have hh_eq : (meshStep N)⁻¹ = (N : ℝ) + 1 := by rw [meshStep_def, one_div, inv_inv]
  rw [integral_unitInterval_of_eqOn_cells N
      (fun x ↦ deriv (Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)) x *
        deriv (Real.hatBasisFun 0 1 (N + 1) (q.1 + 1)) x)
      (fun m ↦
        (if p.1 + 1 = m + 1 then (meshStep N)⁻¹
          else if p.1 + 1 = m then -(meshStep N)⁻¹ else 0) *
        (if q.1 + 1 = m + 1 then (meshStep N)⁻¹
          else if q.1 + 1 = m then -(meshStep N)⁻¹ else 0))
      (fun m x hx ↦ by
        dsimp only
        rw [deriv_hatBasisFun_on_cell N m (p.1 + 1) hx,
          deriv_hatBasisFun_on_cell N m (q.1 + 1) hx]),
    Matrix.poissonP1Stiffness_apply, Matrix.poissonTridiag_apply, ← hh_eq]
  by_cases hpq : p.1 = q.1
  · simp only [hpq, ↓reduceIte]
    let m0 : Fin (N + 1) := ⟨q.1, by omega⟩
    let m1 : Fin (N + 1) := ⟨q.1 + 1, by omega⟩
    have hmne : m0 ≠ m1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self q.1) (congrArg Fin.val h)
    rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin (N + 1))))]
    · rw [Finset.sum_pair hmne]; dsimp [m0, m1]
      split_ifs <;> first | omega | (field_simp [hh_pos.ne']; ring)
    · intro m _ hmn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmn
      have hm0 : m.1 ≠ q.1 := fun h ↦ hmn.1 (Fin.ext h)
      have hm1 : m.1 ≠ q.1 + 1 := fun h ↦ hmn.2 (Fin.ext h)
      split_ifs <;> first | omega | ring
  · by_cases hadj : p.1 + 1 = q.1 ∨ q.1 + 1 = p.1
    · simp only [hpq, hadj, ↓reduceIte]
      let m : Fin (N + 1) := ⟨min p.1 q.1 + 1, by omega⟩
      rw [Finset.sum_eq_single m]
      · dsimp [m]; split_ifs <;> first | omega | field_simp [hh_pos.ne']
      · intro r _ hrm
        have hne : r.1 ≠ min p.1 q.1 + 1 := Fin.val_ne_of_ne hrm
        split_ifs <;> first | omega | ring
      · exact fun hm ↦ absurd (Finset.mem_univ m) hm
    · simp only [hpq, hadj, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs <;> first | omega | ring

/-- **Exact stiffness integral for arbitrary `P₁` nodal functions**:
`∫₀¹ (w^h)'(x) ψ_{p+1}'(x) dx = (Matrix.poissonP1Stiffness N *ᵥ w) p`. -/
theorem integral_deriv_nodalFunction_mul_hatBasisFun (N : ℕ) (w : Fin N → ℝ) (p : Fin N) :
    ∫ x in (0 : ℝ)..1,
      deriv (nodalFunction N w) x * deriv (Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)) x =
      (Matrix.poissonP1Stiffness N *ᵥ w) p := by
  let g : ℕ → ℕ → ℝ := fun r m ↦
    if r = m + 1 then (meshStep N)⁻¹ else if r = m then -(meshStep N)⁻¹ else 0
  rw [integral_unitInterval_of_eqOn_cells N
    (fun x ↦ deriv (nodalFunction N w) x * deriv (Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)) x)
    (fun m ↦ ∑ q : Fin N, g (p.1 + 1) m * g (q.1 + 1) m * w q)
    (fun m x hx ↦ by
      dsimp only
      rw [deriv_nodalFunction_on_cell N m w hx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [g]
      rw [deriv_hatBasisFun_on_cell N m (q.1 + 1) hx,
        deriv_hatBasisFun_on_cell N m (p.1 + 1) hx]
      ring)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← integral_deriv_hatBasisFun_mul N p q,
    integral_unitInterval_of_eqOn_cells N
      (fun x ↦ deriv (Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)) x *
        deriv (Real.hatBasisFun 0 1 (N + 1) (q.1 + 1)) x)
      (fun m ↦ g (p.1 + 1) m * g (q.1 + 1) m)
      (fun m x hx ↦ by
        dsimp only [g]
        rw [deriv_hatBasisFun_on_cell N m (p.1 + 1) hx,
          deriv_hatBasisFun_on_cell N m (q.1 + 1) hx]),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-! ### Section 2: Discrete Finite Element Operator `F^h`, Functional `ℓ^h`, and Residual `r^h` -/

/-- Discrete trapezoid-quadrature finite element nonlinear operator
`F^h : unitP1Submodule N → Module.Dual ℝ (unitP1Submodule N)` defined on the hat basis by
`F^h(w^h)[ψ_p] = (1/h)(2 w[p] - w[p-1] - w[p+1]) - h λ exp(w[p])`. -/
def feWeakOp (N : ℕ) (lam : ℝ) (w : unitP1Submodule N) : Module.Dual ℝ (unitP1Submodule N) :=
  (unitP1Basis N).constr ℝ fun p ↦
    (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p -
      meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p)

/-- Basis evaluation formula for `feWeakOp`. -/
@[simp, grind =]
theorem feWeakOp_apply_basis (N : ℕ) (lam : ℝ) (w : unitP1Submodule N) (p : Fin N) :
    feWeakOp N lam w (unitP1Basis N p) =
      (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p -
        meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p) := by
  simp [feWeakOp]

/-- Right-argument additivity `F^h(w^h)[v₁ + v₂] = F^h(w^h)[v₁] + F^h(w^h)[v₂]` of `feWeakOp`. -/
theorem feWeakOp_add_right (N : ℕ) (lam : ℝ) (w v₁ v₂ : unitP1Submodule N) :
    feWeakOp N lam w (v₁ + v₂) = feWeakOp N lam w v₁ + feWeakOp N lam w v₂ :=
  map_add (feWeakOp N lam w) v₁ v₂

/-- Right-argument homogeneity `F^h(w^h)[c • v] = c * F^h(w^h)[v]` of `feWeakOp`. -/
theorem feWeakOp_smul_right (N : ℕ) (lam c : ℝ) (w v : unitP1Submodule N) :
    feWeakOp N lam w (c • v) = c * feWeakOp N lam w v := by
  rw [map_smul, smul_eq_mul]

/-- Left-argument nonlinearity of `feWeakOp`: for `N ≥ 1` and `λ ≠ 0`, `F^h` is not additive in
its first argument. -/
theorem feWeakOp_not_add_left {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ u₁ u₂ : unitP1Submodule N,
      feWeakOp N lam (u₁ + u₂) ≠ feWeakOp N lam u₁ + feWeakOp N lam u₂ := by
  refine ⟨0, 0, fun h ↦ ?_⟩
  have h0 := LinearMap.congr_fun h (unitP1Basis N ⟨0, hN⟩)
  rw [add_zero, LinearMap.add_apply, feWeakOp_apply_basis, map_zero (unitP1CoordEquiv N).symm,
    Matrix.mulVec_zero, Pi.zero_apply, Real.exp_zero, mul_one, zero_sub] at h0
  have hmul : meshStep N * lam = 0 := by linarith
  exact mul_ne_zero (meshStep_pos N).ne' hlam hmul

/-- When `λ = 0`, `feWeakOp N 0 w v` reduces to the exact `L^2` inner product
`⟪unitP1Laplacian N w, v⟫` with the discrete Dirichlet Laplacian. -/
theorem feWeakOp_zero_eq_inner_unitP1Laplacian (N : ℕ) (w v : unitP1Submodule N) :
    feWeakOp N 0 w v = ⟪unitP1Laplacian N w, v⟫ := by
  have heq : feWeakOp N 0 w = (innerSL ℝ (unitP1Laplacian N w)).toLinearMap := by
    refine (unitP1Basis N).ext fun p ↦ ?_
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [feWeakOp_apply_basis, mul_zero, zero_mul, sub_zero, inner_unitP1Laplacian]
    have hvp : (unitP1CoordEquiv N).symm (unitP1Basis N p) = Pi.single p 1 := by
      apply (unitP1CoordEquiv N).injective
      rw [LinearEquiv.apply_symm_apply]
      ext
      rw [coe_unitP1CoordEquiv_apply, coe_unitP1Basis_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Pi.single_eq_of_ne hqp]
      · exact fun hp ↦ absurd (Finset.mem_univ p) hp
    rw [hvp, Matrix.dotProduct_mulVec, dotProduct_single, mul_one, Matrix.mulVec, dotProduct,
      Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, (Matrix.isSymm_poissonP1Stiffness N).apply]
  exact LinearMap.congr_fun heq v

/-- Discrete trapezoid-quadrature right-hand side functional
`ℓ^h ∈ Module.Dual ℝ (unitP1Submodule N)` defined on the hat basis by `ℓ^h[ψ_p] = h g(x_p)`. -/
def feRhsFunctional (N : ℕ) (g : ℝ → ℝ) : Module.Dual ℝ (unitP1Submodule N) :=
  (unitP1Basis N).constr ℝ fun p ↦ meshStep N * g (interiorNode N p)

/-- Basis evaluation formula for `feRhsFunctional`. -/
@[simp, grind =]
theorem feRhsFunctional_apply_basis (N : ℕ) (g : ℝ → ℝ) (p : Fin N) :
    feRhsFunctional N g (unitP1Basis N p) = meshStep N * g (interiorNode N p) := by
  simp [feRhsFunctional]

/-- Discrete finite element residual functional `r^h(w^h) = ℓ^h - F^h(w^h)` in
`Module.Dual ℝ (unitP1Submodule N)`. -/
def feResidual (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) : Module.Dual ℝ (unitP1Submodule N) :=
  ell - feWeakOp N lam w

/-- Definitional unfolding of `feResidual`. -/
theorem feResidual_def (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) :
    feResidual N lam ell w = ell - feWeakOp N lam w := rfl

/-- Nodal basis evaluation formula for `feResidual`:
`r^h(w^h)[ψ_p] = ℓ^h[ψ_p] - (K_N w)[p] + h λ exp(w[p])`. -/
@[simp, grind =]
theorem feResidual_apply_basis (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) :
    feResidual N lam ell w (unitP1Basis N p) =
      ell (unitP1Basis N p) -
        (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p +
        meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p) := by
  rw [feResidual_def, LinearMap.sub_apply, feWeakOp_apply_basis]
  ring

/-- **Equivalence of discrete weak form and nodal nonlinear system**: `r^h(w^h) = 0` in
`Module.Dual ℝ (unitP1Submodule N)` if and only if `r^h(w^h)[ψ_p] = 0` at every interior node
`p : Fin N`. -/
theorem feResidual_eq_zero_iff_basis (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) :
    feResidual N lam ell w = 0 ↔ ∀ p : Fin N, feResidual N lam ell w (unitP1Basis N p) = 0 := by
  constructor
  · intro h p
    rw [h, LinearMap.zero_apply]
  · intro h
    exact (unitP1Basis N).ext fun p ↦ by rw [h p, LinearMap.zero_apply]

/-- Explicit three-point stencil formula for the stiffness matrix-vector product `(K_N w)[p]`. -/
theorem poissonP1Stiffness_mulVec_apply (N : ℕ) (w : Fin N → ℝ) (p : Fin N) :
    (Matrix.poissonP1Stiffness N *ᵥ w) p =
      (1 / meshStep N) *
        (2 * w p - (if h0 : 0 < p.1 then w ⟨p.1 - 1, by omega⟩ else 0) -
          (if h1 : p.1 + 1 < N then w ⟨p.1 + 1, h1⟩ else 0)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.poissonP1Stiffness_apply,
    Matrix.poissonTridiag_apply, mul_assoc]
  rw [show (1 / meshStep N) = (N : ℝ) + 1 by rw [meshStep_def, one_div_one_div], ← Finset.mul_sum]
  congr 1
  have hpt : ∀ j : Fin N,
      (if p.1 = j.1 then (2 : ℝ) else if p.1 + 1 = j.1 ∨ j.1 + 1 = p.1 then -1 else 0) * w j =
        (if j = p then 2 * w p else 0) +
          (if p.1 + 1 = j.1 then -w j else 0) +
          (if j.1 + 1 = p.1 then -w j else 0) := fun j ↦ by
    by_cases h1 : p.1 = j.1
    · have hjp : j = p := Fin.ext h1.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hjp h),
        ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega), hjp]
      ring
    · have hjp : j ≠ p := fun h ↦ h1 (congrArg Fin.val h).symm
      by_cases h2 : p.1 + 1 = j.1
      · simp [h1, hjp, h2, show j.1 + 1 ≠ p.1 by omega]
      · by_cases h3 : j.1 + 1 = p.1 <;> simp [h1, hjp, h2, h3]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_univ p)]
  have hs1 : (∑ j : Fin N, if p.1 + 1 = j.1 then -w j else 0) =
      -(if h1 : p.1 + 1 < N then w ⟨p.1 + 1, h1⟩ else 0) := by
    by_cases h1 : p.1 + 1 < N
    · rw [Finset.sum_eq_single ⟨p.1 + 1, h1⟩]
      · simp [h1]
      · intro j _ hj
        exact ite_eq_right (fun h ↦ hj (Fin.ext h.symm))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [h1, ↓reduceDIte, neg_zero]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun _ ↦ by omega)
  have hs0 : (∑ j : Fin N, if j.1 + 1 = p.1 then -w j else 0) =
      -(if h0 : 0 < p.1 then w ⟨p.1 - 1, by omega⟩ else 0) := by
    by_cases h0 : 0 < p.1
    · rw [Finset.sum_eq_single ⟨p.1 - 1, by omega⟩]
      · simp [h0, show p.1 - 1 + 1 = p.1 by omega]
      · intro j _ hj
        exact ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp; omega)))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [h0, ↓reduceDIte, neg_zero]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun _ ↦ by omega)
  rw [hs1, hs0]
  ring

/-- Explicit three-point stencil evaluation formula for `feWeakOp N lam w (unitP1Basis N p)`. -/
theorem feWeakOp_apply_basis_threePoint (N : ℕ) (lam : ℝ) (w : unitP1Submodule N) (p : Fin N) :
    feWeakOp N lam w (unitP1Basis N p) =
      (1 / meshStep N) *
        (2 * (unitP1CoordEquiv N).symm w p -
          (if h0 : 0 < p.1 then (unitP1CoordEquiv N).symm w ⟨p.1 - 1, by omega⟩ else 0) -
          (if h1 : p.1 + 1 < N then (unitP1CoordEquiv N).symm w ⟨p.1 + 1, h1⟩ else 0)) -
        meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p) := by
  rw [feWeakOp_apply_basis, poissonP1Stiffness_mulVec_apply]

/-- Uniform composite trapezoid quadrature identity against the interior hat function `ψ_{p+1}`:
`∑_{m=0}^{N} (h / 2) (f(x_m) ψ_{p+1}(x_m) + f(x_{m+1}) ψ_{p+1}(x_{m+1})) = h f(x_{p+1})`. -/
theorem compositeTrapezoid_hatBasisFun (N : ℕ) (f : ℝ → ℝ) (p : Fin N) :
    ∑ m : Fin (N + 1),
      (meshStep N / 2) *
        (f (Real.uniformMeshNode 0 1 (N + 1) m.1) *
            Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) (Real.uniformMeshNode 0 1 (N + 1) m.1) +
          f (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1)) *
            Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)
              (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1))) =
      meshStep N * f (interiorNode N p) := by
  let m0 : Fin (N + 1) := ⟨p.1, by omega⟩
  let m1 : Fin (N + 1) := ⟨p.1 + 1, by omega⟩
  have hmne : m0 ≠ m1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self p.1) (congrArg Fin.val h)
  have hterm : ∀ m : Fin (N + 1),
      (meshStep N / 2) *
        (f (Real.uniformMeshNode 0 1 (N + 1) m.1) *
            Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) (Real.uniformMeshNode 0 1 (N + 1) m.1) +
          f (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1)) *
            Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)
              (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1))) =
      if m = m0 ∨ m = m1 then (meshStep N / 2) * f (interiorNode N p) else 0 := fun m ↦ by
    rw [Real.hatBasisFun_node zero_lt_one (Nat.succ_pos N),
      Real.hatBasisFun_node zero_lt_one (Nat.succ_pos N), interiorNode]
    by_cases h0 : m = m0
    · have hm_val : m.1 = p.1 := congrArg Fin.val h0
      rw [hm_val, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (Or.inl h0)]; ring
    · by_cases h1 : m = m1
      · have hm_val : m.1 = p.1 + 1 := congrArg Fin.val h1
        rw [hm_val, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (Or.inr h1)]; ring
      · have hne1 : p.1 + 1 ≠ m.1 := fun h ↦ h1 (Fin.ext h.symm)
        have hne2 : p.1 + 1 ≠ m.1 + 1 := fun h ↦ h0 (Fin.ext (Nat.succ.inj h).symm)
        rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right (fun h ↦ h.elim h0 h1)]; ring
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin (N + 1))))]
  · rw [Finset.sum_pair hmne, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]; ring
  · intro m _ hmn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmn
    exact ite_eq_right fun h ↦ h.elim hmn.1 hmn.2

/-- Composite trapezoid quadrature of `exp(w^h(x)) ψ_{p+1}(x)` evaluates to `h exp(w[p])`. -/
theorem compositeTrapezoid_exp_nodalFunction_mul_hatBasisFun (N : ℕ) (w : Fin N → ℝ) (p : Fin N) :
    ∑ m : Fin (N + 1),
      (meshStep N / 2) *
        (Real.exp (nodalFunction N w (Real.uniformMeshNode 0 1 (N + 1) m.1)) *
            Real.hatBasisFun 0 1 (N + 1) (p.1 + 1) (Real.uniformMeshNode 0 1 (N + 1) m.1) +
          Real.exp (nodalFunction N w (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1))) *
            Real.hatBasisFun 0 1 (N + 1) (p.1 + 1)
              (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1))) =
      meshStep N * Real.exp (w p) := by
  rw [← nodalFunction_interiorNode N w p]
  exact compositeTrapezoid_hatBasisFun N (fun x ↦ Real.exp (nodalFunction N w x)) p

private lemma feWeakOp_apply_eq_dotProduct (N : ℕ) (lam : ℝ) (w z : unitP1Submodule N) :
    feWeakOp N lam w z =
      dotProduct ((unitP1CoordEquiv N).symm z)
          (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) -
        meshStep N * lam *
          ∑ p : Fin N,
            (unitP1CoordEquiv N).symm z p * Real.exp ((unitP1CoordEquiv N).symm w p) := by
  have hsingle : ∀ p : Fin N, (unitP1CoordEquiv N).symm (unitP1Basis N p) = Pi.single p 1 := by
    intro p
    apply (unitP1CoordEquiv N).injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    rw [coe_unitP1CoordEquiv_apply, coe_unitP1Basis_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Pi.single_eq_of_ne hqp]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  have hz : z = ∑ p : Fin N, (unitP1CoordEquiv N).symm z p • unitP1Basis N p := by
    apply (unitP1CoordEquiv N).symm.injective
    rw [map_sum]
    ext p
    simp only [map_smul, hsingle, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, mul_one]
    · intro q _ hqp
      rw [Pi.single_eq_of_ne hqp.symm, mul_zero]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  conv_lhs => rw [hz]
  simp only [map_sum, map_smul, smul_eq_mul, feWeakOp_apply_basis, mul_sub,
    Finset.sum_sub_distrib, dotProduct]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Strict monotonicity `(F^h(u) - F^h(v))[u - v] > 0` for `u ≠ v` whenever `λ ≤ 0`. -/
theorem feWeakOp_strictMono_of_lam_nonpos {N : ℕ} {lam : ℝ} (hlam : lam ≤ 0)
    {u v : unitP1Submodule N} (huv : u ≠ v) :
    0 < feWeakOp N lam u (u - v) - feWeakOp N lam v (u - v) := by
  let cu := (unitP1CoordEquiv N).symm u
  let cv := (unitP1CoordEquiv N).symm v
  let d := (unitP1CoordEquiv N).symm (u - v)
  have hd_eq : d = cu - cv := map_sub (unitP1CoordEquiv N).symm u v
  have hd_ne : d ≠ 0 := fun h0 ↦
    huv (sub_eq_zero.mp ((unitP1CoordEquiv N).symm.injective (h0.trans (map_zero _).symm)))
  have hstiff : 0 < dotProduct d (Matrix.poissonP1Stiffness N *ᵥ d) := by
    simpa only [star_trivial] using
      (Matrix.posDef_poissonP1Stiffness N).dotProduct_mulVec_pos hd_ne
  have hstiff_diff :
      dotProduct d (Matrix.poissonP1Stiffness N *ᵥ cu) -
          dotProduct d (Matrix.poissonP1Stiffness N *ᵥ cv) =
        dotProduct d (Matrix.poissonP1Stiffness N *ᵥ d) := by
    rw [hd_eq, Matrix.mulVec_sub, dotProduct_sub]
  have hexp_nonneg :
      0 ≤ meshStep N * (-lam) *
        ∑ p : Fin N, d p * (Real.exp (cu p) - Real.exp (cv p)) := by
    refine mul_nonneg (mul_nonneg (meshStep_pos N).le (neg_nonneg.mpr hlam)) ?_
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [show d p = cu p - cv p by rw [hd_eq, Pi.sub_apply]]
    rcases le_total (cu p) (cv p) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
  have hexp_eq :
      (∑ p : Fin N, d p * Real.exp (cu p)) - (∑ p : Fin N, d p * Real.exp (cv p)) =
        ∑ p : Fin N, d p * (Real.exp (cu p) - Real.exp (cv p)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hsplit :
      (dotProduct d (Matrix.poissonP1Stiffness N *ᵥ cu) -
          meshStep N * lam * ∑ p : Fin N, d p * Real.exp (cu p)) -
        (dotProduct d (Matrix.poissonP1Stiffness N *ᵥ cv) -
          meshStep N * lam * ∑ p : Fin N, d p * Real.exp (cv p)) =
        dotProduct d (Matrix.poissonP1Stiffness N *ᵥ d) +
          meshStep N * (-lam) * ∑ p : Fin N, d p * (Real.exp (cu p) - Real.exp (cv p)) := by
    rw [← hstiff_diff, ← hexp_eq]; ring
  rw [feWeakOp_apply_eq_dotProduct, feWeakOp_apply_eq_dotProduct]
  change _ > 0; rw [hsplit]
  exact add_pos_of_pos_of_nonneg hstiff hexp_nonneg

/-- Injectivity of the discrete finite element operator `F^h` on `S^h` whenever `λ ≤ 0`. -/
theorem feWeakOp_injective_of_lam_nonpos {N : ℕ} {lam : ℝ} (hlam : lam ≤ 0) :
    Function.Injective (feWeakOp N lam) := by
  intro u v huv; by_contra hne
  have hpos := feWeakOp_strictMono_of_lam_nonpos hlam hne
  rw [huv, sub_self] at hpos; exact lt_irrefl 0 hpos

/-- Uniqueness of solutions to the discrete nonlinear finite element system `r^h(u^h) = 0`
whenever `λ ≤ 0`. -/
theorem feResidual_eq_zero_unique_of_lam_nonpos {N : ℕ} {lam : ℝ} (hlam : lam ≤ 0)
    (ell : Module.Dual ℝ (unitP1Submodule N)) {u₁ u₂ : unitP1Submodule N}
    (h₁ : feResidual N lam ell u₁ = 0) (h₂ : feResidual N lam ell u₂ = 0) :
    u₁ = u₂ := by
  rw [feResidual_def, sub_eq_zero] at h₁ h₂
  exact feWeakOp_injective_of_lam_nonpos hlam (h₁.symm.trans h₂)

/-- Well-posedness of the linear (`λ = 0`) discrete finite element problem: every functional
`ℓ ∈ Module.Dual ℝ (unitP1Submodule N)` has a unique solution `u^h` to `r^h(u^h) = 0`. -/
theorem existsUnique_feResidual_zero_eq_zero (N : ℕ) (ell : Module.Dual ℝ (unitP1Submodule N)) :
    ∃! u : unitP1Submodule N, feResidual N 0 ell u = 0 := by
  let b : Fin N → ℝ := fun p ↦ ell (unitP1Basis N p)
  let c : Fin N → ℝ := (Matrix.poissonP1Stiffness N)⁻¹ *ᵥ b
  have hdet : IsUnit (Matrix.poissonP1Stiffness N).det :=
    isUnit_iff_ne_zero.mpr (Matrix.posDef_poissonP1Stiffness N).det_pos.ne'
  have hu : feResidual N 0 ell (unitP1CoordEquiv N c) = 0 := by
    rw [feResidual_eq_zero_iff_basis]; intro p
    have hKc : Matrix.poissonP1Stiffness N *ᵥ c = b := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [feResidual_apply_basis, LinearEquiv.symm_apply_apply (unitP1CoordEquiv N) c, hKc]
    dsimp only [b]; ring
  exact ⟨unitP1CoordEquiv N c, hu,
    fun v hv ↦ feResidual_eq_zero_unique_of_lam_nonpos le_rfl ell hv hu⟩

/-- Non-vacuity witness: for `λ = 0` and homogeneous right-hand side `g = 0`, `u^h = 0` is an
exact solution of the discrete finite element residual equation `r^h(0) = 0`. -/
theorem exists_feResidual_eq_zero_zero_rhs (N : ℕ) :
    feResidual N 0 (feRhsFunctional N 0) 0 = 0 := by
  rw [feResidual_eq_zero_iff_basis]; intro p; simp

/-- Non-degenerate witness of a nontrivial discrete nonlinear FE solution with `N ≥ 1`, `λ < 0`,
and `u^h ≠ 0`. -/
theorem exists_feResidual_eq_zero_nondegenerate :
    ∃ (N : ℕ) (lam : ℝ) (g : ℝ → ℝ) (u : unitP1Submodule N),
      1 ≤ N ∧ lam < 0 ∧ u ≠ 0 ∧ feResidual N lam (feRhsFunctional N g) u = 0 := by
  refine ⟨1, -1, fun _ ↦ 8 + Real.exp 1, unitP1CoordEquiv 1 (fun _ ↦ 1), le_rfl, by linarith,
    ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun x ↦ (unitP1CoordEquiv 1).symm x 0) h0
    rw [LinearEquiv.symm_apply_apply (unitP1CoordEquiv 1), map_zero (unitP1CoordEquiv 1).symm,
      Pi.zero_apply] at h1
    exact one_ne_zero h1
  · rw [feResidual_eq_zero_iff_basis]; intro p
    have hm : meshStep 1 = 1 / 2 := by rw [meshStep_def, Nat.cast_one]; ring
    rw [feResidual_apply_basis, feRhsFunctional_apply_basis,
      LinearEquiv.symm_apply_apply (unitP1CoordEquiv 1), poissonP1Stiffness_mulVec_apply, hm,
      one_div_one_div]
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, sub_zero, mul_one,
      mul_neg, neg_mul]
    ring

/-- **Total numerical error decomposition**: in `UnitIntervalL2`, the full numerical error
`‖w^h - u‖` is bounded by the algebraic error `‖w^h - u^h‖` plus the discretization error
`‖u^h - u‖`. -/
theorem numerical_error_le_algebraic_add_discretization (w_h u_h u : UnitIntervalL2) :
    ‖w_h - u‖ ≤ ‖w_h - u_h‖ + ‖u_h - u‖ :=
  norm_sub_le_norm_sub_add_norm_sub w_h u_h u

end Papers.arxiv_2101_05408
