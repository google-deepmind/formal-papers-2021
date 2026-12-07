module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CauchyBinetMinors
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.ChiralAndStrain
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# Diagonal Stress-Energy Tensor via Strain Tensor Eigenvalues (Appendix C)

Formalization of Appendix C (lines 604–672) of Fadhilla–Gunara–Atmaja (`arXiv:2108.08694v3`)
under standard Lean axioms:

- **Appendix C (`AppendixC`)**: Metric variation `esymm_sub_two_mul_deriv_eq_update_neg` and
  `skyrmeStressDiag_eq_metricVariation`, diagonal stress-energy tensor `skyrmeStressDiag`
  (line 623 (`\eqref{EnMomTenAnsatz}`)), vanishing on the first submodel (lines 629, 633),
  self-dual saturation (line 639), trace-freeness via `Matrix.sum_esymm_update_neg_even`, radial
  and angular stress on non-self-dual solutions (line 399), polar and azimuthal formulas
  (lines 642, 650–653 (`\eqref{nonvanishTpol}`), 657–659 (`\eqref{nonvanishTazi}`)) with a
  `d = 4` (`B = 2`) nonvanishing witness, and `d = 2` vanishing for all `n₁ : ℤ` (line 672).

See `SpacetimeStressTensor.lean` for the full spatial and static spacetime tensors `T_{ij}` and
`T_{μν}`, `RadialFieldEquations.lean` for Appendices B.1–B.2 radial reductions, and
`CovariantFieldEquations{,Even,Odd}.lean` for the full Cartesian covariant PDE reductions.
-/

public section

namespace Papers.arxiv_2108_08694

open Finset Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Appendix C: Diagonal Energy-Momentum Tensor via Strain Tensor Eigenvalues -/

section AppendixC

private lemma sin_two_mul_arctan_aux (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm, mul_one,
    ← sq, Real.sq_sqrt hden.le]; ring

private lemma hasDerivAt_arctanProfile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan ((r₀ / t) ^ α))
      (-(α * (Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) / r))) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ r₀ / t) (-(r₀ / r ^ 2)) r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hr.ne').const_mul r₀).congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (r₀ / t) ^ α)
      (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))) r :=
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (div_pos hr₀ hr).ne')).comp r hdiv).congr_deriv
      (by ring)
  refine (hu.arctan.const_mul 2).congr_deriv ?_; rw [sin_two_mul_arctan_aux]
  set u : ℝ := (r₀ / r) ^ α; have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have hsub : (r₀ / r) ^ (α - 1) * (r₀ / r) = u := by
    rw [← Real.rpow_add_one (div_pos hr₀ hr).ne', sub_add_cancel]
  calc 2 * (1 / (1 + u ^ 2) * (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))))
      = -(α * (2 * ((r₀ / r) ^ (α - 1) * (r₀ / r)) / ((1 + u ^ 2) * r))) := by
        field_simp [hr.ne', h1u]
    _ = -(α * (2 * u / (1 + u ^ 2) / r)) := by rw [hsub]; field_simp [hr.ne', h1u]

private lemma esymm_update_eq_add_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (f : ι → ℝ) (k : ι) (t : ℝ) :
    (MvPolynomial.esymm ι ℝ n).eval (Function.update f k t) =
      (MvPolynomial.esymm ι ℝ n).eval (Function.update f k 0) + t * (if n = 0 then 0 else
        (MvPolynomial.esymm ι ℝ (n - 1)).eval (Function.update f k 0)) := by
  rcases n with _ | m; · simp [MvPolynomial.esymm_zero]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, MvPolynomial.esymm, map_sum,
    map_prod, MvPolynomial.eval_X]
  let u0 := Function.update f k 0
  have hsplit (r : ℕ) (g : ι → ℝ) :
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard r, ∏ j ∈ S, g j) =
      (∑ S ∈ ((Finset.univ : Finset ι).powersetCard r).filter (k ∈ ·), ∏ j ∈ S, g j) +
      (∑ S ∈ ((Finset.univ : Finset ι).powersetCard r).filter (k ∉ ·), ∏ j ∈ S, g j) :=
    (Finset.sum_filter_add_sum_filter_not _ (k ∈ ·) _).symm
  have hz (s : Finset (Finset ι)) : (∑ S ∈ s.filter (k ∈ ·), ∏ j ∈ S, u0 j) = 0 :=
    Finset.sum_eq_zero fun S hS ↦
      Finset.prod_eq_zero (Finset.mem_filter.mp hS).2 (Function.update_self k 0 f)
  have hnotin : (∑ S ∈ ((Finset.univ : Finset ι).powersetCard (m + 1)).filter (k ∉ ·),
      ∏ j ∈ S, Function.update f k t j) =
      ∑ S ∈ ((Finset.univ : Finset ι).powersetCard (m + 1)).filter (k ∉ ·), ∏ j ∈ S, u0 j :=
    Finset.sum_congr rfl fun S hS ↦ Finset.prod_congr rfl fun j hj ↦ by
      have hne : j ≠ k := fun h ↦ (Finset.mem_filter.mp hS).2 (h ▸ hj)
      simp only [u0, Function.update_of_ne hne]
  have hin : (∑ S ∈ ((Finset.univ : Finset ι).powersetCard (m + 1)).filter (k ∈ ·),
      ∏ j ∈ S, Function.update f k t j) =
      t * ∑ T ∈ (Finset.univ : Finset ι).powersetCard m, ∏ j ∈ T, u0 j := by
    rw [hsplit m, hz _, zero_add, Finset.mul_sum]
    refine Finset.sum_bij (fun S _ ↦ S.erase k)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset k S).trans (Finset.mem_powersetCard.mp
          (Finset.mem_filter.mp hS).1).1, by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]; omega⟩,
        Finset.notMem_erase k S⟩)
      (fun S₁ hS₁ S₂ hS₂ h12 ↦ by rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, h12,
        Finset.insert_erase (Finset.mem_filter.mp hS₂).2])
      (fun T hT ↦ ⟨insert k T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset (Finset.mem_univ k)
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1, by
            rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hT).2,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]⟩,
        Finset.mem_insert_self k T⟩, Finset.erase_insert (Finset.mem_filter.mp hT).2⟩)
      (fun S hS ↦ by
        rw [← Finset.mul_prod_erase S _ (Finset.mem_filter.mp hS).2, Function.update_self]
        exact congrArg (t * ·) (Finset.prod_congr rfl fun j hj ↦ by
          simp only [u0, Function.update_of_ne (Finset.ne_of_mem_erase hj)]))
  rw [hsplit (m + 1), hsplit (m + 1), hz _, zero_add, hnotin, hin, add_comm]

/-- **Metric variation derivative identity** for elementary symmetric polynomials:
`e_n(lam) - 2 * lam k * ∂(e_n)/∂(lam k) = e_n(Function.update lam k (-lam k))`,
explaining why `g_{kk} (ℒ - 2 ∂ℒ/∂g^{kk})` simply flips the sign of `lam k` in
line 623 (`\eqref{EnMomTenAnsatz}`). -/
theorem esymm_sub_two_mul_deriv_eq_update_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (f : ι → ℝ) (k : ι) :
    (MvPolynomial.esymm ι ℝ n).eval f - 2 * f k *
        deriv (fun t : ℝ ↦ (MvPolynomial.esymm ι ℝ n).eval (Function.update f k t)) (f k) =
      (MvPolynomial.esymm ι ℝ n).eval (Function.update f k (-f k)) := by
  let c₀ := (MvPolynomial.esymm ι ℝ n).eval (Function.update f k 0)
  let c₁ := if n = 0 then (0 : ℝ) else
    (MvPolynomial.esymm ι ℝ (n - 1)).eval (Function.update f k 0)
  have hlin : (fun t : ℝ ↦ (MvPolynomial.esymm ι ℝ n).eval (Function.update f k t)) =
      fun t : ℝ ↦ c₀ + t * c₁ := funext (esymm_update_eq_add_mul n f k)
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) c₁ (f k) :=
    ((hasDerivAt_const (f k) c₀).add ((hasDerivAt_id (f k)).mul_const c₁)).congr_deriv (by ring)
  have heval_f : (MvPolynomial.esymm ι ℝ n).eval f = c₀ + f k * c₁ := by
    simpa only [Function.update_eq_self] using esymm_update_eq_add_mul n f k (f k)
  rw [hlin, hd.deriv, heval_f, esymm_update_eq_add_mul n f k (-f k)]; ring

/-- Exact identity for negating a single coordinate in `(n + 1)`-th elementary symmetric
polynomial: `e_{n+1}(update f k (-f k)) = e_{n+1}(f) - 2 * f k * e_n(update f k 0)`. -/
theorem esymm_update_neg_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (f : ι → ℝ) (k : ι) :
    (MvPolynomial.esymm ι ℝ (n + 1)).eval (Function.update f k (-f k)) =
      (MvPolynomial.esymm ι ℝ (n + 1)).eval f -
        2 * f k * (MvPolynomial.esymm ι ℝ n).eval (Function.update f k 0) := by
  have hpos := esymm_update_eq_add_mul (n + 1) f k (f k)
  rw [Function.update_eq_self] at hpos
  have hneg := esymm_update_eq_add_mul (n + 1) f k (-f k)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hpos hneg
  linarith

/-- Diagonal spatial stress-energy tensor component `T_{kk}` (line 623 (`\eqref{EnMomTenAnsatz}`)):
`T_{kk} = -g_k * (γ₀ V + ∑_{n=1}^d γ_n e_n(λ₁², ..., -λ_k², ..., λ_d²))`. -/
noncomputable def skyrmeStressDiag (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g : Fin d → ℝ) (lam : Fin d → ℝ) (k : Fin d) : ℝ :=
  -g k * (γ₀ * V + ∑ n ∈ Finset.Icc 1 d,
    γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k)))

/-- Definitional equation for `skyrmeStressDiag`. -/
theorem skyrmeStressDiag_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g : Fin d → ℝ) (lam : Fin d → ℝ) (k : Fin d) :
    skyrmeStressDiag d γ₀ γ V g lam k = -g k * (γ₀ * V + ∑ n ∈ Finset.Icc 1 d,
      γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k))) := by rfl

/-- Evaluation formula for `skyrmeStressDiag`. -/
@[simp] theorem skyrmeStressDiag_apply (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g : Fin d → ℝ) (lam : Fin d → ℝ) (k : Fin d) :
    skyrmeStressDiag d γ₀ γ V g lam k = -g k * (γ₀ * V + ∑ n ∈ Finset.Icc 1 d,
      γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k))) := by rfl

/-- Derivation of `skyrmeStressDiag` from the metric-variation formula
`T_{kk} = -2 ∂ℒ/∂g^{kk} + g_{kk} ℒ` (line 614 → line 623 (`\eqref{EnMomTenAnsatz}`)) with
`λ_m² = g^{mm} s_m`. -/
theorem skyrmeStressDiag_eq_metricVariation (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (g gInv s : Fin d → ℝ) {k : Fin d} (hg : g k * gInv k = 1) :
    let lag : (Fin d → ℝ) → ℝ := fun gI ↦ -(γ₀ * V + ∑ n ∈ Finset.Icc 1 d,
      γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (fun m ↦ gI m * s m));
    -2 * deriv (fun u : ℝ ↦ lag (Function.update gInv k u)) (gInv k) + g k * lag gInv =
      skyrmeStressDiag d γ₀ γ V g (fun m ↦ gInv m * s m) k := by
  intro lag; let lam : Fin d → ℝ := fun m ↦ gInv m * s m
  let c₀ (n : ℕ) : ℝ := (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k 0)
  let c₁ (n : ℕ) : ℝ := if n = 0 then 0 else
    (MvPolynomial.esymm (Fin d) ℝ (n - 1)).eval (Function.update lam k 0)
  have hterm (n : ℕ) : HasDerivAt (fun u : ℝ ↦ γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval
      (fun m ↦ Function.update gInv k u m * s m)) (γ n * (s k * c₁ n)) (gInv k) := by
    have hfun : (fun u : ℝ ↦ γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval
        (fun m ↦ Function.update gInv k u m * s m)) = fun u ↦ γ n * (c₀ n + u * s k * c₁ n) := by
      ext u; rw [show (fun m : Fin d ↦ Function.update gInv k u m * s m) =
        Function.update lam k (u * s k) from funext fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp [lam]
          · simp [hm, lam], esymm_update_eq_add_mul]
    rw [hfun]; exact ((((hasDerivAt_id (gInv k)).mul_const (s k)).mul_const (c₁ n)).const_add
      (c₀ n) |>.congr_deriv (by ring)).const_mul (γ n)
  have hlag_hd : HasDerivAt (fun u : ℝ ↦ lag (Function.update gInv k u))
      (-(∑ n ∈ Finset.Icc 1 d, γ n * (s k * c₁ n))) (gInv k) :=
    ((HasDerivAt.fun_sum fun n _ ↦ hterm n).const_add (γ₀ * V)).fun_neg
  have hdiff (n : ℕ) : (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k)) =
      (MvPolynomial.esymm (Fin d) ℝ n).eval lam - 2 * lam k * c₁ n := by
    have hpos := esymm_update_eq_add_mul n lam k (lam k); rw [Function.update_eq_self] at hpos
    change _ = _ - 2 * lam k * (if n = 0 then 0 else _); rw [hpos, esymm_update_eq_add_mul]; ring
  rw [hlag_hd.deriv, skyrmeStressDiag_apply]; change _ = -g k * (γ₀ * V + ∑ n ∈ Finset.Icc 1 d,
    γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval (Function.update lam k (-lam k)))
  simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib]; dsimp only [lag]
  have hmul : g k * (∑ n ∈ Finset.Icc 1 d, γ n * (2 * lam k * c₁ n)) =
      2 * ∑ n ∈ Finset.Icc 1 d, γ n * (s k * c₁ n) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [lam]; linear_combination 2*γ n*s k*c₁ n*hg
  linear_combination -hmul

/-! #### 1.1. First Submodel Stress-Energy Tensor (lines 629, 633) -/

private lemma esymm_top_eval_prod {d : ℕ} (f : Fin d → ℝ) :
    (MvPolynomial.esymm (Fin d) ℝ d).eval f = ∏ i : Fin d, f i := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  rw [show (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.powersetCard_self (Finset.univ : Finset (Fin d)), Finset.sum_singleton]

/-- Diagonal stress-energy component of the first BPS submodel (`γ_1 = ... = γ_{d-1} = 0`,
`1 ≤ d`) (line 629): `T^{(1)}_{kk} = -g_k (γ₀ V - γ_d ∏_i λ_i²)`. -/
theorem firstSubmodel_skyrmeStressDiag_eq {d : ℕ} (hd : 1 ≤ d) (γ₀ : ℝ) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Ico 1 d, γ n = 0) (V : ℝ) (g lam : Fin d → ℝ) (k : Fin d) :
    skyrmeStressDiag d γ₀ γ V g lam k = -g k * (γ₀ * V - γ d * ∏ i : Fin d, lam i) := by
  rw [skyrmeStressDiag_apply, Finset.sum_eq_single d (fun n hn hnd ↦ by
      rw [Finset.mem_Icc] at hn; rw [hγ n (Finset.mem_Ico.mpr ⟨hn.1, lt_of_le_of_ne hn.2 hnd⟩),
        zero_mul]) (fun h ↦ (h (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)).elim), esymm_top_eval_prod]
  have hprod : (∏ i : Fin d, Function.update lam k (-lam k) i) = -(∏ i : Fin d, lam i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k), Function.update_self,
      Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ lam]
    ring
  rw [hprod]; ring

/-- Vanishing of the spatial stress-energy tensor when `γ₀ V = γ_d ∏_i λ_i²` (line 633). -/
theorem firstSubmodel_skyrmeStressDiag_eq_zero_of_sat {d : ℕ} (hd : 1 ≤ d) (γ₀ : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ n ∈ Finset.Ico 1 d, γ n = 0) (V : ℝ) (g lam : Fin d → ℝ)
    (hsat : γ₀ * V = γ d * ∏ i : Fin d, lam i) (k : Fin d) :
    skyrmeStressDiag d γ₀ γ V g lam k = 0 := by
  rw [firstSubmodel_skyrmeStressDiag_eq hd γ₀ γ hγ V g lam k, hsat, sub_self, mul_zero]

private lemma firstSubmodel_sat_of_esymm {N d : ℕ} (hd : 1 ≤ d) (hdiv : N = d / 2)
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ d)
    (w : Fin N → ℤ) (ξ : ℝ → ℝ) (lam : Fin d → ℝ)
    (heig : (MvPolynomial.esymm (Fin d) ℝ d).eval lam =
      (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2 *
        windingK d (d - 1) (w ∘ Fin.cast hdiv.symm) +
        (Real.sin (ξ r) / r) ^ (2 * d) * windingK d d (w ∘ Fin.cast hdiv.symm))
    (hbog : IsFirstSubmodelBogomolnyiPm σ d (∏ j : Fin N, (w j : ℝ)) γ₀ (γ d) s ξ r) :
    γ₀ * pionMassPotential s (ξ r) = γ d * ∏ i : Fin d, lam i := by
  have hkin := (firstSubmodelPm_energyDensity_equipartition hσ hγ₀ hγd hbog).1
  rw [firstSubmodelKineticDensity_apply, firstSubmodelPotentialDensity_apply] at hkin
  rw [← esymm_top_eval_prod, heig, windingK_top_eq_zero hd, windingK_pred_eq_prod_sq hd,
    mul_zero, add_zero, show (∏ j : Fin (d / 2), ((w ∘ Fin.cast hdiv.symm) j : ℝ) ^ 2) =
      (∏ j : Fin N, (w j : ℝ)) ^ 2 by
      rw [← Finset.prod_pow]; exact Fintype.prod_equiv (finCongr hdiv.symm) _ _ fun _ ↦ rfl]
  linarith

/-- In even spatial dimension `d = 2 * N` (`1 ≤ N`), `T^{(1)}_{kk} = 0` on every
`IsFirstSubmodelBogomolnyiPm` solution (line 633). -/
theorem firstSubmodel_skyrmeStressDiag_hedgehogEven_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 (2 * N), γ n = 0)
    (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ (2 * N))
    (w : Fin N → ℤ) (ξ : ℝ → ℝ) (g : Fin (2 * N) → ℝ)
    (hbog : IsFirstSubmodelBogomolnyiPm σ (2 * N) (∏ j : Fin N, (w j : ℝ)) γ₀ (γ (2 * N)) s ξ r)
    (k : Fin (2 * N)) :
    skyrmeStressDiag (2 * N) γ₀ γ (pionMassPotential s (ξ r)) g
      (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)) k = 0 :=
  firstSubmodel_skyrmeStressDiag_eq_zero_of_sat (by omega) γ₀ γ hγ _ g _
    (firstSubmodel_sat_of_esymm (by omega) (by omega) hσ hγ₀ hγd w ξ _
      (by simpa [mul_comm] using
        esymm_hedgehogStrainEigenvaluesEven (n := 2 * N) hN (by omega) w _ _) hbog) k

/-- In odd spatial dimension `d = 2 * N + 1`, `T^{(1)}_{kk} = 0` on every
`IsFirstSubmodelBogomolnyiPm` solution (line 633). -/
theorem firstSubmodel_skyrmeStressDiag_hedgehogOdd_eq_zero {N : ℕ}
    {σ γ₀ s r : ℝ} {γ : ℕ → ℝ} (hγ : ∀ n ∈ Finset.Ico 1 (2 * N + 1), γ n = 0)
    (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γ (2 * N + 1))
    (w : Fin N → ℤ) (ξ : ℝ → ℝ) (g : Fin (2 * N + 1) → ℝ)
    (hbog : IsFirstSubmodelBogomolnyiPm σ (2 * N + 1) (∏ j : Fin N, (w j : ℝ))
      γ₀ (γ (2 * N + 1)) s ξ r) (k : Fin (2 * N + 1)) :
    skyrmeStressDiag (2 * N + 1) γ₀ γ (pionMassPotential s (ξ r)) g
      (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)) k = 0 :=
  firstSubmodel_skyrmeStressDiag_eq_zero_of_sat (by omega) γ₀ γ hγ _ g _
    (firstSubmodel_sat_of_esymm (by omega) (by omega) hσ hγ₀ hγd w ξ _
      (by simpa [mul_comm] using
        esymm_hedgehogStrainEigenvaluesOdd (n := 2 * N + 1) (by omega) w _ _) hbog) k

/-! #### 1.2. Second Submodel Stress-Energy Tensor (lines 637–660) -/

/-- Diagonal stress-energy component of the second BPS submodel in even spatial dimension `2 * N`
(`V = 0`, `γ₀ = 0`, only `γ_N` nonzero) (line 637):
`T^{(2)}_{kk} = -g_k γ_N e_N(λ₁², ..., -λ_k², ..., λ_{2N}²)`. -/
theorem secondSubmodel_skyrmeStressDiag_eq {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0) (g lam : Fin (2 * N) → ℝ)
    (k : Fin (2 * N)) :
    skyrmeStressDiag (2 * N) 0 γ 0 g lam k = -g k * γ N *
      (MvPolynomial.esymm (Fin (2 * N)) ℝ N).eval (Function.update lam k (-lam k)) := by
  rw [skyrmeStressDiag_apply, zero_mul, zero_add, Finset.sum_eq_single N
    (fun n hn hnN ↦ by rw [hγ n hn hnN, zero_mul])
    (fun h ↦ (h (Finset.mem_Icc.mpr ⟨hN, by omega⟩)).elim)]; ring

private lemma esymm_flip_one_eval {m n : ℕ} (a : Fin m) :
    (MvPolynomial.esymm (Fin m) ℝ n).eval (Function.update (fun _ : Fin m ↦ (1 : ℝ)) a (-1)) =
      (Nat.choose (m - 1) n : ℝ) -
        (if n = 0 then (0 : ℝ) else (Nat.choose (m - 1) (n - 1) : ℝ)) := by
  have hz (r : ℕ) : (MvPolynomial.esymm (Fin m) ℝ r).eval
      (Function.update (fun _ : Fin m ↦ (1 : ℝ)) a 0) = (Nat.choose (m - 1) r : ℝ) := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    have hpart := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin m)).powersetCard r) (a ∈ ·)
      (fun S ↦ ∏ j ∈ S, Function.update (fun _ : Fin m ↦ (1 : ℝ)) a 0 j)).symm
    have hz0 : (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard r).filter (a ∈ ·),
        ∏ j ∈ S, Function.update (fun _ : Fin m ↦ (1 : ℝ)) a 0 j) = 0 :=
      Finset.sum_eq_zero fun S hS ↦
        Finset.prod_eq_zero (Finset.mem_filter.mp hS).2 (Function.update_self a 0 _)
    have h1 : (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard r).filter (a ∉ ·),
        ∏ j ∈ S, Function.update (fun _ : Fin m ↦ (1 : ℝ)) a 0 j) =
        ∑ _ ∈ (Finset.univ.erase a).powersetCard r, (1 : ℝ) :=
      Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm])
        fun S hS ↦ Finset.prod_eq_one fun j hj ↦
          Function.update_of_ne (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hj)).1 _ _
    rw [hpart, hz0, zero_add, h1]; simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  rw [esymm_update_eq_add_mul, hz]; cases n <;> simp [hz]; ring

private lemma esymm_update_neg_const {m p : ℕ} (hp : 1 ≤ p) (c : ℝ) (k : Fin m) :
    (MvPolynomial.esymm (Fin m) ℝ p).eval (Function.update (fun _ : Fin m ↦ c) k (-c)) =
      c ^ p * ((Nat.choose (m - 1) p : ℝ) - (Nat.choose (m - 1) (p - 1) : ℝ)) := by
  have hupd : Function.update (fun _ : Fin m ↦ c) k (-c) =
      fun j ↦ c * Function.update (fun _ : Fin m ↦ (1 : ℝ)) k (-1) j := by
    ext j; by_cases hj : j = k <;> simp [hj]
  have hsmul (u : Fin m → ℝ) : (MvPolynomial.esymm (Fin m) ℝ p).eval (fun j ↦ c * u j) =
      c ^ p * (MvPolynomial.esymm (Fin m) ℝ p).eval u := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
  rw [hupd, hsmul, esymm_flip_one_eval, ite_eq_right_iff.mpr (fun h ↦ (by omega : False).elim)]

/-- Self-dual saturation of the second submodel stress-energy tensor (line 639): when all
strain eigenvalues are identical (`∀ i, lam i = c`),
`T^{(2)}_{kk} = -g_k γ_N c^N (C(2N - 1, N) - C(2N - 1, N - 1)) = 0`. -/
theorem secondSubmodel_skyrmeStressDiag_selfDual_eq_zero {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0) (g : Fin (2 * N) → ℝ)
    {lam : Fin (2 * N) → ℝ} (c : ℝ) (hlam : ∀ i, lam i = c) (k : Fin (2 * N)) :
    (skyrmeStressDiag (2 * N) 0 γ 0 g lam k = -g k * γ N * c ^ N *
        ((Nat.choose (2 * N - 1) N : ℝ) - (Nat.choose (2 * N - 1) (N - 1) : ℝ))) ∧
      skyrmeStressDiag (2 * N) 0 γ 0 g lam k = 0 := by
  have heq : skyrmeStressDiag (2 * N) 0 γ 0 g lam k = -g k * γ N * c ^ N *
      ((Nat.choose (2 * N - 1) N : ℝ) - (Nat.choose (2 * N - 1) (N - 1) : ℝ)) := by
    rw [secondSubmodel_skyrmeStressDiag_eq hN γ hγ g lam k, show lam = fun _ ↦ c from funext hlam,
      esymm_update_neg_const hN]; ring
  have hsym := Nat.choose_symm (n := 2 * N - 1) (k := N - 1) (by omega)
  rw [show 2 * N - 1 - (N - 1) = N by omega] at hsym
  exact ⟨heq, by rw [heq, ← hsym, sub_self, mul_zero]⟩

/-- **Universal trace-free theorem** for the second BPS submodel stress-energy tensor:
`∑ k, (g k)⁻¹ * T^{(2)}_{kk} = 0` via `Matrix.sum_esymm_update_neg_even`. -/
theorem secondSubmodel_skyrmeStressDiag_trace_free {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    {g : Fin (2 * N) → ℝ} (hg : ∀ k, g k ≠ 0) (lam : Fin (2 * N) → ℝ) :
    ∑ k : Fin (2 * N), (g k)⁻¹ * skyrmeStressDiag (2 * N) 0 γ 0 g lam k = 0 := by
  have hterm (k : Fin (2 * N)) : (g k)⁻¹ * skyrmeStressDiag (2 * N) 0 γ 0 g lam k =
      -γ N * (MvPolynomial.esymm (Fin (2 * N)) ℝ N).eval (Function.update lam k (-lam k)) := by
    rw [secondSubmodel_skyrmeStressDiag_eq hN γ hγ g lam k]; field_simp [hg k]
  simp_rw [hterm, ← Finset.mul_sum,
    Matrix.sum_esymm_update_neg_even (m := N) (Fintype.card_fin (2 * N)) lam, mul_zero]

private lemma esymm_finSum_eval {p q n : ℕ} (fp : Fin p → ℝ) (fq : Fin q → ℝ) :
    (MvPolynomial.esymm (Fin (p + q)) ℝ n).eval
        (fun j ↦ Sum.elim fp fq (finSumFinEquiv.symm j)) =
      ∑ i ∈ Finset.range (n + 1), (MvPolynomial.esymm (Fin p) ℝ (n - i)).eval fp *
        (MvPolynomial.esymm (Fin q) ℝ i).eval fq := by
  rw [← MvPolynomial.rename_esymm _ ℝ n finSumFinEquiv, MvPolynomial.eval_rename,
    TauCeti.esymm_sum_type, map_sum]
  simp only [map_mul, MvPolynomial.eval_rename, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show ((fun j ↦ Sum.elim fp fq (finSumFinEquiv.symm j)) ∘ ⇑finSumFinEquiv) ∘ Sum.inl = fp by
      ext _; simp,
    show ((fun j ↦ Sum.elim fp fq (finSumFinEquiv.symm j)) ∘ ⇑finSumFinEquiv) ∘ Sum.inr = fq by
      ext _; simp]
  rw [← Finset.sum_range_reflect (fun i ↦ (MvPolynomial.esymm (Fin p) ℝ i).eval fp *
    (MvPolynomial.esymm (Fin q) ℝ (n - i)).eval fq) (n + 1)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hi)]

private lemma esymm_hedgehogEven_split_eval {N : ℕ} (hN : 1 ≤ N) (lam0 sinDivR : ℝ)
    (p : Fin (N - 1) → ℝ) (q : Fin N → ℝ) (f : Fin (2 * N) → ℝ)
    (hf0 : f ⟨0, by omega⟩ = lam0)
    (hfp : ∀ a : Fin (N - 1), f ⟨a.val + 1, by omega⟩ = sinDivR ^ 2 * p a)
    (hfq : ∀ i : Fin N, f ⟨N + i.val, by omega⟩ = sinDivR ^ 2 * q i) :
    (MvPolynomial.esymm (Fin (2 * N)) ℝ N).eval f =
      lam0 * sinDivR ^ (2 * (N - 1)) * ∑ i ∈ Finset.range N,
          (MvPolynomial.esymm (Fin (N - 1)) ℝ (N - 1 - i)).eval p *
            (MvPolynomial.esymm (Fin N) ℝ i).eval q +
        sinDivR ^ (2 * N) * ∑ i ∈ Finset.range (N + 1),
          (MvPolynomial.esymm (Fin (N - 1)) ℝ (N - i)).eval p *
            (MvPolynomial.esymm (Fin N) ℝ i).eval q := by
  let e : Fin ((N - 1 + N) + 1) ≃ Fin (2 * N) := finCongr (by omega)
  let u : Fin (N - 1 + N) → ℝ := fun j ↦ Sum.elim p q (finSumFinEquiv.symm j)
  have hvec : f ∘ ⇑e = Fin.cons (α := fun _ ↦ ℝ) lam0 (fun j ↦ sinDivR ^ 2 * u j) := by
    ext m; refine Fin.cases (by rw [Function.comp_apply,
      show e 0 = ⟨0, by omega⟩ from Fin.ext rfl, hf0, Fin.cons_zero]) (fun j ↦ ?_) m
    rw [Function.comp_apply, Fin.cons_succ]
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j; rcases x with a | i
    · rw [show e (finSumFinEquiv (Sum.inl a)).succ = ⟨a.val + 1, by omega⟩ from
        Fin.ext (by simp [e]), hfp a]; simp [u]
    · rw [show e (finSumFinEquiv (Sum.inr i)).succ = ⟨N + i.val, by omega⟩ from
        Fin.ext (by simp [e]; omega), hfq i]; simp [u]
  rw [← MvPolynomial.rename_esymm _ ℝ N e, MvPolynomial.eval_rename, hvec, esymm_finCons_mul hN]
  change lam0 * (sinDivR ^ 2) ^ (N - 1) * (MvPolynomial.esymm (Fin (N - 1 + N)) ℝ (N - 1)).eval u
    + (sinDivR ^ 2) ^ N * (MvPolynomial.esymm (Fin (N - 1 + N)) ℝ N).eval u = _
  rw [esymm_finSum_eval p q (n := N - 1), esymm_finSum_eval p q (n := N),
    show N - 1 + 1 = N by omega, ← pow_mul, ← pow_mul]

private lemma hedgehogEven_at_polar {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) (a : Fin (N - 1)) :
    hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR ⟨a.val + 1, by omega⟩ = sinDivR ^ 2 := by
  have := a.isLt
  rw [hedgehogStrainEigenvaluesEven_apply, dite_eq_right_of_eq_false (eq_false (by dsimp; omega)),
    dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]

private lemma hedgehogEven_at_azimuth {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) (i : Fin N) :
    hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR ⟨N + i.val, by omega⟩ =
      (w i : ℝ) ^ 2 * sinDivR ^ 2 := by
  rw [hedgehogStrainEigenvaluesEven_apply, dite_eq_right_of_eq_false (eq_false (by dsimp; omega)),
    dite_eq_right_of_eq_false (eq_false (by dsimp; omega)),
    show (⟨N + i.val - N, by omega⟩ : Fin N) = i from Fin.ext (by dsimp; omega)]

private lemma windingK_twoMul_eq {N m : ℕ} (w : Fin N → ℤ) :
    windingK (2 * N) m (w ∘ Fin.cast (by omega)) =
      ∑ i ∈ Finset.range (m + 1), (Nat.choose (N - 1) (m - i) : ℝ) *
        (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2) := by
  rw [windingK_even (even_two_mul N)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show (2 * N) / 2 - 1 = N - 1 by omega]; congr 1
  rw [← MvPolynomial.rename_esymm _ ℝ i (finCongr (by omega) : Fin ((2 * N) / 2) ≃ Fin N),
    MvPolynomial.eval_rename]; rfl

/-- Radial stress-energy component `T^{(2)}_{00}` on `hedgehogStrainEigenvaluesEven` (line 399):
`T^{(2)}_{00} = -g₀ γ_N (-ξ'² (sin ξ / r)^{2(N-1)} K_{N-1} + (sin ξ / r)^{2N} K_N)`. -/
theorem secondSubmodel_skyrmeStressDiag_hedgehogEven_radial {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) (g : Fin (2 * N) → ℝ) :
    skyrmeStressDiag (2 * N) 0 γ 0 g
        (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) ⟨0, by omega⟩ =
      -g ⟨0, by omega⟩ * γ N * (-(xiDeriv ^ 2) * sinDivR ^ (2 * (N - 1)) *
          windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) +
        sinDivR ^ (2 * N) * windingK (2 * N) N (w ∘ Fin.cast (by omega))) := by
  let p : Fin (N - 1) → ℝ := fun _ ↦ 1; let q : Fin N → ℝ := fun i ↦ (w i : ℝ) ^ 2
  rw [secondSubmodel_skyrmeStressDiag_eq hN γ hγ g _ ⟨0, by omega⟩]
  simp only [hedgehogStrainEigenvaluesEven_apply, ↓reduceDIte]
  rw [esymm_hedgehogEven_split_eval hN (-(xiDeriv ^ 2)) sinDivR p q _
    (Function.update_self _ _ _)
    (fun a ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      hedgehogEven_at_polar hN]; simp [p])
    (fun i ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      hedgehogEven_at_azimuth hN]; simp [q, mul_comm])]
  have hp (m : ℕ) : (MvPolynomial.esymm (Fin (N - 1)) ℝ m).eval p = (Nat.choose (N - 1) m : ℝ) :=
    by simp [MvPolynomial.esymm, p]
  simp_rw [hp]
  rw [show ∑ i ∈ Finset.range N, (Nat.choose (N - 1) (N - 1 - i) : ℝ) *
      (MvPolynomial.esymm (Fin N) ℝ i).eval q =
      windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) by
    rw [windingK_twoMul_eq, show N - 1 + 1 = N by omega], (windingK_twoMul_eq w).symm]

/-- Vanishing of the radial stress component `T^{(2)}_1{}^1 = 0` and hence vanishing of the sum of
all angular components `∑_{k ≠ 0} (g k)⁻¹ T^{(2)}_{kk} = 0` (line 399) along any solution
satisfying `ξ'² = (K_N / K_{N-1}) (sin ξ / r)²`. -/
theorem secondSubmodel_skyrmeStressDiag_hedgehogEven_radial_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (γ : ℕ → ℝ) (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    {w : Fin N → ℤ} (hw : ∀ j, w j ≠ 0) {g : Fin (2 * N) → ℝ} (hg : ∀ k, g k ≠ 0)
    (xiDeriv sinDivR : ℝ)
    (hxi : xiDeriv ^ 2 = (windingK (2 * N) N (w ∘ Fin.cast (by omega)) /
        windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega))) * sinDivR ^ 2) :
    let lam := hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR;
    skyrmeStressDiag (2 * N) 0 γ 0 g lam ⟨0, by omega⟩ = 0 ∧
      ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * N)),
        (g k)⁻¹ * skyrmeStressDiag (2 * N) 0 γ 0 g lam k = 0 := by
  intro lam
  have hKsub : 0 < windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) :=
    windingK_pos (by omega) (by omega) fun j ↦ hw _
  have hrad : skyrmeStressDiag (2 * N) 0 γ 0 g lam ⟨0, by omega⟩ = 0 := by
    rw [secondSubmodel_skyrmeStressDiag_hedgehogEven_radial hN γ hγ w xiDeriv sinDivR g, hxi,
      show sinDivR ^ (2 * N) = sinDivR ^ 2 * sinDivR ^ (2 * (N - 1)) by
        rw [← pow_add, show 2 + 2 * (N - 1) = 2 * N by omega]]
    have h0 : -(windingK (2 * N) N (w ∘ Fin.cast (by omega)) /
        windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) * sinDivR ^ 2) *
        sinDivR ^ (2 * (N - 1)) * windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) +
        sinDivR ^ 2 * sinDivR ^ (2 * (N - 1)) *
          windingK (2 * N) N (w ∘ Fin.cast (by omega)) = 0 := by field_simp [hKsub.ne']; ring
    rw [h0, mul_zero]
  have hang := secondSubmodel_skyrmeStressDiag_trace_free hN γ hγ hg lam
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * N))),
    hrad, mul_zero, zero_add] at hang
  exact ⟨hrad, hang⟩

/-- Along `ξ(r) = 2 * arctan ((r₀ / r) ^ α)` with `α = √(K_N / K_{N-1})`, `T^{(2)}_{00} = 0` and
`∑_{k ≠ 0} (g k)⁻¹ T^{(2)}_{kk} = 0` for all `r > 0` (`1 ≤ N`). -/
theorem secondSubmodel_skyrmeStressDiag_arctanProfile_radial_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (γ : ℕ → ℝ) (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    {w : Fin N → ℤ} (hw : ∀ j, w j ≠ 0) {g : Fin (2 * N) → ℝ} (hg : ∀ k, g k ≠ 0)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    let K_sub := windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega));
    let K_half := windingK (2 * N) N (w ∘ Fin.cast (by omega));
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((r₀ / t) ^ Real.sqrt (K_half / K_sub));
    let lam := hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r);
    skyrmeStressDiag (2 * N) 0 γ 0 g lam ⟨0, by omega⟩ = 0 ∧
      ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * N)),
        (g k)⁻¹ * skyrmeStressDiag (2 * N) 0 γ 0 g lam k = 0 := by
  intro K_sub K_half ξ lam
  have hKsub : 0 < K_sub := windingK_pos (by omega) (by omega) fun j ↦ hw _
  have hKhalf : 0 < K_half := windingK_pos (by omega) (by omega) fun j ↦ hw _
  have hderiv := (hasDerivAt_arctanProfile (α := Real.sqrt (K_half / K_sub)) hr₀ hr).deriv
  exact secondSubmodel_skyrmeStressDiag_hedgehogEven_radial_eq_zero hN γ hγ hw hg _ _
    (by rw [hderiv, neg_sq, mul_pow, Real.sq_sqrt (div_nonneg hKhalf.le hKsub.le)])

/-- Splitting of `T^{(2)}_{kk}` for non-radial directions `k ≠ 0` (line 642):
`T^{(2)}_{kk} = -g_k γ_N (λ₀² e_{N-1}(λ₁², ..., -λ_k², ..., λ_{2N}²) +
  e_N(λ₁², ..., -λ_k², ..., λ_{2N}²))`. -/
theorem secondSubmodel_skyrmeStressDiag_nonradial_split {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0) (g lam : Fin (2 * N) → ℝ)
    {k : Fin (2 * N)} (hk : k.val ≠ 0) :
    let e : Fin ((2 * N - 1) + 1) ≃ Fin (2 * N) := finCongr (by omega);
    let tail : Fin (2 * N - 1) → ℝ := fun j ↦ Function.update lam k (-lam k) (e j.succ);
    skyrmeStressDiag (2 * N) 0 γ 0 g lam k = -g k * γ N *
      (lam ⟨0, by omega⟩ * (MvPolynomial.esymm (Fin (2 * N - 1)) ℝ (N - 1)).eval tail +
        (MvPolynomial.esymm (Fin (2 * N - 1)) ℝ N).eval tail) := by
  intro e tail; rw [secondSubmodel_skyrmeStressDiag_eq hN γ hγ g lam k]
  have hk0 : (⟨0, by omega⟩ : Fin (2 * N)) ≠ k := fun h ↦ hk (congrArg Fin.val h).symm
  have hvec : Function.update lam k (-lam k) ∘ ⇑e =
      Fin.cons (α := fun _ ↦ ℝ) (lam ⟨0, by omega⟩) (fun j ↦ (1 : ℝ) * tail j) := by
    ext m; refine Fin.cases (by rw [Function.comp_apply,
      show e 0 = ⟨0, by omega⟩ from Fin.ext rfl, Function.update_of_ne hk0, Fin.cons_zero])
      (fun j ↦ by simp [tail]) m
  rw [← MvPolynomial.rename_esymm _ ℝ N e, MvPolynomial.eval_rename, hvec, esymm_finCons_mul hN]
  simp

/-- Polar stress-energy component formula for the second submodel (`2 ≤ N`, `1 ≤ k < N`)
(lines 650–652 of `arXiv:2108.08694v3` give `T^{(2)}_{22}` omitting the coupling factor `γ_N`; see
`README.md` `## Formalization Notes`). -/
theorem secondSubmodel_skyrmeStressDiag_hedgehogEven_polar {N : ℕ} (hN : 2 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) (g : Fin (2 * N) → ℝ)
    {k : Fin (2 * N)} (hk1 : 1 ≤ k.val) (hkN : k.val < N) :
    skyrmeStressDiag (2 * N) 0 γ 0 g
        (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) k =
      -g k * γ N *
        (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
            ∑ i ∈ Finset.range N, ((Nat.choose (N - 2) (N - 1 - i) : ℝ) -
                if i < N - 1 then (Nat.choose (N - 2) (N - 2 - i) : ℝ) else 0) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2) +
          sinDivR ^ (2 * N) *
            ∑ i ∈ Finset.range (N + 1), ((Nat.choose (N - 2) (N - i) : ℝ) -
                if i < N then (Nat.choose (N - 2) (N - 1 - i) : ℝ) else 0) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (fun j ↦ (w j : ℝ) ^ 2)) := by
  let a0 : Fin (N - 1) := ⟨k.val - 1, by omega⟩
  let p : Fin (N - 1) → ℝ := Function.update (fun _ : Fin (N - 1) ↦ (1 : ℝ)) a0 (-1)
  rw [secondSubmodel_skyrmeStressDiag_eq (by omega) γ hγ g _ k, esymm_hedgehogEven_split_eval
    (by omega) (xiDeriv ^ 2) sinDivR p (fun j ↦ (w j : ℝ) ^ 2) _
    (by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        simp [hedgehogStrainEigenvaluesEven_apply])
    (fun a ↦ by
      by_cases ha : a = a0
      · subst ha; have hk' : (⟨a0.val + 1, by omega⟩ : Fin (2 * N)) = k :=
          Fin.ext (by change k.val - 1 + 1 = k.val; omega)
        rw [hk', Function.update_self, ← hk', hedgehogEven_at_polar (by omega)]; simp [p]
      · have hne : (⟨a.val + 1, by omega⟩ : Fin (2 * N)) ≠ k :=
          Fin.ne_of_val_ne fun h ↦ ha (Fin.ext (by change a.val = k.val - 1; dsimp at h; omega))
        rw [Function.update_of_ne hne, hedgehogEven_at_polar (by omega)]
        simp [p, Function.update_of_ne ha])
    (fun i ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      hedgehogEven_at_azimuth (by omega)]; ring)]
  have hpol (m : ℕ) : (MvPolynomial.esymm (Fin (N - 1)) ℝ m).eval p =
      (Nat.choose (N - 2) m : ℝ) - if 0 < m then (Nat.choose (N - 2) (m - 1) : ℝ) else 0 := by
    rw [esymm_flip_one_eval a0, show (N - 1) - 1 = N - 2 by omega]; rcases m with _ | p' <;> simp
  refine congrArg (-g k * γ N * ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) <;>
    refine Finset.sum_congr rfl fun i hi ↦ ?_
  · have := Finset.mem_range.mp hi; rw [hpol (N - 1 - i)]
    simp only [show (0 < N - 1 - i) ↔ (i < N - 1) by omega,
      show N - 1 - i - 1 = N - 2 - i by omega]
  · have := Finset.mem_range.mp hi; rw [hpol (N - i)]
    simp only [show (0 < N - i) ↔ (i < N) by omega, show N - i - 1 = N - 1 - i by omega]

/-- Equality of weighted polar stress components `g^{kk} T^{(2)}_{kk}` across all polar indices
`1 ≤ k < N` (`2 ≤ N`) (line 653 in `\eqref{nonvanishTpol}`). -/
theorem secondSubmodel_skyrmeStressDiag_hedgehogEven_polar_eq {N : ℕ} (hN : 2 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) {g : Fin (2 * N) → ℝ}
    {k₁ k₂ : Fin (2 * N)} (hk₁1 : 1 ≤ k₁.val) (hk₁N : k₁.val < N)
    (hk₂1 : 1 ≤ k₂.val) (hk₂N : k₂.val < N) (hg₁ : g k₁ ≠ 0) (hg₂ : g k₂ ≠ 0) :
    (g k₁)⁻¹ * skyrmeStressDiag (2 * N) 0 γ 0 g
        (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) k₁ =
      (g k₂)⁻¹ * skyrmeStressDiag (2 * N) 0 γ 0 g
        (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) k₂ := by
  have h1 (k : Fin (2 * N)) (hk : g k ≠ 0) (c : ℝ) : (g k)⁻¹ * (-g k * c) = -c := by
    field_simp [hk]
  rw [secondSubmodel_skyrmeStressDiag_hedgehogEven_polar hN γ hγ w xiDeriv sinDivR g hk₁1 hk₁N,
    secondSubmodel_skyrmeStressDiag_hedgehogEven_polar hN γ hγ w xiDeriv sinDivR g hk₂1 hk₂N,
    mul_assoc (-g k₁), mul_assoc (-g k₂), h1 k₁ hg₁, h1 k₂ hg₂]

/-- Azimuthal stress-energy component formula for the second submodel (`1 ≤ N`, `N ≤ k < 2 * N`)
(`\eqref{nonvanishTazi}`, lines 657–659 of `arXiv:2108.08694v3`, which omit the coupling factor
`γ_N`; see `README.md` `## Formalization Notes`). -/
theorem secondSubmodel_skyrmeStressDiag_hedgehogEven_azimuth {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 (2 * N), n ≠ N → γ n = 0)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) (g : Fin (2 * N) → ℝ)
    {k : Fin (2 * N)} (hkN : N ≤ k.val) :
    let j : Fin N := ⟨k.val - N, by have := k.isLt; omega⟩;
    let wSq : Fin N → ℝ := fun m ↦ (w m : ℝ) ^ 2;
    skyrmeStressDiag (2 * N) 0 γ 0 g
        (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) k =
      -g k * γ N *
        (xiDeriv ^ 2 * sinDivR ^ (2 * (N - 1)) *
            ∑ i ∈ Finset.range N, (Nat.choose (N - 1) (N - 1 - i) : ℝ) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j)) +
          sinDivR ^ (2 * N) *
            ∑ i ∈ Finset.range (N + 1), (Nat.choose (N - 1) (N - i) : ℝ) *
              (MvPolynomial.esymm (Fin N) ℝ i).eval (Function.update wSq j (-wSq j))) := by
  intro j wSq; let p : Fin (N - 1) → ℝ := fun _ ↦ 1
  rw [secondSubmodel_skyrmeStressDiag_eq hN γ hγ g _ k, esymm_hedgehogEven_split_eval hN
    (xiDeriv ^ 2) sinDivR p (Function.update wSq j (-wSq j)) _
    (by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        simp [hedgehogStrainEigenvaluesEven_apply])
    (fun a ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
      hedgehogEven_at_polar hN]; simp [p])
    (fun i ↦ by
      by_cases hi : i = j
      · subst hi; have hk' : (⟨N + j.val, by omega⟩ : Fin (2 * N)) = k :=
          Fin.ext (by change N + (k.val - N) = k.val; omega)
        rw [hk', Function.update_self, ← hk', hedgehogEven_at_azimuth hN]; simp [wSq]; ring
      · have hne : (⟨N + i.val, by omega⟩ : Fin (2 * N)) ≠ k :=
          Fin.ne_of_val_ne fun h ↦ hi (Fin.ext (by change i.val = k.val - N; dsimp at h; omega))
        rw [Function.update_of_ne hne, hedgehogEven_at_azimuth hN]
        simp [wSq, Function.update_of_ne hi]; ring)]
  simp_rw [show ∀ m : ℕ, (MvPolynomial.esymm (Fin (N - 1)) ℝ m).eval p =
    (Nat.choose (N - 1) m : ℝ) from fun m ↦ by simp [MvPolynomial.esymm, p]]

/-- Explicit `d = 4` (`N = 2`) nonvanishing witness for `B = 2 > 1`: with `w = ![1, 2]` along the
non-self-dual Bogomolnyi profile `ξ(r) = 2 * arctan ((1 / r) ^ √(3 / 2))` at `r = 1`, `T^{(2)}_{00}`
vanishes while `T^{(2)}_{11} = -5 g₁ γ₂`, `T^{(2)}_{22} = -5 g₂ γ₂`, `T^{(2)}_{33} = 10 g₃ γ₂`. -/
theorem secondSubmodel_dimFour_stress_witness (γ : ℕ → ℝ)
    (hγ : ∀ n ∈ Finset.Icc 1 4, n ≠ 2 → γ n = 0) (g : Fin 4 → ℝ) :
    let w : Fin 2 → ℤ := ![1, 2];
    let K₁ := windingK 4 1 (w ∘ Fin.cast (by omega));
    let K₂ := windingK 4 2 (w ∘ Fin.cast (by omega));
    let α := Real.sqrt (K₂ / K₁);
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((1 / t) ^ α);
    let lam := hedgehogStrainEigenvaluesEven 2 w (deriv ξ 1) (Real.sin (ξ 1) / 1);
    (K₁ = 6 ∧ K₂ = 9 ∧ α ^ 2 = 3 / 2) ∧ skyrmeStressDiag 4 0 γ 0 g lam 0 = 0 ∧
      skyrmeStressDiag 4 0 γ 0 g lam 1 = -5 * g 1 * γ 2 ∧
      skyrmeStressDiag 4 0 γ 0 g lam 2 = -5 * g 2 * γ 2 ∧
      skyrmeStressDiag 4 0 γ 0 g lam 3 = 10 * g 3 * γ 2 := by
  intro w K₁ K₂ α ξ lam
  have hK₁ : K₁ = 6 := by
    dsimp only [K₁]; rw [windingK_even (by decide : Even 4)]
    simp [Finset.sum_range_succ, MvPolynomial.esymm_one, Fin.sum_univ_two, w]; norm_num
  have hK₂ : K₂ = 9 := by
    dsimp only [K₂]; rw [windingK_even (by decide : Even 4)]
    simp [Finset.sum_range_succ, esymm_top_eval_prod, Fin.prod_univ_two, MvPolynomial.esymm_one,
      Fin.sum_univ_two, w]; norm_num
  have hα : α ^ 2 = 3 / 2 := by
    dsimp only [α]; rw [hK₁, hK₂, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin1 : Real.sin (ξ 1) / 1 = 1 := by
    rw [show ξ 1 = 2 * Real.arctan 1 by dsimp only [ξ]; rw [div_one, Real.one_rpow], div_one,
      sin_two_mul_arctan_aux]; norm_num
  have hderiv1 : deriv ξ 1 ^ 2 = 3 / 2 := by
    have hd := (hasDerivAt_arctanProfile (α := α) one_pos one_pos).deriv
    change deriv ξ 1 = -(α * (Real.sin (ξ 1) / 1)) at hd; rw [hd, hsin1, mul_one, neg_sq, hα]
  have hlam : lam = ![3 / 2, 1, 1, 4] := by
    ext k; dsimp only [lam]; rw [hedgehogStrainEigenvaluesEven_apply, hsin1, one_pow]
    fin_cases k <;> norm_num [hderiv1, w]
  have hes2 (u : Fin 4 → ℝ) : (MvPolynomial.esymm (Fin 4) ℝ 2).eval u =
      u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3 := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X,
      show (Finset.univ : Finset (Fin 4)).powersetCard 2 =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]; ring
  have hT := fun k ↦ secondSubmodel_skyrmeStressDiag_eq (N := 2) (by decide) γ hγ g lam k
  refine ⟨⟨hK₁, hK₂, hα⟩, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [hT 0] | rw [hT 1] | rw [hT 2] | rw [hT 3]) <;>
    rw [hlam, hes2] <;> norm_num <;> ring

/-! #### 1.3. Special `d = 2` Case (lines 663–672) -/

/-- Explicit `d = 2` diagonal stress-energy tensor components `T_{00}` and `T_{11}`
(lines 669–670 of `arXiv:2108.08694v3`). -/
theorem skyrmeStressDiag_dimTwo_eq (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (n₁ : ℤ)
    (xiDeriv sinDivR r : ℝ) :
    let g : Fin 2 → ℝ := ![1, r ^ 2];
    let lam := hedgehogStrainEigenvaluesEven 1 (fun _ ↦ n₁) xiDeriv sinDivR;
    skyrmeStressDiag 2 γ₀ γ V g lam 0 = -(γ₀ * V + γ 1 * (-(xiDeriv ^ 2) +
        (n₁ : ℝ) ^ 2 * sinDivR ^ 2) - γ 2 * ((n₁ : ℝ) ^ 2 * xiDeriv ^ 2 * sinDivR ^ 2)) ∧
      skyrmeStressDiag 2 γ₀ γ V g lam 1 = -(r ^ 2) * (γ₀ * V + γ 1 * (xiDeriv ^ 2 -
        (n₁ : ℝ) ^ 2 * sinDivR ^ 2) - γ 2 * ((n₁ : ℝ) ^ 2 * xiDeriv ^ 2 * sinDivR ^ 2)) := by
  intro g lam
  have hlam : lam = ![xiDeriv ^ 2, (n₁ : ℝ) ^ 2 * sinDivR ^ 2] := by
    ext k; fin_cases k <;> simp [lam, hedgehogStrainEigenvaluesEven_apply]
  have he1 (u : Fin 2 → ℝ) : (MvPolynomial.esymm (Fin 2) ℝ 1).eval u = u 0 + u 1 := by
    simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
  have he2 (u : Fin 2 → ℝ) : (MvPolynomial.esymm (Fin 2) ℝ 2).eval u = u 0 * u 1 := by
    rw [esymm_top_eval_prod, Fin.prod_univ_two]
  constructor <;>
  · rw [skyrmeStressDiag_apply, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), he1, he2, hlam]
    simp only [g, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Vanishing of `T^{(1)}_{00}` and `T^{(1)}_{11}` in `d = 2` for the first BPS submodel. -/
theorem firstSubmodel_skyrmeStressDiag_dimTwo_eq_zero (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ) (n₁ : ℤ)
    (xiDeriv sinDivR r : ℝ) (hγ1 : γ 1 = 0)
    (hsat : γ₀ * V = γ 2 * ((n₁ : ℝ) ^ 2 * xiDeriv ^ 2 * sinDivR ^ 2)) :
    let g : Fin 2 → ℝ := ![1, r ^ 2];
    let lam := hedgehogStrainEigenvaluesEven 1 (fun _ ↦ n₁) xiDeriv sinDivR;
    skyrmeStressDiag 2 γ₀ γ V g lam 0 = 0 ∧ skyrmeStressDiag 2 γ₀ γ V g lam 1 = 0 := by
  rcases skyrmeStressDiag_dimTwo_eq γ₀ γ V n₁ xiDeriv sinDivR r with ⟨h0, h1⟩
  exact ⟨by rw [h0, hγ1, hsat]; ring, by rw [h1, hγ1, hsat]; ring⟩

/-- Vanishing of `T^{(2)}_{00}` and `T^{(2)}_{11}` in `d = 2` for the second BPS submodel,
including for higher topological degrees `|n₁| > 1` along `ξ(r) = 2 * arctan ((r₀ / r) ^ |n₁|)`
(line 672). -/
theorem secondSubmodel_skyrmeStressDiag_dimTwo_eq_zero (γ : ℕ → ℝ) (hγ2 : γ 2 = 0)
    (n₁ : ℤ) (r₀ r : ℝ) (hr₀ : 0 < r₀) (hr : 0 < r) :
    let g : Fin 2 → ℝ := ![1, r ^ 2];
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((r₀ / t) ^ |(n₁ : ℝ)|);
    let lam := hedgehogStrainEigenvaluesEven 1 (fun _ ↦ n₁) (deriv ξ r) (Real.sin (ξ r) / r);
    skyrmeStressDiag 2 0 γ 0 g lam 0 = 0 ∧ skyrmeStressDiag 2 0 γ 0 g lam 1 = 0 := by
  intro g ξ lam
  have hxi_sq : deriv ξ r ^ 2 = (n₁ : ℝ) ^ 2 * (Real.sin (ξ r) / r) ^ 2 := by
    rw [(hasDerivAt_arctanProfile hr₀ hr).deriv, neg_sq, mul_pow, sq_abs]
  rcases skyrmeStressDiag_dimTwo_eq 0 γ 0 n₁ (deriv ξ r) (Real.sin (ξ r) / r) r with ⟨h0, h1⟩
  exact ⟨by rw [h0, hγ2, hxi_sq]; ring, by rw [h1, hγ2, hxi_sq]; ring⟩

end AppendixC


end Papers.arxiv_2108_08694
