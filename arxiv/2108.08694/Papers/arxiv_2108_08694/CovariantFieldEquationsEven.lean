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

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.CovariantFieldEquations
public import Papers.arxiv_2108_08694.EvenPolysphericalChart
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.RadialFieldEquations
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Papers.arxiv_2108_08694.PolysphericalLaplacian

/-!
# Even-Dimensional Covariant Euler–Lagrange Submodel Reductions

Full angular separation and radial Euler–Lagrange reductions of the Cartesian covariant
sphere-constrained Skyrme PDE `covariantProjectedEL` on the regular patch `evenChartDomain`
(`d = 2 * N`, Appendices B.1 and B.2 of `arXiv:2108.08694v3`):

- **Radial-angular combination (`covariantProjectedEL_hedgehogEven_succ_combo`)**: exact linear
  combination `sin(ξ r₀) * EL_{b.succ} + cos(ξ r₀) * n_b * EL_0` separating radial and
  polyspherical polar/azimuthal cofactor contributions.
- **Second-submodel angular residual (`secondSubmodelAngularResidual`)**: two-point `esymm`
  cofactor difference identity, vanishing for `N = 1` or unit-square winding `w_j^2 = 1`, and
  explicit `d = 4` formula.
- **First and second submodel equivalences**: full patch reductions
  `covariantProjectedEL_firstSubmodel_even_{zero,succ,iff}` and
  `covariantProjectedEL_secondSubmodel_{zero,succ,iff}`.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Radial-Angular Combination on the Even Polyspherical Patch -/

section EvenCovariantCombo

private lemma differentiableAt_finset_prod' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma toLp_hasDerivAt' {d : ℕ} {g : ℝ → Fin d → ℝ} {g' : Fin d → ℝ} {x : ℝ}
    (hg : ∀ k : Fin d, HasDerivAt (fun t ↦ g t k) (g' k) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (g t)) (WithLp.toLp 2 g') x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr hg)

private lemma continuousAt_toLp_update {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (k : Fin d) (x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update u.ofLp k t)) x :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp_rw [Function.update_self]; exact continuous_id
    · simp_rw [Function.update_of_ne hj]; exact continuous_const)).continuousAt

private lemma toLp_update_self' {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    WithLp.toLp 2 (Function.update u.ofLp k (u k)) = u := by
  ext m; by_cases hm : m = k <;> simp [hm]

private def evenPack (N : ℕ) (r₀ : ℝ) (θ₀ : Fin (N - 1) → ℝ) (φ₀ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun k ↦
    if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
    else φ₀ ⟨k.val - N, by omega⟩

private lemma evenPack_coords {N : ℕ} (hN : 1 ≤ N) (r₀ : ℝ) (θ₀ : Fin (N - 1) → ℝ)
    (φ₀ : Fin N → ℝ) :
    let u₀ := evenPack N r₀ θ₀ φ₀
    u₀ ⟨0, by omega⟩ = r₀ ∧
      (∀ a : Fin (N - 1), u₀ ⟨a.val + 1, by omega⟩ = θ₀ a) ∧
      (∀ i : Fin N, u₀ ⟨i.val + N, by omega⟩ = φ₀ i) := by
  refine ⟨by simp [evenPack], fun a ↦ ?_, fun i ↦ ?_⟩
  · have ha := a.isLt; dsimp only [evenPack, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | rfl
  · have hi := i.isLt; dsimp only [evenPack, WithLp.ofLp_toLp]
    split_ifs <;> first | omega | (congr 1; exact Fin.ext (by simp))

private lemma evenPack_update_zero_coords {N : ℕ} (hN : 1 ≤ N) (r₀ : ℝ) (θ₀ : Fin (N - 1) → ℝ)
    (φ₀ : Fin N → ℝ) (t : ℝ) :
    Function.update (evenPack N r₀ θ₀ φ₀).ofLp ⟨0, by omega⟩ t ⟨0, by omega⟩ = t ∧
      (fun a : Fin (N - 1) ↦
        Function.update (evenPack N r₀ θ₀ φ₀).ofLp ⟨0, by omega⟩ t ⟨a.val + 1, by omega⟩) = θ₀ ∧
      (fun i : Fin N ↦ Function.update
        (evenPack N r₀ θ₀ φ₀).ofLp ⟨0, by omega⟩ t ⟨i.val + N, by omega⟩) = φ₀ := by
  have ⟨_, hθ, hφ⟩ := evenPack_coords hN r₀ θ₀ φ₀
  exact ⟨by simp,
    funext fun a ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hθ],
    funext fun i ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hφ]⟩

private lemma evenPack_update_polar_coords {N : ℕ} (hN : 1 ≤ N) (r₀ : ℝ) (θ₀ : Fin (N - 1) → ℝ)
    (φ₀ : Fin N → ℝ) (a₀ : Fin (N - 1)) (t : ℝ) :
    Function.update (evenPack N r₀ θ₀ φ₀).ofLp ⟨a₀.val + 1, by omega⟩ t ⟨0, by omega⟩ = r₀ ∧
      (fun a : Fin (N - 1) ↦ Function.update (evenPack N r₀ θ₀ φ₀).ofLp
        ⟨a₀.val + 1, by omega⟩ t ⟨a.val + 1, by omega⟩) = Function.update θ₀ a₀ t ∧
      (fun i : Fin N ↦ Function.update (evenPack N r₀ θ₀ φ₀).ofLp
        ⟨a₀.val + 1, by omega⟩ t ⟨i.val + N, by omega⟩) = φ₀ := by
  have ⟨hr, hθ, hφ⟩ := evenPack_coords hN r₀ θ₀ φ₀
  refine ⟨by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hr], ?_, ?_⟩
  · ext a; by_cases ha : a = a₀
    · subst ha; simp [Function.update_self]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne
        (by dsimp; intro h; exact ha (Fin.ext (by omega)))), hθ, Function.update_of_ne ha]
  · ext i; have := a₀.isLt; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hφ]

private lemma evenPack_update_azim_coords {N : ℕ} (hN : 1 ≤ N) (r₀ : ℝ) (θ₀ : Fin (N - 1) → ℝ)
    (φ₀ : Fin N → ℝ) (j₀ : Fin N) (ψ : ℝ) :
    Function.update (evenPack N r₀ θ₀ φ₀).ofLp ⟨j₀.val + N, by omega⟩ ψ ⟨0, by omega⟩ = r₀ ∧
      (fun a : Fin (N - 1) ↦ Function.update (evenPack N r₀ θ₀ φ₀).ofLp
        ⟨j₀.val + N, by omega⟩ ψ ⟨a.val + 1, by omega⟩) = θ₀ ∧
      (fun i : Fin N ↦ Function.update (evenPack N r₀ θ₀ φ₀).ofLp
        ⟨j₀.val + N, by omega⟩ ψ ⟨i.val + N, by omega⟩) = Function.update φ₀ j₀ ψ := by
  have ⟨hr, hθ, hφ⟩ := evenPack_coords hN r₀ θ₀ φ₀
  refine ⟨by rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hr], ?_, ?_⟩
  · ext a; have := a.isLt; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hθ]
  · ext i; by_cases hi : i = j₀
    · subst hi; simp [Function.update_self]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne
        (by dsimp; intro h; exact hi (Fin.ext (by omega)))), hφ, Function.update_of_ne hi]

private lemma hedgehogUnitVecEven_apply_eq {N : ℕ} (w : Fin N → ℤ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (b : Fin (2 * N)) :
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    hedgehogUnitVecEven N w θ φ b =
      polysphericalCosineEven N θ i₀ *
        (if b.val % 2 = 0 then Real.cos ((w i₀ : ℝ) * φ i₀)
         else Real.sin ((w i₀ : ℝ) * φ i₀)) := by
  intro i₀
  by_cases hpar : b.val % 2 = 0
  · have hbeq : b = ⟨2 * i₀.val, by dsimp [i₀]; omega⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hbeq, hedgehogUnitVecEven_def, polysphericalEven_apply_even, one_mul]; simp
  · have hbeq : b = ⟨2 * i₀.val + 1, by dsimp [i₀]; omega⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hbeq, hedgehogUnitVecEven_def, polysphericalEven_apply_odd, one_mul]; simp

private lemma hedgehogUnitVecEvenTangent_polar_apply {N : ℕ} (hN : 2 ≤ N)
    (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (a : Fin (N - 1)) (b : Fin (2 * N)) :
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    let ang : ℝ := if b.val % 2 = 0 then Real.cos ((w i₀ : ℝ) * φ i₀)
      else Real.sin ((w i₀ : ℝ) * φ i₀)
    hedgehogUnitVecEvenTangent N w θ φ ⟨a.val + 1, by omega⟩ b =
      deriv (fun s ↦ hypersphericalDirection (N - 1) (Function.update θ a s)
        ⟨i₀.val, by omega⟩) (θ a) * ang := by
  intro i₀ ang
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have ha_lt : a.val + 1 < m + 1 := by have := a.isLt; omega
  have hdef : hedgehogUnitVecEvenTangent (m + 1) w θ φ ⟨a.val + 1, by omega⟩ =
      deriv (fun s ↦ hedgehogUnitVecEven (m + 1) w (Function.update θ a s) φ) (θ a) := by
    simp [hedgehogUnitVecEvenTangent_def, ha_lt]
  have hd : HasDerivAt (fun s ↦ hedgehogUnitVecEven (m + 1) w (Function.update θ a s) φ)
      (WithLp.toLp 2 fun k : Fin (2 * (m + 1)) ↦
        let j : Fin (m + 1) := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
        deriv (fun s ↦ hypersphericalDirection m (Function.update θ a s) j) (θ a) *
          (if k.val % 2 = 0 then Real.cos ((w j : ℝ) * φ j)
           else Real.sin ((w j : ℝ) * φ j))) (θ a) := by
    have hfun : (fun s ↦ hedgehogUnitVecEven (m + 1) w (Function.update θ a s) φ) =
        fun s ↦ WithLp.toLp 2 fun k : Fin (2 * (m + 1)) ↦
          let j : Fin (m + 1) := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
          hypersphericalDirection m (Function.update θ a s) j *
            (if k.val % 2 = 0 then Real.cos ((w j : ℝ) * φ j)
             else Real.sin ((w j : ℝ) * φ j)) := by
      ext s k; rw [hedgehogUnitVecEven_apply_eq, polysphericalCosineEven_succ]
    rw [hfun]; refine toLp_hasDerivAt' fun k ↦ ?_
    let j : Fin (m + 1) := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
    have hdir := hasDerivAt_hypersphericalDirection m θ a j
    dsimp only; rw [hdir.deriv]; exact hdir.mul_const _
  rw [hdef, hd.deriv, WithLp.ofLp_toLp]; rfl

private lemma hedgehogUnitVecEvenTangent_azim_apply {N : ℕ} (hN : 1 ≤ N)
    (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (j : Fin N) (b : Fin (2 * N)) :
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    hedgehogUnitVecEvenTangent N w θ φ ⟨j.val + N, by omega⟩ b =
      if j = i₀ then polysphericalCosineEven N θ i₀ *
        (if b.val % 2 = 0 then -(w i₀ : ℝ) * Real.sin ((w i₀ : ℝ) * φ i₀)
         else (w i₀ : ℝ) * Real.cos ((w i₀ : ℝ) * φ i₀)) else 0 := by
  intro i₀
  have hdef : hedgehogUnitVecEvenTangent N w θ φ ⟨j.val + N, by omega⟩ =
      deriv (fun ψ ↦ hedgehogUnitVecEven N w θ (Function.update φ j ψ)) (φ j) := by
    simp only [hedgehogUnitVecEvenTangent_def, show j.val + N ≠ 0 by omega,
      show ¬ j.val + N < N by omega, ↓reduceDIte,
      show (⟨j.val + N - N, by omega⟩ : Fin N) = j from Fin.ext (by simp)]
  have hd : HasDerivAt (fun ψ ↦ hedgehogUnitVecEven N w θ (Function.update φ j ψ))
      (WithLp.toLp 2 fun k : Fin (2 * N) ↦
        let m : Fin N := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
        if j = m then polysphericalCosineEven N θ m *
          (if k.val % 2 = 0 then -(w m : ℝ) * Real.sin ((w m : ℝ) * φ m)
           else (w m : ℝ) * Real.cos ((w m : ℝ) * φ m)) else 0) (φ j) := by
    have hfun : (fun ψ ↦ hedgehogUnitVecEven N w θ (Function.update φ j ψ)) =
        fun ψ ↦ WithLp.toLp 2 fun k : Fin (2 * N) ↦
          let m : Fin N := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
          polysphericalCosineEven N θ m *
            (if k.val % 2 = 0 then Real.cos ((w m : ℝ) * Function.update φ j ψ m)
             else Real.sin ((w m : ℝ) * Function.update φ j ψ m)) := by
      ext ψ k; rw [hedgehogUnitVecEven_apply_eq]
    rw [hfun]; refine toLp_hasDerivAt' fun k ↦ ?_
    let m : Fin N := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
    by_cases hjm : j = m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjm h)]
      have hm_eq : (⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩ : Fin N) = j := hjm.symm
      dsimp only; rw [hm_eq]; simp_rw [Function.update_self]
      by_cases hpar : k.val % 2 = 0
      · simp only [hpar, ↓reduceIte]
        exact (((Real.hasDerivAt_cos ((w j : ℝ) * φ j)).comp (φ j)
          ((hasDerivAt_id (φ j)).const_mul (w j : ℝ))).const_mul _).congr_deriv (by ring)
      · simp only [hpar, ↓reduceIte]
        exact (((Real.hasDerivAt_sin ((w j : ℝ) * φ j)).comp (φ j)
          ((hasDerivAt_id (φ j)).const_mul (w j : ℝ))).const_mul _).congr_deriv (by ring)
    · have hm : (fun ψ ↦ polysphericalCosineEven N θ m *
          (if k.val % 2 = 0 then Real.cos ((w m : ℝ) * Function.update φ j ψ m)
           else Real.sin ((w m : ℝ) * Function.update φ j ψ m))) =
          fun _ ↦ polysphericalCosineEven N θ m *
            (if k.val % 2 = 0 then Real.cos ((w m : ℝ) * φ m)
             else Real.sin ((w m : ℝ) * φ m)) := by
        ext ψ; rw [Function.update_of_ne (Ne.symm hjm)]
      dsimp only at hm ⊢
      rw [hm, ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]
      exact hasDerivAt_const (φ j) _
  rw [hdef, hd.deriv, WithLp.ofLp_toLp]

private lemma differentiableAt_H0 {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N)
    {ξ : ℝ → ℝ} (w : Fin N → ℤ) {r₀ : ℝ} (hr₀ : 0 < r₀) (hξ : ContDiffAt ℝ 2 ξ r₀) :
    DifferentiableAt ℝ (fun r ↦ skyrmeCofactorH n (2 * N) (Matrix.diagonal
      (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)))
      ⟨0, by omega⟩ ⟨0, by omega⟩) r₀ := by
  have hsin_r := Real.differentiableAt_sin.comp r₀ (hξ.differentiableAt (by decide))
  simp only [skyrmeCofactorH_diagonal hn1 hnd, ↓reduceIte, MvPolynomial.esymm, map_sum, map_prod,
    MvPolynomial.eval_X]
  refine (DifferentiableAt.fun_sum fun S _ ↦ differentiableAt_finset_prod' S _ r₀
    fun j _ ↦ ?_).const_mul _
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0; simp_rw [Function.update_self]; exact differentiableAt_const 0
  · have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp_rw [Function.update_of_ne hj0, hedgehogStrainEigenvaluesEven_apply,
      dite_eq_right_iff.mpr (fun h ↦ absurd h hjval)]
    have hs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin (ξ t) / t) r₀ :=
      hsin_r.div differentiableAt_id hr₀.ne'
    split_ifs <;> [exact hs_diff.pow 2; exact (hs_diff.pow 2).const_mul _]

private lemma polar_slice_prod_sqrt_eventuallyEq {N : ℕ} (hN : 2 ≤ N)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (hr₀ : 0 < r₀)
    (hθ₀ : ∀ c, θ₀ c ∈ Set.Ioo 0 (Real.pi / 2)) (a : Fin (N - 1)) :
    let k_a : ℕ := 2 * (N - 1) - 2 * a.val - 1
    ∃ C_a : ℝ, 0 < C_a ∧
      (fun t ↦ Real.sqrt (∏ l, Geometry.Polyspherical.polysphericalMetricEvenDiag N r₀
        (Function.update θ₀ a t) l)) =ᶠ[𝓝 (θ₀ a)]
      fun t : ℝ ↦ Real.sqrt C_a * (Real.cos t * Real.sin t ^ k_a) := by
  intro k_a
  let C_a : ℝ := r₀ ^ (2 * (2 * N - 1)) * ∏ c ∈ Finset.univ.erase a,
    (Real.cos (θ₀ c) ^ 2 * Real.sin (θ₀ c) ^ (2 * (2 * (N - 1) - 2 * c.val - 1)))
  have hC_pos : 0 < C_a := mul_pos (pow_pos hr₀ _) (Finset.prod_pos fun c _ ↦ mul_pos
    (sq_pos_of_ne_zero (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(hθ₀ c).1, Real.pi_pos], (hθ₀ c).2⟩).ne')
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi (hθ₀ c).1
      (by linarith [(hθ₀ c).2, Real.pi_pos])) _))
  refine ⟨C_a, hC_pos, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds (hθ₀ a)] with t ht
  have hsin_nn : 0 ≤ Real.sin t :=
    (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).le
  have hcos_nn : 0 ≤ Real.cos t :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).le
  have hslice : (∏ l, Geometry.Polyspherical.polysphericalMetricEvenDiag N r₀
      (Function.update θ₀ a t) l) = C_a * (Real.cos t ^ 2 * Real.sin t ^ (2 * k_a)) := by
    rw [prod_evenCoordMetricDiag (by omega : 1 ≤ N)]
    have hsplit : (∏ c : Fin (N - 1), (Real.cos (Function.update θ₀ a t c) ^ 2 *
        Real.sin (Function.update θ₀ a t c) ^ (2 * (2 * (N - 1) - 2 * c.val - 1)))) =
        (Real.cos t ^ 2 * Real.sin t ^ (2 * k_a)) * ∏ c ∈ Finset.univ.erase a,
          (Real.cos (θ₀ c) ^ 2 * Real.sin (θ₀ c) ^ (2 * (2 * (N - 1) - 2 * c.val - 1))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun c hc ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hc).1])
    rw [hsplit]; dsimp only [C_a]; ring
  rw [hslice, Real.sqrt_mul hC_pos.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos_nn,
    show Real.sin t ^ (2 * k_a) = (Real.sin t ^ k_a) ^ 2 by rw [← pow_mul, mul_comm],
    Real.sqrt_sq (pow_nonneg hsin_nn _)]

private def evenMetricG (N : ℕ) (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin (2 * N)))
    (k : Fin (2 * N)) : ℝ :=
  Geometry.Polyspherical.polysphericalMetricEvenDiag N
    (v ⟨0, by omega⟩) (fun a ↦ v ⟨a.val + 1, by omega⟩) k

private lemma evenMetricG_pos_nhds {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin (2 * N))} (hnhds : ∀ᶠ v in 𝓝 u₀, 0 < v ⟨0, by omega⟩ ∧
      (∀ a : Fin (N - 1), v ⟨a.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∀ a : Fin (N - 1), Real.sin (v ⟨a.val + 1, by omega⟩) ≠ 0 ∧
        Real.cos (v ⟨a.val + 1, by omega⟩) ≠ 0) ∧ ContDiffAt ℝ 2 ξ (v ⟨0, by omega⟩)) :
    ∀ᶠ v in 𝓝 u₀, ∀ l, 0 < evenMetricG N hN v l :=
  hnhds.mono fun _ ⟨hvr, _, hsc, _⟩ l ↦ Geometry.Polyspherical.polysphericalMetricEvenDiag_pos
    hvr.ne' (fun a ↦ (hsc a).1) (fun a ↦ (hsc a).2) l

private def evenStrainD (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (v : EuclideanSpace ℝ (Fin (2 * N))) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  metricStrainTensor (skyrmeJacobian (hedgehogEvenParam N hN ξ w) v)
    (fun k ↦ (evenMetricG N hN v k)⁻¹)

private def evenFluxV (N n : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (c : Fin (2 * N + 1)) (v : EuclideanSpace ℝ (Fin (2 * N))) (k : Fin (2 * N)) : ℝ :=
  Real.sqrt (evenMetricG N hN v k)⁻¹ * ∑ m : Fin (2 * N),
    skyrmeJacobian (hedgehogEvenParam N hN ξ w) v c m *
      Real.sqrt (evenMetricG N hN v m)⁻¹ *
      skyrmeCofactorH n (2 * N) (evenStrainD N hN ξ w v) m k

private lemma evenStrainD_nhds {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {u₀ : EuclideanSpace ℝ (Fin (2 * N))} (hnhds : ∀ᶠ v in 𝓝 u₀, 0 < v ⟨0, by omega⟩ ∧
      (∀ a : Fin (N - 1), v ⟨a.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∀ a : Fin (N - 1), Real.sin (v ⟨a.val + 1, by omega⟩) ≠ 0 ∧
        Real.cos (v ⟨a.val + 1, by omega⟩) ≠ 0) ∧ ContDiffAt ℝ 2 ξ (v ⟨0, by omega⟩)) :
    ∀ᶠ v in 𝓝 u₀, evenStrainD N hN ξ w v = Matrix.diagonal (hedgehogStrainEigenvaluesEven N w
      (deriv ξ (v ⟨0, by omega⟩)) (Real.sin (ξ (v ⟨0, by omega⟩)) / v ⟨0, by omega⟩)) := by
  filter_upwards [hnhds] with v ⟨hvr, _, hsc, hvξ⟩
  dsimp only [evenStrainD, evenMetricG]; rw [skyrmeJacobian_hedgehogEvenParam hN w hvξ]
  exact metricStrainTensor_hedgehogJacobianEven_of_inv _
    (fun k ↦ evenCoordMetricDiag_inv_eq hN _ _ k) hvr.ne' (fun a ↦ (hsc a).1)
    (fun a ↦ (hsc a).2) (hvξ.differentiableAt (by decide))

private lemma evenFluxV_nhds {N n : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {u₀ : EuclideanSpace ℝ (Fin (2 * N))} (c : Fin (2 * N + 1))
    (hD : ∀ᶠ v in 𝓝 u₀, evenStrainD N hN ξ w v = Matrix.diagonal
      (hedgehogStrainEigenvaluesEven N w
        (deriv ξ (v ⟨0, by omega⟩)) (Real.sin (ξ (v ⟨0, by omega⟩)) / v ⟨0, by omega⟩)))
    (hg_pos : ∀ᶠ v in 𝓝 u₀, ∀ l, 0 < evenMetricG N hN v l) :
    ∀ᶠ v in 𝓝 u₀, ∀ k : Fin (2 * N),
      evenFluxV N n hN ξ w c v k = (evenMetricG N hN v k)⁻¹ *
        skyrmeJacobian (hedgehogEvenParam N hN ξ w) v c k *
        skyrmeCofactorH n (2 * N) (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w
          (deriv ξ (v ⟨0, by omega⟩)) (Real.sin (ξ (v ⟨0, by omega⟩)) / v ⟨0, by omega⟩)))
          k k := by
  filter_upwards [hD, hg_pos] with v hvD hvpos k
  have hH_off : ∀ m : Fin (2 * N), m ≠ k →
      skyrmeCofactorH n (2 * N) (evenStrainD N hN ξ w v) m k = 0 := fun m hm ↦ by
    rw [hvD]; exact skyrmeCofactorH_diagonal_ne n (2 * N) _ hm
  dsimp only [evenFluxV]
  rw [Finset.sum_eq_single k (fun m _ hm ↦ by rw [hH_off m hm, mul_zero])
    (fun h ↦ (h (Finset.mem_univ k)).elim)]
  have hsq : Real.sqrt (evenMetricG N hN v k)⁻¹ * Real.sqrt (evenMetricG N hN v k)⁻¹ =
      (evenMetricG N hN v k)⁻¹ := Real.mul_self_sqrt (inv_pos.mpr (hvpos k)).le
  rw [hvD]; linear_combination skyrmeJacobian (hedgehogEvenParam N hN ξ w) v c k *
    skyrmeCofactorH n (2 * N) (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w
      (deriv ξ (v ⟨0, by omega⟩)) (Real.sin (ξ (v ⟨0, by omega⟩)) / v ⟨0, by omega⟩)))
      k k * hsq

private lemma differentiableAt_fderiv_proj {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d)} (hF : ContDiffAt ℝ 2 F u₀) (a : Fin m) (k : Fin d) :
    DifferentiableAt ℝ (fun v ↦ fderiv ℝ F v (EuclideanSpace.single k 1) a) u₀ :=
  (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt.comp u₀
    (((hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (EuclideanSpace.single k 1)))

private lemma differentiableAt_evenMetricG {N : ℕ} (hN : 1 ≤ N)
    (u₀ : EuclideanSpace ℝ (Fin (2 * N))) (l : Fin (2 * N)) :
    DifferentiableAt ℝ (fun v ↦ evenMetricG N hN v l) u₀ := by
  have hv_ev : (fun v ↦ evenMetricG N hN v l) =ᶠ[𝓝 u₀]
      fun v ↦ ∑ j : Fin (2 * N), coordTangentMatrix (evenCoordMap N hN) v j l ^ 2 := by
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have h := congrFun (congrFun (transpose_mul_coordTangentMatrix_evenCoordMap hN v) l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h
    dsimp only [evenMetricG]; rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΦ : ContDiffAt ℝ 2 (evenCoordMap N hN) u₀ :=
    ((contDiff_evenCoordMap N hN).of_le (by simp)).contDiffAt
  exact (DifferentiableAt.fun_sum fun j _ ↦ by
    simp_rw [coordTangentMatrix_apply]
    exact (differentiableAt_fderiv_proj hΦ j l).pow 2).congr_of_eventuallyEq hv_ev

private lemma differentiableAt_sqrt_prod_mul_evenFluxV {N n : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ}
    (w : Fin N → ℤ) {u₀ : EuclideanSpace ℝ (Fin (2 * N))} (c : Fin (2 * N + 1))
    (hF : ContDiffAt ℝ 2 (hedgehogEvenParam N hN ξ w) u₀)
    (hg_pos : ∀ l, 0 < evenMetricG N hN u₀ l) (k : Fin (2 * N)) :
    DifferentiableAt ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN v l) *
      evenFluxV N n hN ξ w c v k) u₀ := by
  have hP_pos : 0 < ∏ l : Fin (2 * N), evenMetricG N hN u₀ l :=
    Finset.prod_pos fun l _ ↦ hg_pos l
  have hg_diff := differentiableAt_evenMetricG hN u₀
  have hS_diff : DifferentiableAt ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN v l))
      u₀ := (Real.hasDerivAt_sqrt hP_pos.ne').differentiableAt.comp u₀
    (differentiableAt_finset_prod' Finset.univ (fun l v ↦ evenMetricG N hN v l) u₀ fun l _ ↦
      hg_diff l)
  have hsqrt_gInv_diff : ∀ l, DifferentiableAt ℝ
      (fun v ↦ Real.sqrt (evenMetricG N hN v l)⁻¹) u₀ := fun l ↦
    (Real.hasDerivAt_sqrt (inv_pos.mpr (hg_pos l)).ne').differentiableAt.comp u₀
      ((hg_diff l).inv (hg_pos l).ne')
  have hJ_diff : ∀ (a : Fin (2 * N + 1)) (m : Fin (2 * N)),
      DifferentiableAt ℝ (fun v ↦ skyrmeJacobian (hedgehogEvenParam N hN ξ w) v a m) u₀ :=
    fun a m ↦ by simp_rw [skyrmeJacobian_apply]; exact differentiableAt_fderiv_proj hF a m
  have hD_diff : ∀ i j : Fin (2 * N),
      DifferentiableAt ℝ (fun v ↦ evenStrainD N hN ξ w v i j) u₀ := fun i j ↦ by
    simp only [evenStrainD, metricStrainTensor_apply]
    exact DifferentiableAt.fun_sum fun a _ ↦
      (((hJ_diff a i).mul (hJ_diff a j)).mul (hsqrt_gInv_diff i)).mul (hsqrt_gInv_diff j)
  have hH_diff : ∀ i j : Fin (2 * N), DifferentiableAt ℝ
      (fun v ↦ skyrmeCofactorH n (2 * N) (evenStrainD N hN ξ w v) i j) u₀ := fun i j ↦ by
    simp only [skyrmeCofactorH_def]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun τ _ ↦ ?_
    split_ifs
    · exact (differentiableAt_const _).mul
        (differentiableAt_finset_prod' _ _ u₀ fun m _ ↦ hD_diff (σ m) (τ m))
    · exact differentiableAt_const 0
  exact hS_diff.mul ((hsqrt_gInv_diff k).mul (DifferentiableAt.fun_sum fun m _ ↦
    ((hJ_diff c m).mul (hsqrt_gInv_diff m)).mul (hH_diff m k)))

private lemma even_div_rad {N n : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r₀ : ℝ} (θ₀ : Fin (N - 1) → ℝ) (φ₀ : Fin N → ℝ) (hr₀ : 0 < r₀)
    (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2)) (hξ : ContDiffAt ℝ 2 ξ r₀)
    (b : Fin (2 * N)) :
    let u₀ := evenPack N r₀ θ₀ φ₀
    let H0 : ℝ → ℝ := fun r ↦ skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)))
      ⟨0, by omega⟩ ⟨0, by omega⟩
    (Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN u₀ l))⁻¹ *
      fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN v l) *
        evenFluxV N n hN ξ w b.succ v ⟨0, by omega⟩) u₀
        (EuclideanSpace.single ⟨0, by omega⟩ 1) =
      (1 / r₀ ^ (2 * N - 1)) * hedgehogUnitVecEven N w θ₀ φ₀ b *
        deriv (fun t : ℝ ↦ Real.cos (ξ t) * (t ^ (2 * N - 1) * deriv ξ t * H0 t)) r₀ := by
  intro u₀ H0
  obtain ⟨hu0, huθ, _⟩ := evenPack_coords hN r₀ θ₀ φ₀
  have hnhds := even_patch_nhds_props hN (hu0 ▸ hr₀) (fun a ↦ (huθ a).symm ▸ hθ₀ a) (hu0 ▸ hξ)
  have hg_pos := evenMetricG_pos_nhds hN hnhds
  have hV_nhds := evenFluxV_nhds hN (n := n) w b.succ (evenStrainD_nhds hN w hnhds) hg_pos
  have hSV_diff := differentiableAt_sqrt_prod_mul_evenFluxV hN (n := n) w b.succ
    (contDiffAt_hedgehogEvenParam hN w (hu0 ▸ hξ)) hg_pos.self_of_nhds ⟨0, by omega⟩
  rw [fderiv_single_eq_deriv_of_diff hSV_diff ⟨0, by omega⟩, hu0]
  let Cθ : ℝ := ∏ c : Fin (N - 1),
    (Real.cos (θ₀ c) ^ 2 * Real.sin (θ₀ c) ^ (2 * (2 * (N - 1) - 2 * c.val - 1)))
  have hCθ_pos : 0 < Cθ := Finset.prod_pos fun c _ ↦ mul_pos
    (sq_pos_of_ne_zero (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(hθ₀ c).1, Real.pi_pos], (hθ₀ c).2⟩).ne')
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi (hθ₀ c).1 (by linarith [(hθ₀ c).2, Real.pi_pos])) _)
  have hCθ_pull : (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N),
      evenMetricG N hN (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) l)) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ Real.sqrt Cθ * t ^ (2 * N - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr₀] with t (ht : 0 < t)
    obtain ⟨ht0, hθt, _⟩ := evenPack_update_zero_coords hN r₀ θ₀ φ₀ t
    have hP : (∏ l : Fin (2 * N), evenMetricG N hN (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨0, by omega⟩ t)) l) = Cθ * (t ^ (2 * N - 1)) ^ 2 := by
      simp only [evenMetricG, u₀]
      rw [ht0, hθt, prod_evenCoordMetricDiag hN, ← pow_mul,
        show 2 * (2 * N - 1) = (2 * N - 1) * 2 by ring, mul_comm Cθ _]
    rw [hP, Real.sqrt_mul hCθ_pos.le, Real.sqrt_sq (pow_nonneg ht.le _)]
  have hline_cont := continuousAt_toLp_update u₀ ⟨0, by omega⟩ r₀
  have hline_u₀ := hu0 ▸ toLp_update_self' u₀ ⟨0, by omega⟩
  have hV_slice : (fun t : ℝ ↦ evenFluxV N n hN ξ w b.succ
      (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) ⟨0, by omega⟩) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ Real.cos (ξ t) * deriv ξ t * hedgehogUnitVecEven N w θ₀ φ₀ b * H0 t := by
    rw [show evenPack N r₀ θ₀ φ₀ = u₀ from rfl, ← hline_u₀] at hV_nhds hnhds
    filter_upwards [hline_cont.eventually hV_nhds, hline_cont.eventually hnhds] with t htV
      ⟨_, _, _, hvξ⟩
    obtain ⟨ht0, hθt, hφt⟩ := evenPack_update_zero_coords hN r₀ θ₀ φ₀ t
    rw [htV ⟨0, by omega⟩, skyrmeJacobian_hedgehogEvenParam hN w hvξ, hedgehogJacobianEven_apply,
      hedgehogFieldEvenTangent_zero w (hvξ.differentiableAt (by decide)) _ _ rfl]
    dsimp only [evenMetricG, u₀, H0]
    rw [ht0, hθt, hφt, polysphericalMetricEvenDiag_apply_zero hN, inv_one, one_mul, Fin.cons_succ]
  have hS_u₀ : Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN u₀ l) =
      Real.sqrt Cθ * r₀ ^ (2 * N - 1) := by simpa [hline_u₀] using hCθ_pull.self_of_nhds
  have hslice_prod : (fun t ↦ Real.sqrt (∏ l, evenMetricG N hN (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨0, by omega⟩ t)) l) * evenFluxV N n hN ξ w b.succ
        (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) ⟨0, by omega⟩) =ᶠ[𝓝 r₀]
      fun t ↦ (Real.sqrt Cθ * hedgehogUnitVecEven N w θ₀ φ₀ b) *
        (Real.cos (ξ t) * (t ^ (2 * N - 1) * deriv ξ t * H0 t)) := by
    filter_upwards [hCθ_pull, hV_slice] with t ht1 ht2; rw [ht1, ht2]; ring
  rw [hS_u₀, hslice_prod.deriv_eq, deriv_const_mul_field]
  field_simp [(Real.sqrt_pos.mpr hCθ_pos).ne', pow_ne_zero (2 * N - 1) hr₀.ne']

private lemma even_div_polar {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N)
    {ξ : ℝ → ℝ} (w : Fin N → ℤ) {r₀ : ℝ} (θ₀ : Fin (N - 1) → ℝ) (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2)) (hξ : ContDiffAt ℝ 2 ξ r₀)
    (b : Fin (2 * N)) (a : Fin (N - 1)) :
    let u₀ := evenPack N r₀ θ₀ φ₀
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    let ang₀ : ℝ := if b.val % 2 = 0 then Real.cos ((w i₀ : ℝ) * φ₀ i₀)
      else Real.sin ((w i₀ : ℝ) * φ₀ i₀)
    let H_polar : ℝ := if hN2 : 2 ≤ N then skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)))
      ⟨1, by omega⟩ ⟨1, by omega⟩ else 0
    (Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN u₀ l))⁻¹ *
      fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN v l) *
        evenFluxV N n hN ξ w b.succ v ⟨a.val + 1, by omega⟩) u₀
        (EuclideanSpace.single ⟨a.val + 1, by omega⟩ 1) =
      (if 2 ≤ N then (Real.sin (ξ r₀) / r₀ ^ 2) * ang₀ * H_polar *
          ((∏ c : Fin (N - 1) with c.val < a.val, Real.sin (θ₀ c) ^ 2)⁻¹ *
            (Real.cos (θ₀ a) * Real.sin (θ₀ a) ^ (2 * (N - 1) - 2 * a.val - 1))⁻¹ *
            deriv (fun t ↦ (Real.cos t * Real.sin t ^ (2 * (N - 1) - 2 * a.val - 1)) *
              deriv (fun s ↦ hypersphericalDirection (N - 1) (Function.update θ₀ a s)
                ⟨i₀.val, by omega⟩) t) (θ₀ a)) else 0) := by
  intro u₀ i₀ ang₀ H_polar
  have hN2 : 2 ≤ N := by have := a.isLt; omega
  simp only [hN2, ↓reduceIte]
  obtain ⟨hu0, huθ, _⟩ := evenPack_coords hN r₀ θ₀ φ₀
  have hnhds := even_patch_nhds_props hN (hu0 ▸ hr₀) (fun c ↦ (huθ c).symm ▸ hθ₀ c) (hu0 ▸ hξ)
  have hg_pos := evenMetricG_pos_nhds hN hnhds
  have hV_nhds := evenFluxV_nhds hN (n := n) w b.succ (evenStrainD_nhds hN w hnhds) hg_pos
  have hSV_diff := differentiableAt_sqrt_prod_mul_evenFluxV hN (n := n) w b.succ
    (contDiffAt_hedgehogEvenParam hN w (hu0 ▸ hξ)) hg_pos.self_of_nhds ⟨a.val + 1, by omega⟩
  rw [fderiv_single_eq_deriv_of_diff hSV_diff ⟨a.val + 1, by omega⟩, huθ a]
  have hline_cont := continuousAt_toLp_update u₀ ⟨a.val + 1, by omega⟩ (θ₀ a)
  have hline_u₀ := huθ a ▸ toLp_update_self' u₀ ⟨a.val + 1, by omega⟩
  have hV_slice : (fun t : ℝ ↦ evenFluxV N n hN ξ w b.succ
      (WithLp.toLp 2 (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t))
      ⟨a.val + 1, by omega⟩) =ᶠ[𝓝 (θ₀ a)]
      fun t : ℝ ↦ (Real.sin (ξ r₀) / r₀ ^ 2 * ang₀ * H_polar) *
        ((∏ c : Fin (N - 1) with c.val < a.val, Real.sin (θ₀ c) ^ 2)⁻¹ *
          deriv (fun s ↦ hypersphericalDirection (N - 1) (Function.update θ₀ a s)
            ⟨i₀.val, by omega⟩) t) := by
    rw [show evenPack N r₀ θ₀ φ₀ = u₀ from rfl, ← hline_u₀] at hV_nhds hnhds
    filter_upwards [hline_cont.eventually hV_nhds, hline_cont.eventually hnhds] with t htV
      ⟨_, _, _, hvξ⟩
    obtain ⟨ht0, hθt, hφt⟩ := evenPack_update_polar_coords hN r₀ θ₀ φ₀ a t
    have hg_a : (evenMetricG N hN (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t)) ⟨a.val + 1, by omega⟩)⁻¹ =
        (r₀ ^ 2 * ∏ c : Fin (N - 1) with c.val < a.val, Real.sin (θ₀ c) ^ 2)⁻¹ := by
      dsimp only [evenMetricG, u₀]
      rw [ht0, hθt, polysphericalMetricEvenDiag_apply_polar]
      congr 2; exact Finset.prod_congr rfl fun c hc ↦ congrArg (fun x ↦ Real.sin x ^ 2)
        (Function.update_of_ne (Fin.ne_of_val_ne (Finset.mem_filter.mp hc).2.ne) _ _)
    have hH_a : skyrmeCofactorH n (2 * N) (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w
        (deriv ξ (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t ⟨0, by omega⟩))
        (Real.sin (ξ (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t ⟨0, by omega⟩)) /
          Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t ⟨0, by omega⟩)))
        ⟨a.val + 1, by omega⟩ ⟨a.val + 1, by omega⟩ = H_polar := by
      dsimp only [u₀]; rw [ht0]; simp only [H_polar, hN2, ↓reduceDIte]
      have ha_lt : a.val + 1 < N := by have := a.isLt; omega
      exact skyrmeCofactorH_diag_swap hn1 hnd _
        (by simp [hedgehogStrainEigenvaluesEven_apply, ha_lt, show 1 < N by omega])
    have hupd_eq : Function.update (Function.update θ₀ a t) a = Function.update θ₀ a := by
      ext s c; by_cases hc : c = a <;> simp [hc]
    have hJ_a : skyrmeJacobian (hedgehogEvenParam N hN ξ w)
        (WithLp.toLp 2 (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t)) b.succ
        ⟨a.val + 1, by omega⟩ =
        Real.sin (ξ r₀) * (deriv (fun s ↦ hypersphericalDirection (N - 1)
          (Function.update θ₀ a s) ⟨i₀.val, by omega⟩) t * ang₀) := by
      rw [skyrmeJacobian_hedgehogEvenParam hN w
          (u := WithLp.toLp 2 (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t)) hvξ,
        hedgehogJacobianEven_apply, hedgehogFieldEvenTangent_pos ξ w _ _ _ (by dsimp; omega)]
      simp only [Fin.cons_succ, u₀]
      rw [ht0, hθt, hφt,
        hedgehogUnitVecEvenTangent_polar_apply hN2 w (Function.update θ₀ a t) φ₀ a b,
        Function.update_self, hupd_eq]
    rw [htV ⟨a.val + 1, by omega⟩, hg_a, hH_a, hJ_a, mul_inv]; ring
  obtain ⟨C_a, hC_pos, hsqrt_ev⟩ := polar_slice_prod_sqrt_eventuallyEq hN2 hr₀ hθ₀ a
  have hG_slice : (fun t ↦ Real.sqrt (∏ l, evenMetricG N hN (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t)) l)) =ᶠ[𝓝 (θ₀ a)]
      fun t ↦ Real.sqrt C_a * (Real.cos t * Real.sin t ^ (2 * (N - 1) - 2 * a.val - 1)) := by
    filter_upwards [hsqrt_ev] with t ht
    obtain ⟨ht0, hθt, _⟩ := evenPack_update_polar_coords hN r₀ θ₀ φ₀ a t
    dsimp only [evenMetricG, u₀]; rw [ht0, hθt, ht]
  have hinv_eq := inv_mul_deriv_mul_eventuallyEq (X := fun t ↦ evenFluxV N n hN ξ w b.succ
      (WithLp.toLp 2 (Function.update u₀.ofLp ⟨a.val + 1, by omega⟩ t)) ⟨a.val + 1, by omega⟩)
    (Real.sqrt_pos.mpr hC_pos).ne' hG_slice
  rw [hline_u₀] at hinv_eq; rw [hinv_eq]
  have hprod_ev : (fun t ↦ (Real.cos t * Real.sin t ^ (2 * (N - 1) - 2 * a.val - 1)) *
        evenFluxV N n hN ξ w b.succ (WithLp.toLp 2 (Function.update u₀.ofLp
          ⟨a.val + 1, by omega⟩ t)) ⟨a.val + 1, by omega⟩) =ᶠ[𝓝 (θ₀ a)]
      fun t ↦ (Real.sin (ξ r₀) / r₀ ^ 2 * ang₀ * H_polar *
          (∏ c : Fin (N - 1) with c.val < a.val, Real.sin (θ₀ c) ^ 2)⁻¹) *
        ((Real.cos t * Real.sin t ^ (2 * (N - 1) - 2 * a.val - 1)) * deriv (fun s ↦
          hypersphericalDirection (N - 1) (Function.update θ₀ a s) ⟨i₀.val, by omega⟩) t) := by
    filter_upwards [hV_slice] with t ht; rw [ht]; ring
  rw [hprod_ev.deriv_eq, deriv_const_mul_field]; ring

private lemma even_div_azim {N n : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r₀ : ℝ} (θ₀ : Fin (N - 1) → ℝ) (φ₀ : Fin N → ℝ) (hr₀ : 0 < r₀)
    (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2)) (hξ : ContDiffAt ℝ 2 ξ r₀)
    (b : Fin (2 * N)) (j : Fin N) :
    let u₀ := evenPack N r₀ θ₀ φ₀
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    let μ₀ := polysphericalCosineEven N θ₀ i₀
    let nVec := hedgehogUnitVecEven N w θ₀ φ₀
    let H_azim : Fin N → ℝ := fun m ↦ skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)))
      ⟨m.val + N, by omega⟩ ⟨m.val + N, by omega⟩
    (Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN u₀ l))⁻¹ *
      fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN v l) *
        evenFluxV N n hN ξ w b.succ v ⟨j.val + N, by omega⟩) u₀
        (EuclideanSpace.single ⟨j.val + N, by omega⟩ 1) =
      if j = i₀ then -((Real.sin (ξ r₀) / r₀ ^ 2) * nVec b *
        ((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀) else 0 := by
  intro u₀ i₀ μ₀ nVec H_azim
  obtain ⟨hu0, huθ, huφ⟩ := evenPack_coords hN r₀ θ₀ φ₀
  have hnhds := even_patch_nhds_props hN (hu0 ▸ hr₀) (fun a ↦ (huθ a).symm ▸ hθ₀ a) (hu0 ▸ hξ)
  have hg_pos := evenMetricG_pos_nhds hN hnhds
  have hV_nhds := evenFluxV_nhds hN (n := n) w b.succ (evenStrainD_nhds hN w hnhds) hg_pos
  have hSV_diff := differentiableAt_sqrt_prod_mul_evenFluxV hN (n := n) w b.succ
    (contDiffAt_hedgehogEvenParam hN w (hu0 ▸ hξ)) hg_pos.self_of_nhds ⟨j.val + N, by omega⟩
  rw [fderiv_single_eq_deriv_of_diff hSV_diff ⟨j.val + N, by omega⟩, huφ j]
  have hline_cont := continuousAt_toLp_update u₀ ⟨j.val + N, by omega⟩ (φ₀ j)
  have hline_u₀ := huφ j ▸ toLp_update_self' u₀ ⟨j.val + N, by omega⟩
  have hG_const : ∀ ψ, (∏ l, evenMetricG N hN (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨j.val + N, by omega⟩ ψ)) l) =
      ∏ l, evenMetricG N hN u₀ l := fun ψ ↦ Finset.prod_congr rfl fun l _ ↦ by
    obtain ⟨ht0, hθt, _⟩ := evenPack_update_azim_coords hN r₀ θ₀ φ₀ j ψ
    dsimp only [evenMetricG, u₀]
    rw [ht0, hθt, hu0,
      show (fun a : Fin (N - 1) ↦ u₀ ⟨a.val + 1, by omega⟩) = θ₀ from funext huθ]
  have hμ₀_ne : μ₀ ≠ 0 := polysphericalCosineEven_ne_zero θ₀
    (fun a ↦ (Real.sin_pos_of_pos_of_lt_pi (hθ₀ a).1 (by linarith [(hθ₀ a).2, Real.pi_pos])).ne')
    (fun a ↦ (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ₀ a).1, Real.pi_pos], (hθ₀ a).2⟩).ne') i₀
  have hV_slice : (fun ψ : ℝ ↦ evenFluxV N n hN ξ w b.succ (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨j.val + N, by omega⟩ ψ)) ⟨j.val + N, by omega⟩) =ᶠ[𝓝 (φ₀ j)]
      fun ψ : ℝ ↦ if j = i₀ then (Real.sin (ξ r₀) / (r₀ ^ 2 * μ₀) * H_azim i₀) *
        (if b.val % 2 = 0 then -(w i₀ : ℝ) * Real.sin ((w i₀ : ℝ) * ψ)
         else (w i₀ : ℝ) * Real.cos ((w i₀ : ℝ) * ψ)) else 0 := by
    rw [show evenPack N r₀ θ₀ φ₀ = u₀ from rfl, ← hline_u₀] at hV_nhds hnhds
    filter_upwards [hline_cont.eventually hV_nhds, hline_cont.eventually hnhds] with ψ htV
      ⟨_, _, _, hvξ⟩
    obtain ⟨ht0, hθt, hφt⟩ := evenPack_update_azim_coords hN r₀ θ₀ φ₀ j ψ
    rw [htV ⟨j.val + N, by omega⟩, skyrmeJacobian_hedgehogEvenParam hN w
        (u := WithLp.toLp 2 (Function.update u₀.ofLp ⟨j.val + N, by omega⟩ ψ)) hvξ,
      hedgehogJacobianEven_apply, hedgehogFieldEvenTangent_pos ξ w _ _ _ (by dsimp; omega)]
    dsimp only [evenMetricG, u₀]
    rw [ht0, hθt, hφt, Fin.cons_succ,
      hedgehogUnitVecEvenTangent_azim_apply hN w θ₀ (Function.update φ₀ j ψ) j b]
    by_cases hji : j = i₀
    · simp only [hji, polysphericalMetricEvenDiag_apply_azim]
      dsimp only [i₀, μ₀, H_azim]; simp only [↓reduceIte, Function.update_self]
      have hμ₀_ne' : polysphericalCosineEven N θ₀ ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩ ≠ 0 :=
        hμ₀_ne
      split_ifs <;> field_simp [hμ₀_ne']
    · simp [hji, i₀]
  have hprod_ev : (fun ψ ↦ Real.sqrt (∏ l, evenMetricG N hN (WithLp.toLp 2
        (Function.update u₀.ofLp ⟨j.val + N, by omega⟩ ψ)) l) * evenFluxV N n hN ξ w b.succ
          (WithLp.toLp 2 (Function.update u₀.ofLp ⟨j.val + N, by omega⟩ ψ))
          ⟨j.val + N, by omega⟩) =ᶠ[𝓝 (φ₀ j)]
      fun ψ ↦ Real.sqrt (∏ l, evenMetricG N hN u₀ l) *
        (if j = i₀ then (Real.sin (ξ r₀) / (r₀ ^ 2 * μ₀) * H_azim i₀) *
          (if b.val % 2 = 0 then -(w i₀ : ℝ) * Real.sin ((w i₀ : ℝ) * ψ)
           else (w i₀ : ℝ) * Real.cos ((w i₀ : ℝ) * ψ)) else 0) := by
    filter_upwards [hV_slice] with ψ hψ; rw [hG_const ψ, hψ]
  have hSne : Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN u₀ l) ≠ 0 :=
    (Real.sqrt_pos.mpr (Finset.prod_pos fun l _ ↦ hg_pos.self_of_nhds l)).ne'
  rw [hprod_ev.deriv_eq, deriv_const_mul_field, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  by_cases hji : j = i₀
  · simp only [hji, ↓reduceIte]; rw [deriv_const_mul_field]
    have hnVec_b : nVec b = μ₀ * (if b.val % 2 = 0 then Real.cos ((w i₀ : ℝ) * φ₀ i₀)
        else Real.sin ((w i₀ : ℝ) * φ₀ i₀)) := hedgehogUnitVecEven_apply_eq w θ₀ φ₀ b
    by_cases hpar : b.val % 2 = 0
    · simp only [hpar, ↓reduceIte] at hnVec_b ⊢
      have hd : HasDerivAt (fun ψ : ℝ ↦ -(w i₀ : ℝ) * Real.sin ((w i₀ : ℝ) * ψ))
          (-((w i₀ : ℝ) ^ 2 * Real.cos ((w i₀ : ℝ) * φ₀ i₀))) (φ₀ i₀) :=
        (((Real.hasDerivAt_sin ((w i₀ : ℝ) * φ₀ i₀)).comp (φ₀ i₀)
          ((hasDerivAt_id (φ₀ i₀)).const_mul (w i₀ : ℝ))).const_mul (-(w i₀ : ℝ))).congr_deriv
          (by ring)
      rw [hd.deriv, hnVec_b]; field_simp [hr₀.ne', hμ₀_ne]
    · simp only [hpar, ↓reduceIte] at hnVec_b ⊢
      have hd : HasDerivAt (fun ψ : ℝ ↦ (w i₀ : ℝ) * Real.cos ((w i₀ : ℝ) * ψ))
          (-((w i₀ : ℝ) ^ 2 * Real.sin ((w i₀ : ℝ) * φ₀ i₀))) (φ₀ i₀) :=
        (((Real.hasDerivAt_cos ((w i₀ : ℝ) * φ₀ i₀)).comp (φ₀ i₀)
          ((hasDerivAt_id (φ₀ i₀)).const_mul (w i₀ : ℝ))).const_mul (w i₀ : ℝ)).congr_deriv
          (by ring)
      rw [hd.deriv, hnVec_b]; field_simp [hr₀.ne', hμ₀_ne]
  · simp [hji]

private lemma sum_even_split {N : ℕ} (hN : 1 ≤ N) (F : Fin (2 * N) → ℝ) :
    (∑ k : Fin (2 * N), F k) = F ⟨0, by omega⟩ +
      (∑ a : Fin (N - 1), F ⟨a.val + 1, by omega⟩) +
      (∑ j : Fin N, F ⟨j.val + N, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Fintype.sum_equiv (finCongr (by omega) : Fin (2 * (m + 1)) ≃ Fin ((m + 1) + (m + 1)))
      F (fun k ↦ F ⟨k.val, by omega⟩) fun _ ↦ rfl, Fin.sum_univ_add, Fin.sum_univ_succ]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ congrArg F (Fin.ext (by dsimp [Fin.natAdd]; omega))

private lemma evenLam_polar {N : ℕ} (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    (a : Fin (N - 1)) :
    hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR
        ⟨a.val + 1, by have := a.isLt; omega⟩ = sinDivR ^ 2 := by
  have ha : a.val + 1 < N := by have := a.isLt; omega
  simp [hedgehogStrainEigenvaluesEven_apply, ha]

private lemma evenLam_azim {N : ℕ} (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) (j : Fin N) :
    hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR ⟨j.val + N, by omega⟩ =
      (w j : ℝ) ^ 2 * sinDivR ^ 2 := by
  have hj0 : j.val + N ≠ 0 := by omega
  have hjN : ¬ j.val + N < N := by omega
  simp only [hedgehogStrainEigenvaluesEven_apply,
    dite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
    dite_eq_right_iff.mpr (fun h ↦ absurd h hjN), Nat.add_sub_cancel, Fin.eta]

private lemma even_HD_split {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    let lam₀ := hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR
    let H0 := skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀) ⟨0, by omega⟩ ⟨0, by omega⟩
    let H_polar := if hN2 : 2 ≤ N then skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀)
      ⟨1, by omega⟩ ⟨1, by omega⟩ else 0
    let H_azim : Fin N → ℝ := fun j ↦ skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀)
      ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩
    (Nat.factorial n : ℝ) * (Nat.factorial (2 * N - n) : ℝ) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval lam₀ =
      xiDeriv ^ 2 * H0 + sinDivR ^ 2 *
        ((if 2 ≤ N then ((N : ℝ) - 1) * H_polar else 0) +
          ∑ j : Fin N, (w j : ℝ) ^ 2 * H_azim j) := by
  intro lam₀ H0 H_polar H_azim
  rw [← sum_diag_skyrmeCofactorH hn1 hnd lam₀, sum_even_split hN]
  have hterm0 : lam₀ ⟨0, by omega⟩ * skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀)
      ⟨0, by omega⟩ ⟨0, by omega⟩ = xiDeriv ^ 2 * H0 := by
    simp [lam₀, H0, hedgehogStrainEigenvaluesEven_apply]
  have hterm_pol : (∑ a : Fin (N - 1), lam₀ ⟨a.val + 1, by omega⟩ *
        skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀) ⟨a.val + 1, by omega⟩
          ⟨a.val + 1, by omega⟩) =
      sinDivR ^ 2 * (if 2 ≤ N then ((N : ℝ) - 1) * H_polar else 0) := by
    by_cases hN2 : 2 ≤ N
    · simp only [hN2, ↓reduceIte]
      have hconst : ∀ a : Fin (N - 1), lam₀ ⟨a.val + 1, by omega⟩ *
          skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀) ⟨a.val + 1, by omega⟩
            ⟨a.val + 1, by omega⟩ = sinDivR ^ 2 * H_polar := fun a ↦ by
        have ha_lt : a.val + 1 < N := by have := a.isLt; omega
        rw [show lam₀ ⟨a.val + 1, by omega⟩ = sinDivR ^ 2 from evenLam_polar w _ _ a]
        congr 1; simp only [H_polar, hN2, ↓reduceDIte]
        exact skyrmeCofactorH_diag_swap hn1 hnd lam₀ (by
          simp [lam₀, hedgehogStrainEigenvaluesEven_apply, ha_lt, show 1 < N by omega])
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hN, Nat.cast_one]
      ring
    · simp only [hN2, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun (a : Fin (N - 1)) _ ↦ absurd a.isLt (by omega)
  have hterm_azim : (∑ j : Fin N, lam₀ ⟨j.val + N, by omega⟩ *
        skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀) ⟨j.val + N, by omega⟩
          ⟨j.val + N, by omega⟩) =
      sinDivR ^ 2 * ∑ j : Fin N, (w j : ℝ) ^ 2 * H_azim j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [lam₀, H_azim]; rw [evenLam_azim]; ring
  rw [hterm0, hterm_pol, hterm_azim]; ring

/-- Exact linear combination `sin(ξ r₀) * EL_{b.succ} + cos(ξ r₀) * n_b * EL_0` of the
covariant sphere-constrained Skyrme Euler–Lagrange equations on the even polyspherical patch
`d = 2 * N` (`1 ≤ N`, `1 ≤ n ≤ 2 * N`). -/
theorem covariantProjectedEL_hedgehogEven_succ_combo {N n : ℕ} (hN : 1 ≤ N)
    (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N) (γ₀ α : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀)))
    (b : Fin (2 * N)) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    let μ₀ := Geometry.Polyspherical.polysphericalCosineEven N θ₀ i₀
    let nVec := hedgehogUnitVecEven N w θ₀ φ₀
    let H_polar : ℝ := if hN2 : 2 ≤ N then skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)))
      ⟨1, by omega⟩ ⟨1, by omega⟩ else 0
    let H_azim : Fin N → ℝ := fun j ↦ skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)))
      ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩
    Real.sin (ξ r₀) * covariantProjectedEL (2 * N) n γ₀ α W
        (hedgehogChartEven N hN ξ w φ₀) x₀ b.succ +
      Real.cos (ξ r₀) * nVec b * covariantProjectedEL (2 * N) n γ₀ α W
        (hedgehogChartEven N hN ξ w φ₀) x₀ 0 =
      α * ((Real.sin (ξ r₀) / r₀) ^ 2 * nVec b *
        ((if 2 ≤ N then (1 / μ₀ ^ 2 - (N : ℝ)) * H_polar else 0) -
          ((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀ + ∑ j : Fin N, (w j : ℝ) ^ 2 * H_azim j)) := by
  intro u₀ x₀ i₀ μ₀ nVec H_polar H_azim
  obtain ⟨hu0, huθ, huφ⟩ := evenPack_coords hN r₀ θ₀ φ₀
  have hu0' : u₀ ⟨0, by omega⟩ = r₀ := hu0
  have hθ_eq : (fun a : Fin (N - 1) ↦ u₀ ⟨a.val + 1, by omega⟩) = θ₀ := funext huθ
  have hφ_eq : (fun i : Fin N ↦ u₀ ⟨i.val + N, by omega⟩) = φ₀ := funext huφ
  obtain ⟨hx₀_mem, hx₀_inv⟩ := evenChart_evenCoordMap hN (φ₀ := φ₀) hr₀ hθ₀
  have hinv_nhds : ∀ᶠ y in 𝓝 x₀, evenCoordMap N hN (evenChart N φ₀ y) = y := by
    filter_upwards [(isOpen_evenChartDomain N φ₀).mem_nhds hx₀_mem] with y hy
    exact evenCoordMap_evenChart hN φ₀ hy
  have hΨ_nhds : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 (evenChart N φ₀) y := by
    filter_upwards [(isOpen_evenChartDomain N φ₀).mem_nhds hx₀_mem] with y hy
    exact contDiffAt_evenChart hN φ₀ hy 2
  have hnhds := even_patch_nhds_props hN (hu0' ▸ hr₀) (fun a ↦ (huθ a).symm ▸ hθ₀ a) (hu0' ▸ hξ)
  have hF_nhds : ∀ᶠ v in 𝓝 u₀, ContDiffAt ℝ 2 (hedgehogEvenParam N hN ξ w) v :=
    hnhds.mono fun _ ⟨_, _, _, hvξ⟩ ↦ contDiffAt_hedgehogEvenParam hN w hvξ
  have hg_pos := evenMetricG_pos_nhds hN hnhds
  have hbr := covariantProjectedEL_chart_bridge (d := 2 * N) (n := n) hn1
    (Φ := evenCoordMap N hN) (Ψ := evenChart N φ₀) (F := hedgehogEvenParam N hN ξ w)
    (g := evenMetricG N hN) W γ₀ α (x₀ := x₀) hinv_nhds
    (((contDiff_evenCoordMap N hN).of_le (by simp)).contDiffAt) hΨ_nhds (hx₀_inv ▸ hF_nhds)
    (hedgehogEvenParam_norm_sq hN ξ w)
    (Filter.Eventually.of_forall fun v ↦ transpose_mul_coordTangentMatrix_evenCoordMap hN v)
    (hx₀_inv ▸ hg_pos) b.succ
  dsimp only at hbr; rw [hx₀_inv] at hbr
  let H0 : ℝ → ℝ := fun r ↦ skyrmeCofactorH n (2 * N)
    (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)))
    ⟨0, by omega⟩ ⟨0, by omega⟩
  let lam₀ := hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
  have hdiv_full : (Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN u₀ l))⁻¹ *
      ∑ k : Fin (2 * N), fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), evenMetricG N hN v l) *
        evenFluxV N n hN ξ w b.succ v k) u₀ (EuclideanSpace.single k 1) =
      (1 / r₀ ^ (2 * N - 1)) * nVec b *
          deriv (fun t : ℝ ↦ Real.cos (ξ t) * (t ^ (2 * N - 1) * deriv ξ t * H0 t)) r₀ +
        (if 2 ≤ N then (Real.sin (ξ r₀) / r₀ ^ 2) * nVec b *
            (1 / μ₀ ^ 2 - (2 * (N : ℝ) - 1)) * H_polar else 0) -
        (Real.sin (ξ r₀) / r₀ ^ 2) * nVec b * ((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀ := by
    have hu_eq : u₀ = evenPack N r₀ θ₀ φ₀ := rfl
    rw [Finset.mul_sum, sum_even_split hN, hu_eq]
    simp_rw [even_div_rad hN w θ₀ φ₀ hr₀ hθ₀ hξ b,
      even_div_polar hN hn1 hnd w θ₀ φ₀ hr₀ hθ₀ hξ b,
      even_div_azim hN w θ₀ φ₀ hr₀ hθ₀ hξ b]
    have hpol_tot : (∑ a : Fin (N - 1), if 2 ≤ N then (Real.sin (ξ r₀) / r₀ ^ 2) *
          (if b.val % 2 = 0 then Real.cos ((w i₀ : ℝ) * φ₀ i₀)
           else Real.sin ((w i₀ : ℝ) * φ₀ i₀)) * H_polar *
          ((∏ c : Fin (N - 1) with c.val < a.val, Real.sin (θ₀ c) ^ 2)⁻¹ *
            (Real.cos (θ₀ a) * Real.sin (θ₀ a) ^ (2 * (N - 1) - 2 * a.val - 1))⁻¹ *
            deriv (fun t ↦ (Real.cos t * Real.sin t ^ (2 * (N - 1) - 2 * a.val - 1)) *
              deriv (fun s ↦ hypersphericalDirection (N - 1) (Function.update θ₀ a s)
                ⟨i₀.val, by omega⟩) t) (θ₀ a)) else 0) =
        if 2 ≤ N then (Real.sin (ξ r₀) / r₀ ^ 2) * nVec b *
          (1 / μ₀ ^ 2 - (2 * (N : ℝ) - 1)) * H_polar else 0 := by
      by_cases hN2 : 2 ≤ N
      · simp only [hN2, ↓reduceIte, ← Finset.mul_sum]
        have hlap := polysphericalPolarLaplacian_even hN θ₀
          (fun a ↦ (Real.sin_pos_of_pos_of_lt_pi (hθ₀ a).1
            (by linarith [(hθ₀ a).2, Real.pi_pos])).ne')
          (fun a ↦ (Real.cos_pos_of_mem_Ioo
            ⟨by linarith [(hθ₀ a).1, Real.pi_pos], (hθ₀ a).2⟩).ne') i₀
        have hμ_eq : hypersphericalDirection (N - 1) θ₀ ⟨i₀.val, by omega⟩ = μ₀ := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
          subst hm; simp [μ₀, polysphericalCosineEven_succ]
        rw [hlap, hμ_eq, hedgehogUnitVecEven_apply_eq w θ₀ φ₀ b]; ring
      · simp only [hN2, ↓reduceIte]
        exact Finset.sum_eq_zero fun (a : Fin (N - 1)) _ ↦ absurd a.isLt (by omega)
    rw [hpol_tot, show (∑ j : Fin N, if j = i₀ then -((Real.sin (ξ r₀) / r₀ ^ 2) * nVec b *
          ((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀) else 0) =
        -((Real.sin (ξ r₀) / r₀ ^ 2) * nVec b * ((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀) by
      simp [Finset.sum_ite_eq']]; ring
  have hHD_eq : (∑ k : Fin (2 * N), ∑ m : Fin (2 * N),
      skyrmeCofactorH n (2 * N) (evenStrainD N hN ξ w u₀) m k *
        evenStrainD N hN ξ w u₀ m k) =
      deriv ξ r₀ ^ 2 * H0 r₀ + (Real.sin (ξ r₀) / r₀) ^ 2 *
        ((if 2 ≤ N then ((N : ℝ) - 1) * H_polar else 0) +
          ∑ j : Fin N, (w j : ℝ) ^ 2 * H_azim j) := by
    have hu₀D : evenStrainD N hN ξ w u₀ = Matrix.diagonal lam₀ := by
      have hD0 := (evenStrainD_nhds hN w hnhds).self_of_nhds; rw [hu0'] at hD0; exact hD0
    rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hu₀D, hm])
          (fun h ↦ (h (Finset.mem_univ k)).elim), hu₀D, Matrix.diagonal_apply_eq, mul_comm],
      sum_diag_skyrmeCofactorH hn1 hnd lam₀,
      even_HD_split hN hn1 hnd w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)]
  have hEL0 := covariantProjectedEL_hedgehogEven_zero hN hn1 hnd γ₀ α W ξ w φ₀ hr₀ hθ₀ hξ hW
  dsimp only at hEL0
  have hFb : hedgehogEvenParam N hN ξ w u₀ b.succ = Real.sin (ξ r₀) * nVec b := by
    rw [hedgehogEvenParam_apply_succ, hu0', hθ_eq, hφ_eq]
  have hF0 : hedgehogEvenParam N hN ξ w u₀ 0 = Real.cos (ξ r₀) := by
    rw [hedgehogEvenParam_apply_zero, hu0']
  have hpot_b : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ W (z 0))
        (hedgehogEvenParam N hN ξ w u₀) (EuclideanSpace.single b.succ 1) -
      hedgehogEvenParam N hN ξ w u₀ b.succ * ∑ a : Fin (2 * N + 1),
        hedgehogEvenParam N hN ξ w u₀ a *
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ W (z 0))
            (hedgehogEvenParam N hN ξ w u₀) (EuclideanSpace.single a 1) =
      -(deriv W (Real.cos (ξ r₀)) * Real.sin (ξ r₀) * Real.cos (ξ r₀) * nVec b) := by
    rw [radialPotential_fderiv_apply W (hF0 ▸ hW) b.succ,
      ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero b h).elim),
      radialPotential_projection_sum W (hF0 ▸ hW), hFb, hF0]; ring
  let Q : ℝ → ℝ := fun t ↦ t ^ (2 * N - 1) * deriv ξ t * H0 t
  have hQ_diff : DifferentiableAt ℝ Q r₀ := by
    have hdξ : DifferentiableAt ℝ (deriv ξ) r₀ := by
      rw [show deriv ξ = fun t : ℝ ↦ fderiv ℝ ξ t 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact ((hξ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)
    exact ((differentiableAt_id.pow (2 * N - 1)).mul hdξ).mul
      (differentiableAt_H0 hN hn1 hnd w hr₀ hξ)
  have hξ_d := (hξ.differentiableAt (by decide)).hasDerivAt
  have hQ_sin : deriv (fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t * H0 t) r₀ =
      (Real.cos (ξ r₀) * deriv ξ r₀) * Q r₀ + Real.sin (ξ r₀) * deriv Q r₀ := by
    have hs : HasDerivAt (fun t ↦ Real.sin (ξ t)) (Real.cos (ξ r₀) * deriv ξ r₀) r₀ :=
      ((Real.hasDerivAt_sin (ξ r₀)).comp r₀ hξ_d).congr_deriv (by ring)
    rw [show (fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t * H0 t) =
        fun t ↦ Real.sin (ξ t) * Q t from funext fun t ↦ by dsimp only [Q]; ring,
      (hs.fun_mul hQ_diff.hasDerivAt).deriv]
  have hQ_cos : deriv (fun t : ℝ ↦ Real.cos (ξ t) * (t ^ (2 * N - 1) * deriv ξ t * H0 t)) r₀ =
      (-Real.sin (ξ r₀) * deriv ξ r₀) * Q r₀ + Real.cos (ξ r₀) * deriv Q r₀ := by
    have hc : HasDerivAt (fun t ↦ Real.cos (ξ t)) (-Real.sin (ξ r₀) * deriv ξ r₀) r₀ :=
      ((Real.hasDerivAt_cos (ξ r₀)).comp r₀ hξ_d).congr_deriv (by ring)
    exact (hc.fun_mul hQ_diff.hasDerivAt).deriv
  have hchart : hedgehogChartEven N hN ξ w φ₀ = hedgehogEvenParam N hN ξ w ∘ evenChart N φ₀ :=
    funext (hedgehogChartEven_def N hN ξ w φ₀)
  dsimp only [evenFluxV, evenStrainD] at hdiv_full hHD_eq
  rw [hchart, hbr, ← hchart, hdiv_full, hpot_b, hFb, hHD_eq, hEL0,
    show Real.cos (ξ r₀) * (Nat.factorial n : ℝ) * (Nat.factorial (2 * N - n) : ℝ) *
      (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval lam₀ =
      Real.cos (ξ r₀) * ((Nat.factorial n : ℝ) * (Nat.factorial (2 * N - n) : ℝ) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval lam₀) by ring,
    even_HD_split hN hn1 hnd w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀), hQ_sin, hQ_cos]
  have hsincos := Real.sin_sq_add_cos_sq (ξ r₀)
  have hrad_cancel : Real.sin (ξ r₀) * ((1 / r₀ ^ (2 * N - 1)) * nVec b *
        ((-Real.sin (ξ r₀) * deriv ξ r₀) * Q r₀ + Real.cos (ξ r₀) * deriv Q r₀)) +
      Real.cos (ξ r₀) * nVec b * (-(1 / r₀ ^ (2 * N - 1)) *
        ((Real.cos (ξ r₀) * deriv ξ r₀) * Q r₀ + Real.sin (ξ r₀) * deriv Q r₀)) =
      -(nVec b * deriv ξ r₀ ^ 2 * H0 r₀) := by
    rw [show Real.sin (ξ r₀) * ((1 / r₀ ^ (2 * N - 1)) * nVec b *
          ((-Real.sin (ξ r₀) * deriv ξ r₀) * Q r₀ + Real.cos (ξ r₀) * deriv Q r₀)) +
        Real.cos (ξ r₀) * nVec b * (-(1 / r₀ ^ (2 * N - 1)) *
          ((Real.cos (ξ r₀) * deriv ξ r₀) * Q r₀ + Real.sin (ξ r₀) * deriv Q r₀)) =
        -((1 / r₀ ^ (2 * N - 1)) * nVec b * deriv ξ r₀ * Q r₀ *
          (Real.sin (ξ r₀) ^ 2 + Real.cos (ξ r₀) ^ 2)) by ring, hsincos]
    dsimp only [Q]; field_simp [pow_ne_zero (2 * N - 1) hr₀.ne']
  have hr_sq_eq : (Real.sin (ξ r₀) / r₀ ^ 2) * Real.sin (ξ r₀) = (Real.sin (ξ r₀) / r₀) ^ 2 := by
    rw [div_pow]; ring
  by_cases hN2 : 2 ≤ N
  · simp only [H_polar, hN2, ↓reduceIte, ↓reduceDIte]
    set H_p := skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)))
      ⟨1, by omega⟩ ⟨1, by omega⟩
    linear_combination α * hrad_cancel +
      α * nVec b * (deriv ξ r₀ ^ 2 * H0 r₀ + (Real.sin (ξ r₀) / r₀) ^ 2 *
        (((N : ℝ) - 1) * H_p + ∑ j : Fin N, (w j : ℝ) ^ 2 * H_azim j)) * hsincos +
      α * nVec b * ((1 / μ₀ ^ 2 - (2 * (N : ℝ) - 1)) * H_p -
        ((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀) * hr_sq_eq
  · simp only [hN2, ↓reduceIte]
    linear_combination α * hrad_cancel +
      α * nVec b * (deriv ξ r₀ ^ 2 * H0 r₀ + (Real.sin (ξ r₀) / r₀) ^ 2 *
        (0 + ∑ j : Fin N, (w j : ℝ) ^ 2 * H_azim j)) * hsincos +
      α * nVec b * (-(((w i₀ : ℝ) ^ 2 / μ₀ ^ 2) * H_azim i₀)) * hr_sq_eq

end EvenCovariantCombo

/-! ### 2. Second-Submodel Angular Cofactor Difference and Residual -/

section SecondSubmodelAngularResidual

private lemma esymm_eval_update_zero_eq_filter {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (g : α → ℝ) (b : α) :
    (MvPolynomial.esymm α ℝ k).eval (Function.update g b 0) =
      ∑ S ∈ ((Finset.univ : Finset α).powersetCard k).filter (fun S ↦ b ∉ S),
        ∏ i ∈ S, g i := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S ↦ b ∈ S),
    Finset.sum_eq_zero (fun S hS ↦ Finset.prod_eq_zero (Finset.mem_filter.mp hS).2
      (Function.update_self b 0 g)), zero_add]
  refine Finset.sum_congr rfl fun S hS ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  exact Function.update_of_ne (by rintro rfl; exact (Finset.mem_filter.mp hS).2 hi) 0 g

private lemma esymm_eval_update_zero_split {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (f : α → ℝ) (a b : α) (hab : a ≠ b) :
    (MvPolynomial.esymm α ℝ k).eval (Function.update f a 0) =
      (MvPolynomial.esymm α ℝ k).eval (Function.update (Function.update f a 0) b 0) +
        f b * (MvPolynomial.esymm α ℝ (k - 1)).eval
          (Function.update (Function.update f a 0) b 0) := by
  let g : α → ℝ := Function.update f a 0
  conv_lhs => simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S ↦ b ∈ S), add_comm,
    ← esymm_eval_update_zero_eq_filter k g b]
  congr 1; rw [esymm_eval_update_zero_eq_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ S.erase b) ?_ ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans
      (Finset.subset_univ _), by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩,
      Finset.notMem_erase b S⟩
  · intro S₁ hS₁ S₂ hS₂ h12
    rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, h12,
      Finset.insert_erase (Finset.mem_filter.mp hS₂).2]
  · intro T hT; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact ⟨insert b T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hT.2, hT.1.2]; omega⟩, Finset.mem_insert_self b T⟩,
      Finset.erase_insert hT.2⟩
  · intro S hS
    rw [← Finset.mul_prod_erase S _ (Finset.mem_filter.mp hS).2,
      Function.update_of_ne (Ne.symm hab) 0 f]

/-- Two-point elementary symmetric cofactor difference on the even hedgehog strain tensor
(`2 ≤ N`): `H_{11}(N, 2N) - w_j^2 H_{j+N, j+N}(N, 2N) = (N - 1)! N! (1 - w_j^2) e_{N-1}(lam')`
where `lam'` zeroes both `lam_1` and `lam_{j+N}`. -/
theorem skyrmeCofactorH_hedgehogEven_polar_sub_azim {N : ℕ} (hN : 2 ≤ N)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) (j : Fin N) :
    let lam := hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR
    skyrmeCofactorH N (2 * N) (Matrix.diagonal lam) ⟨1, by omega⟩ ⟨1, by omega⟩ -
      (w j : ℝ) ^ 2 * skyrmeCofactorH N (2 * N) (Matrix.diagonal lam)
        ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩ =
      (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * (1 - (w j : ℝ) ^ 2) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval
          (Function.update (Function.update lam ⟨1, by omega⟩ 0) ⟨j.val + N, by omega⟩ 0) := by
  intro lam
  have hne : (⟨1, by omega⟩ : Fin (2 * N)) ≠ ⟨j.val + N, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hpol : skyrmeCofactorH N (2 * N) (Matrix.diagonal lam) ⟨1, by omega⟩ ⟨1, by omega⟩ =
      (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval
          (Function.update lam ⟨1, by omega⟩ 0) := by
    rw [skyrmeCofactorH_diagonal (by omega) (by omega),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), show 2 * N - N = N by omega]
  have haz : skyrmeCofactorH N (2 * N) (Matrix.diagonal lam)
      ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩ =
      (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval
          (Function.update lam ⟨j.val + N, by omega⟩ 0) := by
    rw [skyrmeCofactorH_diagonal (by omega) (by omega),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), show 2 * N - N = N by omega]
  have hsp1 := esymm_eval_update_zero_split (by omega : 1 ≤ N - 1) lam
    ⟨1, by omega⟩ ⟨j.val + N, by omega⟩ hne
  have hsp2 := esymm_eval_update_zero_split (by omega : 1 ≤ N - 1) lam
    ⟨j.val + N, by omega⟩ ⟨1, by omega⟩ hne.symm
  rw [Function.update_comm hne.symm] at hsp2
  dsimp only [lam] at hpol haz hsp1 hsp2 ⊢
  rw [hpol, haz, hsp1, hsp2, evenLam_polar w xiDeriv sinDivR ⟨0, by omega⟩,
    evenLam_azim w xiDeriv sinDivR j]; ring

/-- Angular residual in the `b.succ` covariant Euler–Lagrange equation of the second BPS Skyrme
submodel in even dimension `d = 2 * N` (`0` for `N = 1` or unit-square winding `w_j^2 = 1`). -/
noncomputable def secondSubmodelAngularResidual (N : ℕ) (w : Fin N → ℤ)
    (θ₀ : Fin (N - 1) → ℝ) (ξ : ℝ → ℝ) (r₀ : ℝ) (i₀ : Fin N) : ℝ :=
  if hN : 2 ≤ N then
    let lam := hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
    (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
      (((1 - (w i₀ : ℝ) ^ 2) / Geometry.Polyspherical.polysphericalCosineEven N θ₀ i₀ ^ 2) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval
          (Function.update (Function.update lam ⟨1, by omega⟩ 0) ⟨i₀.val + N, by omega⟩ 0) -
        ∑ j : Fin N, (1 - (w j : ℝ) ^ 2) * (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval
          (Function.update (Function.update lam ⟨1, by omega⟩ 0) ⟨j.val + N, by omega⟩ 0))
  else 0

/-- Definitional unfolding of `secondSubmodelAngularResidual`. -/
theorem secondSubmodelAngularResidual_def (N : ℕ) (w : Fin N → ℤ)
    (θ₀ : Fin (N - 1) → ℝ) (ξ : ℝ → ℝ) (r₀ : ℝ) (i₀ : Fin N) :
    secondSubmodelAngularResidual N w θ₀ ξ r₀ i₀ =
      if hN : 2 ≤ N then
        (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
          (((1 - (w i₀ : ℝ) ^ 2) /
              Geometry.Polyspherical.polysphericalCosineEven N θ₀ i₀ ^ 2) *
            (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval (Function.update (Function.update
              (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀))
              ⟨1, by omega⟩ 0) ⟨i₀.val + N, by omega⟩ 0) -
            ∑ j : Fin N, (1 - (w j : ℝ) ^ 2) *
              (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval (Function.update (Function.update
                (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀))
                ⟨1, by omega⟩ 0) ⟨j.val + N, by omega⟩ 0))
      else 0 := by rfl

/-- Evaluation formula for `secondSubmodelAngularResidual`. -/
@[simp]
theorem secondSubmodelAngularResidual_apply (N : ℕ) (w : Fin N → ℤ)
    (θ₀ : Fin (N - 1) → ℝ) (ξ : ℝ → ℝ) (r₀ : ℝ) (i₀ : Fin N) :
    secondSubmodelAngularResidual N w θ₀ ξ r₀ i₀ =
      if hN : 2 ≤ N then
        (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
          (((1 - (w i₀ : ℝ) ^ 2) /
              Geometry.Polyspherical.polysphericalCosineEven N θ₀ i₀ ^ 2) *
            (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval (Function.update (Function.update
              (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀))
              ⟨1, by omega⟩ 0) ⟨i₀.val + N, by omega⟩ 0) -
            ∑ j : Fin N, (1 - (w j : ℝ) ^ 2) *
              (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval (Function.update (Function.update
                (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀))
                ⟨1, by omega⟩ 0) ⟨j.val + N, by omega⟩ 0))
      else 0 := by rfl

/-- Vanishing of `secondSubmodelAngularResidual` for `N = 1` or unit-square windings
`w_j^2 = 1`. -/
theorem secondSubmodelAngularResidual_eq_zero_of {N : ℕ} {w : Fin N → ℤ}
    (hN1 : N = 1 ∨ ∀ j : Fin N, w j ^ 2 = 1) (θ₀ : Fin (N - 1) → ℝ)
    (ξ : ℝ → ℝ) (r₀ : ℝ) (i₀ : Fin N) :
    secondSubmodelAngularResidual N w θ₀ ξ r₀ i₀ = 0 := by
  rw [secondSubmodelAngularResidual_def]
  rcases hN1 with rfl | hw
  · simp
  · by_cases hN2 : 2 ≤ N
    · have h0 : ∀ j : Fin N, (1 - (w j : ℝ) ^ 2) = 0 := fun j ↦ by
        have := hw j; exact_mod_cast (by omega : (1 : ℤ) - w j ^ 2 = 0)
      simp [hN2, h0]
    · simp [hN2]

/-- Explicit four-dimensional (`N = 2`, `d = 4`) evaluation of
`secondSubmodelAngularResidual`. -/
theorem secondSubmodelAngularResidual_dimFour_eq (w : Fin 2 → ℤ) (θ₀ : Fin 1 → ℝ)
    (ξ : ℝ → ℝ) (r₀ : ℝ) (i₀ : Fin 2) :
    secondSubmodelAngularResidual 2 w θ₀ ξ r₀ i₀ =
      2 * (((1 - (w i₀ : ℝ) ^ 2) /
          Geometry.Polyspherical.polysphericalCosineEven 2 θ₀ i₀ ^ 2) *
          (deriv ξ r₀ ^ 2 + (Real.sin (ξ r₀) / r₀) ^ 2 * (w ⟨1 - i₀.val, by omega⟩ : ℝ) ^ 2) -
        ((1 - (w 0 : ℝ) ^ 2) * (deriv ξ r₀ ^ 2 + (Real.sin (ξ r₀) / r₀) ^ 2 * (w 1 : ℝ) ^ 2) +
          (1 - (w 1 : ℝ) ^ 2) *
            (deriv ξ r₀ ^ 2 + (Real.sin (ξ r₀) / r₀) ^ 2 * (w 0 : ℝ) ^ 2))) := by
  have heval : ∀ j : Fin 2, (MvPolynomial.esymm (Fin 4) ℝ 1).eval
      (Function.update (Function.update
        (hedgehogStrainEigenvaluesEven 2 w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀))
        ⟨1, by omega⟩ 0) ⟨j.val + 2, by omega⟩ 0) =
      deriv ξ r₀ ^ 2 + (Real.sin (ξ r₀) / r₀) ^ 2 * (w ⟨1 - j.val, by omega⟩ : ℝ) ^ 2 := by
    intro j; rw [MvPolynomial.esymm_one, map_sum]
    simp only [MvPolynomial.eval_X, Fin.sum_univ_four]
    rcases j with ⟨_ | _ | k, hk⟩ <;> first
      | omega | (simp [hedgehogStrainEigenvaluesEven_apply, Fin.ext_iff]; ring)
  rw [secondSubmodelAngularResidual_def]
  simp only [show (2 : ℕ) ≤ 2 by omega, ↓reduceDIte, show (2 : ℕ) - 1 = 1 by rfl, heval,
    Fin.sum_univ_two, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_two, one_mul]
  rfl

end SecondSubmodelAngularResidual

/-! ### 3. First Submodel Reduction in Even Dimension -/

section FirstSubmodelEven

private lemma prod_even_split {N : ℕ} (hN : 1 ≤ N) (F : Fin (2 * N) → ℝ) :
    (∏ k : Fin (2 * N), F k) = F ⟨0, by omega⟩ *
      (∏ a : Fin (N - 1), F ⟨a.val + 1, by omega⟩) *
      (∏ j : Fin N, F ⟨j.val + N, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Fintype.prod_equiv (finCongr (by omega) : Fin (2 * (m + 1)) ≃ Fin ((m + 1) + (m + 1)))
      F (fun k ↦ F ⟨k.val, by omega⟩) fun _ ↦ rfl, Fin.prod_univ_add, Fin.prod_univ_succ]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ congrArg F (Fin.ext (by dsimp [Fin.natAdd]; omega))

private lemma esymm_fin_eval_self' (m : ℕ) (x : Fin m → ℝ) :
    (MvPolynomial.esymm (Fin m) ℝ m).eval x = ∏ k : Fin m, x k := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    congrArg (∑ t ∈ ·, ∏ k ∈ t, x k) (Finset.powersetCard_self (Finset.univ : Finset (Fin m)))
    |>.trans (Finset.sum_singleton _ _)

private lemma skyrmeCofactorH_top_diag {m : ℕ} (hm : 1 ≤ m) (lam : Fin m → ℝ) (k : Fin m) :
    skyrmeCofactorH m m (Matrix.diagonal lam) k k =
      (Nat.factorial (m - 1) : ℝ) * ∏ j : Fin m, Function.update lam k 1 j := by
  rw [skyrmeCofactorH_diagonal hm le_rfl, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, esymm_pred_update_zero,
    ← Finset.mul_prod_erase Finset.univ (Function.update lam k 1) (Finset.mem_univ k),
    Function.update_self, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦
    (Function.update_of_ne (Finset.mem_erase.mp hj).1 1 lam).symm)

private lemma prod_even_polar_of_ne {N : ℕ} (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    {k : Fin (2 * N)} (hk : ∀ a : Fin (N - 1),
      (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin (2 * N)) ≠ k) :
    (∏ a : Fin (N - 1), Function.update (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) k 1
      ⟨a.val + 1, by have := a.isLt; omega⟩) = sinDivR ^ (2 * (N - 1)) := by
  have ht : ∀ a : Fin (N - 1), Function.update (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR)
      k 1 ⟨a.val + 1, by have := a.isLt; omega⟩ = sinDivR ^ 2 := fun a ↦ by
    rw [Function.update_of_ne (hk a), evenLam_polar]
  simp_rw [ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma prod_even_azim_of_ne {N : ℕ} (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    {k : Fin (2 * N)} (hk : ∀ j : Fin N, (⟨j.val + N, by omega⟩ : Fin (2 * N)) ≠ k) :
    (∏ j : Fin N, Function.update (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) k 1
      ⟨j.val + N, by omega⟩) = (∏ j : Fin N, (w j : ℝ) ^ 2) * sinDivR ^ (2 * N) := by
  have ht : ∀ j : Fin N, Function.update (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR)
      k 1 ⟨j.val + N, by omega⟩ = (w j : ℝ) ^ 2 * sinDivR ^ 2 := fun j ↦ by
    rw [Function.update_of_ne (hk j), evenLam_azim]
  simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]

private lemma skyrmeCofactorH_hedgehogEven_top_zero {N : ℕ} (hN : 1 ≤ N)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    skyrmeCofactorH (2 * N) (2 * N)
        (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR))
        ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (Nat.factorial (2 * N - 1) : ℝ) * (∏ j : Fin N, (w j : ℝ)) ^ 2 *
        sinDivR ^ (2 * (2 * N - 1)) := by
  rw [skyrmeCofactorH_top_diag (by omega), prod_even_split hN, Function.update_self, one_mul,
    prod_even_polar_of_ne _ _ _ (fun a ↦ Fin.ne_of_val_ne (by dsimp; omega)),
    prod_even_azim_of_ne _ _ _ (fun j ↦ Fin.ne_of_val_ne (by dsimp; omega)), Finset.prod_pow,
    show sinDivR ^ (2 * (N - 1)) * ((∏ j : Fin N, (w j : ℝ)) ^ 2 * sinDivR ^ (2 * N)) =
        (∏ j : Fin N, (w j : ℝ)) ^ 2 * sinDivR ^ (2 * (2 * N - 1)) by
      rw [mul_left_comm, ← pow_add, show 2 * (N - 1) + 2 * N = 2 * (2 * N - 1) by omega]]
  ring

private lemma skyrmeCofactorH_hedgehogEven_top_polar_eq_azim {N : ℕ} (hN : 2 ≤ N)
    (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) (j : Fin N) :
    let lam := hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR
    (w j : ℝ) ^ 2 * skyrmeCofactorH (2 * N) (2 * N) (Matrix.diagonal lam)
        ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩ =
      skyrmeCofactorH (2 * N) (2 * N) (Matrix.diagonal lam) ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  intro lam
  rw [skyrmeCofactorH_top_diag (by omega), skyrmeCofactorH_top_diag (by omega),
    prod_even_split (by omega : 1 ≤ N), prod_even_split (by omega : 1 ≤ N)]
  have h0_upd : ∀ k : Fin (2 * N), k ≠ ⟨0, by omega⟩ →
      Function.update lam k 1 ⟨0, by omega⟩ = xiDeriv ^ 2 := fun k hk ↦ by
    rw [Function.update_of_ne hk.symm]; simp [lam, hedgehogStrainEigenvaluesEven_apply]
  have hp_pol : (∏ a : Fin (N - 1), Function.update lam ⟨1, by omega⟩ 1 ⟨a.val + 1, by omega⟩) =
      sinDivR ^ (2 * (N - 2)) := by
    let a0 : Fin (N - 1) := ⟨0, by omega⟩
    have hrest : (∏ a ∈ Finset.univ.erase a0,
        Function.update lam ⟨1, by omega⟩ 1 ⟨a.val + 1, by omega⟩) =
        ∏ _a ∈ Finset.univ.erase a0, sinDivR ^ 2 := Finset.prod_congr rfl fun a ha ↦ by
      have ha0 : a.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; exact evenLam_polar w _ _ a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0),
      show Function.update lam ⟨1, by omega⟩ 1 ⟨a0.val + 1, by omega⟩ = 1 from
        Function.update_self _ _ _, one_mul, hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      show N - 1 - 1 = N - 2 by omega, ← pow_mul]
  have ha_az : (∏ m : Fin N, Function.update lam ⟨j.val + N, by omega⟩ 1 ⟨m.val + N, by omega⟩) =
      (∏ m ∈ Finset.univ.erase j, (w m : ℝ) ^ 2) * sinDivR ^ (2 * (N - 1)) := by
    have hrest : (∏ m ∈ Finset.univ.erase j,
        Function.update lam ⟨j.val + N, by omega⟩ 1 ⟨m.val + N, by omega⟩) =
        ∏ m ∈ Finset.univ.erase j, (w m : ℝ) ^ 2 * sinDivR ^ 2 :=
      Finset.prod_congr rfl fun m hm ↦ by
        have hmj : m.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; exact evenLam_azim w _ _ m
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, one_mul,
      hrest, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, ← pow_mul]
  dsimp only [lam] at hp_pol ha_az ⊢
  rw [h0_upd ⟨j.val + N, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)),
    h0_upd ⟨1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)),
    prod_even_polar_of_ne w xiDeriv sinDivR (fun a ↦ Fin.ne_of_val_ne (by dsimp; omega)), hp_pol,
    ha_az, prod_even_azim_of_ne w xiDeriv sinDivR (fun m ↦ Fin.ne_of_val_ne (by dsimp; omega))]
  have hw_prod : (w j : ℝ) ^ 2 * (∏ m ∈ Finset.univ.erase j, (w m : ℝ) ^ 2) =
      ∏ m : Fin N, (w m : ℝ) ^ 2 :=
    Finset.mul_prod_erase Finset.univ (fun m ↦ (w m : ℝ) ^ 2) (Finset.mem_univ j)
  have hs_pow : sinDivR ^ (2 * (N - 1)) * sinDivR ^ (2 * (N - 1)) =
      sinDivR ^ (2 * (N - 2)) * sinDivR ^ (2 * N) := by
    rw [← pow_add, ← pow_add, show 2 * (N - 1) + 2 * (N - 1) = 2 * (N - 2) + 2 * N by omega]
  linear_combination (Nat.factorial (2 * N - 1) : ℝ) * xiDeriv ^ 2 *
      (sinDivR ^ (2 * (N - 1)) * sinDivR ^ (2 * (N - 1))) * hw_prod +
    (Nat.factorial (2 * N - 1) : ℝ) * xiDeriv ^ 2 * (∏ m : Fin N, (w m : ℝ) ^ 2) * hs_pow

/-- The `c = 0` covariant Euler–Lagrange equation of the first BPS Skyrme submodel (`n = 2 * N`,
`α = 2 * γd / (2 * N - 1)!`) on the even polyspherical patch equals `firstSubmodelRadialEL`. -/
theorem covariantProjectedEL_firstSubmodel_even_zero {N : ℕ} (hN : 1 ≤ N)
    (γ₀ γd : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀))) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    covariantProjectedEL (2 * N) (2 * N) γ₀ (2 * γd / (Nat.factorial (2 * N - 1) : ℝ)) W
        (hedgehogChartEven N hN ξ w φ₀) x₀ 0 =
      firstSubmodelRadialEL (2 * N) (∏ j : Fin N, (w j : ℝ)) γ₀ γd
        (fun θ ↦ W (Real.cos θ)) ξ r₀ := by
  intro u₀ x₀
  rw [covariantProjectedEL_hedgehogEven_zero hN (by omega) le_rfl γ₀ _ W ξ w φ₀ hr₀ hθ₀ hξ hW]
  simp only [skyrmeCofactorH_hedgehogEven_top_zero hN]
  have hes : (MvPolynomial.esymm (Fin (2 * N)) ℝ (2 * N)).eval
      (hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)) =
      (∏ j : Fin N, (w j : ℝ)) ^ 2 * (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N - 1)) *
        deriv ξ r₀ ^ 2 := by
    rw [esymm_fin_eval_self', prod_even_split hN]
    have h0 : hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
        ⟨0, by omega⟩ = deriv ξ r₀ ^ 2 := by simp [hedgehogStrainEigenvaluesEven_apply]
    have hp1 : (∏ a : Fin (N - 1), hedgehogStrainEigenvaluesEven N w (deriv ξ r₀)
        (Real.sin (ξ r₀) / r₀) ⟨a.val + 1, by omega⟩) =
        (Real.sin (ξ r₀) / r₀) ^ (2 * (N - 1)) := by
      simp_rw [evenLam_polar, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hp2 : (∏ j : Fin N, hedgehogStrainEigenvaluesEven N w (deriv ξ r₀)
        (Real.sin (ξ r₀) / r₀) ⟨j.val + N, by omega⟩) =
        (∏ j : Fin N, (w j : ℝ)) ^ 2 * (Real.sin (ξ r₀) / r₀) ^ (2 * N) := by
      simp_rw [evenLam_azim, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, Finset.prod_pow]
    rw [h0, hp1, hp2, show (Real.sin (ξ r₀) / r₀) ^ (2 * (2 * N - 1)) =
        (Real.sin (ξ r₀) / r₀) ^ (2 * (N - 1)) * (Real.sin (ξ r₀) / r₀) ^ (2 * N) by
      rw [← pow_add, show 2 * (N - 1) + 2 * N = 2 * (2 * N - 1) by omega]]
    ring
  have hW_deriv : deriv (fun θ ↦ W (Real.cos θ)) (ξ r₀) =
      deriv W (Real.cos (ξ r₀)) * -Real.sin (ξ r₀) :=
    (hW.hasDerivAt.comp (ξ r₀) (Real.hasDerivAt_cos (ξ r₀))).deriv
  rw [hes, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
    firstSubmodelRadialEL_def, hW_deriv]
  ring

/-- Angular `b.succ` covariant Euler–Lagrange combination for the first BPS Skyrme submodel
(`n = 2 * N`, `α = 2 * γd / (2 * N - 1)!`) on the even polyspherical patch:
`sin(ξ r₀) * EL_{b.succ} + cos(ξ r₀) * n_b * firstSubmodelRadialEL = 0`. -/
theorem covariantProjectedEL_firstSubmodel_even_succ {N : ℕ} (hN : 1 ≤ N)
    (γ₀ γd : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀)))
    (b : Fin (2 * N)) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    let nVec := hedgehogUnitVecEven N w θ₀ φ₀
    Real.sin (ξ r₀) * covariantProjectedEL (2 * N) (2 * N) γ₀
        (2 * γd / (Nat.factorial (2 * N - 1) : ℝ)) W (hedgehogChartEven N hN ξ w φ₀) x₀ b.succ +
      Real.cos (ξ r₀) * nVec b *
        firstSubmodelRadialEL (2 * N) (∏ j : Fin N, (w j : ℝ)) γ₀ γd
          (fun θ ↦ W (Real.cos θ)) ξ r₀ = 0 := by
  intro u₀ x₀ nVec
  rw [← covariantProjectedEL_firstSubmodel_even_zero hN γ₀ γd W ξ w φ₀ hr₀ hθ₀ hξ hW,
    covariantProjectedEL_hedgehogEven_succ_combo hN (by omega) le_rfl γ₀ _ W ξ w φ₀ hr₀ hθ₀
      hξ hW b]
  dsimp only
  set i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
  set μ₀ := Geometry.Polyspherical.polysphericalCosineEven N θ₀ i₀
  set lam₀ := hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
  by_cases hN2 : 2 ≤ N
  · simp only [hN2, ↓reduceDIte, ↓reduceIte]
    set H_pol := skyrmeCofactorH (2 * N) (2 * N) (Matrix.diagonal lam₀) ⟨1, by omega⟩ ⟨1, by omega⟩
    have h_az := skyrmeCofactorH_hedgehogEven_top_polar_eq_azim hN2 w
      (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
    have hsum : (∑ j : Fin N, (w j : ℝ) ^ 2 * skyrmeCofactorH (2 * N) (2 * N)
        (Matrix.diagonal lam₀) ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩) = (N : ℝ) * H_pol := by
      rw [Finset.sum_congr rfl fun j _ ↦ h_az j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, show (w i₀ : ℝ) ^ 2 / μ₀ ^ 2 * skyrmeCofactorH (2 * N) (2 * N)
        (Matrix.diagonal lam₀) ⟨i₀.val + N, by omega⟩ ⟨i₀.val + N, by omega⟩ =
        (1 / μ₀ ^ 2) * ((w i₀ : ℝ) ^ 2 * skyrmeCofactorH (2 * N) (2 * N)
          (Matrix.diagonal lam₀) ⟨i₀.val + N, by omega⟩ ⟨i₀.val + N, by omega⟩) by ring,
      h_az i₀]
    ring
  · have hN1 : N = 1 := by omega
    subst hN1
    have hb0 : b.val / 2 = 0 := by omega
    have hfin : ∀ h, (⟨b.val / 2, h⟩ : Fin 1) = 0 := fun _ ↦ Fin.eq_zero _
    have hμ1 : μ₀ = 1 := by
      dsimp only [μ₀, i₀]
      rw [hfin, polysphericalCosineEven_succ 0 θ₀ 0, hypersphericalDirection_zero]
    rw [hμ1]; simp_rw [hfin, hb0]
    simp only [show ¬ 2 ≤ (1 : ℕ) by omega, ↓reduceIte, Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring

/-- Full equivalence between all `2 * N + 1` Cartesian covariant Euler–Lagrange equations of the
first BPS Skyrme submodel on the regular even polyspherical patch and the single radial equation
`firstSubmodelRadialEL = 0`, assuming `sin(ξ r₀) ≠ 0`. -/
theorem covariantProjectedEL_firstSubmodel_even_iff {N : ℕ} (hN : 1 ≤ N)
    (γ₀ γd : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀)))
    (hsin : Real.sin (ξ r₀) ≠ 0) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    (∀ c : Fin (2 * N + 1), covariantProjectedEL (2 * N) (2 * N) γ₀
        (2 * γd / (Nat.factorial (2 * N - 1) : ℝ)) W
        (hedgehogChartEven N hN ξ w φ₀) x₀ c = 0) ↔
      firstSubmodelRadialEL (2 * N) (∏ j : Fin N, (w j : ℝ)) γ₀ γd
        (fun θ ↦ W (Real.cos θ)) ξ r₀ = 0 := by
  intro u₀ x₀
  refine ⟨fun h ↦ ?_, fun hrad ↦ Fin.cases ?_ fun b ↦ ?_⟩
  · rw [← covariantProjectedEL_firstSubmodel_even_zero hN γ₀ γd W ξ w φ₀ hr₀ hθ₀ hξ hW]; exact h 0
  · rw [covariantProjectedEL_firstSubmodel_even_zero hN γ₀ γd W ξ w φ₀ hr₀ hθ₀ hξ hW]; exact hrad
  · have hs := covariantProjectedEL_firstSubmodel_even_succ hN γ₀ γd W ξ w φ₀ hr₀ hθ₀ hξ hW b
    dsimp only at hs; rw [hrad, mul_zero, add_zero, mul_eq_zero] at hs; exact hs.resolve_left hsin

end FirstSubmodelEven

/-! ### 4. Second Submodel Reduction in Even Dimension -/

section SecondSubmodelEven

/-- The `c = 0` covariant Euler–Lagrange equation of the second BPS Skyrme submodel (`n = N`,
`γ₀ = 0`, `W = 0`) on the even polyspherical patch equals `α * secondSubmodelRadialEL`. -/
theorem covariantProjectedEL_secondSubmodel_zero {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    covariantProjectedEL (2 * N) N 0 α (fun _ ↦ 0) (hedgehogChartEven N hN ξ w φ₀) x₀ 0 =
      α * secondSubmodelRadialEL N (windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)))
        (windingK (2 * N) N (w ∘ Fin.cast (by omega))) ξ r₀ := by
  intro u₀ x₀
  rw [covariantProjectedEL_hedgehogEven_zero hN hN (by omega) 0 α (fun _ ↦ 0) ξ w φ₀ hr₀ hθ₀ hξ
    (differentiableAt_const 0)]
  simp only [skyrmeCofactorH_hedgehogEven_zero_zero hN,
    esymm_hedgehogStrainEigenvaluesEven hN hN, show 2 * N - N = N by omega,
    show 2 * (N - 1) = 2 * N - 2 by omega, secondSubmodelRadialEL_def]
  rw [show (Real.sin (ξ r₀) / r₀) ^ (2 * N) =
      (Real.sin (ξ r₀) / r₀) ^ 2 * (Real.sin (ξ r₀) / r₀) ^ (2 * N - 2) by
      rw [← pow_add, show 2 + (2 * N - 2) = 2 * N by omega],
    show (fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * (Real.sin (ξ t) / t) ^ (2 * N - 2) *
          windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)))) =
      fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
          windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) * (Real.sin (ξ t) / t) ^ (2 * N - 2))
      from funext fun t ↦ by ring]
  ring

/-- Angular `b.succ` covariant Euler–Lagrange combination for the second BPS Skyrme submodel
(`n = N`, `γ₀ = 0`, `W = 0`) on the even polyspherical patch, isolated as
`α * (sin(ξ r₀) / r₀)^2 * n_b * secondSubmodelAngularResidual`. -/
theorem covariantProjectedEL_secondSubmodel_succ {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (b : Fin (2 * N)) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    let i₀ : Fin N := ⟨b.val / 2, Nat.div_lt_of_lt_mul b.isLt⟩
    let nVec := hedgehogUnitVecEven N w θ₀ φ₀
    Real.sin (ξ r₀) * covariantProjectedEL (2 * N) N 0 α (fun _ ↦ 0)
        (hedgehogChartEven N hN ξ w φ₀) x₀ b.succ +
      Real.cos (ξ r₀) * nVec b * covariantProjectedEL (2 * N) N 0 α (fun _ ↦ 0)
        (hedgehogChartEven N hN ξ w φ₀) x₀ 0 =
      α * ((Real.sin (ξ r₀) / r₀) ^ 2 * nVec b *
        secondSubmodelAngularResidual N w θ₀ ξ r₀ i₀) := by
  intro u₀ x₀ i₀ nVec
  rw [covariantProjectedEL_hedgehogEven_succ_combo hN hN (by omega) 0 α (fun _ ↦ 0) ξ w φ₀ hr₀ hθ₀
    hξ (differentiableAt_const 0) b]
  dsimp only; congr 2
  set lam₀ := hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
  set μ₀ := Geometry.Polyspherical.polysphericalCosineEven N θ₀ i₀
  by_cases hN2 : 2 ≤ N
  · rw [secondSubmodelAngularResidual_def]; simp only [hN2, ↓reduceDIte, ↓reduceIte]
    set H_pol := skyrmeCofactorH N (2 * N) (Matrix.diagonal lam₀) ⟨1, by omega⟩ ⟨1, by omega⟩
    let H_az : Fin N → ℝ := fun j ↦
      skyrmeCofactorH N (2 * N) (Matrix.diagonal lam₀) ⟨j.val + N, by omega⟩ ⟨j.val + N, by omega⟩
    have hdiff := skyrmeCofactorH_hedgehogEven_polar_sub_azim hN2 w (deriv ξ r₀)
      (Real.sin (ξ r₀) / r₀)
    rw [show (1 / μ₀ ^ 2 - (N : ℝ)) * H_pol - (w i₀ : ℝ) ^ 2 / μ₀ ^ 2 * H_az i₀ +
          ∑ j : Fin N, (w j : ℝ) ^ 2 * H_az j =
        (1 / μ₀ ^ 2) * (H_pol - (w i₀ : ℝ) ^ 2 * H_az i₀) -
          ∑ j : Fin N, (H_pol - (w j : ℝ) ^ 2 * H_az j) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring,
      hdiff i₀, Finset.sum_congr rfl fun j _ ↦ by rw [hdiff j, mul_assoc], ← Finset.mul_sum]
    ring
  · have hN1 : N = 1 := by omega
    subst hN1
    have hb0 : b.val / 2 = 0 := by omega
    have hfin : ∀ h, (⟨b.val / 2, h⟩ : Fin 1) = 0 := fun _ ↦ Fin.eq_zero _
    have hμ1 : μ₀ = 1 := by
      dsimp only [μ₀, i₀]
      rw [hfin, polysphericalCosineEven_succ 0 θ₀ 0, hypersphericalDirection_zero]
    rw [secondSubmodelAngularResidual_eq_zero_of (Or.inl rfl), hμ1]; simp_rw [hfin, hb0]
    simp only [show ¬ 2 ≤ (1 : ℕ) by omega, ↓reduceIte, Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring

/-- Full equivalence between all `2 * N + 1` Cartesian covariant Euler–Lagrange equations of the
second BPS Skyrme submodel (`n = N`, `γ₀ = 0`, `W = 0`) on the regular even polyspherical patch
and `secondSubmodelRadialEL = 0`, assuming `N = 1 ∨ ∀ j, w_j^2 = 1`, `sin(ξ r₀) ≠ 0`, and
`α ≠ 0`. -/
theorem covariantProjectedEL_secondSubmodel_iff {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hN1 : N = 1 ∨ ∀ j : Fin N, w j ^ 2 = 1)
    (hsin : Real.sin (ξ r₀) ≠ 0) (hα : α ≠ 0) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    (∀ c : Fin (2 * N + 1), covariantProjectedEL (2 * N) N 0 α (fun _ ↦ 0)
        (hedgehogChartEven N hN ξ w φ₀) x₀ c = 0) ↔
      secondSubmodelRadialEL N (windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)))
        (windingK (2 * N) N (w ∘ Fin.cast (by omega))) ξ r₀ = 0 := by
  intro u₀ x₀
  refine ⟨fun h ↦ ?_, fun hrad ↦ Fin.cases ?_ fun b ↦ ?_⟩
  · have h0 := h 0
    rw [covariantProjectedEL_secondSubmodel_zero hN α ξ w φ₀ hr₀ hθ₀ hξ, mul_eq_zero] at h0
    exact h0.resolve_left hα
  · rw [covariantProjectedEL_secondSubmodel_zero hN α ξ w φ₀ hr₀ hθ₀ hξ, hrad, mul_zero]
  · have hs := covariantProjectedEL_secondSubmodel_succ hN α ξ w φ₀ hr₀ hθ₀ hξ b
    dsimp only at hs; rw [covariantProjectedEL_secondSubmodel_zero hN α ξ w φ₀ hr₀ hθ₀ hξ, hrad,
      mul_zero, mul_zero, add_zero, secondSubmodelAngularResidual_eq_zero_of hN1, mul_zero,
      mul_zero, mul_eq_zero] at hs; exact hs.resolve_left hsin

end SecondSubmodelEven

end Papers.arxiv_2108_08694
