module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Stability.QuiverKing
public import Papers.arxiv_2110_06652.Biconnected
public import Papers.arxiv_2110_06652.CutsAndRCharge
public import Papers.arxiv_2110_06652.GenericPotential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Stable Quiver Representations, D-Term Currents, and Abelian Kempf–Ness Equivalence

This module formalizes the Higgs-branch self-stability parameter, Fayet–Iliopoulos D-term
equations, conserved Higgs currents, biconnected block decompositions, strong connectivity under
self-stability, positive arrow circulation, and the Abelian Kempf–Ness gauge equivalence from
Section 3.1 of Pierre Descombes and Boris Pioline, *On the existence of scaling multi-centered
black holes* (`arXiv:2110.06652v3`). All definitions and theorems in this
module are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.selfStabilityZeta`, `Papers.arxiv_2110_06652.arrowAdjoint`,
  `Papers.arxiv_2110_06652.arrowNormSq`, `Papers.arxiv_2110_06652.IsDTermSolution`,
  `Papers.arxiv_2110_06652.higgsCurrent`: attractor Fayet–Iliopoulos parameters, Hermitian
  adjoint and squared Hilbert–Schmidt norm on arrow maps, D-term equations (Eq. (3.1)), and
  the Higgs-branch conserved current (Eq. (3.3)).
* `Papers.arxiv_2110_06652.isDTermSolution_abelian_selfStability_iff_forall_block`,
  `Papers.arxiv_2110_06652.isPotentialSolution_iff_forall_block`: decomposition of Abelian
  attractor D-term solutions and F-term potential solutions across biconnected components.
* `Papers.arxiv_2110_06652.isStronglyConnected_of_isKingStable_selfStability`,
  `Papers.arxiv_2110_06652.isStronglyConnected_of_isDTermSolution_selfStability`:
  Proposition 3.1 (Section 3.1, line 1373).
* `Papers.arxiv_2110_06652.ActiveVertex`,
  `Papers.arxiv_2110_06652.exists_circulation_of_isKingStable_abelian`,
  `Papers.arxiv_2110_06652.isKingStable_abelian_iff_exists_gauge_isDTermSolution`: Abelian
  King-stability positive arrow circulation and Kempf–Ness gauge equivalence.

## Source correspondence

* Section 3.1 (Eq. (3.1), Eq. (3.3), Proposition 3.1)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver Topology Filter
open scoped BigOperators Topology

universe u v

/-! ### 1. Self-Stability Parameter, D-Term Equations, and Higgs Conserved Current
(Section 3.1, Eqs. (3.1), (3.3), Proposition 3.1) -/

section SelfStabilityAndDTerms

/-- The attractor (self-stability) Fayet–Iliopoulos parameter
$\zeta^{\mathrm{attr}}_i = \sum_{a : j \to i} d_j - \sum_{a : i \to j} d_j$ attached to a
dimension vector $d : V \to \mathbb{N}$ on a finite quiver `V`. -/
noncomputable def selfStabilityZeta (V : Type u) [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (d : V → ℕ) (i : V) : ℝ :=
  let _ := Classical.decEq V
  (∑ a : Total V, if a.right = i then (d a.left : ℝ) else 0) -
    (∑ a : Total V, if a.left = i then (d a.right : ℝ) else 0)

/-- Pointwise evaluation of `selfStabilityZeta` under `[DecidableEq V]`. -/
theorem selfStabilityZeta_apply {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] (d : V → ℕ) (i : V) :
    selfStabilityZeta V d i =
      (∑ a : Total V, if a.right = i then (d a.left : ℝ) else 0) -
        (∑ a : Total V, if a.left = i then (d a.right : ℝ) else 0) := by
  dsimp only [selfStabilityZeta]; congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
  · by_cases h : a.right = i <;> simp [h]
  · by_cases h : a.left = i <;> simp [h]

/-- Weighting `selfStabilityZeta V d i` by `d i` yields `boundaryMap₁` of
$a \mapsto d_{s(a)} d_{t(a)}$. -/
theorem mul_selfStabilityZeta_eq_boundaryMap₁ {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (d : V → ℕ) (i : V) :
    (d i : ℝ) * selfStabilityZeta V d i =
      boundaryMap₁ V (fun a ↦ (d a.left : ℝ) * (d a.right : ℝ)) i := by
  classical
  rw [selfStabilityZeta_apply, boundaryMap₁_apply, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
  · by_cases h : a.right = i <;> [subst h; skip] <;> simp [*, mul_comm]
  · by_cases h : a.left = i <;> [subst h; skip] <;> simp [*]

/-- For `d = fun _ ↦ 1`, `selfStabilityZeta` coincides with `boundaryMap₁ V (fun _ ↦ 1)`. -/
theorem selfStabilityZeta_one_eq_boundaryMap₁ (V : Type u) [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] :
    selfStabilityZeta V (fun _ ↦ 1) = boundaryMap₁ V (fun _ ↦ 1) := by
  classical ext i; simp [selfStabilityZeta_apply, boundaryMap₁_apply]

/-- The dimension vector of `φ.toQuiverRep` equals `d`. -/
theorem dimVector_toQuiverRep {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d) (i : V) :
    TauCeti.dimVector φ.toQuiverRep i = d i :=
  (TauCeti.dimVector_apply φ.toQuiverRep i).trans (Module.finrank_fin_fun ℂ)

/-- For any representation `φ : TauCeti.dimensionRepSpace ℂ V d`, the King pairing of
`selfStabilityZeta V d` with `⊤` vanishes. -/
theorem kingPairing_selfStabilityZeta_top {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (φ : TauCeti.dimensionRepSpace ℂ V d) :
    TauCeti.kingPairing (selfStabilityZeta V d) (⊤ : TauCeti.QuiverSubrep φ.toQuiverRep) = 0 := by
  rw [TauCeti.kingPairing_top]
  have hsum : (∑ i : V, selfStabilityZeta V d i * (TauCeti.dimVector φ.toQuiverRep i : ℝ)) =
      boundaryMap₀ V (boundaryMap₁ V (fun a ↦ (d a.left : ℝ) * (d a.right : ℝ))) := by
    rw [boundaryMap₀_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dimVector_toQuiverRep φ i, mul_comm, mul_selfStabilityZeta_eq_boundaryMap₁]
  rw [hsum, boundaryMap₀_boundaryMap₁]

/-- Conjugate-transpose adjoint $f^\dagger : (\mathrm{Fin}\,n \to \mathbb{C}) \to_{\mathbb{C}}
(\mathrm{Fin}\,m \to \mathbb{C})$ of a complex linear map between standard coordinate spaces. -/
@[expose]
def arrowAdjoint {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  Matrix.toLin' (LinearMap.toMatrix' f).conjTranspose

/-- Squared Hilbert–Schmidt norm $\|f\|_{\mathrm{HS}}^2 = \sum_{i, j} |f(e_j)_i|^2$ of a complex
linear map `f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)`. -/
noncomputable def arrowNormSq {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, ‖f (Pi.single j 1) i‖ ^ 2

/-- The squared Hilbert–Schmidt norm `arrowNormSq f` is non-negative. -/
theorem arrowNormSq_nonneg {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    0 ≤ arrowNormSq f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `arrowNormSq f` vanishes if and only if `f = 0`. -/
@[simp]
theorem arrowNormSq_eq_zero_iff {m n : ℕ} {f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)} :
    arrowNormSq f = 0 ↔ f = 0 := by
  dsimp only [arrowNormSq]
  refine ⟨fun h0 ↦ LinearMap.toMatrix'.injective ?_, fun h ↦ by rw [h]; simp⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0
  rw [map_zero]; ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
  simpa [LinearMap.toMatrix'_apply] using norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- `arrowNormSq f` is strictly positive if and only if `f ≠ 0`. -/
theorem arrowNormSq_pos_iff {m n : ℕ} {f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)} :
    0 < arrowNormSq f ↔ f ≠ 0 :=
  (arrowNormSq_nonneg f).lt_iff_ne'.trans arrowNormSq_eq_zero_iff.not

/-- Trace identity $\mathrm{Tr}(f \circ f^\dagger) = \|f\|_{\mathrm{HS}}^2$. -/
theorem trace_comp_arrowAdjoint {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ (Fin n → ℂ) (f.comp (arrowAdjoint f)) = (arrowNormSq f : ℂ) := by
  rw [arrowAdjoint, ← Matrix.toLin'_toMatrix' f, ← Matrix.toLin'_mul,
    LinearMap.toMatrix'_toLin', Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix', arrowNormSq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    LinearMap.toMatrix'_apply, Complex.ofReal_sum, Complex.ofReal_pow, ← starRingEnd_apply,
    RCLike.mul_conj]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Trace identity $\mathrm{Tr}(f^\dagger \circ f) = \|f\|_{\mathrm{HS}}^2$. -/
theorem trace_arrowAdjoint_comp {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ (Fin m → ℂ) ((arrowAdjoint f).comp f) = (arrowNormSq f : ℂ) := by
  rw [LinearMap.trace_comp_comm', trace_comp_arrowAdjoint]

/-- On `1`-dimensional spaces, `arrowNormSq f` equals `‖f 1 0‖ ^ 2`. -/
theorem arrowNormSq_abelian (f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :
    arrowNormSq f = ‖f 1 0‖ ^ 2 := by
  rw [arrowNormSq, Fin.sum_univ_one, Fin.sum_univ_one]
  have h1 : (Pi.single (0 : Fin 1) (1 : ℂ)) = (1 : Fin 1 → ℂ) := by ext k; fin_cases k; simp
  rw [h1]

/-- Fayet–Iliopoulos D-term equations
$\sum_{s(a)=i} \phi_a^\dagger \phi_a - \sum_{t(a)=i} \phi_a \phi_a^\dagger =
\zeta_i \, \mathrm{Id}_{d_i}$ for all vertices `i : V`. -/
def IsDTermSolution {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {d : V → ℕ} (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) : Prop :=
  let _ := Classical.decEq V
  ∀ i : V,
    (∑ a : Total V, if h : a.left = i then
      h ▸ (arrowAdjoint (φ a.left a.right a.hom)).comp (φ a.left a.right a.hom) else 0) -
    (∑ a : Total V, if h : a.right = i then
      h ▸ (φ a.left a.right a.hom).comp (arrowAdjoint (φ a.left a.right a.hom)) else 0) =
    (ζ i : ℂ) • LinearMap.id

/-- Definitional unfolding of `IsDTermSolution`. -/
theorem isDTermSolution_def {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (ζ : V → ℝ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    IsDTermSolution ζ φ =
      (let _ := Classical.decEq V
       ∀ i : V,
         (∑ a : Total V, if h : a.left = i then
           h ▸ (arrowAdjoint (φ a.left a.right a.hom)).comp (φ a.left a.right a.hom) else 0) -
         (∑ a : Total V, if h : a.right = i then
           h ▸ (φ a.left a.right a.hom).comp (arrowAdjoint (φ a.left a.right a.hom)) else 0) =
         (ζ i : ℂ) • LinearMap.id) := by rfl

/-- Higgs-branch arrow current $\lambda_a = \chi_a + \mathrm{Tr}(\phi_a \phi_a^\dagger)$. -/
noncomputable def higgsCurrent {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (χ : Total V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) (a : Total V) : ℝ :=
  χ a + arrowNormSq (φ a.left a.right a.hom)

/-- Pointwise evaluation of `higgsCurrent`. -/
theorem higgsCurrent_apply {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (χ : Total V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) (a : Total V) :
    higgsCurrent χ φ a = χ a + arrowNormSq (φ a.left a.right a.hom) := by rfl

private theorem trace_dterm_lhs {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d) (i : V) :
    LinearMap.trace ℂ (Fin (d i) → ℂ)
      ((∑ a : Total V, if h : a.left = i then
          h ▸ (arrowAdjoint (φ a.left a.right a.hom)).comp (φ a.left a.right a.hom) else 0) -
       (∑ a : Total V, if h : a.right = i then
          h ▸ (φ a.left a.right a.hom).comp (arrowAdjoint (φ a.left a.right a.hom)) else 0)) =
      (-(boundaryMap₁ V (fun a ↦ arrowNormSq (φ a.left a.right a.hom)) i) : ℝ) := by
  rw [map_sub, map_sum, map_sum, boundaryMap₁_apply]
  have hL : (∑ a : Total V, LinearMap.trace ℂ (Fin (d i) → ℂ)
      (if h : a.left = i then
        h ▸ (arrowAdjoint (φ a.left a.right a.hom)).comp (φ a.left a.right a.hom) else 0)) =
      ∑ a : Total V, ((if a.left = i then arrowNormSq (φ a.left a.right a.hom) else 0 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun ⟨l, _, _⟩ _ ↦ by
      by_cases h : l = i <;> [subst h; skip] <;> simp [*, trace_arrowAdjoint_comp]
  have hR : (∑ a : Total V, LinearMap.trace ℂ (Fin (d i) → ℂ)
      (if h : a.right = i then
        h ▸ (φ a.left a.right a.hom).comp (arrowAdjoint (φ a.left a.right a.hom)) else 0)) =
      ∑ a : Total V, ((if a.right = i then arrowNormSq (φ a.left a.right a.hom) else 0 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun ⟨_, r, _⟩ _ ↦ by
      by_cases h : r = i <;> [subst h; skip] <;> simp [*, trace_comp_arrowAdjoint]
  rw [hL, hR, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (by ring)

/-- Taking the trace of the D-term equation at vertex `i` gives
$\partial_1(\|\phi_a\|_{\mathrm{HS}}^2)_i = - d_i \zeta_i$. -/
theorem boundaryMap₁_arrowNormSq_of_isDTermSolution {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} {ζ : V → ℝ}
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hD : IsDTermSolution ζ φ) (i : V) :
    boundaryMap₁ V (fun a ↦ arrowNormSq (φ a.left a.right a.hom)) i = -(d i : ℝ) * ζ i := by
  let _ := Classical.decEq V
  have htr := congrArg (LinearMap.trace ℂ (Fin (d i) → ℂ)) (hD i)
  rw [trace_dterm_lhs, map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul] at htr
  linarith [Complex.ofReal_injective (by simpa using htr :
    ((-boundaryMap₁ V (fun a ↦ arrowNormSq (φ a.left a.right a.hom)) i : ℝ) : ℂ) =
      ((ζ i * (d i : ℝ) : ℝ) : ℂ))]

/-- Any D-term solution satisfies $\sum_{i \in V} d_i \zeta_i = 0$. -/
theorem sum_dim_mul_zeta_eq_zero_of_isDTermSolution {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} {ζ : V → ℝ}
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hD : IsDTermSolution ζ φ) :
    (∑ i : V, (d i : ℝ) * ζ i) = 0 := by
  have h0 := boundaryMap₀_boundaryMap₁ V (fun a ↦ arrowNormSq (φ a.left a.right a.hom))
  rw [boundaryMap₀_apply] at h0
  have heq : (∑ i : V, boundaryMap₁ V (fun a ↦ arrowNormSq (φ a.left a.right a.hom)) i) =
      -(∑ i : V, (d i : ℝ) * ζ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [boundaryMap₁_arrowNormSq_of_isDTermSolution hD i]; ring
  linarith

/-- If $\partial_1(\chi)_i = d_i \zeta_i$ and `φ` solves the D-term equation at `ζ`, then
`higgsCurrent χ φ` is a conserved current. -/
theorem isConservedCurrent_higgsCurrent_of_isDTermSolution {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} {ζ : V → ℝ} {χ : Total V → ℝ}
    (hχ : ∀ i : V, boundaryMap₁ V χ i = (d i : ℝ) * ζ i)
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hD : IsDTermSolution ζ φ) :
    IsConservedCurrent (higgsCurrent χ φ) := by
  rw [isConservedCurrent_iff]; ext i
  have hadd : higgsCurrent χ φ = χ + fun a ↦ arrowNormSq (φ a.left a.right a.hom) := rfl
  rw [hadd, map_add, Pi.add_apply, Pi.zero_apply, hχ i,
    boundaryMap₁_arrowNormSq_of_isDTermSolution hD i]; ring

/-- At `selfStabilityZeta V d` with `∀ i, 1 ≤ d i`, any D-term solution `φ` yields a strictly
positive conserved current $\lambda_a = d_{s(a)} d_{t(a)} + \mathrm{Tr}(\phi_a \phi_a^\dagger)$. -/
theorem isPosConservedCurrent_higgsCurrent_selfStability {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hD : IsDTermSolution (selfStabilityZeta V d) φ) :
    IsPosConservedCurrent (higgsCurrent (fun a ↦ (d a.left : ℝ) * (d a.right : ℝ)) φ) := by
  rw [isPosConservedCurrent_iff]
  refine ⟨isConservedCurrent_higgsCurrent_of_isDTermSolution
    (fun i ↦ (mul_selfStabilityZeta_eq_boundaryMap₁ d i).symm) hD, fun a ↦ ?_⟩
  rw [higgsCurrent_apply]
  have hl : (1 : ℝ) ≤ d a.left := by exact_mod_cast hd a.left
  have hr : (1 : ℝ) ≤ d a.right := by exact_mod_cast hd a.right
  nlinarith [arrowNormSq_nonneg (φ a.left a.right a.hom)]

private theorem fin1_end_eq_trace_smul_id (A : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :
    A = (LinearMap.trace ℂ (Fin 1 → ℂ) A) • LinearMap.id := by
  apply LinearMap.toMatrix'.injective; ext i j; fin_cases i; fin_cases j
  have htr := Matrix.trace_toLin'_eq (LinearMap.toMatrix' A)
  rw [Matrix.toLin'_toMatrix'] at htr; simp [htr, Matrix.trace]

/-- On an Abelian representation (`d = fun _ ↦ 1`), `IsDTermSolution ζ φ` is equivalent to
$\partial_1(\|\phi_a\|^2) = -\zeta$. -/
theorem isDTermSolution_abelian_iff_boundaryMap₁ {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    IsDTermSolution ζ φ ↔
      boundaryMap₁ V (fun a ↦ arrowNormSq (φ a.left a.right a.hom)) = -ζ := by
  refine ⟨fun hD ↦ funext fun i ↦ by simpa using boundaryMap₁_arrowNormSq_of_isDTermSolution hD i,
    fun hflow i ↦ ?_⟩
  let _ := Classical.decEq V
  refine (fin1_end_eq_trace_smul_id _).trans (congrArg (· • LinearMap.id) ?_)
  rw [trace_dterm_lhs (d := fun _ : V ↦ 1) φ i, hflow, Pi.neg_apply, neg_neg]

/-- On an Abelian representation (`d = fun _ ↦ 1`), `IsDTermSolution` at `selfStabilityZeta` is
equivalent to conservation of `higgsCurrent (fun _ ↦ 1) φ`. -/
theorem isDTermSolution_abelian_selfStability_iff_isConservedCurrent {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    IsDTermSolution (selfStabilityZeta V (fun _ ↦ 1)) φ ↔
      IsConservedCurrent (higgsCurrent (fun _ ↦ 1) φ) := by
  rw [isDTermSolution_abelian_iff_boundaryMap₁, selfStabilityZeta_one_eq_boundaryMap₁,
    isConservedCurrent_iff]
  have hadd : higgsCurrent (fun _ ↦ (1 : ℝ)) φ =
      (fun _ ↦ (1 : ℝ)) + fun a ↦ arrowNormSq (φ a.left a.right a.hom) := rfl
  rw [hadd, map_add]
  exact ⟨fun h ↦ by rw [h, add_neg_cancel], fun h ↦ eq_neg_of_add_eq_zero_right h⟩

/-- Restriction of a complex quiver representation `φ` to a biconnected component. -/
def restrictBlockRep {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (φ : TauCeti.dimensionRepSpace ℂ V d) :
    TauCeti.dimensionRepSpace ℂ b.val (fun x ↦ d x.1) :=
  fun x y e ↦ φ x.1 y.1 e

/-- Restriction of a quiver potential `ν : SimpleCycle V → ℂ` to a biconnected component. -/
noncomputable def restrictBlockPotential {V : Type u} [Quiver.{v} V]
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) (ν : SimpleCycle V → ℂ) :
    SimpleCycle b.val → ℂ :=
  fun wb ↦ ν (pushSimpleCycle (· ∈ b.val) wb)

/-- On a finite loopless quiver, an Abelian representation satisfies the attractor D-term
equations iff its restrictions to all biconnected components satisfy the induced attractor D-term
equations. -/
theorem isDTermSolution_abelian_selfStability_iff_forall_block {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (hloop : IsLoopless V)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    IsDTermSolution (selfStabilityZeta V (fun _ ↦ 1)) φ ↔
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        IsDTermSolution (selfStabilityZeta b.val (fun _ ↦ 1)) (restrictBlockRep b φ) := by
  rw [isDTermSolution_abelian_selfStability_iff_isConservedCurrent,
    isConservedCurrent_iff_forall_block hloop]
  exact forall_congr' fun b ↦
    (isDTermSolution_abelian_selfStability_iff_isConservedCurrent (restrictBlockRep b φ)).symm

private theorem evalPath_mapPath_subtypeIncl {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (φ : TauCeti.dimensionRepSpace ℂ V d) {x y : b.val} (p : Path x y) :
    φ.evalPath ((subtypeIncl (· ∈ b.val)).mapPath p) = (restrictBlockRep b φ).evalPath p := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    rw [Prefunctor.mapPath_cons, TauCeti.RepSpace.evalPath_cons,
      TauCeti.RepSpace.evalPath_cons, ih]; rfl

private theorem toTotalList_mapPath_block {V : Type u} [Quiver.{v} V]
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) {x y : b.val} (p : Path x y) :
    ((subtypeIncl (· ∈ b.val)).mapPath p).toTotalList =
      p.toTotalList.map (subtypeIncl (· ∈ b.val)).mapTotal := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [Prefunctor.mapPath_cons, Path.toTotalList_cons, Path.toTotalList_cons, List.map_append,
      List.map_singleton, ih]; rfl

/-- On a finite loopless quiver, a representation satisfies `IsPotentialSolution ν φ` iff its
restrictions to all biconnected components satisfy the induced F-term equations. -/
theorem isPotentialSolution_iff_forall_block {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hloop : IsLoopless V) {d : V → ℕ}
    (ν : SimpleCycle V → ℂ) (φ : TauCeti.dimensionRepSpace ℂ V d) :
    IsPotentialSolution ν φ ↔
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        IsPotentialSolution (restrictBlockPotential b ν) (restrictBlockRep b φ) := by
  have hderiv (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) (ab : Total b.val) :
      potentialDeriv ν ((subtypeIncl (· ∈ b.val)).mapTotal ab) φ =
        potentialDeriv (restrictBlockPotential b ν) ab (restrictBlockRep b φ) := by
    let a : Total V := (subtypeIncl (· ∈ b.val)).mapTotal ab
    change (∑ w : SimpleCycle V, ν w • cycleDeriv w a φ) =
      ∑ wb : SimpleCycle b.val,
        restrictBlockPotential b ν wb • cycleDeriv wb ab (restrictBlockRep b φ)
    rw [← Equiv.sum_comp (simpleCycleEquivSigmaBlockCycles hloop).symm,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun wb _ ↦ ?_
      simp only [simpleCycleEquivSigmaBlockCycles_symm_apply, restrictBlockPotential]
      by_cases hab : ab ∈ wb.arrows
      · have ha : a ∈ (pushSimpleCycle (· ∈ b.val) wb).arrows :=
          (mem_arrows_pushSimpleCycle _ wb a).mpr ⟨ab, hab, rfl⟩
        rw [cycleDeriv_of_mem _ ha φ, cycleDeriv_of_mem wb hab (restrictBlockRep b φ)]
        congr 1
        have hspec := complPath_spec wb hab
        let c_b := ab.hom.toPath.comp (complPath wb hab)
        have hcomp_map : (subtypeIncl (· ∈ b.val)).mapPath c_b =
            a.hom.toPath.comp ((subtypeIncl (· ∈ b.val)).mapPath (complPath wb hab)) := by
          dsimp only [c_b]; rw [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath]; rfl
        have hc0 : ((subtypeIncl (· ∈ b.val)).mapPath c_b).IsCycle :=
          ⟨by rw [Prefunctor.length_mapPath]; exact hspec.1.1,
            by rw [Prefunctor.vertices_mapPath, ← List.map_dropLast]
               exact hspec.1.2.map Subtype.val_injective⟩
        have hcV : (a.hom.toPath.comp
            ((subtypeIncl (· ∈ b.val)).mapPath (complPath wb hab))).IsCycle := hcomp_map ▸ hc0
        have hmem0 : ∀ e : Total V, e ∈ (pushSimpleCycle (· ∈ b.val) wb).arrows ↔
            e ∈ ((subtypeIncl (· ∈ b.val)).mapPath c_b).toTotalList := fun e ↦ by
          rw [toTotalList_mapPath_block, mem_arrows_pushSimpleCycle, List.mem_map]
          exact ⟨fun ⟨u, hu, hue⟩ ↦ ⟨u, (hspec.2 u).mp hu, hue⟩,
            fun ⟨u, hu, hue⟩ ↦ ⟨u, (hspec.2 u).mpr hu, hue⟩⟩
        have hmemV : ∀ e : Total V, e ∈ (pushSimpleCycle (· ∈ b.val) wb).arrows ↔
            e ∈ (a.hom.toPath.comp
              ((subtypeIncl (· ∈ b.val)).mapPath (complPath wb hab))).toTotalList :=
          hcomp_map ▸ hmem0
        rw [← eq_complPath_of_isCycle _ ha hcV hmemV]
        exact evalPath_mapPath_subtypeIncl b φ (complPath wb hab)
      · have ha : a ∉ (pushSimpleCycle (· ∈ b.val) wb).arrows := fun ha ↦ by
          obtain ⟨u, hu, hua⟩ := (mem_arrows_pushSimpleCycle _ wb a).mp ha
          exact hab (mapTotal_subtypeIncl_injective _ hua ▸ hu)
        rw [cycleDeriv_of_not_mem _ ha, cycleDeriv_of_not_mem wb hab, smul_zero, smul_zero]; rfl
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun wb' _ ↦ ?_
      simp only [simpleCycleEquivSigmaBlockCycles_symm_apply]
      have ha_not : a ∉ (pushSimpleCycle (· ∈ b'.val) wb').arrows := fun ha ↦ by
        obtain ⟨u, _, hua⟩ := (mem_arrows_pushSimpleCycle _ wb' a).mp ha
        have hb1 : b = arrowBlock hloop a := eq_arrowBlock_of_mem hloop ab.left.2 ab.right.2
        have hb2 : b' = arrowBlock hloop a :=
          hua ▸ eq_arrowBlock_of_mem hloop u.left.2 u.right.2
        exact hb' (hb2.trans hb1.symm)
      rw [cycleDeriv_of_not_mem _ ha_not, smul_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  simp only [isPotentialSolution_iff]
  refine ⟨fun h b ab ↦ (hderiv b ab).symm.trans (h _), fun h a ↦ ?_⟩
  let s := totalEquivSigmaBlockArrows hloop a
  rw [← (totalEquivSigmaBlockArrows hloop).symm_apply_apply a,
    totalEquivSigmaBlockArrows_symm_apply, hderiv s.1 s.2]
  exact h s.1 s.2

private theorem bot_ne_top_of_finrank_pos {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (h : 0 < Module.finrank k W) : (⊥ : Submodule k W) ≠ ⊤ := fun heq ↦ by
  have hfr := congrArg (fun U : Submodule k W ↦ Module.finrank k U) heq
  rw [finrank_bot, finrank_top] at hfr; omega

/-- If a weakly connected finite quiver `V` admits a King self-stable representation over any
field `k` with dimension vector `d` satisfying `∀ i, 1 ≤ d i`, then `V` is strongly connected. -/
theorem isStronglyConnected_of_isKingStable_selfStability {k : Type*} [Field k] {V : Type u}
    [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (hconn : IsWeaklyConnected V) {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    {M : TauCeti.QuiverRep k V} (hdim : ∀ i : V, TauCeti.dimVector M i = d i)
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V d) M) :
    IsStronglyConnected V := by
  classical
  rw [isStronglyConnected_def]; refine ⟨hconn.nonempty, fun u v ↦ ?_⟩; by_contra hnot
  let S : Finset V := Finset.univ.filter fun w ↦ Nonempty (Path u w)
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨Path.nil⟩⟩
  have hvS : v ∉ S := fun hv ↦ hnot (Finset.mem_filter.mp hv).2
  have hclosed : ∀ {x y : V}, Path x y → x ∈ S → y ∈ S := fun p hx ↦
    let ⟨q⟩ := (Finset.mem_filter.mp hx).2
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q.comp p⟩⟩
  let N : TauCeti.QuiverSubrep M :=
    { toSubmodule i := if i ∈ S then ⊤ else ⊥
      map_mem {x y} p {z} hz := by
        by_cases hx : x ∈ S
        · simp [hclosed p hx]
        · have hz0 : z = 0 := (Submodule.mem_bot k).mp (by simpa [hx] using hz)
          rw [hz0, map_zero]; exact zero_mem _ }
  have hfr_pos (i : V) : 0 < Module.finrank k (M.obj i) := by
    have heq : Module.finrank k (M.obj i) = d i :=
      (TauCeti.dimVector_apply M i).symm.trans (hdim i)
    have := hd i; omega
  have hbot_lt : ⊥ < N := lt_of_le_of_ne bot_le fun h ↦ bot_ne_top_of_finrank_pos (hfr_pos u)
    (by simpa [N, huS] using congrArg (fun R : TauCeti.QuiverSubrep M ↦ R.toSubmodule u) h)
  have hlt_top : N < ⊤ := lt_of_le_of_ne le_top fun h ↦ bot_ne_top_of_finrank_pos (hfr_pos v)
    (by simpa [N, hvS] using congrArg (fun R : TauCeti.QuiverSubrep M ↦ R.toSubmodule v) h)
  have hneg : TauCeti.kingPairing (selfStabilityZeta V d) N < 0 := hstab.2 N hbot_lt hlt_top
  have hpair : TauCeti.kingPairing (selfStabilityZeta V d) N =
      ∑ i ∈ S, boundaryMap₁ V (fun a ↦ (d a.left : ℝ) * (d a.right : ℝ)) i := by
    rw [TauCeti.kingPairing_def, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsub_i : N.toSubmodule i = ⊤ := ite_eq_left hi
      have hfr_i : Module.finrank k (N.toSubmodule i) = d i :=
        (congrArg (fun U : Submodule k _ ↦ Module.finrank k U) hsub_i).trans
          ((finrank_top k (M.obj i)).trans ((TauCeti.dimVector_apply M i).symm.trans (hdim i)))
      rw [hfr_i, mul_comm, mul_selfStabilityZeta_eq_boundaryMap₁]
    · intro i _ hi
      have hsub_i : N.toSubmodule i = ⊥ := ite_eq_right hi
      have hfr_i : Module.finrank k (N.toSubmodule i) = 0 :=
        (congrArg (fun U : Submodule k _ ↦ Module.finrank k U) hsub_i).trans (finrank_bot k _)
      rw [hfr_i, Nat.cast_zero, mul_zero]
  have hno_out : ∀ a : Total V, ¬ (a.left ∈ S ∧ a.right ∉ S) :=
    fun a ⟨hl, hr⟩ ↦ hr (hclosed a.hom.toPath hl)
  have hex_walk : ∀ {x z : V}, (TauCeti.Quiver.underlyingGraph V).Walk x z →
      x ∈ S → z ∉ S → ∃ a : Total V, a.left ∉ S ∧ a.right ∈ S := by
    intro x z w hx hz
    induction w with
    | nil => exact (hz hx).elim
    | @cons x y z hadj _ ih =>
      by_cases hy : y ∈ S
      · exact ih hy hz
      · rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
        cases hadj.2 with
        | inl h => obtain ⟨e⟩ := h; exact (hno_out ⟨x, y, e⟩ ⟨hx, hy⟩).elim
        | inr h => obtain ⟨e⟩ := h; exact ⟨⟨y, x, e⟩, hy, hx⟩
  obtain ⟨w⟩ := hconn.preconnected u v
  obtain ⟨a₀, ha₀⟩ := hex_walk w huS hvS
  rw [hpair, sum_boundaryMap₁_subset] at hneg
  have hout0 : (∑ a : Total V,
      if a.left ∈ S ∧ a.right ∉ S then (d a.left : ℝ) * (d a.right : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp [hno_out a]
  have hin_pos : 0 < ∑ a : Total V,
      if a.left ∉ S ∧ a.right ∈ S then (d a.left : ℝ) * (d a.right : ℝ) else 0 :=
    Finset.sum_pos' (fun a _ ↦ by split_ifs <;> positivity) ⟨a₀, Finset.mem_univ a₀, by
      rw [ite_eq_left ha₀]
      have hl : (1 : ℝ) ≤ d a₀.left := by exact_mod_cast hd a₀.left
      have hr : (1 : ℝ) ≤ d a₀.right := by exact_mod_cast hd a₀.right
      nlinarith⟩
  linarith

/-- If a weakly connected finite quiver `V` admits a D-term solution at `selfStabilityZeta V d`
with `∀ i, 1 ≤ d i`, then `V` is strongly connected. -/
theorem isStronglyConnected_of_isDTermSolution_selfStability {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (hconn : IsWeaklyConnected V)
    {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i) {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hD : IsDTermSolution (selfStabilityZeta V d) φ) :
    IsStronglyConnected V :=
  isStronglyConnected_of_isPosConservedCurrent hconn
    (isPosConservedCurrent_higgsCurrent_selfStability hd hD)

end SelfStabilityAndDTerms

/-! ### 2. Abelian King-Stability Circulation and Kempf–Ness Equivalence -/

section AbelianCirculationAndKempfNess

/-- Vertex wrapper equipping `V` with the wide subquiver of arrows that do not vanish in an
Abelian representation `φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)`. -/
@[ext]
structure ActiveVertex {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) : Type u where
  /-- Underlying vertex of `V`. -/
  val : V

namespace ActiveVertex

variable {V : Type u} [Quiver.{v} V] (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1))

/-- Canonical equivalence between `ActiveVertex φ` and `V`. -/
def equiv : ActiveVertex φ ≃ V where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ActiveVertex

/-- Decidable equality on `ActiveVertex φ`. -/
@[instance_reducible]
def ActiveVertex.instDecidableEq {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) [DecidableEq V] :
    DecidableEq (ActiveVertex φ) :=
  Equiv.decidableEq (ActiveVertex.equiv φ)

/-- Finiteness of `ActiveVertex φ`. -/
@[instance_reducible]
def ActiveVertex.instFintype {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) [Fintype V] :
    Fintype (ActiveVertex φ) :=
  Fintype.ofEquiv V (ActiveVertex.equiv φ).symm

/-- Nonemptiness of `ActiveVertex φ`. -/
theorem ActiveVertex.instNonempty {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) [Nonempty V] :
    Nonempty (ActiveVertex φ) :=
  (ActiveVertex.equiv φ).nonempty

/-- Quiver structure on `ActiveVertex φ` whose arrows are the non-vanishing arrows of `φ`. -/
@[expose, instance_reducible]
def ActiveVertex.instQuiver {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) : Quiver.{v} (ActiveVertex φ) where
  Hom x y := {e : x.val ⟶ y.val // φ x.val y.val e ≠ 0}

scoped[Papers.arxiv_2110_06652] attribute [instance]
  ActiveVertex.instDecidableEq ActiveVertex.instFintype ActiveVertex.instNonempty
  ActiveVertex.instQuiver

/-- Finiteness of non-vanishing hom-types on `ActiveVertex φ`. -/
@[instance_reducible]
noncomputable def ActiveVertex.instFintypeHom {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) [∀ a b : V, Fintype (a ⟶ b)]
    (x y : ActiveVertex φ) : Fintype (x ⟶ y) := by
  classical
  exact Subtype.fintype (fun e : x.val ⟶ y.val ↦ φ x.val y.val e ≠ 0)

scoped[Papers.arxiv_2110_06652] attribute [instance] ActiveVertex.instFintypeHom

private theorem toQuiverRep_map_eq_evalPath {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d) {x y : V} (p : Path x y) (z : Fin (d x) → ℂ) :
    φ.toQuiverRep.map p z = φ.evalPath p z :=
  (TauCeti.QuiverRep.mapₗ_apply ℂ V φ.toQuiverRep p z).symm.trans
    (congrArg (fun f ↦ f z) (TauCeti.RepSpace.mapₗ_toQuiverRep φ p))

/-- Every `ℂ`-submodule of `Fin 1 → ℂ` is either `⊥` or `⊤`. -/
theorem submodule_fin1_eq_bot_or_top (U : Submodule ℂ (Fin 1 → ℂ)) : U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv : v 0 ≠ 0 := fun h ↦ hv0 (funext fun k ↦ by fin_cases k; exact h)
    rw [Submodule.eq_top_iff']; intro w
    have hw : w = (w 0 / v 0) • v := by ext k; fin_cases k; simp [div_mul_cancel₀ _ hv]
    rw [hw]; exact U.smul_mem _ hvU

/-- Every vertex submodule of a subrepresentation of an Abelian representation `φ` is `⊥` or
`⊤`. -/
theorem toSubmodule_eq_bot_or_top_abelian {V : Type u} [Quiver.{v} V]
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) (i : V) :
    N.toSubmodule i = ⊥ ∨ N.toSubmodule i = ⊤ :=
  submodule_fin1_eq_bot_or_top (N.toSubmodule i)

/-- The vertex support `{i | N.toSubmodule i = ⊤}` of a subrepresentation of an Abelian
representation `φ` is closed under every non-vanishing arrow of `φ`. -/
theorem toSubmodule_right_eq_top_of_ne_zero {V : Type u} [Quiver.{v} V]
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) {a : Total V}
    (hne : φ a.left a.right a.hom ≠ 0) (hl : N.toSubmodule a.left = ⊤) :
    N.toSubmodule a.right = ⊤ := by
  have h1 : (1 : Fin 1 → ℂ) ∈ N.toSubmodule a.left := by rw [hl]; trivial
  have hmap : φ a.left a.right a.hom 1 ∈ N.toSubmodule a.right := by
    have hm := N.map_mem a.hom.toPath h1
    rw [toQuiverRep_map_eq_evalPath, TauCeti.RepSpace.evalPath_toPath] at hm
    exact hm
  rcases toSubmodule_eq_bot_or_top_abelian N a.right with hbot | htop
  · have hmem : φ a.left a.right a.hom 1 ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ)) := hbot ▸ hmap
    exact (hne ((abelianArrow_eq_zero_iff _).mpr
      (congrFun ((Submodule.mem_bot ℂ).mp hmem) 0))).elim
  · exact htop

private theorem evalPath_mem_ite_submodule {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) {S : Set V}
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S)
    [DecidablePred (· ∈ S)] {x y : V} (p : Path x y) {z : Fin 1 → ℂ}
    (hz : z ∈ (if x ∈ S then (⊤ : Submodule ℂ (Fin 1 → ℂ)) else ⊥)) :
    φ.evalPath p z ∈ (if y ∈ S then (⊤ : Submodule ℂ (Fin 1 → ℂ)) else ⊥) := by
  induction p with
  | nil => exact hz
  | @cons w y' q e ih =>
    rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply]
    by_cases hwm : w ∈ S
    · by_cases he0 : φ w y' e = 0
      · rw [he0, LinearMap.zero_apply]; exact zero_mem _
      · simp [hS ⟨w, y', e⟩ he0 hwm]
    · have ih' := ih
      rw [ite_eq_right hwm] at ih'
      rw [(Submodule.mem_bot ℂ).mp ih', map_zero]; exact zero_mem _

/-- Subrepresentation of an Abelian representation `φ` determined by a set of vertices `S` closed
under non-vanishing arrows of `φ`. -/
noncomputable def abelianSubrepOfSet {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) (S : Set V)
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S) :
    TauCeti.QuiverSubrep φ.toQuiverRep :=
  let _ := Classical.decPred (· ∈ S)
  { toSubmodule i := if i ∈ S then ⊤ else ⊥
    map_mem {_ _} p {z} hz := by
      exact (toQuiverRep_map_eq_evalPath φ p z).symm ▸ evalPath_mem_ite_submodule φ hS p hz }

/-- Vertexwise evaluation of `abelianSubrepOfSet`. -/
theorem toSubmodule_abelianSubrepOfSet {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) (S : Set V)
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S)
    [DecidablePred (· ∈ S)] (i : V) :
    (abelianSubrepOfSet φ S hS).toSubmodule i = if i ∈ S then ⊤ else ⊥ := by
  change (let _ := Classical.decPred (· ∈ S)
      if i ∈ S then (⊤ : Submodule ℂ (Fin 1 → ℂ)) else ⊥) =
    if i ∈ S then (⊤ : Submodule ℂ (Fin 1 → ℂ)) else ⊥
  by_cases hi : i ∈ S <;> simp [hi]

/-- Vertex support `{i : V | N.toSubmodule i = ⊤}` of a subrepresentation `N` of an Abelian
representation `φ`. -/
noncomputable def abelianSupport {V : Type u} [Quiver.{v} V] [Fintype V]
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) : Finset V :=
  let _ := Classical.decPred fun i : V ↦ N.toSubmodule ((CategoryTheory.Paths.of V).obj i) = ⊤
  Finset.univ.filter fun i : V ↦ N.toSubmodule ((CategoryTheory.Paths.of V).obj i) = ⊤

/-- Membership characterization for `abelianSupport`. -/
theorem mem_abelianSupport_iff {V : Type u} [Quiver.{v} V] [Fintype V]
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) (i : V) :
    i ∈ abelianSupport N ↔ N.toSubmodule ((CategoryTheory.Paths.of V).obj i) = ⊤ := by
  let _ := Classical.decPred fun j : V ↦ N.toSubmodule ((CategoryTheory.Paths.of V).obj j) = ⊤
  change i ∈ Finset.univ.filter (fun j : V ↦
    N.toSubmodule ((CategoryTheory.Paths.of V).obj j) = ⊤) ↔ _
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩

/-- `abelianSupport N` is closed under every non-vanishing arrow of `φ`. -/
theorem mem_abelianSupport_right_of_ne_zero {V : Type u} [Quiver.{v} V] [Fintype V]
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) {a : Total V}
    (hne : φ a.left a.right a.hom ≠ 0) (hl : a.left ∈ abelianSupport N) :
    a.right ∈ abelianSupport N :=
  (mem_abelianSupport_iff N a.right).mpr
    (toSubmodule_right_eq_top_of_ne_zero N hne ((mem_abelianSupport_iff N a.left).mp hl))

/-- King pairing of `ζ` with any subrepresentation `N` of an Abelian representation `φ`. -/
theorem kingPairing_abelian_eq_sum {V : Type u} [Quiver.{v} V] [Fintype V] (ζ : V → ℝ)
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (N : TauCeti.QuiverSubrep φ.toQuiverRep) :
    TauCeti.kingPairing ζ N = ∑ i ∈ abelianSupport N, ζ i := by
  rw [TauCeti.kingPairing_def, ← Finset.sum_subset (Finset.subset_univ (abelianSupport N))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfr : Module.finrank ℂ (N.toSubmodule ((CategoryTheory.Paths.of V).obj i)) = 1 :=
      (congrArg (fun U : Submodule ℂ (Fin 1 → ℂ) ↦ Module.finrank ℂ U)
        ((mem_abelianSupport_iff N i).mp hi)).trans
        ((finrank_top ℂ (Fin 1 → ℂ)).trans (Module.finrank_fin_fun ℂ))
    change ζ i * (Module.finrank ℂ (N.toSubmodule ((CategoryTheory.Paths.of V).obj i)) : ℝ) = ζ i
    rw [hfr, Nat.cast_one, mul_one]
  · intro i _ hi
    rcases toSubmodule_eq_bot_or_top_abelian N i with hbot | htop
    · have hfr : Module.finrank ℂ (N.toSubmodule ((CategoryTheory.Paths.of V).obj i)) = 0 :=
        (congrArg (fun U : Submodule ℂ (Fin 1 → ℂ) ↦ Module.finrank ℂ U) hbot).trans
          (finrank_bot ℂ (Fin 1 → ℂ))
      change ζ i * (Module.finrank ℂ (N.toSubmodule ((CategoryTheory.Paths.of V).obj i)) : ℝ) = 0
      rw [hfr, Nat.cast_zero, mul_zero]
    · exact (hi ((mem_abelianSupport_iff N i).mpr htop)).elim

private theorem abelianSupport_abelianSubrepOfSet {V : Type u} [Quiver.{v} V] [Fintype V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) (S : Finset V)
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S) :
    abelianSupport (abelianSubrepOfSet φ (S : Set V) hS) = S := by
  classical
  have hne : (⊥ : Submodule ℂ (Fin 1 → ℂ)) ≠ ⊤ := bot_ne_top_of_finrank_pos (by simp)
  ext i; rw [mem_abelianSupport_iff]
  have hsub := toSubmodule_abelianSubrepOfSet φ (S : Set V) hS i
  exact ⟨fun h ↦ by by_contra hni; exact hne ((ite_eq_right hni).symm.trans (hsub.symm.trans h)),
    fun hi ↦ hsub.trans (ite_eq_left hi)⟩

/-- King pairing of `ζ` with `abelianSubrepOfSet φ S hS`. -/
theorem kingPairing_abelianSubrepOfSet {V : Type u} [Quiver.{v} V] [Fintype V]
    (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) (S : Finset V)
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S) :
    TauCeti.kingPairing ζ (abelianSubrepOfSet φ (S : Set V) hS) = ∑ i ∈ S, ζ i := by
  rw [kingPairing_abelian_eq_sum, abelianSupport_abelianSubrepOfSet]

private theorem bot_lt_abelianSubrepOfSet {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) {S : Set V}
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S)
    {u : V} (hu : u ∈ S) : ⊥ < abelianSubrepOfSet φ S hS := by
  classical
  refine lt_of_le_of_ne bot_le fun h ↦
    bot_ne_top_of_finrank_pos (k := ℂ) (W := Fin 1 → ℂ) (by simp) ?_
  exact (congrArg (fun R : TauCeti.QuiverSubrep φ.toQuiverRep ↦ R.toSubmodule u) h).trans
    ((toSubmodule_abelianSubrepOfSet φ S hS u).trans (ite_eq_left hu))

private theorem abelianSubrepOfSet_lt_top {V : Type u} [Quiver.{v} V]
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) {S : Set V}
    (hS : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S)
    {v : V} (hv : v ∉ S) : abelianSubrepOfSet φ S hS < ⊤ := by
  classical
  refine lt_of_le_of_ne le_top fun h ↦
    bot_ne_top_of_finrank_pos (k := ℂ) (W := Fin 1 → ℂ) (by simp) ?_
  exact ((toSubmodule_abelianSubrepOfSet φ S hS v).trans (ite_eq_right hv)).symm.trans
    (congrArg (fun R : TauCeti.QuiverSubrep φ.toQuiverRep ↦ R.toSubmodule v) h)

private theorem fin_orderIso_telescope {n : ℕ} (v : Fin (n + 1) → ℝ) (idx : Fin (n + 1)) :
    v idx = v 0 + ∑ r : Fin n, if r.succ ≤ idx then v r.succ - v r.castSucc else 0 := by
  induction idx using Fin.induction with
  | zero => simp
  | succ q ih =>
    have hsplit : (∑ r : Fin n, if r.succ ≤ q.succ then v r.succ - v r.castSucc else 0) =
        (∑ r : Fin n, if r.succ ≤ q.castSucc then v r.succ - v r.castSucc else 0) +
          (v q.succ - v q.castSucc) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q),
        ← Finset.sum_erase_add (f := fun r : Fin n ↦
          if r.succ ≤ q.castSucc then v r.succ - v r.castSucc else 0) _ (Finset.mem_univ q)]
      simp only [le_refl, ↓reduceIte, not_le.mpr q.castSucc_lt_succ, add_zero]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrne : (r : ℕ) ≠ (q : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hr)
      have hiff : r.succ ≤ q.succ ↔ r.succ ≤ q.castSucc := by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      by_cases hc : r.succ ≤ q.castSucc <;> simp [hc, hiff.mpr, mt hiff.mp]
    rw [hsplit, ← add_assoc, ← ih]; ring

/-- If an Abelian representation `φ` on a finite quiver `V` is King `ζ`-stable, then `V` is
nonempty, `ActiveVertex φ` is weakly connected, and there exists a flow `x : Total V → ℝ`
vanishing on zero arrows of `φ`, strictly positive on non-vanishing arrows of `φ`, and satisfying
`boundaryMap₁ V x = -ζ`. -/
theorem exists_circulation_of_isKingStable_abelian {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {ζ : V → ℝ}
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    (hstab : TauCeti.IsKingStable ζ φ.toQuiverRep) :
    (Nonempty V ∧ IsWeaklyConnected (ActiveVertex φ)) ∧
      ∃ x : Total V → ℝ,
        (∀ a : Total V,
          (φ a.left a.right a.hom = 0 → x a = 0) ∧
            (φ a.left a.right a.hom ≠ 0 → 0 < x a)) ∧
        boundaryMap₁ V x = -ζ := by
  classical
  have hcard_pos : 0 < Fintype.card V := by
    by_contra h0; rw [not_lt, Nat.le_zero, Fintype.card_eq_zero_iff] at h0
    have ht := hstab.1.1; rw [TauCeti.QuiverSubrep.totalDim_top] at ht
    simp [Finset.univ_eq_empty] at ht
  have hneV : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hsum_zeta : (∑ i : V, ζ i) = 0 := by
    have ht := hstab.1.2.1; rw [TauCeti.kingPairing_top] at ht
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [dimVector_toQuiverRep φ i, Nat.cast_one, mul_one]).symm.trans ht
  have hconn : IsWeaklyConnected (ActiveVertex φ) := by
    rw [isWeaklyConnected_def]; refine ⟨fun u v ↦ ?_⟩; by_contra hnot
    let G := TauCeti.Quiver.underlyingGraph (ActiveVertex φ)
    let S : Finset V := Finset.univ.filter fun w ↦ G.Reachable u ⟨w⟩
    let Sc : Finset V := Sᶜ
    have huS : u.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
    have hvS : v.val ∉ S := fun hv ↦ hnot (Finset.mem_filter.mp hv).2
    have hvSc : v.val ∈ Sc := Finset.mem_compl.mpr hvS
    have huSc : u.val ∉ Sc := fun hu ↦ (Finset.mem_compl.mp hu) huS
    have hS_cl : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ S → a.right ∈ S := by
      intro a hne hl; by_cases hlr : a.left = a.right
      · rwa [← hlr]
      · have hadj : G.Adj ⟨a.left⟩ ⟨a.right⟩ := TauCeti.Quiver.underlyingGraph_adj.mpr
          ⟨fun h ↦ hlr (congrArg ActiveVertex.val h), Or.inl ⟨⟨a.hom, hne⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hl).2.trans hadj.reachable⟩
    have hSc_cl : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ Sc → a.right ∈ Sc := by
      intro a hne hl; refine Finset.mem_compl.mpr fun hr ↦ (Finset.mem_compl.mp hl) ?_
      by_cases hlr : a.left = a.right
      · rwa [hlr]
      · have hadj : G.Adj ⟨a.right⟩ ⟨a.left⟩ := TauCeti.Quiver.underlyingGraph_adj.mpr
          ⟨fun h ↦ hlr (congrArg ActiveVertex.val h.symm), Or.inr ⟨⟨a.hom, hne⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hr).2.trans hadj.reachable⟩
    have hlt1 := hstab.2 (abelianSubrepOfSet φ (S : Set V) hS_cl)
      (bot_lt_abelianSubrepOfSet φ hS_cl huS) (abelianSubrepOfSet_lt_top φ hS_cl hvS)
    have hlt2 := hstab.2 (abelianSubrepOfSet φ (Sc : Set V) hSc_cl)
      (bot_lt_abelianSubrepOfSet φ hSc_cl hvSc) (abelianSubrepOfSet_lt_top φ hSc_cl huSc)
    rw [kingPairing_abelianSubrepOfSet] at hlt1 hlt2
    linarith [Finset.sum_add_sum_compl S ζ]
  refine ⟨⟨hneV, hconn⟩, ?_⟩
  by_cases hsub : Subsingleton V
  · have hzeta0 : ζ = 0 := funext fun i ↦ by
      have huniq : (Finset.univ : Finset V) = {i} := Finset.ext fun j ↦ by simp [hsub.elim j i]
      rwa [huniq, Finset.sum_singleton] at hsum_zeta
    refine ⟨fun a ↦ if φ a.left a.right a.hom = 0 then 0 else 1,
      fun a ↦ ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩, ?_⟩
    ext i; rw [hzeta0, Pi.neg_apply, Pi.zero_apply, neg_zero, boundaryMap₁_apply]
    simp [fun a : Total V ↦ hsub.elim a.right i, fun a : Total V ↦ hsub.elim a.left i]
  · let QE := ActiveVertex φ
    let W : Submodule ℝ (QE → ℝ) := LinearMap.ker (boundaryMap₀ QE)
    have hw₀_mem : (fun q : QE ↦ -ζ q.val) ∈ W := by
      rw [LinearMap.mem_ker, boundaryMap₀_apply, Finset.sum_neg_distrib]
      have heq : (∑ q : QE, ζ q.val) = ∑ i : V, ζ i := Equiv.sum_comp (ActiveVertex.equiv φ) ζ
      rw [heq, hsum_zeta, neg_zero]
    let w₀ : W := ⟨fun q ↦ -ζ q.val, hw₀_mem⟩
    let B : (Total QE → ℝ) →ₗ[ℝ] W :=
      (boundaryMap₁ QE).codRestrict W (fun y ↦ boundaryMap₀_boundaryMap₁ QE y)
    have hB_surj : LinearMap.range B = ⊤ := by
      rw [eq_top_iff]; rintro ⟨u, hu⟩ -
      have hexact := (range_boundaryMap₁_eq_ker_boundaryMap₀_iff (V := QE)).mpr hconn
      rcases (hexact.symm ▸ hu : u ∈ LinearMap.range (boundaryMap₁ QE)) with ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    let Bc : (Total QE → ℝ) →L[ℝ] W := B.toContinuousLinearMap
    obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective Bc hB_surj
    let P : Set (Total QE → ℝ) := {y | ∀ e : Total QE, 0 < y e}
    have hP_open : IsOpen P := by
      rw [show P = ⋂ e : Total QE, (fun y : Total QE → ℝ ↦ y e) ⁻¹' Set.Ioi 0 by ext; simp [P]]
      exact isOpen_iInter_of_finite fun e ↦ isOpen_Ioi.preimage (continuous_apply e)
    let C : Set W := B '' P
    have hP_conv : Convex ℝ P := by
      rw [show P = Set.univ.pi (fun _ : Total QE ↦ Set.Ioi (0 : ℝ)) by ext; simp [P]]
      exact convex_pi fun _ _ ↦ convex_Ioi 0
    have hC_conv : Convex ℝ C := hP_conv.linear_image B
    have hC_open : IsOpen C := by
      rw [isOpen_iff_mem_nhds]; rintro w ⟨y, hyP, rfl⟩
      let g : W → (Total QE → ℝ) := fun w' ↦ y + R (w' - B y)
      have hg : Continuous g :=
        continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
      have hnhds : g ⁻¹' P ∈ 𝓝 (B y) := hg.continuousAt.preimage_mem_nhds
        (by rw [show g (B y) = y by simp [g]]; exact hP_open.mem_nhds hyP)
      refine Filter.mem_of_superset hnhds fun w' hw' ↦ ⟨g w', Set.mem_preimage.mp hw', ?_⟩
      have hBcR : Bc (R (w' - B y)) = w' - B y := DFunLike.congr_fun hR (w' - B y)
      change Bc (y + R (w' - B y)) = w'; rw [map_add, hBcR]
      exact add_sub_cancel (B y) w'
    have hw₀_in_C : w₀ ∈ C := by
      by_contra hw₀_not
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC_conv hC_open hw₀_not
      let ℓ : StrongDual ℝ W := -f
      have hℓ_lt : ∀ c ∈ C, ℓ w₀ < ℓ c := fun c hc ↦ neg_lt_neg (hf c hc)
      have hc₁_mem : B (fun _ ↦ 1) ∈ C := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
      have hcone : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C := by
        rintro _ ⟨y, hy, rfl⟩ t ht; exact ⟨t • y, fun e ↦ mul_pos ht (hy e), map_smul B t y⟩
      have hℓ_nonneg : ∀ c ∈ C, 0 ≤ ℓ c := fun c hc ↦ by
        by_contra hneg; push Not at hneg
        have hdenom : 0 < -ℓ c := neg_pos.mpr hneg
        let t : ℝ := (|ℓ w₀| + 1) / (-ℓ c) + 1
        have hlt := hℓ_lt (t • c)
          (hcone c hc t (add_pos (div_pos (by positivity) hdenom) zero_lt_one))
        rw [map_smul, smul_eq_mul] at hlt
        have hmul : t * (-ℓ c) = |ℓ w₀| + 1 + (-ℓ c) := by
          dsimp only [t]; rw [add_mul, one_mul, div_mul_cancel₀ _ hdenom.ne']
        linarith [neg_abs_le (ℓ w₀)]
      have hℓ_w₀_nonpos : ℓ w₀ ≤ 0 := by
        by_contra hpos; push Not at hpos
        rcases eq_or_lt_of_le (hℓ_nonneg _ hc₁_mem) with heq | hpos_c1
        · linarith [hℓ_lt _ hc₁_mem]
        · let t : ℝ := ℓ w₀ / (2 * ℓ (B (fun _ ↦ 1)))
          have hlt := hℓ_lt _ (hcone _ hc₁_mem t (div_pos hpos (by linarith)))
          rw [map_smul, smul_eq_mul] at hlt
          have hval : t * ℓ (B (fun _ ↦ 1)) = ℓ w₀ / 2 := by dsimp [t]; field_simp
          linarith
      have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by have := hℓ_lt _ hc₁_mem; simp [h0] at this
      obtain ⟨v₀⟩ := hneV
      let projW : (QE → ℝ) →ₗ[ℝ] W :=
        { toFun u := ⟨fun q ↦ u q - if q = ⟨v₀⟩ then ∑ r : QE, u r else 0, by
            rw [LinearMap.mem_ker, boundaryMap₀_apply, Finset.sum_sub_distrib]; simp⟩
          map_add' u₁ u₂ := Subtype.ext <| funext fun q ↦ by
            change (u₁ q + u₂ q) - (if q = ⟨v₀⟩ then ∑ r : QE, (u₁ r + u₂ r) else 0) =
              (u₁ q - if q = ⟨v₀⟩ then ∑ r : QE, u₁ r else 0) +
                (u₂ q - if q = ⟨v₀⟩ then ∑ r : QE, u₂ r else 0)
            rw [Finset.sum_add_distrib]; split_ifs <;> ring
          map_smul' c u := Subtype.ext <| funext fun q ↦ by
            change c * u q - (if q = ⟨v₀⟩ then ∑ r : QE, c * u r else 0) =
              c * (u q - if q = ⟨v₀⟩ then ∑ r : QE, u r else 0)
            rw [← Finset.mul_sum]; split_ifs <;> ring }
      have hprojW_id : ∀ w : W, projW w.1 = w := fun ⟨u, hu⟩ ↦ by
        rw [LinearMap.mem_ker, boundaryMap₀_apply] at hu; ext q; simp [projW, hu]
      let L : (QE → ℝ) →ₗ[ℝ] ℝ := ℓ.toLinearMap.comp projW
      let y : V → ℝ := fun i ↦ L (Pi.single ⟨i⟩ 1)
      have hℓ_eq : ∀ w : W, ℓ w = ∑ i : V, w.1 ⟨i⟩ * y i := fun w ↦ by
        conv_lhs => change ℓ.toLinearMap w; rw [← hprojW_id w]
        change L w.1 = _
        have hu_sum : w.1 = ∑ q : QE, w.1 q • Pi.single q 1 := by
          ext q; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hu_sum]
        rw [map_sum]; simp only [map_smul, smul_eq_mul]
        exact (Equiv.sum_comp (ActiveVertex.equiv φ).symm
          (fun q ↦ w.1 q * L (Pi.single q 1))).symm
      have hy_nonconst : ∃ i j : V, y i ≠ y j := by
        by_contra hconst; push Not at hconst; apply hℓ_ne; ext w
        change ℓ w = 0; rw [hℓ_eq w]
        have hw_ker : boundaryMap₀ QE w.1 = 0 := w.2
        rw [boundaryMap₀_apply] at hw_ker
        have hw0 : (∑ i : V, w.1 ⟨i⟩) = 0 :=
          (Equiv.sum_comp (ActiveVertex.equiv φ).symm w.1).trans hw_ker
        calc (∑ i : V, w.1 ⟨i⟩ * y i) = ∑ i : V, w.1 ⟨i⟩ * y v₀ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hconst i v₀]
          _ = (∑ i : V, w.1 ⟨i⟩) * y v₀ := (Finset.sum_mul _ _ _).symm
          _ = 0 := by rw [hw0, zero_mul]
      have hy_mono : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → y a.left ≤ y a.right := by
        intro a hne
        let e : Total QE := ⟨⟨a.left⟩, ⟨a.right⟩, ⟨a.hom, hne⟩⟩
        let K1 : ℝ := L (boundaryMap₁ QE (fun _ ↦ 1))
        have hstep : L (boundaryMap₁ QE (Pi.single e 1)) = y a.right - y a.left := by
          rw [boundaryMap₁_single, map_sub]
        by_contra hlt; push Not at hlt
        let eps : ℝ := (y a.left - y a.right) / (2 * (|K1| + 1))
        have heps_pos : 0 < eps := div_pos (by linarith) (by positivity)
        let z : Total QE → ℝ := Pi.single e 1 + fun _ ↦ eps
        have hzP : z ∈ P := fun e' ↦ by
          simp only [z, Pi.add_apply, Pi.single_apply]; split_ifs <;> linarith
        have hnn := hℓ_nonneg (B z) ⟨z, hzP, rfl⟩
        have hval : ℓ (B z) = (y a.right - y a.left) + eps * K1 := by
          change ℓ.toLinearMap (B z) = _; rw [← congrArg ℓ.toLinearMap (hprojW_id (B z))]
          change L (boundaryMap₁ QE (Pi.single e 1 + fun _ ↦ eps)) = _
          have hc : (fun _ : Total QE ↦ eps) = eps • (fun _ ↦ (1 : ℝ)) := by ext; simp
          rw [hc, map_add, map_smul, map_add, map_smul, hstep, smul_eq_mul]
        have hbound : eps * K1 ≤ eps * (|K1| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self K1]) heps_pos.le
        have hhalf : eps * (|K1| + 1) = (y a.left - y a.right) / 2 := by dsimp [eps]; field_simp
        linarith
      let vals : Finset ℝ := Finset.univ.image y
      have hcard_ge2 : 2 ≤ vals.card := by
        obtain ⟨i, j, hij⟩ := hy_nonconst
        exact Finset.one_lt_card_iff.mpr ⟨y i, y j, Finset.mem_image_of_mem y (Finset.mem_univ i),
          Finset.mem_image_of_mem y (Finset.mem_univ j), hij⟩
      obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, vals.card = n + 1 := ⟨vals.card - 1, by omega⟩
      let vIso : Fin (n + 1) ≃o vals := vals.orderIsoOfFin hn_eq
      let v : Fin (n + 1) → ℝ := fun k ↦ (vIso k).1
      have hy_tel : ∀ i : V, y i = v 0 +
          ∑ r : Fin n, if v r.succ ≤ y i then v r.succ - v r.castSucc else 0 := fun i ↦ by
        let yi : vals := ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
        let idx : Fin (n + 1) := vIso.symm yi
        have hv_idx : v idx = y i := congrArg Subtype.val (vIso.apply_symm_apply yi)
        conv_lhs => rw [← hv_idx, fin_orderIso_telescope v idx]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hiff : r.succ ≤ idx ↔ v r.succ ≤ y i :=
          hv_idx ▸ ⟨fun h ↦ vIso.monotone h, fun h ↦ vIso.le_iff_le.mp h⟩
        by_cases hc : r.succ ≤ idx
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
      have hℓ_w0 : ℓ w₀ = ∑ r : Fin n, (v r.succ - v r.castSucc) *
          (∑ i ∈ Finset.univ.filter (fun i : V ↦ v r.succ ≤ y i), (-ζ i)) := by
        rw [hℓ_eq w₀]
        simp_rw [show ∀ i : V, w₀.1 ⟨i⟩ * y i = (-ζ i) * y i from fun _ ↦ rfl]
        have hterm : (∑ i : V, (-ζ i) * y i) = ∑ i : V, ((-ζ i) * v 0 +
            ∑ r : Fin n, if v r.succ ≤ y i then (-ζ i) * (v r.succ - v r.castSucc) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            conv_lhs => rw [hy_tel i]
            rw [mul_add, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
          hsum_zeta, neg_zero, zero_mul, zero_add, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hpos_sum : 0 < ℓ w₀ := by
        rw [hℓ_w0]
        refine Finset.sum_pos (fun r _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        let Sr : Finset V := Finset.univ.filter fun i : V ↦ v r.succ ≤ y i
        obtain ⟨i₁, _, hi₁_eq⟩ := Finset.mem_image.mp (vIso r.succ).2
        obtain ⟨i₀, _, hi₀_eq⟩ := Finset.mem_image.mp (vIso 0).2
        have hi₀_not : i₀ ∉ Sr := by
          rw [Finset.mem_filter, not_and, not_le]; intro _
          have hlt : v 0 < v r.succ := vIso.strictMono (Fin.succ_pos r)
          change y i₀ = v 0 at hi₀_eq; linarith
        have hSr_cl : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → a.left ∈ Sr → a.right ∈ Sr :=
          fun a hne hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hl).2.trans (hy_mono a hne)⟩
        have hking_lt := hstab.2 (abelianSubrepOfSet φ (Sr : Set V) hSr_cl)
          (bot_lt_abelianSubrepOfSet φ hSr_cl
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_eq.ge⟩))
          (abelianSubrepOfSet_lt_top φ hSr_cl hi₀_not)
        rw [kingPairing_abelianSubrepOfSet] at hking_lt
        exact mul_pos (sub_pos.mpr (vIso.strictMono r.castSucc_lt_succ))
          (by rw [Finset.sum_neg_distrib]; linarith)
      linarith
    rcases hw₀_in_C with ⟨yE, hyE_pos, hyE_eq⟩
    let x : Total V → ℝ := fun a ↦
      if h : φ a.left a.right a.hom ≠ 0 then yE ⟨⟨a.left⟩, ⟨a.right⟩, ⟨a.hom, h⟩⟩ else 0
    refine ⟨x, fun a ↦ ⟨fun h0 ↦ by simp [x, h0], fun hne ↦ by
      dsimp only [x]; rw [dite_eq_left hne]; exact hyE_pos _⟩, ?_⟩
    ext i; have hi : boundaryMap₁ QE yE ⟨i⟩ = -ζ i := congrFun (congrArg Subtype.val hyE_eq) ⟨i⟩
    rw [Pi.neg_apply, ← hi, boundaryMap₁_apply, boundaryMap₁_apply]
    have hx_emb (e : Total QE) : x ⟨e.left.val, e.right.val, e.hom.1⟩ = yE e := dite_eq_left e.hom.2
    let emb : Total QE ↪ Total V := ⟨fun e ↦ ⟨e.left.val, e.right.val, e.hom.1⟩, by
      rintro ⟨⟨_⟩, ⟨_⟩, ⟨_, _⟩⟩ ⟨⟨_⟩, ⟨_⟩, ⟨_, _⟩⟩ h; cases h; rfl⟩
    have hemb_apply (e : Total QE) : emb e = ⟨e.left.val, e.right.val, e.hom.1⟩ := rfl
    have hsum_eq (PV : Total V → Prop) [DecidablePred PV] :
        (∑ a : Total V, if PV a then x a else 0) =
          ∑ e : Total QE, if PV (emb e) then yE e else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [hemb_apply]
        by_cases hp : PV ⟨e.left.val, e.right.val, e.hom.1⟩ <;> simp [hp, hx_emb]
      · intro a _ ha_not; by_cases hp : PV a
        · rw [ite_eq_left hp]; exact dite_eq_right fun hne ↦ ha_not (Finset.mem_map.mpr
            ⟨⟨⟨a.left⟩, ⟨a.right⟩, ⟨a.hom, hne⟩⟩, Finset.mem_univ _, rfl⟩)
        · exact ite_eq_right hp
    rw [hsum_eq (·.right = i), hsum_eq (·.left = i)]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;> rw [hemb_apply]
    · by_cases h : e.right.val = i
      · rw [ite_eq_left h, ite_eq_left (ActiveVertex.ext h)]
      · rw [ite_eq_right h, ite_eq_right fun heq ↦ h (congrArg ActiveVertex.val heq)]
    · by_cases h : e.left.val = i
      · rw [ite_eq_left h, ite_eq_left (ActiveVertex.ext h)]
      · rw [ite_eq_right h, ite_eq_right fun heq ↦ h (congrArg ActiveVertex.val heq)]

/-- Real vertex gauge transformation `g_i = exp(u_i)` in `TauCeti.GaugeGroup ℂ`. -/
noncomputable def expAbelianGauge {V : Type u} (u : V → ℝ) :
    TauCeti.GaugeGroup ℂ (fun _ : V ↦ Fin 1 → ℂ) := fun i ↦
  { toFun v := (Real.exp (u i) : ℂ) • v, invFun v := (Real.exp (-u i) : ℂ) • v
    map_add' _ _ := smul_add _ _ _, map_smul' c v := smul_comm _ c v
    left_inv v := by
      dsimp only; rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one, one_smul]
    right_inv v := by
      dsimp only; rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, Complex.ofReal_one, one_smul] }

private theorem arrowNormSq_expAbelianGauge_smul {V : Type u} [Quiver.{v} V] (u : V → ℝ)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) (a : Total V) :
    arrowNormSq ((expAbelianGauge u • φ) a.left a.right a.hom) =
      arrowNormSq (φ a.left a.right a.hom) * Real.exp (2 * (u a.right - u a.left)) := by
  rw [arrowNormSq_abelian, arrowNormSq_abelian]
  have happ : (expAbelianGauge u • φ) a.left a.right a.hom 1 0 =
      (Real.exp (u a.right) : ℂ) * ((Real.exp (-u a.left) : ℂ) * φ a.left a.right a.hom 1 0) := by
    rw [TauCeti.RepSpace.gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change ((Real.exp (u a.right) : ℂ) •
      φ a.left a.right a.hom ((Real.exp (-u a.left) : ℂ) • 1)) 0 = _
    rw [map_smul]; simp
  rw [happ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (u a.right) ^ 2 * Real.exp (-u a.left) ^ 2 =
      Real.exp (2 * (u a.right - u a.left)) := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [show (Real.exp (u a.right) * (Real.exp (-u a.left) * ‖φ a.left a.right a.hom 1 0‖)) ^ 2 =
    ‖φ a.left a.right a.hom 1 0‖ ^ 2 * (Real.exp (u a.right) ^ 2 * Real.exp (-u a.left) ^ 2)
    by ring, hexp]

private theorem exp_term_coercive {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (t : ℝ) :
    min (2 * x) m * |t| - (x ^ 2 / m + m) ≤ m * Real.exp (2 * t) - 2 * x * t := by
  have hc1 : min (2 * x) m ≤ 2 * x := min_le_left _ _
  have hc2 : min (2 * x) m ≤ m := min_le_right _ _
  by_cases ht : t ≤ 0
  · rw [abs_of_nonpos ht]; have hC : 0 ≤ x ^ 2 / m + m := by positivity
    nlinarith [mul_nonneg hm.le (Real.exp_pos (2 * t)).le]
  · push Not at ht; rw [abs_of_pos ht]
    have hsq : (1 + t) ^ 2 ≤ Real.exp (2 * t) := by
      rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [← Real.exp_add]; ring_nf, sq]
      exact mul_self_le_mul_self (by positivity) (by linarith [Real.add_one_le_exp t])
    have hmt : m * (1 + t) ^ 2 ≤ m * Real.exp (2 * t) := mul_le_mul_of_nonneg_left hsq hm.le
    have hdiff : (m * (1 + t) ^ 2 - 2 * x * t) - (m * t - (x ^ 2 / m + m)) =
        m * (t - x / m) ^ 2 + m * t + 2 * m := by field_simp; ring
    nlinarith [mul_nonneg hm.le (sq_nonneg (t - x / m))]

private theorem continuous_sum_finset {X α : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private theorem abelian_dterm_subrep_pairing {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] [Nonempty V] {ζ : V → ℝ}
    {ψ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)} (hD : IsDTermSolution ζ ψ)
    (N : TauCeti.QuiverSubrep ψ.toQuiverRep) :
    0 < (⊤ : TauCeti.QuiverSubrep ψ.toQuiverRep).totalDim ∧
      TauCeti.kingPairing ζ (⊤ : TauCeti.QuiverSubrep ψ.toQuiverRep) = 0 ∧
      TauCeti.kingPairing ζ N = -∑ a : Total V,
        if a.left ∉ abelianSupport N ∧ a.right ∈ abelianSupport N
        then arrowNormSq (ψ a.left a.right a.hom) else 0 := by
  classical
  have hdim_pos : 0 < (⊤ : TauCeti.QuiverSubrep ψ.toQuiverRep).totalDim := by
    rw [TauCeti.QuiverSubrep.totalDim_top]
    have hsum : (∑ a : V, TauCeti.dimVector ψ.toQuiverRep a) = Fintype.card V := by
      simp_rw [dimVector_toQuiverRep ψ]; simp
    have := Fintype.card_pos (α := V); omega
  have htop0 : TauCeti.kingPairing ζ (⊤ : TauCeti.QuiverSubrep ψ.toQuiverRep) = 0 := by
    rw [TauCeti.kingPairing_top, show (∑ a : V, ζ a * (TauCeti.dimVector ψ.toQuiverRep a : ℝ)) =
        ∑ i : V, ((1 : ℕ) : ℝ) * ζ i from
      Finset.sum_congr rfl fun i _ ↦ by rw [dimVector_toQuiverRep ψ i]; ring]
    exact sum_dim_mul_zeta_eq_zero_of_isDTermSolution hD
  let S : Finset V := abelianSupport N
  have hflow := (isDTermSolution_abelian_iff_boundaryMap₁ ζ ψ).mp hD
  have hno_out : ∀ a : Total V, ψ a.left a.right a.hom ≠ 0 → ¬ (a.left ∈ S ∧ a.right ∉ S) :=
    fun a hne ⟨hl, hr⟩ ↦ hr (mem_abelianSupport_right_of_ne_zero N hne hl)
  have hpair : TauCeti.kingPairing ζ N =
      -∑ i ∈ S, boundaryMap₁ V (fun a ↦ arrowNormSq (ψ a.left a.right a.hom)) i := by
    rw [kingPairing_abelian_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi := congrFun hflow i; rw [Pi.neg_apply] at hi; linarith
  rw [hpair, sum_boundaryMap₁_subset]
  have hout0 : (∑ a : Total V,
      if a.left ∈ S ∧ a.right ∉ S then arrowNormSq (ψ a.left a.right a.hom) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      split_ifs with h
      · exact arrowNormSq_eq_zero_iff.mpr (by by_contra hne; exact hno_out a hne h)
      · rfl
  exact ⟨hdim_pos, htop0, by linarith⟩

/-- Support and complement nonemptiness for any proper nontrivial Abelian subrepresentation. -/
theorem proper_subrep_support_nonempty {V : Type u} [Quiver.{v} V] [Fintype V]
    [DecidableEq V] {ψ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)}
    {N : TauCeti.QuiverSubrep ψ.toQuiverRep} (hbot : ⊥ < N) (htop : N < ⊤) :
    (abelianSupport N).Nonempty ∧ (Finset.univ \ abelianSupport N).Nonempty := by
  refine ⟨?_, ?_⟩ <;> by_contra hemp
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hbot.ne' (TauCeti.QuiverSubrep.ext fun i ↦ (toSubmodule_eq_bot_or_top_abelian N i).elim
      id fun ht ↦ (Finset.notMem_empty i (hemp ▸ (mem_abelianSupport_iff N i).mpr ht)).elim)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact htop.ne (TauCeti.QuiverSubrep.ext fun i ↦
      (mem_abelianSupport_iff N i).mp (hemp (Finset.mem_univ i)))

/-- **Abelian Kempf–Ness equivalence**: on a nonempty finite quiver `V`, an Abelian complex
representation `φ` is King `ζ`-stable if and only if `ActiveVertex φ` is weakly connected and `φ`
lies in the `TauCeti.GaugeGroup` orbit of a solution to `IsDTermSolution ζ`. -/
theorem isKingStable_abelian_iff_exists_gauge_isDTermSolution {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] [Nonempty V]
    (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    TauCeti.IsKingStable ζ φ.toQuiverRep ↔
      IsWeaklyConnected (ActiveVertex φ) ∧
        ∃ g : TauCeti.GaugeGroup ℂ (fun _ : V ↦ Fin 1 → ℂ), IsDTermSolution ζ (g • φ) := by
  classical
  constructor
  · intro hstab
    obtain ⟨⟨_, hconn⟩, x, hx_spec, hx_bd⟩ := exists_circulation_of_isKingStable_abelian hstab
    refine ⟨hconn, ?_⟩
    let E : Finset (Total V) := Finset.univ.filter fun a ↦ φ a.left a.right a.hom ≠ 0
    by_cases hE : E.Nonempty
    · let F : (V → ℝ) → ℝ := fun u ↦ ∑ a ∈ E,
        (arrowNormSq (φ a.left a.right a.hom) * Real.exp (2 * (u a.right - u a.left)) -
          2 * x a * (u a.right - u a.left))
      have hF_shift : ∀ (u : V → ℝ) (c : ℝ), F (fun i ↦ u i + c) = F u := fun u c ↦
        Finset.sum_congr rfl fun a _ ↦ by
          rw [show (u a.right + c) - (u a.left + c) = u a.right - u a.left by ring]
      have hF_cont : Continuous F :=
        continuous_sum_finset fun a _ ↦
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul
              ((continuous_apply a.right).sub (continuous_apply a.left))))).sub
            (continuous_const.mul ((continuous_apply a.right).sub (continuous_apply a.left)))
      let c_fn : Total V → ℝ := fun a ↦ min (2 * x a) (arrowNormSq (φ a.left a.right a.hom))
      let C_fn : Total V → ℝ := fun a ↦
        x a ^ 2 / arrowNormSq (φ a.left a.right a.hom) + arrowNormSq (φ a.left a.right a.hom)
      obtain ⟨a_min, ha_minE, hc_min⟩ := E.exists_min_image c_fn hE
      let c₀ : ℝ := c_fn a_min
      have hc₀_pos : 0 < c₀ := by
        have hne := (Finset.mem_filter.mp ha_minE).2
        exact lt_min (by linarith [(hx_spec a_min).2 hne]) (arrowNormSq_pos_iff.mpr hne)
      let C_tot : ℝ := ∑ a ∈ E, C_fn a
      have hF_lower : ∀ u : V → ℝ,
          c₀ * (∑ a ∈ E, |u a.right - u a.left|) - C_tot ≤ F u := fun u ↦ by
        dsimp only [F, C_tot]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hne := (Finset.mem_filter.mp ha).2
        have h1 := exp_term_coercive (arrowNormSq_pos_iff.mpr hne) ((hx_spec a).2 hne)
          (u a.right - u a.left)
        linarith [mul_le_mul_of_nonneg_right (hc_min a ha) (abs_nonneg (u a.right - u a.left))]
      have hwalk_len : ∀ (u : V → ℝ) {q₁ q₂ : ActiveVertex φ}
          (w : (TauCeti.Quiver.underlyingGraph (ActiveVertex φ)).Walk q₁ q₂),
          |u q₂.val - u q₁.val| ≤ (w.length : ℝ) * ∑ a ∈ E, |u a.right - u a.left| := by
        intro u q₁ q₂ w; induction w with
        | nil => simp
        | @cons p q r hadj _ ih =>
          have hmemE : ∀ {x y : ActiveVertex φ} (h : x ⟶ y),
              |u y.val - u x.val| ≤ ∑ a ∈ E, |u a.right - u a.left| := fun e ↦
            Finset.single_le_sum (f := fun a : Total V ↦ |u a.right - u a.left|)
              (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨_, _, e.1⟩ : Total V), e.2⟩)
          have hstep : |u q.val - u p.val| ≤ ∑ a ∈ E, |u a.right - u a.left| := by
            rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
            cases hadj.2 with
            | inl h => obtain ⟨e⟩ := h; exact hmemE e
            | inr h => obtain ⟨e⟩ := h; rw [abs_sub_comm]; exact hmemE e
          have htri : |u r.val - u p.val| ≤ |u r.val - u q.val| + |u q.val - u p.val| := by
            simpa [sub_add_sub_cancel] using abs_add_le (u r.val - u q.val) (u q.val - u p.val)
          rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
      have hpair_diff : ∀ (u : V → ℝ) (i j : V),
          |u j - u i| ≤ (Fintype.card V : ℝ) * ∑ a ∈ E, |u a.right - u a.left| := fun u i j ↦ by
        obtain ⟨w₀⟩ := hconn.preconnected ⟨i⟩ ⟨j⟩
        have hle := w₀.bypass_isPath.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_congr (ActiveVertex.equiv φ)] at hle
        exact (hwalk_len u w₀.bypass).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : w₀.bypass.length ≤ Fintype.card V))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      let H : Set (V → ℝ) := {u | ∑ i : V, u i = 0}
      have hH_closed : IsClosed H :=
        isClosed_eq (continuous_sum_finset fun i _ ↦ continuous_apply i) continuous_const
      have hN_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
      let c₁ : ℝ := c₀ / Fintype.card V
      have hc₁_pos : 0 < c₁ := div_pos hc₀_pos hN_pos
      have hnorm_le : ∀ u ∈ H, c₁ * ‖u‖ - C_tot ≤ F u := fun u hu ↦ by
        have hsup : ‖u‖ ≤ (Fintype.card V : ℝ) * ∑ a ∈ E, |u a.right - u a.left| := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hN_pos.le
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
          intro i; rw [Real.norm_eq_abs]
          have hsum_ui : (Fintype.card V : ℝ) * u i = ∑ j : V, (u i - u j) := by
            rw [Finset.sum_sub_distrib, hu, sub_zero, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
          have habs_ui : (Fintype.card V : ℝ) * |u i| ≤ ∑ j : V, |u i - u j| := by
            rw [← abs_of_pos hN_pos, ← abs_mul, hsum_ui]; exact Finset.abs_sum_le_sum_abs _ _
          have hsum_bd : (∑ j : V, |u i - u j|) ≤
              (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) *
                ∑ a ∈ E, |u a.right - u a.left|) :=
            (Finset.sum_le_sum fun j _ ↦ hpair_diff u j i).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
          exact le_of_mul_le_mul_left (habs_ui.trans hsum_bd) hN_pos
        have hmul : c₁ * ‖u‖ ≤ c₀ * ∑ a ∈ E, |u a.right - u a.left| := by
          dsimp [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
          linarith [mul_le_mul_of_nonneg_left hsup hc₀_pos.le]
        linarith [hF_lower u]
      let Rrad : ℝ := (|F 0| + |C_tot| + 1) / c₁
      let K : Set (V → ℝ) := H ∩ Metric.closedBall 0 Rrad
      have h0K : (0 : V → ℝ) ∈ K :=
        ⟨by simp [H], Metric.mem_closedBall.mpr (by rw [dist_self]; dsimp only [Rrad]; positivity)⟩
      obtain ⟨uStar, _, hminK⟩ :=
        ((isCompact_closedBall (0 : V → ℝ) Rrad).inter_left hH_closed).exists_isMinOn
          ⟨0, h0K⟩ hF_cont.continuousOn
      have hmin_all : ∀ u : V → ℝ, F uStar ≤ F u := fun u ↦ by
        let avg : ℝ := (∑ j : V, u j) / Fintype.card V
        let uH : V → ℝ := fun j ↦ u j - avg
        have huH_mem : uH ∈ H := by
          simp only [H, Set.mem_ofPred_eq, uH, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, avg, mul_div_cancel₀ _ hN_pos.ne', sub_self]
        rw [← (by simpa [uH, sub_eq_add_neg] using hF_shift u (-avg) : F uH = F u)]
        by_cases hball : uH ∈ Metric.closedBall 0 Rrad
        · exact hminK ⟨huH_mem, hball⟩
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
          have hcr : |F 0| + |C_tot| + 1 < c₁ * ‖uH‖ := by
            have h := mul_lt_mul_of_pos_left hball hc₁_pos
            rwa [show c₁ * Rrad = |F 0| + |C_tot| + 1 from mul_div_cancel₀ _ hc₁_pos.ne'] at h
          have hmin0 : F uStar ≤ F 0 := hminK h0K
          linarith [hnorm_le uH huH_mem, le_abs_self (F 0), le_abs_self C_tot]
      refine ⟨expAbelianGauge uStar,
        (isDTermSolution_abelian_iff_boundaryMap₁ ζ (expAbelianGauge uStar • φ)).mpr ?_⟩
      rw [← hx_bd]; ext i
      let δi : V → ℝ := Pi.single i 1
      let d_fn : Total V → ℝ := fun a ↦ δi a.right - δi a.left
      have hd_deriv : HasDerivAt (fun t : ℝ ↦ F (uStar + t • δi))
          (∑ a ∈ E, (2 * (arrowNormSq (φ a.left a.right a.hom) *
              Real.exp (2 * (uStar a.right - uStar a.left))) * d_fn a -
            2 * x a * d_fn a)) 0 := by
        have hfun : (fun t : ℝ ↦ F (uStar + t • δi)) = fun t : ℝ ↦ ∑ a ∈ E,
            (arrowNormSq (φ a.left a.right a.hom) *
              Real.exp (2 * (uStar a.right - uStar a.left) + (2 * d_fn a) * t) -
              2 * x a * ((uStar a.right - uStar a.left) + d_fn a * t)) :=
          funext fun t ↦ Finset.sum_congr rfl fun a _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d_fn]; ring_nf
        rw [hfun]; refine HasDerivAt.fun_sum fun a _ ↦ ?_
        have hlin1 : HasDerivAt
            (fun t : ℝ ↦ 2 * (uStar a.right - uStar a.left) + (2 * d_fn a) * t)
            (2 * d_fn a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * d_fn a)).const_add
            (2 * (uStar a.right - uStar a.left))
        have hexp1 : HasDerivAt
            (fun t : ℝ ↦ arrowNormSq (φ a.left a.right a.hom) *
              Real.exp (2 * (uStar a.right - uStar a.left) + (2 * d_fn a) * t))
            (2 * (arrowNormSq (φ a.left a.right a.hom) *
              Real.exp (2 * (uStar a.right - uStar a.left))) * d_fn a) 0 := by
          have hex := ((Real.hasDerivAt_exp _).comp (0 : ℝ) hlin1).const_mul
            (arrowNormSq (φ a.left a.right a.hom))
          have hcomp : (fun y : ℝ ↦ arrowNormSq (φ a.left a.right a.hom) *
              (Real.exp ∘ fun t : ℝ ↦ 2 * (uStar a.right - uStar a.left) +
                (2 * d_fn a) * t) y) =
              fun t : ℝ ↦ arrowNormSq (φ a.left a.right a.hom) *
                Real.exp (2 * (uStar a.right - uStar a.left) + (2 * d_fn a) * t) := rfl
          have hval : arrowNormSq (φ a.left a.right a.hom) *
              (Real.exp (2 * (uStar a.right - uStar a.left) + (2 * d_fn a) * 0) * (2 * d_fn a)) =
              2 * (arrowNormSq (φ a.left a.right a.hom) *
                Real.exp (2 * (uStar a.right - uStar a.left))) * d_fn a := by
            rw [mul_zero, add_zero]; ring
          exact hcomp ▸ hval ▸ hex
        have hlin2 : HasDerivAt
            (fun t : ℝ ↦ 2 * x a * ((uStar a.right - uStar a.left) + d_fn a * t))
            (2 * x a * d_fn a) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (d_fn a)).const_add
            (uStar a.right - uStar a.left)).const_mul (2 * x a)
        exact hexp1.sub hlin2
      have hloc : IsLocalMin (fun t : ℝ ↦ F (uStar + t • δi)) 0 :=
        Filter.Eventually.of_forall fun t ↦ by simpa using hmin_all (uStar + t • δi)
      have hderiv0 := hd_deriv.deriv.symm.trans hloc.deriv_eq_zero
      have hfull : (∑ a : Total V,
          (arrowNormSq ((expAbelianGauge uStar • φ) a.left a.right a.hom) * d_fn a -
            x a * d_fn a)) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ E)]
        · have h2 : 2 * (∑ a ∈ E,
              (arrowNormSq ((expAbelianGauge uStar • φ) a.left a.right a.hom) * d_fn a -
                x a * d_fn a)) = 0 := by
            rw [Finset.mul_sum, ← hderiv0]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [arrowNormSq_expAbelianGauge_smul]; ring
          linarith
        · intro a _ haE
          have h0 : φ a.left a.right a.hom = 0 := by
            by_contra hne; exact haE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [arrowNormSq_expAbelianGauge_smul, arrowNormSq_eq_zero_iff.mpr h0,
            (hx_spec a).1 h0, zero_mul, zero_mul, sub_self]
      have hbd_eq (lam : Total V → ℝ) :
          boundaryMap₁ V lam i = ∑ a : Total V, lam a * d_fn a := by
        rw [boundaryMap₁_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [d_fn, δi, Pi.single_apply]
        by_cases hr : a.right = i <;> by_cases hl : a.left = i <;> simp [hr, hl]
      rw [hbd_eq, hbd_eq]; rw [Finset.sum_sub_distrib] at hfull; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hφ0 : ∀ a : Total V, φ a.left a.right a.hom = 0 := fun a ↦ by
        by_contra hne
        exact Finset.notMem_empty a (hE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
      have hx0 : x = 0 := funext fun a ↦ (hx_spec a).1 (hφ0 a)
      have hζ0 : ζ = 0 := neg_eq_zero.mp ((hx0 ▸ hx_bd).symm.trans (map_zero _))
      refine ⟨1, (isDTermSolution_abelian_iff_boundaryMap₁ ζ (1 • φ)).mpr ?_⟩
      rw [one_smul, hζ0, neg_zero,
        show (fun a : Total V ↦ arrowNormSq (φ a.left a.right a.hom)) = 0 from
          funext fun a ↦ arrowNormSq_eq_zero_iff.mpr (hφ0 a), map_zero]
  · rintro ⟨hconn, g, hD⟩
    let ψ := g • φ
    rw [TauCeti.isKingStable_congr (TauCeti.RepSpace.isoOfSmulEq g (rfl : g • φ = ψ)) ζ,
      TauCeti.isKingStable_iff]
    obtain ⟨hdim_pos, htop0, _⟩ := abelian_dterm_subrep_pairing hD (⊤ : TauCeti.QuiverSubrep _)
    refine ⟨hdim_pos, htop0, fun N hbot htop ↦ ?_⟩
    let S : Finset V := abelianSupport N
    obtain ⟨⟨u, huS⟩, ⟨v, hvSc⟩⟩ := proper_subrep_support_nonempty hbot htop
    have hψ_ne : ∀ a : Total V, φ a.left a.right a.hom ≠ 0 → ψ a.left a.right a.hom ≠ 0 := by
      intro a hne h0; apply hne; apply LinearMap.ext; intro w
      have hw : ψ a.left a.right a.hom ((g a.left) w) = 0 := by rw [h0, LinearMap.zero_apply]
      have hg : ψ a.left a.right a.hom ((g a.left) w) =
          (g a.right) (φ a.left a.right a.hom w) := by
        change (g • φ) a.left a.right a.hom ((g a.left) w) = _
        rw [TauCeti.RepSpace.gaugeSmul_apply]; simp
      exact (g a.right).injective ((hg.symm.trans hw).trans (map_zero _).symm)
    have hno_out : ∀ a : Total V, ψ a.left a.right a.hom ≠ 0 → ¬ (a.left ∈ S ∧ a.right ∉ S) :=
      fun a hne ⟨hl, hr⟩ ↦ hr (mem_abelianSupport_right_of_ne_zero N hne hl)
    have hex_in : ∀ {q₁ q₂ : ActiveVertex φ},
        (TauCeti.Quiver.underlyingGraph (ActiveVertex φ)).Walk q₁ q₂ →
          q₁.val ∈ S → q₂.val ∉ S →
            ∃ a : Total V, a.left ∉ S ∧ a.right ∈ S ∧ ψ a.left a.right a.hom ≠ 0 := by
      intro q₁ q₂ w h₁ h₂; induction w with
      | nil => exact (h₂ h₁).elim
      | @cons p q r hadj _ ih =>
        by_cases hq : q.val ∈ S
        · exact ih hq h₂
        · rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
          cases hadj.2 with
          | inl h =>
            obtain ⟨⟨e, hne⟩⟩ := h
            exact (hno_out ⟨p.val, q.val, e⟩ (hψ_ne ⟨p.val, q.val, e⟩ hne) ⟨h₁, hq⟩).elim
          | inr h =>
            obtain ⟨⟨e, hne⟩⟩ := h
            exact ⟨⟨q.val, p.val, e⟩, hq, h₁, hψ_ne ⟨q.val, p.val, e⟩ hne⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨u⟩ ⟨v⟩
    obtain ⟨a₀, ha₀_l, ha₀_r, ha₀_ne⟩ := hex_in w huS (Finset.mem_sdiff.mp hvSc).2
    obtain ⟨_, _, hd_form⟩ := abelian_dterm_subrep_pairing hD N
    have hin_pos : 0 < ∑ a : Total V,
        if a.left ∉ S ∧ a.right ∈ S then arrowNormSq (ψ a.left a.right a.hom) else 0 :=
      Finset.sum_pos' (fun a _ ↦ by split_ifs <;> [exact arrowNormSq_nonneg _; exact le_rfl])
        ⟨a₀, Finset.mem_univ a₀,
          by rw [ite_eq_left ⟨ha₀_l, ha₀_r⟩]; exact arrowNormSq_pos_iff.mpr ha₀_ne⟩
    linarith

/-- For generic Fayet–Iliopoulos parameters `ζ` (non-zero sum on every proper nonempty vertex
subset), an Abelian representation `φ` is King `ζ`-stable iff its `TauCeti.GaugeGroup` orbit
contains a D-term solution. -/
theorem isKingStable_abelian_iff_exists_gauge_isDTermSolution_of_generic {V : Type u}
    [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] [Nonempty V]
    {ζ : V → ℝ} (hgen : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, ζ i ≠ 0)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    TauCeti.IsKingStable ζ φ.toQuiverRep ↔
      ∃ g : TauCeti.GaugeGroup ℂ (fun _ : V ↦ Fin 1 → ℂ), IsDTermSolution ζ (g • φ) := by
  classical
  refine ⟨fun h ↦ ((isKingStable_abelian_iff_exists_gauge_isDTermSolution ζ φ).mp h).2, ?_⟩
  rintro ⟨g, hD⟩
  let ψ := g • φ
  rw [TauCeti.isKingStable_congr (TauCeti.RepSpace.isoOfSmulEq g (rfl : g • φ = ψ)) ζ,
    TauCeti.isKingStable_iff]
  obtain ⟨hdim_pos, htop0, _⟩ := abelian_dterm_subrep_pairing hD (⊤ : TauCeti.QuiverSubrep _)
  refine ⟨hdim_pos, htop0, fun N hbot htop ↦ ?_⟩
  obtain ⟨hS_ne, hSc_ne⟩ := proper_subrep_support_nonempty hbot htop
  have hS_ne_univ : abelianSupport N ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.sdiff_self] at hSc_ne
    exact Finset.not_nonempty_empty hSc_ne
  obtain ⟨_, _, hd_form⟩ := abelian_dterm_subrep_pairing hD N
  have hpair_le : TauCeti.kingPairing ζ N ≤ 0 := by
    have hnn : 0 ≤ ∑ a : Total V,
        if a.left ∉ abelianSupport N ∧ a.right ∈ abelianSupport N
        then arrowNormSq (ψ a.left a.right a.hom) else 0 :=
      Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact arrowNormSq_nonneg _; exact le_rfl]
    linarith
  exact lt_of_le_of_ne hpair_le
    ((kingPairing_abelian_eq_sum ζ N) ▸ hgen (abelianSupport N) hS_ne hS_ne_univ)

end AbelianCirculationAndKempfNess
end Papers.arxiv_2110_06652
