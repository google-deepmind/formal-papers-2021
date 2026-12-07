module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2107_04896.CalculusBridge
public import Papers.arxiv_2107_04896.ZeroDivisors

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Analytic Function Theory in Even-Dimensional Euclidean Algebras

This module formalizes Section 6 (`\label{ss:analytic}`) of Xingde Dai and Wei Huang,
*Euclidean Algebras* (`arXiv:2107.04896v2`, 2021-07-10): algebra differentiability along the
open unit group `unitSet n`, coordinate partial derivatives `algPartialDeriv` and
`IsEuclideanAnalyticOn` functions, Cauchy–Riemann equations and harmonicity in even dimensions
`n = 2 * k`, analyticity and harmonicity of polynomials, the odd-dimensional non-harmonic
counterexample `x ^ 2` in `ℝ_{2k - 1}`, the rotationally invariant spherical probability measure
`sphereProbMeasure`, the mean value theorem, and Liouville's theorem.

## Main declarations

- **Differentiability & analyticity**: `EuclideanAlgebra.HasEuclideanDerivAt`,
  `EuclideanAlgebra.EuclideanDifferentiableAt`, `EuclideanAlgebra.EuclideanDifferentiableOn`,
  `EuclideanAlgebra.euclideanDeriv`, `EuclideanAlgebra.neBot_nhdsWithin_unitSet_zero`,
  `EuclideanAlgebra.algPartialDeriv`, `EuclideanAlgebra.HasAlgPartialDerivAt`,
  `EuclideanAlgebra.algPartialDeriv_eq_partialDeriv`,
  `EuclideanAlgebra.HasEuclideanDerivAt.hasAlgPartialDerivAt`,
  `EuclideanAlgebra.HasEuclideanDerivAt.euclideanDeriv_eq_inv_basisVec_mul`,
  `EuclideanAlgebra.IsEuclideanAnalyticOn`,
  `EuclideanAlgebra.IsEuclideanAnalyticOn.contDiffOn_coord`,
  `EuclideanAlgebra.IsEuclideanAnalyticOn.contDiffOn`,
  `EuclideanAlgebra.IsEuclideanAnalyticOn.algPartialDeriv_comm`.
- **Theorem 6.1 (`\label{thm:harmonic}`)**: `EuclideanAlgebra.cauchyRiemann_analyticOn`,
  `EuclideanAlgebra.pairwise_laplacian_analyticOn`,
  `EuclideanAlgebra.sum_algPartialDeriv_coord_eq_zero`,
  `EuclideanAlgebra.harmonicOnNhd_coord_analyticOn`, `EuclideanAlgebra.harmonicOnNhd_analyticOn`.
- **Algebraic closure & Corollary 6.1**: `EuclideanAlgebra.hasEuclideanDerivAt_const`,
  `EuclideanAlgebra.hasEuclideanDerivAt_id`, `EuclideanAlgebra.HasEuclideanDerivAt.add`,
  `EuclideanAlgebra.HasEuclideanDerivAt.sub`, `EuclideanAlgebra.HasEuclideanDerivAt.neg`,
  `EuclideanAlgebra.HasEuclideanDerivAt.const_smul`, `EuclideanAlgebra.HasEuclideanDerivAt.mul`,
  `EuclideanAlgebra.hasEuclideanDerivAt_pow`,
  `EuclideanAlgebra.hasEuclideanDerivAt_eval_polynomial`,
  `EuclideanAlgebra.polynomial_isEuclideanAnalyticOn`,
  `EuclideanAlgebra.exists_mvPolynomial_eval_coord_polynomial`,
  `EuclideanAlgebra.corollary_poly_harmonic`.
- **Example 6.1 (`\label{ex:odd}`)**: `EuclideanAlgebra.hasEuclideanDerivAt_sq`,
  `EuclideanAlgebra.sq_isEuclideanAnalyticOn`, `EuclideanAlgebra.coord_sq_odd_eq`,
  `EuclideanAlgebra.laplacian_coord_sq_odd`, `EuclideanAlgebra.not_harmonicOnNhd_coord_sq_odd`,
  `EuclideanAlgebra.ex_odd_paper_formula_counterexample`.
- **Mean Value & Liouville (`\label{thm:meanvalue}`, `\label{thm:louisville}`)**:
  `EuclideanAlgebra.sphereProbMeasure`,
  `EuclideanAlgebra.instIsProbabilityMeasureSphereProbMeasure`,
  `EuclideanAlgebra.sphereProbMeasure_map_linearIsometryEquiv`,
  `EuclideanAlgebra.meanValue_analyticOn`, `EuclideanAlgebra.liouville_entire`.

## Source correspondence

All references are to `main.tex` (`arXiv:2107.04896v2`, Section 6):
- Lines 629–660: `HasEuclideanDerivAt`, `EuclideanDifferentiableAt`, `EuclideanDifferentiableOn`,
  `euclideanDeriv`, `algPartialDeriv`, `HasAlgPartialDerivAt`,
  `HasEuclideanDerivAt.euclideanDeriv_eq_inv_basisVec_mul` (`\eqref{eq:deri}`),
  `IsEuclideanAnalyticOn`.
- Theorem `\label{thm:harmonic}` (lines 663–750): `cauchyRiemann_analyticOn`,
  `pairwise_laplacian_analyticOn`, `sum_algPartialDeriv_coord_eq_zero`,
  `harmonicOnNhd_coord_analyticOn`.
- Polynomial corollary (lines 753–762): `polynomial_isEuclideanAnalyticOn`,
  `corollary_poly_harmonic`.
- Example `\label{ex:odd}` (lines 764–860): `hasEuclideanDerivAt_sq`, `sq_isEuclideanAnalyticOn`,
  `coord_sq_odd_eq`, `laplacian_coord_sq_odd`, `not_harmonicOnNhd_coord_sq_odd`,
  `ex_odd_paper_formula_counterexample`.
- Theorem `\label{thm:meanvalue}` (lines 867–890): `sphereProbMeasure`,
  `instIsProbabilityMeasureSphereProbMeasure`, `sphereProbMeasure_map_linearIsometryEquiv`,
  `meanValue_analyticOn`.
- Theorem `\label{thm:louisville}` (lines 892–916): `liouville_entire`.

-/

public section

open Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2107_04896

namespace EuclideanAlgebra

/-! ### Differentiability, partial derivatives, and analyticity -/

section Differentiability

/-- `f : EuclideanAlgebra n → EuclideanAlgebra n` has Euclidean algebra derivative `f'` at `a` if
`(f (a + δ) - f a) * Ring.inverse δ → f'` as `δ → 0` within `unitSet n`. -/
def HasEuclideanDerivAt {n : ℕ} (f : EuclideanAlgebra n → EuclideanAlgebra n)
    (f' a : EuclideanAlgebra n) : Prop :=
  Filter.Tendsto (fun δ : EuclideanAlgebra n ↦ (f (a + δ) - f a) * Ring.inverse δ)
    (𝓝[unitSet n] 0) (𝓝 f')

/-- `f` is Euclidean-algebra differentiable at `a` if it admits some derivative `f'` at `a`. -/
def EuclideanDifferentiableAt {n : ℕ} (f : EuclideanAlgebra n → EuclideanAlgebra n)
    (a : EuclideanAlgebra n) : Prop :=
  ∃ f', HasEuclideanDerivAt f f' a

/-- `f` is Euclidean-algebra differentiable on `Ω` if it is differentiable at every `a ∈ Ω`. -/
def EuclideanDifferentiableOn {n : ℕ} (f : EuclideanAlgebra n → EuclideanAlgebra n)
    (Ω : Set (EuclideanAlgebra n)) : Prop :=
  ∀ a ∈ Ω, EuclideanDifferentiableAt f a

/-- The Euclidean-algebra derivative `f'(a)` of `f` at `a`, defaulting to `0` if `f` is not
differentiable at `a`. -/
noncomputable def euclideanDeriv {n : ℕ} (f : EuclideanAlgebra n → EuclideanAlgebra n)
    (a : EuclideanAlgebra n) : EuclideanAlgebra n := by
  classical
  exact if h : EuclideanDifferentiableAt f a then Classical.choose h else 0

theorem hasEuclideanDerivAt_iff {n : ℕ} {f : EuclideanAlgebra n → EuclideanAlgebra n}
    {f' a : EuclideanAlgebra n} :
    HasEuclideanDerivAt f f' a ↔
      Filter.Tendsto (fun δ : EuclideanAlgebra n ↦ (f (a + δ) - f a) * Ring.inverse δ)
        (𝓝[unitSet n] 0) (𝓝 f') := by rfl

theorem euclideanDifferentiableAt_iff {n : ℕ} {f : EuclideanAlgebra n → EuclideanAlgebra n}
    {a : EuclideanAlgebra n} :
    EuclideanDifferentiableAt f a ↔ ∃ f', HasEuclideanDerivAt f f' a := by rfl

theorem euclideanDifferentiableOn_iff {n : ℕ} {f : EuclideanAlgebra n → EuclideanAlgebra n}
    {Ω : Set (EuclideanAlgebra n)} :
    EuclideanDifferentiableOn f Ω ↔ ∀ a ∈ Ω, EuclideanDifferentiableAt f a := by rfl

/-- Outside the locus of Euclidean differentiability, `euclideanDeriv f a = 0`. -/
theorem euclideanDeriv_eq_zero_of_not_differentiableAt {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {a : EuclideanAlgebra n}
    (h : ¬EuclideanDifferentiableAt f a) : euclideanDeriv f a = 0 := by
  classical
  change (if h' : EuclideanDifferentiableAt f a then Classical.choose h' else 0) = 0
  split_ifs; rfl

/-- The punctured neighborhood filter `𝓝[unitSet n] 0` is nontrivial (`NeBot`) for every `n`. -/
theorem neBot_nhdsWithin_unitSet_zero (n : ℕ) :
    (𝓝[unitSet n] (0 : EuclideanAlgebra n)).NeBot := by
  have ht0 : Filter.Tendsto (fun t : ℝ ↦ t • (1 : EuclideanAlgebra n)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  have htend : Filter.Tendsto (fun t : ℝ ↦ t • (1 : EuclideanAlgebra n))
      (𝓝[≠] 0) (𝓝[unitSet n] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [mem_unitSet_iff_isUnit]
    exact isUnit_iff_exists_inv.mpr ⟨t⁻¹ • 1, by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, one_mul, one_smul]⟩
  exact htend.neBot

/-- Uniqueness of the Euclidean-algebra derivative at a point. -/
theorem HasEuclideanDerivAt.unique {n : ℕ} {f : EuclideanAlgebra n → EuclideanAlgebra n}
    {f₁' f₂' a : EuclideanAlgebra n}
    (h₁ : HasEuclideanDerivAt f f₁' a) (h₂ : HasEuclideanDerivAt f f₂' a) : f₁' = f₂' := by
  have _ : (𝓝[unitSet n] (0 : EuclideanAlgebra n)).NeBot := neBot_nhdsWithin_unitSet_zero n
  exact tendsto_nhds_unique h₁ h₂

/-- A function with Euclidean derivative `f'` at `a` is Euclidean-differentiable at `a`. -/
theorem HasEuclideanDerivAt.euclideanDifferentiableAt {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (h : HasEuclideanDerivAt f f' a) : EuclideanDifferentiableAt f a := ⟨f', h⟩

/-- If `f` has Euclidean derivative `f'` at `a`, then `euclideanDeriv f a = f'`. -/
theorem HasEuclideanDerivAt.euclideanDeriv_eq {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (h : HasEuclideanDerivAt f f' a) : euclideanDeriv f a = f' := by
  classical
  change (if h' : EuclideanDifferentiableAt f a then Classical.choose h' else 0) = f'
  split_ifs with hd
  · exact (Classical.choose_spec hd).unique h
  · exact absurd ⟨f', h⟩ hd

/-- If `f` is Euclidean-differentiable at `a`, then `HasEuclideanDerivAt f (euclideanDeriv f a) a`.
-/
theorem EuclideanDifferentiableAt.hasEuclideanDerivAt {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {a : EuclideanAlgebra n}
    (h : EuclideanDifferentiableAt f a) : HasEuclideanDerivAt f (euclideanDeriv f a) a := by
  obtain ⟨f', hf'⟩ := h; rwa [hf'.euclideanDeriv_eq]

private lemma tendsto_add_nhdsWithin_unitSet {n : ℕ} (a : EuclideanAlgebra n) :
    Filter.Tendsto (fun δ : EuclideanAlgebra n ↦ a + δ) (𝓝[unitSet n] 0) (𝓝 a) :=
  (Continuous.tendsto' (by fun_prop) 0 a (by simp)).mono_left nhdsWithin_le_nhds

/-- Euclidean-algebra differentiability is invariant under agreement on a neighborhood of `a`. -/
theorem HasEuclideanDerivAt.congr_of_eventuallyEq {n : ℕ}
    {f g : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (hfg : g =ᶠ[𝓝 a] f) : HasEuclideanDerivAt g f' a := by
  have ha : g a = f a := hfg.eq_of_nhds
  refine hf.congr' ?_
  filter_upwards [hfg.comp_tendsto (tendsto_add_nhdsWithin_unitSet a)] with δ hδ
  dsimp only [Function.comp_apply] at hδ; rw [hδ, ha]

end Differentiability

section AlgPartialDeriv

/-- The `j`-th coordinate partial derivative of `f : EuclideanAlgebra n → F` at `x`. -/
noncomputable def algPartialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (j : Fin n) (f : EuclideanAlgebra n → F) (x : EuclideanAlgebra n) : F :=
  deriv (fun t : ℝ ↦ f (x + t • basisVec n j)) 0

/-- Predicate asserting that `f : EuclideanAlgebra n → F` has `j`-th coordinate partial derivative
`v` at `x`. -/
def HasAlgPartialDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (j : Fin n) (f : EuclideanAlgebra n → F) (v : F) (x : EuclideanAlgebra n) : Prop :=
  HasDerivAt (fun t : ℝ ↦ f (x + t • basisVec n j)) v 0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {j : Fin n} {f g : EuclideanAlgebra n → F} {v w : F} {x : EuclideanAlgebra n}

theorem algPartialDeriv_def (j : Fin n) (f : EuclideanAlgebra n → F) (x : EuclideanAlgebra n) :
    algPartialDeriv j f x = deriv (fun t : ℝ ↦ f (x + t • basisVec n j)) 0 := by rfl

theorem hasAlgPartialDerivAt_def (j : Fin n) (f : EuclideanAlgebra n → F) (v : F)
    (x : EuclideanAlgebra n) :
    HasAlgPartialDerivAt j f v x ↔ HasDerivAt (fun t : ℝ ↦ f (x + t • basisVec n j)) v 0 := by
  rfl

/-- If `f` has `j`-th partial derivative `v` at `x`, then `algPartialDeriv j f x = v`. -/
theorem HasAlgPartialDerivAt.algPartialDeriv_eq (hf : HasAlgPartialDerivAt j f v x) :
    algPartialDeriv j f x = v := hf.deriv

/-- Uniqueness of the coordinate partial derivative value at a point. -/
theorem HasAlgPartialDerivAt.unique (h₁ : HasAlgPartialDerivAt j f v x)
    (h₂ : HasAlgPartialDerivAt j f w x) : v = w := HasDerivAt.unique h₁ h₂

private lemma basisVec_eq_symm_single {n : ℕ} (j : Fin n) :
    basisVec n j = (toEuclideanEquiv n).symm (EuclideanSpace.single j 1) := by
  apply toEuclidean_injective
  rw [toEuclidean_basisVec, toEuclideanEquiv_symm_apply, toEuclidean_mk]
  simp [EuclideanSpace.basisFun_apply]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma comp_toEuclideanEquiv_symm_line {n : ℕ} (f : EuclideanAlgebra n → F)
    (x : EuclideanAlgebra n) (j : Fin n) (t : ℝ) :
    f (x + t • basisVec n j) =
      (f ∘ (toEuclideanEquiv n).symm) (toEuclideanEquiv n x + t • EuclideanSpace.single j 1) := by
  rw [Function.comp_apply, map_add, map_smul, basisVec_eq_symm_single j,
    LinearIsometryEquiv.symm_apply_apply]

/-- Bridges `algPartialDeriv` on `EuclideanAlgebra n` to `partialDeriv` on
`EuclideanSpace ℝ (Fin n)` via `toEuclideanEquiv n`. -/
theorem algPartialDeriv_eq_partialDeriv (j : Fin n) (f : EuclideanAlgebra n → F)
    (x : EuclideanAlgebra n) :
    algPartialDeriv j f x =
      partialDeriv j (f ∘ (toEuclideanEquiv n).symm) (toEuclideanEquiv n x) := by
  rw [algPartialDeriv_def, partialDeriv_def]
  congr 1; ext t; exact comp_toEuclideanEquiv_symm_line f x j t

/-- Bridges `HasAlgPartialDerivAt` on `EuclideanAlgebra n` to `HasPartialDerivAt` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem hasAlgPartialDerivAt_iff_hasPartialDerivAt (j : Fin n) (f : EuclideanAlgebra n → F)
    (v : F) (x : EuclideanAlgebra n) :
    HasAlgPartialDerivAt j f v x ↔
      HasPartialDerivAt j (f ∘ (toEuclideanEquiv n).symm) v (toEuclideanEquiv n x) := by
  rw [hasAlgPartialDerivAt_def, hasPartialDerivAt_def]
  rw [show (fun t : ℝ ↦ f (x + t • basisVec n j)) = fun t : ℝ ↦
    (f ∘ (toEuclideanEquiv n).symm) (toEuclideanEquiv n x + t • EuclideanSpace.single j 1) from
    funext (comp_toEuclideanEquiv_symm_line f x j)]

/-- Bridges iterated second-order `algPartialDeriv` to `partialDeriv`. -/
theorem algPartialDeriv_algPartialDeriv_eq (i j : Fin n) (f : EuclideanAlgebra n → F)
    (x : EuclideanAlgebra n) :
    algPartialDeriv i (algPartialDeriv j f) x =
      partialDeriv i (partialDeriv j (f ∘ (toEuclideanEquiv n).symm)) (toEuclideanEquiv n x) := by
  rw [algPartialDeriv_eq_partialDeriv]; congr 1; ext z
  rw [Function.comp_apply, algPartialDeriv_eq_partialDeriv, LinearIsometryEquiv.apply_symm_apply]

/-- Partial derivatives are invariant under agreement on a neighborhood of `x`. -/
theorem HasAlgPartialDerivAt.congr_of_eventuallyEq (hf : HasAlgPartialDerivAt j f v x)
    (h : g =ᶠ[𝓝 x] f) : HasAlgPartialDerivAt j g v x :=
  HasDerivAt.congr_of_eventuallyEq hf
    (h.comp_tendsto (Continuous.tendsto' (by fun_prop) 0 x (by simp)))

/-- `algPartialDeriv` is invariant under agreement on a neighborhood of `x`. -/
theorem algPartialDeriv_congr_of_eventuallyEq (h : g =ᶠ[𝓝 x] f) :
    algPartialDeriv j g x = algPartialDeriv j f x :=
  (h.comp_tendsto (Continuous.tendsto' (by fun_prop) 0 x (by simp))).deriv_eq

@[simp]
theorem algPartialDeriv_fun_neg (j : Fin n) (f : EuclideanAlgebra n → F)
    (x : EuclideanAlgebra n) :
    algPartialDeriv j (fun y ↦ -f y) x = -algPartialDeriv j f x := deriv.fun_neg

/-- Coordinate projection commutes with `HasAlgPartialDerivAt`. -/
theorem HasAlgPartialDerivAt.coord {n : ℕ} {j : Fin n}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {v x : EuclideanAlgebra n}
    (hf : HasAlgPartialDerivAt j f v x) (m : Fin n) :
    HasAlgPartialDerivAt j (fun y ↦ coord m (f y)) (coord m v) x := by
  rw [hasAlgPartialDerivAt_def] at hf ⊢
  simpa only [Function.comp_def, coordL_apply] using (coordL m).hasFDerivAt.comp_hasDerivAt 0 hf

/-- Coordinate projection commutes with `algPartialDeriv` when the partial derivative exists. -/
theorem algPartialDeriv_coord {n : ℕ} {j : Fin n}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {v x : EuclideanAlgebra n}
    (hf : HasAlgPartialDerivAt j f v x) (m : Fin n) :
    algPartialDeriv j (fun y ↦ coord m (f y)) x = coord m (algPartialDeriv j f x) := by
  rw [(hf.coord m).algPartialDeriv_eq, hf.algPartialDeriv_eq]

/-- Every standard basis vector `basisVec n j` is a unit in `EuclideanAlgebra n`. -/
theorem isUnit_basisVec {n : ℕ} (j : Fin n) : IsUnit (basisVec n j) := by
  have hj_lt := j.isLt
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj_lt
  by_cases hj : j.1 = 0
  · rw [show j = ⟨0, hn⟩ from Fin.ext hj, basisVec_zero_eq_one hn]; exact isUnit_one
  · refine isUnit_iff_exists_inv.mpr ⟨-basisVec n ⟨n - j.1, by omega⟩, ?_⟩
    rw [mul_neg, basisVec_mul_basisVec_of_le (by simp),
      show (⟨j.1 + (n - j.1) - n, by omega⟩ : Fin n) = ⟨0, hn⟩ from by ext; dsimp; omega,
      basisVec_zero_eq_one hn, neg_neg]

/-- A Euclidean-differentiable function has all coordinate partial derivatives, given by
`basisVec n j * f'`. -/
theorem HasEuclideanDerivAt.hasAlgPartialDerivAt {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (j : Fin n) :
    HasAlgPartialDerivAt j f (basisVec n j * f') a := by
  rw [hasAlgPartialDerivAt_def, hasDerivAt_iff_tendsto_slope_zero]
  have huj := isUnit_basisVec j
  have hunit : ∀ t : ℝ, t ≠ 0 → t • basisVec n j ∈ unitSet n := fun t ht ↦ by
    rw [mem_unitSet_iff_isUnit]
    exact isUnit_iff_exists_inv.mpr ⟨t⁻¹ • Ring.inverse (basisVec n j), by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul, Ring.mul_inverse_cancel _ huj]⟩
  have ht0 : Filter.Tendsto (fun t : ℝ ↦ t • basisVec n j) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  have htend : Filter.Tendsto (fun t : ℝ ↦ t • basisVec n j) (𝓝[≠] 0) (𝓝[unitSet n] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hunit t ht)
  have hmul : Filter.Tendsto
      (fun t : ℝ ↦ basisVec n j * ((f (a + t • basisVec n j) - f a) *
        Ring.inverse (t • basisVec n j))) (𝓝[≠] 0) (𝓝 (basisVec n j * f')) :=
    ((continuous_const.mul continuous_id).tendsto _).comp (hf.comp htend)
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hinv_t : Ring.inverse (t • basisVec n j) = t⁻¹ • Ring.inverse (basisVec n j) := by
    have hu : IsUnit (t • basisVec n j) := mem_unitSet_iff_isUnit.mp (hunit t ht)
    refine hu.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hu, smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul,
      Ring.mul_inverse_cancel _ huj]
  simp only [zero_add, zero_smul, add_zero, hinv_t]
  rw [mul_left_comm, mul_smul_comm, Ring.mul_inverse_cancel _ huj, mul_smul_comm, mul_one]

/-- Value of the `j`-th coordinate partial derivative of a Euclidean-differentiable function. -/
theorem HasEuclideanDerivAt.algPartialDeriv_eq {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (j : Fin n) :
    algPartialDeriv j f a = basisVec n j * f' := (hf.hasAlgPartialDerivAt j).algPartialDeriv_eq

/-- Recovery of the Euclidean derivative `f'` from the `j`-th coordinate partial derivative:
`f' = Ring.inverse (basisVec n j) * algPartialDeriv j f a`. -/
theorem HasEuclideanDerivAt.euclideanDeriv_eq_inv_basisVec_mul {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (j : Fin n) :
    f' = Ring.inverse (basisVec n j) * algPartialDeriv j f a := by
  rw [hf.algPartialDeriv_eq j, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_basisVec j), one_mul]

end AlgPartialDeriv

section Analyticity

/-- A function `f : EuclideanAlgebra n → EuclideanAlgebra n` is analytic on `Ω` if it is
Euclidean-differentiable on `Ω` and every component function `y ↦ coord m (f y)` has continuous
second-order coordinate partial derivatives on `Ω`. -/
def IsEuclideanAnalyticOn {n : ℕ} (f : EuclideanAlgebra n → EuclideanAlgebra n)
    (Ω : Set (EuclideanAlgebra n)) : Prop :=
  EuclideanDifferentiableOn f Ω ∧
    (∀ m i j : Fin n, ∀ x ∈ Ω,
      HasAlgPartialDerivAt i (algPartialDeriv j (fun y ↦ coord m (f y)))
        (algPartialDeriv i (algPartialDeriv j (fun y ↦ coord m (f y))) x) x) ∧
    (∀ m i j : Fin n,
      ContinuousOn (algPartialDeriv i (algPartialDeriv j (fun y ↦ coord m (f y)))) Ω)

theorem isEuclideanAnalyticOn_def {n : ℕ} (f : EuclideanAlgebra n → EuclideanAlgebra n)
    (Ω : Set (EuclideanAlgebra n)) :
    IsEuclideanAnalyticOn f Ω ↔
      EuclideanDifferentiableOn f Ω ∧
        (∀ m i j : Fin n, ∀ x ∈ Ω,
          HasAlgPartialDerivAt i (algPartialDeriv j (fun y ↦ coord m (f y)))
            (algPartialDeriv i (algPartialDeriv j (fun y ↦ coord m (f y))) x) x) ∧
        (∀ m i j : Fin n,
          ContinuousOn (algPartialDeriv i (algPartialDeriv j (fun y ↦ coord m (f y)))) Ω) :=
  Iff.rfl

/-- Every coordinate component of an analytic function on an open set `Ω` is `C²` on
`toEuclideanEquiv n '' Ω`. -/
theorem IsEuclideanAnalyticOn.contDiffOn_coord {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {Ω : Set (EuclideanAlgebra n)}
    (hΩ : IsOpen Ω) (hf : IsEuclideanAnalyticOn f Ω) (m : Fin n) :
    ContDiffOn ℝ 2
      (fun u : EuclideanSpace ℝ (Fin n) ↦ coord m (f ((toEuclideanEquiv n).symm u)))
      (toEuclideanEquiv n '' Ω) := by
  have hΩ' : IsOpen (toEuclideanEquiv n '' Ω) :=
    (toEuclideanEquiv n).toHomeomorph.isOpen_image.mpr hΩ
  let u : EuclideanSpace ℝ (Fin n) → ℝ := (fun y ↦ coord m (f y)) ∘ (toEuclideanEquiv n).symm
  have hf1 : ∀ j : Fin n, ∀ z ∈ toEuclideanEquiv n '' Ω,
      HasPartialDerivAt j u (partialDeriv j u z) z := by
    rintro j z ⟨x, hx, rfl⟩
    have hdiff := (hf.1 x hx).hasEuclideanDerivAt.hasAlgPartialDerivAt j |>.coord m
    rw [← hdiff.algPartialDeriv_eq, hasAlgPartialDerivAt_iff_hasPartialDerivAt,
      algPartialDeriv_eq_partialDeriv] at hdiff; exact hdiff
  have hpart_eq : ∀ j : Fin n, partialDeriv j u =
      (algPartialDeriv j (fun y ↦ coord m (f y))) ∘ (toEuclideanEquiv n).symm := fun j ↦ by
    ext z; rw [Function.comp_apply, algPartialDeriv_eq_partialDeriv,
      LinearIsometryEquiv.apply_symm_apply]
  have hf2 : ∀ i j : Fin n, ∀ z ∈ toEuclideanEquiv n '' Ω,
      HasPartialDerivAt i (partialDeriv j u) (partialDeriv i (partialDeriv j u) z) z := by
    rintro i j z ⟨x, hx, rfl⟩
    have hpart := (isEuclideanAnalyticOn_def f Ω).mp hf |>.2.1 m i j x hx
    rw [hasAlgPartialDerivAt_iff_hasPartialDerivAt, algPartialDeriv_algPartialDeriv_eq] at hpart
    simpa only [← hpart_eq j] using hpart
  have hc2 : ∀ i j : Fin n, ContinuousOn (partialDeriv i (partialDeriv j u))
      (toEuclideanEquiv n '' Ω) := fun i j ↦ by
    have heq : partialDeriv i (partialDeriv j u) =
        (algPartialDeriv i (algPartialDeriv j (fun y ↦ coord m (f y)))) ∘
          (toEuclideanEquiv n).symm := by
      ext z; rw [Function.comp_apply, algPartialDeriv_algPartialDeriv_eq,
        LinearIsometryEquiv.apply_symm_apply]
    rw [heq]
    exact ((isEuclideanAnalyticOn_def f Ω).mp hf |>.2.2 m i j).comp
      (toEuclideanEquiv n).symm.continuous.continuousOn
      fun z ⟨x, hx, hzx⟩ ↦ by simpa [← hzx] using hx
  exact contDiffOn_two_of_secondPartialDeriv hΩ' hf1 hf2 hc2

/-- Every analytic function on an open set `Ω` is `C²` on `Ω`. -/
theorem IsEuclideanAnalyticOn.contDiffOn {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {Ω : Set (EuclideanAlgebra n)}
    (hΩ : IsOpen Ω) (hf : IsEuclideanAnalyticOn f Ω) : ContDiffOn ℝ 2 f Ω := by
  rw [show f = fun x ↦ ∑ m : Fin n, coord m (f x) • basisVec n m from
    funext fun x ↦ (sum_coord_smul_basisVec (f x)).symm]
  refine ContDiffOn.sum fun m _ ↦ ContDiffOn.smul_const ?_ (basisVec n m)
  simpa [Function.comp_def] using (hf.contDiffOn_coord hΩ m).comp
    ((toEuclideanEquiv n).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn
      (s := Ω)) (fun x hx ↦ Set.mem_image_of_mem _ hx)

/-- Clairaut symmetry of mixed second partial derivatives for analytic functions on open sets. -/
theorem IsEuclideanAnalyticOn.algPartialDeriv_comm {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {Ω : Set (EuclideanAlgebra n)}
    (hΩ : IsOpen Ω) (hf : IsEuclideanAnalyticOn f Ω) (m i j : Fin n)
    {x : EuclideanAlgebra n} (hx : x ∈ Ω) :
    algPartialDeriv i (algPartialDeriv j (fun y ↦ coord m (f y))) x =
      algPartialDeriv j (algPartialDeriv i (fun y ↦ coord m (f y))) x := by
  have hΩ' : IsOpen (toEuclideanEquiv n '' Ω) :=
    (toEuclideanEquiv n).toHomeomorph.isOpen_image.mpr hΩ
  rw [algPartialDeriv_algPartialDeriv_eq, algPartialDeriv_algPartialDeriv_eq]
  exact partialDeriv_comm_of_contDiffOn hΩ' (hf.contDiffOn_coord hΩ m)
    (Set.mem_image_of_mem _ hx) i j

private lemma partialDeriv_eventuallyEq_fderiv {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ' : IsOpen Ω') {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω')
    (j : Fin n) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ω') :
    partialDeriv j u =ᶠ[𝓝 z] fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := by
  filter_upwards [hΩ'.mem_nhds hz] with y hy
  exact HasFDerivAt.partialDeriv_eq
    ((hu.contDiffAt (hΩ'.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt j

private lemma contDiffOn_coord_symm {n : ℕ} {f : EuclideanAlgebra n → EuclideanAlgebra n}
    {Ω : Set (EuclideanAlgebra n)} (hc : ContDiffOn ℝ 2 f Ω) (m : Fin n) :
    ContDiffOn ℝ 2 ((fun y ↦ coord m (f y)) ∘ (toEuclideanEquiv n).symm)
      (toEuclideanEquiv n '' Ω) :=
  ((coordL m).contDiff.comp_contDiffOn hc).comp
    ((toEuclideanEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn)
    fun z ⟨y, hy, hzy⟩ ↦ by simpa [← hzy] using hy

/-- Any `EuclideanDifferentiableOn` function on an open set `Ω` that is `C²` on `Ω` is
`IsEuclideanAnalyticOn f Ω`. -/
theorem isEuclideanAnalyticOn_of_differentiable_contDiff {n : ℕ}
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {Ω : Set (EuclideanAlgebra n)}
    (hΩ : IsOpen Ω) (hdiff : EuclideanDifferentiableOn f Ω) (hc : ContDiffOn ℝ 2 f Ω) :
    IsEuclideanAnalyticOn f Ω := by
  have hΩ' : IsOpen (toEuclideanEquiv n '' Ω) :=
    (toEuclideanEquiv n).toHomeomorph.isOpen_image.mpr hΩ
  let gj (m j : Fin n) := fun z ↦
    fderiv ℝ ((fun y ↦ coord m (f y)) ∘ (toEuclideanEquiv n).symm) z (EuclideanSpace.single j 1)
  have hgj_cd (m j : Fin n) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ toEuclideanEquiv n '' Ω) :
      ContDiffAt ℝ 1 (gj m j) z :=
    (((contDiffOn_coord_symm hc m).contDiffAt (hΩ'.mem_nhds hz)).fderiv_right (m := 1)
      le_rfl).clm_apply contDiffAt_const
  refine ⟨hdiff, ?_, ?_⟩
  · intro m i j x hx
    have hx' := Set.mem_image_of_mem (toEuclideanEquiv n) hx
    have hev := partialDeriv_eventuallyEq_fderiv hΩ' (contDiffOn_coord_symm hc m) j hx'
    change partialDeriv j ((fun y ↦ coord m (f y)) ∘ (toEuclideanEquiv n).symm) =ᶠ[𝓝 _]
      gj m j at hev
    have hpart : HasPartialDerivAt i (partialDeriv j ((fun y ↦ coord m (f y)) ∘
          (toEuclideanEquiv n).symm))
        (fderiv ℝ (gj m j) (toEuclideanEquiv n x) (EuclideanSpace.single i 1))
        (toEuclideanEquiv n x) :=
      (HasFDerivAt.hasPartialDerivAt
        ((hgj_cd m j hx').differentiableAt one_ne_zero).hasFDerivAt i).congr_of_eventuallyEq hev
    rw [← hpart.partialDeriv_eq] at hpart
    rw [hasAlgPartialDerivAt_iff_hasPartialDerivAt, algPartialDeriv_algPartialDeriv_eq]
    refine hpart.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    rw [Function.comp_apply, algPartialDeriv_eq_partialDeriv, LinearIsometryEquiv.apply_symm_apply]
  · intro m i j
    have hfgj_cont : ContinuousOn (fun z ↦ fderiv ℝ (gj m j) z (EuclideanSpace.single i 1))
        (toEuclideanEquiv n '' Ω) := fun z hz ↦
      (((hgj_cd m j hz).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    refine (hfgj_cont.comp (toEuclideanEquiv n).continuous.continuousOn
      (fun y hy ↦ Set.mem_image_of_mem _ hy)).congr fun y hy ↦ ?_
    have hy' := Set.mem_image_of_mem (toEuclideanEquiv n) hy
    have hev := partialDeriv_eventuallyEq_fderiv hΩ' (contDiffOn_coord_symm hc m) j hy'
    rw [algPartialDeriv_algPartialDeriv_eq, partialDeriv_congr_of_eventuallyEq hev]
    exact HasFDerivAt.partialDeriv_eq
      ((hgj_cd m j hy').differentiableAt one_ne_zero).hasFDerivAt i

end Analyticity

/-! ### Theorem 6.1: Cauchy–Riemann equations and harmonicity in `ℝ_{2k}` -/

section CauchyRiemannAndHarmonic

private lemma coord_basisVec_mul_sum {n : ℕ} (i j : Fin n) (v : EuclideanAlgebra n) :
    coord j (basisVec n i * v) =
      ∑ r : Fin n, coord r v * coord j (basisVec n i * basisVec n r) := by
  have hv : v = ∑ r : Fin n, coord r v • basisVec n r := (sum_coord_smul_basisVec v).symm
  conv_lhs => rw [hv, Finset.mul_sum]
  simp_rw [mul_smul_comm]
  change coordL j (∑ r : Fin n, coord r v • (basisVec n i * basisVec n r)) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [map_smul, smul_eq_mul, coordL_apply]

private lemma coord_basisVec_mid_mul_castAdd {k : ℕ} (hk : 1 ≤ k) (m : Fin k)
    (v : EuclideanAlgebra (2 * k)) :
    coord (Fin.cast (two_mul k).symm (Fin.castAdd k m))
        (basisVec (2 * k) ⟨k, by omega⟩ * v) =
      -coord (Fin.cast (two_mul k).symm (Fin.natAdd k m)) v := by
  have hm := m.isLt
  rw [coord_basisVec_mul_sum, Finset.sum_eq_single (Fin.cast (two_mul k).symm (Fin.natAdd k m))]
  · rw [basisVec_mul_basisVec_of_le (by simp; omega), coord_neg, coord_basisVec]
    have heq : Fin.cast (two_mul k).symm (Fin.castAdd k m) =
        ⟨k + (Fin.cast (two_mul k).symm (Fin.natAdd k m)).1 - 2 * k, by simp; omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    split_ifs with h
    · ring
    · exact absurd heq h
  · intro r _ hr; have hr_lt := r.isLt
    by_cases hlt : k + r.1 < 2 * k
    · rw [basisVec_mul_basisVec_of_lt (by simpa using hlt), coord_basisVec]
      split_ifs with h
      · have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_castAdd] at hv; omega
      · exact mul_zero _
    · rw [basisVec_mul_basisVec_of_le (by simpa using not_lt.mp hlt), coord_neg, coord_basisVec]
      split_ifs with h
      · have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_castAdd] at hv
        exact absurd (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)) hr
      · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma coord_basisVec_mid_mul_natAdd {k : ℕ} (hk : 1 ≤ k) (m : Fin k)
    (v : EuclideanAlgebra (2 * k)) :
    coord (Fin.cast (two_mul k).symm (Fin.natAdd k m))
        (basisVec (2 * k) ⟨k, by omega⟩ * v) =
      coord (Fin.cast (two_mul k).symm (Fin.castAdd k m)) v := by
  have hm := m.isLt
  rw [coord_basisVec_mul_sum, Finset.sum_eq_single (Fin.cast (two_mul k).symm (Fin.castAdd k m))]
  · rw [basisVec_mul_basisVec_of_lt (by simp; omega), coord_basisVec]
    have heq : Fin.cast (two_mul k).symm (Fin.natAdd k m) =
        ⟨k + (Fin.cast (two_mul k).symm (Fin.castAdd k m)).1, by simp; omega⟩ := by
      ext; simp [Nat.add_comm]
    split_ifs with h
    · exact mul_one _
    · exact absurd heq h
  · intro r _ hr; have hr_lt := r.isLt
    by_cases hlt : k + r.1 < 2 * k
    · rw [basisVec_mul_basisVec_of_lt (by simpa using hlt), coord_basisVec]
      split_ifs with h
      · have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_natAdd] at hv
        exact absurd (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd]; omega)) hr
      · exact mul_zero _
    · rw [basisVec_mul_basisVec_of_le (by simpa using not_lt.mp hlt), coord_neg, coord_basisVec]
      split_ifs with h
      · have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_natAdd] at hv; omega
      · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Cauchy–Riemann equations for an analytic function on `EuclideanAlgebra (2 * k)` (`1 ≤ k`). -/
theorem cauchyRiemann_analyticOn {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanAlgebra (2 * k))}
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Ω) (m i : Fin k)
    {x : EuclideanAlgebra (2 * k)} (hx : x ∈ Ω) :
    algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i))
        (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.castAdd k m)) (f y)) x =
      algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i))
        (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.natAdd k m)) (f y)) x ∧
    algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i))
        (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.natAdd k m)) (f y)) x =
      -algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i))
        (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.castAdd k m)) (f y)) x := by
  have hi := i.isLt
  have hdx := (hf.1 x hx).hasEuclideanDerivAt
  have h1 := hdx.hasAlgPartialDerivAt (Fin.cast (two_mul k).symm (Fin.castAdd k i))
  have h2 := hdx.hasAlgPartialDerivAt (Fin.cast (two_mul k).symm (Fin.natAdd k i))
  have hmid : basisVec (2 * k) ⟨k, by omega⟩ *
      basisVec (2 * k) (Fin.cast (two_mul k).symm (Fin.castAdd k i)) =
      basisVec (2 * k) (Fin.cast (two_mul k).symm (Fin.natAdd k i)) := by
    rw [basisVec_mul_basisVec_of_lt (by simp only [Fin.val_cast, Fin.val_castAdd]; omega)]
    exact congrArg (basisVec (2 * k))
      (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]))
  have hrel : algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i)) f x =
      basisVec (2 * k) ⟨k, by omega⟩ *
        algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i)) f x := by
    rw [h2.algPartialDeriv_eq, h1.algPartialDeriv_eq, ← mul_assoc, hmid]
  rw [algPartialDeriv_coord h1, algPartialDeriv_coord h2,
    algPartialDeriv_coord h1, algPartialDeriv_coord h2, hrel,
    coord_basisVec_mid_mul_natAdd hk, coord_basisVec_mid_mul_castAdd hk]
  exact ⟨rfl, (neg_neg _).symm⟩

/-- Pairwise second-partial Laplacian equations in each conjugate pair of coordinates `(i, i + k)`
for an analytic function on an open set `Ω` in `EuclideanAlgebra (2 * k)` (`1 ≤ k`). -/
theorem pairwise_laplacian_analyticOn {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanAlgebra (2 * k))} (hΩ : IsOpen Ω)
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Ω) (m i : Fin k)
    {x : EuclideanAlgebra (2 * k)} (hx : x ∈ Ω) :
    (algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i))
        (algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i))
          (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.castAdd k m)) (f y))) x +
      algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i))
        (algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i))
          (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.castAdd k m)) (f y))) x = 0) ∧
    (algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i))
        (algPartialDeriv (Fin.cast (two_mul k).symm (Fin.castAdd k i))
          (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.natAdd k m)) (f y))) x +
      algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i))
        (algPartialDeriv (Fin.cast (two_mul k).symm (Fin.natAdd k i))
          (fun y ↦ coord (Fin.cast (two_mul k).symm (Fin.natAdd k m)) (f y))) x = 0) := by
  let i1 : Fin (2 * k) := Fin.cast (two_mul k).symm (Fin.castAdd k i)
  let i2 : Fin (2 * k) := Fin.cast (two_mul k).symm (Fin.natAdd k i)
  let m1 : Fin (2 * k) := Fin.cast (two_mul k).symm (Fin.castAdd k m)
  let m2 : Fin (2 * k) := Fin.cast (two_mul k).symm (Fin.natAdd k m)
  have hev1 : algPartialDeriv i1 (fun y ↦ coord m1 (f y)) =ᶠ[𝓝 x]
      algPartialDeriv i2 (fun y ↦ coord m2 (f y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy; exact (cauchyRiemann_analyticOn hk hf m i hy).1
  have hev2 : algPartialDeriv i2 (fun y ↦ coord m1 (f y)) =ᶠ[𝓝 x]
      fun y ↦ -algPartialDeriv i1 (fun z ↦ coord m2 (f z)) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    linarith [(cauchyRiemann_analyticOn hk hf m i hy).2]
  have hev3 : algPartialDeriv i1 (fun y ↦ coord m2 (f y)) =ᶠ[𝓝 x]
      fun y ↦ -algPartialDeriv i2 (fun z ↦ coord m1 (f z)) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy; exact (cauchyRiemann_analyticOn hk hf m i hy).2
  refine ⟨?_, ?_⟩
  · rw [algPartialDeriv_congr_of_eventuallyEq hev1,
      algPartialDeriv_congr_of_eventuallyEq hev2, algPartialDeriv_fun_neg,
      hf.algPartialDeriv_comm hΩ m2 i2 i1 hx]; ring
  · rw [algPartialDeriv_congr_of_eventuallyEq hev3, algPartialDeriv_fun_neg,
      algPartialDeriv_congr_of_eventuallyEq hev1.symm,
      hf.algPartialDeriv_comm hΩ m1 i1 i2 hx]; ring

/-- For an analytic function on an open set `Ω` in `EuclideanAlgebra (2 * k)` (`1 ≤ k`), the sum of
pure second coordinate partial derivatives of every component `coord m (f ·)` vanishes on `Ω`. -/
theorem sum_algPartialDeriv_coord_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanAlgebra (2 * k))} (hΩ : IsOpen Ω)
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Ω) (m : Fin (2 * k))
    {x : EuclideanAlgebra (2 * k)} (hx : x ∈ Ω) :
    ∑ i : Fin (2 * k),
      algPartialDeriv i (algPartialDeriv i (fun y ↦ coord m (f y))) x = 0 := by
  let eIdx : Fin k ⊕ Fin k ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  rw [← Equiv.sum_comp eIdx (fun i ↦
    algPartialDeriv i (algPartialDeriv i (fun y ↦ coord m (f y))) x),
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨m₀, hm₀⟩ := eIdx.surjective m
  rcases m₀ with m₀ | m₀
  · rw [← hm₀]; exact (pairwise_laplacian_analyticOn hk hΩ hf m₀ i hx).1
  · rw [← hm₀]; exact (pairwise_laplacian_analyticOn hk hΩ hf m₀ i hx).2

/-- Each coordinate component `y ↦ coord m (f y)` of an analytic function on an open set `Ω` in
`EuclideanAlgebra (2 * k)` (`1 ≤ k`) is harmonic on `Ω`. -/
theorem harmonicOnNhd_coord_analyticOn {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanAlgebra (2 * k))} (hΩ : IsOpen Ω)
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Ω) (m : Fin (2 * k)) :
    InnerProductSpace.HarmonicOnNhd (fun y : EuclideanAlgebra (2 * k) ↦ coord m (f y)) Ω := by
  have hΩ' : IsOpen (toEuclideanEquiv (2 * k) '' Ω) :=
    (toEuclideanEquiv (2 * k)).toHomeomorph.isOpen_image.mpr hΩ
  let u : EuclideanSpace ℝ (Fin (2 * k)) → ℝ :=
    (fun y ↦ coord m (f y)) ∘ (toEuclideanEquiv (2 * k)).symm
  have hu_sum : ∀ z ∈ toEuclideanEquiv (2 * k) '' Ω,
      ∑ i : Fin (2 * k), partialDeriv i (partialDeriv i u) z = 0 := by
    rintro z ⟨x, hx, rfl⟩
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (sum_algPartialDeriv_coord_eq_zero hk hΩ hf m hx)
    exact (algPartialDeriv_algPartialDeriv_eq i i (fun y ↦ coord m (f y)) x).symm
  have hu_harm := harmonicOnNhd_of_contDiffOn_sum_partialDeriv_eq_zero hΩ'
    (hf.contDiffOn_coord hΩ m) hu_sum
  have hpre : toEuclideanEquiv (2 * k) ⁻¹' (toEuclideanEquiv (2 * k) '' Ω) = Ω :=
    (toEuclideanEquiv (2 * k)).injective.preimage_image Ω
  have hcomp : u ∘ toEuclideanEquiv (2 * k) = fun y ↦ coord m (f y) := by ext y; simp [u]
  rw [← hcomp, ← hpre]
  exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff
    (toEuclideanEquiv (2 * k))).mpr hu_harm

/-- An analytic function on an open set `Ω` in `EuclideanAlgebra (2 * k)` (`1 ≤ k`) is itself
vector-valued harmonic on `Ω`. -/
theorem harmonicOnNhd_analyticOn {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanAlgebra (2 * k))} (hΩ : IsOpen Ω)
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Ω) :
    InnerProductSpace.HarmonicOnNhd f Ω := by
  rw [show f = fun x ↦ ∑ m : Fin (2 * k), coord m (f x) • basisVec (2 * k) m from
    funext fun x ↦ (sum_coord_smul_basisVec (f x)).symm]
  have hterm : ∀ m : Fin (2 * k), InnerProductSpace.HarmonicOnNhd
      (fun x : EuclideanAlgebra (2 * k) ↦ coord m (f x) • basisVec (2 * k) m) Ω := fun m ↦
    (harmonicOnNhd_coord_analyticOn hk hΩ hf m).comp_CLM
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (basisVec (2 * k) m))
  intro x hx
  have hsum : ∀ s : Finset (Fin (2 * k)), InnerProductSpace.HarmonicAt
      (fun y ↦ ∑ m ∈ s, coord m (f y) • basisVec (2 * k) m) x := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a x hx).add ih
  exact hsum Finset.univ

end CauchyRiemannAndHarmonic

/-! ### Algebraic closure of differentiability and Corollary 6.1 (Polynomials) -/

section Polynomials

/-- Constant functions have Euclidean derivative `0`. -/
theorem hasEuclideanDerivAt_const {n : ℕ} (c a : EuclideanAlgebra n) :
    HasEuclideanDerivAt (fun _ ↦ c) 0 a := by
  rw [hasEuclideanDerivAt_iff]
  simpa using (tendsto_const_nhds :
    Filter.Tendsto (fun _ : EuclideanAlgebra n ↦ (0 : EuclideanAlgebra n))
      (𝓝[unitSet n] 0) (𝓝 0))

/-- The identity map has Euclidean derivative `1`. -/
theorem hasEuclideanDerivAt_id {n : ℕ} (a : EuclideanAlgebra n) :
    HasEuclideanDerivAt (fun x ↦ x) 1 a := by
  rw [hasEuclideanDerivAt_iff]
  refine (tendsto_const_nhds (x := (1 : EuclideanAlgebra n))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [add_sub_cancel_left, Ring.mul_inverse_cancel _ (mem_unitSet_iff_isUnit.mp hδ)]

/-- Additivity of `HasEuclideanDerivAt`. -/
theorem HasEuclideanDerivAt.add {n : ℕ} {f g : EuclideanAlgebra n → EuclideanAlgebra n}
    {f' g' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (hg : HasEuclideanDerivAt g g' a) :
    HasEuclideanDerivAt (fun x ↦ f x + g x) (f' + g') a := by
  rw [hasEuclideanDerivAt_iff] at hf hg ⊢; refine (hf.add hg).congr fun δ ↦ ?_; ring

/-- Subtraction rule for `HasEuclideanDerivAt`. -/
theorem HasEuclideanDerivAt.sub {n : ℕ} {f g : EuclideanAlgebra n → EuclideanAlgebra n}
    {f' g' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (hg : HasEuclideanDerivAt g g' a) :
    HasEuclideanDerivAt (fun x ↦ f x - g x) (f' - g') a := by
  rw [hasEuclideanDerivAt_iff] at hf hg ⊢; refine (hf.sub hg).congr fun δ ↦ ?_; ring

/-- Negation rule for `HasEuclideanDerivAt`. -/
theorem HasEuclideanDerivAt.neg {n : ℕ} {f : EuclideanAlgebra n → EuclideanAlgebra n}
    {f' a : EuclideanAlgebra n} (hf : HasEuclideanDerivAt f f' a) :
    HasEuclideanDerivAt (fun x ↦ -f x) (-f') a := by
  rw [hasEuclideanDerivAt_iff] at hf ⊢; refine hf.neg.congr fun δ ↦ ?_; ring

/-- Real scalar multiplication rule for `HasEuclideanDerivAt`. -/
theorem HasEuclideanDerivAt.const_smul {n : ℕ} (r : ℝ)
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) :
    HasEuclideanDerivAt (fun x ↦ r • f x) (r • f') a := by
  rw [hasEuclideanDerivAt_iff] at hf ⊢
  refine (hf.const_smul r).congr fun δ ↦ ?_; rw [← smul_sub, smul_mul_assoc]

/-- Left algebra scalar multiplication rule for `HasEuclideanDerivAt`. -/
theorem HasEuclideanDerivAt.const_mul {n : ℕ} (c : EuclideanAlgebra n)
    {f : EuclideanAlgebra n → EuclideanAlgebra n} {f' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) :
    HasEuclideanDerivAt (fun x ↦ c * f x) (c * f') a := by
  rw [hasEuclideanDerivAt_iff] at hf ⊢; refine (tendsto_const_nhds.mul hf).congr fun δ ↦ ?_; ring

/-- Product rule for `HasEuclideanDerivAt` requiring only `ContinuousAt g a` (avoiding any norm
bound on `Ring.inverse δ`). -/
theorem HasEuclideanDerivAt.mul {n : ℕ} {f g : EuclideanAlgebra n → EuclideanAlgebra n}
    {f' g' a : EuclideanAlgebra n}
    (hf : HasEuclideanDerivAt f f' a) (hg : HasEuclideanDerivAt g g' a)
    (hg_cont : ContinuousAt g a) :
    HasEuclideanDerivAt (fun x ↦ f x * g x) (f' * g a + f a * g') a := by
  rw [hasEuclideanDerivAt_iff] at hf hg ⊢
  have hg_tend : Filter.Tendsto (fun δ : EuclideanAlgebra n ↦ g (a + δ))
      (𝓝[unitSet n] 0) (𝓝 (g a)) := hg_cont.tendsto.comp (tendsto_add_nhdsWithin_unitSet a)
  refine ((hf.mul hg_tend).add (tendsto_const_nhds.mul hg)).congr fun δ ↦ ?_; ring

/-- Power rule for `HasEuclideanDerivAt`: `x ↦ x ^ m` has derivative `(m : ℝ) • a ^ (m - 1)` at
`a`. -/
theorem hasEuclideanDerivAt_pow {n : ℕ} (m : ℕ) (a : EuclideanAlgebra n) :
    HasEuclideanDerivAt (fun x ↦ x ^ m) ((m : ℝ) • a ^ (m - 1)) a := by
  induction m with
  | zero => simpa using hasEuclideanDerivAt_const (1 : EuclideanAlgebra n) a
  | succ m ih =>
    have hmul := (hasEuclideanDerivAt_id a).mul ih (continuous_pow m).continuousAt
    have hfun : (fun x : EuclideanAlgebra n ↦ x * x ^ m) = fun x ↦ x ^ (m + 1) := by
      ext x; rw [pow_succ']
    have hder : 1 * a ^ m + a * ((m : ℝ) • a ^ (m - 1)) = ((m + 1 : ℕ) : ℝ) • a ^ m := by
      cases m with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, one_mul, mul_smul_comm, ← pow_succ']; push_cast; module
    rw [hfun, hder] at hmul; simpa only [Nat.succ_sub_one] using hmul

/-- Every univariate polynomial over `EuclideanAlgebra n` is Euclidean-differentiable everywhere
with derivative given by its formal derivative `p.derivative.eval a`. -/
theorem hasEuclideanDerivAt_eval_polynomial {n : ℕ} (p : Polynomial (EuclideanAlgebra n))
    (a : EuclideanAlgebra n) :
    HasEuclideanDerivAt (fun x ↦ p.eval x) (p.derivative.eval a) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, Polynomial.derivative_add] using hp.add hq
  | monomial m c =>
    have hsmul := (hasEuclideanDerivAt_pow m a).const_mul c
    have hev : (fun x : EuclideanAlgebra n ↦ c * x ^ m) =
        fun x ↦ (Polynomial.monomial m c).eval x := by ext x; simp [Polynomial.eval_monomial]
    have hder : c * ((m : ℝ) • a ^ (m - 1)) = (Polynomial.monomial m c).derivative.eval a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_assoc]
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm]
    rw [hev, hder] at hsmul; exact hsmul

private lemma contDiff_eval_polynomial {n : ℕ} (p : Polynomial (EuclideanAlgebra n)) :
    ContDiff ℝ ∞ (fun x : EuclideanAlgebra n ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial m c =>
    have hpow : ContDiff ℝ ∞ (fun x : EuclideanAlgebra n ↦ x ^ m) := by
      induction m with
      | zero => simpa using contDiff_const
      | succ m ih =>
        rw [show (fun x : EuclideanAlgebra n ↦ x ^ (m + 1)) =
          (fun p : EuclideanAlgebra n × EuclideanAlgebra n ↦ p.1 * p.2) ∘
            (fun x ↦ (x ^ m, x)) from by ext x; simp [pow_succ]]
        exact (contDiff_mul n).comp (ih.prodMk contDiff_id)
    rw [show (fun x : EuclideanAlgebra n ↦ (Polynomial.monomial m c).eval x) =
      (fun p : EuclideanAlgebra n × EuclideanAlgebra n ↦ p.1 * p.2) ∘ (fun x ↦ (c, x ^ m)) from
      by ext x; simp [Polynomial.eval_monomial]]
    exact (contDiff_mul n).comp (contDiff_const.prodMk hpow)

/-- Every polynomial function `x ↦ p.eval x` on `EuclideanAlgebra n` is entire
(`IsEuclideanAnalyticOn` on `Set.univ`). -/
theorem polynomial_isEuclideanAnalyticOn {n : ℕ} (p : Polynomial (EuclideanAlgebra n)) :
    IsEuclideanAnalyticOn (fun x ↦ p.eval x) Set.univ :=
  isEuclideanAnalyticOn_of_differentiable_contDiff isOpen_univ
    (fun a _ ↦ (hasEuclideanDerivAt_eval_polynomial p a).euclideanDifferentiableAt)
    ((contDiff_eval_polynomial p).of_le (by simp)).contDiffOn

private lemma coord_mul_eq_sum {n : ℕ} (u v : EuclideanAlgebra n) (j : Fin n) :
    coord j (u * v) =
      ∑ a : Fin n, ∑ b : Fin n,
        coord a u * coord b v * coord j (basisVec n a * basisVec n b) := by
  have hu : u = ∑ a : Fin n, coord a u • basisVec n a := (sum_coord_smul_basisVec u).symm
  have hv : v = ∑ b : Fin n, coord b v • basisVec n b := (sum_coord_smul_basisVec v).symm
  conv_lhs => rw [hu, hv, Finset.sum_mul]
  change coordL j (∑ a : Fin n, coord a u • basisVec n a *
      ∑ b : Fin n, coord b v • basisVec n b) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, coordL_apply]

/-- Each coordinate component `x ↦ coord j (p.eval x)` of a polynomial function on
`EuclideanAlgebra n` is the evaluation of a real multivariate polynomial in `n` variables. -/
theorem exists_mvPolynomial_eval_coord_polynomial {n : ℕ} (p : Polynomial (EuclideanAlgebra n))
    (j : Fin n) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      ∀ x : EuclideanAlgebra n, coord j (p.eval x) = MvPolynomial.eval x.toEuclidean.ofLp q := by
  suffices h : ∃ Q : Fin n → MvPolynomial (Fin n) ℝ,
      ∀ m : Fin n, ∀ x : EuclideanAlgebra n,
        coord m (p.eval x) = MvPolynomial.eval x.toEuclidean.ofLp (Q m) by
    obtain ⟨Q, hQ⟩ := h; exact ⟨Q j, hQ j⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp; obtain ⟨Q, hQ⟩ := hq
    refine ⟨fun m ↦ P m + Q m, fun m x ↦ ?_⟩; simp [Polynomial.eval_add, hP m x, hQ m x]
  | monomial k c =>
    have hpow : ∀ r : ℕ, ∃ R : Fin n → MvPolynomial (Fin n) ℝ,
        ∀ m : Fin n, ∀ x : EuclideanAlgebra n,
          coord m (x ^ r) = MvPolynomial.eval x.toEuclidean.ofLp (R m) := by
      intro r; induction r with
      | zero => exact ⟨fun m ↦ MvPolynomial.C (coord m 1), fun m x ↦ by simp⟩
      | succ r ihr =>
        obtain ⟨R, hR⟩ := ihr
        refine ⟨fun m ↦ ∑ a : Fin n, ∑ b : Fin n,
          R a * MvPolynomial.X b * MvPolynomial.C (coord m (basisVec n a * basisVec n b)),
          fun m x ↦ ?_⟩
        rw [pow_succ, coord_mul_eq_sum]
        simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hR a x, coord_def]
    obtain ⟨R, hR⟩ := hpow k
    refine ⟨fun m ↦ ∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.C (coord a c) * R b * MvPolynomial.C (coord m (basisVec n a * basisVec n b)),
      fun m x ↦ ?_⟩
    rw [Polynomial.eval_monomial, coord_mul_eq_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; rw [hR b x]

/-- For `1 ≤ k`, every coordinate component of a polynomial function `x ↦ p.eval x` on
`EuclideanAlgebra (2 * k)` is both a real multivariate polynomial and harmonic on all of
`EuclideanAlgebra (2 * k)`. -/
theorem corollary_poly_harmonic {k : ℕ} (hk : 1 ≤ k)
    (p : Polynomial (EuclideanAlgebra (2 * k))) (j : Fin (2 * k)) :
    (∃ q : MvPolynomial (Fin (2 * k)) ℝ,
      ∀ x : EuclideanAlgebra (2 * k),
        coord j (p.eval x) = MvPolynomial.eval x.toEuclidean.ofLp q) ∧
      InnerProductSpace.HarmonicOnNhd
        (fun x : EuclideanAlgebra (2 * k) ↦ coord j (p.eval x)) Set.univ :=
  ⟨exists_mvPolynomial_eval_coord_polynomial p j,
    harmonicOnNhd_coord_analyticOn hk isOpen_univ (polynomial_isEuclideanAnalyticOn p) j⟩

end Polynomials

/-! ### Example 6.1: Non-harmonic analytic function `x ↦ x ^ 2` in odd dimension `ℝ_{2k - 1}` -/

section OddExample

/-- On any `EuclideanAlgebra n`, `y ↦ y ^ 2` has Euclidean derivative `(2 : ℝ) • x` at `x`. -/
theorem hasEuclideanDerivAt_sq {n : ℕ} (x : EuclideanAlgebra n) :
    HasEuclideanDerivAt (fun y : EuclideanAlgebra n ↦ y ^ 2) ((2 : ℝ) • x) x := by
  simpa using hasEuclideanDerivAt_pow 2 x

/-- On `EuclideanAlgebra (2 * k - 1)`, `x ↦ x ^ 2` is entire (`IsEuclideanAnalyticOn` on
`Set.univ`). -/
theorem sq_isEuclideanAnalyticOn (k : ℕ) :
    IsEuclideanAnalyticOn (fun x : EuclideanAlgebra (2 * k - 1) ↦ x ^ 2) Set.univ := by
  rw [show (fun x : EuclideanAlgebra (2 * k - 1) ↦ x ^ 2) =
    fun x ↦ (Polynomial.X ^ 2 : Polynomial (EuclideanAlgebra (2 * k - 1))).eval x from
    by ext x; simp]
  exact polynomial_isEuclideanAnalyticOn (Polynomial.X ^ 2)

private lemma coord_basisVec_mul_eq {n : ℕ} (i j m : Fin n) :
    coord m (basisVec n i * basisVec n j) =
      (if i.1 + j.1 = m.1 then 1 else 0) - (if i.1 + j.1 = m.1 + n then 1 else 0) := by
  have hm := m.isLt
  by_cases hlt : i.1 + j.1 < n
  · rw [basisVec_mul_basisVec_of_lt hlt, coord_basisVec]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | norm_num
  · rw [basisVec_mul_basisVec_of_le (not_lt.mp hlt), coord_neg, coord_basisVec]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | norm_num

private lemma coord_basisVec_sq_zero {n : ℕ} (ℓ m : Fin n)
    (h1 : ℓ.1 + ℓ.1 ≠ m.1) (h2 : ℓ.1 + ℓ.1 ≠ m.1 + n) :
    coord m (basisVec n ℓ * basisVec n ℓ) = 0 := by
  rw [coord_basisVec_mul_eq]; simp [h1, h2]

/-- Explicit coordinate expansion of `coord m (x ^ 2)` in `EuclideanAlgebra (2 * k - 1)` as the
difference of sums over index pairs `(i, j)` with `i + j = m` and `i + j = m + (2 * k - 1)`. -/
theorem coord_sq_odd_eq (k : ℕ) (m : Fin (2 * k - 1)) (x : EuclideanAlgebra (2 * k - 1)) :
    coord m (x ^ 2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (2 * k - 1) × Fin (2 * k - 1) ↦
        p.1.1 + p.2.1 = m.1), coord p.1 x * coord p.2 x) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin (2 * k - 1) × Fin (2 * k - 1) ↦
        p.1.1 + p.2.1 = m.1 + (2 * k - 1)), coord p.1 x * coord p.2 x) := by
  rw [pow_two, coord_mul_eq_sum, ← Fintype.sum_prod_type']
  have hterm : ∀ p : Fin (2 * k - 1) × Fin (2 * k - 1),
      coord p.1 x * coord p.2 x * coord m (basisVec (2 * k - 1) p.1 * basisVec (2 * k - 1) p.2) =
      (if p.1.1 + p.2.1 = m.1 then coord p.1 x * coord p.2 x else 0) -
        (if p.1.1 + p.2.1 = m.1 + (2 * k - 1) then coord p.1 x * coord p.2 x else 0) := by
    intro p; rw [coord_basisVec_mul_eq p.1 p.2 m]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_filter]

private lemma algPartialDeriv_sq_coord {n : ℕ} (ℓ m : Fin n) (y : EuclideanAlgebra n) :
    algPartialDeriv ℓ (fun z ↦ coord m (z ^ 2)) y = 2 * coord m (y * basisVec n ℓ) := by
  rw [algPartialDeriv_def]
  have hpoly : (fun t : ℝ ↦ coord m ((y + t • basisVec n ℓ) ^ 2)) =
      fun t : ℝ ↦ coord m (y ^ 2) + t * (2 * coord m (y * basisVec n ℓ)) +
        t ^ 2 * coord m (basisVec n ℓ * basisVec n ℓ) := by
    ext t
    have hsq : (y + t • basisVec n ℓ) ^ 2 =
        y ^ 2 + (2 * t) • (y * basisVec n ℓ) + t ^ 2 • (basisVec n ℓ * basisVec n ℓ) := by
      rw [pow_two, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
        mul_comm (basisVec n ℓ) y, ← pow_two, ← pow_two]; module
    rw [hsq, coord_add, coord_add, coord_smul, coord_smul]; ring
  rw [hpoly]
  have h1 : HasDerivAt (fun t : ℝ ↦ coord m (y ^ 2) + t * (2 * coord m (y * basisVec n ℓ)))
      (2 * coord m (y * basisVec n ℓ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * coord m (y * basisVec n ℓ))).const_add
      (coord m (y ^ 2))
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * coord m (basisVec n ℓ * basisVec n ℓ)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (coord m (basisVec n ℓ * basisVec n ℓ)))
  simpa using (h1.fun_add h2).deriv

private lemma algPartialDeriv_algPartialDeriv_sq_coord {n : ℕ} (ℓ m : Fin n)
    (x : EuclideanAlgebra n) :
    algPartialDeriv ℓ (algPartialDeriv ℓ (fun z ↦ coord m (z ^ 2))) x =
      2 * coord m (basisVec n ℓ * basisVec n ℓ) := by
  rw [show algPartialDeriv ℓ (fun z ↦ coord m (z ^ 2)) = fun y ↦ 2 * coord m (y * basisVec n ℓ)
    from funext (algPartialDeriv_sq_coord ℓ m), algPartialDeriv_def]
  rw [show (fun t : ℝ ↦ 2 * coord m ((x + t • basisVec n ℓ) * basisVec n ℓ)) = fun t : ℝ ↦
    2 * coord m (x * basisVec n ℓ) + t * (2 * coord m (basisVec n ℓ * basisVec n ℓ)) from by
    ext t; rw [add_mul, smul_mul_assoc, coord_add, coord_smul]; ring]
  have hderiv : HasDerivAt
      (fun t : ℝ ↦
        2 * coord m (x * basisVec n ℓ) + t * (2 * coord m (basisVec n ℓ * basisVec n ℓ)))
      (2 * coord m (basisVec n ℓ * basisVec n ℓ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (2 * coord m (basisVec n ℓ * basisVec n ℓ))).const_add (2 * coord m (x * basisVec n ℓ))
  exact hderiv.deriv

/-- In `EuclideanAlgebra (2 * k - 1)` (`1 < k`), the sum of pure second coordinate partial
derivatives of `y ↦ coord m (y ^ 2)` is identically `2` when `(m : ℕ)` is even and `-2` when
`(m : ℕ)` is odd. -/
theorem laplacian_coord_sq_odd {k : ℕ} (hk : 1 < k) (m : Fin (2 * k - 1))
    (x : EuclideanAlgebra (2 * k - 1)) :
    ∑ ℓ : Fin (2 * k - 1),
      algPartialDeriv ℓ (algPartialDeriv ℓ (fun y ↦ coord m (y ^ 2))) x =
      if Even (m : ℕ) then 2 else -2 := by
  simp_rw [algPartialDeriv_algPartialDeriv_sq_coord]
  have hm := m.isLt
  by_cases heven : Even (m : ℕ)
  · simp only [heven, ↓reduceIte]; obtain ⟨r, hr⟩ := heven
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · simp only [coord_basisVec_mul_eq, show (r + r = m.1) = True from eq_true (by omega),
        show (r + r = m.1 + (2 * k - 1)) = False from eq_false (by omega), ↓reduceIte]; norm_num
    · intro ℓ _ hℓ
      rw [coord_basisVec_sq_zero ℓ m (fun h ↦ hℓ (Fin.ext (by dsimp; omega))) (by omega), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [heven, ↓reduceIte]
    have hodd : (m : ℕ) % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h ↦ heven (Nat.even_iff.mpr h))
    let r : ℕ := ((m : ℕ) + (2 * k - 1)) / 2
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · simp only [coord_basisVec_mul_eq, show (r + r = m.1) = False from eq_false (by omega),
        show (r + r = m.1 + (2 * k - 1)) = True from eq_true (by omega), ↓reduceIte]; norm_num
    · intro ℓ _ hℓ
      rw [coord_basisVec_sq_zero ℓ m (by omega) (fun h ↦ hℓ (Fin.ext (by dsimp; omega))), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- In `EuclideanAlgebra (2 * k - 1)` (`1 < k`), no coordinate component of `y ↦ y ^ 2` is
harmonic on `Set.univ`. -/
theorem not_harmonicOnNhd_coord_sq_odd {k : ℕ} (hk : 1 < k) (m : Fin (2 * k - 1)) :
    ¬ InnerProductSpace.HarmonicOnNhd
      (fun y : EuclideanAlgebra (2 * k - 1) ↦ coord m (y ^ 2)) Set.univ := by
  intro hharm
  let g := (fun y : EuclideanAlgebra (2 * k - 1) ↦ coord m (y ^ 2)) ∘
    (toEuclideanEquiv (2 * k - 1)).symm
  have hharm' : InnerProductSpace.HarmonicOnNhd g Set.univ := by
    rw [← Set.preimage_univ (f := (toEuclideanEquiv (2 * k - 1)).symm)]
    exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff
      (toEuclideanEquiv (2 * k - 1)).symm).mpr hharm
  have hlap0 : Laplacian.laplacian g 0 = 0 := (hharm' 0 (Set.mem_univ 0)).2.eq_of_nhds
  rw [laplacian_eq_sum_partialDeriv isOpen_univ hharm'.contDiffOn (Set.mem_univ 0)] at hlap0
  have hsum : ∑ i : Fin (2 * k - 1), partialDeriv i (partialDeriv i g) 0 =
      ∑ i : Fin (2 * k - 1), algPartialDeriv i (algPartialDeriv i
        (fun y : EuclideanAlgebra (2 * k - 1) ↦ coord m (y ^ 2))) 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa [g] using (algPartialDeriv_algPartialDeriv_eq i i
        (fun y : EuclideanAlgebra (2 * k - 1) ↦ coord m (y ^ 2)) 0).symm
  rw [hsum, laplacian_coord_sq_odd hk m 0] at hlap0
  split_ifs at hlap0 <;> norm_num at hlap0

/-- Explicit `n = 3` (`k = 2`) evaluation of the coordinate Laplacians of `y ↦ y ^ 2`:
at `m = 1` the Laplacian is `-2 ≠ -(2 : ℝ) - 2 * 2`, and at `m = 2` the Laplacian is
`2 ≠ (3 : ℝ) + 1`. -/
theorem ex_odd_paper_formula_counterexample (x : EuclideanAlgebra 3) :
    (∑ ℓ : Fin 3, algPartialDeriv ℓ (algPartialDeriv ℓ (fun y ↦ coord 1 (y ^ 2))) x = -2 ∧
      (-2 : ℝ) ≠ -(2 : ℝ) - 2 * 2) ∧
    (∑ ℓ : Fin 3, algPartialDeriv ℓ (algPartialDeriv ℓ (fun y ↦ coord 2 (y ^ 2))) x = 2 ∧
      (2 : ℝ) ≠ (3 : ℝ) + 1) := by
  have h1 := laplacian_coord_sq_odd (k := 2) (by decide) 1 x
  have h2 := laplacian_coord_sq_odd (k := 2) (by decide) 2 x
  norm_num at h1 h2; exact ⟨⟨h1, by norm_num⟩, ⟨h2, by norm_num⟩⟩

end OddExample

/-! ### Sphere probability measure, Mean Value Theorem, and Liouville's Theorem -/

section MeanValueAndLiouville

private lemma nontrivial_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (EuclideanAlgebra n) :=
  ⟨⟨basisVec n ⟨0, hn⟩, 0, fun h ↦ by
    have hc := congrArg (coord ⟨0, hn⟩) h
    rw [coord_basisVec, coord_zero] at hc; simp only [↓reduceIte] at hc; norm_num at hc⟩⟩

private noncomputable def sphereScaleMap {n : ℕ} (a : EuclideanAlgebra n) {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanAlgebra n) 1) : Metric.sphere a r :=
  ⟨a + r • θ.1, by simp [norm_smul, norm_eq_of_mem_sphere θ, Real.norm_of_nonneg hr.le]⟩

private lemma measurable_sphereScaleMap {n : ℕ} (a : EuclideanAlgebra n) {r : ℝ} (hr : 0 < r) :
    Measurable (sphereScaleMap a hr) :=
  Continuous.measurable (Continuous.subtype_mk (by fun_prop) _)

/-- The normalized surface probability measure on `Metric.sphere a r` in `EuclideanAlgebra n` for
`0 < r` (and `0` when `r ≤ 0`), obtained as the pushforward of normalized `volume.toSphere` along
`θ ↦ a + r • θ`. -/
noncomputable def sphereProbMeasure {n : ℕ} (a : EuclideanAlgebra n) (r : ℝ) :
    MeasureTheory.Measure (Metric.sphere a r) :=
  if hr : 0 < r then
    MeasureTheory.Measure.map (sphereScaleMap a hr)
      (((MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).toSphere
          Set.univ)⁻¹ •
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).toSphere)
  else 0

/-- Defining formula for `sphereProbMeasure`. -/
theorem sphereProbMeasure_def {n : ℕ} (a : EuclideanAlgebra n) (r : ℝ) :
    sphereProbMeasure a r =
      if hr : 0 < r then
        MeasureTheory.Measure.map
          (fun θ : Metric.sphere (0 : EuclideanAlgebra n) 1 ↦
            (⟨a + r • θ.1, by
              simp [norm_smul, norm_eq_of_mem_sphere θ, Real.norm_of_nonneg hr.le]⟩ :
              Metric.sphere a r))
          (((MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).toSphere
              Set.univ)⁻¹ •
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).toSphere)
      else 0 := by rfl

@[simp]
theorem sphereProbMeasure_of_nonpos {n : ℕ} (a : EuclideanAlgebra n) {r : ℝ} (hr : r ≤ 0) :
    sphereProbMeasure a r = 0 := by
  rw [sphereProbMeasure_def, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hr))]

/-- For `1 ≤ n` and `0 < r`, `sphereProbMeasure a r` is a probability measure. -/
theorem isProbabilityMeasure_sphereProbMeasure {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanAlgebra n) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IsProbabilityMeasure (sphereProbMeasure a r) := by
  have _ : Nontrivial (EuclideanAlgebra n) := nontrivial_of_one_le hn
  let μ : MeasureTheory.Measure (EuclideanAlgebra n) := MeasureTheory.volume
  have hne : μ.toSphere Set.univ ≠ 0 :=
    mt MeasureTheory.Measure.measure_univ_eq_zero.mp μ.toSphere_ne_zero
  have htop : μ.toSphere Set.univ ≠ ⊤ := MeasureTheory.measure_ne_top μ.toSphere Set.univ
  refine ⟨?_⟩
  rw [sphereProbMeasure_def, dite_eq_left_of_eq_true (eq_true hr)]
  change (MeasureTheory.Measure.map (sphereScaleMap a hr)
      ((μ.toSphere Set.univ)⁻¹ • μ.toSphere)) Set.univ = 1
  rw [MeasureTheory.Measure.map_apply (measurable_sphereScaleMap a hr) MeasurableSet.univ,
    Set.preimage_univ]
  exact ENNReal.inv_mul_cancel hne htop

/-- Typeclass instance witnessing that `sphereProbMeasure a r` is a probability measure whenever
`Fact (1 ≤ n)` and `Fact (0 < r)`. -/
instance instIsProbabilityMeasureSphereProbMeasure {n : ℕ} [Fact (1 ≤ n)]
    (a : EuclideanAlgebra n) {r : ℝ} [Fact (0 < r)] :
    MeasureTheory.IsProbabilityMeasure (sphereProbMeasure a r) :=
  isProbabilityMeasure_sphereProbMeasure Fact.out a Fact.out

private lemma volume_map_linearIsometryEquiv {n : ℕ}
    (L : EuclideanAlgebra n ≃ₗᵢ[ℝ] EuclideanAlgebra n) :
    MeasureTheory.Measure.map L
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)) =
      MeasureTheory.volume := by
  let L' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((toEuclideanEquiv n).symm.trans L).trans (toEuclideanEquiv n)
  have hcomm : (L : EuclideanAlgebra n → EuclideanAlgebra n) ∘ (toEuclideanEquiv n).symm =
      (toEuclideanEquiv n).symm ∘ L' := by ext v; simp [L']
  rw [← (measurePreserving_toEuclideanEquiv_symm n).map_eq,
    MeasureTheory.Measure.map_map L.continuous.measurable
      (toEuclideanEquiv n).symm.continuous.measurable, hcomm,
    ← MeasureTheory.Measure.map_map (toEuclideanEquiv n).symm.continuous.measurable
      L'.continuous.measurable, L'.measurePreserving.map_eq]

/-- Rotational invariance of `sphereProbMeasure a r`: any linear isometry equivalence `L` shifted
to center `a` (`x ↦ a + L (x - a)`) preserves `sphereProbMeasure a r`. -/
theorem sphereProbMeasure_map_linearIsometryEquiv {n : ℕ} (a : EuclideanAlgebra n) (r : ℝ)
    (L : EuclideanAlgebra n ≃ₗᵢ[ℝ] EuclideanAlgebra n) :
    MeasureTheory.Measure.map
        (fun x : Metric.sphere a r ↦
          (⟨a + L (x.1 - a), by
            rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, L.norm_map, ← dist_eq_norm,
              ← Metric.mem_sphere]; exact x.2⟩ : Metric.sphere a r))
        (sphereProbMeasure a r) =
      sphereProbMeasure a r := by
  by_cases hr : 0 < r
  · rw [sphereProbMeasure_def, dite_eq_left_of_eq_true (eq_true hr)]
    let μ : MeasureTheory.Measure (EuclideanAlgebra n) := MeasureTheory.volume
    let T : Metric.sphere a r → Metric.sphere a r := fun x ↦
      ⟨a + L (x.1 - a), by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, L.norm_map, ← dist_eq_norm,
          ← Metric.mem_sphere]; exact x.2⟩
    let g : Metric.sphere (0 : EuclideanAlgebra n) 1 → Metric.sphere (0 : EuclideanAlgebra n) 1 :=
      Subtype.map L fun x hx ↦ by simpa using hx
    have hT : Measurable T := Continuous.measurable (Continuous.subtype_mk
      (continuous_const.add (L.continuous.comp (continuous_subtype_val.sub continuous_const))) _)
    have hg : Measurable g := L.continuous.measurable.subtype_map _
    have hcomp : T ∘ sphereScaleMap a hr = sphereScaleMap a hr ∘ g := by
      ext θ; simp [T, sphereScaleMap, g]
    have hg_map : MeasureTheory.Measure.map g ((μ.toSphere Set.univ)⁻¹ • μ.toSphere) =
        (μ.toSphere Set.univ)⁻¹ • μ.toSphere := by
      ext s hs
      rw [MeasureTheory.Measure.map_apply hg hs]
      change (μ.toSphere Set.univ)⁻¹ * μ.toSphere (g ⁻¹' s) =
        (μ.toSphere Set.univ)⁻¹ * μ.toSphere s
      rw [← MeasureTheory.Measure.map_apply hg hs, L.map_toSphere μ]
      dsimp only [μ]; rw [volume_map_linearIsometryEquiv L]
    change MeasureTheory.Measure.map T (MeasureTheory.Measure.map (sphereScaleMap a hr)
        ((μ.toSphere Set.univ)⁻¹ • μ.toSphere)) =
      MeasureTheory.Measure.map (sphereScaleMap a hr) ((μ.toSphere Set.univ)⁻¹ • μ.toSphere)
    rw [MeasureTheory.Measure.map_map hT (measurable_sphereScaleMap a hr), hcomp,
      ← MeasureTheory.Measure.map_map (measurable_sphereScaleMap a hr) hg, hg_map]
  · rw [sphereProbMeasure_of_nonpos a (not_lt.mp hr), MeasureTheory.Measure.map_zero]

/-- Integration against `sphereProbMeasure a r` equals the average over the unit sphere against
`volume.toSphere`. -/
theorem integral_sphereProbMeasure {n : ℕ} (hn : 1 ≤ n) (a : EuclideanAlgebra n)
    {r : ℝ} (hr : 0 < r) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanAlgebra n → F} (hg : ContinuousOn g (Metric.sphere a r)) :
    ∫ x : Metric.sphere a r, g x.1 ∂(sphereProbMeasure a r) =
      ⨍ θ : Metric.sphere (0 : EuclideanAlgebra n) 1, g (a + r • θ.1)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanAlgebra n)).toSphere := by
  have _ : Nontrivial (EuclideanAlgebra n) := nontrivial_of_one_le hn
  let μ : MeasureTheory.Measure (EuclideanAlgebra n) := MeasureTheory.volume
  have hg_cont : Continuous (fun x : Metric.sphere a r ↦ g x.1) :=
    hg.comp_continuous continuous_subtype_val fun x ↦ x.2
  rw [sphereProbMeasure_def, dite_eq_left_of_eq_true (eq_true hr)]
  change ∫ x : Metric.sphere a r, g x.1 ∂(MeasureTheory.Measure.map (sphereScaleMap a hr)
      ((μ.toSphere Set.univ)⁻¹ • μ.toSphere)) = _
  rw [MeasureTheory.integral_map (measurable_sphereScaleMap a hr).aemeasurable
      hg_cont.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_inv,
    ← MeasureTheory.measureReal_def, MeasureTheory.average_eq]
  rfl

/-- Mean value theorem for analytic functions: for an analytic function `f` on an open set
`Ω ⊆ EuclideanAlgebra (2 * k)` (`1 ≤ k`), the integral of `f` against `sphereProbMeasure a r`
equals `f a` whenever `0 < r` and `Metric.closedBall a r ⊆ Ω`. -/
theorem meanValue_analyticOn {k : ℕ} (hk : 1 ≤ k) {Ω : Set (EuclideanAlgebra (2 * k))}
    (hΩ : IsOpen Ω) {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Ω) (a : EuclideanAlgebra (2 * k)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall a r ⊆ Ω) :
    ∫ x : Metric.sphere a r, f x.1 ∂(sphereProbMeasure a r) = f a := by
  have hn : 1 ≤ 2 * k := by omega
  have _ : Nontrivial (EuclideanAlgebra (2 * k)) := nontrivial_of_one_le hn
  have hcont : ContinuousOn f (Metric.sphere a r) :=
    (hf.contDiffOn hΩ).continuousOn.mono (Metric.sphere_subset_closedBall.trans hball)
  rw [integral_sphereProbMeasure hn a hr hcont]
  exact ((harmonicOnNhd_analyticOn hk hΩ hf).mono hball).average_toSphere_eq
    (μ := MeasureTheory.volume) hr.le

/-- Any bounded entire analytic function on `EuclideanAlgebra (2 * k)` (`1 ≤ k`) takes equal
values at every pair of points. -/
theorem eq_of_isEuclideanAnalyticOn_univ_of_bdd {k : ℕ} (hk : 1 ≤ k)
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Set.univ)
    (hbd : ∃ M : ℝ, ∀ x : EuclideanAlgebra (2 * k), ‖f x‖ ≤ M)
    (x y : EuclideanAlgebra (2 * k)) :
    f x = f y := by
  obtain ⟨M, hM⟩ := hbd
  have hharm : InnerProductSpace.HarmonicOnNhd f Set.univ :=
    harmonicOnNhd_analyticOn hk isOpen_univ hf
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  by_contra hne
  set d : ℝ := ‖f x - f y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set C : ℝ := 2 ^ Module.finrank ℝ (EuclideanAlgebra (2 * k)) *
    Module.finrank ℝ (EuclideanAlgebra (2 * k)) * M * dist x y
  have hC : 0 ≤ C := by positivity
  set s : ℝ := (C + 1) / d
  have hs : 0 < s := div_pos (by linarith) hd
  have hlip := (hharm.mono (Set.subset_univ (Metric.closedBall x s))).norm_sub_le_of_norm_le
    (hharm.mono (Set.subset_univ (Metric.closedBall y s))) (fun w _ ↦ hM w) hs
  change d ≤ C / s at hlip; rw [le_div_iff₀ hs] at hlip
  have hmul : d * s = C + 1 := mul_div_cancel₀ _ hd.ne'; linarith

/-- Liouville's theorem for entire analytic functions: every bounded entire analytic function on
`EuclideanAlgebra (2 * k)` (`1 ≤ k`) is constant. -/
theorem liouville_entire {k : ℕ} (hk : 1 ≤ k)
    {f : EuclideanAlgebra (2 * k) → EuclideanAlgebra (2 * k)}
    (hf : IsEuclideanAnalyticOn f Set.univ)
    (hbd : ∃ M : ℝ, ∀ x : EuclideanAlgebra (2 * k), ‖f x‖ ≤ M) :
    ∃ c : EuclideanAlgebra (2 * k), ∀ x : EuclideanAlgebra (2 * k), f x = c :=
  ⟨f 0, fun x ↦ eq_of_isEuclideanAnalyticOn_univ_of_bdd hk hf hbd x 0⟩

end MeanValueAndLiouville

end EuclideanAlgebra

end Papers.arxiv_2107_04896
