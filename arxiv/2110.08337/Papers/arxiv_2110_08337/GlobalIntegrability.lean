module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro F. da Silva Júnior, "On the
   Integrability of Pfaffian Forms on ${\mathbb R}^{n}$", arXiv:2110.08337 (v3),
   https://arxiv.org/abs/2110.08337. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2110_08337.PfaffCurves

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Papers.arxiv_2110_08337.Caratheodory

/-!
# Surrounding Lines, Monotone Leaf Pullbacks, and Global `a.e.` Integrability on `ℝⁿ`

This module formalizes the geometric and measure-theoretic foundations of global almost-everywhere
integrability for Pfaffian `1`-forms on open subsets of `EuclideanSpace ℝ (Fin n)` and completes
Theorem 5 of `arXiv:2110.08337v3`, under standard Lean axioms:

1. **Surrounding-line geometry**: coordinate-update points on `surroundingLine p i` and proof that
   the union `⋃ i, surroundingLine p i` of all `n` coordinate lines through `p` is never a
   neighborhood of `p` when `2 ≤ n`.
2. **Monotone leaf parametrization and Lebesgue differentiation**: almost-everywhere
   differentiability of monotone leaf families in the free coordinate parameter together with total
   differential expansion and cancellation of non-free coordinate components along the Pfaffian
   leaf PDE.
3. **Global almost-everywhere integrability from local integrability**: Vitali disjoint ball
   covering argument proving `IsLocallyIntegrableOn ω B → IsGloballyIntegrableAEOn ω B` for every
   dimension `n : ℕ`, plus almost-everywhere `ω = μ • dψ` extraction on `B`.
4. **Surrounding-line Carathéodory reductions and Theorem 5**: reduction of ambient and
   neighborhood Carathéodory inaccessibility to coordinate surrounding lines, yielding Theorem 5
   (`isLocallyIntegrableOn_of_surroundingLine`, `isGloballyIntegrableAEOn_of_surroundingLine`,
   and `isGloballyIntegrableAEOn_of_surroundingLine_local`), instantiated on the smooth
   nowhere-vanishing inexact `3`-variable form `ω = exp(x_2) (dx_0 + x_1 dx_1)` on `ℝ³`.

## Main declarations

* `Papers.«arxiv-2110.08337».updateCoord`: coordinate replacement `updateCoord x k c` along
  `surroundingLine x k`.
* `Papers.«arxiv-2110.08337».iUnion_surroundingLine_not_mem_nhds`: for `2 ≤ n`, the union of the `n`
  surrounding coordinate lines at `p` is not a neighborhood of `p`.
* `Papers.«arxiv-2110.08337».leaf_family_total_differential_eq` /
  `pfaffian_pullback_along_leaf_family_ae` / `oneForm_pullback_along_leaf_family_ae`: total
  differential expansion, Lebesgue differentiation along a monotone leaf parameter, and
  almost-everywhere pullback reduction to a single differential in the free parameter.
* `Papers.«arxiv-2110.08337».isGloballyIntegrableAEOn_of_isLocallyIntegrableOn`: every locally
  integrable Pfaffian form on an open set `B ⊆ ℝⁿ` is globally integrable outside a Lebesgue null
  subset `Z ⊆ B`.
* `Papers.«arxiv-2110.08337».IsGloballyIntegrableAEOn.ae_eq_smul_differentialOneForm`: extraction of
  `μ` and `ψ` satisfying `μ x ≠ 0`, `DifferentiableAt ℝ ψ x`, and `ω x = μ x • dψ x` almost
  everywhere on `B`.
* `Papers.«arxiv-2110.08337».hasAmbientCaratheodoryInaccessibilityOn_of_surroundingLine` /
  `hasCaratheodoryInaccessibilityOn_of_surroundingLine`: surrounding-line sufficient conditions for
  Carathéodory horizontal inaccessibility.
* `Papers.«arxiv-2110.08337».isLocallyIntegrableOn_of_surroundingLine` /
  `isGloballyIntegrableAEOn_of_surroundingLine` /
  `isGloballyIntegrableAEOn_of_surroundingLine_local`: Theorem 5 (local and global almost-everywhere
  integrability from surrounding-line horizontal inaccessibility).
* `Papers.«arxiv-2110.08337».inexactThreeVarsForm` / `global_inexact_three_vars_witness`: smooth
  nowhere-vanishing inexact `1`-form `exp(x_2) (dx_0 + x_1 dx_1)` on `ℝ³` satisfying
  surrounding-line inaccessibility and global almost-everywhere integrability.

## Source correspondence

* `arXiv:2110.08337v3`, Definition 3.1 (`main.tex:514-518`):
  `updateCoord`, `iUnion_surroundingLine_not_mem_nhds`.
* `arXiv:2110.08337v3`, Section 3, Equations (48)–(52) (`main.tex:531-565`):
  `leaf_family_total_differential_eq`, `pfaffian_pullback_along_leaf_family_ae`,
  `oneForm_pullback_along_leaf_family_ae`.
* `arXiv:2110.08337v3`, Theorem 5 (`main.tex:519-520`, global gluing & reductions)
  and Section 4 (`main.tex:565, 579`): `isGloballyIntegrableAEOn_of_isLocallyIntegrableOn`,
  `IsGloballyIntegrableAEOn.ae_eq_smul_differentialOneForm`,
  `hasAmbientCaratheodoryInaccessibilityOn_of_surroundingLine`,
  `hasCaratheodoryInaccessibilityOn_of_surroundingLine`,
  `isLocallyIntegrableOn_of_surroundingLine`,
  `isGloballyIntegrableAEOn_of_surroundingLine`,
  `isGloballyIntegrableAEOn_of_surroundingLine_local`.
-/

public section

namespace Papers.arxiv_2110_08337

open Set MeasureTheory
open scoped Topology NNReal

/-! ### Coordinate updates and surrounding-line geometry -/

/-- Point in `EuclideanSpace ℝ (Fin n)` obtained by replacing the `k`-th coordinate of `x` with `c`
while keeping all coordinates `j ≠ k` unchanged. -/
def updateCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp k c)

theorem updateCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (c : ℝ) :
    updateCoord x k c = WithLp.toLp 2 (Function.update x.ofLp k c) := by
  rfl

@[simp]
theorem updateCoord_same {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (c : ℝ) :
    updateCoord x k c k = c := by
  simp [updateCoord]

@[simp]
theorem updateCoord_of_ne {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {k j : Fin n} (c : ℝ)
    (h : j ≠ k) :
    updateCoord x k c j = x j := by
  simp [updateCoord, h]

@[simp]
theorem updateCoord_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    updateCoord x k (x k) = x := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- Updating the `k`-th coordinate of `x` produces a point on `surroundingLine x k`. -/
theorem updateCoord_mem_surroundingLine {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (c : ℝ) :
    updateCoord x k c ∈ surroundingLine x k := by
  rw [mem_surroundingLine_iff]
  intro j hjk
  exact updateCoord_of_ne c hjk

/-- Affine displacement representation `updateCoord x k c = x + (c - x k) • e_k`. -/
theorem updateCoord_eq_add_smul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (c : ℝ) :
    updateCoord x k c = x + (c - x k) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- In dimension `n ≥ 2`, the union `⋃ i : Fin n, surroundingLine p i` of the `n` coordinate
surrounding lines at `p` is not a neighborhood of `p` in `EuclideanSpace ℝ (Fin n)`. -/
theorem iUnion_surroundingLine_not_mem_nhds {n : ℕ} (hn : 2 ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) :
    (⋃ i : Fin n, surroundingLine p i) ∉ 𝓝 p := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let q : EuclideanSpace ℝ (Fin n) :=
    p + δ • EuclideanSpace.single i₀ (1 : ℝ) + δ • EuclideanSpace.single i₁ (1 : ℝ)
  have hq_ball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p =
        δ • EuclideanSpace.single i₀ (1 : ℝ) + δ • EuclideanSpace.single i₁ (1 : ℝ) := by
      dsimp [q]
      abel
    rw [hsub]
    have hn0 : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
    have hn1 : ‖EuclideanSpace.single i₁ (1 : ℝ)‖ = 1 := by simp
    calc
      ‖δ • EuclideanSpace.single i₀ (1 : ℝ) + δ • EuclideanSpace.single i₁ (1 : ℝ)‖
        ≤ ‖δ • EuclideanSpace.single i₀ (1 : ℝ)‖ +
            ‖δ • EuclideanSpace.single i₁ (1 : ℝ)‖ := norm_add_le _ _
      _ = |δ| * 1 + |δ| * 1 := by rw [norm_smul, norm_smul, Real.norm_eq_abs, hn0, hn1]
      _ = ε / 2 := by rw [abs_of_pos hδ]; ring
      _ < ε := by linarith
  obtain ⟨i, hqS⟩ := mem_iUnion.mp (hball hq_ball)
  rw [mem_surroundingLine_iff] at hqS
  by_cases h0 : i₀ = i
  · have h1 : i₁ ≠ i := fun h ↦ hi₀₁ (h0.trans h.symm)
    have hqi₁ := hqS i₁ h1
    have hval : q i₁ = p i₁ + δ := by simp [q, hi₀₁.symm]
    linarith
  · have hqi₀ := hqS i₀ h0
    have hval : q i₀ = p i₀ + δ := by simp [q, hi₀₁]
    linarith

/-! ### Monotone leaf parametrization and Lebesgue's differentiation theorem -/

/-- A scalar function `f` differentiable at `x` that does not depend on the `k`-th coordinate along
`surroundingLine x k` has vanishing `k`-th partial derivative at `x`. -/
theorem partialDeriv_eq_zero_of_updateCoord_const {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {k : Fin n}
    (hf : DifferentiableAt ℝ f x) (hconst : ∀ c : ℝ, f (updateCoord x k c) = f x) :
    partialDeriv f k x = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  have hfx : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single k (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) 0 :=
    hf0.comp_hasDerivAt (0 : ℝ) hline
  have heq : (fun t : ℝ ↦ f (x + t • EuclideanSpace.single k (1 : ℝ))) = fun _ : ℝ ↦ f x := by
    ext t
    have hu : x + t • EuclideanSpace.single k (1 : ℝ) = updateCoord x k (x k + t) := by
      rw [updateCoord_eq_add_smul]
      simp
    rw [hu, hconst]
  rw [heq] at hfx
  rw [partialDeriv_apply]
  exact hfx.unique (hasDerivAt_const 0 (f x))

/-- Total differential decomposition of a leaf family `(x, s) ↦ Φ x s` independent of `x k`: the
spatial directional derivative `fderiv ℝ (fun z ↦ Φ z s) x v` expands strictly over `i ≠ k`, giving
`∑ i ∈ Finset.univ.erase k, (∂_i Φ)(x, s) v_i + (∂_s Φ)(x, s) ds`. -/
theorem leaf_family_total_differential_eq {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {k : Fin n} {s : ℝ}
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z s) x)
    (hconst : ∀ c : ℝ, Φ (updateCoord x k c) s = Φ x s)
    (v : EuclideanSpace ℝ (Fin n)) (ds : ℝ) :
    fderiv ℝ (fun z ↦ Φ z s) x v + deriv (Φ x) s * ds =
      ∑ i ∈ Finset.univ.erase k, partialDeriv (fun z ↦ Φ z s) i x * v i +
        deriv (Φ x) s * ds := by
  congr 1
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  have hsum : (∑ i : Fin n, (fderiv ℝ (fun z ↦ Φ z s) x)
        (v i • EuclideanSpace.single i (1 : ℝ))) =
      ∑ i : Fin n, partialDeriv (fun z ↦ Φ z s) i x * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_apply]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    partialDeriv_eq_zero_of_updateCoord_const hdiff hconst, zero_mul, zero_add]

/-- Along a leaf family `(x, s) ↦ Φ x s` monotone in `s` whose spatial partial derivatives for
`i ≠ k` satisfy `∂_i Φ = -F_i / F_k` at `y = updateCoord x k (Φ x s)` with `F_k(y) ≠ 0`, for
Lebesgue-almost-every `s : ℝ` the map `Φ x` is differentiable at `s` and all `i ≠ k` directional
terms cancel, reducing the Pfaffian sum to `F_k(y) * deriv (Φ x) s * ds`. -/
theorem pfaffian_pullback_along_leaf_family_ae {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hFk : ∀ s : ℝ, pfaffianComponent ω k (updateCoord x k (Φ x s)) ≠ 0)
    (hpde : ∀ s : ℝ, ∀ i : Fin n, i ≠ k →
      partialDeriv (fun z ↦ Φ z s) i x =
        -pfaffianComponent ω i (updateCoord x k (Φ x s)) /
          pfaffianComponent ω k (updateCoord x k (Φ x s)))
    (hmono : Monotone (Φ x)) :
    ∀ᵐ s : ℝ, DifferentiableAt ℝ (Φ x) s ∧
      ∀ (v : EuclideanSpace ℝ (Fin n)) (ds : ℝ),
        let y := updateCoord x k (Φ x s)
        ∑ i ∈ Finset.univ.erase k, pfaffianComponent ω i y * v i +
            pfaffianComponent ω k y *
              (∑ i ∈ Finset.univ.erase k, partialDeriv (fun z ↦ Φ z s) i x * v i +
                deriv (Φ x) s * ds) =
          pfaffianComponent ω k y * deriv (Φ x) s * ds := by
  filter_upwards [hmono.ae_differentiableAt] with s hs
  refine ⟨hs, fun v ds ↦ ?_⟩
  dsimp only
  set y := updateCoord x k (Φ x s)
  have hcancel : pfaffianComponent ω k y *
        ∑ i ∈ Finset.univ.erase k, partialDeriv (fun z ↦ Φ z s) i x * v i =
      -∑ i ∈ Finset.univ.erase k, pfaffianComponent ω i y * v i := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [hpde s i hik]
    have hne : pfaffianComponent ω k y ≠ 0 := hFk s
    calc
      pfaffianComponent ω k y * (-pfaffianComponent ω i y / pfaffianComponent ω k y * v i)
        = (pfaffianComponent ω k y *
            (-pfaffianComponent ω i y / pfaffianComponent ω k y)) * v i := by ring
      _ = -pfaffianComponent ω i y * v i := by rw [mul_div_cancel₀ _ hne]
      _ = -(pfaffianComponent ω i y * v i) := by ring
  rw [mul_add, hcancel]
  ring

/-- `1`-form pullback formulation of monotone leaf reduction: if `Φ` is independent of `x k`,
differentiable in `x`, monotone in `s`, and solves `∂_i Φ = -F_i / F_k` (`i ≠ k`) where `F_k ≠ 0`,
then for almost every `s : ℝ` evaluating `ω` at `y = updateCoord x k (Φ x s)` on the tangent push
vector `updateCoord v k (fderiv ℝ (fun z ↦ Φ z s) x v + deriv (Φ x) s * ds)` yields
`pfaffianComponent ω k y * deriv (Φ x) s * ds`. -/
theorem oneForm_pullback_along_leaf_family_ae {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ s : ℝ, DifferentiableAt ℝ (fun z ↦ Φ z s) x)
    (hconst : ∀ s c : ℝ, Φ (updateCoord x k c) s = Φ x s)
    (hFk : ∀ s : ℝ, pfaffianComponent ω k (updateCoord x k (Φ x s)) ≠ 0)
    (hpde : ∀ s : ℝ, ∀ i : Fin n, i ≠ k →
      partialDeriv (fun z ↦ Φ z s) i x =
        -pfaffianComponent ω i (updateCoord x k (Φ x s)) /
          pfaffianComponent ω k (updateCoord x k (Φ x s)))
    (hmono : Monotone (Φ x)) :
    ∀ᵐ s : ℝ, DifferentiableAt ℝ (Φ x) s ∧
      ∀ (v : EuclideanSpace ℝ (Fin n)) (ds : ℝ),
        let y := updateCoord x k (Φ x s)
        ω y (fun _ ↦ updateCoord v k (fderiv ℝ (fun z ↦ Φ z s) x v + deriv (Φ x) s * ds)) =
          pfaffianComponent ω k y * deriv (Φ x) s * ds := by
  filter_upwards [pfaffian_pullback_along_leaf_family_ae hFk hpde hmono] with s ⟨hs, hsum⟩
  refine ⟨hs, fun v ds ↦ ?_⟩
  dsimp only
  set y := updateCoord x k (Φ x s)
  rw [oneForm_apply_eq_sum_pfaffianComponent, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    updateCoord_same, leaf_family_total_differential_eq (hdiff s) (hconst s) v ds]
  have herase : (∑ i ∈ Finset.univ.erase k, pfaffianComponent ω i y *
        updateCoord v k (∑ j ∈ Finset.univ.erase k, partialDeriv (fun z ↦ Φ z s) j x * v j +
          deriv (Φ x) s * ds) i) =
      ∑ i ∈ Finset.univ.erase k, pfaffianComponent ω i y * v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [updateCoord_of_ne _ (Finset.mem_erase.mp hi).1]
  rw [herase, add_comm]
  exact hsum v ds

/-! ### Vitali covering and global almost-everywhere integrability -/

/-- Helper pasting smooth integrating-factor pairs across a pairwise-disjoint family of open
 subsets inside `EuclideanSpace ℝ (Fin n)`. -/
private theorem isIntegrableOn_biUnion_of_pairwiseDisjoint {n : ℕ} {ι : Type*}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {u : Set ι} {U : ι → Set (EuclideanSpace ℝ (Fin n))}
    (hUo : ∀ a ∈ u, IsOpen (U a))
    (hdisj : u.PairwiseDisjoint U)
    (hint : ∀ a ∈ u, IsIntegrableOn ω (U a)) :
    IsIntegrableOn ω (⋃ a ∈ u, U a) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin n)) := ⋃ a ∈ u, U a
  have hAo : IsOpen A := isOpen_biUnion hUo
  have hex : ∀ a : u, ∃ μ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsIntegratingFactorOn ω μ ψ (U a.1) :=
    fun a ↦ ((isIntegrableOn_iff ω (U a.1)).mp (hint a.1 a.2)).2
  choose μLoc ψLoc hIFLoc using hex
  let μ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : ∃ a : u, x ∈ U a.1 then μLoc (Classical.choose hx) x else 1
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : ∃ a : u, x ∈ U a.1 then ψLoc (Classical.choose hx) x else 0
  have huniq : ∀ (a : u) {y : EuclideanSpace ℝ (Fin n)}, y ∈ U a.1 →
      μ y = μLoc a y ∧ ψ y = ψLoc a y := by
    intro a y hy
    have hchoose : ∀ (h : ∃ b : u, y ∈ U b.1), Classical.choose h = a := by
      intro h
      let b := Classical.choose h
      have hyb : y ∈ U b.1 := Classical.choose_spec h
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (hdisj b.2 a.2 hne) hyb hy
    refine ⟨?_, ?_⟩
    · dsimp only [μ]
      split_ifs with h
      · rw [hchoose h]
      · exact False.elim (h ⟨a, hy⟩)
    · dsimp only [ψ]
      split_ifs with h
      · rw [hchoose h]
      · exact False.elim (h ⟨a, hy⟩)
  refine (isIntegrableOn_iff ω A).mpr ⟨hAo, μ, ψ, (isIntegratingFactorOn_iff ω μ ψ A).mpr ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨hμ_a, _, _, _⟩ := (isIntegratingFactorOn_iff ω _ _ _).mp (hIFLoc ⟨a, ha⟩)
    have hev : μ =ᶠ[𝓝 x] μLoc ⟨a, ha⟩ := by
      filter_upwards [(hUo a ha).mem_nhds hxa] with y hy using (huniq ⟨a, ha⟩ hy).1
    exact ((hμ_a.contDiffAt ((hUo a ha).mem_nhds hxa)).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, hψ_a, _, _⟩ := (isIntegratingFactorOn_iff ω _ _ _).mp (hIFLoc ⟨a, ha⟩)
    have hev : ψ =ᶠ[𝓝 x] ψLoc ⟨a, ha⟩ := by
      filter_upwards [(hUo a ha).mem_nhds hxa] with y hy using (huniq ⟨a, ha⟩ hy).2
    exact ((hψ_a.contDiffAt ((hUo a ha).mem_nhds hxa)).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, _, hμ0_a, _⟩ := (isIntegratingFactorOn_iff ω _ _ _).mp (hIFLoc ⟨a, ha⟩)
    rw [(huniq ⟨a, ha⟩ hxa).1]
    exact hμ0_a x hxa
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, _, _, hω_a⟩ := (isIntegratingFactorOn_iff ω _ _ _).mp (hIFLoc ⟨a, ha⟩)
    have hev : ψ =ᶠ[𝓝 x] ψLoc ⟨a, ha⟩ := by
      filter_upwards [(hUo a ha).mem_nhds hxa] with y hy using (huniq ⟨a, ha⟩ hy).2
    have hdf : TauCeti.differentialOneForm ℝ ψ x =
        TauCeti.differentialOneForm ℝ (ψLoc ⟨a, ha⟩) x := by
      ext v
      rw [oneForm_apply_eq_sum_pfaffianComponent, oneForm_apply_eq_sum_pfaffianComponent]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pfaffianComponent_differentialOneForm, pfaffianComponent_differentialOneForm,
        hev.fderiv_eq]
    rw [hω_a x hxa, (huniq ⟨a, ha⟩ hxa).1, hdf]

/-- Every locally integrable Pfaffian form `ω` on an open set `B ⊆ EuclideanSpace ℝ (Fin n)` is
globally integrable almost everywhere on `B`: there exists a Lebesgue null subset `Z ⊆ B` such that
`ω` is integrable on the open full-measure complement `B \ Z`. -/
theorem isGloballyIntegrableAEOn_of_isLocallyIntegrableOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hloc : IsLocallyIntegrableOn ω B) :
    IsGloballyIntegrableAEOn ω B := by
  obtain ⟨hBo, hB_loc⟩ := (isLocallyIntegrableOn_iff ω B).mp hloc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (isGloballyIntegrableAEOn_iff ω B).mpr ⟨hBo, ∅, empty_subset B, measure_empty, ?_⟩
    rw [sdiff_empty]
    rcases B.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact (isIntegrableOn_iff ω ∅).mpr ⟨isOpen_empty, fun _ ↦ 1, fun _ ↦ 0,
        (isIntegratingFactorOn_iff ω _ _ ∅).mpr ⟨contDiffOn_empty, contDiffOn_empty,
          fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩⟩
    · obtain ⟨M, _, _, hpM, hintM⟩ := hB_loc p hp
      have hMB : M = B := by
        ext x
        have hxp : x = p := Subsingleton.elim x p
        rw [hxp]
        exact ⟨fun _ ↦ hp, fun _ ↦ hpM⟩
      rwa [← hMB]
  · let i₀ : Fin n := ⟨0, hn⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      refine ⟨0, EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      intro h0
      have h1 : (0 : EuclideanSpace ℝ (Fin n)) i₀ =
          EuclideanSpace.single i₀ (1 : ℝ) i₀ := congrArg (fun v ↦ v i₀) h0
      simp at h1
    let t : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      {a | 0 < a.2 ∧ Metric.closedBall a.1 a.2 ⊆ B ∧
        IsIntegrableOn ω (Metric.ball a.1 a.2)}
    let C : ℝ≥0 := (3 : ℝ≥0) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    have hdoub : ∀ a ∈ t, volume (Metric.closedBall a.1 (3 * a.2)) ≤
        (C : ENNReal) * volume (Metric.closedBall a.1 a.2) := by
      intro a ha
      have hr0 : (0 : ℝ) ≤ a.2 := le_of_lt ha.1
      rw [Measure.addHaar_closedBall_mul volume a.1 (by norm_num : (0 : ℝ) ≤ 3) hr0,
        ← Measure.addHaar_closedBall_center volume a.1 a.2]
      have hC : ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) =
          (C : ENNReal) := by
        simp [C]
      rw [hC]
    have hint_ne : ∀ a ∈ t, (interior (Metric.closedBall a.1 a.2)).Nonempty := by
      intro a ha
      exact ⟨a.1, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self ha.1)⟩
    have hfine : ∀ x ∈ B, ∀ ε > (0 : ℝ), ∃ a ∈ t, a.2 ≤ ε ∧ a.1 = x := by
      intro x hx ε hε
      obtain ⟨M, hMB, hMo, hxM, hintM⟩ := hB_loc x hx
      obtain ⟨δ, hδ, hballM⟩ := Metric.isOpen_iff.mp hMo x hxM
      let ρ : ℝ := min ε (δ / 2)
      have hρ : 0 < ρ := lt_min hε (half_pos hδ)
      have hcb_M : Metric.closedBall x ρ ⊆ M := by
        intro y hy
        rw [Metric.mem_closedBall] at hy
        exact hballM (Metric.mem_ball.mpr
          (lt_of_le_of_lt (hy.trans (min_le_right _ _)) (half_lt_self hδ)))
      refine ⟨(x, ρ), ⟨hρ, hcb_M.trans hMB,
        hintM.mono_open Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hcb_M)⟩,
        min_le_left _ _, rfl⟩
    obtain ⟨u, hut, hu_count, hu_disj, hu_ae⟩ :=
      Vitali.exists_disjoint_covering_ae volume B t C Prod.snd Prod.fst
        (fun a ↦ Metric.closedBall a.1 a.2) (fun _ _ ↦ Subset.rfl) hdoub hint_ne
        (fun _ _ ↦ Metric.isClosed_closedBall) hfine
    let A : Set (EuclideanSpace ℝ (Fin n)) := ⋃ a ∈ u, Metric.ball a.1 a.2
    have hAB : A ⊆ B := by
      refine iUnion₂_subset fun a ha ↦ ?_
      exact Metric.ball_subset_closedBall.trans (hut ha).2.1
    let Z : Set (EuclideanSpace ℝ (Fin n)) := B \ A
    have hZ_sub : Z ⊆ (B \ ⋃ a ∈ u, Metric.closedBall a.1 a.2) ∪
        ⋃ a ∈ u, Metric.sphere a.1 a.2 := by
      intro x hx
      by_cases hxcb : x ∈ ⋃ a ∈ u, Metric.closedBall a.1 a.2
      · right
        obtain ⟨a, ha, hx_cb⟩ := mem_iUnion₂.mp hxcb
        have hx_not_b : x ∉ Metric.ball a.1 a.2 := fun hxb ↦ hx.2 (mem_biUnion ha hxb)
        have hx_sph : x ∈ Metric.sphere a.1 a.2 :=
          Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hx_cb)
            (not_lt.mp fun hlt ↦ hx_not_b (Metric.mem_ball.mpr hlt)))
        exact mem_biUnion ha hx_sph
      · exact Or.inl ⟨hx.1, hxcb⟩
    have hsph_null : volume (⋃ a ∈ u, Metric.sphere a.1 a.2) = 0 :=
      (measure_biUnion_null_iff hu_count).mpr fun a _ ↦ Measure.addHaar_sphere volume a.1 a.2
    have hZ_null : volume Z = 0 :=
      measure_mono_null hZ_sub (measure_union_null hu_ae hsph_null)
    have hopen_disj : u.PairwiseDisjoint (fun a ↦ Metric.ball a.1 a.2) :=
      fun a₁ ha₁ a₂ ha₂ hne ↦
        (hu_disj ha₁ ha₂ hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hintA : IsIntegrableOn ω A :=
      isIntegrableOn_biUnion_of_pairwiseDisjoint (fun _ _ ↦ Metric.isOpen_ball) hopen_disj
        (fun a ha ↦ (hut ha).2.2)
    refine (isGloballyIntegrableAEOn_iff ω B).mpr ⟨hBo, Z, sdiff_subset, hZ_null, ?_⟩
    rwa [sdiff_sdiff_cancel_left hAB]

/-- If `ω` is globally integrable almost everywhere on `B`, there exist functions `μ` and `ψ` such
that for Lebesgue-almost-every `x ∈ B`, `μ x ≠ 0`, `ψ` is differentiable at `x`, and
`ω x = μ x • dψ x`. -/
theorem IsGloballyIntegrableAEOn.ae_eq_smul_differentialOneForm {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsGloballyIntegrableAEOn ω B) :
    ∃ μ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ᵐ x ∂volume.restrict B,
        μ x ≠ 0 ∧ DifferentiableAt ℝ ψ x ∧ ω x = μ x • TauCeti.differentialOneForm ℝ ψ x := by
  obtain ⟨hBo, Z, _, hZ0, hint⟩ := (isGloballyIntegrableAEOn_iff ω B).mp h
  obtain ⟨hBZo, μ, ψ, hif⟩ := (isIntegrableOn_iff ω (B \ Z)).mp hint
  obtain ⟨_, hψ, hμ0, hω⟩ := (isIntegratingFactorOn_iff ω μ ψ (B \ Z)).mp hif
  refine ⟨μ, ψ, ?_⟩
  have hae_mem : ∀ᵐ x ∂volume.restrict B, x ∈ B \ Z := by
    rw [ae_iff, Measure.restrict_apply' hBo.measurableSet]
    refine measure_mono_null (fun x hx ↦ ?_) hZ0
    by_contra hxZ
    exact hx.1 ⟨hx.2, hxZ⟩
  filter_upwards [hae_mem] with x hx
  exact ⟨hμ0 x hx, (hψ.contDiffAt (hBZo.mem_nhds hx)).differentiableAt (by simp), hω x hx⟩

/-! ### Surrounding-line reductions for Carathéodory horizontal inaccessibility -/

/-- If at every point `p ∈ B` some surrounding coordinate line `surroundingLine p i` contains
points in `B` arbitrarily close to `p` that are unreachable from `p` by Pfaff solution curves in
`B`, then `ω` satisfies ambient Carathéodory horizontal inaccessibility on `B`. -/
theorem hasAmbientCaratheodoryInaccessibilityOn_of_surroundingLine {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hsurr : ∀ p ∈ B, ∃ i : Fin n, ∀ ε > 0,
      ∃ q ∈ surroundingLine p i ∩ B, dist q p < ε ∧ ¬ IsPfaffReachable ω B p q) :
    HasAmbientCaratheodoryInaccessibilityOn ω B := by
  rw [hasAmbientCaratheodoryInaccessibilityOn_iff]
  intro p hp M _ hMo hpM
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hMo p hpM
  obtain ⟨i, hi⟩ := hsurr p hp
  obtain ⟨q, _, hdist, hnr⟩ := hi ε hε
  exact ⟨q, hball hdist, hnr⟩

/-- Neighborhood-reachability variant: if in every open neighborhood `M ⊆ B` of `p ∈ B` some
surrounding coordinate line `surroundingLine p i` contains points in `B` arbitrarily close to `p`
unreachable from `p` by Pfaff solution curves in `M`, then `ω` satisfies Carathéodory horizontal
inaccessibility on `B`. -/
theorem hasCaratheodoryInaccessibilityOn_of_surroundingLine {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hsurr : ∀ p ∈ B, ∀ M ⊆ B, IsOpen M → p ∈ M → ∃ i : Fin n, ∀ ε > 0,
      ∃ q ∈ surroundingLine p i ∩ B, dist q p < ε ∧ ¬ IsPfaffReachable ω M p q) :
    HasCaratheodoryInaccessibilityOn ω B := by
  rw [hasCaratheodoryInaccessibilityOn_iff]
  intro p hp M hMB hMo hpM
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hMo p hpM
  obtain ⟨i, hi⟩ := hsurr p hp M hMB hMo hpM
  obtain ⟨q, _, hdist, hnr⟩ := hi ε hε
  exact ⟨q, hball hdist, hnr⟩

/-- **Local integrability from surrounding-line horizontal inaccessibility**: if a smooth
pointwise non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` admits, at every `p ∈ B`,
some coordinate direction `i : Fin n` such that `surroundingLine p i ∩ B` contains points
arbitrarily close to `p` unreachable from `p` inside `B`, then `ω` is locally integrable on `B`. -/
theorem isLocallyIntegrableOn_of_surroundingLine {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hsurr : ∀ p ∈ B, ∃ i : Fin n, ∀ ε > 0,
      ∃ q ∈ surroundingLine p i ∩ B, dist q p < ε ∧ ¬ IsPfaffReachable ω B p q) :
    IsLocallyIntegrableOn ω B :=
  locallyIntegrableOn_of_hasAmbientCaratheodoryInaccessibilityOn hω hns
    (hasAmbientCaratheodoryInaccessibilityOn_of_surroundingLine hsurr)

/-- **Theorem 5 (`arXiv:2110.08337v3`, Theorem 5 — Global almost-everywhere integrability from
surrounding-line inaccessibility)**: if a smooth pointwise non-singular Pfaffian `1`-form `ω` on an
open set `B ⊆ ℝⁿ` admits, at every `p ∈ B`, some free coordinate `x_i` whose surrounding line
`surroundingLine p i` contains points arbitrarily close to `p` unreachable from `p` by Pfaff
solution curves in `B`, then `ω` is globally integrable almost everywhere on `B`. -/
theorem isGloballyIntegrableAEOn_of_surroundingLine {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hsurr : ∀ p ∈ B, ∃ i : Fin n, ∀ ε > 0,
      ∃ q ∈ surroundingLine p i ∩ B, dist q p < ε ∧ ¬ IsPfaffReachable ω B p q) :
    IsGloballyIntegrableAEOn ω B :=
  isGloballyIntegrableAEOn_of_isLocallyIntegrableOn
    (isLocallyIntegrableOn_of_surroundingLine hω hns hsurr)

/-- Neighborhood-curve variant of Theorem 5 (`arXiv:2110.08337v3`, Theorem 5): if in every open
neighborhood `M ⊆ B` of `p ∈ B` some surrounding coordinate line contains points arbitrarily close
to `p` unreachable inside `M`, then `ω` is globally integrable almost everywhere on `B`. -/
theorem isGloballyIntegrableAEOn_of_surroundingLine_local {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hsurr : ∀ p ∈ B, ∀ M ⊆ B, IsOpen M → p ∈ M → ∃ i : Fin n, ∀ ε > 0,
      ∃ q ∈ surroundingLine p i ∩ B, dist q p < ε ∧ ¬ IsPfaffReachable ω M p q) :
    IsGloballyIntegrableAEOn ω B :=
  isGloballyIntegrableAEOn_of_isLocallyIntegrableOn
    (locallyIntegrableOn_of_hasCaratheodoryInaccessibilityOn hω hns
      (hasCaratheodoryInaccessibilityOn_of_surroundingLine hsurr))

/-! ### Non-degenerate `3`-variable inexact intended-domain witness -/

/-- Smooth nowhere-vanishing inexact `1`-form `ω(x) = exp(x_2) (dx_0 + x_1 dx_1)` on `ℝ³`, admitting
global integrating factor `exp(-x_2)` and nonlinear potential `ψ(x) = x_0 + x_1^2 / 2`. -/
noncomputable def inexactThreeVarsForm :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  pfaffianFormOfComponents
    ![fun x ↦ Real.exp (x 2), fun x ↦ Real.exp (x 2) * x 1, fun _ ↦ 0]

theorem inexactThreeVarsForm_def :
    inexactThreeVarsForm = pfaffianFormOfComponents
      ![fun x ↦ Real.exp (x 2), fun x ↦ Real.exp (x 2) * x 1, fun _ ↦ 0] := by rfl

private noncomputable def coordProj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp] private theorem coordProj3_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordProj3 i x = x i := rfl

private theorem pfaffianComponent_inexactThreeVarsForm_zero (x : EuclideanSpace ℝ (Fin 3)) :
    pfaffianComponent inexactThreeVarsForm 0 x = Real.exp (x 2) := by
  simp [inexactThreeVarsForm_def]

private theorem pfaffianComponent_inexactThreeVarsForm_one (x : EuclideanSpace ℝ (Fin 3)) :
    pfaffianComponent inexactThreeVarsForm 1 x = Real.exp (x 2) * x 1 := by
  simp [inexactThreeVarsForm_def]

private theorem pfaffianComponent_inexactThreeVarsForm_two (x : EuclideanSpace ℝ (Fin 3)) :
    pfaffianComponent inexactThreeVarsForm 2 x = 0 := by simp [inexactThreeVarsForm_def]

private theorem isIntegratingFactorOn_inexactThreeVarsForm :
    IsIntegratingFactorOn inexactThreeVarsForm
      (fun x ↦ Real.exp (x 2)) (fun x ↦ x 0 + (x 1) ^ 2 / 2) univ := by
  refine (isIntegratingFactorOn_iff _ _ _ _).mpr
    ⟨(Real.contDiff_exp.comp (coordProj3 2).contDiff).contDiffOn,
     ((coordProj3 0).contDiff.add (((coordProj3 1).contDiff.pow 2).div_const 2)).contDiffOn,
     fun x _ ↦ Real.exp_ne_zero (x 2), fun x _ ↦ ?_⟩
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) (coordProj3 0) x :=
    (coordProj3 0).hasFDerivAt
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1) ^ 2 / 2)
      ((x 1) • coordProj3 1) x := by
    have hm : HasDerivAt (fun r : ℝ ↦ r ^ 2 * (2 : ℝ)⁻¹) (x 1) (x 1) :=
      ((hasDerivAt_pow 2 (x 1)).mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
    exact (by simpa only [div_eq_mul_inv] using hm :
      HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (x 1) (x 1)).comp_hasFDerivAt x (coordProj3 1).hasFDerivAt
  have hdψ : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + (y 1) ^ 2 / 2) x =
      coordProj3 0 + (x 1) • coordProj3 1 := (hd0.add hd1).fderiv
  have hp0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + (y 1) ^ 2 / 2) x
      (EuclideanSpace.single 0 1) = 1 := by simp [hdψ]
  have hp1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + (y 1) ^ 2 / 2) x
      (EuclideanSpace.single 1 1) = x 1 := by simp [hdψ]
  have hp2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + (y 1) ^ 2 / 2) x
      (EuclideanSpace.single 2 1) = 0 := by simp [hdψ]
  ext v
  rw [oneForm_apply_eq_sum_pfaffianComponent, ContinuousAlternatingMap.smul_apply,
    oneForm_apply_eq_sum_pfaffianComponent, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [pfaffianComponent_inexactThreeVarsForm_zero,
    pfaffianComponent_inexactThreeVarsForm_one, pfaffianComponent_inexactThreeVarsForm_two,
    pfaffianComponent_differentialOneForm, hp0, hp1, hp2, smul_eq_mul]
  ring

/-- Concrete `3`-variable nonlinear intended-domain witness `ω = exp(x_2) (dx_0 + x_1 dx_1)` on
`Set.univ ⊆ EuclideanSpace ℝ (Fin 3)`: `ω` is smooth, pointwise non-singular, and globally inexact
on `ℝ³`, satisfies coordinate surrounding-line horizontal inaccessibility along
`surroundingLine p 0` at every `p ∈ ℝ³`, and is globally integrable almost everywhere on `ℝ³`. -/
theorem global_inexact_three_vars_witness :
    IsPfaffianFormOn inexactThreeVarsForm univ ∧
      IsNonsingularOn inexactThreeVarsForm univ ∧
      IsInexactOn inexactThreeVarsForm univ ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), ∀ ε > 0,
        ∃ q ∈ surroundingLine p 0,
          dist q p < ε ∧ ¬ IsPfaffReachable inexactThreeVarsForm univ p q) ∧
      IsGloballyIntegrableAEOn inexactThreeVarsForm univ := by
  have hpfaff : IsPfaffianFormOn inexactThreeVarsForm univ := by
    rw [isPfaffianFormOn_iff_components]
    refine ⟨isOpen_univ, fun i ↦ ?_⟩
    fin_cases i
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent inexactThreeVarsForm 0) univ
      rw [funext pfaffianComponent_inexactThreeVarsForm_zero]
      exact (Real.contDiff_exp.comp (coordProj3 2).contDiff).contDiffOn
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent inexactThreeVarsForm 1) univ
      rw [funext pfaffianComponent_inexactThreeVarsForm_one]
      exact ((Real.contDiff_exp.comp (coordProj3 2).contDiff).mul
        (coordProj3 1).contDiff).contDiffOn
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent inexactThreeVarsForm 2) univ
      rw [funext pfaffianComponent_inexactThreeVarsForm_two]
      exact contDiffOn_const
  have hns : IsNonsingularOn inexactThreeVarsForm univ :=
    isNonsingularOn_iff_exists_component_ne_zero.mpr fun x _ ↦
      ⟨0, by rw [pfaffianComponent_inexactThreeVarsForm_zero]; exact Real.exp_ne_zero (x 2)⟩
  have hinexact : IsInexactOn inexactThreeVarsForm univ := by
    rw [isInexactOn_iff]
    refine ⟨isOpen_univ, fun hexact ↦ ?_⟩
    obtain ⟨_, ξ, hξ_on, hωξ⟩ := (isExactOn_iff inexactThreeVarsForm univ).mp hexact
    have hξ_diff : Differentiable ℝ ξ :=
      (contDiffOn_univ.mp hξ_on).differentiable (by simp)
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    have hvert : ∀ y : EuclideanSpace ℝ (Fin 3), ξ (y + e₂) = ξ y := by
      intro y
      have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ ξ (y + s • e₂)) t = 0 := by
        intro t
        have hl : HasDerivAt (fun s : ℝ ↦ y + s • e₂) e₂ t := by
          simpa using ((hasDerivAt_id t).smul_const e₂).const_add y
        have hc : HasDerivAt (fun s : ℝ ↦ ξ (y + s • e₂)) (fderiv ℝ ξ (y + t • e₂) e₂) t :=
          (hξ_diff (y + t • e₂)).hasFDerivAt.comp_hasDerivAt t hl
        have hcomp2 : pfaffianComponent inexactThreeVarsForm 2 (y + t • e₂) =
            pfaffianComponent (TauCeti.differentialOneForm ℝ ξ) 2 (y + t • e₂) := by
          simp only [pfaffianComponent_apply]
          exact congrArg (fun α ↦ α (fun _ ↦ e₂)) (hωξ (y + t • e₂) (mem_univ _))
        rw [pfaffianComponent_inexactThreeVarsForm_two,
          pfaffianComponent_differentialOneForm] at hcomp2
        rw [hc.deriv, ← hcomp2]
      simpa using is_const_of_deriv_eq_zero
        (fun t ↦ (hξ_diff _).comp t (((differentiableAt_id).smul_const e₂).const_add y)) hd 1 0
    have hhoriz : ∀ y : EuclideanSpace ℝ (Fin 3), ξ (y + e₀) - Real.exp (y 2) = ξ y := by
      intro y
      let g : ℝ → ℝ := fun s ↦ ξ (y + s • e₀) - s * Real.exp (y 2)
      have hgd : Differentiable ℝ g := fun t ↦
        ((hξ_diff _).comp t (((differentiableAt_id).smul_const e₀).const_add y)).sub
          (differentiableAt_id.mul_const _)
      have hd : ∀ t : ℝ, deriv g t = 0 := by
        intro t
        have hl : HasDerivAt (fun s : ℝ ↦ y + s • e₀) e₀ t := by
          simpa using ((hasDerivAt_id t).smul_const e₀).const_add y
        have hc : HasDerivAt (fun s : ℝ ↦ ξ (y + s • e₀)) (fderiv ℝ ξ (y + t • e₀) e₀) t :=
          (hξ_diff (y + t • e₀)).hasFDerivAt.comp_hasDerivAt t hl
        have hcomp0 : pfaffianComponent inexactThreeVarsForm 0 (y + t • e₀) =
            pfaffianComponent (TauCeti.differentialOneForm ℝ ξ) 0 (y + t • e₀) := by
          simp only [pfaffianComponent_apply]
          exact congrArg (fun α ↦ α (fun _ ↦ e₀)) (hωξ (y + t • e₀) (mem_univ _))
        rw [pfaffianComponent_inexactThreeVarsForm_zero,
          pfaffianComponent_differentialOneForm] at hcomp0
        have hy2 : (y + t • e₀) 2 = y 2 := by simp [e₀]
        rw [hy2] at hcomp0
        have hlin_d := (hasDerivAt_id' t).mul_const (Real.exp (y 2))
        change deriv ((fun s : ℝ ↦ ξ (y + s • e₀)) - (fun s ↦ s * Real.exp (y 2))) t = 0
        rw [deriv_sub hc.differentiableAt hlin_d.differentiableAt,
          hc.deriv, hlin_d.deriv, one_mul, ← hcomp0, sub_self]
      have h10 := is_const_of_deriv_eq_zero hgd hd 1 0
      simpa [g] using h10
    have hv0 := hvert 0
    have hve₀ := hvert e₀
    have hh0 := hhoriz 0
    have hhe₂ := hhoriz e₂
    have hcomm : e₂ + e₀ = e₀ + e₂ := add_comm e₂ e₀
    have hexp0 : Real.exp ((0 : EuclideanSpace ℝ (Fin 3)) 2) = 1 := by simp
    have hexp2 : Real.exp (e₂ 2) = Real.exp 1 := by simp [e₂]
    rw [zero_add] at hv0 hh0
    rw [hexp0] at hh0
    rw [hcomm, hve₀, hv0, hexp2] at hhe₂
    have hexp_eq : Real.exp 1 = 1 := by linarith
    have hexp_gt : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  have hsurr : ∀ p : EuclideanSpace ℝ (Fin 3), ∀ ε > 0,
      ∃ q ∈ surroundingLine p 0,
        dist q p < ε ∧ ¬ IsPfaffReachable inexactThreeVarsForm univ p q := by
    intro p ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let q : EuclideanSpace ℝ (Fin 3) := p + δ • EuclideanSpace.single 0 1
    refine ⟨q, mem_surroundingLine_iff_exists_add_smul.mpr ⟨δ, rfl⟩, ?_, ?_⟩
    · rw [dist_eq_norm]
      have hsub : q - p = δ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        dsimp [q]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have hn0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
      rw [hn0, mul_one]
      exact half_lt_self hε
    · intro hreach
      obtain ⟨γ, hγ, hγ0, hγ1⟩ := (isPfaffReachable_iff _ _ _ _).mp hreach
      have hconst := integrable_constant_on_pfaffSolution isOpen_univ
        isIntegratingFactorOn_inexactThreeVarsForm hγ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      rw [hγ0, hγ1] at hconst
      have hq0 : q 0 = p 0 + δ := by simp [q]
      have hq1 : q 1 = p 1 := by simp [q]
      dsimp only at hconst
      rw [hq0, hq1] at hconst
      linarith
  have hglob : IsGloballyIntegrableAEOn inexactThreeVarsForm univ :=
    isGloballyIntegrableAEOn_of_surroundingLine hpfaff hns fun p _ ↦
      ⟨0, fun ε hε ↦
        let ⟨q, hqS, hdist, hnr⟩ := hsurr p ε hε
        ⟨q, ⟨hqS, mem_univ q⟩, hdist, hnr⟩⟩
  exact ⟨hpfaff, hns, hinexact, hsurr, hglob⟩

end Papers.arxiv_2110_08337
