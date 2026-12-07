module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu,
   "Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities", arXiv:2108.04522 (v1),
   https://arxiv.org/abs/2108.04522. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2108_04522.Preliminaries
public import Papers.arxiv_2108_04522.WeightedDeltaRemainder

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient Remainder Inequalities on Orthant and Half-Space Domains

This module formalizes the smooth test-function rescalings on the first orthant and the upper
half-space and the intermediate superquadratic gradient-remainder inequalities for the orthant Hardy
and Maz'ya inequalities, and re-exports `weighted_delta_remainder_le` from
`Papers.arxiv_2108_04522.WeightedDeltaRemainder`, in Lean with standard axioms for
`arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.orthantTestMul`,
  `Papers.arxiv_2108_04522.orthant_hardy_gradient_remainder_le`:
  smooth rescaling `ψ = (x₁⋯xₙ)^{-1/p} φ` on `Ω ⊆ ℝ_*^n` and intermediate gradient-remainder
  inequality.
* `Papers.arxiv_2108_04522.halfSpaceTestMul`,
  `Papers.arxiv_2108_04522.mazya_gradient_remainder_le`:
  smooth rescaling `ψ = (x_{n-1}² + xₙ²)^{1/(2p)} φ` on `Ω ⊆ ℝ_+^n` and intermediate weighted
  gradient-remainder inequality.
* `Papers.arxiv_2108_04522.weighted_delta_remainder_le` (re-exported from
  `Papers.arxiv_2108_04522.WeightedDeltaRemainder`):
  weighted `|∇δ|^p / δ^p` lower bound for `∫_Ω W ‖∇ψ‖^p` under `-div(W |∇δ|^{p-2} δ^{2-p} ∇δ) ≥ 0`
  in the sense of distributions.

## Source correspondence

* `main.tex`:
  * Section 3, Equation `(3.10)`: `orthantTestMul`, `orthant_hardy_gradient_remainder_le`.
  * Section 3, proof of Theorem 3.3 / Section 4, proof of Theorem 4.2:
    `weighted_delta_remainder_le` (in `WeightedDeltaRemainder`).
  * Section 4, Equation `(4.7)`: `halfSpaceTestMul`, `mazya_gradient_remainder_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private lemma hasGradientAt_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv (by simp [map_add, map_smul])

private lemma testFunction_mul_contDiffOn {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {m : ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ m f Ω)
    (φ : 𝓓(Ω, ℝ)) :
    ContDiff ℝ m
        (fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (Classical.propDecidable _) (f x * φ x) 0) ∧
      HasCompactSupport
        (fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (Classical.propDecidable _) (f x * φ x) 0) ∧
      tsupport
        (fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (Classical.propDecidable _) (f x * φ x) 0) ⊆ Ω := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (Classical.propDecidable _) (f x * φ x) 0
  have hg_supp : Function.support g ⊆ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) := fun x hx ↦ by
    by_contra hnot
    apply hx
    dsimp [g]
    split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot]
  have hts : tsupport g ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (closure_minimal hg_supp (isClosed_tsupport _)).trans φ.tsupport_subset
  have hcomp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hg_supp
  have hdiff : ContDiff ℝ m g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have heq : g =ᶠ[𝓝 x] fun y ↦ f y * φ y := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        dsimp only [g]
        split_ifs; rfl
      have hfd : ContDiffAt ℝ m f x := hf.contDiffAt (Ω.isOpen.mem_nhds hx)
      have hφd : ContDiffAt ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        (φ.contDiff.of_le (by simp)).contDiffAt
      exact (hfd.mul hφd).congr_of_eventuallyEq heq
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hmem ↦ hx (φ.tsupport_subset hmem)
      have heq : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)).isOpen_compl.mem_nhds
          hnot] with y hy
        dsimp only [g]
        split_ifs <;> simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport _ from hy)]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  exact ⟨hdiff, hcomp, hts⟩

private lemma testFunction_mul_superset_reg {n : ℕ}
    {U Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (φ : 𝓓(Ω, ℝ)) :
    let g : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ @ite ℝ (x ∈ (U : Set (EuclideanSpace ℝ (Fin n))))
        (Classical.propDecidable _) (f x * φ x) 0
    ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω := by
  intro g
  have hreg := testFunction_mul_contDiffOn (hf.mono hΩ) φ
  have hg_eq : g = fun x ↦ @ite ℝ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (Classical.propDecidable _) (f x * φ x) 0 := by
    ext x
    dsimp only [g]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin n))) := hΩ hxΩ
      split_ifs; rfl
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hmem ↦ hxΩ (φ.tsupport_subset hmem)
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      split_ifs <;> simp [hφ0]
  rw [hg_eq]
  exact hreg

/-! ### Smooth Rescalings on the First Orthant and Upper Half-Space -/

/-- Rescaling of a test function `φ ∈ 𝓓(Ω, ℝ)` (`Ω ≤ firstOrthant n`) by `coordProd x ^ (-1 / p)`.
On `firstOrthant n`, it equals `coordProd x ^ (-1 / p) * φ x`, and it vanishes outside `Ω`. -/
@[expose] def orthantTestMul {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (p : ℝ) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun := fun x ↦
    @ite ℝ (x ∈ (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))))
      (Classical.propDecidable _) (coordProd x ^ (-1 / p) * φ x) 0
  contDiff' := by
    exact (testFunction_mul_superset_reg hΩ (contDiffOn_coordProd_rpow (-1 / p)) φ).1
  hasCompactSupport' := by
    exact (testFunction_mul_superset_reg hΩ (contDiffOn_coordProd_rpow (-1 / p)) φ).2.1
  tsupport_subset' := by
    exact (testFunction_mul_superset_reg hΩ (contDiffOn_coordProd_rpow (-1 / p)) φ).2.2

/-- Unfolding identity for `orthantTestMul`. -/
theorem orthantTestMul_def {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (p : ℝ) (φ : 𝓓(Ω, ℝ)) :
    (orthantTestMul hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ @ite ℝ (x ∈ (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))))
        (Classical.propDecidable _) (coordProd x ^ (-1 / p) * φ x) 0 := rfl

/-- Pointwise evaluation of `orthantTestMul` on `firstOrthant n`. -/
@[simp, grind =] theorem orthantTestMul_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (p : ℝ) (φ : 𝓓(Ω, ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ firstOrthant n) :
    orthantTestMul hΩ p φ x = coordProd x ^ (-1 / p) * φ x := by
  rw [orthantTestMul_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hx h

/-- Vanishing of `orthantTestMul` outside `Ω`. -/
theorem orthantTestMul_of_notMem_domain {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (p : ℝ) (φ : 𝓓(Ω, ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    orthantTestMul hΩ p φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ((orthantTestMul hΩ p φ).tsupport_subset hmem)

private lemma contDiffOn_lastTwoSqSum_rpow {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ lastTwoSqSum hn x ^ α) (upperHalfSpace n) :=
  fun _ hx ↦ (((contDiff_lastTwoSqSum hn).contDiffAt (n := (⊤ : ℕ∞))).rpow_const_of_ne
    (lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx).ne').contDiffWithinAt

/-- Rescaling of a test function `φ ∈ 𝓓(Ω, ℝ)` (`Ω ≤ upperHalfSpace n`, `2 ≤ n`) by
`lastTwoSqSum hn x ^ (1 / (2 * p))`. On `upperHalfSpace n`, it equals
`lastTwoSqSum hn x ^ (1 / (2 * p)) * φ x`, and it vanishes outside `Ω`. -/
@[expose] def halfSpaceTestMul {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n)
    (p : ℝ) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun := fun x ↦
    @ite ℝ (x ∈ (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))))
      (Classical.propDecidable _) (lastTwoSqSum hn x ^ (1 / (2 * p)) * φ x) 0
  contDiff' := by
    exact (testFunction_mul_superset_reg hΩ (contDiffOn_lastTwoSqSum_rpow hn (1 / (2 * p))) φ).1
  hasCompactSupport' := by
    exact (testFunction_mul_superset_reg hΩ (contDiffOn_lastTwoSqSum_rpow hn (1 / (2 * p))) φ).2.1
  tsupport_subset' := by
    exact (testFunction_mul_superset_reg hΩ (contDiffOn_lastTwoSqSum_rpow hn (1 / (2 * p))) φ).2.2

/-- Unfolding identity for `halfSpaceTestMul`. -/
theorem halfSpaceTestMul_def {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n)
    (p : ℝ) (φ : 𝓓(Ω, ℝ)) :
    (halfSpaceTestMul hn hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ @ite ℝ (x ∈ (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))))
        (Classical.propDecidable _) (lastTwoSqSum hn x ^ (1 / (2 * p)) * φ x) 0 := rfl

/-- Pointwise evaluation of `halfSpaceTestMul` on `upperHalfSpace n`. -/
@[simp, grind =] theorem halfSpaceTestMul_apply {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n)
    (p : ℝ) (φ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) :
    halfSpaceTestMul hn hΩ p φ x = lastTwoSqSum hn x ^ (1 / (2 * p)) * φ x := by
  rw [halfSpaceTestMul_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hx h

/-- Vanishing of `halfSpaceTestMul` outside `Ω`. -/
theorem halfSpaceTestMul_of_notMem_domain {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n)
    (p : ℝ) (φ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    halfSpaceTestMul hn hΩ p φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx
    ((halfSpaceTestMul hn hΩ p φ).tsupport_subset hmem)

/-! ### Shared Intermediate Gradient-Remainder Inequalities -/

private lemma sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, u i ^ q ≤ (∑ i ∈ s, u i) ^ q := by
  have hS : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hu
  rcases eq_or_lt_of_le hS with hS0 | hS_pos
  · have hq0 : q ≠ 0 := by linarith
    have hz : ∀ i ∈ s, u i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum hu hi).trans hS0.symm.le) (hu i hi)
    rw [← hS0, Real.zero_rpow hq0]
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, Real.zero_rpow hq0])
  · have hle (i : ι) (hi : i ∈ s) : u i ^ q / (∑ j ∈ s, u j) ^ q ≤ u i / ∑ j ∈ s, u j := by
      have hdiv : u i / ∑ j ∈ s, u j ≤ 1 :=
        (div_le_one hS_pos).mpr (Finset.single_le_sum hu hi)
      rw [← Real.div_rpow (hu i hi) hS_pos.le]
      exact Real.rpow_le_self_of_le_one (div_nonneg (hu i hi) hS_pos.le) hdiv hq
    have hsum : (∑ i ∈ s, u i ^ q) / (∑ j ∈ s, u j) ^ q ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ i ∈ s, u i ^ q / (∑ j ∈ s, u j) ^ q
          ≤ ∑ i ∈ s, u i / ∑ j ∈ s, u j := Finset.sum_le_sum hle
        _ = (∑ i ∈ s, u i) / ∑ j ∈ s, u j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS_pos.ne'
    exact (div_le_one (Real.rpow_pos_of_pos hS_pos q)).mp hsum

private lemma fderiv_coord_inv_sq_sum {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, (y j) ^ (-2 : ℝ))
      (∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hxj : x j ≠ 0 := ((mem_firstOrthant_iff x).mp hx j).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-2 : ℝ)) (-2 * (x j) ^ (-3 : ℝ)) (x j) := by
    have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hxj (-2 : ℝ)).hasDerivAt
    rwa [show (-2 : ℝ) - 1 = -3 by norm_num] at hd
  exact h1.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma contDiffOn_coord_inv_sq_sum {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, (y j) ^ (-2 : ℝ)) (firstOrthant n) := by
  refine ContDiffOn.sum fun j _ ↦ ?_
  intro x hx
  have hxj : x j ≠ 0 := ((mem_firstOrthant_iff x).mp hx j).ne'
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.rpow_const_of_ne
    hxj).contDiffWithinAt

private lemma coord_inv_sq_sum_pos {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) :
    0 < ∑ j : Fin n, (x j) ^ (-2 : ℝ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpos : 0 < (x i₀) ^ (-2 : ℝ) :=
    Real.rpow_pos_of_pos ((mem_firstOrthant_iff x).mp hx i₀) _
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun j _ ↦ Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hx j).le _)
    (Finset.mem_univ i₀))

private lemma orthantVec_contDiffOn_and_trace_nonpos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
      (∑ j : Fin n, (y j) ^ (-2 : ℝ)) ^ ((p - 2) / 2) •
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, y j) • EuclideanSpace.single i (1 : ℝ)
    ContDiffOn ℝ 1 F (firstOrthant n) ∧
      ∀ x ∈ firstOrthant n, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤ 0 := by
  intro F
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j : Fin n, (y j) ^ (-2 : ℝ)
  have hS_pos : ∀ x ∈ firstOrthant n, 0 < S x := fun x hx ↦ coord_inv_sq_sum_pos hn hx
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S (firstOrthant n) := contDiffOn_coord_inv_sq_sum
  have hP_cd (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ j ∈ Finset.univ.erase i, y j) :=
    contDiff_prod fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hF_cd : ContDiffOn ℝ 1 F (firstOrthant n) := by
    have hsc : ContDiffOn ℝ 1 (fun y ↦ S y ^ ((p - 2) / 2)) (firstOrthant n) := by
      intro x hx
      exact (((hS_cd.contDiffAt ((firstOrthant n).isOpen.mem_nhds hx)).of_le
        (by norm_num)).rpow_const_of_ne (hS_pos x hx).ne').contDiffWithinAt
    have hvec : ContDiffOn ℝ 1
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, y j) • EuclideanSpace.single i (1 : ℝ))
        (firstOrthant n) :=
      ContDiffOn.sum fun i _ ↦
        ((hP_cd i).contDiffOn.of_le (by simp)).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact hsc.smul hvec
  refine ⟨hF_cd, fun x hx ↦ ?_⟩
  have hS_pos_x : 0 < S x := hS_pos x hx
  have hdS : HasFDerivAt S
      (∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fderiv_coord_inv_sq_sum hx
  have hdSp : HasFDerivAt (fun y ↦ S y ^ ((p - 2) / 2))
      (((p - 2) / 2 * S x ^ ((p - 2) / 2 - 1)) •
        ∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    hdS.rpow_const (p := (p - 2) / 2) (Or.inl hS_pos_x.ne')
  have hd_term (i : Fin n) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (S y ^ ((p - 2) / 2) * ∏ j ∈ Finset.univ.erase i, y j) • EuclideanSpace.single i (1 : ℝ))
      ((((S x ^ ((p - 2) / 2)) •
          (∑ k ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase k, x j) •
            EuclideanSpace.proj (𝕜 := ℝ) k)) +
        ((∏ j ∈ Finset.univ.erase i, x j) •
          (((p - 2) / 2 * S x ^ ((p - 2) / 2 - 1)) •
            ∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j))).smulRight
        (EuclideanSpace.single i (1 : ℝ))) x := by
    have hdP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ j ∈ Finset.univ.erase i, y j)
        (∑ k ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase k, x j) •
          EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      HasFDerivAt.finsetProd fun k _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    exact (hdSp.mul hdP).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hF_eq : F = fun y ↦ ∑ i : Fin n,
      (S y ^ ((p - 2) / 2) * ∏ j ∈ Finset.univ.erase i, y j) • EuclideanSpace.single i (1 : ℝ) := by
    ext y k
    simp [F, S, Finset.smul_sum, smul_smul]
  have hdF : HasFDerivAt F
      (∑ i : Fin n,
        (((S x ^ ((p - 2) / 2)) •
            (∑ k ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase k, x j) •
              EuclideanSpace.proj (𝕜 := ℝ) k)) +
          ((∏ j ∈ Finset.univ.erase i, x j) •
            (((p - 2) / 2 * S x ^ ((p - 2) / 2 - 1)) •
              ∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j))).smulRight
          (EuclideanSpace.single i (1 : ℝ))) x := by
    rw [hF_eq]
    exact HasFDerivAt.fun_sum fun i _ ↦ hd_term i
  rw [hdF.fderiv]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((∑ i : Fin n,
        (((S x ^ ((p - 2) / 2)) •
            (∑ k ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase k, x j) •
              EuclideanSpace.proj (𝕜 := ℝ) k)) +
          ((∏ j ∈ Finset.univ.erase i, x j) •
            (((p - 2) / 2 * S x ^ ((p - 2) / 2 - 1)) •
              ∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j))).smulRight
          (EuclideanSpace.single i (1 : ℝ)) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, -(p - 2) * coordProd x * S x ^ ((p - 2) / 2 - 1) * (x i) ^ (-4 : ℝ) := by
    rw [ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((_ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap.smulRight
        (EuclideanSpace.single i (1 : ℝ))) = _
    rw [LinearMap.trace_smulRight]
    have hproj1 : ∑ k ∈ Finset.univ.erase i,
        (∏ j ∈ (Finset.univ.erase i).erase k, x j) *
          (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki]
    have hproj2 : ∑ j : Fin n, (-2 * (x j) ^ (-3 : ℝ)) *
        (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single i (1 : ℝ)) =
        -2 * (x i) ^ (-3 : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hprod_mul : (∏ j ∈ Finset.univ.erase i, x j) * (x i) ^ (-3 : ℝ) =
        coordProd x * (x i) ^ (-4 : ℝ) := by
      have hxi : 0 < x i := (mem_firstOrthant_iff x).mp hx i
      have hmul : x i * ∏ j ∈ Finset.univ.erase i, x j = coordProd x := by
        rw [coordProd_apply]
        exact Finset.mul_prod_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i)
      have hr4 : (x i) ^ (-3 : ℝ) = x i * (x i) ^ (-4 : ℝ) := by
        rw [show (-3 : ℝ) = 1 + (-4) by norm_num, Real.rpow_add hxi, Real.rpow_one]
      calc (∏ j ∈ Finset.univ.erase i, x j) * (x i) ^ (-3 : ℝ)
          = (∏ j ∈ Finset.univ.erase i, x j) * (x i * (x i) ^ (-4 : ℝ)) := by rw [hr4]
        _ = (x i * ∏ j ∈ Finset.univ.erase i, x j) * (x i) ^ (-4 : ℝ) := by ring
        _ = coordProd x * (x i) ^ (-4 : ℝ) := by rw [hmul]
    simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply,
      sum_apply, smul_eq_mul, hproj1, mul_zero, zero_add, hproj2]
    calc (∏ j ∈ Finset.univ.erase i, x j) *
          ((p - 2) / 2 * S x ^ ((p - 2) / 2 - 1) * (-2 * (x i) ^ (-3 : ℝ)))
        = -(p - 2) * ((∏ j ∈ Finset.univ.erase i, x j) * (x i) ^ (-3 : ℝ)) *
            S x ^ ((p - 2) / 2 - 1) := by ring
      _ = -(p - 2) * (coordProd x * (x i) ^ (-4 : ℝ)) * S x ^ ((p - 2) / 2 - 1) := by
          rw [hprod_mul]
      _ = -(p - 2) * coordProd x * S x ^ ((p - 2) / 2 - 1) * (x i) ^ (-4 : ℝ) := by ring
  rw [htr]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hx
  have hSp : 0 ≤ S x ^ ((p - 2) / 2 - 1) := Real.rpow_nonneg hS_pos_x.le _
  have hx4 : 0 ≤ (x i) ^ (-4 : ℝ) := Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hx i).le _
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hmul : 0 ≤ (p - 2) * coordProd x * S x ^ ((p - 2) / 2 - 1) * (x i) ^ (-4 : ℝ) := by
    positivity
  linarith

private lemma integrableOn_of_continuousOn_tsupport_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hg_ts : tsupport g ⊆ Ω) (hg_supp : HasCompactSupport g) :
    IntegrableOn g Ω volume := by
  have hg_int_ts : Integrable g (volume.restrict (tsupport g)) :=
    ((hg_cont.mono hg_ts).integrableOn_compact hg_supp).integrable
  have hg_int : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).mp hg_int_ts
  exact hg_int.integrableOn

private lemma integrableOn_of_continuousOn_support_subset_tsupport {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g Ω) (hu_supp : HasCompactSupport u) (hu_ts : tsupport u ⊆ Ω)
    (hvanish : ∀ x, u x = 0 → g x = 0) :
    IntegrableOn g Ω volume := by
  have hsupp : Function.support g ⊆ tsupport u := fun x hx ↦ by
    by_contra hnot
    exact hx (hvanish x (image_eq_zero_of_notMem_tsupport hnot))
  have hts : tsupport g ⊆ Ω := (closure_minimal hsupp (isClosed_tsupport _)).trans hu_ts
  have hcomp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hu_supp hsupp
  exact integrableOn_of_continuousOn_tsupport_subset hg_cont hts hcomp

private lemma integrableOn_inner_gradient_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV_cont : ContinuousOn V Ω) (hf_diff : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (hf_ts : tsupport f ⊆ Ω) :
    IntegrableOn (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) Ω volume := by
  have hsupp : Function.support (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) ⊆ tsupport f := fun x hx ↦ by
    by_contra hnot
    apply hx
    simp [TauCeti.gradient_of_notMem_tsupport hnot]
  have hts : tsupport (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) ⊆ Ω :=
    (closure_minimal hsupp (isClosed_tsupport _)).trans hf_ts
  have hcomp : HasCompactSupport (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hf_supp hsupp
  exact integrableOn_of_continuousOn_tsupport_subset
    (hV_cont.inner (hf_diff.continuous_gradient one_ne_zero).continuousOn) hts hcomp

private lemma integrableOn_inner_gradient_left_of_continuousOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV_cont : ContinuousOn V Ω) (hf_diff : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (hf_ts : tsupport f ⊆ Ω) :
    IntegrableOn (fun x ↦ ⟪∇ f x, V x⟫_ℝ) Ω volume := by
  simpa only [real_inner_comm] using
    integrableOn_inner_gradient_of_continuousOn hV_cont hf_diff hf_supp hf_ts

/-- Intermediate orthant Hardy gradient-remainder inequality for `2 ≤ n` and `2 ≤ p`:
for `ψ = orthantTestMul hΩ p φ`,
`p⁻ᵖ ∫_Ω (∑ᵢ xᵢ⁻ᵖ) |φ|ᵖ + (2^{p-1} - 1)⁻¹ ∫_Ω (∏ᵢ xᵢ) ‖∇ψ‖ᵖ ≤ ∫_Ω ‖∇φ‖ᵖ`. -/
theorem orthant_hardy_gradient_remainder_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    ((1 / p ^ p) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), invPowSum p x * |φ x| ^ p) +
      ((1 / ((2 : ℝ) ^ (p - 1) - 1)) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          coordProd x * ‖∇ (orthantTestMul hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hcp_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
      have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (p - 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    linarith
  let ψ : 𝓓(Ω, ℝ) := orthantTestMul hΩ p φ
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j : Fin n, (y j) ^ (-2 : ℝ)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    S y ^ ((p - 2) / 2) • ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, y j) •
      EuclideanSpace.single i (1 : ℝ)
  have hG_reg := orthantVec_contDiffOn_and_trace_nonpos (by omega : 1 ≤ n) hp
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ p ^ (1 - p) • G y
  have hF_cd : ContDiffOn ℝ 1 F Ω :=
    (hG_reg.1.const_smul (p ^ (1 - p))).mono hΩ
  have hF_tr : ∀ x ∈ Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤ 0 := by
    intro x hx
    have hG_diff : DifferentiableAt ℝ G x :=
      (hG_reg.1.contDiffAt ((firstOrthant n).isOpen.mem_nhds (hΩ hx))).differentiableAt
        one_ne_zero
    have hfd : fderiv ℝ F x = p ^ (1 - p) • fderiv ℝ G x :=
      ((hG_diff.hasFDerivAt).const_smul (p ^ (1 - p))).fderiv
    rw [hfd, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hp0.le _) (hG_reg.2 x (hΩ hx))
  let absΨp : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |ψ x| ^ p
  have hψ_diff : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
  have hAbs_diff : ContDiff ℝ 1 absΨp := (contDiff_abs_rpow hp1).comp hψ_diff
  have hAbs_supp : HasCompactSupport absΨp :=
    ψ.hasCompactSupport.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [absΨp, h0, Real.zero_rpow hp0.ne']
  have hAbs_tsupp : tsupport absΨp ⊆ Ω := by
    have hs : Function.support absΨp ⊆ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      fun x hx ↦ by
        by_contra hnot
        apply hx
        simp [absΨp, image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
    exact (closure_minimal hs (isClosed_tsupport _)).trans ψ.tsupport_subset
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient (μ := volume)
    hAbs_diff.contDiffOn hAbs_supp hAbs_tsupp hF_cd
  have hIBP_nonneg : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪∇ absΨp x, F x⟫_ℝ := by
    have hnonpos : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        absΨp x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤ 0 := by
      rw [← neg_nonneg, ← integral_neg]
      refine setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by dsimp only [absΨp]; positivity)
        (hF_tr x hx))
    linarith
  have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p ^ p) * (invPowSum p x * |φ x| ^ p) +
        (1 / ((2 : ℝ) ^ (p - 1) - 1)) *
          (coordProd x * ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) +
        ⟪∇ absΨp x, F x⟫_ℝ ≤
      ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
    intro x hxΩ
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    have hcp : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hxf
    have hS_pos : 0 < S x := coord_inv_sq_sum_pos (by omega : 1 ≤ n) hxf
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ coordProd y ^ (1 / p)
    have hw_grad : HasGradientAt w
        ((1 / p * w x) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ)) x :=
      hasGradientAt_coordProd_rpow (1 / p) hxf
    have hψ_grad : HasGradientAt (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        (∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) x :=
      (ψ.contDiff.differentiable (by simp) x).hasGradientAt
    have hφ_eq : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun y ↦ w y * ψ y := by
      filter_upwards [(firstOrthant n).isOpen.mem_nhds hxf] with y hy
      have hψ_y : ψ y = coordProd y ^ (-1 / p) * φ y := orthantTestMul_apply hΩ p φ hy
      have hy_pos : 0 < coordProd y := coordProd_pos_of_mem_firstOrthant hy
      calc φ y = (coordProd y ^ (1 / p) * coordProd y ^ (-1 / p)) * φ y := by
            rw [← Real.rpow_add hy_pos, show (1 / p + -1 / p : ℝ) = 0 by ring,
              Real.rpow_zero, one_mul]
        _ = w y * ψ y := by rw [hψ_y]; dsimp only [w]; ring
    have hprod_grad : HasGradientAt (fun y ↦ w y * ψ y)
        (w x • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x +
          ψ x • ((1 / p * w x) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ))) x :=
      hasGradientAt_mul hw_grad hψ_grad
    have hφ_grad : ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
        ((1 / p * w x * ψ x) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ)) +
          w x • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      have h1 := (hprod_grad.congr_of_eventuallyEq hφ_eq).gradient
      rw [h1, add_comm, smul_smul]
      congr 2; ring
    let eVec : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ)
    let a : EuclideanSpace ℝ (Fin n) := (1 / p * w x * ψ x) • eVec
    let b : EuclideanSpace ℝ (Fin n) := w x • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x
    have hlind := lindqvist_norm_add_rpow_ge hp a b
    have heVec_norm_sq : ‖eVec‖ ^ 2 = S x := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he_i : eVec i = (x i)⁻¹ := by
        simp [eVec, Finset.sum_apply, Pi.single_apply]
      rw [he_i, Real.norm_eq_abs, sq_abs, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg ((mem_firstOrthant_iff x).mp hxf i).le]
      simp
    have heVec_norm : ‖eVec‖ = S x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← heVec_norm_sq, Real.sqrt_sq (norm_nonneg eVec)]
    have hwp : w x ^ p = coordProd x := by
      dsimp only [w]
      rw [← Real.rpow_mul hcp.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have ha_norm : ‖a‖ = (1 / p) * (coordProd x ^ (1 / p) * |ψ x|) * S x ^ (1 / 2 : ℝ) := by
      dsimp only [a, w]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.rpow_nonneg hcp.le _), heVec_norm]
      ring
    have ha_p : ‖a‖ ^ p = (1 / p ^ p) * (coordProd x * S x ^ (p / 2) * |ψ x| ^ p) := by
      rw [ha_norm, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hcp.le _) (abs_nonneg _),
        ← Real.rpow_mul hcp.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hS_pos.le, show (1 / 2 : ℝ) * p = p / 2 by ring,
        one_div, Real.inv_rpow hp0.le]
      ring
    have ha_p_ge : (1 / p ^ p) * (invPowSum p x * |φ x| ^ p) ≤ ‖a‖ ^ p := by
      have hphi_abs : |φ x| ^ p = coordProd x * |ψ x| ^ p := by
        have hEq := hφ_eq.eq_of_nhds
        rw [hEq, abs_mul, Real.mul_rpow (by positivity) (abs_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg hcp.le _), hwp]
      have hS_ge : invPowSum p x ≤ S x ^ (p / 2) := by
        rw [invPowSum_eq_sum_rpow_neg p hxf]
        have hq : 1 ≤ p / 2 := by linarith
        calc ∑ i : Fin n, x i ^ (-p)
            = ∑ i : Fin n, (x i ^ (-2 : ℝ)) ^ (p / 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Real.rpow_mul ((mem_firstOrthant_iff x).mp hxf i).le]
              congr 1; ring
          _ ≤ (∑ i : Fin n, x i ^ (-2 : ℝ)) ^ (p / 2) :=
              sum_rpow_le_sum_rpow Finset.univ
                (fun i _ ↦ Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hxf i).le _) hq
      rw [ha_p, hphi_abs]
      have hmul : invPowSum p x * (coordProd x * |ψ x| ^ p) ≤
          coordProd x * S x ^ (p / 2) * |ψ x| ^ p := by
        calc invPowSum p x * (coordProd x * |ψ x| ^ p)
            = coordProd x * invPowSum p x * |ψ x| ^ p := by ring
          _ ≤ coordProd x * S x ^ (p / 2) * |ψ x| ^ p := by gcongr
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    have hb_p : ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) =
        (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (coordProd x *
          ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) := by
      dsimp only [b]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hcp.le _),
        Real.mul_rpow (Real.rpow_nonneg hcp.le _) (norm_nonneg _), hwp, one_div_mul_eq_div]
    have hcross : p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ = ⟪∇ absΨp x, F x⟫_ℝ := by
      have habs_grad : ∇ absΨp x = absRpowDeriv p (ψ x) • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        gradient_abs_rpow hp1 hψ_grad.differentiableAt
      have hF_eq_eVec : G x = (coordProd x * S x ^ ((p - 2) / 2)) • eVec := by
        dsimp only [G, eVec]
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, smul_smul]
        congr 1
        have hmul : x i * ∏ j ∈ Finset.univ.erase i, x j = coordProd x := by
          rw [coordProd_apply]
          exact Finset.mul_prod_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i)
        calc S x ^ ((p - 2) / 2) * (∏ j ∈ Finset.univ.erase i, x j)
            = S x ^ ((p - 2) / 2) * ((x i * ∏ j ∈ Finset.univ.erase i, x j) * (x i)⁻¹) := by
                congr 1
                rw [mul_assoc, mul_comm (∏ _ ∈ _, _) _, ← mul_assoc,
                  mul_inv_cancel₀ ((mem_firstOrthant_iff x).mp hxf i).ne', one_mul]
          _ = coordProd x * S x ^ ((p - 2) / 2) * (x i)⁻¹ := by rw [hmul]; ring
      have hlhs : ⟪a, b⟫_ℝ =
          (1 / p * w x * ψ x) * (w x * ⟪eVec, ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
        dsimp only [a, b]
        rw [real_inner_smul_left, real_inner_smul_right]
      have hrhs : ⟪∇ absΨp x, F x⟫_ℝ =
          p ^ (1 - p) * (absRpowDeriv p (ψ x) *
            ((coordProd x * S x ^ ((p - 2) / 2)) *
              ⟪eVec, ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)) := by
        rw [habs_grad]
        dsimp only [F]
        rw [hF_eq_eVec, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm _ eVec]
      rw [hlhs, hrhs]
      rcases eq_or_ne (ψ x) 0 with hψ0 | hψ_ne
      · simp [hψ0, absRpowDeriv_zero]
      · have habs_pos : 0 < |ψ x| := abs_pos.mpr hψ_ne
        rw [ha_norm, Real.mul_rpow (by positivity) (Real.rpow_nonneg hS_pos.le _),
          Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg hcp.le _) habs_pos.le),
          Real.mul_rpow (Real.rpow_nonneg hcp.le _) habs_pos.le,
          ← Real.rpow_mul hS_pos.le, show (1 / 2 : ℝ) * (p - 2) = (p - 2) / 2 by ring,
          ← Real.rpow_mul hcp.le,
          show (1 / p) * (p - 2) = (p - 2) / p by ring,
          absRpowDeriv_eq_of_two_le hp (ψ x)]
        have hp_pow : p * (1 / p) ^ (p - 2) * (1 / p) = p * p ^ (1 - p) := by
          rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.rpow_neg_one p,
            mul_assoc, ← Real.rpow_add hp0]
          congr 2; ring
        have hw_pow : coordProd x ^ ((p - 2) / p) * w x * w x = coordProd x := by
          dsimp only [w]
          rw [← Real.rpow_add hcp, ← Real.rpow_add hcp]
          conv_rhs => rw [← Real.rpow_one (coordProd x)]
          congr 1; field_simp; ring
        calc p * ((1 / p) ^ (p - 2) * (coordProd x ^ ((p - 2) / p) * |ψ x| ^ (p - 2)) *
              S x ^ ((p - 2) / 2)) * (1 / p * w x * ψ x * (w x * ⟪eVec, ∇ (ψ : _ → ℝ) x⟫_ℝ))
            = (p * (1 / p) ^ (p - 2) * (1 / p)) *
                (coordProd x ^ ((p - 2) / p) * w x * w x) * S x ^ ((p - 2) / 2) *
                (|ψ x| ^ (p - 2) * ψ x) * ⟪eVec, ∇ (ψ : _ → ℝ) x⟫_ℝ := by ring
          _ = (p * p ^ (1 - p)) * coordProd x * S x ^ ((p - 2) / 2) *
                (|ψ x| ^ (p - 2) * ψ x) * ⟪eVec, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
              rw [hp_pow, hw_pow]
          _ = p ^ (1 - p) * ((p * |ψ x| ^ (p - 2) * ψ x) *
                ((coordProd x * S x ^ ((p - 2) / 2)) *
                  ⟪eVec, ∇ (ψ : _ → ℝ) x⟫_ℝ)) := by ring
    calc (1 / p ^ p) * (invPowSum p x * |φ x| ^ p) +
          (1 / ((2 : ℝ) ^ (p - 1) - 1)) *
            (coordProd x * ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) +
          ⟪∇ absΨp x, F x⟫_ℝ
        ≤ ‖a‖ ^ p + ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ := by
          rw [hb_p, hcross]
          gcongr
      _ = ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) := by ring
      _ ≤ ‖a + b‖ ^ p := hlind
      _ = ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by rw [← hφ_grad]
  have hint_t1 : IntegrableOn (fun x ↦ invPowSum p x * |φ x| ^ p) Ω volume := by
    refine integrableOn_of_continuousOn_support_subset_tsupport ?_ φ.hasCompactSupport
      φ.tsupport_subset (fun x hx ↦ by simp [hx, Real.zero_rpow hp0.ne'])
    have hinv_cd : ContDiffOn ℝ 1 (invPowSum p) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      change ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, 1 / y i ^ p) Ω
      refine ContDiffOn.sum fun i _ ↦ ?_
      refine (contDiffOn_const (c := (1 : ℝ))).div (fun x hx ↦ ?_) fun x hx ↦
        (Real.rpow_pos_of_pos ((mem_firstOrthant_iff x).mp (hΩ hx) i) p).ne'
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := 1)).contDiffAt).rpow_const_of_ne
        ((mem_firstOrthant_iff x).mp (hΩ hx) i).ne').contDiffWithinAt
    exact hinv_cd.continuousOn.mul
      (φ.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
  have hint_t2 : IntegrableOn
      (fun x ↦ coordProd x * ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) Ω volume :=
    ((contDiff_coordProd.continuous.mul
      ((hψ_diff.continuous_gradient one_ne_zero).norm.rpow_const
        fun _ ↦ Or.inr hp0.le)).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.gradient.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; simp [h0, Real.zero_rpow hp0.ne'])).integrableOn
  have hint_t3 : IntegrableOn (fun x ↦ ⟪∇ absΨp x, F x⟫_ℝ) Ω volume :=
    integrableOn_inner_gradient_left_of_continuousOn hF_cd.continuousOn hAbs_diff hAbs_supp
      hAbs_tsupp
  have hint_rhs : IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) Ω volume :=
    (((φ.contDiff.of_le (by simp) |>.continuous_gradient one_ne_zero).norm.rpow_const
      fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.gradient.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; simp [h0, Real.zero_rpow hp0.ne'])).integrableOn
  have hmono_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (((1 / p ^ p) * (invPowSum p x * |φ x| ^ p) +
        (1 / ((2 : ℝ) ^ (p - 1) - 1)) *
          (coordProd x * ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p)) +
        ⟪∇ absΨp x, F x⟫_ℝ) ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p :=
    setIntegral_mono_on
      (((hint_t1.const_mul (1 / p ^ p)).fun_add
        (hint_t2.const_mul (1 / ((2 : ℝ) ^ (p - 1) - 1)))).fun_add hint_t3)
      hint_rhs Ω.isOpen.measurableSet hpt
  rw [integral_add ((hint_t1.const_mul _).fun_add (hint_t2.const_mul _)) hint_t3,
    integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
    integral_const_mul, integral_const_mul] at hmono_int
  dsimp only [ψ] at hmono_int
  linarith

private lemma mazyaVec_contDiffOn_and_trace_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} :
    let i₁ : Fin n := ⟨n - 2, by omega⟩
    let i₂ : Fin n := ⟨n - 1, by omega⟩
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
      (y i₂ ^ (p - 1) * lastTwoSqSum hn y ^ (-(p + 1) / 2)) •
        (y i₁ • EuclideanSpace.single i₁ (1 : ℝ) + y i₂ • EuclideanSpace.single i₂ (1 : ℝ))
    ContDiffOn ℝ 1 F (upperHalfSpace n) ∧
      ∀ x ∈ upperHalfSpace n, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 0 := by
  intro i₁ i₂ F
  have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  have hp_cd (k : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (𝕜 := ℝ) k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hz_pos : ∀ x ∈ upperHalfSpace n, 0 < x i₂ := fun x hx ↦ (mem_upperHalfSpace_iff x).mp hx
  have hρ_pos : ∀ x ∈ upperHalfSpace n, 0 < lastTwoSqSum hn x :=
    fun x hx ↦ lastTwoSqSum_pos_of_mem_upperHalfSpace hn hx
  have hzp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ y i₂ ^ (p - 1))
      (upperHalfSpace n) := fun x hx ↦
    ((hp_cd i₂).contDiffAt.rpow_const_of_ne (hz_pos x hx).ne').contDiffWithinAt
  have hρp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ lastTwoSqSum hn y ^ (-(p + 1) / 2))
      (upperHalfSpace n) := fun x hx ↦
    ((contDiff_lastTwoSqSum hn).contDiffAt.rpow_const_of_ne
      (hρ_pos x hx).ne').contDiffWithinAt
  have hF_cd : ContDiffOn ℝ 1 F (upperHalfSpace n) := by
    refine ContDiffOn.smul (𝕜 := ℝ) ((hzp_cd.mul hρp_cd).of_le (by simp)) ?_
    exact (((hp_cd i₁).contDiffOn.of_le (by simp)).smul_const
        (EuclideanSpace.single i₁ (1 : ℝ))).add
      (((hp_cd i₂).contDiffOn.of_le (by simp)).smul_const
        (EuclideanSpace.single i₂ (1 : ℝ)))
  refine ⟨hF_cd, fun x hx ↦ ?_⟩
  set y := x i₁
  set z := x i₂
  set ρ := lastTwoSqSum hn x
  have hz : 0 < z := hz_pos x hx
  have hρ : 0 < ρ := hρ_pos x hx
  have hρ_eq : ρ = y ^ 2 + z ^ 2 := lastTwoSqSum_apply hn x
  have hpy : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₁)
      (EuclideanSpace.proj (𝕜 := ℝ) i₁) x := (EuclideanSpace.proj (𝕜 := ℝ) i₁).hasFDerivAt
  have hpz : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂)
      (EuclideanSpace.proj (𝕜 := ℝ) i₂) x := (EuclideanSpace.proj (𝕜 := ℝ) i₂).hasFDerivAt
  have hdzp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂ ^ (p - 1))
      (((p - 1) * z ^ (p - 2)) • EuclideanSpace.proj (𝕜 := ℝ) i₂) x := by
    have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hz.ne' (p - 1)).hasDerivAt
    rw [show (p - 1 : ℝ) - 1 = p - 2 by ring] at hd
    exact hd.comp_hasFDerivAt x hpz
  have hdρ : HasFDerivAt (lastTwoSqSum hn)
      ((2 * y) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
        (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂) x := by
    have heq : lastTwoSqSum hn = fun w ↦ w i₁ ^ 2 + w i₂ ^ 2 := funext (lastTwoSqSum_apply hn)
    rw [heq]
    exact ((hpy.pow 2).add (hpz.pow 2)).congr_fderiv (by ext v; simp [y, z])
  have hdρp : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ lastTwoSqSum hn w ^ (-(p + 1) / 2))
      (((-(p + 1) / 2) * ρ ^ (-(p + 3) / 2)) •
        ((2 * y) • EuclideanSpace.proj (𝕜 := ℝ) i₁ + (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂))
      x := by
    refine (hdρ.rpow_const (p := -(p + 1) / 2) (Or.inl hρ.ne')).congr_fderiv ?_
    ext v
    change (-(p + 1) / 2) * ρ ^ (-(p + 1) / 2 - 1) * (2 * y * v i₁ + 2 * z * v i₂) = _
    rw [show -(p + 1) / 2 - 1 = -(p + 3) / 2 by ring]
    simp [smul_eq_mul]
    ring
  let c₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ w i₁ * (w i₂ ^ (p - 1) * lastTwoSqSum hn w ^ (-(p + 1) / 2))
  let c₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ w i₂ ^ p * lastTwoSqSum hn w ^ (-(p + 1) / 2)
  have hdc₁ : HasFDerivAt c₁
      ((y • ((z ^ (p - 1) •
          (((-(p + 1) / 2) * ρ ^ (-(p + 3) / 2)) •
            ((2 * y) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
              (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂))) +
          ρ ^ (-(p + 1) / 2) • (((p - 1) * z ^ (p - 2)) • EuclideanSpace.proj (𝕜 := ℝ) i₂))) +
        (z ^ (p - 1) * ρ ^ (-(p + 1) / 2)) • EuclideanSpace.proj (𝕜 := ℝ) i₁) x :=
    hpy.mul (hdzp.mul hdρp)
  have hdzp_full : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂ ^ p)
      ((p * z ^ (p - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i₂) x := by
    have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hz.ne' p).hasDerivAt
    exact hd.comp_hasFDerivAt x hpz
  have hdc₂ : HasFDerivAt c₂
      ((z ^ p) • (((-(p + 1) / 2) * ρ ^ (-(p + 3) / 2)) •
          ((2 * y) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
            (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂)) +
        ρ ^ (-(p + 1) / 2) • ((p * z ^ (p - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i₂)) x :=
    hdzp_full.mul hdρp
  have hF_eq : F =ᶠ[𝓝 x]
      (fun w ↦ c₁ w • EuclideanSpace.single i₁ (1 : ℝ) +
        c₂ w • EuclideanSpace.single i₂ (1 : ℝ)) := by
    filter_upwards [(upperHalfSpace n).isOpen.mem_nhds hx] with w hw
    have hwz : 0 < w i₂ := hz_pos w hw
    have hpow : w i₂ ^ (p - 1) * w i₂ = w i₂ ^ p := by
      rw [← Real.rpow_add_one hwz.ne']; congr 1; ring
    dsimp [F, c₁, c₂]
    rw [smul_add, smul_smul, smul_smul]
    congr 2
    · ring
    · calc w i₂ ^ (p - 1) * lastTwoSqSum hn w ^ (-(p + 1) / 2) * w i₂
          = (w i₂ ^ (p - 1) * w i₂) * lastTwoSqSum hn w ^ (-(p + 1) / 2) := by ring
        _ = w i₂ ^ p * lastTwoSqSum hn w ^ (-(p + 1) / 2) := by rw [hpow]
  have hdF_sum : HasFDerivAt
      (fun w ↦ c₁ w • EuclideanSpace.single i₁ (1 : ℝ) + c₂ w • EuclideanSpace.single i₂ (1 : ℝ))
      ((fderiv ℝ c₁ x).smulRight (EuclideanSpace.single i₁ (1 : ℝ)) +
        (fderiv ℝ c₂ x).smulRight (EuclideanSpace.single i₂ (1 : ℝ))) x := by
    rw [hdc₁.fderiv, hdc₂.fderiv]
    exact (hdc₁.smul_const (EuclideanSpace.single i₁ (1 : ℝ))).add
      (hdc₂.smul_const (EuclideanSpace.single i₂ (1 : ℝ)))
  rw [hF_eq.fderiv_eq, hdF_sum.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
  have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ c₁ x).smulRight (EuclideanSpace.single i₁ (1 : ℝ)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (fderiv ℝ c₁ x) (EuclideanSpace.single i₁ (1 : ℝ)) := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ c₁ x : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap.smulRight
        (EuclideanSpace.single i₁ (1 : ℝ))) = _
    rw [LinearMap.trace_smulRight]; rfl
  have htr2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ c₂ x).smulRight (EuclideanSpace.single i₂ (1 : ℝ)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (fderiv ℝ c₂ x) (EuclideanSpace.single i₂ (1 : ℝ)) := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ c₂ x : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap.smulRight
        (EuclideanSpace.single i₂ (1 : ℝ))) = _
    rw [LinearMap.trace_smulRight]; rfl
  rw [htr1, htr2, hdc₁.fderiv, hdc₂.fderiv]
  have hp11 : EuclideanSpace.proj (𝕜 := ℝ) i₁ (EuclideanSpace.single i₁ (1 : ℝ)) = 1 := by simp
  have hp12 : EuclideanSpace.proj (𝕜 := ℝ) i₁ (EuclideanSpace.single i₂ (1 : ℝ)) = 0 := by
    simp [hne.symm]
  have hp21 : EuclideanSpace.proj (𝕜 := ℝ) i₂ (EuclideanSpace.single i₁ (1 : ℝ)) = 0 := by
    simp [hne]
  have hp22 : EuclideanSpace.proj (𝕜 := ℝ) i₂ (EuclideanSpace.single i₂ (1 : ℝ)) = 1 := by simp
  simp only [add_apply, smul_apply,
    smul_eq_mul, hp11, hp12, hp21, hp22, mul_zero, add_zero, zero_add, mul_one]
  have hρ_split : ρ ^ (-(p + 1) / 2) = ρ * ρ ^ (-(p + 3) / 2) := by
    conv_lhs => rw [show -(p + 1) / 2 = 1 + (-(p + 3) / 2) by ring]
    rw [Real.rpow_add hρ, Real.rpow_one]
  have hz_split : z ^ p = z * z ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hz, Real.rpow_one]
  rw [hρ_split, hz_split, hρ_eq]
  ring

/-- Intermediate Maz'ya gradient-remainder inequality for `2 ≤ n` and `2 ≤ p`:
for `ψ = halfSpaceTestMul hn hΩ p φ`,
`p⁻ᵖ ∫_Ω xₙ^{p-1} (x_{n-1}² + xₙ²)^{-p/2} |φ|ᵖ
 + (2^{p-1} - 1)⁻¹ ∫_Ω xₙ^{p-1} (x_{n-1}² + xₙ²)^{-1/2} ‖∇ψ‖ᵖ ≤ ∫_Ω xₙ^{p-1} ‖∇φ‖ᵖ`. -/
theorem mazya_gradient_remainder_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ upperHalfSpace n) (φ : 𝓓(Ω, ℝ)) :
    ((1 / p ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
      ((1 / ((2 : ℝ) ^ (p - 1) - 1)) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x ⟨n - 1, by omega⟩ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
            ‖∇ (halfSpaceTestMul hn hΩ p φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ⟨n - 1, by omega⟩ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  let ψ : 𝓓(Ω, ℝ) := halfSpaceTestMul hn hΩ p φ
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    (y i₂ ^ (p - 1) * lastTwoSqSum hn y ^ (-(p + 1) / 2)) •
      (y i₁ • EuclideanSpace.single i₁ (1 : ℝ) + y i₂ • EuclideanSpace.single i₂ (1 : ℝ))
  have hG_reg := mazyaVec_contDiffOn_and_trace_zero (p := p) hn
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (-p ^ (1 - p)) • G y
  have hF_cd : ContDiffOn ℝ 1 F Ω :=
    (hG_reg.1.const_smul (-p ^ (1 - p))).mono hΩ
  have hF_tr : ∀ x ∈ Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 0 := by
    intro x hx
    have hG_diff : DifferentiableAt ℝ G x :=
      (hG_reg.1.contDiffAt ((upperHalfSpace n).isOpen.mem_nhds (hΩ hx))).differentiableAt
        one_ne_zero
    have hfd : fderiv ℝ F x = (-p ^ (1 - p)) • fderiv ℝ G x :=
      ((hG_diff.hasFDerivAt).const_smul (-p ^ (1 - p))).fderiv
    rw [hfd, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, hG_reg.2 x (hΩ hx),
      mul_zero]
  let absΨp : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |ψ x| ^ p
  have hψ_diff : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
  have hAbs_diff : ContDiff ℝ 1 absΨp := (contDiff_abs_rpow hp1).comp hψ_diff
  have hAbs_supp : HasCompactSupport absΨp :=
    ψ.hasCompactSupport.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [absΨp, h0, Real.zero_rpow hp0.ne']
  have hAbs_tsupp : tsupport absΨp ⊆ Ω := by
    have hs : Function.support absΨp ⊆ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      fun x hx ↦ by
        by_contra hnot
        apply hx
        simp [absΨp, image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
    exact (closure_minimal hs (isClosed_tsupport _)).trans ψ.tsupport_subset
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient (μ := volume)
    hAbs_diff.contDiffOn hAbs_supp hAbs_tsupp hF_cd
  have hIBP_zero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪∇ absΨp x, F x⟫_ℝ = 0 := by
    have hz : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        absΨp x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hF_tr x hx, mul_zero]
    linarith
  have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p ^ p) * (x i₂ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
        (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (x i₂ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
          ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) +
        ⟪∇ absΨp x, F x⟫_ℝ ≤
      x i₂ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
    intro x hxΩ
    have hxu : x ∈ upperHalfSpace n := hΩ hxΩ
    have hz_pos : 0 < x i₂ := (mem_upperHalfSpace_iff x).mp hxu
    have hρ_pos : 0 < lastTwoSqSum hn x := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hxu
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := lastTwoSqSum hn
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ρ y ^ (-1 / (2 * p))
    let gradρ : EuclideanSpace ℝ (Fin n) :=
      (2 * x i₁) • EuclideanSpace.single i₁ (1 : ℝ) +
        (2 * x i₂) • EuclideanSpace.single i₂ (1 : ℝ)
    have hρ_grad : HasGradientAt ρ gradρ x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : ρ = fun y ↦ y i₁ ^ 2 + y i₂ ^ 2 := funext (lastTwoSqSum_apply hn)
      rw [heq]
      refine (((EuclideanSpace.proj (𝕜 := ℝ) i₁).hasFDerivAt.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) i₂).hasFDerivAt.pow 2)).congr_fderiv ?_
      ext v
      simp only [gradρ, toDual_apply_apply, inner_add_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, map_one, add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        EuclideanSpace.proj, PiLp.proj_apply]
      ring
    have hw_grad : HasGradientAt w
        (((-1 / (2 * p)) * ρ x ^ (-1 / (2 * p) - 1)) • gradρ) x :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne hρ_pos.ne'
        (-1 / (2 * p))).hasDerivAt).comp_hasGradientAt hρ_grad
    have hψ_grad : HasGradientAt (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        (∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) x :=
      (ψ.contDiff.differentiable (by simp) x).hasGradientAt
    have hφ_eq : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun y ↦ w y * ψ y := by
      filter_upwards [(upperHalfSpace n).isOpen.mem_nhds hxu] with y hy
      have hψ_y : ψ y = ρ y ^ (1 / (2 * p)) * φ y := halfSpaceTestMul_apply hn hΩ p φ hy
      have hy_pos : 0 < ρ y := lastTwoSqSum_pos_of_mem_upperHalfSpace hn hy
      calc φ y = (ρ y ^ (-1 / (2 * p)) * ρ y ^ (1 / (2 * p))) * φ y := by
            rw [← Real.rpow_add hy_pos, show (-1 / (2 * p) + 1 / (2 * p) : ℝ) = 0 by ring,
              Real.rpow_zero, one_mul]
        _ = w y * ψ y := by rw [hψ_y]; dsimp only [w]; ring
    have hφ_grad : ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (((-1 / (2 * p)) * ρ x ^ (-1 / (2 * p) - 1) * ψ x) • gradρ) +
          w x • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      have hprod := hasGradientAt_mul hw_grad hψ_grad
      rw [(hprod.congr_of_eventuallyEq hφ_eq).gradient, add_comm, smul_smul]
      congr 2; ring
    let a : EuclideanSpace ℝ (Fin n) := ((-1 / (2 * p)) * ρ x ^ (-1 / (2 * p) - 1) * ψ x) • gradρ
    let b : EuclideanSpace ℝ (Fin n) := w x • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x
    have hlind := lindqvist_norm_add_rpow_ge hp a b
    have hgradρ_norm_sq : ‖gradρ‖ ^ 2 = 4 * ρ x := by
      have horth : ⟪(2 * x i₁) • EuclideanSpace.single i₁ (1 : ℝ),
          (2 * x i₂) • EuclideanSpace.single i₂ (1 : ℝ)⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp [hne]
      dsimp only [gradρ]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
        PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, show ρ x = x i₁ ^ 2 + x i₂ ^ 2 from
          lastTwoSqSum_apply hn x]
      ring
    have hgradρ_norm : ‖gradρ‖ = 2 * ρ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg gradρ), hgradρ_norm_sq, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
    have hwp : w x ^ p = ρ x ^ (-1 / 2 : ℝ) := by
      dsimp only [w]
      rw [← Real.rpow_mul hρ_pos.le, show (-1 / (2 * p)) * p = -1 / 2 by field_simp]
    have hphi_abs : |φ x| ^ p = ρ x ^ (-1 / 2 : ℝ) * |ψ x| ^ p := by
      rw [hφ_eq.eq_of_nhds, abs_mul, Real.mul_rpow (by positivity) (abs_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg hρ_pos.le _), hwp]
    have ha_norm : ‖a‖ = (1 / p) * ρ x ^ (-1 / (2 * p) - 1 / 2) * |ψ x| := by
      have habs_c : |-1 / (2 * p)| = 1 / (2 * p) := by
        rw [show (-1 / (2 * p) : ℝ) = -(1 / (2 * p)) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      dsimp only [a]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, habs_c,
        abs_of_nonneg (Real.rpow_nonneg hρ_pos.le _),
        hgradρ_norm]
      have hρ_split : ρ x ^ (-1 / (2 * p) - 1) * ρ x ^ (1 / 2 : ℝ) =
          ρ x ^ (-1 / (2 * p) - 1 / 2) := by
        rw [← Real.rpow_add hρ_pos]
        congr 1; ring
      calc (1 / (2 * p) * ρ x ^ (-1 / (2 * p) - 1) * |ψ x|) * (2 * ρ x ^ (1 / 2 : ℝ))
          = (1 / p) * (ρ x ^ (-1 / (2 * p) - 1) * ρ x ^ (1 / 2 : ℝ)) * |ψ x| := by ring
        _ = (1 / p) * ρ x ^ (-1 / (2 * p) - 1 / 2) * |ψ x| := by rw [hρ_split]
    have ha_p : ‖a‖ ^ p = (1 / p ^ p) * (ρ x ^ (-1 / 2 - p / 2) * |ψ x| ^ p) := by
      rw [ha_norm, Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_pos.le _),
        ← Real.rpow_mul hρ_pos.le, one_div, Real.inv_rpow hp0.le]
      have hexp : (-1 / (2 * p) - 1 / 2 : ℝ) * p = -1 / 2 - p / 2 := by field_simp
      rw [hexp]
      ring
    have ha_p_eq : x i₂ ^ (p - 1) * ‖a‖ ^ p =
        (1 / p ^ p) * (x i₂ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) := by
      rw [ha_p, hphi_abs]
      have hdiv : ρ x ^ (-1 / 2 : ℝ) / lastTwoSqSum hn x ^ (p / 2) =
          ρ x ^ (-1 / 2 - p / 2) := by
        change ρ x ^ (-1 / 2 : ℝ) / ρ x ^ (p / 2) = _
        rw [div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le, ← Real.rpow_add hρ_pos]
        congr 1
      calc x i₂ ^ (p - 1) * ((1 / p ^ p) * (ρ x ^ (-1 / 2 - p / 2) * |ψ x| ^ p))
          = (1 / p ^ p) * (x i₂ ^ (p - 1) * (ρ x ^ (-1 / 2 : ℝ) / lastTwoSqSum hn x ^ (p / 2)) *
              |ψ x| ^ p) := by rw [← hdiv]; ring
        _ = (1 / p ^ p) * (x i₂ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) *
              (ρ x ^ (-1 / 2 : ℝ) * |ψ x| ^ p)) := by ring
    have hb_p_eq : x i₂ ^ (p - 1) * (‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1)) =
        (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (x i₂ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
          ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) := by
      dsimp only [b]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hρ_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hρ_pos.le _) (norm_nonneg _), hwp]
      change x i₂ ^ (p - 1) * (lastTwoSqSum hn x ^ (-1 / 2 : ℝ) * ‖∇ (ψ : _ → ℝ) x‖ ^ p / _) = _
      ring
    have hcross : x i₂ ^ (p - 1) * (p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ) = ⟪∇ absΨp x, F x⟫_ℝ := by
      have habs_grad : ∇ absΨp x = absRpowDeriv p (ψ x) • ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        gradient_abs_rpow hp1 hψ_grad.differentiableAt
      have hG_eq : G x = (x i₂ ^ (p - 1) * ρ x ^ (-(p + 1) / 2) * (1 / 2 : ℝ)) • gradρ := by
        ext k
        simp only [G, gradρ, ρ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hlhs : ⟪a, b⟫_ℝ =
          (-1 / (2 * p) * ρ x ^ (-1 / (2 * p) - 1) * ψ x) *
            (w x * ⟪gradρ, ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
        dsimp only [a, b]
        rw [real_inner_smul_left, real_inner_smul_right]
      have hrhs : ⟪∇ absΨp x, F x⟫_ℝ =
          (-p ^ (1 - p)) * (absRpowDeriv p (ψ x) *
            ((x i₂ ^ (p - 1) * ρ x ^ (-(p + 1) / 2) * (1 / 2 : ℝ)) *
              ⟪gradρ, ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)) := by
        rw [habs_grad]
        dsimp only [F]
        rw [hG_eq, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm _ gradρ]
      rw [hlhs, hrhs]
      rcases eq_or_ne (ψ x) 0 with hψ0 | hψ_ne
      · simp [hψ0, absRpowDeriv_zero]
      · have habs_pos : 0 < |ψ x| := abs_pos.mpr hψ_ne
        rw [ha_norm, Real.mul_rpow (by positivity) habs_pos.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_pos.le _),
          ← Real.rpow_mul hρ_pos.le, absRpowDeriv_eq_of_two_le hp (ψ x)]
        have hp_pow : p * (1 / p) ^ (p - 2) * (-1 / (2 * p)) = -(p * p ^ (1 - p)) * (1 / 2) := by
          have hp_rw : p * (1 / p) ^ (p - 2) * (1 / p) = p * p ^ (1 - p) := by
            rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.rpow_neg_one p,
              mul_assoc, ← Real.rpow_add hp0]
            congr 2; ring
          calc p * (1 / p) ^ (p - 2) * (-1 / (2 * p))
              = -(p * (1 / p) ^ (p - 2) * (1 / p)) * (1 / 2) := by ring
            _ = -(p * p ^ (1 - p)) * (1 / 2) := by rw [hp_rw]
        have hρ_pow : ρ x ^ ((-1 / (2 * p) - 1 / 2) * (p - 2)) *
            ρ x ^ (-1 / (2 * p) - 1) * w x = ρ x ^ (-(p + 1) / 2) := by
          dsimp only [w]
          rw [← Real.rpow_add hρ_pos, ← Real.rpow_add hρ_pos]
          congr 1; field_simp; ring
        calc x i₂ ^ (p - 1) *
              (p * ((1 / p) ^ (p - 2) * ρ x ^ ((-1 / (2 * p) - 1 / 2) * (p - 2)) *
                |ψ x| ^ (p - 2)) * (-1 / (2 * p) * ρ x ^ (-1 / (2 * p) - 1) * ψ x *
                (w x * ⟪gradρ, ∇ (ψ : _ → ℝ) x⟫_ℝ)))
            = (p * (1 / p) ^ (p - 2) * (-1 / (2 * p))) * x i₂ ^ (p - 1) *
                (ρ x ^ ((-1 / (2 * p) - 1 / 2) * (p - 2)) * ρ x ^ (-1 / (2 * p) - 1) * w x) *
                (|ψ x| ^ (p - 2) * ψ x) * ⟪gradρ, ∇ (ψ : _ → ℝ) x⟫_ℝ := by ring
          _ = (-(p * p ^ (1 - p)) * (1 / 2)) * x i₂ ^ (p - 1) * ρ x ^ (-(p + 1) / 2) *
                (|ψ x| ^ (p - 2) * ψ x) * ⟪gradρ, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
              rw [hp_pow, hρ_pow]
          _ = (-p ^ (1 - p)) * ((p * |ψ x| ^ (p - 2) * ψ x) *
                ((x i₂ ^ (p - 1) * ρ x ^ (-(p + 1) / 2) * (1 / 2)) *
                  ⟪gradρ, ∇ (ψ : _ → ℝ) x⟫_ℝ)) := by ring
    have hscal := mul_le_mul_of_nonneg_left hlind (Real.rpow_nonneg hz_pos.le (p - 1))
    calc (1 / p ^ p) * (x i₂ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
          (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (x i₂ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
            ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) +
          ⟪∇ absΨp x, F x⟫_ℝ
        = x i₂ ^ (p - 1) *
            (‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1)) := by
          rw [← ha_p_eq, ← hb_p_eq, ← hcross]; ring
      _ ≤ x i₂ ^ (p - 1) * ‖a + b‖ ^ p := hscal
      _ = x i₂ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by rw [← hφ_grad]
  have hcoord_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₂ ^ (p - 1)) Ω :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₂).continuous.abs.rpow_const
      (p := p - 1) fun _ ↦ Or.inr (by linarith)).continuousOn.congr fun x hx ↦ by
        dsimp; rw [abs_of_pos ((mem_upperHalfSpace_iff x).mp (hΩ hx))]
  have hint_t1 : IntegrableOn
      (fun x ↦ x i₂ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) Ω volume := by
    refine integrableOn_of_continuousOn_support_subset_tsupport ?_ φ.hasCompactSupport
      φ.tsupport_subset (fun x hx ↦ by simp [hx, Real.zero_rpow hp0.ne'])
    refine (ContinuousOn.div hcoord_cont ?_ fun x hx ↦
      (Real.rpow_pos_of_pos (lastTwoSqSum_pos_of_mem_upperHalfSpace hn (hΩ hx)) (p / 2)).ne').mul
      (φ.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
    exact ((contDiff_lastTwoSqSum hn).continuous.rpow_const
      fun _ ↦ Or.inr (by positivity)).continuousOn
  have hint_t2 : IntegrableOn
      (fun x ↦ x i₂ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
        ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) Ω volume :=
    integrableOn_of_continuousOn_tsupport_subset
      ((hcoord_cont.mul fun x hx ↦
        ((contDiff_lastTwoSqSum hn).continuous.continuousAt.rpow_const
          (Or.inl (lastTwoSqSum_pos_of_mem_upperHalfSpace hn (hΩ hx)).ne')).continuousWithinAt).mul
        ((hψ_diff.continuous_gradient one_ne_zero).norm.rpow_const
          fun _ ↦ Or.inr hp0.le).continuousOn)
      ((closure_minimal (fun x hx ↦ by
        by_contra hnot
        apply hx
        simp [TauCeti.gradient_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne'])
        (isClosed_tsupport _)).trans ψ.tsupport_subset)
      (ψ.hasCompactSupport.gradient.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; simp [h0, Real.zero_rpow hp0.ne'])
  have hint_t3 : IntegrableOn (fun x ↦ ⟪∇ absΨp x, F x⟫_ℝ) Ω volume :=
    integrableOn_inner_gradient_left_of_continuousOn hF_cd.continuousOn hAbs_diff hAbs_supp
      hAbs_tsupp
  have hint_rhs : IntegrableOn
      (fun x ↦ x i₂ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) Ω volume :=
    integrableOn_of_continuousOn_tsupport_subset
      (hcoord_cont.mul
        ((φ.contDiff.of_le (by simp) |>.continuous_gradient one_ne_zero).norm.rpow_const
          fun _ ↦ Or.inr hp0.le).continuousOn)
      ((closure_minimal (fun x hx ↦ by
        by_contra hnot
        apply hx
        simp [TauCeti.gradient_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne'])
        (isClosed_tsupport _)).trans φ.tsupport_subset)
      (φ.hasCompactSupport.gradient.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; simp [h0, Real.zero_rpow hp0.ne'])
  have hmono_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (((1 / p ^ p) * (x i₂ ^ (p - 1) / lastTwoSqSum hn x ^ (p / 2) * |φ x| ^ p) +
        (1 / ((2 : ℝ) ^ (p - 1) - 1)) * (x i₂ ^ (p - 1) * lastTwoSqSum hn x ^ (-1 / 2 : ℝ) *
          ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p)) +
        ⟪∇ absΨp x, F x⟫_ℝ) ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          x i₂ ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p :=
    setIntegral_mono_on
      (((hint_t1.const_mul (1 / p ^ p)).fun_add
        (hint_t2.const_mul (1 / ((2 : ℝ) ^ (p - 1) - 1)))).fun_add hint_t3)
      hint_rhs Ω.isOpen.measurableSet hpt
  rw [integral_add ((hint_t1.const_mul _).fun_add (hint_t2.const_mul _)) hint_t3,
    integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
    integral_const_mul, integral_const_mul] at hmono_int
  dsimp only [ψ, i₂] at hmono_int
  linarith

end Papers.arxiv_2108_04522

end
