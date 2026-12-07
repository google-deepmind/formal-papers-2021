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
public import Papers.arxiv_2108_04522.MonomialSobolev
public import Papers.arxiv_2108_04522.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2108_04522.MonomialTransport
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Weighted Hardy, Hardy–Sobolev, and Poincaré Type Inequalities on the First Orthant

This module formalizes the weighted Hardy, Hardy–Sobolev, Poincaré, and interpolation inequalities
with homogeneous coordinate-product and inverse-power weights on open subsets of the first orthant
`ℝ_*^n` in Lean with standard axioms for `arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.weighted_hardy_orthant_le`:
  weighted `L^p` Hardy inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`, `2 < p`,
  `0 < p - α - 1`) with weight `(x₁ ⋯ xₙ)^α` and potential `∑ᵢ 1 / xᵢ^p`.
* `Papers.arxiv_2108_04522.weighted_hardy_sobolev_orthant_le`:
  weighted Hardy–Sobolev interpolation inequality on `Ω ≤ firstOrthant n` (`2 ≤ n`,
  `2 < p < n (1 + α)`, `0 ≤ α < p - 1`, `0 ≤ s ≤ p`) interpolating between the sharp
  Cabré–Ros-Oton monomial-weight Sobolev inequality (`s = 0`) and the weighted orthant Hardy
  inequality (`s = p`).
* `Papers.arxiv_2108_04522.weighted_hardy_coordProd_orthant_le`:
  weighted orthant Hardy inequality with potential `(x₁ ⋯ xₙ)^(α - p / n)` obtained via the
  arithmetic–geometric mean inequality.
* `Papers.arxiv_2108_04522.weighted_hardy_norm_coordProd_orthant_le`,
  `Papers.arxiv_2108_04522.weighted_poincare_orthantBall_le`:
  radial-product weighted Hardy inequality on `Ω ≤ firstOrthant n` (`2 ≤ n`, `1 < p`) and the
  resulting weighted Poincaré inequality on `orthantBall n R` (`0 < R`).
* `Papers.arxiv_2108_04522.weighted_hardy_inv_coordProd_orthant_le`:
  inverse coordinate-product weighted Hardy inequality on `Ω ≤ firstOrthant n` (`2 ≤ n`, `1 < p`)
  with weight `‖x‖^p / (x₁ ⋯ xₙ)^p` and potential `1 / (x₁ ⋯ xₙ)^p`.
* `Papers.arxiv_2108_04522.orthant_hardy_sum_pow_interp_le`:
  multiplicative orthant Hardy interpolation inequality (`2 ≤ n`, `2 < p`) bounding
  `(∫_Ω |φ|^p / ∑ᵢ xᵢ^p)^p` by `(∫_Ω ‖∇φ‖^p) (∫_Ω (∑ᵢ 1 / xᵢ^p) |φ|^p)^(p - 1)`.

## Source correspondence

* `main.tex` (`arXiv:2108.04522v1`):
  * Section 2, Theorem 2.1 (Equation `(2.1)`):
    `weighted_hardy_orthant_le`.
  * Section 2, Corollary 2.1 (Equation `(2.6)`):
    `weighted_hardy_sobolev_orthant_le`.
  * Section 2, Theorem 2.2 (Equation `(2.7)`):
    `weighted_hardy_coordProd_orthant_le`.
  * Section 2, Theorem 2.3 (Equations `(2.11)` and `(2.12)`):
    `weighted_hardy_norm_coordProd_orthant_le`, `weighted_poincare_orthantBall_le`.
  * Section 2, Theorem 2.4 (Equation `(2.13)`):
    `weighted_hardy_inv_coordProd_orthant_le`.
  * Section 2, Theorem 2.5 (Equation `(2.14)`):
    `orthant_hardy_sum_pow_interp_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Private Calculus, Integrability, and Convexity Helpers -/

private lemma hasGradientAt_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv (by simp [map_add, map_smul])

private lemma integrableOn_of_continuousOn_tsupport {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn h Ω)
    (hzero : ∀ x, x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) → h x = 0) :
    IntegrableOn h (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsupp : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
      by_contra fun hnot ↦ hx (hzero x hnot)
  have hc : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · exact hcont.continuousAt (Ω.isOpen.mem_nhds hx)
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hm ↦ hx (φ.tsupport_subset hm)
      have heq : h =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)).isOpen_compl.mem_nhds
          hnot] with y hy
        exact hzero y hy
      exact continuousAt_const.congr heq.symm
  exact (hc.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma continuousOn_invPowSum {n : ℕ} (p : ℝ) :
    ContinuousOn (invPowSum p : EuclideanSpace ℝ (Fin n) → ℝ) (firstOrthant n) := by
  rw [invPowSum_def]
  refine (ContDiffOn.sum (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun i _ ↦ ?_).continuousOn
  intro x hx
  have hxi : 0 < x i := (mem_firstOrthant_iff x).mp hx i
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ y i ^ p) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.rpow_const_of_ne hxi.ne'
  exact (contDiffAt_const.div hpow (Real.rpow_pos_of_pos hxi p).ne').contDiffWithinAt

private lemma invPowSum_pos_of_mem_firstOrthant {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ firstOrthant n) :
    0 < invPowSum p x := by
  rw [invPowSum_eq_sum_rpow_neg p hx]
  let i₀ : Fin n := ⟨0, by omega⟩
  have hi₀ : 0 < x i₀ ^ (-p) := Real.rpow_pos_of_pos ((mem_firstOrthant_iff x).mp hx i₀) (-p)
  exact lt_of_lt_of_le hi₀ (Finset.single_le_sum
    (fun i _ ↦ Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hx i).le (-p))
    (Finset.mem_univ i₀))

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- Pointwise scaled Young inequality: for `1 < p`, `0 < c`, and `0 ≤ G, Z`,
`p * G * Z ^ ((p - 1) / p) ≤ c ^ (1 - p) * G ^ p + (p - 1) * c * Z`. -/
private lemma mul_rpow_le_scaled_young {p c G Z : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hG : 0 ≤ G) (hZ : 0 ≤ Z) :
    p * G * Z ^ ((p - 1) / p) ≤ c ^ (1 - p) * G ^ p + (p - 1) * c * Z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hw1 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hw2 : 0 ≤ (p - 1) / p := div_nonneg hp1 hp0.le
  have hw_sum : 1 / p + (p - 1) / p = 1 := by field_simp; ring
  have hx1 : 0 ≤ c ^ (1 - p) * G ^ p :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hG _)
  have hx2 : 0 ≤ c * Z := mul_nonneg hc.le hZ
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hx1 hx2 hw_sum
  have hlhs1 : (c ^ (1 - p) * G ^ p) ^ (1 / p) = c ^ ((1 - p) / p) * G := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hG _),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hG,
      show (1 - p) * (1 / p) = (1 - p) / p by ring,
      show p * (1 / p) = 1 by field_simp, Real.rpow_one]
  have hlhs2 : (c * Z) ^ ((p - 1) / p) = c ^ ((p - 1) / p) * Z ^ ((p - 1) / p) :=
    Real.mul_rpow hc.le hZ
  have hc_cancel : c ^ ((1 - p) / p) * c ^ ((p - 1) / p) = 1 := by
    rw [← Real.rpow_add hc, show (1 - p) / p + (p - 1) / p = 0 by ring, Real.rpow_zero]
  have hprod : (c ^ (1 - p) * G ^ p) ^ (1 / p) * (c * Z) ^ ((p - 1) / p) =
      G * Z ^ ((p - 1) / p) := by
    rw [hlhs1, hlhs2]
    calc (c ^ ((1 - p) / p) * G) * (c ^ ((p - 1) / p) * Z ^ ((p - 1) / p))
        = (c ^ ((1 - p) / p) * c ^ ((p - 1) / p)) * (G * Z ^ ((p - 1) / p)) := by ring
      _ = G * Z ^ ((p - 1) / p) := by rw [hc_cancel, one_mul]
  rw [hprod] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp0.le
  calc p * G * Z ^ ((p - 1) / p)
      = p * (G * Z ^ ((p - 1) / p)) := by ring
    _ ≤ p * (1 / p * (c ^ (1 - p) * G ^ p) + (p - 1) / p * (c * Z)) := hmul
    _ = c ^ (1 - p) * G ^ p + (p - 1) * c * Z := by field_simp

/-- Weighted `C¹` cutoff `x ↦ coordProd x ^ β * |φ x| ^ p` on `firstOrthant n` (extended by `0`
outside `firstOrthant n`), together with its compact support and gradient formula on `Ω`. -/
private lemma coordProd_rpow_mul_abs_rpow_reg {n : ℕ} {p : ℝ} (hp : 1 < p) (β : ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      @ite ℝ (x ∈ (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))))
        (Classical.propDecidable _) (coordProd x ^ β * |φ x| ^ p) 0
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      ∀ x ∈ Ω, ∇ ψ x =
        (coordProd x ^ β * absRpowDeriv p (φ x)) • ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
          (|φ x| ^ p * (β * coordProd x ^ β)) •
            ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ) := by
  intro ψ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsupp_sub : Function.support ψ ⊆ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    fun x hx ↦ by
      by_contra hnot
      apply hx
      dsimp only [ψ]
      split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
  have hts : tsupport ψ ⊆ Ω :=
    (closure_minimal hsupp_sub (isClosed_tsupport _)).trans φ.tsupport_subset
  have hcomp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hsupp_sub
  have habs_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ |φ y| ^ p) :=
    (contDiff_abs_rpow hp).comp (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
  have hcd : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxf : x ∈ (firstOrthant n : Set (EuclideanSpace ℝ (Fin n)))
    · have heq : ψ =ᶠ[𝓝 x] fun y ↦ coordProd y ^ β * |φ y| ^ p := by
        filter_upwards [(firstOrthant n).isOpen.mem_nhds hxf] with y hy
        dsimp only [ψ]
        split_ifs
        rfl
      have hc1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ coordProd y ^ β) x :=
        (contDiffAt_coordProd_rpow β hxf).of_le (WithTop.coe_le_coe.mpr le_top)
      exact (hc1.mul habs_cd.contDiffAt).congr_of_eventuallyEq heq
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hm ↦ hxf (hΩ (φ.tsupport_subset hm))
      have heq : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)).isOpen_compl.mem_nhds
          hnot] with y hy
        dsimp only [ψ]
        split_ifs <;>
          simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport _ from hy),
            Real.zero_rpow hp0.ne']
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨hcd, hcomp, hts, fun x hxΩ ↦ ?_⟩
  have hxf : x ∈ firstOrthant n := hΩ hxΩ
  have heq : ψ =ᶠ[𝓝 x] fun y ↦ coordProd y ^ β * |φ y| ^ p := by
    filter_upwards [(firstOrthant n).isOpen.mem_nhds hxf] with y hy
    dsimp only [ψ]
    split_ifs
    rfl
  have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ coordProd y ^ β)
      ((β * coordProd x ^ β) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ)) x :=
    hasGradientAt_coordProd_rpow β hxf
  have hφ_diff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    φ.contDiff.contDiffAt.differentiableAt (by simp)
  have hg2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ |φ y| ^ p)
      (absRpowDeriv p (φ x) • ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) x :=
    hasGradientAt_abs_rpow hp hφ_diff.hasGradientAt
  have hg_mul := (hasGradientAt_mul hg1 hg2).congr_of_eventuallyEq heq
  rw [hg_mul.gradient]
  simp [smul_smul]

/-! ### 1. Weighted Orthant Hardy Inequality (Section 2, Eq. (2.1)) -/

private lemma orthantPowerField_apply {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n) :
    (∑ i : Fin n, x i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ)) k = x k ^ (1 - p) := by
  change (EuclideanSpace.proj (𝕜 := ℝ) k)
    (∑ i : Fin n, x i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have hki : k ≠ i := hik.symm
    simp [hki]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma orthantPowerField_contDiffOn_and_trace {n : ℕ} (p : ℝ) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ ∑ i : Fin n, x i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ)
    ContDiffOn ℝ 1 F (firstOrthant n) ∧
      ∀ x ∈ firstOrthant n,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (1 - p) * invPowSum p x := by
  intro F
  have hcd : ContDiffOn ℝ 1 F (firstOrthant n) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    intro x hx
    have hxi : x i ≠ 0 := ((mem_firstOrthant_iff x).mp hx i).ne'
    have hci : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y i ^ (1 - p)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.rpow_const_of_ne hxi).of_le le_top
    exact (hci.smul_const (EuclideanSpace.single i (1 : ℝ))).contDiffWithinAt
  refine ⟨hcd, fun x hx ↦ ?_⟩
  have hd_term (i : Fin n) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ))
      ((((1 - p) * x i ^ (-p)) • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (EuclideanSpace.single i (1 : ℝ))) x := by
    have hxi : x i ≠ 0 := ((mem_firstOrthant_iff x).mp hx i).ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - p)) ((1 - p) * x i ^ (-p)) (x i) := by
      have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hxi (1 - p)).hasDerivAt
      rwa [show 1 - p - 1 = -p by ring] at hd
    exact (hd1.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const
      (EuclideanSpace.single i (1 : ℝ))
  have hdF : HasFDerivAt F
      (∑ i : Fin n, (((1 - p) * x i ^ (-p)) • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (EuclideanSpace.single i (1 : ℝ))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hd_term i
  rw [hdF.fderiv, ContinuousLinearMap.toLinearMap_sum, map_sum, invPowSum_eq_sum_rpow_neg p hx,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
    ((_ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap.smulRight
      (EuclideanSpace.single i (1 : ℝ))) = _
  rw [LinearMap.trace_smulRight]
  simp

private lemma orthantPowerField_norm_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ firstOrthant n) :
    ‖∑ i : Fin n, x i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ)‖ ≤
      invPowSum p x ^ ((p - 1) / p) := by
  let F : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, x i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ)
  have hp0 : 0 < p := by linarith
  have hS_pos : 0 < invPowSum p x := invPowSum_pos_of_mem_firstOrthant hn p hx
  let r : ℝ := 2 * (p - 1) / p
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    rw [one_le_div hp0]
    linarith
  have hnorm_sq : ‖F‖ ^ 2 = ∑ i : Fin n, (x i ^ (-p)) ^ r := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : 0 < x i := (mem_firstOrthant_iff x).mp hx i
    rw [orthantPowerField_apply p x i, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hxi _),
      ← Real.rpow_natCast, ← Real.rpow_mul hxi.le, ← Real.rpow_mul hxi.le]
    congr 1
    dsimp only [r]
    field_simp
    ring
  have hsum_le : ∑ i : Fin n, (x i ^ (-p)) ^ r ≤ invPowSum p x ^ r := by
    have hterm_le (i : Fin n) (_hi : i ∈ Finset.univ) :
        (x i ^ (-p)) ^ r / invPowSum p x ^ r ≤ x i ^ (-p) / invPowSum p x := by
      have hxi : 0 ≤ x i ^ (-p) := Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hx i).le (-p)
      have hdiv_le : x i ^ (-p) / invPowSum p x ≤ 1 := by
        rw [div_le_one hS_pos, invPowSum_eq_sum_rpow_neg p hx]
        exact Finset.single_le_sum
          (fun j _ ↦ Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hx j).le (-p))
          (Finset.mem_univ i)
      rw [← Real.div_rpow hxi hS_pos.le]
      exact Real.rpow_le_self_of_le_one (div_nonneg hxi hS_pos.le) hdiv_le hr1
    have hquot : (∑ i : Fin n, (x i ^ (-p)) ^ r) / invPowSum p x ^ r ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ i : Fin n, (x i ^ (-p)) ^ r / invPowSum p x ^ r
          ≤ ∑ i : Fin n, x i ^ (-p) / invPowSum p x := Finset.sum_le_sum hterm_le
        _ = (∑ i : Fin n, x i ^ (-p)) / invPowSum p x := (Finset.sum_div _ _ _).symm
        _ = invPowSum p x / invPowSum p x := by rw [invPowSum_eq_sum_rpow_neg p hx]
        _ = 1 := div_self hS_pos.ne'
    exact (div_le_one (Real.rpow_pos_of_pos hS_pos r)).mp hquot
  have hsq_le : ‖F‖ ^ 2 ≤ invPowSum p x ^ r := hnorm_sq ▸ hsum_le
  have hsqrt := Real.rpow_le_rpow (sq_nonneg ‖F‖) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (‖F‖ ^ 2) ^ (1 / 2 : ℝ) = ‖F‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg F)]
  have hrhs : (invPowSum p x ^ r) ^ (1 / 2 : ℝ) = invPowSum p x ^ ((p - 1) / p) := by
    rw [← Real.rpow_mul hS_pos.le]
    congr 1
    dsimp only [r]
    ring
  rwa [hlhs, hrhs] at hsqrt

/-- Weighted `L^p` Hardy inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`, `2 < p`,
`0 < p - α - 1`) with homogeneous coordinate-product weight `coordProd x ^ α` and inverse `p`-power
sum potential `invPowSum p x`. -/
theorem weighted_hardy_orthant_le {n : ℕ} (hn : 2 ≤ n) {p α : ℝ} (hp : 2 < p)
    (hpα : 0 < p - α - 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    ((p - α - 1) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          coordProd x ^ α * invPowSum p x * |φ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x ^ α * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let c : ℝ := (p - α - 1) / p
  have hc_pos : 0 < c := div_pos hpα hp0
  let F : E → E := fun x ↦ ∑ i : Fin n, x i ^ (1 - p) • EuclideanSpace.single i (1 : ℝ)
  obtain ⟨hF_cd, hF_tr⟩ := orthantPowerField_contDiffOn_and_trace (n := n) p
  let ψ : E → ℝ := fun x ↦
    @ite ℝ (x ∈ (firstOrthant n : Set E)) (Classical.propDecidable _)
      (coordProd x ^ α * |φ x| ^ p) 0
  obtain ⟨hψ_cd, hψ_comp, hψ_ts, hψ_grad⟩ := coordProd_rpow_mul_abs_rpow_reg hp1 α hΩ φ
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient (μ := volume)
    hψ_cd.contDiffOn hψ_comp hψ_ts (hF_cd.mono hΩ)
  have hinner_pt (x : E) (hxΩ : x ∈ Ω) :
      ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) + ⟪∇ ψ x, F x⟫_ℝ =
        -(p - α - 1) * (coordProd x ^ α * invPowSum p x * |φ x| ^ p) +
          coordProd x ^ α * absRpowDeriv p (φ x) *
            ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ := by
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    have hψx : ψ x = coordProd x ^ α * |φ x| ^ p := by
      dsimp only [ψ]
      split_ifs with h
      · rfl
      · exact absurd hxf h
    have hsum_inner :
        ⟪∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ), F x⟫_ℝ = invPowSum p x := by
      rw [sum_inner, invPowSum_eq_sum_rpow_neg p hxf]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxi : 0 < x i := (mem_firstOrthant_iff x).mp hxf i
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
        orthantPowerField_apply p x i, ← Real.rpow_neg_one (x i), ← Real.rpow_add hxi]
      congr 1; ring
    rw [hψx, hF_tr x hxf, hψ_grad x hxΩ, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hsum_inner]
    ring
  have hint_hardy : IntegrableOn
      (fun x : E ↦ coordProd x ^ α * invPowSum p x * |φ x| ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact (((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul
        ((continuousOn_invPowSum p).mono hΩ)).mul
        ((contDiff_abs_rpow hp1).continuous.comp φ.contDiff.continuous).continuousOn
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_grad : IntegrableOn
      (fun x : E ↦ coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · have hcg : Continuous (fun x : E ↦ ‖∇ (φ : E → ℝ) x‖ ^ p) :=
        (φ.contDiff.continuous_gradient (by simp)).norm.rpow_const fun _ ↦ Or.inr hp0.le
      exact ((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul hcg.continuousOn
    · simp [TauCeti.gradient_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_rhs : IntegrableOn
      (fun x : E ↦ coordProd x ^ α * absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ)
      (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · have hc1 : ContinuousOn (fun x : E ↦ coordProd x ^ α * absRpowDeriv p (φ x)) Ω :=
        ((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul
          ((continuous_absRpowDeriv hp1).comp φ.contDiff.continuous).continuousOn
      have hc2 : ContinuousOn (fun x : E ↦ ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ) Ω :=
        (φ.contDiff.continuous_gradient (by simp)).continuousOn.inner (hF_cd.continuousOn.mono hΩ)
      exact hc1.mul hc2
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_tr : IntegrableOn
      (fun x : E ↦ ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · refine hψ_cd.continuous.continuousOn.mul fun x hxΩ ↦ ?_
      have hdf : ContinuousAt (fderiv ℝ F) x :=
        (hF_cd.contDiffAt ((firstOrthant n).isOpen.mem_nhds (hΩ hxΩ))).continuousAt_fderiv
          one_ne_zero
      have hcomp := (TauCeti.traceCLM ℝ E).continuous.continuousAt.comp hdf
      exact (show ContinuousAt (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ F y : E →ₗ[ℝ] E)) x by
        simpa only [Function.comp_def, TauCeti.traceCLM_apply] using hcomp).continuousWithinAt
    · have hψ0 : ψ x = 0 := by
        dsimp only [ψ]; split_ifs <;>
          simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
      simp [hψ0]
  have hint_in : IntegrableOn (fun x : E ↦ ⟪∇ ψ x, F x⟫_ℝ) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact (hψ_cd.continuous_gradient one_ne_zero).continuousOn.inner (hF_cd.continuousOn.mono hΩ)
    · have hnot : x ∉ tsupport ψ := fun hm ↦
        hx (closure_minimal (fun y hy ↦ by
          by_contra hn'
          apply hy
          dsimp only [ψ]; split_ifs <;>
            simp [image_eq_zero_of_notMem_tsupport hn', Real.zero_rpow hp0.ne'])
          (isClosed_tsupport _) hm)
      simp [TauCeti.gradient_of_notMem_tsupport hnot]
  have hsum_zero : ∫ x in (Ω : Set E),
      (ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) + ⟪∇ ψ x, F x⟫_ℝ) = 0 := by
    rw [integral_add hint_tr hint_in, hibp, neg_add_cancel]
  have hsum_eq : ∫ x in (Ω : Set E),
      (ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) + ⟪∇ ψ x, F x⟫_ℝ) =
      -(p - α - 1) * (∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p) +
        ∫ x in (Ω : Set E),
          coordProd x ^ α * absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ := by
    rw [setIntegral_congr_fun Ω.isOpen.measurableSet hinner_pt,
      integral_add (hint_hardy.const_mul _) hint_rhs, integral_const_mul]
  have hid : (p - α - 1) *
      (∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p) =
      ∫ x in (Ω : Set E),
        coordProd x ^ α * absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ := by
    linarith [hsum_zero, hsum_eq]
  have hpt_bound (x : E) (hxΩ : x ∈ (Ω : Set E)) :
      coordProd x ^ α * absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ ≤
        c ^ (1 - p) * (coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) +
          (p - 1) * c * (coordProd x ^ α * invPowSum p x * |φ x| ^ p) := by
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    have hW : 0 ≤ coordProd x ^ α := Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant hxf).le α
    have hU : 0 ≤ invPowSum p x := invPowSum_nonneg_of_mem_firstOrthant p hxf
    have hcs : absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ ≤
        p * ‖∇ (φ : E → ℝ) x‖ * (invPowSum p x * |φ x| ^ p) ^ ((p - 1) / p) := by
      calc absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ
          ≤ |absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ| := le_abs_self _
        _ = |absRpowDeriv p (φ x)| * |⟪∇ (φ : E → ℝ) x, F x⟫_ℝ| := abs_mul _ _
        _ ≤ (p * |φ x| ^ (p - 1)) * (‖∇ (φ : E → ℝ) x‖ * ‖F x‖) := by
            rw [abs_absRpowDeriv hp1, abs_of_pos hp0]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ (p * |φ x| ^ (p - 1)) *
            (‖∇ (φ : E → ℝ) x‖ * invPowSum p x ^ ((p - 1) / p)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (orthantPowerField_norm_le hn hp hxf) (norm_nonneg _)) ?_
            positivity
        _ = p * ‖∇ (φ : E → ℝ) x‖ * (invPowSum p x * |φ x| ^ p) ^ ((p - 1) / p) := by
            rw [Real.mul_rpow hU (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), show p * ((p - 1) / p) = p - 1 by field_simp]
            ring
    have hyoung := mul_rpow_le_scaled_young hp1 hc_pos (norm_nonneg (∇ (φ : E → ℝ) x))
      (mul_nonneg hU (Real.rpow_nonneg (abs_nonneg (φ x)) p))
    have hmul := mul_le_mul_of_nonneg_left (hcs.trans hyoung) hW
    calc coordProd x ^ α * absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ
        = coordProd x ^ α * (absRpowDeriv p (φ x) * ⟪∇ (φ : E → ℝ) x, F x⟫_ℝ) := by ring
      _ ≤ coordProd x ^ α * (c ^ (1 - p) * ‖∇ (φ : E → ℝ) x‖ ^ p +
            (p - 1) * c * (invPowSum p x * |φ x| ^ p)) := hmul
      _ = c ^ (1 - p) * (coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) +
            (p - 1) * c * (coordProd x ^ α * invPowSum p x * |φ x| ^ p) := by ring
  have hint_bound := setIntegral_mono_on hint_rhs
    ((hint_grad.const_mul (c ^ (1 - p))).add (hint_hardy.const_mul ((p - 1) * c)))
    Ω.isOpen.measurableSet hpt_bound
  rw [Pi.add_def, integral_add (hint_grad.const_mul _) (hint_hardy.const_mul _),
    integral_const_mul, integral_const_mul] at hint_bound
  have hpc : p - α - 1 = p * c := by dsimp only [c]; field_simp
  rw [hpc] at hid
  have hc_ineq : c * (∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p) ≤
      c ^ (1 - p) * (∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) := by
    linarith [hid, hint_bound]
  have hc_mul := mul_le_mul_of_nonneg_left hc_ineq (Real.rpow_nonneg hc_pos.le (p - 1))
  have hlhs_c : c ^ (p - 1) * c = c ^ p := by
    rw [← Real.rpow_add_one hc_pos.ne', show p - 1 + 1 = p by ring]
  have hrhs_c : c ^ (p - 1) * c ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hc_pos, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
  calc c ^ p * ∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p
      = c ^ (p - 1) * (c * ∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p) := by
        rw [← mul_assoc, hlhs_c]
    _ ≤ c ^ (p - 1) *
          (c ^ (1 - p) * ∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) := hc_mul
    _ = ∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p := by
        rw [← mul_assoc, hrhs_c, one_mul]

/-! ### 2. Weighted Hardy–Sobolev Interpolation Inequality -/

/-- Weighted geometric–arithmetic interpolation of set integrals: for nonnegative integrable
functions `f₁, f₂, f` on `S` satisfying `f x ≤ f₁ x ^ w₁ * f₂ x ^ w₂` on `S` with `0 < w₁`,
`0 < w₂`, and `w₁ + w₂ = 1`, we have `∫_S f ≤ (∫_S f₁) ^ w₁ * (∫_S f₂) ^ w₂`. -/
private lemma setIntegral_le_rpow_mul_rpow {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} (hS : MeasurableSet S) {f₁ f₂ f : E → ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    (hf₁_int : IntegrableOn f₁ S μ) (hf₂_int : IntegrableOn f₂ S μ) (hf_int : IntegrableOn f S μ)
    (hf₁_nn : ∀ x ∈ S, 0 ≤ f₁ x) (hf₂_nn : ∀ x ∈ S, 0 ≤ f₂ x) (hf_nn : ∀ x ∈ S, 0 ≤ f x)
    (hpt : ∀ x ∈ S, f x ≤ f₁ x ^ w₁ * f₂ x ^ w₂) :
    ∫ x in S, f x ∂μ ≤ (∫ x in S, f₁ x ∂μ) ^ w₁ * (∫ x in S, f₂ x ∂μ) ^ w₂ := by
  let A : ℝ := ∫ x in S, f₁ x ∂μ
  let B : ℝ := ∫ x in S, f₂ x ∂μ
  have hA_nn : 0 ≤ A := setIntegral_nonneg hS hf₁_nn
  have hB_nn : 0 ≤ B := setIntegral_nonneg hS hf₂_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hf₁_ae0 : f₁ =ᶠ[ae (μ.restrict S)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hS).mpr (.of_forall hf₁_nn)) hf₁_int).mp hA0.symm
    have hf_ae0 : f =ᶠ[ae (μ.restrict S)] 0 := by
      filter_upwards [hf₁_ae0, (ae_restrict_iff' hS).mpr (.of_forall hf_nn),
        (ae_restrict_iff' hS).mpr (.of_forall hpt)] with x hx1 hx_nn hx_le
      apply le_antisymm _ hx_nn
      calc f x ≤ f₁ x ^ w₁ * f₂ x ^ w₂ := hx_le
        _ = 0 := by simp [hx1, Real.zero_rpow hw₁.ne']
    rw [integral_congr_ae hf_ae0]
    simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg (Real.rpow_nonneg hA_nn w₁) (Real.rpow_nonneg hB_nn w₂)
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hf₂_ae0 : f₂ =ᶠ[ae (μ.restrict S)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_iff' hS).mpr (.of_forall hf₂_nn)) hf₂_int).mp hB0.symm
      have hf_ae0 : f =ᶠ[ae (μ.restrict S)] 0 := by
        filter_upwards [hf₂_ae0, (ae_restrict_iff' hS).mpr (.of_forall hf_nn),
          (ae_restrict_iff' hS).mpr (.of_forall hpt)] with x hx2 hx_nn hx_le
        apply le_antisymm _ hx_nn
        calc f x ≤ f₁ x ^ w₁ * f₂ x ^ w₂ := hx_le
          _ = 0 := by simp [hx2, Real.zero_rpow hw₂.ne']
      rw [integral_congr_ae hf_ae0]
      simp only [Pi.zero_apply, integral_zero]
      exact mul_nonneg (Real.rpow_nonneg hA_nn w₁) (Real.rpow_nonneg hB_nn w₂)
    · let g₁ : E → ℝ := fun x ↦ w₁ * (f₁ x / A)
      let g₂ : E → ℝ := fun x ↦ w₂ * (f₂ x / B)
      have hg₁ : IntegrableOn g₁ S μ := (hf₁_int.div_const A).const_mul w₁
      have hg₂ : IntegrableOn g₂ S μ := (hf₂_int.div_const B).const_mul w₂
      have hnorm_pt (x : E) (hx : x ∈ S) :
          f x / (A ^ w₁ * B ^ w₂) ≤ g₁ x + g₂ x := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
          (div_nonneg (hf₁_nn x hx) hA_pos.le) (div_nonneg (hf₂_nn x hx) hB_pos.le) hw
        rw [Real.div_rpow (hf₁_nn x hx) hA_pos.le, Real.div_rpow (hf₂_nn x hx) hB_pos.le,
          div_mul_div_comm] at hgm
        exact (div_le_div_of_nonneg_right (hpt x hx) (by positivity)).trans hgm
      have hint := setIntegral_mono_on (hf_int.div_const _)
        (show IntegrableOn (fun x ↦ g₁ x + g₂ x) S μ from hg₁.add hg₂) hS hnorm_pt
      rw [integral_div, integral_add hg₁ hg₂] at hint
      dsimp only [g₁, g₂] at hint
      rw [integral_const_mul, integral_const_mul, integral_div, integral_div] at hint
      change (∫ x in S, f x ∂μ) / (A ^ w₁ * B ^ w₂) ≤ w₁ * (A / A) + w₂ * (B / B) at hint
      rw [div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, hw] at hint
      exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hA_pos w₁)
        (Real.rpow_pos_of_pos hB_pos w₂))).mp hint

/-- Weighted Hardy–Sobolev interpolation inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`,
`2 < p < n * (1 + α)`, `0 ≤ α < p - 1`, `0 ≤ s ≤ p`), interpolating between the sharp
Cabré–Ros-Oton homogeneous-weight Sobolev inequality (`s = 0`) and the weighted orthant Hardy
inequality (`s = p`). -/
theorem weighted_hardy_sobolev_orthant_le {n : ℕ} (hn : 2 ≤ n) {p α s : ℝ} (hp : 2 < p)
    (hpD : p < (n : ℝ) * (1 + α)) (hα0 : 0 ≤ α) (hαp : α < p - 1)
    (hs0 : 0 ≤ s) (hsp : s ≤ p) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    (((p - α - 1) / p) ^
          (s * ((n : ℝ) * (1 + α) - p) / (p * ((n : ℝ) * (1 + α) - s))) *
        orthantHomogSobolevConst n α p ^
          ((n : ℝ) * (1 + α) * (p - s) / (p * ((n : ℝ) * (1 + α) - s)))) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x ^ α * invPowSum p x ^ (s / p) *
          |φ x| ^ monomialInterpExp ((n : ℝ) * (1 + α)) p s) ^
        (1 / monomialInterpExp ((n : ℝ) * (1 + α)) p s) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x ^ α * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) ^ (1 / p) := by
  let D : ℝ := (n : ℝ) * (1 + α)
  let pStar : ℝ := monomialInterpExp D p s
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by omega
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpα : 0 < p - α - 1 := by linarith
  have hD_pos : 0 < D := hp0.trans hpD
  have hDp : 0 < D - p := sub_pos.mpr hpD
  have hsD : s < D := hsp.trans_lt hpD
  have hDs : 0 < D - s := sub_pos.mpr hsD
  have hpStar_pos : 0 < pStar := monomialInterpExp_pos hp0 hpD hsD
  let H : ℝ := (p - α - 1) / p
  let S : ℝ := orthantHomogSobolevConst n α p
  have hH_pos : 0 < H := div_pos hpα hp0
  have hS_pos : 0 < S := orthantHomogSobolevConst_pos hn1 hα0 hp1 hpD
  let p0 : ℝ := monomialConjugate D p
  have hp0_pos : 0 < p0 := monomialConjugate_pos hp0 hpD
  -- Monomial Sobolev endpoint (`s = 0`)
  let A : Fin n → ℝ := fun _ ↦ α
  have hA : ∀ i, 0 ≤ A i := fun _ ↦ hα0
  have hΩ_mon : Ω ≤ monomialDomain A := fun x hxΩ ↦
    (mem_monomialDomain_iff).mpr fun i _ ↦ (mem_firstOrthant_iff x).mp (hΩ hxΩ) i
  have hmw_eq (x : E) (hxΩ : x ∈ Ω) : monomialWeight A x = coordProd x ^ α := by
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    rw [monomialWeight_apply, coordProd_apply,
      finset_prod_rpow_nonneg _ _ fun i _ ↦ ((mem_firstOrthant_iff x).mp hxf i).le]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [A]; rw [abs_of_pos ((mem_firstOrthant_iff x).mp hxf i)]
  have hsob_raw := cabre_ros_oton_sobolev_subdomain hn1 hA hp1
    (by rw [monomialDim_const]; exact hpD) hΩ_mon φ
  dsimp only at hsob_raw
  have hsob : S * (∫ x in (Ω : Set E), coordProd x ^ α * |φ x| ^ p0) ^ (1 / p0) ≤
      (∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) ^ (1 / p) := by
    have heq1 : (∫ x in (Ω : Set E),
          monomialWeight A x * |φ x| ^ monomialConjugate (monomialDim A) p) =
        ∫ x in (Ω : Set E), coordProd x ^ α * |φ x| ^ p0 := by
      rw [monomialDim_const]
      exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hmw_eq x hx]
    have heq2 : (∫ x in (Ω : Set E), monomialWeight A x * ‖∇ (φ : E → ℝ) x‖ ^ p) =
        ∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hmw_eq x hx]
    rw [heq1, heq2, monomialDim_const, ← orthantHomogSobolevConst_def] at hsob_raw
    exact hsob_raw
  -- Weighted Hardy endpoint (`s = p`)
  have hhardy_raw := weighted_hardy_orthant_le hn hp hpα hΩ φ
  have hIH_nn : 0 ≤ ∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le α)
        (invPowSum_nonneg_of_mem_firstOrthant p (hΩ hx))) (Real.rpow_nonneg (abs_nonneg _) p)
  have hIG_nn : 0 ≤ ∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le α)
        (Real.rpow_nonneg (norm_nonneg _) p)
  have hhardy : H * (∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p) ^ (1 / p) ≤
      (∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) ^ (1 / p) := by
    have hr := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hH_pos.le p) hIH_nn)
      hhardy_raw (by positivity : 0 ≤ 1 / p)
    rwa [Real.mul_rpow (Real.rpow_nonneg hH_pos.le p) hIH_nn, ← Real.rpow_mul hH_pos.le,
      show p * (1 / p) = 1 by field_simp, Real.rpow_one] at hr
  -- Case split on `s = 0`, `s = p`, and `0 < s < p`
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hpStar_eq : pStar = p0 := monomialInterpExp_zero D p
    have he1 : (0 : ℝ) * (D - p) / (p * (D - 0)) = 0 := by ring
    have he2 : D * (p - 0) / (p * (D - 0)) = 1 := by
      have hpD_ne : p * D ≠ 0 := mul_ne_zero hp0.ne' hD_pos.ne'
      rw [sub_zero, sub_zero, mul_comm D p]
      exact div_self hpD_ne
    have hint_eq : (∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x ^ ((0 : ℝ) / p) *
        |φ x| ^ pStar) = ∫ x in (Ω : Set E), coordProd x ^ α * |φ x| ^ p0 := by
      rw [hpStar_eq]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [zero_div, Real.rpow_zero, mul_one]
    rw [he1, he2, Real.rpow_zero, Real.rpow_one, one_mul, hint_eq,
      show monomialInterpExp ((n : ℝ) * (1 + α)) p 0 = pStar from rfl, hpStar_eq]
    exact hsob
  · rcases eq_or_lt_of_le hsp with hsp_eq | hs_lt_p
    · have hpStar_eq : pStar = p := by
        dsimp only [pStar]
        rw [hsp_eq]
        exact monomialInterpExp_self hpD.ne'
      have he1 : s * (D - p) / (p * (D - s)) = 1 := by
        rw [hsp_eq]
        exact div_self (mul_ne_zero hp0.ne' hDp.ne')
      have he2 : D * (p - s) / (p * (D - s)) = 0 := by rw [hsp_eq]; simp
      have hint_eq : (∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x ^ (s / p) *
          |φ x| ^ pStar) = ∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p := by
        simp_rw [hsp_eq, hpStar_eq, div_self hp0.ne', Real.rpow_one]
      rw [he1, he2, Real.rpow_one, Real.rpow_zero, mul_one, hint_eq,
        show monomialInterpExp ((n : ℝ) * (1 + α)) p s = pStar from rfl, hpStar_eq]
      exact hhardy
    · -- Strict interior `0 < s < p`: Hölder interpolation
      let w₁ : ℝ := s / p
      let w₂ : ℝ := (p - s) / p
      have hw₁_pos : 0 < w₁ := div_pos hs_pos hp0
      have hw₂_pos : 0 < w₂ := div_pos (sub_pos.mpr hs_lt_p) hp0
      have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp; ring
      let f₁ : E → ℝ := fun x ↦ coordProd x ^ α * invPowSum p x * |φ x| ^ p
      let f₂ : E → ℝ := fun x ↦ coordProd x ^ α * |φ x| ^ p0
      let f : E → ℝ := fun x ↦ coordProd x ^ α * invPowSum p x ^ (s / p) * |φ x| ^ pStar
      have hf₁_int : IntegrableOn f₁ (Ω : Set E) := by
        refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
        · exact (((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul
            ((continuousOn_invPowSum p).mono hΩ)).mul
            ((contDiff_abs_rpow hp1).continuous.comp φ.contDiff.continuous).continuousOn
        · dsimp only [f₁]; simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
      have hf₂_int : IntegrableOn f₂ (Ω : Set E) := by
        refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
        · have hc : Continuous (fun x : E ↦ |φ x| ^ p0) :=
            φ.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0_pos.le
          exact ((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul hc.continuousOn
        · dsimp only [f₂]; simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0_pos.ne']
      have hf_int : IntegrableOn f (Ω : Set E) := by
        refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
        · have hc_inv : ContinuousOn (fun x : E ↦ invPowSum p x ^ (s / p)) Ω :=
            ((continuousOn_invPowSum p).mono hΩ).rpow_const fun _ _ ↦ Or.inr hw₁_pos.le
          have hc_phi : Continuous (fun x : E ↦ |φ x| ^ pStar) :=
            φ.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hpStar_pos.le
          exact (((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul hc_inv).mul
            hc_phi.continuousOn
        · dsimp only [f]; simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hpStar_pos.ne']
      have hf₁_nn (x : E) (hx : x ∈ (Ω : Set E)) : 0 ≤ f₁ x :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le α)
          (invPowSum_nonneg_of_mem_firstOrthant p (hΩ hx))) (Real.rpow_nonneg (abs_nonneg _) p)
      have hf₂_nn (x : E) (hx : x ∈ (Ω : Set E)) : 0 ≤ f₂ x :=
        mul_nonneg (Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le α)
          (Real.rpow_nonneg (abs_nonneg _) p0)
      have hf_nn (x : E) (hx : x ∈ (Ω : Set E)) : 0 ≤ f x :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le α)
          (Real.rpow_nonneg (invPowSum_nonneg_of_mem_firstOrthant p (hΩ hx)) _))
          (Real.rpow_nonneg (abs_nonneg _) pStar)
      have hpt_eq (x : E) (hx : x ∈ (Ω : Set E)) : f x ≤ f₁ x ^ w₁ * f₂ x ^ w₂ := by
        apply le_of_eq
        have hxf : x ∈ firstOrthant n := hΩ hx
        have hW : 0 < coordProd x ^ α :=
          Real.rpow_pos_of_pos (coordProd_pos_of_mem_firstOrthant hxf) α
        have hU : 0 ≤ invPowSum p x := invPowSum_nonneg_of_mem_firstOrthant p hxf
        dsimp only [f, f₁, f₂]
        rw [Real.mul_rpow (mul_nonneg hW.le hU) (Real.rpow_nonneg (abs_nonneg _) p),
          Real.mul_rpow hW.le hU,
          Real.mul_rpow hW.le (Real.rpow_nonneg (abs_nonneg _) p0),
          ← Real.rpow_mul (abs_nonneg (φ x)), ← Real.rpow_mul (abs_nonneg (φ x))]
        have hexp_phi : |φ x| ^ pStar = |φ x| ^ (p * w₁) * |φ x| ^ (p0 * w₂) := by
          have hexp_sum : p * w₁ + p0 * w₂ = pStar := by
            dsimp only [w₁, w₂, p0, pStar]
            rw [monomialConjugate_def, monomialInterpExp_def]
            have hp_ne : p ≠ 0 := hp0.ne'
            have hDp_ne : D - p ≠ 0 := hDp.ne'
            field_simp
            ring
          rcases eq_or_lt_of_le (abs_nonneg (φ x)) with h0 | hpos
          · have h1 : p * w₁ ≠ 0 := mul_ne_zero hp0.ne' hw₁_pos.ne'
            rw [← h0, Real.zero_rpow hpStar_pos.ne', Real.zero_rpow h1, zero_mul]
          · rw [← Real.rpow_add hpos, hexp_sum]
        have hW_comb : (coordProd x ^ α) ^ w₁ * (coordProd x ^ α) ^ w₂ = coordProd x ^ α := by
          rw [← Real.rpow_add hW, hw_sum, Real.rpow_one]
        rw [hexp_phi]
        calc coordProd x ^ α * invPowSum p x ^ (s / p) * (|φ x| ^ (p * w₁) * |φ x| ^ (p0 * w₂))
            = ((coordProd x ^ α) ^ w₁ * (coordProd x ^ α) ^ w₂) * invPowSum p x ^ w₁ *
                (|φ x| ^ (p * w₁) * |φ x| ^ (p0 * w₂)) := by rw [hW_comb]
          _ = (coordProd x ^ α) ^ w₁ * invPowSum p x ^ w₁ * |φ x| ^ (p * w₁) *
                ((coordProd x ^ α) ^ w₂ * |φ x| ^ (p0 * w₂)) := by ring
      have hholder := setIntegral_le_rpow_mul_rpow Ω.isOpen.measurableSet hw₁_pos hw₂_pos hw_sum
        hf₁_int hf₂_int hf_int hf₁_nn hf₂_nn hf_nn hpt_eq
      have hIS_nn : 0 ≤ ∫ x in (Ω : Set E), f₂ x := setIntegral_nonneg Ω.isOpen.measurableSet hf₂_nn
      have hI_nn : 0 ≤ ∫ x in (Ω : Set E), f x := setIntegral_nonneg Ω.isOpen.measurableSet hf_nn
      let θ₁ : ℝ := s * (D - p) / (p * (D - s))
      let θ₂ : ℝ := D * (p - s) / (p * (D - s))
      have hθ₁_nn : 0 ≤ θ₁ := by dsimp only [θ₁]; positivity
      have hθ₂_nn : 0 ≤ θ₂ := by
        dsimp only [θ₂]
        exact div_nonneg (mul_nonneg hD_pos.le (sub_pos.mpr hs_lt_p).le) (by positivity)
      have hθ_sum : θ₁ + θ₂ = 1 := by
        dsimp only [θ₁, θ₂]
        have hden : p * (D - s) ≠ 0 := mul_ne_zero hp0.ne' hDs.ne'
        field_simp
        ring
      have hrpow_I := Real.rpow_le_rpow hI_nn hholder (by positivity : 0 ≤ 1 / pStar)
      rw [Real.mul_rpow (Real.rpow_nonneg hIH_nn w₁) (Real.rpow_nonneg hIS_nn w₂),
        ← Real.rpow_mul hIH_nn, ← Real.rpow_mul hIS_nn] at hrpow_I
      have hexp1 : w₁ * (1 / pStar) = (1 / p) * θ₁ := by
        dsimp only [w₁, θ₁, pStar]
        rw [monomialInterpExp_def]
        have hp_ne : p ≠ 0 := hp0.ne'
        have hDp_ne : D - p ≠ 0 := hDp.ne'
        have hDs_ne : D - s ≠ 0 := hDs.ne'
        field_simp
      have hexp2 : w₂ * (1 / pStar) = (1 / p0) * θ₂ := by
        dsimp only [w₂, θ₂, p0, pStar]
        rw [monomialConjugate_def, monomialInterpExp_def]
        have hp_ne : p ≠ 0 := hp0.ne'
        have hD_ne : D ≠ 0 := hD_pos.ne'
        have hDp_ne : D - p ≠ 0 := hDp.ne'
        have hDs_ne : D - s ≠ 0 := hDs.ne'
        field_simp
      rw [hexp1, hexp2, Real.rpow_mul hIH_nn, Real.rpow_mul hIS_nn] at hrpow_I
      have hb1 : H ^ θ₁ * ((∫ x in (Ω : Set E), f₁ x) ^ (1 / p)) ^ θ₁ ≤
          ((∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) ^ (1 / p)) ^ θ₁ := by
        rw [← Real.mul_rpow hH_pos.le (Real.rpow_nonneg hIH_nn _)]
        exact Real.rpow_le_rpow (mul_nonneg hH_pos.le (Real.rpow_nonneg hIH_nn _)) hhardy hθ₁_nn
      have hb2 : S ^ θ₂ * ((∫ x in (Ω : Set E), f₂ x) ^ (1 / p0)) ^ θ₂ ≤
          ((∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) ^ (1 / p)) ^ θ₂ := by
        rw [← Real.mul_rpow hS_pos.le (Real.rpow_nonneg hIS_nn _)]
        exact Real.rpow_le_rpow (mul_nonneg hS_pos.le (Real.rpow_nonneg hIS_nn _)) hsob hθ₂_nn
      let G_norm : ℝ := (∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p) ^ (1 / p)
      have hG_nn : 0 ≤ G_norm := Real.rpow_nonneg hIG_nn _
      calc (H ^ θ₁ * S ^ θ₂) * (∫ x in (Ω : Set E), f x) ^ (1 / pStar)
          ≤ (H ^ θ₁ * S ^ θ₂) *
              (((∫ x in (Ω : Set E), f₁ x) ^ (1 / p)) ^ θ₁ *
                ((∫ x in (Ω : Set E), f₂ x) ^ (1 / p0)) ^ θ₂) :=
            mul_le_mul_of_nonneg_left hrpow_I (by positivity)
        _ = (H ^ θ₁ * ((∫ x in (Ω : Set E), f₁ x) ^ (1 / p)) ^ θ₁) *
              (S ^ θ₂ * ((∫ x in (Ω : Set E), f₂ x) ^ (1 / p0)) ^ θ₂) := by ring
        _ ≤ G_norm ^ θ₁ * G_norm ^ θ₂ :=
            mul_le_mul hb1 hb2 (by positivity) (Real.rpow_nonneg hG_nn θ₁)
        _ = G_norm := by
            rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
            · have h1 : θ₁ + θ₂ ≠ 0 := by rw [hθ_sum]; exact one_ne_zero
              have hne : θ₁ ≠ 0 ∨ θ₂ ≠ 0 := by
                by_contra hall
                push Not at hall
                exact h1 (by simp [hall.1, hall.2])
              rcases hne with hne1 | hne2
              · simp [← hG0, Real.zero_rpow hne1]
              · simp [← hG0, Real.zero_rpow hne2]
            · rw [← Real.rpow_add hG_pos, hθ_sum, Real.rpow_one]

/-! ### 3. Coordinate-Product Weighted Hardy Inequality via AM–GM (Section 2, Eq. (2.7)) -/

/-- Weighted `L^p` Hardy inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`, `2 < p`,
`0 < p - α - 1`) with potential `coordProd x ^ (α - p / n)` obtained by combining the inverse-power
sum orthant Hardy inequality with the arithmetic–geometric mean inequality. -/
theorem weighted_hardy_coordProd_orthant_le {n : ℕ} (hn : 2 ≤ n) {p α : ℝ} (hp : 2 < p)
    (hpα : 0 < p - α - 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    (n : ℝ) * ((p - α - 1) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          coordProd x ^ (α - p / (n : ℝ)) * |φ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x ^ α * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hamgm_pt (x : E) (hxΩ : x ∈ (Ω : Set E)) :
      (n : ℝ) * (coordProd x ^ (α - p / (n : ℝ)) * |φ x| ^ p) ≤
        coordProd x ^ α * invPowSum p x * |φ x| ^ p := by
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    have hcp_pos : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hxf
    have hw_nn : ∀ _ ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _ ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn_pos.ne']
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i ^ (-p) :=
      fun i _ ↦ Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hxf i).le (-p)
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (n : ℝ))
      (fun i ↦ x i ^ (-p)) hw_nn hw_sum hz_nn
    have hlhs : ∏ i : Fin n, (x i ^ (-p)) ^ (1 / (n : ℝ)) = coordProd x ^ (-p / (n : ℝ)) := by
      have hterm : ∀ i : Fin n, (x i ^ (-p)) ^ (1 / (n : ℝ)) = x i ^ (-p / (n : ℝ)) := fun i ↦ by
        rw [← Real.rpow_mul ((mem_firstOrthant_iff x).mp hxf i).le]
        congr 1; ring
      simp_rw [hterm]
      rw [coordProd_apply,
        finset_prod_rpow_nonneg _ _ fun i _ ↦ ((mem_firstOrthant_iff x).mp hxf i).le]
    have hrhs : ∑ i : Fin n, 1 / (n : ℝ) * x i ^ (-p) = 1 / (n : ℝ) * invPowSum p x := by
      rw [← Finset.mul_sum, invPowSum_eq_sum_rpow_neg p hxf]
    rw [hlhs, hrhs] at hgm
    have hmul_n : (n : ℝ) * coordProd x ^ (-p / (n : ℝ)) ≤ invPowSum p x := by
      have h := mul_le_mul_of_nonneg_left hgm hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h
    have hcp_comb : coordProd x ^ α * coordProd x ^ (-p / (n : ℝ)) =
        coordProd x ^ (α - p / (n : ℝ)) := by
      rw [← Real.rpow_add hcp_pos]
      congr 1; ring
    have hmul_w := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul_n (Real.rpow_nonneg hcp_pos.le α))
      (Real.rpow_nonneg (abs_nonneg (φ x)) p)
    calc (n : ℝ) * (coordProd x ^ (α - p / (n : ℝ)) * |φ x| ^ p)
        = coordProd x ^ α * ((n : ℝ) * coordProd x ^ (-p / (n : ℝ))) * |φ x| ^ p := by
          rw [← hcp_comb]; ring
      _ ≤ coordProd x ^ α * invPowSum p x * |φ x| ^ p := hmul_w
  have hint_lhs : IntegrableOn
      (fun x : E ↦ coordProd x ^ (α - p / (n : ℝ)) * |φ x| ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact ((contDiffOn_coordProd_rpow (α - p / (n : ℝ))).continuousOn.mono hΩ).mul
        ((contDiff_abs_rpow hp1).continuous.comp φ.contDiff.continuous).continuousOn
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_rhs : IntegrableOn
      (fun x : E ↦ coordProd x ^ α * invPowSum p x * |φ x| ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact (((contDiffOn_coordProd_rpow α).continuousOn.mono hΩ).mul
        ((continuousOn_invPowSum p).mono hΩ)).mul
        ((contDiff_abs_rpow hp1).continuous.comp φ.contDiff.continuous).continuousOn
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_le := setIntegral_mono_on (hint_lhs.const_mul (n : ℝ)) hint_rhs
    Ω.isOpen.measurableSet hamgm_pt
  rw [integral_const_mul] at hint_le
  have hc_nn : 0 ≤ ((p - α - 1) / p) ^ p :=
    Real.rpow_nonneg (div_pos hpα hp0).le p
  calc (n : ℝ) * ((p - α - 1) / p) ^ p *
          ∫ x in (Ω : Set E), coordProd x ^ (α - p / (n : ℝ)) * |φ x| ^ p
      = ((p - α - 1) / p) ^ p *
          ((n : ℝ) * ∫ x in (Ω : Set E), coordProd x ^ (α - p / (n : ℝ)) * |φ x| ^ p) := by ring
    _ ≤ ((p - α - 1) / p) ^ p *
          ∫ x in (Ω : Set E), coordProd x ^ α * invPowSum p x * |φ x| ^ p :=
        mul_le_mul_of_nonneg_left hint_le hc_nn
    _ ≤ ∫ x in (Ω : Set E), coordProd x ^ α * ‖∇ (φ : E → ℝ) x‖ ^ p :=
        weighted_hardy_orthant_le hn hp hpα hΩ φ

/-! ### 4. Radial Coordinate-Product Hardy and Poincaré Inequalities -/

/-- Unified radial divergence inequality for `V(x) = (σ * coordProd x ^ γ) • x` on
`Ω ≤ firstOrthant n` when `|σ| = 1` and `0 < σ * n * (1 + γ)`. -/
private lemma weighted_hardy_radial_coordProd_rpow_le {n : ℕ} {p σ γ : ℝ} (hp : 1 < p)
    (hσ : |σ| = 1) (hc_num : 0 < σ * (n : ℝ) * (1 + γ))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    (σ * (n : ℝ) * (1 + γ) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), coordProd x ^ γ * |φ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  let c : ℝ := σ * (n : ℝ) * (1 + γ) / p
  have hc_pos : 0 < c := div_pos hc_num hp0
  let χ : E → ℝ := fun x ↦ σ * coordProd x ^ γ
  let V : E → E := fun x ↦ χ x • x
  have hχ_cd : ContDiffOn ℝ 1 χ (firstOrthant n) :=
    ((contDiffOn_coordProd_rpow γ).of_le (WithTop.coe_le_coe.mpr le_top)).const_smul σ
  have hV_cd : ContDiffOn ℝ 1 V (firstOrthant n) := hχ_cd.smul contDiffOn_id
  have hV_tr (x : E) (hxf : x ∈ firstOrthant n) :
      LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
        σ * (n : ℝ) * (1 + γ) * coordProd x ^ γ := by
    have hd_cp : DifferentiableAt ℝ (fun y : E ↦ coordProd y ^ γ) x :=
      (contDiffAt_coordProd_rpow γ hxf).differentiableAt (by simp)
    have hdχ : DifferentiableAt ℝ χ x := hd_cp.const_mul σ
    have hV_id : V = fun y ↦ χ y • id y := rfl
    rw [hV_id, TauCeti.trace_fderiv_smul hdχ (differentiableAt_id (𝕜 := ℝ)), fderiv_id, id_eq]
    change χ x * LinearMap.trace ℝ E LinearMap.id + fderiv ℝ χ x x = _
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
    have hfχ : fderiv ℝ χ x x = σ * (γ * coordProd x ^ γ) * (n : ℝ) := by
      have hgχ : HasGradientAt χ
          (σ • ((γ * coordProd x ^ γ) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i (1 : ℝ)))
          x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_smul]
        exact (hasGradientAt_coordProd_rpow γ hxf).hasFDerivAt.const_smul σ
      rw [← inner_gradient_left, hgχ.gradient, real_inner_smul_left, real_inner_smul_left,
        sum_inner]
      have hsum : ∑ i : Fin n, ⟪(x i)⁻¹ • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = (n : ℝ) := by
        calc ∑ i : Fin n, ⟪(x i)⁻¹ • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ
            = ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hxi : x i ≠ 0 := ((mem_firstOrthant_iff x).mp hxf i).ne'
              rw [real_inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
                one_mul, inv_mul_cancel₀ hxi]
          _ = (n : ℝ) := by simp
      rw [hsum]; ring
    dsimp only [χ]
    rw [hfχ]; ring
  have hV_norm (x : E) (hxf : x ∈ firstOrthant n) : ‖V x‖ = coordProd x ^ γ * ‖x‖ := by
    have hcp : 0 < coordProd x ^ γ := Real.rpow_pos_of_pos (coordProd_pos_of_mem_firstOrthant hxf) γ
    dsimp only [V, χ]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hcp]
  let ψ : E → ℝ := fun x ↦ |φ x| ^ p
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (contDiff_abs_rpow hp).comp (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
  have hψ_supp : Function.support ψ ⊆ tsupport (φ : E → ℝ) := fun x hx ↦ by
    by_contra hnot
    exact hx (by
      dsimp only [ψ]
      simp [image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne'])
  have hψ_comp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hψ_supp
  have hψ_ts : tsupport ψ ⊆ Ω :=
    (closure_minimal hψ_supp (isClosed_tsupport _)).trans φ.tsupport_subset
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient (μ := volume)
    hψ_cd.contDiffOn hψ_comp hψ_ts (hV_cd.mono hΩ)
  have hint_lhs : IntegrableOn (fun x : E ↦ coordProd x ^ γ * |φ x| ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact ((contDiffOn_coordProd_rpow γ).continuousOn.mono hΩ).mul hψ_cd.continuous.continuousOn
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_grad : IntegrableOn
      (fun x : E ↦ ‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : E → ℝ) x‖ ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · have hcn : Continuous (fun x : E ↦ ‖x‖ ^ p) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le
      have hcg : Continuous (fun x : E ↦ ‖∇ (φ : E → ℝ) x‖ ^ p) :=
        (φ.contDiff.continuous_gradient (by simp)).norm.rpow_const fun _ ↦ Or.inr hp0.le
      exact (hcn.continuousOn.mul ((contDiffOn_coordProd_rpow γ).continuousOn.mono hΩ)).mul
        hcg.continuousOn
    · simp [TauCeti.gradient_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_in : IntegrableOn (fun x : E ↦ -⟪∇ ψ x, V x⟫_ℝ) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact ((hψ_cd.continuous_gradient one_ne_zero).continuousOn.inner
        (hV_cd.continuousOn.mono hΩ)).neg
    · have hnot : x ∉ tsupport ψ :=
        fun hm ↦ hx (closure_minimal hψ_supp (isClosed_tsupport _) hm)
      simp [TauCeti.gradient_of_notMem_tsupport hnot]
  have hid : (p * c) * (∫ x in (Ω : Set E), coordProd x ^ γ * |φ x| ^ p) =
      ∫ x in (Ω : Set E), -⟪∇ ψ x, V x⟫_ℝ := by
    have hlhs_eq : ∫ x in (Ω : Set E), ψ x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
        (p * c) * ∫ x in (Ω : Set E), coordProd x ^ γ * |φ x| ^ p := by
      have hcongr : ∫ x in (Ω : Set E), ψ x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
          ∫ x in (Ω : Set E), (p * c) * (coordProd x ^ γ * |φ x| ^ p) := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hxΩ ↦ ?_
        rw [hV_tr x (hΩ hxΩ)]
        dsimp only [ψ, c]
        have hp_ne : p ≠ 0 := hp0.ne'
        field_simp
      rw [hcongr, integral_const_mul]
    have hrhs_eq : -∫ x in (Ω : Set E), ⟪∇ ψ x, V x⟫_ℝ = ∫ x in (Ω : Set E), -⟪∇ ψ x, V x⟫_ℝ :=
      (MeasureTheory.integral_neg fun x ↦ ⟪∇ ψ x, V x⟫_ℝ).symm
    linarith [hibp, hlhs_eq, hrhs_eq]
  have hpt_bound (x : E) (hxΩ : x ∈ (Ω : Set E)) :
      -⟪∇ ψ x, V x⟫_ℝ ≤
        c ^ (1 - p) * (‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : E → ℝ) x‖ ^ p) +
          (p - 1) * c * (coordProd x ^ γ * |φ x| ^ p) := by
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    have hW : 0 ≤ coordProd x ^ γ := Real.rpow_nonneg (coordProd_pos_of_mem_firstOrthant hxf).le γ
    have hφ_diff : DifferentiableAt ℝ (φ : E → ℝ) x :=
      φ.contDiff.contDiffAt.differentiableAt (by simp)
    have hgrad_ψ : ∇ ψ x = absRpowDeriv p (φ x) • ∇ (φ : E → ℝ) x := gradient_abs_rpow hp hφ_diff
    have hcs : -⟪∇ ψ x, V x⟫_ℝ ≤
        coordProd x ^ γ * (p * (‖x‖ * ‖∇ (φ : E → ℝ) x‖) * (|φ x| ^ p) ^ ((p - 1) / p)) := by
      calc -⟪∇ ψ x, V x⟫_ℝ
          ≤ |(-⟪∇ ψ x, V x⟫_ℝ)| := le_abs_self _
        _ = |⟪absRpowDeriv p (φ x) • ∇ (φ : E → ℝ) x, V x⟫_ℝ| := by rw [abs_neg, hgrad_ψ]
        _ = |absRpowDeriv p (φ x)| * |⟪∇ (φ : E → ℝ) x, V x⟫_ℝ| := by
            rw [real_inner_smul_left, abs_mul]
        _ ≤ (p * |φ x| ^ (p - 1)) * (‖∇ (φ : E → ℝ) x‖ * ‖V x‖) := by
            rw [abs_absRpowDeriv hp, abs_of_pos hp0]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ = coordProd x ^ γ * (p * (‖x‖ * ‖∇ (φ : E → ℝ) x‖) * (|φ x| ^ p) ^ ((p - 1) / p)) := by
            rw [hV_norm x hxf, ← Real.rpow_mul (abs_nonneg (φ x)),
              show p * ((p - 1) / p) = p - 1 by field_simp]
            ring
    have hyoung := mul_rpow_le_scaled_young hp hc_pos
      (mul_nonneg (norm_nonneg x) (norm_nonneg (∇ (φ : E → ℝ) x)))
      (Real.rpow_nonneg (abs_nonneg (φ x)) p)
    have hmul := hcs.trans (mul_le_mul_of_nonneg_left hyoung hW)
    calc -⟪∇ ψ x, V x⟫_ℝ
        ≤ coordProd x ^ γ * (c ^ (1 - p) * (‖x‖ * ‖∇ (φ : E → ℝ) x‖) ^ p +
            (p - 1) * c * |φ x| ^ p) := hmul
      _ = c ^ (1 - p) * (‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : E → ℝ) x‖ ^ p) +
            (p - 1) * c * (coordProd x ^ γ * |φ x| ^ p) := by
          rw [Real.mul_rpow (norm_nonneg x) (norm_nonneg (∇ (φ : E → ℝ) x))]
          ring
  have hint_bound := setIntegral_mono_on hint_in
    ((hint_grad.const_mul (c ^ (1 - p))).add (hint_lhs.const_mul ((p - 1) * c)))
    Ω.isOpen.measurableSet hpt_bound
  rw [Pi.add_def, integral_add (hint_grad.const_mul _) (hint_lhs.const_mul _), integral_const_mul,
    integral_const_mul] at hint_bound
  have hc_ineq : c * (∫ x in (Ω : Set E), coordProd x ^ γ * |φ x| ^ p) ≤
      c ^ (1 - p) * (∫ x in (Ω : Set E), ‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : E → ℝ) x‖ ^ p) := by
    linarith [hid, hint_bound]
  have hc_mul := mul_le_mul_of_nonneg_left hc_ineq (Real.rpow_nonneg hc_pos.le (p - 1))
  have hlhs_c : c ^ (p - 1) * c = c ^ p := by
    rw [← Real.rpow_add_one hc_pos.ne', show p - 1 + 1 = p by ring]
  have hrhs_c : c ^ (p - 1) * c ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hc_pos, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
  calc c ^ p * ∫ x in (Ω : Set E), coordProd x ^ γ * |φ x| ^ p
      = c ^ (p - 1) * (c * ∫ x in (Ω : Set E), coordProd x ^ γ * |φ x| ^ p) := by
        rw [← mul_assoc, hlhs_c]
    _ ≤ c ^ (p - 1) *
          (c ^ (1 - p) *
            ∫ x in (Ω : Set E), ‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : E → ℝ) x‖ ^ p) := hc_mul
    _ = ∫ x in (Ω : Set E), ‖x‖ ^ p * coordProd x ^ γ * ‖∇ (φ : E → ℝ) x‖ ^ p := by
        rw [← mul_assoc, hrhs_c, one_mul]

/-- Weighted Hardy type inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`, `1 < p`) with
gradient weight `‖x‖ ^ p * coordProd x` and potential `coordProd x`. -/
theorem weighted_hardy_norm_coordProd_orthant_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    (2 * (n : ℝ) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), coordProd x * |φ x| ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖x‖ ^ p * coordProd x * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmain := weighted_hardy_radial_coordProd_rpow_le (σ := 1) (γ := 1) hp (by norm_num)
    (by linarith) hΩ φ
  have h1 : (1 : ℝ) * (n : ℝ) * (1 + 1) / p = 2 * (n : ℝ) / p := by ring
  rw [h1] at hmain
  simpa only [Real.rpow_one] using hmain

/-- Weighted Poincaré inequality on the intersected ball `orthantBall n R` (`2 ≤ n`, `1 < p`,
`0 < R`) with weight `coordProd x` and constant `(2 * n / (p * R)) ^ p`. -/
theorem weighted_poincare_orthantBall_le {n : ℕ} (hn : 2 ≤ n) {p R : ℝ} (hp : 1 < p)
    (hR : 0 < R) (φ : 𝓓(orthantBall n R, ℝ)) :
    (2 * (n : ℝ) / (p * R)) ^ p *
        ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
          coordProd x * |φ x| ^ p ≤
      ∫ x in (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))),
        coordProd x * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hhardy := weighted_hardy_norm_coordProd_orthant_le hn hp (orthantBall_le_firstOrthant n R) φ
  have hint_lhs : IntegrableOn
      (fun x : E ↦ ‖x‖ ^ p * coordProd x * ‖∇ (φ : E → ℝ) x‖ ^ p)
      (orthantBall n R : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · have hcn : Continuous (fun x : E ↦ ‖x‖ ^ p) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le
      have hcg : Continuous (fun x : E ↦ ‖∇ (φ : E → ℝ) x‖ ^ p) :=
        (φ.contDiff.continuous_gradient (by simp)).norm.rpow_const fun _ ↦ Or.inr hp0.le
      exact (hcn.mul contDiff_coordProd.continuous).mul hcg |>.continuousOn
    · simp [TauCeti.gradient_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_rhs : IntegrableOn
      (fun x : E ↦ coordProd x * ‖∇ (φ : E → ℝ) x‖ ^ p)
      (orthantBall n R : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · have hcg : Continuous (fun x : E ↦ ‖∇ (φ : E → ℝ) x‖ ^ p) :=
        (φ.contDiff.continuous_gradient (by simp)).norm.rpow_const fun _ ↦ Or.inr hp0.le
      exact (contDiff_coordProd.continuous.mul hcg).continuousOn
    · simp [TauCeti.gradient_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hmono := setIntegral_mono_on hint_lhs (hint_rhs.const_mul (R ^ p))
    (orthantBall n R).isOpen.measurableSet fun x hx ↦ by
      have hxb := (mem_orthantBall_iff x).mp hx
      have hcp : 0 ≤ coordProd x := (coordProd_pos_of_mem_firstOrthant
        (orthantBall_le_firstOrthant n R hx)).le
      have hnr : ‖x‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg x) hxb.1.le hp0.le
      calc ‖x‖ ^ p * coordProd x * ‖∇ (φ : E → ℝ) x‖ ^ p
          = ‖x‖ ^ p * (coordProd x * ‖∇ (φ : E → ℝ) x‖ ^ p) := by ring
        _ ≤ R ^ p * (coordProd x * ‖∇ (φ : E → ℝ) x‖ ^ p) :=
            mul_le_mul_of_nonneg_right hnr (mul_nonneg hcp (Real.rpow_nonneg (norm_nonneg _) p))
  rw [integral_const_mul] at hmono
  have hcomb := hhardy.trans hmono
  have hRp_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  have hdiv := (div_le_iff₀' hRp_pos).mpr hcomb
  have hconst : (2 * (n : ℝ) / p) ^ p / R ^ p = (2 * (n : ℝ) / (p * R)) ^ p := by
    rw [← Real.div_rpow (by positivity) hR.le, div_div]
  calc (2 * (n : ℝ) / (p * R)) ^ p *
          ∫ x in (orthantBall n R : Set E), coordProd x * |φ x| ^ p
      = ((2 * (n : ℝ) / p) ^ p / R ^ p) *
          ∫ x in (orthantBall n R : Set E), coordProd x * |φ x| ^ p := by rw [hconst]
    _ = ((2 * (n : ℝ) / p) ^ p *
          ∫ x in (orthantBall n R : Set E), coordProd x * |φ x| ^ p) / R ^ p :=
        div_mul_eq_mul_div _ _ _
    _ ≤ ∫ x in (orthantBall n R : Set E), coordProd x * ‖∇ (φ : E → ℝ) x‖ ^ p := hdiv

/-- Weighted Hardy type inequality on open subsets `Ω ≤ firstOrthant n` (`2 ≤ n`, `1 < p`) with
inverse coordinate-product gradient weight `‖x‖ ^ p / coordProd x ^ p` and potential
`1 / coordProd x ^ p`. -/
theorem weighted_hardy_inv_coordProd_orthant_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    ((n : ℝ) * (p - 1) / p) ^ p *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x| ^ p / coordProd x ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (‖x‖ ^ p / coordProd x ^ p) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc_num : 0 < (-1 : ℝ) * (n : ℝ) * (1 + (-p)) := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    calc (0 : ℝ) < (n : ℝ) * (p - 1) := mul_pos hn_pos hp1
      _ = (-1 : ℝ) * (n : ℝ) * (1 + (-p)) := by ring
  have hmain := weighted_hardy_radial_coordProd_rpow_le (σ := -1) (γ := -p) hp (by norm_num)
    hc_num hΩ φ
  have hconst : (-1 : ℝ) * (n : ℝ) * (1 + (-p)) / p = (n : ℝ) * (p - 1) / p := by ring
  have hlhs_eq : (∫ x in (Ω : Set E), coordProd x ^ (-p) * |φ x| ^ p) =
      ∫ x in (Ω : Set E), |φ x| ^ p / coordProd x ^ p := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [Real.rpow_neg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le, div_eq_inv_mul]
  have hrhs_eq : (∫ x in (Ω : Set E), ‖x‖ ^ p * coordProd x ^ (-p) * ‖∇ (φ : E → ℝ) x‖ ^ p) =
      ∫ x in (Ω : Set E), (‖x‖ ^ p / coordProd x ^ p) * ‖∇ (φ : E → ℝ) x‖ ^ p := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [Real.rpow_neg (coordProd_pos_of_mem_firstOrthant (hΩ hx)).le, div_eq_mul_inv]
  rwa [hconst, hlhs_eq, hrhs_eq] at hmain

/-! ### 5. Multiplicative Orthant Hardy Interpolation Inequality (Section 2, Eq. (2.14)) -/

/-- Multiplicative orthant Hardy interpolation inequality on open subsets `Ω ≤ firstOrthant n`
(`2 ≤ n`, `2 < p`), bounding `((n^2 * (p - 1) / p) ^ p) * (∫_Ω |φ|^p / ∑ᵢ xᵢ^p) ^ p` by
`(∫_Ω ‖∇φ‖^p) * (∫_Ω invPowSum p x * |φ|^p) ^ (p - 1)`. -/
theorem orthant_hardy_sum_pow_interp_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ≤ firstOrthant n) (φ : 𝓓(Ω, ℝ)) :
    ((n : ℝ) ^ 2 * (p - 1) / p) ^ p *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |φ x| ^ p / ∑ i : Fin n, x i ^ p) ^ p ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          invPowSum p x * |φ x| ^ p) ^ (p - 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hsum_pos (x : E) (hxf : x ∈ firstOrthant n) : 0 < ∑ i : Fin n, x i ^ p := by
    let i₀ : Fin n := ⟨0, by omega⟩
    have hi₀ : 0 < x i₀ ^ p := Real.rpow_pos_of_pos ((mem_firstOrthant_iff x).mp hxf i₀) p
    exact lt_of_lt_of_le hi₀ (Finset.single_le_sum
      (fun i _ ↦ Real.rpow_nonneg ((mem_firstOrthant_iff x).mp hxf i).le p)
      (Finset.mem_univ i₀))
  have hcs_pt (x : E) (hxΩ : x ∈ (Ω : Set E)) :
      (n : ℝ) ^ 2 * (|φ x| ^ p / ∑ i : Fin n, x i ^ p) ≤ invPowSum p x * |φ x| ^ p := by
    have hxf : x ∈ firstOrthant n := hΩ hxΩ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n ↦ x i ^ (p / 2)) (fun i : Fin n ↦ x i ^ (-p / 2))
    have hlhs : (∑ i : Fin n, x i ^ (p / 2) * x i ^ (-p / 2)) ^ 2 = (n : ℝ) ^ 2 := by
      have hterm : ∀ i : Fin n, x i ^ (p / 2) * x i ^ (-p / 2) = 1 := fun i ↦ by
        rw [← Real.rpow_add ((mem_firstOrthant_iff x).mp hxf i),
          show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero]
      simp_rw [hterm]
      simp
    have hrhs1 : ∑ i : Fin n, (x i ^ (p / 2)) ^ 2 = ∑ i : Fin n, x i ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul ((mem_firstOrthant_iff x).mp hxf i).le]
      congr 1; norm_num
    have hrhs2 : ∑ i : Fin n, (x i ^ (-p / 2)) ^ 2 = invPowSum p x := by
      rw [invPowSum_eq_sum_rpow_neg p hxf]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul ((mem_firstOrthant_iff x).mp hxf i).le]
      congr 1; norm_num
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hdiv : (n : ℝ) ^ 2 / ∑ i : Fin n, x i ^ p ≤ invPowSum p x :=
      (div_le_iff₀ (hsum_pos x hxf)).mpr (by linarith)
    calc (n : ℝ) ^ 2 * (|φ x| ^ p / ∑ i : Fin n, x i ^ p)
        = ((n : ℝ) ^ 2 / ∑ i : Fin n, x i ^ p) * |φ x| ^ p := by ring
      _ ≤ invPowSum p x * |φ x| ^ p :=
          mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (abs_nonneg (φ x)) p)
  have hint_lhs : IntegrableOn
      (fun x : E ↦ |φ x| ^ p / ∑ i : Fin n, x i ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · have hc_num : ContinuousOn (fun x : E ↦ |φ x| ^ p) Ω :=
        ((contDiff_abs_rpow hp1).continuous.comp φ.contDiff.continuous).continuousOn
      have hc_den : ContinuousOn (fun x : E ↦ ∑ i : Fin n, x i ^ p) Ω := by
        refine (ContDiffOn.sum (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun i _ ↦ ?_).continuousOn
        intro x hxΩ
        have hxi : 0 < x i := (mem_firstOrthant_iff x).mp (hΩ hxΩ) i
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.rpow_const_of_ne
          hxi.ne').contDiffWithinAt
      exact hc_num.div hc_den fun x hx ↦ (hsum_pos x (hΩ hx)).ne'
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hint_rhs : IntegrableOn (fun x : E ↦ invPowSum p x * |φ x| ^ p) (Ω : Set E) := by
    refine integrableOn_of_continuousOn_tsupport φ ?_ fun x hx ↦ ?_
    · exact ((continuousOn_invPowSum p).mono hΩ).mul
        ((contDiff_abs_rpow hp1).continuous.comp φ.contDiff.continuous).continuousOn
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  let J : ℝ := ∫ x in (Ω : Set E), |φ x| ^ p / ∑ i : Fin n, x i ^ p
  let R : ℝ := ∫ x in (Ω : Set E), invPowSum p x * |φ x| ^ p
  let G : ℝ := ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ p
  have hJ_nn : 0 ≤ J := setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hsum_pos x (hΩ hx)).le
  have hR_nn : 0 ≤ R := setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
    mul_nonneg (invPowSum_nonneg_of_mem_firstOrthant p (hΩ hx))
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hint_le : (n : ℝ) ^ 2 * J ≤ R := by
    have hm := setIntegral_mono_on (hint_lhs.const_mul ((n : ℝ) ^ 2)) hint_rhs
      Ω.isOpen.measurableSet hcs_pt
    rwa [integral_const_mul] at hm
  have hrpow_JR : ((n : ℝ) ^ 2) ^ p * J ^ p ≤ R ^ p := by
    rw [← Real.mul_rpow (sq_nonneg (n : ℝ)) hJ_nn]
    exact Real.rpow_le_rpow (mul_nonneg (sq_nonneg (n : ℝ)) hJ_nn) hint_le hp0.le
  have hhardy0 : ((p - 1) / p) ^ p * R ≤ G := by
    have hh := weighted_hardy_orthant_le hn hp (by linarith : 0 < p - 0 - 1) hΩ φ
    simpa only [sub_zero, Real.rpow_zero, one_mul] using hh
  have hR_split : R ^ p = R * R ^ (p - 1) := by
    rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
    · rw [← hR0, Real.zero_rpow hp0.ne', zero_mul]
    · calc R ^ p = R ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
        _ = R ^ (1 : ℝ) * R ^ (p - 1) := Real.rpow_add hR_pos 1 (p - 1)
        _ = R * R ^ (p - 1) := by rw [Real.rpow_one]
  have hconst_split : ((n : ℝ) ^ 2 * (p - 1) / p) ^ p =
      ((p - 1) / p) ^ p * ((n : ℝ) ^ 2) ^ p := by
    rw [← Real.mul_rpow (div_nonneg (by linarith) hp0.le) (sq_nonneg (n : ℝ))]
    congr 1; ring
  calc ((n : ℝ) ^ 2 * (p - 1) / p) ^ p * J ^ p
      = ((p - 1) / p) ^ p * (((n : ℝ) ^ 2) ^ p * J ^ p) := by rw [hconst_split, mul_assoc]
    _ ≤ ((p - 1) / p) ^ p * R ^ p :=
        mul_le_mul_of_nonneg_left hrpow_JR (Real.rpow_nonneg (div_nonneg (by linarith) hp0.le) p)
    _ = (((p - 1) / p) ^ p * R) * R ^ (p - 1) := by rw [hR_split, mul_assoc]
    _ ≤ G * R ^ (p - 1) :=
        mul_le_mul_of_nonneg_right hhardy0 (Real.rpow_nonneg hR_nn (p - 1))

end Papers.arxiv_2108_04522
