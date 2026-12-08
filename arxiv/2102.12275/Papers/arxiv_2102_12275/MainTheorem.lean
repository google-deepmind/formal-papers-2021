module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.Defs
public import Papers.arxiv_2102_12275.TwoDimMainTheorem
public import Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial
public import PaperLib.Geometry.Convex.EllipsoidSections
public import PaperLib.Geometry.Euclidean.SmoothBoundary

import PaperLib.Geometry.Convex.PolarSection
import PaperLib.Geometry.Convex.RadialArea
import PaperLib.Geometry.Convex.StarBody
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Connected.Clopen
import Papers.arxiv_2102_12275.CurvatureAsymptotics
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Main Ellipsoid Characterization (`\label{T:Main2}`) and Higher-Slice Remark (`\label{R:R}`)

This module completes the formalization of Mark Agranovsky's paper
*"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`), proved under standard
Lean axioms:

- **Radial gradient transversality and connected frontier**: for any convex body $K$ and any
  differentiable function $f$ vanishing on $\partial K$ near $x_0 \in \partial K$ with
  $\nabla f(x_0) \ne 0$, the radial inner product $\langle \nabla f(x_0), x_0 - p \rangle$ is
  nonzero for every $p \in \mathrm{int}(K)$; in dimension $2$, $\partial K$ is connected.
- **2D algebraic section inheritance**: every $2$-dimensional affine section of a convex body with
  smooth semi-algebraic boundary inherits a smooth semi-algebraic boundary defined by an
  irreducible factor over $\mathbb{C}$ of the restricted polynomial.
- **Main Theorem (`theorem_main2`, `\label{T:Main2}`)**: every convex body
  $K \subset \mathbb{R}^n$ ($n \ge 2$) with smooth semi-algebraic boundary and radical-polynomial
  chords of order $m$ is an ellipsoid, and hence has radical-polynomial chords of order $2$.
- **Open $C^\infty$ conjecture (`RadicalPolynomialSectionalConjecture`)**: Conjecture 1.1 of
  `arXiv:2102.12275v1` (`CHORDS-proc1.tex:135-137`), formalized with genuine $C^\infty$ boundary
  regularity `EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞)` rather than the
  real-analytic `⊤ = ω` regularity used in `MeasureTheory.RadicalPolynomialSectionalConjecture`,
  together with the unit-ball non-vacuity witness
  `closedBall_zero_one_satisfies_radicalPolynomialSectionalConjecture`.
- **Conditional $k$-section remark (`remark_k_sections`, `\label{R:R}`, see `README.md`
  `## Formalization Notes` §5)**: conditional on `RadicalPolynomialSectionalConjecture (k + 1)`
  for $1 \le k \le n - 1$, if $K \subset \mathbb{R}^n$ is a convex body with $C^\infty$ boundary
  whose $(k + 1)$-dimensional affine sections through interior points all admit radical-polynomial
  Radon transforms, then $K$ is an ellipsoid.
- **Joint higher-dimensional non-vacuity witness (`theorem_main2_witness`)**: verification
  that the unit Euclidean ball $\overline{B}(0, 1) \subset \mathbb{R}^n$ satisfies all
  hypotheses and conclusions for every $n \ge 2$ and $1 \le k \le n - 1$.
-/

public section

namespace Papers.arxiv_2102_12275

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Gradient InnerProductSpace Pointwise Polynomial RealInnerProductSpace Topology

/-! ### 1. Radial Gradient Transversality and Connected Frontier -/

section TransversalityAndConnected

private lemma inner_gradient_ne_zero_of_mem_frontier_convexBody {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K)
    {p x₀ : EuclideanSpace ℝ (Fin n)} (hp : p ∈ interior K) (hx₀ : x₀ ∈ frontier K)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_grad : ∇ f x₀ ≠ 0) (hf_zero : ∀ z ∈ U ∩ frontier K, f z = 0) :
    ⟪∇ f x₀, x₀ - p⟫_ℝ ≠ 0 := by
  let L : Set (EuclideanSpace ℝ (Fin n)) := (-p) +ᵥ K
  have hL : Convex.IsConvexBody L := hK.vadd (-p)
  have hL_homeo : (Homeomorph.addLeft (-p)) '' K = L := by
    ext z; simp [L, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hL0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior L := by
    have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Homeomorph.addLeft (-p) '' interior K :=
      ⟨p, hp, by simp⟩
    rwa [Homeomorph.image_interior, hL_homeo] at hmem
  let v : EuclideanSpace ℝ (Fin n) := x₀ - p
  have hv_fr : v ∈ frontier L := by
    have hmem : v ∈ Homeomorph.addLeft (-p) '' frontier K :=
      ⟨x₀, hx₀, by simp [v, sub_eq_neg_add]⟩
    rwa [Homeomorph.image_frontier, hL_homeo] at hmem
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_fr.2 (h0 ▸ hL0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hL_nhds : L ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := mem_interior_iff_mem_nhds.mp hL0
  let γ : EuclideanSpace ℝ (Fin n) → ℝ := gauge L
  have hγv : γ v = 1 := (gauge_eq_one_iff_mem_frontier hL.convex hL_nhds).mpr hv_fr
  obtain ⟨C, hC⟩ := Convex.lipschitz_gauge hL.convex hL_nhds
  have hL0_body : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (hL.toConvexBody : Set _) := by
    simpa [hL.coe_toConvexBody] using hL0
  have hγ_pos : ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → 0 < γ w := fun w hw ↦ by
    have h := (ConvexBody.gauge_pos_iff (K := hL.toConvexBody) hL0_body).mpr hw
    simpa [γ, hL.coe_toConvexBody] using h
  have hfr_back : ∀ y ∈ frontier L, p + y ∈ frontier K := fun y hy ↦ by
    have himg : (Homeomorph.addLeft p) '' L = K := by
      ext z; simp [L, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have hmem : p + y ∈ Homeomorph.addLeft p '' frontier L := ⟨y, hy, rfl⟩
    rwa [Homeomorph.image_frontier, himg] at hmem
  have hscale_fr : ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → p + (γ w)⁻¹ • w ∈ frontier K :=
    fun w hw ↦ by
      have hw_pos : 0 < γ w := hγ_pos w hw
      have h1 : γ ((γ w)⁻¹ • w) = 1 := by
        dsimp [γ]
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hw_pos.le) w, smul_eq_mul,
          inv_mul_cancel₀ hw_pos.ne']
      exact hfr_back _ ((gauge_eq_one_iff_mem_frontier hL.convex hL_nhds).mp h1)
  let u : EuclideanSpace ℝ (Fin n) := ∇ f x₀
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hf_grad
  intro h_orth
  let M : ℝ := 2 * (C : ℝ) * ‖u‖ * ‖v‖ + 2 * ‖u‖
  have hM_nn : 0 ≤ M := by positivity
  let ε : ℝ := ‖u‖ ^ 2 / (2 * (M + 1))
  have hε : 0 < ε := by positivity
  have hlO : (fun y ↦ f y - f x₀ - ⟪u, y - x₀⟫_ℝ) =o[𝓝 x₀] (fun y ↦ y - x₀) := by
    simpa [u, inner_gradient_left] using hf_diff.hasFDerivAt.isLittleO
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hlO.bound hε)
  obtain ⟨rU, hrU_pos, hrU_ball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let r₀ : ℝ := min r rU
  have hr₀_pos : 0 < r₀ := lt_min hr_pos hrU_pos
  let s : ℝ :=
    min (‖v‖ / (4 * ‖u‖)) (min (1 / (4 * ((C : ℝ) * ‖u‖ + 1))) (r₀ / (2 * (M + 1))))
  have hs_pos : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let w : EuclideanSpace ℝ (Fin n) := v + s • u
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hnorm : ‖v‖ = s * ‖u‖ := by
      rw [eq_neg_of_add_eq_zero_left hw0, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hs_le : s * ‖u‖ ≤ ‖v‖ / 4 := by
      calc s * ‖u‖ ≤ (‖v‖ / (4 * ‖u‖)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hu_pos.le
        _ = ‖v‖ / 4 := by field_simp [hu_pos.ne']
    linarith
  have hγw_diff : |γ w - 1| ≤ (C : ℝ) * ‖u‖ * s := by
    have hdist : dist (γ w) (γ v) ≤ (C : ℝ) * dist w v := hC.dist_le_mul w v
    rw [hγv, Real.dist_eq, dist_eq_norm, show w - v = s • u by simp [w], norm_smul,
      Real.norm_of_nonneg hs_pos.le] at hdist
    linarith
  have hγw_lt : (C : ℝ) * ‖u‖ * s ≤ 1 / 4 := by
    have hs_le : s ≤ 1 / (4 * ((C : ℝ) * ‖u‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc (C : ℝ) * ‖u‖ * s
        ≤ (C : ℝ) * ‖u‖ * (1 / (4 * ((C : ℝ) * ‖u‖ + 1))) := by gcongr
      _ ≤ ((C : ℝ) * ‖u‖ + 1) * (1 / (4 * ((C : ℝ) * ‖u‖ + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp
  have hγw_lo : (1 / 2 : ℝ) ≤ γ w := by linarith [(abs_le.mp (hγw_diff.trans hγw_lt)).1]
  have hγw_pos : 0 < γ w := by linarith
  let τ : ℝ := (γ w)⁻¹
  have hτ_lo : (1 / 2 : ℝ) ≤ τ := by
    have hγw_hi : γ w ≤ 2 := by linarith [(abs_le.mp (hγw_diff.trans hγw_lt)).2]
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      _ ≤ (γ w)⁻¹ := inv_anti₀ hγw_pos hγw_hi
  have hτ_hi : τ ≤ 2 := (inv_le_comm₀ hγw_pos (by norm_num)).mpr (by linarith)
  have hτ_diff : |τ - 1| ≤ 2 * (C : ℝ) * ‖u‖ * s := by
    have hτ1 : τ - 1 = (1 - γ w) / γ w := by dsimp [τ]; field_simp [hγw_pos.ne']
    rw [hτ1, abs_div, abs_of_pos hγw_pos, abs_sub_comm]
    calc |γ w - 1| / γ w ≤ ((C : ℝ) * ‖u‖ * s) / (1 / 2) :=
          div_le_div₀ (by positivity) hγw_diff (by norm_num) hγw_lo
      _ = 2 * (C : ℝ) * ‖u‖ * s := by ring
  let z : EuclideanSpace ℝ (Fin n) := p + τ • w
  have hz_sub : z - x₀ = (τ - 1) • v + (τ * s) • u := by
    have hx₀_eq : x₀ = p + v := by simp [v]
    dsimp [z, w]; rw [hx₀_eq]; module
  have hz_norm : ‖z - x₀‖ ≤ M * s := by
    rw [hz_sub]
    calc ‖(τ - 1) • v + (τ * s) • u‖
        ≤ ‖(τ - 1) • v‖ + ‖(τ * s) • u‖ := norm_add_le _ _
      _ = |τ - 1| * ‖v‖ + τ * s * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (mul_pos (by linarith) hs_pos)]
      _ ≤ (2 * (C : ℝ) * ‖u‖ * s) * ‖v‖ + (2 * s) * ‖u‖ := by gcongr
      _ = M * s := by dsimp [M]; ring
  have hMs_lt : M * s < r₀ := by
    have hs_le : s ≤ r₀ / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc M * s ≤ M * (r₀ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hs_le hM_nn
      _ < (M + 1) * (r₀ / (2 * (M + 1))) := by gcongr; exact lt_add_one M
      _ = r₀ / 2 := by field_simp
      _ < r₀ := half_lt_self hr₀_pos
  have hz_ball : z ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz_norm.trans_lt (hMs_lt.trans_le (min_le_left _ _))
  have hz_U : z ∈ U := hrU_ball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz_norm.trans_lt (hMs_lt.trans_le (min_le_right _ _)))
  have hfz : f z = 0 := hf_zero z ⟨hz_U, hscale_fr w hw_ne⟩
  have hfx₀ : f x₀ = 0 := hf_zero x₀ ⟨hx₀U, hx₀⟩
  have hinner : ⟪u, z - x₀⟫_ℝ = τ * s * ‖u‖ ^ 2 := by
    rw [hz_sub, inner_add_right, inner_smul_right, inner_smul_right, h_orth, mul_zero, zero_add,
      real_inner_self_eq_norm_sq]
  have hbound : ‖f z - f x₀ - ⟪u, z - x₀⟫_ℝ‖ ≤ ε * ‖z - x₀‖ := hr_ball hz_ball
  rw [hfz, hfx₀, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, hinner,
    abs_of_pos (mul_pos (mul_pos (by linarith) hs_pos) (sq_pos_of_pos hu_pos))] at hbound
  have hlo : (1 / 2 : ℝ) * s * ‖u‖ ^ 2 ≤ τ * s * ‖u‖ ^ 2 := by gcongr
  have hhi : ε * ‖z - x₀‖ ≤ ε * (M * s) := mul_le_mul_of_nonneg_left hz_norm hε.le
  have hεM : ε * (M * s) < (1 / 2 : ℝ) * s * ‖u‖ ^ 2 := by
    dsimp [ε]
    have hlt : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one M)
    calc (‖u‖ ^ 2 / (2 * (M + 1))) * (M * s)
        = (1 / 2 : ℝ) * s * ‖u‖ ^ 2 * (M / (M + 1)) := by field_simp
      _ < (1 / 2 : ℝ) * s * ‖u‖ ^ 2 * 1 := by gcongr
      _ = (1 / 2 : ℝ) * s * ‖u‖ ^ 2 := mul_one _
  linarith

private lemma isConnected_frontier_convexBody_two
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K) :
    IsConnected (frontier K) := by
  obtain ⟨p, hp⟩ := hK.nonempty_interior
  let L : Set (EuclideanSpace ℝ (Fin 2)) := (-p) +ᵥ K
  have hL : Convex.IsConvexBody L := hK.vadd (-p)
  have hL_homeo : (Homeomorph.addLeft (-p)) '' K = L := by
    ext z; simp [L, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior L := by
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Homeomorph.addLeft (-p) '' interior K :=
      ⟨p, hp, by simp⟩
    rwa [Homeomorph.image_interior, hL_homeo] at hmem
  have hstar : Convex.IsStarBody L :=
    Convex.isStarBody_of_isCompact_convex hL.isCompact hL.convex hL0
  obtain ⟨_, hC⟩ := Convex.lipschitzWith_radialBoundaryMap hL.isCompact hL.convex hL0
  have hrange : Set.range (Convex.radialBoundaryMap L) = frontier L :=
    Convex.range_radialBoundaryMap_of_isStarBody hstar
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [← Module.finrank_eq_rank, hfin]
    norm_num
  have hSph : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have hPre : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.mp hSph.isPreconnected
  have hNe : (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty :=
    let ⟨x, hx⟩ := hSph.nonempty
    ⟨⟨x, hx⟩, Set.mem_univ _⟩
  have hUniv : IsConnected (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨hNe, @isPreconnected_univ _ _ hPre⟩
  have hL_fr : IsConnected (frontier L) := by
    have himg := hUniv.image (Convex.radialBoundaryMap L) hC.continuous.continuousOn
    rwa [Set.image_univ, hrange] at himg
  have hK_homeo : (Homeomorph.addLeft p) '' L = K := by
    ext z; simp [L, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hK_fr : Homeomorph.addLeft p '' frontier L = frontier K := by
    rw [Homeomorph.image_frontier, hK_homeo]
  rw [← hK_fr]
  exact hL_fr.image (Homeomorph.addLeft p) (Homeomorph.addLeft p).continuous.continuousOn

end TransversalityAndConnected

/-! ### 2. Section Geometry & Smooth Semi-Algebraic Boundary Inheritance -/

section AlgebraicSectionInheritance

private lemma section_eq_image_symm {n d : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W) :
    {y : EuclideanSpace ℝ (Fin d) | p + (e y : EuclideanSpace ℝ (Fin n)) ∈ K} =
      e.symm '' Convex.twoDimAffineSection K p W := by
  ext y
  constructor
  · intro hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    simpa [Convex.mem_twoDimAffineSection_iff] using hy
  · rintro ⟨w, hw, rfl⟩
    rw [Convex.mem_twoDimAffineSection_iff] at hw
    simpa [e.apply_symm_apply w] using hw

private lemma frontier_section_iff {n d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ interior K)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ frontier {z : EuclideanSpace ℝ (Fin d) | p + (e z : EuclideanSpace ℝ (Fin n)) ∈ K} ↔
      p + (e y : EuclideanSpace ℝ (Fin n)) ∈ frontier K := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | p + (e z : EuclideanSpace ℝ (Fin n)) ∈ K}
  have hK_eq : S = e.symm '' Convex.twoDimAffineSection K p W :=
    section_eq_image_symm K p e
  have himg : (e.symm.toContinuousLinearEquiv.toHomeomorph) ''
      frontier (Convex.twoDimAffineSection K p W) = frontier S := by
    rw [Homeomorph.image_frontier]
    exact congrArg frontier hK_eq.symm
  have hinj : y ∈ frontier S ↔ e y ∈ frontier (Convex.twoDimAffineSection K p W) := by
    rw [← himg]
    constructor
    · rintro ⟨w, hw, hwy⟩
      have hwy' : e.symm w = y := hwy
      rwa [← hwy', e.apply_symm_apply]
    · intro hy
      exact ⟨e y, hy, e.symm_apply_apply y⟩
  exact hinj.trans (hK.frontier_twoDimAffineSection hp W)

private lemma mem_interior_section_iff {n d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ interior K)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ interior {z : EuclideanSpace ℝ (Fin d) | p + (e z : EuclideanSpace ℝ (Fin n)) ∈ K} ↔
      p + (e y : EuclideanSpace ℝ (Fin n)) ∈ interior K := by
  let E := EuclideanSpace ℝ (Fin n)
  let E_d := EuclideanSpace ℝ (Fin d)
  let φ : E_d → E := fun z ↦ p + (e z : E)
  let S : Set E_d := {z : E_d | φ z ∈ K}
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_subtype_val.comp e.continuous)
  constructor
  · intro hy
    have hnhds : S ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have hg_cont : Continuous fun t : ℝ ↦ (1 + t) • y :=
      (continuous_const.add continuous_id).smul continuous_const
    have hpre : (fun t : ℝ ↦ (1 + t) • y) ⁻¹' S ∈ 𝓝 (0 : ℝ) :=
      hg_cont.continuousAt.preimage_mem_nhds (by simpa using hnhds)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hmem_S : (1 + ε) • y ∈ S := hδ_sub (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
      dsimp [ε]; linarith)
    have hq : p + (e ((1 + ε) • y) : E) ∈ K := hmem_S
    let a : ℝ := ε / (1 + ε)
    let b : ℝ := 1 / (1 + ε)
    have h1ε : 0 < 1 + ε := by linarith
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hcomb : a • p + b • (p + (e ((1 + ε) • y) : E)) = p + (e y : E) := by
      have hb_mul : b * (1 + ε) = 1 := by dsimp [b]; field_simp
      rw [map_smul, Submodule.coe_smul]
      calc a • p + b • (p + (1 + ε) • (e y : E))
          = (a + b) • p + (b * (1 + ε)) • (e y : E) := by module
        _ = p + (e y : E) := by rw [hab, hb_mul, one_smul, one_smul]
    rw [← hcomb]
    exact hK.convex.combo_interior_self_mem_interior hp hq (div_pos hε_pos h1ε)
      (div_pos zero_lt_one h1ε).le hab
  · intro hpy
    exact mem_interior.mpr ⟨φ ⁻¹' interior K, Set.preimage_mono interior_subset,
      isOpen_interior.preimage hφ_cont, hpy⟩

private lemma inner_gradient_comp_section_eq {n d : ℕ}
    {p : EuclideanSpace ℝ (Fin n)} {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (p + (e y : EuclideanSpace ℝ (Fin n))))
    (hg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦
      f (p + (e z : EuclideanSpace ℝ (Fin n)))) g y) :
    ⟪∇ f (p + (e y : EuclideanSpace ℝ (Fin n))), (e y : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ⟪g, y⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcurve_K : HasDerivAt (fun t : ℝ ↦ p + t • (e y : E)) (e y : E) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (e y : E)).const_add p
  have hderiv_K : HasDerivAt (fun t : ℝ ↦ f (p + t • (e y : E)))
      ⟪∇ f (p + (e y : E)), (e y : E)⟫_ℝ 1 := by
    have hgrad_x : HasGradientAt f (∇ f (p + (e y : E))) (p + (1 : ℝ) • (e y : E)) := by
      simpa using hf.hasGradientAt
    exact hgrad_x.hasFDerivAt.comp_hasDerivAt 1 hcurve_K
  have hcurve_sec : HasDerivAt (fun t : ℝ ↦ t • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hderiv_sec : HasDerivAt (fun t : ℝ ↦ f (p + (e (t • y) : E))) ⟪g, y⟫_ℝ 1 := by
    have hgrad_y : HasGradientAt (fun z ↦ f (p + (e z : E))) g ((1 : ℝ) • y) := by
      simpa using hg
    exact hgrad_y.hasFDerivAt.comp_hasDerivAt 1 hcurve_sec
  have hfun_eq : (fun t : ℝ ↦ f (p + (e (t • y) : E))) =
      fun t : ℝ ↦ f (p + t • (e y : E)) := by
    ext t; rw [map_smul]; rfl
  rw [hfun_eq] at hderiv_sec
  exact hderiv_K.unique hderiv_sec

private lemma hasGradientAt_mvEval_n {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp y) Q)
      (WithLp.toLp 2 fun i : Fin n ↦
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord_fun (k : Fin n) : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k) =
      innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) := by
    ext y; rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
  induction Q using MvPolynomial.induction_on with
  | C r =>
    have hgrad0 : (WithLp.toLp 2 fun i : Fin n ↦
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i (MvPolynomial.C r))) = 0 := by
      ext i; simp
    simpa only [MvPolynomial.eval_C, hgrad0, map_zero] using hasFDerivAt_const r x
  | add P₁ P₂ ih₁ ih₂ =>
    have hgrad_add : (WithLp.toLp 2 fun i : Fin n ↦
          MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i (P₁ + P₂))) =
        (WithLp.toLp 2 fun i : Fin n ↦
          MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P₁)) +
        (WithLp.toLp 2 fun i : Fin n ↦
          MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P₂)) := by
      ext i; simp
    rw [hgrad_add, map_add]
    exact (ih₁.add ih₂).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  | mul_X P k ih =>
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k)
        (toDual ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single k (1 : ℝ))) x := by
      rw [hcoord_fun k]
      exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt
    refine ((ih.mul hcoord).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)).congr_fderiv ?_
    have hpderiv_X (i : Fin n) :
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i (MvPolynomial.X k)) =
          if i = k then (1 : ℝ) else 0 := by
      rw [MvPolynomial.pderiv_X]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    ext v
    simp only [add_apply, smul_apply, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, hpderiv_X]
    have hsingle : (∑ i : Fin n, v.ofLp i * (EuclideanSpace.single k (1 : ℝ)).ofLp i) =
        v.ofLp k := by
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro i _ hik; simp [EuclideanSpace.single, hik]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hmul_sum : (∑ i : Fin n, v.ofLp i *
        (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P) * x.ofLp k +
          MvPolynomial.eval (WithLp.ofLp x) P * (if i = k then (1 : ℝ) else 0))) =
        x.ofLp k * ∑ i : Fin n, v.ofLp i *
          MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P) +
        MvPolynomial.eval (WithLp.ofLp x) P * v.ofLp k := by
      have h1 : ∀ i : Fin n, v.ofLp i *
          (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P) * x.ofLp k +
            MvPolynomial.eval (WithLp.ofLp x) P * (if i = k then (1 : ℝ) else 0)) =
          x.ofLp k * (v.ofLp i * MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P)) +
            MvPolynomial.eval (WithLp.ofLp x) P *
              (v.ofLp i * (if i = k then (1 : ℝ) else 0)) := fun i ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    change MvPolynomial.eval (WithLp.ofLp x) P *
        (∑ i : Fin n, v.ofLp i * (EuclideanSpace.single k (1 : ℝ)).ofLp i) +
      x.ofLp k * ∑ i : Fin n, v.ofLp i *
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i P) = _
    rw [hsingle, hmul_sum]
    ring

private lemma eval_aeval_mv_n {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P k ih => simp [ih]

private lemma gradQ_mul (F G : MvPolynomial (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradQ (F * G) y =
      MvPolynomial.eval (WithLp.ofLp y) G • gradQ F y +
        MvPolynomial.eval (WithLp.ofLp y) F • gradQ G y := by
  ext i
  fin_cases i <;>
    simp [gradQ_ofLp_zero, gradQ_ofLp_one] <;> ring

private lemma factor_split_of_isConnected {Fset : Set (EuclideanSpace ℝ (Fin 2))}
    (hconn : IsConnected Fset) {A B : MvPolynomial (Fin 2) ℝ}
    (hzero : ∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) (A * B) = 0)
    (hgrad : ∀ y ∈ Fset, gradQ (A * B) y ≠ 0) :
    ((∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) A = 0) ∧
      (∀ y ∈ Fset, gradQ A y ≠ 0) ∧
      (∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) B ≠ 0)) ∨
    ((∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) B = 0) ∧
      (∀ y ∈ Fset, gradQ B y ≠ 0) ∧
      (∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) A ≠ 0)) := by
  have hcont (P : MvPolynomial (Fin 2) ℝ) :
      Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (WithLp.ofLp y) P) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasGradientAt_mvEval_n P y).differentiableAt.continuousAt
  let UA : Set (EuclideanSpace ℝ (Fin 2)) := {y | MvPolynomial.eval (WithLp.ofLp y) B ≠ 0}
  let UB : Set (EuclideanSpace ℝ (Fin 2)) := {y | MvPolynomial.eval (WithLp.ofLp y) A ≠ 0}
  have hUA_open : IsOpen UA := isOpen_ne.preimage (hcont B)
  have hUB_open : IsOpen UB := isOpen_ne.preimage (hcont A)
  have hsub : Fset ⊆ UA ∪ UB := fun y hy ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, UA, UB, not_or, not_not] at hnot
    apply hgrad y hy
    rw [gradQ_mul, hnot.1, hnot.2, zero_smul, zero_smul, add_zero]
  have hdisj : Fset ∩ (UA ∩ UB) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, UA, UB, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hy hB hA
    have hz := hzero y hy
    rw [MvPolynomial.eval_mul] at hz
    exact mul_ne_zero hA hB hz
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected UA UB hUA_open hUB_open
      hsub hdisj with hA | hB
  · left
    have hB_nz : ∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) B ≠ 0 := fun y hy ↦ hA hy
    have hA_z : ∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) A = 0 := fun y hy ↦ by
      have hz := hzero y hy
      rw [MvPolynomial.eval_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_right (hB_nz y hy)
    refine ⟨hA_z, fun y hy hgrad0 ↦ hgrad y hy ?_, hB_nz⟩
    rw [gradQ_mul, hgrad0, smul_zero, zero_add, hA_z y hy, zero_smul]
  · right
    have hA_nz : ∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) A ≠ 0 := fun y hy ↦ hB hy
    have hB_z : ∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) B = 0 := fun y hy ↦ by
      have hz := hzero y hy
      rw [MvPolynomial.eval_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (hA_nz y hy)
    refine ⟨hB_z, fun y hy hgrad0 ↦ hgrad y hy ?_, hA_nz⟩
    rw [gradQ_mul, hgrad0, smul_zero, add_zero, hB_z y hy, zero_smul]

private lemma exists_irreducible_factor_on_connected {Fset : Set (EuclideanSpace ℝ (Fin 2))}
    (hconn : IsConnected Fset) (l : List (MvPolynomial (Fin 2) ℝ))
    (hl : ∀ R ∈ l, Irreducible R)
    (u : MvPolynomial (Fin 2) ℝ) (hu : IsUnit u)
    (hzero : ∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) (u * l.prod) = 0)
    (hgrad : ∀ y ∈ Fset, gradQ (u * l.prod) y ≠ 0) :
    ∃ R : MvPolynomial (Fin 2) ℝ, Irreducible R ∧
      (∀ y ∈ Fset, MvPolynomial.eval (WithLp.ofLp y) R = 0) ∧
      (∀ y ∈ Fset, gradQ R y ≠ 0) := by
  induction l generalizing u with
  | nil =>
    exfalso
    obtain ⟨y₀, hy₀⟩ := hconn.nonempty
    obtain ⟨r, hr, hu_eq⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
    have hz := hzero y₀ hy₀
    rw [List.prod_nil, mul_one, hu_eq, MvPolynomial.eval_C] at hz
    exact hr.ne_zero hz
  | cons R tl ih =>
    have hmul : u * (R :: tl).prod = R * (u * tl.prod) := by rw [List.prod_cons]; ring
    rw [hmul] at hzero hgrad
    rcases factor_split_of_isConnected hconn hzero hgrad with ⟨hRz, hRgrad, _⟩ | ⟨hBz, hBgrad, _⟩
    · exact ⟨R, hl R (by simp), hRz, hRgrad⟩
    · exact ih (fun S hS ↦ hl S (by simp [hS])) u hu hBz hBgrad

private noncomputable def realPartPoly (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re

private noncomputable def conjPolyHom : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

private lemma conjPolyHom_involutive (P : MvPolynomial (Fin 2) ℂ) :
    conjPolyHom (conjPolyHom P) = P := by
  dsimp [conjPolyHom]
  rw [MvPolynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z; simp
  rw [hcomp, MvPolynomial.map_id]

private lemma conjPolyHom_map_ofReal (P : MvPolynomial (Fin 2) ℝ) :
    conjPolyHom (MvPolynomial.map Complex.ofRealHom P) =
      MvPolynomial.map Complex.ofRealHom P := by
  dsimp [conjPolyHom]
  rw [MvPolynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r; simp
  rw [hcomp]

private lemma map_ofReal_realPartPoly_of_conj_eq {P : MvPolynomial (Fin 2) ℂ}
    (hP : conjPolyHom P = P) :
    MvPolynomial.map Complex.ofRealHom (realPartPoly P) = P := by
  ext m
  rw [MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe]
  simp only [realPartPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have him : (P.coeff m).im = 0 := by
    have hc := congrArg (fun Q : MvPolynomial (Fin 2) ℂ ↦ Q.coeff m) hP
    dsimp [conjPolyHom] at hc
    rw [MvPolynomial.coeff_map, starRingEnd_apply] at hc
    have him' := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m
      (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun hnot ↦ absurd hm hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Complex.ext rfl (by simpa using him.symm)
  · rw [Finset.sum_eq_zero]
    · have hm0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [hm0]
    · intro n hn
      exact ite_eq_right_iff.mpr fun hnm ↦ absurd (by subst hnm; exact hn) hm

private lemma dvd_real_of_dvd_map_ofReal {S R : MvPolynomial (Fin 2) ℝ}
    (hR : R ≠ 0)
    (hdvd : MvPolynomial.map Complex.ofRealHom S ∣ MvPolynomial.map Complex.ofRealHom R) :
    S ∣ R := by
  obtain ⟨T, hT⟩ := hdvd
  have hS_ne : MvPolynomial.map Complex.ofRealHom S ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hT
    apply hR
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [map_zero]
    exact hT
  have hT_conj : conjPolyHom T = T := by
    have hmul : MvPolynomial.map Complex.ofRealHom S * conjPolyHom T =
        MvPolynomial.map Complex.ofRealHom S * T := by
      calc MvPolynomial.map Complex.ofRealHom S * conjPolyHom T
          = conjPolyHom (MvPolynomial.map Complex.ofRealHom S) * conjPolyHom T := by
            rw [conjPolyHom_map_ofReal]
        _ = conjPolyHom (MvPolynomial.map Complex.ofRealHom S * T) := (map_mul _ _ _).symm
        _ = conjPolyHom (MvPolynomial.map Complex.ofRealHom R) := by rw [← hT]
        _ = MvPolynomial.map Complex.ofRealHom R := conjPolyHom_map_ofReal R
        _ = MvPolynomial.map Complex.ofRealHom S * T := hT
    exact mul_left_cancel₀ hS_ne hmul
  refine ⟨realPartPoly T, ?_⟩
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_mul, map_ofReal_realPartPoly_of_conj_eq hT_conj, hT]

private lemma eval_conjPolyHom_real {P : MvPolynomial (Fin 2) ℂ} (y : Fin 2 → ℝ) :
    MvPolynomial.eval (fun i ↦ (y i : ℂ)) (conjPolyHom P) =
      star (MvPolynomial.eval (fun i ↦ (y i : ℂ)) P) := by
  dsimp [conjPolyHom]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P k ih => simp [ih]

private lemma eval_map_ofReal (P : MvPolynomial (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    MvPolynomial.eval (fun i ↦ (y i : ℂ)) (MvPolynomial.map Complex.ofRealHom P) =
      (MvPolynomial.eval y P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P k ih => simp [ih]

private lemma irreducible_map_ofReal_of_real_irreducible
    {R : MvPolynomial (Fin 2) ℝ} (hR_irr : Irreducible R)
    {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀_zero : MvPolynomial.eval (WithLp.ofLp y₀) R = 0)
    (hy₀_grad : gradQ R y₀ ≠ 0) :
    Irreducible (MvPolynomial.map Complex.ofRealHom R) := by
  let Rℂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.map Complex.ofRealHom R
  have hR_ne : R ≠ 0 := hR_irr.ne_zero
  have hRℂ_ne : Rℂ ≠ 0 := fun h0 ↦ hR_ne (MvPolynomial.map_injective Complex.ofRealHom
    Complex.ofReal_injective (by simpa [Rℂ] using h0))
  let z₀ : Fin 2 → ℂ := fun i ↦ (y₀.ofLp i : ℂ)
  have hz₀_R : MvPolynomial.eval z₀ Rℂ = 0 := by
    dsimp [Rℂ, z₀]
    rw [eval_map_ofReal, hy₀_zero, Complex.ofReal_zero]
  have hRℂ_nu : ¬ IsUnit Rℂ := by
    intro hu
    obtain ⟨c, hc, hRc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
    exact hc.ne_zero (by simpa [hRc] using hz₀_R)
  obtain ⟨A, hA_irr, hA_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hRℂ_nu hRℂ_ne
  let conjEquiv : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
    { toFun := conjPolyHom, invFun := conjPolyHom,
      left_inv := conjPolyHom_involutive, right_inv := conjPolyHom_involutive,
      map_mul' := conjPolyHom.map_mul, map_add' := conjPolyHom.map_add }
  have hconjA_irr : Irreducible (conjPolyHom A) := by
    change Irreducible (conjEquiv A)
    refine ⟨fun hu ↦ hA_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · rw [← conjEquiv.symm_apply_apply A]; exact hu.map conjEquiv.symm.toRingHom.toMonoidHom
    · have hmul : A = conjEquiv.symm a * conjEquiv.symm b := by
        rw [← map_mul, ← hab, conjEquiv.symm_apply_apply]
      rcases hA_irr.isUnit_or_isUnit hmul with ha | hb
      · left; rw [← conjEquiv.apply_symm_apply a]; exact ha.map conjEquiv.toRingHom.toMonoidHom
      · right; rw [← conjEquiv.apply_symm_apply b]; exact hb.map conjEquiv.toRingHom.toMonoidHom
  have hconjA_dvd : conjPolyHom A ∣ Rℂ := by
    obtain ⟨K, hK⟩ := hA_dvd
    refine ⟨conjPolyHom K, ?_⟩
    calc Rℂ = conjPolyHom Rℂ := (conjPolyHom_map_ofReal R).symm
      _ = conjPolyHom (A * K) := by rw [hK]
      _ = conjPolyHom A * conjPolyHom K := map_mul _ _ _
  by_cases hassoc : Associated (conjPolyHom A) A
  · obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hc, hu_eq⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp u.isUnit
    have hconjA_mul : conjPolyHom A * MvPolynomial.C c = A := by rw [← hu_eq, hu]
    have hconjA_eq : conjPolyHom A = MvPolynomial.C c⁻¹ * A := by
      calc conjPolyHom A = conjPolyHom A * MvPolynomial.C (c * c⁻¹) := by
            rw [mul_inv_cancel₀ hc.ne_zero, map_one, mul_one]
        _ = (conjPolyHom A * MvPolynomial.C c) * MvPolynomial.C c⁻¹ := by
            rw [map_mul, mul_assoc]
        _ = MvPolynomial.C c⁻¹ * A := by rw [hconjA_mul, mul_comm]
    let d : ℂ := c⁻¹
    have hd_norm : star d * d = 1 := by
      have h1 : A = MvPolynomial.C (star d * d) * A := by
        calc A = conjPolyHom (conjPolyHom A) := (conjPolyHom_involutive A).symm
          _ = conjPolyHom (MvPolynomial.C d * A) := by rw [hconjA_eq]
          _ = conjPolyHom (MvPolynomial.C d) * conjPolyHom A := map_mul _ _ _
          _ = MvPolynomial.C (star d) * (MvPolynomial.C d * A) := by
              rw [hconjA_eq]; dsimp [conjPolyHom]; rw [MvPolynomial.map_C]
          _ = MvPolynomial.C (star d * d) * A := by rw [← mul_assoc, ← map_mul]
      have hC1 : (MvPolynomial.C (star d * d) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 1 := by
        apply mul_right_cancel₀ hA_irr.ne_zero
        rw [map_one, one_mul, ← h1]
      exact MvPolynomial.C_injective _ _ hC1
    let lam : ℂ := if d = -1 then Complex.I else 1 + d
    have hlam_ne : lam ≠ 0 := by
      dsimp [lam]
      split_ifs with hd1
      · exact Complex.I_ne_zero
      · intro h0; apply hd1; linear_combination h0
    have hlam_eq : star lam * d = lam := by
      dsimp [lam]
      split_ifs with hd1
      · rw [hd1]; simp
      · calc star (1 + d) * d = (1 + star d) * d := by simp
          _ = d + star d * d := by ring
          _ = d + 1 := by rw [hd_norm]
          _ = 1 + d := add_comm d 1
    let A₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C lam * A
    have hA₁_conj : conjPolyHom A₁ = A₁ := by
      dsimp [A₁]
      rw [map_mul]
      have hC : conjPolyHom (MvPolynomial.C lam) = MvPolynomial.C (star lam) := by
        dsimp [conjPolyHom]; rw [MvPolynomial.map_C]
      rw [hC, hconjA_eq, ← mul_assoc, ← map_mul, hlam_eq]
    let Aℝ : MvPolynomial (Fin 2) ℝ := realPartPoly A₁
    have hAℝ_map : MvPolynomial.map Complex.ofRealHom Aℝ = A₁ :=
      map_ofReal_realPartPoly_of_conj_eq hA₁_conj
    have hA₁_dvd : A₁ ∣ Rℂ := by
      obtain ⟨K, hK⟩ := hA_dvd
      refine ⟨MvPolynomial.C lam⁻¹ * K, ?_⟩
      dsimp [A₁]
      rw [mul_assoc, mul_left_comm A, ← mul_assoc (MvPolynomial.C lam), ← map_mul,
        mul_inv_cancel₀ hlam_ne, map_one, one_mul, hK]
    have hAℝ_dvd : Aℝ ∣ R := dvd_real_of_dvd_map_ofReal hR_ne (hAℝ_map.symm ▸ hA₁_dvd)
    obtain ⟨Tℝ, hTℝ⟩ := hAℝ_dvd
    rcases hR_irr.isUnit_or_isUnit hTℝ with hAu | hTu
    · exfalso
      have hA₁u : IsUnit A₁ := by
        rw [← hAℝ_map]
        exact hAu.map (MvPolynomial.map Complex.ofRealHom).toMonoidHom
      have hlamu : IsUnit (MvPolynomial.C lam⁻¹ : MvPolynomial (Fin 2) ℂ) :=
        (isUnit_iff_ne_zero.mpr (inv_ne_zero hlam_ne)).map
          (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ).toMonoidHom
      have hA_eq : A = MvPolynomial.C lam⁻¹ * A₁ := by
        dsimp [A₁]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam_ne, map_one, one_mul]
      exact hA_irr.not_isUnit (hA_eq ▸ hlamu.mul hA₁u)
    · have hTℂu : IsUnit (MvPolynomial.map Complex.ofRealHom Tℝ) :=
        hTu.map (MvPolynomial.map Complex.ofRealHom).toMonoidHom
      have hlam_u : IsUnit (MvPolynomial.C lam : MvPolynomial (Fin 2) ℂ) :=
        (isUnit_iff_ne_zero.mpr hlam_ne).map
          (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ).toMonoidHom
      have hR_eq : Rℂ = A * (MvPolynomial.C lam * MvPolynomial.map Complex.ofRealHom Tℝ) := by
        calc Rℂ = MvPolynomial.map Complex.ofRealHom (Aℝ * Tℝ) := by rw [← hTℝ]
          _ = A₁ * MvPolynomial.map Complex.ofRealHom Tℝ := by rw [map_mul, hAℝ_map]
          _ = A * (MvPolynomial.C lam * MvPolynomial.map Complex.ofRealHom Tℝ) := by
              dsimp [A₁]; ring
      obtain ⟨uT, huT⟩ := hlam_u.mul hTℂu
      have hassoc' : Associated A Rℂ := ⟨uT, by rw [huT, ← hR_eq]⟩
      exact hassoc'.irreducible hA_irr
  · exfalso
    have hconjA_prime : Prime (conjPolyHom A) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hconjA_irr
    obtain ⟨K₁, hK₁⟩ := hA_dvd
    have hnot_dvd : ¬ conjPolyHom A ∣ A := fun hd ↦
      hassoc ((hconjA_irr.dvd_irreducible_iff_associated hA_irr).mp hd)
    obtain ⟨K₂, hK₂⟩ := (hconjA_prime.dvd_or_dvd (hK₁ ▸ hconjA_dvd)).resolve_left hnot_dvd
    let Sℂ : MvPolynomial (Fin 2) ℂ := A * conjPolyHom A
    have hS_dvd : Sℂ ∣ Rℂ := ⟨K₂, by rw [hK₁, hK₂]; dsimp [Sℂ]; ring⟩
    have hS_conj : conjPolyHom Sℂ = Sℂ := by
      dsimp [Sℂ]; rw [map_mul, conjPolyHom_involutive, mul_comm]
    let Sℝ : MvPolynomial (Fin 2) ℝ := realPartPoly Sℂ
    have hSℝ_map : MvPolynomial.map Complex.ofRealHom Sℝ = Sℂ :=
      map_ofReal_realPartPoly_of_conj_eq hS_conj
    obtain ⟨Tℝ, hTℝ⟩ := dvd_real_of_dvd_map_ofReal hR_ne (hSℝ_map.symm ▸ hS_dvd)
    rcases hR_irr.isUnit_or_isUnit hTℝ with hSu | hTu
    · have hSℂu : IsUnit Sℂ := by
        rw [← hSℝ_map]
        exact hSu.map (MvPolynomial.map Complex.ofRealHom).toMonoidHom
      exact hA_irr.not_isUnit (isUnit_of_mul_isUnit_left hSℂu)
    · obtain ⟨r₀, hr₀, hTℝ_eq⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hTu
      have hRℂ_eq : Rℂ = MvPolynomial.C (r₀ : ℂ) * A * conjPolyHom A := by
        calc Rℂ = MvPolynomial.map Complex.ofRealHom (Sℝ * Tℝ) := by rw [← hTℝ]
          _ = Sℂ * MvPolynomial.map Complex.ofRealHom Tℝ := by rw [map_mul, hSℝ_map]
          _ = MvPolynomial.C (r₀ : ℂ) * A * conjPolyHom A := by
              rw [hTℝ_eq, MvPolynomial.map_C, Complex.ofRealHom_eq_coe]
              dsimp [Sℂ]; ring
      have hz₀_prod : (r₀ : ℂ) * MvPolynomial.eval z₀ A *
          star (MvPolynomial.eval z₀ A) = 0 := by
        have h := hz₀_R
        rwa [hRℂ_eq, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
          eval_conjPolyHom_real] at h
      have hz₀_A : MvPolynomial.eval z₀ A = 0 := by
        have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne_zero
        rcases mul_eq_zero.mp hz₀_prod with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left hr₀c
        · exact star_eq_zero.mp h2
      have hz₀_cA : MvPolynomial.eval z₀ (conjPolyHom A) = 0 := by
        rw [eval_conjPolyHom_real, hz₀_A, star_zero]
      have hder0 : ∀ i : Fin 2,
          MvPolynomial.eval (WithLp.ofLp y₀) (MvPolynomial.pderiv i R) = 0 := fun i ↦ by
        have hderℂ : MvPolynomial.eval z₀ (MvPolynomial.pderiv i Rℂ) = 0 := by
          rw [hRℂ_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C]
          simp [hz₀_A, hz₀_cA]
        dsimp [Rℂ] at hderℂ
        rw [MvPolynomial.pderiv_map] at hderℂ
        dsimp [z₀] at hderℂ
        rw [eval_map_ofReal] at hderℂ
        exact Complex.ofReal_eq_zero.mp hderℂ
      apply hy₀_grad
      ext i
      fin_cases i <;> simp [gradQ_ofLp_zero, gradQ_ofLp_one, hder0]

private lemma isSmoothSemiAlgebraicBoundary_section_two {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K)
    (hSmooth : IsSmoothSemiAlgebraicBoundary K)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ interior K)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] W) :
    IsSmoothSemiAlgebraicBoundary
      {y : EuclideanSpace ℝ (Fin 2) | p + (e y : EuclideanSpace ℝ (Fin n)) ∈ K} := by
  let E := EuclideanSpace ℝ (Fin n)
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let K_sec : Set E₂ := {y : E₂ | p + (e y : E) ∈ K}
  have hK_eq : K_sec = e.symm '' Convex.twoDimAffineSection K p W := section_eq_image_symm K p e
  have hK_sec : Convex.IsConvexBody K_sec := by
    rw [hK_eq]
    exact (hK.twoDimAffineSection hp W).image_affineEquiv e.symm.toLinearEquiv.toAffineEquiv
  obtain ⟨Q, _, hQ_zero, hQ_grad⟩ := isSmoothSemiAlgebraicBoundary_iff.mp hSmooth
  let coordPoly : Fin n → MvPolynomial (Fin 2) ℝ := fun i ↦
    MvPolynomial.C (p.ofLp i) +
      MvPolynomial.C ((e (EuclideanSpace.single 0 (1 : ℝ)) : E).ofLp i) * MvPolynomial.X 0 +
      MvPolynomial.C ((e (EuclideanSpace.single 1 (1 : ℝ)) : E).ofLp i) * MvPolynomial.X 1
  let Q_sec : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval coordPoly Q
  have hcoord_eval (y : E₂) (i : Fin n) :
      MvPolynomial.eval (WithLp.ofLp y) (coordPoly i) = (p + (e y : E)).ofLp i := by
    have hy_decomp : y =
        y.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) +
          y.ofLp 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext k
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      fin_cases k <;> simp [EuclideanSpace.single]
    have he_decomp : (e y : E) =
        y.ofLp 0 • (e (EuclideanSpace.single 0 (1 : ℝ)) : E) +
          y.ofLp 1 • (e (EuclideanSpace.single 1 (1 : ℝ)) : E) := by
      conv_lhs => rw [hy_decomp, map_add, map_smul, map_smul]
      rfl
    rw [PiLp.add_apply, he_decomp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp [coordPoly, add_assoc, mul_comm]
  have hQsec_eval (y : E₂) :
      MvPolynomial.eval (WithLp.ofLp y) Q_sec =
        MvPolynomial.eval (WithLp.ofLp (p + (e y : E))) Q := by
    dsimp [Q_sec]
    rw [eval_aeval_mv_n]
    exact congrArg (fun x : Fin n → ℝ ↦ MvPolynomial.eval x Q) (funext (hcoord_eval y))
  have hQsec_zero : ∀ y ∈ frontier K_sec, MvPolynomial.eval (WithLp.ofLp y) Q_sec = 0 :=
    fun y hy ↦ by rw [hQsec_eval y]; exact hQ_zero _ ((frontier_section_iff hK hp e y).mp hy)
  have hQsec_grad : ∀ y ∈ frontier K_sec, gradQ Q_sec y ≠ 0 := fun y hy ↦ by
    let x : E := p + (e y : E)
    have hx_fr : x ∈ frontier K := (frontier_section_iff hK hp e y).mp hy
    let fK : E → ℝ := fun z ↦ MvPolynomial.eval (WithLp.ofLp z) Q
    have hfK_grad_at := hasGradientAt_mvEval_n Q x
    have hfK_diff : DifferentiableAt ℝ fK x := hfK_grad_at.differentiableAt
    have hfK_grad : ∇ fK x ≠ 0 := by
      rw [hfK_grad_at.gradient]
      obtain ⟨i, hi⟩ := hQ_grad x hx_fr
      intro h0
      exact hi (by simpa using congrArg (fun v : E ↦ v.ofLp i) h0)
    have htrans := inner_gradient_ne_zero_of_mem_frontier_convexBody hK hp hx_fr isOpen_univ
      (Set.mem_univ x) hfK_diff hfK_grad (fun z ⟨_, hz⟩ ↦ hQ_zero z hz)
    rw [show x - p = (e y : E) from add_sub_cancel_left p (e y : E)] at htrans
    have hgrad_sec : HasGradientAt (fun z : E₂ ↦ fK (p + (e z : E))) (gradQ Q_sec y) y := by
      have heq : (fun z : E₂ ↦ fK (p + (e z : E))) =
          fun z : E₂ ↦ MvPolynomial.eval (WithLp.ofLp z) Q_sec := by
        ext z; exact (hQsec_eval z).symm
      rw [heq]
      have hgrad_eq : (WithLp.toLp 2 fun i : Fin 2 ↦
          MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.pderiv i Q_sec)) = gradQ Q_sec y := by
        ext i; fin_cases i <;> simp [gradQ_ofLp_zero, gradQ_ofLp_one]
      exact hgrad_eq ▸ hasGradientAt_mvEval_n Q_sec y
    have hinner_eq := inner_gradient_comp_section_eq e hfK_diff hgrad_sec
    intro h0
    apply htrans
    rw [hinner_eq, h0, inner_zero_left]
  have hconn : IsConnected (frontier K_sec) := isConnected_frontier_convexBody_two hK_sec
  have hQsec_ne : Q_sec ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hconn.nonempty
    intro h0
    apply hQsec_grad y₀ hy₀
    rw [h0]
    ext i; fin_cases i <;> simp [gradQ_ofLp_zero, gradQ_ofLp_one]
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQsec_ne
  let fs := (UniqueFactorizationMonoid.factors Q_sec).toList
  have hfs_irr : ∀ R ∈ fs, Irreducible R := fun R hR ↦
    UniqueFactorizationMonoid.irreducible_of_factor R ((Multiset.mem_toList).mp hR)
  have hprod_eq : (u : MvPolynomial (Fin 2) ℝ) * fs.prod = Q_sec := by
    simpa [fs, Multiset.prod_toList, mul_comm] using hu
  obtain ⟨R, hR_irr, hR_zero, hR_grad⟩ := exists_irreducible_factor_on_connected hconn fs hfs_irr
    u u.isUnit (by simpa [hprod_eq] using hQsec_zero) (by simpa [hprod_eq] using hQsec_grad)
  obtain ⟨y₀, hy₀⟩ := hconn.nonempty
  exact isSmoothSemiAlgebraicBoundary_iff.mpr
    ⟨R, irreducible_map_ofReal_of_real_irreducible hR_irr (hR_zero y₀ hy₀) (hR_grad y₀ hy₀),
      hR_zero, fun y hy ↦ (gradQ_ne_zero_iff R y).mp (hR_grad y hy)⟩

end AlgebraicSectionInheritance

/-! ### 3. Transport Helpers, Main Theorem (`\label{T:Main2}`), and Remark (`\label{R:R}`) -/

section MainAndRemark

private lemma isEllipsoid_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {S : Set E} (hS : Convex.IsEllipsoid S) :
    Convex.IsEllipsoid (e '' S) := by
  obtain ⟨f, rfl⟩ := Convex.isEllipsoid_iff.mp hS
  refine Convex.isEllipsoid_iff.mpr
    ⟨(e.symm.toLinearEquiv.toAffineEquiv.trans f).trans e.toLinearEquiv.toAffineEquiv, ?_⟩
  ext y
  simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨e x, by rwa [e.norm_map], by rw [e.symm_apply_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f (e.symm x), ⟨e.symm x, by rwa [e.symm.norm_map], rfl⟩, rfl⟩

/-- **Main Theorem (`\label{T:Main2}` of `arXiv:2102.12275v1`)**:
Let $K \subset \mathbb{R}^n$ ($n \ge 2$) be a convex body with smooth semi-algebraic boundary.
If $K$ has radical-polynomial chords of order $m$, then $K$ is an affine ellipsoid, and
consequently has radical-polynomial chords of order $2$. -/
theorem theorem_main2 {n m : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K)
    (hSmooth : IsSmoothSemiAlgebraicBoundary K)
    (hRad : HasRadicalPolynomialChords K m) :
    Convex.IsEllipsoid K ∧ HasRadicalPolynomialChords K 2 := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have hEll : Convex.IsEllipsoid K := by
    refine Convex.isEllipsoid_of_forall_twoDim_affine_section hdim hK fun p hp W hW ↦ ?_
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] W :=
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))).equiv (stdOrthonormalBasis ℝ W)
        (finCongr (by simp [hW]))
    let E := EuclideanSpace ℝ (Fin n)
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let K_sec : Set E₂ := {y : E₂ | p + (e y : E) ∈ K}
    have hK_eq : K_sec = e.symm '' Convex.twoDimAffineSection K p W :=
      section_eq_image_symm K p e
    have hK_sec : Convex.IsConvexBody K_sec := by
      rw [hK_eq]
      exact (hK.twoDimAffineSection hp W).image_affineEquiv e.symm.toLinearEquiv.toAffineEquiv
    have hSmooth_sec : IsSmoothSemiAlgebraicBoundary K_sec :=
      isSmoothSemiAlgebraicBoundary_section_two hK hSmooth hp e
    have hRad_sec : HasRadicalPolynomialChords K_sec m := by
      refine hasRadicalPolynomialChords_iff.mpr
        ⟨(hasRadicalPolynomialChords_iff.mp hRad).1, fun y₀ v ξ hv hξ ⟨s₀, hs₀⟩ ↦ ?_⟩
      let p₀ : E := p + (e y₀ : E)
      let vE : E := (e v : E)
      let ξE : E := (e ξ : E)
      have hvE : ‖vE‖ = 1 := by change ‖(e v : W)‖ = 1; rw [e.norm_map, hv]
      have hξE : ‖ξE‖ = 1 := by change ‖(e ξ : W)‖ = 1; rw [e.norm_map, hξ]
      have hs₀E : p₀ + s₀ • vE ∈ interior K := by
        have hmem := (mem_interior_section_iff hK hp e (y₀ + s₀ • v)).mp hs₀
        have heq : p + (e (y₀ + s₀ • v) : E) = p₀ + s₀ • vE := by
          rw [map_add, map_smul]
          change p + ((e y₀ : E) + s₀ • (e v : E)) = p₀ + s₀ • vE
          dsimp [p₀, vE]; abel
        rwa [← heq]
      obtain ⟨δ, hδ, P, hP⟩ :=
        (hasRadicalPolynomialChords_iff.mp hRad).2 p₀ vE ξE hvE hξE ⟨s₀, hs₀E⟩
      refine ⟨δ, hδ, P, fun t ht ↦ ?_⟩
      have hlen : chordLength K_sec (y₀ + t • ξ) v = chordLength K (p₀ + t • ξE) vE := by
        rw [chordLength_apply, chordLength_apply]
        congr 1; ext s
        have heq : p + (e ((y₀ + t • ξ) + s • v) : E) = (p₀ + t • ξE) + s • vE := by
          rw [map_add, map_add, map_smul, map_smul]
          change p + ((e y₀ : E) + t • (e ξ : E) + s • (e v : E)) = (p₀ + t • ξE) + s • vE
          dsimp [p₀, vE, ξE]; abel
        change (p + (e ((y₀ + t • ξ) + s • v) : E) ∈ K) ↔ ((p₀ + t • ξE) + s • vE ∈ K)
        rw [heq]
      rw [hlen]
      exact hP t ht
    have hEll_sec : Convex.IsEllipsoid K_sec := (theorem_main2_two hK_sec hSmooth_sec hRad_sec).1
    have hsec_eq : Convex.twoDimAffineSection K p W = e '' K_sec := by
      rw [hK_eq, ← Set.image_comp]; ext w; simp
    rw [hsec_eq]
    exact isEllipsoid_of_linearIsometryEquiv e hEll_sec
  exact ⟨hEll, hasRadicalPolynomialChords_two_of_isEllipsoid hEll⟩

/-- **Conjecture 1.1 of `arXiv:2102.12275v1` (`CHORDS-proc1.tex:135-137`)**: every compact
connected body $K \subset \mathbb{R}^n$ with nonempty interior,
$K = \overline{\mathrm{int}(K)}$, and $C^\infty$ boundary admitting a radical-polynomial Radon
transform of some order $m \ge 1$ is an ellipsoid.

In Mathlib's `WithTop ℕ∞`, `(⊤ : WithTop ℕ∞)` denotes real-analytic ($C^\omega$) regularity,
whereas `((⊤ : ℕ∞) : WithTop ℕ∞)` (`∞`) denotes smooth ($C^\infty$) regularity. This definition
uses `((⊤ : ℕ∞) : WithTop ℕ∞)` to capture the $C^\infty$ boundary hypothesis of Conjecture 1.1
faithfully, rather than the stronger real-analytic `⊤ = ω` regularity used in
`MeasureTheory.RadicalPolynomialSectionalConjecture`. -/
@[expose]
def RadicalPolynomialSectionalConjecture (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K → (interior K).Nonempty → IsConnected K → closure (interior K) = K →
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K) →
      (∃ m : ℕ, MeasureTheory.HasRadicalPolynomialRadonTransform K m) →
      Convex.IsEllipsoid K

private lemma radicalPolynomialSectionalConjecture_imp_analytic (n : ℕ)
    (h : RadicalPolynomialSectionalConjecture n) :
    MeasureTheory.RadicalPolynomialSectionalConjecture n :=
  (MeasureTheory.radicalPolynomialSectionalConjecture_iff n).mpr
    fun K hcomp hne hconn hcl hsm hrad ↦
      h K hcomp hne hconn hcl (hsm.of_le le_top) hrad

/-- Non-vacuity witness for `RadicalPolynomialSectionalConjecture n`: for every $n \ge 1$, the
closed unit ball $\overline{B}(0, 1) \subset \mathbb{R}^n$ satisfies all hypotheses (with
genuine $C^\infty$ boundary regularity `((⊤ : ℕ∞) : WithTop ℕ∞)`) and the conclusion of
`RadicalPolynomialSectionalConjecture n`. -/
theorem closedBall_zero_one_satisfies_radicalPolynomialSectionalConjecture
    {n : ℕ} (hn : 1 ≤ n) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
    IsCompact K ∧ (interior K).Nonempty ∧ IsConnected K ∧ closure (interior K) = K ∧
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K) ∧
      (∃ m : ℕ, MeasureTheory.HasRadicalPolynomialRadonTransform K m) ∧
      Convex.IsEllipsoid K := by
  intro K
  obtain ⟨hcomp, hne, hconn, hcl, hsm, hrad, hell⟩ :=
    (MeasureTheory.closedBall_zero_one_satisfies_conjecture_hypotheses hn :
      IsCompact K ∧ (interior K).Nonempty ∧ IsConnected K ∧ closure (interior K) = K ∧
        EuclideanGeometry.HasSmoothBoundary (⊤ : WithTop ℕ∞) (interior K) ∧
        (∃ m : ℕ, MeasureTheory.HasRadicalPolynomialRadonTransform K m) ∧
        Convex.IsEllipsoid K)
  exact ⟨hcomp, hne, hconn, hcl, hsm.of_le le_top, hrad, hell⟩

/-- **Remark 1.2 (`\label{R:R}` of `arXiv:2102.12275v1`, convexity-repaired; see `README.md`,
`## Formalization Notes` §5)**:
Conditional on `RadicalPolynomialSectionalConjecture (k + 1)` for a fixed $1 \le k \le n - 1$,
if $K \subset \mathbb{R}^n$ is a convex body with $C^\infty$ boundary such that every
$(k + 1)$-dimensional affine cross-section of $K$ through an interior point admits a
radical-polynomial Radon transform (i.e., $k$-dimensional sectional volume function), then $K$ is
an ellipsoid.

As proved in `erratum_remark_k_sections_nonconvex_torus` (`ErrataWitnesses.lean`; see `README.md`,
`## Formalization Notes` §5), the direct slice-inheritance reduction in Remark 1.2 fails without
convexity because a smooth compact connected non-convex body can have $(k + 1)$-dimensional affine
slices through interior points that are disconnected or singular. Convexity of $K$ automatically
guarantees that every $(k + 1)$-dimensional slice through an interior point is compact, connected,
equals the closure of its interior, and intersects $\partial K$ transversally (by
`inner_gradient_ne_zero_of_mem_frontier_convexBody` applied to any local defining function of
$\mathrm{int}(K)$), so $C^\infty$ boundary regularity inherits to every $(k + 1)$-slice.
Extending each $2$-dimensional subspace $W_2$ to a $(k + 1)$-dimensional subspace $W \ge W_2$ and
slicing back to $W_2$ yields the conclusion via
`Convex.isEllipsoid_of_forall_twoDim_affine_section`. -/
theorem remark_k_sections {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hConj : RadicalPolynomialSectionalConjecture (k + 1))
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K)
    (hSmooth : EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K))
    (hRadSec : ∀ p ∈ interior K, ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ W = k + 1 →
      ∀ e : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] W,
        ∃ m : ℕ, MeasureTheory.HasRadicalPolynomialRadonTransform
          {y : EuclideanSpace ℝ (Fin (k + 1)) | p + (e y : EuclideanSpace ℝ (Fin n)) ∈ K} m) :
    Convex.IsEllipsoid K := by
  let E := EuclideanSpace ℝ (Fin n)
  have h2n : 2 ≤ n := by omega
  have hdim : 2 ≤ Module.finrank ℝ E := by simpa [E] using h2n
  have hK_cl_int : closure (interior K) = K :=
    (hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior).trans
      hK.isClosed.closure_eq
  have hfr_int_K : frontier (interior K) = frontier K := by
    rw [frontier, frontier, hK_cl_int, hK.isClosed.closure_eq, interior_interior]
  refine Convex.isEllipsoid_of_forall_twoDim_affine_section hdim hK fun p hp W₂ hW₂ ↦ ?_
  have h_orth_dim : Module.finrank ℝ W₂ + Module.finrank ℝ W₂ᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal W₂
  have hW₂_perp_dim : k - 1 ≤ Module.finrank ℝ W₂ᗮ := by
    have hE : Module.finrank ℝ E = n := by simp [E]
    omega
  let bPerp := stdOrthonormalBasis ℝ W₂ᗮ
  let v : Fin (k - 1) → E := fun j ↦ (bPerp (Fin.castLE hW₂_perp_dim j) : E)
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪((bPerp (Fin.castLE hW₂_perp_dim i) : W₂ᗮ) : E),
      (bPerp (Fin.castLE hW₂_perp_dim j) : W₂ᗮ)⟫_ℝ = if i = j then 1 else 0
    rw [← W₂ᗮ.coe_inner, (orthonormal_iff_ite.mp bPerp.orthonormal) _ _]
    simp [Fin.ext_iff]
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hU_dim : Module.finrank ℝ U = k - 1 := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hU_perp : U ≤ W₂ᗮ := Submodule.span_le.mpr fun x ⟨j, hj⟩ ↦ by
    rw [← hj]
    exact (bPerp (Fin.castLE hW₂_perp_dim j)).2
  let W : Submodule ℝ E := W₂ ⊔ U
  have hW₂_le : W₂ ≤ W := le_sup_left
  have hinf_bot : W₂ ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW₂, hxU⟩
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal W₂ x).mp (hU_perp hxU) x hxW₂)
  have hW_dim : Module.finrank ℝ W = k + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₂ U
    rw [hinf_bot, finrank_bot, add_zero, hW₂, hU_dim] at hsum
    dsimp [W]; omega
  let e : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] W :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (k + 1)))).equiv (stdOrthonormalBasis ℝ W)
      (finCongr (by simp [hW_dim]))
  let E_k1 := EuclideanSpace ℝ (Fin (k + 1))
  let K_sec : Set E_k1 := {y : E_k1 | p + (e y : E) ∈ K}
  have hK_eq : K_sec = e.symm '' Convex.twoDimAffineSection K p W :=
    section_eq_image_symm K p e
  have hK_sec : Convex.IsConvexBody K_sec := by
    rw [hK_eq]
    exact (hK.twoDimAffineSection hp W).image_affineEquiv e.symm.toLinearEquiv.toAffineEquiv
  have hK_sec_cl_int : closure (interior K_sec) = K_sec :=
    (hK_sec.convex.closure_interior_eq_closure_of_nonempty_interior
      hK_sec.nonempty_interior).trans hK_sec.isClosed.closure_eq
  have hfr_int_sec : frontier (interior K_sec) = frontier K_sec := by
    rw [frontier, frontier, hK_sec_cl_int, hK_sec.isClosed.closure_eq, interior_interior]
  have hSmooth_sec :
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K_sec) := by
    refine ⟨isOpen_interior, fun y₀ hy₀ ↦ ?_⟩
    have hy₀_fr : y₀ ∈ frontier K_sec := hfr_int_sec ▸ hy₀
    have hx₀_fr : p + (e y₀ : E) ∈ frontier (interior K) :=
      hfr_int_K ▸ ((frontier_section_iff hK hp e y₀).mp hy₀_fr)
    obtain ⟨_, U_ρ, ρ, hU_open, hx₀_U, hρ_smooth, hρ_grad, hρ_mem⟩ :=
      (EuclideanGeometry.hasSmoothBoundary_iff.mp hSmooth).2 _ hx₀_fr
    let φ : E_k1 → E := fun y ↦ p + (e y : E)
    let U_sec : Set E_k1 := φ ⁻¹' U_ρ
    let ρ_sec : E_k1 → ℝ := ρ ∘ φ
    have hφ_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
      change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y ↦ p + (W.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap) y)
      exact contDiff_const.add (ContinuousLinearMap.contDiff _)
    have hU_sec_open : IsOpen U_sec := hU_open.preimage hφ_contDiff.continuous
    have hy₀_U_sec : y₀ ∈ U_sec := hx₀_U
    have hρ_sec_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ_sec U_sec :=
      hρ_smooth.comp hφ_contDiff.contDiffOn (Set.mapsTo_preimage φ U_ρ)
    have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hρ_zero_on : ∀ z ∈ U_ρ ∩ frontier K, ρ z = 0 := fun z ⟨hzU, hzfr⟩ ↦ by
      have hz_int_fr : z ∈ frontier (interior K) := hfr_int_K ▸ hzfr
      have hz_cont : ContinuousAt ρ z :=
        (((hρ_smooth.of_le h1le).differentiableOn
          one_ne_zero).differentiableAt (hU_open.mem_nhds hzU)).continuousAt
      refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (le_of_not_gt fun hneg ↦ ?_)
      · obtain ⟨V, hVsub, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp
          (Filter.inter_mem (hU_open.mem_nhds hzU)
            (hz_cont.eventually (isOpen_Ioi.mem_nhds hpos)))
        obtain ⟨q, hqV, hqint⟩ := mem_closure_iff.mp hz_int_fr.1 V hVopen hzV
        exact not_lt_of_gt (hVsub hqV).2 ((hρ_mem q (hVsub hqV).1).mp hqint)
      · exact hz_int_fr.2 (by rw [isOpen_interior.interior_eq]; exact (hρ_mem z hzU).mpr hneg)
    have hρ_diff : DifferentiableAt ℝ ρ (φ y₀) :=
      ((hρ_smooth.of_le h1le).differentiableOn
        one_ne_zero).differentiableAt (hU_open.mem_nhds hx₀_U)
    have hρ_sec_diff : DifferentiableAt ℝ ρ_sec y₀ :=
      ((hρ_sec_smooth.of_le h1le).differentiableOn
        one_ne_zero).differentiableAt (hU_sec_open.mem_nhds hy₀_U_sec)
    have htrans := inner_gradient_ne_zero_of_mem_frontier_convexBody hK hp
      ((frontier_section_iff hK hp e y₀).mp hy₀_fr) hU_open hx₀_U hρ_diff hρ_grad hρ_zero_on
    rw [show φ y₀ - p = (e y₀ : E) from add_sub_cancel_left p (e y₀ : E)] at htrans
    have hinner_eq := inner_gradient_comp_section_eq e hρ_diff hρ_sec_diff.hasGradientAt
    have hρ_sec_grad : ∇ ρ_sec y₀ ≠ 0 := fun h0 ↦ by
      apply htrans
      rw [hinner_eq, h0, inner_zero_left]
    refine ⟨hy₀, U_sec, ρ_sec, hU_sec_open, hy₀_U_sec, hρ_sec_smooth, hρ_sec_grad,
      fun y hyU ↦ (mem_interior_section_iff hK hp e y).trans (hρ_mem (φ y) hyU)⟩
  have hEll_sec : Convex.IsEllipsoid K_sec :=
    hConj K_sec hK_sec.isCompact hK_sec.nonempty_interior
      (hK_sec.convex.isConnected hK_sec.nonempty) hK_sec_cl_int hSmooth_sec
      (hRadSec p hp W hW_dim e)
  have h0_sec : (0 : E_k1) ∈ interior K_sec :=
    (mem_interior_section_iff hK hp e 0).mpr (by simpa using hp)
  let W₂_k1 : Submodule ℝ E_k1 := W₂.comap (W.subtype.comp e.toLinearMap)
  have hEll_W₂_k1 : Convex.IsEllipsoid (Convex.twoDimAffineSection K_sec 0 W₂_k1) :=
    hEll_sec.twoDimAffineSection h0_sec W₂_k1
  let ι : W₂_k1 ≃ₗᵢ[ℝ] W₂ :=
    { toFun := fun u ↦ ⟨(e u.1 : E), u.2⟩
      invFun := fun w ↦ ⟨e.symm ⟨(w : E), hW₂_le w.2⟩, by
        change (W.subtype.comp e.toLinearMap) (e.symm ⟨(w : E), hW₂_le w.2⟩) ∈ W₂
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, e.apply_symm_apply]
        exact w.2⟩
      left_inv := fun u ↦ Subtype.ext (by
        change e.symm ⟨(e u.1 : E), hW₂_le u.2⟩ = u.1
        exact (e.symm_apply_eq).mpr (Subtype.ext rfl))
      right_inv := fun w ↦ Subtype.ext (by
        change (e (e.symm ⟨(w : E), hW₂_le w.2⟩) : E) = (w : E)
        rw [e.apply_symm_apply])
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      norm_map' := fun u ↦ by
        change ‖((e u.1 : W) : E)‖ = ‖(u.1 : E_k1)‖
        exact e.norm_map u.1 }
  have himg_W₂ :
      ι '' Convex.twoDimAffineSection K_sec 0 W₂_k1 = Convex.twoDimAffineSection K p W₂ := by
    ext w
    simp only [Set.mem_image, Convex.mem_twoDimAffineSection_iff, zero_add]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hw
      refine ⟨ι.symm w, ?_, ι.apply_symm_apply w⟩
      change p + (e (ι.symm w).1 : E) ∈ K
      have hew : (e (ι.symm w).1 : E) = (w : E) := by
        change (e (e.symm ⟨(w : E), hW₂_le w.2⟩) : E) = (w : E)
        rw [e.apply_symm_apply]
      rwa [hew]
  rw [← himg_W₂]
  exact isEllipsoid_of_linearIsometryEquiv ι hEll_W₂_k1

end MainAndRemark

/-! ### 4. Joint Higher-Dimensional Non-Vacuity Witness -/

section Witnesses

private lemma irreducible_sphere_mvPolynomial {n : ℕ} (hn : 2 ≤ n) :
    Irreducible (MvPolynomial.map Complex.ofRealHom
      ((∑ i : Fin n, MvPolynomial.X i ^ 2) - 1 : MvPolynomial (Fin n) ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  let e : MvPolynomial (Fin (m + 1)) ℂ ≃+* (MvPolynomial (Fin m) ℂ)[X] :=
    (MvPolynomial.finSuccEquiv ℂ m).toRingEquiv
  let F : MvPolynomial (Fin m) ℂ := (∑ j : Fin m, MvPolynomial.X j ^ 2) - 1
  let P : (MvPolynomial (Fin m) ℂ)[X] := Polynomial.X ^ 2 + Polynomial.C F
  have heq : e (MvPolynomial.map Complex.ofRealHom
      ((∑ i : Fin (m + 1), MvPolynomial.X i ^ 2) - 1 : MvPolynomial (Fin (m + 1)) ℝ)) = P := by
    have hmap : MvPolynomial.map Complex.ofRealHom
        ((∑ i : Fin (m + 1), MvPolynomial.X i ^ 2) - 1 : MvPolynomial (Fin (m + 1)) ℝ) =
        (∑ i : Fin (m + 1), MvPolynomial.X i ^ 2) - 1 := by
      simp [map_sub, map_sum, map_pow, map_one, MvPolynomial.map_X]
    rw [hmap]
    change (MvPolynomial.finSuccEquiv ℂ m) ((∑ i : Fin (m + 1), MvPolynomial.X i ^ 2) - 1) = P
    rw [map_sub, map_sum, map_one, Fin.sum_univ_succ]
    simp only [map_pow, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
    have hsum : (∑ x : Fin m, (Polynomial.C (MvPolynomial.X x : MvPolynomial (Fin m) ℂ)) ^ 2) =
        Polynomial.C (∑ x : Fin m, MvPolynomial.X x ^ 2) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.C_pow]
    rw [hsum]
    dsimp [P, F]
    rw [Polynomial.C_sub, Polynomial.C_1]
    ring
  suffices hirr : Irreducible P by
    have hsym : e.symm P = MvPolynomial.map Complex.ofRealHom
        ((∑ i : Fin (m + 1), MvPolynomial.X i ^ 2) - 1 : MvPolynomial (Fin (m + 1)) ℝ) := by
      rw [← heq, e.symm_apply_apply]
    rw [← hsym]
    refine ⟨fun hu ↦ hirr.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · rw [← e.apply_symm_apply P]; exact hu.map e.toRingHom.toMonoidHom
    · have hmul : P = e a * e b := by rw [← map_mul, ← hab, e.apply_symm_apply]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; rw [← e.symm_apply_apply a]; exact ha.map e.symm.toRingHom.toMonoidHom
      · right; rw [← e.symm_apply_apply b]; exact hb.map e.symm.toRingHom.toMonoidHom
  have hP_monic : P.Monic := by dsimp [P]; monicity!
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hP_monic.leadingCoeff]
  have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
  have hBu : IsUnit B.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm, hlc]⟩
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (fun h ↦ by simp [h] at hlc) (fun h ↦ by simp [h] at hlc),
      ← hAB, hP_deg]
  by_cases hdA : A.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdA]
    exact Polynomial.isUnit_C.mpr (by rwa [Polynomial.leadingCoeff, hdA] at hAu)
  · by_cases hdB : B.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdB]
      exact Polynomial.isUnit_C.mpr (by rwa [Polynomial.leadingCoeff, hdB] at hBu)
    · exfalso
      have hdA1 : A.natDegree = 1 := by omega
      obtain ⟨u, hu⟩ := hAu
      let r : MvPolynomial (Fin m) ℂ :=
        -((u⁻¹ : (MvPolynomial (Fin m) ℂ)ˣ) : MvPolynomial (Fin m) ℂ) * A.coeff 0
      have hA_root : A.eval r = 0 := by
        have hA1 : A.coeff 1 = A.leadingCoeff := by rw [← hdA1, Polynomial.leadingCoeff]
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdA1.le, hA1, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, ← hu]
        dsimp [r]
        rw [← mul_assoc, mul_neg, Units.mul_inv, neg_mul, one_mul, neg_add_cancel]
      have hP_root : P.eval r = 0 := by rw [hAB, Polynomial.eval_mul, hA_root, zero_mul]
      have hr_sq : r ^ 2 = 1 - ∑ j : Fin m, MvPolynomial.X j ^ 2 := by
        dsimp [P, F] at hP_root
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          at hP_root
        linear_combination hP_root
      let j₀ : Fin m := ⟨0, hm_pos⟩
      let evHom : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ[X] :=
        MvPolynomial.aeval (fun j : Fin m ↦ if j = j₀ then (Polynomial.X : ℂ[X]) else 0)
      let q : ℂ[X] := evHom r
      have hq_sq : q ^ 2 = 1 - (Polynomial.X : ℂ[X]) ^ 2 := by
        have h := congrArg evHom hr_sq
        rw [map_pow, map_sub, map_one, map_sum] at h
        have hsum : ∑ j : Fin m, evHom (MvPolynomial.X j ^ 2) = (Polynomial.X : ℂ[X]) ^ 2 := by
          rw [Finset.sum_eq_single j₀]
          · simp [evHom]
          · intro j _ hj; simp [evHom, hj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
        rwa [hsum] at h
      have hq0 : q ≠ 0 := fun hq_zero ↦ by
        have h0 := congrArg (Polynomial.eval (0 : ℂ)) hq_sq
        rw [hq_zero] at h0; norm_num at h0
      have hq_deg : q.natDegree = 1 := by
        have h2 : 2 * q.natDegree = (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree := by
          rw [← Polynomial.natDegree_pow', hq_sq]
          intro hlc0
          exact hq0 (Polynomial.leadingCoeff_eq_zero.mp (by
            simpa [Polynomial.leadingCoeff_pow] using hlc0))
        have hdeg_rhs : (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree = 2 := by compute_degree!
        omega
      have hq_ev : ∀ z : ℂ, z = 1 ∨ z = -1 → q.eval z = 0 := fun z hz ↦ sq_eq_zero_iff.mp (by
        have h := congrArg (Polynomial.eval z) hq_sq
        rcases hz with rfl | rfl <;> simpa [Polynomial.eval_pow] using h)
      have hcard : ({(1 : ℂ), -1} : Finset ℂ).card ≤ q.roots.card :=
        (Finset.card_le_card fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
          exact hq_ev z hz).trans q.roots.toFinset_card_le
      rw [Finset.card_pair (by norm_num)] at hcard
      have := hcard.trans (Polynomial.card_roots' q)
      omega

private lemma isSmoothSemiAlgebraicBoundary_closedBall_zero_one {n : ℕ} (hn : 2 ≤ n) :
    IsSmoothSemiAlgebraicBoundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let Q : MvPolynomial (Fin n) ℝ := (∑ i : Fin n, MvPolynomial.X i ^ 2) - 1
  have hsq_of : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ∑ i : Fin n, x.ofLp i ^ 2 = 1 := fun x hx ↦ by
    rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hx
    have h := congrArg (· ^ 2) hx
    rw [PiLp.norm_sq_eq_of_L2] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hp : ∀ i : Fin n, MvPolynomial.pderiv i Q = 2 * MvPolynomial.X i := fun i ↦ by
    dsimp [Q]
    rw [map_sub, map_sum, ← MvPolynomial.C_1, MvPolynomial.pderiv_C, sub_zero,
      Finset.sum_eq_single i]
    · rw [pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      simp; ring
    · intro j _ hji
      rw [pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  refine isSmoothSemiAlgebraicBoundary_iff.mpr
    ⟨Q, irreducible_sphere_mvPolynomial hn, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [Q, map_sub, map_sum, map_pow, MvPolynomial.eval_X, hsq_of x hx]
  · have hsq := hsq_of x hx
    have hex : ∃ i : Fin n, x.ofLp i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, x.ofLp i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    rw [hp i]
    simp [hi]

/-- Joint higher-dimensional non-vacuity witness for `theorem_main2` and `remark_k_sections`:
for every dimension $n \ge 2$, the closed unit Euclidean ball
$\overline{B}(0, 1) \subset \mathbb{R}^n$
jointly satisfies `Convex.IsConvexBody`, `IsSmoothSemiAlgebraicBoundary`,
`HasRadicalPolynomialChords ... 2`, $C^\infty$ boundary regularity of its interior,
`Convex.IsEllipsoid`, and the $(k + 1)$-sectional radical-polynomial Radon transform hypothesis of
`remark_k_sections` for every $1 \le k \le n - 1$ (including $n = 3, k = 1$). -/
theorem theorem_main2_witness (n : ℕ) (hn : 2 ≤ n) :
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
    Convex.IsConvexBody B ∧
      IsSmoothSemiAlgebraicBoundary B ∧
      HasRadicalPolynomialChords B 2 ∧
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior B) ∧
      Convex.IsEllipsoid B ∧
      (∀ {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        ∀ p ∈ interior B, ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ W = k + 1 →
          ∀ e : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] W,
            ∃ m : ℕ, MeasureTheory.HasRadicalPolynomialRadonTransform
              {y : EuclideanSpace ℝ (Fin (k + 1)) |
                p + (e y : EuclideanSpace ℝ (Fin n)) ∈ B} m) := by
  intro B
  have hB_body : Convex.IsConvexBody B := Convex.isConvexBody_closedBall 0 one_pos
  have hB_alg : IsSmoothSemiAlgebraicBoundary B :=
    isSmoothSemiAlgebraicBoundary_closedBall_zero_one hn
  have hB_rad : HasRadicalPolynomialChords B 2 := hasRadicalPolynomialChords_closedBall_zero_one n
  have hB_smooth :
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior B) := by
    rw [show interior B = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 from
      interior_closedBall 0 one_ne_zero]
    exact (EuclideanGeometry.hasSmoothBoundary_ball
      (0 : EuclideanSpace ℝ (Fin n)) one_pos).of_le le_top
  have hB_ell : Convex.IsEllipsoid B := Convex.isEllipsoid_closedBall_one
  refine ⟨hB_body, hB_alg, hB_rad, hB_smooth, hB_ell, fun _ _ p hp W _ e ↦ ?_⟩
  have hsec_ell : Convex.IsEllipsoid (Convex.twoDimAffineSection B p W) :=
    hB_ell.twoDimAffineSection hp W
  have hEll_y : Convex.IsEllipsoid
      {y : EuclideanSpace ℝ (Fin (_ + 1)) | p + (e y : EuclideanSpace ℝ (Fin n)) ∈ B} := by
    rw [section_eq_image_symm B p e]
    exact isEllipsoid_of_linearIsometryEquiv e.symm hsec_ell
  exact ⟨2, MeasureTheory.hasRadicalPolynomialRadonTransform_two_of_isEllipsoid hEll_y⟩

end Witnesses

end Papers.arxiv_2102_12275
