module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, "A two-dimensional
   stabilized discontinuous Galerkin method on curvilinear embedded boundary grids",
   arXiv:2102.01857 (v2), https://arxiv.org/abs/2102.01857. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2102_01857.SrdCore

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Curvilinear Boundary Geometry, CFL Conditions, 1D Model SRD, and Convergence Grids

Curvilinear mesh-generation geometry, edge Gauss–Legendre quadrature, background-grid CFL
conditions, 1D FV-SRD and modal DG-SRD on the 7-cell nonuniform model grid, and the supplementary
1D convergence test problem and nonuniform grid families of Giuliani (`arXiv:2102.01857v2`,
`main.tex` §§2.1–2.3, §3, §6 and `supplementary_materials.pdf` §S1).

## Main declarations

* **§2.1 & §2.3 Boundary interpolation, circular arcs, Bassi–Rebay rule, & edge quadrature**:
  `boundaryChordFun`, `exists_boundaryChordFun_eq_zero`, `exists_boundaryChordFun_interior_node`,
  `circleArc`, `norm_circleArc_sub_center`, `norm_circleArc_sub`, `hasDerivAt_circleArc`,
  `circleArcEquispacedAngle`, `circleArcEquispacedAngle_arclength_step`, `boundaryPolyDegree`,
  `two_le_boundaryPolyDegree_and_le`, `edgeGaussLegendre_properties`,
  `edgeGaussLegendre_evalInterval_poly`.
* **§2.2 & §6 CFL condition & background-grid independence**: `SatisfiesDgCfl2D`,
  `dgCflTimeStep2D`, `dgCflTimeStep2D_satisfies`, `dgCflTimeStep2D_nine_tenths`,
  `dgCflTimeStep1D`, `unstabilizedCutCfl1D`, `tendsto_unstabilizedCutCfl1D_zero`,
  `tendsto_dgCflTimeStep1D_const`.
* **§3 7-cell model grid, FV-SRD, & modal DG-SRD**: `model1DWidth`, `model1DLeft`, `model1DRight`,
  `model1DCellInterval`, `volume_real_model1DCellInterval`, `model1DMerge`,
  `isMergingCover_model1DMerge`, `overlapCount_model1DMerge`, `weightedNghdVol_model1DMerge_two`,
  `fvUpwindStep1D`, `fvNghdAvg1D`, `fvRecombine1D`, `fvRecombine1D_conservation`,
  `srdCoarsenCoeff_p0_eq_fvNghdAvg1D`, `srdStepCoeff_p0_eq_fvRecombine1D`, `dgUpwindStep1D`,
  `dgUpwindStep1D_p0_eq_fvUpwindStep1D`, `weightedNghdInner_model1D_two`,
  `srdCoarsenCoeff_model1D_two`, `weightedNghdInner_model1D_four`,
  `srdCoarsenCoeff_model1D_four`, `weightedNghdInner_model1D_large`,
  `srdCoarsenCoeff_model1D_large`, `cellLegendreBasis`, `normalizedL2Inner_cellLegendreBasis`,
  `weightedNghdInner_model1D_two_legendre_zero_one`,
  `weightedNghdInner_model1D_two_legendre_zero_one_neg`.
* **Supp. §S1 Convergence test & nonuniform grids**: `suppAdvectionExact`,
  `suppAdvectionExact_pde`, `suppAdvectionExact_periodic_x`, `dgCflTimeStep1D_supp_s2`,
  `randPairH`, `randPairAlpha`, `randPairWidth`, `randPairMerge`, `sum_randPairWidth`,
  `isMergingCover_randPairMerge`, `overlapCount_randPairMerge_small`,
  `overlapCount_randPairMerge_large`, `randPairH_le_sum_randPairWidth_merge`, `twoSmallCellsH`,
  `twoSmallCellsWidth`, `sum_twoSmallCellsWidth`, `twoSmallCellsMerge`,
  `overlapCount_twoSmallCellsMerge`, `sum_twoSmallCellsWidth_smallLeft`,
  `weightedNghdVol_twoSmallCells_smallLeft`.

## Source correspondence

* `main.tex`: `\label{sec:genmesh}` (lines 111–137),
  `\label{eq:cfl}` (lines 199, 322), `\label{sec:quadrature}` (line 219), `\label{sec:srd1d}` /
  `\label{fig:nonunform}` / `\label{eq:unstable1d_fv}`–`\label{eq:final3}` /
  `\label{eq:unstable1d}` / `\label{eq:ip1}` / `\label{fig:basis_functions}` /
  `\label{eq:qm1_dg}` (lines 234–455), and `\label{sec:numex}` (line 774).
* `supplementary_materials.pdf`: Section S1 (`(S1)`–`(S2)`),
  Section S1.1 (randomly generated pair grid), and Section S1.2 (two-small-cells grid), pp. 1–3.

## Formalization notes

* Minor typographical note in `main.tex` line 397 (`\label{eq:qhatm1}`): the coefficient subscript
  is printed as $\hat{q}_{i,k}$ instead of $\hat{q}_{-1,k}$; the intended index $-1$ is
  unambiguous from \eqref{eq:qm1_dg} immediately below.
-/

public section

namespace Papers.arxiv_2102_01857

open MeasureTheory Filter NumericalAnalysis.DiscontinuousGalerkin
open scoped Topology Polynomial

/-! ### 1. Curvilinear Boundary Interpolation, Circular Arcs, Bassi–Rebay Rule, & Edge Quadrature -/

section BoundaryChord
variable {E : Type*} [NormedAddCommGroup E]

/-- Chord-fraction root-finding function
$f(s) = \|\Gamma(s) - \Gamma(s_1)\| / \|\Gamma(s_2) - \Gamma(s_1)\| - w$
for placing curved-edge interpolation nodes along a parametric boundary segment. -/
noncomputable def boundaryChordFun (Γ : ℝ → E) (s₁ s₂ w s : ℝ) : ℝ :=
  ‖Γ s - Γ s₁‖ / ‖Γ s₂ - Γ s₁‖ - w
theorem boundaryChordFun_def (Γ : ℝ → E) (s₁ s₂ w : ℝ) :
    boundaryChordFun Γ s₁ s₂ w = fun s ↦ ‖Γ s - Γ s₁‖ / ‖Γ s₂ - Γ s₁‖ - w := by rfl
@[simp, grind =] theorem boundaryChordFun_apply (Γ : ℝ → E) (s₁ s₂ w s : ℝ) :
    boundaryChordFun Γ s₁ s₂ w s = ‖Γ s - Γ s₁‖ / ‖Γ s₂ - Γ s₁‖ - w := by rfl
/-- At the left parameter endpoint `s₁`, `boundaryChordFun Γ s₁ s₂ w s₁ = -w`. -/
theorem boundaryChordFun_left (Γ : ℝ → E) (s₁ s₂ w : ℝ) :
    boundaryChordFun Γ s₁ s₂ w s₁ = -w := by simp [boundaryChordFun_apply]
/-- At the right endpoint `s₂`, `boundaryChordFun Γ s₁ s₂ w s₂ = 1 - w` when `Γ s₁ ≠ Γ s₂`. -/
theorem boundaryChordFun_right {Γ : ℝ → E} {s₁ s₂ : ℝ} (hΓ : Γ s₁ ≠ Γ s₂) (w : ℝ) :
    boundaryChordFun Γ s₁ s₂ w s₂ = 1 - w := by
  simp [boundaryChordFun_apply, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hΓ.symm))]
/-- **Existence of chord-fraction boundary interpolation roots**: if `Γ` is continuous on
`[s₁, s₂]` with `Γ s₁ ≠ Γ s₂`, every `w ∈ (0, 1)` admits `s ∈ (s₁, s₂)` where
`boundaryChordFun Γ s₁ s₂ w s = 0` and `‖Γ s - Γ s₁‖ = w * ‖Γ s₂ - Γ s₁‖`. -/
theorem exists_boundaryChordFun_eq_zero {Γ : ℝ → E} {s₁ s₂ w : ℝ} (hs : s₁ ≤ s₂)
    (hΓ_cont : ContinuousOn Γ (Set.Icc s₁ s₂)) (hΓ_ne : Γ s₁ ≠ Γ s₂) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s ∈ Set.Ioo s₁ s₂,
      boundaryChordFun Γ s₁ s₂ w s = 0 ∧ ‖Γ s - Γ s₁‖ = w * ‖Γ s₂ - Γ s₁‖ := by
  have hf : ContinuousOn (boundaryChordFun Γ s₁ s₂ w) (Set.Icc s₁ s₂) :=
    (((hΓ_cont.sub continuousOn_const).norm).div_const _).sub continuousOn_const
  have h0 : (0 : ℝ) ∈ Set.Icc (boundaryChordFun Γ s₁ s₂ w s₁) (boundaryChordFun Γ s₁ s₂ w s₂) :=
    ⟨by rw [boundaryChordFun_left]; linarith [hw.1],
      by rw [boundaryChordFun_right hΓ_ne]; linarith [hw.2]⟩
  obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc hs hf h0
  have hne1 : s ≠ s₁ := by rintro rfl; rw [boundaryChordFun_left] at hs_zero; linarith [hw.1]
  have hne2 : s ≠ s₂ := by rintro rfl; rw [boundaryChordFun_right hΓ_ne] at hs_zero; linarith [hw.2]
  have hdist : ‖Γ s - Γ s₁‖ = w * ‖Γ s₂ - Γ s₁‖ := by
    rw [boundaryChordFun_apply, sub_eq_zero] at hs_zero
    exact (div_eq_iff (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hΓ_ne.symm))).mp hs_zero
  exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 hne1.symm, lt_of_le_of_ne hs_mem.2 hne2⟩, hs_zero, hdist⟩
/-- Existence of each of the `q - 1` interior curved-edge interpolation nodes (`w = i / q`,
`1 ≤ i < q`). -/
theorem exists_boundaryChordFun_interior_node {Γ : ℝ → E} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hΓ_cont : ContinuousOn Γ (Set.Icc s₁ s₂)) (hΓ_ne : Γ s₁ ≠ Γ s₂)
    {q i : ℕ} (hi1 : 1 ≤ i) (hiq : i < q) :
    ∃ s ∈ Set.Ioo s₁ s₂, boundaryChordFun Γ s₁ s₂ ((i : ℝ) / (q : ℝ)) s = 0 ∧
      ‖Γ s - Γ s₁‖ = ((i : ℝ) / (q : ℝ)) * ‖Γ s₂ - Γ s₁‖ := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  exact exists_boundaryChordFun_eq_zero hs hΓ_cont hΓ_ne
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) hq, (div_lt_one hq).mpr (Nat.cast_lt.mpr hiq)⟩
end BoundaryChord

section CircleArc
private lemma norm_toLp_fin2 (u v : ℝ) : ‖WithLp.toLp 2 ![u, v]‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma toLp_fin2_eq_add_basis (u v : ℝ) : WithLp.toLp 2 ![u, v] =
    u • WithLp.toLp 2 ![(1 : ℝ), 0] + v • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp
/-- Equispaced angular partition $\theta_i = \theta_1 + (i / q) (\theta_2 - \theta_1)$. -/
noncomputable def circleArcEquispacedAngle (θ₁ θ₂ : ℝ) (q i : ℕ) : ℝ :=
  θ₁ + ((i : ℝ) / (q : ℝ)) * (θ₂ - θ₁)
theorem circleArcEquispacedAngle_def (θ₁ θ₂ : ℝ) (q : ℕ) :
    circleArcEquispacedAngle θ₁ θ₂ q = fun (i : ℕ) ↦ θ₁ + ((i : ℝ) / (q : ℝ)) * (θ₂ - θ₁) := by rfl
@[simp, grind =] theorem circleArcEquispacedAngle_apply (θ₁ θ₂ : ℝ) (q i : ℕ) :
    circleArcEquispacedAngle θ₁ θ₂ q i = θ₁ + ((i : ℝ) / (q : ℝ)) * (θ₂ - θ₁) := by rfl
theorem circleArcEquispacedAngle_zero (θ₁ θ₂ : ℝ) (q : ℕ) :
    circleArcEquispacedAngle θ₁ θ₂ q 0 = θ₁ := by simp [circleArcEquispacedAngle_apply]
theorem circleArcEquispacedAngle_self (θ₁ θ₂ : ℝ) {q : ℕ} (hq : q ≠ 0) :
    circleArcEquispacedAngle θ₁ θ₂ q q = θ₂ := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp [circleArcEquispacedAngle_apply, div_self hq']

section ArcCenter
variable (c : EuclideanSpace ℝ (Fin 2))
/-- Circular boundary parameterization $\Gamma(\theta) = c + R(\cos \theta, \sin \theta)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleArc (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
theorem circleArc_def (R : ℝ) :
    circleArc c R = fun θ ↦ c + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
@[simp, grind =] theorem circleArc_apply (R θ : ℝ) :
    circleArc c R θ = c + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
/-- Every point on `circleArc c R` lies at exact Euclidean distance `R` from `c` (`0 ≤ R`). -/
theorem norm_circleArc_sub_center {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circleArc c R θ - c‖ = R := by
  rw [circleArc_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR,
    norm_toLp_fin2, Real.cos_sq_add_sin_sq, Real.sqrt_one, mul_one]
/-- Exact Euclidean chord length on `circleArc c R` (`0 ≤ R`):
$\|\Gamma(\theta_2) - \Gamma(\theta_1)\|_2 = 2 R |\sin((\theta_2 - \theta_1)/2)|$. -/
theorem norm_circleArc_sub {R : ℝ} (hR : 0 ≤ R) (θ₁ θ₂ : ℝ) :
    ‖circleArc c R θ₂ - circleArc c R θ₁‖ = 2 * R * |Real.sin ((θ₂ - θ₁) / 2)| := by
  have hdiff : circleArc c R θ₂ - circleArc c R θ₁ =
      R • WithLp.toLp 2 ![Real.cos θ₂ - Real.cos θ₁, Real.sin θ₂ - Real.sin θ₁] := by
    ext i; fin_cases i <;> simp [circleArc_apply, mul_sub]
  have htrig : (Real.cos θ₂ - Real.cos θ₁) ^ 2 + (Real.sin θ₂ - Real.sin θ₁) ^ 2 =
      (2 * |Real.sin ((θ₂ - θ₁) / 2)|) ^ 2 := by
    have hcos_half : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((θ₂ - θ₁) / 2)
      rw [show 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ by ring] at h
      linarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
    rw [mul_pow, sq_abs]
    nlinarith [Real.cos_sub θ₂ θ₁, hcos_half, Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, norm_toLp_fin2, htrig,
    Real.sqrt_sq (by positivity)]; ring
/-- Derivative of `circleArc c R` with respect to angle `θ`. -/
theorem hasDerivAt_circleArc (R θ : ℝ) :
    HasDerivAt (circleArc c R) (R • WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]) θ := by
  have hfun : circleArc c R = fun t ↦ c + R • (Real.cos t • WithLp.toLp 2 ![(1 : ℝ), 0] +
      Real.sin t • WithLp.toLp 2 ![(0 : ℝ), 1]) := by
    ext t i; rw [circleArc_apply, toLp_fin2_eq_add_basis]
  have hd := ((Real.hasDerivAt_cos θ).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).fun_add
    ((Real.hasDerivAt_sin θ).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]))
  rw [hfun, toLp_fin2_eq_add_basis (-Real.sin θ) (Real.cos θ)]
  exact ((hasDerivAt_const θ c).fun_add (hd.const_smul R)).congr_deriv (zero_add _)
/-- Constant speed `‖deriv (circleArc c R) θ‖ = R` along a circular arc (`0 ≤ R`). -/
theorem norm_deriv_circleArc {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖deriv (circleArc c R) θ‖ = R := by
  rw [(hasDerivAt_circleArc c R θ).deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR,
    norm_toLp_fin2, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one, mul_one]
/-- On a circular arc (`0 ≤ R`), equispaced angles yield equal arclength increments
`R * (θ₂ - θ₁) / q` on every subsegment `[θ_i, θ_{i+1}]`. -/
theorem circleArcEquispacedAngle_arclength_step {R : ℝ} (hR : 0 ≤ R) (θ₁ θ₂ : ℝ) (q i : ℕ) :
    ∫ θ in circleArcEquispacedAngle θ₁ θ₂ q i..circleArcEquispacedAngle θ₁ θ₂ q (i + 1),
        ‖deriv (circleArc c R) θ‖ = R * (θ₂ - θ₁) / (q : ℝ) := by
  simp_rw [norm_deriv_circleArc c hR, intervalIntegral.integral_const, smul_eq_mul,
    circleArcEquispacedAngle_apply, Nat.cast_add, Nat.cast_one]; ring
/-- Consecutive equispaced nodes on a circular arc have equal chord lengths
`2 * R * |sin ((θ₂ - θ₁) / (2 * q))|`. -/
theorem norm_circleArc_equispaced_step {R : ℝ} (hR : 0 ≤ R) (θ₁ θ₂ : ℝ) (q i : ℕ) :
    ‖circleArc c R (circleArcEquispacedAngle θ₁ θ₂ q (i + 1)) -
        circleArc c R (circleArcEquispacedAngle θ₁ θ₂ q i)‖ =
      2 * R * |Real.sin ((θ₂ - θ₁) / (2 * (q : ℝ)))| := by
  rw [norm_circleArc_sub c hR]; congr 3
  simp only [circleArcEquispacedAngle_apply, Nat.cast_add, Nat.cast_one]; ring
end ArcCenter
end CircleArc

section BassiRebayAndEdgeQuadrature
/-- Bassi–Rebay curved-boundary polynomial degree rule: $q = 2$ for $p = 1$, else $q = p$. -/
def boundaryPolyDegree (p : ℕ) : ℕ := if p = 1 then 2 else p
theorem boundaryPolyDegree_def : boundaryPolyDegree = fun p ↦ if p = 1 then 2 else p := by rfl
@[simp, grind =] theorem boundaryPolyDegree_apply (p : ℕ) :
    boundaryPolyDegree p = if p = 1 then 2 else p := by rfl
/-- Second-order DG (`p = 1`) pairs with piecewise quadratic curved boundaries (`q = 2`). -/
theorem boundaryPolyDegree_one : boundaryPolyDegree 1 = 2 := by simp
/-- For `p ≥ 2`, the curved-boundary degree equals the DG degree (`q = p`). -/
theorem boundaryPolyDegree_of_two_le {p : ℕ} (hp : 2 ≤ p) : boundaryPolyDegree p = p := by
  have hne : p ≠ 1 := by omega
  simp [hne]
/-- For every DG degree `p ≥ 1`, `boundaryPolyDegree p` is at least `2` and at least `p`. -/
theorem two_le_boundaryPolyDegree_and_le {p : ℕ} (hp : 1 ≤ p) :
    2 ≤ boundaryPolyDegree p ∧ p ≤ boundaryPolyDegree p := by
  rw [boundaryPolyDegree_apply]; split_ifs with h1 <;> omega
/-- The `(p + 1)`-point Gauss–Legendre edge rule on `[0, 1]` has strictly positive weights,
unit weight sum, exactness degree `2 * p + 1`, and interior nodes in `(0, 1)`. -/
theorem edgeGaussLegendre_properties (p : ℕ) :
    (Quadrature.gaussLegendreUnitRule p).IsPositive ∧
      (∑ j : Fin (p + 1), (Quadrature.gaussLegendreUnitRule p).weights j = 1) ∧
      (Quadrature.gaussLegendreUnitRule p).IsExactOfDegree (2 * p + 1) ∧
      (∀ j : Fin (p + 1), (Quadrature.gaussLegendreUnitRule p).nodes j ∈ Set.Ioo (0 : ℝ) 1) :=
  ⟨Quadrature.isPositive_gaussLegendreUnitRule p,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule p).sum_weights,
    Quadrature.isExactOfDegree_gaussLegendreUnitRule p,
    Quadrature.gaussLegendreUnitNodes_mem_Ioo p⟩
/-- Affine edge-integral exactness: the `(p + 1)`-point Gauss–Legendre rule mapped onto an edge
of length `L` integrates every polynomial of degree at most `2 * p + 1` exactly. -/
theorem edgeGaussLegendre_evalInterval_poly (p : ℕ) (t₀ L : ℝ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * p + 1) :
    (Quadrature.gaussLegendreUnitRule p).evalInterval t₀ L (fun t ↦ P.eval t) =
      ∫ t in t₀..(t₀ + L), P.eval t :=
  (Quadrature.isExactOfDegree_gaussLegendreUnitRule p).evalInterval_poly t₀ L hP
end BassiRebayAndEdgeQuadrature

/-! ### 2. CFL Condition and Background-Grid Independence -/

section CflCondition
/-- Two-dimensional RK-DG CFL stability condition on a background Cartesian grid:
$\Delta t (|a| / \Delta x + |b| / \Delta y) \le 1 / (2p + 1)$. -/
def SatisfiesDgCfl2D (dt a b dx dy : ℝ) (p : ℕ) : Prop :=
  dt * (|a| / dx + |b| / dy) ≤ 1 / (2 * (p : ℝ) + 1)
theorem satisfiesDgCfl2D_def (dt a b dx dy : ℝ) (p : ℕ) :
    SatisfiesDgCfl2D dt a b dx dy p = (dt * (|a| / dx + |b| / dy) ≤ 1 / (2 * (p : ℝ) + 1)) := by rfl
@[simp, grind =] theorem satisfiesDgCfl2D_iff (dt a b dx dy : ℝ) (p : ℕ) :
    SatisfiesDgCfl2D dt a b dx dy p ↔ dt * (|a| / dx + |b| / dy) ≤ 1 / (2 * (p : ℝ) + 1) := Iff.rfl
/-- Nontrivial positive witness for `SatisfiesDgCfl2D` (`p = 1`, `dt = 1 / 10`). -/
theorem satisfiesDgCfl2D_pos_witness : SatisfiesDgCfl2D (1 / 10) 1 1 1 1 1 := by
  rw [satisfiesDgCfl2D_iff]; norm_num
/-- Nontrivial negative witness for `SatisfiesDgCfl2D` (`p = 1`, `dt = 1 / 2`). -/
theorem satisfiesDgCfl2D_neg_witness : ¬ SatisfiesDgCfl2D (1 / 2) 1 1 1 1 1 := by
  rw [satisfiesDgCfl2D_iff]; norm_num
/-- Explicit background-grid RK-DG time step
$\Delta t = \frac{\mathrm{cfl} / (2p + 1)}{|a| / \Delta x + |b| / \Delta y}$. -/
noncomputable def dgCflTimeStep2D (cfl a b dx dy : ℝ) (p : ℕ) : ℝ :=
  (cfl / (2 * (p : ℝ) + 1)) / (|a| / dx + |b| / dy)
theorem dgCflTimeStep2D_def (cfl a b dx dy : ℝ) (p : ℕ) :
    dgCflTimeStep2D cfl a b dx dy p = (cfl / (2 * (p : ℝ) + 1)) / (|a| / dx + |b| / dy) := by rfl
@[simp, grind =] theorem dgCflTimeStep2D_apply (cfl a b dx dy : ℝ) (p : ℕ) :
    dgCflTimeStep2D cfl a b dx dy p = (cfl / (2 * (p : ℝ) + 1)) / (|a| / dx + |b| / dy) := by rfl

section Cfl2DProps
variable {a b dx dy : ℝ}
private lemma waveSpeed_sum_pos (hdx : 0 < dx) (hdy : 0 < dy) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < |a| / dx + |b| / dy := by
  rcases hab with ha | hb
  · exact add_pos_of_pos_of_nonneg (div_pos (abs_pos.mpr ha) hdx) (div_nonneg (abs_nonneg b) hdy.le)
  · exact add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg a) hdx.le) (div_pos (abs_pos.mpr hb) hdy)
/-- Strict positivity of `dgCflTimeStep2D` for positive `cfl`, `dx`, `dy` and nonzero wave speed. -/
theorem dgCflTimeStep2D_pos {cfl : ℝ} (hcfl : 0 < cfl) (hdx : 0 < dx) (hdy : 0 < dy)
    (hab : a ≠ 0 ∨ b ≠ 0) (p : ℕ) : 0 < dgCflTimeStep2D cfl a b dx dy p :=
  div_pos (div_pos hcfl (by positivity)) (waveSpeed_sum_pos hdx hdy hab)
/-- Exact CFL equality `dt * (|a| / dx + |b| / dy) = cfl / (2p + 1)` for `dgCflTimeStep2D`. -/
theorem dgCflTimeStep2D_mul_waveSpeed (cfl : ℝ) (hdx : 0 < dx) (hdy : 0 < dy)
    (hab : a ≠ 0 ∨ b ≠ 0) (p : ℕ) :
    dgCflTimeStep2D cfl a b dx dy p * (|a| / dx + |b| / dy) = cfl / (2 * (p : ℝ) + 1) :=
  div_mul_cancel₀ _ (waveSpeed_sum_pos hdx hdy hab).ne'
/-- `dgCflTimeStep2D` satisfies `SatisfiesDgCfl2D` whenever `cfl ≤ 1`. -/
theorem dgCflTimeStep2D_satisfies {cfl : ℝ} (hcfl : cfl ≤ 1) (hdx : 0 < dx) (hdy : 0 < dy)
    (hab : a ≠ 0 ∨ b ≠ 0) (p : ℕ) :
    SatisfiesDgCfl2D (dgCflTimeStep2D cfl a b dx dy p) a b dx dy p := by
  rw [satisfiesDgCfl2D_iff, dgCflTimeStep2D_mul_waveSpeed cfl hdx hdy hab p]
  exact div_le_div_of_nonneg_right hcfl (by positivity)
/-- Numerical-experiments CFL choice `cfl = 9 / 10`: exact equality and `SatisfiesDgCfl2D`. -/
theorem dgCflTimeStep2D_nine_tenths (hdx : 0 < dx) (hdy : 0 < dy) (hab : a ≠ 0 ∨ b ≠ 0) (p : ℕ) :
    dgCflTimeStep2D (9 / 10) a b dx dy p * (|a| / dx + |b| / dy) =
        (9 / 10 : ℝ) / (2 * (p : ℝ) + 1) ∧
      SatisfiesDgCfl2D (dgCflTimeStep2D (9 / 10) a b dx dy p) a b dx dy p :=
  ⟨dgCflTimeStep2D_mul_waveSpeed (9 / 10) hdx hdy hab p,
    dgCflTimeStep2D_satisfies (by norm_num) hdx hdy hab p⟩
end Cfl2DProps

/-- One-dimensional background-grid RK-DG time step $\Delta t = \mathrm{cfl}\, \Delta x /
(|a| (2p + 1))$, independent of cut-cell volume fraction $\alpha$. -/
noncomputable def dgCflTimeStep1D (cfl a dx : ℝ) (p : ℕ) : ℝ :=
  cfl * dx / (|a| * (2 * (p : ℝ) + 1))
theorem dgCflTimeStep1D_def (cfl a dx : ℝ) (p : ℕ) :
    dgCflTimeStep1D cfl a dx p = cfl * dx / (|a| * (2 * (p : ℝ) + 1)) := by rfl
@[simp, grind =] theorem dgCflTimeStep1D_apply (cfl a dx : ℝ) (p : ℕ) :
    dgCflTimeStep1D cfl a dx p = cfl * dx / (|a| * (2 * (p : ℝ) + 1)) := by rfl
/-- Setting `b = 0` reduces `dgCflTimeStep2D` to `dgCflTimeStep1D`. -/
theorem dgCflTimeStep2D_eq_dgCflTimeStep1D (cfl a dx dy : ℝ) (p : ℕ) :
    dgCflTimeStep2D cfl a 0 dx dy p = dgCflTimeStep1D cfl a dx p := by
  simp only [dgCflTimeStep2D_apply, dgCflTimeStep1D_apply, abs_zero, zero_div, add_zero]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div, mul_comm (2 * (p : ℝ) + 1)]
/-- Strict positivity of `dgCflTimeStep1D` for `cfl > 0`, `a ≠ 0`, and `dx > 0`. -/
theorem dgCflTimeStep1D_pos {cfl a dx : ℝ} (hcfl : 0 < cfl) (ha : a ≠ 0) (hdx : 0 < dx) (p : ℕ) :
    0 < dgCflTimeStep1D cfl a dx p :=
  div_pos (mul_pos hcfl hdx) (mul_pos (abs_pos.mpr ha) (by positivity))
/-- Unstabilized cut-cell CFL time step $\Delta t_{\mathrm{cut}}(\alpha) =
\alpha \Delta x / (|a| (2p + 1))$ on a small cell of volume fraction $\alpha$. -/
noncomputable def unstabilizedCutCfl1D (a dx α : ℝ) (p : ℕ) : ℝ :=
  α * dx / (|a| * (2 * (p : ℝ) + 1))
theorem unstabilizedCutCfl1D_def (a dx α : ℝ) (p : ℕ) :
    unstabilizedCutCfl1D a dx α p = α * dx / (|a| * (2 * (p : ℝ) + 1)) := by rfl
@[simp, grind =] theorem unstabilizedCutCfl1D_apply (a dx α : ℝ) (p : ℕ) :
    unstabilizedCutCfl1D a dx α p = α * dx / (|a| * (2 * (p : ℝ) + 1)) := by rfl
/-- **Unstabilized small-cell time-step collapse**: as $\alpha \to 0^+$, `unstabilizedCutCfl1D`
vanishes. -/
theorem tendsto_unstabilizedCutCfl1D_zero (a dx : ℝ) (p : ℕ) :
    Tendsto (fun α ↦ unstabilizedCutCfl1D a dx α p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : Continuous (fun α : ℝ ↦ α * dgCflTimeStep1D 1 a dx p) :=
    continuous_id.mul continuous_const
  have h0 : Tendsto (fun α : ℝ ↦ α * dgCflTimeStep1D 1 a dx p) (nhds 0) (nhds 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have heq : (fun α ↦ unstabilizedCutCfl1D a dx α p) = fun α ↦ α * dgCflTimeStep1D 1 a dx p := by
    ext α; simp only [unstabilizedCutCfl1D_apply, dgCflTimeStep1D_apply, one_mul, mul_div_assoc]
  rw [heq]; exact h0.mono_left nhdsWithin_le_nhds
/-- **Stabilized background-grid time-step independence**: `dgCflTimeStep1D` remains constant and
strictly positive as $\alpha \to 0^+$. -/
theorem tendsto_dgCflTimeStep1D_const {cfl a dx : ℝ} (hcfl : 0 < cfl) (ha : a ≠ 0) (hdx : 0 < dx)
    (p : ℕ) : Tendsto (fun _ : ℝ ↦ dgCflTimeStep1D cfl a dx p) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (dgCflTimeStep1D cfl a dx p)) ∧ 0 < dgCflTimeStep1D cfl a dx p :=
  ⟨tendsto_const_nhds, dgCflTimeStep1D_pos hcfl ha hdx p⟩
/-- Whenever `α < cfl`, the unstabilized cut-cell step is strictly smaller than `dgCflTimeStep1D`.
-/
theorem unstabilizedCutCfl1D_lt_dgCflTimeStep1D {cfl a dx α : ℝ} (hα : α < cfl) (ha : a ≠ 0)
    (hdx : 0 < dx) (p : ℕ) : unstabilizedCutCfl1D a dx α p < dgCflTimeStep1D cfl a dx p :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hα hdx)
    (mul_pos (abs_pos.mpr ha) (by positivity))
end CflCondition

/-! ### 3. One-Dimensional 7-Cell Model Grid, FV-SRD, and Modal DG-SRD -/

section Model1DGrid
/-- Cell widths of the 7-cell nonuniform 1D model grid (`0..6` for `-3..3`): five large cells of
width `h` and two small cells `K_{-1}` (`2`) and `K_1` (`4`) of width `α * h`. -/
def model1DWidth (h α : ℝ) : Fin 7 → ℝ := ![h, h, α * h, h, α * h, h, h]
theorem model1DWidth_def (h α : ℝ) : model1DWidth h α = ![h, h, α * h, h, α * h, h, h] := by rfl
@[simp, grind =] theorem model1DWidth_apply (h α : ℝ) (i : Fin 7) :
    model1DWidth h α i = (![h, h, α * h, h, α * h, h, h] : Fin 7 → ℝ) i := by rfl
theorem model1DWidth_pos {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (i : Fin 7) :
    0 < model1DWidth h α i := by fin_cases i <;> first | exact hh | exact mul_pos hα hh
theorem sum_model1DWidth (h α : ℝ) : ∑ i : Fin 7, model1DWidth h α i = (5 + 2 * α) * h := by
  rw [Fin.sum_univ_seven]
  simp only [model1DWidth_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- Left cell endpoints of the 7-cell model grid centered so `K_0` (`3`) is `[-h/2, h/2]`. -/
noncomputable def model1DLeft (h α : ℝ) : Fin 7 → ℝ := ![-(5 / 2 + α) * h, -(3 / 2 + α) * h,
  -(1 / 2 + α) * h, -(1 / 2) * h, (1 / 2) * h, (1 / 2 + α) * h, (3 / 2 + α) * h]
theorem model1DLeft_def (h α : ℝ) : model1DLeft h α = ![-(5 / 2 + α) * h, -(3 / 2 + α) * h,
    -(1 / 2 + α) * h, -(1 / 2) * h, (1 / 2) * h, (1 / 2 + α) * h, (3 / 2 + α) * h] := by rfl
@[simp, grind =] theorem model1DLeft_apply (h α : ℝ) (i : Fin 7) :
    model1DLeft h α i = (![-(5 / 2 + α) * h, -(3 / 2 + α) * h, -(1 / 2 + α) * h, -(1 / 2) * h,
      (1 / 2) * h, (1 / 2 + α) * h, (3 / 2 + α) * h] : Fin 7 → ℝ) i := by rfl
/-- Right cell endpoints of the 7-cell model grid (`model1DLeft + model1DWidth`). -/
noncomputable def model1DRight (h α : ℝ) (i : Fin 7) : ℝ := model1DLeft h α i + model1DWidth h α i
theorem model1DRight_def (h α : ℝ) :
    model1DRight h α = fun i ↦ model1DLeft h α i + model1DWidth h α i := by rfl
@[simp, grind =] theorem model1DRight_apply (h α : ℝ) (i : Fin 7) :
    model1DRight h α i = model1DLeft h α i + model1DWidth h α i := by rfl
/-- Every cell of the 7-cell model grid satisfies `model1DRight - model1DLeft = model1DWidth`. -/
theorem model1DRight_sub_model1DLeft (h α : ℝ) (i : Fin 7) :
    model1DRight h α i - model1DLeft h α i = model1DWidth h α i := by rw [model1DRight_apply]; ring
/-- Contiguous cell interfaces across the 7-cell model grid. -/
theorem model1DRight_eq_next_model1DLeft (h α : ℝ) (i : Fin 6) :
    model1DRight h α i.castSucc = model1DLeft h α i.succ := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
    Fin.castSucc_one, Fin.reduceCastSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    model1DRight_apply, model1DLeft_apply, model1DWidth_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> ring
theorem model1DLeft_lt_model1DRight {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (i : Fin 7) :
    model1DLeft h α i < model1DRight h α i := by
  linarith [model1DRight_sub_model1DLeft h α i, model1DWidth_pos hh hα i]
/-- Closed interval $K_i = [x_{i - 1/2}, x_{i + 1/2}]$ for cell `i` of the 7-cell model grid. -/
noncomputable def model1DCellInterval (h α : ℝ) (i : Fin 7) : Set ℝ :=
  Set.Icc (model1DLeft h α i) (model1DRight h α i)
theorem model1DCellInterval_def (h α : ℝ) :
    model1DCellInterval h α = fun i ↦ Set.Icc (model1DLeft h α i) (model1DRight h α i) := by rfl
@[simp, grind =] theorem model1DCellInterval_apply (h α : ℝ) (i : Fin 7) :
    model1DCellInterval h α i = Set.Icc (model1DLeft h α i) (model1DRight h α i) := by rfl
/-- Exact Lebesgue measure of each cell interval on the 7-cell model grid. -/
theorem volume_real_model1DCellInterval {h α : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (i : Fin 7) :
    volume.real (model1DCellInterval h α i) = model1DWidth h α i := by
  have hnn : 0 ≤ model1DWidth h α i := by fin_cases i <;> first | exact hh | exact mul_nonneg hα hh
  rw [model1DCellInterval_apply, Measure.real_def, Real.volume_Icc,
    model1DRight_sub_model1DLeft, ENNReal.toReal_ofReal hnn]
/-- Merging neighborhoods of the 7-cell nonuniform 1D model grid: small cells `2` ($K_{-1}$) and
`4` ($K_1$) merge left and right while all five large cells remain singletons. -/
def model1DMerge : Fin 7 → Finset (Fin 7) := ![{0}, {1}, {1, 2, 3}, {3}, {3, 4, 5}, {5}, {6}]
theorem model1DMerge_def :
    model1DMerge = ![{0}, {1}, {1, 2, 3}, {3}, {3, 4, 5}, {5}, {6}] := by rfl
@[simp, grind =] theorem model1DMerge_apply (i : Fin 7) : model1DMerge i =
    (![{0}, {1}, {1, 2, 3}, {3}, {3, 4, 5}, {5}, {6}] : Fin 7 → Finset (Fin 7)) i := by rfl
/-- `model1DMerge` is a merging cover on `Fin 7`. -/
theorem isMergingCover_model1DMerge : IsMergingCover model1DMerge := by
  rw [isMergingCover_iff]; intro i; fin_cases i <;> decide
/-- Exact overlap sets $W_i = \{j \mid i \in M_j\}$ on the 7-cell model grid. -/
theorem overlapSet_model1DMerge :
    overlapSet model1DMerge = ![{0}, {1, 2}, {2}, {2, 3, 4}, {4}, {4, 5}, {6}] := by
  funext i; ext j; rw [mem_overlapSet_iff]; fin_cases i <;> fin_cases j <;> decide
/-- Exact overlap counts $N_i$ on the 7-cell model grid (`![1, 2, 1, 3, 1, 2, 1]`). -/
theorem overlapCount_model1DMerge : overlapCount model1DMerge = ![1, 2, 1, 3, 1, 2, 1] := by
  funext i; rw [overlapCount_apply, congr_fun overlapSet_model1DMerge i]; fin_cases i <;> decide
private lemma sum_model1DMerge_two (F : Fin 7 → ℝ) :
    ∑ r ∈ model1DMerge 2, F r = F 1 + F 2 + F 3 := by
  change ∑ r ∈ ({1, 2, 3} : Finset (Fin 7)), F r = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
private lemma sum_model1DMerge_four (F : Fin 7 → ℝ) :
    ∑ r ∈ model1DMerge 4, F r = F 3 + F 4 + F 5 := by
  change ∑ r ∈ ({3, 4, 5} : Finset (Fin 7)), F r = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
private lemma model1DMerge_large_eq {i : Fin 7}
    (hi : i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7))) : model1DMerge i = {i} := by
  fin_cases i <;> simp_all
/-- Weighted merging-neighborhood volume $|\hat{K}_{-1}| = h/2 + \alpha h + h/3$. -/
theorem weightedNghdVol_model1DMerge_two (h α : ℝ) :
    weightedNghdVol model1DMerge (model1DWidth h α) 2 = h / 2 + α * h + h / 3 := by
  rw [weightedNghdVol_apply, sum_model1DMerge_two, overlapCount_model1DMerge]
  simp only [model1DWidth_apply, Matrix.cons_val_one, Matrix.cons_val]; norm_num
/-- Weighted merging-neighborhood volume $|\hat{K}_1| = h/2 + \alpha h + h/3$. -/
theorem weightedNghdVol_model1DMerge_four (h α : ℝ) :
    weightedNghdVol model1DMerge (model1DWidth h α) 4 = h / 2 + α * h + h / 3 := by
  rw [weightedNghdVol_apply, sum_model1DMerge_four, overlapCount_model1DMerge]
  simp only [model1DWidth_apply, Matrix.cons_val]; norm_num; ring
/-- Total weighted neighborhood volume across all 7 model cells equals `(5 + 2 * α) * h`. -/
theorem sum_weightedNghdVol_model1DMerge (h α : ℝ) :
    ∑ i : Fin 7, weightedNghdVol model1DMerge (model1DWidth h α) i = (5 + 2 * α) * h := by
  rw [sum_weightedNghdVol isMergingCover_model1DMerge, sum_model1DWidth]
end Model1DGrid

section FvSrd1D
/-- First-order upwind finite-volume forward Euler update
$\hat{U}_i = U_i - \frac{a \Delta t}{h_i} (U_i - U_{i - 1})$. -/
noncomputable def fvUpwindStep1D {ι : Type*} (a dt : ℝ) (width : ι → ℝ) (leftIdx : ι → ι)
    (u : ι → ℝ) (i : ι) : ℝ := u i - a * dt / width i * (u i - u (leftIdx i))
theorem fvUpwindStep1D_def {ι : Type*} (a dt : ℝ) (width : ι → ℝ) (leftIdx : ι → ι) (u : ι → ℝ) :
    fvUpwindStep1D a dt width leftIdx u =
      fun i ↦ u i - a * dt / width i * (u i - u (leftIdx i)) := by rfl
@[simp, grind =] theorem fvUpwindStep1D_apply {ι : Type*} (a dt : ℝ) (width : ι → ℝ)
    (leftIdx : ι → ι) (u : ι → ℝ) (i : ι) :
    fvUpwindStep1D a dt width leftIdx u i = u i - a * dt / width i * (u i - u (leftIdx i)) := by rfl

section FiniteFv
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Overlap-weighted finite-volume neighborhood average
$\hat{Q}_i = |\hat{K}_i|^{-1} \sum_{r \in M_i} (h_r / N_r) \hat{U}_r$. -/
noncomputable def fvNghdAvg1D (M : ι → Finset ι) (width uHat : ι → ℝ) (i : ι) : ℝ :=
  (weightedNghdVol M width i)⁻¹ * ∑ r ∈ M i, (width r / (overlapCount M r : ℝ)) * uHat r
theorem fvNghdAvg1D_def (M : ι → Finset ι) (width uHat : ι → ℝ) : fvNghdAvg1D M width uHat =
    fun i ↦ (weightedNghdVol M width i)⁻¹ *
      ∑ r ∈ M i, (width r / (overlapCount M r : ℝ)) * uHat r := by rfl
@[simp, grind =] theorem fvNghdAvg1D_apply (M : ι → Finset ι) (width uHat : ι → ℝ) (i : ι) :
    fvNghdAvg1D M width uHat i =
      (weightedNghdVol M width i)⁻¹ * ∑ r ∈ M i, (width r / (overlapCount M r : ℝ)) * uHat r := by
        rfl
/-- On any singleton neighborhood `M i = {i}` with `width i ≠ 0`, `fvNghdAvg1D` returns `uHat i`. -/
theorem fvNghdAvg1D_singleton {M : ι → Finset ι} {width : ι → ℝ} (uHat : ι → ℝ) {i : ι}
    (hMi : M i = {i}) (hwi : width i ≠ 0) : fvNghdAvg1D M width uHat i = uHat i := by
  have hi : i ∈ M i := by rw [hMi]; exact Finset.mem_singleton_self i
  rw [fvNghdAvg1D_apply, weightedNghdVol_singleton width hMi, hMi, Finset.sum_singleton,
    ← mul_assoc, inv_mul_cancel₀ (div_ne_zero hwi (overlapCount_cast_ne_zero_of_mem hi)), one_mul]
/-- Finite-volume state-redistribution recombination step
$U_i^{n+1} = N_i^{-1} \sum_{j \in W_i} \hat{Q}_j$. -/
noncomputable def fvRecombine1D (M : ι → Finset ι) (qHat : ι → ℝ) (i : ι) : ℝ :=
  (overlapCount M i : ℝ)⁻¹ * ∑ j ∈ overlapSet M i, qHat j
theorem fvRecombine1D_def (M : ι → Finset ι) (qHat : ι → ℝ) :
    fvRecombine1D M qHat = fun i ↦ (overlapCount M i : ℝ)⁻¹ * ∑ j ∈ overlapSet M i, qHat j := by
  rfl
@[simp, grind =] theorem fvRecombine1D_apply (M : ι → Finset ι) (qHat : ι → ℝ) (i : ι) :
    fvRecombine1D M qHat i = (overlapCount M i : ℝ)⁻¹ * ∑ j ∈ overlapSet M i, qHat j := by rfl
/-- **Conservation of 1D FV state redistribution**: for any merging cover `M` and strictly positive
cell widths `width`, the coarsen-then-recombine FV-SRD step preserves total weighted mass
$\sum_i h_i U_i^{n+1} = \sum_i h_i \hat{U}_i$. -/
theorem fvRecombine1D_conservation {M : ι → Finset ι} (hM : IsMergingCover M) {width : ι → ℝ}
    (hwidth : ∀ r, 0 < width r) (uHat : ι → ℝ) :
    ∑ i, width i * fvRecombine1D M (fvNghdAvg1D M width uHat) i = ∑ i, width i * uHat i := by
  have hstep1 : ∑ i, width i * fvRecombine1D M (fvNghdAvg1D M width uHat) i =
      ∑ j, ∑ i ∈ M j, (width i / (overlapCount M i : ℝ)) * fvNghdAvg1D M width uHat j := by
    rw [← sum_sum_overlapSet M (fun i j ↦
      (width i / (overlapCount M i : ℝ)) * fvNghdAvg1D M width uHat j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fvRecombine1D_apply, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv]
  rw [hstep1]
  have hstep2 : ∑ j, ∑ i ∈ M j, (width i / (overlapCount M i : ℝ)) * fvNghdAvg1D M width uHat j =
      ∑ j, ∑ r ∈ M j, (width r * uHat r) / (overlapCount M r : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← weightedNghdVol_apply, fvNghdAvg1D_apply, ← mul_assoc,
      mul_inv_cancel₀ (weightedNghdVol_ne_zero hM hwidth j), one_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hstep2, sum_sum_div_overlapCount hM (fun r ↦ width r * uHat r)]
end FiniteFv

/-- Explicit FV-SRD neighborhood average $\hat{Q}_{-1}$ on the 7-cell model grid. -/
theorem fvNghdAvg1D_model1D_two (h α : ℝ) (uHat : Fin 7 → ℝ) :
    fvNghdAvg1D model1DMerge (model1DWidth h α) uHat 2 =
      (h / 2 + α * h + h / 3)⁻¹ * (h / 2 * uHat 1 + α * h * uHat 2 + h / 3 * uHat 3) := by
  rw [fvNghdAvg1D_apply, weightedNghdVol_model1DMerge_two, sum_model1DMerge_two,
    overlapCount_model1DMerge]
  congr 1; simp only [model1DWidth_apply, Matrix.cons_val_one, Matrix.cons_val]; norm_num
/-- Explicit FV-SRD neighborhood average $\hat{Q}_1$ on the 7-cell model grid. -/
theorem fvNghdAvg1D_model1D_four (h α : ℝ) (uHat : Fin 7 → ℝ) :
    fvNghdAvg1D model1DMerge (model1DWidth h α) uHat 4 =
      (h / 2 + α * h + h / 3)⁻¹ * (h / 2 * uHat 5 + α * h * uHat 4 + h / 3 * uHat 3) := by
  rw [fvNghdAvg1D_apply, weightedNghdVol_model1DMerge_four, sum_model1DMerge_four,
    overlapCount_model1DMerge]
  congr 1; simp only [model1DWidth_apply, Matrix.cons_val]; norm_num; ring
/-- On all five large cells `i ∈ {0, 1, 3, 5, 6}` of the 7-cell model grid (`h ≠ 0`),
$\hat{Q}_i = \hat{U}_i$. -/
theorem fvNghdAvg1D_model1D_large {h : ℝ} (hh : h ≠ 0) (α : ℝ) (uHat : Fin 7 → ℝ)
    {i : Fin 7} (hi : i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7))) :
    fvNghdAvg1D model1DMerge (model1DWidth h α) uHat i = uHat i :=
  fvNghdAvg1D_singleton uHat (model1DMerge_large_eq hi)
    (by fin_cases i <;> first | exact hh | exact absurd hi (by decide))
/-- Final FV-SRD update on $K_0$ (`3`): $U_0^{n+1} = (\hat{Q}_{-1} + \hat{Q}_0 + \hat{Q}_1)/3$. -/
theorem fvRecombine1D_model1D_three (qHat : Fin 7 → ℝ) :
    fvRecombine1D model1DMerge qHat 3 = (1 / 3 : ℝ) * (qHat 2 + qHat 3 + qHat 4) := by
  rw [fvRecombine1D_apply, overlapCount_model1DMerge, overlapSet_model1DMerge]
  change (3 : ℝ)⁻¹ * ∑ j ∈ ({2, 3, 4} : Finset (Fin 7)), qHat j = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
/-- Final FV-SRD update on $K_{-2}$ (`1`): $U_{-2}^{n+1} = (\hat{Q}_{-2} + \hat{Q}_{-1})/2$. -/
theorem fvRecombine1D_model1D_one (qHat : Fin 7 → ℝ) :
    fvRecombine1D model1DMerge qHat 1 = (1 / 2 : ℝ) * (qHat 1 + qHat 2) := by
  rw [fvRecombine1D_apply, overlapCount_model1DMerge, overlapSet_model1DMerge]
  change (2 : ℝ)⁻¹ * ∑ j ∈ ({1, 2} : Finset (Fin 7)), qHat j = _
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]; ring
/-- Final FV-SRD update on $K_2$ (`5`): $U_2^{n+1} = (\hat{Q}_2 + \hat{Q}_1)/2$. -/
theorem fvRecombine1D_model1D_five (qHat : Fin 7 → ℝ) :
    fvRecombine1D model1DMerge qHat 5 = (1 / 2 : ℝ) * (qHat 5 + qHat 4) := by
  rw [fvRecombine1D_apply, overlapCount_model1DMerge, overlapSet_model1DMerge]
  change (2 : ℝ)⁻¹ * ∑ j ∈ ({4, 5} : Finset (Fin 7)), qHat j = _
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]; ring
/-- Final FV-SRD update on uniquely covered cells `i ∈ {0, 2, 4, 6}`: $U_i^{n+1} = \hat{Q}_i$. -/
theorem fvRecombine1D_model1D_unique (qHat : Fin 7 → ℝ)
    {i : Fin 7} (hi : i ∈ ({0, 2, 4, 6} : Finset (Fin 7))) :
    fvRecombine1D model1DMerge qHat i = qHat i := by
  have hN : overlapCount model1DMerge i = 1 := by
    rw [congr_fun overlapCount_model1DMerge i]; fin_cases i <;> simp_all
  have hW : overlapSet model1DMerge i = {i} := by
    rw [congr_fun overlapSet_model1DMerge i]; fin_cases i <;> simp_all
  rw [fvRecombine1D_apply, hN, hW, Finset.sum_singleton]; norm_num
/-- **Exact `p = 0` reduction of DG-SRD coarsening to FV-SRD**: specializing `srdCoarsenCoeff`
to `κ = Fin 1`, `φ = φHat = 1`, and Lebesgue interval integrals recovers `fvNghdAvg1D`. -/
theorem srdCoarsenCoeff_p0_eq_fvNghdAvg1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Finset ι) {a b : ι → ℝ} (hab : ∀ r, a r ≤ b r) (uHat : ι → ℝ) (i : ι) :
    srdCoarsenCoeff (fun r f ↦ ∫ x in Set.Icc (a r) (b r), f x) M (fun r ↦ b r - a r)
        (fun _ (_ : Fin 1) _ ↦ 1)
        (fun r ↦ modalExpansion (fun (_ : Fin 1) _ ↦ (1 : ℝ)) (fun _ ↦ uHat r)) i 0 =
      fvNghdAvg1D M (fun r ↦ b r - a r) uHat i := by
  rw [srdCoarsenCoeff_apply, fvNghdAvg1D_apply]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hvol : volume.real (Set.Icc (a r) (b r)) = b r - a r := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab r))]
  simp only [modalExpansion_apply, Fin.sum_univ_one, smul_eq_mul, one_mul, setIntegral_const,
    hvol]; ring
/-- **Exact `p = 0` reduction of the full DG-SRD step to FV-SRD**: specializing `srdStepCoeff`
to `κ = Fin 1`, `φ = φHat = 1`, and Lebesgue interval integrals recovers
`fvRecombine1D M (fvNghdAvg1D M (fun r ↦ b r - a r) uHat) i`. -/
theorem srdStepCoeff_p0_eq_fvRecombine1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Finset ι) {a b : ι → ℝ} (hab : ∀ r, a r < b r) (uHat : ι → ℝ) (i : ι) :
    srdStepCoeff (fun r f ↦ ∫ x in Set.Icc (a r) (b r), f x) M (fun r ↦ b r - a r)
        (fun _ (_ : Fin 1) _ ↦ 1) (fun _ (_ : Fin 1) _ ↦ 1) (fun r _ ↦ uHat r) i 0 =
      fvRecombine1D M (fvNghdAvg1D M (fun r ↦ b r - a r) uHat) i := by
  have hvol : volume.real (Set.Icc (a i) (b i)) = b i - a i := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i).le)]
  rw [srdStepCoeff_apply, srdRefineCoeff_apply, fvRecombine1D_apply]
  have hsum : ∑ j ∈ overlapSet M i, (overlapCount M i : ℝ)⁻¹ * ∫ x in Set.Icc (a i) (b i),
        srdNghdPoly (fun r f ↦ ∫ y in Set.Icc (a r) (b r), f y) M (fun r ↦ b r - a r)
          (fun _ (_ : Fin 1) _ ↦ 1)
          (fun r ↦ modalExpansion (fun (_ : Fin 1) _ ↦ (1 : ℝ)) (fun _ ↦ uHat r)) j x * 1 =
      (b i - a i) * ((overlapCount M i : ℝ)⁻¹ *
        ∑ j ∈ overlapSet M i, fvNghdAvg1D M (fun r ↦ b r - a r) uHat j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [srdNghdPoly_apply, modalExpansion_apply, Fin.sum_univ_one, smul_eq_mul, one_mul,
      srdCoarsenCoeff_p0_eq_fvNghdAvg1D M (fun r ↦ (hab r).le) uHat j,
      setIntegral_const, hvol]; ring
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hab i).ne'), one_mul]
end FvSrd1D

section ModalDgSrd1D
section DgStepDef
variable {ι κ : Type*} [Fintype κ] (a dt : ℝ) (aL aR : ι → ℝ) (leftIdx : ι → ι)
  (φ φ' : ι → κ → ℝ → ℝ) (c : ι → κ → ℝ)
/-- One forward-Euler modal DG stage for $u_t + a u_x = 0$ ($a > 0$) on a 1D interval grid with
upwind numerical flux at cell interfaces. -/
noncomputable def dgUpwindStep1D (i : ι) (k : κ) : ℝ :=
  c i k - a * dt / (aR i - aL i) * (modalExpansion (φ i) (c i) (aR i) * φ i k (aR i) -
    modalExpansion (φ (leftIdx i)) (c (leftIdx i)) (aL i) * φ i k (aL i) -
    ∫ x in Set.Icc (aL i) (aR i), modalExpansion (φ i) (c i) x * φ' i k x)
theorem dgUpwindStep1D_def : dgUpwindStep1D a dt aL aR leftIdx φ φ' c = fun i k ↦
    c i k - a * dt / (aR i - aL i) * (modalExpansion (φ i) (c i) (aR i) * φ i k (aR i) -
      modalExpansion (φ (leftIdx i)) (c (leftIdx i)) (aL i) * φ i k (aL i) -
      ∫ x in Set.Icc (aL i) (aR i), modalExpansion (φ i) (c i) x * φ' i k x) := by rfl
@[simp, grind =] theorem dgUpwindStep1D_apply (i : ι) (k : κ) :
    dgUpwindStep1D a dt aL aR leftIdx φ φ' c i k = c i k - a * dt / (aR i - aL i) *
      (modalExpansion (φ i) (c i) (aR i) * φ i k (aR i) -
        modalExpansion (φ (leftIdx i)) (c (leftIdx i)) (aL i) * φ i k (aL i) -
        ∫ x in Set.Icc (aL i) (aR i), modalExpansion (φ i) (c i) x * φ' i k x) := by rfl
end DgStepDef

/-- Specializing `dgUpwindStep1D` to `p = 0` (`κ = Fin 1`, `φ = 1`, `φ' = 0`) recovers
`fvUpwindStep1D`. -/
theorem dgUpwindStep1D_p0_eq_fvUpwindStep1D {ι : Type*} (a dt : ℝ) (aL aR : ι → ℝ)
    (leftIdx : ι → ι) (u : ι → ℝ) (i : ι) :
    dgUpwindStep1D a dt aL aR leftIdx (fun _ (_ : Fin 1) _ ↦ 1) (fun _ (_ : Fin 1) _ ↦ 0)
        (fun r _ ↦ u r) i 0 = fvUpwindStep1D a dt (fun r ↦ aR r - aL r) leftIdx u i := by
  simp [dgUpwindStep1D_apply, fvUpwindStep1D_apply]
/-- Explicit weighted merging-neighborhood inner product $\langle f, g \rangle_{\hat{K}_{-1}}$
on the 7-cell model grid. -/
theorem weightedNghdInner_model1D_two {h α : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (f g : ℝ → ℝ) :
    weightedNghdInner volume (model1DCellInterval h α) model1DMerge 2 f g =
      (h / 2 + α * h + h / 3)⁻¹ *
        ((1 / 2 : ℝ) * (∫ x in model1DCellInterval h α 1, f x * g x) +
          (∫ x in model1DCellInterval h α 2, f x * g x) +
          (1 / 3 : ℝ) * (∫ x in model1DCellInterval h α 3, f x * g x)) := by
  have hvol : (fun r ↦ volume.real (model1DCellInterval h α r)) = model1DWidth h α :=
    funext fun r ↦ volume_real_model1DCellInterval hh hα r
  rw [weightedNghdInner_apply, hvol, weightedNghdVol_model1DMerge_two, sum_model1DMerge_two,
    overlapCount_model1DMerge]
  congr 1; simp only [Matrix.cons_val_one, Matrix.cons_val]; norm_num
/-- Explicit modal DG-SRD coarsening coefficient $\hat{q}_{-1,k}$ on the 7-cell model grid. -/
theorem srdCoarsenCoeff_model1D_two {κ : Type*} (h α : ℝ)
    (φHat : Fin 7 → κ → ℝ → ℝ) (uHat : Fin 7 → ℝ → ℝ) (k : κ) :
    srdCoarsenCoeff (fun r f ↦ ∫ x in model1DCellInterval h α r, f x)
        model1DMerge (model1DWidth h α) φHat uHat 2 k =
      (h / 2 + α * h + h / 3)⁻¹ *
        ((1 / 2 : ℝ) * (∫ x in model1DCellInterval h α 1, uHat 1 x * φHat 2 k x) +
          (∫ x in model1DCellInterval h α 2, uHat 2 x * φHat 2 k x) +
          (1 / 3 : ℝ) * (∫ x in model1DCellInterval h α 3, uHat 3 x * φHat 2 k x)) := by
  rw [srdCoarsenCoeff_apply, weightedNghdVol_model1DMerge_two, sum_model1DMerge_two,
    overlapCount_model1DMerge]
  congr 1; simp only [Matrix.cons_val_one, Matrix.cons_val]; norm_num
/-- Explicit weighted merging-neighborhood inner product $\langle f, g \rangle_{\hat{K}_1}$
on the 7-cell model grid. -/
theorem weightedNghdInner_model1D_four {h α : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (f g : ℝ → ℝ) :
    weightedNghdInner volume (model1DCellInterval h α) model1DMerge 4 f g =
      (h / 2 + α * h + h / 3)⁻¹ *
        ((1 / 2 : ℝ) * (∫ x in model1DCellInterval h α 5, f x * g x) +
          (∫ x in model1DCellInterval h α 4, f x * g x) +
          (1 / 3 : ℝ) * (∫ x in model1DCellInterval h α 3, f x * g x)) := by
  have hvol : (fun r ↦ volume.real (model1DCellInterval h α r)) = model1DWidth h α :=
    funext fun r ↦ volume_real_model1DCellInterval hh hα r
  rw [weightedNghdInner_apply, hvol, weightedNghdVol_model1DMerge_four, sum_model1DMerge_four,
    overlapCount_model1DMerge]
  congr 1; simp only [Matrix.cons_val]; norm_num; ring
/-- Explicit modal DG-SRD coarsening coefficient $\hat{q}_{1,k}$ on the 7-cell model grid. -/
theorem srdCoarsenCoeff_model1D_four {κ : Type*} (h α : ℝ)
    (φHat : Fin 7 → κ → ℝ → ℝ) (uHat : Fin 7 → ℝ → ℝ) (k : κ) :
    srdCoarsenCoeff (fun r f ↦ ∫ x in model1DCellInterval h α r, f x)
        model1DMerge (model1DWidth h α) φHat uHat 4 k =
      (h / 2 + α * h + h / 3)⁻¹ *
        ((1 / 2 : ℝ) * (∫ x in model1DCellInterval h α 5, uHat 5 x * φHat 4 k x) +
          (∫ x in model1DCellInterval h α 4, uHat 4 x * φHat 4 k x) +
          (1 / 3 : ℝ) * (∫ x in model1DCellInterval h α 3, uHat 3 x * φHat 4 k x)) := by
  rw [srdCoarsenCoeff_apply, weightedNghdVol_model1DMerge_four, sum_model1DMerge_four,
    overlapCount_model1DMerge]
  congr 1; simp only [Matrix.cons_val]; norm_num; ring
/-- Single-cell overlap-count cancellation for all five large cells `i ∈ {0, 1, 3, 5, 6}`:
$\langle f, g \rangle_{\hat{K}_i} = \langle f, g \rangle_{K_i}$. -/
theorem weightedNghdInner_model1D_large (h α : ℝ)
    {i : Fin 7} (hi : i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7))) (f g : ℝ → ℝ) :
    weightedNghdInner volume (model1DCellInterval h α) model1DMerge i f g =
      normalizedL2Inner volume (model1DCellInterval h α i) f g :=
  weightedNghdInner_of_singleton volume (model1DCellInterval h α) (model1DMerge_large_eq hi) f g
/-- Single-cell coarsening identity $\hat{q}_{i,k} = \hat{c}_{i,k}$ on all five large cells
`i ∈ {0, 1, 3, 5, 6}` whenever `φHat i = φ i`. -/
theorem srdCoarsenCoeff_model1D_large {κ : Type*} [Fintype κ] [DecidableEq κ]
    (cellInt : Fin 7 → (ℝ → ℝ) →ₗ[ℝ] ℝ) (vol : Fin 7 → ℝ) {φ φHat : Fin 7 → κ → ℝ → ℝ}
    (hOrtho : IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ) (cHat : Fin 7 → κ → ℝ)
    {i : Fin 7} (hi : i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7))) (hφ : φHat i = φ i) (k : κ) :
    srdCoarsenCoeff (fun r ↦ cellInt r) model1DMerge vol φHat
        (fun r ↦ modalExpansion (φ r) (cHat r)) i k = cHat i k :=
  srdCoarsenCoeff_modalExpansion_of_singleton cellInt vol hOrtho cHat
    (model1DMerge_large_eq hi) hφ k

/-! #### Translated/Rescaled Legendre Basis on `[a, b]` and Weighted Non-Orthogonality -/

/-- Translated and rescaled $L^2([a, b])$-orthonormal Legendre basis function of degree `k`:
$\varphi_{a,b,k}(x) = \sqrt{2k + 1}\, P_k\!\left(2\,\frac{x - a}{b - a} - 1\right)$. -/
noncomputable def cellLegendreBasis (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.shiftedLegendreOrthonormal k ((x - a) / (b - a))
theorem cellLegendreBasis_def (a b : ℝ) (k : ℕ) :
    cellLegendreBasis a b k = fun x ↦ Polynomial.shiftedLegendreOrthonormal k ((x - a) / (b - a)) :=
  by rfl
@[simp, grind =] theorem cellLegendreBasis_apply (a b : ℝ) (k : ℕ) (x : ℝ) :
    cellLegendreBasis a b k x = Polynomial.shiftedLegendreOrthonormal k ((x - a) / (b - a)) := by
      rfl
theorem cellLegendreBasis_zero (a b x : ℝ) : cellLegendreBasis a b 0 x = 1 := by
  rw [cellLegendreBasis_apply, Polynomial.shiftedLegendreOrthonormal_zero]
theorem cellLegendreBasis_one (a b x : ℝ) :
    cellLegendreBasis a b 1 x = Real.sqrt 3 * (2 * ((x - a) / (b - a)) - 1) := by
  rw [cellLegendreBasis_apply, Polynomial.shiftedLegendreOrthonormal_apply,
    Polynomial.legendre_one, Polynomial.eval_X]; norm_num
@[fun_prop] theorem continuous_cellLegendreBasis (a b : ℝ) (k : ℕ) :
    Continuous (cellLegendreBasis a b k) := by
  rw [cellLegendreBasis_def]
  exact (Polynomial.continuous_shiftedLegendreOrthonormal k).comp
    ((continuous_id.sub continuous_const).div_const _)
/-- Exact interval-integral $L^2$-orthonormality of `cellLegendreBasis a b` on `[a, b]` (`a < b`).
-/
theorem integral_cellLegendreBasis_mul {a b : ℝ} (hab : a < b) (k l : ℕ) :
    (b - a)⁻¹ * ∫ x in a..b, cellLegendreBasis a b k x * cellLegendreBasis a b l x =
      if k = l then 1 else 0 := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsub := intervalIntegral.integral_comp_mul_sub (a := a) (b := b)
    (fun t ↦ Polynomial.shiftedLegendreOrthonormal k t * Polynomial.shiftedLegendreOrthonormal l t)
    (inv_ne_zero hba_ne) (a / (b - a))
  rw [show (b - a)⁻¹ * a - a / (b - a) = 0 by field_simp [hba_ne]; ring,
    show (b - a)⁻¹ * b - a / (b - a) = 1 by field_simp [hba_ne], inv_inv, smul_eq_mul] at hsub
  rw [show (fun x ↦ cellLegendreBasis a b k x * cellLegendreBasis a b l x) = fun x ↦
      Polynomial.shiftedLegendreOrthonormal k ((b - a)⁻¹ * x - a / (b - a)) *
        Polynomial.shiftedLegendreOrthonormal l ((b - a)⁻¹ * x - a / (b - a)) by
      ext x; simp only [cellLegendreBasis_apply]
      rw [show (x - a) / (b - a) = (b - a)⁻¹ * x - a / (b - a) by ring],
    hsub, Polynomial.integral_shiftedLegendreOrthonormal_mul, ← mul_assoc,
    inv_mul_cancel₀ hba_ne, one_mul]
/-- Exact normalized cell-measure orthonormality of `cellLegendreBasis a b` on `Set.Icc a b`. -/
theorem normalizedL2Inner_cellLegendreBasis {a b : ℝ} (hab : a < b) (k l : ℕ) :
    normalizedL2Inner volume (Set.Icc a b)
        (cellLegendreBasis a b k) (cellLegendreBasis a b l) = if k = l then 1 else 0 := by
  have hvol : volume.real (Set.Icc a b) = b - a := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [normalizedL2Inner_apply, hvol, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  exact integral_cellLegendreBasis_mul hab k l
/-- On any 1D interval grid `[aL i, aR i]` with `aL i < aR i`, the degree-`p` translated/rescaled
Legendre basis satisfies `IsOrthonormalCellBasis`. -/
theorem isOrthonormalCellBasis_cellLegendreBasis {ι : Type*} {aL aR : ι → ℝ}
    (hab : ∀ i, aL i < aR i) (p : ℕ) :
    IsOrthonormalCellBasis (fun i f ↦ ∫ x in Set.Icc (aL i) (aR i), f x) (fun i ↦ aR i - aL i)
      (fun i (k : Fin (p + 1)) ↦ cellLegendreBasis (aL i) (aR i) k.val) := by
  rw [isOrthonormalCellBasis_iff]; intro i k l
  rw [cellInner_apply, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hab i).le, integral_cellLegendreBasis_mul (hab i)]
  simp [Fin.ext_iff]

private lemma integral_Icc_affine (c d u v : ℝ) (huv : u ≤ v) :
    ∫ x in Set.Icc u v, (c * x + d) = (v - u) * (c * ((u + v) / 2) + d) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ c * x).intervalIntegrable u v)
      (continuous_const.intervalIntegrable u v),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring
/-- **Exact weighted inner product of modes `0` and `1` of the shifted Legendre basis on
$\hat{K}_{-1}$**: on $\hat{K}_{-1} = [-(3/2 + \alpha)h, h/2]$,
$\langle \psi_0, \psi_1 \rangle_{\hat{K}_{-1}} = -\frac{\sqrt{3}(1 + \alpha)}
{6 (2 + \alpha) (5/6 + \alpha)}$. -/
theorem weightedNghdInner_model1D_two_legendre_zero_one {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    weightedNghdInner volume (model1DCellInterval h α) model1DMerge 2
        (cellLegendreBasis (-(3 / 2 + α) * h) (h / 2) 0)
        (cellLegendreBasis (-(3 / 2 + α) * h) (h / 2) 1) =
      -(Real.sqrt 3 * (1 + α)) / (6 * (2 + α) * (5 / 6 + α)) := by
  set A : ℝ := -(3 / 2 + α) * h; set B : ℝ := h / 2
  have hBA : B - A = (2 + α) * h := by dsimp [A, B]; ring
  have hBA_ne : B - A ≠ 0 := by rw [hBA]; positivity
  have hfun : (fun x ↦ cellLegendreBasis A B 0 x * cellLegendreBasis A B 1 x) =
      fun x ↦ (2 * Real.sqrt 3 / (B - A)) * x + (-(Real.sqrt 3 * (2 * A / (B - A) + 1))) := by
    ext x; rw [cellLegendreBasis_zero, one_mul, cellLegendreBasis_one]; field_simp [hBA_ne]; ring
  have hint : ∀ r : Fin 7,
      ∫ x in model1DCellInterval h α r, cellLegendreBasis A B 0 x * cellLegendreBasis A B 1 x =
        model1DWidth h α r * ((2 * Real.sqrt 3 / (B - A)) *
          ((model1DLeft h α r + model1DRight h α r) / 2) +
            (-(Real.sqrt 3 * (2 * A / (B - A) + 1)))) := fun r ↦ by
    rw [hfun, model1DCellInterval_apply,
      integral_Icc_affine _ _ _ _ (model1DLeft_lt_model1DRight hh hα r).le,
      model1DRight_sub_model1DLeft]
  rw [weightedNghdInner_model1D_two hh.le hα.le, hint 1, hint 2, hint 3]
  simp only [model1DRight_apply, model1DWidth_apply, model1DLeft_apply,
    Matrix.cons_val_one, Matrix.cons_val]
  have h2α : (2 + α : ℝ) ≠ 0 := by positivity
  have h56α : (5 / 6 + α : ℝ) ≠ 0 := by positivity
  rw [hBA, show h / 2 + α * h + h / 3 = (5 / 6 + α) * h by ring]
  dsimp [A]; field_simp [hh.ne', h2α, h56α]; ring
/-- **Figure 3.2 strict negativity**: the shifted Legendre modes `0` and `1` on $\hat{K}_{-1}$
have strictly negative weighted inner product for every `h > 0, α > 0`. -/
theorem weightedNghdInner_model1D_two_legendre_zero_one_neg {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    weightedNghdInner volume (model1DCellInterval h α) model1DMerge 2
        (cellLegendreBasis (-(3 / 2 + α) * h) (h / 2) 0)
        (cellLegendreBasis (-(3 / 2 + α) * h) (h / 2) 1) < 0 := by
  rw [weightedNghdInner_model1D_two_legendre_zero_one hh hα]
  exact div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity))) (by positivity)
/-- **Figure 3.2 non-orthogonality**: translated/rescaled Legendre polynomials on $\hat{K}_{-1}$
are never orthogonal with respect to `weightedNghdInner`. -/
theorem weightedNghdInner_model1D_two_legendre_zero_one_ne_zero {h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) : weightedNghdInner volume (model1DCellInterval h α) model1DMerge 2
      (cellLegendreBasis (-(3 / 2 + α) * h) (h / 2) 0)
      (cellLegendreBasis (-(3 / 2 + α) * h) (h / 2) 1) ≠ 0 :=
  (weightedNghdInner_model1D_two_legendre_zero_one_neg hh hα).ne
end ModalDgSrd1D

/-! ### 4. Supplementary Material §S1: 1D Convergence Test Problem and Nonuniform Grids -/

section SuppAdvectionExact
/-- Exact periodic linear-advection solution $u(x, t) = \cos(\pi (x - t) + \pi / 3)$ (§S1 `(S1)`).
-/
noncomputable def suppAdvectionExact (x t : ℝ) : ℝ := Real.cos (Real.pi * (x - t) + Real.pi / 3)
theorem suppAdvectionExact_def :
    suppAdvectionExact = fun x t ↦ Real.cos (Real.pi * (x - t) + Real.pi / 3) := by rfl
@[simp, grind =] theorem suppAdvectionExact_apply (x t : ℝ) :
    suppAdvectionExact x t = Real.cos (Real.pi * (x - t) + Real.pi / 3) := by rfl
/-- Spatial derivative of `suppAdvectionExact`. -/
theorem hasDerivAt_suppAdvectionExact_x (x t : ℝ) : HasDerivAt (fun ξ ↦ suppAdvectionExact ξ t)
    (-Real.pi * Real.sin (Real.pi * (x - t) + Real.pi / 3)) x := by
  have harg : HasDerivAt (fun ξ ↦ Real.pi * (ξ - t) + Real.pi / 3) Real.pi x := by
    simpa using (((hasDerivAt_id x).sub_const t).const_mul Real.pi).add_const (Real.pi / 3)
  exact (harg.cos).congr_deriv (by ring)
/-- Temporal derivative of `suppAdvectionExact`. -/
theorem hasDerivAt_suppAdvectionExact_t (x t : ℝ) : HasDerivAt (fun τ ↦ suppAdvectionExact x τ)
    (Real.pi * Real.sin (Real.pi * (x - t) + Real.pi / 3)) t := by
  have harg : HasDerivAt (fun τ ↦ Real.pi * (x - τ) + Real.pi / 3) (-Real.pi) t := by
    simpa using (((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul Real.pi).add_const
      (Real.pi / 3)
  exact (harg.cos).congr_deriv (by ring)
/-- `suppAdvectionExact` satisfies $u_t + u_x = 0$ everywhere on $\mathbb{R}^2$. -/
theorem suppAdvectionExact_pde (x t : ℝ) :
    deriv (fun τ ↦ suppAdvectionExact x τ) t + deriv (fun ξ ↦ suppAdvectionExact ξ t) x = 0 := by
  rw [(hasDerivAt_suppAdvectionExact_t x t).deriv, (hasDerivAt_suppAdvectionExact_x x t).deriv]
  ring
/-- Spatial `2`-periodicity $u(x + 2, t) = u(x, t)$ matching periodic boundaries on $[-1, 1]$. -/
theorem suppAdvectionExact_periodic_x (x t : ℝ) :
    suppAdvectionExact (x + 2) t = suppAdvectionExact x t := by
  rw [suppAdvectionExact_apply, suppAdvectionExact_apply,
    show Real.pi * (x + 2 - t) + Real.pi / 3 = (Real.pi * (x - t) + Real.pi / 3) + 2 * Real.pi by
      ring, Real.cos_add_two_pi]
/-- Initial condition $u(x, 0) = \cos(\pi x + \pi / 3)$. -/
theorem suppAdvectionExact_zero (x : ℝ) :
    suppAdvectionExact x 0 = Real.cos (Real.pi * x + Real.pi / 3) := by
  simp [suppAdvectionExact_apply]
/-- Half-period sign flip $u(x, 1) = -u(x, 0)$ at final test time $T = 1$. -/
theorem suppAdvectionExact_one (x : ℝ) : suppAdvectionExact x 1 = -suppAdvectionExact x 0 := by
  rw [suppAdvectionExact_apply, suppAdvectionExact_zero,
    show Real.pi * (x - 1) + Real.pi / 3 = (Real.pi * x + Real.pi / 3) - Real.pi by ring,
    Real.cos_sub_pi]
/-- Full temporal period $u(x, 2) = u(x, 0)$. -/
theorem suppAdvectionExact_two (x : ℝ) : suppAdvectionExact x 2 = suppAdvectionExact x 0 := by
  rw [suppAdvectionExact_apply, suppAdvectionExact_zero,
    show Real.pi * (x - 2) + Real.pi / 3 = (Real.pi * x + Real.pi / 3) - 2 * Real.pi by ring,
    Real.cos_sub_two_pi]
/-- Supplementary `(S2)` time step matches `dgCflTimeStep1D (9 / 10) 1 h p`. -/
theorem dgCflTimeStep1D_supp_s2 (h : ℝ) (p : ℕ) :
    dgCflTimeStep1D (9 / 10) 1 h p = (9 / 10 : ℝ) / (2 * (p : ℝ) + 1) * h := by
  simp [dgCflTimeStep1D_apply]; ring
end SuppAdvectionExact

section SuppRandomPairGrid
/-- Large-cell size $h = 2 / N$ in the randomly generated pair grid of Supplementary §S1.1. -/
noncomputable def randPairH (N : ℕ) : ℝ := 2 / (N : ℝ)
theorem randPairH_def : randPairH = fun (N : ℕ) ↦ (2 : ℝ) / (N : ℝ) := by rfl
@[simp, grind =] theorem randPairH_apply (N : ℕ) : randPairH N = 2 / (N : ℝ) := by rfl
section PairDefs
variable {N : ℕ}
/-- Small-cell volume fraction $\alpha_i = \gamma_i / \sum_k \gamma_k$ in pair `i` (§S1.1). -/
noncomputable def randPairAlpha (γ : Fin (N - 1) → ℝ) (i : Fin (N - 1)) : ℝ := γ i / ∑ k, γ k
theorem randPairAlpha_def (γ : Fin (N - 1) → ℝ) :
    randPairAlpha γ = fun i ↦ γ i / ∑ k, γ k := by rfl
@[simp, grind =] theorem randPairAlpha_apply (γ : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    randPairAlpha γ i = γ i / ∑ k, γ k := by rfl
/-- Cell widths on the `2 * (N - 1)`-cell randomly generated pair grid indexed by
`Fin (N - 1) × Bool` (`smallSlot i` chooses the left/right slot of the small cell in pair `i`). -/
noncomputable def randPairWidth (γ : Fin (N - 1) → ℝ) (smallSlot : Fin (N - 1) → Bool)
    (cell : Fin (N - 1) × Bool) : ℝ :=
  if cell.2 = smallSlot cell.1 then randPairAlpha γ cell.1 * randPairH N else randPairH N
theorem randPairWidth_def (γ : Fin (N - 1) → ℝ) (smallSlot : Fin (N - 1) → Bool) :
    randPairWidth γ smallSlot = fun cell ↦
      if cell.2 = smallSlot cell.1 then randPairAlpha γ cell.1 * randPairH N else randPairH N := by
        rfl
@[simp, grind =] theorem randPairWidth_apply (γ : Fin (N - 1) → ℝ)
    (smallSlot : Fin (N - 1) → Bool) (cell : Fin (N - 1) × Bool) :
    randPairWidth γ smallSlot cell =
      if cell.2 = smallSlot cell.1 then randPairAlpha γ cell.1 * randPairH N else randPairH N := by
        rfl
/-- Sibling merging neighborhoods on the randomly generated pair grid: each small cell merges with
its larger sibling, while each large cell remains a singleton. -/
def randPairMerge (smallSlot : Fin (N - 1) → Bool) (cell : Fin (N - 1) × Bool) :
    Finset (Fin (N - 1) × Bool) :=
  if cell.2 = smallSlot cell.1 then {(cell.1, false), (cell.1, true)} else {cell}
theorem randPairMerge_def (smallSlot : Fin (N - 1) → Bool) : randPairMerge smallSlot = fun cell ↦
    if cell.2 = smallSlot cell.1 then {(cell.1, false), (cell.1, true)} else {cell} := by rfl
@[simp, grind =] theorem randPairMerge_apply (smallSlot : Fin (N - 1) → Bool)
    (cell : Fin (N - 1) × Bool) : randPairMerge smallSlot cell =
      if cell.2 = smallSlot cell.1 then {(cell.1, false), (cell.1, true)} else {cell} := by rfl
private lemma sum_pos_of_two_le (hN : 2 ≤ N) {γ : Fin (N - 1) → ℝ} (hγ : ∀ k, 0 < γ k) :
    0 < ∑ k : Fin (N - 1), γ k :=
  Finset.sum_pos (fun k _ ↦ hγ k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
/-- Normalized small-cell fractions satisfy $\sum_i \alpha_i = 1$. -/
theorem sum_randPairAlpha (hN : 2 ≤ N) {γ : Fin (N - 1) → ℝ} (hγ : ∀ k, 0 < γ k) :
    ∑ i : Fin (N - 1), randPairAlpha γ i = 1 := by
  simp only [randPairAlpha_apply, ← Finset.sum_div, div_self (sum_pos_of_two_le hN hγ).ne']
/-- The sum of all small-cell lengths equals $h = 2 / N$. -/
theorem sum_randPairAlpha_mul_h (hN : 2 ≤ N) {γ : Fin (N - 1) → ℝ} (hγ : ∀ k, 0 < γ k) :
    ∑ i : Fin (N - 1), randPairAlpha γ i * randPairH N = randPairH N := by
  rw [← Finset.sum_mul, sum_randPairAlpha hN hγ, one_mul]
/-- The total length of all `2 * (N - 1)` cells in the randomly generated pair grid equals `2`. -/
theorem sum_randPairWidth (hN : 2 ≤ N) {γ : Fin (N - 1) → ℝ} (hγ : ∀ k, 0 < γ k)
    (smallSlot : Fin (N - 1) → Bool) :
    ∑ cell : Fin (N - 1) × Bool, randPairWidth γ smallSlot cell = 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [Fintype.sum_prod_type]
  have hpair : ∀ i : Fin (N - 1), ∑ b : Bool, randPairWidth γ smallSlot (i, b) =
      randPairAlpha γ i * randPairH N + randPairH N := fun i ↦ by
    rw [Fintype.sum_bool]; cases h : smallSlot i <;> simp [randPairWidth_apply, h, add_comm]
  simp_rw [hpair]; rw [Finset.sum_add_distrib, sum_randPairAlpha_mul_h hN hγ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsub, randPairH_apply]
  field_simp [hN_ne]; ring
/-- The sibling merging assignment `randPairMerge smallSlot` is a merging cover. -/
theorem isMergingCover_randPairMerge (smallSlot : Fin (N - 1) → Bool) :
    IsMergingCover (randPairMerge smallSlot) := by
  rw [isMergingCover_iff]; rintro ⟨i, b⟩; rw [randPairMerge_apply]; split_ifs
  · cases b <;> simp
  · simp
/-- Every small cell in the randomly generated pair grid has overlap count `1`. -/
theorem overlapCount_randPairMerge_small (smallSlot : Fin (N - 1) → Bool) (i : Fin (N - 1)) :
    overlapCount (randPairMerge smallSlot) (i, smallSlot i) = 1 := by
  have hset : overlapSet (randPairMerge smallSlot) (i, smallSlot i) = {(i, smallSlot i)} := by
    ext ⟨j, b⟩; rw [mem_overlapSet_iff, randPairMerge_apply]
    by_cases hij : j = i
    · subst hij; cases b <;> cases smallSlot j <;> simp
    · split_ifs <;> simp [hij, Ne.symm hij]
  rw [overlapCount_apply, hset, Finset.card_singleton]
/-- Every large cell in the randomly generated pair grid has overlap count `2`. -/
theorem overlapCount_randPairMerge_large (smallSlot : Fin (N - 1) → Bool) (i : Fin (N - 1)) :
    overlapCount (randPairMerge smallSlot) (i, !smallSlot i) = 2 := by
  have hset : overlapSet (randPairMerge smallSlot) (i, !smallSlot i) = {(i, false), (i, true)} := by
    ext ⟨j, b⟩; rw [mem_overlapSet_iff, randPairMerge_apply]
    by_cases hij : j = i
    · subst hij; cases b <;> cases smallSlot j <;> simp
    · split_ifs <;> simp [hij, Ne.symm hij]
  rw [overlapCount_apply, hset, Finset.card_pair (by simp)]
/-- Every merging neighborhood in the randomly generated pair grid has volume at least `h = 2 / N`.
-/
theorem randPairH_le_sum_randPairWidth_merge (hN : 2 ≤ N) {γ : Fin (N - 1) → ℝ}
    (hγ : ∀ k, 0 < γ k) (smallSlot : Fin (N - 1) → Bool) (cell : Fin (N - 1) × Bool) :
    randPairH N ≤ ∑ r ∈ randPairMerge smallSlot cell, randPairWidth γ smallSlot r := by
  rcases cell with ⟨i, b⟩; rw [randPairMerge_apply]; split_ifs with hb
  · rw [Finset.sum_pair (by simp)]
    have hα_pos : 0 < randPairAlpha γ i := div_pos (hγ i) (sum_pos_of_two_le hN hγ)
    have hh_pos : 0 < randPairH N := div_pos two_pos (Nat.cast_pos.mpr (by omega))
    cases h : smallSlot i <;>
      simp only [randPairWidth_apply, h, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      nlinarith
  · simp only [Finset.sum_singleton, randPairWidth_apply, hb, ↓reduceIte, le_rfl]
end PairDefs
end SuppRandomPairGrid

section SuppTwoSmallCellsGrid
/-- Large-cell size $h = 2 / (2N + 1 + 2\alpha)$ in the two-small-cells grid (§S1.2). -/
noncomputable def twoSmallCellsH (N : ℕ) (α : ℝ) : ℝ := 2 / (2 * (N : ℝ) + 1 + 2 * α)
theorem twoSmallCellsH_def (N : ℕ) (α : ℝ) :
    twoSmallCellsH N α = 2 / (2 * (N : ℝ) + 1 + 2 * α) := by rfl
@[simp, grind =] theorem twoSmallCellsH_apply (N : ℕ) (α : ℝ) :
    twoSmallCellsH N α = 2 / (2 * (N : ℝ) + 1 + 2 * α) := by rfl
theorem twoSmallCellsH_pos (N : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 < twoSmallCellsH N α :=
  div_pos two_pos (by positivity)
/-- Cell widths of the `2 * N + 3`-cell two-small-cells grid: `2 * N + 1` large cells of width
`twoSmallCellsH N α` and two small cells (`N` and `N + 2`) of width `α * twoSmallCellsH N α`. -/
noncomputable def twoSmallCellsWidth (N : ℕ) (α : ℝ) (i : Fin (2 * N + 3)) : ℝ :=
  if i.val = N ∨ i.val = N + 2 then α * twoSmallCellsH N α else twoSmallCellsH N α
theorem twoSmallCellsWidth_def (N : ℕ) (α : ℝ) : twoSmallCellsWidth N α = fun i ↦
    if i.val = N ∨ i.val = N + 2 then α * twoSmallCellsH N α else twoSmallCellsH N α := by rfl
@[simp, grind =] theorem twoSmallCellsWidth_apply (N : ℕ) (α : ℝ) (i : Fin (2 * N + 3)) :
    twoSmallCellsWidth N α i =
      if i.val = N ∨ i.val = N + 2 then α * twoSmallCellsH N α else twoSmallCellsH N α := by rfl
/-- Total length of all `2 * N + 3` cells in the two-small-cells grid equals `2`. -/
theorem sum_twoSmallCellsWidth (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ i : Fin (2 * N + 3), twoSmallCellsWidth N α i = 2 := by
  let sSmall : Finset (Fin (2 * N + 3)) := {⟨N, by omega⟩, ⟨N + 2, by omega⟩}
  have hfilt : Finset.univ.filter (fun i : Fin (2 * N + 3) ↦ i.val = N ∨ i.val = N + 2) =
      sSmall := by ext i; simp [sSmall, Fin.ext_iff]
  have hcard_small : sSmall.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  have hcard_large :
      (Finset.univ.filter (fun i : Fin (2 * N + 3) ↦ ¬ (i.val = N ∨ i.val = N + 2))).card =
        2 * N + 1 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * N + 3))))
      (p := fun i : Fin (2 * N + 3) ↦ i.val = N ∨ i.val = N + 2)
    rw [hfilt, hcard_small, Finset.card_univ, Fintype.card_fin] at hadd; omega
  simp only [twoSmallCellsWidth_apply, Finset.sum_ite, Finset.sum_const, hfilt, hcard_small,
    hcard_large, nsmul_eq_mul, twoSmallCellsH_apply]
  have hden : 2 * (N : ℝ) + 1 + 2 * α ≠ 0 := by positivity
  push_cast; field_simp [hden]; ring
/-- Left-right merging neighborhoods on the `2 * N + 3`-cell two-small-cells grid (`N ≥ 1`). -/
def twoSmallCellsMerge (N : ℕ) (i : Fin (2 * N + 3)) : Finset (Fin (2 * N + 3)) :=
  if hN : 1 ≤ N then
    if i.val = N then {⟨N - 1, by omega⟩, ⟨N, by omega⟩, ⟨N + 1, by omega⟩}
    else if i.val = N + 2 then {⟨N + 1, by omega⟩, ⟨N + 2, by omega⟩, ⟨N + 3, by omega⟩}
    else {i} else {i}
theorem twoSmallCellsMerge_def (N : ℕ) : twoSmallCellsMerge N = fun i ↦ if hN : 1 ≤ N then
    if i.val = N then {⟨N - 1, by omega⟩, ⟨N, by omega⟩, ⟨N + 1, by omega⟩}
    else if i.val = N + 2 then {⟨N + 1, by omega⟩, ⟨N + 2, by omega⟩, ⟨N + 3, by omega⟩}
    else {i} else {i} := by rfl
@[simp, grind =] theorem twoSmallCellsMerge_apply (N : ℕ) (i : Fin (2 * N + 3)) :
    twoSmallCellsMerge N i = if hN : 1 ≤ N then
      if i.val = N then {⟨N - 1, by omega⟩, ⟨N, by omega⟩, ⟨N + 1, by omega⟩}
      else if i.val = N + 2 then {⟨N + 1, by omega⟩, ⟨N + 2, by omega⟩, ⟨N + 3, by omega⟩}
      else {i} else {i} := by rfl
/-- `twoSmallCellsMerge N` is a merging cover on `Fin (2 * N + 3)`. -/
theorem isMergingCover_twoSmallCellsMerge (N : ℕ) : IsMergingCover (twoSmallCellsMerge N) := by
  rw [isMergingCover_iff]; intro i; rw [twoSmallCellsMerge_apply]
  split_ifs with hN h1 h2 <;> simp [Fin.ext_iff, *]

section TwoSmallMergeProps
variable {N : ℕ}
/-- Exact overlap counts on the `2 * N + 3`-cell two-small-cells grid (`1 ≤ N`). -/
theorem overlapCount_twoSmallCellsMerge (hN : 1 ≤ N) (i : Fin (2 * N + 3)) :
    overlapCount (twoSmallCellsMerge N) i =
      if i.val = N + 1 then 3 else if i.val = N - 1 ∨ i.val = N + 3 then 2 else 1 := by
  have hset : overlapSet (twoSmallCellsMerge N) i =
      if i.val = N + 1 then {⟨N, by omega⟩, ⟨N + 1, by omega⟩, ⟨N + 2, by omega⟩}
      else if i.val = N - 1 then {⟨N - 1, by omega⟩, ⟨N, by omega⟩}
      else if i.val = N + 3 then {⟨N + 2, by omega⟩, ⟨N + 3, by omega⟩} else {i} := by
    ext j; rw [mem_overlapSet_iff, twoSmallCellsMerge_apply]; simp only [hN, ↓reduceDIte]
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega
  rw [overlapCount_apply, hset]
  by_cases hi1 : i.val = N + 1
  · simp only [hi1, ↓reduceIte]
    have h1 : (⟨N, by omega⟩ : Fin (2 * N + 3)) ∉
        ({⟨N + 1, by omega⟩, ⟨N + 2, by omega⟩} : Finset (Fin (2 * N + 3))) := by simp [Fin.ext_iff]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair (by simp [Fin.ext_iff])]
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i.val = N - 1
    · simp only [hi2, true_or, ↓reduceIte]; exact Finset.card_pair (by simp [Fin.ext_iff]; omega)
    · simp only [hi2, false_or, ↓reduceIte]
      by_cases hi3 : i.val = N + 3
      · simp only [hi3, ↓reduceIte]; exact Finset.card_pair (by simp [Fin.ext_iff])
      · simp only [hi3, ↓reduceIte, Finset.card_singleton]
private lemma sum_twoSmallCellsMerge_small (hN : 1 ≤ N) {F : Fin (2 * N + 3) → ℝ} :
    (∑ r ∈ twoSmallCellsMerge N ⟨N, by omega⟩, F r =
        F ⟨N - 1, by omega⟩ + F ⟨N, by omega⟩ + F ⟨N + 1, by omega⟩) ∧
      (∑ r ∈ twoSmallCellsMerge N ⟨N + 2, by omega⟩, F r =
        F ⟨N + 1, by omega⟩ + F ⟨N + 2, by omega⟩ + F ⟨N + 3, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · rw [twoSmallCellsMerge_apply]; simp only [hN, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_singleton]; ring
  · rw [twoSmallCellsMerge_apply]; simp only [hN, ↓reduceDIte, show N + 2 ≠ N by omega, ↓reduceIte]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_singleton]; ring
/-- Unweighted merged neighborhood length of the left small cell equals `(2 + α) * h`. -/
theorem sum_twoSmallCellsWidth_smallLeft (hN : 1 ≤ N) (α : ℝ) :
    ∑ r ∈ twoSmallCellsMerge N ⟨N, by omega⟩, twoSmallCellsWidth N α r =
      (2 + α) * twoSmallCellsH N α := by
  rw [(sum_twoSmallCellsMerge_small hN).1]
  simp only [twoSmallCellsWidth_apply, show ¬ (N - 1 = N ∨ N - 1 = N + 2) by omega,
    show ¬ (N + 1 = N ∨ N + 1 = N + 2) by omega, true_or, ↓reduceIte]; ring
/-- Unweighted merged neighborhood length of the right small cell equals `(2 + α) * h`. -/
theorem sum_twoSmallCellsWidth_smallRight (hN : 1 ≤ N) (α : ℝ) :
    ∑ r ∈ twoSmallCellsMerge N ⟨N + 2, by omega⟩, twoSmallCellsWidth N α r =
      (2 + α) * twoSmallCellsH N α := by
  rw [(sum_twoSmallCellsMerge_small hN).2]
  simp only [twoSmallCellsWidth_apply, show ¬ (N + 1 = N ∨ N + 1 = N + 2) by omega,
    show ¬ (N + 3 = N ∨ N + 3 = N + 2) by omega, or_true, ↓reduceIte]; ring
/-- Weighted neighborhood volume of the left small cell equals `(5 / 6 + α) * h`. -/
theorem weightedNghdVol_twoSmallCells_smallLeft (hN : 1 ≤ N) (α : ℝ) :
    weightedNghdVol (twoSmallCellsMerge N) (twoSmallCellsWidth N α) ⟨N, by omega⟩ =
      (5 / 6 + α) * twoSmallCellsH N α := by
  rw [weightedNghdVol_apply, (sum_twoSmallCellsMerge_small hN).1,
    overlapCount_twoSmallCellsMerge hN, overlapCount_twoSmallCellsMerge hN,
    overlapCount_twoSmallCellsMerge hN]
  simp only [twoSmallCellsWidth_apply, show ¬ (N - 1 = N ∨ N - 1 = N + 2) by omega,
    show ¬ (N + 1 = N ∨ N + 1 = N + 2) by omega, show N - 1 ≠ N + 1 by omega,
    show N ≠ N - 1 by omega, show N ≠ N + 1 by omega, show N ≠ N + 3 by omega,
    ↓reduceIte, true_or, or_self]; norm_num; ring
/-- Weighted neighborhood volume of the right small cell equals `(5 / 6 + α) * h`. -/
theorem weightedNghdVol_twoSmallCells_smallRight (hN : 1 ≤ N) (α : ℝ) :
    weightedNghdVol (twoSmallCellsMerge N) (twoSmallCellsWidth N α) ⟨N + 2, by omega⟩ =
      (5 / 6 + α) * twoSmallCellsH N α := by
  rw [weightedNghdVol_apply, (sum_twoSmallCellsMerge_small hN).2,
    overlapCount_twoSmallCellsMerge hN, overlapCount_twoSmallCellsMerge hN,
    overlapCount_twoSmallCellsMerge hN]
  simp only [twoSmallCellsWidth_apply, show ¬ (N + 1 = N ∨ N + 1 = N + 2) by omega,
    show ¬ (N + 3 = N ∨ N + 3 = N + 2) by omega, show N + 2 ≠ N + 1 by omega,
    show N + 2 ≠ N - 1 by omega, show N + 2 ≠ N + 3 by omega, show N + 3 ≠ N + 1 by omega,
    ↓reduceIte, or_true, or_self]; norm_num; ring
end TwoSmallMergeProps
end SuppTwoSmallCellsGrid

end Papers.arxiv_2102_01857
