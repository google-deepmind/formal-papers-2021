module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir García-Morales, "A constructive
   theory of shape", arXiv:2106.13709, https://arxiv.org/abs/2106.13709, DOI:
   https://doi.org/10.1016/j.chaos.2021.111426. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Combination

/-!
# Landmark Centroids, Dynamical Landmark Generators, and Concrete Shape Models

This module formalizes the landmark centroid operator, discrete-time and forward-Euler dynamical
landmark generators, a planar harmonic periodic-orbit and positively invariant closed-disk model,
and the concrete 1D, 2D, fractal, knot, and Lorenz landmark configurations studied in
V. García-Morales, *A constructive theory of shape* (`arXiv:2106.13709v2`).

## Main declarations

* **Landmark centroids**: `Papers.arxiv_2106_13709.landmarkCentroid`,
  `Papers.arxiv_2106_13709.landmarkCentroid_const`,
  `Papers.arxiv_2106_13709.LinearMap.map_landmarkCentroid`,
  `Papers.arxiv_2106_13709.AffineMap.map_landmarkCentroid`,
  `Papers.arxiv_2106_13709.landmarkCentroid_sub_const`,
  `Papers.arxiv_2106_13709.landmarkCentroid_sub_self`,
  `Papers.arxiv_2106_13709.landmarkCentroid_mem_convexHull`.
* **Forward-Euler and discrete-map landmark generators**: `Papers.arxiv_2106_13709.eulerStep`,
  `Papers.arxiv_2106_13709.eulerLandmarks`, `Papers.arxiv_2106_13709.eulerLandmarks_zero`,
  `Papers.arxiv_2106_13709.eulerLandmarks_succ`, `Papers.arxiv_2106_13709.discreteMapLandmarks`,
  `Papers.arxiv_2106_13709.discreteMapLandmarks_zero`,
  `Papers.arxiv_2106_13709.discreteMapLandmarks_succ`,
  `Papers.arxiv_2106_13709.discreteMapLandmarks_mem_of_mapsTo`.
* **Euclidean helpers and planar harmonic periodic orbit**: `Papers.arxiv_2106_13709.euclid2`,
  `Papers.arxiv_2106_13709.euclid3`, `Papers.arxiv_2106_13709.norm_sq_euclid2`,
  `Papers.arxiv_2106_13709.harmonicField`, `Papers.arxiv_2106_13709.unitCircleOrbit`,
  `Papers.arxiv_2106_13709.hasDerivAt_unitCircleOrbit`,
  `Papers.arxiv_2106_13709.isGlobalForwardODESol_unitCircleOrbit`,
  `Papers.arxiv_2106_13709.periodic_unitCircleOrbit`,
  `Papers.arxiv_2106_13709.unitCircleOrbit_mem_closedBall`,
  `Papers.arxiv_2106_13709.isPositivelyInvariant_harmonicField_closedBall`,
  `Papers.arxiv_2106_13709.unitCircleThreeLandmarks`.
* **1D time-series and waveform landmarks**: `Papers.arxiv_2106_13709.logisticLandmarks`,
  `Papers.arxiv_2106_13709.logisticLandmarks_succ`,
  `Papers.arxiv_2106_13709.logisticLandmarks_mem_Icc_zero_one`,
  `Papers.arxiv_2106_13709.logisticLandmarks_chaotic_mem_Icc_zero_one`,
  `Papers.arxiv_2106_13709.waveformLandmarks`, `Papers.arxiv_2106_13709.waveformLandmarks_mem_Icc`,
  `Papers.arxiv_2106_13709.landmarkCentroid_waveformLandmarks`.
* **2D triangles, dihedral symmetries, regular/star polygons, and lemniscates**:
  `Papers.arxiv_2106_13709.triangleLandmarks`,
  `Papers.arxiv_2106_13709.weightedTriangleLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_triangleLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_weightedTriangleLandmarks`,
  `Papers.arxiv_2106_13709.norm_landmarkCentroid_weightedTriangle_lt`,
  `Papers.arxiv_2106_13709.planarRot`, `Papers.arxiv_2106_13709.planarReflectX`,
  `Papers.arxiv_2106_13709.regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.starPolygonLandmarks`, `Papers.arxiv_2106_13709.hexGraphLandmarks`,
  `Papers.arxiv_2106_13709.norm_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.starPolygonLandmarks_mem_closedBall`,
  `Papers.arxiv_2106_13709.planarRot_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.planarReflectX_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_starPolygonLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_hexGraphLandmarks`,
  `Papers.arxiv_2106_13709.lemniscateCrossLandmarks`,
  `Papers.arxiv_2106_13709.lemniscateSplitLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_lemniscateCrossLandmarks`,
  `Papers.arxiv_2106_13709.landmarkCentroid_lemniscateSplitLandmarks`.
* **Hilbert space-filling substitution landmarks**: `Papers.arxiv_2106_13709.hilbertSub`,
  `Papers.arxiv_2106_13709.hilbertLandmarks`, `Papers.arxiv_2106_13709.hilbertLandmarks_zero`,
  `Papers.arxiv_2106_13709.hilbertLandmarks_one_eq`,
  `Papers.arxiv_2106_13709.hilbertLandmarks_mem_box`, `Papers.arxiv_2106_13709.sum_hilbertSub`,
  `Papers.arxiv_2106_13709.sum_hilbertLandmarks_eq_zero`,
  `Papers.arxiv_2106_13709.landmarkCentroid_hilbertLandmarks`.
* **3D trefoil knot and Lorenz forward-Euler landmarks**:
  `Papers.arxiv_2106_13709.trefoilLandmarks`, `Papers.arxiv_2106_13709.trefoilLandmarks_mem_Icc`,
  `Papers.arxiv_2106_13709.landmarkCentroid_trefoilLandmarks`,
  `Papers.arxiv_2106_13709.lorenzField`, `Papers.arxiv_2106_13709.lorenzEulerLandmarks`,
  `Papers.arxiv_2106_13709.lorenzEulerLandmarks_succ_zero`,
  `Papers.arxiv_2106_13709.lorenzEulerLandmarks_succ_one`,
  `Papers.arxiv_2106_13709.lorenzEulerLandmarks_succ_two`.

## Source correspondence

* `shapetheory.tex` (`arXiv:2106.13709v2`):
  * Section II (lines 156, 186): landmark centroid $\mathbf{r}^*$
    (`Papers.arxiv_2106_13709.landmarkCentroid`) and affine/Procrustean centering properties.
  * Section IV (Eqs. (30)–(31), lines 257–306): forward-Euler landmark discretization
    (`Papers.arxiv_2106_13709.eulerStep`, `Papers.arxiv_2106_13709.eulerLandmarks`), discrete-map
    landmark iteration (`Papers.arxiv_2106_13709.discreteMapLandmarks`), and planar periodic-orbit
    / positively invariant convex closed-disk witness (`Papers.arxiv_2106_13709.harmonicField`,
    `Papers.arxiv_2106_13709.unitCircleOrbit`,
    `Papers.arxiv_2106_13709.isPositivelyInvariant_harmonicField_closedBall`).
  * Section V.A (Eq. (37), Figs. 1–2, lines 314–352): logistic map landmarks
    (`Papers.arxiv_2106_13709.logisticLandmarks`) with chaotic specialization $\mu = 7/2$,
    $y_0 = 3/10$ and five-point periodic waveform (`Papers.arxiv_2106_13709.waveformLandmarks`).
  * Section V.B (Eqs. (49), (53), (56), (59), (62), (63), (64), lines 417–573): unweighted and
    origin-weighted triangles, regular $P$-gons and dihedral symmetries, star polygons, connected
    planar hex-graph landmarks, and four-point / six-point Bernoulli lemniscate landmark models.
  * Section V.C (Eqs. (65)–(66), lines 574–618): recursive $4^Q$-point Hilbert curve substitution
    landmarks (`Papers.arxiv_2106_13709.hilbertSub`, `Papers.arxiv_2106_13709.hilbertLandmarks`),
    unit-box confinement, and exact centroid vanishing.
  * Section V.D (Eq. (75), lines 619–669) and Section V.E (Eqs. (76)–(81), lines 671–693):
    nine-landmark 3D trefoil knot configuration (`Papers.arxiv_2106_13709.trefoilLandmarks`) and
    forward-Euler Lorenz system landmarks (`Papers.arxiv_2106_13709.lorenzField`,
    `Papers.arxiv_2106_13709.lorenzEulerLandmarks`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_13709

/-! ### 1. Landmark Centroid -/

section LandmarkCentroid

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The centroid (arithmetic mean) $\frac{1}{N} \sum_{j=0}^{N-1} r_j$ of an ordered family of $N$
landmarks $r : \mathrm{Fin}\, N \to E$ in a real module $E$. -/
noncomputable def landmarkCentroid (N : ℕ) (r : Fin N → E) : E :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, r j

/-- Function-level definitional formula for `ConstructiveShape.landmarkCentroid`. -/
theorem landmarkCentroid_def (N : ℕ) :
    landmarkCentroid (E := E) N = fun r ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, r j := rfl

/-- Pointwise evaluation of `ConstructiveShape.landmarkCentroid` as the arithmetic mean of the $N$
landmarks. -/
@[grind =]
theorem landmarkCentroid_apply (N : ℕ) (r : Fin N → E) :
    landmarkCentroid N r = (N : ℝ)⁻¹ • ∑ j : Fin N, r j := rfl

/-- The centroid of the identically zero landmark configuration vanishes. -/
@[simp, grind =]
theorem landmarkCentroid_zero_right (N : ℕ) :
    landmarkCentroid N (0 : Fin N → E) = 0 := by
  simp [landmarkCentroid_apply]

/-- `ConstructiveShape.landmarkCentroid` distributes over pointwise addition of landmark
families. -/
theorem landmarkCentroid_add (N : ℕ) (r₁ r₂ : Fin N → E) :
    landmarkCentroid N (fun j ↦ r₁ j + r₂ j) = landmarkCentroid N r₁ + landmarkCentroid N r₂ := by
  rw [landmarkCentroid_apply, landmarkCentroid_apply, landmarkCentroid_apply,
    Finset.sum_add_distrib, smul_add]

/-- `ConstructiveShape.landmarkCentroid` distributes over pointwise subtraction of landmark
families. -/
theorem landmarkCentroid_sub (N : ℕ) (r₁ r₂ : Fin N → E) :
    landmarkCentroid N (fun j ↦ r₁ j - r₂ j) = landmarkCentroid N r₁ - landmarkCentroid N r₂ := by
  rw [landmarkCentroid_apply, landmarkCentroid_apply, landmarkCentroid_apply,
    Finset.sum_sub_distrib, smul_sub]

/-- `ConstructiveShape.landmarkCentroid` commutes with scalar multiplication by
$c \in \mathbb{R}$. -/
theorem landmarkCentroid_smul (N : ℕ) (c : ℝ) (r : Fin N → E) :
    landmarkCentroid N (fun j ↦ c • r j) = c • landmarkCentroid N r := by
  rw [landmarkCentroid_apply, landmarkCentroid_apply, ← Finset.smul_sum, smul_comm]

/-- For $N \neq 0$, the centroid of a constant $N$-landmark family equals that constant vector. -/
@[simp]
theorem landmarkCentroid_const (N : ℕ) [NeZero N] (c : E) :
    landmarkCentroid N (fun _ ↦ c) = c := by
  rw [landmarkCentroid_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ N c, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_smul]

/-- Every $\mathbb{R}$-linear map commutes with `Papers.arxiv_2106_13709.landmarkCentroid`. -/
theorem LinearMap.map_landmarkCentroid (f : E →ₗ[ℝ] F) (N : ℕ) (r : Fin N → E) :
    f (landmarkCentroid N r) = landmarkCentroid N (fun j ↦ f (r j)) := by
  rw [landmarkCentroid_apply, landmarkCentroid_apply, map_smul, map_sum]

/-- Every $\mathbb{R}$-affine map commutes with `Papers.arxiv_2106_13709.landmarkCentroid` when
$N \neq 0$. -/
theorem AffineMap.map_landmarkCentroid (f : E →ᵃ[ℝ] F) (N : ℕ) [NeZero N] (r : Fin N → E) :
    f (landmarkCentroid N r) = landmarkCentroid N (fun j ↦ f (r j)) := by
  have hf (x : E) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  have hfun : (fun j ↦ f (r j)) = fun j ↦ f.linear (r j) + f 0 := funext fun j ↦ hf (r j)
  rw [hf (landmarkCentroid N r), hfun, landmarkCentroid_add, landmarkCentroid_const,
    LinearMap.map_landmarkCentroid]

/-- Subtracting a constant vector $c$ from every landmark translates the centroid by $-c$ when
$N \neq 0$. -/
theorem landmarkCentroid_sub_const (N : ℕ) [NeZero N] (r : Fin N → E) (c : E) :
    landmarkCentroid N (fun j ↦ r j - c) = landmarkCentroid N r - c := by
  rw [landmarkCentroid_sub, landmarkCentroid_const]

/-- Subtracting the landmark centroid from every landmark centers the landmark family at the origin
when $N \neq 0$. -/
@[simp]
theorem landmarkCentroid_sub_self (N : ℕ) [NeZero N] (r : Fin N → E) :
    landmarkCentroid N (fun j ↦ r j - landmarkCentroid N r) = 0 := by
  rw [landmarkCentroid_sub_const, sub_self]

/-- For $N \neq 0$, the landmark centroid belongs to the convex hull of the landmark set
$\mathrm{range}(r)$. -/
theorem landmarkCentroid_mem_convexHull (N : ℕ) [NeZero N] (r : Fin N → E) :
    landmarkCentroid N r ∈ convexHull ℝ (Set.range r) := by
  rw [landmarkCentroid_apply, Finset.smul_sum]
  refine (convex_convexHull ℝ (Set.range r)).sum_mem (fun _ _ ↦ by positivity) ?_
    (fun j _ ↦ subset_convexHull ℝ (Set.range r) ⟨j, rfl⟩)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- Coordinate evaluation of `ConstructiveShape.landmarkCentroid` on Euclidean space
$\mathrm{EuclideanSpace}\, \mathbb{R}\, \iota$. -/
@[simp, grind =]
theorem landmarkCentroid_euclid_apply {ι : Type*} (N : ℕ)
    (r : Fin N → EuclideanSpace ℝ ι) (i : ι) :
    landmarkCentroid N r i = landmarkCentroid N (fun j ↦ r j i) := by
  simp only [landmarkCentroid_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]

end LandmarkCentroid

/-! ### 2. Forward-Euler and Discrete-Map Landmark Generators -/

section DynamicalLandmarks

/-- One forward-Euler discretization step $y \mapsto y + \delta F(y)$ of an autonomous vector field
$F : E \to E$ with time step $\delta \in \mathbb{R}$. -/
def eulerStep {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (y : E) : E :=
  y + δ • F y

/-- Function-level definitional formula for `ConstructiveShape.eulerStep`. -/
theorem eulerStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) :
    eulerStep F δ = fun y ↦ y + δ • F y := rfl

/-- Pointwise evaluation of `ConstructiveShape.eulerStep`. -/
@[simp, grind =]
theorem eulerStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (y : E) :
    eulerStep F δ y = y + δ • F y := rfl

/-- The $N$-landmark sequence $r_j = (\mathrm{eulerStep}\, F\, \delta)^j(r_0)$ ($0 \le j < N$)
generated by iterating the forward-Euler step of $F$ from initial state $r_0$. -/
def eulerLandmarks {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (r₀ : E)
    (N : ℕ) : Fin N → E :=
  fun j ↦ (eulerStep F δ)^[j.1] r₀

/-- Function-level definitional formula for `ConstructiveShape.eulerLandmarks`. -/
theorem eulerLandmarks_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (r₀ : E)
    (N : ℕ) :
    eulerLandmarks F δ r₀ N = fun j ↦ (eulerStep F δ)^[j.1] r₀ := rfl

/-- Pointwise evaluation of `ConstructiveShape.eulerLandmarks` at index $j$. -/
@[simp, grind =]
theorem eulerLandmarks_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (r₀ : E)
    (N : ℕ) (j : Fin N) :
    eulerLandmarks F δ r₀ N j = (eulerStep F δ)^[j.1] r₀ := rfl

/-- For $N \neq 0$, the initial forward-Euler landmark at index $0$ equals $r_0$. -/
theorem eulerLandmarks_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (r₀ : E)
    (N : ℕ) [NeZero N] :
    eulerLandmarks F δ r₀ N 0 = r₀ := by
  simp

/-- Forward-Euler landmark recurrence $r_{j+1} = r_j + \delta F(r_j)$ for $j + 1 < N$. -/
theorem eulerLandmarks_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (δ : ℝ) (r₀ : E)
    {N j : ℕ} (hj : j + 1 < N) :
    eulerLandmarks F δ r₀ N ⟨j + 1, hj⟩ =
      eulerLandmarks F δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ +
        δ • F (eulerLandmarks F δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  simp only [eulerLandmarks_apply, Function.iterate_succ_apply', eulerStep_apply]

/-- The $N$-landmark sequence $y_j = G^j(y_0)$ ($0 \le j < N$) generated by iterating a discrete
map $G : E \to E$ from initial state $y_0$. -/
def discreteMapLandmarks {E : Type*} (G : E → E) (y₀ : E) (N : ℕ) : Fin N → E :=
  fun j ↦ G^[j.1] y₀

/-- Function-level definitional formula for `ConstructiveShape.discreteMapLandmarks`. -/
theorem discreteMapLandmarks_def {E : Type*} (G : E → E) (y₀ : E) (N : ℕ) :
    discreteMapLandmarks G y₀ N = fun j ↦ G^[j.1] y₀ := rfl

/-- Pointwise evaluation of `ConstructiveShape.discreteMapLandmarks` at index $j$. -/
@[simp, grind =]
theorem discreteMapLandmarks_apply {E : Type*} (G : E → E) (y₀ : E) (N : ℕ) (j : Fin N) :
    discreteMapLandmarks G y₀ N j = G^[j.1] y₀ := rfl

/-- For $N \neq 0$, the initial discrete-map landmark at index $0$ equals $y_0$. -/
theorem discreteMapLandmarks_zero {E : Type*} (G : E → E) (y₀ : E) (N : ℕ) [NeZero N] :
    discreteMapLandmarks G y₀ N 0 = y₀ := by
  simp

/-- Discrete-map landmark recurrence $y_{j+1} = G(y_j)$ for $j + 1 < N$. -/
theorem discreteMapLandmarks_succ {E : Type*} (G : E → E) (y₀ : E) {N j : ℕ} (hj : j + 1 < N) :
    discreteMapLandmarks G y₀ N ⟨j + 1, hj⟩ =
      G (discreteMapLandmarks G y₀ N ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  simp only [discreteMapLandmarks_apply, Function.iterate_succ_apply']

/-- Every discrete-map landmark remains in $S \subseteq E$ whenever $G$ maps $S$ into $S$ and the
initial point satisfies $y_0 \in S$. -/
theorem discreteMapLandmarks_mem_of_mapsTo {E : Type*} {G : E → E} {y₀ : E} {N : ℕ} {S : Set E}
    (hG : Set.MapsTo G S S) (hy₀ : y₀ ∈ S) (j : Fin N) :
    discreteMapLandmarks G y₀ N j ∈ S := by
  rw [discreteMapLandmarks_apply]
  exact hG.iterate j.1 hy₀

end DynamicalLandmarks

/-! ### 3. Euclidean Helpers, Planar Harmonic Orbit, and Positively Invariant Disk -/

section PlanarHarmonicOrbit

/-- Constructor for a planar vector $(x, y)$ in
$\mathbb{R}^2 = \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, 2)$. -/
noncomputable def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional formula for `ConstructiveShape.euclid2`. -/
theorem euclid2_def (x y : ℝ) : euclid2 x y = WithLp.toLp 2 ![x, y] := rfl

/-- Constructor for a spatial vector $(x, y, z)$ in
$\mathbb{R}^3 = \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, 3)$. -/
noncomputable def euclid3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional formula for `ConstructiveShape.euclid3`. -/
theorem euclid3_def (x y z : ℝ) : euclid3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp, grind =]
theorem euclid2_apply_zero (x y : ℝ) : euclid2 x y 0 = x := rfl

@[simp, grind =]
theorem euclid2_apply_one (x y : ℝ) : euclid2 x y 1 = y := rfl

@[simp, grind =]
theorem euclid3_apply_zero (x y z : ℝ) : euclid3 x y z 0 = x := rfl

@[simp, grind =]
theorem euclid3_apply_one (x y z : ℝ) : euclid3 x y z 1 = y := rfl

@[simp, grind =]
theorem euclid3_apply_two (x y z : ℝ) : euclid3 x y z 2 = z := rfl

@[simp, grind =]
theorem euclid2_zero : euclid2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid2_add (x₁ y₁ x₂ y₂ : ℝ) :
    euclid2 x₁ y₁ + euclid2 x₂ y₂ = euclid2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid2_smul (c x y : ℝ) :
    c • euclid2 x y = euclid2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid2_neg (x y : ℝ) :
    -euclid2 x y = euclid2 (-x) (-y) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    euclid2 x₁ y₁ - euclid2 x₂ y₂ = euclid2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

private lemma euclid2_eta (p : EuclideanSpace ℝ (Fin 2)) : euclid2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

private lemma norm_sq_euclideanFin2 (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `ConstructiveShape.euclid2 x y` equals $x^2 + y^2$. -/
theorem norm_sq_euclid2 (x y : ℝ) : ‖euclid2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_euclideanFin2, euclid2_apply_zero, euclid2_apply_one]

@[simp, grind =]
theorem euclid3_zero : euclid3 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    euclid3 x₁ y₁ z₁ + euclid3 x₂ y₂ z₂ = euclid3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid3_smul (c x y z : ℝ) :
    c • euclid3 x y z = euclid3 (c * x) (c * y) (c * z) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid3_neg (x y z : ℝ) :
    -euclid3 x y z = euclid3 (-x) (-y) (-z) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem euclid3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    euclid3 x₁ y₁ z₁ - euclid3 x₂ y₂ z₂ = euclid3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i; fin_cases i <;> rfl

/-- Planar linear harmonic vector field $p \mapsto (-2\pi p_1, 2\pi p_0)$ generating uniform
counterclockwise motion of period $1$ on concentric circles around the origin. -/
noncomputable def harmonicField (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclid2 (-2 * Real.pi * p 1) (2 * Real.pi * p 0)

/-- Definitional formula for `ConstructiveShape.harmonicField`. -/
theorem harmonicField_def :
    harmonicField = fun p ↦ euclid2 (-2 * Real.pi * p 1) (2 * Real.pi * p 0) := rfl

@[simp, grind =]
theorem harmonicField_apply (p : EuclideanSpace ℝ (Fin 2)) :
    harmonicField p = euclid2 (-2 * Real.pi * p 1) (2 * Real.pi * p 0) := rfl

/-- Unit-circle periodic trajectory $t \mapsto (\cos(2\pi t), \sin(2\pi t))$ in the Euclidean
plane. -/
noncomputable def unitCircleOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclid2 (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))

/-- Definitional formula for `ConstructiveShape.unitCircleOrbit`. -/
theorem unitCircleOrbit_def :
    unitCircleOrbit = fun t ↦
      euclid2 (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) := rfl

/-- Pointwise evaluation of `ConstructiveShape.unitCircleOrbit` at time $t$. -/
@[grind =]
theorem unitCircleOrbit_apply (t : ℝ) :
    unitCircleOrbit t =
      euclid2 (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) := rfl

private lemma euclid2_eq_linear_comb (x y : ℝ) :
    euclid2 x y = x • euclid2 1 0 + y • euclid2 0 1 := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_euclid2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ euclid2 (f s) (g s)) (euclid2 f' g') t := by
  have hfun : (fun s ↦ euclid2 (f s) (g s)) = fun s ↦ f s • euclid2 1 0 + g s • euclid2 0 1 :=
    funext fun s ↦ euclid2_eq_linear_comb (f s) (g s)
  rw [hfun, euclid2_eq_linear_comb f' g']
  exact (hf.smul_const (euclid2 1 0)).add (hg.smul_const (euclid2 0 1))

/-- At every time $t \in \mathbb{R}$, `ConstructiveShape.unitCircleOrbit` has time derivative
`ConstructiveShape.harmonicField (unitCircleOrbit t)`. -/
theorem hasDerivAt_unitCircleOrbit (t : ℝ) :
    HasDerivAt unitCircleOrbit (harmonicField (unitCircleOrbit t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
    simpa only [Function.comp_def, neg_mul, mul_comm (Real.sin _)] using
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
    simpa only [Function.comp_def, mul_comm (Real.cos _)] using
      (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
  simpa only [unitCircleOrbit_def, harmonicField_apply, euclid2_apply_zero,
    euclid2_apply_one] using hasDerivAt_euclid2 hcos hsin

/-- `ConstructiveShape.unitCircleOrbit` is a global forward solution on $[0, \infty)$ of the planar
autonomous system $\dot{p} = \mathrm{harmonicField}(p)$ starting from $(1, 0)$. -/
theorem isGlobalForwardODESol_unitCircleOrbit :
    ODE.IsGlobalForwardODESol harmonicField Set.univ (euclid2 1 0) unitCircleOrbit := by
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨?_, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ (hasDerivAt_unitCircleOrbit t).hasDerivWithinAt⟩
  simp [unitCircleOrbit_apply]

/-- `ConstructiveShape.unitCircleOrbit` is periodic with period $1$. -/
theorem periodic_unitCircleOrbit : Function.Periodic unitCircleOrbit 1 := fun t ↦ by
  simp only [unitCircleOrbit_apply]
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every point on `ConstructiveShape.unitCircleOrbit` has Euclidean norm $1$. -/
@[simp]
theorem norm_unitCircleOrbit (t : ℝ) : ‖unitCircleOrbit t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [unitCircleOrbit_apply, norm_sq_euclid2, one_pow, Real.cos_sq_add_sin_sq]

/-- Every point of `ConstructiveShape.unitCircleOrbit` lies in the closed unit disk centered at the
origin in $\mathbb{R}^2$. -/
theorem unitCircleOrbit_mem_closedBall (t : ℝ) :
    unitCircleOrbit t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_unitCircleOrbit]

/-- Every closed disk $\overline{B}(0, R) \subseteq \mathbb{R}^2$ centered at the origin is
positively invariant under `ConstructiveShape.harmonicField`. -/
theorem isPositivelyInvariant_harmonicField_closedBall (R : ℝ) :
    ODE.IsPositivelyInvariant harmonicField
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (euclid2 1 0)
  let l1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (euclid2 0 1)
  have hl0 (p : EuclideanSpace ℝ (Fin 2)) : l0 p = p 0 := by
    simp [l0, PiLp.inner_apply, Fin.sum_univ_two]
  have hl1 (p : EuclideanSpace ℝ (Fin 2)) : l1 p = p 1 := by
    simp [l1, PiLp.inner_apply, Fin.sum_univ_two]
  have hd : ∀ s > (0 : ℝ), HasDerivAt (fun u ↦ ‖x u‖ ^ 2) 0 s := by
    intro s hs
    have hxs := hx.hasDerivAt hs
    have hx0' : HasDerivAt (fun u ↦ x u 0) (-2 * Real.pi * x s 1) s := by
      simpa only [Function.comp_def, hl0, harmonicField_apply, euclid2_apply_zero] using
        l0.hasFDerivAt.comp_hasDerivAt s hxs
    have hx1' : HasDerivAt (fun u ↦ x u 1) (2 * Real.pi * x s 0) s := by
      simpa only [Function.comp_def, hl1, harmonicField_apply, euclid2_apply_one] using
        l1.hasFDerivAt.comp_hasDerivAt s hxs
    have hsum := (hx0'.mul hx0').add (hx1'.mul hx1')
    have hzero : (-2 * Real.pi * x s 1) * x s 0 + x s 0 * (-2 * Real.pi * x s 1) +
        (2 * Real.pi * x s 0 * x s 1 + x s 1 * (2 * Real.pi * x s 0)) = 0 := by ring
    rw [hzero] at hsum
    convert hsum using 1
    ext u
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [norm_sq_euclideanFin2]
    ring
  have hcont : ContinuousOn (fun u ↦ ‖x u‖ ^ 2) (Set.Ici 0) :=
    (continuous_norm.pow 2).comp_continuousOn hx.continuousOn
  have hanti : AntitoneOn (fun u ↦ ‖x u‖ ^ 2) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ ↦ 0) (convex_Ici 0) hcont
      (fun s hs ↦ by rw [interior_Ici] at hs; exact (hd s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hle : ‖x t‖ ^ 2 ≤ ‖x 0‖ ^ 2 := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hnorm_le : ‖x t‖ ≤ ‖x 0‖ :=
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hle)
  rw [Metric.mem_closedBall, dist_zero_right] at hx0 ⊢
  exact hnorm_le.trans hx0

/-- Three landmarks sampled along `ConstructiveShape.unitCircleOrbit` at $t = 0, 1/4, 1/2$. -/
noncomputable def unitCircleThreeLandmarks : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![unitCircleOrbit 0, unitCircleOrbit (1 / 4), unitCircleOrbit (1 / 2)]

/-- Definitional formula for `ConstructiveShape.unitCircleThreeLandmarks`. -/
theorem unitCircleThreeLandmarks_def :
    unitCircleThreeLandmarks =
      ![unitCircleOrbit 0, unitCircleOrbit (1 / 4), unitCircleOrbit (1 / 2)] := rfl

@[simp]
theorem unitCircleThreeLandmarks_zero : unitCircleThreeLandmarks 0 = euclid2 1 0 := by
  simp [unitCircleThreeLandmarks_def, unitCircleOrbit_apply]

@[simp]
theorem unitCircleThreeLandmarks_one : unitCircleThreeLandmarks 1 = euclid2 0 1 := by
  rw [unitCircleThreeLandmarks_def]
  change unitCircleOrbit (1 / 4) = euclid2 0 1
  rw [unitCircleOrbit_apply, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

@[simp]
theorem unitCircleThreeLandmarks_two : unitCircleThreeLandmarks 2 = euclid2 (-1) 0 := by
  rw [unitCircleThreeLandmarks_def]
  change unitCircleOrbit (1 / 2) = euclid2 (-1) 0
  rw [unitCircleOrbit_apply, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    Real.cos_pi, Real.sin_pi]

/-- Every landmark in `ConstructiveShape.unitCircleThreeLandmarks` belongs to the closed unit disk
$\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem unitCircleThreeLandmarks_mem_closedBall (j : Fin 3) :
    unitCircleThreeLandmarks j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  fin_cases j <;> exact unitCircleOrbit_mem_closedBall _

end PlanarHarmonicOrbit

/-! ### 4. Concrete 1D Landmarks: Logistic Map and Periodic Waveform -/

section OneDimLandmarks

/-- The $N$-landmark scalar time series generated by iterating the quadratic logistic map
$y \mapsto \mu y (1 - y)$ from initial condition $y_0$. -/
def logisticLandmarks (μ y₀ : ℝ) (N : ℕ) : Fin N → ℝ :=
  discreteMapLandmarks (Dynamics.logisticMap μ) y₀ N

/-- Definitional characterization of `ConstructiveShape.logisticLandmarks` via
`ConstructiveShape.discreteMapLandmarks`. -/
theorem logisticLandmarks_def (μ y₀ : ℝ) (N : ℕ) :
    logisticLandmarks μ y₀ N = discreteMapLandmarks (Dynamics.logisticMap μ) y₀ N := rfl

/-- Pointwise evaluation of `ConstructiveShape.logisticLandmarks` at index $j$. -/
@[simp, grind =]
theorem logisticLandmarks_apply (μ y₀ : ℝ) (N : ℕ) (j : Fin N) :
    logisticLandmarks μ y₀ N j = (Dynamics.logisticMap μ)^[j.1] y₀ := rfl

/-- One-step quadratic recurrence $y_{j+1} = \mu y_j (1 - y_j)$ for
`ConstructiveShape.logisticLandmarks` when $j + 1 < N$. -/
theorem logisticLandmarks_succ (μ y₀ : ℝ) {N j : ℕ} (hj : j + 1 < N) :
    logisticLandmarks μ y₀ N ⟨j + 1, hj⟩ =
      μ * logisticLandmarks μ y₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ *
        (1 - logisticLandmarks μ y₀ N ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  rw [logisticLandmarks_def, discreteMapLandmarks_succ, Dynamics.logisticMap_apply]

/-- When $\mu \in [0, 4]$ and $y_0 \in [0, 1]$, every landmark in
`ConstructiveShape.logisticLandmarks μ y₀ N` lies in $[0, 1]$. -/
theorem logisticLandmarks_mem_Icc_zero_one {μ y₀ : ℝ} (hμ : μ ∈ Set.Icc 0 4)
    (hy₀ : y₀ ∈ Set.Icc 0 1) (N : ℕ) (j : Fin N) :
    logisticLandmarks μ y₀ N j ∈ Set.Icc 0 1 := by
  rw [logisticLandmarks_def]
  exact discreteMapLandmarks_mem_of_mapsTo
    (Dynamics.mapsTo_logisticMap_unitInterval hμ.1 hμ.2) hy₀ j

/-- Unit-interval confinement for the chaotic logistic-map landmark specialization $\mu = 7 / 2$
and $y_0 = 3 / 10$. -/
theorem logisticLandmarks_chaotic_mem_Icc_zero_one (N : ℕ) (j : Fin N) :
    logisticLandmarks (7 / 2) (3 / 10) N j ∈ Set.Icc 0 1 :=
  logisticLandmarks_mem_Icc_zero_one ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ N j

/-- Five-landmark scalar waveform $(1, 4, 2, 2, 1)$ used to synthesize smooth periodic 1D
signals. -/
def waveformLandmarks : Fin 5 → ℝ :=
  ![1, 4, 2, 2, 1]

/-- Definitional formula for `ConstructiveShape.waveformLandmarks`. -/
theorem waveformLandmarks_def : waveformLandmarks = ![1, 4, 2, 2, 1] := rfl

/-- Every landmark of `ConstructiveShape.waveformLandmarks` belongs to $[1, 4]$. -/
theorem waveformLandmarks_mem_Icc (j : Fin 5) : waveformLandmarks j ∈ Set.Icc 1 4 := by
  fin_cases j <;> norm_num [waveformLandmarks_def]

/-- The arithmetic centroid of `ConstructiveShape.waveformLandmarks` equals $2$. -/
theorem landmarkCentroid_waveformLandmarks : landmarkCentroid 5 waveformLandmarks = 2 := by
  rw [landmarkCentroid_apply, waveformLandmarks_def, Fin.sum_univ_five]
  norm_num

end OneDimLandmarks

/-! ### 5. Planar Triangles, Dihedral Isometries, Polygons, Stars, and Lemniscates -/

section PlanarShapeModels

/-- Three-vertex planar triangle landmarks $((0, 0), (4, 3), (7, 1))$. -/
noncomputable def triangleLandmarks : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![euclid2 0 0, euclid2 4 3, euclid2 7 1]

/-- Definitional formula for `ConstructiveShape.triangleLandmarks`. -/
theorem triangleLandmarks_def :
    triangleLandmarks = ![euclid2 0 0, euclid2 4 3, euclid2 7 1] := rfl

/-- Five-landmark planar configuration $((0, 0), (4, 3), (0, 0), (7, 1), (0, 0))$ repeating the
origin with multiplicity three. -/
noncomputable def weightedTriangleLandmarks : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![euclid2 0 0, euclid2 4 3, euclid2 0 0, euclid2 7 1, euclid2 0 0]

/-- Definitional formula for `ConstructiveShape.weightedTriangleLandmarks`. -/
theorem weightedTriangleLandmarks_def :
    weightedTriangleLandmarks =
      ![euclid2 0 0, euclid2 4 3, euclid2 0 0, euclid2 7 1, euclid2 0 0] := rfl

/-- The centroid of `ConstructiveShape.triangleLandmarks` is $(11 / 3, 4 / 3)$. -/
theorem landmarkCentroid_triangleLandmarks :
    landmarkCentroid 3 triangleLandmarks = euclid2 (11 / 3) (4 / 3) := by
  rw [landmarkCentroid_apply, triangleLandmarks_def, Fin.sum_univ_three]
  ext i; fin_cases i <;> simp <;> norm_num

/-- The centroid of `ConstructiveShape.weightedTriangleLandmarks` is $(11 / 5, 4 / 5)$. -/
theorem landmarkCentroid_weightedTriangleLandmarks :
    landmarkCentroid 5 weightedTriangleLandmarks = euclid2 (11 / 5) (4 / 5) := by
  rw [landmarkCentroid_apply, weightedTriangleLandmarks_def, Fin.sum_univ_five]
  ext i; fin_cases i <;> simp <;> norm_num

/-- Repeating the origin thrice strictly shifts the centroid closer to the origin in Euclidean
norm. -/
theorem norm_landmarkCentroid_weightedTriangle_lt :
    ‖landmarkCentroid 5 weightedTriangleLandmarks‖ < ‖landmarkCentroid 3 triangleLandmarks‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [landmarkCentroid_weightedTriangleLandmarks, landmarkCentroid_triangleLandmarks,
    norm_sq_euclid2, norm_sq_euclid2]
  norm_num

/-- Counterclockwise linear isometry equivalence of $\mathbb{R}^2$ through angle
$\theta \in \mathbb{R}$, mapping $(x, y) \mapsto (\cos\theta \cdot x - \sin\theta \cdot y,
\sin\theta \cdot x + \cos\theta \cdot y)$. -/
noncomputable def planarRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := euclid2 (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)
  invFun p := euclid2 (Real.cos θ * p 0 + Real.sin θ * p 1) (-Real.sin θ * p 0 + Real.cos θ * p 1)
  map_add' p q := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i; fin_cases i <;> simp <;> ring
  left_inv p := by
    have hcs := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · simp only [Fin.isValue, euclid2_apply_zero, euclid2_apply_one, neg_mul, Fin.zero_eta]
      calc Real.cos θ * (Real.cos θ * p 0 - Real.sin θ * p 1) +
            Real.sin θ * (Real.sin θ * p 0 + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 0 := by ring
        _ = p 0 := by rw [hcs, one_mul]
    · simp only [Fin.isValue, euclid2_apply_zero, euclid2_apply_one, neg_mul, Fin.mk_one]
      calc -(Real.sin θ * (Real.cos θ * p 0 - Real.sin θ * p 1)) +
            Real.cos θ * (Real.sin θ * p 0 + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 1 := by ring
        _ = p 1 := by rw [hcs, one_mul]
  right_inv p := by
    have hcs := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · simp only [Fin.isValue, neg_mul, euclid2_apply_zero, euclid2_apply_one, Fin.zero_eta]
      calc Real.cos θ * (Real.cos θ * p 0 + Real.sin θ * p 1) -
            Real.sin θ * (-(Real.sin θ * p 0) + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 0 := by ring
        _ = p 0 := by rw [hcs, one_mul]
    · simp only [Fin.isValue, neg_mul, euclid2_apply_zero, euclid2_apply_one, Fin.mk_one]
      calc Real.sin θ * (Real.cos θ * p 0 + Real.sin θ * p 1) +
            Real.cos θ * (-(Real.sin θ * p 0) + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 1 := by ring
        _ = p 1 := by rw [hcs, one_mul]
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hcs := Real.cos_sq_add_sin_sq θ
    change ‖euclid2 (Real.cos θ * p 0 - Real.sin θ * p 1)
      (Real.sin θ * p 0 + Real.cos θ * p 1)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_euclid2, norm_sq_euclideanFin2]
    nlinarith

@[simp, grind =]
theorem planarRot_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ p =
      euclid2 (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1) := rfl

/-- Horizontal-axis reflection linear isometry equivalence of $\mathbb{R}^2$, mapping
$(x, y) \mapsto (x, -y)$. -/
noncomputable def planarReflectX :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := euclid2 (p 0) (-p 1)
  invFun p := euclid2 (p 0) (-p 1)
  map_add' p q := by
    ext i; fin_cases i
    · simp
    · simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖euclid2 (p 0) (-p 1)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_euclid2, norm_sq_euclideanFin2]
    ring

@[simp, grind =]
theorem planarReflectX_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX p = euclid2 (p 0) (-p 1) := rfl

/-- Vertices $(\cos(2\pi(j+1)/P), \sin(2\pi(j+1)/P))$ ($0 \le j < P$) of a regular $P$-gon
inscribed in the unit circle. -/
noncomputable def regularPolygonLandmarks (P : ℕ) (j : Fin P) : EuclideanSpace ℝ (Fin 2) :=
  euclid2 (Real.cos (2 * Real.pi * ((j : ℝ) + 1) / P))
    (Real.sin (2 * Real.pi * ((j : ℝ) + 1) / P))

/-- Definitional formula for `ConstructiveShape.regularPolygonLandmarks`. -/
theorem regularPolygonLandmarks_def (P : ℕ) :
    regularPolygonLandmarks P = fun j : Fin P ↦
      euclid2 (Real.cos (2 * Real.pi * ((j : ℝ) + 1) / P))
        (Real.sin (2 * Real.pi * ((j : ℝ) + 1) / P)) := rfl

/-- Pointwise evaluation of `ConstructiveShape.regularPolygonLandmarks` at vertex $j$. -/
@[grind =]
theorem regularPolygonLandmarks_apply (P : ℕ) (j : Fin P) :
    regularPolygonLandmarks P j =
      euclid2 (Real.cos (2 * Real.pi * ((j : ℝ) + 1) / P))
        (Real.sin (2 * Real.pi * ((j : ℝ) + 1) / P)) := rfl

/-- The $2P$-landmark star polygon alternating the origin at even indices with the vertices of
`ConstructiveShape.regularPolygonLandmarks P` at odd indices. -/
noncomputable def starPolygonLandmarks (P : ℕ) (k : Fin (2 * P)) : EuclideanSpace ℝ (Fin 2) :=
  if k.1 % 2 = 0 then 0 else regularPolygonLandmarks P ⟨k.1 / 2, by omega⟩

/-- Definitional formula for `ConstructiveShape.starPolygonLandmarks`. -/
theorem starPolygonLandmarks_def (P : ℕ) :
    starPolygonLandmarks P = fun k : Fin (2 * P) ↦
      if k.1 % 2 = 0 then 0 else regularPolygonLandmarks P ⟨k.1 / 2, by omega⟩ := rfl

/-- Pointwise evaluation of `ConstructiveShape.starPolygonLandmarks` at index $k$. -/
@[grind =]
theorem starPolygonLandmarks_apply (P : ℕ) (k : Fin (2 * P)) :
    starPolygonLandmarks P k =
      if k.1 % 2 = 0 then 0 else regularPolygonLandmarks P ⟨k.1 / 2, by omega⟩ := rfl

/-- Ten-landmark connected planar graph model on the regular hexagon ($P = 6$), joining the first
four hexagon vertices to the origin and traversing the remaining two along the boundary. -/
noncomputable def hexGraphLandmarks : Fin 10 → EuclideanSpace ℝ (Fin 2) :=
  ![0, regularPolygonLandmarks 6 0, 0, regularPolygonLandmarks 6 1,
    0, regularPolygonLandmarks 6 2, 0, regularPolygonLandmarks 6 3,
    regularPolygonLandmarks 6 4, regularPolygonLandmarks 6 5]

/-- Definitional formula for `ConstructiveShape.hexGraphLandmarks`. -/
theorem hexGraphLandmarks_def :
    hexGraphLandmarks =
      ![0, regularPolygonLandmarks 6 0, 0, regularPolygonLandmarks 6 1,
        0, regularPolygonLandmarks 6 2, 0, regularPolygonLandmarks 6 3,
        regularPolygonLandmarks 6 4, regularPolygonLandmarks 6 5] := rfl

/-- Every vertex of `ConstructiveShape.regularPolygonLandmarks P` lies on the unit circle. -/
@[simp]
theorem norm_regularPolygonLandmarks (P : ℕ) (j : Fin P) :
    ‖regularPolygonLandmarks P j‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [regularPolygonLandmarks_apply, norm_sq_euclid2, one_pow, Real.cos_sq_add_sin_sq]

/-- Every landmark of `ConstructiveShape.starPolygonLandmarks P` lies in the closed unit disk
$\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem starPolygonLandmarks_mem_closedBall (P : ℕ) (k : Fin (2 * P)) :
    starPolygonLandmarks P k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [starPolygonLandmarks_apply, Metric.mem_closedBall, dist_zero_right]
  split_ifs
  · rw [norm_zero]; exact zero_le_one
  · rw [norm_regularPolygonLandmarks]

/-- Rotation by $2\pi / P$ cyclically advances the landmarks of
`ConstructiveShape.regularPolygonLandmarks P`. -/
theorem planarRot_regularPolygonLandmarks (P : ℕ) (j : Fin P) :
    planarRot (2 * Real.pi / P) (regularPolygonLandmarks P j) =
      regularPolygonLandmarks P ⟨(j.1 + 1) % P, Nat.mod_lt _ j.pos⟩ := by
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  rw [regularPolygonLandmarks_apply, planarRot_apply, euclid2_apply_zero, euclid2_apply_one,
    ← Real.cos_add, ← Real.sin_add]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt j.2) with hj | hj
  · have hj' : j.1 + 1 = P := hj
    have hmod : (j.1 + 1) % P = 0 := by rw [hj', Nat.mod_self]
    have hcast : ((j : ℝ) + 1) = (P : ℝ) := by exact_mod_cast hj'
    have hang : 2 * Real.pi / P + 2 * Real.pi * ((j : ℝ) + 1) / P =
        2 * Real.pi * ((0 : ℝ) + 1) / P + 2 * Real.pi := by
      rw [hcast]; field_simp [hP0]; ring
    simp only [regularPolygonLandmarks_apply, hmod, Nat.cast_zero]
    rw [hang, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hmod : (j.1 + 1) % P = j.1 + 1 := Nat.mod_eq_of_lt hj
    have hang : 2 * Real.pi / P + 2 * Real.pi * ((j : ℝ) + 1) / P =
        2 * Real.pi * ((((j.1 + 1 : ℕ) : ℝ)) + 1) / P := by
      push_cast; ring
    simp only [regularPolygonLandmarks_apply, hmod]
    rw [hang]

/-- Reflection across the horizontal axis permutes the landmarks of
`ConstructiveShape.regularPolygonLandmarks P` via the involutive index reversal
$j \mapsto (2P - 2 - j) \bmod P$. -/
theorem planarReflectX_regularPolygonLandmarks (P : ℕ) (j : Fin P) :
    planarReflectX (regularPolygonLandmarks P j) =
      regularPolygonLandmarks P ⟨(2 * P - 2 - j.1) % P, Nat.mod_lt _ j.pos⟩ := by
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  rw [regularPolygonLandmarks_apply, planarReflectX_apply, euclid2_apply_zero, euclid2_apply_one]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt j.2) with hj | hj
  · have hidx : (2 * P - 2 - j.1) % P = j.1 := by
      have hsub : 2 * P - 2 - j.1 = j.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt j.2]
    have hcast : ((j : ℝ) + 1) = (P : ℝ) := by exact_mod_cast hj
    have hang : 2 * Real.pi * ((j : ℝ) + 1) / P = 2 * Real.pi := by
      rw [hcast, mul_div_cancel_right₀ _ hP0]
    simp only [regularPolygonLandmarks_apply, hidx, hang, Real.sin_two_pi, neg_zero]
  · have hidx : (2 * P - 2 - j.1) % P = P - 2 - j.1 := by
      have hsplit : 2 * P - 2 - j.1 = (P - 2 - j.1) + P := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hcast : (((P - 2 - j.1 : ℕ) : ℝ)) + 1 = (P : ℝ) - ((j : ℝ) + 1) := by
      have hnat : (P - 2 - j.1) + 1 + (j.1 + 1) = P := by omega
      have hreal : (((P - 2 - j.1 : ℕ) : ℝ)) + 1 + ((j : ℝ) + 1) = (P : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hang : 2 * Real.pi * ((((P - 2 - j.1 : ℕ) : ℝ)) + 1) / P =
        -(2 * Real.pi * ((j : ℝ) + 1) / P) + 2 * Real.pi := by
      rw [hcast]; field_simp [hP0]; ring
    simp only [regularPolygonLandmarks_apply, hidx]
    rw [hang, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]

private lemma sum_regularPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) :
    ∑ j : Fin P, regularPolygonLandmarks P j = 0 := by
  let S : EuclideanSpace ℝ (Fin 2) := ∑ j : Fin P, regularPolygonLandmarks P j
  let σ : Fin P ≃ Fin P :=
    { toFun := fun j ↦ ⟨if j.1 + 1 < P then j.1 + 1 else 0, by
        have hj := j.2; split_ifs <;> omega⟩
      invFun := fun j ↦ ⟨if j.1 = 0 then P - 1 else j.1 - 1, by
        have hj := j.2; split_ifs <;> omega⟩
      left_inv := fun j ↦ by
        have hj2 := j.2
        ext; dsimp
        by_cases hj : j.1 + 1 < P
        · have hne : j.1 + 1 ≠ 0 := by omega
          simp only [hj, ↓reduceIte, hne]
          omega
        · simp only [hj, ↓reduceIte]
          omega
      right_inv := fun j ↦ by
        have hj := j.2
        ext; dsimp
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hne : ¬ (P - 1 + 1 < P) := by omega
          simp [hj0, hne]
        · have hne0 : j.1 ≠ 0 := hjpos.ne'
          have hlt : j.1 - 1 + 1 < P := by omega
          simp only [hne0, ↓reduceIte, hlt]
          omega }
  have hσ_eq (j : Fin P) : σ j = ⟨(j.1 + 1) % P, Nat.mod_lt _ j.pos⟩ := by
    ext; dsimp [σ]
    split_ifs with hlt
    · exact (Nat.mod_eq_of_lt hlt).symm
    · have hj := j.2
      have heq : j.1 + 1 = P := by omega
      rw [heq, Nat.mod_self]
  have hrotS : planarRot (2 * Real.pi / P) S = S := by
    calc planarRot (2 * Real.pi / P) S
        = ∑ j : Fin P, planarRot (2 * Real.pi / P) (regularPolygonLandmarks P j) :=
          map_sum (planarRot (2 * Real.pi / P)).toLinearEquiv.toLinearMap _ _
      _ = ∑ j : Fin P, regularPolygonLandmarks P (σ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [planarRot_regularPolygonLandmarks, hσ_eq]
      _ = S := σ.sum_comp (regularPolygonLandmarks P)
  set θ : ℝ := 2 * Real.pi / P
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hθ_pos : 0 < θ := div_pos (by positivity) hP_pos
  have hθ_le : θ ≤ Real.pi := by
    rw [div_le_iff₀ hP_pos]
    have h2P : (2 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
  have h0 : Real.cos θ * S 0 - Real.sin θ * S 1 = S 0 := by
    have hv := congrArg (fun v ↦ v 0) hrotS
    simpa only [planarRot_apply, euclid2_apply_zero] using hv
  have h1 : Real.sin θ * S 0 + Real.cos θ * S 1 = S 1 := by
    have hv := congrArg (fun v ↦ v 1) hrotS
    simpa only [planarRot_apply, euclid2_apply_one] using hv
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsq : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * (S 0 ^ 2 + S 1 ^ 2) = 0 := by
    calc ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * (S 0 ^ 2 + S 1 ^ 2)
        = ((Real.cos θ - 1) * S 0 - Real.sin θ * S 1) ^ 2 +
            (Real.sin θ * S 0 + (Real.cos θ - 1) * S 1) ^ 2 := by ring
      _ = 0 := by
          have ha : (Real.cos θ - 1) * S 0 - Real.sin θ * S 1 = 0 := by linarith
          have hb : Real.sin θ * S 0 + (Real.cos θ - 1) * S 1 = 0 := by linarith
          rw [ha, hb]; norm_num
  have hcoef : 0 < (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by nlinarith
  have hS01 : S 0 ^ 2 + S 1 ^ 2 = 0 :=
    (mul_eq_zero.mp hsq).resolve_left hcoef.ne'
  have hS0 : S 0 = 0 := by nlinarith [sq_nonneg (S 0), sq_nonneg (S 1)]
  have hS1 : S 1 = 0 := by nlinarith [sq_nonneg (S 0), sq_nonneg (S 1)]
  change S = 0
  rw [← euclid2_eta S, hS0, hS1, euclid2_zero]

/-- For every $P \ge 2$, the centroid of `ConstructiveShape.regularPolygonLandmarks P` is the
origin. -/
theorem landmarkCentroid_regularPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) :
    landmarkCentroid P (regularPolygonLandmarks P) = 0 := by
  rw [landmarkCentroid_apply, sum_regularPolygonLandmarks hP, smul_zero]

/-- For every $P \ge 2$, the centroid of `ConstructiveShape.starPolygonLandmarks P` is the
origin. -/
theorem landmarkCentroid_starPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) :
    landmarkCentroid (2 * P) (starPolygonLandmarks P) = 0 := by
  let e : Fin P ⊕ Fin P ≃ Fin (2 * P) :=
    { toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
      invFun := fun k ↦
        if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
      left_inv := fun x ↦ by
        rcases x with j | j <;> dsimp
        · split_ifs with hm
          · congr 1; ext; dsimp; omega
          · omega
        · split_ifs with hm
          · omega
          · congr 1; ext; dsimp; omega
      right_inv := fun k ↦ by
        dsimp
        split_ifs with hk <;> ext <;> dsimp <;> omega }
  have hsum : ∑ k : Fin (2 * P), starPolygonLandmarks P k =
      ∑ j : Fin P, regularPolygonLandmarks P j := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have heven : ∑ j : Fin P, starPolygonLandmarks P (e (Sum.inl j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [e, starPolygonLandmarks_apply]
    have hodd : ∑ j : Fin P, starPolygonLandmarks P (e (Sum.inr j)) =
        ∑ j : Fin P, regularPolygonLandmarks P j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [e, Sum.elim_inr]
      rw [starPolygonLandmarks_apply]
      split_ifs with hm
      · dsimp at hm; omega
      · congr 1; ext; dsimp; omega
    rw [heven, hodd, zero_add]
  rw [landmarkCentroid_apply, hsum, sum_regularPolygonLandmarks hP, smul_zero]

/-- The centroid of `ConstructiveShape.hexGraphLandmarks` is the origin. -/
theorem landmarkCentroid_hexGraphLandmarks :
    landmarkCentroid 10 hexGraphLandmarks = 0 := by
  have hsum6 : ∑ j : Fin 6, regularPolygonLandmarks 6 j = 0 :=
    sum_regularPolygonLandmarks (by decide)
  rw [Fin.sum_univ_six] at hsum6
  have hsum10 : ∑ k : Fin 10, hexGraphLandmarks k = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp only [hexGraphLandmarks_def, Matrix.cons_val_zero, zero_add]
    simpa [add_assoc] using hsum6
  rw [landmarkCentroid_apply, hsum10, smul_zero]

/-- Four-landmark diagonal crossing configuration $((-1,-1), (1,1), (1,-1), (-1,1))$ approximating
a Bernoulli lemniscate. -/
noncomputable def lemniscateCrossLandmarks : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![euclid2 (-1) (-1), euclid2 1 1, euclid2 1 (-1), euclid2 (-1) 1]

/-- Definitional formula for `ConstructiveShape.lemniscateCrossLandmarks`. -/
theorem lemniscateCrossLandmarks_def :
    lemniscateCrossLandmarks =
      ![euclid2 (-1) (-1), euclid2 1 1, euclid2 1 (-1), euclid2 (-1) 1] := rfl

/-- Six-landmark figure-eight configuration $((-1,-1), (0,0), (1,-1), (1,1), (0,0), (-1,1))$
sharing the same polygonal outline as `ConstructiveShape.lemniscateCrossLandmarks` while routing
explicitly through the origin twice. -/
noncomputable def lemniscateSplitLandmarks : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![euclid2 (-1) (-1), euclid2 0 0, euclid2 1 (-1),
    euclid2 1 1, euclid2 0 0, euclid2 (-1) 1]

/-- Definitional formula for `ConstructiveShape.lemniscateSplitLandmarks`. -/
theorem lemniscateSplitLandmarks_def :
    lemniscateSplitLandmarks =
      ![euclid2 (-1) (-1), euclid2 0 0, euclid2 1 (-1),
        euclid2 1 1, euclid2 0 0, euclid2 (-1) 1] := rfl

/-- The centroid of `ConstructiveShape.lemniscateCrossLandmarks` is the origin. -/
theorem landmarkCentroid_lemniscateCrossLandmarks :
    landmarkCentroid 4 lemniscateCrossLandmarks = 0 := by
  rw [landmarkCentroid_apply, lemniscateCrossLandmarks_def, Fin.sum_univ_four]
  ext i; fin_cases i <;> simp

/-- The centroid of `ConstructiveShape.lemniscateSplitLandmarks` is the origin. -/
theorem landmarkCentroid_lemniscateSplitLandmarks :
    landmarkCentroid 6 lemniscateSplitLandmarks = 0 := by
  rw [landmarkCentroid_apply, lemniscateSplitLandmarks_def, Fin.sum_univ_six]
  ext i; fin_cases i <;> simp

end PlanarShapeModels

/-! ### 6. Hilbert Space-Filling Substitution Landmarks -/

section HilbertLandmarks

/-- Four-child planar substitution rule for Hilbert's space-filling curve, mapping $(X, Y)$ to
$((Y - 1)/2, (X - 1)/2)$, $((X - 1)/2, (Y + 1)/2)$, $((X + 1)/2, (Y + 1)/2)$, and
$((1 - Y)/2, (-1 - X)/2)$. -/
noncomputable def hilbertSub (p : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![euclid2 ((p 1 - 1) / 2) ((p 0 - 1) / 2),
    euclid2 ((p 0 - 1) / 2) ((p 1 + 1) / 2),
    euclid2 ((p 0 + 1) / 2) ((p 1 + 1) / 2),
    euclid2 ((1 - p 1) / 2) ((-1 - p 0) / 2)]

/-- Definitional formula for `ConstructiveShape.hilbertSub`. -/
theorem hilbertSub_def (p : EuclideanSpace ℝ (Fin 2)) :
    hilbertSub p =
      ![euclid2 ((p 1 - 1) / 2) ((p 0 - 1) / 2),
        euclid2 ((p 0 - 1) / 2) ((p 1 + 1) / 2),
        euclid2 ((p 0 + 1) / 2) ((p 1 + 1) / 2),
        euclid2 ((1 - p 1) / 2) ((-1 - p 0) / 2)] := rfl

/-- Recursive $4^Q$-landmark sequence for the $Q$-th stage of Hilbert's space-filling curve,
initialized at the origin for $Q = 0$ and replacing each landmark $j$ at stage $Q$ by its four
children `hilbertSub (hilbertLandmarks Q j) r` at indices $4 j + r$. -/
noncomputable def hilbertLandmarks : (Q : ℕ) → Fin (4 ^ Q) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ 0
  | Q + 1 => fun k ↦
      hilbertSub (hilbertLandmarks Q ⟨k.1 / 4, by have hk : k.1 < 4 ^ Q * 4 := k.2; omega⟩)
        ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩

/-- At stage $Q = 0$, the single Hilbert landmark is the origin. -/
@[simp]
theorem hilbertLandmarks_zero (k : Fin (4 ^ 0)) : hilbertLandmarks 0 k = 0 := rfl

/-- Block-substitution step for `ConstructiveShape.hilbertLandmarks`: child $r \in \mathrm{Fin}\, 4$
of parent $j \in \mathrm{Fin}\, (4^Q)$ sits at index $4 j + r$ of stage $Q + 1$. -/
@[simp]
theorem hilbertLandmarks_succ_four_mul_add (Q : ℕ) (j : Fin (4 ^ Q)) (r : Fin 4)
    {hjr : 4 * j.1 + r.1 < 4 ^ (Q + 1)} :
    hilbertLandmarks (Q + 1) ⟨4 * j.1 + r.1, hjr⟩ =
      hilbertSub (hilbertLandmarks Q j) r := by
  have hj' : (⟨(4 * j.1 + r.1) / 4,
      by have hk : 4 * j.1 + r.1 < 4 ^ Q * 4 := hjr; omega⟩ : Fin (4 ^ Q)) = j := by
    ext; dsimp; omega
  have hr' : (⟨(4 * j.1 + r.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r := by
    ext; dsimp; omega
  dsimp [hilbertLandmarks]
  rw [hj', hr']

/-- At stage $Q = 1$, `ConstructiveShape.hilbertLandmarks 1` equals the four quadrant centers
$((-1/2, -1/2), (-1/2, 1/2), (1/2, 1/2), (1/2, -1/2))$. -/
theorem hilbertLandmarks_one_eq :
    hilbertLandmarks 1 =
      ![euclid2 (-1 / 2) (-1 / 2), euclid2 (-1 / 2) (1 / 2),
        euclid2 (1 / 2) (1 / 2), euclid2 (1 / 2) (-1 / 2)] := by
  ext k i
  have hk : (⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = k := by
    ext; exact Nat.mod_eq_of_lt k.2
  change (hilbertSub (hilbertLandmarks 0 _) ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩) i = _
  rw [hilbertLandmarks_zero, hk]
  fin_cases k <;> fin_cases i <;> simp [hilbertSub_def]

private lemma hilbertSub_mem_box {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-1) 1) (r : Fin 4) :
    hilbertSub p r 0 ∈ Set.Icc (-1) 1 ∧ hilbertSub p r 1 ∈ Set.Icc (-1) 1 := by
  revert r
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, hilbertSub_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, euclid2_apply_zero, euclid2_apply_one, Set.mem_Icc]
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩⟩⟩

/-- For every stage $Q \in \mathbb{N}$ and index $k \in \mathrm{Fin}\, (4^Q)$, both coordinates of
`ConstructiveShape.hilbertLandmarks Q k` lie in $[-1, 1]$. -/
theorem hilbertLandmarks_mem_box (Q : ℕ) (k : Fin (4 ^ Q)) :
    hilbertLandmarks Q k 0 ∈ Set.Icc (-1) 1 ∧ hilbertLandmarks Q k 1 ∈ Set.Icc (-1) 1 := by
  induction Q with
  | zero =>
    simp only [hilbertLandmarks_zero, PiLp.zero_apply, Set.mem_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  | succ Q ih =>
    exact hilbertSub_mem_box (ih ⟨k.1 / 4, by have hk : k.1 < 4 ^ Q * 4 := k.2; omega⟩)
      ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩

/-- The vector sum of the four Hilbert substitution children of any $p \in \mathbb{R}^2$ equals
$p$. -/
theorem sum_hilbertSub (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ r : Fin 4, hilbertSub p r = p := by
  rw [Fin.sum_univ_four]
  ext i; fin_cases i <;> simp [hilbertSub] <;> ring

/-- At every stage $Q \in \mathbb{N}$, the sum of all $4^Q$ Hilbert landmarks vanishes. -/
theorem sum_hilbertLandmarks_eq_zero (Q : ℕ) :
    ∑ k : Fin (4 ^ Q), hilbertLandmarks Q k = 0 := by
  induction Q with
  | zero =>
    change ∑ k : Fin 1, hilbertLandmarks 0 k = 0
    rw [Fin.sum_univ_one, hilbertLandmarks_zero]
  | succ Q ih =>
    let e : Fin (4 ^ Q) × Fin 4 ≃ Fin (4 ^ (Q + 1)) :=
      { toFun := fun p ↦
          ⟨4 * p.1.1 + p.2.1,
            by have h1 : p.1.1 < 4 ^ Q := p.1.2; have h2 := p.2.2; rw [pow_succ]; omega⟩
        invFun := fun k ↦
          (⟨k.1 / 4, by have hk : k.1 < 4 ^ Q * 4 := k.2; omega⟩,
            ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨j, r⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun k ↦ by ext; dsimp; omega }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hinner (j : Fin (4 ^ Q)) :
        ∑ r : Fin 4, hilbertLandmarks (Q + 1) (e (j, r)) = hilbertLandmarks Q j := by
      trans ∑ r : Fin 4, hilbertSub (hilbertLandmarks Q j) r
      · exact Finset.sum_congr rfl fun r _ ↦ hilbertLandmarks_succ_four_mul_add Q j r
      · exact sum_hilbertSub (hilbertLandmarks Q j)
    simp_rw [hinner]
    exact ih

/-- At every stage $Q \in \mathbb{N}$, the centroid of all $4^Q$ Hilbert landmarks is the
origin. -/
theorem landmarkCentroid_hilbertLandmarks (Q : ℕ) :
    landmarkCentroid (4 ^ Q) (hilbertLandmarks Q) = 0 := by
  rw [landmarkCentroid_apply, sum_hilbertLandmarks_eq_zero, smul_zero]

end HilbertLandmarks

/-! ### 7. 3D Trefoil Knot and Forward-Euler Lorenz Landmarks -/

section ThreeDimLandmarks

/-- Nine-landmark spatial configuration in $[0, 1]^3 \subseteq \mathbb{R}^3$ modeling a closed
trefoil knot contour with binary front/back height coordinates $Z \in \{0, 1\}$. -/
noncomputable def trefoilLandmarks : Fin 9 → EuclideanSpace ℝ (Fin 3) :=
  ![euclid3 (1 / 2) 0 1,
    euclid3 (3 / 10) (2 / 5) 0,
    euclid3 (1 / 2) (4 / 5) 1,
    euclid3 1 (4 / 5) 1,
    euclid3 (7 / 10) (2 / 5) 0,
    euclid3 (3 / 10) (2 / 5) 1,
    euclid3 0 (4 / 5) 1,
    euclid3 (1 / 2) (4 / 5) 0,
    euclid3 (7 / 10) (2 / 5) 1]

/-- Definitional formula for `ConstructiveShape.trefoilLandmarks`. -/
theorem trefoilLandmarks_def :
    trefoilLandmarks =
      ![euclid3 (1 / 2) 0 1,
        euclid3 (3 / 10) (2 / 5) 0,
        euclid3 (1 / 2) (4 / 5) 1,
        euclid3 1 (4 / 5) 1,
        euclid3 (7 / 10) (2 / 5) 0,
        euclid3 (3 / 10) (2 / 5) 1,
        euclid3 0 (4 / 5) 1,
        euclid3 (1 / 2) (4 / 5) 0,
        euclid3 (7 / 10) (2 / 5) 1] := rfl

/-- Every coordinate of every landmark in `ConstructiveShape.trefoilLandmarks` belongs to
$[0, 1]$. -/
theorem trefoilLandmarks_mem_Icc (j : Fin 9) (i : Fin 3) :
    trefoilLandmarks j i ∈ Set.Icc 0 1 := by
  revert j i
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, trefoilLandmarks_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, euclid3_apply_zero, Set.mem_Icc]
  norm_num

/-- Autonomous Lorenz vector field
$(x, y, z) \mapsto (\sigma(y - x), x(\rho - z) - y, xy - \beta z)$ on $\mathbb{R}^3$. -/
noncomputable def lorenzField (σ ρ β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  euclid3 (σ * (p 1 - p 0)) (p 0 * (ρ - p 2) - p 1) (p 0 * p 1 - β * p 2)

/-- Definitional formula for `ConstructiveShape.lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) :
    lorenzField σ ρ β = fun p ↦
      euclid3 (σ * (p 1 - p 0)) (p 0 * (ρ - p 2) - p 1) (p 0 * p 1 - β * p 2) := rfl

@[simp, grind =]
theorem lorenzField_apply (σ ρ β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β p =
      euclid3 (σ * (p 1 - p 0)) (p 0 * (ρ - p 2) - p 1) (p 0 * p 1 - β * p 2) := rfl

/-- The $N$-landmark trajectory in $\mathbb{R}^3$ generated by forward-Euler discretization of
`ConstructiveShape.lorenzField` with step size $\delta$ from initial condition $r_0$. -/
noncomputable def lorenzEulerLandmarks (σ ρ β δ : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    Fin N → EuclideanSpace ℝ (Fin 3) :=
  eulerLandmarks (lorenzField σ ρ β) δ r₀ N

/-- Definitional characterization of `ConstructiveShape.lorenzEulerLandmarks` via
`ConstructiveShape.eulerLandmarks`. -/
theorem lorenzEulerLandmarks_def (σ ρ β δ : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    lorenzEulerLandmarks σ ρ β δ r₀ N = eulerLandmarks (lorenzField σ ρ β) δ r₀ N := rfl

@[simp, grind =]
theorem lorenzEulerLandmarks_apply (σ ρ β δ : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (N : ℕ)
    (j : Fin N) :
    lorenzEulerLandmarks σ ρ β δ r₀ N j = (eulerStep (lorenzField σ ρ β) δ)^[j.1] r₀ := rfl

/-- First-coordinate forward-Euler recurrence $X_{j+1} = X_j + \delta \sigma (Y_j - X_j)$ for
`ConstructiveShape.lorenzEulerLandmarks` when $j + 1 < N$. -/
theorem lorenzEulerLandmarks_succ_zero (σ ρ β δ : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) {N j : ℕ}
    (hj : j + 1 < N) :
    lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j + 1, hj⟩ 0 =
      lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 0 +
        δ * σ * (lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 1 -
          lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 0) := by
  have h := congrArg (fun v ↦ v 0)
    (eulerLandmarks_succ (lorenzField σ ρ β) δ r₀ hj)
  simp only [← lorenzEulerLandmarks_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    lorenzField_apply, euclid3_apply_zero] at h
  linarith

/-- Second-coordinate forward-Euler recurrence
$Y_{j+1} = Y_j + \delta (X_j (\rho - Z_j) - Y_j)$ for `ConstructiveShape.lorenzEulerLandmarks`
when $j + 1 < N$. -/
theorem lorenzEulerLandmarks_succ_one (σ ρ β δ : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) {N j : ℕ}
    (hj : j + 1 < N) :
    lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j + 1, hj⟩ 1 =
      lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 1 +
        δ * (lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 0 *
          (ρ - lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 2) -
          lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 1) := by
  have h := congrArg (fun v ↦ v 1)
    (eulerLandmarks_succ (lorenzField σ ρ β) δ r₀ hj)
  simpa only [← lorenzEulerLandmarks_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    lorenzField_apply, euclid3_apply_one] using h

/-- Third-coordinate forward-Euler recurrence $Z_{j+1} = Z_j + \delta (X_j Y_j - \beta Z_j)$ for
`ConstructiveShape.lorenzEulerLandmarks` when $j + 1 < N$. -/
theorem lorenzEulerLandmarks_succ_two (σ ρ β δ : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) {N j : ℕ}
    (hj : j + 1 < N) :
    lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j + 1, hj⟩ 2 =
      lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 2 +
        δ * (lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 0 *
          lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 1 -
          β * lorenzEulerLandmarks σ ρ β δ r₀ N ⟨j, Nat.lt_of_succ_lt hj⟩ 2) := by
  have h := congrArg (fun v ↦ v 2)
    (eulerLandmarks_succ (lorenzField σ ρ β) δ r₀ hj)
  simpa only [← lorenzEulerLandmarks_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    lorenzField_apply, euclid3_apply_two] using h

/-- The centroid of `ConstructiveShape.trefoilLandmarks` is $(1 / 2, 8 / 15, 2 / 3)$. -/
theorem landmarkCentroid_trefoilLandmarks :
    landmarkCentroid 9 trefoilLandmarks = euclid3 (1 / 2) (8 / 15) (2 / 3) := by
  rw [landmarkCentroid_apply, trefoilLandmarks_def, Fin.sum_univ_succ, Fin.sum_univ_eight]
  ext i; fin_cases i <;> simp <;> norm_num

end ThreeDimLandmarks

end Papers.arxiv_2106_13709
