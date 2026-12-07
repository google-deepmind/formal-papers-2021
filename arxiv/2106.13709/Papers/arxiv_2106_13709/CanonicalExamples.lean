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

public import Papers.arxiv_2106_13709.ShapeEmbedding

/-!
# Canonical 1D, 2D, Fractal, Knot, and Chaotic Shape Families

This module develops under standard Lean axioms the concrete shape-level parametric equations,
interval and convex-set confinement bounds, dihedral group symmetries, and topological
origin-crossing versus origin-avoidance dichotomies for the canonical landmark configurations of
Vladimir García-Morales, *A constructive theory of shape* (`arXiv:2106.13709v2`, Section V):
1D logistic-map time series and periodic waveforms, planar triangles and origin-weighted
deformations, regular $P$-gons, $P$-pointed stars, connected planar hexagon graphs, four-point and
six-point Bernoulli lemniscate models, recursive $4^Q$-point Hilbert space-filling curves, 3D
trefoil knots, and forward-Euler Lorenz trajectories.

## Main declarations

* **Scalar and coordinate-projected shape formulas**:
  `Papers.arxiv_2106_13709.openShape_real_eq_sum`,
  `Papers.arxiv_2106_13709.closedShape_real_eq_div`,
  `Papers.arxiv_2106_13709.openShape_euclid_eq_sum`,
  `Papers.arxiv_2106_13709.closedShape_euclid_eq_div`.
* **1D logistic time series and periodic waveforms**:
  `Papers.arxiv_2106_13709.openShape_logisticLandmarks_succ`,
  `Papers.arxiv_2106_13709.openShape_logisticLandmarks_150`,
  `Papers.arxiv_2106_13709.openShape_logisticLandmarks_mem_Icc`,
  `Papers.arxiv_2106_13709.openShape_logisticLandmarks_chaotic_mem_Icc`,
  `Papers.arxiv_2106_13709.closedShape_waveformLandmarks_periodic`,
  `Papers.arxiv_2106_13709.closedShape_waveformLandmarks_mem_Icc`.
* **Planar triangles and origin-weighted deformations**:
  `Papers.arxiv_2106_13709.closedShape_triangleLandmarks_zero`,
  `Papers.arxiv_2106_13709.closedShape_triangleLandmarks_one`,
  `Papers.arxiv_2106_13709.range_closedShape_triangleLandmarks_shift_one`,
  `Papers.arxiv_2106_13709.range_closedShape_triangleLandmarks_shift_two`,
  `Papers.arxiv_2106_13709.closedShape_weightedTriangleLandmarks_zero`,
  `Papers.arxiv_2106_13709.closedShape_weightedTriangleLandmarks_one`.
* **Regular $P$-gons, $P$-pointed stars, hexagon graph, and dihedral $D_P$ symmetries**:
  `Papers.arxiv_2106_13709.closedShape_regularPolygonLandmarks_zero`,
  `Papers.arxiv_2106_13709.closedShape_regularPolygonLandmarks_one`,
  `Papers.arxiv_2106_13709.closedShape_starPolygonLandmarks_zero`,
  `Papers.arxiv_2106_13709.closedShape_starPolygonLandmarks_one`,
  `Papers.arxiv_2106_13709.closedShape_regularPolygonLandmarks_mem_closedBall`,
  `Papers.arxiv_2106_13709.closedShape_starPolygonLandmarks_mem_closedBall`,
  `Papers.arxiv_2106_13709.hexGraphLandmarks_mem_closedBall`,
  `Papers.arxiv_2106_13709.closedShape_hexGraphLandmarks_mem_closedBall`,
  `Papers.arxiv_2106_13709.planarRot_closedShape_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.image_planarRot_range_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.planarReflectX_closedShape_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.image_planarReflectX_range_regularPolygonLandmarks`,
  `Papers.arxiv_2106_13709.planarRot_closedShape_starPolygonLandmarks`,
  `Papers.arxiv_2106_13709.image_planarRot_range_starPolygonLandmarks`,
  `Papers.arxiv_2106_13709.planarReflectX_closedShape_starPolygonLandmarks`,
  `Papers.arxiv_2106_13709.image_planarReflectX_range_starPolygonLandmarks`.
* **Bernoulli lemniscate origin-crossing versus global origin-avoidance dichotomy**:
  `Papers.arxiv_2106_13709.closedShape_lemniscateCross_half`,
  `Papers.arxiv_2106_13709.closedShape_lemniscateCross_five_halves`,
  `Papers.arxiv_2106_13709.zero_mem_range_closedShape_lemniscateCross`,
  `Papers.arxiv_2106_13709.closedShape_lemniscateSplit_ne_zero`,
  `Papers.arxiv_2106_13709.zero_notMem_range_closedShape_lemniscateSplit`,
  `Papers.arxiv_2106_13709.range_closedShape_lemniscateCross_ne_split`,
  `Papers.arxiv_2106_13709.closedShape_lemniscateCross_mem_box`,
  `Papers.arxiv_2106_13709.closedShape_lemniscateSplit_mem_box`.
* **Hilbert space-filling curve $\kappa$-families**:
  `Papers.arxiv_2106_13709.openShape_hilbertLandmarks_zero`,
  `Papers.arxiv_2106_13709.openShape_hilbertLandmarks_one_zero`,
  `Papers.arxiv_2106_13709.openShape_hilbertLandmarks_one_one`,
  `Papers.arxiv_2106_13709.openShape_hilbertLandmarks_mem_box`.
* **3D trefoil knot and Lorenz forward-Euler $\kappa$-families**:
  `Papers.arxiv_2106_13709.closedShape_trefoilLandmarks_periodic`,
  `Papers.arxiv_2106_13709.closedShape_trefoilLandmarks_mem_unitCube`,
  `Papers.arxiv_2106_13709.openShape_lorenzEulerLandmarks_mem_convexHull`,
  `Papers.arxiv_2106_13709.openShape_lorenzEulerLandmarks_classic_mem_convexHull`.

## Source correspondence

Formalizes Section V (lines 312–693) of Vladimir García-Morales, *A constructive theory of shape*
(`shapetheory.tex`, `arXiv:2106.13709v2`):

* Section V.A (lines 314–352, Eqs. (34)–(35), (37), Figs. 1–2): scalar open and closed
  $\kappa$-shape formulas (`openShape_real_eq_sum`, `closedShape_real_eq_div`), 150-landmark
  logistic-map $\kappa$-shape expansion (`openShape_logisticLandmarks_succ`,
  `openShape_logisticLandmarks_150`) and unit-interval viability
  (`openShape_logisticLandmarks_mem_Icc`,
  `openShape_logisticLandmarks_chaotic_mem_Icc`), and five-landmark periodic waveform synthesis
  (`closedShape_waveformLandmarks_periodic`, `closedShape_waveformLandmarks_mem_Icc`).
* Section V.B (lines 354–471, Eqs. (38)–(41), (49)–(55), Fig. 5A–B): Euclidean coordinate
  projections (`openShape_euclid_eq_sum`, `closedShape_euclid_eq_div`), triangle parametric
  equations and cyclic-permutation contour invariance (`closedShape_triangleLandmarks_zero`,
  `closedShape_triangleLandmarks_one`, `range_closedShape_triangleLandmarks_shift_one`,
  `range_closedShape_triangleLandmarks_shift_two`), and origin-weighted triangle parametric
  equations (`closedShape_weightedTriangleLandmarks_zero`,
  `closedShape_weightedTriangleLandmarks_one`).
* Section V.B (lines 472–535, Eqs. (56)–(62), Fig. 5C–E): regular $P$-gon and $P$-pointed star
  parametric equations, closed unit-disk confinement for polygons, stars, and the ten-landmark
  hexagon graph, and full dihedral $D_P$ equivariance and contour invariance under rotation by
  $2\pi/P$ and horizontal reflection.
* Section V.B (lines 551–573, Eqs. (63)–(64), Fig. 6A–B): origin-crossing at $t = 1/2$ and
  $t = 5/2$ for the four-landmark lemniscate family versus global origin avoidance across all
  $\kappa > 0$ and $t \in \mathbb{R}$ for the six-landmark lemniscate family
  (`closedShape_lemniscateSplit_ne_zero`, `zero_notMem_range_closedShape_lemniscateSplit`,
  `range_closedShape_lemniscateCross_ne_split`).
* Section V.C (lines 574–618, Eqs. (65)–(66), Figs. 7–8): recursive $4^Q$-landmark Hilbert curve
  $\kappa$-shapes at stages $Q = 0, 1$ and unit-square $[-1, 1]^2$ confinement for all
  $Q \in \mathbb{N}$ (`openShape_hilbertLandmarks_mem_box`).
* Section V.D (lines 619–669, Eqs. (68)–(73), (75), Fig. 9) and Section V.E (lines 671–693,
  Eqs. (76)–(81), Fig. 10): period-$9$ invariance and $[0, 1]^3$ confinement of the 3D trefoil knot
  $\kappa$-family (`closedShape_trefoilLandmarks_periodic`,
  `closedShape_trefoilLandmarks_mem_unitCube`), and convex-hull confinement of the forward-Euler
  Lorenz $\kappa$-family (`openShape_lorenzEulerLandmarks_mem_convexHull`,
  `openShape_lorenzEulerLandmarks_classic_mem_convexHull`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_13709

/-! ### 1. Scalar and Coordinate-Projected Shape Formulas -/

/-- Scalar 1D open $\kappa$-shape expansion
$r_\kappa(t) = \sum_{j=0}^{N-1} X_j [\mathcal{B}_\kappa(t - j, 1/2) /
\mathcal{B}_\kappa(t - (N - 1)/2, N/2)]$ for a finite real time series
$X : \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem openShape_real_eq_sum (N : ℕ) (X : Fin N → ℝ) (κ t : ℝ) :
    openShape N X κ t =
      ∑ j : Fin N,
        X j * (bKappa κ (t - j) (1 / 2) / bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)) := by
  rw [openShape_eq_sum_div_bKappa]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Scalar 1D closed $\kappa$-shape quotient expansion
$r_\kappa(t) = \left(\sum_{j=0}^{N-1} X_j \Pi_\kappa(t - j, 1/2; N)\right) /
\sum_{j=0}^{N-1} \Pi_\kappa(t - j, 1/2; N)$ for a periodic real signal
$X : \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem closedShape_real_eq_div (N : ℕ) (X : Fin N → ℝ) (κ t : ℝ) :
    closedShape N X κ t =
      (∑ j : Fin N, X j * piKappa κ (t - j) (1 / 2) N) /
        ∑ j : Fin N, piKappa κ (t - j) (1 / 2) N := by
  rw [closedShape_eq_div_sum_piKappa, smul_eq_mul, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Coordinate-projected open $\kappa$-shape expansion in $\mathbb{R}^D$ along axis
$i \in \mathrm{Fin}\,D$. -/
theorem openShape_euclid_eq_sum {D : ℕ} (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D))
    (κ t : ℝ) (i : Fin D) :
    openShape N r κ t i =
      ∑ j : Fin N,
        r j i * (bKappa κ (t - j) (1 / 2) / bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)) := by
  rw [openShape_euclid_apply, openShape_real_eq_sum]

/-- Coordinate-projected closed $\kappa$-shape quotient expansion in $\mathbb{R}^D$ along axis
$i \in \mathrm{Fin}\,D$. -/
theorem closedShape_euclid_eq_div {D : ℕ} (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D))
    (κ t : ℝ) (i : Fin D) :
    closedShape N r κ t i =
      (∑ j : Fin N, r j i * piKappa κ (t - j) (1 / 2) N) /
        ∑ j : Fin N, piKappa κ (t - j) (1 / 2) N := by
  rw [closedShape_euclid_apply, closedShape_real_eq_div]

/-! ### 2. 1D Time Series: Logistic Map and Periodic Waveform -/

/-- Open $\kappa$-shape expansion for $N + 1$ iterates of the quadratic logistic map
$y_{j+1} = \mu y_j (1 - y_j)$ starting from $y_0$, separating the initial landmark at $j = 0$ from
the $N$ nonlinear recurrence terms. -/
theorem openShape_logisticLandmarks_succ (N : ℕ) (μ y₀ κ t : ℝ) :
    openShape (N + 1) (logisticLandmarks μ y₀ (N + 1)) κ t =
      y₀ * (bKappa κ t (1 / 2) / bKappa κ (t - (N : ℝ) / 2) (((N : ℝ) + 1) / 2)) +
        μ * ∑ j : Fin N,
          logisticLandmarks μ y₀ (N + 1) j.castSucc *
            (1 - logisticLandmarks μ y₀ (N + 1) j.castSucc) *
            (bKappa κ (t - ((j : ℝ) + 1)) (1 / 2) /
              bKappa κ (t - (N : ℝ) / 2) (((N : ℝ) + 1) / 2)) := by
  rw [openShape_real_eq_sum, Fin.sum_univ_succ]
  have hden1 : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast; ring
  have hden2 : ((N + 1 : ℕ) : ℝ) / 2 = ((N : ℝ) + 1) / 2 := by push_cast; ring
  have h0 : logisticLandmarks μ y₀ (N + 1) 0 *
      (bKappa κ (t - ((0 : Fin (N + 1)) : ℝ)) (1 / 2) /
        bKappa κ (t - (((N + 1 : ℕ) : ℝ) - 1) / 2) (((N + 1 : ℕ) : ℝ) / 2)) =
      y₀ * (bKappa κ t (1 / 2) / bKappa κ (t - (N : ℝ) / 2) (((N : ℝ) + 1) / 2)) := by
    rw [logisticLandmarks_def, discreteMapLandmarks_zero, Fin.val_zero, Nat.cast_zero, sub_zero,
      hden1, hden2]
  rw [h0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsucc : logisticLandmarks μ y₀ (N + 1) j.succ =
      μ * logisticLandmarks μ y₀ (N + 1) j.castSucc *
        (1 - logisticLandmarks μ y₀ (N + 1) j.castSucc) :=
    logisticLandmarks_succ μ y₀ (Nat.succ_lt_succ j.2)
  have hjcast : ((j.succ : ℕ) : ℝ) = (j : ℝ) + 1 := by
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [hsucc, hjcast, hden1, hden2]
  ring

/-- Open $\kappa$-shape formula for $150$ logistic-map landmarks ($y_0$ followed by $149$ iterates
of $y_{j} = \mu y_{j-1}(1 - y_{j-1})$). -/
theorem openShape_logisticLandmarks_150 (μ y₀ κ t : ℝ) :
    openShape 150 (logisticLandmarks μ y₀ 150) κ t =
      y₀ * (bKappa κ t (1 / 2) / bKappa κ (t - 149 / 2) 75) +
        μ * ∑ j : Fin 149,
          logisticLandmarks μ y₀ 150 j.castSucc *
            (1 - logisticLandmarks μ y₀ 150 j.castSucc) *
            (bKappa κ (t - ((j : ℝ) + 1)) (1 / 2) / bKappa κ (t - 149 / 2) 75) := by
  simpa [show ((149 : ℕ) : ℝ) = 149 by norm_num,
    show ((149 : ℝ) + 1) / 2 = 75 by norm_num] using
    openShape_logisticLandmarks_succ 149 μ y₀ κ t

/-- Unit-interval viability of logistic $\kappa$-shapes: whenever $N \neq 0$, $\mu \in [0, 4]$,
$y_0 \in [0, 1]$, and $\kappa > 0$, the open $\kappa$-shape generated by $N$ logistic-map iterates
remains in $[0, 1]$ for all $t \in \mathbb{R}$. -/
theorem openShape_logisticLandmarks_mem_Icc {N : ℕ} [NeZero N] {μ y₀ : ℝ}
    (hμ : μ ∈ Set.Icc 0 4) (hy₀ : y₀ ∈ Set.Icc 0 1) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (logisticLandmarks μ y₀ N) κ t ∈ Set.Icc 0 1 :=
  openShape_mem_of_convex (convex_Icc 0 1) (logisticLandmarks_mem_Icc_zero_one hμ hy₀ N) hκ t

/-- Unit-interval viability of the $150$-landmark chaotic logistic $\kappa$-shape at $\mu = 7 / 2$
and $y_0 = 3 / 10$ for all $\kappa > 0$ and $t \in \mathbb{R}$. -/
theorem openShape_logisticLandmarks_chaotic_mem_Icc {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape 150 (logisticLandmarks (7 / 2) (3 / 10) 150) κ t ∈ Set.Icc 0 1 :=
  openShape_logisticLandmarks_mem_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hκ t

/-- Periodicity with period $5$ of the closed $\kappa$-shape synthesized from the five-point
waveform $(1, 4, 2, 2, 1)$. -/
theorem closedShape_waveformLandmarks_periodic (κ : ℝ) :
    Function.Periodic (closedShape 5 waveformLandmarks κ) 5 := by
  simpa using closedShape_periodic 5 waveformLandmarks κ

/-- For every $\kappa > 0$ and $t \in \mathbb{R}$, the closed $\kappa$-shape synthesized from
`ConstructiveShape.waveformLandmarks` takes values in $[1, 4]$. -/
theorem closedShape_waveformLandmarks_mem_Icc {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape 5 waveformLandmarks κ t ∈ Set.Icc 1 4 :=
  closedShape_mem_of_convex (convex_Icc 1 4) waveformLandmarks_mem_Icc hκ t

/-! ### 3. Planar Triangles and Origin-Weighted Deformations -/

/-- Horizontal parametric coordinate $x_\kappa(t)$ of the closed $\kappa$-shape for the triangle
landmarks $((0, 0), (4, 3), (7, 1))$. -/
theorem closedShape_triangleLandmarks_zero (κ t : ℝ) :
    closedShape 3 triangleLandmarks κ t 0 =
      (4 * piKappa κ (t - 1) (1 / 2) 3 + 7 * piKappa κ (t - 2) (1 / 2) 3) /
        ∑ j : Fin 3, piKappa κ (t - j) (1 / 2) 3 := by
  have hnum : ∑ j : Fin 3, triangleLandmarks j 0 * piKappa κ (t - j) (1 / 2) (3 : ℕ) =
      4 * piKappa κ (t - 1) (1 / 2) 3 + 7 * piKappa κ (t - 2) (1 / 2) 3 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [triangleLandmarks_def, Matrix.cons_val_zero, Matrix.cons_val_succ,
      euclid2_apply_zero, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring_nf
  rw [closedShape_euclid_eq_div, hnum]
  simp only [Nat.cast_ofNat]

/-- Vertical parametric coordinate $y_\kappa(t)$ of the closed $\kappa$-shape for the triangle
landmarks $((0, 0), (4, 3), (7, 1))$. -/
theorem closedShape_triangleLandmarks_one (κ t : ℝ) :
    closedShape 3 triangleLandmarks κ t 1 =
      (3 * piKappa κ (t - 1) (1 / 2) 3 + piKappa κ (t - 2) (1 / 2) 3) /
        ∑ j : Fin 3, piKappa κ (t - j) (1 / 2) 3 := by
  have hnum : ∑ j : Fin 3, triangleLandmarks j 1 * piKappa κ (t - j) (1 / 2) (3 : ℕ) =
      3 * piKappa κ (t - 1) (1 / 2) 3 + piKappa κ (t - 2) (1 / 2) 3 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [triangleLandmarks_def, Matrix.cons_val_zero, Matrix.cons_val_succ,
      euclid2_apply_one, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring_nf
  rw [closedShape_euclid_eq_div, hnum]
  simp only [Nat.cast_ofNat]

/-- Cyclic permutation $((4, 3), (7, 1), (0, 0))$ of `ConstructiveShape.triangleLandmarks`
generates the identical geometric closed $\kappa$-contour. -/
theorem range_closedShape_triangleLandmarks_shift_one (κ : ℝ) :
    Set.range (closedShape 3 ![euclid2 4 3, euclid2 7 1, euclid2 0 0] κ) =
      Set.range (closedShape 3 triangleLandmarks κ) := by
  have heq : (![euclid2 4 3, euclid2 7 1, euclid2 0 0] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) = cyclicShiftLandmarks 3 1 triangleLandmarks := by
    ext j i
    fin_cases j <;> simp [cyclicShiftLandmarks_apply, triangleLandmarks_def]
  rw [heq, range_closedShape_cyclicShiftLandmarks]

/-- Cyclic permutation $((7, 1), (0, 0), (4, 3))$ of `ConstructiveShape.triangleLandmarks`
generates the identical geometric closed $\kappa$-contour. -/
theorem range_closedShape_triangleLandmarks_shift_two (κ : ℝ) :
    Set.range (closedShape 3 ![euclid2 7 1, euclid2 0 0, euclid2 4 3] κ) =
      Set.range (closedShape 3 triangleLandmarks κ) := by
  have heq : (![euclid2 7 1, euclid2 0 0, euclid2 4 3] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) = cyclicShiftLandmarks 3 2 triangleLandmarks := by
    ext j i
    fin_cases j <;> simp [cyclicShiftLandmarks_apply, triangleLandmarks_def]
  rw [heq, range_closedShape_cyclicShiftLandmarks]

/-- Horizontal parametric coordinate $x_\kappa(t)$ of the closed $\kappa$-shape for the
origin-weighted five-landmark configuration $((0, 0), (4, 3), (0, 0), (7, 1), (0, 0))$. -/
theorem closedShape_weightedTriangleLandmarks_zero (κ t : ℝ) :
    closedShape 5 weightedTriangleLandmarks κ t 0 =
      (4 * piKappa κ (t - 1) (1 / 2) 5 + 7 * piKappa κ (t - 3) (1 / 2) 5) /
        ∑ j : Fin 5, piKappa κ (t - j) (1 / 2) 5 := by
  have hnum : ∑ j : Fin 5, weightedTriangleLandmarks j 0 * piKappa κ (t - j) (1 / 2) (5 : ℕ) =
      4 * piKappa κ (t - 1) (1 / 2) 5 + 7 * piKappa κ (t - 3) (1 / 2) 5 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [weightedTriangleLandmarks_def, Matrix.cons_val_zero, Matrix.cons_val_succ,
      euclid2_apply_zero, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring_nf
  rw [closedShape_euclid_eq_div, hnum]
  simp only [Nat.cast_ofNat]

/-- Vertical parametric coordinate $y_\kappa(t)$ of the closed $\kappa$-shape for the
origin-weighted five-landmark configuration $((0, 0), (4, 3), (0, 0), (7, 1), (0, 0))$. -/
theorem closedShape_weightedTriangleLandmarks_one (κ t : ℝ) :
    closedShape 5 weightedTriangleLandmarks κ t 1 =
      (3 * piKappa κ (t - 1) (1 / 2) 5 + piKappa κ (t - 3) (1 / 2) 5) /
        ∑ j : Fin 5, piKappa κ (t - j) (1 / 2) 5 := by
  have hnum : ∑ j : Fin 5, weightedTriangleLandmarks j 1 * piKappa κ (t - j) (1 / 2) (5 : ℕ) =
      3 * piKappa κ (t - 1) (1 / 2) 5 + piKappa κ (t - 3) (1 / 2) 5 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [weightedTriangleLandmarks_def, Matrix.cons_val_zero, Matrix.cons_val_succ,
      euclid2_apply_one, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring_nf
  rw [closedShape_euclid_eq_div, hnum]
  simp only [Nat.cast_ofNat]

/-! ### 4. Regular $P$-Gons, $P$-Pointed Stars, Hexagon Graph, and Dihedral $D_P$ Symmetry -/

/-- Horizontal parametric coordinate $x_\kappa(t)$ of the closed $\kappa$-shape generated by the
vertices of a regular $P$-gon inscribed in the unit circle. -/
theorem closedShape_regularPolygonLandmarks_zero (P : ℕ) (κ t : ℝ) :
    closedShape P (regularPolygonLandmarks P) κ t 0 =
      (∑ j : Fin P, Real.cos (2 * Real.pi * ((j : ℝ) + 1) / P) *
        piKappa κ (t - j) (1 / 2) P) /
        ∑ j : Fin P, piKappa κ (t - j) (1 / 2) P := by
  rw [closedShape_euclid_eq_div]
  simp only [regularPolygonLandmarks_apply, euclid2_apply_zero]

/-- Vertical parametric coordinate $y_\kappa(t)$ of the closed $\kappa$-shape generated by the
vertices of a regular $P$-gon inscribed in the unit circle. -/
theorem closedShape_regularPolygonLandmarks_one (P : ℕ) (κ t : ℝ) :
    closedShape P (regularPolygonLandmarks P) κ t 1 =
      (∑ j : Fin P, Real.sin (2 * Real.pi * ((j : ℝ) + 1) / P) *
        piKappa κ (t - j) (1 / 2) P) /
        ∑ j : Fin P, piKappa κ (t - j) (1 / 2) P := by
  rw [closedShape_euclid_eq_div]
  simp only [regularPolygonLandmarks_apply, euclid2_apply_one]

/-- Parity decomposition equivalence splitting $\mathrm{Fin}\,(2P)$ into even indices $2j$ and odd
indices $2j + 1$. -/
private def starParityEquiv (P : ℕ) : Fin P ⊕ Fin P ≃ Fin (2 * P) where
  toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with j | j <;> dsimp
    · split_ifs with hm
      · congr 1; ext; dsimp; omega
      · omega
    · split_ifs with hm
      · omega
      · congr 1; ext; dsimp; omega
  right_inv k := by
    dsimp
    split_ifs with hk <;> ext <;> dsimp <;> omega

/-- Collapses the $2P$-term numerator of `starPolygonLandmarks P` onto its $P$ odd-indexed unit
circle vertices at shifts $t - 2j - 1$. -/
private lemma sum_starPolygonLandmarks_coord_mul_piKappa (P : ℕ) (κ t : ℝ) (i : Fin 2) :
    ∑ k : Fin (2 * P), starPolygonLandmarks P k i * piKappa κ (t - k) (1 / 2) (2 * (P : ℝ)) =
      ∑ j : Fin P, regularPolygonLandmarks P j i *
        piKappa κ (t - 2 * (j : ℝ) - 1) (1 / 2) (2 * (P : ℝ)) := by
  let e := starParityEquiv P
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have heven : ∑ j : Fin P,
      starPolygonLandmarks P (e (Sum.inl j)) i *
        piKappa κ (t - e (Sum.inl j)) (1 / 2) (2 * (P : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm : (e (Sum.inl j)).1 % 2 = 0 := by dsimp [e, starParityEquiv]; omega
    rw [starPolygonLandmarks_apply]
    split_ifs
    simp only [PiLp.zero_apply, zero_mul]
  have hodd : ∑ j : Fin P,
      starPolygonLandmarks P (e (Sum.inr j)) i *
        piKappa κ (t - e (Sum.inr j)) (1 / 2) (2 * (P : ℝ)) =
      ∑ j : Fin P, regularPolygonLandmarks P j i *
        piKappa κ (t - 2 * (j : ℝ) - 1) (1 / 2) (2 * (P : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : (e (Sum.inr j)).1 % 2 ≠ 0 := by dsimp [e, starParityEquiv]; omega
    have hstar : starPolygonLandmarks P (e (Sum.inr j)) = regularPolygonLandmarks P j := by
      rw [starPolygonLandmarks_apply]
      split_ifs with h
      · exact absurd h hm
      · congr 1; ext; dsimp [e, starParityEquiv]; omega
    have hval : ((e (Sum.inr j) : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by
      change ((2 * j.1 + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1
      push_cast; ring
    rw [hstar, hval, show t - (2 * (j : ℝ) + 1) = t - 2 * (j : ℝ) - 1 by ring]
  rw [heven, hodd, zero_add]

/-- Horizontal parametric coordinate $x_\kappa(t)$ of the closed $\kappa$-shape for the $2P$-point
star polygon alternating the origin with the vertices of a regular $P$-gon. -/
theorem closedShape_starPolygonLandmarks_zero (P : ℕ) (κ t : ℝ) :
    closedShape (2 * P) (starPolygonLandmarks P) κ t 0 =
      (∑ j : Fin P, Real.cos (2 * Real.pi * ((j : ℝ) + 1) / P) *
        piKappa κ (t - 2 * (j : ℝ) - 1) (1 / 2) (2 * P)) /
        ∑ j : Fin (2 * P), piKappa κ (t - j) (1 / 2) (2 * P) := by
  rw [closedShape_euclid_eq_div]
  have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
  simp_rw [hcast, sum_starPolygonLandmarks_coord_mul_piKappa, regularPolygonLandmarks_apply,
    euclid2_apply_zero]

/-- Vertical parametric coordinate $y_\kappa(t)$ of the closed $\kappa$-shape for the $2P$-point
star polygon alternating the origin with the vertices of a regular $P$-gon. -/
theorem closedShape_starPolygonLandmarks_one (P : ℕ) (κ t : ℝ) :
    closedShape (2 * P) (starPolygonLandmarks P) κ t 1 =
      (∑ j : Fin P, Real.sin (2 * Real.pi * ((j : ℝ) + 1) / P) *
        piKappa κ (t - 2 * (j : ℝ) - 1) (1 / 2) (2 * P)) /
        ∑ j : Fin (2 * P), piKappa κ (t - j) (1 / 2) (2 * P) := by
  rw [closedShape_euclid_eq_div]
  have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
  simp_rw [hcast, sum_starPolygonLandmarks_coord_mul_piKappa, regularPolygonLandmarks_apply,
    euclid2_apply_one]

/-- For $P \neq 0$ and $\kappa > 0$, every point of the regular $P$-gon closed $\kappa$-shape lies
in the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem closedShape_regularPolygonLandmarks_mem_closedBall (P : ℕ) [NeZero P] {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) :
    closedShape P (regularPolygonLandmarks P) κ t ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  closedShape_mem_of_convex (convex_closedBall 0 1)
    (fun j ↦ by simp [Metric.mem_closedBall, dist_zero_right, norm_regularPolygonLandmarks]) hκ t

/-- For $P \neq 0$ and $\kappa > 0$, every point of the $2P$-landmark star polygon closed
$\kappa$-shape lies in the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem closedShape_starPolygonLandmarks_mem_closedBall (P : ℕ) [NeZero P] {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) :
    closedShape (2 * P) (starPolygonLandmarks P) κ t ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  closedShape_mem_of_convex (convex_closedBall 0 1) (starPolygonLandmarks_mem_closedBall P) hκ t

/-- Every landmark of the ten-point planar hexagon graph `ConstructiveShape.hexGraphLandmarks`
belongs to the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem hexGraphLandmarks_mem_closedBall (k : Fin 10) :
    hexGraphLandmarks k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [hexGraphLandmarks_def, Metric.mem_closedBall, dist_zero_right]
  fin_cases k <;> simp [norm_regularPolygonLandmarks]

/-- For $\kappa > 0$, every point of the closed $\kappa$-shape generated by
`ConstructiveShape.hexGraphLandmarks` lies in the closed unit disk
$\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem closedShape_hexGraphLandmarks_mem_closedBall {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape 10 hexGraphLandmarks κ t ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  closedShape_mem_of_convex (convex_closedBall 0 1) hexGraphLandmarks_mem_closedBall hκ t

/-- Counterclockwise rotation by $2\pi / P$ advances the regular $P$-gon closed $\kappa$-shape in
parameter time by $+1$ for $P \neq 0$. -/
theorem planarRot_closedShape_regularPolygonLandmarks (P : ℕ) [NeZero P] (κ t : ℝ) :
    planarRot (2 * Real.pi / P) (closedShape P (regularPolygonLandmarks P) κ t) =
      closedShape P (regularPolygonLandmarks P) κ (t + 1) := by
  rw [LinearIsometryEquiv.map_closedShape (planarRot (2 * Real.pi / P))]
  have hshift : (fun j ↦ planarRot (2 * Real.pi / P) (regularPolygonLandmarks P j)) =
      cyclicShiftLandmarks P 1 (regularPolygonLandmarks P) := by
    ext j i
    rw [planarRot_regularPolygonLandmarks, cyclicShiftLandmarks_apply]
  rw [hshift, closedShape_cyclicShiftLandmarks, Nat.cast_one]

/-- Rotational symmetry of the regular $P$-gon closed $\kappa$-contour under rotation through angle
$2\pi / P$ for $P \neq 0$. -/
theorem image_planarRot_range_regularPolygonLandmarks (P : ℕ) [NeZero P] (κ : ℝ) :
    planarRot (2 * Real.pi / P) '' Set.range (closedShape P (regularPolygonLandmarks P) κ) =
      Set.range (closedShape P (regularPolygonLandmarks P) κ) := by
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
    planarRot_closedShape_regularPolygonLandmarks]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t - 1, by simpa using ht⟩⟩

/-- Horizontal-axis reflection reparametrizes the regular $P$-gon closed $\kappa$-shape via
$t \mapsto P - 2 - t$ whenever $P \ge 2$. -/
theorem planarReflectX_closedShape_regularPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) (κ t : ℝ) :
    planarReflectX (closedShape P (regularPolygonLandmarks P) κ t) =
      closedShape P (regularPolygonLandmarks P) κ ((P : ℝ) - 2 - t) := by
  have hNe : NeZero P := ⟨Nat.ne_zero_of_lt hP⟩
  rw [LinearIsometryEquiv.map_closedShape planarReflectX]
  have hrefl : (fun j ↦ planarReflectX (regularPolygonLandmarks P j)) =
      @cyclicShiftLandmarks _ P hNe 1 (reverseLandmarks P (regularPolygonLandmarks P)) := by
    funext j
    rw [planarReflectX_regularPolygonLandmarks, @cyclicShiftLandmarks_apply _ P hNe,
      reverseLandmarks_apply]
    congr 1
    ext
    dsimp only
    rcases Nat.eq_or_lt_of_le (show j.1 + 1 ≤ P from j.2) with hj | hj
    · have h1 : (j.1 + 1) % P = 0 := by rw [hj, Nat.mod_self]
      have h2 : 2 * P - 2 - j.1 = P - 1 := by omega
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (j.1 + 1) % P = j.1 + 1 := Nat.mod_eq_of_lt hj
      have h2 : 2 * P - 2 - j.1 = (P - 2 - j.1) + P := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hrefl, @closedShape_cyclicShiftLandmarks _ _ _ P hNe, closedShape_reverseLandmarks,
    Nat.cast_one, show (P : ℝ) - 1 - (t + 1) = (P : ℝ) - 2 - t by ring]

/-- Reflection symmetry of the regular $P$-gon closed $\kappa$-contour across the horizontal axis
for $P \ge 2$. -/
theorem image_planarReflectX_range_regularPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) (κ : ℝ) :
    planarReflectX '' Set.range (closedShape P (regularPolygonLandmarks P) κ) =
      Set.range (closedShape P (regularPolygonLandmarks P) κ) := by
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
    planarReflectX_closedShape_regularPolygonLandmarks hP]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨(P : ℝ) - 2 - t, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨(P : ℝ) - 2 - t, by ring_nf; exact ht⟩⟩

/-- Counterclockwise rotation by $2\pi / P$ advances the $2P$-landmark star polygon closed
$\kappa$-shape in parameter time by $+2$ for $P \neq 0$. -/
theorem planarRot_closedShape_starPolygonLandmarks (P : ℕ) [NeZero P] (κ t : ℝ) :
    planarRot (2 * Real.pi / P) (closedShape (2 * P) (starPolygonLandmarks P) κ t) =
      closedShape (2 * P) (starPolygonLandmarks P) κ (t + 2) := by
  have hPpos : 0 < P := NeZero.pos P
  rw [LinearIsometryEquiv.map_closedShape (planarRot (2 * Real.pi / P))]
  have hshift : (fun k ↦ planarRot (2 * Real.pi / P) (starPolygonLandmarks P k)) =
      cyclicShiftLandmarks (2 * P) 2 (starPolygonLandmarks P) := by
    funext k
    rw [cyclicShiftLandmarks_apply, starPolygonLandmarks_apply, starPolygonLandmarks_apply]
    by_cases hk : k.1 % 2 = 0
    · have hm : ((k.1 + 2) % (2 * P)) % 2 = 0 := by
        rcases Nat.eq_or_lt_of_le (show k.1 + 2 ≤ 2 * P by have := k.2; omega) with heq | hlt
        · rw [heq, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt hlt]; omega
      split_ifs
      exact map_zero _
    · rcases le_or_gt (2 * P) (k.1 + 2) with hge | hlt
      · have hmod : (k.1 + 2) % (2 * P) = 1 := by
          have hsplit : k.1 + 2 = 1 + 2 * P := by have := k.2; omega
          rw [hsplit, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hm : ((k.1 + 2) % (2 * P)) % 2 ≠ 0 := by rw [hmod]; decide
        split_ifs
        rw [planarRot_regularPolygonLandmarks]
        congr 1; ext; dsimp only
        have hdiv : k.1 / 2 + 1 = P := by have := k.2; omega
        rw [hmod, hdiv, Nat.mod_self]
      · have hmod : (k.1 + 2) % (2 * P) = k.1 + 2 := Nat.mod_eq_of_lt hlt
        have hm : ((k.1 + 2) % (2 * P)) % 2 ≠ 0 := by rw [hmod]; omega
        split_ifs
        rw [planarRot_regularPolygonLandmarks]
        congr 1; ext; dsimp only
        have hdiv : (k.1 + 2) / 2 = k.1 / 2 + 1 := by omega
        have hdiv_lt : k.1 / 2 + 1 < P := by omega
        rw [hmod, hdiv, Nat.mod_eq_of_lt hdiv_lt]
  rw [hshift, closedShape_cyclicShiftLandmarks, Nat.cast_ofNat]

/-- Rotational symmetry of the $2P$-landmark star polygon closed $\kappa$-contour under rotation
through angle $2\pi / P$ for $P \neq 0$. -/
theorem image_planarRot_range_starPolygonLandmarks (P : ℕ) [NeZero P] (κ : ℝ) :
    planarRot (2 * Real.pi / P) '' Set.range (closedShape (2 * P) (starPolygonLandmarks P) κ) =
      Set.range (closedShape (2 * P) (starPolygonLandmarks P) κ) := by
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
    planarRot_closedShape_starPolygonLandmarks]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + 2, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t - 2, by simpa using ht⟩⟩

/-- Horizontal-axis reflection reparametrizes the $2P$-landmark star polygon closed $\kappa$-shape
via $t \mapsto 2P - 2 - t$ whenever $P \ge 2$. -/
theorem planarReflectX_closedShape_starPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) (κ t : ℝ) :
    planarReflectX (closedShape (2 * P) (starPolygonLandmarks P) κ t) =
      closedShape (2 * P) (starPolygonLandmarks P) κ (2 * (P : ℝ) - 2 - t) := by
  have hNe2 : NeZero (2 * P) := ⟨by omega⟩
  rw [LinearIsometryEquiv.map_closedShape planarReflectX]
  have hrefl : (fun k ↦ planarReflectX (starPolygonLandmarks P k)) =
      @cyclicShiftLandmarks _ (2 * P) hNe2 1
        (reverseLandmarks (2 * P) (starPolygonLandmarks P)) := by
    funext k
    rw [@cyclicShiftLandmarks_apply _ (2 * P) hNe2, reverseLandmarks_apply,
      starPolygonLandmarks_apply, starPolygonLandmarks_apply]
    by_cases hk : k.1 % 2 = 0
    · have hlt : k.1 + 1 < 2 * P := by have := k.2; omega
      have hm : (2 * P - 1 - (k.1 + 1) % (2 * P)) % 2 = 0 := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      split_ifs
      exact map_zero _
    · rcases Nat.eq_or_lt_of_le (show k.1 + 1 ≤ 2 * P from k.2) with hlast | hlt
      · have hmod : (k.1 + 1) % (2 * P) = 0 := by rw [hlast, Nat.mod_self]
        have hm : (2 * P - 1 - (k.1 + 1) % (2 * P)) % 2 ≠ 0 := by rw [hmod]; omega
        split_ifs
        rw [planarReflectX_regularPolygonLandmarks]
        congr 1; ext; dsimp only
        rw [hmod]
        have hsub : 2 * P - 2 - k.1 / 2 = P - 1 := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod : (k.1 + 1) % (2 * P) = k.1 + 1 := Nat.mod_eq_of_lt hlt
        have hm : (2 * P - 1 - (k.1 + 1) % (2 * P)) % 2 ≠ 0 := by rw [hmod]; omega
        split_ifs
        rw [planarReflectX_regularPolygonLandmarks]
        congr 1; ext; dsimp only
        rw [hmod]
        have hsplit : 2 * P - 2 - k.1 / 2 = (P - 2 - k.1 / 2) + P := by omega
        rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  rw [hrefl, @closedShape_cyclicShiftLandmarks _ _ _ (2 * P) hNe2, closedShape_reverseLandmarks,
    Nat.cast_one]
  congr 1
  push_cast
  ring

/-- Reflection symmetry of the $2P$-landmark star polygon closed $\kappa$-contour across the
horizontal axis for $P \ge 2$. -/
theorem image_planarReflectX_range_starPolygonLandmarks {P : ℕ} (hP : 2 ≤ P) (κ : ℝ) :
    planarReflectX '' Set.range (closedShape (2 * P) (starPolygonLandmarks P) κ) =
      Set.range (closedShape (2 * P) (starPolygonLandmarks P) κ) := by
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
    planarReflectX_closedShape_starPolygonLandmarks hP]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨2 * (P : ℝ) - 2 - t, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨2 * (P : ℝ) - 2 - t, by ring_nf; exact ht⟩⟩

/-! ### 5. Bernoulli Lemniscate Origin-Crossing vs Global Origin-Avoidance Dichotomy -/

/-- Vanishing of `closedShape 4 lemniscateCrossLandmarks κ t` whenever the paired diagonal
weights satisfy $w_1 = w_0$ and $w_3 = w_2$. -/
private lemma closedShape_lemniscateCross_eq_zero_of_weights_eq {κ t : ℝ}
    (hw01 : piKappa κ (t - 1) (1 / 2) 4 = piKappa κ t (1 / 2) 4)
    (hw23 : piKappa κ (t - 3) (1 / 2) 4 = piKappa κ (t - 2) (1 / 2) 4) :
    closedShape 4 lemniscateCrossLandmarks κ t = 0 := by
  ext i
  rw [PiLp.zero_apply, closedShape_euclid_eq_div]
  have hnum : ∑ j : Fin 4, lemniscateCrossLandmarks j i * piKappa κ (t - j) (1 / 2) (4 : ℕ) =
      0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    fin_cases i
    · simp only [Fin.zero_eta, lemniscateCrossLandmarks_def, Matrix.cons_val_zero,
        Matrix.cons_val_succ, euclid2_apply_zero, Fin.val_zero, Fin.val_succ, Nat.cast_add,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, sub_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, hw01, hw23]
      ring
    · simp only [Fin.mk_one, lemniscateCrossLandmarks_def, Matrix.cons_val_zero,
        Matrix.cons_val_succ, euclid2_apply_one, Fin.val_zero, Fin.val_succ, Nat.cast_add,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, sub_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, hw01, hw23]
      ring
  rw [hnum, zero_div]

/-- The four-landmark lemniscate closed $\kappa$-shape crosses the origin at $t = 1 / 2$ for every
$\kappa \in \mathbb{R}$. -/
theorem closedShape_lemniscateCross_half (κ : ℝ) :
    closedShape 4 lemniscateCrossLandmarks κ (1 / 2) = 0 := by
  refine closedShape_lemniscateCross_eq_zero_of_weights_eq ?_ ?_
  · rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring, piKappa_neg_left]
  · rw [show (1 : ℝ) / 2 - 3 = 3 / 2 + (-1 : ℤ) * (4 : ℝ) by push_cast; ring,
      piKappa_add_zsmul, show (1 : ℝ) / 2 - 2 = -(3 / 2) by ring, piKappa_neg_left]

/-- The four-landmark lemniscate closed $\kappa$-shape crosses the origin a second time per period
at $t = 5 / 2$ for every $\kappa \in \mathbb{R}$. -/
theorem closedShape_lemniscateCross_five_halves (κ : ℝ) :
    closedShape 4 lemniscateCrossLandmarks κ (5 / 2) = 0 := by
  refine closedShape_lemniscateCross_eq_zero_of_weights_eq ?_ ?_
  · rw [show (5 : ℝ) / 2 - 1 = 3 / 2 by ring,
      show (5 : ℝ) / 2 = -(3 / 2) + (1 : ℤ) * (4 : ℝ) by push_cast; ring,
      piKappa_add_zsmul, piKappa_neg_left]
  · rw [show (5 : ℝ) / 2 - 3 = -(1 / 2) by ring, show (5 : ℝ) / 2 - 2 = 1 / 2 by ring,
      piKappa_neg_left]

/-- For every $\kappa \in \mathbb{R}$, the origin belongs to the geometric contour of the
four-landmark lemniscate closed $\kappa$-shape. -/
theorem zero_mem_range_closedShape_lemniscateCross (κ : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range (closedShape 4 lemniscateCrossLandmarks κ) :=
  ⟨1 / 2, closedShape_lemniscateCross_half κ⟩

/-- Half-period kernel equality $\Pi_\kappa(u, 1/2; 6) = \Pi_\kappa(u - 3, 1/2; 6)$ for $\kappa > 0$
forces $\cos(\pi u / 3) = 0$. -/
private lemma cos_two_mul_eq_zero_of_piKappa_six_eq {κ u : ℝ} (hκ : 0 < κ)
    (heq : piKappa κ u (1 / 2) (6 : ℕ) = piKappa κ (u - 3) (1 / 2) (6 : ℕ)) :
    Real.cos (2 * (Real.pi * u / 6)) = 0 := by
  rw [piKappa_apply, piKappa_apply] at heq
  have hy : 0 < Real.sin (Real.pi * (1 / 2) / (6 : ℕ)) := sin_pi_div_two_nat_pos 6
  have habs := (bKappa_eq_bKappa_iff_abs_eq hκ hy).mp heq
  set α : ℝ := Real.pi * u / 6
  have hu1 : Real.pi * u / ((6 : ℕ) : ℝ) = α := by simp [α]
  have hu2 : Real.pi * (u - 3) / ((6 : ℕ) : ℝ) = α - Real.pi / 2 := by
    simp only [α, Nat.cast_ofNat]; ring
  rw [hu1, hu2, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two] at habs
  have habs' : |Real.sin α| = |Real.cos α| := by
    simpa [show Real.sin α * 0 - Real.cos α * 1 = -Real.cos α by ring, abs_neg] using habs
  have hsq : Real.sin α ^ 2 = Real.cos α ^ 2 := by
    rw [← sq_abs (Real.sin α), ← sq_abs (Real.cos α), habs']
  rw [show 2 * α = α + α by ring, Real.cos_add]
  nlinarith

/-- Global origin avoidance: for every $\kappa > 0$ and every $t \in \mathbb{R}$, the six-landmark
lemniscate closed $\kappa$-shape never passes through the origin, despite routing through $(0, 0)$
twice in its discrete landmark sequence. -/
theorem closedShape_lemniscateSplit_ne_zero {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape 6 lemniscateSplitLandmarks κ t ≠ 0 := by
  intro hzero
  rw [closedShape_eq_div_sum_piKappa] at hzero
  have hden : (∑ j : Fin 6, piKappa κ (t - j) (1 / 2) (6 : ℕ))⁻¹ ≠ 0 :=
    inv_ne_zero (sum_piKappa_half_pos 6 hκ t).ne'
  have hnum : ∑ j : Fin 6, piKappa κ (t - j) (1 / 2) (6 : ℕ) • lemniscateSplitLandmarks j = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hden
  rw [Fin.sum_univ_six, lemniscateSplitLandmarks_def] at hnum
  have hx := congrArg (fun v ↦ v 0) hnum
  have hy := congrArg (fun v ↦ v 1) hnum
  simp only [Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    euclid2_apply_zero, euclid2_apply_one, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, sub_zero] at hx hy
  change piKappa κ t (1 / 2) (6 : ℕ) * -1 +
      piKappa κ (t - (1 : ℕ)) (1 / 2) (6 : ℕ) * 0 +
      piKappa κ (t - (2 : ℕ)) (1 / 2) (6 : ℕ) * 1 +
      piKappa κ (t - (3 : ℕ)) (1 / 2) (6 : ℕ) * 1 +
      piKappa κ (t - (4 : ℕ)) (1 / 2) (6 : ℕ) * 0 +
      piKappa κ (t - (5 : ℕ)) (1 / 2) (6 : ℕ) * -1 = 0 at hx
  change piKappa κ t (1 / 2) (6 : ℕ) * -1 +
      piKappa κ (t - (1 : ℕ)) (1 / 2) (6 : ℕ) * 0 +
      piKappa κ (t - (2 : ℕ)) (1 / 2) (6 : ℕ) * -1 +
      piKappa κ (t - (3 : ℕ)) (1 / 2) (6 : ℕ) * 1 +
      piKappa κ (t - (4 : ℕ)) (1 / 2) (6 : ℕ) * 0 +
      piKappa κ (t - (5 : ℕ)) (1 / 2) (6 : ℕ) * 1 = 0 at hy
  push_cast at hx hy
  have hw03 : piKappa κ t (1 / 2) (6 : ℕ) = piKappa κ (t - 3) (1 / 2) (6 : ℕ) := by linarith
  have hw25 : piKappa κ (t - 2) (1 / 2) (6 : ℕ) =
      piKappa κ ((t - 2) - 3) (1 / 2) (6 : ℕ) := by
    rw [show (t - 2) - 3 = t - 5 by ring]; linarith
  have hcosα := cos_two_mul_eq_zero_of_piKappa_six_eq hκ hw03
  have hcosβ := cos_two_mul_eq_zero_of_piKappa_six_eq hκ hw25
  set α : ℝ := Real.pi * t / 6
  have hβ : 2 * (Real.pi * (t - 2) / 6) = 2 * α - 2 * Real.pi / 3 := by simp [α]; ring
  rw [hβ, Real.cos_sub, hcosα, zero_mul, zero_add] at hcosβ
  have hsinα_ne : Real.sin (2 * α) ≠ 0 := by
    intro hs
    have hcs := Real.cos_sq_add_sin_sq (2 * α)
    rw [hcosα, hs] at hcs
    norm_num at hcs
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact mul_ne_zero hsinα_ne hsin_pos.ne' hcosβ

/-- For every $\kappa > 0$, the origin does not lie on the geometric contour of the six-landmark
lemniscate closed $\kappa$-shape. -/
theorem zero_notMem_range_closedShape_lemniscateSplit {κ : ℝ} (hκ : 0 < κ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ Set.range (closedShape 6 lemniscateSplitLandmarks κ) := by
  rintro ⟨t, ht⟩
  exact closedShape_lemniscateSplit_ne_zero hκ t ht

/-- For every $\kappa > 0$, the four-landmark and six-landmark Bernoulli lemniscate models define
distinct geometric closed contours in $\mathbb{R}^2$. -/
theorem range_closedShape_lemniscateCross_ne_split {κ : ℝ} (hκ : 0 < κ) :
    Set.range (closedShape 4 lemniscateCrossLandmarks κ) ≠
      Set.range (closedShape 6 lemniscateSplitLandmarks κ) := by
  intro heq
  apply zero_notMem_range_closedShape_lemniscateSplit hκ
  rw [← heq]
  exact zero_mem_range_closedShape_lemniscateCross κ

/-- For every $\kappa > 0$ and $t \in \mathbb{R}$, both coordinates of the four-landmark lemniscate
closed $\kappa$-shape remain in $[-1, 1]$. -/
theorem closedShape_lemniscateCross_mem_box {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape 4 lemniscateCrossLandmarks κ t 0 ∈ Set.Icc (-1) 1 ∧
      closedShape 4 lemniscateCrossLandmarks κ t 1 ∈ Set.Icc (-1) 1 := by
  refine ⟨?_, ?_⟩ <;> rw [closedShape_euclid_apply]
  · refine closedShape_mem_of_convex (convex_Icc (-1) 1) (fun j ↦ ?_) hκ t
    fin_cases j <;> norm_num [lemniscateCrossLandmarks_def]
  · refine closedShape_mem_of_convex (convex_Icc (-1) 1) (fun j ↦ ?_) hκ t
    fin_cases j <;> norm_num [lemniscateCrossLandmarks_def]

/-- For every $\kappa > 0$ and $t \in \mathbb{R}$, both coordinates of the six-landmark lemniscate
closed $\kappa$-shape remain in $[-1, 1]$. -/
theorem closedShape_lemniscateSplit_mem_box {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape 6 lemniscateSplitLandmarks κ t 0 ∈ Set.Icc (-1) 1 ∧
      closedShape 6 lemniscateSplitLandmarks κ t 1 ∈ Set.Icc (-1) 1 := by
  refine ⟨?_, ?_⟩ <;> rw [closedShape_euclid_apply]
  · refine closedShape_mem_of_convex (convex_Icc (-1) 1) (fun j ↦ ?_) hκ t
    fin_cases j <;> norm_num [lemniscateSplitLandmarks_def]
  · refine closedShape_mem_of_convex (convex_Icc (-1) 1) (fun j ↦ ?_) hκ t
    fin_cases j <;> norm_num [lemniscateSplitLandmarks_def]

/-! ### 6. Hilbert Space-Filling Curve $\kappa$-Family -/

/-- At initialization stage $Q = 0$, the Hilbert open $\kappa$-shape vanishes identically. -/
theorem openShape_hilbertLandmarks_zero (κ t : ℝ) :
    openShape (4 ^ 0) (hilbertLandmarks 0) κ t = 0 := by
  have hz : hilbertLandmarks 0 = 0 := funext hilbertLandmarks_zero
  rw [hz, openShape_zero_right]

/-- Horizontal coordinate $x_\kappa(t)$ of the stage-$1$ Hilbert open $\kappa$-shape over the four
quadrant-center landmarks $((-1/2, -1/2), (-1/2, 1/2), (1/2, 1/2), (1/2, -1/2))$. -/
theorem openShape_hilbertLandmarks_one_zero (κ t : ℝ) :
    openShape (4 ^ 1) (hilbertLandmarks 1) κ t 0 =
      (-bKappa κ t (1 / 2) - bKappa κ (t - 1) (1 / 2) +
        bKappa κ (t - 2) (1 / 2) + bKappa κ (t - 3) (1 / 2)) /
        (2 * bKappa κ (t - 3 / 2) 2) := by
  rw [openShape_euclid_eq_sum]
  change ∑ j : Fin 4, hilbertLandmarks 1 j 0 *
      (bKappa κ (t - j) (1 / 2) / bKappa κ (t - (((4 : ℕ) : ℝ) - 1) / 2) (((4 : ℕ) : ℝ) / 2)) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [hilbertLandmarks_one_eq, Matrix.cons_val_zero, Matrix.cons_val_succ,
    euclid2_apply_zero, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num]
  ring_nf

/-- Vertical coordinate $y_\kappa(t)$ of the stage-$1$ Hilbert open $\kappa$-shape over the four
quadrant-center landmarks $((-1/2, -1/2), (-1/2, 1/2), (1/2, 1/2), (1/2, -1/2))$. -/
theorem openShape_hilbertLandmarks_one_one (κ t : ℝ) :
    openShape (4 ^ 1) (hilbertLandmarks 1) κ t 1 =
      (-bKappa κ t (1 / 2) + bKappa κ (t - 1) (1 / 2) +
        bKappa κ (t - 2) (1 / 2) - bKappa κ (t - 3) (1 / 2)) /
        (2 * bKappa κ (t - 3 / 2) 2) := by
  rw [openShape_euclid_eq_sum]
  change ∑ j : Fin 4, hilbertLandmarks 1 j 1 *
      (bKappa κ (t - j) (1 / 2) / bKappa κ (t - (((4 : ℕ) : ℝ) - 1) / 2) (((4 : ℕ) : ℝ) / 2)) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [hilbertLandmarks_one_eq, Matrix.cons_val_zero, Matrix.cons_val_succ,
    euclid2_apply_one, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num]
  ring_nf

/-- For every substitution stage $Q \in \mathbb{N}$, $\kappa > 0$, and $t \in \mathbb{R}$, the
$4^Q$-landmark Hilbert open $\kappa$-shape remains confined to the planar square $[-1, 1]^2$. -/
theorem openShape_hilbertLandmarks_mem_box (Q : ℕ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape (4 ^ Q) (hilbertLandmarks Q) κ t 0 ∈ Set.Icc (-1) 1 ∧
      openShape (4 ^ Q) (hilbertLandmarks Q) κ t 1 ∈ Set.Icc (-1) 1 := by
  refine ⟨?_, ?_⟩ <;> rw [openShape_euclid_apply]
  · exact openShape_mem_of_convex (convex_Icc (-1) 1)
      (fun k ↦ (hilbertLandmarks_mem_box Q k).1) hκ t
  · exact openShape_mem_of_convex (convex_Icc (-1) 1)
      (fun k ↦ (hilbertLandmarks_mem_box Q k).2) hκ t

/-! ### 7. 3D Trefoil Knot and Lorenz Forward-Euler $\kappa$-Families -/

/-- Periodicity with period $9$ of the closed 3D trefoil knot $\kappa$-shape. -/
theorem closedShape_trefoilLandmarks_periodic (κ : ℝ) :
    Function.Periodic (closedShape 9 trefoilLandmarks κ) 9 := by
  simpa using closedShape_periodic 9 trefoilLandmarks κ

/-- For every $\kappa > 0$, $t \in \mathbb{R}$, and coordinate axis $i \in \mathrm{Fin}\,3$, the
closed 3D trefoil knot $\kappa$-shape remains inside the unit cube $[0, 1]^3$. -/
theorem closedShape_trefoilLandmarks_mem_unitCube {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (i : Fin 3) :
    closedShape 9 trefoilLandmarks κ t i ∈ Set.Icc 0 1 := by
  rw [closedShape_euclid_apply]
  exact closedShape_mem_of_convex (convex_Icc 0 1) (fun j ↦ trefoilLandmarks_mem_Icc j i) hκ t

/-- For $N \neq 0$ and $\kappa > 0$, every point along the open $\kappa$-shape generated by $N$
forward-Euler steps of the Lorenz system lies in the convex hull of those $N$ Lorenz landmarks. -/
theorem openShape_lorenzEulerLandmarks_mem_convexHull {N : ℕ} [NeZero N] (σ ρ β δ : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (lorenzEulerLandmarks σ ρ β δ r₀ N) κ t ∈
      convexHull ℝ (Set.range (lorenzEulerLandmarks σ ρ β δ r₀ N)) :=
  openShape_mem_convexHull N (lorenzEulerLandmarks σ ρ β δ r₀ N) hκ t

/-- Convex-hull confinement of the $1000$-landmark forward-Euler Lorenz $\kappa$-shape at the
classic chaotic parameters $\sigma = 10$, $\rho = 28$, $\beta = 8 / 3$, step size
$\delta = 1 / 100$, and initial condition $(2.5704, 3.6945, 16.4286)$ for all $\kappa > 0$ and
$t \in \mathbb{R}$. -/
theorem openShape_lorenzEulerLandmarks_classic_mem_convexHull {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape 1000
      (lorenzEulerLandmarks 10 28 (8 / 3) (1 / 100)
        (euclid3 (25704 / 10000) (36945 / 10000) (164286 / 10000)) 1000) κ t ∈
      convexHull ℝ
        (Set.range (lorenzEulerLandmarks 10 28 (8 / 3) (1 / 100)
          (euclid3 (25704 / 10000) (36945 / 10000) (164286 / 10000)) 1000)) :=
  openShape_lorenzEulerLandmarks_mem_convexHull 10 28 (8 / 3) (1 / 100)
    (euclid3 (25704 / 10000) (36945 / 10000) (164286 / 10000)) hκ t

end Papers.arxiv_2106_13709
