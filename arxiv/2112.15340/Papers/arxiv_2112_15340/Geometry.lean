module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paolo Piersanti, Kristen White, Bogdan Dragnea, Roger Temam, "Modelling Virus Contact Mechanics
under Atomic Force Imaging Conditions", arXiv:2112.15340 (v4), https://arxiv.org/abs/2112.15340v4.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Regular Polygon Reference Configuration and Planar Geometry

This module formalizes the geometric preliminaries of the discrete planar virus contact mechanics
model: the undeformed convex regular $n$-gon ($n \ge 3$) with vertices $P_1, \dots, P_n$ ordered
counter-clockwise in $\mathbb{R}^2$, initially resting on the flat rigid substrate $\{y = 0\}$
at the single fixed contact vertex $P_1 = (0, 0)$, together with its edge vectors, interior angles,
deformed configurations under nodal displacements, and the bending normalization constant $C$.

## Main declarations

* `Papers.arxiv_2112_15340.PlanarVec`: Euclidean plane $\mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`).
* `Papers.arxiv_2112_15340.e1`, `Papers.arxiv_2112_15340.e2`: canonical unit basis vectors
  $\vec{e}_1, \vec{e}_2$.
* `Papers.arxiv_2112_15340.cross2D`: planar scalar cross product $u_1 v_2 - u_2 v_1$.
* `Papers.arxiv_2112_15340.regularPolygon`: undeformed regular $n$-gon resting on $\{y = 0\}$ at
  $P_1 = 0$ with edge length $\ell > 0$, built directly from `Polygon.regular`.
* `Papers.arxiv_2112_15340.circumradius`: circumradius $R = \ell / (2 \sin(\pi / n))$ of a
  regular $n$-gon with edge length $\ell$.
* `Papers.arxiv_2112_15340.edgeVec`, `Papers.arxiv_2112_15340.prevEdgeVec`: cyclic directed
  edge vectors $\overrightarrow{P_i P_{i+1}}$ and $\overrightarrow{P_{i-1} P_i}$ (modulo $n$).
* `Papers.arxiv_2112_15340.vertexAngle`, `Papers.arxiv_2112_15340.exactVertexBendingEnergy`:
  interior angle $\alpha_i = \widehat{P_{i-1} P_i P_{i+1}}$ and exact single-vertex bending energy
  $\frac{\kappa}{2} |\alpha_i - \alpha_i'|^2$, together with `sin_vertexAngle_sub_deformed`
  formalizing the cross-product / inner-product identity for $\sin(\alpha_i - \alpha_i')$ and
  `cos_vertexAngle_sign_counterexample` witnessing the sign of $\cos \alpha_i$.
* `Papers.arxiv_2112_15340.vertexPos`: deformed vertex positions $P_i' = P_i + u_i$ with fixed
  base $u_1 = 0$.
* `Papers.arxiv_2112_15340.bendingConst`: bending normalization constant
  $C = \frac{|\overrightarrow{P_i P_{i+1}} \times \overrightarrow{P_{i-1} P_i}|}
  {|\overrightarrow{P_i P_{i+1}}|^2 |\overrightarrow{P_{i-1} P_i}|^2}$.
* `Papers.arxiv_2112_15340.regularPolygon_isPosRegular`,
  `Papers.arxiv_2112_15340.regularPolygon_isStrictlyPosConvex`,
  `Papers.arxiv_2112_15340.regularPolygon_isSimple`,
  `Papers.arxiv_2112_15340.regularPolygon_edgeLength_eq`,
  `Papers.arxiv_2112_15340.regularPolygon_zero`,
  `Papers.arxiv_2112_15340.regularPolygon_y_pos_of_ne_zero`,
  `Papers.arxiv_2112_15340.bendingConst_eq_vertex_formula`,
  `Papers.arxiv_2112_15340.bendingConst_pos`:
  geometric properties of the reference configuration and index-independence of $C$.

## Source correspondence

Formalizes Section 3 and the geometric setup of Section 4 of `arXiv:2112.15340v4`
(`ApplAnMs.tex`, lines 31--68 and 104--165):
* Reference regular $n$-gon lying on $\{y = 0\}$ at the unique contact vertex $P_1 = 0$:
  `Papers.arxiv_2112_15340.regularPolygon`, `Papers.arxiv_2112_15340.regularPolygon_zero`,
  `Papers.arxiv_2112_15340.regularPolygon_y_pos_of_ne_zero`,
  `Papers.arxiv_2112_15340.regularPolygon_isPosRegular`,
  `Papers.arxiv_2112_15340.regularPolygon_isStrictlyPosConvex`,
  `Papers.arxiv_2112_15340.regularPolygon_isSimple`.
* Constant edge length $|\overrightarrow{P_i P_{i+1}}| = \ell$:
  `Papers.arxiv_2112_15340.regularPolygon_edgeLength_eq`,
  `Papers.arxiv_2112_15340.norm_edgeVec_eq`.
* Interior angles $\alpha_i = \widehat{P_{i-1} P_i P_{i+1}}$, exact single-vertex bending energy
  $\frac{\kappa}{2} |\alpha_i - \alpha_i'|^2$, and the trigonometric cross-product identity for
  $\sin(\alpha_i - \alpha_i')$:
  `Papers.arxiv_2112_15340.vertexAngle`,
  `Papers.arxiv_2112_15340.vertexAngle_regularPolygon_eq`,
  `Papers.arxiv_2112_15340.exactVertexBendingEnergy`,
  `Papers.arxiv_2112_15340.sin_vertexAngle_sub_deformed`
  (see `README.md#formalization-notes`, Item 2, and
  `Papers.arxiv_2112_15340.cos_vertexAngle_sign_counterexample`,
  `Papers.arxiv_2112_15340.sin_vertexAngle_sub_sign_counterexample` for the sign of
  $\cos \alpha_i$).
* Deformed vertex positions $\overrightarrow{OP_i'} = \overrightarrow{OP_i} + \vec{u}_i$ and edge
  update $\overrightarrow{P_{i-1}' P_i'} = \overrightarrow{P_{i-1} P_i} + \vec{u}_i -
  \vec{u}_{i-1}$:
  `Papers.arxiv_2112_15340.vertexPos`, `Papers.arxiv_2112_15340.deformedEdgeVec_eq`,
  `Papers.arxiv_2112_15340.deformed_edge_inner_sub_eq`.
* Index-independence of the bending constant $C$:
  `Papers.arxiv_2112_15340.bendingConst`,
  `Papers.arxiv_2112_15340.bendingConst_eq_vertex_formula`,
  `Papers.arxiv_2112_15340.bendingConst_pos`.
-/

public section

open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2112_15340

/-- The Euclidean plane $\mathbb{R}^2$ equipped with the standard inner product. -/
@[nolint defsWithUnderscore]
abbrev PlanarVec : Type := EuclideanSpace ℝ (Fin 2)

/-- First canonical basis vector $\vec{e}_1 = (1, 0)^T \in \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def e1 : PlanarVec := EuclideanSpace.basisFun (Fin 2) ℝ 0

/-- Second canonical basis vector $\vec{e}_2 = (0, 1)^T \in \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def e2 : PlanarVec := EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `e1`. -/
theorem e1_def : e1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := rfl

/-- Definitional unfolding of `e2`. -/
theorem e2_def : e2 = EuclideanSpace.basisFun (Fin 2) ℝ 1 := rfl

@[simp, grind =]
theorem e1_apply (j : Fin 2) : e1 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> simp [e1_def, EuclideanSpace.basisFun_apply]

@[simp, grind =]
theorem e2_apply (j : Fin 2) : e2 j = if j = 1 then 1 else 0 := by
  fin_cases j <;> simp [e2_def, EuclideanSpace.basisFun_apply]

@[simp, grind =]
theorem inner_e1 (v : PlanarVec) : inner ℝ v e1 = v 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

@[simp, grind =]
theorem inner_e2 (v : PlanarVec) : inner ℝ v e2 = v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- The planar scalar cross product (oriented determinant) $u \times v = u_1 v_2 - u_2 v_1$
for vectors $u, v \in \mathbb{R}^2$. -/
@[expose, nolint defsWithUnderscore]
def cross2D (u v : PlanarVec) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `cross2D`. -/
theorem cross2D_def (u v : PlanarVec) : cross2D u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp, grind =]
theorem cross2D_apply (u v : PlanarVec) : cross2D u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- Antisymmetry of the planar scalar cross product: $u \times v = -(v \times u)$. -/
theorem cross2D_swap (u v : PlanarVec) : cross2D u v = -cross2D v u := by
  simp; ring

/-- The planar cross product of a vector with itself vanishes. -/
@[grind =]
theorem cross2D_self (u : PlanarVec) : cross2D u u = 0 := by
  simp; ring

/-- Lagrange's identity in $\mathbb{R}^2$:
$(u \cdot v)^2 + (u \times v)^2 = \|u\|^2 \|v\|^2$. -/
theorem inner_sq_add_cross2D_sq (u v : PlanarVec) :
    (inner ℝ u v) ^ 2 + (cross2D u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, cross2D_def]
  ring

/-- The circumradius $R = \ell / (2 \sin(\pi / n))$ of a regular $n$-gon with edge length
$\ell$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circumradius (n : ℕ) (ℓ : ℝ) : ℝ :=
  ℓ / (2 * Real.sin (Real.pi / n))

/-- Definitional unfolding of `circumradius`. -/
theorem circumradius_def (n : ℕ) (ℓ : ℝ) :
    circumradius n ℓ = ℓ / (2 * Real.sin (Real.pi / n)) := rfl

private lemma sin_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos) hlt

private lemma sin_two_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (2 * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : 2 * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have h2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hn_pos) hlt

/-- The circumradius of a regular $n$-gon ($n \ge 3$) with edge length $\ell > 0$ is positive. -/
theorem circumradius_pos {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < circumradius n ℓ := by
  rw [circumradius_def]
  exact div_pos hℓ (mul_pos two_pos (sin_pi_div_pos hn))

/-- Center $(0, R)$ of the reference regular $n$-gon resting on the line $y = 0$ at the origin. -/
@[expose, nolint defsWithUnderscore]
noncomputable def referenceCenter (n : ℕ) (ℓ : ℝ) : PlanarVec :=
  circumradius n ℓ • e2

/-- Definitional unfolding of `referenceCenter`. -/
theorem referenceCenter_def (n : ℕ) (ℓ : ℝ) :
    referenceCenter n ℓ = circumradius n ℓ • e2 := rfl

@[simp, grind =]
theorem referenceCenter_apply (n : ℕ) (ℓ : ℝ) (j : Fin 2) :
    referenceCenter n ℓ j = if j = 1 then circumradius n ℓ else 0 := by
  fin_cases j <;> simp [referenceCenter_def]

/-- The undeformed reference convex regular $n$-gon with edge length $\ell$, ordered
counter-clockwise from $P_1 = (0, 0)$ (index `0 : Fin n`) so that $P_1$ is the unique vertex
in contact with the rigid flat substrate $\{y = 0\}$. Constructed directly via
`Polygon.regular` with center $(0, R)$, radius $R = \ell / (2 \sin(\pi / n))$, and starting
angle $-\pi / 2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def regularPolygon (n : ℕ) (ℓ : ℝ) : Polygon PlanarVec n :=
  Polygon.regular n (referenceCenter n ℓ) (circumradius n ℓ) (-(Real.pi / 2))

/-- Definitional unfolding of `regularPolygon`. -/
theorem regularPolygon_def (n : ℕ) (ℓ : ℝ) :
    regularPolygon n ℓ =
      Polygon.regular n (referenceCenter n ℓ) (circumradius n ℓ) (-(Real.pi / 2)) := rfl

/-- Explicit coordinate formula for vertex $k$ of the reference regular $n$-gon:
$P_{k+1} = (R \sin(2 \pi k / n),\, R (1 - \cos(2 \pi k / n)))$. -/
theorem regularPolygon_apply_zero (n : ℕ) (ℓ : ℝ) (k : Fin n) :
    regularPolygon n ℓ k 0 = circumradius n ℓ * Real.sin (2 * Real.pi * (k : ℕ) / n) := by
  rw [regularPolygon_def, Polygon.regular_apply]
  simp only [referenceCenter_apply, Fin.isValue, zero_ne_one, ↓reduceIte, zero_add]
  congr 1
  rw [show -(Real.pi / 2) + 2 * Real.pi * (k : ℕ) / n =
      2 * Real.pi * (k : ℕ) / n - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]

/-- Explicit vertical coordinate formula for vertex $k$ of the reference regular $n$-gon:
$y(P_{k+1}) = R (1 - \cos(2 \pi k / n))$. -/
theorem regularPolygon_apply_one (n : ℕ) (ℓ : ℝ) (k : Fin n) :
    regularPolygon n ℓ k 1 = circumradius n ℓ * (1 - Real.cos (2 * Real.pi * (k : ℕ) / n)) := by
  rw [regularPolygon_def, Polygon.regular_apply]
  simp only [referenceCenter_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [show -(Real.pi / 2) + 2 * Real.pi * (k : ℕ) / n =
      2 * Real.pi * (k : ℕ) / n - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  ring

/-- The base vertex $P_1$ (index `0 : Fin n`) of the reference regular $n$-gon lies at the
origin $(0, 0)$. -/
@[simp, grind =]
theorem regularPolygon_zero {n : ℕ} [NeZero n] (ℓ : ℝ) :
    regularPolygon n ℓ 0 = 0 := by
  ext j
  fin_cases j
  · simp [regularPolygon_apply_zero]
  · simp [regularPolygon_apply_one]

/-- Every vertex of the reference regular $n$-gon ($n \ge 3$, $\ell > 0$) has nonnegative
height $y(P_i) \ge 0$ above the substrate. -/
theorem regularPolygon_y_nonneg {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : Fin n) :
    0 ≤ regularPolygon n ℓ k 1 := by
  rw [regularPolygon_apply_one]
  exact mul_nonneg (circumradius_pos hn hℓ).le (sub_nonneg.mpr (Real.cos_le_one _))

/-- Every vertex $P_i$ with $i \ne P_1$ (`k.val ≠ 0`) of the reference regular $n$-gon
($n \ge 3$, $\ell > 0$) lies strictly above the substrate $\{y = 0\}$, so $P_1$ is the unique
initial contact vertex. -/
theorem regularPolygon_y_pos_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {k : Fin n} (hk : k.val ≠ 0) :
    0 < regularPolygon n ℓ k 1 := by
  rw [regularPolygon_apply_one]
  refine mul_pos (circumradius_pos hn hℓ) (sub_pos.mpr ?_)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℕ) := by
    have : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk
    exact_mod_cast this
  have hk_lt : ((k : ℕ) : ℝ) < n := by exact_mod_cast k.isLt
  have hθ_pos : 0 < 2 * Real.pi * (k : ℕ) / n := by positivity
  have hθ_lt : 2 * Real.pi * (k : ℕ) / n < 2 * Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  by_contra hge
  push Not at hge
  have hcos : Real.cos (2 * Real.pi * (k : ℕ) / n) = 1 :=
    le_antisymm (Real.cos_le_one _) hge
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨m, hm⟩
  have hpos_m : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
  have hlt_m : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hpos_m
  have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt_m
  omega

/-- The reference regular $n$-gon ($n \ge 3$, $\ell > 0$) is positively oriented regular. -/
theorem regularPolygon_isPosRegular {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (regularPolygon n ℓ).IsPosRegular EuclideanGeometry.stdPlaneOrientation :=
  Polygon.isPosRegular_regular n _ (circumradius_pos hn hℓ).le _

/-- The reference regular $n$-gon ($n \ge 3$, $\ell > 0$) is strictly positively convex. -/
theorem regularPolygon_isStrictlyPosConvex {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (regularPolygon n ℓ).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
  Polygon.isStrictlyPosConvex_regular hn _ (circumradius_pos hn hℓ) _

/-- The reference regular $n$-gon ($n \ge 3$, $\ell > 0$) is a simple (non-self-intersecting)
closed polygon. -/
theorem regularPolygon_isSimple {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (regularPolygon n ℓ).IsSimple ℝ :=
  Polygon.isSimple_regular hn _ (circumradius_pos hn hℓ) _

/-- Every edge of the reference regular $n$-gon ($n \ge 3$, $\ell > 0$) has exact length $\ell$. -/
theorem regularPolygon_edgeLength_eq {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : Fin n) :
    (regularPolygon n ℓ).edgeLength k = ℓ := by
  rw [regularPolygon_def, Polygon.edgeLength_regular (by omega) _ (circumradius_pos hn hℓ).le,
    circumradius_def]
  have hsin : Real.sin (Real.pi / n) ≠ 0 := (sin_pi_div_pos hn).ne'
  field_simp [hsin]

/-- Cyclic next vertex index $i + 1 \pmod n$ on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def nextIdx {n : ℕ} (i : Fin n) : Fin n := finRotate n i

/-- Cyclic previous vertex index $i - 1 \pmod n$ on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def prevIdx {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

/-- Definitional unfolding of `nextIdx`. -/
theorem nextIdx_def {n : ℕ} (i : Fin n) : nextIdx i = finRotate n i := rfl

/-- Definitional unfolding of `prevIdx`. -/
theorem prevIdx_def {n : ℕ} (i : Fin n) : prevIdx i = (finRotate n).symm i := rfl

@[simp, grind =]
theorem nextIdx_prevIdx {n : ℕ} (i : Fin n) : nextIdx (prevIdx i) = i :=
  (finRotate n).apply_symm_apply i

@[simp, grind =]
theorem prevIdx_nextIdx {n : ℕ} (i : Fin n) : prevIdx (nextIdx i) = i :=
  (finRotate n).symm_apply_apply i

/-- Directed edge vector $\overrightarrow{P_i P_{i+1}} = P_{i+1} - P_i$ of a planar $n$-gon. -/
@[expose, nolint defsWithUnderscore]
def edgeVec {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) : PlanarVec :=
  poly (nextIdx i) - poly i

/-- Preceding directed edge vector $\overrightarrow{P_{i-1} P_i} = P_i - P_{i-1}$. -/
@[expose, nolint defsWithUnderscore]
def prevEdgeVec {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) : PlanarVec :=
  edgeVec poly (prevIdx i)

/-- Definitional unfolding of `edgeVec`. -/
theorem edgeVec_def {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) :
     edgeVec poly i = poly (nextIdx i) - poly i := rfl

/-- Definitional unfolding of `prevEdgeVec`. -/
theorem prevEdgeVec_def {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) :
    prevEdgeVec poly i = edgeVec poly (prevIdx i) := rfl

@[simp, grind =]
theorem prevEdgeVec_eq {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) :
    prevEdgeVec poly i = poly i - poly (prevIdx i) := by
  simp [prevEdgeVec_def, edgeVec_def]

/-- `edgeVec` agrees with `Polygon.edgeVec`. -/
theorem edgeVec_eq_polygon_edgeVec {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) :
    edgeVec poly i = poly.edgeVec i := rfl

/-- Every directed edge vector of the reference regular $n$-gon ($n \ge 3$, $\ell > 0$) has
Euclidean norm $\ell$. -/
theorem norm_edgeVec_eq {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin n) :
    ‖edgeVec (regularPolygon n ℓ) i‖ = ℓ := by
  rw [edgeVec_eq_polygon_edgeVec, ← Polygon.edgeLength_eq_norm_edgeVec,
    regularPolygon_edgeLength_eq hn hℓ i]

/-- Every preceding directed edge vector of the reference regular $n$-gon ($n \ge 3$, $\ell > 0$)
has Euclidean norm $\ell$. -/
theorem norm_prevEdgeVec_eq {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin n) :
    ‖prevEdgeVec (regularPolygon n ℓ) i‖ = ℓ :=
  norm_edgeVec_eq hn hℓ (prevIdx i)

private lemma regularPolygon_next_angle {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Real.sin (2 * Real.pi * ((nextIdx i : Fin n) : ℕ) / n) =
      Real.sin (2 * Real.pi * (i : ℕ) / n + 2 * Real.pi / n) ∧
    Real.cos (2 * Real.pi * ((nextIdx i : Fin n) : ℕ) / n) =
      Real.cos (2 * Real.pi * (i : ℕ) / n + 2 * Real.pi / n) := by
  rw [nextIdx_def, Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hin : (n : ℝ) = (i : ℕ) + 1 := by exact_mod_cast h.symm
    have h2pi : 2 * Real.pi * (i : ℕ) / n + 2 * Real.pi / n = 2 * Real.pi := by
      rw [hin]; field_simp [hn0]
    rw [Nat.cast_zero, mul_zero, zero_div, h2pi, Real.sin_zero, Real.sin_two_pi,
      Real.cos_zero, Real.cos_two_pi]
    exact ⟨rfl, rfl⟩
  · rw [Nat.cast_add, Nat.cast_one]
    have hEq : 2 * Real.pi * ((i : ℕ) + 1 : ℝ) / n =
        2 * Real.pi * (i : ℕ) / n + 2 * Real.pi / n := by ring
    rw [hEq]
    exact ⟨rfl, rfl⟩

/-- Explicit polar components of the directed edge vector $\overrightarrow{P_i P_{i+1}}$ of
the reference regular $n$-gon:
$\overrightarrow{P_i P_{i+1}} =
\ell (\cos(\frac{2\pi i + \pi}{n}),\, \sin(\frac{2\pi i + \pi}{n}))$. -/
theorem edgeVec_regularPolygon_coords {n : ℕ} (hn : 3 ≤ n) (ℓ : ℝ) (i : Fin n) :
    edgeVec (regularPolygon n ℓ) i 0 =
      ℓ * Real.cos (2 * Real.pi * (i : ℕ) / n + Real.pi / n) ∧
    edgeVec (regularPolygon n ℓ) i 1 =
      ℓ * Real.sin (2 * Real.pi * (i : ℕ) / n + Real.pi / n) := by
  have hsin_ne : Real.sin (Real.pi / n) ≠ 0 := (sin_pi_div_pos hn).ne'
  obtain ⟨hsin_next, hcos_next⟩ := regularPolygon_next_angle hn i
  set α : ℝ := 2 * Real.pi * (i : ℕ) / n
  set δ : ℝ := Real.pi / n
  have h2δ : 2 * Real.pi / (n : ℝ) = 2 * δ := by dsimp [δ]; ring
  have hsin_diff : Real.sin (α + 2 * δ) - Real.sin α = 2 * Real.sin δ * Real.cos (α + δ) := by
    have := Real.sin_sub_sin (α + 2 * δ) α
    have h1 : (α + 2 * δ - α) / 2 = δ := by ring
    have h2 : (α + 2 * δ + α) / 2 = α + δ := by ring
    rw [h1, h2] at this
    linarith
  have hcos_diff : Real.cos α - Real.cos (α + 2 * δ) = 2 * Real.sin δ * Real.sin (α + δ) := by
    have := Real.cos_sub_cos α (α + 2 * δ)
    have h1 : (α + (α + 2 * δ)) / 2 = α + δ := by ring
    have h2 : (α - (α + 2 * δ)) / 2 = -δ := by ring
    rw [h1, h2, Real.sin_neg] at this
    linarith
  have hcancel : ∀ x : ℝ, ℓ / (2 * Real.sin δ) * (2 * Real.sin δ * x) = ℓ * x := fun x ↦ by
    have h2s : 2 * Real.sin δ ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
    rw [← mul_assoc, div_mul_cancel₀ ℓ h2s]
  constructor
  · simp only [edgeVec_def, PiLp.sub_apply, regularPolygon_apply_zero, hsin_next, h2δ]
    rw [← mul_sub, hsin_diff, circumradius_def]
    exact hcancel (Real.cos (α + δ))
  · simp only [edgeVec_def, PiLp.sub_apply, regularPolygon_apply_one, hcos_next, h2δ]
    have hrew : circumradius n ℓ * (1 - Real.cos (α + 2 * δ)) -
        circumradius n ℓ * (1 - Real.cos α) =
        circumradius n ℓ * (Real.cos α - Real.cos (α + 2 * δ)) := by ring
    rw [hrew, hcos_diff, circumradius_def]
    exact hcancel (Real.sin (α + δ))

/-- The planar cross product of two consecutive edges of the reference regular $n$-gon is
independent of the vertex index $i$:
$\overrightarrow{P_i P_{i+1}} \times \overrightarrow{P_{i-1} P_i} = -\ell^2 \sin(2 \pi / n)$. -/
theorem cross2D_edgeVec_prevEdgeVec {n : ℕ} (hn : 3 ≤ n) (ℓ : ℝ) (i : Fin n) :
    cross2D (edgeVec (regularPolygon n ℓ) i) (prevEdgeVec (regularPolygon n ℓ) i) =
      -(ℓ ^ 2 * Real.sin (2 * Real.pi / n)) := by
  have hcur := edgeVec_regularPolygon_coords hn ℓ i
  have hprev := edgeVec_regularPolygon_coords hn ℓ (prevIdx i)
  have hprev_eq : prevEdgeVec (regularPolygon n ℓ) i = edgeVec (regularPolygon n ℓ) (prevIdx i) :=
    rfl
  rw [hprev_eq, cross2D_def, hcur.1, hcur.2, hprev.1, hprev.2]
  have hnext_prev : nextIdx (prevIdx i) = i := nextIdx_prevIdx i
  obtain ⟨hsin_np, hcos_np⟩ := regularPolygon_next_angle hn (prevIdx i)
  rw [hnext_prev] at hsin_np hcos_np
  set α : ℝ := 2 * Real.pi * ((prevIdx i : Fin n) : ℕ) / n
  set δ : ℝ := 2 * Real.pi / n
  set ε : ℝ := Real.pi / n
  set θ₁ : ℝ := 2 * Real.pi * (i : ℕ) / n + ε
  set θ₀ : ℝ := α + ε
  have hshift_cos : Real.cos θ₁ = Real.cos (θ₀ + δ) := by
    have h1 : Real.cos θ₁ = Real.cos (α + δ) * Real.cos ε - Real.sin (α + δ) * Real.sin ε := by
      rw [show θ₁ = 2 * Real.pi * (i : ℕ) / n + ε from rfl, Real.cos_add, hcos_np, hsin_np]
    rw [h1, ← Real.cos_add, show α + δ + ε = θ₀ + δ by dsimp [θ₀]; ring]
  have hshift_sin : Real.sin θ₁ = Real.sin (θ₀ + δ) := by
    have h1 : Real.sin θ₁ = Real.sin (α + δ) * Real.cos ε + Real.cos (α + δ) * Real.sin ε := by
      rw [show θ₁ = 2 * Real.pi * (i : ℕ) / n + ε from rfl, Real.sin_add, hcos_np, hsin_np]
    rw [h1, ← Real.sin_add, show α + δ + ε = θ₀ + δ by dsimp [θ₀]; ring]
  have hdiff_sin : Real.sin (θ₀ - θ₁) = -Real.sin δ := by
    rw [Real.sin_sub, hshift_cos, hshift_sin, Real.cos_add θ₀ δ, Real.sin_add θ₀ δ]
    linear_combination -Real.sin δ * Real.sin_sq_add_cos_sq θ₀
  have hcross :
      ℓ * Real.cos θ₁ * (ℓ * Real.sin θ₀) - ℓ * Real.sin θ₁ * (ℓ * Real.cos θ₀) =
        ℓ ^ 2 * Real.sin (θ₀ - θ₁) := by
    rw [Real.sin_sub]; ring
  rw [hcross, hdiff_sin]
  ring

/-- The inner product of two consecutive directed edges of the reference regular $n$-gon is
independent of the vertex index $i$:
$\overrightarrow{P_{i-1} P_i} \cdot \overrightarrow{P_i P_{i+1}} = \ell^2 \cos(2 \pi / n)$. -/
theorem inner_prevEdgeVec_edgeVec {n : ℕ} (hn : 3 ≤ n) (ℓ : ℝ) (i : Fin n) :
    inner ℝ (prevEdgeVec (regularPolygon n ℓ) i) (edgeVec (regularPolygon n ℓ) i) =
      ℓ ^ 2 * Real.cos (2 * Real.pi / n) := by
  have hcur := edgeVec_regularPolygon_coords hn ℓ i
  have hprev := edgeVec_regularPolygon_coords hn ℓ (prevIdx i)
  have hprev_eq : prevEdgeVec (regularPolygon n ℓ) i = edgeVec (regularPolygon n ℓ) (prevIdx i) :=
    rfl
  rw [hprev_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, hcur.1, hcur.2, hprev.1, hprev.2]
  have hnext_prev : nextIdx (prevIdx i) = i := nextIdx_prevIdx i
  obtain ⟨hsin_np, hcos_np⟩ := regularPolygon_next_angle hn (prevIdx i)
  rw [hnext_prev] at hsin_np hcos_np
  set α : ℝ := 2 * Real.pi * ((prevIdx i : Fin n) : ℕ) / n
  set δ : ℝ := 2 * Real.pi / n
  set ε : ℝ := Real.pi / n
  set θ₁ : ℝ := 2 * Real.pi * (i : ℕ) / n + ε
  set θ₀ : ℝ := α + ε
  have hshift_cos : Real.cos θ₁ = Real.cos (θ₀ + δ) := by
    have h1 : Real.cos θ₁ = Real.cos (α + δ) * Real.cos ε - Real.sin (α + δ) * Real.sin ε := by
      rw [show θ₁ = 2 * Real.pi * (i : ℕ) / n + ε from rfl, Real.cos_add, hcos_np, hsin_np]
    rw [h1, ← Real.cos_add, show α + δ + ε = θ₀ + δ by dsimp [θ₀]; ring]
  have hshift_sin : Real.sin θ₁ = Real.sin (θ₀ + δ) := by
    have h1 : Real.sin θ₁ = Real.sin (α + δ) * Real.cos ε + Real.cos (α + δ) * Real.sin ε := by
      rw [show θ₁ = 2 * Real.pi * (i : ℕ) / n + ε from rfl, Real.sin_add, hcos_np, hsin_np]
    rw [h1, ← Real.sin_add, show α + δ + ε = θ₀ + δ by dsimp [θ₀]; ring]
  have hdiff_cos : Real.cos (θ₁ - θ₀) = Real.cos δ := by
    rw [Real.cos_sub, hshift_cos, hshift_sin, Real.cos_add θ₀ δ, Real.sin_add θ₀ δ]
    linear_combination Real.cos δ * Real.sin_sq_add_cos_sq θ₀
  have hprod :
      ℓ * Real.cos θ₁ * (ℓ * Real.cos θ₀) + ℓ * Real.sin θ₁ * (ℓ * Real.sin θ₀) =
        ℓ ^ 2 * Real.cos (θ₁ - θ₀) := by
    rw [Real.cos_sub]; ring
  rw [hprod, hdiff_cos]

/-- The absolute value of the cross product of consecutive edges is
$|\overrightarrow{P_i P_{i+1}} \times \overrightarrow{P_{i-1} P_i}| = \ell^2 \sin(2 \pi / n)$,
independent of the vertex index $i$. -/
theorem abs_cross2D_edgeVec_prevEdgeVec {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin n) :
    |cross2D (edgeVec (regularPolygon n ℓ) i) (prevEdgeVec (regularPolygon n ℓ) i)| =
      ℓ ^ 2 * Real.sin (2 * Real.pi / n) := by
  rw [cross2D_edgeVec_prevEdgeVec hn ℓ i, abs_neg,
    abs_of_pos (mul_pos (sq_pos_of_pos hℓ) (sin_two_pi_div_pos hn))]

/-- The bending normalization constant
$C = \frac{\sin(2 \pi / n)}{\ell^2} =
\frac{|\overrightarrow{P_i P_{i+1}} \times \overrightarrow{P_{i-1} P_i}|}
{|\overrightarrow{P_i P_{i+1}}|^2 |\overrightarrow{P_{i-1} P_i}|^2}$
for a regular $n$-gon with edge length $\ell$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bendingConst (n : ℕ) (ℓ : ℝ) : ℝ :=
  Real.sin (2 * Real.pi / n) / ℓ ^ 2

/-- Definitional unfolding of `bendingConst`. -/
theorem bendingConst_def (n : ℕ) (ℓ : ℝ) :
    bendingConst n ℓ = Real.sin (2 * Real.pi / n) / ℓ ^ 2 := rfl

/-- The bending constant $C$ is positive for $n \ge 3$ and $\ell > 0$. -/
theorem bendingConst_pos {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < bendingConst n ℓ :=
  div_pos (sin_two_pi_div_pos hn) (sq_pos_of_pos hℓ)

/-- Index-independence of the paper's bending constant formula: for every vertex
$i \in \mathrm{Fin}\,n$ of the reference regular $n$-gon ($n \ge 3$, $\ell > 0$),
$\frac{|\overrightarrow{P_i P_{i+1}} \times \overrightarrow{P_{i-1} P_i}|}
{|\overrightarrow{P_i P_{i+1}}|^2 |\overrightarrow{P_{i-1} P_i}|^2} = C$. -/
theorem bendingConst_eq_vertex_formula {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin n) :
    |cross2D (edgeVec (regularPolygon n ℓ) i) (prevEdgeVec (regularPolygon n ℓ) i)| /
      (‖edgeVec (regularPolygon n ℓ) i‖ ^ 2 * ‖prevEdgeVec (regularPolygon n ℓ) i‖ ^ 2) =
      bendingConst n ℓ := by
  rw [abs_cross2D_edgeVec_prevEdgeVec hn hℓ i, norm_edgeVec_eq hn hℓ i,
    norm_prevEdgeVec_eq hn hℓ i, bendingConst_def]
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓne]

/-- Unoriented Euclidean angle $\alpha_i = \widehat{P_{i-1} P_i P_{i+1}} \in [0, \pi]$ at vertex
$i$ of a planar $n$-gon. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vertexAngle {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) : ℝ :=
  ∠ (poly (prevIdx i)) (poly i) (poly (nextIdx i))

/-- Definitional unfolding of `vertexAngle`. -/
theorem vertexAngle_def {n : ℕ} (poly : Polygon PlanarVec n) (i : Fin n) :
    vertexAngle poly i = ∠ (poly (prevIdx i)) (poly i) (poly (nextIdx i)) := rfl

/-- Sine of `vertexAngle` in terms of the planar cross product of consecutive directed edges:
$\sin \alpha_i = \frac{|\overrightarrow{P_i P_{i+1}} \times \overrightarrow{P_{i-1} P_i}|}
{\|\overrightarrow{P_i P_{i+1}}\| \|\overrightarrow{P_{i-1} P_i}\|}$. -/
theorem sin_vertexAngle {n : ℕ} {poly : Polygon PlanarVec n} {i : Fin n}
    (hprev : prevEdgeVec poly i ≠ 0) (hcur : edgeVec poly i ≠ 0) :
    Real.sin (vertexAngle poly i) =
      |cross2D (edgeVec poly i) (prevEdgeVec poly i)| /
        (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖) := by
  rw [vertexAngle_def, EuclideanGeometry.angle]
  set A := poly (prevIdx i)
  set B := poly i
  set C := poly (nextIdx i)
  have hBA : B - A = prevEdgeVec poly i := (prevEdgeVec_eq poly i).symm
  have hCB : C - B = edgeVec poly i := rfl
  have hAB : A - B ≠ 0 := fun h ↦ hprev (by rw [← hBA, ← neg_sub, h, neg_zero])
  have hCB_ne : C - B ≠ 0 := by rwa [hCB]
  rw [vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.sin_angle hAB hCB_ne]
  have hlag := inner_sq_add_cross2D_sq (C - B) (A - B)
  have hsq : inner ℝ (A - B) (A - B) * inner ℝ (C - B) (C - B) -
      inner ℝ (A - B) (C - B) * inner ℝ (A - B) (C - B) = (cross2D (C - B) (A - B)) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (C - B) (A - B)]
    nlinarith [hlag]
  have hcross_neg : |cross2D (C - B) (A - B)| = |cross2D (C - B) (B - A)| := by
    have hneg : cross2D (C - B) (A - B) = -cross2D (C - B) (B - A) := by simp; ring
    rw [hneg, abs_neg]
  rw [hsq, Real.sqrt_sq_eq_abs, hcross_neg, norm_sub_rev A B, mul_comm ‖B - A‖ ‖C - B‖, hBA, hCB]

/-- Cosine of `vertexAngle` in terms of the inner product of consecutive directed edges:
$\cos \alpha_i = -\frac{\overrightarrow{P_{i-1} P_i} \cdot \overrightarrow{P_i P_{i+1}}}
{\|\overrightarrow{P_i P_{i+1}}\| \|\overrightarrow{P_{i-1} P_i}\|}$ (since the two interior rays
meeting at $P_i$ are $\overrightarrow{P_i P_{i-1}} = -\overrightarrow{P_{i-1} P_i}$ and
$\overrightarrow{P_i P_{i+1}}$). -/
theorem cos_vertexAngle {n : ℕ} {poly : Polygon PlanarVec n} {i : Fin n}
    (hprev : prevEdgeVec poly i ≠ 0) (hcur : edgeVec poly i ≠ 0) :
    Real.cos (vertexAngle poly i) =
      -(inner ℝ (prevEdgeVec poly i) (edgeVec poly i) /
        (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖)) := by
  have hdenom : ‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hcur) (norm_ne_zero_iff.mpr hprev)
  have hsub : poly (prevIdx i) - poly i = -prevEdgeVec poly i := by simp [prevEdgeVec_eq]
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (poly (prevIdx i) - poly i) (poly (nextIdx i) - poly i)
  rw [vertexAngle_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  apply mul_right_cancel₀ hdenom
  calc Real.cos (InnerProductGeometry.angle (poly (prevIdx i) - poly i)
          (poly (nextIdx i) - poly i)) * (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖)
      = Real.cos (InnerProductGeometry.angle (poly (prevIdx i) - poly i)
          (poly (nextIdx i) - poly i)) *
          (‖poly (prevIdx i) - poly i‖ * ‖poly (nextIdx i) - poly i‖) := by
        rw [hsub, norm_neg, show poly (nextIdx i) - poly i = edgeVec poly i from rfl,
          mul_comm ‖prevEdgeVec poly i‖ ‖edgeVec poly i‖]
    _ = inner ℝ (poly (prevIdx i) - poly i) (poly (nextIdx i) - poly i) := hcos
    _ = -(inner ℝ (prevEdgeVec poly i) (edgeVec poly i)) := by
        rw [hsub, show poly (nextIdx i) - poly i = edgeVec poly i from rfl, inner_neg_left]
    _ = -(inner ℝ (prevEdgeVec poly i) (edgeVec poly i) /
          (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖)) *
          (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖) := by
        rw [neg_mul, div_mul_cancel₀ _ hdenom]

/-- Every interior vertex angle of the reference regular $n$-gon ($n \ge 3$, $\ell > 0$) equals
$\pi - \frac{2 \pi}{n}$. -/
theorem vertexAngle_regularPolygon_eq {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin n) :
    vertexAngle (regularPolygon n ℓ) i = Real.pi - 2 * Real.pi / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ_mem : Real.pi - 2 * Real.pi / n ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have hdiv : 2 * Real.pi / n ≤ Real.pi := by
        rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
      linarith
    · have hpos : 0 < 2 * Real.pi / n := by positivity
      linarith
  have hang_mem : vertexAngle (regularPolygon n ℓ) i ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hprev_ne : prevEdgeVec (regularPolygon n ℓ) i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_prevEdgeVec_eq hn hℓ i]; exact hℓ.ne')
  have hcur_ne : edgeVec (regularPolygon n ℓ) i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_edgeVec_eq hn hℓ i]; exact hℓ.ne')
  apply Real.injOn_cos hang_mem hθ_mem
  rw [cos_vertexAngle hprev_ne hcur_ne, inner_prevEdgeVec_edgeVec hn ℓ i,
    norm_edgeVec_eq hn hℓ i, norm_prevEdgeVec_eq hn hℓ i, Real.cos_pi_sub]
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓne]

/-- Extension of a free-vertex displacement family `u : Fin (n - 1) → PlanarVec` (corresponding to
vertices $P_2, \dots, P_n$) to all $n$ vertices by fixing $\vec{u}_1 = (0, 0)^T$ at index `0`. -/
@[expose, nolint defsWithUnderscore]
def fullDisp {n : ℕ} (u : Fin (n - 1) → PlanarVec) (i : Fin n) : PlanarVec :=
  if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `fullDisp`. -/
theorem fullDisp_def {n : ℕ} (u : Fin (n - 1) → PlanarVec) (i : Fin n) :
    fullDisp u i = if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem fullDisp_zero {n : ℕ} [NeZero n] (u : Fin (n - 1) → PlanarVec) :
    fullDisp u 0 = 0 := by
  simp [fullDisp_def]

@[simp, grind =]
theorem fullDisp_succ {m : ℕ} (u : Fin m → PlanarVec) (j : Fin m) :
    fullDisp (n := m + 1) u j.succ = u j := by
  simp [fullDisp_def]

/-- Deformed vertex positions $P_i' = P_i + \vec{u}_i$ (with $P_1' = P_1$). -/
@[expose, nolint defsWithUnderscore]
def vertexPos {n : ℕ} (poly : Polygon PlanarVec n) (u : Fin (n - 1) → PlanarVec) :
    Polygon PlanarVec n :=
  ⟨fun i ↦ poly i + fullDisp u i⟩

/-- Definitional unfolding of `vertexPos`. -/
theorem vertexPos_def {n : ℕ} (poly : Polygon PlanarVec n) (u : Fin (n - 1) → PlanarVec) :
    vertexPos poly u = ⟨fun i ↦ poly i + fullDisp u i⟩ := rfl

@[simp, grind =]
theorem vertexPos_apply {n : ℕ} (poly : Polygon PlanarVec n) (u : Fin (n - 1) → PlanarVec)
    (i : Fin n) :
    vertexPos poly u i = poly i + fullDisp u i := rfl

/-- The fixed base vertex $P_1' = P_1$ undergoes zero displacement. -/
@[grind =]
theorem vertexPos_zero {n : ℕ} [NeZero n] (poly : Polygon PlanarVec n)
    (u : Fin (n - 1) → PlanarVec) :
    vertexPos poly u 0 = poly 0 := by
  simp [vertexPos_apply]

/-- Exact non-linearized single-vertex bending energy $\frac{\kappa}{2} |\alpha_i - \alpha_i'|^2$
at vertex $i \in \mathrm{Fin}\,n$ (Section 4, `ApplAnMs.tex` line 110). -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactVertexBendingEnergy {n : ℕ} (poly : Polygon PlanarVec n)
    (κ : ℝ) (u : Fin (n - 1) → PlanarVec) (i : Fin n) : ℝ :=
  (κ / 2) * |vertexAngle poly i - vertexAngle (vertexPos poly u) i| ^ 2

/-- Definitional unfolding of `exactVertexBendingEnergy`. -/
theorem exactVertexBendingEnergy_def {n : ℕ} (poly : Polygon PlanarVec n)
    (κ : ℝ) (u : Fin (n - 1) → PlanarVec) (i : Fin n) :
    exactVertexBendingEnergy poly κ u i =
      (κ / 2) * |vertexAngle poly i - vertexAngle (vertexPos poly u) i| ^ 2 := rfl

/-- Exact trigonometric identity for $\sin(\alpha_i - \alpha_i')$ in terms of cross products and
inner products of consecutive directed edges (cf. Section 4, `ApplAnMs.tex` lines 122--126, with
the sign of $\cos \alpha_i = -\frac{\overrightarrow{P_{i-1} P_i} \cdot \overrightarrow{P_i P_{i+1}}}
{|\overrightarrow{P_i P_{i+1}}| |\overrightarrow{P_{i-1} P_i}|}$ accounted for explicitly). -/
theorem sin_vertexAngle_sub_deformed {n : ℕ} {poly : Polygon PlanarVec n}
    {u : Fin (n - 1) → PlanarVec} {i : Fin n}
    (hprev : prevEdgeVec poly i ≠ 0) (hcur : edgeVec poly i ≠ 0)
    (hprev' : prevEdgeVec (vertexPos poly u) i ≠ 0)
    (hcur' : edgeVec (vertexPos poly u) i ≠ 0) :
    Real.sin (vertexAngle poly i - vertexAngle (vertexPos poly u) i) =
      -(|cross2D (edgeVec poly i) (prevEdgeVec poly i)| /
          (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖) *
        (inner ℝ (prevEdgeVec (vertexPos poly u) i) (edgeVec (vertexPos poly u) i) /
          (‖edgeVec (vertexPos poly u) i‖ * ‖prevEdgeVec (vertexPos poly u) i‖)) -
        (inner ℝ (prevEdgeVec poly i) (edgeVec poly i) /
          (‖edgeVec poly i‖ * ‖prevEdgeVec poly i‖)) *
        (|cross2D (edgeVec (vertexPos poly u) i) (prevEdgeVec (vertexPos poly u) i)| /
          (‖edgeVec (vertexPos poly u) i‖ * ‖prevEdgeVec (vertexPos poly u) i‖))) := by
  rw [Real.sin_sub, sin_vertexAngle hprev hcur, sin_vertexAngle hprev' hcur',
    cos_vertexAngle hprev hcur, cos_vertexAngle hprev' hcur']
  ring

/-- Algebraic edge-vector displacement identity:
$\overrightarrow{P_{i-1}' P_i'} = \overrightarrow{P_{i-1} P_i} + \vec{u}_i - \vec{u}_{i-1}$. -/
theorem deformedEdgeVec_eq {n : ℕ} (poly : Polygon PlanarVec n) (u : Fin (n - 1) → PlanarVec)
    (i : Fin n) :
    prevEdgeVec (vertexPos poly u) i =
      prevEdgeVec poly i + (fullDisp u i - fullDisp u (prevIdx i)) := by
  simp only [prevEdgeVec_eq, vertexPos_apply]
  abel

/-- First-order linearization identity for the dot product of consecutive deformed edges:
$\overrightarrow{P_{i-1}' P_i'} \cdot \overrightarrow{P_i' P_{i+1}'} -
\overrightarrow{P_{i-1} P_i} \cdot \overrightarrow{P_i P_{i+1}} =
(\overrightarrow{P_{i-1} P_i} \cdot \vec{u}_{i+1} +
(\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i}) \cdot \vec{u}_i -
\overrightarrow{P_i P_{i+1}} \cdot \vec{u}_{i-1}) +
(\vec{u}_i - \vec{u}_{i-1}) \cdot (\vec{u}_{i+1} - \vec{u}_i)$. -/
theorem deformed_edge_inner_sub_eq {n : ℕ} (poly : Polygon PlanarVec n)
    (u : Fin (n - 1) → PlanarVec) (i : Fin n) :
    inner ℝ (prevEdgeVec (vertexPos poly u) i) (edgeVec (vertexPos poly u) i) -
        inner ℝ (prevEdgeVec poly i) (edgeVec poly i) =
      (inner ℝ (prevEdgeVec poly i) (fullDisp u (nextIdx i)) +
        inner ℝ (edgeVec poly i - prevEdgeVec poly i) (fullDisp u i) -
        inner ℝ (edgeVec poly i) (fullDisp u (prevIdx i))) +
      inner ℝ (fullDisp u i - fullDisp u (prevIdx i))
        (fullDisp u (nextIdx i) - fullDisp u i) := by
  have hprev : prevEdgeVec (vertexPos poly u) i =
      prevEdgeVec poly i + (fullDisp u i - fullDisp u (prevIdx i)) :=
    deformedEdgeVec_eq poly u i
  have hcur : edgeVec (vertexPos poly u) i =
      edgeVec poly i + (fullDisp u (nextIdx i) - fullDisp u i) := by
    simp only [edgeVec_def, vertexPos_apply]; abel
  rw [hprev, hcur, inner_add_left, inner_add_right, inner_add_right, inner_sub_right,
    inner_sub_left, inner_sub_left, inner_sub_left,
    real_inner_comm (edgeVec poly i) (fullDisp u i),
    real_inner_comm (edgeVec poly i) (fullDisp u (prevIdx i))]
  ring

/-- Counterexample witnessing the sign convention on $\cos \alpha_i$ in Section 4 (`ApplAnMs.tex`,
lines 122--126): on the unit regular triangle ($n = 3$, $\ell = 1$) at vertex $P_1$ (`0 : Fin 3`),
$\cos \alpha_1 = \cos(\pi / 3) = 1 / 2$, whereas the unnegated directed-edge quotient
$\frac{\overrightarrow{P_3 P_1} \cdot \overrightarrow{P_1 P_2}}
{\|\overrightarrow{P_1 P_2}\| \|\overrightarrow{P_3 P_1}\|}$ equals $-1 / 2 \ne \cos \alpha_1$. -/
theorem cos_vertexAngle_sign_counterexample :
    Real.cos (vertexAngle (regularPolygon 3 1) 0) ≠
      inner ℝ (prevEdgeVec (regularPolygon 3 1) 0) (edgeVec (regularPolygon 3 1) 0) /
        (‖edgeVec (regularPolygon 3 1) 0‖ * ‖prevEdgeVec (regularPolygon 3 1) 0‖) := by
  have hprev_ne : prevEdgeVec (regularPolygon 3 1) 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_prevEdgeVec_eq (by omega) one_pos 0]; exact one_ne_zero)
  have hcur_ne : edgeVec (regularPolygon 3 1) 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_edgeVec_eq (by omega) one_pos 0]; exact one_ne_zero)
  rw [cos_vertexAngle hprev_ne hcur_ne, inner_prevEdgeVec_edgeVec (by omega) 1 0,
    norm_edgeVec_eq (by omega) one_pos 0, norm_prevEdgeVec_eq (by omega) one_pos 0]
  have hcos : Real.cos (2 * Real.pi / (3 : ℕ)) = -(1 / 2) := by
    rw [show (2 * Real.pi / (3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hcos]
  norm_num

/-- Direct counterexample to the unnegated right-hand side of `ApplAnMs.tex` lines 122--126 for
$\sin(\alpha_i - \alpha_i')$: on the unit regular triangle ($n = 3$, $\ell = 1$) at vertex $P_1$
(`0 : Fin 3`), displacing $P_2$ horizontally by $(1, 0)$ keeps all deformed edges nonzero and
strictly above $\{y = 0\}$, and produces a nonzero angle change $\sin(\alpha_1 - \alpha_1') \ne 0$
whose sign is opposite to the unnegated formula printed in lines 123--126. -/
theorem sin_vertexAngle_sub_sign_counterexample :
    ∃ u : Fin 2 → PlanarVec,
      prevEdgeVec (vertexPos (regularPolygon 3 1) u) 0 ≠ 0 ∧
      edgeVec (vertexPos (regularPolygon 3 1) u) 0 ≠ 0 ∧
      Real.sin (vertexAngle (regularPolygon 3 1) 0 -
          vertexAngle (vertexPos (regularPolygon 3 1) u) 0) ≠
        |cross2D (edgeVec (regularPolygon 3 1) 0) (prevEdgeVec (regularPolygon 3 1) 0)| /
            (‖edgeVec (regularPolygon 3 1) 0‖ * ‖prevEdgeVec (regularPolygon 3 1) 0‖) *
          (inner ℝ (prevEdgeVec (vertexPos (regularPolygon 3 1) u) 0)
              (edgeVec (vertexPos (regularPolygon 3 1) u) 0) /
            (‖edgeVec (vertexPos (regularPolygon 3 1) u) 0‖ *
              ‖prevEdgeVec (vertexPos (regularPolygon 3 1) u) 0‖)) -
        (inner ℝ (prevEdgeVec (regularPolygon 3 1) 0) (edgeVec (regularPolygon 3 1) 0) /
            (‖edgeVec (regularPolygon 3 1) 0‖ * ‖prevEdgeVec (regularPolygon 3 1) 0‖)) *
          (|cross2D (edgeVec (vertexPos (regularPolygon 3 1) u) 0)
              (prevEdgeVec (vertexPos (regularPolygon 3 1) u) 0)| /
            (‖edgeVec (vertexPos (regularPolygon 3 1) u) 0‖ *
              ‖prevEdgeVec (vertexPos (regularPolygon 3 1) u) 0‖)) := by
  let poly := regularPolygon 3 1
  let u : Fin 2 → PlanarVec := fun j ↦ if j = 0 then e1 else 0
  have hprev_ne : prevEdgeVec poly 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_prevEdgeVec_eq (by omega) one_pos 0]; exact one_ne_zero)
  have hcur_ne : edgeVec poly 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_edgeVec_eq (by omega) one_pos 0]; exact one_ne_zero)
  have hprev_eq : prevEdgeVec (vertexPos poly u) 0 = prevEdgeVec poly 0 := by
    rw [deformedEdgeVec_eq]
    have hp0 : prevIdx (0 : Fin 3) = 2 := by decide
    rw [hp0, fullDisp_zero]
    have hu2 : fullDisp u (2 : Fin 3) = 0 := by simp [fullDisp_def, u]
    rw [hu2, sub_zero, add_zero]
  have hcur_eq : edgeVec (vertexPos poly u) 0 = edgeVec poly 0 + e1 := by
    have hn0 : nextIdx (0 : Fin 3) = 1 := by decide
    have hu1 : fullDisp u (1 : Fin 3) = e1 := by simp [fullDisp_def, u]
    simp only [edgeVec_def, vertexPos_apply, hn0, fullDisp_zero, add_zero, hu1]
    abel
  have he0 := edgeVec_regularPolygon_coords (by omega : 3 ≤ 3) 1 (0 : Fin 3)
  have he2 := edgeVec_regularPolygon_coords (by omega : 3 ≤ 3) 1 (2 : Fin 3)
  have hcos0 :
      Real.cos (2 * Real.pi * ((0 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) = 1 / 2 := by
    rw [show (2 * Real.pi * ((0 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) = Real.pi / 3 by
      norm_num, Real.cos_pi_div_three]
  have hsin0 : Real.sin (2 * Real.pi * ((0 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) =
      Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi * ((0 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) = Real.pi / 3 by
      norm_num, Real.sin_pi_div_three]
  have hcos2 :
      Real.cos (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) = 1 / 2 := by
    rw [show (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) =
      2 * Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) =
      -(Real.sqrt 3 / 2) := by
    rw [show (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) =
      2 * Real.pi - Real.pi / 3 by norm_num; ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hcur'0 : edgeVec (vertexPos poly u) 0 0 = 3 / 2 := by
    rw [hcur_eq, PiLp.add_apply, he0.1, hcos0, e1_apply]; norm_num
  have hcur'1 : edgeVec (vertexPos poly u) 0 1 = Real.sqrt 3 / 2 := by
    rw [hcur_eq, PiLp.add_apply, he0.2, hsin0, e1_apply]; simp
  have hprev'0 : prevEdgeVec (vertexPos poly u) 0 0 = 1 / 2 := by
    have hp0 : prevEdgeVec poly 0 = edgeVec poly 2 := rfl
    rw [hprev_eq, hp0, he2.1, hcos2]; ring
  have hprev'1 : prevEdgeVec (vertexPos poly u) 0 1 = -(Real.sqrt 3 / 2) := by
    have hp0 : prevEdgeVec poly 0 = edgeVec poly 2 := rfl
    rw [hprev_eq, hp0, he2.2, hsin2]; ring
  have hprev'_ne : prevEdgeVec (vertexPos poly u) 0 ≠ 0 := by rwa [hprev_eq]
  have hcur'_ne : edgeVec (vertexPos poly u) 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : PlanarVec ↦ v 0) h0
    simp only [PiLp.zero_apply] at h00
    linarith [hcur'0]
  refine ⟨u, hprev'_ne, hcur'_ne, ?_⟩
  rw [sin_vertexAngle_sub_deformed hprev_ne hcur_ne hprev'_ne hcur'_ne]
  intro heq
  have hzero :
      |cross2D (edgeVec poly 0) (prevEdgeVec poly 0)| /
          (‖edgeVec poly 0‖ * ‖prevEdgeVec poly 0‖) *
        (inner ℝ (prevEdgeVec (vertexPos poly u) 0) (edgeVec (vertexPos poly u) 0) /
          (‖edgeVec (vertexPos poly u) 0‖ * ‖prevEdgeVec (vertexPos poly u) 0‖)) -
      (inner ℝ (prevEdgeVec poly 0) (edgeVec poly 0) /
          (‖edgeVec poly 0‖ * ‖prevEdgeVec poly 0‖)) *
        (|cross2D (edgeVec (vertexPos poly u) 0) (prevEdgeVec (vertexPos poly u) 0)| /
          (‖edgeVec (vertexPos poly u) 0‖ * ‖prevEdgeVec (vertexPos poly u) 0‖)) = 0 := by
    linarith
  have hnorm_e : ‖edgeVec poly 0‖ = 1 := norm_edgeVec_eq (by omega) one_pos 0
  have hnorm_p : ‖prevEdgeVec poly 0‖ = 1 := norm_prevEdgeVec_eq (by omega) one_pos 0
  have hnorm_p' : ‖prevEdgeVec (vertexPos poly u) 0‖ = 1 := by rw [hprev_eq, hnorm_p]
  have hnorm_e'_pos : 0 < ‖edgeVec (vertexPos poly u) 0‖ := norm_pos_iff.mpr hcur'_ne
  have habs_ref : |cross2D (edgeVec poly 0) (prevEdgeVec poly 0)| = Real.sqrt 3 / 2 := by
    rw [abs_cross2D_edgeVec_prevEdgeVec (by omega) one_pos 0,
      show (2 * Real.pi / (3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  have hinner_ref : inner ℝ (prevEdgeVec poly 0) (edgeVec poly 0) = -(1 / 2) := by
    rw [inner_prevEdgeVec_edgeVec (by omega) 1 0,
      show (2 * Real.pi / (3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hinner_def :
      inner ℝ (prevEdgeVec (vertexPos poly u) 0) (edgeVec (vertexPos poly u) 0) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, hprev'0, hprev'1, hcur'0, hcur'1]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have habs_def :
      |cross2D (edgeVec (vertexPos poly u) 0) (prevEdgeVec (vertexPos poly u) 0)| =
        Real.sqrt 3 := by
    have hc : cross2D (edgeVec (vertexPos poly u) 0) (prevEdgeVec (vertexPos poly u) 0) =
        -Real.sqrt 3 := by
      rw [cross2D_def, hcur'0, hcur'1, hprev'0, hprev'1]
      ring
    rw [hc, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  rw [habs_ref, hinner_ref, hinner_def, habs_def, hnorm_e, hnorm_p, hnorm_p', mul_one,
    mul_one, zero_div, mul_zero, zero_sub, div_one] at hzero
  have hne : 0 < Real.sqrt 3 / ‖edgeVec (vertexPos poly u) 0‖ :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) hnorm_e'_pos
  linarith [hzero, hne]

end Papers.arxiv_2112_15340
