module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import PaperLib.Topology.GeometricManifolds.HopfManifold

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Projective Polygons, Planar Similarities, and Convexity

Formalizes the real and complex projective planes `\mathbb{R}\mathbb{P}^2` and
`\mathbb{C}\mathbb{P}^2`, the standard affine patch inclusion
`\mathbb{R}^2 \to \mathbb{R}\mathbb{P}^2` (``), projective duality
(`\S 2.1`, ``), the planar similarity action via `TauCeti.SimilarityEquiv`,
projective convexity of polygons, and Poncelet polygons.

## Main declarations

* `Papers.arxiv_2108_07604.affineToRP2`: the standard affine patch inclusion
  `(x, y) ↦ [x : y : 1]` (``).
* `Papers.arxiv_2108_07604.similarityToGL3`, `mkSimilarity2D`, `AreSimilarPolygons`:
  planar similarity embeddings into `GL_3(ℝ)` via `TauCeti.SimilarityEquiv`.
* `Papers.arxiv_2108_07604.IsProjectivelyConvexPolygon`: projective convexity of an `n`-gon in
  `\mathbb{R}\mathbb{P}^2`.
* `Papers.arxiv_2108_07604.IsPonceletPolygon`: Poncelet polygons inscribed in one conic and
  circumscribed about another.

## Source correspondence

* `1intro.tex` lines 7–17.
* `2back.tex` lines 4–75 (``, ``).
* `3proof.tex` lines 6–17.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07604

open Matrix
open scoped LinearAlgebra.Projectivization Matrix

private lemma polygon_ext {α : Type*} {n : ℕ} {P Q : Polygon α n}
    (h : ∀ i : Fin n, P i = Q i) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-! ### Projective Plane, Standard Affine Patch, and Projective Duality -/

/-- Helper constructing a projective point `[x : y : z]` from a nonzero coordinate triple. -/
def projPt {K : Type*} [Field K] (x y z : K) (h : ![x, y, z] ≠ 0) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![x, y, z] h

theorem projPt_def {K : Type*} [Field K] (x y z : K) (h : ![x, y, z] ≠ 0) :
    projPt x y z h = Projectivization.mk K ![x, y, z] h := rfl

/-- Standard affine vector `![x, y, 1]` is nonzero over any field. -/
theorem affineVec_ne_zero {K : Type*} [Field K] (x y : K) : ![x, y, (1 : K)] ≠ 0 := by
  intro h
  have := congr_fun h 2
  simp at this

/-- Standard affine patch inclusion `\mathbb{R}^2 \to \mathbb{R}\mathbb{P}^2`,
`(x, y) ↦ [x : y : 1]` (``). -/
noncomputable def affineToRP2 (p : EuclideanSpace ℝ (Fin 2)) : ℙ ℝ (Fin 3 → ℝ) :=
  projPt (p 0) (p 1) 1 (affineVec_ne_zero (p 0) (p 1))

theorem affineToRP2_def (p : EuclideanSpace ℝ (Fin 2)) :
    affineToRP2 p = Projectivization.mk ℝ ![p 0, p 1, 1] (affineVec_ne_zero (p 0) (p 1)) := rfl

/-- Coordinate version of `affineToRP2` sending `(x, y)` to `[x : y : 1]`. -/
noncomputable def affineToRP2XY (x y : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  projPt x y 1 (affineVec_ne_zero x y)

theorem affineToRP2XY_def (x y : ℝ) :
    affineToRP2XY x y = Projectivization.mk ℝ ![x, y, 1] (affineVec_ne_zero x y) := rfl

/-- Complex standard affine patch inclusion `\mathbb{C}^2 \to \mathbb{C}\mathbb{P}^2`. -/
noncomputable def affineToCP2XY (x y : ℂ) : ℙ ℂ (Fin 3 → ℂ) :=
  projPt x y 1 (affineVec_ne_zero x y)

@[simp]
theorem affineToRP2_apply_pair (x y : ℝ) : affineToRP2 !₂[x, y] = affineToRP2XY x y := rfl

theorem affineToRP2_injective : Function.Injective affineToRP2 := by
  intro p q hpq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ (affineVec_ne_zero (p 0) (p 1))
    (affineVec_ne_zero (q 0) (q 1))).mp hpq
  have hc2 : (c : ℝ) * 1 = 1 := by simpa using congr_fun hc 2
  have hc1 : (c : ℝ) = 1 := by linarith
  have hc0 : (c : ℝ) * q 0 = p 0 := by simpa using congr_fun hc 0
  have hc1' : (c : ℝ) * q 1 = p 1 := by simpa using congr_fun hc 1
  ext i
  fin_cases i
  · simp [hc1] at hc0; exact hc0.symm
  · simp [hc1] at hc1'; exact hc1'.symm

theorem affineToRP2XY_injective {x₁ y₁ x₂ y₂ : ℝ}
    (h : affineToRP2XY x₁ y₁ = affineToRP2XY x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have heq : !₂[x₁, y₁] = !₂[x₂, y₂] := affineToRP2_injective h
  exact ⟨by simpa using congr_arg (fun v ↦ v 0) heq, by simpa using congr_arg (fun v ↦ v 1) heq⟩

/-- A point of `\mathbb{R}\mathbb{P}^2` lies in the standard affine patch if it has the form
`[x : y : 1]`. -/
def InStandardAffinePatch (p : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  ∃ q : EuclideanSpace ℝ (Fin 2), affineToRP2 q = p

/-- The line at infinity in `\mathbb{R}\mathbb{P}^2`, consisting of points `[x : y : 0]`. -/
def lineAtInfinity : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ¬ InStandardAffinePatch p}

/-- Inverse map `[x : y : z] ↦ (x / z, y / z)` on the standard affine patch (`2back.tex:32`). -/
noncomputable def rp2ToAffine (p : ℙ ℝ (Fin 3 → ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  Projectivization.lift (fun v ↦ !₂[(v : Fin 3 → ℝ) 0 / (v : Fin 3 → ℝ) 2,
      (v : Fin 3 → ℝ) 1 / (v : Fin 3 → ℝ) 2])
    (fun v w t hc ↦ by
      have h0 : (v : Fin 3 → ℝ) 0 = t * (w : Fin 3 → ℝ) 0 := congr_fun hc 0
      have h1 : (v : Fin 3 → ℝ) 1 = t * (w : Fin 3 → ℝ) 1 := congr_fun hc 1
      have h2 : (v : Fin 3 → ℝ) 2 = t * (w : Fin 3 → ℝ) 2 := congr_fun hc 2
      have ht : t ≠ 0 := by
        intro ht0
        apply v.2
        rw [hc, ht0, zero_smul]
      ext i
      fin_cases i <;> simp [h0, h1, h2, mul_div_mul_left _ _ ht]) p

@[simp]
theorem rp2ToAffine_affineToRP2 (q : EuclideanSpace ℝ (Fin 2)) :
    rp2ToAffine (affineToRP2 q) = q := by
  ext i
  fin_cases i <;> simp [rp2ToAffine, affineToRP2_def, Projectivization.lift_mk]

theorem rp2ToAffine_projPt {x y z : ℝ} (h : ![x, y, z] ≠ 0) :
    rp2ToAffine (projPt x y z h) = !₂[x / z, y / z] := by
  ext i
  fin_cases i <;> simp [rp2ToAffine, projPt_def, Projectivization.lift_mk]

theorem affineToRP2_rp2ToAffine {p : ℙ ℝ (Fin 3 → ℝ)} (hp : InStandardAffinePatch p) :
    affineToRP2 (rp2ToAffine p) = p := by
  obtain ⟨q, rfl⟩ := hp
  rw [rp2ToAffine_affineToRP2]

/-- Projective point-line incidence `[x : y : z]` on `[a : b : c]` (`ax + by + cz = 0`). -/
def IsIncident {K : Type*} [Field K] (p l : ℙ K (Fin 3 → K)) : Prop :=
  Projectivization.orthogonal p l

/-- Join of two distinct projective points via the 3D cross product (`2back.tex:44-46`). -/
def joinPoints {K : Type*} [Field K] [DecidableEq K] (p q : ℙ K (Fin 3 → K)) :
    ℙ K (Fin 3 → K) :=
  Projectivization.cross p q

theorem joinPoints_def {K : Type*} [Field K] [DecidableEq K] (p q : ℙ K (Fin 3 → K)) :
    joinPoints p q = Projectivization.cross p q := rfl

/-- Intersection of two distinct projective lines via the 3D cross product (`2back.tex:47-48`). -/
def intersectLines {K : Type*} [Field K] [DecidableEq K] (l₁ l₂ : ℙ K (Fin 3 → K)) :
    ℙ K (Fin 3 → K) :=
  Projectivization.cross l₁ l₂

theorem intersectLines_def {K : Type*} [Field K] [DecidableEq K] (l₁ l₂ : ℙ K (Fin 3 → K)) :
    intersectLines l₁ l₂ = Projectivization.cross l₁ l₂ := rfl

/-- Projective duality isomorphism `\mathbb{P}^2 \simeq \mathbb{P}^2_*` sending `[u : v : w]` to
the line `[u : v : w]` (`2back.tex:52-61`). -/
def dualProjEquiv (K : Type*) [Field K] : ℙ K (Fin 3 → K) ≃ ℙ K (Fin 3 → K) :=
  Equiv.refl _

theorem isIncident_dual_iff {K : Type*} [Field K] (p q : ℙ K (Fin 3 → K)) :
    IsIncident (dualProjEquiv K q) (dualProjEquiv K p) ↔ IsIncident p q :=
  Projectivization.orthogonal_comm

/-- Three projective points are collinear if their homogeneous representatives have zero `3 × 3`
determinant. -/
def TripleCollinear {K : Type*} [Field K] (p q r : ℙ K (Fin 3 → K)) : Prop :=
  ∀ (u v w : Fin 3 → K) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0),
    Projectivization.mk K u hu = p → Projectivization.mk K v hv = q →
    Projectivization.mk K w hw = r → Matrix.det ![u, v, w] = 0

/-- Three projective lines are concurrent if their dual covectors have zero `3 × 3` determinant. -/
def TripleConcurrent {K : Type*} [Field K] (l₁ l₂ l₃ : ℙ K (Fin 3 → K)) : Prop :=
  TripleCollinear l₁ l₂ l₃

theorem tripleCollinear_iff_dual_tripleConcurrent {K : Type*} [Field K]
    (p q r : ℙ K (Fin 3 → K)) :
    TripleCollinear p q r ↔
      TripleConcurrent (dualProjEquiv K p) (dualProjEquiv K q) (dualProjEquiv K r) :=
  Iff.rfl

/-! ### Projective Transformations, Planar Similarities, and Polygon Convexity -/

/-- Projective transformation induced by an invertible `3 × 3` matrix `g ∈ GL_3(K)`. -/
def projTransform {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin 3) K) :
    ℙ K (Fin 3 → K) ≃ ℙ K (Fin 3 → K) where
  toFun := Projectivization.map (Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) K))
    (Matrix.mulVec_injective_of_isUnit g.isUnit)
  invFun := Projectivization.map (Matrix.mulVecLin (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K))
    (Matrix.mulVec_injective_of_isUnit g⁻¹.isUnit)
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      erw [Projectivization.map_mk]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨1, ?_⟩
      have hg : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) * (g : Matrix (Fin 3) (Fin 3) K) = 1 := by
        exact_mod_cast g.inv_mul
      simp only [one_smul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      erw [Projectivization.map_mk]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨1, ?_⟩
      have hg : (g : Matrix (Fin 3) (Fin 3) K) * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) K) = 1 := by
        exact_mod_cast g.mul_inv
      simp only [one_smul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]

theorem projTransform_mk {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (v : Fin 3 → K) (hv : v ≠ 0) :
    projTransform g (Projectivization.mk K v hv) =
      Projectivization.mk K ((g : Matrix (Fin 3) (Fin 3) K).mulVec v)
        (fun h ↦ hv ((Matrix.mulVec_injective_of_isUnit g.isUnit) (by simpa using h))) :=
  Projectivization.map_mk (Matrix.mulVecLin (g : Matrix (Fin 3) (Fin 3) K))
    (Matrix.mulVec_injective_of_isUnit g.isUnit) v hv

@[simp]
theorem projTransform_one {K : Type*} [Field K] (p : ℙ K (Fin 3 → K)) :
    projTransform (1 : Matrix.GeneralLinearGroup (Fin 3) K) p = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projTransform_mk]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨1, ?_⟩
    simp

theorem projTransform_mul {K : Type*} [Field K]
    (g h : Matrix.GeneralLinearGroup (Fin 3) K) (p : ℙ K (Fin 3 → K)) :
    projTransform (g * h) p = projTransform g (projTransform h p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projTransform_mk, projTransform_mk, projTransform_mk]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨1, ?_⟩
    simp [Matrix.mulVec_mulVec]

/-- Apply a projective transformation to every vertex of an `n`-gon. -/
def mapPolygonProj {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (P : Polygon (ℙ K (Fin 3 → K)) n) :
    Polygon (ℙ K (Fin 3 → K)) n where
  vertices i := projTransform g (P i)

@[simp]
theorem mapPolygonProj_apply {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (P : Polygon (ℙ K (Fin 3 → K)) n) (i : Fin n) :
    mapPolygonProj g P i = projTransform g (P i) := rfl

@[simp]
theorem mapPolygonProj_one {K : Type*} [Field K] {n : ℕ} (P : Polygon (ℙ K (Fin 3 → K)) n) :
    mapPolygonProj (1 : Matrix.GeneralLinearGroup (Fin 3) K) P = P :=
  polygon_ext fun i ↦ projTransform_one (P i)

theorem mapPolygonProj_mul {K : Type*} [Field K] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin 3) K) (P : Polygon (ℙ K (Fin 3 → K)) n) :
    mapPolygonProj (g * h) P = mapPolygonProj g (mapPolygonProj h P) :=
  polygon_ext fun i ↦ projTransform_mul g h (P i)

/-- Cyclically shift the vertex labels of an `n`-gon by `k`. -/
def shiftPolygon {α : Type*} {n : ℕ} (k : Fin n) (P : Polygon α n) : Polygon α n where
  vertices i := P (i + k)

@[simp]
theorem shiftPolygon_apply {α : Type*} {n : ℕ} (k : Fin n) (P : Polygon α n) (i : Fin n) :
    shiftPolygon k P i = P (i + k) := rfl

/-- Reverse the cyclic order of the vertex labels of an `n`-gon (`i ↦ -i`). -/
def reversePolygon {α : Type*} {n : ℕ} (P : Polygon α n) : Polygon α n where
  vertices i := P (-i)

@[simp]
theorem reversePolygon_apply {α : Type*} {n : ℕ} (P : Polygon α n) (i : Fin n) :
    reversePolygon P i = P (-i) := rfl

private lemma linearIsom_fin2_ortho (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let u := L !₂[1, 0]
    let v := L !₂[0, 1]
    u 0 ^ 2 + u 1 ^ 2 = 1 ∧ v 0 ^ 2 + v 1 ^ 2 = 1 ∧ u 0 * v 0 + u 1 * v 1 = 0 := by
  intro u v
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = ‖!₂[(1 : ℝ), 0]‖ ^ 2 := congrArg (· ^ 2) (L.norm_map !₂[(1 : ℝ), 0])
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
    norm_num at h
    exact h
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h : ‖v‖ ^ 2 = ‖!₂[(0 : ℝ), 1]‖ ^ 2 := congrArg (· ^ 2) (L.norm_map !₂[(0 : ℝ), 1])
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
    norm_num at h
    exact h
  have huv : u 0 * v 0 + u 1 * v 1 = 0 := by
    have h : ‖u + v‖ ^ 2 = ‖!₂[(1 : ℝ), 0] + !₂[(0 : ℝ), 1]‖ ^ 2 := by
      have hm := congrArg (· ^ 2) (L.norm_map (!₂[(1 : ℝ), 0] + !₂[(0 : ℝ), 1]))
      rwa [map_add] at hm
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [Fin.isValue, PiLp.add_apply] at h
    norm_num at h
    linarith
  exact ⟨hu, hv, huv⟩

/-- Embedding of `S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))` into `GL_3(ℝ)`
acting on homogeneous coordinates `[x : y : 1]`. -/
noncomputable def similarityToGL3 (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  let u := S.linearIsom !₂[1, 0]
  let v := S.linearIsom !₂[0, 1]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![S.scale * u 0, S.scale * v 0, S.transVec 0],
      ![S.scale * u 1, S.scale * v 1, S.transVec 1], ![0, 0, 1]]
  have hdet : M.det ≠ 0 := by
    obtain ⟨hu, hv, huv⟩ := linearIsom_fin2_ortho S.linearIsom
    have h1 : (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [hu, hv, huv, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] at h1
    have hdetM : M.det = S.scale ^ 2 * (u 0 * v 1 - u 1 * v 0) := by
      simp only [M, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]; ring
    rw [hdetM]
    exact mul_ne_zero (pow_ne_zero 2 S.scale_pos.ne') (fun h0 ↦ by norm_num [h0] at h1)
  Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hdet)

theorem coe_similarityToGL3 (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    let u := S.linearIsom !₂[1, 0]
    let v := S.linearIsom !₂[0, 1]
    (similarityToGL3 S : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![S.scale * u 0, S.scale * v 0, S.transVec 0],
        ![S.scale * u 1, S.scale * v 1, S.transVec 1], ![0, 0, 1]] := rfl

theorem similarityToGL3_mulVec_affine (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) :
    (similarityToGL3 S : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![q 0, q 1, 1] =
      ![(S q) 0, (S q) 1, 1] := by
  have hq : q = q 0 • !₂[(1 : ℝ), 0] + q 1 • !₂[(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  have hSq : S q =
      S.scale • (q 0 • S.linearIsom !₂[1, 0] + q 1 • S.linearIsom !₂[0, 1]) + S.transVec := by
    rw [TauCeti.SimilarityEquiv.toFun_def]
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul]
  ext i
  fin_cases i
  · simp [coe_similarityToGL3, hSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [coe_similarityToGL3, hSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem similarityToGL3_one :
    similarityToGL3 (1 : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [coe_similarityToGL3, TauCeti.SimilarityEquiv.one_scale,
      TauCeti.SimilarityEquiv.one_linearIsom, TauCeti.SimilarityEquiv.one_transVec]

theorem similarityToGL3_mul
    (S₁ S₂ : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityToGL3 (S₁ * S₂) = similarityToGL3 S₁ * similarityToGL3 S₂ := by
  have hcol : ∀ q : EuclideanSpace ℝ (Fin 2),
      (similarityToGL3 (S₁ * S₂) : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![q 0, q 1, 1] =
        ((similarityToGL3 S₁ : Matrix (Fin 3) (Fin 3) ℝ) *
          (similarityToGL3 S₂ : Matrix (Fin 3) (Fin 3) ℝ)).mulVec ![q 0, q 1, 1] := by
    intro q
    rw [similarityToGL3_mulVec_affine, ← Matrix.mulVec_mulVec, similarityToGL3_mulVec_affine]
    rw [similarityToGL3_mulVec_affine, TauCeti.SimilarityEquiv.mul_apply]
  have h0 := hcol !₂[0, 0]
  have h1 := hcol !₂[1, 0]
  have h2 := hcol !₂[0, 1]
  ext r c
  fin_cases r <;> fin_cases c
  · have := congr_fun h1 0; have := congr_fun h0 0
    simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply] at *; linarith
  · have := congr_fun h2 0; have := congr_fun h0 0
    simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply] at *; linarith
  · have := congr_fun h0 0
    simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply] at *; linarith
  · have := congr_fun h1 1; have := congr_fun h0 1
    simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply] at *; linarith
  · have := congr_fun h2 1; have := congr_fun h0 1
    simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply] at *; linarith
  · have := congr_fun h0 1
    simp [coe_similarityToGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply] at *; linarith
  · simp [coe_similarityToGL3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [coe_similarityToGL3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [coe_similarityToGL3, Matrix.mul_apply, Fin.sum_univ_three]

theorem affineToRP2_similarity_apply
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)) :
    affineToRP2 (S q) = projTransform (similarityToGL3 S) (affineToRP2 q) := by
  rw [affineToRP2_def, affineToRP2_def, projTransform_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  simp only [one_smul, similarityToGL3_mulVec_affine]

/-- Construct a `TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))` from explicit similarity
parameters `(a, b, tx, ty)` with `a^2 + b^2 ≠ 0` and orientation flag. -/
noncomputable def mkSimilarity2D (a b tx ty : ℝ) (orientPreserving : Bool)
    (h : a ^ 2 + b ^ 2 ≠ 0) : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)) :=
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)
  let c := a / r
  let s := b / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    simp only [c, s]; field_simp [hr_pos.ne']; linarith
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    if orientPreserving then
      { toFun := fun q ↦ !₂[c * q 0 - s * q 1, s * q 0 + c * q 1]
        invFun := fun q ↦ !₂[c * q 0 + s * q 1, -s * q 0 + c * q 1]
        left_inv := fun q ↦ by
          ext i
          fin_cases i
          · change c * (c * q 0 - s * q 1) + s * (s * q 0 + c * q 1) = q 0
            linear_combination (q 0) * hcs
          · change -s * (c * q 0 - s * q 1) + c * (s * q 0 + c * q 1) = q 1
            linear_combination (q 1) * hcs
        right_inv := fun q ↦ by
          ext i
          fin_cases i
          · change c * (c * q 0 + s * q 1) - s * (-s * q 0 + c * q 1) = q 0
            linear_combination (q 0) * hcs
          · change s * (c * q 0 + s * q 1) + c * (-s * q 0 + c * q 1) = q 1
            linear_combination (q 1) * hcs
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun t q ↦ by ext i; fin_cases i <;> simp <;> ring
        norm_map' := fun q ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          change (c * q 0 - s * q 1) ^ 2 + (s * q 0 + c * q 1) ^ 2 = q 0 ^ 2 + q 1 ^ 2
          linear_combination (q 0 ^ 2 + q 1 ^ 2) * hcs }
    else
      { toFun := fun q ↦ !₂[c * q 0 + s * q 1, s * q 0 - c * q 1]
        invFun := fun q ↦ !₂[c * q 0 + s * q 1, s * q 0 - c * q 1]
        left_inv := fun q ↦ by
          ext i
          fin_cases i
          · change c * (c * q 0 + s * q 1) + s * (s * q 0 - c * q 1) = q 0
            linear_combination (q 0) * hcs
          · change s * (c * q 0 + s * q 1) - c * (s * q 0 - c * q 1) = q 1
            linear_combination (q 1) * hcs
        right_inv := fun q ↦ by
          ext i
          fin_cases i
          · change c * (c * q 0 + s * q 1) + s * (s * q 0 - c * q 1) = q 0
            linear_combination (q 0) * hcs
          · change s * (c * q 0 + s * q 1) - c * (s * q 0 - c * q 1) = q 1
            linear_combination (q 1) * hcs
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun t q ↦ by ext i; fin_cases i <;> simp <;> ring
        norm_map' := fun q ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          change (c * q 0 + s * q 1) ^ 2 + (s * q 0 - c * q 1) ^ 2 = q 0 ^ 2 + q 1 ^ 2
          linear_combination (q 0 ^ 2 + q 1 ^ 2) * hcs }
  ⟨r, hr_pos, L, !₂[tx, ty]⟩

@[simp]
theorem mkSimilarity2D_apply_pos (a b tx ty : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    mkSimilarity2D a b tx ty true h q = !₂[a * q 0 - b * q 1 + tx, b * q 0 + a * q 1 + ty] := by
  have hr_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)).ne'
  ext i
  fin_cases i <;>
    simp [mkSimilarity2D, TauCeti.SimilarityEquiv.toFun_def] <;> field_simp [hr_ne]

@[simp]
theorem mkSimilarity2D_apply_neg (a b tx ty : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    mkSimilarity2D a b tx ty false h q = !₂[a * q 0 + b * q 1 + tx, b * q 0 - a * q 1 + ty] := by
  have hr_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)).ne'
  ext i
  fin_cases i <;>
    simp [mkSimilarity2D, TauCeti.SimilarityEquiv.toFun_def] <;> field_simp [hr_ne]

@[simp]
theorem coe_similarityToGL3_mkSimilarity2D_pos (a b tx ty : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (similarityToGL3 (mkSimilarity2D a b tx ty true h) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![a, -b, tx], ![b, a, ty], ![0, 0, 1]] := by
  have hr_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)).ne'
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [coe_similarityToGL3, mkSimilarity2D] <;> field_simp [hr_ne]

@[simp]
theorem coe_similarityToGL3_mkSimilarity2D_neg (a b tx ty : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (similarityToGL3 (mkSimilarity2D a b tx ty false h) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![a, b, tx], ![b, -a, ty], ![0, 0, 1]] := by
  have hr_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)).ne'
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [coe_similarityToGL3, mkSimilarity2D] <;> field_simp [hr_ne]

/-- Two `n`-gons in `\mathbb{R}\mathbb{P}^2` are similar if one is the image of the other under a
planar similarity `TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))`. -/
def AreSimilarPolygons {n : ℕ} (P Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) : Prop :=
  ∃ S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)),
    Q = mapPolygonProj (similarityToGL3 S) P

theorem AreSimilarPolygons.refl {n : ℕ} (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    AreSimilarPolygons P P :=
  ⟨1, by rw [similarityToGL3_one, mapPolygonProj_one]⟩

theorem AreSimilarPolygons.symm {n : ℕ} {P Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n}
    (h : AreSimilarPolygons P Q) : AreSimilarPolygons Q P := by
  obtain ⟨S, rfl⟩ := h
  refine ⟨S⁻¹, ?_⟩
  rw [← mapPolygonProj_mul, ← similarityToGL3_mul, inv_mul_cancel, similarityToGL3_one,
    mapPolygonProj_one]

theorem AreSimilarPolygons.trans {n : ℕ} {P Q R : Polygon (ℙ ℝ (Fin 3 → ℝ)) n}
    (h1 : AreSimilarPolygons P Q) (h2 : AreSimilarPolygons Q R) :
    AreSimilarPolygons P R := by
  obtain ⟨S₁, rfl⟩ := h1
  obtain ⟨S₂, rfl⟩ := h2
  exact ⟨S₂ * S₁, by rw [similarityToGL3_mul, mapPolygonProj_mul]⟩

/-- Oriented `2 × 2` triangle area determinant `det(b - a, c - a)` in `\mathbb{R}^2`. -/
def orientDet2 (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem orientDet2_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientDet2 a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := rfl

/-- A polygon `Q` in `\mathbb{R}^2` (`n ≥ 3`) is strictly convex in cyclic order if every directed
edge `Q i → Q (i + 1)` has all remaining vertices strictly on the same side. -/
def IsAffineConvexPolygon {n : ℕ} [NeZero n] (Q : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  3 ≤ n ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ i j : Fin n, j ≠ i → j ≠ i + 1 → 0 < s * orientDet2 (Q i) (Q (i + 1)) (Q j)

/-- A polygon in `\mathbb{R}\mathbb{P}^2` is *convex* if its image under some projective
transformation lies in the standard affine patch and is a convex polygon there
(`1intro.tex:8-11`). -/
def IsProjectivelyConvexPolygon {n : ℕ} [NeZero n] (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) : Prop :=
  ∃ (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (Q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
    (∀ i : Fin n, affineToRP2 (Q i) = mapPolygonProj g P i) ∧ IsAffineConvexPolygon Q

theorem isProjectivelyConvexPolygon_mapProj_iff {n : ℕ} [NeZero n]
    (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    IsProjectivelyConvexPolygon (mapPolygonProj g P) ↔ IsProjectivelyConvexPolygon P := by
  constructor
  · rintro ⟨h, Q, hQ, hconv⟩
    refine ⟨h * g, Q, fun i ↦ ?_, hconv⟩
    rw [mapPolygonProj_mul]
    exact hQ i
  · rintro ⟨h, Q, hQ, hconv⟩
    refine ⟨h * g⁻¹, Q, fun i ↦ ?_, hconv⟩
    have hinv : (h * g⁻¹) * g = h := by group
    rw [← mapPolygonProj_mul, hinv]
    exact hQ i

theorem isProjectivelyConvexPolygon_shiftPolygon_iff {n : ℕ} [NeZero n]
    (k : Fin n) (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    IsProjectivelyConvexPolygon (shiftPolygon k P) ↔ IsProjectivelyConvexPolygon P := by
  have shift_one : ∀ (Q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      IsAffineConvexPolygon (shiftPolygon k Q) ↔ IsAffineConvexPolygon Q := by
    intro Q
    constructor
    · rintro ⟨hn, s, hs, h⟩
      refine ⟨hn, s, hs, fun i j hji hji1 ↦ ?_⟩
      have h' := h (i - k) (j - k)
        (fun heq ↦ hji (by calc j = (j - k) + k := (sub_add_cancel j k).symm
          _ = (i - k) + k := by rw [heq]
          _ = i := sub_add_cancel i k))
        (by
          intro heq
          apply hji1
          calc j = (j - k) + k := (sub_add_cancel j k).symm
            _ = (i - k + 1) + k := by rw [heq]
            _ = i + 1 := by abel)
      have hidx1 : (i - k) + k = i := sub_add_cancel i k
      have hidx2 : (i - k + 1) + k = i + 1 := by abel
      have hidx3 : (j - k) + k = j := sub_add_cancel j k
      simpa [shiftPolygon_apply, hidx1, hidx2, hidx3] using h'
    · rintro ⟨hn, s, hs, h⟩
      refine ⟨hn, s, hs, fun i j hji hji1 ↦ ?_⟩
      have h' := h (i + k) (j + k) ((add_left_injective k).ne hji) (by
        intro heq
        apply hji1
        have : j + k = (i + 1) + k := by calc j + k = i + k + 1 := heq
          _ = (i + 1) + k := by abel
        exact add_right_cancel this)
      have hidx : (i + 1) + k = (i + k) + 1 := by abel
      simpa [shiftPolygon_apply, hidx] using h'
  constructor
  · rintro ⟨g, Q, hQ, hconv⟩
    refine ⟨g, shiftPolygon (-k) Q, fun i ↦ ?_, ?_⟩
    · have hidx : i + -k = i - k := (sub_eq_add_neg i k).symm
      simpa [shiftPolygon_apply, hidx] using hQ (i - k)
    · have hinv : shiftPolygon k (shiftPolygon (-k) Q) = Q :=
        polygon_ext fun i ↦ by simp [shiftPolygon_apply]
      rw [← hinv] at hconv
      exact (shift_one _).mp hconv
  · rintro ⟨g, Q, hQ, hconv⟩
    refine ⟨g, shiftPolygon k Q, fun i ↦ ?_, (shift_one Q).mpr hconv⟩
    simpa [shiftPolygon_apply] using hQ (i + k)

theorem isProjectivelyConvexPolygon_reversePolygon_iff {n : ℕ} [NeZero n]
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    IsProjectivelyConvexPolygon (reversePolygon P) ↔ IsProjectivelyConvexPolygon P := by
  have orient_swap : ∀ a b c : EuclideanSpace ℝ (Fin 2), orientDet2 b a c = -orientDet2 a b c := by
    intro a b c; simp [orientDet2]; ring
  have rev_aff : ∀ (Q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      IsAffineConvexPolygon (reversePolygon Q) ↔ IsAffineConvexPolygon Q := by
    intro Q
    constructor
    · rintro ⟨hn, s, hs, h⟩
      refine ⟨hn, -s, hs.elim (fun h1 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith)), ?_⟩
      intro i j hji hji1
      have h' := h (-i - 1) (-j)
        (by intro heq; apply hji1; calc j = -(-j) := (neg_neg j).symm
              _ = -(-i - 1) := by rw [heq]
              _ = i + 1 := by abel)
        (by intro heq; apply hji; calc j = -(-j) := (neg_neg j).symm
              _ = -(-i - 1 + 1) := by rw [heq]
              _ = i := by abel)
      have hidx : -(-i - 1 : Fin n) = i + 1 := by abel
      have hidx2 : -((-i - 1 : Fin n) + 1) = i := by abel
      simp only [reversePolygon_apply, neg_neg, hidx, hidx2] at h'
      rw [orient_swap] at h'
      linarith
    · rintro ⟨hn, s, hs, h⟩
      refine ⟨hn, -s, hs.elim (fun h1 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith)), ?_⟩
      intro i j hji hji1
      have h' := h (-i - 1) (-j)
        (by intro heq; apply hji1; calc j = -(-j) := (neg_neg j).symm
              _ = -(-i - 1) := by rw [heq]
              _ = i + 1 := by abel)
        (by intro heq; apply hji; calc j = -(-j) := (neg_neg j).symm
              _ = -(-i - 1 + 1) := by rw [heq]
              _ = i := by abel)
      have hi1 : -(i + 1 : Fin n) = -i - 1 := by abel
      have hi2 : (-i - 1 + 1 : Fin n) = -i := by abel
      simp only [reversePolygon_apply, hi1]
      rw [hi2] at h'
      rw [orient_swap]
      linarith
  constructor
  · rintro ⟨g, Q, hQ, hconv⟩
    refine ⟨g, reversePolygon Q, fun i ↦ ?_, ?_⟩
    · simpa [reversePolygon_apply] using hQ (-i)
    · have hinv : reversePolygon (reversePolygon Q) = Q :=
        polygon_ext fun i ↦ by simp [reversePolygon_apply, neg_neg]
      rw [← hinv] at hconv
      exact (rev_aff _).mp hconv
  · rintro ⟨g, Q, hQ, hconv⟩
    refine ⟨g, reversePolygon Q, fun i ↦ ?_, ?_⟩
    · simpa [reversePolygon_apply] using hQ (-i)
    · have hinv : reversePolygon (reversePolygon Q) = Q :=
        polygon_ext fun i ↦ by simp [reversePolygon_apply, neg_neg]
      rw [← hinv] at hconv
      exact (rev_aff _).mp hconv

/-- A polygon in `\mathbb{R}\mathbb{P}^2` is *Poncelet* if its vertices lie on a nonsingular
conic `M_in` and its edge lines are tangent to a nonsingular conic `M_out` (`1intro.tex:12-16`). -/
def IsPonceletPolygon {n : ℕ} [NeZero n] (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) : Prop :=
  ∃ (M_in M_out : Matrix (Fin 3) (Fin 3) ℝ),
    M_in.IsSymm ∧ M_in.det ≠ 0 ∧ M_out.IsSymm ∧ M_out.det ≠ 0 ∧
    (∀ (i : Fin n) (v : Fin 3 → ℝ) (hv : v ≠ 0),
      Projectivization.mk ℝ v hv = P i → EuclideanGeometry.IsOnConic M_in v) ∧
    (∀ (i : Fin n) (l : Fin 3 → ℝ) (hl : l ≠ 0),
      Projectivization.mk ℝ l hl = joinPoints (P i) (P (i + 1)) →
        EuclideanGeometry.IsTangentToConic M_out l)

end Papers.arxiv_2108_07604
