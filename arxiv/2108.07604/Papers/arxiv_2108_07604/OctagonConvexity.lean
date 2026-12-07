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

public import Papers.arxiv_2108_07604.ProjectivePolygon

/-!
# Canonical 4-Fold Symmetric Octagons and Projective Convexity

Defines the canonical 2-parameter family `octaParam x y` of `8`-gons with `4`-fold rotational
symmetry (`\S 3.1`) and the open semidisk `convexOctaRegion`, and establishes the exact
characterization of projective convexity of `octaParam x y`.

## Main declarations

* `Papers.arxiv_2108_07604.octaParam`: canonical representative `P(x, y)` (`3proof.tex:34-47`).
* `Papers.arxiv_2108_07604.octaAffineVerts`: affine vertices of `P(x, y)` in `\mathbb{R}^2`.
* `Papers.arxiv_2108_07604.convexOctaRegion`: open semidisk `\mathcal{C}` (`3proof.tex:300-305`).
* `Papers.arxiv_2108_07604.isProjectivelyConvexPolygon_octaParam_iff`: `octaParam x y` is
  projectively convex iff `(x, y) ∈ convexOctaRegion`.

## Source correspondence

* `3proof.tex` lines 34–47, 300–316 (``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07604

open Matrix
open scoped LinearAlgebra.Projectivization Matrix

/-- Canonical representative `P(x, y)` of a finite `4`-fold rotationally symmetric `8`-gon
(`3proof.tex:34-47`), with vertices
`(1,0), (x,y), (0,1), (-y,x), (-1,0), (-x,-y), (0,-1), (y,-x)`. -/
noncomputable def octaParam (x y : ℝ) : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 where
  vertices i := match i with
    | 0 => affineToRP2XY 1 0
    | 1 => affineToRP2XY x y
    | 2 => affineToRP2XY 0 1
    | 3 => affineToRP2XY (-y) x
    | 4 => affineToRP2XY (-1) 0
    | 5 => affineToRP2XY (-x) (-y)
    | 6 => affineToRP2XY 0 (-1)
    | 7 => affineToRP2XY y (-x)

theorem octaParam_apply (x y : ℝ) (i : Fin 8) :
    octaParam x y i = match i with
      | 0 => affineToRP2XY 1 0
      | 1 => affineToRP2XY x y
      | 2 => affineToRP2XY 0 1
      | 3 => affineToRP2XY (-y) x
      | 4 => affineToRP2XY (-1) 0
      | 5 => affineToRP2XY (-x) (-y)
      | 6 => affineToRP2XY 0 (-1)
      | 7 => affineToRP2XY y (-x) := rfl

/-- Affine vertex coordinates of `octaParam x y` in `\mathbb{R}^2`. -/
def octaAffineVerts (x y : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 8 where
  vertices i := match i with
    | 0 => !₂[1, 0]
    | 1 => !₂[x, y]
    | 2 => !₂[0, 1]
    | 3 => !₂[-y, x]
    | 4 => !₂[-1, 0]
    | 5 => !₂[-x, -y]
    | 6 => !₂[0, -1]
    | 7 => !₂[y, -x]

theorem octaAffineVerts_apply (x y : ℝ) (i : Fin 8) :
    octaAffineVerts x y i = match i with
      | 0 => !₂[1, 0]
      | 1 => !₂[x, y]
      | 2 => !₂[0, 1]
      | 3 => !₂[-y, x]
      | 4 => !₂[-1, 0]
      | 5 => !₂[-x, -y]
      | 6 => !₂[0, -1]
      | 7 => !₂[y, -x] := rfl

@[simp]
theorem affineToRP2_octaAffineVerts (x y : ℝ) (i : Fin 8) :
    affineToRP2 (octaAffineVerts x y i) = octaParam x y i := by
  fin_cases i <;> rfl

/-- Homogeneous coordinate triple `![X_i, Y_i, 1]` of the `i`-th vertex of `octaParam x y`. -/
def octaHomogVerts (x y : ℝ) (i : Fin 8) : Fin 3 → ℝ :=
  ![octaAffineVerts x y i 0, octaAffineVerts x y i 1, 1]

theorem octaHomogVerts_def (x y : ℝ) (i : Fin 8) :
    octaHomogVerts x y i = ![octaAffineVerts x y i 0, octaAffineVerts x y i 1, 1] := rfl

theorem octaHomogVerts_two (x y : ℝ) (i : Fin 8) : octaHomogVerts x y i 2 = 1 := rfl

theorem mk_octaHomogVerts (x y : ℝ) (i : Fin 8) :
    Projectivization.mk ℝ (octaHomogVerts x y i) (affineVec_ne_zero _ _) = octaParam x y i := by
  fin_cases i <;> rfl

/-- The open semidisk
`\mathcal{C} = {(x, y) ∈ \mathbb{R}^2 : x + y > 1 ∧ (x - 1/2)^2 + (y - 1/2)^2 < 1/2}`
(`3proof.tex:300-305`, Figure 2). -/
def convexOctaRegion : Set (ℝ × ℝ) :=
  {p | 1 < p.1 + p.2 ∧ (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 2}

theorem mem_convexOctaRegion_iff {x y : ℝ} :
    (x, y) ∈ convexOctaRegion ↔ 1 < x + y ∧ (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 < 1 / 2 :=
  Iff.rfl

theorem convexOctaRegion_pos {x y : ℝ} (h : (x, y) ∈ convexOctaRegion) : 0 < x ∧ 0 < y := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1), sq_nonneg (x - y)]

private lemma isAffineConvexPolygon_octaAffineVerts_of_mem {x y : ℝ}
    (h : (x, y) ∈ convexOctaRegion) : IsAffineConvexPolygon (octaAffineVerts x y) := by
  obtain ⟨hsum, hdisk⟩ := h
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos ⟨hsum, hdisk⟩
  refine ⟨by norm_num, 1, Or.inl rfl, fun i j hji hji1 ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, ne_eq,
      not_true_eq_false, not_false_eq_true, Fin.reduceEq] at hji hji1 <;>
    simp only [octaAffineVerts, orientDet2_def, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] <;>
    nlinarith [sq_nonneg (x + y - 1), sq_nonneg (x - y - 1), sq_nonneg (y - x - 1)]

private lemma orientDet2_proj_formula {g : Matrix.GeneralLinearGroup (Fin 3) ℝ}
    {v₀ v₁ v₂ : Fin 3 → ℝ} {q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : v₀ 2 = 1) (hv₁ : v₁ 2 = 1) (hv₂ : v₂ 2 = 1)
    (hq₀ : affineToRP2 q₀ = projTransform g
      (Projectivization.mk ℝ v₀ (fun h ↦ by have := congr_fun h 2; simp [hv₀] at this)))
    (hq₁ : affineToRP2 q₁ = projTransform g
      (Projectivization.mk ℝ v₁ (fun h ↦ by have := congr_fun h 2; simp [hv₁] at this)))
    (hq₂ : affineToRP2 q₂ = projTransform g
      (Projectivization.mk ℝ v₂ (fun h ↦ by have := congr_fun h 2; simp [hv₂] at this))) :
    let M := (g : Matrix (Fin 3) (Fin 3) ℝ)
    let Z₀ := M.mulVec v₀ 2
    let Z₁ := M.mulVec v₁ 2
    let Z₂ := M.mulVec v₂ 2
    Z₀ ≠ 0 ∧ Z₁ ≠ 0 ∧ Z₂ ≠ 0 ∧
      orientDet2 q₀ q₁ q₂ * (Z₀ * Z₁ * Z₂) = M.det * Matrix.det ![v₀, v₁, v₂] := by
  intro M Z₀ Z₁ Z₂
  obtain ⟨c₀, hc₀⟩ :=
    (Projectivization.mk_eq_mk_iff' ℝ _ _ (affineVec_ne_zero (q₀ 0) (q₀ 1)) _).mp hq₀
  obtain ⟨c₁, hc₁⟩ :=
    (Projectivization.mk_eq_mk_iff' ℝ _ _ (affineVec_ne_zero (q₁ 0) (q₁ 1)) _).mp hq₁
  obtain ⟨c₂, hc₂⟩ :=
    (Projectivization.mk_eq_mk_iff' ℝ _ _ (affineVec_ne_zero (q₂ 0) (q₂ 1)) _).mp hq₂
  have hZ₀ : c₀ * (M.mulVec v₀) 2 = 1 := by simpa using congr_fun hc₀ 2
  have hZ₁ : c₁ * (M.mulVec v₁) 2 = 1 := by simpa using congr_fun hc₁ 2
  have hZ₂ : c₂ * (M.mulVec v₂) 2 = 1 := by simpa using congr_fun hc₂ 2
  have hX₀ : q₀.ofLp 0 = c₀ * (M.mulVec v₀) 0 := by simpa using (congr_fun hc₀ 0).symm
  have hY₀ : q₀.ofLp 1 = c₀ * (M.mulVec v₀) 1 := by simpa using (congr_fun hc₀ 1).symm
  have hX₁ : q₁.ofLp 0 = c₁ * (M.mulVec v₁) 0 := by simpa using (congr_fun hc₁ 0).symm
  have hY₁ : q₁.ofLp 1 = c₁ * (M.mulVec v₁) 1 := by simpa using (congr_fun hc₁ 1).symm
  have hX₂ : q₂.ofLp 0 = c₂ * (M.mulVec v₂) 0 := by simpa using (congr_fun hc₂ 0).symm
  have hY₂ : q₂.ofLp 1 = c₂ * (M.mulVec v₂) 1 := by simpa using (congr_fun hc₂ 1).symm
  refine ⟨right_ne_zero_of_mul_eq_one hZ₀, right_ne_zero_of_mul_eq_one hZ₁,
    right_ne_zero_of_mul_eq_one hZ₂, ?_⟩
  have hrows : Matrix.of ![M.mulVec v₀, M.mulVec v₁, M.mulVec v₂] =
      Matrix.of ![v₀, v₁, v₂] * Mᵀ := by
    ext i j; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  have hdetM : Matrix.det ![M.mulVec v₀, M.mulVec v₁, M.mulVec v₂] =
      M.det * Matrix.det ![v₀, v₁, v₂] := by
    change (Matrix.of ![M.mulVec v₀, M.mulVec v₁, M.mulVec v₂]).det =
      M.det * (Matrix.of ![v₀, v₁, v₂]).det
    rw [hrows, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  rw [← hdetM]
  have hc_ne : c₀ * c₁ * c₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hZ₀) (left_ne_zero_of_mul_eq_one hZ₁))
      (left_ne_zero_of_mul_eq_one hZ₂)
  apply mul_left_cancel₀ hc_ne
  erw [Matrix.det_fin_three]
  simp only [orientDet2_def, Z₀, Z₁, Z₂, hX₀, hY₀, hX₁, hY₁, hX₂, hY₂, Matrix.cons_val]
  have hlhs : c₀ * c₁ * c₂ *
      (((c₁ * (M.mulVec v₁) 0 - c₀ * (M.mulVec v₀) 0) *
          (c₂ * (M.mulVec v₂) 1 - c₀ * (M.mulVec v₀) 1) -
        (c₁ * (M.mulVec v₁) 1 - c₀ * (M.mulVec v₀) 1) *
          (c₂ * (M.mulVec v₂) 0 - c₀ * (M.mulVec v₀) 0)) *
       ((M.mulVec v₀) 2 * (M.mulVec v₁) 2 * (M.mulVec v₂) 2)) =
      ((c₁ * (M.mulVec v₁) 0 - c₀ * (M.mulVec v₀) 0) *
        (c₂ * (M.mulVec v₂) 1 - c₀ * (M.mulVec v₀) 1) -
       (c₁ * (M.mulVec v₁) 1 - c₀ * (M.mulVec v₀) 1) *
        (c₂ * (M.mulVec v₂) 0 - c₀ * (M.mulVec v₀) 0)) *
      ((c₀ * (M.mulVec v₀) 2) * (c₁ * (M.mulVec v₁) 2) * (c₂ * (M.mulVec v₂) 2)) := by ring
  have hrhs : c₀ * c₁ * c₂ *
      ((M.mulVec v₀) 0 * (M.mulVec v₁) 1 * (M.mulVec v₂) 2 -
       (M.mulVec v₀) 0 * (M.mulVec v₁) 2 * (M.mulVec v₂) 1 -
       (M.mulVec v₀) 1 * (M.mulVec v₁) 0 * (M.mulVec v₂) 2 +
       (M.mulVec v₀) 1 * (M.mulVec v₁) 2 * (M.mulVec v₂) 0 +
       (M.mulVec v₀) 2 * (M.mulVec v₁) 0 * (M.mulVec v₂) 1 -
       (M.mulVec v₀) 2 * (M.mulVec v₁) 1 * (M.mulVec v₂) 0) =
      (c₀ * (M.mulVec v₀) 0) * (c₁ * (M.mulVec v₁) 1) * (c₂ * (M.mulVec v₂) 2) -
      (c₀ * (M.mulVec v₀) 0) * (c₁ * (M.mulVec v₁) 2) * (c₂ * (M.mulVec v₂) 1) -
      (c₀ * (M.mulVec v₀) 1) * (c₁ * (M.mulVec v₁) 0) * (c₂ * (M.mulVec v₂) 2) +
      (c₀ * (M.mulVec v₀) 1) * (c₁ * (M.mulVec v₁) 2) * (c₂ * (M.mulVec v₂) 0) +
      (c₀ * (M.mulVec v₀) 2) * (c₁ * (M.mulVec v₁) 0) * (c₂ * (M.mulVec v₂) 1) -
      (c₀ * (M.mulVec v₀) 2) * (c₁ * (M.mulVec v₁) 1) * (c₂ * (M.mulVec v₂) 0) := by ring
  rw [hlhs, hrhs, hZ₀, hZ₁, hZ₂]
  ring

private lemma affineConvexOctagon_diagonals_separate {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (hQ : IsAffineConvexPolygon Q) :
    orientDet2 (Q 0) (Q 4) (Q 2) * orientDet2 (Q 0) (Q 4) (Q 6) < 0 ∧
    orientDet2 (Q 2) (Q 6) (Q 0) * orientDet2 (Q 2) (Q 6) (Q 4) < 0 ∧
    orientDet2 (Q 1) (Q 5) (Q 3) * orientDet2 (Q 1) (Q 5) (Q 7) < 0 ∧
    orientDet2 (Q 3) (Q 7) (Q 1) * orientDet2 (Q 3) (Q 7) (Q 5) < 0 := by
  obtain ⟨_, s, hs, h⟩ := hQ
  have hs2 : s ^ 2 = 1 := hs.elim (fun h1 ↦ by norm_num [h1]) (fun h1 ↦ by norm_num [h1])
  have half_pos : ∀ i : Fin 8, 0 < s * orientDet2 (Q i) (Q (i + 2)) (Q (i + 4)) := by
    intro i
    have h1 := h i (i + 2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have h2 := h i (i + 4) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have h3 := h (i + 3) i (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have h4 := h (i + 2) i (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have h5 := h i (i + 3) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have hi3 : (i + 3 : Fin 8) + 1 = i + 4 := by abel
    have hi2 : (i + 2 : Fin 8) + 1 = i + 3 := by abel
    rw [hi3] at h3; rw [hi2] at h4
    set A := Q i; set B := Q (i + 1); set C := Q (i + 2); set D := Q (i + 3); set E := Q (i + 4)
    have hplucker : (s * orientDet2 A B D) * (s * orientDet2 A C E) =
        (s * orientDet2 A B C) * (s * orientDet2 D E A) +
        (s * orientDet2 A B E) * (s * orientDet2 C D A) := by
      have hid : orientDet2 A B D * orientDet2 A C E =
          orientDet2 A B C * orientDet2 D E A + orientDet2 A B E * orientDet2 C D A := by
        simp [orientDet2_def]; ring
      calc (s * orientDet2 A B D) * (s * orientDet2 A C E)
          = s ^ 2 * (orientDet2 A B D * orientDet2 A C E) := by ring
        _ = s ^ 2 * (orientDet2 A B C * orientDet2 D E A +
            orientDet2 A B E * orientDet2 C D A) := by rw [hid]
        _ = (s * orientDet2 A B C) * (s * orientDet2 D E A) +
            (s * orientDet2 A B E) * (s * orientDet2 C D A) := by ring
    have hpos : 0 < (s * orientDet2 A B D) * (s * orientDet2 A C E) := by
      rw [hplucker]
      exact add_pos (mul_pos h1 h3) (mul_pos h2 h4)
    exact pos_of_mul_pos_right hpos h5.le
  have sep4 : ∀ i : Fin 8,
      orientDet2 (Q i) (Q (i + 4)) (Q (i + 2)) * orientDet2 (Q i) (Q (i + 4)) (Q (i + 6)) < 0 := by
    intro i
    have hp := half_pos i
    have hn := half_pos (i + 4)
    have h8 : (i + 4 : Fin 8) + 4 = i := by abel
    have h6 : (i + 4 : Fin 8) + 2 = i + 6 := by abel
    rw [h8, h6] at hn
    have hswap1 : orientDet2 (Q i) (Q (i + 2)) (Q (i + 4)) =
        -orientDet2 (Q i) (Q (i + 4)) (Q (i + 2)) := by simp [orientDet2_def]; ring
    have hswap2 : orientDet2 (Q (i + 4)) (Q (i + 6)) (Q i) =
        orientDet2 (Q i) (Q (i + 4)) (Q (i + 6)) := by simp [orientDet2_def]; ring
    rw [hswap1] at hp
    rw [hswap2] at hn
    have hprod : (s * orientDet2 (Q i) (Q (i + 4)) (Q (i + 2))) *
        (s * orientDet2 (Q i) (Q (i + 4)) (Q (i + 6))) < 0 := by nlinarith
    have hsq : (s * orientDet2 (Q i) (Q (i + 4)) (Q (i + 2))) *
        (s * orientDet2 (Q i) (Q (i + 4)) (Q (i + 6))) =
        s ^ 2 * (orientDet2 (Q i) (Q (i + 4)) (Q (i + 2)) *
          orientDet2 (Q i) (Q (i + 4)) (Q (i + 6))) := by ring
    rw [hsq, hs2, one_mul] at hprod
    exact hprod
  refine ⟨sep4 0, ?_, sep4 1, ?_⟩
  · have h2 := sep4 2
    simp only [Fin.reduceAdd] at h2
    linarith [mul_comm (orientDet2 (Q 2) (Q 6) (Q 4)) (orientDet2 (Q 2) (Q 6) (Q 0))]
  · have h3 := sep4 3
    simp only [Fin.reduceAdd] at h3
    linarith [mul_comm (orientDet2 (Q 3) (Q 7) (Q 5)) (orientDet2 (Q 3) (Q 7) (Q 1))]

/-- **Convexity characterization of `P(x, y)`**: `octaParam x y` is projectively convex if and
only if `(x, y)` lies in the open semidisk `convexOctaRegion` (`3proof.tex:300-305`, Figure 2). -/
theorem isProjectivelyConvexPolygon_octaParam_iff (x y : ℝ) :
    IsProjectivelyConvexPolygon (octaParam x y) ↔ (x, y) ∈ convexOctaRegion := by
  constructor
  · rintro ⟨g, Q, hQ, hconv⟩
    set M := (g : Matrix (Fin 3) (Fin 3) ℝ)
    let Z : Fin 8 → ℝ := fun i ↦ M.mulVec (octaHomogVerts x y i) 2
    have hform : ∀ i j k : Fin 8,
        Z i ≠ 0 ∧ Z j ≠ 0 ∧ Z k ≠ 0 ∧
          orientDet2 (Q i) (Q j) (Q k) * (Z i * Z j * Z k) =
            M.det * Matrix.det ![octaHomogVerts x y i, octaHomogVerts x y j,
              octaHomogVerts x y k] := fun i j k ↦
      orientDet2_proj_formula (octaHomogVerts_two x y i) (octaHomogVerts_two x y j)
        (octaHomogVerts_two x y k)
        (by rw [hQ i, mapPolygonProj_apply, ← mk_octaHomogVerts])
        (by rw [hQ j, mapPolygonProj_apply, ← mk_octaHomogVerts])
        (by rw [hQ k, mapPolygonProj_apply, ← mk_octaHomogVerts])
    have hZsum : ∀ i : Fin 8, Z i + Z (i + 4) = 2 * M 2 2 := by
      intro i
      fin_cases i <;>
        simp [Z, octaHomogVerts, octaAffineVerts, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        ring
    obtain ⟨hsep04, hsep26, hsep15, hsep37⟩ := affineConvexOctagon_diagonals_separate hconv
    have hMdet_ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp g.isUnit).ne_zero
    have hMdet2 : 0 < M.det ^ 2 := sq_pos_of_ne_zero hMdet_ne
    have pos_of_neg_eq_neg : ∀ {A B C x : ℝ},
        A < 0 → 0 < B → 0 < C → A * (B * x) = -C → 0 < x := by
      intro A B C x hA hB hC heq
      by_contra hx
      push Not at hx
      have hBx : B * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le hx
      have hABx : 0 ≤ A * (B * x) := mul_nonneg_of_nonpos_of_nonpos hA.le hBx
      linarith
    have hZ26 : 0 < Z 2 * Z 6 := by
      obtain ⟨hZ0, hZ4, hZ2, hf2⟩ := hform 0 4 2
      obtain ⟨_, _, hZ6, hf6⟩ := hform 0 4 6
      have hd2 :
          Matrix.det ![octaHomogVerts x y 0, octaHomogVerts x y 4, octaHomogVerts x y 2] = -2 := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      have hd6 :
          Matrix.det ![octaHomogVerts x y 0, octaHomogVerts x y 4, octaHomogVerts x y 6] = 2 := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      rw [hd2] at hf2; rw [hd6] at hf6
      have hmul : (orientDet2 (Q 0) (Q 4) (Q 2) * orientDet2 (Q 0) (Q 4) (Q 6)) *
          ((Z 0 * Z 4) ^ 2 * (Z 2 * Z 6)) = -(4 * M.det ^ 2) := by
        calc _ = (orientDet2 (Q 0) (Q 4) (Q 2) * (Z 0 * Z 4 * Z 2)) *
              (orientDet2 (Q 0) (Q 4) (Q 6) * (Z 0 * Z 4 * Z 6)) := by ring
          _ = (M.det * -2) * (M.det * 2) := by rw [hf2, hf6]
          _ = -(4 * M.det ^ 2) := by ring
      have hZ04_sq : 0 < (Z 0 * Z 4) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hZ0 hZ4)
      exact pos_of_neg_eq_neg hsep04 hZ04_sq (by linarith) hmul
    have hZ04 : 0 < Z 0 * Z 4 := by
      obtain ⟨hZ2, hZ6, hZ0, hf0⟩ := hform 2 6 0
      obtain ⟨_, _, hZ4, hf4⟩ := hform 2 6 4
      have hd0 :
          Matrix.det ![octaHomogVerts x y 2, octaHomogVerts x y 6, octaHomogVerts x y 0] = 2 := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      have hd4 :
          Matrix.det ![octaHomogVerts x y 2, octaHomogVerts x y 6, octaHomogVerts x y 4] = -2 := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      rw [hd0] at hf0; rw [hd4] at hf4
      have hmul : (orientDet2 (Q 2) (Q 6) (Q 0) * orientDet2 (Q 2) (Q 6) (Q 4)) *
          ((Z 2 * Z 6) ^ 2 * (Z 0 * Z 4)) = -(4 * M.det ^ 2) := by
        calc _ = (orientDet2 (Q 2) (Q 6) (Q 0) * (Z 2 * Z 6 * Z 0)) *
              (orientDet2 (Q 2) (Q 6) (Q 4) * (Z 2 * Z 6 * Z 4)) := by ring
          _ = (M.det * 2) * (M.det * -2) := by rw [hf0, hf4]
          _ = -(4 * M.det ^ 2) := by ring
      have hZ26_sq : 0 < (Z 2 * Z 6) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hZ2 hZ6)
      exact pos_of_neg_eq_neg hsep26 hZ26_sq (by linarith) hmul
    have hxy_ne : x ^ 2 + y ^ 2 ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      obtain ⟨_, _, _, hf⟩ := hform 1 5 3
      have hd :
          Matrix.det ![octaHomogVerts x y 1, octaHomogVerts x y 5, octaHomogVerts x y 3] = 0 := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts, hx0, hy0]
      rw [hd, mul_zero, mul_eq_zero] at hf
      rcases hf with hq | hZ
      · rw [hq, zero_mul] at hsep15; exact lt_irrefl 0 hsep15
      · obtain ⟨hZ1, hZ5, hZ3, _⟩ := hform 1 5 3
        exact mul_ne_zero (mul_ne_zero hZ1 hZ5) hZ3 hZ
    have hZ37 : 0 < Z 3 * Z 7 := by
      obtain ⟨hZ1, hZ5, hZ3, hf3⟩ := hform 1 5 3
      obtain ⟨_, _, hZ7, hf7⟩ := hform 1 5 7
      have hd3 : Matrix.det ![octaHomogVerts x y 1, octaHomogVerts x y 5, octaHomogVerts x y 3] =
          -2 * (x ^ 2 + y ^ 2) := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      have hd7 : Matrix.det ![octaHomogVerts x y 1, octaHomogVerts x y 5, octaHomogVerts x y 7] =
          2 * (x ^ 2 + y ^ 2) := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      rw [hd3] at hf3; rw [hd7] at hf7
      have hmul : (orientDet2 (Q 1) (Q 5) (Q 3) * orientDet2 (Q 1) (Q 5) (Q 7)) *
          ((Z 1 * Z 5) ^ 2 * (Z 3 * Z 7)) = -(4 * (M.det * (x ^ 2 + y ^ 2)) ^ 2) := by
        calc _ = (orientDet2 (Q 1) (Q 5) (Q 3) * (Z 1 * Z 5 * Z 3)) *
              (orientDet2 (Q 1) (Q 5) (Q 7) * (Z 1 * Z 5 * Z 7)) := by ring
          _ = (M.det * (-2 * (x ^ 2 + y ^ 2))) * (M.det * (2 * (x ^ 2 + y ^ 2))) := by rw [hf3, hf7]
          _ = -(4 * (M.det * (x ^ 2 + y ^ 2)) ^ 2) := by ring
      have hZ15_sq : 0 < (Z 1 * Z 5) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hZ1 hZ5)
      have hpos : 0 < 4 * (M.det * (x ^ 2 + y ^ 2)) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hMdet_ne hxy_ne))
      exact pos_of_neg_eq_neg hsep15 hZ15_sq hpos hmul
    have hZ15 : 0 < Z 1 * Z 5 := by
      obtain ⟨hZ3, hZ7, hZ1, hf1⟩ := hform 3 7 1
      obtain ⟨_, _, hZ5, hf5⟩ := hform 3 7 5
      have hd1 : Matrix.det ![octaHomogVerts x y 3, octaHomogVerts x y 7, octaHomogVerts x y 1] =
          2 * (x ^ 2 + y ^ 2) := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      have hd5 : Matrix.det ![octaHomogVerts x y 3, octaHomogVerts x y 7, octaHomogVerts x y 5] =
          -2 * (x ^ 2 + y ^ 2) := by
        erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
      rw [hd1] at hf1; rw [hd5] at hf5
      have hmul : (orientDet2 (Q 3) (Q 7) (Q 1) * orientDet2 (Q 3) (Q 7) (Q 5)) *
          ((Z 3 * Z 7) ^ 2 * (Z 1 * Z 5)) = -(4 * (M.det * (x ^ 2 + y ^ 2)) ^ 2) := by
        calc _ = (orientDet2 (Q 3) (Q 7) (Q 1) * (Z 3 * Z 7 * Z 1)) *
              (orientDet2 (Q 3) (Q 7) (Q 5) * (Z 3 * Z 7 * Z 5)) := by ring
          _ = (M.det * (2 * (x ^ 2 + y ^ 2))) * (M.det * (-2 * (x ^ 2 + y ^ 2))) := by rw [hf1, hf5]
          _ = -(4 * (M.det * (x ^ 2 + y ^ 2)) ^ 2) := by ring
      have hZ37_sq : 0 < (Z 3 * Z 7) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hZ3 hZ7)
      have hpos : 0 < 4 * (M.det * (x ^ 2 + y ^ 2)) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hMdet_ne hxy_ne))
      exact pos_of_neg_eq_neg hsep37 hZ37_sq hpos hmul
    have hZ_same_sign : ∀ i j : Fin 8, 0 < Z i * Z j := by
      set S := 2 * M 2 2
      have hS_pair : ∀ (a b : ℝ), a + b = S → 0 < a * b → 0 < a * S := by
        intro a b hab hpos
        have ha_ne : a ≠ 0 := left_ne_zero_of_mul hpos.ne'
        have hid : a * S = a ^ 2 + a * b := by rw [← hab]; ring
        rw [hid]
        exact add_pos (sq_pos_of_ne_zero ha_ne) hpos
      have h0S : 0 < Z 0 * S := hS_pair (Z 0) (Z 4) (hZsum 0) hZ04
      have h1S : 0 < Z 1 * S := hS_pair (Z 1) (Z 5) (hZsum 1) hZ15
      have h2S : 0 < Z 2 * S := hS_pair (Z 2) (Z 6) (hZsum 2) hZ26
      have h3S : 0 < Z 3 * S := hS_pair (Z 3) (Z 7) (hZsum 3) hZ37
      have hS_ne : S ≠ 0 := right_ne_zero_of_mul h0S.ne'
      have hS2 : 0 < S ^ 2 := sq_pos_of_ne_zero hS_ne
      have h0_with : ∀ k : ℝ, 0 < k * S → 0 < Z 0 * k := by
        intro k hkS
        have hprod : 0 < (Z 0 * k) * S ^ 2 := by
          have hid : (Z 0 * k) * S ^ 2 = (Z 0 * S) * (k * S) := by ring
          rw [hid]; exact mul_pos h0S hkS
        exact pos_of_mul_pos_left hprod hS2.le
      have h01 : 0 < Z 0 * Z 1 := h0_with (Z 1) h1S
      have h02 : 0 < Z 0 * Z 2 := h0_with (Z 2) h2S
      have h03 : 0 < Z 0 * Z 3 := h0_with (Z 3) h3S
      have h0_pair_of : ∀ (a b : ℝ), 0 < Z 0 * a → 0 < a * b → 0 < Z 0 * b := by
        intro a b h0a hab
        have ha_ne : a ≠ 0 := right_ne_zero_of_mul h0a.ne'
        have hprod : 0 < (Z 0 * b) * a ^ 2 := by
          have hid : (Z 0 * b) * a ^ 2 = (Z 0 * a) * (a * b) := by ring
          rw [hid]; exact mul_pos h0a hab
        exact pos_of_mul_pos_left hprod (sq_pos_of_ne_zero ha_ne).le
      have h05 : 0 < Z 0 * Z 5 := h0_pair_of (Z 1) (Z 5) h01 hZ15
      have h06 : 0 < Z 0 * Z 6 := h0_pair_of (Z 2) (Z 6) h02 hZ26
      have h07 : 0 < Z 0 * Z 7 := h0_pair_of (Z 3) (Z 7) h03 hZ37
      have h00 : 0 < Z 0 * Z 0 := mul_self_pos.mpr (left_ne_zero_of_mul hZ04.ne')
      have h0_all : ∀ i : Fin 8, 0 < Z 0 * Z i := by
        intro i; fin_cases i <;> assumption
      intro i j
      have h0i := h0_all i
      have h0j := h0_all j
      have hZ0_ne : Z 0 ≠ 0 := left_ne_zero_of_mul h00.ne'
      have hprod : 0 < (Z i * Z j) * Z 0 ^ 2 := by
        have hid : (Z i * Z j) * Z 0 ^ 2 = (Z 0 * Z i) * (Z 0 * Z j) := by ring
        rw [hid]; exact mul_pos h0i h0j
      exact pos_of_mul_pos_left hprod (sq_pos_of_ne_zero hZ0_ne).le
    obtain ⟨_, s, hs, hQconv⟩ := hconv
    have hdet_sign : ∀ i j : Fin 8, j ≠ i → j ≠ i + 1 →
        0 < (s * M.det * Z 0) *
          Matrix.det ![octaHomogVerts x y i, octaHomogVerts x y (i + 1), octaHomogVerts x y j] := by
      intro i j hji hji1
      obtain ⟨_, _, _, hf⟩ := hform i (i + 1) j
      have hq := hQconv i j hji hji1
      have hZprod : 0 < Z 0 * (Z i * Z (i + 1) * Z j) := by
        have h1 := hZ_same_sign 0 i
        have h2 := hZ_same_sign (i + 1) j
        nlinarith
      have hid : (s * M.det * Z 0) *
          Matrix.det ![octaHomogVerts x y i, octaHomogVerts x y (i + 1), octaHomogVerts x y j] =
          (s * orientDet2 (Q i) (Q (i + 1)) (Q j)) * (Z 0 * (Z i * Z (i + 1) * Z j)) := by
        calc _ = s * Z 0 * (M.det *
              Matrix.det ![octaHomogVerts x y i, octaHomogVerts x y (i + 1),
                octaHomogVerts x y j]) := by ring
          _ = s * Z 0 * (orientDet2 (Q i) (Q (i + 1)) (Q j) * (Z i * Z (i + 1) * Z j)) := by
              rw [hf]
          _ = _ := by ring
      rw [hid]
      exact mul_pos hq hZprod
    have h02 := hdet_sign 0 2 (by decide) (by decide)
    have h06 := hdet_sign 0 6 (by decide) (by decide)
    have h14 := hdet_sign 1 4 (by decide) (by decide)
    have h07 := hdet_sign 0 7 (by decide) (by decide)
    simp only [Fin.reduceAdd] at h02 h06 h14 h07
    have hd02 : Matrix.det ![octaHomogVerts x y 0, octaHomogVerts x y 1, octaHomogVerts x y 2] =
        x + y - 1 := by erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
    have hd06 : Matrix.det ![octaHomogVerts x y 0, octaHomogVerts x y 1, octaHomogVerts x y 6] =
        y - x + 1 := by erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
    have hd14 : Matrix.det ![octaHomogVerts x y 1, octaHomogVerts x y 2, octaHomogVerts x y 4] =
        x - y + 1 := by erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
    have hd07 : Matrix.det ![octaHomogVerts x y 0, octaHomogVerts x y 1, octaHomogVerts x y 7] =
        (x + y) - (x ^ 2 + y ^ 2) := by
      erw [Matrix.det_fin_three]; simp [octaHomogVerts, octaAffineVerts]; ring
    rw [hd02] at h02; rw [hd06] at h06; rw [hd14] at h14; rw [hd07] at h07
    have hsum_pos : 0 < (s * M.det * Z 0) * 2 := by nlinarith
    have hc_pos : 0 < s * M.det * Z 0 := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith
    · have : 0 < (x + y) - (x ^ 2 + y ^ 2) := by nlinarith
      linarith
  · intro h
    exact ⟨1, octaAffineVerts x y, fun i ↦ by simp,
      isAffineConvexPolygon_octaAffineVerts_of_mem h⟩

end Papers.arxiv_2108_07604
