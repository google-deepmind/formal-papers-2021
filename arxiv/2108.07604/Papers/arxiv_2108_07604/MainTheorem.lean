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

public import Papers.arxiv_2108_07604.CubicOrbitExit
public import Papers.arxiv_2108_07604.OctagonSymmetry

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Rigidity Theorem for `(8, 3)`-Pentagram Orbits (`Theorem 1.2`, ``)

Formalizes Section 3.3 (`3proof.tex:277-340`) and the main theorem of the paper (`1intro.tex:57-71`,
``):
* `theorem_octa`: a two-sided `(8, 3)`-pentagram orbit `{P_j}` starting at a `4`-fold
  rotationally symmetric `8`-gon `P_0` stays projectively convex for all `j ∈ ℤ` iff `P_0` is a
  regular octagon.
* `theorem_octa_part1` & `theorem_octa_part2`: the repaired one-sided characterizations (requiring
  `IsProjectivelyConvexPolygon (P 0)`) matching `3proof.tex:169, 186, 281-294`, equating
  `HasEightFoldDihedralVertexSymmetry (P 0)` with forward convexity (`∀ j ≥ 0`) and
  `HasEightFoldDihedralEdgeSymmetry (P 0)` with backward convexity (`∀ j ≤ 0`).
* Literal source-discrepancy witnesses (`theorem_octa_part1_literal_counterexample`,
  `theorem_octa_part2_literal_counterexample`, `psiPrinted_not_t3Map_invariant`) and positive
  non-vacuity witnesses on the regular, vertex-dihedral, and edge-dihedral octagons.

## Main declarations

* `Papers.arxiv_2108_07604.theorem_octa`: `Theorem 1.2` (``, `1intro.tex:59-61`).
* `Papers.arxiv_2108_07604.theorem_octa_part1`: repaired forward part of `Theorem 1.2` (`(1)`).
* `Papers.arxiv_2108_07604.theorem_octa_part2`: repaired backward part of `Theorem 1.2` (`(2)`).
* `Papers.arxiv_2108_07604.psiPrinted`, `psiPrinted_not_t3Map_invariant`: printed sign typo
  in `\Psi(x, y)` (`2back.tex:84`, `3proof.tex:77`).
* `Papers.arxiv_2108_07604.theorem_octa_part1_literal_counterexample`,
  `Papers.arxiv_2108_07604.theorem_octa_part2_literal_counterexample`: non-convex counterexamples
  to the un-repaired `1intro.tex:63-70` statements.

## Source correspondence

* `1intro.tex` lines 57–71 (``).
* `2back.tex` lines 83–84 (``).
* `3proof.tex` lines 77, 277–340 (``).

## Formalization notes

* `1intro.tex:63-70`: Parts (1) and (2) of `Theorem 1.2` omit the hypothesis that `P_0` is
  projectively convex; literal counterexamples are given by `octaParam (1 / 4) (1 / 4)` and
  `octaParam (3 / 5) (-4 / 5)`. Adding `IsProjectivelyConvexPolygon (P 0)` (used implicitly in
  `3proof.tex:169, 186, 281-294`) makes both parts true (`theorem_octa_part1`,
  `theorem_octa_part2`), while the full `iff` (`theorem_octa`) needs no extra hypothesis.
* `2back.tex:84` and `3proof.tex:77`: print `(x - y)(x^2 - y^2 - 1)/(xy)` instead of
  `(x - y)(x^2 + y^2 - 1)/(xy)` (`psiPrinted_not_t3Map_invariant`).
-/

public section

namespace Papers.arxiv_2108_07604

open Matrix
open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Orbit Equivariance of `octaParam` on `convexOctaRegion` -/

private lemma main_polygon_ext {α : Type*} {n : ℕ} {P Q : Polygon α n}
    (h : ∀ i : Fin n, P i = Q i) : P = Q := by
  cases P; cases Q; congr; exact funext h

private lemma reversePolygon_reversePolygon_main {α : Type*} {n : ℕ} (P : Polygon α n) :
    reversePolygon (reversePolygon P) = P :=
  main_polygon_ext fun i ↦ by simp [reversePolygon_apply, neg_neg]

private lemma mapPolygonProj_reversePolygon_main {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (P : Polygon (ℙ K (Fin 3 → K)) n) :
    reversePolygon (mapPolygonProj g P) = mapPolygonProj g (reversePolygon P) :=
  main_polygon_ext fun i ↦ by simp [reversePolygon_apply, mapPolygonProj_apply]

private lemma mapPolygonProj_shiftPolygon_main {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (c : Fin n)
    (P : Polygon (ℙ K (Fin 3 → K)) n) :
    mapPolygonProj g (shiftPolygon c P) = shiftPolygon c (mapPolygonProj g P) :=
  main_polygon_ext fun i ↦ by simp [shiftPolygon_apply, mapPolygonProj_apply]

private lemma shiftPolygon_shiftPolygon_main {α : Type*} {n : ℕ} (a b : Fin n)
    (P : Polygon α n) :
    shiftPolygon a (shiftPolygon b P) = shiftPolygon (a + b) P :=
  main_polygon_ext fun i ↦ by simp [shiftPolygon_apply, add_assoc]

private lemma reversePolygon_shiftPolygon_main {α : Type*} {n : ℕ} [NeZero n] (c : Fin n)
    (P : Polygon α n) :
    reversePolygon (shiftPolygon c P) = shiftPolygon (-c) (reversePolygon P) :=
  main_polygon_ext fun i ↦ by
    simp only [reversePolygon_apply, shiftPolygon_apply]
    exact congrArg (fun j ↦ P j) (by abel)

private lemma joinPoints_affine_ne_of_orientDet2_ne_zero
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)} (h1 : p₁ ≠ q₁) (h2 : p₂ ≠ q₂)
    (hdet : orientDet2 p₁ q₁ p₂ ≠ 0) :
    joinPoints (affineToRP2 p₁) (affineToRP2 q₁) ≠
      joinPoints (affineToRP2 p₂) (affineToRP2 q₂) := by
  let v₁ : Fin 3 → ℝ := ![p₁ 0, p₁ 1, 1]
  let w₁ : Fin 3 → ℝ := ![q₁ 0, q₁ 1, 1]
  let v₂ : Fin 3 → ℝ := ![p₂ 0, p₂ 1, 1]
  let w₂ : Fin 3 → ℝ := ![q₂ 0, q₂ 1, 1]
  have hc1 : v₁ ⨯₃ w₁ ≠ 0 := by
    intro h0
    apply h1
    have hc0 : p₁ 1 - q₁ 1 = 0 := by simpa [v₁, w₁, crossProduct] using congr_fun h0 0
    have hc1' : q₁ 0 - p₁ 0 = 0 := by simpa [v₁, w₁, crossProduct] using congr_fun h0 1
    ext i; fin_cases i <;> simp <;> linarith
  have hc2 : v₂ ⨯₃ w₂ ≠ 0 := by
    intro h0
    apply h2
    have hc0 : p₂ 1 - q₂ 1 = 0 := by simpa [v₂, w₂, crossProduct] using congr_fun h0 0
    have hc1' : q₂ 0 - p₂ 0 = 0 := by simpa [v₂, w₂, crossProduct] using congr_fun h0 1
    ext i; fin_cases i <;> simp <;> linarith
  intro heq
  simp only [joinPoints_def, affineToRP2_def] at heq
  change (Projectivization.mk ℝ v₁ (affineVec_ne_zero _ _)).cross
      (Projectivization.mk ℝ w₁ (affineVec_ne_zero _ _)) =
    (Projectivization.mk ℝ v₂ (affineVec_ne_zero _ _)).cross
      (Projectivization.mk ℝ w₂ (affineVec_ne_zero _ _)) at heq
  simp only [Projectivization.cross_mk, hc1, hc2, ↓reduceDIte] at heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hc1 hc2).mp heq
  apply hdet
  have hdot1 : dotProduct v₂ (v₁ ⨯₃ w₁) = orientDet2 p₁ q₁ p₂ := by
    simp [v₁, w₁, v₂, dotProduct, crossProduct, orientDet2_def, Fin.sum_univ_three]
    ring
  have hdot2 : dotProduct v₂ (v₂ ⨯₃ w₂) = 0 := by
    simp [v₂, w₂, dotProduct, crossProduct, Fin.sum_univ_three]
    ring
  have hc' : v₁ ⨯₃ w₁ = (c : ℝ) • (v₂ ⨯₃ w₂) := by simpa using hc.symm
  rw [← hdot1, hc', dotProduct_smul, smul_eq_mul, hdot2, mul_zero]

private lemma octaAffineVerts_distinct {x y : ℝ} (h : (x, y) ∈ convexOctaRegion)
    {a b : Fin 8} (hab : a ≠ b) : octaAffineVerts x y a ≠ octaAffineVerts x y b := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, _⟩ := mem_convexOctaRegion_iff.mp h
  intro heq
  have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
  have h1 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) heq
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact hab rfl
    | (simp only [octaAffineVerts_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h0 h1; nlinarith)

private lemma octaParam_nondegenerate_hypotheses {x y : ℝ} (h : (x, y) ∈ convexOctaRegion) :
    (∀ i : Fin 8, octaParam x y i ≠ octaParam x y (i + Fin.ofNat 8 3)) ∧
    (∀ i : Fin 8, joinPoints (octaParam x y i) (octaParam x y (i + Fin.ofNat 8 3)) ≠
      joinPoints (octaParam x y (i + 1)) (octaParam x y (i + 1 + Fin.ofNat 8 3))) ∧
    (∀ i : Fin 8, octaParam x y (i - 1) ≠ octaParam x y i) ∧
    (∀ i : Fin 8, joinPoints (octaParam x y (i - 1)) (octaParam x y i) ≠
      joinPoints (octaParam x y (i - 1 - Fin.ofNat 8 3)) (octaParam x y (i - Fin.ofNat 8 3))) := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp h
  have hdiff_sq : (x - y) ^ 2 < 1 := by
    have hid : (x - y) ^ 2 + (x + y - 1) ^ 2 = 2 * ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) := by ring
    nlinarith [sq_nonneg (x + y - 1)]
  have hxy_lt1 : x - y < 1 := by nlinarith [sq_nonneg (x - y - 1)]
  have hyx_lt1 : y - x < 1 := by nlinarith [sq_nonneg (y - x - 1)]
  have hq1 : 0 < x ^ 2 - x + y ^ 2 + y := by
    have hid : 2 * (x ^ 2 - x + y ^ 2 + y) =
        (x + y - 1) ^ 2 + (x - y - 1) ^ 2 + 2 * (x + y - 1) := by ring
    nlinarith [sq_nonneg (x + y - 1), sq_nonneg (x - y - 1)]
  have hq2 : 0 < x ^ 2 + x + y ^ 2 - y := by
    have hid : 2 * (x ^ 2 + x + y ^ 2 - y) =
        (x + y - 1) ^ 2 + (x - y + 1) ^ 2 + 2 * (x + y - 1) := by ring
    nlinarith [sq_nonneg (x + y - 1), sq_nonneg (x - y + 1)]
  have hk3 : Fin.ofNat 8 3 = (3 : Fin 8) := rfl
  have hdiag : ∀ i : Fin 8, octaParam x y i ≠ octaParam x y (i + Fin.ofNat 8 3) := by
    intro i heq
    have hne : i ≠ i + Fin.ofNat 8 3 := by fin_cases i <;> decide
    exact octaAffineVerts_distinct h hne
      (affineToRP2_injective (by simpa [affineToRP2_octaAffineVerts] using heq))
  have hside : ∀ i : Fin 8, octaParam x y (i - 1) ≠ octaParam x y i := by
    intro i heq
    have hne : i - 1 ≠ i := by fin_cases i <;> decide
    exact octaAffineVerts_distinct h hne
      (affineToRP2_injective (by simpa [affineToRP2_octaAffineVerts] using heq))
  have hlines : ∀ i : Fin 8,
      joinPoints (octaParam x y i) (octaParam x y (i + Fin.ofNat 8 3)) ≠
        joinPoints (octaParam x y (i + 1)) (octaParam x y (i + 1 + Fin.ofNat 8 3)) := by
    intro i
    have hne1 : i ≠ i + Fin.ofNat 8 3 := by fin_cases i <;> decide
    have hne2 : i + 1 ≠ i + 1 + Fin.ofNat 8 3 := by fin_cases i <;> decide
    rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts,
      ← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts]
    refine joinPoints_affine_ne_of_orientDet2_ne_zero
      (octaAffineVerts_distinct h hne1) (octaAffineVerts_distinct h hne2) ?_
    rw [hk3]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, orientDet2_def,
        octaAffineVerts_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      intro h0 <;> nlinarith
  have hnondeg : ∀ i : Fin 8,
      joinPoints (octaParam x y (i - 1)) (octaParam x y i) ≠
        joinPoints (octaParam x y (i - 1 - Fin.ofNat 8 3))
          (octaParam x y (i - Fin.ofNat 8 3)) := by
    intro i
    have hne1 : i - 1 ≠ i := by fin_cases i <;> decide
    have hne2 : i - 1 - Fin.ofNat 8 3 ≠ i - Fin.ofNat 8 3 := by fin_cases i <;> decide
    rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts,
      ← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts]
    refine joinPoints_affine_ne_of_orientDet2_ne_zero
      (octaAffineVerts_distinct h hne1) (octaAffineVerts_distinct h hne2) ?_
    rw [hk3]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub, orientDet2_def,
        octaAffineVerts_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      intro h0 <;> nlinarith
  exact ⟨hdiag, hlines, hside, hnondeg⟩

private def IsOctaShiftSim (P Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) : Prop :=
  ∃ (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (c : Fin 8),
    P = shiftPolygon c (mapPolygonProj (similarityToGL3 S) Q) ∨
    reversePolygon P = shiftPolygon c (mapPolygonProj (similarityToGL3 S) Q)

private lemma isOctaShiftSim_convex_iff {P Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hPQ : IsOctaShiftSim P Q) :
    IsProjectivelyConvexPolygon P ↔ IsProjectivelyConvexPolygon Q := by
  obtain ⟨S, c, heq | hrev⟩ := hPQ
  · rw [heq, isProjectivelyConvexPolygon_shiftPolygon_iff, isProjectivelyConvexPolygon_mapProj_iff]
  · rw [← isProjectivelyConvexPolygon_reversePolygon_iff P, hrev,
      isProjectivelyConvexPolygon_shiftPolygon_iff, isProjectivelyConvexPolygon_mapProj_iff]

private lemma isOctaShiftSim_rawPentagramStep {P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8} {x y : ℝ}
    (hmem : (x, y) ∈ convexOctaRegion) (hP : IsOctaShiftSim P (octaParam x y)) :
    IsOctaShiftSim (rawPentagramStep 3 P)
      (octaParam (t3Map (x, y)).1 (t3Map (x, y)).2) := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos hmem
  obtain ⟨hdiag, hlines, _, _⟩ := octaParam_nondegenerate_hypotheses hmem
  obtain ⟨S', hS'⟩ := octaPentagramStep_octaParam hx hy
  have hraw : rawPentagramStep 3 (octaParam x y) =
      shiftPolygon (-4) (mapPolygonProj (similarityToGL3 S'⁻¹)
        (octaParam (t3Map (x, y)).1 (t3Map (x, y)).2)) := by
    apply main_polygon_ext
    intro i
    have hi := congr_arg (fun Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 ↦
      projTransform (similarityToGL3 S'⁻¹) (Q (i - 4))) hS'
    have hs1 : shiftPolygon 4 (rawPentagramStep 3 (octaParam x y)) (i - 4) =
        rawPentagramStep 3 (octaParam x y) i := by
      simp [shiftPolygon_apply]
    have hs2 : projTransform (similarityToGL3 S'⁻¹)
        (mapPolygonProj (similarityToGL3 S')
          (shiftPolygon 4 (rawPentagramStep 3 (octaParam x y))) (i - 4)) =
        rawPentagramStep 3 (octaParam x y) i := by
      rw [mapPolygonProj_apply, ← projTransform_mul, ← similarityToGL3_mul, inv_mul_cancel,
        similarityToGL3_one, projTransform_one, hs1]
    rw [hs2] at hi
    rw [← hi]
    simp [shiftPolygon_apply, mapPolygonProj_apply, sub_eq_add_neg]
  obtain ⟨S, c, hPQ | hPQ⟩ := hP
  · refine ⟨S * S'⁻¹, c + (-4), Or.inl ?_⟩
    rw [hPQ, rawPentagramStep_shift,
      rawPentagramStep_mapPolygonProj 3 (similarityToGL3 S) (octaParam x y) hdiag hlines,
      hraw, mapPolygonProj_shiftPolygon_main, shiftPolygon_shiftPolygon_main,
      ← mapPolygonProj_mul, ← similarityToGL3_mul]
  · have hP' : P = shiftPolygon (-c) (reversePolygon
        (mapPolygonProj (similarityToGL3 S) (octaParam x y))) := by
      calc P = reversePolygon (reversePolygon P) := (reversePolygon_reversePolygon_main P).symm
        _ = reversePolygon
              (shiftPolygon c (mapPolygonProj (similarityToGL3 S) (octaParam x y))) := by
          rw [hPQ]
        _ = shiftPolygon (-c)
              (reversePolygon (mapPolygonProj (similarityToGL3 S) (octaParam x y))) :=
          reversePolygon_shiftPolygon_main c _
    refine ⟨S * S'⁻¹, -((-c) + (1 + Fin.ofNat 8 3)) + (-4), Or.inr ?_⟩
    rw [hP', rawPentagramStep_shift, rawPentagramStep_reverse,
      rawPentagramStep_mapPolygonProj 3 (similarityToGL3 S) (octaParam x y) hdiag hlines,
      hraw, mapPolygonProj_shiftPolygon_main, ← mapPolygonProj_mul, ← similarityToGL3_mul]
    simp only [shiftPolygon_shiftPolygon_main, reversePolygon_shiftPolygon_main,
      reversePolygon_reversePolygon_main]
    congr 1
    abel

private lemma isOctaShiftSim_rawPentagramInvStep {P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8} {x y : ℝ}
    (hmem : (x, y) ∈ convexOctaRegion) (hP : IsOctaShiftSim P (octaParam x y)) :
    IsOctaShiftSim (rawPentagramInvStep 3 P)
      (octaParam (t3InvMap (x, y)).1 (t3InvMap (x, y)).2) := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos hmem
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp hmem
  have hZ0 : x + y - x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  obtain ⟨_, _, hside, hnondeg⟩ := octaParam_nondegenerate_hypotheses hmem
  obtain ⟨S', hS'⟩ := rawPentagramInvStep_octaParam hx hy hsum.ne' hZ0
  have hraw : rawPentagramInvStep 3 (octaParam x y) =
      mapPolygonProj (similarityToGL3 S'⁻¹)
        (octaParam (t3InvMap (x, y)).1 (t3InvMap (x, y)).2) := by
    rw [hS', ← mapPolygonProj_mul, ← similarityToGL3_mul, inv_mul_cancel, similarityToGL3_one,
      mapPolygonProj_one]
  obtain ⟨S, c, hPQ | hPQ⟩ := hP
  · refine ⟨S * S'⁻¹, c, Or.inl ?_⟩
    rw [hPQ, rawPentagramInvStep_shift,
      rawPentagramInvStep_mapPolygonProj 3 (similarityToGL3 S) (octaParam x y) hside hnondeg,
      hraw, ← mapPolygonProj_mul, ← similarityToGL3_mul]
  · have hP' : P = shiftPolygon (-c) (reversePolygon
        (mapPolygonProj (similarityToGL3 S) (octaParam x y))) := by
      calc P = reversePolygon (reversePolygon P) := (reversePolygon_reversePolygon_main P).symm
        _ = reversePolygon
              (shiftPolygon c (mapPolygonProj (similarityToGL3 S) (octaParam x y))) := by
          rw [hPQ]
        _ = shiftPolygon (-c)
              (reversePolygon (mapPolygonProj (similarityToGL3 S) (octaParam x y))) :=
          reversePolygon_shiftPolygon_main c _
    refine ⟨S * S'⁻¹, -((-c) + -(1 + Fin.ofNat 8 3)), Or.inr ?_⟩
    rw [hP', rawPentagramInvStep_shift, rawPentagramInvStep_reverse,
      rawPentagramInvStep_mapPolygonProj 3 (similarityToGL3 S) (octaParam x y) hside hnondeg,
      hraw, ← mapPolygonProj_mul, ← similarityToGL3_mul]
    simp only [shiftPolygon_shiftPolygon_main, reversePolygon_shiftPolygon_main,
      reversePolygon_reversePolygon_main]

private lemma orbit_forward_eq_iterate {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) (n : ℕ) :
    P (n : ℤ) = (rawPentagramStep 3)^[n] (P 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, hP.1 (n : ℤ) (Int.natCast_nonneg n), ih, Function.iterate_succ_apply']

private lemma orbit_backward_eq_iterate {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) (n : ℕ) :
    P (-(n : ℤ)) = (rawPentagramInvStep 3)^[n] (P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, show -(n : ℤ) + (-1 : ℤ) = -(n : ℤ) - 1 by ring,
      hP.2 (-(n : ℤ)) (by omega), ih, Function.iterate_succ_apply']

private lemma first_nat_exit_of_exists_not_mem (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ)
    (hp : p ∈ convexOctaRegion) (hexit : ∃ m : ℕ, (f^[m]) p ∉ convexOctaRegion) :
    ∃ m : ℕ, 0 < m ∧ (∀ k < m, (f^[k]) p ∈ convexOctaRegion) ∧
      (f^[m]) p ∉ convexOctaRegion := by
  classical
  let m := Nat.find hexit
  have hm_out : (f^[m]) p ∉ convexOctaRegion := Nat.find_spec hexit
  have hm_lt : ∀ k < m, (f^[k]) p ∈ convexOctaRegion :=
    fun k hk ↦ not_not.mp (Nat.find_min hexit hk)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hm_out (by simpa [hm0] using hp)
  exact ⟨m, hm_pos, hm_lt, hm_out⟩

private lemma isOctaShiftSim_forward_orbit {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) {p : ℝ × ℝ} (hP0 : IsOctaShiftSim (P 0) (octaParam p.1 p.2))
    {m : ℕ} (hall : ∀ k < m, (t3Map^[k]) p ∈ convexOctaRegion) :
    IsOctaShiftSim (P (m : ℤ)) (octaParam ((t3Map^[m]) p).1 ((t3Map^[m]) p).2) := by
  induction m with
  | zero => simpa using hP0
  | succ k ih =>
    have hk_all : ∀ j < k, (t3Map^[j]) p ∈ convexOctaRegion :=
      fun j hj ↦ hall j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have ihk := ih hk_all
    have hk_mem := hall k (Nat.lt_succ_self k)
    rw [orbit_forward_eq_iterate hP (k + 1), Function.iterate_succ_apply',
      ← orbit_forward_eq_iterate hP k, Function.iterate_succ_apply']
    exact isOctaShiftSim_rawPentagramStep hk_mem ihk

private lemma isOctaShiftSim_backward_orbit {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) {p : ℝ × ℝ} (hP0 : IsOctaShiftSim (P 0) (octaParam p.1 p.2))
    {m : ℕ} (hall : ∀ k < m, (t3InvMap^[k]) p ∈ convexOctaRegion) :
    IsOctaShiftSim (P (-(m : ℤ))) (octaParam ((t3InvMap^[m]) p).1 ((t3InvMap^[m]) p).2) := by
  induction m with
  | zero => simpa using hP0
  | succ k ih =>
    have hk_all : ∀ j < k, (t3InvMap^[j]) p ∈ convexOctaRegion :=
      fun j hj ↦ hall j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have ihk := ih hk_all
    have hk_mem := hall k (Nat.lt_succ_self k)
    rw [orbit_backward_eq_iterate hP (k + 1), Function.iterate_succ_apply',
      ← orbit_backward_eq_iterate hP k, Function.iterate_succ_apply']
    exact isOctaShiftSim_rawPentagramInvStep hk_mem ihk

/-! ### 2. `Theorem 1.2` (``): Full Statement and Repaired One-Sided Parts -/

/-- **Theorem 1.2, Part (1) (repaired with `IsProjectivelyConvexPolygon (P 0)`,
`1intro.tex:63-65`, `3proof.tex:169, 281-294`)**: for a two-sided `(8, 3)`-pentagram orbit `{P_j}`
starting at a projectively convex `4`-fold rotationally symmetric `8`-gon `P_0`, `P_0` has
`8`-fold dihedral symmetry with symmetry lines containing the vertices if and only if every forward
iterate `P_j` (`j ≥ 0`) is projectively convex. -/
theorem theorem_octa_part1 {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) (h4 : HasFourFoldRotationalSymmetry (P 0))
    (hconv0 : IsProjectivelyConvexPolygon (P 0)) :
    HasEightFoldDihedralVertexSymmetry (P 0) ↔
      ∀ j : ℤ, 0 ≤ j → IsProjectivelyConvexPolygon (P j) := by
  obtain ⟨S₀, x, y, hxy, hnorm⟩ := exists_octaParam_of_fourFold_convex h4 hconv0
  have hP0_sim : IsOctaShiftSim (P 0) (octaParam x y) := by
    refine ⟨S₀, 0, ?_⟩
    have hshift0 : shiftPolygon (0 : Fin 8) (mapPolygonProj (similarityToGL3 S₀) (octaParam x y)) =
        mapPolygonProj (similarityToGL3 S₀) (octaParam x y) :=
      main_polygon_ext fun i ↦ by simp [shiftPolygon_apply]
    simpa [hshift0] using hnorm
  have hvert_iff : HasEightFoldDihedralVertexSymmetry (P 0) ↔ y = x := by
    rcases hnorm with heq | hrev
    · rw [heq, hasEightFoldDihedralVertexSymmetry_mapProj_iff,
        hasEightFoldDihedralVertexSymmetry_octaParam_iff]
    · rw [← hasEightFoldDihedralVertexSymmetry_reversePolygon_iff (P 0), hrev,
        hasEightFoldDihedralVertexSymmetry_mapProj_iff,
        hasEightFoldDihedralVertexSymmetry_octaParam_iff]
  constructor
  · intro hv j hj
    have hyx : y = x := hvert_iff.mp hv
    lift j to ℕ using hj
    have hall : ∀ k : ℕ, (t3Map^[k]) (x, y) ∈ convexOctaRegion := fun k ↦ by
      rw [hyx]
      exact t3Map_diag_iterate_mem_convexOctaRegion (hyx ▸ hxy) k
    have hsim := isOctaShiftSim_forward_orbit hP hP0_sim (m := j) (fun k _ ↦ hall k)
    rw [isOctaShiftSim_convex_iff hsim, isProjectivelyConvexPolygon_octaParam_iff]
    exact hall j
  · intro hfwd
    rw [hvert_iff]
    have hstay : ∀ k : ℕ, (t3Map^[k]) (x, y) ∈ convexOctaRegion := by
      by_contra hex
      push Not at hex
      obtain ⟨m, _, hall_lt, hm_out⟩ := first_nat_exit_of_exists_not_mem t3Map (x, y) hxy hex
      have hsim := isOctaShiftSim_forward_orbit hP hP0_sim hall_lt
      have hm_conv := hfwd (m : ℤ) (Int.natCast_nonneg m)
      rw [isOctaShiftSim_convex_iff hsim, isProjectivelyConvexPolygon_octaParam_iff] at hm_conv
      exact hm_out hm_conv
    have hpsi0 : psi x y = 0 := by
      by_contra h0
      obtain ⟨k, hk⟩ := forward_orbit_exits_convexOctaRegion_of_psi_ne_zero hxy h0
      exact hk (hstay k)
    rcases (psi_eq_zero_iff_of_mem_convexOctaRegion hxy).mp hpsi0 with hyx | hcirc
    · exact hyx
    · by_contra hne_diag
      have hne_pt : (x, y) ≠ (1 / Real.sqrt 2, 1 / Real.sqrt 2) := fun heq ↦
        hne_diag (by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          linarith)
      obtain ⟨m, _, _, hm_out⟩ := exists_forward_exit_circle hxy hcirc hne_pt
      exact hm_out (hstay m)

/-- **Theorem 1.2, Part (2) (repaired with `IsProjectivelyConvexPolygon (P 0)`,
`1intro.tex:66-70`, `3proof.tex:186, 281-294`)**: for a two-sided `(8, 3)`-pentagram orbit `{P_j}`
starting at a projectively convex `4`-fold rotationally symmetric `8`-gon `P_0`, `P_0` has
`8`-fold dihedral symmetry with symmetry lines bisecting the edges if and only if every backward
iterate `P_j` (`j ≤ 0`) is projectively convex. -/
theorem theorem_octa_part2 {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) (h4 : HasFourFoldRotationalSymmetry (P 0))
    (hconv0 : IsProjectivelyConvexPolygon (P 0)) :
    HasEightFoldDihedralEdgeSymmetry (P 0) ↔
      ∀ j : ℤ, j ≤ 0 → IsProjectivelyConvexPolygon (P j) := by
  obtain ⟨S₀, x, y, hxy, hnorm⟩ := exists_octaParam_of_fourFold_convex h4 hconv0
  have hP0_sim : IsOctaShiftSim (P 0) (octaParam x y) := by
    refine ⟨S₀, 0, ?_⟩
    have hshift0 : shiftPolygon (0 : Fin 8) (mapPolygonProj (similarityToGL3 S₀) (octaParam x y)) =
        mapPolygonProj (similarityToGL3 S₀) (octaParam x y) :=
      main_polygon_ext fun i ↦ by simp [shiftPolygon_apply]
    simpa [hshift0] using hnorm
  have hedge_iff : HasEightFoldDihedralEdgeSymmetry (P 0) ↔ x ^ 2 + y ^ 2 = 1 := by
    rcases hnorm with heq | hrev
    · rw [heq, hasEightFoldDihedralEdgeSymmetry_mapProj_iff,
        hasEightFoldDihedralEdgeSymmetry_octaParam_iff]
    · rw [← hasEightFoldDihedralEdgeSymmetry_reversePolygon_iff (P 0), hrev,
        hasEightFoldDihedralEdgeSymmetry_mapProj_iff,
        hasEightFoldDihedralEdgeSymmetry_octaParam_iff]
  constructor
  · intro he j hj
    have hcirc : x ^ 2 + y ^ 2 = 1 := hedge_iff.mp he
    have hj_neg : 0 ≤ -j := by omega
    lift -j to ℕ using hj_neg with k hk
    have hj_eq : j = -(k : ℤ) := by omega
    rw [hj_eq]
    have hall : ∀ n : ℕ, (t3InvMap^[n]) (x, y) ∈ convexOctaRegion := fun n ↦
      (t3InvMap_circle_iterate_mem_convexOctaRegion hxy hcirc n).1
    have hsim := isOctaShiftSim_backward_orbit hP hP0_sim (m := k) (fun n _ ↦ hall n)
    rw [isOctaShiftSim_convex_iff hsim, isProjectivelyConvexPolygon_octaParam_iff]
    exact hall k
  · intro hbwd
    rw [hedge_iff]
    have hstay : ∀ k : ℕ, (t3InvMap^[k]) (x, y) ∈ convexOctaRegion := by
      by_contra hex
      push Not at hex
      obtain ⟨m, _, hall_lt, hm_out⟩ := first_nat_exit_of_exists_not_mem t3InvMap (x, y) hxy hex
      have hsim := isOctaShiftSim_backward_orbit hP hP0_sim hall_lt
      have hm_conv := hbwd (-(m : ℤ)) (by omega)
      rw [isOctaShiftSim_convex_iff hsim, isProjectivelyConvexPolygon_octaParam_iff] at hm_conv
      exact hm_out hm_conv
    have hpsi0 : psi x y = 0 := by
      by_contra h0
      obtain ⟨k, hk⟩ := backward_orbit_exits_convexOctaRegion_of_psi_ne_zero hxy h0
      exact hk (hstay k)
    rcases (psi_eq_zero_iff_of_mem_convexOctaRegion hxy).mp hpsi0 with hyx | hcirc
    · by_contra hne_circ
      have hne_pt : x ≠ 1 / Real.sqrt 2 := by
        intro heq
        apply hne_circ
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs : Real.sqrt 2 ≠ 0 := by positivity
        rw [hyx, heq]
        field_simp [hs]
        nlinarith
      obtain ⟨m, _, _, hm_out⟩ := exists_t3InvMap_exit_diag (hyx ▸ hxy) hne_pt
      exact hm_out (by simpa [hyx] using hstay m)
    · exact hcirc

/-- **Theorem 1.2 (``, `1intro.tex:59-61`, `3proof.tex:280-340`)**: for any two-sided
`(8, 3)`-pentagram orbit `{P_j}` starting at an `8`-gon `P_0` with `4`-fold rotational symmetry,
`P_0` is a regular octagon if and only if every iterate `P_j` (`j ∈ ℤ`) is projectively convex. -/
theorem theorem_octa {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P) (h4 : HasFourFoldRotationalSymmetry (P 0)) :
    IsRegularOctagon (P 0) ↔ ∀ j : ℤ, IsProjectivelyConvexPolygon (P j) := by
  rw [isRegularOctagon_iff_convex_and_dihedral h4]
  constructor
  · rintro ⟨hconv0, hv, he⟩ j
    rcases le_total 0 j with hj | hj
    · exact (theorem_octa_part1 hP h4 hconv0).mp hv j hj
    · exact (theorem_octa_part2 hP h4 hconv0).mp he j hj
  · intro hall
    have hconv0 : IsProjectivelyConvexPolygon (P 0) := hall 0
    refine ⟨hconv0, ?_, ?_⟩
    · exact (theorem_octa_part1 hP h4 hconv0).mpr fun j _ ↦ hall j
    · exact (theorem_octa_part2 hP h4 hconv0).mpr fun j _ ↦ hall j

/-! ### 3. Verified Source-Discrepancy Counterexamples and Intended-Domain Witnesses -/

/-- Printed rational function `((x - y)(x^2 - y^2 - 1))/(xy)` in `2back.tex:84` and `3proof.tex:77`
(sign typo relative to the true conserved integral `psi`). -/
@[expose] noncomputable def psiPrinted (x y : ℝ) : ℝ :=
  (x - y) * (x ^ 2 - y ^ 2 - 1) / (x * y)

/-- The printed rational expression `psiPrinted` (`2back.tex:84`, `3proof.tex:77`) is not
`T_3`-invariant even on `convexOctaRegion`. -/
theorem psiPrinted_not_t3Map_invariant :
    ∃ p ∈ convexOctaRegion,
      (t3Map p).1 ≠ 0 ∧ (t3Map p).2 ≠ 0 ∧ t3Denom p.1 p.2 ≠ 0 ∧
        psiPrinted (t3Map p).1 (t3Map p).2 ≠ psiPrinted p.1 p.2 := by
  refine ⟨(1 / 2, 3 / 4), by rw [mem_convexOctaRegion_iff]; norm_num, ?_⟩
  norm_num [t3Map_def, t3A_def, t3B_def, t3Denom_def, alphaSym_def, betaAlt_def, psiPrinted]

private lemma octaParam_nondeg_of_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd1 : x ^ 2 + y ^ 2 - x + y ≠ 0) (hd2 : 1 + x - y ≠ 0) :
    Function.Injective (octaParam x y).vertices ∧
      (∀ i : Fin 8, octaParam x y i ≠ octaParam x y (i + Fin.ofNat 8 3)) ∧
      (∀ i : Fin 8, octaParam x y (i - 1) ≠ octaParam x y i) ∧
      (∀ i : Fin 8, joinPoints (octaParam x y i) (octaParam x y (i + Fin.ofNat 8 3)) ≠
        joinPoints (octaParam x y (i + 1)) (octaParam x y (i + 1 + Fin.ofNat 8 3))) ∧
      (∀ i : Fin 8, joinPoints (octaParam x y (i - 1)) (octaParam x y i) ≠
        joinPoints (octaParam x y (i - 1 - Fin.ofNat 8 3))
          (octaParam x y (i - Fin.ofNat 8 3))) := by
  have haff_inj : Function.Injective (octaAffineVerts x y).vertices := by
    intro a b heq
    change octaAffineVerts x y a = octaAffineVerts x y b at heq
    have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    have h1 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) heq
    fin_cases a <;> fin_cases b
    all_goals
      first
      | rfl
      | (simp only [octaAffineVerts_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h0 h1
         exfalso
         first | linarith | exact hx (by linarith) | exact hy (by linarith))
  have hinj : Function.Injective (octaParam x y).vertices := fun a b heq ↦
    haff_inj (affineToRP2_injective (by
      rw [affineToRP2_octaAffineVerts, affineToRP2_octaAffineVerts]
      exact heq))
  have hdiag : ∀ i : Fin 8, octaParam x y i ≠ octaParam x y (i + Fin.ofNat 8 3) :=
    fun i heq ↦ (by fin_cases i <;> decide : i ≠ i + Fin.ofNat 8 3) (hinj heq)
  have hside : ∀ i : Fin 8, octaParam x y (i - 1) ≠ octaParam x y i :=
    fun i heq ↦ (by fin_cases i <;> decide : i - 1 ≠ i) (hinj heq)
  have hlines : ∀ i : Fin 8,
      joinPoints (octaParam x y i) (octaParam x y (i + Fin.ofNat 8 3)) ≠
        joinPoints (octaParam x y (i + 1)) (octaParam x y (i + 1 + Fin.ofNat 8 3)) := by
    intro i
    have hne1 : i ≠ i + Fin.ofNat 8 3 := by fin_cases i <;> decide
    have hne2 : i + 1 ≠ i + 1 + Fin.ofNat 8 3 := by fin_cases i <;> decide
    rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts,
      ← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts]
    refine joinPoints_affine_ne_of_orientDet2_ne_zero
      (fun heq ↦ hne1 (haff_inj heq)) (fun heq ↦ hne2 (haff_inj heq)) ?_
    change orientDet2 (octaAffineVerts x y i) (octaAffineVerts x y (i + (3 : Fin 8)))
      (octaAffineVerts x y (i + 1)) ≠ 0
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, orientDet2_def,
        octaAffineVerts_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      first
      | exact fun h0 ↦ hd1 (by linear_combination -h0)
      | exact fun h0 ↦ hd2 (by linear_combination -h0)
  have hnondeg : ∀ i : Fin 8,
      joinPoints (octaParam x y (i - 1)) (octaParam x y i) ≠
        joinPoints (octaParam x y (i - 1 - Fin.ofNat 8 3))
          (octaParam x y (i - Fin.ofNat 8 3)) := by
    intro i
    have hne1 : i - 1 ≠ i := by fin_cases i <;> decide
    have hne2 : i - 1 - Fin.ofNat 8 3 ≠ i - Fin.ofNat 8 3 := by fin_cases i <;> decide
    rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts,
      ← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts]
    refine joinPoints_affine_ne_of_orientDet2_ne_zero
      (fun heq ↦ hne1 (haff_inj heq)) (fun heq ↦ hne2 (haff_inj heq)) ?_
    change orientDet2 (octaAffineVerts x y (i - 1)) (octaAffineVerts x y i)
      (octaAffineVerts x y (i - 1 - (3 : Fin 8))) ≠ 0
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub, orientDet2_def,
        octaAffineVerts_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      first
      | exact fun h0 ↦ hx (by ring_nf at h0; linarith)
      | exact fun h0 ↦ hy (by ring_nf at h0; linarith)
  exact ⟨hinj, hdiag, hside, hlines, hnondeg⟩

/-- Counterexample to the literal un-repaired `1intro.tex:63-65` statement omitting
`IsProjectivelyConvexPolygon (P 0)`: `P₀ = octaParam (1 / 4) (1 / 4)` is non-degenerate with
`4`-fold rotational and `8`-fold dihedral vertex symmetry, yet fails projective convexity already at
`j = 0`. -/
theorem theorem_octa_part1_literal_counterexample :
    let P₀ := octaParam (1 / 4) (1 / 4)
    Function.Injective P₀.vertices ∧
      (∀ i : Fin 8, P₀ i ≠ P₀ (i + Fin.ofNat 8 3)) ∧
      (∀ i : Fin 8, P₀ (i - 1) ≠ P₀ i) ∧
      (∀ i : Fin 8, joinPoints (P₀ i) (P₀ (i + Fin.ofNat 8 3)) ≠
        joinPoints (P₀ (i + 1)) (P₀ (i + 1 + Fin.ofNat 8 3))) ∧
      (∀ i : Fin 8, joinPoints (P₀ (i - 1)) (P₀ i) ≠
        joinPoints (P₀ (i - 1 - Fin.ofNat 8 3)) (P₀ (i - Fin.ofNat 8 3))) ∧
      HasFourFoldRotationalSymmetry P₀ ∧
      HasEightFoldDihedralVertexSymmetry P₀ ∧
      ¬ (∀ j : ℤ, 0 ≤ j → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) := by
  intro P₀
  obtain ⟨hinj, hdiag, hside, hlines, hnondeg⟩ :=
    octaParam_nondeg_of_ne (x := 1 / 4) (y := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hinj, hdiag, hside, hlines, hnondeg, hasFourFoldRotationalSymmetry_octaParam _ _,
    hasEightFoldDihedralVertexSymmetry_octaParam_iff.mpr rfl, fun hfwd ↦ ?_⟩
  have h0 := hfwd 0 le_rfl
  rw [pentagramOrbit_zero, isProjectivelyConvexPolygon_octaParam_iff,
    mem_convexOctaRegion_iff] at h0
  norm_num at h0

/-- Counterexample to the literal un-repaired `1intro.tex:66-70` statement omitting
`IsProjectivelyConvexPolygon (P 0)`: `P₀ = octaParam (3 / 5) (-4 / 5)` is non-degenerate with
`4`-fold rotational and `8`-fold dihedral edge symmetry, yet fails projective convexity already at
`j = 0`. -/
theorem theorem_octa_part2_literal_counterexample :
    let P₀ := octaParam (3 / 5) (-4 / 5)
    Function.Injective P₀.vertices ∧
      (∀ i : Fin 8, P₀ i ≠ P₀ (i + Fin.ofNat 8 3)) ∧
      (∀ i : Fin 8, P₀ (i - 1) ≠ P₀ i) ∧
      (∀ i : Fin 8, joinPoints (P₀ i) (P₀ (i + Fin.ofNat 8 3)) ≠
        joinPoints (P₀ (i + 1)) (P₀ (i + 1 + Fin.ofNat 8 3))) ∧
      (∀ i : Fin 8, joinPoints (P₀ (i - 1)) (P₀ i) ≠
        joinPoints (P₀ (i - 1 - Fin.ofNat 8 3)) (P₀ (i - Fin.ofNat 8 3))) ∧
      HasFourFoldRotationalSymmetry P₀ ∧
      HasEightFoldDihedralEdgeSymmetry P₀ ∧
      ¬ (∀ j : ℤ, j ≤ 0 → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) := by
  intro P₀
  obtain ⟨hinj, hdiag, hside, hlines, hnondeg⟩ :=
    octaParam_nondeg_of_ne (x := 3 / 5) (y := -4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hinj, hdiag, hside, hlines, hnondeg, hasFourFoldRotationalSymmetry_octaParam _ _,
    hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mpr (by norm_num), fun hbwd ↦ ?_⟩
  have h0 := hbwd 0 le_rfl
  rw [pentagramOrbit_zero, isProjectivelyConvexPolygon_octaParam_iff,
    mem_convexOctaRegion_iff] at h0
  norm_num at h0

/-- Intended-domain witness for `theorem_octa`: the regular octagon stays convex for all
`j ∈ ℤ`. -/
theorem theorem_octa_regular_witness :
    let P₀ := octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)
    HasFourFoldRotationalSymmetry P₀ ∧
      IsRegularOctagon P₀ ∧
      ∀ j : ℤ, IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j) := by
  intro P₀
  have h4 := hasFourFoldRotationalSymmetry_octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)
  have hreg : IsRegularOctagon P₀ := by
    rw [isRegularOctagon_def]
    exact ⟨1, Or.inl (by rw [similarityToGL3_one, mapPolygonProj_one])⟩
  exact ⟨h4, hreg,
    (theorem_octa (isPentagramOrbit_pentagramOrbit 3 P₀) h4).mp hreg⟩

/-- Intended-domain witness separating `theorem_octa_part1` from `theorem_octa`: the convex
vertex-dihedral octagon `octaParam (3 / 4) (3 / 4)` stays convex for all `j ≥ 0`, yet exits
convexity in backward time (`j = -1`). -/
theorem theorem_octa_part1_forward_only_witness :
    let P₀ := octaParam (3 / 4) (3 / 4)
    HasFourFoldRotationalSymmetry P₀ ∧
      IsProjectivelyConvexPolygon P₀ ∧
      HasEightFoldDihedralVertexSymmetry P₀ ∧
      (∀ j : ℤ, 0 ≤ j → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) ∧
      ¬ (∀ j : ℤ, j ≤ 0 → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) := by
  intro P₀
  have h4 := hasFourFoldRotationalSymmetry_octaParam (3 / 4) (3 / 4)
  have hmem : (3 / 4, 3 / 4) ∈ convexOctaRegion := by
    rw [mem_convexOctaRegion_iff]; norm_num
  have hconv0 : IsProjectivelyConvexPolygon P₀ :=
    (isProjectivelyConvexPolygon_octaParam_iff _ _).mpr hmem
  have hv : HasEightFoldDihedralVertexSymmetry P₀ :=
    hasEightFoldDihedralVertexSymmetry_octaParam_iff.mpr rfl
  have hfwd := (theorem_octa_part1 (isPentagramOrbit_pentagramOrbit 3 P₀) h4 hconv0).mp hv
  have hnot_bwd : ¬ (∀ j : ℤ, j ≤ 0 → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) := by
    intro hbwd
    have he := (theorem_octa_part2 (isPentagramOrbit_pentagramOrbit 3 P₀) h4 hconv0).mpr hbwd
    have hcirc := hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mp he
    norm_num at hcirc
  exact ⟨h4, hconv0, hv, hfwd, hnot_bwd⟩

/-- Intended-domain witness separating `theorem_octa_part2` from `theorem_octa`: the convex
edge-dihedral octagon `octaParam (3 / 5) (4 / 5)` stays convex for all `j ≤ 0`, yet exits
convexity in forward time. -/
theorem theorem_octa_part2_backward_only_witness :
    let P₀ := octaParam (3 / 5) (4 / 5)
    HasFourFoldRotationalSymmetry P₀ ∧
      IsProjectivelyConvexPolygon P₀ ∧
      HasEightFoldDihedralEdgeSymmetry P₀ ∧
      (∀ j : ℤ, j ≤ 0 → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) ∧
      ¬ (∀ j : ℤ, 0 ≤ j → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) := by
  intro P₀
  have h4 := hasFourFoldRotationalSymmetry_octaParam (3 / 5) (4 / 5)
  have hmem : (3 / 5, 4 / 5) ∈ convexOctaRegion := by
    rw [mem_convexOctaRegion_iff]; norm_num
  have hconv0 : IsProjectivelyConvexPolygon P₀ :=
    (isProjectivelyConvexPolygon_octaParam_iff _ _).mpr hmem
  have he : HasEightFoldDihedralEdgeSymmetry P₀ :=
    hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mpr (by norm_num)
  have hbwd := (theorem_octa_part2 (isPentagramOrbit_pentagramOrbit 3 P₀) h4 hconv0).mp he
  have hnot_fwd : ¬ (∀ j : ℤ, 0 ≤ j → IsProjectivelyConvexPolygon (pentagramOrbit 3 P₀ j)) := by
    intro hfwd
    have hv := (theorem_octa_part1 (isPentagramOrbit_pentagramOrbit 3 P₀) h4 hconv0).mpr hfwd
    have hdiag := hasEightFoldDihedralVertexSymmetry_octaParam_iff.mp hv
    norm_num at hdiag
  exact ⟨h4, hconv0, he, hbwd, hnot_fwd⟩

end Papers.arxiv_2108_07604
