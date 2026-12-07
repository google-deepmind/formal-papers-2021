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

public import Papers.arxiv_2108_07604.OctagonConvexity
public import Papers.arxiv_2108_07604.PentagramMap

/-!
# Rational Formulas, Symmetries, and Conserved Integral `\Psi` of `T_3`

Formalizes Section 3.1 (`3proof.tex:49-131`) for the `(8, 3)`-pentagram map `T_3` and its inverse
`T_3^{-1}` on `4`-fold rotationally symmetric octagons `P(x, y)`.

## Main declarations

* `Papers.arxiv_2108_07604.t3Map`, `t3InvMap`: explicit rational maps `T_3` and `T_3^{-1}`.
* `Papers.arxiv_2108_07604.octaPentagramStep_octaParam`: similarity equivalence between
  `shiftPolygon 4 (rawPentagramStep 3 (octaParam x y))` and `octaParam (t3Map (x, y))`.
* `Papers.arxiv_2108_07604.rawPentagramInvStep_octaParam`: similarity equivalence between
  `rawPentagramInvStep 3 (octaParam x y)` and `octaParam (t3InvMap (x, y))`.
* `Papers.arxiv_2108_07604.dualMap`, `sigma1`, `sigma2`, `t3Map_eq_dualMap_sigma2_sq`,
  `t3Map_dualMap_t3Map`, `t3Map_sigma2_t3Map_sigma2`: projective duality involution `D`,
  coordinate symmetries, and `T_3 = (D ∘ σ₂)²`.
* `Papers.arxiv_2108_07604.psi`: conserved rational integral `\Psi(x, y)` (`2back.tex:83`).

## Source correspondence

* `3proof.tex` lines 49–131 (``).
* `2back.tex` line 83 (``).

## Formalization Notes

* `3proof.tex:93` prints the two coordinates of `D(x, y)` in swapped order (as `dualMapPrinted`),
  for which `D_{printed}^2(2/3, 2/3) = (3/4, 3/4) ≠ (2/3, 2/3)` and `\Psi ∘ D_{printed} = -\Psi`;
  swapping the coordinates gives the true involution `dualMap` satisfying `3proof.tex:91-127`.
* `3proof.tex:77` prints `x^2 - y^2 - 1` in `\Psi(x, y)` vs `x^2 + y^2 - 1` in `2back.tex:83`.
-/

public section

namespace Papers.arxiv_2108_07604

open Matrix
open scoped LinearAlgebra.Projectivization Matrix

private lemma dyn_polygon_ext {α : Type*} {n : ℕ} {P Q : Polygon α n}
    (h : ∀ i : Fin n, P i = Q i) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-! ### 1. Rational Formulas for `T_3` (`3proof.tex:53-68`) -/

/-- Symmetric power sum `\alpha_{ij}(x, y) = x^i y^j + y^i x^j` (`3proof.tex:60`). -/
@[expose] def alphaSym (i j : ℕ) (x y : ℝ) : ℝ := x ^ i * y ^ j + y ^ i * x ^ j

theorem alphaSym_def (i j : ℕ) (x y : ℝ) :
    alphaSym i j x y = x ^ i * y ^ j + y ^ i * x ^ j := rfl

/-- Alternating power difference `\beta_{ij}(x, y) = x^i y^j - y^i x^j` (`3proof.tex:65`). -/
@[expose] def betaAlt (i j : ℕ) (x y : ℝ) : ℝ := x ^ i * y ^ j - y ^ i * x ^ j

theorem betaAlt_def (i j : ℕ) (x y : ℝ) :
    betaAlt i j x y = x ^ i * y ^ j - y ^ i * x ^ j := rfl

/-- Denominator of the rational prefactor `A(x, y)` in `T_3` (`3proof.tex:58`). -/
@[expose] def t3Denom (x y : ℝ) : ℝ :=
  (1 + alphaSym 1 0 x y) *
    (alphaSym 2 0 x y + 2 * alphaSym 3 0 x y + alphaSym 4 0 x y -
      alphaSym 1 1 x y - 2 * alphaSym 1 2 x y + alphaSym 2 2 x y)

theorem t3Denom_def (x y : ℝ) :
    t3Denom x y = (1 + alphaSym 1 0 x y) *
      (alphaSym 2 0 x y + 2 * alphaSym 3 0 x y + alphaSym 4 0 x y -
        alphaSym 1 1 x y - 2 * alphaSym 1 2 x y + alphaSym 2 2 x y) := rfl

theorem t3Denom_factor (x y : ℝ) :
    t3Denom x y = (1 + x + y) *
      ((x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2) := by
  simp only [t3Denom_def, alphaSym_def]; ring

theorem t3Denom_pos_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < t3Denom x y := by
  rw [t3Denom_factor]
  have h1 : 0 < 1 + x + y := by linarith
  have h2 : 0 < (x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2 := by positivity
  exact mul_pos h1 h2

/-- Rational prefactor `A(x, y)` in `T_3` (`3proof.tex:58`). -/
@[expose] noncomputable def t3A (x y : ℝ) : ℝ :=
  (alphaSym 1 0 x y + alphaSym 2 0 x y) / t3Denom x y

theorem t3A_def (x y : ℝ) : t3A x y = (alphaSym 1 0 x y + alphaSym 2 0 x y) / t3Denom x y := rfl

/-- Polynomial `B(x, y) = \beta_{10} + 2\beta_{20} + \beta_{30} + \beta_{12}` (`3proof.tex:64`). -/
@[expose] def t3B (x y : ℝ) : ℝ :=
  betaAlt 1 0 x y + 2 * betaAlt 2 0 x y + betaAlt 3 0 x y + betaAlt 1 2 x y

theorem t3B_def (x y : ℝ) :
    t3B x y = betaAlt 1 0 x y + 2 * betaAlt 2 0 x y + betaAlt 3 0 x y + betaAlt 1 2 x y := rfl

/-- Coordinate formula `T_3(x, y) = (-A x (B - 2xy), A y (B + 2xy))` (`3proof.tex:53-56`). -/
@[expose] noncomputable def t3Map (p : ℝ × ℝ) : ℝ × ℝ :=
  (-t3A p.1 p.2 * p.1 * (t3B p.1 p.2 - 2 * p.1 * p.2),
    t3A p.1 p.2 * p.2 * (t3B p.1 p.2 + 2 * p.1 * p.2))

theorem t3Map_def (p : ℝ × ℝ) :
    t3Map p = (-t3A p.1 p.2 * p.1 * (t3B p.1 p.2 - 2 * p.1 * p.2),
      t3A p.1 p.2 * p.2 * (t3B p.1 p.2 + 2 * p.1 * p.2)) := rfl

private lemma rawPentagramStep3_apply_mk {P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8} (k : Fin 8)
    {u v w z : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hPk : P k = Projectivization.mk ℝ u hu) (hPk3 : P (k + 3) = Projectivization.mk ℝ v hv)
    (hPk1 : P (k + 1) = Projectivization.mk ℝ w hw)
    (hPk4 : P (k + 4) = Projectivization.mk ℝ z hz)
    (huv : u ⨯₃ v ≠ 0) (hwz : w ⨯₃ z ≠ 0) (hres : (u ⨯₃ v) ⨯₃ (w ⨯₃ z) ≠ 0) :
    rawPentagramStep 3 P k = Projectivization.mk ℝ ((u ⨯₃ v) ⨯₃ (w ⨯₃ z)) hres := by
  have hk3 : k + Fin.ofNat 8 3 = k + 3 := rfl
  have hk4 : k + 1 + Fin.ofNat 8 3 = k + 4 := by change k + 1 + 3 = k + 4; abel
  simp only [rawPentagramStep_apply, intersectLines_def, joinPoints_def, hk3, hk4]
  rw [hPk, hPk3, hPk1, hPk4]
  simp only [Projectivization.cross_mk, huv, hwz, hres, ↓reduceDIte]

private lemma rawPentagramInvStep3_apply_mk {Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8} (i : Fin 8)
    {u v w z : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hQm1 : Q (i - 1) = Projectivization.mk ℝ u hu) (hQi : Q i = Projectivization.mk ℝ v hv)
    (hQm4 : Q (i - 4) = Projectivization.mk ℝ w hw)
    (hQm3 : Q (i - 3) = Projectivization.mk ℝ z hz)
    (huv : u ⨯₃ v ≠ 0) (hwz : w ⨯₃ z ≠ 0) (hres : (u ⨯₃ v) ⨯₃ (w ⨯₃ z) ≠ 0) :
    rawPentagramInvStep 3 Q i = Projectivization.mk ℝ ((u ⨯₃ v) ⨯₃ (w ⨯₃ z)) hres := by
  have hi3 : i - Fin.ofNat 8 3 = i - 3 := rfl
  have hi4 : i - 1 - Fin.ofNat 8 3 = i - 4 := by change i - 1 - 3 = i - 4; abel
  simp only [rawPentagramInvStep_apply, intersectLines_def, joinPoints_def, hi3, hi4]
  rw [hQm1, hQi, hQm4, hQm3]
  simp only [Projectivization.cross_mk, huv, hwz, hres, ↓reduceDIte]

private lemma vec3_ne_zero_of_two_ne_zero {v : Fin 3 → ℝ} (hv : v 2 ≠ 0) : v ≠ 0 :=
  fun h ↦ hv (congr_fun h 2)

private lemma octaHomogVerts_val (x y : ℝ) :
    octaHomogVerts x y 0 = ![1, 0, 1] ∧
    octaHomogVerts x y 1 = ![x, y, 1] ∧
    octaHomogVerts x y 2 = ![0, 1, 1] ∧
    octaHomogVerts x y 3 = ![-y, x, 1] ∧
    octaHomogVerts x y 4 = ![-1, 0, 1] ∧
    octaHomogVerts x y 5 = ![-x, -y, 1] ∧
    octaHomogVerts x y 6 = ![0, -1, 1] ∧
    octaHomogVerts x y 7 = ![y, -x, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [octaHomogVerts_def, octaAffineVerts_apply]

private lemma cross_apply (a b : Fin 3 → ℝ) :
    a ⨯₃ b = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := rfl

private lemma cross_apply_two (a b : Fin 3 → ℝ) :
    (a ⨯₃ b) 2 = a 0 * b 1 - a 1 * b 0 := rfl

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl

private lemma cross_octaHomogVerts_three_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (k : Fin 8) : octaHomogVerts x y k ⨯₃ octaHomogVerts x y (k + 3) ≠ 0 := by
  have hv := octaHomogVerts_val x y
  intro hc; have h2 := congr_fun hc 2
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2, cross_apply_two, vec3_zero, vec3_one,
      Pi.zero_apply] at h2 <;>
    ring_nf at h2 <;>
    first | exact hx (by linarith) | exact hy (by linarith)

private lemma cross_octaHomogVerts_one_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (k : Fin 8) : octaHomogVerts x y (k - 1) ⨯₃ octaHomogVerts x y k ≠ 0 := by
  have hv := octaHomogVerts_val x y
  intro hc; have h2 := congr_fun hc 2
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2,
      cross_apply_two, vec3_zero, vec3_one, Pi.zero_apply] at h2 <;>
    ring_nf at h2 <;>
    first | exact hx h2 | exact hy h2

/-- Geometric action of `T_3` on `P(x, y)` (`3proof.tex:49-68`): for `0 < x` and `0 < y`
(in particular for all `(x, y) ∈ convexOctaRegion`),
`shiftPolygon 4 (rawPentagramStep 3 (octaParam x y))` is planar-similar to
`octaParam (t3Map (x, y)).1 (t3Map (x, y)).2`. -/
theorem octaPentagramStep_octaParam {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    AreSimilarPolygons (shiftPolygon 4 (rawPentagramStep 3 (octaParam x y)))
      (octaParam (t3Map (x, y)).1 (t3Map (x, y)).2) := by
  have hv := octaHomogVerts_val x y
  set Z0 := x + y + x ^ 2 + y ^ 2
  set Z1 := 1 + x + y
  set D2 := (x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2
  have hZ0 : 0 < Z0 := by positivity
  have hZ1 : 0 < Z1 := by positivity
  have hD2 : 0 < D2 := by positivity
  have hD2_id : (y ^ 2 + y - x ^ 2 - x) ^ 2 + (2 * x * y) ^ 2 = D2 := by simp only [D2]; ring
  have hden : t3Denom x y = Z1 * D2 := t3Denom_factor x y
  have hS_ne : (Z0 * (y ^ 2 + y - x ^ 2 - x) / D2) ^ 2 + (Z0 * (2 * x * y) / D2) ^ 2 ≠ 0 := by
    have hsq : (Z0 * (y ^ 2 + y - x ^ 2 - x) / D2) ^ 2 + (Z0 * (2 * x * y) / D2) ^ 2 =
        Z0 ^ 2 / D2 := by field_simp [hD2.ne']; rw [← hD2_id]; ring
    rw [hsq]; positivity
  let S := mkSimilarity2D (Z0 * (y ^ 2 + y - x ^ 2 - x) / D2) (Z0 * (2 * x * y) / D2)
    0 0 true hS_ne
  refine ⟨S, dyn_polygon_ext fun i ↦ ?_⟩
  rw [mapPolygonProj_apply, shiftPolygon_apply]
  have hstep : ∀ k : Fin 8,
      ((octaHomogVerts x y k ⨯₃ octaHomogVerts x y (k + 3)) ⨯₃
       (octaHomogVerts x y (k + 1) ⨯₃ octaHomogVerts x y (k + 4))) 2 ≠ 0 := by
    intro k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue,
        hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq] <;>
      first
      | exact fun h0 ↦ hZ0.ne' (by linear_combination h0)
      | exact fun h0 ↦ hZ1.ne' (by linear_combination h0)
  have hraw : ∀ k : Fin 8, rawPentagramStep 3 (octaParam x y) k = Projectivization.mk ℝ
      ((octaHomogVerts x y k ⨯₃ octaHomogVerts x y (k + 3)) ⨯₃
       (octaHomogVerts x y (k + 1) ⨯₃ octaHomogVerts x y (k + 4)))
      (vec3_ne_zero_of_two_ne_zero (hstep k)) := fun k ↦
    rawPentagramStep3_apply_mk k _ _ _ _ (mk_octaHomogVerts x y k).symm
      (mk_octaHomogVerts x y (k + 3)).symm (mk_octaHomogVerts x y (k + 1)).symm
      (mk_octaHomogVerts x y (k + 4)).symm
      (cross_octaHomogVerts_three_ne_zero hx.ne' hy.ne' k)
      (by simpa only [show (k + 1 : Fin 8) + 3 = k + 4 by abel] using
        cross_octaHomogVerts_three_ne_zero hx.ne' hy.ne' (k + 1))
      (vec3_ne_zero_of_two_ne_zero (hstep k))
  rw [hraw (i + 4), projTransform_mk]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      octaParam_apply, affineToRP2XY_def,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2] <;>
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr <;>
    first
    | (refine ⟨Units.mk0 Z0⁻¹ (inv_ne_zero hZ0.ne'), ?_⟩; ext j; fin_cases j <;>
        simp -zeta [S, coe_similarityToGL3_mkSimilarity2D_pos, cross_apply,
          -mul_eq_zero, -inv_eq_zero] <;>
        field_simp [hZ0.ne', hD2.ne'] <;> simp only [Z0, D2] <;> ring1)
    | (refine ⟨Units.mk0 Z1⁻¹ (inv_ne_zero hZ1.ne'), ?_⟩; ext j; fin_cases j <;>
        simp -zeta [S, coe_similarityToGL3_mkSimilarity2D_pos, cross_apply,
          t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden,
          -mul_eq_zero, -inv_eq_zero] <;>
        field_simp [hZ0.ne', hZ1.ne', hD2.ne'] <;> simp only [Z0, Z1] <;> ring1)

/-- Projective convexity of `octaPentagramStep (octaParam x y)` reduces to `t3Map (x, y)`
(`3proof.tex:68`). -/
theorem isProjectivelyConvexPolygon_octaPentagramStep_octaParam_iff
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsProjectivelyConvexPolygon (octaPentagramStep (octaParam x y)) ↔
      IsProjectivelyConvexPolygon (octaParam (t3Map (x, y)).1 (t3Map (x, y)).2) := by
  have h1 : IsProjectivelyConvexPolygon (octaPentagramStep (octaParam x y)) ↔
      IsProjectivelyConvexPolygon (octaPentagramStep^[1] (octaParam x y)) := Iff.rfl
  rw [h1, isProjectivelyConvexPolygon_octaPentagramStep_iterate_iff, Function.iterate_one,
    ← isProjectivelyConvexPolygon_shiftPolygon_iff 4]
  obtain ⟨S, hS⟩ := octaPentagramStep_octaParam hx hy
  rw [hS, isProjectivelyConvexPolygon_mapProj_iff]

/-- Projective convexity of `rawPentagramStep 3 (octaParam x y)` reduces to `t3Map (x, y)`. -/
theorem isProjectivelyConvexPolygon_rawPentagramStep_octaParam_iff
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsProjectivelyConvexPolygon (rawPentagramStep 3 (octaParam x y)) ↔
      IsProjectivelyConvexPolygon (octaParam (t3Map (x, y)).1 (t3Map (x, y)).2) := by
  obtain ⟨S, hS⟩ := octaPentagramStep_octaParam hx hy
  rw [← isProjectivelyConvexPolygon_shiftPolygon_iff 4,
    ← isProjectivelyConvexPolygon_mapProj_iff (similarityToGL3 S), ← hS]

/-! ### 2. Projective Duality, Symmetries, Factorization, and `T_3^{-1}` (`3proof.tex:93-130`) -/

/-- Projective duality involution `D(x, y)` on canonical `4`-fold symmetric octagons
(coordinates corrected from the swapped print order in `3proof.tex:93`). -/
@[expose] noncomputable def dualMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 * (p.1 + p.2 - 1) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1)),
    -p.2 * (p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1)))

theorem dualMap_def (p : ℝ × ℝ) :
    dualMap p =
      (p.2 * (p.1 + p.2 - 1) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1)),
        -p.2 * (p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1))) :=
  rfl

/-- Verbatim coordinate formula printed in `3proof.tex:93` (swapped relative to `dualMap`). -/
@[expose] noncomputable def dualMapPrinted (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 * (p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1)),
    p.2 * (p.1 + p.2 - 1) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1)))

theorem dualMapPrinted_def (p : ℝ × ℝ) :
    dualMapPrinted p =
      (-p.2 * (p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1)),
        p.2 * (p.1 + p.2 - 1) / (p.1 * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2 + 1))) := rfl

/-- The verbatim formula `dualMapPrinted` (`3proof.tex:93`) is not an involution on `ℝ^2` (even
inside `convexOctaRegion`). -/
theorem dualMapPrinted_not_involution :
    ∃ p ∈ convexOctaRegion, dualMapPrinted (dualMapPrinted p) ≠ p :=
  ⟨(2 / 3, 2 / 3), by rw [mem_convexOctaRegion_iff]; norm_num, by norm_num [dualMapPrinted_def]⟩

/-- Coordinate reflection symmetry `\sigma_1(x, y) = (y, x)` (`3proof.tex:108`). -/
@[expose] def sigma1 (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

theorem sigma1_def (p : ℝ × ℝ) : sigma1 p = (p.2, p.1) := rfl

/-- Central inversion symmetry `\sigma_2(x, y) = (-x, -y)` (`3proof.tex:108`). -/
@[expose] def sigma2 (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, -p.2)

theorem sigma2_def (p : ℝ × ℝ) : sigma2 p = (-p.1, -p.2) := rfl

/-- Rational inverse `(8, 3)`-pentagram map `T_3^{-1} = \sigma_2 \circ T_3 \circ \sigma_2`
(`3proof.tex:113`). -/
@[expose] noncomputable def t3InvMap (p : ℝ × ℝ) : ℝ × ℝ := sigma2 (t3Map (sigma2 p))

theorem t3InvMap_def (p : ℝ × ℝ) : t3InvMap p = sigma2 (t3Map (sigma2 p)) := rfl

private lemma sq_sub_one_add_sq_pos {x y : ℝ} (hy : y ≠ 0) :
    0 < x ^ 2 - 2 * x + y ^ 2 + 1 := by
  have h : x ^ 2 - 2 * x + y ^ 2 + 1 = (x - 1) ^ 2 + y ^ 2 := by ring
  rw [h]; positivity

private lemma sq_add_one_add_sq_pos {x y : ℝ} (hy : y ≠ 0) :
    0 < x ^ 2 + 2 * x + y ^ 2 + 1 := by
  have h : x ^ 2 + 2 * x + y ^ 2 + 1 = (x + 1) ^ 2 + y ^ 2 := by ring
  rw [h]; positivity

private lemma dualMap_div {a b d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hq : a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2 ≠ 0) :
    dualMap (a / d, b / d) =
      (b * d * (a + b - d) / (a * (a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2)),
        -b * (a ^ 2 - a * d + b ^ 2 - b * d) / (a * (a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2))) := by
  have hden1 : (a / d) * ((a / d) ^ 2 - 2 * (a / d) + (b / d) ^ 2 + 1) =
      a * (a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2) / d ^ 3 := by field_simp [hd]
  have hden1_ne : a * (a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2) / d ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero ha hq) (pow_ne_zero 3 hd)
  have hden2_ne : a * (a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2) ≠ 0 := mul_ne_zero ha hq
  simp only [dualMap_def, hden1, Prod.mk.injEq]
  constructor <;> · rw [div_eq_div_iff hden1_ne hden2_ne]; field_simp [hd]

private lemma dualMap_sigma2_apply {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dualMap (sigma2 (x, y)) =
      (-y * (x + y + 1) / (x * (x ^ 2 + 2 * x + y ^ 2 + 1)),
        -y * (x ^ 2 + x + y ^ 2 + y) / (x * (x ^ 2 + 2 * x + y ^ 2 + 1))) := by
  have hd : x ^ 2 + 2 * x + y ^ 2 + 1 ≠ 0 := (sq_add_one_add_sq_pos hy).ne'
  have hd' : (-x) ^ 2 - 2 * -x + (-y) ^ 2 + 1 ≠ 0 := by convert hd using 1; ring
  simp only [dualMap_def, sigma2_def, Prod.mk.injEq]
  constructor <;>
    · rw [div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hx) hd') (mul_ne_zero hx hd)]; ring

/-- `D` is an involution (`3proof.tex:91`). -/
theorem dualMap_dualMap {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2 ≠ 0) (h2 : p.1 + p.2 - 1 ≠ 0) :
    dualMap (dualMap p) = p := by
  obtain ⟨x, y⟩ := p; simp only at hx hy h1 h2
  set d := x * (x ^ 2 - 2 * x + y ^ 2 + 1)
  set a := y * (x + y - 1)
  set b := -y * (x ^ 2 - x + y ^ 2 - y)
  have hd : d ≠ 0 := mul_ne_zero hx (sq_sub_one_add_sq_pos hy).ne'
  have ha : a ≠ 0 := mul_ne_zero hy h2
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hy) h1
  have hq : a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2 ≠ 0 := by
    have hid : a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2 = (a - d) ^ 2 + b ^ 2 := by ring
    rw [hid]; positivity
  have hdu : dualMap (x, y) = (a / d, b / d) := rfl
  rw [hdu, dualMap_div ha hd hq, Prod.mk.injEq]
  have hden : a * (a ^ 2 - 2 * a * d + b ^ 2 + d ^ 2) ≠ 0 := mul_ne_zero ha hq
  constructor <;> · rw [div_eq_iff hden]; simp only [a, b, d]; ring

/-- `\sigma_1 T_3 \sigma_1^{-1} = T_3` (`3proof.tex:112`). -/
theorem sigma1_t3Map_sigma1 (p : ℝ × ℝ) : sigma1 (t3Map (sigma1 p)) = t3Map p := by
  obtain ⟨x, y⟩ := p
  have hd : t3Denom y x = t3Denom x y := by simp only [t3Denom_factor]; ring
  simp only [sigma1_def, t3Map_def, t3A_def, hd, t3B_def, alphaSym_def, betaAlt_def, Prod.mk.injEq]
  constructor <;> ring

private lemma t3Denom_ne_zero_of_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : x + y + 1 ≠ 0) :
    t3Denom x y ≠ 0 := by
  rw [t3Denom_factor]
  refine mul_ne_zero (fun h0 ↦ h1 (by linear_combination h0)) fun hq ↦ ?_
  have hfactor : (x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2 =
      (y ^ 2 + y - x ^ 2 - x) ^ 2 + (2 * x * y) ^ 2 := by ring
  have h2xy : 2 * x * y ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hx) hy
  have hpos : 0 < (y ^ 2 + y - x ^ 2 - x) ^ 2 + (2 * x * y) ^ 2 := by positivity
  exact hpos.ne' (hfactor ▸ hq)

/-- Factorization `T_3 = (D \circ \sigma_2)^2` (`3proof.tex:119`). -/
theorem t3Map_eq_dualMap_sigma2_sq {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 + p.2 + 1 ≠ 0) (h2 : p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 ≠ 0) :
    (dualMap ∘ sigma2)^[2] p = t3Map p := by
  obtain ⟨x, y⟩ := p; simp only at hx hy h1 h2
  set d := x * (x ^ 2 + 2 * x + y ^ 2 + 1)
  set a := -y * (x + y + 1)
  set b := -y * (x ^ 2 + x + y ^ 2 + y)
  have hd : d ≠ 0 := mul_ne_zero hx (sq_add_one_add_sq_pos hy).ne'
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hy) h1
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hy) h2
  have hq : (-a) ^ 2 - 2 * (-a) * d + (-b) ^ 2 + d ^ 2 ≠ 0 := by
    have hid : (-a) ^ 2 - 2 * (-a) * d + (-b) ^ 2 + d ^ 2 = (-a - d) ^ 2 + (-b) ^ 2 := by ring
    have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
    rw [hid]; positivity
  have hden_ne : t3Denom x y ≠ 0 := t3Denom_ne_zero_of_ne hx hy h1
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [dualMap_sigma2_apply hx hy]
  change dualMap (sigma2 (a / d, b / d)) = t3Map (x, y)
  have hsig : sigma2 (a / d, b / d) = (-a / d, -b / d) := by simp only [sigma2_def, neg_div]
  rw [hsig, dualMap_div (neg_ne_zero.mpr ha) hd hq]
  simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, Prod.mk.injEq,
    t3Denom_factor]
  have hdenL : -a * ((-a) ^ 2 - 2 * (-a) * d + (-b) ^ 2 + d ^ 2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr ha) hq
  have hdenR : (1 + x + y) * ((x - y) ^ 2 + 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2) ≠ 0 :=
    (t3Denom_factor x y) ▸ hden_ne
  constructor
  · rw [← neg_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hdenL hdenR]
    simp only [a, b, d]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hdenL hdenR]
    simp only [a, b, d]; ring

private lemma dualMap_sigma2_nonvanish_of_t3Map {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 + p.2 + 1 ≠ 0) (h2 : p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 ≠ 0)
    (hx' : (t3Map p).1 ≠ 0) (hy' : (t3Map p).2 ≠ 0) :
    let u := dualMap (sigma2 p)
    u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 + 1 ≠ 0 ∧ u.1 ^ 2 + u.1 + u.2 ^ 2 + u.2 ≠ 0 ∧
      dualMap (t3Map p) = sigma2 u := by
  have hfac := t3Map_eq_dualMap_sigma2_sq hx hy h1 h2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply] at hfac
  obtain ⟨x, y⟩ := p; simp only at hx hy h1 h2
  set u := dualMap (sigma2 (x, y))
  have hdx : x * (x ^ 2 + 2 * x + y ^ 2 + 1) ≠ 0 :=
    mul_ne_zero hx (sq_add_one_add_sq_pos hy).ne'
  have hu_eq : u = (-y * (x + y + 1) / (x * (x ^ 2 + 2 * x + y ^ 2 + 1)),
      -y * (x ^ 2 + x + y ^ 2 + y) / (x * (x ^ 2 + 2 * x + y ^ 2 + 1))) :=
    dualMap_sigma2_apply hx hy
  have hu1 : u.1 ≠ 0 := by rw [hu_eq]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) h1) hdx
  have hu2 : u.2 ≠ 0 := by rw [hu_eq]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) h2) hdx
  have hdu := dualMap_sigma2_apply hu1 hu2
  rw [← hfac] at hx' hy'
  have hu3 : u.1 + u.2 + 1 ≠ 0 := by
    intro h0; apply hx'; rw [hdu]; simp only [h0, mul_zero, zero_div]
  have hu4 : u.1 ^ 2 + u.1 + u.2 ^ 2 + u.2 ≠ 0 := by
    intro h0; apply hy'; rw [hdu]; simp only [h0, mul_zero, zero_div]
  have hdd_su : dualMap (dualMap (sigma2 u)) = sigma2 u :=
    dualMap_dualMap (neg_ne_zero.mpr hu1) (neg_ne_zero.mpr hu2)
      (by simp only [sigma2_def]; exact fun h0 ↦ hu4 (by linear_combination h0))
      (by simp only [sigma2_def]; exact fun h0 ↦ hu3 (by linear_combination -h0))
  exact ⟨hu1, hu2, hu3, hu4, by rw [← hfac]; exact hdd_su⟩

/-- `T_3 \circ D \circ T_3 = D` (`3proof.tex:98`), i.e., `D T_3 D^{-1} = T_3^{-1}`. -/
theorem t3Map_dualMap_t3Map {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 + p.2 + 1 ≠ 0) (h2 : p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 ≠ 0)
    (hx' : (t3Map p).1 ≠ 0) (hy' : (t3Map p).2 ≠ 0)
    (h3 : (dualMap (t3Map p)).1 + (dualMap (t3Map p)).2 + 1 ≠ 0)
    (h4 : (dualMap (t3Map p)).1 ^ 2 + (dualMap (t3Map p)).1 +
      (dualMap (t3Map p)).2 ^ 2 + (dualMap (t3Map p)).2 ≠ 0) :
    t3Map (dualMap (t3Map p)) = dualMap p := by
  set u := dualMap (sigma2 p)
  obtain ⟨hu1, hu2, _, _, hdt⟩ := dualMap_sigma2_nonvanish_of_t3Map hx hy h1 h2 hx' hy'
  rw [hdt] at h3 h4
  have hdu : dualMap u = sigma2 p :=
    dualMap_dualMap (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hy)
      (by simp only [sigma2_def]; exact fun h0 ↦ h2 (by linear_combination h0))
      (by simp only [sigma2_def]; exact fun h0 ↦ h1 (by linear_combination -h0))
  have hfac2 := t3Map_eq_dualMap_sigma2_sq (neg_ne_zero.mpr hu1) (neg_ne_zero.mpr hu2) h3 h4
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply] at hfac2
  have hs2u : sigma2 (sigma2 u) = u := by obtain ⟨a, b⟩ := u; simp [sigma2_def]
  have hs2p : sigma2 (sigma2 p) = p := by obtain ⟨a, b⟩ := p; simp [sigma2_def]
  rw [hdt, ← hfac2, hs2u, hdu, hs2p]

/-- Positive-quadrant form of `t3Map_dualMap_t3Map`. -/
theorem t3Map_dualMap_t3Map_of_pos {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2)
    (hx' : (t3Map p).1 ≠ 0) (hy' : (t3Map p).2 ≠ 0) :
    t3Map (dualMap (t3Map p)) = dualMap p := by
  have h1 : p.1 + p.2 + 1 ≠ 0 := by linarith
  have h2 : p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 ≠ 0 := by positivity
  obtain ⟨_, _, _, _, hdt⟩ := dualMap_sigma2_nonvanish_of_t3Map hx.ne' hy.ne' h1 h2 hx' hy'
  have hsu_pos : 0 < -(dualMap (sigma2 p)).1 ∧ 0 < -(dualMap (sigma2 p)).2 := by
    obtain ⟨x, y⟩ := p; simp only at hx hy
    have hd : 0 < x * (x ^ 2 + 2 * x + y ^ 2 + 1) := by positivity
    rw [dualMap_sigma2_apply hx.ne' hy.ne']
    constructor
    · rw [neg_div']
      exact div_pos (by nlinarith) hd
    · rw [neg_div']
      exact div_pos (by nlinarith) hd
  have h3 : (dualMap (t3Map p)).1 + (dualMap (t3Map p)).2 + 1 ≠ 0 := by
    rw [hdt]
    change -(dualMap (sigma2 p)).1 + -(dualMap (sigma2 p)).2 + 1 ≠ 0
    linarith [hsu_pos.1, hsu_pos.2]
  have h4 : (dualMap (t3Map p)).1 ^ 2 + (dualMap (t3Map p)).1 +
      (dualMap (t3Map p)).2 ^ 2 + (dualMap (t3Map p)).2 ≠ 0 := by
    rw [hdt]
    change (-(dualMap (sigma2 p)).1) ^ 2 + -(dualMap (sigma2 p)).1 +
      (-(dualMap (sigma2 p)).2) ^ 2 + -(dualMap (sigma2 p)).2 ≠ 0
    nlinarith [hsu_pos.1, hsu_pos.2]
  exact t3Map_dualMap_t3Map hx.ne' hy.ne' h1 h2 hx' hy' h3 h4

/-- `\sigma_2 T_3 \sigma_2^{-1} = T_3^{-1}` (`3proof.tex:113`), i.e.,
`T_3 \sigma_2 T_3 \sigma_2 = id`. -/
theorem t3Map_sigma2_t3Map_sigma2 {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 + p.2 - 1 ≠ 0) (h2 : p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2 ≠ 0)
    (hx' : (t3InvMap p).1 ≠ 0) (hy' : (t3InvMap p).2 ≠ 0)
    (h1' : (t3InvMap p).1 + (t3InvMap p).2 + 1 ≠ 0)
    (h2' : (t3InvMap p).1 ^ 2 + (t3InvMap p).1 + (t3InvMap p).2 ^ 2 + (t3InvMap p).2 ≠ 0) :
    t3Map (sigma2 (t3Map (sigma2 p))) = p := by
  have hs1 : (sigma2 p).1 ≠ 0 := by simp [sigma2_def, hx]
  have hs2 : (sigma2 p).2 ≠ 0 := by simp [sigma2_def, hy]
  have hs3 : (sigma2 p).1 + (sigma2 p).2 + 1 ≠ 0 := by
    simp only [sigma2_def]; exact fun h0 ↦ h1 (by linear_combination -h0)
  have hs4 : (sigma2 p).1 ^ 2 + (sigma2 p).1 + (sigma2 p).2 ^ 2 + (sigma2 p).2 ≠ 0 := by
    simp only [sigma2_def]; exact fun h0 ↦ h2 (by linear_combination h0)
  have hfac := t3Map_eq_dualMap_sigma2_sq hs1 hs2 hs3 hs4
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    show sigma2 (sigma2 p) = p by obtain ⟨a, b⟩ := p; simp [sigma2_def]] at hfac
  have hdd := dualMap_dualMap hx hy h2 h1
  set v := sigma2 (dualMap p)
  have hinv_eq : t3InvMap p = sigma2 (dualMap v) := by rw [t3InvMap_def, ← hfac]
  have hfac2 := t3Map_eq_dualMap_sigma2_sq hx' hy' h1' h2'
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply] at hfac2
  rw [hinv_eq] at hx' hy'
  have hv1 : v.1 ≠ 0 := by
    obtain ⟨x, y⟩ := p; simp only at hx hy h1 h2
    have hd : x * (x ^ 2 - 2 * x + y ^ 2 + 1) ≠ 0 :=
      mul_ne_zero hx (sq_sub_one_add_sq_pos hy).ne'
    simp only [v, sigma2_def, dualMap_def]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hy h1) hd)
  have hv2 : v.2 ≠ 0 := by
    obtain ⟨x, y⟩ := p; simp only at hx hy h1 h2
    have hd : x * (x ^ 2 - 2 * x + y ^ 2 + 1) ≠ 0 :=
      mul_ne_zero hx (sq_sub_one_add_sq_pos hy).ne'
    simp only [v, sigma2_def, dualMap_def]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) h2) hd)
  have hv3 : v.1 ^ 2 - v.1 + v.2 ^ 2 - v.2 ≠ 0 := fun h0 ↦
    hy' (by simp only [sigma2_def, dualMap_def, h0, neg_zero, mul_zero, zero_div])
  have hv4 : v.1 + v.2 - 1 ≠ 0 := fun h0 ↦
    hx' (by simp only [sigma2_def, dualMap_def, h0, mul_zero, zero_div, neg_zero])
  have hs2dv : sigma2 (sigma2 (dualMap v)) = dualMap v := by
    obtain ⟨a, b⟩ := dualMap v; simp [sigma2_def]
  have hs2dp : sigma2 v = dualMap p := by
    simp only [v]; obtain ⟨a, b⟩ := dualMap p; simp [sigma2_def]
  rw [← t3InvMap_def, ← hfac2, hinv_eq, hs2dv, dualMap_dualMap hv1 hv2 hv3 hv4, hs2dp, hdd]

theorem t3Denom_neg_lt_zero {x y : ℝ} (h : (x, y) ∈ convexOctaRegion) :
    t3Denom (-x) (-y) < 0 := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, _⟩ := mem_convexOctaRegion_iff.mp h
  rw [t3Denom_factor]
  have h1 : 1 + -x + -y < 0 := by linarith
  have h2 : (-x - -y) ^ 2 + 2 * (-x + -y) * (-x - -y) ^ 2 + ((-x) ^ 2 + (-y) ^ 2) ^ 2 =
      (y ^ 2 - y - x ^ 2 + x) ^ 2 + (2 * x * y) ^ 2 := by ring
  have h2_pos : 0 < (-x - -y) ^ 2 + 2 * (-x + -y) * (-x - -y) ^ 2 +
      ((-x) ^ 2 + (-y) ^ 2) ^ 2 := by
    rw [h2]
    have hxy : 0 < (2 * x * y) ^ 2 := sq_pos_of_ne_zero (by positivity)
    positivity
  exact mul_neg_of_neg_of_pos h1 h2_pos

/-- On `convexOctaRegion`, `T_3^{-1}(x, y)` has strictly positive coordinates. -/
theorem t3InvMap_pos_of_mem_convexOctaRegion {x y : ℝ} (h : (x, y) ∈ convexOctaRegion) :
    0 < (t3InvMap (x, y)).1 ∧ 0 < (t3InvMap (x, y)).2 := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp h
  have hZ0' : 0 < x + y - x ^ 2 - y ^ 2 := by nlinarith
  have hA_pos : 0 < t3A (-x) (-y) := by
    have hnum : alphaSym 1 0 (-x) (-y) + alphaSym 2 0 (-x) (-y) = -(x + y - x ^ 2 - y ^ 2) := by
      simp only [alphaSym_def]; ring
    rw [t3A_def, hnum]
    exact div_pos_of_neg_of_neg (by linarith) (t3Denom_neg_lt_zero h)
  have hdiff_sq : (x - y) ^ 2 < 1 := by
    have hid : (x - y) ^ 2 + (x + y - 1) ^ 2 = 2 * ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) := by ring
    nlinarith [sq_nonneg (x + y - 1)]
  have h1pd : 0 < 1 + (x - y) := by nlinarith [sq_nonneg (x - y + 1)]
  have h1md : 0 < 1 - (x - y) := by nlinarith [sq_nonneg (x - y - 1)]
  have hu : 0 < x + y - 1 := by linarith
  have hB_neg : t3B (-x) (-y) - 2 * (-x) * (-y) < 0 := by
    have hid : 2 * (t3B (-x) (-y) - 2 * (-x) * (-y)) =
        -((1 + (x - y)) * (x + y - 1) ^ 2 + 2 * (1 - (x - y)) * (x + y - 1) +
          (1 - (x - y)) ^ 2 * (1 + (x - y))) := by simp only [t3B_def, betaAlt_def]; ring
    have hpos : 0 < (1 + (x - y)) * (x + y - 1) ^ 2 + 2 * (1 - (x - y)) * (x + y - 1) +
        (1 - (x - y)) ^ 2 * (1 + (x - y)) := by positivity
    linarith
  have hB_pos : 0 < t3B (-x) (-y) + 2 * (-x) * (-y) := by
    have hid : 2 * (t3B (-x) (-y) + 2 * (-x) * (-y)) =
        (1 - (x - y)) * (x + y - 1) ^ 2 + 2 * (1 + (x - y)) * (x + y - 1) +
          (1 + (x - y)) ^ 2 * (1 - (x - y)) := by simp only [t3B_def, betaAlt_def]; ring
    have hpos : 0 < (1 - (x - y)) * (x + y - 1) ^ 2 + 2 * (1 + (x - y)) * (x + y - 1) +
        (1 + (x - y)) ^ 2 * (1 - (x - y)) := by positivity
    linarith
  simp only [t3InvMap_def, sigma2_def, t3Map_def]
  exact ⟨by nlinarith [mul_pos hA_pos hx], by nlinarith [mul_pos hA_pos hy]⟩

theorem t3Map_t3InvMap_of_mem_convexOctaRegion {x y : ℝ} (h : (x, y) ∈ convexOctaRegion) :
    t3Map (t3InvMap (x, y)) = (x, y) := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp h
  obtain ⟨hx', hy'⟩ := t3InvMap_pos_of_mem_convexOctaRegion h
  exact t3Map_sigma2_t3Map_sigma2 hx.ne' hy.ne' (by dsimp; linarith) (by dsimp; nlinarith)
    hx'.ne' hy'.ne' (by linarith) (by positivity)

/-- Geometric action of `T_3^{-1}` on `P(x, y)` (`3proof.tex:113`): for `0 < x`, `0 < y`,
`x + y ≠ 1`, and `x + y - x^2 - y^2 ≠ 0` (in particular for all `(x, y) ∈ convexOctaRegion`),
`rawPentagramInvStep 3 (octaParam x y)` is planar-similar to
`octaParam (t3InvMap (x, y)).1 (t3InvMap (x, y)).2`. -/
theorem rawPentagramInvStep_octaParam {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsum : x + y ≠ 1) (hZ0 : x + y - x ^ 2 - y ^ 2 ≠ 0) :
    AreSimilarPolygons (rawPentagramInvStep 3 (octaParam x y))
      (octaParam (t3InvMap (x, y)).1 (t3InvMap (x, y)).2) := by
  set Z0' := x + y - x ^ 2 - y ^ 2
  set Z1' := 1 - x - y
  set D2' := (x - y) ^ 2 - 2 * (x + y) * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2
  have hZ0' : Z0' ≠ 0 := hZ0
  have hZ1' : Z1' ≠ 0 := fun h0 ↦ hsum (by linear_combination -h0)
  have hD2'_id : (y ^ 2 - y - x ^ 2 + x) ^ 2 + (2 * x * y) ^ 2 = D2' := by simp only [D2']; ring
  have hD2' : 0 < D2' := by
    rw [← hD2'_id]
    have hxy : 0 < (2 * x * y) ^ 2 := sq_pos_of_ne_zero (by positivity)
    positivity
  have hden : t3Denom (-x) (-y) = Z1' * D2' := by
    rw [t3Denom_factor]; simp only [Z1', D2']; ring
  have hS_ne : (Z0' * (y ^ 2 - y - x ^ 2 + x) / D2') ^ 2 +
      (Z0' * (2 * x * y) / D2') ^ 2 ≠ 0 := by
    have hsq : (Z0' * (y ^ 2 - y - x ^ 2 + x) / D2') ^ 2 + (Z0' * (2 * x * y) / D2') ^ 2 =
        Z0' ^ 2 / D2' := by field_simp [hD2'.ne']; rw [← hD2'_id]; ring
    rw [hsq]; exact div_ne_zero (pow_ne_zero 2 hZ0') hD2'.ne'
  have hv := octaHomogVerts_val x y
  let S := mkSimilarity2D (Z0' * (y ^ 2 - y - x ^ 2 + x) / D2')
    (Z0' * (2 * x * y) / D2') 0 0 true hS_ne
  refine ⟨S, dyn_polygon_ext fun i ↦ ?_⟩
  rw [mapPolygonProj_apply]
  have hstep : ∀ k : Fin 8,
      ((octaHomogVerts x y (k - 1) ⨯₃ octaHomogVerts x y k) ⨯₃
       (octaHomogVerts x y (k - 4) ⨯₃ octaHomogVerts x y (k - 3))) 2 ≠ 0 := by
    intro k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub, Fin.isValue,
        hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq] <;>
      first
      | exact fun h0 ↦ hZ0' (by linear_combination -h0)
      | exact fun h0 ↦ hZ1' (by linear_combination h0)
  have hraw : ∀ k : Fin 8, rawPentagramInvStep 3 (octaParam x y) k = Projectivization.mk ℝ
      ((octaHomogVerts x y (k - 1) ⨯₃ octaHomogVerts x y k) ⨯₃
       (octaHomogVerts x y (k - 4) ⨯₃ octaHomogVerts x y (k - 3)))
      (vec3_ne_zero_of_two_ne_zero (hstep k)) := fun k ↦
    rawPentagramInvStep3_apply_mk k _ _ _ _ (mk_octaHomogVerts x y (k - 1)).symm
      (mk_octaHomogVerts x y k).symm (mk_octaHomogVerts x y (k - 4)).symm
      (mk_octaHomogVerts x y (k - 3)).symm
      (cross_octaHomogVerts_one_ne_zero hx.ne' hy.ne' k)
      (by simpa only [show (k - 3 : Fin 8) - 1 = k - 4 by abel] using
        cross_octaHomogVerts_one_ne_zero hx.ne' hy.ne' (k - 3))
      (vec3_ne_zero_of_two_ne_zero (hstep k))
  rw [hraw i, projTransform_mk]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub,
      octaParam_apply, affineToRP2XY_def,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2] <;>
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr <;>
    first
    | (refine ⟨Units.mk0 (-Z0')⁻¹ (inv_ne_zero (neg_ne_zero.mpr hZ0')), ?_⟩; ext j; fin_cases j <;>
        simp -zeta [S, coe_similarityToGL3_mkSimilarity2D_pos, cross_apply,
          -mul_eq_zero, -inv_eq_zero] <;>
        field_simp [hZ0', hD2'.ne'] <;> simp only [Z0', D2'] <;> ring1)
    | (refine ⟨Units.mk0 Z1'⁻¹ (inv_ne_zero hZ1'), ?_⟩; ext j; fin_cases j <;>
        simp -zeta [S, coe_similarityToGL3_mkSimilarity2D_pos, cross_apply,
          t3InvMap_def, sigma2_def, t3Map_def, t3A_def, t3B_def,
          alphaSym_def, betaAlt_def, hden, -mul_eq_zero, -inv_eq_zero] <;>
        field_simp [hZ0', hZ1', hD2'.ne'] <;> simp only [Z0', Z1'] <;> ring1)

/-- Projective convexity of `rawPentagramInvStep 3 (octaParam x y)` reduces to `t3InvMap (x, y)`
on `convexOctaRegion`. -/
theorem isProjectivelyConvexPolygon_rawPentagramInvStep_octaParam_iff {x y : ℝ}
    (h : (x, y) ∈ convexOctaRegion) :
    IsProjectivelyConvexPolygon (rawPentagramInvStep 3 (octaParam x y)) ↔
      IsProjectivelyConvexPolygon (octaParam (t3InvMap (x, y)).1 (t3InvMap (x, y)).2) := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp h
  have hZ0 : x + y - x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  obtain ⟨S, hS⟩ := rawPentagramInvStep_octaParam hx hy hsum.ne' hZ0
  rw [← isProjectivelyConvexPolygon_mapProj_iff (similarityToGL3 S), ← hS]

/-! ### 3. Conserved Rational Integral `\Psi(x, y)` (`2back.tex:83`, `3proof.tex:75-79`) -/

/-- Conserved rational integral `\Psi(x, y) = (x - y)(x^2 + y^2 - 1) / (xy)` (`2back.tex:83`). -/
@[expose] noncomputable def psi (x y : ℝ) : ℝ := (x - y) * (x ^ 2 + y ^ 2 - 1) / (x * y)

theorem psi_def (x y : ℝ) : psi x y = (x - y) * (x ^ 2 + y ^ 2 - 1) / (x * y) := rfl

theorem psi_sigma1 (p : ℝ × ℝ) : psi (sigma1 p).1 (sigma1 p).2 = -psi p.1 p.2 := by
  simp only [sigma1_def, psi_def]; ring

theorem psi_sigma2 (p : ℝ × ℝ) : psi (sigma2 p).1 (sigma2 p).2 = -psi p.1 p.2 := by
  simp only [sigma2_def, psi_def]; ring

private lemma psi_div {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    psi (a / d) (b / d) = (a - b) * (a ^ 2 + b ^ 2 - d ^ 2) / (a * b * d) := by
  simp only [psi_def]
  rw [div_eq_div_iff (mul_ne_zero (div_ne_zero ha hd) (div_ne_zero hb hd))
    (mul_ne_zero (mul_ne_zero ha hb) hd)]
  field_simp [hd]

theorem psi_dualMap {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 ^ 2 - p.1 + p.2 ^ 2 - p.2 ≠ 0) (h2 : p.1 + p.2 - 1 ≠ 0) :
    psi (dualMap p).1 (dualMap p).2 = psi p.1 p.2 := by
  obtain ⟨x, y⟩ := p; simp only at hx hy h1 h2
  set d := x * (x ^ 2 - 2 * x + y ^ 2 + 1)
  set a := y * (x + y - 1)
  set b := -y * (x ^ 2 - x + y ^ 2 - y)
  have hd : d ≠ 0 := mul_ne_zero hx (sq_sub_one_add_sq_pos hy).ne'
  have ha : a ≠ 0 := mul_ne_zero hy h2
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hy) h1
  change psi (a / d) (b / d) = psi x y
  rw [psi_div ha hb hd, psi_def, div_eq_div_iff (mul_ne_zero (mul_ne_zero ha hb) hd)
    (mul_ne_zero hx hy)]
  simp only [a, b, d]; ring

theorem psi_dualMap_sigma2 {p : ℝ × ℝ} (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (h1 : p.1 + p.2 + 1 ≠ 0) (h2 : p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 ≠ 0) :
    psi (dualMap (sigma2 p)).1 (dualMap (sigma2 p)).2 = -psi p.1 p.2 := by
  have hs1 : (sigma2 p).1 ≠ 0 := neg_ne_zero.mpr hx
  have hs2 : (sigma2 p).2 ≠ 0 := neg_ne_zero.mpr hy
  have hs3 : (sigma2 p).1 ^ 2 - (sigma2 p).1 + (sigma2 p).2 ^ 2 - (sigma2 p).2 ≠ 0 := by
    simp only [sigma2_def]; exact fun h0 ↦ h2 (by linear_combination h0)
  have hs4 : (sigma2 p).1 + (sigma2 p).2 - 1 ≠ 0 := by
    simp only [sigma2_def]; exact fun h0 ↦ h1 (by linear_combination -h0)
  rw [psi_dualMap hs1 hs2 hs3 hs4, psi_sigma2]

/-- Invariance `\Psi \circ T_3 = \Psi` (`3proof.tex:79`). -/
theorem psi_t3Map {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : (t3Map (x, y)).1 ≠ 0) (hy' : (t3Map (x, y)).2 ≠ 0) :
    psi (t3Map (x, y)).1 (t3Map (x, y)).2 = psi x y := by
  have h1 : (x, y).1 + (x, y).2 + 1 ≠ 0 := by
    intro h0; apply hy'
    have hden : 1 + alphaSym 1 0 x y = 0 := by simp only [alphaSym_def]; linear_combination h0
    simp only [t3Map_def, t3A_def, t3Denom_def, hden, zero_mul, div_zero]
  have h2 : (x, y).1 ^ 2 + (x, y).1 + (x, y).2 ^ 2 + (x, y).2 ≠ 0 := by
    intro h0; apply hx'
    have hnum : alphaSym 1 0 x y + alphaSym 2 0 x y = 0 := by
      simp only [alphaSym_def]; linear_combination h0
    simp only [t3Map_def, t3A_def, hnum, zero_div, neg_zero, zero_mul]
  have hfac := t3Map_eq_dualMap_sigma2_sq hx hy h1 h2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply] at hfac
  obtain ⟨hu1, hu2, hu3, hu4, _⟩ := dualMap_sigma2_nonvanish_of_t3Map hx hy h1 h2 hx' hy'
  rw [← hfac, psi_dualMap_sigma2 hu1 hu2 hu3 hu4, psi_dualMap_sigma2 hx hy h1 h2, neg_neg]

/-- On the open semidisk `\mathcal{C}`, `\Psi(x, y) \in (-2, 2)`. -/
theorem psi_mem_Ioo_neg_two_two_of_mem_convexOctaRegion {x y : ℝ}
    (h : (x, y) ∈ convexOctaRegion) : -2 < psi x y ∧ psi x y < 2 := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  obtain ⟨hsum, hdisk⟩ := mem_convexOctaRegion_iff.mp h
  have hxy : 0 < x * y := mul_pos hx hy
  have hdiff : x - y - 1 < 0 ∧ 0 < x - y + 1 := by
    have hsq2 : (x - y) ^ 2 < 1 := by
      have hid : (x - y) ^ 2 + (x + y - 1) ^ 2 = 2 * ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) := by ring
      nlinarith [sq_nonneg (x + y - 1)]
    constructor <;> nlinarith [sq_nonneg (x - y - 1), sq_nonneg (x - y + 1)]
  constructor
  · have hq : 0 < x ^ 2 - x + y ^ 2 + y := by
      by_cases hx1 : x ≤ 1
      · have h1x : 1 - x < y := by linarith
        nlinarith [sq_nonneg (x - 1), show 0 ≤ 1 - x by linarith]
      · nlinarith [sq_nonneg x, sq_nonneg y]
    have hpos : 0 < (x - y) * (x ^ 2 + y ^ 2 - 1) + 2 * (x * y) := by
      have hid2 : (x - y) * (x ^ 2 + y ^ 2 - 1) + 2 * (x * y) =
          (x - y + 1) * (x ^ 2 - x + y ^ 2 + y) := by ring
      rw [hid2]; exact mul_pos hdiff.2 hq
    have hdiv := div_pos hpos hxy
    have hrew : ((x - y) * (x ^ 2 + y ^ 2 - 1) + 2 * (x * y)) / (x * y) = psi x y + 2 := by
      simp only [psi_def]; field_simp [hxy.ne']
    linarith
  · have hq : 0 < x ^ 2 + x + y ^ 2 - y := by
      by_cases hy1 : y ≤ 1
      · have h1y : 1 - y < x := by linarith
        nlinarith [sq_nonneg (y - 1), show 0 ≤ 1 - y by linarith]
      · nlinarith [sq_nonneg x, sq_nonneg y]
    have hneg : (x - y) * (x ^ 2 + y ^ 2 - 1) - 2 * (x * y) < 0 := by
      have hid2 : (x - y) * (x ^ 2 + y ^ 2 - 1) - 2 * (x * y) =
          (x - y - 1) * (x ^ 2 + x + y ^ 2 - y) := by ring
      rw [hid2]; exact mul_neg_of_neg_of_pos hdiff.1 hq
    have hdiv := div_neg_of_neg_of_pos hneg hxy
    have hrew : ((x - y) * (x ^ 2 + y ^ 2 - 1) - 2 * (x * y)) / (x * y) = psi x y - 2 := by
      simp only [psi_def]; field_simp [hxy.ne']
    linarith

theorem psi_ne_pm_two_of_mem_convexOctaRegion {x y : ℝ}
    (h : (x, y) ∈ convexOctaRegion) : psi x y ≠ 2 ∧ psi x y ≠ -2 := by
  obtain ⟨hlo, hhi⟩ := psi_mem_Ioo_neg_two_two_of_mem_convexOctaRegion h
  exact ⟨hhi.ne, hlo.ne'⟩

theorem psi_eq_zero_iff_of_mem_convexOctaRegion {x y : ℝ}
    (h : (x, y) ∈ convexOctaRegion) : psi x y = 0 ↔ y = x ∨ x ^ 2 + y ^ 2 = 1 := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos h
  have hxy : x * y ≠ 0 := (mul_pos hx hy).ne'
  simp only [psi_def, div_eq_zero_iff, mul_eq_zero, hxy, or_false, sub_eq_zero]
  exact ⟨fun h0 ↦ h0.elim (fun h1 ↦ Or.inl h1.symm) Or.inr,
    fun h0 ↦ h0.elim (fun h1 ↦ Or.inl h1.symm) Or.inr⟩

end Papers.arxiv_2108_07604
