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
# The `(n, k)`-Pentagram Map, Convex Invertibility, and the Rigidity Conjecture

Formalizes the `(n, k)`-pentagram map `T_k`, its formal inverse `T_k^{-1}`, two-sided pentagram
orbits `IsPentagramOrbit`, projective equivariance of both `T_k` and `T_k^{-1}`, unconditional
invertibility `T_3 (T_3^{-1} Q) = Q` on any projectively convex octagon `Q`, left invertibility
`T_3^{-1} (T_3 Q) = Q` when both `Q` and `T_3 Q` are convex, and the Pentagram Rigidity
Conjecture (`Conjecture 1.1`, `1intro.tex:44-48`).

## Main declarations

* `Papers.arxiv_2108_07604.rawPentagramStep`: `(n, k)`-pentagram step `T_k`.
* `Papers.arxiv_2108_07604.rawPentagramInvStep`: inverse `(n, k)`-pentagram step `T_k^{-1}`.
* `Papers.arxiv_2108_07604.IsPentagramOrbit`: two-sided `(n, k)`-pentagram orbit
  (`1intro.tex:41-42`).
* `Papers.arxiv_2108_07604.octaPentagramStep`: canonically relabeled `(8, 3)`-pentagram step.
* `Papers.arxiv_2108_07604.rawPentagramStep_rawPentagramInvStep_of_convex`: `T_3(T_3^{-1}(Q)) = Q`
  for every projectively convex octagon `Q`.
* `Papers.arxiv_2108_07604.PentagramRigidityConjecture`: `Conjecture 1.1` (`1intro.tex:44-48`).

## Source correspondence

* `1intro.tex` lines 18–54 (`Conjecture 1.1`).
* `3proof.tex` lines 49–68.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07604

open Matrix
open scoped LinearAlgebra.Projectivization Matrix

private lemma pentagram_polygon_ext {α : Type*} {n : ℕ} {P Q : Polygon α n}
    (h : ∀ i : Fin n, P i = Q i) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-! ### 1. Forward and Inverse `(n, k)`-Pentagram Maps -/

/-- The `(n, k)`-pentagram map `T_k`: intersects successive `k`-diagonals `P_i P_{i+k}` and
`P_{i+1} P_{i+1+k}` (`1intro.tex:20-23`). -/
def rawPentagramStep {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (P : Polygon (ℙ K (Fin 3 → K)) n) : Polygon (ℙ K (Fin 3 → K)) n where
  vertices i :=
    intersectLines
      (joinPoints (P i) (P (i + Fin.ofNat n k)))
      (joinPoints (P (i + 1)) (P (i + 1 + Fin.ofNat n k)))

theorem rawPentagramStep_def {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (P : Polygon (ℙ K (Fin 3 → K)) n) :
    rawPentagramStep k P =
      ⟨fun i ↦ intersectLines
        (joinPoints (P i) (P (i + Fin.ofNat n k)))
        (joinPoints (P (i + 1)) (P (i + 1 + Fin.ofNat n k)))⟩ := rfl

@[simp]
theorem rawPentagramStep_apply {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (P : Polygon (ℙ K (Fin 3 → K)) n) (i : Fin n) :
    rawPentagramStep k P i =
      intersectLines
        (joinPoints (P i) (P (i + Fin.ofNat n k)))
        (joinPoints (P (i + 1)) (P (i + 1 + Fin.ofNat n k))) := rfl

/-- The inverse `(n, k)`-pentagram map `T_k^{-1}` (`1intro.tex:24-31`): recovers `P_i` as the
intersection of the successive sides `Q_{i-1} Q_i` and `Q_{i-k-1} Q_{i-k}` of `Q = T_k(P)`. -/
def rawPentagramInvStep {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (Q : Polygon (ℙ K (Fin 3 → K)) n) : Polygon (ℙ K (Fin 3 → K)) n where
  vertices i :=
    intersectLines
      (joinPoints (Q (i - 1)) (Q i))
      (joinPoints (Q (i - 1 - Fin.ofNat n k)) (Q (i - Fin.ofNat n k)))

theorem rawPentagramInvStep_def {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (Q : Polygon (ℙ K (Fin 3 → K)) n) :
    rawPentagramInvStep k Q =
      ⟨fun i ↦ intersectLines
        (joinPoints (Q (i - 1)) (Q i))
        (joinPoints (Q (i - 1 - Fin.ofNat n k)) (Q (i - Fin.ofNat n k)))⟩ := rfl

@[simp]
theorem rawPentagramInvStep_apply {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (Q : Polygon (ℙ K (Fin 3 → K)) n) (i : Fin n) :
    rawPentagramInvStep k Q i =
      intersectLines
        (joinPoints (Q (i - 1)) (Q i))
        (joinPoints (Q (i - 1 - Fin.ofNat n k)) (Q (i - Fin.ofNat n k))) := rfl

/-- A two-sided `(n, k)`-pentagram orbit `P : ℤ → Polygon ... n` (`1intro.tex:41-42`):
`P_{j+1} = T_k(P_j)` for `j ≥ 0` and `P_{j-1} = T_k^{-1}(P_j)` for `j ≤ 0`. -/
def IsPentagramOrbit {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (P : ℤ → Polygon (ℙ K (Fin 3 → K)) n) : Prop :=
  (∀ j : ℤ, 0 ≤ j → P (j + 1) = rawPentagramStep k (P j)) ∧
  (∀ j : ℤ, j ≤ 0 → P (j - 1) = rawPentagramInvStep k (P j))

/-- Canonical two-sided `(n, k)`-pentagram orbit starting at `P₀`. -/
noncomputable def pentagramOrbit {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (P₀ : Polygon (ℙ K (Fin 3 → K)) n) (j : ℤ) : Polygon (ℙ K (Fin 3 → K)) n :=
  if 0 ≤ j then (rawPentagramStep k)^[j.toNat] P₀
  else (rawPentagramInvStep k)^[(-j).toNat] P₀

@[simp]
theorem pentagramOrbit_zero {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n] (k : ℕ)
    (P₀ : Polygon (ℙ K (Fin 3 → K)) n) :
    pentagramOrbit k P₀ 0 = P₀ := by
  simp [pentagramOrbit]

theorem isPentagramOrbit_pentagramOrbit {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n]
    (k : ℕ) (P₀ : Polygon (ℙ K (Fin 3 → K)) n) :
    IsPentagramOrbit k (pentagramOrbit k P₀) := by
  constructor
  · intro j hj
    have hj1 : 0 ≤ j + 1 := by omega
    have hnat : (j + 1).toNat = j.toNat + 1 := by omega
    simp only [pentagramOrbit, hj, hj1, ↓reduceIte, hnat, Function.iterate_succ_apply']
  · intro j hj
    have hj1 : ¬ (0 ≤ j - 1) := by omega
    have hnat : (-(j - 1)).toNat = (-j).toNat + 1 := by omega
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · simp only [pentagramOrbit, le_refl, ↓reduceIte, Int.reduceSub, Int.reduceLE,
        Int.toNat_zero, Function.iterate_zero, id_eq, Int.reduceNeg, Int.toNat_one,
        Function.iterate_one]
    · have hj' : ¬ (0 ≤ j) := by omega
      simp only [pentagramOrbit, hj', hj1, ↓reduceIte, hnat, Function.iterate_succ_apply']

/-- Canonically labeled `(8, 3)`-pentagram step matching the coordinate normalization `P(x', y')`
(`3proof.tex:49-68`), obtained from `rawPentagramStep 3` by cyclic reversal and shift by `6`. -/
noncomputable def octaPentagramStep (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 where
  vertices i := rawPentagramStep 3 P (6 - i)

theorem rawPentagramStep_shift {n : ℕ} [NeZero n] (k : ℕ) (c : Fin n)
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    rawPentagramStep k (shiftPolygon c P) = shiftPolygon c (rawPentagramStep k P) := by
  refine pentagram_polygon_ext fun i ↦ ?_
  simp only [rawPentagramStep_apply, shiftPolygon_apply]
  congr 2 <;> congr 1 <;> abel

theorem rawPentagramInvStep_shift {n : ℕ} [NeZero n] (k : ℕ) (c : Fin n)
    (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    rawPentagramInvStep k (shiftPolygon c Q) = shiftPolygon c (rawPentagramInvStep k Q) := by
  refine pentagram_polygon_ext fun i ↦ ?_
  simp only [rawPentagramInvStep_apply, shiftPolygon_apply]
  congr 2 <;> congr 1 <;> abel

theorem rawPentagramStep_reverse {n : ℕ} [NeZero n] (k : ℕ)
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    rawPentagramStep k (reversePolygon P) =
      shiftPolygon (1 + Fin.ofNat n k) (reversePolygon (rawPentagramStep k P)) := by
  refine pentagram_polygon_ext fun i ↦ ?_
  simp only [rawPentagramStep_apply, reversePolygon_apply, shiftPolygon_apply,
    intersectLines_def, joinPoints_def]
  have h0 : -(i + (1 + Fin.ofNat n k)) = -i - 1 - Fin.ofNat n k := by abel
  have h1 : -(i + Fin.ofNat n k) = -i - Fin.ofNat n k := by abel
  have h2 : -(i + 1) = -i - 1 := by abel
  have h3 : -(i + 1 + Fin.ofNat n k) = -i - 1 - Fin.ofNat n k := by abel
  have h4 : -i - 1 - Fin.ofNat n k + Fin.ofNat n k = -i - 1 := by abel
  have h5 : -i - 1 - Fin.ofNat n k + 1 = -i - Fin.ofNat n k := by abel
  have h6 : -i - Fin.ofNat n k + Fin.ofNat n k = -i := by abel
  rw [h0, h1, h2, h3, h4, h5, h6, Projectivization.cross_comm (P (-i)) _,
    Projectivization.cross_comm (P (-i - 1)) _, Projectivization.cross_comm]

theorem rawPentagramInvStep_reverse {n : ℕ} [NeZero n] (k : ℕ)
    (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n) :
    rawPentagramInvStep k (reversePolygon Q) =
      shiftPolygon (-(1 + Fin.ofNat n k)) (reversePolygon (rawPentagramInvStep k Q)) := by
  refine pentagram_polygon_ext fun i ↦ ?_
  simp only [rawPentagramInvStep_apply, reversePolygon_apply, shiftPolygon_apply,
    intersectLines_def, joinPoints_def]
  have h0 : -(i + -(1 + Fin.ofNat n k)) = -i + 1 + Fin.ofNat n k := by abel
  have h1 : -(i - 1) = -i + 1 := by abel
  have h2 : -(i - 1 - Fin.ofNat n k) = -i + 1 + Fin.ofNat n k := by abel
  have h3 : -(i - Fin.ofNat n k) = -i + Fin.ofNat n k := by abel
  have h5 : (-i + 1 + Fin.ofNat n k) - 1 - Fin.ofNat n k = -i := by abel
  have h4 : (-i + 1 + Fin.ofNat n k) - 1 = -i + Fin.ofNat n k := by abel
  have h6 : (-i + 1 + Fin.ofNat n k) - Fin.ofNat n k = -i + 1 := by abel
  rw [h0, h1, h2, h3, h5, h4, h6, Projectivization.cross_comm (Q (-i + 1)) (Q (-i)),
    Projectivization.cross_comm (Q (-i + 1 + Fin.ofNat n k)) (Q (-i + Fin.ofNat n k)),
    Projectivization.cross_comm]

/-! ### 2. Projective Equivariance and Inversion Formulas -/

private lemma mk_eq_mk_of_crossProduct_eq_zero {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u ⨯₃ v = 0) :
    Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [crossProduct] using congr_fun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [crossProduct] using congr_fun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [crossProduct] using congr_fun h 2
  apply (Projectivization.mk_eq_mk_iff' ℝ u v hu hv).mpr
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨u 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hv0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
      field_simp [hv0]; linear_combination h2
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk]
      field_simp [hv0]; linear_combination -h1
  · push Not at hv0
    by_cases hv1 : v 1 ≠ 0
    · refine ⟨u 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
        field_simp [hv1]; linear_combination -h2
      · simp [div_mul_cancel₀ _ hv1]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk]
        field_simp [hv1]; linear_combination h0
    · push Not at hv1
      have hv2 : v 2 ≠ 0 := by
        intro hv2; apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
      refine ⟨u 2 / v 2, ?_⟩
      ext i; fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
        field_simp [hv2]; linear_combination h1
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        field_simp [hv2]; linear_combination -h0
      · simp [div_mul_cancel₀ _ hv2]

private lemma cross_mk_ne {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) : u ⨯₃ v ≠ 0 :=
  fun h0 ↦ h (mk_eq_mk_of_crossProduct_eq_zero hu hv h0)

private lemma cross_double_proj {g : Matrix.GeneralLinearGroup (Fin 3) ℝ}
    {u v w x : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0)
    (hd1 : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv)
    (hd2 : Projectivization.mk ℝ w hw ≠ Projectivization.mk ℝ x hx)
    (hl : joinPoints (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) ≠
      joinPoints (Projectivization.mk ℝ w hw) (Projectivization.mk ℝ x hx)) :
    intersectLines
      (joinPoints (projTransform g (Projectivization.mk ℝ u hu))
        (projTransform g (Projectivization.mk ℝ v hv)))
      (joinPoints (projTransform g (Projectivization.mk ℝ w hw))
        (projTransform g (Projectivization.mk ℝ x hx))) =
    projTransform g (intersectLines
      (joinPoints (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv))
      (joinPoints (Projectivization.mk ℝ w hw) (Projectivization.mk ℝ x hx))) := by
  have hdet_ne : ((g : Matrix (Fin 3) (Fin 3) ℝ).det) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hadj_unit : IsUnit ((g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa [Matrix.det_adjugate, Matrix.det_transpose] using pow_ne_zero 2 hdet_ne)
  have hcov1 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec u) ⨯₃
      ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) =
      (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ.mulVec (u ⨯₃ v) :=
    EuclideanGeometry.crossProduct_mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) u v
  have hcov2 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec w) ⨯₃
      ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec x) =
      (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ.mulVec (w ⨯₃ x) :=
    EuclideanGeometry.crossProduct_mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) w x
  have h1 : u ⨯₃ v ≠ 0 := cross_mk_ne hu hv hd1
  have h2 : w ⨯₃ x ≠ 0 := cross_mk_ne hw hx hd2
  have h3 : (u ⨯₃ v) ⨯₃ (w ⨯₃ x) ≠ 0 := by
    intro h3; apply hl
    simp only [joinPoints_def, Projectivization.cross_mk, h1, h2, ↓reduceDIte]
    exact mk_eq_mk_of_crossProduct_eq_zero h1 h2 h3
  have hg1 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec u) ⨯₃
      ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≠ 0 := by
    rw [hcov1]; intro h
    exact h1 (Matrix.mulVec_injective_of_isUnit hadj_unit (by simpa using h))
  have hg2 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec w) ⨯₃
      ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec x) ≠ 0 := by
    rw [hcov2]; intro h
    exact h2 (Matrix.mulVec_injective_of_isUnit hadj_unit (by simpa using h))
  have hdbl := EuclideanGeometry.double_crossProduct_mulVec
    (g : Matrix (Fin 3) (Fin 3) ℝ) u v w x
  have hg3 : (((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec u) ⨯₃
      ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v)) ⨯₃
      (((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec w) ⨯₃
      ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec x)) ≠ 0 := by
    rw [hdbl]
    intro h
    rcases smul_eq_zero.mp h with hdet0 | hmul0
    · exact hdet_ne hdet0
    · exact h3 (Matrix.mulVec_injective_of_isUnit g.isUnit (by simpa using hmul0))
  simp only [intersectLines_def, joinPoints_def, projTransform_mk, Projectivization.cross_mk,
    h1, h2, h3, hg1, hg2, hg3, ↓reduceDIte]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨Units.mk0 _ hdet_ne, ?_⟩
  simpa [Units.smul_def] using hdbl.symm

theorem rawPentagramStep_mapPolygonProj {n : ℕ} [NeZero n] (k : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n)
    (hdiag : ∀ i : Fin n, P i ≠ P (i + Fin.ofNat n k))
    (hlines : ∀ i : Fin n,
      joinPoints (P i) (P (i + Fin.ofNat n k)) ≠
        joinPoints (P (i + 1)) (P (i + 1 + Fin.ofNat n k))) :
    rawPentagramStep k (mapPolygonProj g P) = mapPolygonProj g (rawPentagramStep k P) := by
  refine pentagram_polygon_ext fun i ↦ ?_
  have hd1 := hdiag i
  have hd2 := hdiag (i + 1)
  have hl := hlines i
  simp only [rawPentagramStep_apply, mapPolygonProj_apply] at hl ⊢
  revert hd1 hd2 hl
  induction P i using Projectivization.ind with
  | h u hu =>
    induction P (i + Fin.ofNat n k) using Projectivization.ind with
    | h v hv =>
      induction P (i + 1) using Projectivization.ind with
      | h w hw =>
        induction P (i + 1 + Fin.ofNat n k) using Projectivization.ind with
        | h x hx => exact cross_double_proj hu hv hw hx

theorem rawPentagramInvStep_mapPolygonProj {n : ℕ} [NeZero n] (k : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n)
    (hside : ∀ i : Fin n, Q (i - 1) ≠ Q i)
    (hnondeg : ∀ i : Fin n,
      joinPoints (Q (i - 1)) (Q i) ≠
        joinPoints (Q (i - 1 - Fin.ofNat n k)) (Q (i - Fin.ofNat n k))) :
    rawPentagramInvStep k (mapPolygonProj g Q) = mapPolygonProj g (rawPentagramInvStep k Q) := by
  refine pentagram_polygon_ext fun i ↦ ?_
  have hs1 := hside i
  have hs2 := hside (i - Fin.ofNat n k)
  have hsub1 : i - Fin.ofNat n k - 1 = i - 1 - Fin.ofNat n k := by abel
  rw [hsub1] at hs2
  have hl := hnondeg i
  simp only [rawPentagramInvStep_apply, mapPolygonProj_apply] at hl ⊢
  revert hs1 hs2 hl
  induction Q (i - 1) using Projectivization.ind with
  | h u hu =>
    induction Q i using Projectivization.ind with
    | h v hv =>
      induction Q (i - 1 - Fin.ofNat n k) using Projectivization.ind with
      | h w hw =>
        induction Q (i - Fin.ofNat n k) using Projectivization.ind with
        | h x hx => exact cross_double_proj hu hv hw hx

/-- Iterating `octaPentagramStep` preserves projective convexity equivalently to iterating
`rawPentagramStep 3`. -/
theorem isProjectivelyConvexPolygon_octaPentagramStep_iterate_iff
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) (m : ℕ) :
    IsProjectivelyConvexPolygon (octaPentagramStep^[m] P) ↔
      IsProjectivelyConvexPolygon ((rawPentagramStep 3)^[m] P) := by
  have hrel : ∀ Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8,
      octaPentagramStep Q = shiftPolygon 2 (reversePolygon (rawPentagramStep 3 Q)) := by
    intro Q; refine pentagram_polygon_ext fun i ↦ ?_
    simp only [octaPentagramStep, shiftPolygon_apply, reversePolygon_apply]
    congr 1
    have h6 : (6 : Fin 8) = -2 := rfl
    rw [h6]; abel
  have hcomm : ∀ (c : Fin 8) (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8),
      octaPentagramStep (shiftPolygon c Q) = shiftPolygon (-c) (octaPentagramStep Q) := by
    intro c Q
    rw [hrel, rawPentagramStep_shift, hrel]
    refine pentagram_polygon_ext fun i ↦ ?_
    simp only [shiftPolygon_apply, reversePolygon_apply]
    congr 1; abel
  have hcomm_rev : ∀ Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8,
      octaPentagramStep (reversePolygon Q) = reversePolygon (octaPentagramStep Q) := by
    intro Q
    rw [hrel, rawPentagramStep_reverse, hrel]
    refine pentagram_polygon_ext fun i ↦ ?_
    simp only [shiftPolygon_apply, reversePolygon_apply]
    congr 1
    have h4 : (1 + Fin.ofNat 8 3 : Fin 8) = 4 := rfl
    rw [h4]; abel
  suffices h : ∀ (k : ℕ) (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8),
      ∃ (c : Fin 8) (rev : Bool),
        octaPentagramStep^[k] Q =
          shiftPolygon c (if rev then reversePolygon ((rawPentagramStep 3)^[k] Q)
            else (rawPentagramStep 3)^[k] Q) by
    obtain ⟨c, rev, heq⟩ := h m P
    rw [heq, isProjectivelyConvexPolygon_shiftPolygon_iff]
    cases rev <;> simp [isProjectivelyConvexPolygon_reversePolygon_iff]
  intro k
  induction k with
  | zero => intro Q; exact ⟨0, false, pentagram_polygon_ext fun i ↦ by simp [shiftPolygon_apply]⟩
  | succ k ih =>
    intro Q
    rw [Function.iterate_succ_apply']
    obtain ⟨c, rev, hQ⟩ := ih Q
    rw [hQ, hcomm]
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, hrel]
      refine ⟨-c + 2, true, pentagram_polygon_ext fun i ↦ ?_⟩
      simp only [shiftPolygon_apply, reversePolygon_apply, Function.iterate_succ_apply',
        ↓reduceIte]
      congr 1; simp only [add_assoc]
    · simp only [↓reduceIte, hcomm_rev, hrel]
      refine ⟨-c + (-2), false, pentagram_polygon_ext fun i ↦ ?_⟩
      simp only [shiftPolygon_apply, reversePolygon_apply, Function.iterate_succ_apply']
      congr 1; simp only [neg_add, neg_neg, add_assoc]

private lemma cross_cross_cross_eq_smul (u v w : Fin 3 → ℝ) :
    (u ⨯₃ v) ⨯₃ (v ⨯₃ w) = (Matrix.det ![u, v, w]) • v := by
  ext i; fin_cases i <;>
    · erw [Matrix.det_fin_three]
      simp [crossProduct]
      ring

private lemma cross_cross_cross_symm_eq_smul (u v w : Fin 3 → ℝ) :
    (u ⨯₃ v) ⨯₃ (w ⨯₃ u) = (-(Matrix.det ![u, v, w])) • u := by
  ext i; fin_cases i <;>
    · erw [Matrix.det_fin_three]
      simp [crossProduct]
      ring

/-- `rawPentagramInvStep k` is a left inverse to `rawPentagramStep k` whenever the `k`-diagonals
and sides of `T_k(P)` are nondegenerate. -/
theorem rawPentagramInvStep_rawPentagramStep {n : ℕ} [NeZero n] (k : ℕ)
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) n)
    (hdiag : ∀ i : Fin n, P i ≠ P (i + Fin.ofNat n k))
    (hlines : ∀ i : Fin n,
      joinPoints (P i) (P (i + Fin.ofNat n k)) ≠
        joinPoints (P (i + 1)) (P (i + 1 + Fin.ofNat n k)))
    (hvert : ∀ i : Fin n, rawPentagramStep k P (i - 1) ≠ rawPentagramStep k P i)
    (hnondeg : ∀ i : Fin n,
      joinPoints (P i) (P (i + Fin.ofNat n k)) ≠
        joinPoints (P (i - Fin.ofNat n k)) (P i)) :
    rawPentagramInvStep k (rawPentagramStep k P) = P := by
  set k' : Fin n := Fin.ofNat n k
  have hside : ∀ j : Fin n,
      joinPoints (rawPentagramStep k P (j - 1)) (rawPentagramStep k P j) =
        joinPoints (P j) (P (j + k')) := by
    intro j
    have hd0 : P (j - 1) ≠ P (j - 1 + k') := hdiag (j - 1)
    have hd1 : P j ≠ P (j + k') := hdiag j
    have hd2 : P (j + 1) ≠ P (j + 1 + k') := hdiag (j + 1)
    have hl0 : joinPoints (P (j - 1)) (P (j - 1 + k')) ≠ joinPoints (P j) (P (j + k')) := by
      have h := hlines (j - 1)
      have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
      simpa only [hj1] using h
    have hl1 : joinPoints (P j) (P (j + k')) ≠ joinPoints (P (j + 1)) (P (j + 1 + k')) :=
      hlines j
    have hv := hvert j
    have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
    simp only [rawPentagramStep_apply, intersectLines_def, joinPoints_def, hj1] at hl0 hl1 hv ⊢
    revert hd0 hd1 hd2 hl0 hl1 hv
    induction P (j - 1) using Projectivization.ind with
    | h u₀ hu₀ =>
      induction P (j - 1 + k') using Projectivization.ind with
      | h v₀ hv₀ =>
        induction P j using Projectivization.ind with
        | h u₁ hu₁ =>
          induction P (j + k') using Projectivization.ind with
          | h v₁ hv₁ =>
            induction P (j + 1) using Projectivization.ind with
            | h u₂ hu₂ =>
              induction P (j + 1 + k') using Projectivization.ind with
              | h v₂ hv₂ =>
                intro hd0 hd1 hd2 hl0 hl1 hv
                have hc0 := cross_mk_ne hu₀ hv₀ hd0
                have hc1 := cross_mk_ne hu₁ hv₁ hd1
                have hc2 := cross_mk_ne hu₂ hv₂ hd2
                simp only [Projectivization.cross_mk, hc0, hc1, hc2, ↓reduceDIte] at hl0 hl1 hv ⊢
                have hq0 := cross_mk_ne hc0 hc1 hl0
                have hq1 := cross_mk_ne hc1 hc2 hl1
                simp only [Projectivization.cross_mk, hq0, hq1, ↓reduceDIte] at hv ⊢
                have hqq := cross_mk_ne hq0 hq1 hv
                simp only [hqq, ↓reduceDIte]
                have hdet : Matrix.det ![u₀ ⨯₃ v₀, u₁ ⨯₃ v₁, u₂ ⨯₃ v₂] ≠ 0 := by
                  intro h0; apply hqq; rw [cross_cross_cross_eq_smul, h0, zero_smul]
                apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
                exact ⟨Units.mk0 _ hdet, (cross_cross_cross_eq_smul _ _ _).symm⟩
  refine pentagram_polygon_ext fun i ↦ ?_
  rw [rawPentagramInvStep_apply]
  have hs1 := hside i
  have hs2 := hside (i - k')
  have hsub1 : i - 1 - k' = i - k' - 1 := by abel
  have hsub2 : i - k' + k' = i := sub_add_cancel i k'
  rw [hsub1, hs1, hs2, hsub2]
  have hd1 : P i ≠ P (i + k') := hdiag i
  have hd2 : P (i - k') ≠ P i := by simpa only [hsub2] using hdiag (i - k')
  have hnd : joinPoints (P i) (P (i + k')) ≠ joinPoints (P (i - k')) (P i) := hnondeg i
  simp only [intersectLines_def, joinPoints_def] at hnd ⊢
  revert hd1 hd2 hnd
  induction P i using Projectivization.ind with
  | h a ha =>
    induction P (i + k') using Projectivization.ind with
    | h b hb =>
      induction P (i - k') using Projectivization.ind with
      | h c hc =>
        intro hd1 hd2 hnd
        have hab := cross_mk_ne ha hb hd1
        have hca := cross_mk_ne hc ha hd2
        simp only [Projectivization.cross_mk, hab, hca, ↓reduceDIte] at hnd ⊢
        have habca := cross_mk_ne hab hca hnd
        simp only [habca, ↓reduceDIte]
        have hdet : -(Matrix.det ![a, b, c]) ≠ 0 := by
          intro h0; apply habca; rw [cross_cross_cross_symm_eq_smul, h0, zero_smul]
        apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        exact ⟨Units.mk0 _ hdet, (cross_cross_cross_symm_eq_smul _ _ _).symm⟩

private lemma joinPoints_rawPentagramInvStep_eq {n : ℕ} [NeZero n] (k : ℕ)
    (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n)
    (hside : ∀ i : Fin n, Q (i - 1) ≠ Q i)
    (hnondeg : ∀ i : Fin n,
      joinPoints (Q (i - 1)) (Q i) ≠
        joinPoints (Q (i - 1 - Fin.ofNat n k)) (Q (i - Fin.ofNat n k)))
    (hdiag : ∀ i : Fin n, rawPentagramInvStep k Q i ≠ rawPentagramInvStep k Q (i + Fin.ofNat n k))
    (j : Fin n) :
    joinPoints (rawPentagramInvStep k Q j) (rawPentagramInvStep k Q (j + Fin.ofNat n k)) =
      joinPoints (Q (j - 1)) (Q j) := by
  set k' : Fin n := Fin.ofNat n k
  have hs_prev : Q (j - 1 - k') ≠ Q (j - k') := by
    have h := hside (j - k')
    have hsub : j - k' - 1 = j - 1 - k' := by abel
    simpa only [hsub] using h
  have hs_curr : Q (j - 1) ≠ Q j := hside j
  have hs_next : Q (j + k' - 1) ≠ Q (j + k') := hside (j + k')
  have hnd0 : joinPoints (Q (j - 1)) (Q j) ≠ joinPoints (Q (j - 1 - k')) (Q (j - k')) :=
    hnondeg j
  have hnd1 : joinPoints (Q (j + k' - 1)) (Q (j + k')) ≠ joinPoints (Q (j - 1)) (Q j) := by
    have h := hnondeg (j + k')
    have hj1 : j + k' - 1 - k' = j - 1 := by abel
    have hj2 : j + k' - k' = j := add_sub_cancel_right j k'
    simpa only [hj1, hj2] using h
  have hd : rawPentagramInvStep k Q j ≠ rawPentagramInvStep k Q (j + k') := hdiag j
  have hj1 : j + k' - 1 - k' = j - 1 := by abel
  have hj2 : j + k' - k' = j := add_sub_cancel_right j k'
  simp only [rawPentagramInvStep_apply, intersectLines_def, joinPoints_def] at hnd0 hnd1 hd ⊢
  change (Q (j - 1)).cross (Q j) ≠ (Q (j - 1 - k')).cross (Q (j - k')) at hnd0
  change (Q (j + k' - 1)).cross (Q (j + k')) ≠ (Q (j - 1)).cross (Q j) at hnd1
  change (((Q (j - 1)).cross (Q j)).cross ((Q (j - 1 - k')).cross (Q (j - k')))) ≠
    (((Q (j + k' - 1)).cross (Q (j + k'))).cross
      ((Q (j + k' - 1 - k')).cross (Q (j + k' - k')))) at hd
  rw [hj1, hj2] at hd
  change (((((Q (j - 1)).cross (Q j)).cross ((Q (j - 1 - k')).cross (Q (j - k')))).cross
    (((Q (j + k' - 1)).cross (Q (j + k'))).cross
      ((Q (j + k' - 1 - k')).cross (Q (j + k' - k')))))) = (Q (j - 1)).cross (Q j)
  rw [hj1, hj2]
  revert hs_prev hs_curr hs_next hnd0 hnd1 hd
  induction Q (j - 1) using Projectivization.ind with
  | h u₀ hu₀ =>
    induction Q j using Projectivization.ind with
    | h v₀ hv₀ =>
      induction Q (j - 1 - k') using Projectivization.ind with
      | h u₁ hu₁ =>
        induction Q (j - k') using Projectivization.ind with
        | h v₁ hv₁ =>
          induction Q (j + k' - 1) using Projectivization.ind with
          | h u₂ hu₂ =>
            induction Q (j + k') using Projectivization.ind with
            | h v₂ hv₂ =>
              intro hs_prev hs_curr hs_next hnd0 hnd1 hd
              have hc0 := cross_mk_ne hu₀ hv₀ hs_curr
              have hc1 := cross_mk_ne hu₁ hv₁ hs_prev
              have hc2 := cross_mk_ne hu₂ hv₂ hs_next
              simp only [Projectivization.cross_mk, hc0, hc1, hc2, ↓reduceDIte] at hnd0 hnd1 hd ⊢
              have hp0 := cross_mk_ne hc0 hc1 hnd0
              have hp1 := cross_mk_ne hc2 hc0 hnd1
              simp only [Projectivization.cross_mk, hp0, hp1, ↓reduceDIte] at hd ⊢
              have hpp := cross_mk_ne hp0 hp1 hd
              simp only [hpp, ↓reduceDIte]
              have hdet : -(Matrix.det ![u₀ ⨯₃ v₀, u₁ ⨯₃ v₁, u₂ ⨯₃ v₂]) ≠ 0 := by
                intro h0; apply hpp; rw [cross_cross_cross_symm_eq_smul, h0, zero_smul]
              apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
              exact ⟨Units.mk0 _ hdet, (cross_cross_cross_symm_eq_smul _ _ _).symm⟩

/-- `rawPentagramStep k` is a left inverse to `rawPentagramInvStep k` whenever the sides and
diagonals of `Q` are nondegenerate. -/
theorem rawPentagramStep_rawPentagramInvStep {n : ℕ} [NeZero n] (k : ℕ)
    (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) n)
    (hside : ∀ i : Fin n, Q (i - 1) ≠ Q i)
    (hnondeg : ∀ i : Fin n,
      joinPoints (Q (i - 1)) (Q i) ≠
        joinPoints (Q (i - 1 - Fin.ofNat n k)) (Q (i - Fin.ofNat n k)))
    (hdiag : ∀ i : Fin n, rawPentagramInvStep k Q i ≠ rawPentagramInvStep k Q (i + Fin.ofNat n k))
    (hlines : ∀ i : Fin n,
      joinPoints (Q (i - 1)) (Q i) ≠ joinPoints (Q i) (Q (i + 1))) :
    rawPentagramStep k (rawPentagramInvStep k Q) = Q := by
  refine pentagram_polygon_ext fun i ↦ ?_
  rw [rawPentagramStep_apply]
  have hd1 := joinPoints_rawPentagramInvStep_eq k Q hside hnondeg hdiag i
  have hd2 := joinPoints_rawPentagramInvStep_eq k Q hside hnondeg hdiag (i + 1)
  have hadd : i + 1 - 1 = i := add_sub_cancel_right i 1
  rw [hadd] at hd2
  rw [hd1, hd2]
  have hs1 := hside i
  have hs2 := hside (i + 1)
  rw [hadd] at hs2
  have hl := hlines i
  simp only [intersectLines_def, joinPoints_def] at hl ⊢
  revert hs1 hs2 hl
  induction Q (i - 1) using Projectivization.ind with
  | h a ha =>
    induction Q i using Projectivization.ind with
    | h b hb =>
      induction Q (i + 1) using Projectivization.ind with
      | h c hc =>
        intro hs1 hs2 hl
        have hab := cross_mk_ne ha hb hs1
        have hbc := cross_mk_ne hb hc hs2
        simp only [Projectivization.cross_mk, hab, hbc, ↓reduceDIte] at hl ⊢
        have habbc := cross_mk_ne hab hbc hl
        simp only [habbc, ↓reduceDIte]
        have hdet : Matrix.det ![a, b, c] ≠ 0 := by
          intro h0; apply habbc; rw [cross_cross_cross_eq_smul, h0, zero_smul]
        apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        exact ⟨Units.mk0 _ hdet, (cross_cross_cross_eq_smul _ _ _).symm⟩

/-! ### 3. Unconditional and Convex-Range Invertibility on Convex Octagons -/

private lemma det_orientDet2_eq (a b c : EuclideanSpace ℝ (Fin 2)) :
    Matrix.det ![![a 0, a 1, 1], ![b 0, b 1, 1], ![c 0, c 1, 1]] = orientDet2 a b c := by
  erw [Matrix.det_fin_three]
  simp only [orientDet2_def, Matrix.cons_val]
  ring

private lemma dotProduct_crossProduct_eq_det (u v w : Fin 3 → ℝ) :
    dotProduct w (u ⨯₃ v) = Matrix.det ![u, v, w] := by
  erw [Matrix.det_fin_three]
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma affineConvex_vertices_distinct {n : ℕ} [NeZero n]
    {A : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hA : IsAffineConvexPolygon A)
    {a b : Fin n} (hab : a ≠ b) :
    affineToRP2 (A a) ≠ affineToRP2 (A b) := by
  obtain ⟨hn, s, _, hconv⟩ := hA
  intro heq
  have hAeq : A a = A b := affineToRP2_injective heq
  by_cases h1 : b = a + 1
  · have ha2 : a + 2 ≠ a := by
      intro h0
      have h0' : a + 2 = a + 0 := by simpa using h0
      have : (2 : Fin n) = 0 := add_left_cancel h0'
      have hval : (2 : ℕ) % n = 0 := by
        simpa [Fin.ext_iff, Fin.val_natCast] using this
      have hdiv : n ∣ 2 := Nat.dvd_of_mod_eq_zero hval
      have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdiv
      omega
    have ha2' : a + 2 ≠ a + 1 := by
      intro h0
      have h21 : (2 : Fin n) = 1 := add_left_cancel h0
      have hval : (2 : Fin n).val = (1 : Fin n).val := congrArg Fin.val h21
      change 2 % n = 1 % n at hval
      rw [Nat.mod_eq_of_lt (by omega : 2 < n),
        Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
      omega
    have hpos := hconv a (a + 2) ha2 ha2'
    rw [← h1] at hpos
    simp [orientDet2_def, hAeq] at hpos
  · have hpos := hconv a b hab.symm h1
    simp [orientDet2_def, hAeq] at hpos

private lemma affineConvex_oriented_zero_triple_of {n : ℕ} [NeZero n]
    {B : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hn : 3 ≤ n) (s : ℝ)
    (hB : ∀ i j : Fin n, j ≠ i → j ≠ i + 1 → 0 < s * orientDet2 (B i) (B (i + 1)) (B j)) :
    ∀ {j' k' : ℕ} (_ : 0 < j') (_ : j' < k') (_ : k' < n),
      0 < s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j', by omega⟩) (B ⟨k', by omega⟩) := by
  intro j' k' hj0 hjk' hk'n
  have h1 : ∀ {a : ℕ} (_ : 1 < a) (_ : a < n),
      0 < s * orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨a, by omega⟩) := by
    intro a ha1 han
    have hne0 : (⟨a, han⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hne1 : (⟨a, han⟩ : Fin n) ≠ ⟨0, by omega⟩ + 1 := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < n)]; omega
    have h1fin : (⟨1, by omega⟩ : Fin n) = 1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
    rw [h1fin]
    simpa using hB ⟨0, by omega⟩ ⟨a, han⟩ hne0 hne1
  have hconsec : ∀ {a b : ℕ} (_ : a < b) (_ : b + 1 < n),
      0 < s * orientDet2 (B ⟨a, by omega⟩) (B ⟨b, by omega⟩) (B ⟨b + 1, by omega⟩) := by
    intro a b hab hbn
    have hne0 : (⟨a, by omega⟩ : Fin n) ≠ ⟨b, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hne1 : (⟨a, by omega⟩ : Fin n) ≠ ⟨b, by omega⟩ + 1 := by
      simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt hbn]; omega
    have h := hB ⟨b, by omega⟩ ⟨a, by omega⟩ hne0 hne1
    have hadd : (⟨b, by omega⟩ : Fin n) + 1 = ⟨b + 1, hbn⟩ := by
      simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt hbn]
    have hcyc : orientDet2 (B ⟨a, by omega⟩) (B ⟨b, by omega⟩) (B ⟨b + 1, hbn⟩) =
        orientDet2 (B ⟨b, by omega⟩) (B ⟨b + 1, hbn⟩) (B ⟨a, by omega⟩) := by
      simp [orientDet2_def]; ring
    rw [hadd] at h
    rwa [hcyc]
  have hdiff : ∀ d : ℕ, ∀ j₀ : ℕ, ∀ (_ : 0 < j₀) (_ : j₀ + d = k') (_ : j₀ < k'),
      0 < s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨k', by omega⟩) := by
    intro d
    induction d with
    | zero => intro j₀ _ heq hlt; omega
    | succ d ih =>
      intro j₀ hj₀0 heq hlt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj₀0) with hj1 | hj1
      · subst hj1
        exact h1 hlt hk'n
      · cases d with
        | zero =>
          have hk_eq : k' = j₀ + 1 := by omega
          subst hk_eq
          exact hconsec hj₀0 hk'n
        | succ d' =>
          have hj1_lt : j₀ + 1 < k' := by omega
          have hbc : 0 < s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀ + 1, by omega⟩)
              (B ⟨k', by omega⟩) :=
            ih (j₀ + 1) (by omega) (by omega) hj1_lt
          have hab : 0 < s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩)
              (B ⟨j₀ + 1, by omega⟩) :=
            hconsec hj₀0 (by omega)
          have hda := h1 hj1 (by omega)
          have hdb := h1 (by omega : 1 < j₀ + 1) (by omega)
          have hdc := h1 (by omega : 1 < k') hk'n
          have hid :
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨j₀ + 1, by omega⟩)) *
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨k', by omega⟩)) =
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨j₀, by omega⟩)) *
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀ + 1, by omega⟩) (B ⟨k', by omega⟩)) +
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨k', by omega⟩)) *
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩)
                (B ⟨j₀ + 1, by omega⟩)) := by
            have hid0 :
                orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨j₀ + 1, by omega⟩) *
                orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨k', by omega⟩) =
                orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨j₀, by omega⟩) *
                orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀ + 1, by omega⟩) (B ⟨k', by omega⟩) +
                orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨k', by omega⟩) *
                orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨j₀ + 1, by omega⟩) := by
              simp [orientDet2_def]; ring
            calc (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨j₀ + 1, by omega⟩)) *
                    (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨k', by omega⟩))
                = s ^ 2 * (orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩)
                    (B ⟨j₀ + 1, by omega⟩) *
                    orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨k', by omega⟩)) := by ring
              _ = s ^ 2 * (orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨j₀, by omega⟩) *
                    orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀ + 1, by omega⟩) (B ⟨k', by omega⟩) +
                    orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨k', by omega⟩) *
                    orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩)
                      (B ⟨j₀ + 1, by omega⟩)) := by rw [hid0]
              _ = _ := by ring
          have hpos : 0 < (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨1, by omega⟩)
              (B ⟨j₀ + 1, by omega⟩)) *
              (s * orientDet2 (B ⟨0, by omega⟩) (B ⟨j₀, by omega⟩) (B ⟨k', by omega⟩)) := by
            rw [hid]; exact add_pos (mul_pos hda hbc) (mul_pos hdc hab)
          exact pos_of_mul_pos_right hpos hdb.le
  exact hdiff (k' - j') j' hj0 (by omega) hjk'

private lemma affineConvex_oriented_triple {n : ℕ} [NeZero n]
    {A : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hA : IsAffineConvexPolygon A) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ {i j k : ℕ} (_ : i < j) (_ : j < k) (_ : k < n),
        0 < s * orientDet2 (A ⟨i, by omega⟩) (A ⟨j, by omega⟩) (A ⟨k, by omega⟩) := by
  obtain ⟨hn, s, hs, hconv⟩ := hA
  refine ⟨s, hs, ?_⟩
  intro i j k hij hjk hkn
  let ci : Fin n := ⟨i, by omega⟩
  have hB : ∀ a b : Fin n, b ≠ a → b ≠ a + 1 →
      0 < s * orientDet2 (shiftPolygon ci A a) (shiftPolygon ci A (a + 1))
        (shiftPolygon ci A b) := by
    intro a b hba hba1
    have ha : a + ci ≠ b + ci := fun heq ↦ hba (add_right_cancel heq.symm)
    have hba1' : b + ci ≠ a + ci + 1 := fun heq ↦ hba1 (add_right_cancel (by
      calc b + ci = a + ci + 1 := heq
        _ = (a + 1) + ci := by abel))
    have hidx : (a + 1) + ci = a + ci + 1 := by abel
    simpa [shiftPolygon_apply, hidx] using hconv (a + ci) (b + ci) ha.symm hba1'
  have hres := affineConvex_oriented_zero_triple_of hn s hB
    (j' := j - i) (k' := k - i) (by omega) (by omega) (by omega)
  have e0 : (⟨0, by omega⟩ + ci : Fin n) = ⟨i, by omega⟩ := by
    simp [ci]
  have ej : (⟨j - i, by omega⟩ + ci : Fin n) = ⟨j, by omega⟩ := by
    simp only [ci, Fin.ext_iff, Fin.val_add]
    rw [Nat.sub_add_cancel hij.le, Nat.mod_eq_of_lt (by omega)]
  have ek : (⟨k - i, by omega⟩ + ci : Fin n) = ⟨k, by omega⟩ := by
    simp only [ci, Fin.ext_iff, Fin.val_add]
    rw [Nat.sub_add_cancel (hij.le.trans hjk.le), Nat.mod_eq_of_lt hkn]
  simpa only [shiftPolygon_apply, e0, ej, ek] using hres

private lemma affineConvex_three_distinct_det_ne_zero {n : ℕ} [NeZero n]
    {A : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hA : IsAffineConvexPolygon A)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Matrix.det ![![A a 0, A a 1, 1], ![A b 0, A b 1, 1], ![A c 0, A c 1, 1]] ≠ 0 := by
  obtain ⟨s, hs, horient⟩ := affineConvex_oriented_triple hA
  rw [det_orientDet2_eq]
  have hval : ∀ {x y z : Fin n}, x.val < y.val → y.val < z.val →
      orientDet2 (A x) (A y) (A z) ≠ 0 := by
    intro x y z hxy hyz
    have hpos := horient hxy hyz z.isLt
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hab' | hab' <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with hbc' | hbc' <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with hac' | hac'
  · exact hval hab' hbc'
  · omega
  · have h : orientDet2 (A a) (A b) (A c) = -orientDet2 (A a) (A c) (A b) := by
      simp [orientDet2_def]; ring
    rw [h]; exact neg_ne_zero.mpr (hval hac' hbc')
  · have h : orientDet2 (A a) (A b) (A c) = orientDet2 (A c) (A a) (A b) := by
      simp [orientDet2_def]; ring
    rw [h]; exact hval hac' hab'
  · have h : orientDet2 (A a) (A b) (A c) = -orientDet2 (A b) (A a) (A c) := by
      simp [orientDet2_def]; ring
    rw [h]; exact neg_ne_zero.mpr (hval hab' hac')
  · have h : orientDet2 (A a) (A b) (A c) = orientDet2 (A b) (A c) (A a) := by
      simp [orientDet2_def]; ring
    rw [h]; exact hval hbc' hac'
  · omega
  · have h : orientDet2 (A a) (A b) (A c) = -orientDet2 (A c) (A b) (A a) := by
      simp [orientDet2_def]; ring
    rw [h]; exact neg_ne_zero.mpr (hval hbc' hab')

private lemma joinPoints_affine_ne_of_det_ne_zero {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ≠ q₁) (h2 : p₂ ≠ q₂)
    (hdet : Matrix.det ![![p₁ 0, p₁ 1, 1], ![q₁ 0, q₁ 1, 1], ![p₂ 0, p₂ 1, 1]] ≠ 0) :
    joinPoints (affineToRP2 p₁) (affineToRP2 q₁) ≠
      joinPoints (affineToRP2 p₂) (affineToRP2 q₂) := by
  let v₁ : Fin 3 → ℝ := ![p₁ 0, p₁ 1, 1]
  let w₁ : Fin 3 → ℝ := ![q₁ 0, q₁ 1, 1]
  let v₂ : Fin 3 → ℝ := ![p₂ 0, p₂ 1, 1]
  let w₂ : Fin 3 → ℝ := ![q₂ 0, q₂ 1, 1]
  have hc1 : v₁ ⨯₃ w₁ ≠ 0 :=
    cross_mk_ne (affineVec_ne_zero _ _) (affineVec_ne_zero _ _)
      (fun heq ↦ h1 (affineToRP2_injective heq))
  have hc2 : v₂ ⨯₃ w₂ ≠ 0 :=
    cross_mk_ne (affineVec_ne_zero _ _) (affineVec_ne_zero _ _)
      (fun heq ↦ h2 (affineToRP2_injective heq))
  intro heq
  simp only [joinPoints_def, affineToRP2_def] at heq
  change (Projectivization.mk ℝ v₁ (affineVec_ne_zero _ _)).cross
      (Projectivization.mk ℝ w₁ (affineVec_ne_zero _ _)) =
    (Projectivization.mk ℝ v₂ (affineVec_ne_zero _ _)).cross
      (Projectivization.mk ℝ w₂ (affineVec_ne_zero _ _)) at heq
  simp only [Projectivization.cross_mk, hc1, hc2, ↓reduceDIte] at heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hc1 hc2).mp heq
  apply hdet
  have hdot : dotProduct v₂ (v₁ ⨯₃ w₁) = 0 := by
    have h0 : dotProduct v₂ (v₂ ⨯₃ w₂) = 0 := by
      rw [dotProduct_crossProduct_eq_det]
      erw [Matrix.det_fin_three]; simp; ring
    have hc' : v₁ ⨯₃ w₁ = (c : ℝ) • (v₂ ⨯₃ w₂) := by simpa using hc.symm
    rw [hc', dotProduct_smul, smul_eq_mul, h0, mul_zero]
  simpa [dotProduct_crossProduct_eq_det] using hdot

private lemma convex_octa_inv_hypotheses {A : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (hA : IsAffineConvexPolygon A) :
    let A' : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 := ⟨fun i ↦ affineToRP2 (A i)⟩
    (∀ i : Fin 8, A' (i - 1) ≠ A' i) ∧
    (∀ i : Fin 8, joinPoints (A' (i - 1)) (A' i) ≠
      joinPoints (A' (i - 1 - Fin.ofNat 8 3)) (A' (i - Fin.ofNat 8 3))) ∧
    (∀ i : Fin 8, rawPentagramInvStep 3 A' i ≠ rawPentagramInvStep 3 A' (i + Fin.ofNat 8 3)) ∧
    (∀ i : Fin 8, joinPoints (A' (i - 1)) (A' i) ≠ joinPoints (A' i) (A' (i + 1))) := by
  intro A'
  have hside : ∀ i : Fin 8, A' (i - 1) ≠ A' i := fun i ↦
    affineConvex_vertices_distinct hA (by fin_cases i <;> decide)
  have hnondeg : ∀ i : Fin 8, joinPoints (A' (i - 1)) (A' i) ≠
      joinPoints (A' (i - 1 - Fin.ofNat 8 3)) (A' (i - Fin.ofNat 8 3)) := fun i ↦
    joinPoints_affine_ne_of_det_ne_zero
      (fun h ↦ hside i (congrArg affineToRP2 h))
      (fun h ↦ hside (i - 3) (by
        have hsub : (i - 3 : Fin 8) - 1 = i - 1 - Fin.ofNat 8 3 := by fin_cases i <;> rfl
        simpa [A', hsub] using congrArg affineToRP2 h))
      (affineConvex_three_distinct_det_ne_zero hA (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  have hlines : ∀ i : Fin 8, joinPoints (A' (i - 1)) (A' i) ≠ joinPoints (A' i) (A' (i + 1)) := by
    intro i
    simp only [joinPoints_def]
    rw [Projectivization.cross_comm (A' i) (A' (i + 1))]
    exact joinPoints_affine_ne_of_det_ne_zero
      (fun h ↦ hside i (congrArg affineToRP2 h))
      (fun h ↦ hside (i + 1) (by simpa [A'] using congrArg affineToRP2 h.symm))
      (affineConvex_three_distinct_det_ne_zero hA (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  refine ⟨hside, hnondeg, fun i ↦ ?_, hlines⟩
  obtain ⟨_, s, hs, hconv⟩ := hA
  let v : Fin 8 → Fin 3 → ℝ := fun j ↦ ![A j 0, A j 1, 1]
  let l₀ := v (i - 1) ⨯₃ v i
  let l₅ := v (i - 4) ⨯₃ v (i - 3)
  let l₃ := v (i + 2) ⨯₃ v (i + 3)
  have hsub1 : (i - 1 - Fin.ofNat 8 3 : Fin 8) = i - 4 := by fin_cases i <;> rfl
  have hsub2 : (i - Fin.ofNat 8 3 : Fin 8) = i - 3 := rfl
  have hsub3 : (i + Fin.ofNat 8 3 - 1 : Fin 8) = i + 2 := by fin_cases i <;> rfl
  have hsub4 : (i + Fin.ofNat 8 3 : Fin 8) = i + 3 := rfl
  have hsub5 : (i + Fin.ofNat 8 3 - 1 - Fin.ofNat 8 3 : Fin 8) = i - 1 := by
    fin_cases i <;> rfl
  have hsub6 : (i + Fin.ofNat 8 3 - Fin.ofNat 8 3 : Fin 8) = i := by fin_cases i <;> rfl
  have hsub5' : (i + 2 - Fin.ofNat 8 3 : Fin 8) = i - 1 := by fin_cases i <;> rfl
  have hsub6' : (i + 3 - Fin.ofNat 8 3 : Fin 8) = i := by fin_cases i <;> rfl
  have hl₀ : l₀ ≠ 0 := cross_mk_ne (affineVec_ne_zero _ _) (affineVec_ne_zero _ _)
    (fun h ↦ hside i h)
  have hl₅ : l₅ ≠ 0 := cross_mk_ne (affineVec_ne_zero _ _) (affineVec_ne_zero _ _) (by
    have h := hside (i - 3)
    have hsub : (i - 3 : Fin 8) - 1 = i - 4 := by fin_cases i <;> rfl
    rwa [hsub] at h)
  have hl₃ : l₃ ≠ 0 := cross_mk_ne (affineVec_ne_zero _ _) (affineVec_ne_zero _ _) (by
    have h := hside (i + 3)
    have hsub : (i + 3 : Fin 8) - 1 = i + 2 := by fin_cases i <;> rfl
    rwa [hsub] at h)
  have hp1 : l₀ ⨯₃ l₅ ≠ 0 := by
    intro h0; apply hnondeg i
    rw [hsub1, hsub2]
    dsimp only [joinPoints_def]
    change (Projectivization.mk ℝ (v (i - 1)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v i) (affineVec_ne_zero _ _)) =
      (Projectivization.mk ℝ (v (i - 4)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v (i - 3)) (affineVec_ne_zero _ _))
    simp only [Projectivization.cross_mk]
    rw [dite_eq_right hl₀, dite_eq_right hl₅]
    exact mk_eq_mk_of_crossProduct_eq_zero hl₀ hl₅ h0
  have hp2 : l₃ ⨯₃ l₀ ≠ 0 := by
    intro h0
    have hnd := hnondeg (i + 3)
    have ha : (i + 3 : Fin 8) - 1 = i + 2 := by fin_cases i <;> rfl
    have hb : (i + 3 : Fin 8) - 1 - Fin.ofNat 8 3 = i - 1 := by fin_cases i <;> rfl
    have hc : (i + 3 : Fin 8) - Fin.ofNat 8 3 = i := by fin_cases i <;> rfl
    rw [hb, hc, ha] at hnd
    apply hnd
    dsimp only [joinPoints_def]
    change (Projectivization.mk ℝ (v (i + 2)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v (i + 3)) (affineVec_ne_zero _ _)) =
      (Projectivization.mk ℝ (v (i - 1)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v i) (affineVec_ne_zero _ _))
    simp only [Projectivization.cross_mk]
    rw [dite_eq_right hl₃, dite_eq_right hl₀]
    exact mk_eq_mk_of_crossProduct_eq_zero hl₃ hl₀ h0
  have hLdet : Matrix.det ![l₀, l₅, l₃] ≠ 0 := by
    let Qm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v i, v (i - 3), v (i + 3)]
    let Lm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![l₀, l₅, l₃]
    have hzero : ∀ a b : Fin 8, dotProduct (v b) (v (a - 1) ⨯₃ v a) =
        orientDet2 (A (a - 1)) (A a) (A b) := fun a b ↦ by
      rw [dotProduct_crossProduct_eq_det, det_orientDet2_eq]
    have hdiag0 : ∀ a : Fin 8, dotProduct (v a) (v (a - 1) ⨯₃ v a) = 0 := fun a ↦ by
      rw [hzero, orientDet2_def]; ring
    have hpos_of : ∀ a b : Fin 8, b ≠ a - 1 → b ≠ a →
        0 < s * dotProduct (v b) (v (a - 1) ⨯₃ v a) := fun a b hb1 hb2 ↦ by
      rw [hzero]
      have hsub : (a - 1 : Fin 8) + 1 = a := sub_add_cancel a 1
      have hne1 : b ≠ a - 1 + 1 := by rwa [hsub]
      simpa [hsub] using hconv (a - 1) b hb1 hne1
    have hsub_3 : (i - 3 : Fin 8) - 1 = i - 4 := by fin_cases i <;> rfl
    have hadd_3 : (i + 3 : Fin 8) - 1 = i + 2 := by fin_cases i <;> rfl
    have hm_ent : Qm * Lmᵀ = Matrix.of ![
        ![0, dotProduct (v i) l₅, dotProduct (v i) l₃],
        ![dotProduct (v (i - 3)) l₀, 0, dotProduct (v (i - 3)) l₃],
        ![dotProduct (v (i + 3)) l₀, dotProduct (v (i + 3)) l₅, 0]] := by
      have hm0 : dotProduct (v i) l₀ = 0 := hdiag0 i
      have hm1 : dotProduct (v (i - 3)) l₅ = 0 := by
        simpa only [l₅, hsub_3] using hdiag0 (i - 3)
      have hm2 : dotProduct (v (i + 3)) l₃ = 0 := by
        simpa only [l₃, hadd_3] using hdiag0 (i + 3)
      ext r c
      fin_cases r <;> fin_cases c
      · simpa [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using hm0
      · simp [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
      · simp [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
      · simp [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
      · simpa [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using hm1
      · simp [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
      · simp [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
      · simp [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
      · simpa [Qm, Lm, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using hm2
    have hdet_prod : (Qm * Lmᵀ).det =
        dotProduct (v i) l₅ * dotProduct (v (i - 3)) l₃ * dotProduct (v (i + 3)) l₀ +
        dotProduct (v i) l₃ * dotProduct (v (i - 3)) l₀ * dotProduct (v (i + 3)) l₅ := by
      rw [hm_ent, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val]
      ring
    have h1n1 : i ≠ (i - 3) - 1 := by fin_cases i <;> decide
    have h1n2 : i ≠ i - 3 := by fin_cases i <;> decide
    have h2n1 : i - 3 ≠ (i + 3) - 1 := by fin_cases i <;> decide
    have h2n2 : i - 3 ≠ i + 3 := by fin_cases i <;> decide
    have h3n1 : i + 3 ≠ i - 1 := by fin_cases i <;> decide
    have h3n2 : i + 3 ≠ i := by fin_cases i <;> decide
    have h4n1 : i ≠ (i + 3) - 1 := by fin_cases i <;> decide
    have h4n2 : i ≠ i + 3 := by fin_cases i <;> decide
    have h5n1 : i - 3 ≠ i - 1 := by fin_cases i <;> decide
    have h5n2 : i - 3 ≠ i := by fin_cases i <;> decide
    have h6n1 : i + 3 ≠ (i - 3) - 1 := by fin_cases i <;> decide
    have h6n2 : i + 3 ≠ i - 3 := by fin_cases i <;> decide
    have hs1 : 0 < s * dotProduct (v i) l₅ := by
      simpa only [l₅, hsub_3] using hpos_of (i - 3) i h1n1 h1n2
    have hs2 : 0 < s * dotProduct (v (i - 3)) l₃ := by
      simpa only [l₃, hadd_3] using hpos_of (i + 3) (i - 3) h2n1 h2n2
    have hs3 : 0 < s * dotProduct (v (i + 3)) l₀ := hpos_of i (i + 3) h3n1 h3n2
    have hs4 : 0 < s * dotProduct (v i) l₃ := by
      simpa only [l₃, hadd_3] using hpos_of (i + 3) i h4n1 h4n2
    have hs5 : 0 < s * dotProduct (v (i - 3)) l₀ := hpos_of i (i - 3) h5n1 h5n2
    have hs6 : 0 < s * dotProduct (v (i + 3)) l₅ := by
      simpa only [l₅, hsub_3] using hpos_of (i - 3) (i + 3) h6n1 h6n2
    have hpos_det : 0 < s ^ 3 * (Qm * Lmᵀ).det := by
      rw [hdet_prod]
      have hid : s ^ 3 * (dotProduct (v i) l₅ * dotProduct (v (i - 3)) l₃ *
            dotProduct (v (i + 3)) l₀ +
          dotProduct (v i) l₃ * dotProduct (v (i - 3)) l₀ *
            dotProduct (v (i + 3)) l₅) =
          (s * dotProduct (v i) l₅) * (s * dotProduct (v (i - 3)) l₃) *
            (s * dotProduct (v (i + 3)) l₀) +
          (s * dotProduct (v i) l₃) * (s * dotProduct (v (i - 3)) l₀) *
            (s * dotProduct (v (i + 3)) l₅) := by ring
      rw [hid]
      exact add_pos (mul_pos (mul_pos hs1 hs2) hs3) (mul_pos (mul_pos hs4 hs5) hs6)
    intro hLm0
    have hQmLm0 : (Qm * Lmᵀ).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose, show Lm.det = 0 from hLm0, mul_zero]
    rw [hQmLm0, mul_zero] at hpos_det
    exact lt_irrefl 0 hpos_det
  intro heq
  have hp1' : rawPentagramInvStep 3 A' i = Projectivization.mk ℝ (l₀ ⨯₃ l₅) hp1 := by
    rw [rawPentagramInvStep_apply, hsub1, hsub2]
    dsimp only [intersectLines_def, joinPoints_def]
    change ((Projectivization.mk ℝ (v (i - 1)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v i) (affineVec_ne_zero _ _))).cross
      ((Projectivization.mk ℝ (v (i - 4)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v (i - 3)) (affineVec_ne_zero _ _))) = _
    simp only [Projectivization.cross_mk]
    rw [dite_eq_right hl₀, dite_eq_right hl₅, Projectivization.cross_mk, dite_eq_right hp1]
  have hp2' : rawPentagramInvStep 3 A' (i + Fin.ofNat 8 3) =
      Projectivization.mk ℝ (l₃ ⨯₃ l₀) hp2 := by
    rw [rawPentagramInvStep_apply, hsub3, hsub4, hsub5', hsub6']
    dsimp only [intersectLines_def, joinPoints_def]
    change ((Projectivization.mk ℝ (v (i + 2)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v (i + 3)) (affineVec_ne_zero _ _))).cross
      ((Projectivization.mk ℝ (v (i - 1)) (affineVec_ne_zero _ _)).cross
        (Projectivization.mk ℝ (v i) (affineVec_ne_zero _ _))) = _
    simp only [Projectivization.cross_mk]
    rw [dite_eq_right hl₃, dite_eq_right hl₀, Projectivization.cross_mk, dite_eq_right hp2]
  rw [hp1', hp2'] at heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hp1 hp2).mp heq
  apply hLdet
  have hdot : dotProduct l₃ (l₀ ⨯₃ l₅) = 0 := by
    have h0 : dotProduct l₃ (l₃ ⨯₃ l₀) = 0 := by
      rw [dotProduct_crossProduct_eq_det]
      erw [Matrix.det_fin_three]; simp; ring
    have hc' : l₀ ⨯₃ l₅ = (c : ℝ) • (l₃ ⨯₃ l₀) := by simpa using hc.symm
    rw [hc', dotProduct_smul, smul_eq_mul, h0, mul_zero]
  simpa [dotProduct_crossProduct_eq_det] using hdot

/-- On any projectively convex octagon `Q`, `T_3(T_3^{-1}(Q)) = Q` unconditionally. -/
theorem rawPentagramStep_rawPentagramInvStep_of_convex {Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hQ : IsProjectivelyConvexPolygon Q) :
    rawPentagramStep 3 (rawPentagramInvStep 3 Q) = Q := by
  obtain ⟨g, A, hA, hAconv⟩ := hQ
  let A' : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 := ⟨fun i ↦ affineToRP2 (A i)⟩
  have hQA' : mapPolygonProj g Q = A' := pentagram_polygon_ext fun i ↦ (hA i).symm
  have hQeq : Q = mapPolygonProj g⁻¹ A' := by
    rw [← hQA', ← mapPolygonProj_mul, inv_mul_cancel, mapPolygonProj_one]
  obtain ⟨hside, hnondeg, hdiag, hlines⟩ := convex_octa_inv_hypotheses hAconv
  have hinv_comm : rawPentagramInvStep 3 (mapPolygonProj g⁻¹ A') =
      mapPolygonProj g⁻¹ (rawPentagramInvStep 3 A') :=
    rawPentagramInvStep_mapPolygonProj 3 g⁻¹ A' hside hnondeg
  have hdiag_lines : ∀ i : Fin 8,
      joinPoints (rawPentagramInvStep 3 A' i) (rawPentagramInvStep 3 A' (i + Fin.ofNat 8 3)) ≠
        joinPoints (rawPentagramInvStep 3 A' (i + 1))
          (rawPentagramInvStep 3 A' (i + 1 + Fin.ofNat 8 3)) := by
    intro i
    rw [joinPoints_rawPentagramInvStep_eq 3 A' hside hnondeg hdiag i,
      joinPoints_rawPentagramInvStep_eq 3 A' hside hnondeg hdiag (i + 1), add_sub_cancel_right]
    exact hlines i
  have hstep_comm : rawPentagramStep 3 (mapPolygonProj g⁻¹ (rawPentagramInvStep 3 A')) =
      mapPolygonProj g⁻¹ (rawPentagramStep 3 (rawPentagramInvStep 3 A')) :=
    rawPentagramStep_mapPolygonProj 3 g⁻¹ (rawPentagramInvStep 3 A') hdiag hdiag_lines
  rw [hQeq, hinv_comm, hstep_comm,
    rawPentagramStep_rawPentagramInvStep 3 A' hside hnondeg hdiag hlines]

private lemma joinPoints_projTransform_inj (g : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {p₁ q₁ p₂ q₂ : ℙ ℝ (Fin 3 → ℝ)} (h1 : p₁ ≠ q₁) (h2 : p₂ ≠ q₂)
    (heq : joinPoints (projTransform g p₁) (projTransform g q₁) =
      joinPoints (projTransform g p₂) (projTransform g q₂)) :
    joinPoints p₁ q₁ = joinPoints p₂ q₂ := by
  revert h1 h2 heq
  induction p₁ using Projectivization.ind with
  | h u hu =>
    induction q₁ using Projectivization.ind with
    | h v hv =>
      induction p₂ using Projectivization.ind with
      | h w hw =>
        induction q₂ using Projectivization.ind with
        | h x hx =>
          intro h1 h2 heq
          have hdet_ne : ((g : Matrix (Fin 3) (Fin 3) ℝ).det) ≠ 0 :=
            ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
          have hadj_unit : IsUnit ((g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr
              (by simpa [Matrix.det_adjugate, Matrix.det_transpose] using pow_ne_zero 2 hdet_ne)
          have hc1 : u ⨯₃ v ≠ 0 := cross_mk_ne hu hv h1
          have hc2 : w ⨯₃ x ≠ 0 := cross_mk_ne hw hx h2
          have hcov1 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec u) ⨯₃
              ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) =
              (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ.mulVec (u ⨯₃ v) :=
            EuclideanGeometry.crossProduct_mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) u v
          have hcov2 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec w) ⨯₃
              ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec x) =
              (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ.mulVec (w ⨯₃ x) :=
            EuclideanGeometry.crossProduct_mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) w x
          have hg1 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec u) ⨯₃
              ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≠ 0 := by
            rw [hcov1]; intro h
            exact hc1 (Matrix.mulVec_injective_of_isUnit hadj_unit (by simpa using h))
          have hg2 : ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec w) ⨯₃
              ((g : Matrix (Fin 3) (Fin 3) ℝ).mulVec x) ≠ 0 := by
            rw [hcov2]; intro h
            exact hc2 (Matrix.mulVec_injective_of_isUnit hadj_unit (by simpa using h))
          simp only [joinPoints_def, projTransform_mk, Projectivization.cross_mk,
            hc1, hc2, hg1, hg2, ↓reduceDIte] at heq ⊢
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hg1 hg2).mp heq
          rw [hcov1, hcov2] at hc
          have hlin : (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ.mulVec ((c : ℝ) • (w ⨯₃ x)) =
              (g : Matrix (Fin 3) (Fin 3) ℝ).adjugateᵀ.mulVec (u ⨯₃ v) := by
            rw [Matrix.mulVec_smul]; exact hc
          exact (Projectivization.mk_eq_mk_iff' ℝ _ _ hc1 hc2).mpr
            ⟨c, Matrix.mulVec_injective_of_isUnit hadj_unit hlin⟩

/-- If both `Q` and `T_3(Q)` are projectively convex octagons, then `T_3^{-1}(T_3(Q)) = Q`. -/
theorem rawPentagramInvStep_rawPentagramStep_of_convex {Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hQ : IsProjectivelyConvexPolygon Q)
    (hT : IsProjectivelyConvexPolygon (rawPentagramStep 3 Q)) :
    rawPentagramInvStep 3 (rawPentagramStep 3 Q) = Q := by
  obtain ⟨g, A, hA, hAconv⟩ := hQ
  let A' : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 := ⟨fun i ↦ affineToRP2 (A i)⟩
  have hQA' : mapPolygonProj g Q = A' := pentagram_polygon_ext fun i ↦ (hA i).symm
  have hQeq : Q = mapPolygonProj g⁻¹ A' := by
    rw [← hQA', ← mapPolygonProj_mul, inv_mul_cancel, mapPolygonProj_one]
  have hdiag : ∀ i : Fin 8, A' i ≠ A' (i + Fin.ofNat 8 3) := fun i ↦
    affineConvex_vertices_distinct hAconv (by fin_cases i <;> decide)
  have hlines : ∀ i : Fin 8, joinPoints (A' i) (A' (i + Fin.ofNat 8 3)) ≠
      joinPoints (A' (i + 1)) (A' (i + 1 + Fin.ofNat 8 3)) := fun i ↦
    joinPoints_affine_ne_of_det_ne_zero
      (fun h ↦ hdiag i (congrArg affineToRP2 h))
      (fun h ↦ hdiag (i + 1) (by simpa [A'] using congrArg affineToRP2 h))
      (affineConvex_three_distinct_det_ne_zero hAconv (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  have hnondeg : ∀ i : Fin 8, joinPoints (A' i) (A' (i + Fin.ofNat 8 3)) ≠
      joinPoints (A' (i - Fin.ofNat 8 3)) (A' i) := by
    intro i
    simp only [joinPoints_def]
    rw [Projectivization.cross_comm (A' i) (A' (i + Fin.ofNat 8 3))]
    exact joinPoints_affine_ne_of_det_ne_zero
      (fun h ↦ hdiag i (congrArg affineToRP2 h.symm))
      (fun h ↦ hdiag (i - 3) (by
        have hsub : (i - 3 : Fin 8) + Fin.ofNat 8 3 = i := by fin_cases i <;> rfl
        simpa [A', hsub] using congrArg affineToRP2 h))
      (affineConvex_three_distinct_det_ne_zero hAconv (by fin_cases i <;> decide)
        (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  have hTA'_conv : IsProjectivelyConvexPolygon (rawPentagramStep 3 A') := by
    have hstep_comm : rawPentagramStep 3 (mapPolygonProj g⁻¹ A') =
        mapPolygonProj g⁻¹ (rawPentagramStep 3 A') :=
      rawPentagramStep_mapPolygonProj 3 g⁻¹ A' hdiag hlines
    rwa [hQeq, hstep_comm, isProjectivelyConvexPolygon_mapProj_iff] at hT
  obtain ⟨h, B, hB, hBconv⟩ := hTA'_conv
  let B' : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 := ⟨fun j ↦ affineToRP2 (B j)⟩
  have hTB' : rawPentagramStep 3 A' = mapPolygonProj h⁻¹ B' := by
    refine pentagram_polygon_ext fun j ↦ ?_
    have hB' : mapPolygonProj h (rawPentagramStep 3 A') j = B' j := (hB j).symm
    rw [mapPolygonProj_apply, ← hB', mapPolygonProj_apply, ← projTransform_mul, inv_mul_cancel,
      projTransform_one]
  have hside_B := (convex_octa_inv_hypotheses hBconv).1
  have hnd_B := (convex_octa_inv_hypotheses hBconv).2.1
  have hvert : ∀ i : Fin 8, rawPentagramStep 3 A' (i - 1) ≠ rawPentagramStep 3 A' i := by
    intro i heq
    rw [hTB'] at heq
    exact hside_B i ((projTransform h⁻¹).injective heq)
  have hnd_TA' : ∀ i : Fin 8,
      joinPoints (rawPentagramStep 3 A' (i - 1)) (rawPentagramStep 3 A' i) ≠
        joinPoints (rawPentagramStep 3 A' (i - 1 - Fin.ofNat 8 3))
          (rawPentagramStep 3 A' (i - Fin.ofNat 8 3)) := by
    intro i heq
    rw [hTB'] at heq
    have hs2 : B' (i - 1 - Fin.ofNat 8 3) ≠ B' (i - Fin.ofNat 8 3) := by
      have hsub : (i - Fin.ofNat 8 3 : Fin 8) - 1 = i - 1 - Fin.ofNat 8 3 := by abel
      simpa only [hsub] using hside_B (i - Fin.ofNat 8 3)
    exact hnd_B i (joinPoints_projTransform_inj h⁻¹ (hside_B i) hs2 heq)
  rw [hQeq, rawPentagramStep_mapPolygonProj 3 g⁻¹ A' hdiag hlines,
    rawPentagramInvStep_mapPolygonProj 3 g⁻¹ (rawPentagramStep 3 A') hvert hnd_TA',
    rawPentagramInvStep_rawPentagramStep 3 A' hdiag hlines hvert hnondeg]

/-- On a two-sided `(8, 3)`-pentagram orbit whose nonpositive iterates are all convex, every
step `j ≤ 0` also satisfies `P j = rawPentagramStep 3 (P (j - 1))`. -/
theorem isPentagramOrbit_backward_step_of_convex {P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hP : IsPentagramOrbit 3 P)
    (hconv : ∀ j : ℤ, j ≤ 0 → IsProjectivelyConvexPolygon (P j)) :
    ∀ j : ℤ, j ≤ 0 → P j = rawPentagramStep 3 (P (j - 1)) := by
  intro j hj
  rw [hP.2 j hj, rawPentagramStep_rawPentagramInvStep_of_convex (hconv j hj)]

/-- **Pentagram Rigidity Conjecture (`Conjecture 1.1`, `1intro.tex:44-48`)**: if `(n, k)` are not
both even with `n ≥ 7` and `2 < k` and `2 * k < n`, and every iterate `P_j` (`j ∈ ℤ`) in a
two-sided `(n, k)`-pentagram orbit is projectively convex, then `P_j` is convex Poncelet for all
`j ∈ ℤ`. -/
def PentagramRigidityConjecture : Prop :=
  ∀ (n k : ℕ) [NeZero n] (P : ℤ → Polygon (ℙ ℝ (Fin 3 → ℝ)) n),
    ¬ (Even n ∧ Even k) → 7 ≤ n → 2 < k → 2 * k < n →
    IsPentagramOrbit k P →
    (∀ j : ℤ, IsProjectivelyConvexPolygon (P j)) →
    ∀ j : ℤ, IsProjectivelyConvexPolygon (P j) ∧ IsPonceletPolygon (P j)

end Papers.arxiv_2108_07604


