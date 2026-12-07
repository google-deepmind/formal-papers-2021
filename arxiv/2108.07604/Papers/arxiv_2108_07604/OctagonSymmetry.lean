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

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rotational and Dihedral Symmetries of Octagons

Formalizes `4`-fold rotational symmetry, pure geometric `8`-fold dihedral symmetry (through
vertices vs bisecting edges), regular `8`-gons, normal form reduction of convex `4`-fold
symmetric `8`-gons to `octaParam x y`, and characterizations for `octaParam x y` and on
`convexOctaRegion`, using `TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

* `Papers.arxiv_2108_07604.similarityDetSign`, `similarityEquiv_eq_mkSimilarity2D`
* `Papers.arxiv_2108_07604.rot90GL3`, `IsPlanarReflection`
* `Papers.arxiv_2108_07604.HasFourFoldRotationalSymmetry`,
  `HasEightFoldDihedralVertexSymmetry`, `HasEightFoldDihedralEdgeSymmetry`, `IsRegularOctagon`
* `Papers.arxiv_2108_07604.exists_octaParam_of_fourFold_convex`,
  `hasEightFoldDihedralVertexSymmetry_octaParam_iff`,
  `hasEightFoldDihedralEdgeSymmetry_octaParam_iff`, `isRegularOctagon_octaParam_iff`,
  `isRegularOctagon_iff_convex_and_dihedral`

## Source correspondence

* `1intro.tex` lines 57–71 (`Theorem 1.2` hypotheses).
* `3proof.tex` lines 6–48, 151–193, 280–290 (``).
-/

public section

namespace Papers.arxiv_2108_07604

open Matrix
open scoped LinearAlgebra.Projectivization Matrix

private lemma polygon_ext {α : Type*} {n : ℕ} {P Q : Polygon α n}
    (h : ∀ i : Fin n, P i = Q i) : P = Q := by cases P; cases Q; congr; exact funext h

private lemma projTransform_inv {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin 3) K) :
    (projTransform g)⁻¹ = projTransform g⁻¹ := by
  ext p; apply (projTransform g).injective
  change (projTransform g) ((projTransform g).symm p) = _
  rw [Equiv.apply_symm_apply, ← projTransform_mul, mul_inv_cancel, projTransform_one]

private lemma projTransform_pow {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (n : ℕ) :
    projTransform g ^ n = projTransform (g ^ n) := by
  induction n with
  | zero => ext p; simp [Equiv.Perm.one_apply]
  | succ n ih => ext p; simp [pow_succ, ih, Equiv.Perm.mul_apply, projTransform_mul]

private lemma mapPolygonProj_reversePolygon {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin 3) K) (P : Polygon (ℙ K (Fin 3 → K)) n) :
    reversePolygon (mapPolygonProj g P) = mapPolygonProj g (reversePolygon P) :=
  polygon_ext fun i ↦ by simp [reversePolygon_apply, mapPolygonProj_apply]

private lemma reversePolygon_reversePolygon {α : Type*} {n : ℕ} (P : Polygon α n) :
    reversePolygon (reversePolygon P) = P :=
  polygon_ext fun i ↦ by simp [reversePolygon_apply, neg_neg]

private lemma similarityToGL3_inv (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityToGL3 S⁻¹ = (similarityToGL3 S)⁻¹ := by
  symm; rw [inv_eq_iff_mul_eq_one, ← similarityToGL3_mul, mul_inv_cancel, similarityToGL3_one]

private lemma similarityToGL3_pow (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) : similarityToGL3 (S ^ n) = similarityToGL3 S ^ n := by
  induction n with
  | zero => simp [similarityToGL3_one]
  | succ n ih => rw [pow_succ, similarityToGL3_mul, ih, pow_succ]

/-! ### 1. Orientation Sign and Coordinate Decomposition for Planar Similarities -/

private lemma linearIsom_fin2_ortho
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let u := L !₂[1, 0]; let v := L !₂[0, 1]
    u 0 ^ 2 + u 1 ^ 2 = 1 ∧ v 0 ^ 2 + v 1 ^ 2 = 1 ∧ u 0 * v 0 + u 1 * v 1 = 0 := by
  intro u v
  have hn : ∀ w : EuclideanSpace ℝ (Fin 2), L w 0 ^ 2 + L w 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w ↦ by
    have h := congrArg (· ^ 2) (L.norm_map w)
    rwa [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
  have hu := hn !₂[1, 0]; norm_num at hu
  have hv := hn !₂[0, 1]; norm_num at hv
  have huv := hn (!₂[1, 0] + !₂[0, 1])
  rw [map_add] at huv; simp only [Fin.isValue, PiLp.add_apply] at huv; norm_num at huv
  exact ⟨hu, hv, by linarith⟩

private lemma linearIsom_fin2_apply
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : L q = q 0 • L !₂[1, 0] + q 1 • L !₂[0, 1] := by
  have hq : q = q 0 • !₂[(1 : ℝ), 0] + q 1 • !₂[(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hq]; rw [map_add, map_smul, map_smul]

/-- Determinant sign (`±1`) of the linear isometric part of a planar similarity `S`. -/
noncomputable def similarityDetSign (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  S.linearIsom !₂[1, 0] 0 * S.linearIsom !₂[0, 1] 1 -
    S.linearIsom !₂[1, 0] 1 * S.linearIsom !₂[0, 1] 0

theorem similarityDetSign_def (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityDetSign S = S.linearIsom !₂[1, 0] 0 * S.linearIsom !₂[0, 1] 1 -
      S.linearIsom !₂[1, 0] 1 * S.linearIsom !₂[0, 1] 0 := by rfl

theorem similarityDetSign_eq_one_or_neg_one
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityDetSign S = 1 ∨ similarityDetSign S = -1 := by
  obtain ⟨hu, hv, huv⟩ := linearIsom_fin2_ortho S.linearIsom
  set u := S.linearIsom !₂[1, 0]; set v := S.linearIsom !₂[0, 1]
  have hid : (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  exact sq_eq_one_iff.mp (by rw [similarityDetSign_def]; nlinarith)

@[simp]
theorem similarityDetSign_one :
    similarityDetSign (1 : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) = 1 := by
  simp [similarityDetSign_def, TauCeti.SimilarityEquiv.one_linearIsom]

theorem similarityDetSign_mul (S₁ S₂ : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityDetSign (S₁ * S₂) = similarityDetSign S₁ * similarityDetSign S₂ := by
  rw [similarityDetSign_def, similarityDetSign_def, similarityDetSign_def]
  simp only [TauCeti.SimilarityEquiv.mul_linearIsom, LinearIsometryEquiv.trans_apply]
  rw [linearIsom_fin2_apply S₁.linearIsom (S₂.linearIsom !₂[1, 0]),
    linearIsom_fin2_apply S₁.linearIsom (S₂.linearIsom !₂[0, 1])]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem similarityDetSign_inv (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityDetSign S⁻¹ = similarityDetSign S := by
  have hmul : similarityDetSign S * similarityDetSign S⁻¹ = 1 := by
    rw [← similarityDetSign_mul, mul_inv_cancel, similarityDetSign_one]
  rcases similarityDetSign_eq_one_or_neg_one S with h | h <;>
    rcases similarityDetSign_eq_one_or_neg_one S⁻¹ with h' | h' <;> simp_all

theorem similarityDetSign_conj (S F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    similarityDetSign (S * F * S⁻¹) = similarityDetSign F := by
  rw [similarityDetSign_mul, similarityDetSign_mul, similarityDetSign_inv]
  rcases similarityDetSign_eq_one_or_neg_one S with h | h <;> simp [h]

private lemma similarityDetSign_of_mat_sign {S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))}
    {a b c d tx ty r s : ℝ} (hr : 0 < r) (hs_eq : s = 1 ∨ s = -1)
    (hmat : (similarityToGL3 S : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![a, b, tx], ![c, d, ty], ![0, 0, 1]])
    (hdet : a * d - c * b = s * r) : similarityDetSign S = s := by
  have h00 : S.scale * S.linearIsom !₂[1, 0] 0 = a := by
    simpa [coe_similarityToGL3] using congrFun (congrFun hmat 0) 0
  have h01 : S.scale * S.linearIsom !₂[0, 1] 0 = b := by
    simpa [coe_similarityToGL3] using congrFun (congrFun hmat 0) 1
  have h10 : S.scale * S.linearIsom !₂[1, 0] 1 = c := by
    simpa [coe_similarityToGL3] using congrFun (congrFun hmat 1) 0
  have h11 : S.scale * S.linearIsom !₂[0, 1] 1 = d := by
    simpa [coe_similarityToGL3] using congrFun (congrFun hmat 1) 1
  have hsc : S.scale ^ 2 * similarityDetSign S = s * r := by
    rw [similarityDetSign_def, ← hdet, ← h00, ← h01, ← h10, ← h11]; ring
  have hs2 : 0 < S.scale ^ 2 := sq_pos_of_ne_zero S.scale_pos.ne'
  rcases similarityDetSign_eq_one_or_neg_one S with h | h <;> rcases hs_eq with rfl | rfl
  · exact h
  · exfalso; rw [h] at hsc; linarith
  · exfalso; rw [h] at hsc; linarith
  · exact h

@[simp]
theorem similarityDetSign_mkSimilarity2D_pos (a b tx ty : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    similarityDetSign (mkSimilarity2D a b tx ty true h) = 1 :=
  similarityDetSign_of_mat_sign (lt_of_le_of_ne (by positivity) h.symm) (Or.inl rfl)
    (coe_similarityToGL3_mkSimilarity2D_pos a b tx ty h) (by ring)

@[simp]
theorem similarityDetSign_mkSimilarity2D_neg (a b tx ty : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    similarityDetSign (mkSimilarity2D a b tx ty false h) = -1 :=
  similarityDetSign_of_mat_sign (lt_of_le_of_ne (by positivity) h.symm) (Or.inr rfl)
    (coe_similarityToGL3_mkSimilarity2D_neg a b tx ty h) (by ring)

/-- Every planar similarity equals `mkSimilarity2D a b tx ty orient _` for explicit coordinates
`a = S.scale * (S.linearIsom !₂[1, 0]) 0`, `b = S.scale * (S.linearIsom !₂[1, 0]) 1`. -/
theorem similarityEquiv_eq_mkSimilarity2D
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    let a := S.scale * (S.linearIsom !₂[1, 0]) 0
    let b := S.scale * (S.linearIsom !₂[1, 0]) 1
    let tx := S.transVec 0; let ty := S.transVec 1
    ∃ (orient : Bool) (h : a ^ 2 + b ^ 2 ≠ 0),
      similarityDetSign S = (if orient then 1 else -1) ∧
      S = mkSimilarity2D a b tx ty orient h := by
  intro a b tx ty
  obtain ⟨hu, _, huv⟩ := linearIsom_fin2_ortho S.linearIsom
  set u := S.linearIsom !₂[1, 0]; set v := S.linearIsom !₂[0, 1]
  have hne : a ^ 2 + b ^ 2 ≠ 0 := by
    have hid : a ^ 2 + b ^ 2 = S.scale ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by simp only [a, b]; ring
    rw [hid, hu, mul_one]; exact pow_ne_zero 2 S.scale_pos.ne'
  have hv0 : v 0 = -(similarityDetSign S * u 1) := by
    have hid : u 0 * (u 0 * v 0 + u 1 * v 1) - u 1 * (u 0 * v 1 - u 1 * v 0) = v 0 := by
      calc _ = (u 0 ^ 2 + u 1 ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hu, one_mul]
    rw [similarityDetSign_def]; linear_combination (u 0) * huv - hid
  have hv1 : v 1 = similarityDetSign S * u 0 := by
    have hid : u 1 * (u 0 * v 0 + u 1 * v 1) + u 0 * (u 0 * v 1 - u 1 * v 0) = v 1 := by
      calc _ = (u 0 ^ 2 + u 1 ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hu, one_mul]
    rw [similarityDetSign_def]; linear_combination (u 1) * huv - hid
  rcases similarityDetSign_eq_one_or_neg_one S with hd | hd
  · refine ⟨true, hne, by simp [hd], TauCeti.SimilarityEquiv.eq_of_forall_apply_eq fun q ↦ ?_⟩
    rw [TauCeti.SimilarityEquiv.toFun_def, linearIsom_fin2_apply S.linearIsom q,
      mkSimilarity2D_apply_pos]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    · change S.scale * (q 0 * u 0 + q 1 * v 0) + S.transVec 0 = a * q 0 - b * q 1 + tx
      rw [hv0, hd]; simp only [one_mul, a, b, tx]; ring
    · change S.scale * (q 0 * u 1 + q 1 * v 1) + S.transVec 1 = b * q 0 + a * q 1 + ty
      rw [hv1, hd]; simp only [one_mul, a, b, ty]; ring
  · refine ⟨false, hne, by simp [hd], TauCeti.SimilarityEquiv.eq_of_forall_apply_eq fun q ↦ ?_⟩
    rw [TauCeti.SimilarityEquiv.toFun_def, linearIsom_fin2_apply S.linearIsom q,
      mkSimilarity2D_apply_neg]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    · change S.scale * (q 0 * u 0 + q 1 * v 0) + S.transVec 0 = a * q 0 + b * q 1 + tx
      rw [hv0, hd]; simp only [neg_one_mul, neg_neg, a, b, tx]; ring
    · change S.scale * (q 0 * u 1 + q 1 * v 1) + S.transVec 1 = b * q 0 - a * q 1 + ty
      rw [hv1, hd]; simp only [neg_one_mul, a, b, ty]; ring

/-! ### 2. `90°` Rotation, Planar Reflections, and Dihedral Symmetry Predicates -/

/-- The `90°` counterclockwise rotation `ρ([x : y : z]) = [-y : x : z]` (`3proof.tex:12`). -/
noncomputable def rot90GL3 : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  similarityToGL3 (mkSimilarity2D 0 1 0 0 true (by norm_num))

theorem rot90GL3_def :
    rot90GL3 = similarityToGL3 (mkSimilarity2D 0 1 0 0 true (by norm_num)) := by rfl

@[simp]
theorem coe_rot90GL3 :
    (rot90GL3 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  simp [rot90GL3_def]

/-- A planar similarity `F` is a *reflection* if `F^2 = 1` and its linear part has determinant
sign `-1`. -/
def IsPlanarReflection (F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) : Prop :=
  F ^ 2 = 1 ∧ similarityDetSign F = -1

theorem isPlanarReflection_def (F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarReflection F ↔ F ^ 2 = 1 ∧ similarityDetSign F = -1 := by rfl

theorem IsPlanarReflection.conj {F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))}
    (hF : IsPlanarReflection F) (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarReflection (S * F * S⁻¹) := by
  refine ⟨?_, by rw [similarityDetSign_conj, hF.2]⟩
  calc (S * F * S⁻¹) ^ 2 = (S * F * S⁻¹) * (S * F * S⁻¹) := pow_two _
    _ = S * F ^ 2 * S⁻¹ := by rw [pow_two]; group
    _ = 1 := by rw [hF.1]; group

theorem isPlanarReflection_scale_one
    {F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))} (hF : IsPlanarReflection F) :
    F.scale = 1 := by
  have h1 : (F ^ 2) !₂[1, 0] = !₂[1, 0] := by rw [hF.1, TauCeti.SimilarityEquiv.one_apply]
  have h0 : (F ^ 2) !₂[0, 0] = !₂[0, 0] := by rw [hF.1, TauCeti.SimilarityEquiv.one_apply]
  have hn1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hdist : 1 = F.scale * (F.scale * 1) := by
    conv_lhs => rw [← hn1, ← h1, ← h0, pow_two, TauCeti.SimilarityEquiv.mul_apply,
      TauCeti.SimilarityEquiv.mul_apply]
    rw [F.norm_sub_apply, F.norm_sub_apply, hn1]
  nlinarith [F.scale_pos]

/-- An `8`-gon has `4`-fold rotational symmetry if some planar similarity `S` of order `4`
(`S^4 = 1`, `S^2 ≠ 1`) cycles its vertex labels by `+2` or `-2` (`1intro.tex:59`). -/
def HasFourFoldRotationalSymmetry (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) : Prop :=
  ∃ S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)),
    projTransform (similarityToGL3 S) ^ 4 = Equiv.refl _ ∧
    projTransform (similarityToGL3 S) ^ 2 ≠ Equiv.refl _ ∧
    ((∀ i : Fin 8, P (i + 2) = projTransform (similarityToGL3 S) (P i)) ∨
     (∀ i : Fin 8, P (i - 2) = projTransform (similarityToGL3 S) (P i)))

theorem hasFourFoldRotationalSymmetry_def (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasFourFoldRotationalSymmetry P ↔
      ∃ S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)),
        projTransform (similarityToGL3 S) ^ 4 = Equiv.refl _ ∧
        projTransform (similarityToGL3 S) ^ 2 ≠ Equiv.refl _ ∧
        ((∀ i : Fin 8, P (i + 2) = projTransform (similarityToGL3 S) (P i)) ∨
         (∀ i : Fin 8, P (i - 2) = projTransform (similarityToGL3 S) (P i))) := by rfl

/-- An `8`-gon has `8`-fold dihedral symmetry with symmetry lines containing the vertices if it has
`4`-fold rotational symmetry and admits a planar reflection `F` mapping `P (k + i)` to `P (k - i)`
(`1intro.tex:64-65`). -/
def HasEightFoldDihedralVertexSymmetry (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) : Prop :=
  HasFourFoldRotationalSymmetry P ∧
    ∃ (F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (k : Fin 8),
      IsPlanarReflection F ∧
      ∀ i : Fin 8, P (k - i) = projTransform (similarityToGL3 F) (P (k + i))

theorem hasEightFoldDihedralVertexSymmetry_def (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasEightFoldDihedralVertexSymmetry P ↔
      HasFourFoldRotationalSymmetry P ∧
        ∃ (F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (k : Fin 8),
          IsPlanarReflection F ∧
          ∀ i : Fin 8, P (k - i) = projTransform (similarityToGL3 F) (P (k + i)) := by rfl

/-- An `8`-gon has `8`-fold dihedral symmetry with symmetry lines bisecting the edges if it has
`4`-fold rotational symmetry and admits a planar reflection `F` mapping `P (k + i)` to
`P (k + 1 - i)` (`1intro.tex:67-68`). -/
def HasEightFoldDihedralEdgeSymmetry (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) : Prop :=
  HasFourFoldRotationalSymmetry P ∧
    ∃ (F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (k : Fin 8),
      IsPlanarReflection F ∧
      ∀ i : Fin 8, P (k + 1 - i) = projTransform (similarityToGL3 F) (P (k + i))

theorem hasEightFoldDihedralEdgeSymmetry_def (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasEightFoldDihedralEdgeSymmetry P ↔
      HasFourFoldRotationalSymmetry P ∧
        ∃ (F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (k : Fin 8),
          IsPlanarReflection F ∧
          ∀ i : Fin 8, P (k + 1 - i) = projTransform (similarityToGL3 F) (P (k + i)) := by rfl

/-- An `8`-gon is *regular* if it is similar (modulo orientation reversal) to the regular convex
`8`-gon `P(1/√2, 1/√2)` (`1intro.tex:61`, `3proof.tex:161-166`). -/
def IsRegularOctagon (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) : Prop :=
  ∃ S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)),
    P = mapPolygonProj (similarityToGL3 S) (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∨
    reversePolygon P =
      mapPolygonProj (similarityToGL3 S) (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2))

theorem isRegularOctagon_def (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    IsRegularOctagon P ↔
      ∃ S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)),
        P = mapPolygonProj (similarityToGL3 S) (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∨
        reversePolygon P =
          mapPolygonProj (similarityToGL3 S) (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
  by rfl

/-! ### 3. Similarity and Reversal Invariance of Symmetry Predicates -/

private lemma mapProj_symm_iff {Pred : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 → Prop}
    (hfwd : ∀ (T : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
      (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8),
      Pred Q → Pred (mapPolygonProj (similarityToGL3 T) Q))
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    Pred (mapPolygonProj (similarityToGL3 S) P) ↔ Pred P := by
  refine ⟨fun h ↦ ?_, hfwd S P⟩
  have hP : P = mapPolygonProj (similarityToGL3 S⁻¹) (mapPolygonProj (similarityToGL3 S) P) := by
    rw [← mapPolygonProj_mul, ← similarityToGL3_mul, inv_mul_cancel, similarityToGL3_one,
      mapPolygonProj_one]
  rw [hP]; exact hfwd S⁻¹ (mapPolygonProj (similarityToGL3 S) P) h

private lemma reversePolygon_symm_iff {Pred : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 → Prop}
    (hfwd : ∀ Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8, Pred Q → Pred (reversePolygon Q))
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) : Pred (reversePolygon P) ↔ Pred P :=
  ⟨fun h ↦ (reversePolygon_reversePolygon P) ▸ hfwd (reversePolygon P) h, hfwd P⟩

private lemma projTransform_conj_apply
    (T F : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (p : ℙ ℝ (Fin 3 → ℝ)) :
    projTransform (similarityToGL3 T) (projTransform (similarityToGL3 F) p) =
      projTransform (similarityToGL3 (T * F * T⁻¹)) (projTransform (similarityToGL3 T) p) := by
  simp only [similarityToGL3_mul, similarityToGL3_inv, projTransform_mul, ← projTransform_inv]
  exact congrArg (fun q ↦ projTransform (similarityToGL3 T) (projTransform (similarityToGL3 F) q))
    (Equiv.symm_apply_apply (projTransform (similarityToGL3 T)) p).symm

theorem hasFourFoldRotationalSymmetry_mapProj_iff
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasFourFoldRotationalSymmetry (mapPolygonProj (similarityToGL3 S) P) ↔
      HasFourFoldRotationalSymmetry P := by
  refine mapProj_symm_iff (fun T Q ⟨R, hR4, hR2, hcycle⟩ ↦ ?_) S P
  set e := projTransform (similarityToGL3 T); set r := projTransform (similarityToGL3 R)
  set r' := projTransform (similarityToGL3 (T * R * T⁻¹))
  have hr' : r' = e * r * e⁻¹ := by
    simp only [r', e, r, similarityToGL3_mul, similarityToGL3_inv, projTransform_inv]
    ext p; simp [Equiv.Perm.mul_apply, projTransform_mul]
  have hr'4 : r' ^ 4 = Equiv.refl _ := by
    rw [hr']; calc (e * r * e⁻¹) ^ 4 = e * r ^ 4 * e⁻¹ := by simp [conj_pow]
      _ = e * 1 * e⁻¹ := by rw [hR4]; rfl
      _ = Equiv.refl _ := by simp; rfl
  have hr'2 : r' ^ 2 ≠ Equiv.refl _ := fun heq ↦ hR2 <| by
    change r' ^ 2 = 1 at heq
    rw [hr', conj_pow] at heq
    change r ^ 2 = 1
    calc r ^ 2 = e⁻¹ * (e * r ^ 2 * e⁻¹) * e := by group
      _ = 1 := by rw [heq]; group
  refine ⟨T * R * T⁻¹, hr'4, hr'2, ?_⟩
  rcases hcycle with hp | hm
  · left; intro i; simp only [mapPolygonProj_apply, hp i]; exact projTransform_conj_apply T R (Q i)
  · right; intro i; simp only [mapPolygonProj_apply, hm i]; exact projTransform_conj_apply T R (Q i)

theorem hasFourFoldRotationalSymmetry_reversePolygon_iff (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasFourFoldRotationalSymmetry (reversePolygon P) ↔ HasFourFoldRotationalSymmetry P := by
  refine reversePolygon_symm_iff (fun Q ⟨R, hR4, hR2, hcycle⟩ ↦ ⟨R, hR4, hR2, ?_⟩) P
  rcases hcycle with hp | hm
  · right; intro i
    simp only [reversePolygon_apply, show -(i - 2 : Fin 8) = -i + 2 by abel, hp (-i)]
  · left; intro i
    simp only [reversePolygon_apply, show -(i + 2 : Fin 8) = -i - 2 by abel, hm (-i)]

theorem hasEightFoldDihedralVertexSymmetry_mapProj_iff
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasEightFoldDihedralVertexSymmetry (mapPolygonProj (similarityToGL3 S) P) ↔
      HasEightFoldDihedralVertexSymmetry P :=
  mapProj_symm_iff (fun T Q ⟨h4, F, k, hF, hsym⟩ ↦
    ⟨(hasFourFoldRotationalSymmetry_mapProj_iff T Q).mpr h4, T * F * T⁻¹, k, hF.conj T, fun i ↦ by
      simp only [mapPolygonProj_apply, hsym i]; exact projTransform_conj_apply T F (Q (k + i))⟩) S P

theorem hasEightFoldDihedralVertexSymmetry_reversePolygon_iff (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasEightFoldDihedralVertexSymmetry (reversePolygon P) ↔
      HasEightFoldDihedralVertexSymmetry P := by
  refine reversePolygon_symm_iff (fun Q ⟨h4, F, k, hF, hsym⟩ ↦ ?_) P
  refine ⟨(hasFourFoldRotationalSymmetry_reversePolygon_iff Q).mpr h4, F, -k, hF, fun i ↦ ?_⟩
  have hsym' := hsym (-i)
  rw [show (k - -i : Fin 8) = k + i by abel, show (k + -i : Fin 8) = k - i by abel] at hsym'
  simpa only [reversePolygon_apply, show -(-k - i : Fin 8) = k + i by abel,
    show -(-k + i : Fin 8) = k - i by abel] using hsym'

theorem hasEightFoldDihedralEdgeSymmetry_mapProj_iff
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasEightFoldDihedralEdgeSymmetry (mapPolygonProj (similarityToGL3 S) P) ↔
      HasEightFoldDihedralEdgeSymmetry P :=
  mapProj_symm_iff (fun T Q ⟨h4, F, k, hF, hsym⟩ ↦
    ⟨(hasFourFoldRotationalSymmetry_mapProj_iff T Q).mpr h4, T * F * T⁻¹, k, hF.conj T, fun i ↦ by
      simp only [mapPolygonProj_apply, hsym i]; exact projTransform_conj_apply T F (Q (k + i))⟩) S P

theorem hasEightFoldDihedralEdgeSymmetry_reversePolygon_iff (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    HasEightFoldDihedralEdgeSymmetry (reversePolygon P) ↔
      HasEightFoldDihedralEdgeSymmetry P := by
  refine reversePolygon_symm_iff (fun Q ⟨h4, F, k, hF, hsym⟩ ↦ ?_) P
  refine ⟨(hasFourFoldRotationalSymmetry_reversePolygon_iff Q).mpr h4, F, -k - 1, hF, fun i ↦ ?_⟩
  have hsym' := hsym (1 - i)
  rw [show (k + 1 - (1 - i) : Fin 8) = k + i by abel,
    show (k + (1 - i) : Fin 8) = k + 1 - i by abel] at hsym'
  simpa only [reversePolygon_apply, show -(-k - 1 + 1 - i : Fin 8) = k + i by abel,
    show -(-k - 1 + i : Fin 8) = k + 1 - i by abel] using hsym'

theorem isRegularOctagon_mapProj_iff
    (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
    (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    IsRegularOctagon (mapPolygonProj (similarityToGL3 S) P) ↔ IsRegularOctagon P := by
  refine mapProj_symm_iff (fun T Q ⟨R, hQ⟩ ↦ ⟨T * R, ?_⟩) S P
  rcases hQ with heq | hrev
  · left; rw [heq, ← mapPolygonProj_mul, ← similarityToGL3_mul]
  · right; rw [mapPolygonProj_reversePolygon, hrev, ← mapPolygonProj_mul, ← similarityToGL3_mul]

theorem isRegularOctagon_reversePolygon_iff (P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8) :
    IsRegularOctagon (reversePolygon P) ↔ IsRegularOctagon P := by
  constructor
  · rintro ⟨S, h | h⟩
    · exact ⟨S, Or.inr h⟩
    · rw [reversePolygon_reversePolygon] at h; exact ⟨S, Or.inl h⟩
  · rintro ⟨S, h | h⟩
    · exact ⟨S, Or.inr (by rw [reversePolygon_reversePolygon]; exact h)⟩
    · exact ⟨S, Or.inl h⟩

theorem hasFourFoldRotationalSymmetry_octaParam (x y : ℝ) :
    HasFourFoldRotationalSymmetry (octaParam x y) := by
  let R90 := mkSimilarity2D 0 1 0 0 true (by norm_num)
  have hR4 : R90 ^ 4 = 1 := by
    apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro q
    simp only [pow_succ, pow_zero, one_mul, TauCeti.SimilarityEquiv.mul_apply,
      TauCeti.SimilarityEquiv.one_apply, R90, mkSimilarity2D_apply_pos]
    ext i; fin_cases i <;> simp
  have h4 : projTransform (similarityToGL3 R90) ^ 4 = Equiv.refl _ := by
    rw [projTransform_pow, ← similarityToGL3_pow, hR4, similarityToGL3_one]; ext p; simp
  have h2 : projTransform (similarityToGL3 R90) ^ 2 ≠ Equiv.refl _ := by
    intro heq; have hp := Equiv.congr_fun heq (affineToRP2 !₂[1, 0])
    have hlhs : (projTransform (similarityToGL3 R90) ^ 2) (affineToRP2 !₂[1, 0]) =
        affineToRP2 !₂[-1, 0] := by
      simp only [pow_two, Equiv.Perm.mul_apply, ← affineToRP2_similarity_apply, R90,
        mkSimilarity2D_apply_pos]
      refine congrArg affineToRP2 ?_; ext i; fin_cases i <;> simp
    rw [hlhs, Equiv.refl_apply] at hp
    have hxy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (affineToRP2_injective hp)
    norm_num at hxy
  refine ⟨R90, h4, h2, Or.inl fun i ↦ ?_⟩
  rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts, ← affineToRP2_similarity_apply]
  refine congrArg affineToRP2 ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
    octaAffineVerts_apply, R90, mkSimilarity2D_apply_pos] <;> (ext j; fin_cases j <;> simp)

/-! ### 4. Normal Form Reduction for `4`-Fold Rotationally Symmetric Convex Octagons -/

private lemma fourFold_similarity_is_rotation
    {S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))}
    (h4 : projTransform (similarityToGL3 S) ^ 4 = Equiv.refl _)
    (h2 : projTransform (similarityToGL3 S) ^ 2 ≠ Equiv.refl _) :
    ∃ (b : ℝ) (hb : b = 1 ∨ b = -1), S = mkSimilarity2D 0 b (S.transVec 0) (S.transVec 1) true
      (by rcases hb with rfl | rfl <;> norm_num) := by
  have hS4 : S ^ 4 = 1 := by
    apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro p; apply affineToRP2_injective
    rw [affineToRP2_similarity_apply, similarityToGL3_pow, ← projTransform_pow, h4,
      Equiv.refl_apply, TauCeti.SimilarityEquiv.one_apply]
  have hS2 : S ^ 2 ≠ 1 := fun heq ↦ h2 <| by
    rw [projTransform_pow, ← similarityToGL3_pow, heq, similarityToGL3_one]; ext p; simp
  have hscale : S.scale = 1 := by
    have hs4 : S.scale ^ 4 = 1 := by
      have hs := congrArg TauCeti.SimilarityEquiv.scale hS4
      simp only [pow_succ, pow_zero, one_mul, TauCeti.SimilarityEquiv.mul_scale,
        TauCeti.SimilarityEquiv.one_scale] at hs; linear_combination hs
    have := S.scale_pos; nlinarith [sq_nonneg (S.scale ^ 2 - 1), sq_nonneg (S.scale - 1)]
  obtain ⟨orient, hne, _, hS_eq⟩ := similarityEquiv_eq_mkSimilarity2D S
  set a := S.scale * (S.linearIsom !₂[1, 0]) 0; set b := S.scale * (S.linearIsom !₂[1, 0]) 1
  set tx := S.transVec 0; set ty := S.transVec 1
  have hab1 : a ^ 2 + b ^ 2 = 1 := by
    obtain ⟨hu, _, _⟩ := linearIsom_fin2_ortho S.linearIsom
    have hid : a ^ 2 + b ^ 2 = S.scale ^ 2 *
        ((S.linearIsom !₂[1, 0]) 0 ^ 2 + (S.linearIsom !₂[1, 0]) 1 ^ 2) := by
      simp only [a, b]; ring
    rw [hid, hu, hscale]; norm_num
  have h4_pt : ∀ p : EuclideanSpace ℝ (Fin 2), S (S (S (S p))) = p := fun p ↦ by
    have := congrFun (congrArg (fun T : TauCeti.SimilarityEquiv _ ↦ (T : _ → _)) hS4) p
    simpa [pow_succ, pow_zero, one_mul, TauCeti.SimilarityEquiv.mul_apply,
      TauCeti.SimilarityEquiv.one_apply] using this
  have htrans_contra : ∀ dx dy : ℝ,
      (∀ p : EuclideanSpace ℝ (Fin 2), S (S p) = !₂[p 0 + dx, p 1 + dy]) → False := by
    intro dx dy hstep
    have h0 := h4_pt !₂[0, 0]; rw [hstep, hstep] at h0
    have h0x := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h0
    have h0y := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h0
    simp at h0x h0y; apply hS2; apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro p
    rw [pow_two, TauCeti.SimilarityEquiv.mul_apply, TauCeti.SimilarityEquiv.one_apply, hstep]
    ext i; fin_cases i <;> simp <;> linarith
  cases orient
  · exact absurd (fun p ↦ by
      rw [hS_eq]; simp only [mkSimilarity2D_apply_neg]; ext i; fin_cases i
      · simp; linear_combination (p 0) * hab1
      · simp; linear_combination (p 1) * hab1)
      (htrans_contra (a * tx + b * ty + tx) (b * tx - a * ty + ty))
  · have hb_ne : b ≠ 0 := by
      intro hb0; have ha2 : a ^ 2 = 1 := by nlinarith
      have hb0' : S.scale * (S.linearIsom !₂[1, 0]) 1 = 0 := hb0
      exact htrans_contra (a * tx + tx) (a * ty + ty) fun p ↦ by
        rw [hS_eq]; simp only [mkSimilarity2D_apply_pos]; rw [hb0']; ext i; fin_cases i
        · simp; linear_combination (p 0) * ha2
        · simp; linear_combination (p 1) * ha2
    have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (h4_pt !₂[1, 0])
    have hx0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (h4_pt !₂[0, 0])
    rw [hS_eq] at hx hx0
    simp only [mkSimilarity2D_apply_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx hx0
    have heq : (a ^ 2 - b ^ 2) ^ 2 - (2 * a * b) ^ 2 = 1 := by linear_combination hx - hx0
    have hAB : (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = 1 := by
      have hid : (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by ring
      rw [hid, hab1, one_pow]
    have h2ab : 2 * a * b = 0 := by nlinarith
    have ha0 : a = 0 := (mul_eq_zero.mp h2ab).elim
      (fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num)) (fun h ↦ absurd h hb_ne)
    refine ⟨b, sq_eq_one_iff.mp (by nlinarith), TauCeti.SimilarityEquiv.eq_of_forall_apply_eq
      fun q ↦ ?_⟩
    have ha0' : S.scale * (S.linearIsom !₂[1, 0]) 0 = 0 := ha0
    have hq := congrArg (fun T : TauCeti.SimilarityEquiv _ ↦ T q) hS_eq
    rw [hq]
    simp only [mkSimilarity2D_apply_pos]
    ext i; fin_cases i <;> simp [ha0', b, tx, ty]

private lemma convex_distinct_verts {Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hconv : IsProjectivelyConvexPolygon Q) {i j : Fin 8} (hji : j ≠ i) (hji1 : j ≠ i + 1) :
    Q j ≠ Q i := by
  intro heq; obtain ⟨g, A, hA, _, s, _, hAconv⟩ := hconv
  have hAeq : A j = A i := affineToRP2_injective (by
    rw [hA j, hA i, mapPolygonProj_apply, mapPolygonProj_apply, heq])
  have hpos := hAconv i j hji hji1; simp [orientDet2_def, hAeq] at hpos

private lemma exists_octaParam_of_rot90_convex {Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (hQconv : IsProjectivelyConvexPolygon Q)
    (hQrot : ∀ i : Fin 8, Q (i + 2) = projTransform rot90GL3 (Q i)) :
    ∃ (S₀ : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (x y : ℝ),
      (x, y) ∈ convexOctaRegion ∧ Q = mapPolygonProj (similarityToGL3 S₀) (octaParam x y) := by
  have hrot180 : ∀ p : ℙ ℝ (Fin 3 → ℝ), projTransform (rot90GL3 ^ 2) p =
      projTransform (similarityToGL3 (mkSimilarity2D (-1) 0 0 0 true (by norm_num))) p := by
    intro p; induction p using Projectivization.ind with | h v hv =>
      simp only [pow_two, projTransform_mk]
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, ?_⟩
      ext j; fin_cases j <;> simp [coe_rot90GL3, coe_similarityToGL3_mkSimilarity2D_pos,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hno_inf : ∀ p : ℙ ℝ (Fin 3 → ℝ), ¬ InStandardAffinePatch p →
      projTransform (rot90GL3 ^ 2) p = p := by
    intro p hinf; induction p using Projectivization.ind with | h v hv =>
      have hv2 : v 2 = 0 := by
        by_contra hne; apply hinf
        refine ⟨!₂[v 0 / v 2, v 1 / v 2], (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
          ⟨(Units.mk0 (v 2) hne)⁻¹, ?_⟩⟩
        ext j; fin_cases j <;> simp <;> field_simp
      rw [hrot180]; refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-1, ?_⟩
      ext j; fin_cases j <;> simp [coe_similarityToGL3_mkSimilarity2D_pos, hv2, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
  have hQ0_aff : InStandardAffinePatch (Q 0) := by
    by_contra hinf
    refine convex_distinct_verts hQconv (by decide : (4 : Fin 8) ≠ 0) (by decide) ?_
    calc Q 4 = Q ((0 + 2) + 2) := by congr 1
      _ = projTransform (rot90GL3 ^ 2) (Q 0) := by rw [hQrot, hQrot, pow_two, projTransform_mul]
      _ = Q 0 := hno_inf (Q 0) hinf
  obtain ⟨q₀, hq₀⟩ := hQ0_aff
  have hq₀_ne : q₀ 0 ^ 2 + q₀ 1 ^ 2 ≠ 0 := by
    intro h0
    have hx0 : q₀ 0 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
    have hy0 : q₀ 1 = 0 := by nlinarith [sq_nonneg (q₀ 0), sq_nonneg (q₀ 1)]
    refine convex_distinct_verts hQconv (by decide : (2 : Fin 8) ≠ 0) (by decide) ?_
    rw [show Q 2 = Q (0 + 2) from rfl, hQrot 0, ← hq₀]
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, ?_⟩
    ext j; fin_cases j <;> simp [coe_rot90GL3, hx0, hy0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  let S₁ := mkSimilarity2D (q₀ 0) (q₀ 1) 0 0 true hq₀_ne
  let R90 := mkSimilarity2D 0 1 0 0 true (by norm_num)
  have hcomm : S₁ * R90 = R90 * S₁ := by
    apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro q
    simp only [TauCeti.SimilarityEquiv.mul_apply, S₁, R90, mkSimilarity2D_apply_pos]
    ext i; fin_cases i <;> simp <;> ring
  have hS₁inv_rot : similarityToGL3 S₁⁻¹ * rot90GL3 = rot90GL3 * similarityToGL3 S₁⁻¹ := by
    rw [rot90GL3_def, ← similarityToGL3_mul, ← similarityToGL3_mul]; congr 1
    calc S₁⁻¹ * R90 = S₁⁻¹ * (R90 * S₁) * S₁⁻¹ := by group
      _ = R90 * S₁⁻¹ := by rw [← hcomm]; group
  set Q' : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 := mapPolygonProj (similarityToGL3 S₁⁻¹) Q
  have hQ'_0 : Q' 0 = affineToRP2XY 1 0 := by
    simp only [Q', mapPolygonProj_apply, ← hq₀, ← affineToRP2_similarity_apply]
    have hS₁q₀ : S₁ !₂[1, 0] = q₀ := by
      simp only [S₁, mkSimilarity2D_apply_pos]; ext j; fin_cases j <;> simp
    rw [← hS₁q₀, TauCeti.SimilarityEquiv.inv_apply_self, affineToRP2_apply_pair]
  have hQ'rot : ∀ i : Fin 8, Q' (i + 2) = projTransform rot90GL3 (Q' i) := fun i ↦ by
    simp only [Q', mapPolygonProj_apply, hQrot i, ← projTransform_mul, hS₁inv_rot]
  have hQ'conv : IsProjectivelyConvexPolygon Q' :=
    (isProjectivelyConvexPolygon_mapProj_iff (similarityToGL3 S₁⁻¹) Q).mpr hQconv
  have hQ'1_aff : InStandardAffinePatch (Q' 1) := by
    by_contra hinf
    refine convex_distinct_verts hQ'conv (by decide : (5 : Fin 8) ≠ 1) (by decide) ?_
    calc Q' 5 = Q' ((1 + 2) + 2) := by congr 1
      _ = projTransform (rot90GL3 ^ 2) (Q' 1) := by
        rw [hQ'rot, hQ'rot, pow_two, projTransform_mul]
      _ = Q' 1 := hno_inf (Q' 1) hinf
  obtain ⟨q₁, hq₁⟩ := hQ'1_aff
  have hQ'_eq : Q' = octaParam (q₁ 0) (q₁ 1) := by
    have hrot_aff : ∀ a b : ℝ,
        projTransform rot90GL3 (affineToRP2XY a b) = affineToRP2XY (-b) a := fun a b ↦ by
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, ?_⟩
      ext j; fin_cases j <;> simp [coe_rot90GL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : Q' 2 = affineToRP2XY 0 1 := by
      have := hQ'rot 0; rwa [hQ'_0, hrot_aff, neg_zero] at this
    have h4 : Q' 4 = affineToRP2XY (-1) 0 := by have := hQ'rot 2; rwa [h2, hrot_aff] at this
    have h6 : Q' 6 = affineToRP2XY 0 (-1) := by
      have := hQ'rot 4; rwa [h4, hrot_aff, neg_zero] at this
    have h1 : Q' 1 = affineToRP2XY (q₁ 0) (q₁ 1) := hq₁.symm
    have h3 : Q' 3 = affineToRP2XY (-q₁ 1) (q₁ 0) := by have := hQ'rot 1; rwa [h1, hrot_aff] at this
    have h5 : Q' 5 = affineToRP2XY (-q₁ 0) (-q₁ 1) := by
      have := hQ'rot 3; rwa [h3, hrot_aff] at this
    have h7 : Q' 7 = affineToRP2XY (q₁ 1) (-q₁ 0) := by
      have := hQ'rot 5; rwa [h5, hrot_aff, neg_neg] at this
    refine polygon_ext fun i ↦ ?_; rw [octaParam_apply]
    fin_cases i <;> simp [hQ'_0, h1, h2, h3, h4, h5, h6, h7]
  have hmem := (isProjectivelyConvexPolygon_octaParam_iff (q₁ 0) (q₁ 1)).mp (hQ'_eq ▸ hQ'conv)
  refine ⟨S₁, q₁ 0, q₁ 1, hmem, ?_⟩
  rw [← hQ'_eq]; simp only [Q', ← mapPolygonProj_mul, ← similarityToGL3_mul, mul_inv_cancel,
    similarityToGL3_one, mapPolygonProj_one]

/-- **Normal form for `4`-fold rotationally symmetric convex octagons**: if `P` is a projectively
convex `8`-gon with `4`-fold rotational symmetry, then `P` (or `reversePolygon P`) is similar to
`octaParam x y` for some `(x, y) ∈ convexOctaRegion`. -/
theorem exists_octaParam_of_fourFold_convex {P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (h4 : HasFourFoldRotationalSymmetry P) (hconv : IsProjectivelyConvexPolygon P) :
    ∃ (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))) (x y : ℝ),
      (x, y) ∈ convexOctaRegion ∧
      (P = mapPolygonProj (similarityToGL3 S) (octaParam x y) ∨
       reversePolygon P = mapPolygonProj (similarityToGL3 S) (octaParam x y)) := by
  obtain ⟨R, _, _, hcycle⟩ := h4
  obtain ⟨b, hb1, hR_eq⟩ := fourFold_similarity_is_rotation ‹_› ‹_›
  set tx := R.transVec 0; set ty := R.transVec 1
  set cx : ℝ := (tx - b * ty) / 2; set cy : ℝ := (b * tx + ty) / 2
  let Tneg := mkSimilarity2D 1 0 (-cx) (-cy) true (by norm_num)
  set P₁ : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 := mapPolygonProj (similarityToGL3 Tneg) P
  have hP_from_P₁ : P = mapPolygonProj (similarityToGL3 Tneg⁻¹) P₁ := by
    rw [← mapPolygonProj_mul, ← similarityToGL3_mul, inv_mul_cancel, similarityToGL3_one,
      mapPolygonProj_one]
  have hconj : similarityToGL3 Tneg * similarityToGL3 R =
      (if b = 1 then rot90GL3 else rot90GL3⁻¹) * similarityToGL3 Tneg := by
    rcases hb1 with hb | hb
    · simp only [hb, ↓reduceIte, rot90GL3_def, ← similarityToGL3_mul]; congr 1
      apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro q; conv_lhs => rw [hR_eq]
      simp only [TauCeti.SimilarityEquiv.mul_apply, Tneg, mkSimilarity2D_apply_pos]
      ext i; fin_cases i <;> simp [cx, cy, hb] <;> ring
    · simp only [show b ≠ 1 by linarith, ↓reduceIte, rot90GL3_def, ← similarityToGL3_inv,
        ← similarityToGL3_mul]
      congr 1; rw [eq_inv_mul_iff_mul_eq]
      apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro q
      conv_lhs => rw [TauCeti.SimilarityEquiv.mul_apply, TauCeti.SimilarityEquiv.mul_apply, hR_eq]
      simp only [Tneg, mkSimilarity2D_apply_pos]
      ext i; fin_cases i <;> simp [cx, cy, hb] <;> ring
  have hrot_P₁ : ∃ g_step : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      (g_step = rot90GL3 ∨ g_step = rot90GL3⁻¹) ∧
      ∀ i : Fin 8, P₁ (i + 2) = projTransform g_step (P₁ i) := by
    rcases hcycle with hc_plus | hc_minus
    · refine ⟨if b = 1 then rot90GL3 else rot90GL3⁻¹, ?_, fun i ↦ by
        simp only [P₁, mapPolygonProj_apply, hc_plus i, ← projTransform_mul, hconj]⟩
      rcases hb1 with hb | hb
      · left; exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
      · right; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
    · have hc_plus' : ∀ i : Fin 8, P (i + 2) = projTransform (similarityToGL3 R)⁻¹ (P i) :=
        fun i ↦ by
          have := hc_minus (i + 2); rw [show (i + 2 : Fin 8) - 2 = i by abel] at this
          rw [this, ← projTransform_mul, inv_mul_cancel, projTransform_one]
      have hconj_inv : similarityToGL3 Tneg * (similarityToGL3 R)⁻¹ =
          (if b = 1 then rot90GL3 else rot90GL3⁻¹)⁻¹ * similarityToGL3 Tneg := by
        calc similarityToGL3 Tneg * (similarityToGL3 R)⁻¹
            = (similarityToGL3 Tneg * similarityToGL3 R * (similarityToGL3 Tneg)⁻¹)⁻¹ *
                similarityToGL3 Tneg := by group
          _ = _ := by rw [hconj]; group
      refine ⟨(if b = 1 then rot90GL3 else rot90GL3⁻¹)⁻¹, ?_, fun i ↦ by
        simp only [P₁, mapPolygonProj_apply, hc_plus' i, ← projTransform_mul, hconj_inv]⟩
      rcases hb1 with hb | hb
      · right; rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      · left; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), inv_inv]
  have hP₁_conv : IsProjectivelyConvexPolygon P₁ :=
    (isProjectivelyConvexPolygon_mapProj_iff (similarityToGL3 Tneg) P).mpr hconv
  obtain ⟨g_step, hg_cases, hstep_P₁⟩ := hrot_P₁
  rcases hg_cases with rfl | rfl
  · obtain ⟨S₀, x, y, hxy, hQ⟩ := exists_octaParam_of_rot90_convex hP₁_conv hstep_P₁
    exact ⟨Tneg⁻¹ * S₀, x, y, hxy, Or.inl (by
      rw [hP_from_P₁, hQ, ← mapPolygonProj_mul, ← similarityToGL3_mul])⟩
  · have hrev_rot : ∀ i : Fin 8,
        reversePolygon P₁ (i + 2) = projTransform rot90GL3 (reversePolygon P₁ i) := fun i ↦ by
      simp only [reversePolygon_apply]
      have hstep := hstep_P₁ (-(i + 2)); rw [show -(i + 2 : Fin 8) + 2 = -i by abel] at hstep
      rw [hstep, ← projTransform_mul, mul_inv_cancel, projTransform_one]
    have hrev_conv := (isProjectivelyConvexPolygon_reversePolygon_iff P₁).mpr hP₁_conv
    obtain ⟨S₀, x, y, hxy, hQ⟩ := exists_octaParam_of_rot90_convex hrev_conv hrev_rot
    refine ⟨Tneg⁻¹ * S₀, x, y, hxy, Or.inr ?_⟩
    rw [hP_from_P₁, mapPolygonProj_reversePolygon, hQ, ← mapPolygonProj_mul, ← similarityToGL3_mul]

/-! ### 5. Exact Characterization of Dihedral and Regular Octagons on `convexOctaRegion` -/

private lemma mkSimilarity2D_neg_of_unit_axis {a b tx ty u v : ℝ} (hne : a ^ 2 + b ^ 2 ≠ 0)
    (hpos : mkSimilarity2D a b tx ty false hne !₂[1, 0] = !₂[u, v])
    (hneg : mkSimilarity2D a b tx ty false hne !₂[-1, 0] = !₂[-u, -v]) :
    a = u ∧ b = v ∧ tx = 0 ∧ ty = 0 := by
  have hpx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpos
  have hpy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpos
  have hnx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hneg
  have hny := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hneg
  simp only [mkSimilarity2D_apply_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hpx hpy hnx hny
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `octaParam x y` has `8`-fold dihedral vertex symmetry iff `y = x`
(`3proof.tex:152-154`, `303-305`). -/
theorem hasEightFoldDihedralVertexSymmetry_octaParam_iff {x y : ℝ} :
    HasEightFoldDihedralVertexSymmetry (octaParam x y) ↔ y = x := by
  have hk_neg : ∀ k : Fin 8, k - (-k) = 2 * k := by decide
  have hk_sub4 : ∀ k : Fin 8, k - (4 - k) = 2 * k + 4 := by decide
  have hk_sub1 : ∀ k : Fin 8, k - (1 - k) = 2 * k + 7 := by decide
  have hi_neg : ∀ i : Fin 8, 0 - i = 7 * i := by decide
  constructor
  · rintro ⟨_, F, k, hF, hsym⟩
    have haff : ∀ i : Fin 8, F (octaAffineVerts x y (k + i)) = octaAffineVerts x y (k - i) :=
      fun i ↦ affineToRP2_injective (by
        rw [affineToRP2_similarity_apply, affineToRP2_octaAffineVerts, ← hsym i,
          affineToRP2_octaAffineVerts])
    obtain ⟨orient, hne, hsign, hF_eq⟩ := similarityEquiv_eq_mkSimilarity2D F
    cases orient
    · have h0 := haff (-k); have h4 := haff (4 - k); have h1 := haff (1 - k)
      rw [hF_eq, show k + (-k) = 0 by abel, hk_neg k] at h0
      rw [hF_eq, show k + (4 - k) = 4 by abel, hk_sub4 k] at h4
      rw [hF_eq, show k + (1 - k) = 1 by abel, hk_sub1 k] at h1
      simp only [mkSimilarity2D_apply_neg] at h1
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceMul,
        Fin.reduceAdd, octaAffineVerts_apply] at h0 h4 h1
      all_goals
        obtain ⟨ha, hb, htx, hty⟩ := mkSimilarity2D_neg_of_unit_axis hne h0 (by simpa using h4)
        rw [ha, hb, htx, hty] at h1
        have h1x := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h1
        have h1y := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1x h1y
        linarith
    · exfalso; rw [hF.2] at hsign; norm_num at hsign
  · intro hyx
    refine ⟨hasFourFoldRotationalSymmetry_octaParam x y,
      mkSimilarity2D 1 0 0 0 false (by norm_num), 0, ⟨?_, by simp⟩, fun i ↦ ?_⟩
    · apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro q
      simp only [pow_two, TauCeti.SimilarityEquiv.mul_apply, TauCeti.SimilarityEquiv.one_apply,
        mkSimilarity2D_apply_neg]
      ext j; fin_cases j <;> simp
    · rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts,
        ← affineToRP2_similarity_apply]
      refine congrArg affineToRP2 ?_; rw [zero_add, hi_neg i]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceMul,
        octaAffineVerts_apply, mkSimilarity2D_apply_neg, hyx] <;> (ext j; fin_cases j <;> simp)

/-- `octaParam x y` has `8`-fold dihedral edge symmetry iff `x ^ 2 + y ^ 2 = 1`
(`3proof.tex:177-181`, `303-305`). -/
theorem hasEightFoldDihedralEdgeSymmetry_octaParam_iff {x y : ℝ} :
    HasEightFoldDihedralEdgeSymmetry (octaParam x y) ↔ x ^ 2 + y ^ 2 = 1 := by
  have hk_pos : ∀ k : Fin 8, k + 1 - (-k) = 2 * k + 1 := by decide
  have hk_neg : ∀ k : Fin 8, k + 1 - (4 - k) = 2 * k + 5 := by decide
  have hi_edge : ∀ i : Fin 8, 1 - i = 7 * i + 1 := by decide
  constructor
  · rintro ⟨_, F, k, hF, hsym⟩
    have hscale : F.scale = 1 := isPlanarReflection_scale_one hF
    have haff : ∀ i : Fin 8, F (octaAffineVerts x y (k + i)) = octaAffineVerts x y (k + 1 - i) :=
      fun i ↦ affineToRP2_injective (by
        rw [affineToRP2_similarity_apply, affineToRP2_octaAffineVerts, ← hsym i,
          affineToRP2_octaAffineVerts])
    have h0 := haff (-k); have h4 := haff (4 - k)
    rw [show k + (-k) = 0 by abel] at h0; rw [show k + (4 - k) = 4 by abel] at h4
    have hdist : ‖octaAffineVerts x y (k + 1 - (-k)) - octaAffineVerts x y (k + 1 - (4 - k))‖ ^ 2 =
        ‖octaAffineVerts x y 0 - octaAffineVerts x y 4‖ ^ 2 := by
      rw [← h0, ← h4, TauCeti.SimilarityEquiv.norm_sub_apply, hscale, one_mul]
    rw [hk_pos k, hk_neg k, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at hdist
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceMul,
      Fin.reduceAdd, octaAffineVerts_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdist <;> linarith
  · intro hcirc
    have hne : x ^ 2 + y ^ 2 ≠ 0 := by rw [hcirc]; norm_num
    refine ⟨hasFourFoldRotationalSymmetry_octaParam x y,
      mkSimilarity2D x y 0 0 false hne, 0, ⟨?_, by simp⟩, fun i ↦ ?_⟩
    · apply TauCeti.SimilarityEquiv.eq_of_forall_apply_eq; intro q
      simp only [pow_two, TauCeti.SimilarityEquiv.mul_apply, TauCeti.SimilarityEquiv.one_apply,
        mkSimilarity2D_apply_neg]
      ext j; fin_cases j <;> simp
      · linear_combination (q 0) * hcirc
      · linear_combination (q 1) * hcirc
    · rw [← affineToRP2_octaAffineVerts, ← affineToRP2_octaAffineVerts,
        ← affineToRP2_similarity_apply]
      refine congrArg affineToRP2 ?_; rw [zero_add, hi_edge i]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceMul,
        Fin.reduceAdd, octaAffineVerts_apply, mkSimilarity2D_apply_neg] <;>
        (ext j; fin_cases j <;> simp <;> nlinarith)

private lemma reg_circ_eq : (1 / Real.sqrt 2 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith

private lemma sqrt_half_mem_convexOctaRegion :
    (1 / Real.sqrt 2, 1 / Real.sqrt 2) ∈ convexOctaRegion := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := by positivity
  have hs_gt1 : 1 < Real.sqrt 2 := by nlinarith
  rw [mem_convexOctaRegion_iff]; refine ⟨?_, ?_⟩
  · have h1 : (1 / Real.sqrt 2 + 1 / Real.sqrt 2) * Real.sqrt 2 = 2 := by field_simp; norm_num
    nlinarith
  · have : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by field_simp; linarith
    have : 2 * (1 / Real.sqrt 2) * (1 / 2) = Real.sqrt 2 / 2 := by field_simp; linarith
    nlinarith

private lemma prop_of_sim_or_rev {Pred : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8 → Prop}
    (hmap : ∀ (S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2)))
      (Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8), Pred (mapPolygonProj (similarityToGL3 S) Q) ↔ Pred Q)
    (hrev : ∀ Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8, Pred (reversePolygon Q) ↔ Pred Q)
    {P Q : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8} {S : TauCeti.SimilarityEquiv (EuclideanSpace ℝ (Fin 2))}
    (hPQ : P = mapPolygonProj (similarityToGL3 S) Q ∨
      reversePolygon P = mapPolygonProj (similarityToGL3 S) Q) : Pred P ↔ Pred Q := by
  rcases hPQ with heq | hrv
  · rw [heq, hmap]
  · rw [← hrev P, hrv, hmap]

/-- On `convexOctaRegion`, `octaParam x y` is regular iff `y = x ∧ x^2 + y^2 = 1`
(`3proof.tex:285-286`). -/
theorem isRegularOctagon_octaParam_iff {x y : ℝ} (h : (x, y) ∈ convexOctaRegion) :
    IsRegularOctagon (octaParam x y) ↔ y = x ∧ x ^ 2 + y ^ 2 = 1 := by
  obtain ⟨hx, _⟩ := convexOctaRegion_pos h
  constructor
  · rintro ⟨S, hPQ⟩
    have hv := (prop_of_sim_or_rev hasEightFoldDihedralVertexSymmetry_mapProj_iff
      hasEightFoldDihedralVertexSymmetry_reversePolygon_iff hPQ).mpr
      (hasEightFoldDihedralVertexSymmetry_octaParam_iff.mpr rfl)
    have he := (prop_of_sim_or_rev hasEightFoldDihedralEdgeSymmetry_mapProj_iff
      hasEightFoldDihedralEdgeSymmetry_reversePolygon_iff hPQ).mpr
      (hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mpr reg_circ_eq)
    exact ⟨hasEightFoldDihedralVertexSymmetry_octaParam_iff.mp hv,
      hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mp he⟩
  · rintro ⟨hyx, hcirc⟩; rw [hyx] at hcirc ⊢
    have hx2 : x ^ 2 = (1 / Real.sqrt 2) ^ 2 := by linarith [reg_circ_eq]
    have hx_eq : x = 1 / Real.sqrt 2 := (sq_eq_sq_iff_eq_or_eq_neg.mp hx2).elim id
      fun _ ↦ by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
    rw [hx_eq]; exact ⟨1, Or.inl (by rw [similarityToGL3_one, mapPolygonProj_one])⟩

/-- A `4`-fold rotationally symmetric `8`-gon is regular if and only if it is projectively convex
and admits both `8`-fold dihedral vertex symmetry and `8`-fold dihedral edge symmetry
(`1intro.tex:59-70`, `3proof.tex:280-287`). -/
theorem isRegularOctagon_iff_convex_and_dihedral {P : Polygon (ℙ ℝ (Fin 3 → ℝ)) 8}
    (h4 : HasFourFoldRotationalSymmetry P) :
    IsRegularOctagon P ↔
      IsProjectivelyConvexPolygon P ∧
        HasEightFoldDihedralVertexSymmetry P ∧
        HasEightFoldDihedralEdgeSymmetry P := by
  have hmem := sqrt_half_mem_convexOctaRegion
  have hc : IsProjectivelyConvexPolygon (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
    (isProjectivelyConvexPolygon_octaParam_iff _ _).mpr hmem
  have hv0 : HasEightFoldDihedralVertexSymmetry (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
    hasEightFoldDihedralVertexSymmetry_octaParam_iff.mpr rfl
  have he0 : HasEightFoldDihedralEdgeSymmetry (octaParam (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
    hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mpr reg_circ_eq
  constructor
  · rintro ⟨S, hPQ⟩
    exact ⟨(prop_of_sim_or_rev (fun T Q ↦ isProjectivelyConvexPolygon_mapProj_iff _ Q)
        isProjectivelyConvexPolygon_reversePolygon_iff hPQ).mpr hc,
      (prop_of_sim_or_rev hasEightFoldDihedralVertexSymmetry_mapProj_iff
        hasEightFoldDihedralVertexSymmetry_reversePolygon_iff hPQ).mpr hv0,
      (prop_of_sim_or_rev hasEightFoldDihedralEdgeSymmetry_mapProj_iff
        hasEightFoldDihedralEdgeSymmetry_reversePolygon_iff hPQ).mpr he0⟩
  · rintro ⟨hconv, hv, he⟩
    obtain ⟨S, x, y, hxy, hPQ⟩ := exists_octaParam_of_fourFold_convex h4 hconv
    have hv' := (prop_of_sim_or_rev hasEightFoldDihedralVertexSymmetry_mapProj_iff
      hasEightFoldDihedralVertexSymmetry_reversePolygon_iff hPQ).mp hv
    have he' := (prop_of_sim_or_rev hasEightFoldDihedralEdgeSymmetry_mapProj_iff
      hasEightFoldDihedralEdgeSymmetry_reversePolygon_iff hPQ).mp he
    exact (prop_of_sim_or_rev isRegularOctagon_mapProj_iff isRegularOctagon_reversePolygon_iff
      hPQ).mpr ((isRegularOctagon_octaParam_iff hxy).mpr
        ⟨hasEightFoldDihedralVertexSymmetry_octaParam_iff.mp hv',
          hasEightFoldDihedralEdgeSymmetry_octaParam_iff.mp he'⟩)

end Papers.arxiv_2108_07604
