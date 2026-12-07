module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai and Wei Huang, "Euclidean Algebras", arXiv:2107.04896v2 (v1, 2021-07-10),
https://arxiv.org/abs/2107.04896. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2107_04896.ZeroDivisors

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Direction Cosines, Polar Expansion, and Angle Identities

This module formalizes the remaining identities in Section 3 (Remarks 3–4) of Xingde Dai and Wei
Huang, *Euclidean Algebras* (`arXiv:2107.04896v2`, 2021-07-10): the complex unit
`equivComplex (genW 2 le_rfl) = Complex.I`, the coordinate direction-cosine formula and expansion
`u = ‖u‖ • ∑ j, Real.cos θ_j • basisVec n j`, the exact first-quadrant equivalence for the `n = 2`
unoriented complementary-angle identity alongside the unrestricted complex polar expansion via
`(equivComplex u).arg`, and explicit counterexamples clarifying both the norm notation and the
unoriented-angle quadrant condition in Remark 4.

## Main declarations

- `EuclideanAlgebra.equivComplex_genW`: `equivComplex` sends `genW 2 le_rfl` to `Complex.I`.
- `EuclideanAlgebra.norm_basisVec`: every standard basis vector `basisVec n j` has Euclidean norm
  `1`.
- `EuclideanAlgebra.inner_basisVec`: `⟪u, basisVec n j⟫_ℝ = coord j u`.
- `EuclideanAlgebra.coord_div_norm_eq_cos_angle`: `coord j u / ‖u‖ = Real.cos (angle u e_j)`.
- `EuclideanAlgebra.direction_cosine_expansion`:
  `u = ‖u‖ • ∑ j, Real.cos (angle u (basisVec n j)) • basisVec n j` for `u ≠ 0`.
- `EuclideanAlgebra.angle_two_eq_pi_div_two_sub_iff`,
  `EuclideanAlgebra.angle_two_nonneg_eq_pi_div_two_sub`: for `u ≠ 0` in `EuclideanAlgebra 2`,
  `angle u (basisVec 2 1) = π / 2 - angle u (basisVec 2 0)` holds if and only if
  `0 ≤ coord 0 u ∧ 0 ≤ coord 1 u`.
- `EuclideanAlgebra.angle_two_counterexample`: explicit nonzero vectors `-basisVec 2 0` and
  `-basisVec 2 1` where `angle u (basisVec 2 1) ≠ π / 2 - angle u (basisVec 2 0)`.
- `EuclideanAlgebra.polar_expansion_two`: unrestricted polar decomposition
  `u = ‖u‖ • (Real.cos θ • basisVec 2 0 + Real.sin θ • basisVec 2 1)` for every
  `u : EuclideanAlgebra 2` with `θ = (equivComplex u).arg`.
- `EuclideanAlgebra.detNorm_ne_norm_remark_four`: counterexamples showing the determinant norm
  `detNorm u` cannot substitute for the Euclidean norm `‖u‖` in the direction-cosine identity.

## Source correspondence

All references are to `main.tex` (`arXiv:2107.04896v2`, Section 3):
- Remark 3 (lines 321–326): `equivComplex_genW`.
- Remark 4 (lines 327–333, 355–360): `coord_div_norm_eq_cos_angle`,
  `direction_cosine_expansion`, `angle_two_eq_pi_div_two_sub_iff`,
  `angle_two_nonneg_eq_pi_div_two_sub`, `angle_two_counterexample`, `polar_expansion_two`,
  `detNorm_ne_norm_remark_four`.

-/

public section

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2107_04896

namespace EuclideanAlgebra

/-- Under `equivComplex : EuclideanAlgebra 2 ≃ₐ[ℝ] ℂ`, the generator `genW 2 le_rfl` maps to
`Complex.I`. -/
theorem equivComplex_genW :
    equivComplex (genW 2 le_rfl) = Complex.I := by
  apply Complex.ext
  · simp [equivComplex_apply, genW_def]
  · simp [equivComplex_apply, genW_def]

/-- Every standard basis vector `basisVec n j` has Euclidean norm `1`. -/
theorem norm_basisVec {n : ℕ} (j : Fin n) : ‖basisVec n j‖ = 1 := by
  rw [norm_eq_norm_toEuclidean, toEuclidean_basisVec]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j

/-- The real inner product `⟪u, basisVec n j⟫_ℝ` equals `coord j u`. -/
theorem inner_basisVec {n : ℕ} (u : EuclideanAlgebra n) (j : Fin n) :
    ⟪u, basisVec n j⟫_ℝ = coord j u := by
  rw [inner_eq_inner_toEuclidean, toEuclidean_basisVec]
  simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply, coord_def]

/-- For every `u : EuclideanAlgebra n` and coordinate `j : Fin n`,
`coord j u / ‖u‖ = Real.cos (InnerProductGeometry.angle u (basisVec n j))`. -/
theorem coord_div_norm_eq_cos_angle {n : ℕ} (u : EuclideanAlgebra n) (j : Fin n) :
    coord j u / ‖u‖ =
      Real.cos (InnerProductGeometry.angle u (basisVec n j)) := by
  rw [InnerProductGeometry.cos_angle, inner_basisVec, norm_basisVec, mul_one]

/-- Every nonzero element `u : EuclideanAlgebra n` expands in Euclidean norm and direction cosines
as `‖u‖ • ∑ j, Real.cos (angle u (basisVec n j)) • basisVec n j`. -/
theorem direction_cosine_expansion {n : ℕ} {u : EuclideanAlgebra n} (hu : u ≠ 0) :
    u = ‖u‖ • ∑ j : Fin n,
      Real.cos (InnerProductGeometry.angle u (basisVec n j)) • basisVec n j := by
  have hn0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [Finset.smul_sum]
  conv_lhs => rw [← sum_coord_smul_basisVec u]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coord_div_norm_eq_cos_angle, smul_smul, mul_div_cancel₀ _ hn0]

/-- In `EuclideanAlgebra 2`, for any nonzero vector `u` in the first quadrant (`0 ≤ coord 0 u`,
`0 ≤ coord 1 u`), the unoriented angles `θ₀ = angle u (basisVec 2 0)` and
`θ₁ = angle u (basisVec 2 1)` satisfy `θ₁ = π / 2 - θ₀`. -/
theorem angle_two_nonneg_eq_pi_div_two_sub {u : EuclideanAlgebra 2} (hu : u ≠ 0)
    (h0 : 0 ≤ coord 0 u) (h1 : 0 ≤ coord 1 u) :
    InnerProductGeometry.angle u (basisVec 2 1) =
      Real.pi / 2 - InnerProductGeometry.angle u (basisVec 2 0) := by
  have hcos1 : Real.cos (InnerProductGeometry.angle u (basisVec 2 1)) =
      Real.cos (Real.pi / 2 - InnerProductGeometry.angle u (basisVec 2 0)) := by
    rw [Real.cos_pi_div_two_sub, ← coord_div_norm_eq_cos_angle u 1]
    have hnorm : ‖u‖ = √(coord 0 u ^ 2 + coord 1 u ^ 2) := by
      rw [norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
    have hcos0_sq :
        Real.cos (InnerProductGeometry.angle u (basisVec 2 0)) ^ 2 =
          coord 0 u ^ 2 / ‖u‖ ^ 2 := by
      rw [← coord_div_norm_eq_cos_angle u 0, div_pow]
    have hsin0_sq :
        Real.sin (InnerProductGeometry.angle u (basisVec 2 0)) ^ 2 =
          coord 1 u ^ 2 / ‖u‖ ^ 2 := by
      have hsq : Real.sin (InnerProductGeometry.angle u (basisVec 2 0)) ^ 2 +
          Real.cos (InnerProductGeometry.angle u (basisVec 2 0)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hn2 : ‖u‖ ^ 2 = coord 0 u ^ 2 + coord 1 u ^ 2 := by
        rw [hnorm, Real.sq_sqrt (by positivity)]
      have hn0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      calc
        Real.sin (InnerProductGeometry.angle u (basisVec 2 0)) ^ 2
            = 1 - Real.cos (InnerProductGeometry.angle u (basisVec 2 0)) ^ 2 := by linarith
        _ = 1 - coord 0 u ^ 2 / ‖u‖ ^ 2 := by rw [hcos0_sq]
        _ = (‖u‖ ^ 2 - coord 0 u ^ 2) / ‖u‖ ^ 2 := by field_simp [hn0]
        _ = coord 1 u ^ 2 / ‖u‖ ^ 2 := by rw [hn2, add_sub_cancel_left]
    have hsin0_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle u (basisVec 2 0)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)
    rw [← sq_eq_sq₀ (div_nonneg h1 (norm_nonneg u)) hsin0_nonneg, div_pow, ← hsin0_sq]
  have hmem1 : InnerProductGeometry.angle u (basisVec 2 1) ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hcos0_nonneg : 0 ≤ Real.cos (InnerProductGeometry.angle u (basisVec 2 0)) := by
    rw [← coord_div_norm_eq_cos_angle]; exact div_nonneg h0 (norm_nonneg u)
  have hle_pi2 : InnerProductGeometry.angle u (basisVec 2 0) ≤ Real.pi / 2 := by
    by_contra hlt
    push Not at hlt
    have hlt_cos := Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], InnerProductGeometry.angle_le_pi _ _⟩ hlt
    rw [Real.cos_pi_div_two] at hlt_cos
    linarith
  have hmem2 : Real.pi / 2 - InnerProductGeometry.angle u (basisVec 2 0) ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith, by linarith [InnerProductGeometry.angle_nonneg u (basisVec 2 0)]⟩
  exact Real.strictAntiOn_cos.injOn hmem1 hmem2 hcos1

/-- For any nonzero `u : EuclideanAlgebra 2`, the unoriented angles `angle u (basisVec 2 1)` and
`angle u (basisVec 2 0)` satisfy `angle u (basisVec 2 1) = π / 2 - angle u (basisVec 2 0)` if and
only if `0 ≤ coord 0 u ∧ 0 ≤ coord 1 u`. -/
theorem angle_two_eq_pi_div_two_sub_iff {u : EuclideanAlgebra 2} (hu : u ≠ 0) :
    InnerProductGeometry.angle u (basisVec 2 1) =
        Real.pi / 2 - InnerProductGeometry.angle u (basisVec 2 0) ↔
      0 ≤ coord 0 u ∧ 0 ≤ coord 1 u := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ angle_two_nonneg_eq_pi_div_two_sub hu h0 h1⟩
  have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1_nonneg : 0 ≤ InnerProductGeometry.angle u (basisVec 2 1) :=
    InnerProductGeometry.angle_nonneg _ _
  have h0_nonneg : 0 ≤ InnerProductGeometry.angle u (basisVec 2 0) :=
    InnerProductGeometry.angle_nonneg _ _
  have h0_le : InnerProductGeometry.angle u (basisVec 2 0) ≤ Real.pi / 2 := by linarith
  have h1_le : InnerProductGeometry.angle u (basisVec 2 1) ≤ Real.pi / 2 := by linarith
  have hcos0 : 0 ≤ Real.cos (InnerProductGeometry.angle u (basisVec 2 0)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h0_le⟩
  have hcos1 : 0 ≤ Real.cos (InnerProductGeometry.angle u (basisVec 2 1)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1_le⟩
  rw [← coord_div_norm_eq_cos_angle, le_div_iff₀ hn_pos, zero_mul] at hcos0 hcos1
  exact ⟨hcos0, hcos1⟩

/-- Explicit nonzero counterexamples in `EuclideanAlgebra 2` outside the first quadrant showing that
`angle u (basisVec 2 1) = π / 2 - angle u (basisVec 2 0)` fails for `u = -basisVec 2 0` and for
`u = -basisVec 2 1`. -/
theorem angle_two_counterexample :
    (let u : EuclideanAlgebra 2 := -basisVec 2 0
     u ≠ 0 ∧ InnerProductGeometry.angle u (basisVec 2 1) ≠
       Real.pi / 2 - InnerProductGeometry.angle u (basisVec 2 0)) ∧
    (let v : EuclideanAlgebra 2 := -basisVec 2 1
     v ≠ 0 ∧ InnerProductGeometry.angle v (basisVec 2 1) ≠
       Real.pi / 2 - InnerProductGeometry.angle v (basisVec 2 0)) := by
  refine ⟨?_, ?_⟩
  · intro u
    have hu0 : u ≠ 0 := by
      intro h; have hc := congrArg (coord 0) h; simp [u] at hc
    refine ⟨hu0, fun heq ↦ ?_⟩
    have hq := (angle_two_eq_pi_div_two_sub_iff hu0).mp heq
    have hc0 : coord 0 u = -1 := by simp [u]
    linarith [hq.1]
  · intro v
    have hv0 : v ≠ 0 := by
      intro h; have hc := congrArg (coord 1) h; simp [v] at hc
    refine ⟨hv0, fun heq ↦ ?_⟩
    have hq := (angle_two_eq_pi_div_two_sub_iff hv0).mp heq
    have hc1 : coord 1 v = -1 := by simp [v]
    linarith [hq.2]

/-- Unrestricted 2D polar decomposition of any `u : EuclideanAlgebra 2` via the complex argument
`θ = (equivComplex u).arg`:
`u = ‖u‖ • (Real.cos θ • basisVec 2 0 + Real.sin θ • basisVec 2 1)`. -/
theorem polar_expansion_two (u : EuclideanAlgebra 2) :
    u = ‖u‖ • (Real.cos (equivComplex u).arg • basisVec 2 0 +
      Real.sin (equivComplex u).arg • basisVec 2 1) := by
  have hnorm : ‖equivComplex u‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← detNorm_two_eq_norm_sq, detNorm_two_eq, Complex.sq_norm, Complex.normSq_apply]
    simp [equivComplex_apply, sq]
  by_cases hu : u = 0
  · subst hu; simp
  · have hz : equivComplex u ≠ 0 :=
      fun h ↦ hu (equivComplex.injective (h.trans (map_zero equivComplex).symm))
    have hn0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hcos : Real.cos (equivComplex u).arg = coord 0 u / ‖u‖ := by
      rw [Complex.cos_arg hz, hnorm]; rfl
    have hsin : Real.sin (equivComplex u).arg = coord 1 u / ‖u‖ := by
      rw [Complex.sin_arg, hnorm]; rfl
    conv_lhs => rw [← sum_coord_smul_basisVec u, Fin.sum_univ_two]
    rw [smul_add, smul_smul, smul_smul, hcos, hsin, mul_div_cancel₀ _ hn0, mul_div_cancel₀ _ hn0]

/-- Counterexample showing that `detNorm` cannot replace the Euclidean norm `‖·‖` in the
direction-cosine formula:
1. At `u = (2 : ℝ) • 1` in `EuclideanAlgebra 2`, `detNorm u = 4 ≠ 2 = ‖u‖` and
   `coord 0 u / detNorm u = 1 / 2 ≠ Real.cos (angle u (basisVec 2 0))`.
2. At the nonzero zero divisor `v = basisVec 3 0 - basisVec 3 1 + basisVec 3 2` in
   `EuclideanAlgebra 3`, `v ≠ 0` and `‖v‖ = √3 ≠ 0`, yet `detNorm v = 0`. -/
theorem detNorm_ne_norm_remark_four :
    (let u : EuclideanAlgebra 2 := (2 : ℝ) • 1
     u ≠ 0 ∧ detNorm u = 4 ∧ ‖u‖ = 2 ∧
       coord 0 u / detNorm u ≠ Real.cos (InnerProductGeometry.angle u (basisVec 2 0))) ∧
    (let v : EuclideanAlgebra 3 := basisVec 3 0 - basisVec 3 1 + basisVec 3 2
     v ≠ 0 ∧ ‖v‖ = √3 ∧ v ∈ zeroDivisorSet 3 ∧ detNorm v = 0) := by
  refine ⟨?_, ?_⟩
  · intro u
    have hc0 : coord 0 u = 2 := by
      simp [u, ← basisVec_zero_eq_one (by decide : 1 ≤ 2)]
    have hc1 : coord 1 u = 0 := by
      simp [u, ← basisVec_zero_eq_one (by decide : 1 ≤ 2)]
    have hdet : detNorm u = 4 := by
      rw [detNorm_two_eq, hc0, hc1]; norm_num
    have hnorm : ‖u‖ = 2 := by
      rw [norm_eq_sqrt_sum_sq, Fin.sum_univ_two, hc0, hc1]
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hc0
    have hcos : coord 0 u / detNorm u ≠ Real.cos (InnerProductGeometry.angle u (basisVec 2 0)) := by
      rw [← coord_div_norm_eq_cos_angle, hdet, hnorm, hc0]; norm_num
    exact ⟨hu0, hdet, hnorm, hcos⟩
  · intro v
    have hc0 : coord 0 v = 1 := by simp [v]
    have hc1 : coord 1 v = -1 := by simp [v]
    have hc2 : coord 2 v = 1 := by simp [v]
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hc0
    have hnorm : ‖v‖ = √3 := by
      rw [norm_eq_sqrt_sum_sq, Fin.sum_univ_three, hc0, hc1, hc2]; norm_num
    have hvz : v ∈ zeroDivisorSet 3 := three_zeroDivisor_add_notMem.1
    exact ⟨hv0, hnorm, hvz, mem_zeroDivisorSet_iff_detNorm_eq_zero.mp hvz⟩

end EuclideanAlgebra

end Papers.arxiv_2107_04896
