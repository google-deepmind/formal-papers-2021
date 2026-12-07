module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Albeverio, Alexander K. Motovilov,
   "Optimal bounds on the speed of subspace evolution", arXiv:2111.05677v2,
   https://arxiv.org/abs/2111.05677, DOI: https://doi.org/10.1088/1751-8121/ac6bcf.
   Copyright © 2021 Sergio Albeverio, Alexander K. Motovilov (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Subspace Metrics, Relative Maximal Angles, and Brown's Triangle Inequality

This module formalizes the operator-norm subspace metric, the Krein–Krasnoselsky–Milman relative
maximal angle, the maximal angle between subspaces, block-diagonal square decompositions of
projection differences, quantum pure-state transition probability bounds, and Brown's triangle
inequality from Sections 1 and 3 of Sergio Albeverio and Alexander K. Motovilov,
*Optimal bounds on the speed of subspace evolution* (`arXiv:2111.05677v2`):

1. **One-dimensional pure-state angle identity (`\label{thetNaiv}`, eq. (1.8))**:
   for unit vectors `ψ₀, ψ₁`, the maximal angle between the one-dimensional subspaces `𝕜 ∙ ψ₀`
   and `𝕜 ∙ ψ₁` equals `Real.arccos ‖⟪ψ₀, ψ₁⟫_𝕜‖`.
2. **Projection-gap metric (`\label{dnaiv}`, eq. (3.1))**:
   the operator-norm distance `Q.projectionGap R = ‖Q.starProjection - R.starProjection‖` satisfies
   `Q.projectionGap R ≤ 1` and the triangle inequality `projectionGap_triangle`.
3. **Strict domination by the maximal angle (`\label{rhoth}`, Remark 3.2)**:
   for `x ∈ (0, 1]`, `x < Real.arcsin x` (`lt_arcsin_of_mem_Ioc`); hence whenever `Q ≠ R`,
   `Q.projectionGap R < Q.maxPrincipalAngle R` (`projectionGap_lt_maxPrincipalAngle_of_ne`), and
   `Q.maxPrincipalAngle R < c → Q.projectionGap R < c` (`projectionGap_lt_of_maxPrincipalAngle_lt`).
4. **Block-diagonal square decomposition of `(Q - R)²` (`\label{newr}`, Remark 3.3, eqs. (3.10)
   and `\label{impr}` (3.11))**:
   `(Q.starProjection - R.starProjection) ^ 2 =
     R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection +
       Rᗮ.starProjection ∘L Q.starProjection ∘L Rᗮ.starProjection`,
   `‖R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection‖ =
     ‖Qᗮ.starProjection ∘L R.starProjection‖ ^ 2`, and
   `‖Q.starProjection - R.starProjection‖ =
     max √‖R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection‖
       √‖Rᗮ.starProjection ∘L Q.starProjection ∘L Rᗮ.starProjection‖ =
     max ‖Qᗮ.starProjection ∘L R.starProjection‖ ‖Rᗮ.starProjection ∘L Q.starProjection‖`.
5. **Krein–Krasnoselsky–Milman relative maximal angle (`\label{t12}`, `\label{impr1}`,
   `\label{tet}`, `\label{P-Q1}`, Remark 3.4, eqs. (3.12)–(3.15))**:
   `directedMaxPrincipalAngle Q R = Real.arcsin (Q.directedProjectionGap R) ∈ [0, π / 2]`, its
   unit-sphere distance supremum characterization when `Q ≠ ⊥`, the symmetrization identity
   `Q.maxPrincipalAngle R = max (directedMaxPrincipalAngle Q R) (directedMaxPrincipalAngle R Q)`,
   and equality `directedMaxPrincipalAngle R Q = directedMaxPrincipalAngle Q R =
   Q.maxPrincipalAngle R` on any complete inner product space whenever `Q.projectionGap R < 1`.
6. **Quantum subspace-state transition probability bound (`\label{PhSense}`, Remark 3.5)**:
   for any normalized pure state `x ∈ Q` (`‖x‖ = 1`),
   `(Real.cos (Q.maxPrincipalAngle R)) ^ 2 ≤ ‖R.starProjection x‖ ^ 2`, and when `Q ≠ ⊥`,
   `(Real.cos (directedMaxPrincipalAngle Q R)) ^ 2` is the infimum of `‖R.starProjection x‖ ^ 2`
   over all unit vectors `x ∈ Q`.
7. **Brown's triangle inequality for maximal angles (`\label{trian}`, eq. (3.9), and
   `\label{tQbound}`, eq. (3.18))**:
   `directedMaxPrincipalAngle Q R ≤ directedMaxPrincipalAngle Q S + directedMaxPrincipalAngle S R`,
   `Q.maxPrincipalAngle R ≤ Q.maxPrincipalAngle S + S.maxPrincipalAngle R`, and the finite-chain
   bound
   `(P 0).maxPrincipalAngle (P n) ≤ ∑ j ∈ Finset.range n, (P j).maxPrincipalAngle (P (j + 1))`.

All declarations live in `namespace Papers.arxiv_2111_05677`.

## Main declarations

* `lt_arcsin_of_mem_Ioc`: `x < Real.arcsin x` for `x ∈ Set.Ioc 0 1`.
* `cos_vecAngle_eq`, `vecAngle_eq_arccos`,
  `vecAngle_eq_arccos_of_norm_eq_one`,
  `maxPrincipalAngle_span_singleton_eq_arccos`.
* `projectionGap_triangle`, `directedProjectionGap_triangle`.
* `projectionGap_lt_maxPrincipalAngle_of_ne`,
  `projectionGap_lt_of_maxPrincipalAngle_lt`.
* `sub_starProjection_sq_eq_add_comp`,
  `opNorm_starProjection_comp_starProjection_comp_self`,
  `opNorm_comp_starProjection_orthogonal_comp`,
  `sqrt_opNorm_comp_starProjection_orthogonal_comp`,
  `projectionGap_eq_max_sqrt`,
  `projectionGap_eq_max_opNorm_orthogonal_comp`.
* `directedMaxPrincipalAngle`, `directedMaxPrincipalAngle_def`,
  `directedMaxPrincipalAngle_nonneg`,
  `directedMaxPrincipalAngle_le_pi_div_two`,
  `directedMaxPrincipalAngle_self`,
  `directedMaxPrincipalAngle_eq_zero_iff`,
  `directedMaxPrincipalAngle_le_maxPrincipalAngle`,
  `sin_directedMaxPrincipalAngle`,
  `cos_directedMaxPrincipalAngle`,
  `infDist_eq_norm_starProjection_orthogonal`,
  `directedProjectionGap_eq_sSup_unit`,
  `sin_directedMaxPrincipalAngle_eq_sSup_infDist`,
  `maxPrincipalAngle_eq_max_directedMaxPrincipalAngle`,
  `directedProjectionGap_le_of_projectionGap_lt_one`,
  `directedProjectionGap_eq_of_projectionGap_lt_one`,
  `projectionGap_eq_directedProjectionGap_of_projectionGap_lt_one`,
  `directedMaxPrincipalAngle_eq_maxPrincipalAngle_of_projectionGap_lt_one`.
* `cos_directedMaxPrincipalAngle_sq_le_norm_starProjection_sq`,
  `cos_maxPrincipalAngle_sq_le_norm_starProjection_sq`,
  `cos_directedMaxPrincipalAngle_sq_eq_sInf_unit`.
* `directedMaxPrincipalAngle_triangle`,
  `maxPrincipalAngle_triangle`,
  `maxPrincipalAngle_le_sum_range`.

## Source correspondence

Cites `main.tex` (`arXiv:2111.05677v2`):
* `\label{thetNaiv}` (eq. (1.8), lines 366–371 and 440–442):
  `cos_vecAngle_eq`, `vecAngle_eq_arccos`,
  `vecAngle_eq_arccos_of_norm_eq_one`,
  `maxPrincipalAngle_span_singleton_eq_arccos`.
* `\label{thetmax}` (eq. (1.9), lines 409–417) and `\label{rhoM}` (eq. (3.8), lines 918–922):
  `Submodule.maxPrincipalAngle`, `Submodule.maxPrincipalAngle_def`.
* `\label{dnaiv}` (eq. (3.1), lines 815–833):
  `Submodule.projectionGap`, `Submodule.projectionGap_le_one`,
  `projectionGap_triangle`, `directedProjectionGap_triangle`.
* `\label{trian}` (eq. (3.9), lines 923–937) and `\label{tQbound}` (eq. (3.18), lines 1043–1052):
  `directedMaxPrincipalAngle_triangle`, `maxPrincipalAngle_triangle`,
  `maxPrincipalAngle_le_sum_range`.
* `\label{rhoth}` (Remark 3.2, lines 939–946):
  `lt_arcsin_of_mem_Ioc`, `projectionGap_lt_maxPrincipalAngle_of_ne`,
  `projectionGap_lt_of_maxPrincipalAngle_lt`.
* `\label{newr}` and `\label{impr}` (Remark 3.3, eqs. (3.10)–(3.11), lines 949–962):
  `sub_starProjection_sq_eq_add_comp`,
  `opNorm_starProjection_comp_starProjection_comp_self`,
  `opNorm_comp_starProjection_orthogonal_comp`,
  `sqrt_opNorm_comp_starProjection_orthogonal_comp`,
  `projectionGap_eq_max_sqrt`,
  `projectionGap_eq_max_opNorm_orthogonal_comp`.
* `\label{t12}`, `\label{impr1}`, `\label{tet}`, `\label{P-Q1}` (Remark 3.4, eqs. (3.12)–(3.15),
  lines 965–1005):
  `directedMaxPrincipalAngle`, `sin_directedMaxPrincipalAngle`,
  `infDist_eq_norm_starProjection_orthogonal`,
  `sin_directedMaxPrincipalAngle_eq_sSup_infDist`,
  `maxPrincipalAngle_eq_max_directedMaxPrincipalAngle`,
  `directedProjectionGap_eq_of_projectionGap_lt_one`,
  `directedMaxPrincipalAngle_eq_maxPrincipalAngle_of_projectionGap_lt_one`.
* `\label{PhSense}` (Remark 3.5, lines 1007–1019):
  `cos_directedMaxPrincipalAngle_sq_le_norm_starProjection_sq`,
  `cos_maxPrincipalAngle_sq_le_norm_starProjection_sq`,
  `cos_directedMaxPrincipalAngle_sq_eq_sInf_unit`.

## Formalization notes

In Remark 3.4, Eq. (3.13) prints `\sin\varphi(\mathfrak{Q},\mathfrak{R}) = \|Q^\perp R\|`
instead of `\|R^\perp Q\|` (`sin_directedMaxPrincipalAngle`).
See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

namespace Papers.arxiv_2111_05677

/-- For every `x ∈ (0, 1]`, `x < Real.arcsin x` (Remark 3.2, `\label{rhoth}`). -/
theorem lt_arcsin_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : x < Real.arcsin x := by
  have hsin : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (by linarith [hx.1]) hx.2
  conv_lhs => rw [← hsin]
  exact Real.sin_lt (Real.arcsin_pos.2 hx.1)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-! ### Section 1 (`\label{thetNaiv}`): One-dimensional pure-state angle identity -/

section OneDimAngle

/-- For nonzero vectors `x, u ∈ E`, the cosine of the one-dimensional angle `vecAngle 𝕜 x u`
between `𝕜 ∙ x` and `𝕜 ∙ u` equals `‖⟪x, u⟫_𝕜‖ / (‖x‖ * ‖u‖)`. -/
theorem cos_vecAngle_eq {x u : E} (hx : x ≠ 0) (hu : u ≠ 0) :
    Real.cos (vecAngle 𝕜 x u) = ‖⟪x, u⟫_𝕜‖ / (‖x‖ * ‖u‖) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpyth := norm_sq_eq_add_norm_sq_starProjection x (Submodule.span 𝕜 {u})
  have hproj : ‖(Submodule.span 𝕜 {u}).starProjection x‖ = ‖⟪x, u⟫_𝕜‖ / ‖u‖ := by
    rw [starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
      abs_of_pos (sq_pos_of_pos hu_pos), norm_inner_symm]
    field_simp [hu_pos.ne']
  have hsin := sin_vecAngle_eq 𝕜 hx hu
  rw [← starProjection_orthogonal_val] at hsin
  have hcos_nonneg : 0 ≤ Real.cos (vecAngle 𝕜 x u) := by
    rw [vecAngle_def, cos_maxPrincipalAngle]
    exact Real.sqrt_nonneg _
  have hsq : Real.cos (vecAngle 𝕜 x u) ^ 2 = (‖⟪x, u⟫_𝕜‖ / (‖x‖ * ‖u‖)) ^ 2 := by
    have h1 : Real.cos (vecAngle 𝕜 x u) ^ 2 = 1 - Real.sin (vecAngle 𝕜 x u) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (vecAngle 𝕜 x u)]
    rw [h1, hsin, div_pow, one_sub_div (pow_pos hx_pos 2).ne']
    have h2 : ‖x‖ ^ 2 - ‖(Submodule.span 𝕜 {u})ᗮ.starProjection x‖ ^ 2 =
        (‖⟪x, u⟫_𝕜‖ / ‖u‖) ^ 2 := by
      rw [← hproj]
      linarith
    rw [h2, div_pow, div_pow, mul_pow, div_div, mul_comm (‖u‖ ^ 2) (‖x‖ ^ 2)]
  exact (sq_eq_sq₀ hcos_nonneg (by positivity)).1 hsq

/-- For nonzero vectors `x, u ∈ E`, the angle `vecAngle 𝕜 x u` between `𝕜 ∙ x` and `𝕜 ∙ u`
is given by `Real.arccos (‖⟪x, u⟫_𝕜‖ / (‖x‖ * ‖u‖))` (`\label{thetNaiv}`, eq. (1.8)). -/
theorem vecAngle_eq_arccos {x u : E} (hx : x ≠ 0) (hu : u ≠ 0) :
    vecAngle 𝕜 x u = Real.arccos (‖⟪x, u⟫_𝕜‖ / (‖x‖ * ‖u‖)) := by
  rw [← cos_vecAngle_eq hx hu,
    Real.arccos_cos (vecAngle_nonneg 𝕜 x u)
      ((vecAngle_le_pi_div_two 𝕜 x u).trans (by linarith [Real.pi_pos]))]

/-- For unit vectors `ψ₀, ψ₁ ∈ E` (`‖ψ₀‖ = 1`, `‖ψ₁‖ = 1`), the one-dimensional vector angle
`vecAngle 𝕜 ψ₀ ψ₁` equals `Real.arccos ‖⟪ψ₀, ψ₁⟫_𝕜‖` (`\label{thetNaiv}`, eq. (1.8)). -/
theorem vecAngle_eq_arccos_of_norm_eq_one {ψ₀ ψ₁ : E} (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) :
    vecAngle 𝕜 ψ₀ ψ₁ = Real.arccos ‖⟪ψ₀, ψ₁⟫_𝕜‖ := by
  have h₀_ne : ψ₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at h₀; exact zero_ne_one h₀
  have h₁_ne : ψ₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at h₁; exact zero_ne_one h₁
  rw [vecAngle_eq_arccos h₀_ne h₁_ne, h₀, h₁, mul_one, div_one]

/-- For unit vectors `ψ₀, ψ₁ ∈ E` (`‖ψ₀‖ = 1`, `‖ψ₁‖ = 1`), the maximal angle between the
one-dimensional subspaces `𝕜 ∙ ψ₀` and `𝕜 ∙ ψ₁` coincides with the Fleming acute angle
`Real.arccos ‖⟪ψ₀, ψ₁⟫_𝕜‖` (`\label{thetNaiv}`, lines 366–371 and 440–442). -/
theorem maxPrincipalAngle_span_singleton_eq_arccos {ψ₀ ψ₁ : E} (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) :
    (Submodule.span 𝕜 {ψ₀}).maxPrincipalAngle (Submodule.span 𝕜 {ψ₁}) =
      Real.arccos ‖⟪ψ₀, ψ₁⟫_𝕜‖ :=
  vecAngle_eq_arccos_of_norm_eq_one h₀ h₁

end OneDimAngle

/-! ### Section 3 (`\label{dnaiv}`): Projection-gap metric triangle inequality -/

section ProjectionGapMetric

variable (Q S R : Submodule 𝕜 E)
  [Q.HasOrthogonalProjection] [S.HasOrthogonalProjection] [R.HasOrthogonalProjection]

/-- The triangle inequality for the operator-norm projection-gap distance
`ρ(Q, R) = ‖Q.starProjection - R.starProjection‖` (`\label{dnaiv}`, eq. (3.1)). -/
theorem projectionGap_triangle :
    Q.projectionGap R ≤ Q.projectionGap S + S.projectionGap R := by
  rw [projectionGap_def, projectionGap_def, projectionGap_def]
  exact norm_sub_le_norm_sub_add_norm_sub Q.starProjection S.starProjection R.starProjection

/-- The triangle inequality for the directed projection gap
`Q.directedProjectionGap R = ‖Rᗮ.starProjection ∘L Q.starProjection‖`. -/
theorem directedProjectionGap_triangle :
    Q.directedProjectionGap R ≤ Q.directedProjectionGap S + S.directedProjectionGap R := by
  rw [directedProjectionGap_def, directedProjectionGap_def, directedProjectionGap_def]
  have hdecomp : Rᗮ.starProjection ∘L Q.starProjection =
      Rᗮ.starProjection ∘L (Sᗮ.starProjection ∘L Q.starProjection) +
        (Rᗮ.starProjection ∘L S.starProjection) ∘L Q.starProjection := by
    ext x
    simp only [comp_apply, add_apply, ← map_add]
    rw [add_comm, starProjection_add_starProjection_orthogonal]
  rw [hdecomp]
  have h1 : ‖Rᗮ.starProjection ∘L (Sᗮ.starProjection ∘L Q.starProjection)‖ ≤
      ‖Sᗮ.starProjection ∘L Q.starProjection‖ :=
    (opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (starProjection_norm_le Rᗮ))
  have h2 : ‖(Rᗮ.starProjection ∘L S.starProjection) ∘L Q.starProjection‖ ≤
      ‖Rᗮ.starProjection ∘L S.starProjection‖ :=
    (opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (starProjection_norm_le Q))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end ProjectionGapMetric

/-! ### Remark 3.2 (`\label{rhoth}`): Strict domination of `ρ` by `ϑ` -/

section Remark32

variable (Q R : Submodule 𝕜 E) [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]

/-- Whenever `Q ≠ R`, the projection-gap distance is strictly smaller than the maximal angle:
`Q.projectionGap R < Q.maxPrincipalAngle R` (Remark 3.2, `\label{rhoth}`). -/
theorem projectionGap_lt_maxPrincipalAngle_of_ne (hne : Q ≠ R) :
    Q.projectionGap R < Q.maxPrincipalAngle R := by
  rw [maxPrincipalAngle_def]
  have hpos : 0 < Q.projectionGap R :=
    lt_of_le_of_ne (Q.projectionGap_nonneg R)
      (Ne.symm ((Q.projectionGap_eq_zero_iff R).not.2 hne))
  exact lt_arcsin_of_mem_Ioc ⟨hpos, Q.projectionGap_le_one R⟩

/-- The maximal-angle metric `ϑ` is stronger than the projection-gap metric `ρ`: any upper bound
`Q.maxPrincipalAngle R < c` implies `Q.projectionGap R < c` (Remark 3.2, `\label{rhoth}`). -/
theorem projectionGap_lt_of_maxPrincipalAngle_lt {c : ℝ} (h : Q.maxPrincipalAngle R < c) :
    Q.projectionGap R < c := by
  have hle : Q.projectionGap R ≤ Q.maxPrincipalAngle R := by
    rw [← Q.sin_maxPrincipalAngle R]
    exact Q.sin_maxPrincipalAngle_le_maxPrincipalAngle R
  exact hle.trans_lt h

end Remark32

/-! ### Remark 3.3 (`\label{newr}`, eq. (3.10) and `\label{impr}`, eq. (3.11)) -/

section Remark33

variable (Q R : Submodule 𝕜 E) [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]

/-- **Block-diagonal square decomposition of `(Q - R)²`** (Remark 3.3, `\label{newr}`, eq. (3.10)):
with respect to the orthogonal decomposition `E = R ⊕ Rᗮ`, the square of the difference of two
orthogonal projections decomposes as `R Qᗮ R + Rᗮ Q Rᗮ`. -/
theorem sub_starProjection_sq_eq_add_comp :
    (Q.starProjection - R.starProjection) ^ 2 =
      R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection +
        Rᗮ.starProjection ∘L Q.starProjection ∘L Rᗮ.starProjection := by
  have hQ : Q.starProjection * Q.starProjection = Q.starProjection :=
    Q.isIdempotentElem_starProjection.eq
  have hR : R.starProjection * R.starProjection = R.starProjection :=
    R.isIdempotentElem_starProjection.eq
  change (Q.starProjection - R.starProjection) ^ 2 =
    R.starProjection * (Qᗮ.starProjection * R.starProjection) +
      Rᗮ.starProjection * (Q.starProjection * Rᗮ.starProjection)
  rw [starProjection_orthogonal' Q, starProjection_orthogonal' R]
  simp only [sq, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, hQ, hR]
  abel

/-- For any two subspaces `U, R` admitting orthogonal projections, the operator norm of the
self-adjoint sandwich `R.starProjection ∘L U.starProjection ∘L R.starProjection` equals
`‖U.starProjection ∘L R.starProjection‖ ^ 2`. No completeness hypothesis on `E` is needed. -/
theorem opNorm_starProjection_comp_starProjection_comp_self (U R : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [R.HasOrthogonalProjection] :
    ‖R.starProjection ∘L U.starProjection ∘L R.starProjection‖ =
      ‖U.starProjection ∘L R.starProjection‖ ^ 2 := by
  set T := U.starProjection ∘L R.starProjection
  set S := R.starProjection ∘L U.starProjection ∘L R.starProjection
  have hinner : ∀ x y : E, ⟪S x, y⟫_𝕜 = ⟪T x, T y⟫_𝕜 := fun x y ↦ by
    simp only [S, T, comp_apply]
    rw [R.inner_starProjection_left_eq_right, ← U.inner_starProjection_left_eq_right,
      U.starProjection_eq_self_iff.2 (U.starProjection_apply_mem _)]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (sq_nonneg ‖T‖) fun x ↦ ?_
    rcases (norm_nonneg (S x)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have hkey : ‖S x‖ * ‖S x‖ ≤ ‖T‖ ^ 2 * ‖x‖ * ‖S x‖ :=
        calc ‖S x‖ * ‖S x‖ = RCLike.re ⟪S x, S x⟫_𝕜 := by
              rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜)]
          _ = RCLike.re ⟪T x, T (S x)⟫_𝕜 := by rw [hinner]
          _ ≤ ‖T x‖ * ‖T (S x)‖ := re_inner_le_norm _ _
          _ ≤ (‖T‖ * ‖x‖) * (‖T‖ * ‖S x‖) :=
              mul_le_mul (T.le_opNorm x) (T.le_opNorm (S x)) (norm_nonneg _) (by positivity)
          _ = ‖T‖ ^ 2 * ‖x‖ * ‖S x‖ := by ring
      exact le_of_mul_le_mul_right hkey hpos
  · have hle : ‖T‖ ≤ √‖S‖ := by
      refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖T x‖ ^ 2 ≤ (√‖S‖ * ‖x‖) ^ 2 :=
        calc ‖T x‖ ^ 2 = RCLike.re ⟪T x, T x⟫_𝕜 := by
              rw [sq, ← inner_self_eq_norm_mul_norm (𝕜 := 𝕜)]
          _ = RCLike.re ⟪S x, x⟫_𝕜 := by rw [← hinner]
          _ ≤ ‖S x‖ * ‖x‖ := re_inner_le_norm _ _
          _ ≤ ‖S‖ * ‖x‖ * ‖x‖ := by gcongr; exact S.le_opNorm x
          _ = (√‖S‖ * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg S), sq]; ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    calc ‖T‖ ^ 2 ≤ (√‖S‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hle 2
      _ = ‖S‖ := Real.sq_sqrt (norm_nonneg S)

/-- The operator norm of `R Qᗮ R` equals `‖Qᗮ R‖²` (Remark 3.3, `\label{impr}`, eq. (3.11)). -/
theorem opNorm_comp_starProjection_orthogonal_comp :
    ‖R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection‖ =
      ‖Qᗮ.starProjection ∘L R.starProjection‖ ^ 2 :=
  opNorm_starProjection_comp_starProjection_comp_self Qᗮ R

/-- The square root of the operator norm of `R Qᗮ R` equals `‖Qᗮ R‖`
(Remark 3.3, `\label{impr}`, eq. (3.11)). -/
theorem sqrt_opNorm_comp_starProjection_orthogonal_comp :
    √‖R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection‖ =
      ‖Qᗮ.starProjection ∘L R.starProjection‖ := by
  rw [opNorm_comp_starProjection_orthogonal_comp, Real.sqrt_sq (norm_nonneg _)]

/-- **Second equality in `\eqref{impr}`** (Remark 3.3, eq. (3.11)):
`‖Q - R‖ = max {‖Qᗮ R‖, ‖Rᗮ Q‖}`. -/
theorem projectionGap_eq_max_opNorm_orthogonal_comp :
    ‖Q.starProjection - R.starProjection‖ =
      max ‖Qᗮ.starProjection ∘L R.starProjection‖ ‖Rᗮ.starProjection ∘L Q.starProjection‖ := by
  rw [← projectionGap_def, projectionGap_eq_max, max_comm, directedProjectionGap_def,
    directedProjectionGap_def]

/-- **First equality in `\eqref{impr}`** (Remark 3.3, eq. (3.11)):
`‖Q - R‖ = max {‖R Qᗮ R‖^{1/2}, ‖Rᗮ Q Rᗮ‖^{1/2}}`. -/
theorem projectionGap_eq_max_sqrt :
    ‖Q.starProjection - R.starProjection‖ =
      max (√‖R.starProjection ∘L Qᗮ.starProjection ∘L R.starProjection‖)
        (√‖Rᗮ.starProjection ∘L Q.starProjection ∘L Rᗮ.starProjection‖) := by
  rw [sqrt_opNorm_comp_starProjection_orthogonal_comp,
    opNorm_starProjection_comp_starProjection_comp_self Q Rᗮ,
    Real.sqrt_sq (norm_nonneg _), norm_starProjection_comp_starProjection_comm Q Rᗮ,
    projectionGap_eq_max_opNorm_orthogonal_comp]

end Remark33

/-! ### Remark 3.4 (`\label{t12}`, `\label{impr1}`, `\label{tet}`, `\label{P-Q1}`):
Krein–Krasnoselsky–Milman relative maximal angle -/

section Remark34

variable (Q R : Submodule 𝕜 E) [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]

/-- The **Krein–Krasnoselsky–Milman relative maximal angle** `φ(Q, R) ∈ [0, π / 2]` from `Q` to `R`
(Remark 3.4, `\label{t12}`, `\label{impr1}`), defined as
`Real.arcsin (Q.directedProjectionGap R) = Real.arcsin ‖Rᗮ.starProjection ∘L Q.starProjection‖`. -/
def directedMaxPrincipalAngle : ℝ :=
  Real.arcsin (Q.directedProjectionGap R)

/-- Definitional expansion of `directedMaxPrincipalAngle`. -/
theorem directedMaxPrincipalAngle_def :
    directedMaxPrincipalAngle Q R = Real.arcsin (Q.directedProjectionGap R) := rfl

/-- The relative maximal angle `φ(Q, R)` is nonnegative. -/
theorem directedMaxPrincipalAngle_nonneg : 0 ≤ directedMaxPrincipalAngle Q R :=
  Real.arcsin_nonneg.2 (Q.directedProjectionGap_nonneg R)

/-- The relative maximal angle `φ(Q, R)` is at most `π / 2`. -/
theorem directedMaxPrincipalAngle_le_pi_div_two :
    directedMaxPrincipalAngle Q R ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- The relative maximal angle of a subspace with itself is zero. -/
@[simp, grind =]
theorem directedMaxPrincipalAngle_self : directedMaxPrincipalAngle Q Q = 0 := by
  rw [directedMaxPrincipalAngle_def, directedProjectionGap_self, Real.arcsin_zero]

/-- The relative maximal angle `φ(Q, R)` vanishes if and only if `Q ≤ R`. -/
@[simp, grind =]
theorem directedMaxPrincipalAngle_eq_zero_iff :
    directedMaxPrincipalAngle Q R = 0 ↔ Q ≤ R := by
  rw [directedMaxPrincipalAngle_def, Real.arcsin_eq_zero_iff, directedProjectionGap_eq_zero_iff]

/-- The relative maximal angle `φ(Q, R)` is at most the symmetric maximal angle `ϑ(Q, R)`. -/
theorem directedMaxPrincipalAngle_le_maxPrincipalAngle :
    directedMaxPrincipalAngle Q R ≤ Q.maxPrincipalAngle R :=
  Real.arcsin_le_arcsin (Q.directedProjectionGap_le_projectionGap R)

/-- **Repaired equation `\eqref{impr1}`** (Remark 3.4, eq. (3.13); see
`README.md#formalization-notes` and
`counterexample_directedMaxPrincipalAngle_eq_impr1` for the transposed `‖Qᗮ R‖` in the source):
`sin φ(Q, R) = ‖Rᗮ.starProjection ∘L Q.starProjection‖`. -/
@[simp, grind =]
theorem sin_directedMaxPrincipalAngle :
    Real.sin (directedMaxPrincipalAngle Q R) = ‖Rᗮ.starProjection ∘L Q.starProjection‖ := by
  rw [directedMaxPrincipalAngle_def,
    Real.sin_arcsin (by linarith [Q.directedProjectionGap_nonneg R])
      (Q.directedProjectionGap_le_one R),
    directedProjectionGap_def]

/-- The cosine of the relative maximal angle `φ(Q, R)` equals
`√(1 - (Q.directedProjectionGap R) ^ 2)`. -/
theorem cos_directedMaxPrincipalAngle :
    Real.cos (directedMaxPrincipalAngle Q R) = √(1 - (Q.directedProjectionGap R) ^ 2) :=
  Real.cos_arcsin _

/-- The distance `Metric.infDist x (R : Set E)` from a vector `x ∈ E` to a subspace `R` admitting
an orthogonal projection equals `‖Rᗮ.starProjection x‖`. -/
theorem infDist_eq_norm_starProjection_orthogonal (x : E) :
    Metric.infDist x (R : Set E) = ‖Rᗮ.starProjection x‖ := by
  rw [← R.dist_starProjection_eq_infDist x, dist_eq_norm, ← starProjection_orthogonal_val]

/-- When `Q ≠ ⊥`, the directed projection gap `Q.directedProjectionGap R` equals the supremum of
`‖Rᗮ.starProjection x‖` over all unit vectors `x ∈ Q`. -/
theorem directedProjectionGap_eq_sSup_unit {Q : Submodule 𝕜 E} [Q.HasOrthogonalProjection]
    (hQ : Q ≠ ⊥) :
    Q.directedProjectionGap R =
      sSup ((fun x : E ↦ ‖Rᗮ.starProjection x‖) '' {x : E | x ∈ Q ∧ ‖x‖ = 1}) := by
  set S : Set E := {x : E | x ∈ Q ∧ ‖x‖ = 1}
  obtain ⟨v, hvQ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hS_ne : S.Nonempty :=
    ⟨(‖v‖⁻¹ : 𝕜) • v, Q.smul_mem _ hvQ, norm_smul_inv_norm hv0⟩
  have hbdd : BddAbove ((fun x : E ↦ ‖Rᗮ.starProjection x‖) '' S) := by
    refine ⟨Q.directedProjectionGap R, ?_⟩
    rintro _ ⟨x, ⟨hxQ, hx1⟩, rfl⟩
    have hle := (directedProjectionGap_le_iff Q R (Q.directedProjectionGap_nonneg R)).1 le_rfl x hxQ
    rwa [hx1, mul_one] at hle
  refine le_antisymm ?_ (csSup_le (hS_ne.image _) ?_)
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    have hsSup_nonneg : 0 ≤ sSup ((fun x : E ↦ ‖Rᗮ.starProjection x‖) '' S) :=
      (norm_nonneg (Rᗮ.starProjection x₀)).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    refine (directedProjectionGap_le_iff Q R hsSup_nonneg).2 fun u huQ ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let x : E := (‖u‖⁻¹ : 𝕜) • u
      have hxS : x ∈ S := ⟨Q.smul_mem _ huQ, norm_smul_inv_norm hu0⟩
      have hx_le : ‖Rᗮ.starProjection x‖ ≤ sSup ((fun x : E ↦ ‖Rᗮ.starProjection x‖) '' S) :=
        le_csSup hbdd ⟨x, hxS, rfl⟩
      have hnorm_x : ‖Rᗮ.starProjection x‖ = ‖Rᗮ.starProjection u‖ / ‖u‖ := by
        simp only [x, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
          div_eq_inv_mul]
      rw [hnorm_x, div_le_iff₀ hu_pos] at hx_le
      exact hx_le
  · rintro _ ⟨x, ⟨hxQ, hx1⟩, rfl⟩
    have hle := (directedProjectionGap_le_iff Q R (Q.directedProjectionGap_nonneg R)).1 le_rfl x hxQ
    rwa [hx1, mul_one] at hle

/-- **Equation `\eqref{t12}`** (Remark 3.4, eq. (3.12)):
when `Q ≠ ⊥`, `sin φ(Q, R) = sup_{x ∈ Q, ‖x‖ = 1} dist(x, R)`. -/
theorem sin_directedMaxPrincipalAngle_eq_sSup_infDist {Q : Submodule 𝕜 E}
    [Q.HasOrthogonalProjection] (hQ : Q ≠ ⊥) :
    Real.sin (directedMaxPrincipalAngle Q R) =
      sSup ((fun x : E ↦ Metric.infDist x (R : Set E)) '' {x : E | x ∈ Q ∧ ‖x‖ = 1}) := by
  rw [sin_directedMaxPrincipalAngle, ← directedProjectionGap_def,
    directedProjectionGap_eq_sSup_unit R hQ]
  congr 2
  ext x
  exact (infDist_eq_norm_starProjection_orthogonal R x).symm

/-- **Equation `\eqref{tet}`** (Remark 3.4, eq. (3.14)):
`ϑ(Q, R) = max {φ(Q, R), φ(R, Q)}`. -/
theorem maxPrincipalAngle_eq_max_directedMaxPrincipalAngle :
    Q.maxPrincipalAngle R =
      max (directedMaxPrincipalAngle Q R) (directedMaxPrincipalAngle R Q) := by
  rw [maxPrincipalAngle_def, directedMaxPrincipalAngle_def, directedMaxPrincipalAngle_def,
    projectionGap_eq_max, Real.monotone_arcsin.map_max]

/-- On a complete inner product space, if `Q.projectionGap R < 1`, then
`R.directedProjectionGap Q ≤ Q.directedProjectionGap R`. -/
theorem directedProjectionGap_le_of_projectionGap_lt_one [CompleteSpace E]
    {Q R : Submodule 𝕜 E} [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    (h : Q.projectionGap R < 1) :
    R.directedProjectionGap Q ≤ Q.directedProjectionGap R := by
  set D : E →L[𝕜] E := (R.starProjection - Q.starProjection) ^ 2
  have hD_norm : ‖D‖ < 1 := by
    have h1 : ‖R.starProjection - Q.starProjection‖ < 1 := by
      rwa [← projectionGap_def, projectionGap_comm]
    have h2 : ‖D‖ ≤ ‖R.starProjection - Q.starProjection‖ ^ 2 :=
      norm_pow_le' (R.starProjection - Q.starProjection) Nat.zero_lt_two
    have h3 : ‖R.starProjection - Q.starProjection‖ ^ 2 < 1 ^ 2 :=
      sq_lt_sq₀ (norm_nonneg _) zero_le_one |>.2 h1
    linarith
  have hUnit : IsUnit (1 - D) := isUnit_one_sub_of_norm_lt_one hD_norm
  have hRQR : R.starProjection * Q.starProjection * R.starProjection =
      R.starProjection * (1 - D) := by
    have hsq := starProjection_mul_starProjection_sub_starProjection_sq R Q
    change R.starProjection * D =
      R.starProjection - R.starProjection * Q.starProjection * R.starProjection at hsq
    rw [mul_sub, mul_one, hsq, sub_sub_cancel]
  set s := Q.directedProjectionGap R
  have hs_nonneg : 0 ≤ s := Q.directedProjectionGap_nonneg R
  have hs_lt_one : s < 1 := (Q.directedProjectionGap_le_projectionGap R).trans_lt h
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  refine (directedProjectionGap_le_iff R Q hs_nonneg).2 fun v hv ↦ ?_
  let z : E := Ring.inverse (1 - D) v
  let w : E := Q.starProjection (R.starProjection z)
  have hwQ : w ∈ Q := Q.starProjection_apply_mem _
  have hRw : R.starProjection w = v := by
    calc R.starProjection w
        = (R.starProjection * Q.starProjection * R.starProjection) z := rfl
      _ = (R.starProjection * (1 - D)) z := by rw [hRQR]
      _ = R.starProjection (((1 - D) * Ring.inverse (1 - D)) v) := rfl
      _ = R.starProjection v := by
          rw [Ring.mul_inverse_cancel (1 - D) hUnit, one_apply_eq_self]
      _ = v := starProjection_eq_self_iff.2 hv
  have hw_gap : ‖Rᗮ.starProjection w‖ ≤ s * ‖w‖ :=
    (directedProjectionGap_le_iff Q R hs_nonneg).1 le_rfl w hwQ
  have hw_pyth := norm_sq_eq_add_norm_sq_starProjection w R
  rw [hRw] at hw_pyth
  have hw_bound : (1 - s ^ 2) * ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hw_gap 2
    nlinarith
  have hinner : ‖v‖ ^ 2 ≤ ‖Q.starProjection v‖ * ‖w‖ := by
    have heq : ⟪Q.starProjection v, w⟫_𝕜 = ⟪v, v⟫_𝕜 :=
      calc ⟪Q.starProjection v, w⟫_𝕜
          = ⟪v, Q.starProjection w⟫_𝕜 := inner_starProjection_left_eq_right Q v w
        _ = ⟪R.starProjection v, w⟫_𝕜 := by
            rw [starProjection_eq_self_iff.2 hwQ, starProjection_eq_self_iff.2 hv]
        _ = ⟪v, R.starProjection w⟫_𝕜 := inner_starProjection_left_eq_right R v w
        _ = ⟪v, v⟫_𝕜 := by rw [hRw]
    have hle := norm_inner_le_norm (𝕜 := 𝕜) (Q.starProjection v) w
    rwa [heq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hle
  have hv_pyth := norm_sq_eq_add_norm_sq_starProjection v Q
  rcases (norm_nonneg v).eq_or_lt with hv0 | hv_pos
  · have hv_zero : v = 0 := norm_eq_zero.1 hv0.symm
    simp [hv_zero]
  · have hinner_sq : ‖v‖ ^ 4 ≤ ‖Q.starProjection v‖ ^ 2 * ‖w‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hinner 2
      linarith
    have hmul : (1 - s ^ 2) * ‖v‖ ^ 4 ≤ ‖Q.starProjection v‖ ^ 2 * ‖v‖ ^ 2 :=
      calc (1 - s ^ 2) * ‖v‖ ^ 4
          ≤ (1 - s ^ 2) * (‖Q.starProjection v‖ ^ 2 * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinner_sq h1s_pos.le
        _ = ‖Q.starProjection v‖ ^ 2 * ((1 - s ^ 2) * ‖w‖ ^ 2) := by ring
        _ ≤ ‖Q.starProjection v‖ ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hw_bound (sq_nonneg _)
    have hv_cos : (1 - s ^ 2) * ‖v‖ ^ 2 ≤ ‖Q.starProjection v‖ ^ 2 := by
      have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      nlinarith
    have hv_sin_sq : ‖Qᗮ.starProjection v‖ ^ 2 ≤ (s * ‖v‖) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hv_sin_sq

/-- **Symmetry of the directed gap when `‖Q - R‖ < 1`** (Remark 3.4, `\label{P-Q1}`):
on a complete inner product space, `Q.projectionGap R < 1` implies
`Q.directedProjectionGap R = R.directedProjectionGap Q`. -/
theorem directedProjectionGap_eq_of_projectionGap_lt_one [CompleteSpace E]
    {Q R : Submodule 𝕜 E} [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    (h : Q.projectionGap R < 1) :
    Q.directedProjectionGap R = R.directedProjectionGap Q :=
  le_antisymm
    (directedProjectionGap_le_of_projectionGap_lt_one ((Q.projectionGap_comm R).symm ▸ h))
    (directedProjectionGap_le_of_projectionGap_lt_one h)

/-- On a complete inner product space, `Q.projectionGap R < 1` implies
`Q.projectionGap R = Q.directedProjectionGap R`. -/
theorem projectionGap_eq_directedProjectionGap_of_projectionGap_lt_one [CompleteSpace E]
    {Q R : Submodule 𝕜 E} [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    (h : Q.projectionGap R < 1) :
    Q.projectionGap R = Q.directedProjectionGap R := by
  rw [projectionGap_eq_max, ← directedProjectionGap_eq_of_projectionGap_lt_one h, max_self]

/-- **Equation `\eqref{P-Q1}`** (Remark 3.4, eq. (3.15)):
on a complete inner product space, whenever `Q.projectionGap R < 1`,
`φ(R, Q) = φ(Q, R) = ϑ(Q, R)`. -/
theorem directedMaxPrincipalAngle_eq_maxPrincipalAngle_of_projectionGap_lt_one [CompleteSpace E]
    {Q R : Submodule 𝕜 E} [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    (h : Q.projectionGap R < 1) :
    directedMaxPrincipalAngle R Q = directedMaxPrincipalAngle Q R ∧
      directedMaxPrincipalAngle Q R = Q.maxPrincipalAngle R := by
  refine ⟨?_, ?_⟩
  · rw [directedMaxPrincipalAngle_def, directedMaxPrincipalAngle_def,
      directedProjectionGap_eq_of_projectionGap_lt_one h]
  · rw [directedMaxPrincipalAngle_def, maxPrincipalAngle_def,
      projectionGap_eq_directedProjectionGap_of_projectionGap_lt_one h]

end Remark34

/-! ### Remark 3.5 (`\label{PhSense}`): Quantum subspace-state transition probability -/

section Remark35

variable (Q R : Submodule 𝕜 E) [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]

/-- For any pure state `x ∈ Q` (`‖x‖ = 1`), the probability `‖R.starProjection x‖ ^ 2` of finding
the system in the `R`-state is at least `cos² φ(Q, R)` (Remark 3.5, `\label{PhSense}`). -/
theorem cos_directedMaxPrincipalAngle_sq_le_norm_starProjection_sq {x : E}
    (hxQ : x ∈ Q) (hx1 : ‖x‖ = 1) :
    Real.cos (directedMaxPrincipalAngle Q R) ^ 2 ≤ ‖R.starProjection x‖ ^ 2 := by
  have hpyth := norm_sq_eq_add_norm_sq_starProjection x R
  rw [hx1, one_pow] at hpyth
  have hgap := (directedProjectionGap_le_iff Q R (Q.directedProjectionGap_nonneg R)).1 le_rfl x hxQ
  rw [hx1, mul_one] at hgap
  have hgap_sq : ‖Rᗮ.starProjection x‖ ^ 2 ≤ (Q.directedProjectionGap R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgap 2
  have hcos_sq : Real.cos (directedMaxPrincipalAngle Q R) ^ 2 =
      1 - (Q.directedProjectionGap R) ^ 2 := by
    rw [cos_directedMaxPrincipalAngle, Real.sq_sqrt]
    have h1 := Q.directedProjectionGap_le_one R
    have h0 := Q.directedProjectionGap_nonneg R
    nlinarith
  linarith

/-- For any pure state `x ∈ Q` (`‖x‖ = 1`), the probability `‖R.starProjection x‖ ^ 2` of finding
the system in the `R`-state is at least `cos² ϑ(Q, R)` (Remark 3.5, `\label{PhSense}`). -/
theorem cos_maxPrincipalAngle_sq_le_norm_starProjection_sq {x : E}
    (hxQ : x ∈ Q) (hx1 : ‖x‖ = 1) :
    Real.cos (Q.maxPrincipalAngle R) ^ 2 ≤ ‖R.starProjection x‖ ^ 2 := by
  refine (le_trans ?_ (cos_directedMaxPrincipalAngle_sq_le_norm_starProjection_sq Q R hxQ hx1))
  rw [cos_maxPrincipalAngle, cos_directedMaxPrincipalAngle,
    Real.sq_sqrt (by nlinarith [Q.projectionGap_nonneg R, Q.projectionGap_le_one R]),
    Real.sq_sqrt
      (by nlinarith [Q.directedProjectionGap_nonneg R, Q.directedProjectionGap_le_one R])]
  have hle := pow_le_pow_left₀ (Q.directedProjectionGap_nonneg R)
    (Q.directedProjectionGap_le_projectionGap R) 2
  linarith

/-- When `Q ≠ ⊥`, `cos² φ(Q, R)` is the exact minimum probability
`inf_{x ∈ Q, ‖x‖ = 1} ‖R.starProjection x‖ ^ 2` for a quantum system in a `Q`-state to be found
in an `R`-state (Remark 3.5, `\label{PhSense}`). -/
theorem cos_directedMaxPrincipalAngle_sq_eq_sInf_unit {Q : Submodule 𝕜 E}
    [Q.HasOrthogonalProjection] (hQ : Q ≠ ⊥) :
    Real.cos (directedMaxPrincipalAngle Q R) ^ 2 =
      sInf ((fun x : E ↦ ‖R.starProjection x‖ ^ 2) '' {x : E | x ∈ Q ∧ ‖x‖ = 1}) := by
  set S : Set E := {x : E | x ∈ Q ∧ ‖x‖ = 1}
  obtain ⟨v, hvQ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hS_ne : S.Nonempty :=
    ⟨(‖v‖⁻¹ : 𝕜) • v, Q.smul_mem _ hvQ, norm_smul_inv_norm hv0⟩
  have hbdd : BddBelow ((fun x : E ↦ ‖R.starProjection x‖ ^ 2) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact sq_nonneg _
  refine le_antisymm (le_csInf (hS_ne.image _) ?_) ?_
  · rintro _ ⟨x, ⟨hxQ, hx1⟩, rfl⟩
    exact cos_directedMaxPrincipalAngle_sq_le_norm_starProjection_sq Q R hxQ hx1
  · set m := sInf ((fun x : E ↦ ‖R.starProjection x‖ ^ 2) '' S)
    obtain ⟨x₀, hx₀Q, hx₀1⟩ := hS_ne
    have hm_le_one : m ≤ 1 := by
      have h1 : m ≤ ‖R.starProjection x₀‖ ^ 2 :=
        csInf_le hbdd ⟨x₀, ⟨hx₀Q, hx₀1⟩, rfl⟩
      have h2 : ‖R.starProjection x₀‖ ^ 2 ≤ 1 := by
        have hle := R.norm_starProjection_apply_le x₀
        rw [hx₀1] at hle
        nlinarith [norm_nonneg (R.starProjection x₀)]
      exact h1.trans h2
    have hgap_le : Q.directedProjectionGap R ≤ √(1 - m) := by
      refine (directedProjectionGap_le_iff Q R (Real.sqrt_nonneg _)).2 fun u huQ ↦ ?_
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let x : E := (‖u‖⁻¹ : 𝕜) • u
        have hxS : x ∈ S := ⟨Q.smul_mem _ huQ, norm_smul_inv_norm hu0⟩
        have hm_le : m ≤ ‖R.starProjection x‖ ^ 2 := csInf_le hbdd ⟨x, hxS, rfl⟩
        have hpyth := norm_sq_eq_add_norm_sq_starProjection x R
        rw [hxS.2, one_pow] at hpyth
        have hperp_sq : ‖Rᗮ.starProjection x‖ ^ 2 ≤ (√(1 - m)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          linarith
        have hperp_le : ‖Rᗮ.starProjection x‖ ≤ √(1 - m) :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 hperp_sq
        have hnorm_x : ‖Rᗮ.starProjection x‖ = ‖Rᗮ.starProjection u‖ / ‖u‖ := by
          simp only [x, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
            div_eq_inv_mul]
        rw [hnorm_x, div_le_iff₀ hu_pos] at hperp_le
        exact hperp_le
    have hgap_sq : (Q.directedProjectionGap R) ^ 2 ≤ 1 - m := by
      have hsq := pow_le_pow_left₀ (Q.directedProjectionGap_nonneg R) hgap_le 2
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have hcos_sq : Real.cos (directedMaxPrincipalAngle Q R) ^ 2 =
        1 - (Q.directedProjectionGap R) ^ 2 := by
      rw [cos_directedMaxPrincipalAngle, Real.sq_sqrt]
      nlinarith [Q.directedProjectionGap_nonneg R, Q.directedProjectionGap_le_one R]
    linarith

end Remark35

/-! ### Brown's Triangle Inequality (`\label{trian}`, eq. (3.9), and `\label{tQbound}`) -/

section TriangleInequality

variable (Q S R : Submodule 𝕜 E)
  [Q.HasOrthogonalProjection] [S.HasOrthogonalProjection] [R.HasOrthogonalProjection]

/-- **Triangle inequality for the relative maximal angle**:
`φ(Q, R) ≤ φ(Q, S) + φ(S, R)`. -/
theorem directedMaxPrincipalAngle_triangle :
    directedMaxPrincipalAngle Q R ≤
      directedMaxPrincipalAngle Q S + directedMaxPrincipalAngle S R := by
  set α := directedMaxPrincipalAngle Q S
  set β := directedMaxPrincipalAngle S R
  have hα0 : 0 ≤ α := directedMaxPrincipalAngle_nonneg Q S
  have hα1 : α ≤ Real.pi / 2 := directedMaxPrincipalAngle_le_pi_div_two Q S
  have hβ0 : 0 ≤ β := directedMaxPrincipalAngle_nonneg S R
  have hβ1 : β ≤ Real.pi / 2 := directedMaxPrincipalAngle_le_pi_div_two S R
  rcases le_or_gt (Real.pi / 2) (α + β) with hpi | hlt
  · exact (directedMaxPrincipalAngle_le_pi_div_two Q R).trans hpi
  · rw [directedMaxPrincipalAngle_def]
    have hmem_gap : Q.directedProjectionGap R ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Q.directedProjectionGap_nonneg R], Q.directedProjectionGap_le_one R⟩
    have hmem_ang : α + β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hlt.le⟩
    rw [Real.arcsin_le_iff_le_sin hmem_gap hmem_ang]
    have hsin_nonneg : 0 ≤ Real.sin (α + β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    refine (directedProjectionGap_le_iff Q R hsin_nonneg).2 fun u huQ ↦ ?_
    set y := Rᗮ.starProjection u
    rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
    · have hu_zero : u = 0 := norm_eq_zero.1 hu0.symm
      simp [y, hu_zero]
    rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
    · rw [← hy0]; positivity
    have hy_idem : Rᗮ.starProjection y = y :=
      starProjection_eq_self_iff.2 (Rᗮ.starProjection_apply_mem u)
    -- Decompose `⟪u, y⟫` along `S` and `Sᗮ`.
    have hinner_uy : ⟪u, y⟫_𝕜 =
        ⟪S.starProjection u, S.starProjection y⟫_𝕜 +
          ⟪Sᗮ.starProjection u, Sᗮ.starProjection y⟫_𝕜 := by
      conv_lhs => rw [← S.starProjection_add_starProjection_orthogonal u]
      rw [inner_add_left,
        ← S.inner_starProjection_left_eq_right (S.starProjection u) y,
        S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem u),
        ← Sᗮ.inner_starProjection_left_eq_right (Sᗮ.starProjection u) y,
        Sᗮ.starProjection_eq_self_iff.2 (Sᗮ.starProjection_apply_mem u)]
    have hy_sq_eq : ‖y‖ * ‖y‖ = RCLike.re ⟪u, y⟫_𝕜 := by
      have h1 : ⟪y, y⟫_𝕜 = ⟪u, y⟫_𝕜 := by
        calc ⟪y, y⟫_𝕜 = ⟪Rᗮ.starProjection u, y⟫_𝕜 := rfl
          _ = ⟪u, Rᗮ.starProjection y⟫_𝕜 := Rᗮ.inner_starProjection_left_eq_right u y
          _ = ⟪u, y⟫_𝕜 := by rw [hy_idem]
      rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), h1]
    have hy_sq_le : ‖y‖ * ‖y‖ ≤
        ‖S.starProjection u‖ * ‖S.starProjection y‖ +
          ‖Sᗮ.starProjection u‖ * ‖Sᗮ.starProjection y‖ := by
      rw [hy_sq_eq, hinner_uy, map_add]
      exact add_le_add (re_inner_le_norm _ _) (re_inner_le_norm _ _)
    -- Introduce `θ₁ = arcsin (‖Sᗮ u‖ / ‖u‖) ≤ α` and `θ₂ = arcsin (‖S y‖ / ‖y‖) ≤ β`.
    set r₁ := ‖Sᗮ.starProjection u‖ / ‖u‖
    set r₂ := ‖S.starProjection y‖ / ‖y‖
    have hr₁_nonneg : 0 ≤ r₁ := by positivity
    have hr₁_le_sin : r₁ ≤ Real.sin α := by
      rw [div_le_iff₀ hu_pos, sin_directedMaxPrincipalAngle, ← directedProjectionGap_def]
      exact (directedProjectionGap_le_iff Q S (Q.directedProjectionGap_nonneg S)).1 le_rfl u huQ
    have hr₁_le_one : r₁ ≤ 1 := hr₁_le_sin.trans (Real.sin_le_one α)
    have hr₂_nonneg : 0 ≤ r₂ := by positivity
    have hr₂_le_sin : r₂ ≤ Real.sin β := by
      rw [div_le_iff₀ hy_pos, sin_directedMaxPrincipalAngle,
        ← norm_starProjection_comp_starProjection_comm S Rᗮ]
      have hSy : S.starProjection y = (S.starProjection ∘L Rᗮ.starProjection) y := by
        rw [comp_apply, hy_idem]
      rw [hSy]
      exact (S.starProjection ∘L Rᗮ.starProjection).le_opNorm y
    have hr₂_le_one : r₂ ≤ 1 := hr₂_le_sin.trans (Real.sin_le_one β)
    set θ₁ := Real.arcsin r₁
    set θ₂ := Real.arcsin r₂
    have hθ₁_nonneg : 0 ≤ θ₁ := Real.arcsin_nonneg.2 hr₁_nonneg
    have hθ₂_nonneg : 0 ≤ θ₂ := Real.arcsin_nonneg.2 hr₂_nonneg
    have hθ₁_le : θ₁ ≤ α := by
      rw [← Real.arcsin_sin (by linarith) hα1]
      exact Real.arcsin_le_arcsin hr₁_le_sin
    have hθ₂_le : θ₂ ≤ β := by
      rw [← Real.arcsin_sin (by linarith) hβ1]
      exact Real.arcsin_le_arcsin hr₂_le_sin
    have hsin_θ₁ : ‖Sᗮ.starProjection u‖ = Real.sin θ₁ * ‖u‖ := by
      rw [Real.sin_arcsin (by linarith) hr₁_le_one, div_mul_cancel₀ _ hu_pos.ne']
    have hcos_θ₁ : ‖S.starProjection u‖ = Real.cos θ₁ * ‖u‖ := by
      have hpyth := norm_sq_eq_add_norm_sq_starProjection u S
      have hsq : ‖S.starProjection u‖ ^ 2 = (Real.cos θ₁ * ‖u‖) ^ 2 := by
        rw [Real.cos_arcsin, mul_pow, Real.sq_sqrt (by nlinarith), sub_mul, one_mul,
          div_pow, div_mul_cancel₀ _ (pow_pos hu_pos 2).ne']
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.cos_arcsin_nonneg r₁) hu_pos.le)).1 hsq
    have hsin_θ₂ : ‖S.starProjection y‖ = Real.sin θ₂ * ‖y‖ := by
      rw [Real.sin_arcsin (by linarith) hr₂_le_one, div_mul_cancel₀ _ hy_pos.ne']
    have hcos_θ₂ : ‖Sᗮ.starProjection y‖ = Real.cos θ₂ * ‖y‖ := by
      have hpyth := norm_sq_eq_add_norm_sq_starProjection y S
      have hsq : ‖Sᗮ.starProjection y‖ ^ 2 = (Real.cos θ₂ * ‖y‖) ^ 2 := by
        rw [Real.cos_arcsin, mul_pow, Real.sq_sqrt (by nlinarith), sub_mul, one_mul,
          div_pow, div_mul_cancel₀ _ (pow_pos hy_pos 2).ne']
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.cos_arcsin_nonneg r₂) hy_pos.le)).1 hsq
    have hsin_mono : Real.sin (θ₁ + θ₂) ≤ Real.sin (α + β) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], (add_le_add hθ₁_le hθ₂_le).trans hlt.le⟩
        hmem_ang (add_le_add hθ₁_le hθ₂_le)
    have hkey : ‖y‖ * ‖y‖ ≤ Real.sin (α + β) * ‖u‖ * ‖y‖ :=
      calc ‖y‖ * ‖y‖
          ≤ (Real.cos θ₁ * ‖u‖) * (Real.sin θ₂ * ‖y‖) +
              (Real.sin θ₁ * ‖u‖) * (Real.cos θ₂ * ‖y‖) := by
            rw [← hcos_θ₁, ← hsin_θ₂, ← hsin_θ₁, ← hcos_θ₂]
            exact hy_sq_le
        _ = Real.sin (θ₁ + θ₂) * ‖u‖ * ‖y‖ := by rw [Real.sin_add]; ring
        _ ≤ Real.sin (α + β) * ‖u‖ * ‖y‖ := by gcongr
    exact le_of_mul_le_mul_right hkey hy_pos

/-- **Brown's triangle inequality for the maximal angle** (`\label{trian}`, eq. (3.9)):
`ϑ(Q, R) ≤ ϑ(Q, S) + ϑ(S, R)`. -/
theorem maxPrincipalAngle_triangle :
    Q.maxPrincipalAngle R ≤ Q.maxPrincipalAngle S + S.maxPrincipalAngle R := by
  rw [maxPrincipalAngle_eq_max_directedMaxPrincipalAngle Q R]
  refine max_le ?_ ?_
  · calc directedMaxPrincipalAngle Q R
        ≤ directedMaxPrincipalAngle Q S + directedMaxPrincipalAngle S R :=
          directedMaxPrincipalAngle_triangle Q S R
      _ ≤ Q.maxPrincipalAngle S + S.maxPrincipalAngle R :=
          add_le_add (directedMaxPrincipalAngle_le_maxPrincipalAngle Q S)
            (directedMaxPrincipalAngle_le_maxPrincipalAngle S R)
  · calc directedMaxPrincipalAngle R Q
        ≤ directedMaxPrincipalAngle R S + directedMaxPrincipalAngle S Q :=
          directedMaxPrincipalAngle_triangle R S Q
      _ ≤ R.maxPrincipalAngle S + S.maxPrincipalAngle Q :=
          add_le_add (directedMaxPrincipalAngle_le_maxPrincipalAngle R S)
            (directedMaxPrincipalAngle_le_maxPrincipalAngle S Q)
      _ = Q.maxPrincipalAngle S + S.maxPrincipalAngle R := by
          rw [maxPrincipalAngle_comm R S, maxPrincipalAngle_comm S Q, add_comm]

/-- **Finite-chain triangle inequality for the maximal angle** (`\label{tQbound}`, eq. (3.18)):
for any sequence of subspaces `P : ℕ → Submodule 𝕜 E` admitting orthogonal projections,
`ϑ(P_0, P_n) ≤ ∑_{j=0}^{n-1} ϑ(P_j, P_{j+1})`. -/
theorem maxPrincipalAngle_le_sum_range (P : ℕ → Submodule 𝕜 E)
    [∀ k, (P k).HasOrthogonalProjection] (n : ℕ) :
    (P 0).maxPrincipalAngle (P n) ≤
      ∑ j ∈ Finset.range n, (P j).maxPrincipalAngle (P (j + 1)) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (P 0).maxPrincipalAngle (P (k + 1))
        ≤ (P 0).maxPrincipalAngle (P k) + (P k).maxPrincipalAngle (P (k + 1)) :=
          maxPrincipalAngle_triangle (P 0) (P k) (P (k + 1))
      _ ≤ (∑ j ∈ Finset.range k, (P j).maxPrincipalAngle (P (j + 1))) +
            (P k).maxPrincipalAngle (P (k + 1)) :=
          add_le_add ih le_rfl

end TriangleInequality

end Papers.arxiv_2111_05677

end
