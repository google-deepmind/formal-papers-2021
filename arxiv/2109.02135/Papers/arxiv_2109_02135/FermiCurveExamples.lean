module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02135.FermiCurveDefs
public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import PaperLib.Geometry.Euclidean.SignedDistance.PlanarCurve

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Support-Parametrized Convex Fermi Curves and the `D₃`-Symmetric Tripod Witness

This module constructs an adapter from `Geometry.SupportConvexCurve` to
`Papers.arxiv_2109_02135.FermiCurve` and instantiates the `D₃`-symmetric quasi-symmetric Fermi
curve depicted in Figure 1 (`tripod2a.pdf`) of Zhituo Wang, *"On the sector counting lemma"*
(`arXiv:2109.02135v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02135.supportCurveToFermiCurve` (and `*_carrier`, `mem_*`, `*_length`,
  `*_isCr_two`, `*_isCr_of_contDiff`, `*_unitTangent_point`, `*_inwardNormal_point`,
  `*_isStrictlyConvex`, `*_antipodal_point`, `*_iteratedDeriv_two_localGraph_point`,
  `*_isQuasiSymmetric_of_dihedralThree`): embeds any `C³` `Geometry.SupportConvexCurve` as a
  `FermiCurve`.
* `Papers.arxiv_2109_02135.tripodSupportCurve`, `tripodSupportCurve_h`,
  `tripodFermiCurve`, `tripodFermiCurve_carrier`, `mem_tripodFermiCurve`, `tripodFermiCurve_isCr`,
  `tripodFermiCurve_isStrictlyConvex`, `tripodFermiCurve_isQuasiSymmetric`,
  `exists_pos_mem_tripodFermiCurve_yAxis`: smooth `D₃`-symmetric strictly convex tripod curve
  with `h(ψ) = 1 + (1 / 16) cos (3ψ)` and symmetric `y`-axis witnesses.

## Source correspondence

* `LMPrevised1.tex`, Section 2.1, Definition `\label{fs4}` and
  Figure 1 (`\label{tripod}`, `tripod2a.pdf`, lines 304–314).
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function Geometry Metric Set Topology EuclideanGeometry
open scoped Real InnerProductSpace ContDiff

/-! ### Section 1: Support-Parametrized Convex Curves as Fermi Curves -/

private theorem contDiff_unitOuterNormal {n : WithTop ℕ∞} :
    ContDiff ℝ n Geometry.unitOuterNormal := by
  rw [show Geometry.unitOuterNormal = fun ψ ↦ WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ] from
    funext Geometry.unitOuterNormal_def, contDiff_piLp]
  intro i; fin_cases i <;>
    simpa using (by first | exact Real.contDiff_cos | exact Real.contDiff_sin)

private theorem contDiff_unitTangent {n : WithTop ℕ∞} :
    ContDiff ℝ n Geometry.unitTangent := by
  rw [show Geometry.unitTangent = fun ψ ↦ WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ] from
    funext Geometry.unitTangent_def, contDiff_piLp]
  intro i; fin_cases i <;>
    simpa using (by first | exact Real.contDiff_sin.neg | exact Real.contDiff_cos)

private theorem contDiff_deriv_h {γ : Geometry.SupportConvexCurve} {r : ℕ}
    (hcd : ContDiff ℝ (r + 2 : ℕ) γ.h) : ContDiff ℝ (r + 1 : ℕ) (deriv γ.h) :=
  (show ContDiff ℝ (((r + 1 : ℕ) : WithTop ℕ∞) + 1) γ.h by
    rw [show (((r + 1 : ℕ) : WithTop ℕ∞) + 1) = (r + 2 : ℕ) by norm_cast]; exact hcd).deriv'

private theorem contDiff_point_of_contDiff {γ : Geometry.SupportConvexCurve} {r : ℕ}
    (hcd : ContDiff ℝ (r + 2 : ℕ) γ.h) : ContDiff ℝ (r + 1 : ℕ) γ.point := by
  rw [γ.point_def]
  exact ((hcd.of_le (by norm_cast; omega)).smul contDiff_unitOuterNormal).add
    ((contDiff_deriv_h hcd).smul contDiff_unitTangent)

private theorem radiusOfCurvature_pos' (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    0 < γ.radiusOfCurvature ψ := by
  rw [γ.radiusOfCurvature_apply]; exact γ.radiusOfCurvature_pos ψ

private theorem deriv_point_ne_zero (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    deriv γ.point ψ ≠ 0 := by
  rw [γ.deriv_point ψ]
  exact smul_ne_zero (radiusOfCurvature_pos' γ ψ).ne' fun h ↦ by
    have h1 := Geometry.norm_unitTangent ψ; rw [h, norm_zero] at h1; norm_num at h1

private theorem continuous_radiusOfCurvature (γ : Geometry.SupportConvexCurve) :
    Continuous γ.radiusOfCurvature := by
  rw [γ.radiusOfCurvature_def]; exact γ.continuous_h.add γ.continuous_deriv_deriv_h

private theorem continuous_deriv_point (γ : Geometry.SupportConvexCurve) :
    Continuous (deriv γ.point) := by
  rw [show deriv γ.point = fun ψ ↦ γ.radiusOfCurvature ψ • Geometry.unitTangent ψ from
    funext γ.deriv_point]
  exact (continuous_radiusOfCurvature γ).smul (contDiff_unitTangent (n := 0)).continuous

private theorem planarCurveSpeed_point (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    planarCurveSpeed γ.point ψ = γ.radiusOfCurvature ψ := by
  rw [planarCurveSpeed_def, γ.norm_deriv_point]

private theorem planarCurveTangent_point (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    planarCurveTangent γ.point ψ = Geometry.unitTangent ψ := by
  rw [planarCurveTangent_def, planarCurveSpeed_point, γ.deriv_point, smul_smul,
    inv_mul_cancel₀ (radiusOfCurvature_pos' γ ψ).ne', one_smul]

private theorem planarOutward90_unitTangent (ψ : ℝ) :
    planarOutward90 (Geometry.unitTangent ψ) = Geometry.unitOuterNormal ψ := by
  ext i; fin_cases i <;>
    simp [planarOutward90_def, Geometry.unitTangent_def, Geometry.unitOuterNormal_def]

private theorem rot90_unitTangent (ψ : ℝ) :
    rot90 (Geometry.unitTangent ψ) = -Geometry.unitOuterNormal ψ := by
  ext i; fin_cases i <;>
    simp [Geometry.unitTangent_def, Geometry.unitOuterNormal_def, rot90_apply_zero, rot90_apply_one]

private theorem planarCurveNormal_point (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    planarCurveNormal γ.point ψ = Geometry.unitOuterNormal ψ := by
  rw [planarCurveNormal_def, planarCurveTangent_point, planarOutward90_unitTangent]

private theorem planarCurveCurv_point (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    planarCurveCurv γ.point ψ = γ.curvature ψ := by
  have hN : planarCurveNormal γ.point = Geometry.unitOuterNormal :=
    funext (planarCurveNormal_point γ)
  rw [planarCurveCurv_def, planarCurveSpeed_point, hN,
    (Geometry.hasDerivAt_unitOuterNormal ψ).deriv, planarCurveTangent_point,
    real_inner_self_eq_norm_sq, Geometry.norm_unitTangent, one_pow, mul_one, γ.curvature_apply]

private noncomputable def supportTubeRadius (γ : Geometry.SupportConvexCurve) : ℝ :=
  sInf (γ.radiusOfCurvature '' Icc 0 (2 * Real.pi)) / 2

private theorem supportTubeRadius_pos (γ : Geometry.SupportConvexCurve) :
    0 < supportTubeRadius γ := by
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, left_mem_Icc.mpr (by positivity)⟩
  obtain ⟨ψ₀, hψ₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_radiusOfCurvature γ).continuousOn
  have hsInf : sInf (γ.radiusOfCurvature '' Icc 0 (2 * Real.pi)) = γ.radiusOfCurvature ψ₀ :=
    le_antisymm
      (csInf_le ⟨γ.radiusOfCurvature ψ₀, fun _ ⟨_, h, e⟩ ↦ e ▸ hmin h⟩ ⟨ψ₀, hψ₀, rfl⟩)
      (le_csInf (hne.image _) fun _ ⟨_, h, e⟩ ↦ e ▸ hmin h)
  rw [supportTubeRadius, hsInf]; exact half_pos (radiusOfCurvature_pos' γ ψ₀)

private theorem two_mul_supportTubeRadius_le_radiusOfCurvature (γ : Geometry.SupportConvexCurve)
    (ψ : ℝ) : 2 * supportTubeRadius γ ≤ γ.radiusOfCurvature ψ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ψ / (2 * Real.pi)⌋
  have hs_mem : ψ - (k : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
    ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (ψ / (2 * Real.pi)))],
     by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))]⟩
  have hper : γ.radiusOfCurvature ψ = γ.radiusOfCurvature (ψ - (k : ℝ) * (2 * Real.pi)) := by
    conv_lhs => rw [show ψ = (ψ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) by ring]
    exact γ.periodic_radiusOfCurvature.int_mul k _
  rw [hper, supportTubeRadius, mul_div_cancel₀ _ two_ne_zero]
  exact csInf_le ⟨0, fun _ ⟨t, _, e⟩ ↦ e ▸ (radiusOfCurvature_pos' γ t).le⟩ ⟨_, hs_mem, rfl⟩

private theorem supportTubeRadius_mul_abs_curv_lt_one (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    supportTubeRadius γ * |planarCurveCurv γ.point ψ| < 1 := by
  have hpos := radiusOfCurvature_pos' γ ψ
  have hrad := two_mul_supportTubeRadius_le_radiusOfCurvature γ ψ
  rw [planarCurveCurv_point, γ.curvature_apply, abs_of_pos (inv_pos.mpr hpos)]
  have hle : supportTubeRadius γ * (γ.radiusOfCurvature ψ)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ hpos]; linarith
  linarith

private theorem planarTubeMap_point_inj (γ : Geometry.SupportConvexCurve) :
    ∀ a₁ b₁ a₂ b₂, |b₁| < supportTubeRadius γ → |b₂| < supportTubeRadius γ →
      planarTubeMap γ.point a₁ b₁ = planarTubeMap γ.point a₂ b₂ →
      ∃ k : ℤ, a₁ = a₂ + (k : ℝ) * (2 * Real.pi) := by
  intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
  let R := supportTubeRadius γ
  have hR : 0 < R := supportTubeRadius_pos γ
  have hd_sub : deriv (fun ψ ↦ γ.h ψ - R) = deriv γ.h := funext fun ψ ↦
    ((γ.contDiff_h.of_le (by norm_num)).differentiable one_ne_zero ψ).hasDerivAt.sub_const
      R |>.deriv
  let γt : Geometry.SupportConvexCurve :=
    { h := fun ψ ↦ γ.h ψ - R
      contDiff_h := γ.contDiff_h.sub contDiff_const
      periodic_h := fun ψ ↦ by simp [γ.periodic_h ψ]
      radiusOfCurvature_pos := fun ψ ↦ by
        rw [hd_sub]
        have hrad := two_mul_supportTubeRadius_le_radiusOfCurvature γ ψ
        rw [γ.radiusOfCurvature_apply] at hrad; linarith }
  have htube (a b : ℝ) :
      planarTubeMap γ.point a b = γt.point a + (b + R) • Geometry.unitOuterNormal a := by
    rw [planarTubeMap_def, planarCurveNormal_point, γt.point_apply, γ.point_apply, hd_sub]
    dsimp only [γt]; module
  have hdiff : γt.point a₁ - γt.point a₂ =
      (b₂ + R) • Geometry.unitOuterNormal a₂ - (b₁ + R) • Geometry.unitOuterNormal a₁ := by
    have h1 := heq; rw [htube a₁ b₁, htube a₂ b₂] at h1
    exact sub_eq_iff_eq_add.mpr (by rw [sub_add_eq_add_sub, add_comm ((b₂ + R) • _), ← h1]; abel)
  by_contra hnot
  have hnot' : ¬ ∃ k : ℤ, a₂ = a₁ + (k : ℝ) * (2 * Real.pi) := fun ⟨k, hk⟩ ↦
    hnot ⟨-k, by push_cast; linarith⟩
  have hdiag (α : ℝ) : ⟪γt.point α, Geometry.unitOuterNormal α⟫_ℝ = γt.h α := by
    simpa using γt.inner_point_unitOuterNormal α α
  have hlhs : 0 < ⟪γt.point a₁ - γt.point a₂,
      Geometry.unitOuterNormal a₁ - Geometry.unitOuterNormal a₂⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hdiag a₁, hdiag a₂]
    linarith [γt.inner_point_unitOuterNormal_lt hnot', γt.inner_point_unitOuterNormal_lt hnot]
  have hrhs : ⟪γt.point a₁ - γt.point a₂,
      Geometry.unitOuterNormal a₁ - Geometry.unitOuterNormal a₂⟫_ℝ ≤ 0 := by
    simp only [hdiff, inner_sub_left, inner_sub_right, real_inner_smul_left,
      Geometry.inner_unitOuterNormal_unitOuterNormal, sub_self, Real.cos_zero]
    rw [show Real.cos (a₂ - a₁) = Real.cos (a₁ - a₂) by rw [← Real.cos_neg (a₂ - a₁), neg_sub]]
    nlinarith [(abs_lt.mp hb₁).1, (abs_lt.mp hb₂).1, Real.cos_le_one (a₁ - a₂)]
  linarith

private theorem contDiff_curveInvArcLength_of_contDiff {γ : Geometry.SupportConvexCurve} {r : ℕ}
    (hcd : ContDiff ℝ (r + 2 : ℕ) γ.h) :
    ContDiff ℝ (r + 1 : ℕ) (curveInvArcLength γ.point) := by
  have h2' : ContDiff ℝ ((r : WithTop ℕ∞) + 1) (deriv γ.h) := by
    rw [show ((r : WithTop ℕ∞) + 1) = (r + 1 : ℕ) by norm_cast]; exact contDiff_deriv_h hcd
  have hrad_cd : ContDiff ℝ (r : WithTop ℕ∞) γ.radiusOfCurvature := by
    rw [γ.radiusOfCurvature_def]; exact (hcd.of_le (by norm_cast; omega)).add h2'.deriv'
  have hcont := continuous_deriv_point γ
  have hreg := deriv_point_ne_zero γ
  have hcum_cd : ContDiff ℝ (r + 1 : ℕ) (curveCumArcLength γ.point) := by
    rw [show (r + 1 : ℕ) = ((r : ℕ) : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun θ ↦ (hasDerivAt_curveCumArcLength hcont θ).differentiableAt,
      fun h ↦ absurd h (WithTop.coe_ne_top), ?_⟩
    rw [show deriv (curveCumArcLength γ.point) = γ.radiusOfCurvature from
      funext fun θ ↦ (deriv_curveCumArcLength hcont θ).trans (planarCurveSpeed_point γ θ)]
    exact hrad_cd
  rw [contDiff_iff_contDiffAt]; intro s
  set θ := curveInvArcLength γ.point s
  have hcum_inv : curveCumArcLength γ.point θ = s :=
    curveCumArcLength_inv (by positivity) γ.periodic_point hcont hreg s
  have hstrict : HasStrictDerivAt (curveCumArcLength γ.point) (γ.radiusOfCurvature θ) θ := by
    simpa [planarCurveSpeed_point] using hasStrictDerivAt_curveCumArcLength hcont θ
  have hfd := (hstrict.hasStrictFDerivAt_equiv (radiusOfCurvature_pos' γ θ).ne').hasFDerivAt
  have hn : ((r + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
  have hca : ContDiffAt ℝ (r + 1 : ℕ) (curveCumArcLength γ.point) θ := hcum_cd.contDiffAt
  exact (by simpa [hcum_inv] using hca.to_localInverse hfd hn :
    ContDiffAt ℝ (r + 1 : ℕ) (hca.localInverse hfd hn) s).congr_of_eventuallyEq (by
      rw [← hcum_inv]
      exact (hca.hasStrictFDerivAt hfd hn).localInverse_unique
        (Eventually.of_forall (curveInvArcLength_cum hcont hreg)))

private theorem contDiff_param_of_contDiff {γ : Geometry.SupportConvexCurve} {r : ℕ}
    (hcd : ContDiff ℝ (r + 2 : ℕ) γ.h) :
    ContDiff ℝ (r + 1 : ℕ) (fun s ↦ γ.point (curveInvArcLength γ.point s)) :=
  (contDiff_point_of_contDiff hcd).comp (contDiff_curveInvArcLength_of_contDiff hcd)

private theorem hasDerivAt_supportParam (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    HasDerivAt (fun t ↦ γ.point (curveInvArcLength γ.point t))
      (Geometry.unitTangent (curveInvArcLength γ.point s)) s := by
  set θ := curveInvArcLength γ.point s
  have h1 := hasDerivAt_curveInvArcLength (by positivity) γ.periodic_point
    (continuous_deriv_point γ) (deriv_point_ne_zero γ) s
  refine ((γ.hasDerivAt_point θ).scomp s h1).congr_deriv ?_
  dsimp only [θ]
  rw [planarCurveSpeed_point, smul_smul, inv_mul_cancel₀ (radiusOfCurvature_pos' γ _).ne', one_smul]

/-- Embeds any `C³` support-parametrized strictly convex planar curve
`γ : Geometry.SupportConvexCurve` as an oriented `FermiCurve`. -/
noncomputable def supportCurveToFermiCurve (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) : FermiCurve where
  carrier := Set.range γ.point
  dispersion := planarCurveSignedDist γ.point (supportTubeRadius γ)
  nbhd := planarOpenTube γ.point (supportTubeRadius γ)
  isOpen_nbhd := isOpen_planarOpenTube (contDiff_point_of_contDiff (r := 1) hcd)
    (deriv_point_ne_zero γ) (supportTubeRadius_mul_abs_curv_lt_one γ)
  carrier_subset_nbhd := by
    rintro _ ⟨ψ, rfl⟩; exact curve_mem_planarOpenTube (supportTubeRadius_pos γ) ψ
  carrier_eq_zeroSet := by
    ext k; simp only [mem_inter_iff, mem_ofPred_eq, mem_range]; constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨curve_mem_planarOpenTube (supportTubeRadius_pos γ) ψ,
        planarCurveSignedDist_curve γ.periodic_point (deriv_point_ne_zero γ)
          (planarTubeMap_point_inj γ) (supportTubeRadius_pos γ) ψ⟩
    · rintro ⟨hk, h0⟩; obtain ⟨_, hk_eq⟩ := planarCurveTubeCoords_spec hk
      exact ⟨planarCurveAngleProj γ.point (supportTubeRadius γ) k,
        by rw [← planarTubeMap_zero γ.point, ← h0, ← hk_eq]⟩
  contDiffOn_dispersion := (contDiffOn_two_planarCurveSignedDist γ.periodic_point
    (deriv_point_ne_zero γ) (supportTubeRadius_mul_abs_curv_lt_one γ)
    (planarTubeMap_point_inj γ) (contDiff_point_of_contDiff (r := 1) hcd)).of_le (by norm_num)
  regular_dispersion := by
    rintro _ ⟨ψ, rfl⟩ hf0
    have hgrad := hasGradientAt_planarCurveSignedDist γ.periodic_point (deriv_point_ne_zero γ)
      (supportTubeRadius_mul_abs_curv_lt_one γ) (planarTubeMap_point_inj γ)
      (contDiff_point_of_contDiff (r := 1) hcd) (θ := ψ) (h := 0)
      (by simpa using supportTubeRadius_pos γ)
    rw [planarTubeMap_zero, hasGradientAt_iff_hasFDerivAt] at hgrad
    have hf1 := DFunLike.congr_fun hgrad.fderiv (planarCurveNormal γ.point ψ)
    rw [hf0] at hf1
    simp only [zero_apply, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq,
      norm_planarCurveNormal (deriv_point_ne_zero γ ψ), one_pow] at hf1
    norm_num at hf1
  length := curvePerimeter γ.point (2 * Real.pi)
  length_pos := curvePerimeter_pos (by positivity) (continuous_deriv_point γ)
    (deriv_point_ne_zero γ)
  param s := γ.point (curveInvArcLength γ.point s)
  contDiff_param := (contDiff_param_of_contDiff (r := 1) hcd).of_le (by norm_num)
  periodic_param s := by
    dsimp only
    rw [curveInvArcLength_add_perimeter (by positivity) γ.periodic_point
      (continuous_deriv_point γ) (deriv_point_ne_zero γ), γ.periodic_point]
  unit_speed s := by rw [(hasDerivAt_supportParam γ s).deriv, Geometry.norm_unitTangent]
  injOn_Ico := by
    have hcont := continuous_deriv_point γ; have hreg := deriv_point_ne_zero γ
    have hmono := strictMono_curveCumArcLength hcont hreg
    have hc_inv : ∀ x, curveCumArcLength γ.point (curveInvArcLength γ.point x) = x :=
      curveCumArcLength_inv (by positivity) γ.periodic_point hcont hreg
    have h0 : curveInvArcLength γ.point 0 = 0 := by
      simpa [curveCumArcLength_zero] using curveInvArcLength_cum hcont hreg 0
    have hL : curveInvArcLength γ.point (curvePerimeter γ.point (2 * Real.pi)) = 2 * Real.pi :=
      (curvePerimeter_def _ _).symm ▸ curveInvArcLength_cum hcont hreg (2 * Real.pi)
    intro s₁ hs₁ s₂ hs₂ heq
    have hθeq := γ.point_injOn
      ⟨h0 ▸ hmono.le_iff_le.mp (by simpa [hc_inv] using hs₁.1),
       hL ▸ hmono.lt_iff_lt.mp (by simpa [hc_inv] using hs₁.2)⟩
      ⟨h0 ▸ hmono.le_iff_le.mp (by simpa [hc_inv] using hs₂.1),
       hL ▸ hmono.lt_iff_lt.mp (by simpa [hc_inv] using hs₂.2)⟩ heq
    have hc := congrArg (curveCumArcLength γ.point) hθeq; rwa [hc_inv, hc_inv] at hc
  range_param := by
    ext k; simp only [mem_range]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨_, hs⟩, fun ⟨ψ, hψ⟩ ↦ ⟨curveCumArcLength γ.point ψ, ?_⟩⟩
    rwa [curveInvArcLength_cum (continuous_deriv_point γ) (deriv_point_ne_zero γ)]

@[simp]
theorem supportCurveToFermiCurve_carrier (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) :
    ((supportCurveToFermiCurve γ hcd : FermiCurve) : Set Plane) = Set.range γ.point := by rfl

@[simp]
theorem mem_supportCurveToFermiCurve (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) {k : Plane} :
    k ∈ supportCurveToFermiCurve γ hcd ↔ k ∈ Set.range γ.point := by rfl

@[simp]
theorem supportCurveToFermiCurve_length (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) :
    (supportCurveToFermiCurve γ hcd).length = curvePerimeter γ.point (2 * Real.pi) := by rfl

/-- `supportCurveToFermiCurve γ hcd` is `C²` whenever `γ.h` is `C³`. -/
theorem supportCurveToFermiCurve_isCr_two (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) : (supportCurveToFermiCurve γ hcd).IsCr 2 := by
  rw [FermiCurve.isCr_iff]
  exact ⟨by norm_num, contDiffOn_two_planarCurveSignedDist γ.periodic_point
    (deriv_point_ne_zero γ) (supportTubeRadius_mul_abs_curv_lt_one γ) (planarTubeMap_point_inj γ)
    (contDiff_point_of_contDiff (r := 1) hcd), contDiff_param_of_contDiff (r := 1) hcd⟩

/-- `supportCurveToFermiCurve γ hcd` is `C^r` (`r ≥ 1`) whenever `γ.h` is `C^{r+2}`. -/
theorem supportCurveToFermiCurve_isCr_of_contDiff (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) {r : ℕ} (hr : 1 ≤ r) (hcdr : ContDiff ℝ (r + 2 : ℕ) γ.h) :
    (supportCurveToFermiCurve γ hcd).IsCr r := by
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by norm_cast; omega
  have hpt : ContDiff ℝ ((r : WithTop ℕ∞) + 1) γ.point := by
    simpa [Nat.cast_add] using contDiff_point_of_contDiff hcdr
  rw [FermiCurve.isCr_iff]
  exact ⟨hr, contDiffOn_planarCurveSignedDist γ.periodic_point (deriv_point_ne_zero γ)
    (supportTubeRadius_mul_abs_curv_lt_one γ) (planarTubeMap_point_inj γ) hr0 hpt,
    (contDiff_param_of_contDiff hcdr).of_le (by norm_cast; omega)⟩

/-- The unit tangent vector of `supportCurveToFermiCurve γ hcd` at `γ.point ψ` is
`Geometry.unitTangent ψ`. -/
theorem supportCurveToFermiCurve_unitTangent_point (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) (ψ : ℝ) :
    (supportCurveToFermiCurve γ hcd).unitTangent (γ.point ψ) = Geometry.unitTangent ψ := by
  set F := supportCurveToFermiCurve γ hcd; set s := curveCumArcLength γ.point ψ
  have hθ : curveInvArcLength γ.point s = ψ :=
    curveInvArcLength_cum (continuous_deriv_point γ) (deriv_point_ne_zero γ) ψ
  have hps : F.param s = γ.point ψ := by change γ.point (curveInvArcLength γ.point s) = _; rw [hθ]
  rw [← hps, F.unitTangent_param]
  change deriv (fun t ↦ γ.point (curveInvArcLength γ.point t)) s = _
  rw [(hasDerivAt_supportParam γ s).deriv, hθ]

/-- The inward unit normal of `supportCurveToFermiCurve γ hcd` at `γ.point ψ` is
`-Geometry.unitOuterNormal ψ`. -/
theorem supportCurveToFermiCurve_inwardNormal_point (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) (ψ : ℝ) :
    (supportCurveToFermiCurve γ hcd).inwardNormal (γ.point ψ) = -Geometry.unitOuterNormal ψ := by
  rw [FermiCurve.inwardNormal_apply, supportCurveToFermiCurve_unitTangent_point, rot90_unitTangent]

/-- Every `C³` support-parametrized strictly convex curve is strictly convex as a `FermiCurve`. -/
theorem supportCurveToFermiCurve_isStrictlyConvex (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) : (supportCurveToFermiCurve γ hcd).IsStrictlyConvex := by
  set F := supportCurveToFermiCurve γ hcd
  rw [FermiCurve.isStrictlyConvex_iff]
  refine ⟨supportCurveToFermiCurve_isCr_two γ hcd, ⟨γ.minCurvature, γ.minCurvature_pos, ?_⟩, ?_⟩
  · intro s; set θ := curveInvArcLength γ.point s
    have hd_eq : deriv F.param = fun t ↦ Geometry.unitTangent (curveInvArcLength γ.point t) :=
      funext fun t ↦ (hasDerivAt_supportParam γ t).deriv
    have h1 := hasDerivAt_curveInvArcLength (by positivity) γ.periodic_point
      (continuous_deriv_point γ) (deriv_point_ne_zero γ) s
    have hd2 : HasDerivAt (deriv F.param)
        ((γ.radiusOfCurvature θ)⁻¹ • (-Geometry.unitOuterNormal θ)) s := by
      rw [hd_eq]
      refine ((Geometry.hasDerivAt_unitTangent θ).scomp s h1).congr_deriv ?_
      change (planarCurveSpeed γ.point θ)⁻¹ • (-Geometry.unitOuterNormal θ) = _
      rw [planarCurveSpeed_point]
    have hN : planarUnitNormal F.param s = -Geometry.unitOuterNormal θ := by
      rw [planarUnitNormal_def, planarUnitTangent_of_norm_deriv_eq_one (F.unit_speed s), hd_eq]
      exact rot90_unitTangent θ
    rw [planarSignedCurvature_eq_inner_planarUnitNormal (F.deriv_param_ne_zero s), F.unit_speed s,
      one_pow, div_one, hN, hd2.deriv, real_inner_smul_right, inner_neg_left, inner_neg_right,
      neg_neg, real_inner_self_eq_norm_sq, Geometry.norm_unitOuterNormal, one_pow, mul_one,
      ← γ.curvature_apply]
    exact γ.minCurvature_le_curvature θ
  · rintro _ ⟨ψ₁, rfl⟩ _ ⟨ψ₂, rfl⟩ hne
    have hnot : ¬ ∃ k : ℤ, ψ₂ = ψ₁ + (k : ℝ) * (2 * Real.pi) := fun ⟨k, hk⟩ ↦ hne (by
      rw [hk]; exact (γ.periodic_point.int_mul k ψ₁).symm)
    rw [supportCurveToFermiCurve_inwardNormal_point, inner_neg_right, inner_sub_left]
    have hs1 : ⟪γ.point ψ₁, Geometry.unitOuterNormal ψ₁⟫_ℝ = γ.h ψ₁ := by
      simpa using γ.inner_point_unitOuterNormal ψ₁ ψ₁
    linarith [γ.inner_point_unitOuterNormal_lt hnot]

/-- On `supportCurveToFermiCurve γ hcd`, the antipodal point of `γ.point ψ` is `γ.point (ψ + π)`. -/
theorem supportCurveToFermiCurve_antipodal_point (γ : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ 3 γ.h) (ψ : ℝ) :
    (supportCurveToFermiCurve γ hcd).antipodal (γ.point ψ) = γ.point (ψ + Real.pi) := by
  set F := supportCurveToFermiCurve γ hcd
  have hconv : F.IsStrictlyConvex := supportCurveToFermiCurve_isStrictlyConvex γ hcd
  have htan_pi : Geometry.unitTangent (ψ + Real.pi) = -Geometry.unitTangent ψ := by
    ext i; fin_cases i <;> simp [Geometry.unitTangent_def, Real.sin_add_pi, Real.cos_add_pi]
  have hne : γ.point (ψ + Real.pi) ≠ γ.point ψ := fun heq ↦ by
    have h1 := congrArg (F.unitTangent ·) heq
    rw [supportCurveToFermiCurve_unitTangent_point,
      supportCurveToFermiCurve_unitTangent_point, htan_pi] at h1
    have h2 : ‖Geometry.unitTangent ψ + Geometry.unitTangent ψ‖ = 0 := by
      rw [neg_eq_iff_add_eq_zero.mp h1, norm_zero]
    rw [← two_smul ℝ, norm_smul, Geometry.norm_unitTangent] at h2
    norm_num at h2
  have hanti : F.IsAntipodal (γ.point ψ) (γ.point (ψ + Real.pi)) := by
    rw [F.isAntipodal_iff]
    refine ⟨mem_range_self ψ, mem_range_self (ψ + Real.pi), hne, -1, by norm_num, ?_⟩
    rw [supportCurveToFermiCurve_unitTangent_point, supportCurveToFermiCurve_unitTangent_point,
      htan_pi, neg_one_smul]
  exact (F.eq_antipodal_of_isAntipodal hconv hanti).symm

/-- On `supportCurveToFermiCurve γ hcd`, the second derivative at `0` of `localGraph` at
`γ.point ψ` equals `γ.curvature ψ`. -/
theorem supportCurveToFermiCurve_iteratedDeriv_two_localGraph_point
    (γ : Geometry.SupportConvexCurve) (hcd : ContDiff ℝ 3 γ.h) (ψ : ℝ) :
    iteratedDeriv 2 ((supportCurveToFermiCurve γ hcd).localGraph (γ.point ψ)) 0 =
      γ.curvature ψ := by
  set F := supportCurveToFermiCurve γ hcd
  rw [F.iteratedDeriv_two_localGraph_zero (supportCurveToFermiCurve_isCr_two γ hcd)]
  set s := F.arcParam (γ.point ψ)
  set θ := curveInvArcLength γ.point s
  have hd_eq : deriv F.param = fun t ↦ Geometry.unitTangent (curveInvArcLength γ.point t) :=
    funext fun t ↦ (hasDerivAt_supportParam γ t).deriv
  have h1 := hasDerivAt_curveInvArcLength (by positivity) γ.periodic_point
    (continuous_deriv_point γ) (deriv_point_ne_zero γ) s
  have hd2 : HasDerivAt (deriv F.param)
      ((γ.radiusOfCurvature θ)⁻¹ • (-Geometry.unitOuterNormal θ)) s := by
    rw [hd_eq]
    refine ((Geometry.hasDerivAt_unitTangent θ).scomp s h1).congr_deriv ?_
    change (planarCurveSpeed γ.point θ)⁻¹ • (-Geometry.unitOuterNormal θ) = _
    rw [planarCurveSpeed_point]
  have hN : planarUnitNormal F.param s = -Geometry.unitOuterNormal θ := by
    rw [planarUnitNormal_def, planarUnitTangent_of_norm_deriv_eq_one (F.unit_speed s), hd_eq]
    exact rot90_unitTangent θ
  rw [planarSignedCurvature_eq_inner_planarUnitNormal (F.deriv_param_ne_zero s), F.unit_speed s,
    one_pow, div_one, hN, hd2.deriv, real_inner_smul_right, inner_neg_left, inner_neg_right,
    neg_neg, real_inner_self_eq_norm_sq, Geometry.norm_unitOuterNormal, one_pow, mul_one]
  have hpt_eq : γ.point θ = γ.point ψ := F.param_arcParam (mem_range_self ψ)
  have htan_eq : Geometry.unitTangent θ = Geometry.unitTangent ψ := by
    rw [← supportCurveToFermiCurve_unitTangent_point γ hcd θ, hpt_eq,
      supportCurveToFermiCurve_unitTangent_point γ hcd ψ]
  have hcos : Real.cos θ = Real.cos ψ := by
    simpa [Geometry.unitTangent_def] using congrArg (fun v : Plane ↦ v 1) htan_eq
  have hsin : Real.sin θ = Real.sin ψ := by
    have h0 := congrArg (fun v : Plane ↦ v 0) htan_eq
    simp only [Geometry.unitTangent_def, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero] at h0
    linarith
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj hcos hsin).symm
  have hθψ : θ = ψ + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  rw [γ.curvature_apply, hθψ, γ.periodic_radiusOfCurvature.int_mul (-n) ψ]

/-! ### Section 2: `D₃`-Symmetric Quasi-Symmetric Tripod Witness -/

private theorem tripod_contDiff_top :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ψ : ℝ ↦ 1 + (1 / 16 : ℝ) * Real.cos (3 * ψ)) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private theorem tripod_hasDerivAt (ψ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + (1 / 16 : ℝ) * Real.cos (3 * t))
      (-(3 / 16 : ℝ) * Real.sin (3 * ψ)) ψ :=
  ((((Real.hasDerivAt_cos (3 * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul 3)).const_mul
    (1 / 16 : ℝ)).const_add 1).congr_deriv (by ring)

private theorem tripod_deriv_deriv (ψ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ 1 + (1 / 16 : ℝ) * Real.cos (3 * t))) ψ =
      -(9 / 16 : ℝ) * Real.cos (3 * ψ) := by
  rw [show deriv (fun t : ℝ ↦ 1 + (1 / 16 : ℝ) * Real.cos (3 * t)) =
      fun t ↦ -(3 / 16 : ℝ) * Real.sin (3 * t) from funext fun t ↦ (tripod_hasDerivAt t).deriv]
  exact (((Real.hasDerivAt_sin (3 * ψ)).comp ψ
    ((hasDerivAt_id ψ).const_mul 3)).const_mul (-(3 / 16 : ℝ))).deriv.trans (by ring)

/-- `D₃`-symmetric support-parametrized convex curve with `h(ψ) = 1 + (1 / 16) cos (3ψ)`
(Figure 1, `tripod2a.pdf`). -/
noncomputable def tripodSupportCurve : Geometry.SupportConvexCurve where
  h ψ := 1 + (1 / 16 : ℝ) * Real.cos (3 * ψ)
  contDiff_h := tripod_contDiff_top.of_le le_top
  periodic_h ψ := by
    dsimp only; rw [mul_add, show (3 : ℝ) * (2 * Real.pi) = ((3 : ℤ) : ℝ) * (2 * Real.pi) by
      norm_num, Real.cos_add_int_mul_two_pi]
  radiusOfCurvature_pos ψ := by rw [tripod_deriv_deriv]; linarith [Real.cos_le_one (3 * ψ)]

@[simp]
theorem tripodSupportCurve_h (ψ : ℝ) :
    tripodSupportCurve.h ψ = 1 + (1 / 16 : ℝ) * Real.cos (3 * ψ) := by rfl

/-- Smooth `D₃`-symmetric strictly convex tripod Fermi curve (Section 2.1, Figure 1). -/
noncomputable def tripodFermiCurve : FermiCurve :=
  supportCurveToFermiCurve tripodSupportCurve (tripod_contDiff_top.of_le le_top)

@[simp]
theorem tripodFermiCurve_carrier :
    ((tripodFermiCurve : FermiCurve) : Set Plane) = Set.range tripodSupportCurve.point := by rfl

@[simp]
theorem mem_tripodFermiCurve {k : Plane} :
    k ∈ tripodFermiCurve ↔ k ∈ Set.range tripodSupportCurve.point := by rfl

/-- `tripodFermiCurve` is `C^r` for every `r ≥ 1`. -/
theorem tripodFermiCurve_isCr (r : ℕ) (hr : 1 ≤ r) : tripodFermiCurve.IsCr r :=
  supportCurveToFermiCurve_isCr_of_contDiff tripodSupportCurve (tripod_contDiff_top.of_le le_top) hr
    (tripod_contDiff_top.of_le le_top)

/-- `tripodFermiCurve` is strictly convex. -/
theorem tripodFermiCurve_isStrictlyConvex : tripodFermiCurve.IsStrictlyConvex :=
  supportCurveToFermiCurve_isStrictlyConvex tripodSupportCurve (tripod_contDiff_top.of_le le_top)

private noncomputable def refXLI : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.mk
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
      invFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
    (fun x ↦ by
      change ‖WithLp.toLp 2 ![x 0, -x 1]‖ = ‖x‖
      have hsq : ‖WithLp.toLp 2 ![x 0, -x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, -x 1]), norm_nonneg x])

private theorem refXLI_apply_zero (x : Plane) : refXLI x 0 = x 0 := rfl
private theorem refXLI_apply_one (x : Plane) : refXLI x 1 = -x 1 := rfl

private theorem refXLI_unitOuterNormal (ψ : ℝ) :
    refXLI (Geometry.unitOuterNormal ψ) = Geometry.unitOuterNormal (-ψ) := by
  ext i; fin_cases i <;> simp [refXLI_apply_zero, refXLI_apply_one, Real.cos_neg, Real.sin_neg]

private theorem planarRot_unitOuterNormal (φ ψ : ℝ) :
    planarRot φ (Geometry.unitOuterNormal ψ) = Geometry.unitOuterNormal (ψ + φ) := by
  ext i; fin_cases i
  · simp [planarRot_apply_zero, Real.cos_add]; ring
  · simp [planarRot_apply_one, Real.sin_add]; ring

private theorem tripod_deriv :
    deriv tripodSupportCurve.h = fun t : ℝ ↦ -(3 / 16 : ℝ) * Real.sin (3 * t) :=
  funext fun t ↦ (tripod_hasDerivAt t).deriv

private theorem refXLI_tripod_point (ψ : ℝ) :
    refXLI (tripodSupportCurve.point ψ) = tripodSupportCurve.point (-ψ) := by
  have htu : refXLI (Geometry.unitTangent ψ) = -Geometry.unitTangent (-ψ) := by
    ext i; fin_cases i <;> simp [refXLI_apply_zero, refXLI_apply_one, Real.sin_neg, Real.cos_neg]
  rw [tripodSupportCurve.point_apply, map_add, map_smul, map_smul, refXLI_unitOuterNormal, htu,
    tripodSupportCurve.point_apply, tripodSupportCurve_h, tripodSupportCurve_h, tripod_deriv]
  dsimp only; rw [mul_neg, Real.cos_neg, Real.sin_neg]; module

private theorem isometry_eq_of_zero_unitOuterNormal {g₁ g₂ : Plane ≃ᵢ Plane}
    (h0₁ : g₁ 0 = 0) (h0₂ : g₂ 0 = 0)
    (h1 : g₁ (Geometry.unitOuterNormal 0) = g₂ (Geometry.unitOuterNormal 0))
    (h2 : g₁ (Geometry.unitOuterNormal (Real.pi / 2)) =
      g₂ (Geometry.unitOuterNormal (Real.pi / 2))) : g₁ = g₂ := by
  have lin (g : Plane ≃ᵢ Plane) (hg0 : g 0 = 0) (z : Plane) :
      g z = g.toRealLinearIsometryEquiv z := by
    have h := g.toRealLinearIsometryEquiv_apply z; rw [hg0, sub_zero] at h; exact h.symm
  ext y
  have hy : y = y 0 • Geometry.unitOuterNormal 0 + y 1 • Geometry.unitOuterNormal (Real.pi / 2) :=
    by ext i; fin_cases i <;> simp [Geometry.unitOuterNormal_def, Fin.zero_eta, Fin.mk_one]
  rw [hy, lin g₁ h0₁, lin g₂ h0₂, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    ← lin g₁ h0₁, ← lin g₁ h0₁, ← lin g₂ h0₂, ← lin g₂ h0₂, h1, h2]

private theorem unit_vec_eq_unitOuterNormal {v : Plane} (hv : ‖v‖ = 1) :
    ∃ φ : ℝ, Geometry.unitOuterNormal φ = v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_sq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← one_pow 2, ← hv,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z, Real.norm_eq_abs, sq]
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
  exact ⟨Complex.arg z, by
    ext i; fin_cases i <;> simp [Complex.cos_arg hz_ne, Complex.sin_arg, hz, z]⟩

private theorem ortho_linearIsometry_on_unitOuterNormal (L : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ (σ : ℝ) (φ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ ψ : ℝ, L (Geometry.unitOuterNormal ψ) = Geometry.unitOuterNormal (σ * ψ + φ) := by
  have hnorm0 : ‖L (Geometry.unitOuterNormal 0)‖ = 1 := by
    rw [L.norm_map, Geometry.norm_unitOuterNormal]
  obtain ⟨φ, hφ⟩ := unit_vec_eq_unitOuterNormal hnorm0
  set w := L (Geometry.unitTangent 0)
  have horth : ⟪w, Geometry.unitOuterNormal φ⟫_ℝ = 0 := by
    rw [hφ, L.inner_map_map, real_inner_comm]; exact Geometry.inner_unitOuterNormal_unitTangent 0
  let σ : ℝ := ⟪w, Geometry.unitTangent φ⟫_ℝ
  have hexp : w = σ • Geometry.unitTangent φ := by
    have hcs := Real.sin_sq_add_cos_sq φ
    have h0 : w 0 * Real.cos φ + w 1 * Real.sin φ = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using
        horth
    ext i; fin_cases i <;>
      simp only [σ, PiLp.smul_apply, smul_eq_mul, Geometry.unitTangent_def, WithLp.ofLp_toLp,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Fin.sum_univ_two, dotProduct,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · linear_combination -w 0 * hcs + Real.cos φ * h0
    · linear_combination -w 1 * hcs + Real.sin φ * h0
  have hσ_abs : |σ| = 1 := by
    have h := congrArg norm hexp
    rwa [L.norm_map, Geometry.norm_unitTangent, norm_smul, Real.norm_eq_abs,
      Geometry.norm_unitTangent, mul_one, eq_comm] at h
  refine ⟨σ, φ, abs_eq (zero_le_one' ℝ) |>.mp hσ_abs, fun ψ ↦ ?_⟩
  have hdecomp : Geometry.unitOuterNormal ψ =
      Real.cos ψ • Geometry.unitOuterNormal 0 + Real.sin ψ • Geometry.unitTangent 0 := by
    ext i; fin_cases i <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, ← hφ]
  change Real.cos ψ • Geometry.unitOuterNormal φ + Real.sin ψ • w = _
  rw [hexp, smul_smul]
  rcases abs_eq (zero_le_one' ℝ) |>.mp hσ_abs with hσ1 | hσ1 <;>
    (ext i; fin_cases i <;>
      simp [hσ1, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg] <;> ring)

/-- Criterion for `supportCurveToFermiCurve γ hcd` to be `C^r` quasi-symmetric with dihedral
stabilizer `D₃`: evenness of `γ.h`, `2π / 3`-periodicity of `γ.h`, and absence of finer
translational symmetries of `γ.radiusOfCurvature`. -/
theorem supportCurveToFermiCurve_isQuasiSymmetric_of_dihedralThree
    (γ : Geometry.SupportConvexCurve) (hcd : ContDiff ℝ 3 γ.h) {r : ℕ}
    (hcr : (supportCurveToFermiCurve γ hcd).IsCr r)
    (heven : ∀ ψ : ℝ, γ.h (-ψ) = γ.h ψ)
    (hper3 : ∀ ψ : ℝ, γ.h (ψ + 2 * Real.pi / 3) = γ.h ψ)
    (hcurv_per : ∀ (σ φ : ℝ), (σ = 1 ∨ σ = -1) →
      (∀ ψ : ℝ, γ.radiusOfCurvature ψ = γ.radiusOfCurvature (σ * ψ + φ)) →
      ∃ m : ℤ, φ = (m : ℝ) * (2 * Real.pi / 3)) :
    (supportCurveToFermiCurve γ hcd).IsQuasiSymmetric r := by
  set F := supportCurveToFermiCurve γ hcd
  have hh_diff : Differentiable ℝ γ.h := (hcd.of_le (by norm_num)).differentiable one_ne_zero
  have hdh_diff : Differentiable ℝ (deriv γ.h) :=
    (contDiff_deriv_h (r := 1) hcd).differentiable (by norm_num)
  have hd_even : ∀ ψ : ℝ, deriv γ.h (-ψ) = -deriv γ.h ψ := fun ψ ↦ by
    have h1 : HasDerivAt (fun t ↦ γ.h (-t)) (deriv γ.h (-ψ) * (-1)) ψ :=
      (hh_diff (-ψ)).hasDerivAt.comp ψ (hasDerivAt_id ψ).neg
    have h2 : HasDerivAt (fun t ↦ γ.h (-t)) (deriv γ.h ψ) ψ := by
      rw [funext heven]; exact (hh_diff ψ).hasDerivAt
    linarith [h1.unique h2]
  have hd_per3 : ∀ ψ : ℝ, deriv γ.h (ψ + 2 * Real.pi / 3) = deriv γ.h ψ := fun ψ ↦ by
    have h1 : HasDerivAt (fun t ↦ γ.h (t + 2 * Real.pi / 3))
        (deriv γ.h (ψ + 2 * Real.pi / 3)) ψ :=
      ((hh_diff (ψ + 2 * Real.pi / 3)).hasDerivAt.comp ψ
        ((hasDerivAt_id ψ).add_const (2 * Real.pi / 3))).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t ↦ γ.h (t + 2 * Real.pi / 3)) (deriv γ.h ψ) ψ := by
      rw [funext hper3]; exact (hh_diff ψ).hasDerivAt
    exact h1.unique h2
  have href_pt : ∀ ψ : ℝ, refXLI (γ.point ψ) = γ.point (-ψ) := fun ψ ↦ by
    have htu : refXLI (Geometry.unitTangent ψ) = -Geometry.unitTangent (-ψ) := by
      ext i; fin_cases i <;> simp [refXLI_apply_zero, refXLI_apply_one, Real.sin_neg, Real.cos_neg]
    rw [γ.point_apply, map_add, map_smul, map_smul, refXLI_unitOuterNormal, htu,
      γ.point_apply, heven ψ, hd_even ψ]
    module
  have hrot_pt : ∀ ψ : ℝ, planarRot (2 * Real.pi / 3) (γ.point ψ) =
      γ.point (ψ + 2 * Real.pi / 3) := fun ψ ↦ by
    have htu : planarRot (2 * Real.pi / 3) (Geometry.unitTangent ψ) =
        Geometry.unitTangent (ψ + 2 * Real.pi / 3) := by
      ext i; fin_cases i
      · simp [planarRot_apply_zero, Geometry.unitTangent_def, Fin.zero_eta, Real.sin_add]; ring
      · simp [planarRot_apply_one, Geometry.unitTangent_def, Fin.mk_one, Real.cos_add]; ring
    rw [γ.point_apply, map_add, map_smul, map_smul, planarRot_unitOuterNormal, htu,
      γ.point_apply, hper3 ψ, hd_per3 ψ]
  have hper3_int : ∀ (m : ℤ) (ψ : ℝ), γ.h (ψ + (m : ℝ) * (2 * Real.pi / 3)) = γ.h ψ :=
    (Function.Periodic.int_mul hper3)
  have hstab : ∀ {g : Plane ≃ᵢ Plane},
      g '' Set.range γ.point = Set.range γ.point →
      ∃ (σ : ℝ) (m : ℤ), (σ = 1 ∨ σ = -1) ∧ g 0 = 0 ∧
        ∀ ψ : ℝ, g.toRealLinearIsometryEquiv.symm (Geometry.unitOuterNormal ψ) =
          Geometry.unitOuterNormal (σ * ψ + (m : ℝ) * (2 * Real.pi / 3)) := by
    intro g hg
    let L := g.toRealLinearIsometryEquiv; let b := g 0
    obtain ⟨σ, φ, hσ, hL⟩ := ortho_linearIsometry_on_unitOuterNormal L.symm
    have haff : ∀ x, g x = L x + b :=
      fun x ↦ eq_add_of_sub_eq (g.toRealLinearIsometryEquiv_apply x).symm
    have hdiag : ∀ α, ⟪γ.point α, Geometry.unitOuterNormal α⟫_ℝ = γ.h α := fun α ↦ by
      simpa using γ.inner_point_unitOuterNormal α α
    let f : ℝ → ℝ := fun t ↦ γ.h (σ * t + φ) + ⟪b, Geometry.unitOuterNormal t⟫_ℝ
    have hsupp : ∀ ψ : ℝ, γ.h ψ = f ψ := fun ψ ↦ by
      obtain ⟨_, ⟨α, rfl⟩, hα⟩ := (by rw [hg]; exact mem_range_self ψ :
        γ.point ψ ∈ g '' Set.range γ.point)
      obtain ⟨β, hβ⟩ := (by rw [← hg]; exact mem_image_of_mem g (mem_range_self (σ * ψ + φ)) :
        g (γ.point (σ * ψ + φ)) ∈ Set.range γ.point)
      refine le_antisymm ?_ ?_
      · rw [← hdiag ψ, ← hα, haff, inner_add_left,
          ← L.symm.inner_map_map (L _) (Geometry.unitOuterNormal ψ), L.symm_apply_apply, hL]
        linarith [γ.inner_point_unitOuterNormal_le α (σ * ψ + φ)]
      · dsimp only [f]
        rw [← hdiag (σ * ψ + φ), ← hL ψ,
          ← L.symm_apply_apply (γ.point (σ * ψ + φ)),
          L.symm.inner_map_map, ← inner_add_left, ← haff, ← hβ]
        exact γ.inner_point_unitOuterNormal_le β ψ
    have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hderiv2 : ∀ ψ, deriv (deriv f) ψ =
        deriv (deriv γ.h) (σ * ψ + φ) - ⟪b, Geometry.unitOuterNormal ψ⟫_ℝ := fun ψ ↦ by
      have hd1 : ∀ t, HasDerivAt f (σ * deriv γ.h (σ * t + φ) +
          ⟪b, Geometry.unitTangent t⟫_ℝ) t := fun t ↦ by
        have ha : HasDerivAt (fun u ↦ γ.h (σ * u + φ)) (deriv γ.h (σ * t + φ) * σ) t :=
          (hh_diff (σ * t + φ)).hasDerivAt.comp t
            (by simpa using ((hasDerivAt_id t).const_mul σ).add_const φ)
        refine (ha.add ((hasDerivAt_const t b).inner ℝ
          (Geometry.hasDerivAt_unitOuterNormal t))).congr_deriv ?_
        simp only [inner_zero_left]; ring
      rw [show deriv f = fun t ↦ σ * deriv γ.h (σ * t + φ) + ⟪b, Geometry.unitTangent t⟫_ℝ from
        funext fun t ↦ (hd1 t).deriv]
      have hin : HasDerivAt (fun t : ℝ ↦ σ * t + φ) σ ψ :=
        (((hasDerivAt_id ψ).const_mul σ).add_const φ).congr_deriv (by ring)
      have hc0 := ((hdh_diff (σ * ψ + φ)).hasDerivAt).scomp ψ hin
      rw [Function.comp_def, smul_eq_mul] at hc0
      have ha := hc0.const_mul σ
      refine (ha.add ((hasDerivAt_const ψ b).inner ℝ
        (Geometry.hasDerivAt_unitTangent ψ))).deriv.trans ?_
      simp only [inner_zero_left, inner_neg_right]
      linear_combination deriv (deriv γ.h) (σ * ψ + φ) * hσsq
    have hrad_eq : ∀ ψ : ℝ, γ.radiusOfCurvature ψ = γ.radiusOfCurvature (σ * ψ + φ) := fun ψ ↦ by
      have heq := congrFun (congrArg (fun q : ℝ → ℝ ↦ fun t ↦ q t + deriv (deriv q) t)
        (funext hsupp)) ψ
      rw [hderiv2 ψ] at heq; dsimp only [f] at heq
      rw [γ.radiusOfCurvature_apply, γ.radiusOfCurvature_apply]; linarith
    obtain ⟨m, rfl⟩ := hcurv_per σ φ hσ hrad_eq
    have hb_inner : ∀ ψ : ℝ, ⟪b, Geometry.unitOuterNormal ψ⟫_ℝ = 0 := fun ψ ↦ by
      have hs := hsupp ψ; dsimp only [f] at hs
      rw [hper3_int m (σ * ψ)] at hs
      have hσ_h : γ.h (σ * ψ) = γ.h ψ := by
        rcases hσ with rfl | rfl
        · simp
        · simpa using heven ψ
      linarith
    have hb0 : b = 0 := by
      ext i; fin_cases i <;> [have h := hb_inner 0; have h := hb_inner (Real.pi / 2)] <;>
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using h
    exact ⟨σ, m, hσ, hb0, hL⟩
  rw [FermiCurve.isQuasiSymmetric_iff]
  refine ⟨hcr, supportCurveToFermiCurve_isStrictlyConvex γ hcd, 1, le_rfl, ?_⟩
  let s0 : Plane ≃ᵢ Plane := refXLI.toIsometryEquiv
  let r0 : Plane ≃ᵢ Plane := (planarRot (2 * Real.pi / 3)).toIsometryEquiv
  have hs_mem : s0 ∈ F.isometryStabilizer := by
    rw [FermiCurve.mem_isometryStabilizer_iff, supportCurveToFermiCurve_carrier]; ext k
    exact ⟨fun ⟨_, ⟨ψ, rfl⟩, e⟩ ↦ ⟨-ψ, e ▸ (href_pt ψ).symm⟩,
      fun ⟨ψ, e⟩ ↦ ⟨γ.point (-ψ), mem_range_self _, by
        change refXLI (γ.point (-ψ)) = _; rw [href_pt, neg_neg, e]⟩⟩
  have hr_mem : r0 ∈ F.isometryStabilizer := by
    rw [FermiCurve.mem_isometryStabilizer_iff, supportCurveToFermiCurve_carrier]; ext k
    exact ⟨fun ⟨_, ⟨ψ, rfl⟩, e⟩ ↦ ⟨ψ + 2 * Real.pi / 3, e ▸ (hrot_pt ψ).symm⟩,
      fun ⟨ψ, e⟩ ↦ ⟨γ.point (ψ - 2 * Real.pi / 3), mem_range_self _, by
        change planarRot (2 * Real.pi / 3) (γ.point (ψ - 2 * Real.pi / 3)) = _
        rw [hrot_pt, sub_add_cancel, e]⟩⟩
  let s : F.isometryStabilizer := ⟨s0, hs_mem⟩
  let rEl : F.isometryStabilizer := ⟨r0, hr_mem⟩
  let t : F.isometryStabilizer := s * rEl
  have hss : s * s = 1 := by
    ext x i; fin_cases i <;> simp [s, s0, refXLI_apply_zero, refXLI_apply_one]
  have htt : t * t = 1 := by
    refine Subtype.ext (IsometryEquiv.ext fun x ↦ ?_)
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 3)
    ext i; fin_cases i <;> simp [t, s, s0, rEl, r0, refXLI_apply_zero, refXLI_apply_one,
      planarRot_apply_zero, planarRot_apply_one] <;>
      [linear_combination x 0 * hcs; linear_combination x 1 * hcs]
  have hst : s * t = rEl := by dsimp only [t]; rw [← mul_assoc, hss, one_mul]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs1 : s ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : F.isometryStabilizer ↦ g.1 !₂[0, 1] 1) h
    simp [s, s0, refXLI_apply_one] at h1; norm_num at h1
  have ht1 : t ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : F.isometryStabilizer ↦ g.1 !₂[1, 0] 0) h
    simp [t, s, s0, rEl, r0, refXLI_apply_zero, planarRot_apply_zero, hcos_2pi3] at h1
    norm_num at h1
  have hr1 : rEl ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : F.isometryStabilizer ↦ g.1 !₂[1, 0] 0) h
    simp [rEl, r0, planarRot_apply_zero, hcos_2pi3] at h1; norm_num at h1
  have hr_eq : ∀ m : ℤ,
      (rEl ^ m).1 = (planarRot ((m : ℝ) * (2 * Real.pi / 3))).toIsometryEquiv := fun m ↦ by
    refine Int.induction_on m (by ext x; simp [planarRot_zero]) (fun n ih ↦ ?_) (fun n ih ↦ ?_)
    · refine IsometryEquiv.ext fun x ↦ ?_; rw [zpow_add, zpow_one, Subgroup.coe_mul, ih]
      change planarRot _ (planarRot _ x) = planarRot _ x
      rw [← planarRot_add]; congr 2; push_cast; ring
    · refine IsometryEquiv.ext fun x ↦ ?_
      rw [zpow_sub, zpow_one, Subgroup.coe_mul, Subgroup.coe_inv, ih]
      change planarRot _ ((planarRot (2 * Real.pi / 3)).symm x) = planarRot _ x
      rw [planarRot_symm, ← planarRot_add]; congr 2; push_cast; ring
  have hr3 : rEl ^ 3 = 1 := Subtype.ext (IsometryEquiv.ext fun x ↦ by
    rw [← zpow_natCast, show ((3 : ℕ) : ℤ) = 3 from rfl, hr_eq 3]
    change planarRot (((3 : ℤ) : ℝ) * (2 * Real.pi / 3)) x = x
    rw [show (((3 : ℤ) : ℝ) * (2 * Real.pi / 3)) = 2 * Real.pi by norm_num; ring,
      planarRot_apply, Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero])
  have hord : orderOf (s * t) = 3 := by
    rw [hst]
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hr3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hr1
    · exact h3
  have hgen : Subgroup.closure ({s, t} : Set F.isometryStabilizer) = ⊤ := by
    rw [eq_top_iff]; intro g _; have hg_stab := g.2
    rw [FermiCurve.mem_isometryStabilizer_iff, supportCurveToFermiCurve_carrier] at hg_stab
    obtain ⟨σ, m, hσ, hb0, hL⟩ := hstab hg_stab
    have hr_cl : rEl ∈ Subgroup.closure ({s, t} : Set F.isometryStabilizer) :=
      hst ▸ Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    have hs_cl : s ∈ Subgroup.closure ({s, t} : Set F.isometryStabilizer) :=
      Subgroup.subset_closure (by simp)
    have hginv0 : (g⁻¹).1 0 = 0 := by have h := g.1.symm_apply_apply 0; rwa [hb0] at h
    have hginv_on : ∀ ψ, (g⁻¹).1 (Geometry.unitOuterNormal ψ) =
        Geometry.unitOuterNormal (σ * ψ + (m : ℝ) * (2 * Real.pi / 3)) := fun ψ ↦ by
      have h := g.1.toRealLinearIsometryEquiv_symm_apply (Geometry.unitOuterNormal ψ)
      rw [hb0, add_zero] at h; change g.1.symm (Geometry.unitOuterNormal ψ) = _; rw [← h, hL ψ]
    have hrm (ψ : ℝ) : (rEl ^ m).1 (Geometry.unitOuterNormal ψ) =
        Geometry.unitOuterNormal (ψ + (m : ℝ) * (2 * Real.pi / 3)) := by
      rw [hr_eq]; exact planarRot_unitOuterNormal _ _
    rcases hσ with rfl | rfl
    · have hginv : g⁻¹ = rEl ^ m := Subtype.ext (isometry_eq_of_zero_unitOuterNormal hginv0
        (by rw [hr_eq]; simp) (by rw [hginv_on, hrm]; ring_nf) (by rw [hginv_on, hrm]; ring_nf))
      exact (Subgroup.inv_mem_iff _).mp (hginv ▸ Subgroup.zpow_mem _ hr_cl m)
    · have hms0 : ((rEl ^ m * s).1 : Plane → Plane) 0 = 0 := by
        rw [Subgroup.coe_mul, IsometryEquiv.coe_mul, Function.comp_apply]
        change (rEl ^ m).1 (refXLI 0) = 0; rw [refXLI.map_zero, hr_eq]; simp
      have hms_on (ψ : ℝ) : (rEl ^ m * s).1 (Geometry.unitOuterNormal ψ) =
          Geometry.unitOuterNormal (-ψ + (m : ℝ) * (2 * Real.pi / 3)) := by
        rw [Subgroup.coe_mul, IsometryEquiv.coe_mul, Function.comp_apply]
        change (rEl ^ m).1 (refXLI (Geometry.unitOuterNormal ψ)) = _
        rw [refXLI_unitOuterNormal, hrm]
      have hginv : g⁻¹ = rEl ^ m * s := Subtype.ext (isometry_eq_of_zero_unitOuterNormal hginv0 hms0
        (by rw [hginv_on, hms_on]; ring_nf) (by rw [hginv_on, hms_on]; ring_nf))
      exact (Subgroup.inv_mem_iff _).mp
        (hginv ▸ Subgroup.mul_mem _ (Subgroup.zpow_mem _ hr_cl m) hs_cl)
  exact ⟨(TauCeti.dihedralGroupMulEquiv hss htt hs1 ht1 hord hgen).symm⟩

/-- `tripodFermiCurve` is `C^r` quasi-symmetric with dihedral symmetry group `D₃` (`n = 1`). -/
theorem tripodFermiCurve_isQuasiSymmetric (r : ℕ) (hr : 1 ≤ r) :
    tripodFermiCurve.IsQuasiSymmetric r := by
  refine supportCurveToFermiCurve_isQuasiSymmetric_of_dihedralThree tripodSupportCurve
    (tripod_contDiff_top.of_le le_top) (tripodFermiCurve_isCr r hr)
    (fun ψ ↦ by simp [Real.cos_neg])
    (fun ψ ↦ by
      rw [tripodSupportCurve_h, tripodSupportCurve_h,
        show 3 * (ψ + 2 * Real.pi / 3) = 3 * ψ + 2 * Real.pi by ring, Real.cos_add_two_pi])
    fun σ φ _ hrad ↦ ?_
  have h0 := hrad 0
  have hlhs : tripodSupportCurve.radiusOfCurvature 0 = 1 / 2 := by
    rw [tripodSupportCurve.radiusOfCurvature_apply, tripodSupportCurve_h]
    change 1 + (1 / 16 : ℝ) * Real.cos (3 * 0) +
      deriv (deriv (fun t : ℝ ↦ 1 + (1 / 16 : ℝ) * Real.cos (3 * t))) 0 = _
    rw [tripod_deriv_deriv]; norm_num
  have hrhs : tripodSupportCurve.radiusOfCurvature (σ * 0 + φ) =
      1 - (1 / 2 : ℝ) * Real.cos (3 * φ) := by
    rw [mul_zero, zero_add, tripodSupportCurve.radiusOfCurvature_apply, tripodSupportCurve_h]
    change 1 + (1 / 16 : ℝ) * Real.cos (3 * φ) +
      deriv (deriv (fun t : ℝ ↦ 1 + (1 / 16 : ℝ) * Real.cos (3 * t))) φ = _
    rw [tripod_deriv_deriv]; ring
  rw [hlhs, hrhs] at h0
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (3 * φ)).mp (by linarith)
  exact ⟨m, by linarith⟩

/-- `tripodFermiCurve` meets the positive and negative `y`-axes symmetrically at some `y₀ > 0`. -/
theorem exists_pos_mem_tripodFermiCurve_yAxis :
    ∃ y₀ : ℝ, 0 < y₀ ∧
      WithLp.toLp 2 ![0, y₀] ∈ tripodFermiCurve ∧
      WithLp.toLp 2 ![0, -y₀] ∈ tripodFermiCurve := by
  let f : ℝ → ℝ := fun ψ ↦ (tripodSupportCurve.point ψ) 0
  have hf_cont : Continuous f := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
    (contDiff_point_of_contDiff (r := 1)
      (tripod_contDiff_top.of_le le_top : ContDiff ℝ (1 + 2 : ℕ) _)).continuous
  have hf0 : f 0 = 17 / 16 := by dsimp [f]; rw [tripodSupportCurve_h]; simp; norm_num
  have hfpi2 : f (Real.pi / 2) = -(3 / 16 : ℝ) := by
    have hd : deriv tripodSupportCurve.h (Real.pi / 2) = 3 / 16 := by
      rw [tripod_deriv]; dsimp only
      rw [show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
        Real.cos_pi]; norm_num
    dsimp [f]; rw [hd]; simp
  obtain ⟨ψ₀, hψ₀, hfψ₀⟩ := (intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hf_cont.continuousOn ⟨by rw [hfpi2]; norm_num, by rw [hf0]; norm_num⟩ :
    (0 : ℝ) ∈ f '' Icc 0 (Real.pi / 2))
  have hsin_pos : 0 < Real.sin ψ₀ := Real.sin_pos_of_pos_of_lt_pi
    (lt_of_le_of_ne hψ₀.1 (fun h ↦ by rw [← h, hf0] at hfψ₀; norm_num at hfψ₀))
    (by linarith [hψ₀.2, Real.pi_pos])
  let y₀ : ℝ := (tripodSupportCurve.point ψ₀) 1
  have hpt_eq : tripodSupportCurve.point ψ₀ = WithLp.toLp 2 ![0, y₀] := by
    ext i; fin_cases i; exacts [hfψ₀, rfl]
  have hh_pos : 0 < tripodSupportCurve.h ψ₀ := by
    rw [tripodSupportCurve_h]; linarith [Real.neg_one_le_cos (3 * ψ₀)]
  have hinner : y₀ * Real.sin ψ₀ = tripodSupportCurve.h ψ₀ := by
    have hs := tripodSupportCurve.inner_point_unitOuterNormal ψ₀ ψ₀
    simp only [sub_self, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero] at hs
    rw [← hs, hpt_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  refine ⟨y₀, by nlinarith, ⟨ψ₀, hpt_eq⟩, ⟨-ψ₀, ?_⟩⟩
  rw [← refXLI_tripod_point ψ₀, hpt_eq]
  ext i; fin_cases i <;> simp [refXLI_apply_zero, refXLI_apply_one]

end Papers.arxiv_2109_02135
