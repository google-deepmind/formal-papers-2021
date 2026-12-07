module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08605.Defs

import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
import PaperLib.Geometry.WaveFront.PlanarCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Evolutoids Front and Curvature Formulas

This module formalizes Section 4 of Michał Zwierzyński, *The Singular Evolutoids Set and the
Extended Evolutoids Front* (`arXiv:2107.08605`), proved under standard Lean axioms.

## Main declarations

- **Proposition 4.2**: `eefSingularLocus`, `isSingularPoint_eefCurveFront_iff`,
  `extProj_singularSet_eefCurveFront_eq_singularEvolutoidsSet`,
  `extProj_singularSet_eefMap_eq_hedgehog`.
- **Wave-front structure**: `isFrontalOn_eefMap`, `isFrontOn_eefMap`, `signedAreaDensity_eefMap`,
  `isSingularPoint_eefMap_iff`, `isNonDegenerateSingularPoint_eefMap`, `boundary_singular_eefMap`.
- **Lemma 4.3**: `sliceCurve`, `norm_deriv_eefMap_sliceCurve`, `frontGeodesicCurvature_sliceCurve`,
  `frontGeodesicCurvature_mul_speed_sliceCurve`.
- **Lemma 4.4 (repaired)**: `eefNullField`, `hasDerivAt_eefSingAlpha`, `deriv_eefSingAlpha`,
  `planarCross_deriv_eefSingCurve_eefNullField_pos`, `fderiv_eefMap_eefNullField_eq_zero`,
  `sign_fderiv_signedAreaDensity_eefNullField`, `norm_deriv_eefMap_eefSingCurve`,
  `frontSingularCurvature_eefSingCurve`, `frontSingularCurvature_eefSingCurve_sign_form`,
  `frontSingularCurvature_mul_speed_eefSingCurve`.
- **Lemma 4.5**: `gaussCurvature_eefMap`, `gaussCurvature_mul_abs_signedAreaDensity_eefMap`,
  `gaussCurvature_mul_signedAreaDensity_eefMap`.

## Source correspondence & errata

Corresponds to `Z_SES_and_EEF_2021.tex` Section 4: Proposition 4.2 (``),
wave-front formulas for `eefMap` and `eefNormal`, Lemma 4.3 (``), Lemma 4.4
(``), and Lemma 4.5 (``). Lemma 4.4 (eqs. (4.7) and
(4.8)) in `arXiv:2107.08605v2` has the opposite overall sign in both equations and an extraneous
factor `(\rho^2 + \rho'^2)` in the denominator of (4.7), arising from taking the null vector field
along `\partial/\partial\alpha` rather than `\partial/\partial\theta`. This module proves the
repaired formulas; the counterexample is recorded in `README.md#formalization-notes`.
-/

public section

open Filter Topology
open scoped ContDiff Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

/-! ### Private Moving Orthonormal Frame and Calculus Helpers -/

private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption
private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma hasDerivAt_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : F} {t : ℝ} (h : HasDerivAt f a t) (hab : a = b) : HasDerivAt f b t :=
  hab ▸ h
private lemma deriv_eq_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : F} {t : ℝ} (h : HasDerivAt f a t) (hab : a = b) : deriv f t = b :=
  h.deriv.trans hab
private lemma sign_mul_self_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x * Real.sign x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;>
    [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num
private lemma abs_div_self_eq_sign {x : ℝ} (hx : x ≠ 0) : |x| / x = Real.sign x := by
  rcases lt_or_gt_of_ne hx with h | h <;>
    [rw [abs_of_neg h, Real.sign_of_neg h]; rw [abs_of_pos h, Real.sign_of_pos h]] <;>
    field_simp [hx]
private lemma sign_div_self_eq_one_div_abs {x : ℝ} (hx : x ≠ 0) : Real.sign x / x = 1 / |x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; field_simp [hx]
  · rw [Real.sign_of_pos h, abs_of_pos h]
private lemma mul_sign_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < x * Real.sign x := by
  rcases lt_or_gt_of_ne hx with h | h <;>
    [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> linarith

private noncomputable def frameE₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
private noncomputable def frameT (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -Real.sin φ, Real.cos φ]
private noncomputable def frameN (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -Real.cos φ, -Real.sin φ]
private lemma frameE₀_zero : frameE₀ 0 = 1 := by rfl
private lemma frameE₀_one : frameE₀ 1 = 0 := by rfl
private lemma frameE₀_two : frameE₀ 2 = 0 := by rfl
private lemma frameT_zero (φ : ℝ) : frameT φ 0 = 0 := by rfl
private lemma frameT_one (φ : ℝ) : frameT φ 1 = -Real.sin φ := by rfl
private lemma frameT_two (φ : ℝ) : frameT φ 2 = Real.cos φ := by rfl
private lemma frameN_zero (φ : ℝ) : frameN φ 0 = 0 := by rfl
private lemma frameN_one (φ : ℝ) : frameN φ 1 = -Real.cos φ := by rfl
private lemma frameN_two (φ : ℝ) : frameN φ 2 = -Real.sin φ := by rfl

private lemma isRightHandedFrame3_frame (φ : ℝ) :
    InnerProductGeometry.IsRightHandedFrame3 frameE₀ (frameT φ) (frameN φ) := by
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  refine ⟨by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, frameE₀_zero, frameE₀_one,
      frameE₀_two],
    by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, frameT_zero, frameT_one, frameT_two,
      Real.norm_eq_abs, sq_abs],
    by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three,
      frameE₀_zero, frameE₀_one, frameE₀_two, frameT_zero, frameT_one, frameT_two],
    ext_fin3
      (by rw [frameN_zero, InnerProductGeometry.cross3_apply_zero]
          simp [frameE₀_one, frameE₀_two, frameT_one, frameT_two])
      (by rw [frameN_one, InnerProductGeometry.cross3_apply_one]
          simp [frameE₀_zero, frameE₀_two, frameT_zero, frameT_two])
      (by rw [frameN_two, InnerProductGeometry.cross3_apply_two]
          simp [frameE₀_zero, frameE₀_one, frameT_zero, frameT_one])⟩

private lemma inner_frameLin (φ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪a₁ • frameE₀ + b₁ • frameT φ + c₁ • frameN φ,
      a₂ • frameE₀ + b₂ • frameT φ + c₂ • frameN φ⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  have hf := isRightHandedFrame3_frame φ
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hf.inner_t_t, hf.inner_n_n, hf.inner_b_b, hf.inner_t_n, hf.inner_n_t,
    hf.inner_t_b, hf.inner_b_t, hf.inner_n_b, hf.inner_b_n]; ring
private lemma norm_sq_frameLin (φ a b c : ℝ) :
    ‖a • frameE₀ + b • frameT φ + c • frameN φ‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frameLin]; ring
private lemma cross3_frameLin (φ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    InnerProductGeometry.cross3 (a₁ • frameE₀ + b₁ • frameT φ + c₁ • frameN φ)
        (a₂ • frameE₀ + b₂ • frameT φ + c₂ • frameN φ) =
      (b₁ * c₂ - c₁ * b₂) • frameE₀ + (c₁ * a₂ - a₁ * c₂) • frameT φ +
        (a₁ * b₂ - b₁ * a₂) • frameN φ := by
  have hf := isRightHandedFrame3_frame φ
  simp only [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self, hf.cross3_t_n, hf.cross3_n_t, hf.cross3_n_b,
    hf.cross3_b_n, hf.cross3_b_t, hf.cross3_t_b, smul_zero, smul_neg]; module
private lemma tripleProduct3_frameLin (φ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) :
    InnerProductGeometry.tripleProduct3 (a₁ • frameE₀ + b₁ • frameT φ + c₁ • frameN φ)
        (a₂ • frameE₀ + b₂ • frameT φ + c₂ • frameN φ)
        (a₃ • frameE₀ + b₃ • frameT φ + c₃ • frameN φ) =
      a₁ * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) + c₁ * (a₂ * b₃ - b₂ * a₃) := by
  rw [InnerProductGeometry.tripleProduct3_def, cross3_frameLin, inner_frameLin]; ring

private lemma toLp_fin3_eq_basis (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • EuclideanSpace.basisFun (Fin 3) ℝ 0 + b • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        c • EuclideanSpace.basisFun (Fin 3) ℝ 2 :=
  ext_fin3 (by simp [EuclideanSpace.basisFun_apply])
    (by simp [EuclideanSpace.basisFun_apply]) (by simp [EuclideanSpace.basisFun_apply])
private lemma toLp_fin2_eq_basis (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.basisFun (Fin 2) ℝ 0 + b • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  ext_fin2 (by simp [EuclideanSpace.basisFun_apply]) (by simp [EuclideanSpace.basisFun_apply])
private lemma hasDerivAt_toLp_fin3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f', g', h']) t := by
  simp_rw [toLp_fin3_eq_basis]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)
private lemma hasDerivAt_toLp_fin2_local {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  simp_rw [toLp_fin2_eq_basis]; exact (hf.smul_const _).add (hg.smul_const _)
private lemma contDiff_toLp_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun x ↦ (WithLp.toLp 2 ![f x, g x, h x] : EuclideanSpace ℝ (Fin 3))) := by
  simp_rw [toLp_fin3_eq_basis]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)
private lemma differentiableAt_toLp_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ
      (fun y ↦ (WithLp.toLp 2 ![f y, g y, h y] : EuclideanSpace ℝ (Fin 3))) x := by
  simp_rw [toLp_fin3_eq_basis]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private lemma hasDerivAt_frameT_comp {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ frameT (φ s)) (φ' • frameN (φ t)) t :=
  hasDerivAt_eq (hasDerivAt_toLp_fin3 (hasDerivAt_const t 0)
      ((Real.hasDerivAt_sin (φ t)).comp t hφ).neg ((Real.hasDerivAt_cos (φ t)).comp t hφ))
    (ext_fin3 (by simp [frameN_zero]) (by simp [frameN_one]; ring) (by simp [frameN_two]; ring))
private lemma hasDerivAt_frameN_comp {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ frameN (φ s)) (φ' • (-frameT (φ t))) t :=
  hasDerivAt_eq (hasDerivAt_toLp_fin3 (hasDerivAt_const t 0)
      ((Real.hasDerivAt_cos (φ t)).comp t hφ).neg ((Real.hasDerivAt_sin (φ t)).comp t hφ).neg)
    (ext_fin3 (by simp [frameT_zero]) (by simp [frameT_one]; ring) (by simp [frameT_two]; ring))
private lemma hasDerivAt_frameT_const_add (c u : ℝ) :
    HasDerivAt (fun t ↦ frameT (c + t)) (frameN (c + u)) u :=
  hasDerivAt_eq (hasDerivAt_frameT_comp ((hasDerivAt_id' u).const_add c)) (one_smul _ _)
private lemma hasDerivAt_frameT_add_const (c v : ℝ) :
    HasDerivAt (fun t ↦ frameT (t + c)) (frameN (v + c)) v :=
  hasDerivAt_eq (hasDerivAt_frameT_comp ((hasDerivAt_id' v).add_const c)) (one_smul _ _)
private lemma hasDerivAt_frameN_const_add (c u : ℝ) :
    HasDerivAt (fun t ↦ frameN (c + t)) (-frameT (c + u)) u :=
  hasDerivAt_eq (hasDerivAt_frameN_comp ((hasDerivAt_id' u).const_add c)) (one_smul _ _)
private lemma hasDerivAt_frameN_add_const (c v : ℝ) :
    HasDerivAt (fun t ↦ frameN (t + c)) (-frameT (v + c)) v :=
  hasDerivAt_eq (hasDerivAt_frameN_comp ((hasDerivAt_id' v).add_const c)) (one_smul _ _)

private lemma frameT_shift (α θ : ℝ) :
    frameT θ = Real.cos α • frameT (θ + α) - Real.sin α • frameN (θ + α) := by
  have h : θ = (θ + α) - α := by ring
  refine ext_fin3 (by simp [frameT_zero, frameN_zero]) ?_ ?_
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, frameT_one, frameN_one]
    conv_lhs => rw [h, Real.sin_sub]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, frameT_two, frameN_two]
    conv_lhs => rw [h, Real.cos_sub]
    ring

private lemma contDiff_coord_fin2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
private lemma hasDerivAt_coord_fin2 {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {g' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hg : HasDerivAt g g' t) (i : Fin 2) :
    HasDerivAt (fun s ↦ g s i) (g' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hg
private lemma hasDerivAt_coord_fin3 {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hg : HasDerivAt g g' t) (i : Fin 3) :
    HasDerivAt (fun s ↦ g s i) (g' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hg
private lemma differentiableAt_coord_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ g y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hg
private lemma contDiff_deriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := ContDiff.iterate_deriv 1 hf

private lemma hasDerivAt_hedgehogCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (θ : ℝ) :
    HasDerivAt (hedgehogCurve p) (hedgehogRadius p θ • hedgehogTangent θ) θ := by
  have hp1 := (hp.differentiable (by simp) θ).hasDerivAt
  have hp2 := ((contDiff_deriv_of_infty hp).differentiable (by simp) θ).hasDerivAt
  have h0 := hasDerivAt_eq ((hp1.mul (Real.hasDerivAt_cos θ)).sub (hp2.mul (Real.hasDerivAt_sin θ)))
    (by rw [hedgehogRadius_def]; ring : _ = hedgehogRadius p θ * (-Real.sin θ))
  have h1 := hasDerivAt_eq ((hp1.mul (Real.hasDerivAt_sin θ)).add (hp2.mul (Real.hasDerivAt_cos θ)))
    (by rw [hedgehogRadius_def]; ring : _ = hedgehogRadius p θ * Real.cos θ)
  rw [show hedgehogCurve p = fun t ↦ WithLp.toLp 2
      ![p t * Real.cos t - deriv p t * Real.sin t, p t * Real.sin t + deriv p t * Real.cos t]
    from funext fun t ↦ hedgehogCurve_def p t]
  exact hasDerivAt_eq (hasDerivAt_toLp_fin2_local h0 h1) (ext_fin2 (by simp) (by simp))

private lemma eefCurveFront_zero_coord (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : eefCurveFront f q 0 = q 0 := by rw [eefCurveFront_def]; rfl
private lemma eefCurveFront_one_coord (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : eefCurveFront f q 1 = evolutoid (q 0) f (q 1) 0 := by
  rw [eefCurveFront_def]; rfl
private lemma eefCurveFront_two_coord (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : eefCurveFront f q 2 = evolutoid (q 0) f (q 1) 1 := by
  rw [eefCurveFront_def]; rfl
private lemma eefSingCurve_zero_coord (p : ℝ → ℝ) (θ : ℝ) :
    eefSingCurve p θ 0 = eefSingAlpha p θ := by rw [eefSingCurve_def]; rfl
private lemma eefSingCurve_one_coord (p : ℝ → ℝ) (θ : ℝ) :
    eefSingCurve p θ 1 = θ := by rw [eefSingCurve_def]; rfl

/-! ### Section 1: Proposition 4.2 for General Planar Curves -/

/-- The singular locus $\Sigma(\mathbb{E}(\mathcal{C})) \subset \mathbb{E}(\mathcal{C})$ of the
extended evolutoids front of a planar curve `f`. -/
def eefSingularLocus (f : ℝ → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x 0 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
          ∃ s : ℝ, EuclideanGeometry.planarSignedCurvature f s ≠ 0 ∧
            WaveFront.IsSingularPoint (eefCurveFront f) (WithLp.toLp 2 ![x 0, s]) ∧
            x = eefCurveFront f (WithLp.toLp 2 ![x 0, s])) ∨
        ((x 0 = 0 ∨ x 0 = Real.pi) ∧
          ∃ s : ℝ, deriv f s = 0 ∧ x = WithLp.toLp 2 ![x 0, f s 0, f s 1])}

/-- Definitional unfolding of `eefSingularLocus`. -/
theorem eefSingularLocus_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    eefSingularLocus f =
      {x | (x 0 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
              ∃ s : ℝ, EuclideanGeometry.planarSignedCurvature f s ≠ 0 ∧
                WaveFront.IsSingularPoint (eefCurveFront f) (WithLp.toLp 2 ![x 0, s]) ∧
                x = eefCurveFront f (WithLp.toLp 2 ![x 0, s])) ∨
            ((x 0 = 0 ∨ x 0 = Real.pi) ∧
              ∃ s : ℝ, deriv f s = 0 ∧ x = WithLp.toLp 2 ![x 0, f s 0, f s 1])} := by rfl

/-- The singular locus is contained in the extended evolutoids front `eefFrontSet f`. -/
theorem eefSingularLocus_subset_eefFrontSet (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    eefSingularLocus f ⊆ eefFrontSet f := fun _ hx ↦ by
  rw [eefSingularLocus_def] at hx; rw [eefFrontSet_def]
  exact hx.elim (fun ⟨hα, s, hκ, _, hx⟩ ↦ Or.inl ⟨hα, s, hκ, hx⟩)
    (fun ⟨hα, s, _, hx⟩ ↦ Or.inr ⟨hα, s, hx⟩)

private lemma deriv_ne_zero_of_planarSignedCurvature_ne_zero
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hκ : EuclideanGeometry.planarSignedCurvature f s ≠ 0) : deriv f s ≠ 0 := fun h0 ↦
  hκ (by rw [EuclideanGeometry.planarSignedCurvature_def, h0, norm_zero]; simp)

/-- The parameterization `eefCurveFront f` is differentiable at `(α, s)` whenever `f` is `C^3` at
`s` with non-vanishing signed curvature. -/
theorem differentiableAt_eefCurveFront {f : ℝ → EuclideanSpace ℝ (Fin 2)} {α s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hκ : EuclideanGeometry.planarSignedCurvature f s ≠ 0) :
    DifferentiableAt ℝ (eefCurveFront f) (WithLp.toLp 2 ![α, s]) := by
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α, s]
  have hreg := deriv_ne_zero_of_planarSignedCurvature_ne_zero hκ
  have hdf : ContDiffAt ℝ 2 (deriv f) s := hf.derivWithin (by norm_num)
  have hdf_diff := hdf.differentiableAt (by norm_num)
  have hddf_diff := (hdf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ht_diff := (EuclideanGeometry.hasDerivAt_planarUnitTangent
    (hf.of_le (by norm_num)) hreg).differentiableAt
  have hκ_diff : DifferentiableAt ℝ (EuclideanGeometry.planarSignedCurvature f) s := by
    rw [show EuclideanGeometry.planarSignedCurvature f = fun u ↦
        (deriv f u 0 * deriv (deriv f) u 1 - deriv f u 1 * deriv (deriv f) u 0) / ‖deriv f u‖ ^ 3
      from funext fun u ↦ by
        rw [EuclideanGeometry.planarSignedCurvature_def, EuclideanGeometry.planarCross_def]]
    exact (((differentiableAt_coord_fin2 hdf_diff 0).mul
        (differentiableAt_coord_fin2 hddf_diff 1)).sub
      ((differentiableAt_coord_fin2 hdf_diff 1).mul
        (differentiableAt_coord_fin2 hddf_diff 0))).div
      ((hdf_diff.norm ℝ hreg).pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))
  have hρ_diff : DifferentiableAt ℝ (radiusOfCurvature f) s := by
    rw [show radiusOfCurvature f = fun u ↦ (EuclideanGeometry.planarSignedCurvature f u)⁻¹
      from funext fun u ↦ radiusOfCurvature_def f u]; exact hκ_diff.inv hκ
  have hq0_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hq1_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hevol_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      evolutoid (p 0) f (p 1)) q := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ evolutoid (p 0) f (p 1)) = fun p ↦ f (p 1) +
        (radiusOfCurvature f (p 1) * Real.sin (p 0)) •
          (Real.cos (p 0) • EuclideanGeometry.planarUnitTangent f (p 1) +
            Real.sin (p 0) •
              EuclideanGeometry.rot90CLM (EuclideanGeometry.planarUnitTangent f (p 1)))
      from funext fun p ↦ by
        rw [evolutoid_def, EuclideanGeometry.planarRot_apply, EuclideanGeometry.rot90CLM_apply]]
    have h3 := ht_diff.comp q hq1_diff
    exact ((hf.differentiableAt (by norm_num)).comp q hq1_diff).add
      (((hρ_diff.comp q hq1_diff).mul (Real.differentiableAt_sin.comp q hq0_diff)).smul
        (((Real.differentiableAt_cos.comp q hq0_diff).smul h3).add
          ((Real.differentiableAt_sin.comp q hq0_diff).smul
            (EuclideanGeometry.rot90CLM.differentiableAt.comp q h3))))
  rw [show eefCurveFront f = fun p ↦ WithLp.toLp 2
      ![p 0, evolutoid (p 0) f (p 1) 0, evolutoid (p 0) f (p 1) 1]
    from funext fun p ↦ eefCurveFront_def f p]
  exact differentiableAt_toLp_fin3 hq0_diff
    (differentiableAt_coord_fin2 hevol_diff 0) (differentiableAt_coord_fin2 hevol_diff 1)

/-- At any `C^3` non-inflection point `s` of `f`, `(α, s)` is a singular point of
`eefCurveFront f` if and only if `deriv (evolutoid α f) s = 0`. -/
theorem isSingularPoint_eefCurveFront_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)} {α s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hκ : EuclideanGeometry.planarSignedCurvature f s ≠ 0) :
    WaveFront.IsSingularPoint (eefCurveFront f) (WithLp.toLp 2 ![α, s]) ↔
      deriv (evolutoid α f) s = 0 := by
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α, s]
  have hdiff := differentiableAt_eefCurveFront (α := α) hf hκ
  have hU0 : WaveFront.partialU (eefCurveFront f) q 0 = 1 := by
    rw [WaveFront.partialU_eq_deriv hdiff]
    have hqeq : (WithLp.toLp 2 ![q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = q := ext_fin2 rfl rfl
    have hslice : DifferentiableAt ℝ (fun u ↦ eefCurveFront f (WithLp.toLp 2 ![u, q 1])) (q 0) :=
      (hqeq ▸ hdiff).comp (q 0)
        (hasDerivAt_toLp_fin2_local (hasDerivAt_id' (q 0))
          (hasDerivAt_const (q 0) (q 1))).differentiableAt
    have hd0 := (hasDerivAt_coord_fin3 hslice.hasDerivAt 0).deriv
    rw [show (fun u ↦ eefCurveFront f (WithLp.toLp 2 ![u, q 1]) 0) = fun u ↦ u
      from funext fun u ↦ by rw [eefCurveFront_zero_coord]; rfl, deriv_id''] at hd0
    exact hd0.symm
  have hV_eq : WaveFront.partialV (eefCurveFront f) q =
      WithLp.toLp 2 ![0, deriv (evolutoid α f) s 0, deriv (evolutoid α f) s 1] := by
    rw [WaveFront.partialV_eq_deriv hdiff]
    have hcomp : DifferentiableAt ℝ (fun v ↦ eefCurveFront f (WithLp.toLp 2 ![α, v])) s :=
      hdiff.comp s
        (hasDerivAt_toLp_fin2_local (hasDerivAt_const s α) (hasDerivAt_id' s)).differentiableAt
    have hevol_s : DifferentiableAt ℝ (evolutoid α f) s := by
      rw [show evolutoid α f = fun v ↦ WithLp.toLp 2
          ![eefCurveFront f (WithLp.toLp 2 ![α, v]) 1, eefCurveFront f (WithLp.toLp 2 ![α, v]) 2]
        from funext fun v ↦ ext_fin2 (by rw [eefCurveFront_one_coord]; rfl)
          (by rw [eefCurveFront_two_coord]; rfl)]
      exact (hasDerivAt_toLp_fin2_local (hasDerivAt_coord_fin3 hcomp.hasDerivAt 1)
        (hasDerivAt_coord_fin3 hcomp.hasDerivAt 2)).differentiableAt
    rw [show (fun v ↦ eefCurveFront f (WithLp.toLp 2 ![q 0, v])) =
        fun v ↦ WithLp.toLp 2 ![α, evolutoid α f v 0, evolutoid α f v 1]
      from funext fun v ↦ ext_fin3 (by rw [eefCurveFront_zero_coord]; rfl)
        (by rw [eefCurveFront_one_coord]; rfl) (by rw [eefCurveFront_two_coord]; rfl)]
    exact (hasDerivAt_toLp_fin3 (hasDerivAt_const s α)
      (hasDerivAt_coord_fin2 hevol_s.hasDerivAt 0)
      (hasDerivAt_coord_fin2 hevol_s.hasDerivAt 1)).deriv
  rw [WaveFront.isSingularPoint_iff]
  refine ⟨fun hnotinj ↦ by_contra fun hne ↦ hnotinj fun v w hvw ↦ ?_, fun h0 hinj ↦ ?_⟩
  · have hsub : fderiv ℝ (eefCurveFront f) q (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    rw [WaveFront.fderiv_eq_partialU_add_partialV] at hsub
    have h0 : (v - w) 0 = 0 := by
      simpa [hU0, hV_eq] using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hsub
    have h1 : (v - w) 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hsub
      exact (smul_eq_zero.mp hsub).resolve_right fun hV0 ↦ hne (ext_fin2
        (by simpa [hV_eq] using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hV0)
        (by simpa [hV_eq] using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hV0))
    exact ext_fin2 (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)
  · have hV0 : WaveFront.partialV (eefCurveFront f) q = 0 := by
      rw [hV_eq, h0]; exact ext_fin3 rfl rfl rfl
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (hinj (a₁ := EuclideanSpace.single 1 1) (a₂ := 0)
        (by rw [map_zero, WaveFront.fderiv_eq_partialU_add_partialV, hV0]; simp))
    simp at this

/-- Along any boundary slice `s ↦ (α, f s)`, the slice curve is singular iff `deriv f s = 0`. -/
theorem deriv_eefBoundarySlice_eq_zero_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)} {α s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun u ↦ (WithLp.toLp 2 ![α, f u 0, f u 1] : EuclideanSpace ℝ (Fin 3))) s = 0 ↔
      deriv f s = 0 := by
  rw [(hasDerivAt_toLp_fin3 (hasDerivAt_const s α)
    (hasDerivAt_coord_fin2 hf.hasDerivAt 0) (hasDerivAt_coord_fin2 hf.hasDerivAt 1)).deriv]
  exact ⟨fun h ↦ ext_fin2
      (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) h)
      (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) h),
    fun h ↦ by rw [h]; exact ext_fin3 rfl rfl rfl⟩

/-- **Proposition 4.2** (``): for any `C^3` planar curve `f`, the projection
$\pi(\Sigma(\mathbb{E}(\mathcal{C})))$ equals $\mathrm{SES}(\mathcal{C})$. -/
theorem extProj_singularSet_eefCurveFront_eq_singularEvolutoidsSet
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ 3 f) :
    extProj '' eefSingularLocus f = singularEvolutoidsSet f := by
  ext x; rw [Set.mem_image, singularEvolutoidsSet_def]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [eefSingularLocus_def] at hy
    rcases hy with ⟨hα, s, hκ, hsing, hy_eq⟩ | ⟨_, s, h0, hy_eq⟩
    · refine Or.inl ⟨y 0, hα, s, hκ,
        (isSingularPoint_eefCurveFront_iff hf.contDiffAt hκ).mp hsing,
        (congr_arg extProj hy_eq).trans (by rw [extProj_eefCurveFront]; rfl)⟩
    · refine Or.inr ⟨s, h0, ?_⟩
      rw [hy_eq]; exact ext_fin2 (by rw [extProj_zero_coord]; rfl) (by rw [extProj_one_coord]; rfl)
  · rintro (⟨α, hα, s, hκ, h0, rfl⟩ | ⟨s, h0, rfl⟩)
    · refine ⟨eefCurveFront f (WithLp.toLp 2 ![α, s]), ?_, by rw [extProj_eefCurveFront]; rfl⟩
      rw [eefSingularLocus_def]; left
      rw [show eefCurveFront f (WithLp.toLp 2 ![α, s]) 0 = α by rw [eefCurveFront_zero_coord]; rfl]
      exact ⟨hα, s, hκ, (isSingularPoint_eefCurveFront_iff hf.contDiffAt hκ).mpr h0, rfl⟩
    · refine ⟨WithLp.toLp 2 ![0, f s 0, f s 1], ?_,
        ext_fin2 (by rw [extProj_zero_coord]; rfl) (by rw [extProj_one_coord]; rfl)⟩
      rw [eefSingularLocus_def]; exact Or.inr ⟨Or.inl rfl, s, h0, rfl⟩

/-! ### Section 2: Wave-Front Structure and Signed Area Density of `eefMap` -/

/-- If `p` is `C^∞`, then `hedgehogRadius p = p + p''` is `C^∞`. -/
theorem contDiff_hedgehogRadius {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (hedgehogRadius p) := by
  rw [show hedgehogRadius p = fun θ ↦ p θ + deriv (deriv p) θ
    from funext fun θ ↦ hedgehogRadius_def p θ]
  exact hp.add (contDiff_deriv_of_infty (contDiff_deriv_of_infty hp))

private noncomputable def eefFactor (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  hedgehogRadius p (q 1) * Real.cos (q 0) + deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)
private noncomputable def eefScale (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2)
private lemma eefScale_pos (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : 0 < eefScale p q :=
  Real.sqrt_pos.mpr (by positivity)
private lemma eefScale_sq (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefScale p q ^ 2 = 1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2 :=
  Real.sq_sqrt (by positivity)
private lemma contDiff_eefFactor {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (eefFactor p) :=
  (((contDiff_hedgehogRadius hp).comp (contDiff_coord_fin2 1)).mul
      (Real.contDiff_cos.comp (contDiff_coord_fin2 0))).add
    (((contDiff_deriv_of_infty (contDiff_hedgehogRadius hp)).comp (contDiff_coord_fin2 1)).mul
      (Real.contDiff_sin.comp (contDiff_coord_fin2 0)))
private lemma contDiff_eefScale {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (eefScale p) :=
  (contDiff_const.add
    ((((contDiff_hedgehogRadius hp).comp (contDiff_coord_fin2 1)).pow 2).mul
      ((Real.contDiff_sin.comp (contDiff_coord_fin2 0)).pow 2))).sqrt (fun _ ↦ by positivity)

/-- The extended evolutoids front map `eefMap p` is `C^∞` for any `C^∞` support function `p`. -/
theorem contDiff_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (eefMap p) := by
  have hρ := contDiff_hedgehogRadius hp; have hp' := contDiff_deriv_of_infty hp
  have hq0 := contDiff_coord_fin2 0; have hq1 := contDiff_coord_fin2 1; have hsum := hq1.add hq0
  rw [show eefMap p = fun q ↦ WithLp.toLp 2
      ![q 0,
        (p (q 1) * Real.cos (q 1) - deriv p (q 1) * Real.sin (q 1)) +
          hedgehogRadius p (q 1) * Real.sin (q 0) * (-Real.sin (q 1 + q 0)),
        (p (q 1) * Real.sin (q 1) + deriv p (q 1) * Real.cos (q 1)) +
          hedgehogRadius p (q 1) * Real.sin (q 0) * Real.cos (q 1 + q 0)]
    from funext fun q ↦ ext_fin3 (by rw [eefMap_zero_coord]; rfl)
      (by rw [eefMap_one_coord, hedgehogEvolutoid_def]; simp)
      (by rw [eefMap_two_coord, hedgehogEvolutoid_def]; simp)]
  exact contDiff_toLp_fin3 hq0
    ((((hp.comp hq1).mul (Real.contDiff_cos.comp hq1)).sub
      ((hp'.comp hq1).mul (Real.contDiff_sin.comp hq1))).add
      (((hρ.comp hq1).mul (Real.contDiff_sin.comp hq0)).mul ((Real.contDiff_sin.comp hsum).neg)))
    ((((hp.comp hq1).mul (Real.contDiff_sin.comp hq1)).add
      ((hp'.comp hq1).mul (Real.contDiff_cos.comp hq1))).add
      (((hρ.comp hq1).mul (Real.contDiff_sin.comp hq0)).mul (Real.contDiff_cos.comp hsum)))

/-- The Legendrian unit normal field `eefNormal p` is `C^∞` for any `C^∞` support function `p`. -/
theorem contDiff_eefNormal {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (eefNormal p) := by
  have hρ := contDiff_hedgehogRadius hp; have hS := contDiff_eefScale hp
  have hq0 := contDiff_coord_fin2 0; have hq1 := contDiff_coord_fin2 1; have hsum := hq1.add hq0
  have hS_ne : ∀ q, eefScale p q ≠ 0 := fun q ↦ (eefScale_pos p q).ne'
  rw [show eefNormal p = fun q ↦ WithLp.toLp 2
      ![-(hedgehogRadius p (q 1) * Real.sin (q 0)) / eefScale p q,
        -Real.cos (q 1 + q 0) / eefScale p q, -Real.sin (q 1 + q 0) / eefScale p q]
    from funext fun q ↦ by rw [eefNormal_def]; rfl]
  exact contDiff_toLp_fin3
    ((((hρ.comp hq1).mul (Real.contDiff_sin.comp hq0)).neg).div hS hS_ne)
    (((Real.contDiff_cos.comp hsum).neg).div hS hS_ne)
    (((Real.contDiff_sin.comp hsum).neg).div hS hS_ne)

private lemma eefNormal_frame (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefNormal p q =
      (-(hedgehogRadius p (q 1) * Real.sin (q 0)) / eefScale p q) • frameE₀ +
        (0 : ℝ) • frameT (q 1 + q 0) + (1 / eefScale p q) • frameN (q 1 + q 0) :=
  ext_fin3 (by rw [eefNormal_def]; simp [frameE₀_zero, frameN_zero, eefScale])
    (by rw [eefNormal_def]; simp [frameE₀_one, frameN_one, eefScale, div_eq_mul_inv, mul_comm])
    (by rw [eefNormal_def]; simp [frameE₀_two, frameN_two, eefScale, div_eq_mul_inv, mul_comm])
private lemma eefMap_decomp (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefMap p q = q 0 • frameE₀ +
      (WithLp.toLp 2 ![0, hedgehogCurve p (q 1) 0, hedgehogCurve p (q 1) 1] :
        EuclideanSpace ℝ (Fin 3)) +
      (hedgehogRadius p (q 1) * Real.sin (q 0)) • frameT (q 1 + q 0) :=
  ext_fin3 (by rw [eefMap_zero_coord]; simp [frameE₀_zero, frameT_zero])
    (by rw [eefMap_one_coord, hedgehogEvolutoid_def]; simp [frameE₀_one, frameT_one])
    (by rw [eefMap_two_coord, hedgehogEvolutoid_def]; simp [frameE₀_two, frameT_two])
private lemma partialU_eefMap_frame {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.partialU (eefMap p) q = (1 : ℝ) • frameE₀ +
      (hedgehogRadius p (q 1) * Real.cos (q 0)) • frameT (q 1 + q 0) +
      (hedgehogRadius p (q 1) * Real.sin (q 0)) • frameN (q 1 + q 0) := by
  rw [WaveFront.partialU_eq_deriv ((contDiff_eefMap hp).differentiable (by simp) q)]
  set c : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![0, hedgehogCurve p (q 1) 0, hedgehogCurve p (q 1) 1]
  rw [show (fun u ↦ eefMap p (WithLp.toLp 2 ![u, q 1])) =
      fun u ↦ u • frameE₀ + c + (hedgehogRadius p (q 1) * Real.sin u) • frameT (q 1 + u)
    from funext fun u ↦ eefMap_decomp p (WithLp.toLp 2 ![u, q 1])]
  exact deriv_eq_of_hasDerivAt
    ((((hasDerivAt_id' (q 0)).smul_const frameE₀).add (hasDerivAt_const (q 0) c)).add
      (((Real.hasDerivAt_sin (q 0)).const_mul (hedgehogRadius p (q 1))).smul
        (hasDerivAt_frameT_const_add (q 1) (q 0)))) (by module)
private lemma partialV_eefMap_frame {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.partialV (eefMap p) q =
      (0 : ℝ) • frameE₀ + eefFactor p q • frameT (q 1 + q 0) + (0 : ℝ) • frameN (q 1 + q 0) := by
  rw [WaveFront.partialV_eq_deriv ((contDiff_eefMap hp).differentiable (by simp) q),
    show (fun v ↦ eefMap p (WithLp.toLp 2 ![q 0, v])) = fun v ↦ q 0 • frameE₀ +
        (WithLp.toLp 2 ![0, hedgehogCurve p v 0, hedgehogCurve p v 1] : EuclideanSpace ℝ (Fin 3)) +
        (hedgehogRadius p v * Real.sin (q 0)) • frameT (v + q 0)
      from funext fun v ↦ eefMap_decomp p (WithLp.toLp 2 ![q 0, v])]
  have hhc := hasDerivAt_hedgehogCurve hp (q 1)
  have hd2 : HasDerivAt
      (fun v ↦ (WithLp.toLp 2 ![0, hedgehogCurve p v 0, hedgehogCurve p v 1] :
        EuclideanSpace ℝ (Fin 3))) (hedgehogRadius p (q 1) • frameT (q 1)) (q 1) :=
    hasDerivAt_eq (hasDerivAt_toLp_fin3 (hasDerivAt_const (q 1) 0)
        (hasDerivAt_coord_fin2 hhc 0) (hasDerivAt_coord_fin2 hhc 1))
      (ext_fin3 (by simp [frameT_zero]) (by simp [frameT_one]) (by simp [frameT_two]))
  have hρ_diff := ((contDiff_hedgehogRadius hp).differentiable (by simp) (q 1)).hasDerivAt
  exact deriv_eq_of_hasDerivAt (((hasDerivAt_const (q 1) (q 0 • frameE₀)).add hd2).add
      ((hρ_diff.mul_const (Real.sin (q 0))).smul (hasDerivAt_frameT_add_const (q 0) (q 1))))
    (by rw [frameT_shift (q 0) (q 1), eefFactor]; module)

/-- Explicit formula for the $\alpha$-partial derivative `partialU (eefMap p) q`. -/
theorem partialU_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.partialU (eefMap p) q =
      WithLp.toLp 2
        ![1,
          hedgehogRadius p (q 1) *
            (Real.cos (q 0) * hedgehogTangent (q 1 + q 0) 0 +
              Real.sin (q 0) * hedgehogNormal (q 1 + q 0) 0),
          hedgehogRadius p (q 1) *
            (Real.cos (q 0) * hedgehogTangent (q 1 + q 0) 1 +
              Real.sin (q 0) * hedgehogNormal (q 1 + q 0) 1)] := by
  rw [partialU_eefMap_frame hp]
  exact ext_fin3 (by simp [frameE₀_zero, frameT_zero, frameN_zero])
    (by simp [frameE₀_one, frameT_one, frameN_one]; ring)
    (by simp [frameE₀_two, frameT_two, frameN_two]; ring)

/-- Explicit formula for the $\theta$-partial derivative `partialV (eefMap p) q`. -/
theorem partialV_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.partialV (eefMap p) q =
      WithLp.toLp 2
        ![0,
          (hedgehogRadius p (q 1) * Real.cos (q 0) +
            deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) * hedgehogTangent (q 1 + q 0) 0,
          (hedgehogRadius p (q 1) * Real.cos (q 0) +
            deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) * hedgehogTangent (q 1 + q 0) 1] := by
  rw [partialV_eefMap_frame hp]
  exact ext_fin3 (by simp [frameT_zero])
    (by simp [frameT_one, eefFactor]) (by simp [frameT_two, eefFactor])

/-- The pair `(eefMap p, eefNormal p)` is a smooth frontal on all of $\mathbb{R}^2$. -/
theorem isFrontalOn_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    WaveFront.IsFrontalOn (eefMap p) (eefNormal p) Set.univ := by
  rw [WaveFront.isFrontalOn_def]
  refine ⟨isOpen_univ, (contDiff_eefMap hp).contDiffOn, (contDiff_eefNormal hp).contDiffOn,
    fun q _ ↦ ⟨?_, by rw [partialU_eefMap_frame hp, eefNormal_frame, inner_frameLin]; ring,
      by rw [partialV_eefMap_frame hp, eefNormal_frame, inner_frameLin]; ring⟩⟩
  have hnsq : ‖eefNormal p q‖ ^ 2 = 1 := by
    rw [eefNormal_frame, norm_sq_frameLin]; field_simp [(eefScale_pos p q).ne']
    linarith [eefScale_sq p q]
  nlinarith [norm_nonneg (eefNormal p q)]

/-- The pair `(eefMap p, eefNormal p)` is a smooth wave front (Legendrian immersion) on all of
$\mathbb{R}^2$ for any `C^∞` support function `p`. -/
theorem isFrontOn_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    WaveFront.IsFrontOn (eefMap p) (eefNormal p) Set.univ := by
  rw [WaveFront.isFrontOn_def]
  refine ⟨isFrontalOn_eefMap hp, fun q _ w hfw hνw ↦ ?_⟩
  have hw0 : w 0 = 0 := by
    rw [WaveFront.fderiv_eq_partialU_add_partialV, partialU_eefMap_frame hp,
      partialV_eefMap_frame hp] at hfw
    simpa [frameE₀_zero, frameT_zero, frameN_zero] using
      congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hfw
  have hν_inner : inner ℝ (WaveFront.partialV (eefNormal p) q) (frameT (q 1 + q 0)) =
      -(1 / eefScale p q) := by
    rw [WaveFront.partialV_eq_deriv ((contDiff_eefNormal hp).differentiable (by simp) q)]
    set sFun : ℝ → ℝ := fun v ↦ eefScale p (WithLp.toLp 2 ![q 0, v])
    have hs_diff : DifferentiableAt ℝ sFun (q 1) :=
      ((contDiff_eefScale hp).differentiable (by simp) _).comp (q 1)
        (hasDerivAt_toLp_fin2_local (hasDerivAt_const (q 1) (q 0))
          (hasDerivAt_id' (q 1))).differentiableAt
    have hs_ne : sFun (q 1) ≠ 0 := (eefScale_pos p (WithLp.toLp 2 ![q 0, q 1])).ne'
    have ha_diff : DifferentiableAt ℝ
        (fun v ↦ -(hedgehogRadius p v * Real.sin (q 0)) / sFun v) (q 1) :=
      ((((contDiff_hedgehogRadius hp).differentiable (by simp) (q 1)).mul_const
        (Real.sin (q 0))).neg).div hs_diff hs_ne
    have hb_diff : DifferentiableAt ℝ (fun v ↦ 1 / sFun v) (q 1) :=
      (differentiableAt_const (1 : ℝ)).div hs_diff hs_ne
    rw [show (fun v ↦ eefNormal p (WithLp.toLp 2 ![q 0, v])) = fun v ↦
        (-(hedgehogRadius p v * Real.sin (q 0)) / sFun v) • frameE₀ +
          (1 / sFun v) • frameN (v + q 0)
      from funext fun v ↦ by simpa [sFun] using eefNormal_frame p (WithLp.toLp 2 ![q 0, v])]
    have hd : deriv (fun v ↦ (-(hedgehogRadius p v * Real.sin (q 0)) / sFun v) • frameE₀ +
          (1 / sFun v) • frameN (v + q 0)) (q 1) =
        deriv (fun v ↦ -(hedgehogRadius p v * Real.sin (q 0)) / sFun v) (q 1) • frameE₀ +
          (-(1 / sFun (q 1))) • frameT (q 1 + q 0) +
          deriv (fun v ↦ 1 / sFun v) (q 1) • frameN (q 1 + q 0) :=
      deriv_eq_of_hasDerivAt ((ha_diff.hasDerivAt.smul_const frameE₀).add
        (hb_diff.hasDerivAt.smul (hasDerivAt_frameN_add_const (q 0) (q 1)))) (by module)
    have hf := isRightHandedFrame3_frame (q 1 + q 0)
    simp only [hd, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      hf.inner_t_n, hf.inner_n_n, hf.inner_b_n, show sFun (q 1) = eefScale p q by
        simp [sFun, eefScale]]; ring
  have hw1 : w 1 = 0 := by
    rw [WaveFront.fderiv_eq_partialU_add_partialV, hw0, zero_smul, zero_add] at hνw
    have h0 : inner ℝ (w 1 • WaveFront.partialV (eefNormal p) q) (frameT (q 1 + q 0)) = 0 := by
      rw [hνw, inner_zero_left]
    rw [inner_smul_left, RCLike.conj_to_real, hν_inner] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (neg_ne_zero.mpr (one_div_ne_zero (eefScale_pos p q).ne'))
  exact ext_fin2 hw0 hw1

/-- Explicit formula for the signed area density $\lambda(\alpha, \theta)$ of `eefMap p`. -/
theorem signedAreaDensity_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q =
      (hedgehogRadius p (q 1) * Real.cos (q 0) +
        deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) *
        Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) := by
  rw [WaveFront.signedAreaDensity_def, partialU_eefMap_frame hp, partialV_eefMap_frame hp,
    eefNormal_frame, tripleProduct3_frameLin]
  change _ = eefFactor p q * eefScale p q
  field_simp [(eefScale_pos p q).ne']; rw [eefScale_sq p q]; ring

/-- Characterization of the singular set $\Sigma \subset \mathbb{R}^2$ of `eefMap p`. -/
theorem isSingularPoint_eefMap_iff {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.IsSingularPoint (eefMap p) q ↔
      hedgehogRadius p (q 1) * Real.cos (q 0) +
        deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) = 0 := by
  rw [(isFrontalOn_eefMap hp).isSingularPoint_iff_signedAreaDensity_eq_zero (Set.mem_univ q),
    signedAreaDensity_eefMap hp]
  exact mul_eq_zero_iff_right (eefScale_pos p q).ne'

/-- Characterization of the positive region $M^+ = \{\lambda > 0\}$ of `eefMap p`. -/
theorem signedAreaDensity_eefMap_pos_iff {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    0 < WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q ↔
      0 < hedgehogRadius p (q 1) * Real.cos (q 0) +
        deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) := by
  rw [signedAreaDensity_eefMap hp]; exact mul_pos_iff_of_pos_right (eefScale_pos p q)

/-- Characterization of the negative region $M^- = \{\lambda < 0\}$ of `eefMap p`. -/
theorem signedAreaDensity_eefMap_neg_iff {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q < 0 ↔
      hedgehogRadius p (q 1) * Real.cos (q 0) +
        deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) < 0 := by
  rw [signedAreaDensity_eefMap hp]
  have hs : 0 < Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) := eefScale_pos p q
  exact ⟨fun h ↦ by by_contra hle; push Not at hle; exact not_lt_of_ge (mul_nonneg hle hs.le) h,
    fun h ↦ mul_neg_of_neg_of_pos h hs⟩

/-- At any singular point `q` of `eefMap p`, the kernel of `fderiv ℝ (eefMap p) q` is spanned by
`EuclideanSpace.single 1 1` ($\partial/\partial\theta$). -/
theorem fderiv_eefMap_eq_zero_iff_of_singular {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : EuclideanSpace ℝ (Fin 2)} (hsing : WaveFront.IsSingularPoint (eefMap p) q)
    (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (eefMap p) q w = 0 ↔ w 0 = 0 := by
  have hA : eefFactor p q = 0 := (isSingularPoint_eefMap_iff hp q).mp hsing
  have hV : WaveFront.partialV (eefMap p) q = 0 := by rw [partialV_eefMap_frame hp, hA]; simp
  rw [WaveFront.fderiv_eq_partialU_add_partialV, hV, smul_zero, add_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  rw [partialU_eefMap_frame hp] at h
  simpa [frameE₀_zero, frameT_zero, frameN_zero] using
    congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h

/-- Every singular point `q` of `eefMap p` with $\rho(\theta)^2 + \rho'(\theta)^2 > 0$ is
non-degenerate. -/
theorem isNonDegenerateSingularPoint_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < hedgehogRadius p (q 1) ^ 2 + deriv (hedgehogRadius p) (q 1) ^ 2)
    (hsing : WaveFront.IsSingularPoint (eefMap p) q) :
    WaveFront.IsNonDegenerateSingularPoint (eefMap p) (eefNormal p) q := by
  have hA0 : eefFactor p q = 0 := (isSingularPoint_eefMap_iff hp q).mp hsing
  rw [WaveFront.isNonDegenerateSingularPoint_iff]
  refine ⟨(isFrontalOn_eefMap hp).isSingularPoint_iff_signedAreaDensity_eq_zero
    (Set.mem_univ q) |>.mp hsing, ?_⟩
  have hA_diff := (contDiff_eefFactor hp).differentiable (by simp) q
  have hS_diff := (contDiff_eefScale hp).differentiable (by simp) q
  have hAU : WaveFront.partialU (eefFactor p) q =
      -hedgehogRadius p (q 1) * Real.sin (q 0) +
        deriv (hedgehogRadius p) (q 1) * Real.cos (q 0) := by
    rw [WaveFront.partialU_eq_deriv hA_diff]
    exact deriv_eq_of_hasDerivAt
      (((Real.hasDerivAt_cos (q 0)).const_mul (hedgehogRadius p (q 1))).add
        ((Real.hasDerivAt_sin (q 0)).const_mul (deriv (hedgehogRadius p) (q 1)))) (by ring)
  have hU_ne : WaveFront.partialU (WaveFront.signedAreaDensity (eefMap p) (eefNormal p)) q ≠ 0 := by
    rw [show WaveFront.signedAreaDensity (eefMap p) (eefNormal p) =
        fun x ↦ eefFactor p x * eefScale p x from funext fun x ↦ signedAreaDensity_eefMap hp x,
      WaveFront.partialU_mul hA_diff hS_diff, hA0, zero_mul, add_zero, hAU]
    have hsq : (-hedgehogRadius p (q 1) * Real.sin (q 0) +
        deriv (hedgehogRadius p) (q 1) * Real.cos (q 0)) ^ 2 =
        hedgehogRadius p (q 1) ^ 2 + deriv (hedgehogRadius p) (q 1) ^ 2 := by
      have hA0' : hedgehogRadius p (q 1) * Real.cos (q 0) +
          deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) = 0 := hA0
      nlinarith [hA0', Real.sin_sq_add_cos_sq (q 0)]
    refine mul_ne_zero (fun h0 ↦ ?_) (eefScale_pos p q).ne'
    rw [h0, zero_pow two_ne_zero] at hsq; linarith
  intro hf0; apply hU_ne; rw [WaveFront.partialU_def, hf0]; simp

/-- Non-degeneracy of singular points of `eefMap p` for a generic $k$-hedgehog. -/
theorem isNonDegenerateSingularPoint_eefMap_of_generic {m : ℕ} {p : ℝ → ℝ}
    (hgen : IsGenericHedgehog m p)
    {q : EuclideanSpace ℝ (Fin 2)} (hsing : WaveFront.IsSingularPoint (eefMap p) q) :
    WaveFront.IsNonDegenerateSingularPoint (eefMap p) (eefNormal p) q :=
  isNonDegenerateSingularPoint_eefMap hgen.contDiff (hgen.radius_sq_add_deriv_sq_pos (q 1)) hsing

/-- At any boundary singular point (`q 0 = 0` or `q 0 = π`) where $\rho^2 + \rho'^2 > 0$,
$\rho(\theta) = 0$, $\rho'(\theta) \neq 0$, and `EuclideanSpace.single 1 1` is a null vector. -/
theorem boundary_singular_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < hedgehogRadius p (q 1) ^ 2 + deriv (hedgehogRadius p) (q 1) ^ 2)
    (hb : q 0 = 0 ∨ q 0 = Real.pi) (hsing : WaveFront.IsSingularPoint (eefMap p) q) :
    hedgehogRadius p (q 1) = 0 ∧ deriv (hedgehogRadius p) (q 1) ≠ 0 ∧
      fderiv ℝ (eefMap p) q (EuclideanSpace.single 1 1) = 0 := by
  have hA0 := (isSingularPoint_eefMap_iff hp q).mp hsing
  have hρ0 : hedgehogRadius p (q 1) = 0 := by
    rcases hb with h0 | hπ <;> [rw [h0, Real.cos_zero, Real.sin_zero] at hA0;
      rw [hπ, Real.cos_pi, Real.sin_pi] at hA0] <;> linarith
  refine ⟨hρ0, fun h0 ↦ by rw [hρ0, h0] at hpos; norm_num at hpos,
    (fderiv_eefMap_eq_zero_iff_of_singular hp hsing _).mpr (by simp)⟩

/-- Boundary singular point characterization for a generic $k$-hedgehog. -/
theorem boundary_singular_eefMap_of_generic {m : ℕ} {p : ℝ → ℝ}
    (hgen : IsGenericHedgehog m p)
    {q : EuclideanSpace ℝ (Fin 2)} (hb : q 0 = 0 ∨ q 0 = Real.pi)
    (hsing : WaveFront.IsSingularPoint (eefMap p) q) :
    hedgehogRadius p (q 1) = 0 ∧ deriv (hedgehogRadius p) (q 1) ≠ 0 ∧
      fderiv ℝ (eefMap p) q (EuclideanSpace.single 1 1) = 0 :=
  boundary_singular_eefMap hgen.contDiff (hgen.radius_sq_add_deriv_sq_pos (q 1)) hb hsing

/-- Sine of the singular angle `eefSingAlpha p θ` when `hedgehogRadius p θ ≠ 0`. -/
theorem sin_eefSingAlpha {p : ℝ → ℝ} {θ : ℝ} (hρ : hedgehogRadius p θ ≠ 0) :
    Real.sin (eefSingAlpha p θ) =
      |hedgehogRadius p θ| /
        Real.sqrt (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) := by
  rw [eefSingAlpha_def, Real.sin_pi_div_two_sub, Real.cos_arctan,
    show 1 + (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ)) ^ 2 =
      (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) / hedgehogRadius p θ ^ 2
      by field_simp [hρ],
    Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, one_div_div]

/-- Cosine of the singular angle `eefSingAlpha p θ` expressed via its sine. -/
theorem cos_eefSingAlpha (p : ℝ → ℝ) (θ : ℝ) :
    Real.cos (eefSingAlpha p θ) =
      -(deriv (hedgehogRadius p) θ / hedgehogRadius p θ) * Real.sin (eefSingAlpha p θ) := by
  rw [eefSingAlpha_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.sin_arctan, Real.cos_arctan]; ring

/-- For any smooth hedgehog `p`, `eefSingCurve p θ` is singular whenever
`hedgehogRadius p θ ≠ 0`. -/
theorem eefSingCurve_isSingular {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) : WaveFront.IsSingularPoint (eefMap p) (eefSingCurve p θ) := by
  rw [isSingularPoint_eefMap_iff hp, eefSingCurve_zero_coord, eefSingCurve_one_coord,
    cos_eefSingAlpha p θ]; field_simp [hρ]; ring

/-- **Proposition 4.2 (hedgehog form)**: for any `C^∞` support function `p`, the projection of the
singular set of `eefMap p` on $[0, \pi] \times \mathbb{R}$ equals the hedgehog singular evolutoids
set. -/
theorem extProj_singularSet_eefMap_eq_hedgehog {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    extProj ''
      {x | ∃ q : EuclideanSpace ℝ (Fin 2),
        q 0 ∈ Set.Icc (0 : ℝ) Real.pi ∧
        WaveFront.IsSingularPoint (eefMap p) q ∧
        x = eefMap p q} =
      {x | ∃ θ : ℝ, hedgehogRadius p θ ≠ 0 ∧ x = hedgehogEvolutoid p (eefSingAlpha p θ) θ} ∪
      {x | ∃ θ : ℝ, hedgehogRadius p θ = 0 ∧ x = hedgehogCurve p θ} := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨_, ⟨q, hα, hsing, rfl⟩, rfl⟩
    rw [extProj_eefMap]
    have hA0 := (isSingularPoint_eefMap_iff hp q).mp hsing
    by_cases hρ : hedgehogRadius p (q 1) = 0
    · exact Or.inr ⟨q 1, hρ, by rw [hedgehogEvolutoid_def, hρ, zero_mul, zero_smul, add_zero]⟩
    · refine Or.inl ⟨q 1, hρ, ?_⟩
      have hα_mem : q 0 ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨lt_of_le_of_ne hα.1 fun h0 ↦ by
            rw [← h0, Real.cos_zero, Real.sin_zero] at hA0; apply hρ; linarith,
         lt_of_le_of_ne hα.2 fun hπ ↦ by
            rw [hπ, Real.cos_pi, Real.sin_pi] at hA0; apply hρ; linarith⟩
      have htan : Real.tan (Real.pi / 2 - q 0) =
          -(deriv (hedgehogRadius p) (q 1) / hedgehogRadius p (q 1)) := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
        field_simp [(Real.sin_pos_of_pos_of_lt_pi hα_mem.1 hα_mem.2).ne', hρ]; linarith
      rw [show q 0 = eefSingAlpha p (q 1) by
        rw [eefSingAlpha_def, ← htan,
          Real.arctan_tan (by linarith [hα_mem.2]) (by linarith [hα_mem.1])]; ring]
  · rintro (⟨θ, hρ, rfl⟩ | ⟨θ, hρ, rfl⟩)
    · refine ⟨eefMap p (eefSingCurve p θ),
        ⟨eefSingCurve p θ, ?_, eefSingCurve_isSingular hp hρ, rfl⟩,
        by rw [extProj_eefMap, eefSingCurve_zero_coord, eefSingCurve_one_coord]⟩
      rw [eefSingCurve_zero_coord]
      exact ⟨(eefSingAlpha_mem_Ioo p θ).1.le, (eefSingAlpha_mem_Ioo p θ).2.le⟩
    · refine ⟨eefMap p (WithLp.toLp 2 ![0, θ]),
        ⟨WithLp.toLp 2 ![0, θ], ⟨le_rfl, Real.pi_pos.le⟩,
          by rw [isSingularPoint_eefMap_iff hp]; simp [hρ], rfl⟩,
        by rw [extProj_eefMap, hedgehogEvolutoid_def]; simp [hρ]⟩

/-! ### Section 3: Geodesic Curvature of Constant-Angle Slices (Lemma 4.3) -/

/-- The constant-angle slice curve $\theta \mapsto (\alpha, \theta)$ in the parameter domain of
`eefMap p`. -/
def sliceCurve (α : ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α, θ]

/-- Definitional unfolding of `sliceCurve`. -/
theorem sliceCurve_def (α θ : ℝ) : sliceCurve α θ = WithLp.toLp 2 ![α, θ] := by rfl

/-- First coordinate of `sliceCurve`. -/
@[simp] theorem sliceCurve_zero_coord (α θ : ℝ) : sliceCurve α θ 0 = α := by rfl

/-- Second coordinate of `sliceCurve`. -/
@[simp] theorem sliceCurve_one_coord (α θ : ℝ) : sliceCurve α θ 1 = θ := by rfl

private lemma hasDerivAt_eefMap_sliceCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (α θ : ℝ) :
    HasDerivAt (eefMap p ∘ sliceCurve α)
      ((hedgehogRadius p θ * Real.cos α + deriv (hedgehogRadius p) θ * Real.sin α) •
        frameT (θ + α)) θ := by
  have hdiff := (contDiff_eefMap hp).differentiable (by simp) (sliceCurve α θ)
  have hlin : HasDerivAt (sliceCurve α) (EuclideanSpace.single 1 1) θ := by
    rw [show sliceCurve α = fun t ↦ WithLp.toLp 2 ![α, t] from funext fun t ↦ sliceCurve_def α t]
    exact hasDerivAt_eq (hasDerivAt_toLp_fin2_local (hasDerivAt_const θ α) (hasDerivAt_id' θ))
      (ext_fin2 (by simp) (by simp))
  have hV := partialV_eefMap_frame hp (sliceCurve α θ)
  rw [WaveFront.partialV_def] at hV
  simpa [hV, eefFactor] using hdiff.hasFDerivAt.comp_hasDerivAt θ hlin

/-- Speed of the constant-angle slice $\theta \mapsto \mathfrak{F}(\alpha, \theta)$. -/
theorem norm_deriv_eefMap_sliceCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (α θ : ℝ) :
    ‖deriv (eefMap p ∘ sliceCurve α) θ‖ =
      |hedgehogRadius p θ * Real.cos α + deriv (hedgehogRadius p) θ * Real.sin α| := by
  rw [(hasDerivAt_eefMap_sliceCurve hp α θ).deriv, norm_smul, Real.norm_eq_abs,
    (isRightHandedFrame3_frame (θ + α)).norm_n, mul_one]

/-- **Lemma 4.3, eq. (4.5)** (``, ``): the
$\mathcal{E}^{\mathfrak{F}}$-geodesic curvature of a constant-angle slice $\{\alpha\} \times S^1$
at a non-singular point $(\alpha, \theta)$. -/
theorem frontGeodesicCurvature_sliceCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {α θ : ℝ}
    (hns : hedgehogRadius p θ * Real.cos α + deriv (hedgehogRadius p) θ * Real.sin α ≠ 0) :
    frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve α) θ =
      -(hedgehogRadius p θ * Real.sin α) /
        (Real.sqrt (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) *
          |hedgehogRadius p θ * Real.cos α + deriv (hedgehogRadius p) θ * Real.sin α|) := by
  set A : ℝ → ℝ := fun t ↦
    hedgehogRadius p t * Real.cos α + deriv (hedgehogRadius p) t * Real.sin α
  have hρ := contDiff_hedgehogRadius hp
  have hA_diff : DifferentiableAt ℝ A θ :=
    ((hρ.differentiable (by simp) θ).mul_const _).add
      (((contDiff_deriv_of_infty hρ).differentiable (by simp) θ).mul_const _)
  have hd2 : iteratedDeriv 2 (eefMap p ∘ sliceCurve α) θ =
      (0 : ℝ) • frameE₀ + deriv A θ • frameT (θ + α) + A θ • frameN (θ + α) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (eefMap p ∘ sliceCurve α) = fun t ↦ A t • frameT (t + α)
        from funext fun t ↦ (hasDerivAt_eefMap_sliceCurve hp α t).deriv]
    exact deriv_eq_of_hasDerivAt (hA_diff.hasDerivAt.smul (hasDerivAt_frameT_add_const α θ))
      (by module)
  have hd1 : deriv (eefMap p ∘ sliceCurve α) θ =
      (0 : ℝ) • frameE₀ + A θ • frameT (θ + α) + (0 : ℝ) • frameN (θ + α) := by
    rw [(hasDerivAt_eefMap_sliceCurve hp α θ).deriv]; module
  rw [frontGeodesicCurvature_def, norm_deriv_eefMap_sliceCurve hp α θ, hd1, hd2,
    eefNormal_frame p (sliceCurve α θ), sliceCurve_zero_coord, sliceCurve_one_coord,
    tripleProduct3_frameLin]
  have hAabs_ne : |A θ| ≠ 0 := abs_ne_zero.mpr hns
  change _ / |A θ| ^ 3 =
    -(hedgehogRadius p θ * Real.sin α) / (eefScale p (sliceCurve α θ) * |A θ|)
  field_simp [hAabs_ne, (eefScale_pos p (sliceCurve α θ)).ne']
  rw [sq_abs (A θ)]; ring

/-- **Lemma 4.3, eq. (4.6)** (``): the geodesic curvature 1-form
$\hat\kappa_{g,\alpha}\,\mathrm{d}\tau$ along a constant-angle slice $\{\alpha\} \times S^1$. -/
theorem frontGeodesicCurvature_mul_speed_sliceCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {α θ : ℝ}
    (hns : hedgehogRadius p θ * Real.cos α + deriv (hedgehogRadius p) θ * Real.sin α ≠ 0) :
    frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve α) θ *
        ‖deriv (eefMap p ∘ sliceCurve α) θ‖ =
      -(hedgehogRadius p θ * Real.sin α) /
        Real.sqrt (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) := by
  rw [frontGeodesicCurvature_sliceCurve hp hns, norm_deriv_eefMap_sliceCurve hp α θ,
    div_mul_eq_mul_div, mul_comm (Real.sqrt _), ← div_div,
    mul_div_cancel_right₀ _ (abs_ne_zero.mpr hns)]

/-- At the boundary $\alpha = 0$, the geodesic curvature of the slice vanishes. -/
theorem frontGeodesicCurvature_sliceCurve_zero {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve 0) θ = 0 := by
  rw [frontGeodesicCurvature_sliceCurve hp (by simpa using hρ)]; simp

/-- At the boundary $\alpha = \pi$, the geodesic curvature of the slice vanishes. -/
theorem frontGeodesicCurvature_sliceCurve_pi {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve Real.pi) θ = 0 := by
  rw [frontGeodesicCurvature_sliceCurve hp (by simpa using hρ)]; simp

/-! ### Section 4: Singular Curvature Along the Singular Curve (Lemma 4.4, Repaired) -/

/-- The positively oriented null vector field $\eta(\theta)$ along `eefSingCurve p`, pointing in
the kernel direction $\partial/\partial\theta = (0, 1)$ with sign matching $\alpha'(\theta)$. -/
noncomputable def eefNullField (p : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![0, Real.sign (hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
      deriv (hedgehogRadius p) θ ^ 2)]

/-- Definitional unfolding of `eefNullField`. -/
theorem eefNullField_def (p : ℝ → ℝ) (θ : ℝ) :
    eefNullField p θ =
      WithLp.toLp 2
        ![0, Real.sign (hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
          deriv (hedgehogRadius p) θ ^ 2)] := by rfl

/-- First coordinate of `eefNullField`. -/
@[simp] theorem eefNullField_zero_coord (p : ℝ → ℝ) (θ : ℝ) : eefNullField p θ 0 = 0 := by rfl

/-- Second coordinate of `eefNullField`. -/
@[simp] theorem eefNullField_one_coord (p : ℝ → ℝ) (θ : ℝ) :
    eefNullField p θ 1 =
      Real.sign (hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
        deriv (hedgehogRadius p) θ ^ 2) := by rfl

/-- Derivative of the singular angle $\alpha(\theta) = \mathrm{arccot}(-\rho'(\theta)/\rho(\theta))$
wherever $\rho(\theta) \neq 0$. -/
theorem hasDerivAt_eefSingAlpha {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    HasDerivAt (eefSingAlpha p)
      ((hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
          deriv (hedgehogRadius p) θ ^ 2) /
        (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2)) θ := by
  have hρ_c := contDiff_hedgehogRadius hp
  have hdρ := (hρ_c.differentiable (by simp) θ).hasDerivAt
  have hdρ' := ((contDiff_deriv_of_infty hρ_c).differentiable (by simp) θ).hasDerivAt
  rw [show eefSingAlpha p =
      fun t ↦ Real.pi / 2 - Real.arctan (-(deriv (hedgehogRadius p) t / hedgehogRadius p t))
    from funext fun t ↦ eefSingAlpha_def p t]
  have hden : hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2 ≠ 0 := by
    have : 0 < hedgehogRadius p θ ^ 2 := sq_pos_of_ne_zero hρ; positivity
  have h1 : 1 + (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ)) ^ 2 ≠ 0 := by positivity
  exact hasDerivAt_eq ((hasDerivAt_const θ (Real.pi / 2)).sub
      ((Real.hasDerivAt_arctan _).comp θ (hdρ'.div hdρ hρ).neg))
    (by field_simp [hρ, hden, h1]; ring)

/-- Formula for `deriv (eefSingAlpha p) θ` whenever `hedgehogRadius p θ ≠ 0`. -/
theorem deriv_eefSingAlpha {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    deriv (eefSingAlpha p) θ =
      (hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
        deriv (hedgehogRadius p) θ ^ 2) /
      (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :=
  (hasDerivAt_eefSingAlpha hp hρ).deriv

private lemma hasDerivAt_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    HasDerivAt (eefSingCurve p) (WithLp.toLp 2 ![deriv (eefSingAlpha p) θ, 1]) θ := by
  rw [show eefSingCurve p = fun t ↦ WithLp.toLp 2 ![eefSingAlpha p t, t]
    from funext fun t ↦ eefSingCurve_def p t, deriv_eefSingAlpha hp hρ]
  exact hasDerivAt_toLp_fin2_local (hasDerivAt_eefSingAlpha hp hρ) (hasDerivAt_id' θ)

/-- At any $A_2$-point (`ρ θ ≠ 0` and `ρ' θ ^ 2 - ρ θ * ρ'' θ ≠ 0`), `(γ'(θ), η(θ))` is positively
oriented. -/
theorem planarCross_deriv_eefSingCurve_eefNullField_pos {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0)
    (hA2 : deriv (hedgehogRadius p) θ ^ 2 -
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0) :
    0 < EuclideanGeometry.planarCross (deriv (eefSingCurve p) θ) (eefNullField p θ) := by
  rw [(hasDerivAt_eefSingCurve hp hρ).deriv, deriv_eefSingAlpha hp hρ,
    EuclideanGeometry.planarCross_def]
  set num := hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
    deriv (hedgehogRadius p) θ ^ 2
  have hden_pos : 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2 := by
    have : 0 < hedgehogRadius p θ ^ 2 := sq_pos_of_ne_zero hρ; positivity
  change (num / (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2)) * Real.sign num -
    1 * 0 > 0
  rw [mul_zero, sub_zero, div_mul_eq_mul_div]
  exact div_pos (mul_sign_pos_of_ne_zero fun h ↦ hA2 (by linarith)) hden_pos

/-- The null vector field `eefNullField p θ` lies in the kernel of
`fderiv ℝ (eefMap p) (eefSingCurve p θ)`. -/
theorem fderiv_eefMap_eefNullField_eq_zero {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    fderiv ℝ (eefMap p) (eefSingCurve p θ) (eefNullField p θ) = 0 :=
  (fderiv_eefMap_eq_zero_iff_of_singular hp (eefSingCurve_isSingular hp hρ) _).mpr rfl

/-- At any $A_2$-point, the sign of $\mathrm{d}\lambda(\eta)$ equals $\mathrm{sgn}(\rho(\theta))$
(not identically $+1$). -/
theorem sign_fderiv_signedAreaDensity_eefNullField {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0)
    (hA2 : deriv (hedgehogRadius p) θ ^ 2 -
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0) :
    Real.sign (fderiv ℝ (WaveFront.signedAreaDensity (eefMap p) (eefNormal p))
        (eefSingCurve p θ) (eefNullField p θ)) =
      Real.sign (hedgehogRadius p θ) := by
  have hA_diff := (contDiff_eefFactor hp).differentiable (by simp) (eefSingCurve p θ)
  have hS_diff := (contDiff_eefScale hp).differentiable (by simp) (eefSingCurve p θ)
  have hA0 : eefFactor p (eefSingCurve p θ) = 0 :=
    (isSingularPoint_eefMap_iff hp _).mp (eefSingCurve_isSingular hp hρ)
  have hAV : WaveFront.partialV (eefFactor p) (eefSingCurve p θ) =
      deriv (hedgehogRadius p) θ * Real.cos (eefSingAlpha p θ) +
        deriv (deriv (hedgehogRadius p)) θ * Real.sin (eefSingAlpha p θ) := by
    rw [WaveFront.partialV_eq_deriv hA_diff]
    have hρ_c := contDiff_hedgehogRadius hp
    have hd : HasDerivAt (fun v ↦ hedgehogRadius p v * Real.cos (eefSingAlpha p θ) +
        deriv (hedgehogRadius p) v * Real.sin (eefSingAlpha p θ))
        (deriv (hedgehogRadius p) θ * Real.cos (eefSingAlpha p θ) +
          deriv (deriv (hedgehogRadius p)) θ * Real.sin (eefSingAlpha p θ)) θ :=
      ((hρ_c.differentiable (by simp) θ).hasDerivAt.mul_const _).add
        (((contDiff_deriv_of_infty hρ_c).differentiable (by simp) θ).hasDerivAt.mul_const _)
    simpa [eefFactor, eefSingCurve_zero_coord, eefSingCurve_one_coord] using hd.deriv
  set r := hedgehogRadius p θ; set r' := deriv (hedgehogRadius p) θ
  set r'' := deriv (deriv (hedgehogRadius p)) θ; have hr_ne : r ≠ 0 := hρ
  have hval : fderiv ℝ (WaveFront.signedAreaDensity (eefMap p) (eefNormal p))
      (eefSingCurve p θ) (eefNullField p θ) =
      ((r * r'' - r' ^ 2) * Real.sign (r * r'' - r' ^ 2) * Real.sin (eefSingAlpha p θ) *
        eefScale p (eefSingCurve p θ)) / r := by
    rw [WaveFront.fderiv_eq_partialU_add_partialV, eefNullField_zero_coord, zero_smul, zero_add,
      eefNullField_one_coord,
      show WaveFront.signedAreaDensity (eefMap p) (eefNormal p) =
          fun x ↦ eefFactor p x * eefScale p x
        from funext fun x ↦ signedAreaDensity_eefMap hp x,
      WaveFront.partialV_mul hA_diff hS_diff, hA0, zero_mul, add_zero, hAV, cos_eefSingAlpha p θ]
    simp only [smul_eq_mul]
    change Real.sign (r * r'' - r' ^ 2) *
        ((r' * (-(r' / r) * Real.sin (eefSingAlpha p θ)) + r'' * Real.sin (eefSingAlpha p θ)) *
          eefScale p (eefSingCurve p θ)) = _
    field_simp [hr_ne]; ring
  rw [hval]
  have hprod_pos := mul_sign_pos_of_ne_zero (x := r * r'' - r' ^ 2) fun h ↦ hA2 (by linarith)
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (eefSingAlpha_mem_Ioo p θ).1
    (eefSingAlpha_mem_Ioo p θ).2
  have hS_pos := eefScale_pos p (eefSingCurve p θ)
  have hpos : 0 < (r * r'' - r' ^ 2) * Real.sign (r * r'' - r' ^ 2) *
      Real.sin (eefSingAlpha p θ) * eefScale p (eefSingCurve p θ) := by positivity
  rcases lt_or_gt_of_ne hr_ne with h | h <;>
    [rw [Real.sign_of_neg (div_neg_of_pos_of_neg hpos h), Real.sign_of_neg h];
     rw [Real.sign_of_pos (div_pos hpos h), Real.sign_of_pos h]]

private lemma hasDerivAt_eefMap_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    HasDerivAt (eefMap p ∘ eefSingCurve p)
      (deriv (eefSingAlpha p) θ •
        ((1 : ℝ) • frameE₀ +
          (hedgehogRadius p θ * Real.cos (eefSingAlpha p θ)) • frameT (θ + eefSingAlpha p θ) +
          (hedgehogRadius p θ * Real.sin (eefSingAlpha p θ)) • frameN (θ + eefSingAlpha p θ)))
      θ := by
  have hdiff := (contDiff_eefMap hp).differentiable (by simp) (eefSingCurve p θ)
  have hV0 : WaveFront.partialV (eefMap p) (eefSingCurve p θ) = 0 := by
    rw [partialV_eefMap_frame hp,
      show eefFactor p (eefSingCurve p θ) = 0
        from (isSingularPoint_eefMap_iff hp _).mp (eefSingCurve_isSingular hp hρ)]; simp
  refine hasDerivAt_eq (hdiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_eefSingCurve hp hρ)) ?_
  rw [WaveFront.fderiv_eq_partialU_add_partialV, hV0, smul_zero, add_zero,
    partialU_eefMap_frame hp, eefSingCurve_zero_coord, eefSingCurve_one_coord]; rfl

/-- Speed of the image of the singular curve
$\hat\gamma(\theta) = \mathfrak{F}(\alpha(\theta), \theta)$. -/
theorem norm_deriv_eefMap_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    ‖deriv (eefMap p ∘ eefSingCurve p) θ‖ =
      |deriv (hedgehogRadius p) θ ^ 2 -
        hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ| *
        Real.sqrt (1 + hedgehogRadius p θ ^ 2) /
        (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) := by
  rw [(hasDerivAt_eefMap_eefSingCurve hp hρ).deriv, norm_smul, Real.norm_eq_abs,
    deriv_eefSingAlpha hp hρ]
  have hW_norm : ‖(1 : ℝ) • frameE₀ +
      (hedgehogRadius p θ * Real.cos (eefSingAlpha p θ)) • frameT (θ + eefSingAlpha p θ) +
      (hedgehogRadius p θ * Real.sin (eefSingAlpha p θ)) • frameN (θ + eefSingAlpha p θ)‖ =
      Real.sqrt (1 + hedgehogRadius p θ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_frameLin]
    congr 1; nlinarith [Real.sin_sq_add_cos_sq (eefSingAlpha p θ)]
  have hden_pos : 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2 := by
    have : 0 < hedgehogRadius p θ ^ 2 := sq_pos_of_ne_zero hρ; positivity
  rw [hW_norm, abs_div, abs_of_pos hden_pos,
    ← abs_neg (hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
      deriv (hedgehogRadius p) θ ^ 2)]; ring_nf

private lemma tripleProduct3_eefSingCurve_alg {r r' r'' c sn s α' : ℝ} (hr : r ≠ 0)
    (hs_ne : s ≠ 0) (hsin : sn = |r| / Real.sqrt (r ^ 2 + r' ^ 2)) (hcos : c = -(r' / r) * sn)
    (hα' : α' = (r * r'' - r' ^ 2) / (r ^ 2 + r' ^ 2))
    (hs : s = Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2) / Real.sqrt (r ^ 2 + r' ^ 2))
    (hsc : sn ^ 2 + c ^ 2 = 1) :
    let u := r * c; let v := r * sn; let u' := r' * c - r * sn * α'
    let v' := r' * sn + r * c * α'; let φ' := 1 + α'
    (1 : ℝ) * ((u' - v * φ') * (1 / s) - (v' + u * φ') * 0) -
        u * (0 * (1 / s) - (v' + u * φ') * (-v / s)) +
        v * (0 * 0 - (u' - v * φ') * (-v / s)) =
      -Real.sign r *
        (r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r'') /
        ((r ^ 2 + r' ^ 2) * Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2)) := by
  intro u v u' v' φ'
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hD_pos : 0 < r ^ 2 + r' ^ 2 := by positivity
  have hQ_pos : 0 < r ^ 2 + r ^ 4 + r' ^ 2 := by positivity
  have hstep1 : (1 : ℝ) * ((u' - v * φ') * (1 / s) - (v' + u * φ') * 0) -
        u * (0 * (1 / s) - (v' + u * φ') * (-v / s)) +
        v * (0 * 0 - (u' - v * φ') * (-v / s)) =
      (r' * c - r * sn * (1 + r ^ 2) * (1 + 2 * α')) / s := by
    simp only [one_mul, mul_zero, sub_zero, zero_mul, zero_sub]
    field_simp [hs_ne]; dsimp only [u, v, u', v', φ']
    have hring : (r' * c - r * sn * α' - r * sn * (1 + α')) -
          r * sn * (r * c) * (r' * sn + r * c * α' + (1 + α') * (r * c)) +
          (r * sn) ^ 2 * (r' * c - r * sn * α' - r * sn * (1 + α')) =
        r' * c - r * sn * (1 + 2 * α') - r ^ 3 * sn * (1 + 2 * α') * (sn ^ 2 + c ^ 2) := by ring
    rw [hring, hsc]; ring
  rw [hstep1, hcos, hsin, hα', hs, ← abs_div_self_eq_sign hr]
  field_simp [hr, hD_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne', (Real.sqrt_pos.mpr hQ_pos).ne']
  ring

private lemma tripleProduct3_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    let r := hedgehogRadius p θ; let r' := deriv (hedgehogRadius p) θ
    let r'' := deriv (deriv (hedgehogRadius p)) θ
    InnerProductGeometry.tripleProduct3 (deriv (eefMap p ∘ eefSingCurve p) θ)
        (iteratedDeriv 2 (eefMap p ∘ eefSingCurve p) θ) (eefNormal p (eefSingCurve p θ)) =
      deriv (eefSingAlpha p) θ ^ 2 *
        (-Real.sign r *
          (r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r'') /
          ((r ^ 2 + r' ^ 2) * Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2))) := by
  intro r r' r''
  have hr_ne : r ≠ 0 := hρ; set α := eefSingAlpha p; set α' := deriv α θ
  set D := r ^ 2 + r' ^ 2; set Q := r ^ 2 + r ^ 4 + r' ^ 2; set s := eefScale p (eefSingCurve p θ)
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    (1 : ℝ) • frameE₀ + (hedgehogRadius p t * Real.cos (α t)) • frameT (t + α t) +
      (hedgehogRadius p t * Real.sin (α t)) • frameN (t + α t)
  have hρ_c := contDiff_hedgehogRadius hp; have hρ'_c := contDiff_deriv_of_infty hρ_c
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
  have hD_pos : 0 < D := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hρ_ev : ∀ᶠ t in 𝓝 θ, hedgehogRadius p t ≠ 0 := hρ_c.continuous.continuousAt.eventually_ne hρ
  have hα'_diff : DifferentiableAt ℝ (deriv α) θ := by
    have hrat : DifferentiableAt ℝ
        (fun t ↦ (hedgehogRadius p t * deriv (deriv (hedgehogRadius p)) t -
          deriv (hedgehogRadius p) t ^ 2) /
          (hedgehogRadius p t ^ 2 + deriv (hedgehogRadius p) t ^ 2)) θ :=
      (((hρ_c.differentiable (by simp) θ).mul
          ((contDiff_deriv_of_infty hρ'_c).differentiable (by simp) θ)).sub
        ((hρ'_c.differentiable (by simp) θ).pow 2)).div
        (((hρ_c.differentiable (by simp) θ).pow 2).add
          ((hρ'_c.differentiable (by simp) θ).pow 2)) hD_pos.ne'
    exact hrat.congr_of_eventuallyEq (hρ_ev.mono fun t ht ↦ deriv_eefSingAlpha hp ht)
  have hdα : HasDerivAt α α' θ :=
    hasDerivAt_eq (hasDerivAt_eefSingAlpha hp hρ) (deriv_eefSingAlpha hp hρ).symm
  have hdρ := (hρ_c.differentiable (by simp) θ).hasDerivAt
  have hdφ : HasDerivAt (fun t ↦ t + α t) (1 + α') θ := (hasDerivAt_id' θ).add hdα
  set u := r * Real.cos (α θ); set v := r * Real.sin (α θ)
  set u' := r' * Real.cos (α θ) - r * Real.sin (α θ) * α'
  set v' := r' * Real.sin (α θ) + r * Real.cos (α θ) * α'; set φ' := 1 + α'
  have hdu : HasDerivAt (fun t ↦ hedgehogRadius p t * Real.cos (α t)) u' θ :=
    hasDerivAt_eq (hdρ.mul ((Real.hasDerivAt_cos (α θ)).comp θ hdα)) (by dsimp [u']; ring)
  have hdv : HasDerivAt (fun t ↦ hedgehogRadius p t * Real.sin (α t)) v' θ :=
    hasDerivAt_eq (hdρ.mul ((Real.hasDerivAt_sin (α θ)).comp θ hdα)) (by dsimp [v']; ring)
  set W' : EuclideanSpace ℝ (Fin 3) :=
    (0 : ℝ) • frameE₀ + (u' - v * φ') • frameT (θ + α θ) + (v' + u * φ') • frameN (θ + α θ)
  have hdW : HasDerivAt W W' θ := hasDerivAt_eq
    (((hasDerivAt_const θ ((1 : ℝ) • frameE₀)).add
        (hdu.smul (hasDerivAt_frameT_comp hdφ))).add
      (hdv.smul (hasDerivAt_frameN_comp hdφ))) (by dsimp [W', u, v, φ']; module)
  have hγ'_ev : deriv (eefMap p ∘ eefSingCurve p) =ᶠ[𝓝 θ] fun t ↦ deriv α t • W t :=
    hρ_ev.mono fun t ht ↦ (hasDerivAt_eefMap_eefSingCurve hp ht).deriv
  have hγ'' : iteratedDeriv 2 (eefMap p ∘ eefSingCurve p) θ =
      deriv (deriv α) θ • W θ + α' • W' := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγ'_ev.deriv_eq]
    exact deriv_eq_of_hasDerivAt (hα'_diff.hasDerivAt.smul hdW) (by module)
  have hν : eefNormal p (eefSingCurve p θ) =
      (-v / s) • frameE₀ + (0 : ℝ) • frameT (θ + α θ) + (1 / s) • frameN (θ + α θ) := by
    simpa [eefSingCurve_zero_coord, eefSingCurve_one_coord, v, s, r, α] using
      eefNormal_frame p (eefSingCurve p θ)
  rw [(hasDerivAt_eefMap_eefSingCurve hp hρ).deriv, hγ'',
    InnerProductGeometry.tripleProduct3_add_mid, InnerProductGeometry.tripleProduct3_smul_left,
    InnerProductGeometry.tripleProduct3_smul_mid, InnerProductGeometry.tripleProduct3_self_left,
    mul_zero, mul_zero, zero_add, InnerProductGeometry.tripleProduct3_smul_left,
    InnerProductGeometry.tripleProduct3_smul_mid,
    show α' * (α' * InnerProductGeometry.tripleProduct3 (W θ) W'
      (eefNormal p (eefSingCurve p θ))) =
      α' ^ 2 * InnerProductGeometry.tripleProduct3 (W θ) W'
        (eefNormal p (eefSingCurve p θ)) by ring]
  congr 1; rw [hν, tripleProduct3_frameLin]
  have hs_eq : s = Real.sqrt Q / Real.sqrt D := by
    have h1 : 1 + r ^ 2 * Real.sin (α θ) ^ 2 = Q / D := by
      rw [sin_eefSingAlpha hρ, div_pow, sq_abs, Real.sq_sqrt hD_pos.le]
      field_simp [hD_pos.ne']; ring
    change Real.sqrt (1 + hedgehogRadius p (eefSingCurve p θ 1) ^ 2 *
      Real.sin (eefSingCurve p θ 0) ^ 2) = Real.sqrt Q / Real.sqrt D
    rw [eefSingCurve_zero_coord, eefSingCurve_one_coord, h1, Real.sqrt_div hQ_pos.le]
  exact tripleProduct3_eefSingCurve_alg hr_ne (eefScale_pos p (eefSingCurve p θ)).ne'
    (sin_eefSingAlpha hρ) (cos_eefSingAlpha p θ) (deriv_eefSingAlpha hp hρ) hs_eq
    (Real.sin_sq_add_cos_sq (α θ))

/-- **Lemma 4.4, repaired eq. (4.7)** (``): the singular curvature
$\kappa_s(\theta)$ of `eefMap p` along `eefSingCurve p` at an $A_2$-point. -/
theorem frontSingularCurvature_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0)
    (hA2 : deriv (hedgehogRadius p) θ ^ 2 -
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0) :
    frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) θ =
      -(hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        (|deriv (hedgehogRadius p) θ ^ 2 -
            hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ| *
          (1 + hedgehogRadius p θ ^ 2) * Real.sqrt (1 + hedgehogRadius p θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
  set r := hedgehogRadius p θ; set r' := deriv (hedgehogRadius p) θ
  set r'' := deriv (deriv (hedgehogRadius p)) θ
  set D := r ^ 2 + r' ^ 2; set Q := r ^ 2 + r ^ 4 + r' ^ 2
  set P := r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r''
  have hr_ne : r ≠ 0 := hρ; have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
  have hD_pos : 0 < D := by positivity
  have hQ_pos : 0 < Q := by positivity
  have h1_pos : 0 < 1 + r ^ 2 := by positivity
  rw [frontSingularCurvature_def, sign_fderiv_signedAreaDensity_eefNullField hp hρ hA2,
    frontGeodesicCurvature_def, tripleProduct3_eefSingCurve hp hρ, deriv_eefSingAlpha hp hρ,
    norm_deriv_eefMap_eefSingCurve hp hρ]
  change Real.sign r * (((r * r'' - r' ^ 2) / D) ^ 2 * (-Real.sign r * P / (D * Real.sqrt Q)) /
      (|r' ^ 2 - r * r''| * Real.sqrt (1 + r ^ 2) / D) ^ 3) =
    -P / (|r' ^ 2 - r * r''| * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) * Real.sqrt Q)
  have hA2_sq : (r * r'' - r' ^ 2) ^ 2 = |r' ^ 2 - r * r''| ^ 2 := by rw [sq_abs]; ring
  field_simp [hD_pos.ne', h1_pos.ne', (Real.sqrt_pos.mpr h1_pos).ne',
    (Real.sqrt_pos.mpr hQ_pos).ne', abs_ne_zero.mpr hA2]
  rw [hA2_sq, Real.sq_sqrt h1_pos.le, sq (Real.sign r), sign_mul_self_of_ne_zero hr_ne]; ring

/-- Equivalent sign-factor form of repaired eq. (4.7), matching the layout of
`` in the source paper. -/
theorem frontSingularCurvature_eefSingCurve_sign_form {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0)
    (hA2 : deriv (hedgehogRadius p) θ ^ 2 -
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0) :
    frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) θ =
      -Real.sign (deriv (hedgehogRadius p) θ ^ 2 -
          hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ) *
        (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((deriv (hedgehogRadius p) θ ^ 2 -
            hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ) *
          (1 + hedgehogRadius p θ ^ 2) * Real.sqrt (1 + hedgehogRadius p θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
  rw [frontSingularCurvature_eefSingCurve hp hρ hA2]
  set X := deriv (hedgehogRadius p) θ ^ 2 - hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ
  have h1 : ∀ P a b c : ℝ, -P / (|X| * a * b * c) = -(1 / |X|) * (P / (a * b * c)) :=
    fun _ _ _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  have h2 : ∀ P a b c : ℝ, -Real.sign X * P / (X * a * b * c) =
      -(Real.sign X / X) * (P / (a * b * c)) :=
    fun _ _ _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  rw [h1, h2, sign_div_self_eq_one_div_abs hA2]

/-- **Lemma 4.4, repaired eq. (4.8)** (``): the singular curvature 1-form
$\kappa_s\,\mathrm{d}\tau$ along the singular curve of `eefMap p` at an $A_2$-point. -/
theorem frontSingularCurvature_mul_speed_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0)
    (hA2 : deriv (hedgehogRadius p) θ ^ 2 -
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0) :
    frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) θ *
        ‖deriv (eefMap p ∘ eefSingCurve p) θ‖ =
      -(hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((1 + hedgehogRadius p θ ^ 2) *
          (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
  rw [frontSingularCurvature_eefSingCurve hp hρ hA2, norm_deriv_eefMap_eefSingCurve hp hρ]
  have hr2 : 0 < hedgehogRadius p θ ^ 2 := sq_pos_of_ne_zero hρ
  have hD_pos : 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2 := by positivity
  have hQ_pos : 0 < hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
      deriv (hedgehogRadius p) θ ^ 2 := by positivity
  have h1_pos : 0 < 1 + hedgehogRadius p θ ^ 2 := by positivity
  field_simp [hD_pos.ne', h1_pos.ne', (Real.sqrt_pos.mpr h1_pos).ne',
    (Real.sqrt_pos.mpr hQ_pos).ne', abs_ne_zero.mpr hA2]

/-! ### Section 5: Gaussian Curvature and Area Form of `eefMap` (Lemma 4.5) -/

private lemma normalCross_eefMap_eq {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.normalCross (eefMap p) q =
      (eefFactor p q * eefScale p q) • eefNormal p q := by
  rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
    ← WaveFront.partialU_eq_paramTangent, ← WaveFront.partialV_eq_paramTangent,
    partialU_eefMap_frame hp, partialV_eefMap_frame hp, cross3_frameLin, eefNormal_frame]
  have hs_ne := (eefScale_pos p q).ne'
  simp only [smul_add, smul_smul]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· • ·)
    (by field_simp [hs_ne]; ring) rfl) (by simp))
    (congr_arg₂ (· • ·) (by field_simp [hs_ne]; ring) rfl)

private lemma inner_paramSecondDeriv_eefNormal {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (q : EuclideanSpace ℝ (Fin 2)) :
    let r := hedgehogRadius p (q 1); let A := eefFactor p q; let s := eefScale p q
    inner ℝ (ParametricSurface.paramSecondDeriv (eefMap p) q 0 0) (eefNormal p q) =
        2 * r * Real.cos (q 0) / s ∧
      inner ℝ (ParametricSurface.paramSecondDeriv (eefMap p) q 0 1) (eefNormal p q) = A / s ∧
      inner ℝ (ParametricSurface.paramSecondDeriv (eefMap p) q 1 0) (eefNormal p q) = A / s ∧
      inner ℝ (ParametricSurface.paramSecondDeriv (eefMap p) q 1 1) (eefNormal p q) = A / s := by
  intro r A s
  have hC := contDiff_eefMap hp; have hρ_c := contDiff_hedgehogRadius hp
  have hU_diff : DifferentiableAt ℝ (WaveFront.partialU (eefMap p)) q :=
    (hC.contDiffAt.partialU (m := 1) (by simp)).differentiableAt (by norm_num)
  have hV_diff : DifferentiableAt ℝ (WaveFront.partialV (eefMap p)) q :=
    (hC.contDiffAt.partialV (m := 1) (by simp)).differentiableAt (by norm_num)
  have htanV : (fun x ↦ ParametricSurface.paramTangent (eefMap p) x 1) =
      WaveFront.partialV (eefMap p) :=
    funext fun x ↦ (WaveFront.partialV_eq_paramTangent (eefMap p) x).symm
  have h00 : ParametricSurface.paramSecondDeriv (eefMap p) q 0 0 =
      (0 : ℝ) • frameE₀ + (-(2 * r * Real.sin (q 0))) • frameT (q 1 + q 0) +
        (2 * r * Real.cos (q 0)) • frameN (q 1 + q 0) := by
    rw [ParametricSurface.paramSecondDeriv_def,
      show (fun x ↦ ParametricSurface.paramTangent (eefMap p) x 0) = WaveFront.partialU (eefMap p)
        from funext fun x ↦ (WaveFront.partialU_eq_paramTangent (eefMap p) x).symm,
      ← WaveFront.partialU_def, WaveFront.partialU_eq_deriv hU_diff,
      show (fun u ↦ WaveFront.partialU (eefMap p) (WithLp.toLp 2 ![u, q 1])) =
        fun u ↦ (1 : ℝ) • frameE₀ + (r * Real.cos u) • frameT (q 1 + u) +
          (r * Real.sin u) • frameN (q 1 + u)
        from funext fun u ↦ partialU_eefMap_frame hp (WithLp.toLp 2 ![u, q 1])]
    exact deriv_eq_of_hasDerivAt (((hasDerivAt_const (q 0) ((1 : ℝ) • frameE₀)).add
        (((Real.hasDerivAt_cos (q 0)).const_mul r).smul
          (hasDerivAt_frameT_const_add (q 1) (q 0)))).add
      (((Real.hasDerivAt_sin (q 0)).const_mul r).smul (hasDerivAt_frameN_const_add (q 1) (q 0))))
      (by module)
  have h01 : ParametricSurface.paramSecondDeriv (eefMap p) q 0 1 =
      (0 : ℝ) • frameE₀ +
        (-r * Real.sin (q 0) + deriv (hedgehogRadius p) (q 1) * Real.cos (q 0)) •
          frameT (q 1 + q 0) + A • frameN (q 1 + q 0) := by
    rw [ParametricSurface.paramSecondDeriv_def, htanV, ← WaveFront.partialU_def,
      WaveFront.partialU_eq_deriv hV_diff,
      show (fun u ↦ WaveFront.partialV (eefMap p) (WithLp.toLp 2 ![u, q 1])) =
        fun u ↦ (r * Real.cos u + deriv (hedgehogRadius p) (q 1) * Real.sin u) • frameT (q 1 + u)
        from funext fun u ↦ by
          simpa [eefFactor, r] using partialV_eefMap_frame hp (WithLp.toLp 2 ![u, q 1])]
    have hdA := hasDerivAt_eq (((Real.hasDerivAt_cos (q 0)).const_mul r).add
        ((Real.hasDerivAt_sin (q 0)).const_mul (deriv (hedgehogRadius p) (q 1))))
      (by ring : _ = -r * Real.sin (q 0) + deriv (hedgehogRadius p) (q 1) * Real.cos (q 0))
    exact deriv_eq_of_hasDerivAt (hdA.smul (hasDerivAt_frameT_const_add (q 1) (q 0)))
      (by dsimp [A, eefFactor, r]; module)
  have h10 := ParametricSurface.paramSecondDeriv_comm
    ((hC.contDiffAt (x := q)).of_le (by simp)) 1 0
  have h11 : ParametricSurface.paramSecondDeriv (eefMap p) q 1 1 =
      (0 : ℝ) • frameE₀ +
        (deriv (hedgehogRadius p) (q 1) * Real.cos (q 0) +
          deriv (deriv (hedgehogRadius p)) (q 1) * Real.sin (q 0)) • frameT (q 1 + q 0) +
        A • frameN (q 1 + q 0) := by
    rw [ParametricSurface.paramSecondDeriv_def, htanV, ← WaveFront.partialV_def,
      WaveFront.partialV_eq_deriv hV_diff,
      show (fun v ↦ WaveFront.partialV (eefMap p) (WithLp.toLp 2 ![q 0, v])) =
        fun v ↦ (hedgehogRadius p v * Real.cos (q 0) +
          deriv (hedgehogRadius p) v * Real.sin (q 0)) • frameT (v + q 0)
        from funext fun v ↦ by
          simpa [eefFactor] using partialV_eefMap_frame hp (WithLp.toLp 2 ![q 0, v])]
    have hdA := ((hρ_c.differentiable (by simp) (q 1)).hasDerivAt.mul_const (Real.cos (q 0))).add
      (((contDiff_deriv_of_infty hρ_c).differentiable (by simp) (q 1)).hasDerivAt.mul_const
        (Real.sin (q 0)))
    exact deriv_eq_of_hasDerivAt (hdA.smul (hasDerivAt_frameT_add_const (q 0) (q 1)))
      (by dsimp [A, eefFactor]; module)
  exact ⟨by rw [h00, eefNormal_frame, inner_frameLin]; ring,
    by rw [h01, eefNormal_frame, inner_frameLin]; ring,
    by rw [h10, h01, eefNormal_frame, inner_frameLin]; ring,
    by rw [h11, eefNormal_frame, inner_frameLin]; ring⟩

/-- **Lemma 4.5, eq. (4.9)** (``): the Gaussian curvature of `eefMap p`
at any non-singular point `q = (α, θ)`. -/
theorem gaussCurvature_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {q : EuclideanSpace ℝ (Fin 2)}
    (hns : hedgehogRadius p (q 1) * Real.cos (q 0) +
      deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) ≠ 0) :
    ParametricSurface.gaussCurvature (eefMap p) q =
      (hedgehogRadius p (q 1) * Real.cos (q 0) -
          deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) /
        ((1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) ^ 2 *
          (hedgehogRadius p (q 1) * Real.cos (q 0) +
            deriv (hedgehogRadius p) (q 1) * Real.sin (q 0))) := by
  set A := eefFactor p q; set s := eefScale p q
  have hA_ne : A ≠ 0 := hns; have hs_pos : 0 < s := eefScale_pos p q
  have hnc_eq : ParametricSurface.normalCross (eefMap p) q = (A * s) • eefNormal p q :=
    normalCross_eefMap_eq hp q
  have hnc_norm : ‖ParametricSurface.normalCross (eefMap p) q‖ = |A| * s := by
    rw [hnc_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos,
      (isFrontalOn_eefMap hp).norm_normal_eq_one (Set.mem_univ q), mul_one]
  have hnc_ne : ParametricSurface.normalCross (eefMap p) q ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnc_norm; linarith [mul_pos (abs_pos.mpr hA_ne) hs_pos]
  have huN : ParametricSurface.unitNormal (eefMap p) q = Real.sign A • eefNormal p q := by
    rw [ParametricSurface.unitNormal_def, hnc_norm, hnc_eq, smul_smul]; congr 1
    rcases lt_or_gt_of_ne hA_ne with h | h <;>
      [rw [abs_of_neg h, Real.sign_of_neg h]; rw [abs_of_pos h, Real.sign_of_pos h]] <;>
      field_simp [hA_ne, hs_pos.ne']
  have hdetI : (ParametricSurface.firstFundForm (eefMap p) q).det = A ^ 2 * s ^ 2 := by
    rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, hnc_norm, mul_pow, sq_abs]
  obtain ⟨hL, hM, hM', hN⟩ := inner_paramSecondDeriv_eefNormal hp q
  have hdetII : (ParametricSurface.secondFundFormMat (eefMap p) q).det =
      A * (hedgehogRadius p (q 1) * Real.cos (q 0) -
        deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) / s ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [ParametricSurface.secondFundFormMat_apply, huN, inner_smul_right, hL, hM, hM', hN]
    have hss : Real.sign A ^ 2 = 1 := by rw [sq]; exact sign_mul_self_of_ne_zero hA_ne
    calc _ = Real.sign A ^ 2 * (A * (2 * hedgehogRadius p (q 1) * Real.cos (q 0) - A) / s ^ 2) := by
            ring
      _ = _ := by rw [hss, one_mul]; dsimp only [A, eefFactor]; ring
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc_ne, hdetI, hdetII]
  have h1_pos : 0 < 1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2 := by positivity
  change _ / (A ^ 2 * s ^ 2) = _ / ((1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) ^ 2 * A)
  rw [eefScale_sq p q]; field_simp [hA_ne, h1_pos.ne']

/-- **Lemma 4.5 (area-form identity)**: the unsigned Gaussian curvature density $K\,|\lambda|$ of
`eefMap p` at any non-singular point `q = (α, θ)`. -/
theorem gaussCurvature_mul_abs_signedAreaDensity_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hns : hedgehogRadius p (q 1) * Real.cos (q 0) +
      deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) ≠ 0) :
    ParametricSurface.gaussCurvature (eefMap p) q *
        |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q| =
      (hedgehogRadius p (q 1) * Real.cos (q 0) -
          deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) *
        Real.sign (hedgehogRadius p (q 1) * Real.cos (q 0) +
          deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) /
        ((1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) *
          Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2)) := by
  rw [gaussCurvature_eefMap hp hns, signedAreaDensity_eefMap hp]
  have hs_pos : 0 < Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) :=
    eefScale_pos p q
  have h1_pos : 0 < 1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2 := by positivity
  rw [abs_mul, abs_of_pos hs_pos, ← abs_div_self_eq_sign hns]
  field_simp [hns, hs_pos.ne', h1_pos.ne']; rw [Real.sq_sqrt (by positivity)]

/-- Signed Gaussian curvature density $K\,\lambda$ of `eefMap p` at any non-singular point
`q = (α, θ)`. -/
theorem gaussCurvature_mul_signedAreaDensity_eefMap {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hns : hedgehogRadius p (q 1) * Real.cos (q 0) +
      deriv (hedgehogRadius p) (q 1) * Real.sin (q 0) ≠ 0) :
    ParametricSurface.gaussCurvature (eefMap p) q *
        WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q =
      (hedgehogRadius p (q 1) * Real.cos (q 0) -
          deriv (hedgehogRadius p) (q 1) * Real.sin (q 0)) /
        ((1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) *
          Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2)) := by
  rw [gaussCurvature_eefMap hp hns, signedAreaDensity_eefMap hp]
  have hs_pos : 0 < Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2) :=
    eefScale_pos p q
  have h1_pos : 0 < 1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2 := by positivity
  field_simp [hns, hs_pos.ne', h1_pos.ne']; rw [Real.sq_sqrt (by positivity)]

end Papers.arxiv_2107_08605
