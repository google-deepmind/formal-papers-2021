module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15470.Duality

import Papers.arxiv_2110_15470.Smoothness
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Primal and Dual Characterizations of Strong Convexity

This module formalizes the primal and Fenchel-dual characterizations of strong convexity in
Section 3.2 of Lu Zhang, Jiani Wang, and Hui Zhang, *New insights in smoothness and strong
convexity with improved convergence of gradient descent* (`arXiv:2110.15470`, 2021-10-28,
lines 305–327), directly on `EuclideanSpace ℝ (Fin d)`.

Starting from the Bregman-divergence definition `IsStronglyConvex μ f`, we establish:
1. **Primal characterizations**: equivalence of `IsStronglyConvex μ f` with the `λ ∈ [0, 1]` chord
   inequality, strong gradient monotonicity, and the quadratic tangent lower bound.
2. **Dual characterizations**: without assuming convexity of `f` upfront, for `0 < μ` a
   differentiable function `f : ℝ^d → ℝ` is `μ`-strongly convex if and only if its Fenchel
   conjugate `conj f` is everywhere finite and `conjReal f` satisfies any of the
   `(1 / μ)`-smoothness chord, gradient monotonicity, or quadratic upper-bound inequalities.

## Main declarations

- **Primal characterizations**:
  - `Papers.arxiv_2110_15470.isStronglyConvex_iff_comb`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_grad_mono_lower`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_quad_lower_norm_sub`,
    `Papers.arxiv_2110_15470.isStronglyConvex_primal_tfae`.
- **Dual characterizations**:
  - `Papers.arxiv_2110_15470.IsStronglyConvex.inGammaClass`,
    `Papers.arxiv_2110_15470.IsStronglyConvex.isSmooth_conjReal`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_conj_comb`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_conj_grad_mono`,
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_conj_quad_upper`,
    `Papers.arxiv_2110_15470.isStronglyConvex_dual_tfae`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, lines 305–327):

- Section 3.2 primal characterizations (Proposition 3.3, Eq. (20a)–(20c), `main.tex:307–316`):
  `isStronglyConvex_iff_comb`, `isStronglyConvex_iff_grad_mono_lower`,
  `isStronglyConvex_iff_quad_lower_norm_sub`, `isStronglyConvex_primal_tfae`.
- Section 3.2 dual characterizations (Proposition 3.4, Eq. (21a)–(21c), `main.tex:318–327`):
  `IsStronglyConvex.inGammaClass`, `IsStronglyConvex.isSmooth_conjReal`,
  `isStronglyConvex_iff_conj_comb`, `isStronglyConvex_iff_conj_grad_mono`,
  `isStronglyConvex_iff_conj_quad_upper`, `isStronglyConvex_dual_tfae`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2110_15470

/-! ### 1. Primal characterizations of strong convexity -/

section PrimalStrongConvexity

variable {d : ℕ} {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Chord-inequality characterization of strong convexity**: for a differentiable function
`f : ℝ^d → ℝ`, `f` is `μ`-strongly convex if and only if
`f (lam • x + (1 - lam) • y)` is bounded above by
`lam * f x + (1 - lam) * f y - (μ / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2` for all `x, y ∈ ℝ^d` and
`lam ∈ [0, 1]`. -/
theorem isStronglyConvex_iff_comb (hf : Differentiable ℝ f) :
    IsStronglyConvex μ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤
          lam * f x + (1 - lam) * f y - (μ / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2 := by
  rw [isStronglyConvex_iff_convexOn_sub hf, convexOn_univ_iff_comb]
  refine forall₃_congr fun x y lam ↦ imp_congr_right fun _ ↦ ?_
  rw [quadPotential_affine_comb]
  constructor <;> intro h <;> linarith

/-- **Gradient-monotonicity characterization of strong convexity**: for a differentiable function
`f : ℝ^d → ℝ`, `f` is `μ`-strongly convex if and only if
`μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ` for all `x, y ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_grad_mono_lower (hf : Differentiable ℝ f) :
    IsStronglyConvex μ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  have hdiff : Differentiable ℝ (fun z ↦ f z - μ * quadPotential z) :=
    hf.sub (differentiable_quadPotential.const_mul μ)
  rw [isStronglyConvex_iff_convexOn_sub hf, convexOn_univ_iff_grad_mono hdiff]
  refine forall₂_congr fun x y ↦ ?_
  rw [gradient_sub_const_mul_quadPotential hf μ x, gradient_sub_const_mul_quadPotential hf μ y]
  have hinner : ⟪(gradient f x - μ • x) - (gradient f y - μ • y), x - y⟫_ℝ =
      ⟪gradient f x - gradient f y, x - y⟫_ℝ - μ * ‖x - y‖ ^ 2 := by
    rw [show (gradient f x - μ • x) - (gradient f y - μ • y) =
      (gradient f x - gradient f y) - μ • (x - y) by module,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hinner, sub_nonneg]

/-- **Quadratic lower-bound characterization of strong convexity**: for a differentiable function
`f : ℝ^d → ℝ`, `f` is `μ`-strongly convex if and only if
`f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f y` for all `x, y ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_quad_lower_norm_sub (hf : Differentiable ℝ f) :
    IsStronglyConvex μ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f y := by
  have hdiff : Differentiable ℝ (fun z ↦ f z - μ * quadPotential z) :=
    hf.sub (differentiable_quadPotential.const_mul μ)
  rw [isStronglyConvex_iff_convexOn_sub hf, convexOn_univ_iff_tangent hdiff]
  refine forall₂_congr fun x y ↦ ?_
  rw [gradient_sub_const_mul_quadPotential hf μ x]
  simp only [quadPotential_apply, inner_sub_left, real_inner_smul_left]
  have hnorm : (μ / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ) = (μ / 2) * ‖x - y‖ ^ 2 := by
    congr 1
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  constructor <;> intro h <;> linarith

/-- **Equivalent primal characterizations of strong convexity** (`List.TFAE`) for a differentiable
function `f : ℝ^d → ℝ`: `IsStronglyConvex μ f`, the `λ ∈ [0, 1]` chord inequality, strong
monotonicity of `gradient f`, and the quadratic tangent lower bound. -/
theorem isStronglyConvex_primal_tfae (hf : Differentiable ℝ f) :
    List.TFAE [
      IsStronglyConvex μ f,
      ∀ x y : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤
          lam * f x + (1 - lam) * f y - (μ / 2) * lam * (1 - lam) * ‖x - y‖ ^ 2,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ,
      ∀ x y : EuclideanSpace ℝ (Fin d),
        f x + ⟪gradient f x, y - x⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f y] := by
  tfae_have 1 ↔ 2 := isStronglyConvex_iff_comb hf
  tfae_have 1 ↔ 3 := isStronglyConvex_iff_grad_mono_lower hf
  tfae_have 1 ↔ 4 := isStronglyConvex_iff_quad_lower_norm_sub hf
  tfae_finish

end PrimalStrongConvexity

/-! ### 2. Dual characterizations of strong convexity -/

section DualStrongConvexity

variable {d : ℕ}

/-- Every differentiable `μ`-strongly convex function `f : ℝ^d → ℝ` with `0 < μ` belongs to the
class `InGammaClass` (`Γ(ℝ^d)`): `f` is convex and differentiable, and its conjugate `conj f` is
everywhere finite with Fréchet-differentiable real projection `conjReal f`. -/
theorem IsStronglyConvex.inGammaClass {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) (hsc : IsStronglyConvex μ f) :
    InGammaClass f := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - μ * quadPotential x
  have hg_conv : ConvexOn ℝ Set.univ g := (isStronglyConvex_iff_convexOn_sub hf).mp hsc
  have hg_diff : Differentiable ℝ g := hf.sub (differentiable_quadPotential.const_mul μ)
  have hmem := inGammaClass_add_quadPotential hg_conv hg_diff hμ
  have hfun : (fun x ↦ g x + μ * quadPotential x) = f := by
    ext x; dsimp only [g]; ring
  rwa [hfun] at hmem

/-- For a differentiable `μ`-strongly convex function `f : ℝ^d → ℝ` with `0 < μ`, its real-valued
conjugate `conjReal f` is `(1 / μ)`-smooth on `ℝ^d`. -/
theorem IsStronglyConvex.isSmooth_conjReal {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) (hsc : IsStronglyConvex μ f) :
    IsSmooth (1 / μ) (conjReal f) := by
  have hgamma : InGammaClass f := hsc.inGammaClass hf hμ
  have hsc_on : StrongConvexOn Set.univ μ f := (isStronglyConvex_iff_strongConvexOn hf).mp hsc
  have hprop : VariationalAnalysis.IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (f p.1 : EReal) ≤ p.2} := by
    convert hgamma.convexOn.convex_epigraph using 1
    ext ⟨x, r⟩; simp
  have hlsc : LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_of_convexOn_univ hgamma.convexOn)).lowerSemicontinuous
  have hsm : VariationalAnalysis.IsStronglySmoothWith μ⁻¹ (conj f) := by
    have hd := (VariationalAnalysis.isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
      hprop hconv hlsc hμ).mp (VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hsc_on)
    rwa [← funext (conj_def f)] at hd
  rw [isSmooth_iff_convexOn_sub hgamma.differentiable_conjReal]
  have hfun : (fun u ↦ (1 / μ) * quadPotential u - conjReal f u) =
      fun u ↦ (μ⁻¹ / 2) * ‖u‖ ^ 2 - (conj f u).toReal := by
    ext u
    simp only [quadPotential_apply, conjReal_apply]
    ring
  rw [hfun]
  exact (VariationalAnalysis.isStronglySmoothWith_iff.mp hsm).2

private lemma eq_of_le_of_strongConvexOn_of_conj_eq {μ : ℝ}
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ)
    (hfin : ∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤)
    (hh_le_f : ∀ x, h x ≤ f x) (hh_sc : StrongConvexOn Set.univ μ h)
    (hconj_h : conj h = conj f) :
    f = h := by
  funext x₀
  refine le_antisymm ?_ (hh_le_f x₀)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h x - (μ / 2) * ‖x‖ ^ 2
  have hg_conv : ConvexOn ℝ Set.univ g := strongConvexOn_iff_convex.mp hh_sc
  obtain ⟨q, hq⟩ := hg_conv.exists_forall_add_inner_le isOpen_univ (mem_univ x₀)
  let p : EuclideanSpace ℝ (Fin d) := q + μ • x₀
  have hp_quad : ∀ x : EuclideanSpace ℝ (Fin d),
      h x₀ + ⟪x - x₀, p⟫_ℝ + (μ / 2) * ‖x - x₀‖ ^ 2 ≤ h x := fun x ↦ by
    have hqx := hq x (mem_univ x)
    dsimp only [g] at hqx
    have hid : ⟪x - x₀, p⟫_ℝ = ⟪x - x₀, q⟫_ℝ + μ * ⟪x - x₀, x₀⟫_ℝ := by
      dsimp only [p]
      rw [inner_add_right, real_inner_smul_right]
    have hnorm : (μ / 2) * (‖x‖ ^ 2 - ‖x₀‖ ^ 2 - 2 * ⟪x - x₀, x₀⟫_ℝ) =
        (μ / 2) * ‖x - x₀‖ ^ 2 := by
      congr 1
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    rw [hid]
    linarith
  have hp_sub : p ∈ subdiff h x₀ := by
    rw [mem_subdiff_iff]
    intro z
    have hnn : 0 ≤ (μ / 2) * ‖z - x₀‖ ^ 2 := by positivity
    linarith [hp_quad z]
  have hfy : (h x₀ : EReal) + conj h p = (⟪x₀, p⟫_ℝ : EReal) :=
    add_conj_eq_inner_iff_mem_subdiff.mpr hp_sub
  have hconjh_val : conjReal f p = ⟪x₀, p⟫_ℝ - h x₀ := by
    have hfp_ne_top : conj f p ≠ ⊤ := hfin p
    rw [hconj_h, ← coe_conjReal hfp_ne_top, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy
    linarith
  have hcont : ContinuousAt f x₀ := (hf x₀).continuousAt
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ_pos : 0 < δ / 3 := by positivity
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont (δ / 3) hδ_pos
  let r_p : ℝ := if ‖p‖ = 0 then 1 else (δ / 3) / (2 * ‖p‖)
  have hrp_pos : 0 < r_p := by
    dsimp only [r_p]
    split_ifs with hp0
    · exact zero_lt_one
    · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
      positivity
  let r_ε : ℝ := Real.sqrt ((2 * (δ / 3)) / μ)
  have hrε_pos : 0 < r_ε := Real.sqrt_pos.mpr (by positivity)
  let ρ : ℝ := min (min r r_p) r_ε
  have hρ_pos : 0 < ρ := lt_min (lt_min hr_pos hrp_pos) hrε_pos
  let ε : ℝ := (μ / 2) * ρ ^ 2
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ δ / 3 := by
    have hρ_le : ρ ≤ r_ε := min_le_right _ _
    have hsq : ρ ^ 2 ≤ (2 * (δ / 3)) / μ := by
      calc ρ ^ 2 ≤ r_ε ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_le 2
        _ = (2 * (δ / 3)) / μ := Real.sq_sqrt (by positivity)
    calc ε = (μ / 2) * ρ ^ 2 := rfl
      _ ≤ (μ / 2) * ((2 * (δ / 3)) / μ) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = δ / 3 := by field_simp [hμ.ne']
  have hlt_sup : (((conjReal f p - ε : ℝ)) : EReal) < conj f p := by
    rw [← coe_conjReal (hfin p), EReal.coe_lt_coe_iff]
    linarith
  rw [conj_def, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hlt_sup
  obtain ⟨x_ε, hx_ε⟩ := hlt_sup
  rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hx_ε
  simp only [innerₗ_apply_apply] at hx_ε
  have hx_le : f x_ε - ⟪x_ε, p⟫_ℝ < h x₀ - ⟪x₀, p⟫_ℝ + ε := by linarith [hconjh_val]
  have hx_ge : h x₀ - ⟪x₀, p⟫_ℝ + (μ / 2) * ‖x_ε - x₀‖ ^ 2 ≤ f x_ε - ⟪x_ε, p⟫_ℝ := by
    have h1 := hp_quad x_ε
    have h2 := hh_le_f x_ε
    rw [inner_sub_left] at h1
    linarith
  have hsq_lt : (μ / 2) * ‖x_ε - x₀‖ ^ 2 < (μ / 2) * ρ ^ 2 := by
    dsimp only [ε] at hx_le
    linarith
  have hnorm_lt_ρ : ‖x_ε - x₀‖ < ρ := by
    have hsq : ‖x_ε - x₀‖ ^ 2 < ρ ^ 2 := lt_of_mul_lt_mul_left hsq_lt (by positivity)
    exact (sq_lt_sq₀ (norm_nonneg _) hρ_pos.le).mp hsq
  have hnorm_lt_r : dist x_ε x₀ < r := by
    rw [dist_eq_norm]
    exact hnorm_lt_ρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hf_close : |f x_ε - f x₀| < δ / 3 := by
    simpa [Real.dist_eq] using hr_ball hnorm_lt_r
  have hp_close : |⟪x_ε - x₀, p⟫_ℝ| ≤ δ / 3 := by
    by_cases hp0 : ‖p‖ = 0
    · rw [norm_eq_zero.mp hp0, inner_zero_right, abs_zero]
      exact hδ_pos.le
    · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
      have h1 : ‖x_ε - x₀‖ < (δ / 3) / (2 * ‖p‖) := by
        have := hnorm_lt_ρ.trans_le ((min_le_left _ _).trans (min_le_right r r_p))
        simpa [r_p, hp0] using this
      have h2 : ‖x_ε - x₀‖ * ‖p‖ ≤ (δ / 6) := by
        have := mul_lt_mul_of_pos_right h1 hp_pos
        have hcancel : (δ / 3) / (2 * ‖p‖) * ‖p‖ = δ / 6 := by
          field_simp [hp_pos.ne']
          ring
        linarith
      exact (abs_real_inner_le_norm _ _).trans (by linarith)
  have hfx_ε_lt : f x_ε < h x₀ + ⟪x_ε - x₀, p⟫_ℝ + ε := by
    rw [inner_sub_left]
    linarith
  have hf_lo : -(δ / 3) < f x_ε - f x₀ := (abs_lt.mp hf_close).1
  have hp_hi : ⟪x_ε - x₀, p⟫_ℝ ≤ δ / 3 := (abs_le.mp hp_close).2
  linarith

/-- Reverse duality without a priori convexity of `f`: if `f : ℝ^d → ℝ` is differentiable, `0 < μ`,
`conj f` is everywhere finite, and `conjReal f` satisfies the `(1 / μ)`-smoothness chord inequality,
then `f` is `μ`-strongly convex (and in particular coincides with its Fenchel biconjugate). -/
private lemma isStronglyConvex_of_conj_comb {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ)
    (hfin : ∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤)
    (hcomb : ∀ u v : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam * conjReal f u + (1 - lam) * conjReal f v -
        (1 / (2 * μ)) * lam * (1 - lam) * ‖u - v‖ ^ 2 ≤
          conjReal f (lam • u + (1 - lam) • v)) :
    IsStronglyConvex μ f := by
  let B := innerₗ (EuclideanSpace ℝ (Fin d))
  have hsm : VariationalAnalysis.IsStronglySmoothWith μ⁻¹ (conj f) := by
    rw [VariationalAnalysis.isStronglySmoothWith_iff_forall_comb]
    refine ⟨fun u ↦ ⟨conj_ne_bot f u, hfin u⟩, fun u v a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    subst hb_eq
    have h := hcomb u v a ha_mem
    simp only [conjReal_apply] at h
    have hcoef : a * (1 - a) * (μ⁻¹ / 2) = (1 / (2 * μ)) * a * (1 - a) := by
      field_simp [hμ.ne']
    rw [hcoef]
    linarith
  let biconj : EuclideanSpace ℝ (Fin d) → EReal :=
    TauCeti.fenchelConjugate B (conj f)
  have hbiconj_flip : TauCeti.fenchelConjugate B.flip (conj f) = biconj := by
    simp only [biconj, B, flip_innerₗ]
  have hbiconj_sc : VariationalAnalysis.IsStronglyConvexWith μ biconj := by
    have h := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_of_isStronglySmoothWith
      (inv_pos.mpr hμ) hsm
    rwa [inv_inv] at h
  have hbiconj_le : ∀ x, biconj x ≤ (f x : EReal) := by
    intro x
    have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le B (fun z ↦ (f z : EReal)) x
    rwa [← funext (conj_def f), hbiconj_flip] at h
  have hmin : ∀ z : EuclideanSpace ℝ (Fin d),
      ((B z 0 + (-conjReal f 0) : ℝ) : EReal) ≤ (f z : EReal) := by
    intro z
    rw [EReal.coe_le_coe_iff]
    have h0 := inner_le_add_conjReal (hfin 0) z
    simp only [B, innerₗ_apply_apply, inner_zero_right] at h0 ⊢
    linarith
  have hbiconj_ge : ∀ x, ((-conjReal f 0 : ℝ) : EReal) ≤ biconj x := by
    intro x
    have h := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate B hmin x
    rw [← funext (conj_def f), hbiconj_flip] at h
    simpa [B] using h
  have hbiconj_ne_top : ∀ x, biconj x ≠ ⊤ :=
    fun x ↦ ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbiconj_le x)
  have hbiconj_ne_bot : ∀ x, biconj x ≠ ⊥ :=
    fun x ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hbiconj_ge x)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (biconj x).toReal
  have hbiconj_coe : ∀ x, (h x : EReal) = biconj x :=
    fun x ↦ EReal.coe_toReal (hbiconj_ne_top x) (hbiconj_ne_bot x)
  have hh_le_f : ∀ x, h x ≤ f x := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hbiconj_coe x]
    exact hbiconj_le x
  have hh_sc : StrongConvexOn Set.univ μ h := by
    have h1 := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbiconj_ne_bot).mp
      hbiconj_sc
    have hdom : {x : EuclideanSpace ℝ (Fin d) | biconj x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall hbiconj_ne_top
    rwa [hdom] at h1
  have hconj_h : conj h = conj f := by
    funext u
    rw [conj_def, funext hbiconj_coe, ← hbiconj_flip]
    have htri := TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate B
      (fun z ↦ (f z : EReal))
    exact congrFun htri u
  have hf_eq_h : f = h :=
    eq_of_le_of_strongConvexOn_of_conj_eq hf hμ hfin hh_le_f hh_sc hconj_h
  rw [isStronglyConvex_iff_strongConvexOn hf, hf_eq_h]
  exact hh_sc

/-- **Dual chord-inequality characterization of strong convexity**: for a differentiable function
`f : ℝ^d → ℝ` and `0 < μ`, `f` is `μ`-strongly convex if and only if `conj f` is everywhere finite
and `conjReal f` satisfies the `(1 / μ)`-smoothness chord inequality on `ℝ^d`. -/
theorem isStronglyConvex_iff_conj_comb {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    IsStronglyConvex μ f ↔
      (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧
        ∀ u v : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam * conjReal f u + (1 - lam) * conjReal f v -
            (1 / (2 * μ)) * lam * (1 - lam) * ‖u - v‖ ^ 2 ≤
              conjReal f (lam • u + (1 - lam) • v) := by
  constructor
  · intro hsc
    have hgamma := hsc.inGammaClass hf hμ
    have hsm := (isSmooth_iff_comb hgamma.differentiable_conjReal).mp (hsc.isSmooth_conjReal hf hμ)
    refine ⟨hgamma.conj_ne_top, fun u v lam hlam ↦ ?_⟩
    have h := hsm u v lam hlam
    have hcoef : (1 / μ) / 2 = 1 / (2 * μ) := by ring
    rwa [hcoef] at h
  · rintro ⟨hfin, hcomb⟩
    exact isStronglyConvex_of_conj_comb hf hμ hfin hcomb

/-- **Dual gradient-monotonicity characterization of strong convexity**: for a differentiable
function `f : ℝ^d → ℝ` and `0 < μ`, `f` is `μ`-strongly convex if and only if `conj f` is
everywhere finite, `conjReal f` is differentiable on `ℝ^d`, and
`⟪gradient (conjReal f) u - gradient (conjReal f) v, u - v⟫_ℝ ≤ (1 / μ) * ‖u - v‖ ^ 2` for all
`u, v ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_conj_grad_mono {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    IsStronglyConvex μ f ↔
      (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧
        Differentiable ℝ (conjReal f) ∧
        ∀ u v : EuclideanSpace ℝ (Fin d),
          ⟪gradient (conjReal f) u - gradient (conjReal f) v, u - v⟫_ℝ ≤
            (1 / μ) * ‖u - v‖ ^ 2 := by
  constructor
  · intro hsc
    have hgamma := hsc.inGammaClass hf hμ
    exact ⟨hgamma.conj_ne_top, hgamma.differentiable_conjReal,
      (isSmooth_iff_grad_mono_upper hgamma.differentiable_conjReal).mp
        (hsc.isSmooth_conjReal hf hμ)⟩
  · rintro ⟨hfin, hdiff_conj, hmono⟩
    have hsm : IsSmooth (1 / μ) (conjReal f) :=
      (isSmooth_iff_grad_mono_upper hdiff_conj).mpr hmono
    have hcomb := (isSmooth_iff_comb hdiff_conj).mp hsm
    refine (isStronglyConvex_iff_conj_comb hf hμ).mpr ⟨hfin, fun u v lam hlam ↦ ?_⟩
    have h := hcomb u v lam hlam
    have hcoef : (1 / μ) / 2 = 1 / (2 * μ) := by ring
    rwa [hcoef] at h

/-- **Dual quadratic upper-bound characterization of strong convexity**: for a differentiable
function `f : ℝ^d → ℝ` and `0 < μ`, `f` is `μ`-strongly convex if and only if `conj f` is
everywhere finite, `conjReal f` is differentiable on `ℝ^d`, and
`conjReal f u ≤ conjReal f v + ⟪gradient (conjReal f) v, u - v⟫_ℝ + (1 / (2 * μ)) * ‖u - v‖ ^ 2`
for all `u, v ∈ ℝ^d`. -/
theorem isStronglyConvex_iff_conj_quad_upper {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    IsStronglyConvex μ f ↔
      (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧
        Differentiable ℝ (conjReal f) ∧
        ∀ u v : EuclideanSpace ℝ (Fin d),
          conjReal f u ≤
            conjReal f v + ⟪gradient (conjReal f) v, u - v⟫_ℝ + (1 / (2 * μ)) * ‖u - v‖ ^ 2 := by
  constructor
  · intro hsc
    have hgamma := hsc.inGammaClass hf hμ
    have hquad := isSmooth_iff_quad_upper.mp (hsc.isSmooth_conjReal hf hμ)
    refine ⟨hgamma.conj_ne_top, hgamma.differentiable_conjReal, fun u v ↦ ?_⟩
    have h := hquad v u
    have hcoef : (1 / μ) / 2 = 1 / (2 * μ) := by ring
    rwa [hcoef] at h
  · rintro ⟨hfin, hdiff_conj, hquad⟩
    have hsm : IsSmooth (1 / μ) (conjReal f) := by
      rw [isSmooth_iff_quad_upper]
      intro v u
      have h := hquad u v
      have hcoef : (1 / μ) / 2 = 1 / (2 * μ) := by ring
      rwa [hcoef]
    have hcomb := (isSmooth_iff_comb hdiff_conj).mp hsm
    refine (isStronglyConvex_iff_conj_comb hf hμ).mpr ⟨hfin, fun u v lam hlam ↦ ?_⟩
    have h := hcomb u v lam hlam
    have hcoef : (1 / μ) / 2 = 1 / (2 * μ) := by ring
    rwa [hcoef] at h

/-- **Equivalent dual characterizations of strong convexity** (`List.TFAE`) for a differentiable
function `f : ℝ^d → ℝ` and `0 < μ`: `IsStronglyConvex μ f` and the three `(1 / μ)`-smoothness
characterizations of `conjReal f`. -/
theorem isStronglyConvex_dual_tfae {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hμ : 0 < μ) :
    List.TFAE [
      IsStronglyConvex μ f,
      (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧
        ∀ u v : EuclideanSpace ℝ (Fin d), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam * conjReal f u + (1 - lam) * conjReal f v -
            (1 / (2 * μ)) * lam * (1 - lam) * ‖u - v‖ ^ 2 ≤
              conjReal f (lam • u + (1 - lam) • v),
      (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧
        Differentiable ℝ (conjReal f) ∧
        ∀ u v : EuclideanSpace ℝ (Fin d),
          ⟪gradient (conjReal f) u - gradient (conjReal f) v, u - v⟫_ℝ ≤
            (1 / μ) * ‖u - v‖ ^ 2,
      (∀ u : EuclideanSpace ℝ (Fin d), conj f u ≠ ⊤) ∧
        Differentiable ℝ (conjReal f) ∧
        ∀ u v : EuclideanSpace ℝ (Fin d),
          conjReal f u ≤
            conjReal f v + ⟪gradient (conjReal f) v, u - v⟫_ℝ + (1 / (2 * μ)) * ‖u - v‖ ^ 2] := by
  tfae_have 1 ↔ 2 := isStronglyConvex_iff_conj_comb hf hμ
  tfae_have 1 ↔ 3 := isStronglyConvex_iff_conj_grad_mono hf hμ
  tfae_have 1 ↔ 4 := isStronglyConvex_iff_conj_quad_upper hf hμ
  tfae_finish

end DualStrongConvexity

end Papers.arxiv_2110_15470
