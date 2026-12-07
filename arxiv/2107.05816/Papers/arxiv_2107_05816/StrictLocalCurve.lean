module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05816.Defs

import Papers.arxiv_2107_05816.Preliminaries
import Papers.arxiv_2107_05816.LICQAndNecessary
import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Feasible Curve Constructions for Tangent Null Directions of `(QQ2)`

Formalization of the feasible-curve impossibility arguments in Section 4.2
of `HCDT_20200429.tex` (`arXiv:2107.05816v2`) on
`EuclideanSpace ℝ n`:

1. **Case (b) (`G *ᵥ vBar = 0`, `quadForm (A₂ - A₁) vBar ≠ 0`)**:
   when a tangent null direction `vBar` of the Lagrangian Hessian `G = A₀ + α • A₁ + β • A₂`
   belongs to `ker G` and satisfies `vBarᵀ (A₂ - A₁) vBar ≠ 0`, an explicit quadratic curve
   `z(t) = x + t vBar + s(t) w` projected onto the unit `A₁`-quadric contradicts local optimality
   (`not_isLocalMinOn_of_tangent_null_eigenvector_zero`).
2. **Case (c) (`G *ᵥ vBar ≠ 0`, `quadForm (A₂ - A₁) vBar ≠ 0`)**:
   simultaneous congruence diagonalization of `(A₁, A₂)` under `HasPencilPosDef A₁ A₂` produces a
   third-order feasible curve `γ(t) = x' + t vBar' + (t² / 2) x₂ + O(|t|³)` along which the
   objective decreases cubically (`not_isLocalMinOn_of_tangent_null_eigenvector_ne_zero`).

## Main declarations

- `Papers.arxiv_2107_05816.not_isLocalMinOn_of_tangent_null_eigenvector_zero`
- `Papers.arxiv_2107_05816.not_isLocalMinOn_of_tangent_null_eigenvector_ne_zero`

## Source correspondence

Formalizes Cases (b) and (c) in the proof of Theorem 4.4 of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

/-! ### 1. Algebraic and Norm Helpers -/

section Helpers

private lemma dotProduct_mulVec_comm_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (u v : n → ℝ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (u : EuclideanSpace ℝ n) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  have hin : u.ofLp ⬝ᵥ u.ofLp = ⟪u, u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hin, real_inner_self_eq_norm_sq]

private lemma abs_dotProduct_le_norm_mul_norm {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    |u.ofLp ⬝ᵥ v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  have hin : u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hin]
  exact abs_real_inner_le_norm u v

private lemma abs_dotProduct_mulVec_le {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (u v : EuclideanSpace ℝ n) :
    |u.ofLp ⬝ᵥ M *ᵥ v.ofLp| ≤ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ * ‖u‖ := by
  rw [dotProduct_comm]
  simpa only [WithLp.ofLp_toLp] using
    abs_dotProduct_le_norm_mul_norm (WithLp.toLp 2 (M *ᵥ v.ofLp)) u

private lemma abs_quadForm_le_bound {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (z : EuclideanSpace ℝ n) :
    |quadForm M z| ≤ (∑ i : n, ∑ j : n, |M i j|) * ‖z‖ ^ 2 := by
  have hnorm : ∑ k : n, z.ofLp k ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hterm : ∀ i j : n, |M i j * (z.ofLp i * z.ofLp j)| ≤ |M i j| * ‖z‖ ^ 2 := fun i j ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hij : 2 * |z.ofLp i * z.ofLp j| ≤ z.ofLp i ^ 2 + z.ofLp j ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs (z.ofLp i), sq_abs (z.ofLp j), sq_nonneg (|z.ofLp i| - |z.ofLp j|)]
    have hi_le : z.ofLp i ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← hnorm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hj_le : z.ofLp j ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← hnorm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith
  have hsum_eq : quadForm M z = ∑ i : n, ∑ j : n, M i j * (z.ofLp i * z.ofLp j) := by
    rw [quadForm_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ hterm i j)

end Helpers

/-! ### 2. Case (b): Impossibility When `vBar` Lies in `ker G` -/

section CaseB

/-- **Impossibility of local optimality when a tangent null direction lies in `ker G` and
`quadForm (A₂ - A₁) vBar ≠ 0`** (Case (b) of Theorem 4.4): if `x` is a
local minimizer on `qq2FeasibleSet A₁ A₂` with KKT multipliers `(α, β)` and negative-eigenvalue
unit eigenvector `w` of `G = A₀ + α • A₁ + β • A₂`, no tangent vector `vBar` can simultaneously
satisfy `G *ᵥ vBar = 0` and `quadForm (A₂ - A₁) vBar ≠ 0`. -/
theorem not_isLocalMinOn_of_tangent_null_eigenvector_zero {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx1 : quadForm A₁ x = 1) (hx2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    {α β : ℝ} (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (htan : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ x.ofLp = 0 → 0 ≤ quadForm (A₀ + α • A₁ + β • A₂) u)
    {vBar : EuclideanSpace ℝ n} (hv1 : vBar.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0)
    (hv2 : vBar.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0)
    (hGv : (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0)
    (hc_ne : quadForm (A₂ - A₁) vBar ≠ 0)
    {w : EuclideanSpace ℝ n} {μ₀ : ℝ} (hμ₀ : μ₀ < 0)
    (hGw : (A₀ + α • A₁ + β • A₂) *ᵥ w.ofLp = μ₀ • w.ofLp)
    (hw_norm : ‖w‖ = 1) :
    False := by
  let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
  let D : Matrix n n ℝ := A₂ - A₁
  have hG : G.IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
  have hD : D.IsSymm := hA₂.sub hA₁
  have hGw_quad : quadForm G w = μ₀ := by
    rw [quadForm_apply, hGw, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq,
      hw_norm, one_pow, mul_one]
  let b₁ : ℝ := w.ofLp ⬝ᵥ D *ᵥ x.ofLp
  have hb₁ : b₁ ≠ 0 := fun hb0 ↦ by
    have hnn := htan w hb0
    change 0 ≤ quadForm G w at hnn
    linarith
  let a : ℝ := quadForm D w
  let b₂ : ℝ := w.ofLp ⬝ᵥ D *ᵥ vBar.ofLp
  let c : ℝ := quadForm D vBar
  let σ : ℝ := if 0 < b₁ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by by_cases hb : 0 < b₁ <;> simp [σ, hb]
  have hσb₁ : σ * |b₁| = b₁ := by
    by_cases hb : 0 < b₁
    · simp [σ, hb, abs_of_pos hb]
    · have hb_neg : b₁ < 0 := lt_of_le_of_ne (not_lt.mp hb) hb₁
      simp [σ, hb, abs_of_neg hb_neg]
  let b : ℝ → ℝ := fun t ↦ b₁ + t * b₂
  let disc : ℝ → ℝ := fun t ↦ (b t) ^ 2 - a * c * t ^ 2
  let denom : ℝ → ℝ := fun t ↦ b t + σ * Real.sqrt (disc t)
  let s : ℝ → ℝ := fun t ↦ -(c * t ^ 2) / denom t
  have hdisc0 : disc 0 = b₁ ^ 2 := by simp [disc, b]
  have hdenom0 : denom 0 = 2 * b₁ := by
    simp only [denom, disc, b, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, Real.sqrt_sq_eq_abs]
    linarith
  have hs0 : s 0 = 0 := by simp [s]
  have hb_cont : Continuous b := by dsimp [b]; fun_prop
  have hdisc_cont : Continuous disc := by dsimp [disc, b]; fun_prop
  have hdenom_cont : Continuous denom := by
    dsimp [denom]; exact hb_cont.add (continuous_const.mul hdisc_cont.sqrt)
  have hs_cont : ContinuousAt s 0 :=
    ((continuous_const.mul (continuous_pow 2)).neg).continuousAt.div
      hdenom_cont.continuousAt (by rw [hdenom0]; exact mul_ne_zero two_ne_zero hb₁)
  let z : ℝ → EuclideanSpace ℝ n := fun t ↦ x + t • vBar + s t • w
  let denom₁ : ℝ → ℝ := fun t ↦ quadForm A₁ (z t)
  have hz_cont : ContinuousAt z 0 :=
    ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
      (hs_cont.smul continuousAt_const))
  have hz0 : z 0 = x := by simp [z, hs0]
  have hdenom₁_cont : ContinuousAt denom₁ 0 := (continuous_quadForm A₁).continuousAt.comp hz_cont
  have hdenom₁0 : denom₁ 0 = 1 := by change quadForm A₁ (z 0) = 1; rw [hz0, hx1]
  let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ (Real.sqrt (denom₁ t))⁻¹ • z t
  have hγ_cont : ContinuousAt γ 0 :=
    ((Real.continuous_sqrt.continuousAt.comp hdenom₁_cont).inv₀
      (by simp [Function.comp_apply, hdenom₁0])).smul hz_cont
  have hγ0 : γ 0 = x := by simp [γ, hdenom₁0, hz0]
  have hev_disc : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < disc t :=
    (hdisc_cont.tendsto 0).eventually (by rw [hdisc0]; exact Ioi_mem_nhds (sq_pos_of_ne_zero hb₁))
  have hev_denom : ∀ᶠ t in 𝓝 (0 : ℝ), denom t ≠ 0 :=
    (hdenom_cont.tendsto 0).eventually
      (by rw [hdenom0]; exact isOpen_ne.mem_nhds (mul_ne_zero two_ne_zero hb₁))
  have hev_denom₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < denom₁ t :=
    hdenom₁_cont.tendsto.eventually (by rw [hdenom₁0]; exact Ioi_mem_nhds zero_lt_one)
  have hDx : quadForm D x = 0 := by
    rw [show D = A₂ - A₁ from rfl, quadForm_sub_matrix, hx2, hx1, sub_self]
  have hvDx : vBar.ofLp ⬝ᵥ D *ᵥ x.ofLp = 0 := by
    rw [show D = A₂ - A₁ from rfl, sub_mulVec, dotProduct_sub, hv2, hv1, sub_zero]
  have hzD_zero : ∀ᶠ t in 𝓝 (0 : ℝ), quadForm D (z t) = 0 := by
    filter_upwards [hev_disc, hev_denom] with t hdt hden
    have hsplit : quadForm D (z t) = a * (s t) ^ 2 + 2 * b t * s t + c * t ^ 2 := by
      have h1 : quadForm D ((x + t • vBar) + s t • w) =
          quadForm D (x + t • vBar) + 2 * s t * (w.ofLp ⬝ᵥ D *ᵥ (x + t • vBar).ofLp) +
            (s t) ^ 2 * a := quadForm_add_smul hD (x + t • vBar) w (s t)
      have h2 : quadForm D (x + t • vBar) = t ^ 2 * c := by
        rw [quadForm_add_smul hD x vBar t, hDx, hvDx]; ring
      have h3 : w.ofLp ⬝ᵥ D *ᵥ (x + t • vBar).ofLp = b t := by
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      change quadForm D (x + t • vBar + s t • w) = _
      rw [h1, h2, h3]; ring
    rw [hsplit]
    have hsq : Real.sqrt (disc t) ^ 2 = disc t := Real.sq_sqrt hdt.le
    dsimp [s]
    have hclear : a * (-(c * t ^ 2) / denom t) ^ 2 + 2 * b t * (-(c * t ^ 2) / denom t) +
        c * t ^ 2 =
        (c * t ^ 2) * (a * c * t ^ 2 - 2 * b t * denom t + denom t ^ 2) / denom t ^ 2 := by
      field_simp [hden]; ring
    rw [hclear]
    have hnum : a * c * t ^ 2 - 2 * b t * denom t + denom t ^ 2 = 0 := by
      calc a * c * t ^ 2 - 2 * b t * denom t + denom t ^ 2
          = a * c * t ^ 2 - 2 * b t * (b t + σ * Real.sqrt (disc t)) +
              (b t + σ * Real.sqrt (disc t)) ^ 2 := rfl
        _ = a * c * t ^ 2 - b t ^ 2 + σ ^ 2 * Real.sqrt (disc t) ^ 2 := by ring
        _ = a * c * t ^ 2 - b t ^ 2 + 1 * disc t := by rw [hσ_sq, hsq]
        _ = 0 := by dsimp [disc]; ring
    rw [hnum, mul_zero, zero_div]
  have hγ_feas : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ qq2FeasibleSet A₁ A₂ := by
    filter_upwards [hev_denom₁, hzD_zero] with t hpos hDz
    have hq1 : quadForm A₁ (γ t) = 1 := by
      rw [show γ t = (Real.sqrt (denom₁ t))⁻¹ • z t from rfl, quadForm_smul, inv_pow,
        Real.sq_sqrt hpos.le]
      exact inv_mul_cancel₀ hpos.ne'
    have hqD : quadForm D (γ t) = 0 := by
      rw [show γ t = (Real.sqrt (denom₁ t))⁻¹ • z t from rfl, quadForm_smul, hDz, mul_zero]
    rw [show D = A₂ - A₁ from rfl, quadForm_sub_matrix, hq1] at hqD
    exact ⟨hq1, by linarith⟩
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[qq2FeasibleSet A₁ A₂] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hγ0] using hγ_cont.tendsto, hγ_feas⟩
  have hGx_eq : quadForm A₀ x = -(α + β) := by
    have h0 : x.ofLp ⬝ᵥ G *ᵥ x.ofLp = 0 := by rw [hgrad, dotProduct_zero]
    rw [← quadForm_apply] at h0
    change quadForm (A₀ + α • A₁ + β • A₂) x = 0 at h0
    rw [quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix,
      hx1, hx2] at h0
    linarith
  have hev_all : ∀ᶠ t in 𝓝 (0 : ℝ),
      denom t ≠ 0 ∧ 0 < denom₁ t ∧ quadForm D (z t) = 0 ∧ γ t ∈ qq2FeasibleSet A₁ A₂ ∧
        quadForm A₀ x ≤ quadForm A₀ (γ t) :=
    hev_denom.and (hev_denom₁.and (hzD_zero.and (hγ_feas.and (hγ_tend.eventually hmin))))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hev_all
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr_pos
  have hdist : dist t 0 < r := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]; dsimp [t]; linarith
  obtain ⟨hden, hpos, hDz, hfeas, hle⟩ := hr hdist
  have hst_ne : s t ≠ 0 := by
    dsimp [s]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc_ne (pow_ne_zero 2 ht_pos.ne'))) hden
  have hGzt : quadForm G (z t) = (s t) ^ 2 * μ₀ := by
    have hGx_null : G *ᵥ (x + t • vBar).ofLp = 0 := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, hgrad, hGv, smul_zero,
        add_zero]
    have h1 : quadForm G ((x + t • vBar) + s t • w) =
        quadForm G (x + t • vBar) + 2 * s t * (w.ofLp ⬝ᵥ G *ᵥ (x + t • vBar).ofLp) +
          (s t) ^ 2 * quadForm G w := quadForm_add_smul hG (x + t • vBar) w (s t)
    have h2 : quadForm G (x + t • vBar) = 0 := by rw [quadForm_apply, hGx_null, dotProduct_zero]
    have h3 : w.ofLp ⬝ᵥ G *ᵥ (x + t • vBar).ofLp = 0 := by rw [hGx_null, dotProduct_zero]
    change quadForm G (x + t • vBar + s t • w) = _
    rw [h1, h2, h3, hGw_quad]; ring
  have hGγt : quadForm G (γ t) = (denom₁ t)⁻¹ * ((s t) ^ 2 * μ₀) := by
    rw [show γ t = (Real.sqrt (denom₁ t))⁻¹ • z t from rfl, quadForm_smul, inv_pow,
      Real.sq_sqrt hpos.le, hGzt]
  have hGγt_obj : quadForm G (γ t) = quadForm A₀ (γ t) - quadForm A₀ x := by
    have hq2γ : quadForm A₂ (γ t) = 1 := by
      have hsub : quadForm D (γ t) = 0 := by
        rw [show γ t = (Real.sqrt (denom₁ t))⁻¹ • z t from rfl, quadForm_smul, hDz, mul_zero]
      rw [show D = A₂ - A₁ from rfl, quadForm_sub_matrix, hfeas.1] at hsub
      linarith
    change quadForm (A₀ + α • A₁ + β • A₂) (γ t) = _
    rw [quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix,
      hfeas.1, hq2γ, hGx_eq]
    ring
  have hneg : quadForm G (γ t) < 0 := by
    rw [hGγt]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos)
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hst_ne) hμ₀)
  linarith

end CaseB

/-! ### 3. Case (c): Impossibility When `vBar` Does Not Lie in `ker G` -/

section CaseC

private lemma orthogonal_span_pair_of_ker_subset {n : Type*} [Fintype n] (b₁ b₂ g : n → ℝ)
    (hker : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ b₁ = 0 → u.ofLp ⬝ᵥ b₂ = 0 → u.ofLp ⬝ᵥ g = 0) :
    ∃ θ₁ θ₂ : ℝ, g = θ₁ • b₁ + θ₂ • b₂ := by
  let w₁ : EuclideanSpace ℝ n := WithLp.toLp 2 b₁
  let w₂ : EuclideanSpace ℝ n := WithLp.toLp 2 b₂
  let ge : EuclideanSpace ℝ n := WithLp.toLp 2 g
  let S : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ ({w₁, w₂} : Set (EuclideanSpace ℝ n))
  let p : EuclideanSpace ℝ n := S.starProjection ge
  have hp_mem : p ∈ S := S.starProjection_apply_mem ge
  let u : EuclideanSpace ℝ n := ge - p
  have hu_dot : ∀ (v : n → ℝ), WithLp.toLp 2 v ∈ S → u.ofLp ⬝ᵥ v = 0 := by
    intro v hv
    have hin : ⟪u, WithLp.toLp 2 v⟫_ℝ = 0 := S.starProjection_inner_eq_zero ge _ hv
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
      at hin
    exact hin
  have hu1 : u.ofLp ⬝ᵥ b₁ = 0 :=
    hu_dot b₁ (Submodule.subset_span (Set.mem_insert w₁ _))
  have hu2 : u.ofLp ⬝ᵥ b₂ = 0 :=
    hu_dot b₂ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton w₂)))
  have hug : ⟪u, ge⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
    exact hker u hu1 hu2
  have hup : ⟪u, p⟫_ℝ = 0 := S.starProjection_inner_eq_zero ge p hp_mem
  have hu0 : u = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    change ⟪u, ge - p⟫_ℝ = 0
    rw [inner_sub_right, hug, hup, sub_zero]
  have hge_mem : ge ∈ S := by
    have hgp : ge = p := sub_eq_zero.mp hu0
    rwa [hgp]
  obtain ⟨θ₁, θ₂, hcomb⟩ := Submodule.mem_span_pair.mp hge_mem
  refine ⟨θ₁, θ₂, ?_⟩
  have h := congr_arg WithLp.ofLp hcomb.symm
  simpa [ge, w₁, w₂, WithLp.ofLp_add, WithLp.ofLp_smul] using h

private lemma quadForm_diagonal_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (z : EuclideanSpace ℝ n) :
    quadForm (diagonal d) z = ∑ i : n, d i * z.ofLp i ^ 2 := by
  rw [quadForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal]
  ring

private lemma alpha_approx_bound (d₂ : ℝ) :
    ∃ C > 0, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      0 < 1 + t ^ 2 * d₂ ∧
      |(Real.sqrt (1 + t ^ 2 * d₂))⁻¹ - (1 - (d₂ / 2) * t ^ 2)| ≤ C * |t| ^ 3 ∧
      |(Real.sqrt (1 + t ^ 2 * d₂))⁻¹ - 1| ≤ C * |t| ^ 2 := by
  let C : ℝ := max 1 (4 * (d₂ ^ 2 + |d₂| ^ 3) + |d₂| / 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  let den : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * d₂
  let p : ℝ → ℝ := fun t ↦ 1 - (d₂ / 2) * t ^ 2
  have hden_cont : Continuous den := by dsimp [den]; fun_prop
  have hp_cont : Continuous p := by dsimp [p]; fun_prop
  have ht1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ht.le
  have hden_ge : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ den t :=
    (hden_cont.tendsto 0).eventually (Ici_mem_nhds (by simp [den]; norm_num))
  have hp_ge : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ p t :=
    (hp_cont.tendsto 0).eventually (Ici_mem_nhds (by simp [p]; norm_num))
  filter_upwards [ht1, hden_ge, hp_ge] with t htab hden hp
  have hden_pos : 0 < den t := by linarith
  have hp_pos : 0 < p t := by linarith
  let α : ℝ := (Real.sqrt (den t))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hden_pos)
  have hsq : α ^ 2 = (den t)⁻¹ := by dsimp [α]; rw [inv_pow, Real.sq_sqrt hden_pos.le]
  have hnum_id : 1 - den t * p t ^ 2 =
      t ^ 4 * ((3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2) := by
    dsimp [den, p]; ring
  have hdiff_sq : α ^ 2 - p t ^ 2 =
      t ^ 4 * ((3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2) / den t := by
    rw [hsq, ← hnum_id]; field_simp [hden_pos.ne']
  have hpoly_bd : |(3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2| ≤
      d₂ ^ 2 + |d₂| ^ 3 := by
    have h1 := abs_sub ((3 / 4 : ℝ) * d₂ ^ 2) ((1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2)
    have h2 : |(3 / 4 : ℝ) * d₂ ^ 2| = (3 / 4 : ℝ) * d₂ ^ 2 :=
      abs_of_nonneg (by positivity)
    have h3 : |(1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2| ≤ (1 / 4 : ℝ) * |d₂| ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_pow, abs_pow,
        sq_abs]
      have htsq : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
      nlinarith [pow_nonneg (abs_nonneg d₂) 3]
    linarith [sq_nonneg d₂, pow_nonneg (abs_nonneg d₂) 3]
  have ht4_le : |t ^ 4| ≤ |t| ^ 3 := by
    rw [abs_pow]
    calc |t| ^ 4 = |t| * |t| ^ 3 := by ring
      _ ≤ 1 * |t| ^ 3 := mul_le_mul_of_nonneg_right htab (pow_nonneg (abs_nonneg t) 3)
      _ = |t| ^ 3 := one_mul _
  have hdiff_sq_bd : |α ^ 2 - p t ^ 2| ≤ 2 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 := by
    rw [hdiff_sq, abs_div, abs_of_pos hden_pos, abs_mul]
    have hnum_bd : |t ^ 4| * |(3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2| ≤
        (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 := by
      calc |t ^ 4| * |(3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2|
          ≤ |t| ^ 3 * (d₂ ^ 2 + |d₂| ^ 3) :=
            mul_le_mul ht4_le hpoly_bd (abs_nonneg _) (pow_nonneg (abs_nonneg t) 3)
        _ = (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 := by ring
    have hden_inv : (den t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hden_pos zero_lt_two]; linarith
    calc |t ^ 4| * |(3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2| / den t
        = (den t)⁻¹ *
            (|t ^ 4| * |(3 / 4 : ℝ) * d₂ ^ 2 - (1 / 4 : ℝ) * d₂ ^ 3 * t ^ 2|) := by ring
      _ ≤ 2 * ((d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3) :=
          mul_le_mul hden_inv hnum_bd (by positivity) zero_lt_two.le
      _ = 2 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 := by ring
  have hαp_bd : |α - p t| ≤ 4 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 := by
    have hsum_pos : 0 < α + p t := by linarith
    have hmul : |α - p t| * |α + p t| = |α ^ 2 - p t ^ 2| := by
      rw [← abs_mul]; congr 1; ring
    have hdiv : |α - p t| = |α ^ 2 - p t ^ 2| / (α + p t) := by
      rw [← hmul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
    rw [hdiv, div_eq_inv_mul]
    have hinv : (α + p t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hsum_pos zero_lt_two]; linarith
    calc (α + p t)⁻¹ * |α ^ 2 - p t ^ 2|
        ≤ 2 * (2 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3) :=
          mul_le_mul hinv hdiff_sq_bd (abs_nonneg _) zero_lt_two.le
      _ = 4 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 := by ring
  have h1_bd : |α - p t| ≤ C * |t| ^ 3 :=
    le_trans hαp_bd (mul_le_mul_of_nonneg_right
      (le_trans (by linarith [abs_nonneg d₂]) (le_max_right 1 _)) (pow_nonneg (abs_nonneg t) 3))
  have hp1_bd : |p t - 1| ≤ (|d₂| / 2) * |t| ^ 2 := by
    have heq : p t - 1 = -(d₂ / 2) * t ^ 2 := by dsimp [p]; ring
    rw [heq, abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two,
      abs_pow, sq_abs]
  have hα3_le_2 : |t| ^ 3 ≤ |t| ^ 2 := by
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ 1 * |t| ^ 2 := mul_le_mul_of_nonneg_right htab (sq_nonneg |t|)
      _ = |t| ^ 2 := one_mul _
  have hcoeff_nn : 0 ≤ 4 * (d₂ ^ 2 + |d₂| ^ 3) := by positivity
  have h2_bd : |α - 1| ≤ C * |t| ^ 2 := by
    calc |α - 1| = |(α - p t) + (p t - 1)| := by ring_nf
      _ ≤ |α - p t| + |p t - 1| := abs_add_le _ _
      _ ≤ 4 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 3 + (|d₂| / 2) * |t| ^ 2 := add_le_add hαp_bd hp1_bd
      _ ≤ 4 * (d₂ ^ 2 + |d₂| ^ 3) * |t| ^ 2 + (|d₂| / 2) * |t| ^ 2 := by gcongr
      _ = (4 * (d₂ ^ 2 + |d₂| ^ 3) + |d₂| / 2) * |t| ^ 2 := by ring
      _ ≤ C * |t| ^ 2 := mul_le_mul_of_nonneg_right (le_max_right 1 _) (sq_nonneg |t|)
  exact ⟨hden_pos, h1_bd, h2_bd⟩

private lemma beta_approx_bound (d₂ x₁ v₁ s : ℝ) (hx₁ : x₁ ≠ 0) :
    let σ₀ : ℝ := if 0 < x₁ then 1 else -1
    let q : ℝ → ℝ := fun t ↦ ((x₁ + t * v₁) ^ 2 + t ^ 2 * (x₁ * s)) / (1 + t ^ 2 * d₂)
    let p : ℝ → ℝ := fun t ↦ x₁ + t * v₁ + (t ^ 2 / 2) * (s - d₂ * x₁)
    ∃ C > 0, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      0 < q t ∧ |σ₀ * Real.sqrt (q t) - p t| ≤ C * |t| ^ 3 := by
  intro σ₀ q p
  have hσ_sq : σ₀ ^ 2 = 1 := by by_cases hx : 0 < x₁ <;> simp [σ₀, hx]
  have hσx₁ : σ₀ * |x₁| = x₁ := by
    by_cases hx : 0 < x₁
    · simp [σ₀, hx, abs_of_pos hx]
    · have hx_neg : x₁ < 0 := lt_of_le_of_ne (not_lt.mp hx) hx₁
      simp [σ₀, hx, abs_of_neg hx_neg]
  let B : ℝ := (s - d₂ * x₁) / 2
  let c₃ : ℝ := -(v₁ * (s + d₂ * x₁))
  let c₄ : ℝ := -(d₂ * v₁ ^ 2 + 2 * d₂ * x₁ * B + B ^ 2)
  let c₅ : ℝ := -(2 * d₂ * v₁ * B)
  let c₆ : ℝ := -(d₂ * B ^ 2)
  let M : ℝ := |c₃| + |c₄| + |c₅| + |c₆| + 1
  let C : ℝ := 2 * M / |x₁|
  have hM_pos : 0 < M := by positivity
  have hC_pos : 0 < C := div_pos (by positivity) (abs_pos.mpr hx₁)
  refine ⟨C, hC_pos, ?_⟩
  let num : ℝ → ℝ := fun t ↦ (x₁ + t * v₁) ^ 2 + t ^ 2 * (x₁ * s)
  let den : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * d₂
  let β : ℝ → ℝ := fun t ↦ σ₀ * Real.sqrt (q t)
  have hnum_cont : Continuous num := by dsimp [num]; fun_prop
  have hden_cont : Continuous den := by dsimp [den]; fun_prop
  have hq_cont : ContinuousAt q 0 :=
    hnum_cont.continuousAt.div hden_cont.continuousAt (by simp)
  have hq0 : q 0 = x₁ ^ 2 := by simp [q]
  have hβ_cont : ContinuousAt β 0 :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hq_cont)
  have hp_cont : Continuous p := by dsimp [p]; fun_prop
  have hβ0 : β 0 = x₁ := by simp [β, hq0, Real.sqrt_sq_eq_abs, hσx₁]
  have hp0 : p 0 = x₁ := by simp [p]
  have hsum_cont : ContinuousAt (fun t ↦ |β t + p t|) 0 :=
    (hβ_cont.add hp_cont.continuousAt).abs
  have hsum0 : |β 0 + p 0| = 2 * |x₁| := by
    rw [hβ0, hp0, ← two_mul, abs_mul, abs_of_pos zero_lt_two]
  have ht1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ht.le
  have hden_ge : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ den t :=
    (hden_cont.tendsto 0).eventually (Ici_mem_nhds (by simp [den]; norm_num))
  have hnum_pos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < num t := by
    have hnum0 : num 0 = x₁ ^ 2 := by simp [num]
    exact (hnum_cont.tendsto 0).eventually
      (by rw [hnum0]; exact Ioi_mem_nhds (sq_pos_of_ne_zero hx₁))
  have hsum_ge : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |x₁| ≤ |β t + p t| :=
    hsum_cont.tendsto.eventually (by rw [hsum0]; exact Ici_mem_nhds (by linarith [abs_pos.mpr hx₁]))
  filter_upwards [ht1, hden_ge, hnum_pos, hsum_ge] with t htab hden hnum hsum
  have hden_pos : 0 < den t := by linarith
  have hq_pos : 0 < q t := div_pos hnum hden_pos
  have hid : num t - den t * p t ^ 2 = t ^ 3 * (c₃ + c₄ * t + c₅ * t ^ 2 + c₆ * t ^ 3) := by
    dsimp [num, den, p, c₃, c₄, c₅, c₆, B]; ring
  have hpoly_bd : |c₃ + c₄ * t + c₅ * t ^ 2 + c₆ * t ^ 3| ≤ M := by
    have h1 := abs_add_le (c₃ + c₄ * t + c₅ * t ^ 2) (c₆ * t ^ 3)
    have h2 := abs_add_le (c₃ + c₄ * t) (c₅ * t ^ 2)
    have h3 := abs_add_le c₃ (c₄ * t)
    have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    have ht3 : |t| ^ 3 ≤ 1 := by
      calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
        _ ≤ 1 * 1 := mul_le_mul htab ht2 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hc4 : |c₄ * t| ≤ |c₄| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) htab
    have hc5 : |c₅ * t ^ 2| ≤ |c₅| := by
      rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) ht2
    have hc6 : |c₆ * t ^ 3| ≤ |c₆| := by
      rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) ht3
    dsimp [M]; linarith
  have hq_diff : |q t - p t ^ 2| ≤ 2 * M * |t| ^ 3 := by
    have heq : q t - p t ^ 2 = (num t - den t * p t ^ 2) / den t := by
      change num t / den t - p t ^ 2 = _; field_simp [hden_pos.ne']
    rw [heq, hid, abs_div, abs_of_pos hden_pos, abs_mul, abs_pow]
    have hden_inv : (den t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hden_pos zero_lt_two]; linarith
    have hnum_bd : |t| ^ 3 * |c₃ + c₄ * t + c₅ * t ^ 2 + c₆ * t ^ 3| ≤ M * |t| ^ 3 := by
      calc |t| ^ 3 * |c₃ + c₄ * t + c₅ * t ^ 2 + c₆ * t ^ 3|
          ≤ |t| ^ 3 * M := mul_le_mul_of_nonneg_left hpoly_bd (pow_nonneg (abs_nonneg t) 3)
        _ = M * |t| ^ 3 := by ring
    calc |t| ^ 3 * |c₃ + c₄ * t + c₅ * t ^ 2 + c₆ * t ^ 3| / den t
        = (den t)⁻¹ * (|t| ^ 3 * |c₃ + c₄ * t + c₅ * t ^ 2 + c₆ * t ^ 3|) := by ring
      _ ≤ 2 * (M * |t| ^ 3) := mul_le_mul hden_inv hnum_bd (by positivity) zero_lt_two.le
      _ = 2 * M * |t| ^ 3 := by ring
  have hβ_sq : β t ^ 2 = q t := by
    dsimp [β]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt hq_pos.le]
  have hmul : |β t - p t| * |β t + p t| = |q t - p t ^ 2| := by
    rw [← abs_mul, ← hβ_sq]; congr 1; ring
  have hsum_pos : 0 < |β t + p t| := lt_of_lt_of_le (abs_pos.mpr hx₁) hsum
  have hβ_diff : |β t - p t| ≤ C * |t| ^ 3 := by
    have hdiv : |β t - p t| = |q t - p t ^ 2| / |β t + p t| := by
      rw [← hmul, mul_div_cancel_right₀ _ hsum_pos.ne']
    rw [hdiv, div_eq_inv_mul]
    have hinv : |β t + p t|⁻¹ ≤ |x₁|⁻¹ := (inv_le_inv₀ hsum_pos (abs_pos.mpr hx₁)).mpr hsum
    calc |β t + p t|⁻¹ * |q t - p t ^ 2|
        ≤ |x₁|⁻¹ * (2 * M * |t| ^ 3) := mul_le_mul hinv hq_diff (abs_nonneg _) (by positivity)
      _ = C * |t| ^ 3 := by dsimp [C]; ring
  exact ⟨hq_pos, hβ_diff⟩

private lemma kkt_hessian_tangent_comb {n : Type*} [Fintype n]
    {B₁ B₂ G' : Matrix n n ℝ} (hG' : G'.IsSymm)
    {x' vBar' : EuclideanSpace ℝ n}
    (hx'1 : quadForm B₁ x' = 1) (hx'2 : quadForm B₂ x' = 1)
    (hG'x' : G' *ᵥ x'.ofLp = 0)
    (hG'_tan : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ B₁ *ᵥ x'.ofLp = 0 →
      u.ofLp ⬝ᵥ B₂ *ᵥ x'.ofLp = 0 → 0 ≤ quadForm G' u)
    (hv'1 : vBar'.ofLp ⬝ᵥ B₁ *ᵥ x'.ofLp = 0)
    (hv'2 : vBar'.ofLp ⬝ᵥ B₂ *ᵥ x'.ofLp = 0)
    (hv'G : quadForm G' vBar' = 0)
    (hG'v' : G' *ᵥ vBar'.ofLp ≠ 0) :
    ∃ θ₂ : ℝ, θ₂ ≠ 0 ∧ G' *ᵥ vBar'.ofLp = θ₂ • ((B₂ - B₁) *ᵥ x'.ofLp) := by
  have hker_G'v' : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ B₁ *ᵥ x'.ofLp = 0 → u.ofLp ⬝ᵥ B₂ *ᵥ x'.ofLp = 0 →
      u.ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp = 0 := by
    intro u hu1 hu2
    by_contra hc_ne
    let c : ℝ := u.ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp
    let Q : ℝ := quadForm G' u
    let ε : ℝ := -c / (|Q| + 1)
    have h1 : (vBar' + ε • u).ofLp ⬝ᵥ B₁ *ᵥ x'.ofLp = 0 := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
        hv'1, hu1, mul_zero, add_zero]
    have h2 : (vBar' + ε • u).ofLp ⬝ᵥ B₂ *ᵥ x'.ofLp = 0 := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
        hv'2, hu2, mul_zero, add_zero]
    have hnn := hG'_tan (vBar' + ε • u) h1 h2
    rw [quadForm_add_smul hG' vBar' u ε, hv'G, zero_add] at hnn
    have hden_pos : 0 < |Q| + 1 := by positivity
    have hnum_neg : -2 * (|Q| + 1) + Q < 0 := by linarith [le_abs_self Q]
    have hval : 2 * ε * c + ε ^ 2 * Q = c ^ 2 * (-2 * (|Q| + 1) + Q) / (|Q| + 1) ^ 2 := by
      dsimp [ε, c, Q]; field_simp [hden_pos.ne']
    have hlt : 2 * ε * c + ε ^ 2 * Q < 0 := by
      rw [hval]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc_ne) hnum_neg)
        (sq_pos_of_pos hden_pos)
    linarith
  obtain ⟨θ₁, θ₂, hcomb⟩ :=
    orthogonal_span_pair_of_ker_subset (B₁ *ᵥ x'.ofLp) (B₂ *ᵥ x'.ofLp) (G' *ᵥ vBar'.ofLp)
      hker_G'v'
  have hθ_sum : θ₁ + θ₂ = 0 := by
    have hdot := congr_arg (fun z : n → ℝ ↦ x'.ofLp ⬝ᵥ z) hcomb
    have hlhs : x'.ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp = 0 := by
      rw [dotProduct_mulVec_comm_symm hG', hG'x', dotProduct_zero]
    rw [hlhs, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← quadForm_apply, ← quadForm_apply, hx'1, hx'2, mul_one, mul_one] at hdot
    exact hdot.symm
  have hGv_form : G' *ᵥ vBar'.ofLp = θ₂ • ((B₂ - B₁) *ᵥ x'.ofLp) := by
    rw [hcomb, eq_neg_of_add_eq_zero_left hθ_sum, sub_mulVec, smul_sub, neg_smul]; abel
  refine ⟨θ₂, ?_, hGv_form⟩
  intro h0; apply hG'v'; rw [hGv_form, h0, zero_smul]

private lemma diagonal_curve_feas_and_approx {n : Type*} [Fintype n] [DecidableEq n]
    {δ₁ δ₂ : n → ℝ} {x' vBar' : EuclideanSpace ℝ n} {i₀ : n}
    (hx'1 : quadForm (diagonal δ₁) x' = 1) (hx'2 : quadForm (diagonal δ₂) x' = 1)
    (hv'1 : vBar'.ofLp ⬝ᵥ (diagonal δ₁) *ᵥ x'.ofLp = 0)
    (hv'2 : vBar'.ofLp ⬝ᵥ (diagonal δ₂) *ᵥ x'.ofLp = 0)
    (hδ₁ : δ₁ i₀ ≠ 0) (hδ₂ : δ₂ i₀ = 0) (hx'i₀ : x'.ofLp i₀ ≠ 0) :
    let d₂ : ℝ := quadForm (diagonal δ₂) vBar'
    let c_diff : ℝ := quadForm (diagonal δ₂ - diagonal δ₁) vBar'
    let s : ℝ := c_diff / (δ₁ i₀ * x'.ofLp i₀)
    let x₂ : EuclideanSpace ℝ n := (-d₂) • x' + s • EuclideanSpace.single i₀ (1 : ℝ)
    ∃ (γ : ℝ → EuclideanSpace ℝ n) (C_r : ℝ),
      0 < C_r ∧
      ContinuousAt γ 0 ∧
      γ 0 = x' ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        quadForm (diagonal δ₁) (γ t) = 1 ∧
        quadForm (diagonal δ₂) (γ t) = 1 ∧
        ‖γ t - (x' + t • vBar' + (t ^ 2 / 2) • x₂)‖ ≤ C_r * |t| ^ 3 := by
  intro d₂ c_diff s x₂
  let B₁ : Matrix n n ℝ := diagonal δ₁
  let B₂ : Matrix n n ℝ := diagonal δ₂
  have hB₁ : B₁.IsSymm := isSymm_diagonal δ₁
  have hB₂ : B₂.IsSymm := isSymm_diagonal δ₂
  let x₁ : ℝ := x'.ofLp i₀
  let v₁ : ℝ := vBar'.ofLp i₀
  let δ : ℝ := δ₁ i₀
  let e₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  let u₀ : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ if i = i₀ then 0 else x'.ofLp i
  let u₁ : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ if i = i₀ then 0 else vBar'.ofLp i
  let σ₀ : ℝ := if 0 < x₁ then 1 else -1
  have hσ_sq : σ₀ ^ 2 = 1 := by by_cases hx : 0 < x₁ <;> simp [σ₀, hx]
  have hσx₁ : σ₀ * |x₁| = x₁ := by
    by_cases hx : 0 < x₁
    · simp [σ₀, hx, abs_of_pos hx]
    · have hx_neg : x₁ < 0 := lt_of_le_of_ne (not_lt.mp hx) hx'i₀
      simp [σ₀, hx, abs_of_neg hx_neg]
  let α : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t ^ 2 * d₂))⁻¹
  let y : ℝ → EuclideanSpace ℝ n := fun t ↦ α t • (u₀ + t • u₁)
  let q_rat : ℝ → ℝ := fun t ↦ ((x₁ + t * v₁) ^ 2 + t ^ 2 * (x₁ * s)) / (1 + t ^ 2 * d₂)
  let β : ℝ → ℝ := fun t ↦ σ₀ * Real.sqrt (q_rat t)
  let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ y t + β t • e₀
  have hqB₂_uv : ∀ t : ℝ, quadForm B₂ (u₀ + t • u₁) = 1 + t ^ 2 * d₂ := fun t ↦ by
    have hsum : quadForm B₂ (u₀ + t • u₁) = quadForm B₂ (x' + t • vBar') := by
      rw [quadForm_diagonal_eq_sum, quadForm_diagonal_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · rw [hi]; simp [hδ₂]
      · simp [u₀, u₁, hi]
    rw [hsum, quadForm_add_smul hB₂ x' vBar' t, hx'2, hv'2]; ring
  have hqB₁_uv : ∀ t : ℝ,
      quadForm B₁ (u₀ + t • u₁) = 1 + t ^ 2 * quadForm B₁ vBar' - δ * (x₁ + t * v₁) ^ 2 :=
    fun t ↦ by
      have hfull : quadForm B₁ (x' + t • vBar') = 1 + t ^ 2 * quadForm B₁ vBar' := by
        rw [quadForm_add_smul hB₁ x' vBar' t, hx'1, hv'1]; ring
      rw [quadForm_diagonal_eq_sum] at hfull ⊢
      have hsplit1 : ∑ i : n, δ₁ i * (u₀ + t • u₁).ofLp i ^ 2 =
          δ₁ i₀ * (u₀ + t • u₁).ofLp i₀ ^ 2 +
            ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (u₀ + t • u₁).ofLp i ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      have hsplit2 : ∑ i : n, δ₁ i * (x' + t • vBar').ofLp i ^ 2 =
          δ₁ i₀ * (x' + t • vBar').ofLp i₀ ^ 2 +
            ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (x' + t • vBar').ofLp i ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (u₀ + t • u₁).ofLp i ^ 2 =
          ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (x' + t • vBar').ofLp i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [u₀, u₁, Finset.ne_of_mem_erase hi]
      have hzi : (u₀ + t • u₁).ofLp i₀ = 0 := by simp [u₀, u₁]
      rw [hsplit1, hzi, sq, mul_zero, mul_zero, zero_add, hcongr]
      rw [hsplit2] at hfull
      have hxi : (x' + t • vBar').ofLp i₀ = x₁ + t * v₁ := rfl
      rw [hxi] at hfull
      dsimp [δ] at hfull ⊢; linarith
  have hα_cont : ContinuousAt α 0 := by
    have hden : ContinuousAt (fun t : ℝ ↦ 1 + t ^ 2 * d₂) 0 := by fun_prop
    exact (Real.continuous_sqrt.continuousAt.comp hden).inv₀ (by simp)
  have hγ_cont : ContinuousAt γ 0 := by
    have hy_cont : ContinuousAt y 0 :=
      hα_cont.smul (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hq_cont : ContinuousAt q_rat 0 := by
      have hnum : Continuous fun t : ℝ ↦ (x₁ + t * v₁) ^ 2 + t ^ 2 * (x₁ * s) := by fun_prop
      have hden : Continuous fun t : ℝ ↦ 1 + t ^ 2 * d₂ := by fun_prop
      exact hnum.continuousAt.div hden.continuousAt (by simp)
    exact hy_cont.add ((continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp hq_cont)).smul continuousAt_const)
  have hγ0 : γ 0 = x' := by
    have hy0 : y 0 = u₀ := by simp [y, α]
    have hβ0 : β 0 = x₁ := by
      have hq0 : q_rat 0 = x₁ ^ 2 := by simp [q_rat]
      simp [β, hq0, Real.sqrt_sq_eq_abs, hσx₁]
    rw [show γ 0 = y 0 + β 0 • e₀ from rfl, hy0, hβ0]
    ext i
    by_cases hi : i = i₀
    · rw [hi]; simp [u₀, e₀, x₁]
    · simp [u₀, e₀, hi]
  obtain ⟨C_α, hCα_pos, hα_ev⟩ := alpha_approx_bound d₂
  obtain ⟨C_β, hCβ_pos, hβ_ev⟩ := beta_approx_bound d₂ x₁ v₁ s hx'i₀
  let p_vec : ℝ → EuclideanSpace ℝ n := fun t ↦ x' + t • vBar' + (t ^ 2 / 2) • x₂
  let r_vec : ℝ → EuclideanSpace ℝ n := fun t ↦ γ t - p_vec t
  let sx : ℝ := ∑ j : n, |x'.ofLp j|
  let sv : ℝ := ∑ j : n, |vBar'.ofLp j|
  have hsx_nn : 0 ≤ sx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsv_nn : 0 ≤ sv := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C_coord : ℝ := C_β + C_α * (sx + sv)
  have hCcoord_pos : 0 < C_coord := by
    have : 0 ≤ C_α * (sx + sv) := mul_nonneg hCα_pos.le (add_nonneg hsx_nn hsv_nn)
    linarith
  let C_r : ℝ := (Fintype.card n : ℝ) * C_coord + 1
  refine ⟨γ, C_r, by positivity, hγ_cont, hγ0, ?_⟩
  filter_upwards [hα_ev, hβ_ev] with t ⟨hden_pos, hαp, hα1⟩ ⟨hq_pos, hβp⟩
  have hq2_γ : quadForm B₂ (γ t) = 1 := by
    have hsame : quadForm B₂ (γ t) = quadForm B₂ (y t) := by
      rw [quadForm_diagonal_eq_sum, quadForm_diagonal_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · rw [hi]; simp [hδ₂]
      · simp [γ, e₀, hi]
    rw [hsame]
    change quadForm B₂ (α t • (u₀ + t • u₁)) = 1
    rw [quadForm_smul, hqB₂_uv t]
    have hαsq : α t ^ 2 = (1 + t ^ 2 * d₂)⁻¹ := by
      dsimp [α]; rw [inv_pow, Real.sq_sqrt hden_pos.le]
    rw [hαsq, inv_mul_cancel₀ hden_pos.ne']
  have hq1_γ : quadForm B₁ (γ t) = 1 := by
    have hsplit : quadForm B₁ (γ t) = quadForm B₁ (y t) + δ * β t ^ 2 := by
      rw [quadForm_diagonal_eq_sum, quadForm_diagonal_eq_sum]
      have h1 : ∑ i : n, δ₁ i * (γ t).ofLp i ^ 2 =
          δ₁ i₀ * (γ t).ofLp i₀ ^ 2 +
            ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (γ t).ofLp i ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      have h2 : ∑ i : n, δ₁ i * (y t).ofLp i ^ 2 =
          δ₁ i₀ * (y t).ofLp i₀ ^ 2 +
            ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (y t).ofLp i ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      have hyi : (y t).ofLp i₀ = 0 := by simp [y, u₀, u₁]
      have hγi : (γ t).ofLp i₀ = β t := by simp [γ, y, u₀, u₁, e₀]
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (γ t).ofLp i ^ 2 =
          ∑ i ∈ Finset.univ.erase i₀, δ₁ i * (y t).ofLp i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [γ, e₀, Finset.ne_of_mem_erase hi]
      rw [h1, hγi, hcongr, h2, hyi]
      dsimp [δ]; ring
    have hq_id : δ * β t ^ 2 = 1 - quadForm B₁ (y t) := by
      have hβsq : β t ^ 2 = q_rat t := by
        dsimp [β]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt hq_pos.le]
      have hy1 : quadForm B₁ (y t) =
          (1 + t ^ 2 * quadForm B₁ vBar' - δ * (x₁ + t * v₁) ^ 2) / (1 + t ^ 2 * d₂) := by
        change quadForm B₁ (α t • (u₀ + t • u₁)) = _
        rw [quadForm_smul, hqB₁_uv t]
        have hαsq : α t ^ 2 = (1 + t ^ 2 * d₂)⁻¹ := by
          dsimp [α]; rw [inv_pow, Real.sq_sqrt hden_pos.le]
        rw [hαsq]; ring
      have hcdiff : c_diff = d₂ - quadForm B₁ vBar' := by
        dsimp [c_diff, d₂, B₁, B₂]; rw [sub_mulVec, dotProduct_sub]
      have hxs : δ * (x₁ * s) = c_diff := by
        dsimp [s, δ, x₁]; field_simp [hδ₁, hx'i₀]
      rw [hβsq, hy1]; dsimp [q_rat]
      field_simp [hden_pos.ne']
      rw [quadForm_apply] at hcdiff
      linear_combination t ^ 2 * hxs + t ^ 2 * hcdiff
    rw [hsplit, hq_id, add_sub_cancel]
  have hr_le : ‖r_vec t‖ ≤ C_r * |t| ^ 3 := by
    have ht3_nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
    have hcoord : ∀ j : n, |(r_vec t).ofLp j| ≤ C_coord * |t| ^ 3 := fun j ↦ by
      by_cases hj : j = i₀
      · rw [hj]
        have hr_i₀ : (r_vec t).ofLp i₀ =
            β t - (x₁ + t * v₁ + (t ^ 2 / 2) * (s - d₂ * x₁)) := by
          simp [r_vec, γ, p_vec, y, u₀, u₁, e₀, x₂, x₁, v₁]; ring
        rw [hr_i₀]
        have hle : C_β ≤ C_coord := by
          have : 0 ≤ C_α * (sx + sv) := mul_nonneg hCα_pos.le (add_nonneg hsx_nn hsv_nn)
          dsimp [C_coord]; linarith
        exact le_trans hβp (mul_le_mul_of_nonneg_right hle ht3_nn)
      · have hr_j : (r_vec t).ofLp j =
            (α t - (1 - (d₂ / 2) * t ^ 2)) * x'.ofLp j + (α t - 1) * t * vBar'.ofLp j := by
          simp [r_vec, γ, p_vec, y, u₀, u₁, e₀, x₂, hj]; ring
        rw [hr_j]
        have h1 : |(α t - (1 - (d₂ / 2) * t ^ 2)) * x'.ofLp j| ≤
            C_α * |x'.ofLp j| * |t| ^ 3 := by
          rw [abs_mul]
          calc |α t - (1 - d₂ / 2 * t ^ 2)| * |x'.ofLp j|
              ≤ (C_α * |t| ^ 3) * |x'.ofLp j| :=
                mul_le_mul_of_nonneg_right hαp (abs_nonneg _)
            _ = C_α * |x'.ofLp j| * |t| ^ 3 := by ring
        have h2 : |(α t - 1) * t * vBar'.ofLp j| ≤ C_α * |vBar'.ofLp j| * |t| ^ 3 := by
          rw [abs_mul, abs_mul]
          have h3 : |α t - 1| * |t| ≤ C_α * |t| ^ 3 := by
            calc |α t - 1| * |t| ≤ (C_α * |t| ^ 2) * |t| :=
                  mul_le_mul_of_nonneg_right hα1 (abs_nonneg t)
              _ = C_α * |t| ^ 3 := by ring
          calc |α t - 1| * |t| * |vBar'.ofLp j|
              ≤ (C_α * |t| ^ 3) * |vBar'.ofLp j| :=
                mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
            _ = C_α * |vBar'.ofLp j| * |t| ^ 3 := by ring
        have hx_le : |x'.ofLp j| ≤ sx :=
          Finset.single_le_sum (f := fun k : n ↦ |x'.ofLp k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
        have hv_le : |vBar'.ofLp j| ≤ sv :=
          Finset.single_le_sum (f := fun k : n ↦ |vBar'.ofLp k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
        have hsum_le : |x'.ofLp j| + |vBar'.ofLp j| ≤ sx + sv := add_le_add hx_le hv_le
        have hcoeff_le : C_α * (|x'.ofLp j| + |vBar'.ofLp j|) ≤ C_coord := by
          have : C_α * (|x'.ofLp j| + |vBar'.ofLp j|) ≤ C_α * (sx + sv) :=
            mul_le_mul_of_nonneg_left hsum_le hCα_pos.le
          dsimp [C_coord]; linarith
        calc |(α t - (1 - d₂ / 2 * t ^ 2)) * x'.ofLp j + (α t - 1) * t * vBar'.ofLp j|
            ≤ |(α t - (1 - d₂ / 2 * t ^ 2)) * x'.ofLp j| + |(α t - 1) * t * vBar'.ofLp j| :=
              abs_add_le _ _
          _ ≤ C_α * |x'.ofLp j| * |t| ^ 3 + C_α * |vBar'.ofLp j| * |t| ^ 3 := add_le_add h1 h2
          _ = (C_α * (|x'.ofLp j| + |vBar'.ofLp j|)) * |t| ^ 3 := by ring
          _ ≤ C_coord * |t| ^ 3 := mul_le_mul_of_nonneg_right hcoeff_le ht3_nn
    have hnsq : ‖r_vec t‖ ^ 2 ≤ (C_r * |t| ^ 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : n, ‖(r_vec t).ofLp j‖ ^ 2 ≤ (C_coord * |t| ^ 3) ^ 2 := fun j ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      have hsum : ∑ j : n, ‖(r_vec t).ofLp j‖ ^ 2 ≤
          (Fintype.card n : ℝ) * (C_coord * |t| ^ 3) ^ 2 := by
        calc ∑ j : n, ‖(r_vec t).ofLp j‖ ^ 2
            ≤ ∑ _j : n, (C_coord * |t| ^ 3) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (Fintype.card n : ℝ) * (C_coord * |t| ^ 3) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc1 : (1 : ℝ) ≤ Fintype.card n := by
        exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i₀⟩)
      have hcard_sq : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := by nlinarith
      have hle1 : (Fintype.card n : ℝ) * C_coord ^ 2 ≤ C_r ^ 2 := by
        have hcr_ge : (Fintype.card n : ℝ) * C_coord ≤ C_r := by dsimp [C_r]; linarith
        calc (Fintype.card n : ℝ) * C_coord ^ 2
            ≤ (Fintype.card n : ℝ) ^ 2 * C_coord ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _)
          _ = ((Fintype.card n : ℝ) * C_coord) ^ 2 := by ring
          _ ≤ C_r ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hCcoord_pos.le) hcr_ge 2
      calc ∑ j : n, ‖(r_vec t).ofLp j‖ ^ 2
          ≤ ((Fintype.card n : ℝ) * C_coord ^ 2) * (|t| ^ 3) ^ 2 := by linarith [show
              (Fintype.card n : ℝ) * (C_coord * |t| ^ 3) ^ 2 =
                ((Fintype.card n : ℝ) * C_coord ^ 2) * (|t| ^ 3) ^ 2 by ring]
        _ ≤ C_r ^ 2 * (|t| ^ 3) ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
        _ = (C_r * |t| ^ 3) ^ 2 := by ring
    exact le_of_sq_le_sq hnsq (mul_nonneg (by positivity) ht3_nn)
  exact ⟨hq1_γ, hq2_γ, hr_le⟩

private lemma third_order_curve_contradiction {n : Type*} [Fintype n] [DecidableEq n]
    {A₀' G' : Matrix n n ℝ} {F' : Set (EuclideanSpace ℝ n)}
    (hG' : G'.IsSymm)
    {δ₁ δ₂ : n → ℝ} {x' vBar' : EuclideanSpace ℝ n} {i₀ : n}
    (hFeas_obj : ∀ y : EuclideanSpace ℝ n,
      quadForm (diagonal δ₁) y = 1 → quadForm (diagonal δ₂) y = 1 →
        y ∈ F' ∧ quadForm G' y = quadForm A₀' y - quadForm A₀' x')
    (hx'_min : IsLocalMinOn (quadForm A₀') F' x')
    (hx'1 : quadForm (diagonal δ₁) x' = 1) (hx'2 : quadForm (diagonal δ₂) x' = 1)
    (hG'x' : G' *ᵥ x'.ofLp = 0)
    (hG'_tan : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ (diagonal δ₁) *ᵥ x'.ofLp = 0 →
      u.ofLp ⬝ᵥ (diagonal δ₂) *ᵥ x'.ofLp = 0 → 0 ≤ quadForm G' u)
    (hv'1 : vBar'.ofLp ⬝ᵥ (diagonal δ₁) *ᵥ x'.ofLp = 0)
    (hv'2 : vBar'.ofLp ⬝ᵥ (diagonal δ₂) *ᵥ x'.ofLp = 0)
    (hv'G : quadForm G' vBar' = 0)
    (hG'v' : G' *ᵥ vBar'.ofLp ≠ 0)
    (hv'_diff : quadForm (diagonal δ₂ - diagonal δ₁) vBar' ≠ 0)
    (hδ₁ : δ₁ i₀ ≠ 0) (hδ₂ : δ₂ i₀ = 0) (hx'i₀ : x'.ofLp i₀ ≠ 0) :
    False := by
  let B₁ : Matrix n n ℝ := diagonal δ₁
  let B₂ : Matrix n n ℝ := diagonal δ₂
  obtain ⟨θ₂, hθ₂, hGv_form⟩ :=
    kkt_hessian_tangent_comb hG' hx'1 hx'2 hG'x' hG'_tan hv'1 hv'2 hv'G hG'v'
  let d₂ : ℝ := quadForm B₂ vBar'
  let c_diff : ℝ := quadForm (B₂ - B₁) vBar'
  let s : ℝ := c_diff / (δ₁ i₀ * x'.ofLp i₀)
  let e₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  let x₂ : EuclideanSpace ℝ n := (-d₂) • x' + s • e₀
  let k : ℝ := x₂.ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp
  have hk_eq : k = -(θ₂ * c_diff) := by
    have he₀_dot : e₀.ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp = -(θ₂ * (δ₁ i₀ * x'.ofLp i₀)) := by
      have he₀_mul : e₀.ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp = (G' *ᵥ vBar'.ofLp) i₀ := by
        simp [e₀, dotProduct]
      rw [he₀_mul, hGv_form, Pi.smul_apply, smul_eq_mul, sub_mulVec, Pi.sub_apply,
        mulVec_diagonal, mulVec_diagonal, hδ₂, zero_mul, zero_sub]
      ring
    dsimp [k, x₂]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec_comm_symm hG', hG'x', dotProduct_zero, mul_zero, zero_add, he₀_dot]
    dsimp [s]; field_simp [hδ₁, hx'i₀]
  have hk_ne : k ≠ 0 := by rw [hk_eq]; exact neg_ne_zero.mpr (mul_ne_zero hθ₂ hv'_diff)
  obtain ⟨γ, C_r, hCr_pos, hγ_cont, hγ0, hcurve_ev⟩ :=
    diagonal_curve_feas_and_approx hx'1 hx'2 hv'1 hv'2 hδ₁ hδ₂ hx'i₀
  let p_vec : ℝ → EuclideanSpace ℝ n := fun t ↦ x' + t • vBar' + (t ^ 2 / 2) • x₂
  let r_vec : ℝ → EuclideanSpace ℝ n := fun t ↦ γ t - p_vec t
  have hγ_feas : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      quadForm G' (γ t) = quadForm A₀' (γ t) - quadForm A₀' x' ∧ γ t ∈ F' := by
    filter_upwards [hcurve_ev] with t ⟨hq1, hq2, _⟩
    exact (hFeas_obj (γ t) hq1 hq2).symm
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[F'] x') :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hγ0] using hγ_cont.tendsto,
      hγ_feas.mono fun _ h ↦ h.2⟩
  let K_G : ℝ := ∑ i : n, ∑ j : n, |G' i j|
  let GvNorm : ℝ := ‖WithLp.toLp 2 (G' *ᵥ vBar'.ofLp)‖
  let C_w : ℝ := ‖x₂‖ / 2 + C_r
  let C_err : ℝ := 2 * GvNorm * C_r + K_G * C_w ^ 2 + 1
  have hK_nn : 0 ≤ K_G := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCerr_pos : 0 < C_err := by have : 0 ≤ GvNorm := norm_nonneg _; positivity
  have ht1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ht.le
  have hev_err : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      0 ≤ quadForm G' (γ t) ∧ |quadForm G' (γ t) - k * t ^ 3| ≤ C_err * |t| ^ 4 := by
    filter_upwards [hγ_feas, hγ_tend.eventually hx'_min, hcurve_ev, ht1] with
      t ⟨hobj, _⟩ hmin ⟨_, _, hrt⟩ htab
    have hnn : 0 ≤ quadForm G' (γ t) := by
      have : 0 ≤ quadForm A₀' (γ t) - quadForm A₀' x' := sub_nonneg.mpr hmin
      linarith
    let w : EuclideanSpace ℝ n := (t ^ 2 / 2) • x₂ + r_vec t
    have hγ_split : γ t = x' + (t • vBar' + w) := by dsimp [w, r_vec, p_vec]; abel
    have hG_γ : quadForm G' (γ t) = quadForm G' (t • vBar' + w) := by
      rw [hγ_split, quadForm_add hG']
      have hGx_q : quadForm G' x' = 0 := by rw [quadForm_apply, hG'x', dotProduct_zero]
      have hGwx : (t • vBar' + w).ofLp ⬝ᵥ G' *ᵥ x'.ofLp = 0 := by rw [hG'x', dotProduct_zero]
      rw [hGx_q, hGwx, mul_zero, zero_add, zero_add]
    have hG_exp : quadForm G' (γ t) - k * t ^ 3 =
        2 * t * ((r_vec t).ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp) + quadForm G' w := by
      rw [hG_γ, quadForm_add hG' (t • vBar') w, quadForm_smul, hv'G, mul_zero, zero_add]
      have hcross : w.ofLp ⬝ᵥ G' *ᵥ (t • vBar').ofLp =
          t ^ 3 / 2 * k + t * ((r_vec t).ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp) := by
        dsimp [w]
        simp only [mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        dsimp [k]; ring
      rw [hcross]; ring
    have hw_bd : ‖w‖ ≤ C_w * |t| ^ 2 := by
      have ht3_le : |t| ^ 3 ≤ |t| ^ 2 := by
        calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
          _ ≤ 1 * |t| ^ 2 := mul_le_mul_of_nonneg_right htab (sq_nonneg _)
          _ = |t| ^ 2 := one_mul _
      calc ‖w‖ ≤ ‖(t ^ 2 / 2) • x₂‖ + ‖r_vec t‖ := norm_add_le _ _
        _ = |t ^ 2 / 2| * ‖x₂‖ + ‖r_vec t‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (|t| ^ 2 / 2) * ‖x₂‖ + C_r * |t| ^ 3 := by
            rw [abs_div, abs_pow, sq_abs, abs_of_pos zero_lt_two]; gcongr
        _ ≤ (|t| ^ 2 / 2) * ‖x₂‖ + C_r * |t| ^ 2 := by gcongr
        _ = C_w * |t| ^ 2 := by dsimp [C_w]; ring
    have hterm1 : |2 * t * ((r_vec t).ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp)| ≤ 2 * GvNorm * C_r * |t| ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have h1 : |(r_vec t).ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp| ≤ GvNorm * (C_r * |t| ^ 3) :=
        le_trans (abs_dotProduct_mulVec_le G' (r_vec t) vBar')
          (mul_le_mul_of_nonneg_left hrt (norm_nonneg _))
      calc 2 * |t| * |(r_vec t).ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp|
          ≤ 2 * |t| * (GvNorm * (C_r * |t| ^ 3)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * GvNorm * C_r * |t| ^ 4 := by ring
    have hterm2 : |quadForm G' w| ≤ K_G * C_w ^ 2 * |t| ^ 4 := by
      calc |quadForm G' w| ≤ K_G * ‖w‖ ^ 2 := abs_quadForm_le_bound G' w
        _ ≤ K_G * (C_w * |t| ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_bd 2) hK_nn
        _ = K_G * C_w ^ 2 * |t| ^ 4 := by ring
    have hbd_tot : |quadForm G' (γ t) - k * t ^ 3| ≤ C_err * |t| ^ 4 := by
      rw [hG_exp]
      have hcoeff : 2 * GvNorm * C_r + K_G * C_w ^ 2 ≤ C_err := by dsimp [C_err]; linarith
      calc |2 * t * ((r_vec t).ofLp ⬝ᵥ G' *ᵥ vBar'.ofLp) + quadForm G' w|
          ≤ 2 * GvNorm * C_r * |t| ^ 4 + K_G * C_w ^ 2 * |t| ^ 4 :=
            le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
        _ = (2 * GvNorm * C_r + K_G * C_w ^ 2) * |t| ^ 4 := by ring
        _ ≤ C_err * |t| ^ 4 := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg t) 4)
    exact ⟨hnn, hbd_tot⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hev_err
  let δ₀ : ℝ := min (r / 2) (|k| / (2 * C_err))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_pos) (div_pos (abs_pos.mpr hk_ne) (by positivity))
  let t : ℝ := if 0 < k then -δ₀ else δ₀
  have habs_t : |t| = δ₀ := by dsimp [t]; split_ifs <;> simp [abs_of_pos hδ₀_pos]
  have hdist : dist t 0 < r := by
    rw [dist_zero_right, Real.norm_eq_abs, habs_t]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  obtain ⟨hnn, hbd⟩ := hr hdist
  have hkt3 : k * t ^ 3 = -(|k| * δ₀ ^ 3) := by
    dsimp [t]; split_ifs with hk_pos
    · rw [abs_of_pos hk_pos]; ring
    · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hk_pos) hk_ne
      rw [abs_of_neg hk_neg]; ring
  have hCδ : C_err * δ₀ ≤ |k| / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (r / 2) (|k| / (2 * C_err))) hCerr_pos.le
    have h2 : C_err * (|k| / (2 * C_err)) = |k| / 2 := by field_simp [hCerr_pos.ne']
    linarith
  have hle_neg : quadForm G' (γ t) ≤ -(|k| / 2) * δ₀ ^ 3 := by
    have h1 := (abs_le.mp hbd).2
    rw [habs_t, hkt3] at h1
    have h2 : C_err * δ₀ ^ 4 ≤ (|k| / 2) * δ₀ ^ 3 := by
      calc C_err * δ₀ ^ 4 = (C_err * δ₀) * δ₀ ^ 3 := by ring
        _ ≤ (|k| / 2) * δ₀ ^ 3 := mul_le_mul_of_nonneg_right hCδ (pow_nonneg hδ₀_pos.le 3)
    linarith
  have hlt_zero : -(|k| / 2) * δ₀ ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos (abs_pos.mpr hk_ne))) (pow_pos hδ₀_pos 3)
  linarith

private lemma exists_simultaneous_congruence_diag_of_pencil_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) :
    ∃ (P : Matrix n n ℝ) (d₁ d₂ : n → ℝ),
      IsUnit P ∧ Pᵀ * A₁ * P = diagonal d₁ ∧ Pᵀ * A₂ * P = diagonal d₂ := by
  by_cases hne : Nonempty n
  · obtain ⟨μ₁, μ₂, hS⟩ := hPD
    by_cases hμ₂ : μ₂ = 0
    · obtain ⟨P, d₂, hP, hPSP, hPA₂P⟩ := hS.exists_simultaneous_congruence_diag hA₂
      have hμ₁ : μ₁ ≠ 0 := by
        intro h0
        rw [h0, hμ₂, zero_smul, zero_smul, add_zero, Matrix.mul_zero, Matrix.zero_mul] at hPSP
        have h01 := congr_fun (congr_fun hPSP hne.some) hne.some
        simp at h01
      refine ⟨P, fun _ ↦ μ₁⁻¹, d₂, hP, ?_, hPA₂P⟩
      have h1 : μ₁ • (Pᵀ * A₁ * P) = 1 := by
        simpa [hμ₂, Matrix.mul_smul, Matrix.smul_mul] using hPSP
      calc Pᵀ * A₁ * P = μ₁⁻¹ • (μ₁ • (Pᵀ * A₁ * P)) := by
            rw [smul_smul, inv_mul_cancel₀ hμ₁, one_smul]
        _ = μ₁⁻¹ • (1 : Matrix n n ℝ) := by rw [h1]
        _ = diagonal (fun _ ↦ μ₁⁻¹) := by ext i j; by_cases hij : i = j <;> simp [hij]
    · obtain ⟨P, d₁, hP, hPSP, hPA₁P⟩ := hS.exists_simultaneous_congruence_diag hA₁
      refine ⟨P, d₁, fun i ↦ (1 - μ₁ * d₁ i) / μ₂, hP, hPA₁P, ?_⟩
      have hlin : μ₁ • diagonal d₁ + μ₂ • (Pᵀ * A₂ * P) = 1 := by
        rw [← hPA₁P, ← hPSP]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h2 : μ₂ • (Pᵀ * A₂ * P) = diagonal (fun i ↦ 1 - μ₁ * d₁ i) := by
        have hsub : μ₂ • (Pᵀ * A₂ * P) = 1 - μ₁ • diagonal d₁ := eq_sub_of_add_eq' hlin
        rw [hsub]; ext i j; by_cases hij : i = j <;> simp [hij]
      calc Pᵀ * A₂ * P = μ₂⁻¹ • (μ₂ • (Pᵀ * A₂ * P)) := by
            rw [smul_smul, inv_mul_cancel₀ hμ₂, one_smul]
        _ = μ₂⁻¹ • diagonal (fun i ↦ 1 - μ₁ * d₁ i) := by rw [h2]
        _ = diagonal (fun i ↦ (1 - μ₁ * d₁ i) / μ₂) := by
            ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
  · rw [not_nonempty_iff] at hne
    exact ⟨1, 0, 0, isUnit_one, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **Impossibility of local optimality when a tangent null direction does not lie in `ker G` and
`quadForm (A₂ - A₁) vBar ≠ 0`** (Case (c) of Theorem 4.4): under
`HasPencilPosDef A₁ A₂` and LICQ at `x`, if `x` is a local minimizer on `qq2FeasibleSet A₁ A₂`
with KKT multipliers `(α, β)` and `G = A₀ + α • A₁ + β • A₂`, no tangent vector `vBar` can
simultaneously satisfy `quadForm G vBar = 0`, `G *ᵥ vBar ≠ 0`, and `quadForm (A₂ - A₁) vBar ≠ 0`.
-/
theorem not_isLocalMinOn_of_tangent_null_eigenvector_ne_zero {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂)
    {x : EuclideanSpace ℝ n} (hx1 : quadForm A₁ x = 1) (hx2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    (hlicq : (qq2Program A₀ A₁ A₂).HasLICQ x)
    {α β : ℝ} (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (htan : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → u.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
        0 ≤ quadForm (A₀ + α • A₁ + β • A₂) u)
    {vBar : EuclideanSpace ℝ n} (hv1 : vBar.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0)
    (hv2 : vBar.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0)
    (hvG : quadForm (A₀ + α • A₁ + β • A₂) vBar = 0)
    (hGv : (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp ≠ 0)
    (hc_ne : quadForm (A₂ - A₁) vBar ≠ 0) :
    False := by
  classical
  obtain ⟨P, d₁, d₂, hP, hPA₁P, hPA₂P⟩ :=
    exists_simultaneous_congruence_diag_of_pencil_posDef hA₁ hA₂ hPD
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Pe : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun y ↦ WithLp.toLp 2 (P *ᵥ y.ofLp)
        invFun := fun z ↦ WithLp.toLp 2 (P⁻¹ *ᵥ z.ofLp)
        map_add' := fun u v ↦ by ext i; simp [mulVec_add]
        map_smul' := fun r u ↦ by ext i; simp [mulVec_smul]
        left_inv := fun u ↦ by
          ext i
          change (P⁻¹ *ᵥ (P *ᵥ u.ofLp)) i = u.ofLp i
          rw [mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det, one_mulVec]
        right_inv := fun z ↦ by
          ext i
          change (P *ᵥ (P⁻¹ *ᵥ z.ofLp)) i = z.ofLp i
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, one_mulVec] }
  let A₀' : Matrix n n ℝ := Pᵀ * A₀ * P
  let A₁' : Matrix n n ℝ := diagonal d₁
  let A₂' : Matrix n n ℝ := diagonal d₂
  let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
  let G' : Matrix n n ℝ := Pᵀ * G * P
  have hG_symm : G.IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
  have hG'_symm : G'.IsSymm := by
    simp only [G', Matrix.IsSymm, transpose_mul, transpose_transpose, hG_symm.eq, Matrix.mul_assoc]
  have hG'_comb : G' = A₀' + α • A₁' + β • A₂' := by
    dsimp [G', G, A₀', A₁', A₂']
    rw [← hPA₁P, ← hPA₂P]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hquad_congr : ∀ (M : Matrix n n ℝ) (y : EuclideanSpace ℝ n),
      quadForm (Pᵀ * M * P) y = quadForm M (Pe y) := fun M y ↦ by
    change y.ofLp ⬝ᵥ (Pᵀ * M * P) *ᵥ y.ofLp = (P *ᵥ y.ofLp) ⬝ᵥ M *ᵥ (P *ᵥ y.ofLp)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hdot_congr : ∀ (M : Matrix n n ℝ) (u v : EuclideanSpace ℝ n),
      u.ofLp ⬝ᵥ (Pᵀ * M * P) *ᵥ v.ofLp = (Pe u).ofLp ⬝ᵥ M *ᵥ (Pe v).ofLp := fun M u v ↦ by
    change u.ofLp ⬝ᵥ (Pᵀ * M * P) *ᵥ v.ofLp = (P *ᵥ u.ofLp) ⬝ᵥ M *ᵥ (P *ᵥ v.ofLp)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  let x' : EuclideanSpace ℝ n := Pe.symm x
  let vBar' : EuclideanSpace ℝ n := Pe.symm vBar
  have hPex' : Pe x' = x := Pe.apply_symm_apply x
  have hPev' : Pe vBar' = vBar := Pe.apply_symm_apply vBar
  have hx'1 : quadForm A₁' x' = 1 := by
    rw [show A₁' = Pᵀ * A₁ * P from hPA₁P.symm, hquad_congr, hPex', hx1]
  have hx'2 : quadForm A₂' x' = 1 := by
    rw [show A₂' = Pᵀ * A₂ * P from hPA₂P.symm, hquad_congr, hPex', hx2]
  have hG'x' : G' *ᵥ x'.ofLp = 0 := by
    have hPe_x : P *ᵥ x'.ofLp = x.ofLp := congr_arg WithLp.ofLp hPex'
    change (Pᵀ * G * P) *ᵥ x'.ofLp = 0
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hPe_x, hgrad, mulVec_zero]
  have hG'v' : G' *ᵥ vBar'.ofLp ≠ 0 := by
    intro h0
    have hPe_v : P *ᵥ vBar'.ofLp = vBar.ofLp := congr_arg WithLp.ofLp hPev'
    change (Pᵀ * G * P) *ᵥ vBar'.ofLp = 0 at h0
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hPe_v] at h0
    have hPt_det : IsUnit Pᵀ.det := by simpa [det_transpose] using hP_det
    have h0' := congr_arg (fun z : n → ℝ ↦ (Pᵀ)⁻¹ *ᵥ z) h0
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPt_det, one_mulVec, mulVec_zero] at h0'
    exact hGv h0'
  have hv'1 : vBar'.ofLp ⬝ᵥ A₁' *ᵥ x'.ofLp = 0 := by
    rw [show A₁' = Pᵀ * A₁ * P from hPA₁P.symm, hdot_congr, hPev', hPex', hv1]
  have hv'2 : vBar'.ofLp ⬝ᵥ A₂' *ᵥ x'.ofLp = 0 := by
    rw [show A₂' = Pᵀ * A₂ * P from hPA₂P.symm, hdot_congr, hPev', hPex', hv2]
  have hv'G : quadForm G' vBar' = 0 := by
    rw [show G' = Pᵀ * G * P from rfl, hquad_congr, hPev']; exact hvG
  have hc'_ne : quadForm (A₂' - A₁') vBar' ≠ 0 := by
    rw [quadForm_sub_matrix, show A₂' = Pᵀ * A₂ * P from hPA₂P.symm,
      show A₁' = Pᵀ * A₁ * P from hPA₁P.symm, hquad_congr, hquad_congr, hPev',
      ← quadForm_sub_matrix]
    exact hc_ne
  have hx'_min : IsLocalMinOn (quadForm A₀') (qq2FeasibleSet A₁' A₂') x' := by
    have hset : ∀ y : EuclideanSpace ℝ n,
        y ∈ qq2FeasibleSet A₁' A₂' → Pe y ∈ qq2FeasibleSet A₁ A₂ := fun y hy ↦ by
      refine ⟨?_, ?_⟩
      · rw [← hquad_congr, hPA₁P]; exact hy.1
      · rw [← hquad_congr, hPA₂P]; exact hy.2
    have htend : Tendsto Pe (𝓝[qq2FeasibleSet A₁' A₂'] x') (𝓝[qq2FeasibleSet A₁ A₂] x) :=
      tendsto_nhdsWithin_iff.2
        ⟨(by simpa [hPex'] using (Pe.continuous.tendsto x').mono_left nhdsWithin_le_nhds),
          eventually_nhdsWithin_of_forall fun y hy ↦ hset y hy⟩
    filter_upwards [htend.eventually hmin] with y hy
    change quadForm A₀' x' ≤ quadForm A₀' y
    rw [show A₀' = Pᵀ * A₀ * P from rfl, hquad_congr, hquad_congr, hPex']
    exact hy
  have hG'_tan : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ A₁' *ᵥ x'.ofLp = 0 → u.ofLp ⬝ᵥ A₂' *ᵥ x'.ofLp = 0 → 0 ≤ quadForm G' u := by
    intro u hu1 hu2
    rw [show A₁' = Pᵀ * A₁ * P from hPA₁P.symm, hdot_congr, hPex'] at hu1
    rw [show A₂' = Pᵀ * A₂ * P from hPA₂P.symm, hdot_congr, hPex'] at hu2
    rw [show G' = Pᵀ * G * P from rfl, hquad_congr]
    exact htan (Pe u) hu1 hu2
  have hdiff_ne : (A₁' - A₂') *ᵥ x'.ofLp ≠ 0 := by
    intro h0
    rw [qq2Program_hasLICQ_iff_of_eq A₀ hA₁ hA₂ hx2, Fintype.linearIndependent_iff] at hlicq
    have hAeq : A₁ *ᵥ x.ofLp = A₂ *ᵥ x.ofLp := by
      have hPe_x : P *ᵥ x'.ofLp = x.ofLp := congr_arg WithLp.ofLp hPex'
      have h1 : Pᵀ *ᵥ (A₁ *ᵥ x.ofLp - A₂ *ᵥ x.ofLp) = 0 := by
        rw [mulVec_sub, ← hPe_x, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
          hPA₁P, hPA₂P, ← sub_mulVec]
        exact h0
      have hPt_det : IsUnit Pᵀ.det := by simpa [det_transpose] using hP_det
      have h2 := congr_arg (fun z : n → ℝ ↦ (Pᵀ)⁻¹ *ᵥ z) h1
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPt_det, one_mulVec, mulVec_zero] at h2
      exact sub_eq_zero.mp h2
    have hc := hlicq ![1, -1] (by rw [Fin.sum_univ_two]; simp [hAeq])
    have hc0 : (1 : ℝ) = 0 := hc 0
    norm_num at hc0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, ((A₁' - A₂') *ᵥ x'.ofLp) i₀ ≠ 0 := by
    by_contra! hall; exact hdiff_ne (funext hall)
  have hi₀_eval : (d₁ i₀ - d₂ i₀) * x'.ofLp i₀ ≠ 0 := by
    simpa [A₁', A₂', sub_mulVec, mulVec_diagonal] using hi₀
  have hd_ne : d₁ i₀ ≠ d₂ i₀ := fun heq ↦ hi₀_eval (by rw [heq, sub_self, zero_mul])
  have hx'i₀ : x'.ofLp i₀ ≠ 0 := fun heq ↦ hi₀_eval (by rw [heq, mul_zero])
  have hGx'_q : quadForm G' x' = 0 := by rw [quadForm_apply, hG'x', dotProduct_zero]
  have hG'_val : ∀ y : EuclideanSpace ℝ n,
      quadForm A₁' y = 1 → quadForm A₂' y = 1 →
      quadForm G' y = quadForm A₀' y - quadForm A₀' x' := fun y hy1 hy2 ↦ by
    have h0 := hGx'_q
    rw [hG'_comb, quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix,
      quadForm_smul_matrix, hx'1, hx'2] at h0
    rw [hG'_comb, quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix,
      quadForm_smul_matrix, hy1, hy2]
    linarith
  by_cases hd₁ : d₁ i₀ = 0
  · have hd₂ : d₂ i₀ ≠ 0 := fun h0 ↦ hd_ne (hd₁.trans h0.symm)
    refine third_order_curve_contradiction hG'_symm (δ₁ := d₂) (δ₂ := d₁) (x' := x')
      (vBar' := vBar') (i₀ := i₀) (F' := qq2FeasibleSet A₁' A₂')
      (fun y hy1 hy2 ↦ ⟨⟨hy2, hy1.le⟩, hG'_val y hy2 hy1⟩)
      hx'_min hx'2 hx'1 hG'x' (fun u hu1 hu2 ↦ hG'_tan u hu2 hu1)
      hv'2 hv'1 hv'G hG'v' ?_ hd₂ hd₁ hx'i₀
    rw [quadForm_sub_matrix] at hc'_ne ⊢
    intro h0; apply hc'_ne; linarith
  · let c₂ : ℝ := d₁ i₀ / (d₁ i₀ - d₂ i₀)
    let c₁ : ℝ := d₂ i₀ / (d₁ i₀ - d₂ i₀)
    have hc₂_ne : c₂ ≠ 0 := div_ne_zero hd₁ (sub_ne_zero.mpr hd_ne)
    have hcdiff : c₂ - c₁ = 1 := by
      dsimp [c₂, c₁]; field_simp [sub_ne_zero.mpr hd_ne]
    let δ₂ : n → ℝ := fun i ↦ c₂ * d₂ i - c₁ * d₁ i
    have hδ₂_diag : diagonal δ₂ = c₂ • A₂' - c₁ • A₁' := by
      ext i j; by_cases hij : i = j <;> simp [δ₂, A₁', A₂', hij]
    have hδ₂_i₀ : δ₂ i₀ = 0 := by
      dsimp [δ₂, c₂, c₁]; field_simp [sub_ne_zero.mpr hd_ne]; ring
    have hq_δ₂ : ∀ y : EuclideanSpace ℝ n,
        quadForm (diagonal δ₂) y = c₂ * quadForm A₂' y - c₁ * quadForm A₁' y := fun y ↦ by
      rw [hδ₂_diag, quadForm_sub_matrix, quadForm_smul_matrix, quadForm_smul_matrix]
    refine third_order_curve_contradiction hG'_symm (δ₁ := d₁) (δ₂ := δ₂) (x' := x')
      (vBar' := vBar') (i₀ := i₀) (F' := qq2FeasibleSet A₁' A₂') ?_ hx'_min hx'1 ?_
      hG'x' ?_ hv'1 ?_ hv'G hG'v' ?_ hd₁ hδ₂_i₀ hx'i₀
    · intro y hy1 hy2
      rw [hq_δ₂, hy1] at hy2
      have hyA₂ : quadForm A₂' y = 1 :=
        mul_left_cancel₀ hc₂_ne (by linarith : c₂ * quadForm A₂' y = c₂ * 1)
      exact ⟨⟨hy1, hyA₂.le⟩, hG'_val y hy1 hyA₂⟩
    · rw [hq_δ₂, hx'1, hx'2]; linarith
    · intro u hu1 hu2
      apply hG'_tan u hu1
      rw [hδ₂_diag, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hu1, mul_zero, sub_zero] at hu2
      exact (mul_eq_zero.mp hu2).resolve_left hc₂_ne
    · rw [hδ₂_diag, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hv'1, hv'2, mul_zero, mul_zero, sub_zero]
    · have hsub : diagonal δ₂ - diagonal d₁ = c₂ • (A₂' - A₁') := by
        rw [hδ₂_diag]
        calc c₂ • A₂' - c₁ • A₁' - A₁' = c₂ • A₂' - (c₁ + 1) • A₁' := by module
          _ = c₂ • A₂' - c₂ • A₁' := by rw [show c₁ + 1 = c₂ by linarith]
          _ = c₂ • (A₂' - A₁') := by module
      rw [hsub, quadForm_smul_matrix]
      exact mul_ne_zero hc₂_ne hc'_ne

end CaseC

end Papers.arxiv_2107_05816
