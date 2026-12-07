module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_03869.Penalties

import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted Proximal Operator of MCP / $\ell_2$ and Group MCP

This module derives the exact weighted proximal operator of the $\mathrm{MCP} / \ell_2$ penalty
$h(x) = \mathrm{MCP}(\|x\|_2; \beta, \lambda)$ for positive-definite diagonal weight matrices,
together with its unweighted specialization, group-separable extension to group MCP, numerical
approximation error bound, and search-interval bounds on the secular root $\theta^\star$.

## Main declarations

- **Unweighted $\mathrm{MCP} / \ell_2$ proximal operator**: `mcpUnweightedSecular`,
  `existsUnique_mcpUnweightedSecular`, `mcpUnweightedTheta`, `mcpUnweightedFormula`,
  `proxSet_mcp_comp_diag_eq_singleton`, `prox_mcp_comp_diag_eq`.
- **Weighted $\mathrm{MCP} / \ell_2$ proximal operator**: `mcpWeightedSecular`,
  `existsUnique_mcpWeightedSecular`, `mcpWeightedTheta`, `mcpWeightedFormula`,
  `diagWeightedProxSet_mcp_eq_singleton`, `diagWeightedProx_mcp_eq`,
  `weightedProx_diagonal_mcp_eq`.
- **Closed-form unweighted and group MCP specializations**: `prox_mcp_l2_eq`,
  `diagWeightedProx_groupMCP_eq`, `diagWeightedProx_groupMCP_eq_sum`.
- **Approximation error and secular root bounds**: `mcpWeightedApproxFormula`,
  `norm_mcpWeightedApproxFormula_sub_diagWeightedProx_le`, `le_mcpWeightedTheta`,
  `mcpWeightedTheta_le`, `bounds_mcpWeightedTheta`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- Section 3.3 (closed-form unweighted $\mathrm{MCP} / \ell_2$ proximal operator): `prox_mcp_l2_eq`.
- `\label{thm:weighted-prox-mcp-l2}`, `\eqref{eq:weighted-prox-mcp-l2}`,
  `\eqref{eq:weighted-prox-mcp-l2-theta}` (Section 4 & Appendix A.3): `mcpWeightedSecular`,
  `existsUnique_mcpWeightedSecular`, `mcpWeightedTheta`, `mcpWeightedFormula`,
  `diagWeightedProxSet_mcp_eq_singleton`, `diagWeightedProx_mcp_eq`,
  `weightedProx_diagonal_mcp_eq`, `diagWeightedProx_groupMCP_eq`,
  `diagWeightedProx_groupMCP_eq_sum`.
- `\label{prop:prox-mcp-l2-unweighted}`, `\eqref{eq:condition-theta-mcp}` (Appendix A.3):
  `mcpUnweightedSecular`, `existsUnique_mcpUnweightedSecular`, `mcpUnweightedTheta`,
  `mcpUnweightedFormula`, `proxSet_mcp_comp_diag_eq_singleton`, `prox_mcp_comp_diag_eq`.
- Appendix A.4 (`\label{app:proof-approx-weighted-prox-mcp-l2}`, MCP approximation bound):
  `mcpWeightedApproxFormula`, `norm_mcpWeightedApproxFormula_sub_diagWeightedProx_le`.
- `\label{prop:bounds-theta-weighted-prox-mcp-l2}` (Appendix A.4):
  `le_mcpWeightedTheta`, `mcpWeightedTheta_le`, `bounds_mcpWeightedTheta`.

## Formalization notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2102_03869

/-! ### Private Algebraic and Norm Helpers -/

section Helpers

private lemma norm_diagMulVec_sq {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ‖diagMulVec d x‖ ^ 2 = ∑ i, (d i * x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [diagMulVec_apply]

private lemma diagMulVec_inv_mul_diagMulVec_inner {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (x z : EuclideanSpace ℝ ι) :
    inner ℝ (diagMulVec d z) (diagMulVec (fun i ↦ (d i)⁻¹) x) = inner ℝ z x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, diagMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (d i)⁻¹ * x i * (d i * z i) = ((d i)⁻¹ * d i) * (x i * z i) := by ring
    _ = x i * z i := by rw [inv_mul_cancel₀ (hd i).ne', one_mul]

private lemma alpha_norm_diagMulVec_sq_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta : ℝ}
    (hdb : ∀ i, α * d i ^ 2 < beta) (w : EuclideanSpace ℝ ι) :
    α * ‖diagMulVec d w‖ ^ 2 ≤ beta * ‖w‖ ^ 2 := by
  rw [norm_diagMulVec_sq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc α * (d i * w i) ^ 2 = (α * d i ^ 2) * w i ^ 2 := by ring
    _ ≤ beta * w i ^ 2 := mul_le_mul_of_nonneg_right (hdb i).le (sq_nonneg _)

private lemma mcp_sub_sat_of_abs_le {beta lam r : ℝ} (hbeta : 0 < beta) (h : |r| ≤ beta * lam) :
    mcp beta lam r - beta * lam ^ 2 / 2 = -(beta * lam - |r|) ^ 2 / (2 * beta) := by
  rw [mcp_of_abs_le h, ← sq_abs r]; field_simp [hbeta.ne']; ring

private lemma quad_sub_mcp_le {beta : ℝ} (lam : ℝ) (hbeta : 0 < beta) (r : ℝ) :
    lam * |r| - r ^ 2 / (2 * beta) ≤ mcp beta lam r := by
  by_cases hr : |r| ≤ beta * lam
  · rw [mcp_of_abs_le hr]
  · push Not at hr
    rw [mcp_of_lt_abs hr, ← sq_abs r]
    have hdiv : 0 ≤ (|r| - beta * lam) ^ 2 / (2 * beta) := by positivity
    have hid : beta * lam ^ 2 / 2 - (lam * |r| - |r| ^ 2 / (2 * beta)) =
        (|r| - beta * lam) ^ 2 / (2 * beta) := by field_simp [hbeta.ne']; ring
    linarith

private lemma mul_le_mcpQuadLift_of_nonneg {beta lam r : ℝ} (hbeta : 0 < beta) (hr0 : 0 ≤ r) :
    lam * r ≤ mcpQuadLift beta lam r := by
  by_cases hr : r ≤ beta * lam
  · rw [mcpQuadLift_of_le (by rwa [abs_of_nonneg hr0]), abs_of_nonneg hr0]
  · push Not at hr
    rw [mcpQuadLift_of_gt (by rwa [abs_of_nonneg hr0])]
    have hdiv : 0 ≤ (r - beta * lam) ^ 2 / (2 * beta) := by positivity
    have hid : beta * lam ^ 2 / 2 + r ^ 2 / (2 * beta) - lam * r =
        (r - beta * lam) ^ 2 / (2 * beta) := by field_simp [hbeta.ne']; ring
    linarith

private lemma monotoneOn_mcp {beta : ℝ} (lam : ℝ) (hbeta : 0 < beta) :
    MonotoneOn (mcp beta lam) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have habs₁ : |r₁| = r₁ := abs_of_nonneg hr₁
  have habs₂ : |r₂| = r₂ := abs_of_nonneg hr₂
  by_cases h₂ : r₂ ≤ beta * lam
  · have h₁ : r₁ ≤ beta * lam := hle.trans h₂
    rw [mcp_of_abs_le (x := r₁) (by rwa [habs₁]), mcp_of_abs_le (x := r₂) (by rwa [habs₂]),
      habs₁, habs₂]
    have hid : (lam * r₂ - r₂ ^ 2 / (2 * beta)) - (lam * r₁ - r₁ ^ 2 / (2 * beta)) =
        (r₂ - r₁) * (2 * beta * lam - (r₁ + r₂)) / (2 * beta) := by field_simp [hbeta.ne']; ring
    have hnum : 0 ≤ (r₂ - r₁) * (2 * beta * lam - (r₁ + r₂)) :=
      mul_nonneg (sub_nonneg.mpr hle) (by linarith)
    have hdiv : 0 ≤ (r₂ - r₁) * (2 * beta * lam - (r₁ + r₂)) / (2 * beta) := by positivity
    linarith
  · push Not at h₂
    rw [mcp_of_lt_abs (x := r₂) (by rwa [habs₂])]
    by_cases h₁ : r₁ ≤ beta * lam
    · rw [mcp_of_abs_le (x := r₁) (by rwa [habs₁]), habs₁]
      have hid : beta * lam ^ 2 / 2 - (lam * r₁ - r₁ ^ 2 / (2 * beta)) =
          (beta * lam - r₁) ^ 2 / (2 * beta) := by field_simp [hbeta.ne']; ring
      have hdiv : 0 ≤ (beta * lam - r₁) ^ 2 / (2 * beta) := by positivity
      linarith
    · push Not at h₁; rw [mcp_of_lt_abs (x := r₁) (by rwa [habs₁])]

private lemma norm_groupRestrict_le {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Finset ι)
    (u : EuclideanSpace ℝ ι) : ‖groupRestrict g u‖ ≤ ‖u‖ := by
  have hsq : ‖groupRestrict g u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_groupRestrict_sq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma dite_nonempty_congr {α : Type*} {S₁ S₂ : Set α} (h : S₁ = S₂) (x : α) :
    (by classical exact if hne : S₁.Nonempty then hne.choose else x) =
      (by classical exact if hne : S₂.Nonempty then hne.choose else x) := by
  subst h; rfl

private lemma continuousOn_finset_sum' {X α : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ t, ContinuousOn (f a) s) :
    ContinuousOn (fun x ↦ ∑ a ∈ t, f a x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    convert (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
    ext x; simp [Finset.sum_insert ha]

end Helpers

/-! ### Unweighted $\mathrm{MCP} / \ell_2$ Secular Equation and Proximal Operator -/

section UnweightedMCP

/-- Secular function `G(θ) = β^2 * ∑ i, (d_i x_i / (θ (β - α d_i^2) + α β λ d_i^2))^2` for the
unweighted proximal operator of `z ↦ mcp beta lam ‖diagMulVec d z‖`. -/
noncomputable def mcpUnweightedSecular {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  beta ^ 2 * ∑ i, (d i * x i / (θ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2)) ^ 2

/-- Definitional unfolding of `mcpUnweightedSecular`. -/
lemma mcpUnweightedSecular_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    mcpUnweightedSecular d α beta lam x θ =
      beta ^ 2 * ∑ i, (d i * x i / (θ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2)) ^ 2 :=
  rfl

/-- Evaluation formula for `mcpUnweightedSecular`. -/
@[simp, grind =] lemma mcpUnweightedSecular_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    mcpUnweightedSecular d α beta lam x θ =
      beta ^ 2 * ∑ i, (d i * x i / (θ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2)) ^ 2 :=
  rfl

/-- `mcpUnweightedSecular` is everywhere nonnegative. -/
lemma mcpUnweightedSecular_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    0 ≤ mcpUnweightedSecular d α beta lam x θ :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma mcpUnweightedDenom_pos {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hlam : 0 < lam) {di : ℝ} (hdi : 0 < di) (hdbi : α * di ^ 2 < beta) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < θ * (beta - α * di ^ 2) + α * beta * lam * di ^ 2 := by
  have h1 : 0 ≤ θ * (beta - α * di ^ 2) := mul_nonneg hθ (sub_pos.mpr hdbi).le
  have h2 : 0 < α * beta * lam * di ^ 2 := by positivity
  linarith

/-- Evaluation of `mcpUnweightedSecular` at `θ = 0`. -/
lemma mcpUnweightedSecular_zero {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 < lam) (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    mcpUnweightedSecular d α beta lam x 0 =
      ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ ^ 2 / (α * lam) ^ 2 := by
  rw [mcpUnweightedSecular_def, norm_diagMulVec_sq, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zero_mul, zero_add]
  field_simp [hα.ne', hbeta.ne', hlam.ne', (hd i).ne']

/-- At `θ = 0`, `mcpUnweightedSecular` strictly exceeds `1` when `α * lam < ‖D⁻¹ x‖`. -/
lemma one_lt_mcpUnweightedSecular_zero {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 < lam) (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    1 < mcpUnweightedSecular d α beta lam x 0 := by
  rw [mcpUnweightedSecular_zero hα hbeta hlam hd x, one_lt_div (by positivity)]
  exact sq_lt_sq.mpr (by
    rw [abs_of_pos (mul_pos hα hlam), abs_of_pos ((mul_pos hα hlam).trans h_lower)]
    exact h_lower)

/-- Evaluation of `mcpUnweightedSecular` at `θ = β * λ`. -/
lemma mcpUnweightedSecular_mul {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    (hbeta : 0 < beta) (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    mcpUnweightedSecular d α beta lam x (beta * lam) =
      ‖diagMulVec d x‖ ^ 2 / (beta * lam) ^ 2 := by
  rw [mcpUnweightedSecular_def, norm_diagMulVec_sq, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : beta * lam * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2 = beta ^ 2 * lam := by
    ring
  rw [hden]; field_simp [hbeta.ne', hlam.ne']

/-- At `θ = β * λ`, `mcpUnweightedSecular` is at most `1` when `‖D x‖ ≤ β * λ`. -/
lemma mcpUnweightedSecular_mul_le_one {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    (hbeta : 0 < beta) (hlam : 0 < lam) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam) :
    mcpUnweightedSecular d α beta lam x (beta * lam) ≤ 1 := by
  rw [mcpUnweightedSecular_mul d hbeta hlam x, div_le_one (by positivity)]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (mul_pos hbeta hlam)]
    exact h_upper)

/-- `mcpUnweightedSecular` is continuous on `[0, ∞)` when `0 < α, β, λ`, `0 < d_i`, and
`α d_i^2 < β`. -/
lemma continuousOn_mcpUnweightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 < lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι) :
    ContinuousOn (mcpUnweightedSecular d α beta lam x) (Set.Ici 0) := by
  refine continuousOn_const.mul (continuousOn_finset_sum' Finset.univ fun i _ ↦ ?_)
  refine (continuousOn_const.div ?_ fun θ hθ ↦ ?_).pow 2
  · fun_prop
  · exact (mcpUnweightedDenom_pos hα hbeta hlam (hd i) (hdb i) hθ).ne'

/-- `mcpUnweightedSecular` is strictly antitone on `[0, ∞)` when `x ≠ 0`. -/
lemma strictAntiOn_mcpUnweightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 < lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    StrictAntiOn (mcpUnweightedSecular d α beta lam x) (Set.Ici 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [mcpUnweightedSecular_def, mcpUnweightedSecular_def]
  refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hbeta)
  have hex : ∃ i₀ : ι, x i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hrew : ∀ (i : ι) (D : ℝ), (d i * x i / D) ^ 2 = (|d i * x i| / D) ^ 2 := fun i D ↦ by
    rw [div_pow, div_pow, sq_abs]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hD₁ := mcpUnweightedDenom_pos hα hbeta hlam (hd i) (hdb i) hθ₁
    have hD₂ := mcpUnweightedDenom_pos hα hbeta hlam (hd i) (hdb i) hθ₂
    have hD_le : θ₁ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2 ≤
        θ₂ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2 := by
      gcongr; exact (sub_pos.mpr (hdb i)).le
    rw [hrew, hrew]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hD₂.le)
      (div_le_div_of_nonneg_left (abs_nonneg (d i * x i)) hD₁ hD_le) 2
  · have hD₁ := mcpUnweightedDenom_pos hα hbeta hlam (hd i₀) (hdb i₀) hθ₁
    have hD₂ := mcpUnweightedDenom_pos hα hbeta hlam (hd i₀) (hdb i₀) hθ₂
    have hD_lt : θ₁ * (beta - α * d i₀ ^ 2) + α * beta * lam * d i₀ ^ 2 <
        θ₂ * (beta - α * d i₀ ^ 2) + α * beta * lam * d i₀ ^ 2 := by
      gcongr; exact sub_pos.mpr (hdb i₀)
    have hnum_pos : 0 < |d i₀ * x i₀| := abs_pos.mpr (mul_ne_zero (hd i₀).ne' hi₀)
    rw [hrew, hrew]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_left hnum_pos hD₁ hD_lt)
      (div_nonneg hnum_pos.le hD₂.le) (by decide : 2 ≠ 0)

private lemma unweighted_regime2_ne_zero_and_lam_pos {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    {x : EuclideanSpace ℝ ι} (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    x ≠ 0 ∧ 0 < lam := by
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, diagMulVec_zero, norm_zero] at h_lower
    linarith [mul_nonneg hα.le hlam]
  refine ⟨hx, ?_⟩
  have hex : ∃ i₀ : ι, x i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsq : 0 < ‖diagMulVec d x‖ ^ 2 := by
    rw [norm_diagMulVec_sq]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (mul_ne_zero (hd i₀).ne' hi₀)⟩
  have hdx_pos : 0 < ‖diagMulVec d x‖ :=
    lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at hsq; norm_num at hsq)
  exact pos_of_mul_pos_right (hdx_pos.trans_le h_upper) hbeta.le

/-- Existence and uniqueness of a positive root `θ > 0` of
`mcpUnweightedSecular d α beta lam x θ = 1` in the intermediate regime `‖D x‖ ≤ β * λ` and
`α * λ < ‖D⁻¹ x‖`. -/
theorem existsUnique_mcpUnweightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    ∃! θ, 0 < θ ∧ mcpUnweightedSecular d α beta lam x θ = 1 := by
  obtain ⟨hx, hlam_pos⟩ :=
    unweighted_regime2_ne_zero_and_lam_pos hα hbeta hlam hd h_upper h_lower
  have hG0 := one_lt_mcpUnweightedSecular_zero hα hbeta hlam_pos hd x h_lower
  have hGmul := mcpUnweightedSecular_mul_le_one (α := α) d hbeta hlam_pos x h_upper
  have hcont : ContinuousOn (mcpUnweightedSecular d α beta lam x) (Set.Icc 0 (beta * lam)) :=
    (continuousOn_mcpUnweightedSecular hα hbeta hlam_pos hd hdb x).mono Set.Icc_subset_Ici_self
  obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
    intermediate_value_Icc' (mul_nonneg hbeta.le hlam) hcont ⟨hGmul, hG0.le⟩
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hθ_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨θ, ⟨hθ_pos, hθ_eq⟩, fun θ' ⟨hθ'_pos, hθ'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_mcpUnweightedSecular hα hbeta hlam_pos hd hdb hx).injOn
    hθ'_pos.le hθ_pos.le (hθ'_eq.trans hθ_eq.symm)

/-- Unique positive root `θ⋆ > 0` of `mcpUnweightedSecular d α beta lam x θ = 1` (defaulting to
`0` outside the intermediate regime). -/
noncomputable def mcpUnweightedTheta {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if h : ∃ θ, 0 < θ ∧ mcpUnweightedSecular d α beta lam x θ = 1 then h.choose else 0

/-- Definitional unfolding of `mcpUnweightedTheta`. -/
lemma mcpUnweightedTheta_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mcpUnweightedTheta d α beta lam x =
      (by classical
        exact if h : ∃ θ, 0 < θ ∧ mcpUnweightedSecular d α beta lam x θ = 1 then h.choose else 0) :=
  rfl

/-- Positivity of `mcpUnweightedTheta` in the intermediate regime. -/
lemma mcpUnweightedTheta_pos {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    0 < mcpUnweightedTheta d α beta lam x := by
  classical
  obtain ⟨θ, hθ, _⟩ := existsUnique_mcpUnweightedSecular hα hbeta hlam hd hdb x h_upper h_lower
  have hex : ∃ θ, 0 < θ ∧ mcpUnweightedSecular d α beta lam x θ = 1 := ⟨θ, hθ⟩
  rw [mcpUnweightedTheta_def]; split_ifs
  exact (Exists.choose_spec hex).1

/-- Secular equation satisfied by `mcpUnweightedTheta` in the intermediate regime. -/
lemma mcpUnweightedTheta_spec {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    mcpUnweightedSecular d α beta lam x (mcpUnweightedTheta d α beta lam x) = 1 := by
  classical
  obtain ⟨θ, hθ, _⟩ := existsUnique_mcpUnweightedSecular hα hbeta hlam hd hdb x h_upper h_lower
  have hex : ∃ θ, 0 < θ ∧ mcpUnweightedSecular d α beta lam x θ = 1 := ⟨θ, hθ⟩
  rw [mcpUnweightedTheta_def]; split_ifs
  exact (Exists.choose_spec hex).2

/-- Upper bound `mcpUnweightedTheta ≤ β * λ` in the intermediate regime. -/
lemma mcpUnweightedTheta_le_mul {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    mcpUnweightedTheta d α beta lam x ≤ beta * lam := by
  obtain ⟨hx, hlam_pos⟩ :=
    unweighted_regime2_ne_zero_and_lam_pos hα hbeta hlam hd h_upper h_lower
  by_contra hgt; push Not at hgt
  have hlt := (strictAntiOn_mcpUnweightedSecular hα hbeta hlam_pos hd hdb hx)
    (mul_nonneg hbeta.le hlam)
    (mcpUnweightedTheta_pos hα hbeta hlam hd hdb x h_upper h_lower).le hgt
  rw [mcpUnweightedTheta_spec hα hbeta hlam hd hdb x h_upper h_lower] at hlt
  linarith [mcpUnweightedSecular_mul_le_one (α := α) d hbeta hlam_pos x h_upper]

/-- Uniqueness characterization of `mcpUnweightedTheta`. -/
lemma mcpUnweightedTheta_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam θ : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖)
    (hθ_pos : 0 < θ) (hθ_eq : mcpUnweightedSecular d α beta lam x θ = 1) :
    mcpUnweightedTheta d α beta lam x = θ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_mcpUnweightedSecular hα hbeta hlam hd hdb x h_upper h_lower
  exact (huniq _ ⟨mcpUnweightedTheta_pos hα hbeta hlam hd hdb x h_upper h_lower,
    mcpUnweightedTheta_spec hα hbeta hlam hd hdb x h_upper h_lower⟩).trans
    (huniq θ ⟨hθ_pos, hθ_eq⟩).symm

/-- Closed-form / implicit expression for the unweighted proximal operator of
`z ↦ mcp beta lam ‖diagMulVec d z‖`. -/
noncomputable def mcpUnweightedFormula {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if beta * lam < ‖diagMulVec d x‖ then x
  else if α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
    let θ := mcpUnweightedTheta d α beta lam x
    WithLp.toLp 2 (fun i ↦ beta * θ * x i / (beta * θ + α * d i ^ 2 * (beta * lam - θ)))
  else 0

/-- Definitional unfolding of `mcpUnweightedFormula`. -/
lemma mcpUnweightedFormula_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mcpUnweightedFormula d α beta lam x =
      if beta * lam < ‖diagMulVec d x‖ then x
      else if α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
        let θ := mcpUnweightedTheta d α beta lam x
        WithLp.toLp 2 (fun i ↦ beta * θ * x i / (beta * θ + α * d i ^ 2 * (beta * lam - θ)))
      else 0 := rfl

/-- Coordinate evaluation of `mcpUnweightedFormula`. -/
@[simp, grind =] lemma mcpUnweightedFormula_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    mcpUnweightedFormula d α beta lam x i =
      if beta * lam < ‖diagMulVec d x‖ then x i
      else if α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
        let θ := mcpUnweightedTheta d α beta lam x
        beta * θ * x i / (beta * θ + α * d i ^ 2 * (beta * lam - θ))
      else 0 := by
  rw [mcpUnweightedFormula_def]; split_ifs <;> rfl

/-- Branch 1 evaluation of `mcpUnweightedFormula` when `β * λ < ‖D x‖`. -/
lemma mcpUnweightedFormula_of_lt {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    {x : EuclideanSpace ℝ ι} (h : beta * lam < ‖diagMulVec d x‖) :
    mcpUnweightedFormula d α beta lam x = x := by
  rw [mcpUnweightedFormula_def]; split_ifs; rfl

/-- Branch 2 evaluation of `mcpUnweightedFormula` when `‖D x‖ ≤ β * λ` and `α * λ < ‖D⁻¹ x‖`. -/
lemma mcpUnweightedFormula_of_le_of_lt {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    {x : EuclideanSpace ℝ ι} (h₁ : ‖diagMulVec d x‖ ≤ beta * lam)
    (h₂ : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    mcpUnweightedFormula d α beta lam x =
      let θ := mcpUnweightedTheta d α beta lam x
      WithLp.toLp 2 (fun i ↦ beta * θ * x i / (beta * θ + α * d i ^ 2 * (beta * lam - θ))) := by
  rw [mcpUnweightedFormula_def, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]

/-- Branch 3 evaluation of `mcpUnweightedFormula` when `‖D x‖ ≤ β * λ` and `‖D⁻¹ x‖ ≤ α * λ`. -/
lemma mcpUnweightedFormula_of_le_of_le {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    {x : EuclideanSpace ℝ ι} (h₁ : ‖diagMulVec d x‖ ≤ beta * lam)
    (h₂ : ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ ≤ α * lam) :
    mcpUnweightedFormula d α beta lam x = 0 := by
  rw [mcpUnweightedFormula_def, ite_eq_right (not_lt.mpr h₁), ite_eq_right (not_lt.mpr h₂)]

private lemma proxSet_eq_singleton_of_strict {ι : Type*} [Fintype ι] {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x zStar : EuclideanSpace ℝ ι}
    (hstrict : ∀ z : EuclideanSpace ℝ ι, z ≠ zStar → proxObj α h x zStar < proxObj α h x z) :
    proxSet α h x = {zStar} := by
  ext z
  rw [Set.mem_singleton_iff, mem_proxSet_iff]
  refine ⟨fun hz ↦ ?_, fun hzz z' _ ↦ ?_⟩
  · by_contra hne
    exact (hstrict z hne).not_ge (hz (Set.mem_univ zStar))
  · rw [hzz]
    by_cases hzz' : z' = zStar
    · simp [hzz']
    · exact (hstrict z' hzz').le

private lemma proxSet_mcp_comp_diag_regime1 {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hdb : ∀ i, α * d i ^ 2 < beta)
    (x : EuclideanSpace ℝ ι) (h_gt : beta * lam < ‖diagMulVec d x‖) :
    proxSet α (fun z ↦ mcp beta lam ‖diagMulVec d z‖) x = {x} := by
  refine proxSet_eq_singleton_of_strict fun z hzx ↦ ?_
  have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  rw [proxObj_def, proxObj_def, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, mcp_of_lt_abs (by rwa [abs_of_nonneg (norm_nonneg _)])]
  by_cases hz : beta * lam < ‖diagMulVec d z‖
  · rw [mcp_of_lt_abs (by rwa [abs_of_nonneg (norm_nonneg _)])]
    have hsq : 0 < (1 / 2) * ‖z - x‖ ^ 2 := by positivity
    linarith
  · push Not at hz
    have hsub := mcp_sub_sat_of_abs_le hbeta (r := ‖diagMulVec d z‖)
      (by rwa [abs_of_nonneg (norm_nonneg _)])
    rw [abs_of_nonneg (norm_nonneg _)] at hsub
    have hgap_lt : beta * lam - ‖diagMulVec d z‖ < ‖diagMulVec d (x - z)‖ := by
      calc beta * lam - ‖diagMulVec d z‖
          < ‖diagMulVec d x‖ - ‖diagMulVec d z‖ := sub_lt_sub_right h_gt _
        _ ≤ ‖diagMulVec d x - diagMulVec d z‖ := norm_sub_norm_le _ _
        _ = ‖diagMulVec d (x - z)‖ := by rw [diagMulVec_sub]
    have hgap_sq : (beta * lam - ‖diagMulVec d z‖) ^ 2 < ‖diagMulVec d (x - z)‖ ^ 2 :=
      pow_lt_pow_left₀ hgap_lt (sub_nonneg.mpr hz) (by decide : 2 ≠ 0)
    have hquad : α * (beta * lam - ‖diagMulVec d z‖) ^ 2 < beta * ‖z - x‖ ^ 2 := by
      calc α * (beta * lam - ‖diagMulVec d z‖) ^ 2
          < α * ‖diagMulVec d (x - z)‖ ^ 2 := mul_lt_mul_of_pos_left hgap_sq hα
        _ ≤ beta * ‖x - z‖ ^ 2 := alpha_norm_diagMulVec_sq_le hdb (x - z)
        _ = beta * ‖z - x‖ ^ 2 := by rw [norm_sub_rev x z]
    have h1 : α * (beta * lam - ‖diagMulVec d z‖) ^ 2 / (2 * beta) <
        beta * ‖z - x‖ ^ 2 / (2 * beta) := div_lt_div_of_pos_right hquad (by positivity)
    have h2 : beta * ‖z - x‖ ^ 2 / (2 * beta) = (1 / 2) * ‖z - x‖ ^ 2 := by
      field_simp [hbeta.ne']
    have h3 : α * (-(beta * lam - ‖diagMulVec d z‖) ^ 2 / (2 * beta)) =
        -(α * (beta * lam - ‖diagMulVec d z‖) ^ 2 / (2 * beta)) := by ring
    have hval : mcp beta lam ‖diagMulVec d z‖ =
        beta * lam ^ 2 / 2 + -(beta * lam - ‖diagMulVec d z‖) ^ 2 / (2 * beta) := by linarith
    rw [hval]; linarith

private lemma proxSet_mcp_comp_diag_regime2 {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖diagMulVec d x‖ ≤ beta * lam)
    (h_lower : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    proxSet α (fun z ↦ mcp beta lam ‖diagMulVec d z‖) x =
      {let θ := mcpUnweightedTheta d α beta lam x
       WithLp.toLp 2 (fun i ↦ beta * θ * x i / (beta * θ + α * d i ^ 2 * (beta * lam - θ)))} := by
  let θ := mcpUnweightedTheta d α beta lam x
  have hθ_pos : 0 < θ := mcpUnweightedTheta_pos hα hbeta hlam hd hdb x h_upper h_lower
  have hθ_spec : mcpUnweightedSecular d α beta lam x θ = 1 :=
    mcpUnweightedTheta_spec hα hbeta hlam hd hdb x h_upper h_lower
  have hθ_le : θ ≤ beta * lam :=
    mcpUnweightedTheta_le_mul hα hbeta hlam hd hdb x h_upper h_lower
  let denom : ι → ℝ := fun i ↦ beta * θ + α * d i ^ 2 * (beta * lam - θ)
  have hdenom_pos : ∀ i, 0 < denom i := fun i ↦ by
    have h1 : 0 < θ * (beta - α * d i ^ 2) := mul_pos hθ_pos (sub_pos.mpr (hdb i))
    have h2 : 0 ≤ α * beta * lam * d i ^ 2 := by positivity
    have hid : denom i = θ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2 := by
      dsimp only [denom]; ring
    linarith
  let zStar : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ beta * θ * x i / denom i)
  have hzStar_norm : ‖diagMulVec d zStar‖ = θ := by
    have hsq : ‖diagMulVec d zStar‖ ^ 2 = θ ^ 2 := by
      rw [norm_diagMulVec_sq]
      have hsum : ∑ i, (d i * zStar i) ^ 2 = θ ^ 2 * mcpUnweightedSecular d α beta lam x θ := by
        simp_rw [mcpUnweightedSecular_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hden_eq : denom i = θ * (beta - α * d i ^ 2) + α * beta * lam * d i ^ 2 := by
          dsimp only [denom]; ring
        have hzi : zStar i = beta * θ * x i / denom i := rfl
        rw [hzi, hden_eq]; ring
      rw [hsum, hθ_spec, mul_one]
    nlinarith [norm_nonneg (diagMulVec d zStar)]
  let c : ι → ℝ := fun i ↦ 1 - α * d i ^ 2 / beta
  have hc_pos : ∀ i, 0 < c i := fun i ↦ sub_pos.mpr ((div_lt_one hbeta).mpr (hdb i))
  let h : EuclideanSpace ℝ ι → ℝ := fun w ↦ mcp beta lam ‖diagMulVec d w‖
  have hdiff_bound : ∀ z : EuclideanSpace ℝ ι,
      (1 / 2) * ∑ i, c i * (z i - zStar i) ^ 2 ≤ proxObj α h x z - proxObj α h x zStar := by
    intro z
    have hobj_rew : ∀ w : EuclideanSpace ℝ ι,
        proxObj α h x w =
          (1 / 2) * ∑ i, ((w i - x i) ^ 2 - (α * d i ^ 2 / beta) * w i ^ 2) +
            α * mcpQuadLift beta lam ‖diagMulVec d w‖ := by
      intro w
      rw [proxObj_def]
      dsimp only [h]
      have hlift : mcp beta lam ‖diagMulVec d w‖ =
          mcpQuadLift beta lam ‖diagMulVec d w‖ - ‖diagMulVec d w‖ ^ 2 / (2 * beta) := by
        rw [mcpQuadLift_def]; ring
      rw [hlift, EuclideanSpace.real_norm_sq_eq, norm_diagMulVec_sq]
      simp only [PiLp.sub_apply]
      have hquad_eq :
          (1 / 2) * ∑ i, (w i - x i) ^ 2 - α * ((∑ i, (d i * w i) ^ 2) / (2 * beta)) =
            (1 / 2) * ∑ i, ((w i - x i) ^ 2 - (α * d i ^ 2 / beta) * w i ^ 2) := by
        have hdiv : (∑ i, (d i * w i) ^ 2) / (2 * beta) = ∑ i, (d i * w i) ^ 2 / (2 * beta) :=
          Finset.sum_div _ _ _
        rw [hdiv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hbeta.ne']
      linarith
    have hquad_split :
        (1 / 2) * ∑ i, ((z i - x i) ^ 2 - (α * d i ^ 2 / beta) * z i ^ 2) -
          (1 / 2) * ∑ i, ((zStar i - x i) ^ 2 - (α * d i ^ 2 / beta) * zStar i ^ 2) =
        (1 / 2) * ∑ i, c i * (z i - zStar i) ^ 2 +
          ∑ i, (c i * zStar i - x i) * (z i - zStar i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
    have hlin_term : ∀ i, (c i * zStar i - x i) * (z i - zStar i) =
        -(α * lam / θ) * ((d i * zStar i) * (d i * z i) - (d i * zStar i) ^ 2) := by
      intro i
      have hzi : zStar i = beta * θ * x i / denom i := rfl
      rw [hzi]; dsimp only [c, denom]
      field_simp [hbeta.ne', hθ_pos.ne', (hdenom_pos i).ne']; ring
    have hlin_sum : ∑ i, (c i * zStar i - x i) * (z i - zStar i) =
        -(α * lam / θ) * (inner ℝ (diagMulVec d zStar) (diagMulVec d z) -
          ‖diagMulVec d zStar‖ ^ 2) := by
      simp_rw [hlin_term]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, norm_diagMulVec_sq]
      congr 2
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, diagMulVec_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hcs : inner ℝ (diagMulVec d zStar) (diagMulVec d z) - ‖diagMulVec d zStar‖ ^ 2 ≤
        θ * (‖diagMulVec d z‖ - θ) := by
      have h1 := real_inner_le_norm (diagMulVec d zStar) (diagMulVec d z)
      rw [hzStar_norm] at h1 ⊢; linarith
    have hlin_ge : -α * lam * (‖diagMulVec d z‖ - θ) ≤
        ∑ i, (c i * zStar i - x i) * (z i - zStar i) := by
      rw [hlin_sum]
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ α * lam / θ)
      have hsimp : -(α * lam / θ) * (θ * (‖diagMulVec d z‖ - θ)) =
          -α * lam * (‖diagMulVec d z‖ - θ) := by field_simp [hθ_pos.ne']
      linarith
    have hlift_ge : α * lam * (‖diagMulVec d z‖ - θ) ≤
        α * mcpQuadLift beta lam ‖diagMulVec d z‖ -
          α * mcpQuadLift beta lam ‖diagMulVec d zStar‖ := by
      have hzStar_lift : mcpQuadLift beta lam ‖diagMulVec d zStar‖ = lam * θ := by
        rw [hzStar_norm, mcpQuadLift_of_le (r := θ) (by rwa [abs_of_pos hθ_pos]), abs_of_pos hθ_pos]
      rw [hzStar_lift]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mcpQuadLift_of_nonneg (lam := lam) hbeta (norm_nonneg (diagMulVec d z))) hα.le
      linarith
    rw [hobj_rew z, hobj_rew zStar]; linarith
  ext z
  rw [Set.mem_singleton_iff, mem_proxSet_iff]
  refine ⟨fun hz ↦ ?_, fun hzz z' _ ↦ ?_⟩
  · have hle : proxObj α h x z ≤ proxObj α h x zStar := hz (Set.mem_univ zStar)
    have hsum_le : ∑ i, c i * (z i - zStar i) ^ 2 ≤ 0 := by linarith [hdiff_bound z]
    have hsum_eq : ∑ i, c i * (z i - zStar i) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le (sq_nonneg _))
    ext i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hc_pos j).le (sq_nonneg _))).mp hsum_eq i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with hc0 | hsq0
    · exact absurd hc0 (hc_pos i).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rw [hzz]
    have hdiff' := hdiff_bound z'
    have hsum_nonneg : 0 ≤ (1 / 2) * ∑ i, c i * (z' i - zStar i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le (sq_nonneg _))
    dsimp only [zStar, denom, θ, h] at hdiff' hsum_nonneg ⊢
    exact sub_nonneg.mp (hsum_nonneg.trans hdiff')

private lemma proxSet_mcp_comp_diag_regime3 {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι)
    (h_lower : ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ ≤ α * lam) :
    proxSet α (fun z ↦ mcp beta lam ‖diagMulVec d z‖) x = {0} := by
  refine proxSet_eq_singleton_of_strict fun z hz0 ↦ ?_
  rw [proxObj_def, proxObj_def, zero_sub, norm_neg, diagMulVec_zero, norm_zero,
    mcp_zero (mul_nonneg hbeta.le hlam), mul_zero, add_zero]
  have hmcp_ge : lam * ‖diagMulVec d z‖ - ‖diagMulVec d z‖ ^ 2 / (2 * beta) ≤
      mcp beta lam ‖diagMulVec d z‖ := by
    have h := quad_sub_mcp_le lam hbeta ‖diagMulVec d z‖
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hnorm_sub : ‖z - x‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z x + ‖x‖ ^ 2 := norm_sub_sq_real z x
  have hcs : inner ℝ z x ≤ α * lam * ‖diagMulVec d z‖ := by
    calc inner ℝ z x
        = inner ℝ (diagMulVec d z) (diagMulVec (fun i ↦ (d i)⁻¹) x) :=
          (diagMulVec_inv_mul_diagMulVec_inner hd x z).symm
      _ ≤ ‖diagMulVec d z‖ * ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ := real_inner_le_norm _ _
      _ ≤ ‖diagMulVec d z‖ * (α * lam) := mul_le_mul_of_nonneg_left h_lower (norm_nonneg _)
      _ = α * lam * ‖diagMulVec d z‖ := by ring
  have hex : ∃ i₀ : ι, z i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hz0 (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hquad_pos : 0 < ‖z‖ ^ 2 - (α / beta) * ‖diagMulVec d z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, norm_diagMulVec_sq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hterm_eq : ∀ i, z i ^ 2 - (α / beta) * (d i * z i) ^ 2 =
        (1 - α * d i ^ 2 / beta) * z i ^ 2 := fun i ↦ by ring
    simp_rw [hterm_eq]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr ((div_le_one hbeta).mpr (hdb i).le)) (sq_nonneg _)
    · exact mul_pos (sub_pos.mpr ((div_lt_one hbeta).mpr (hdb i₀))) (sq_pos_of_ne_zero hi₀)
  have hdiv_eq : α * (‖diagMulVec d z‖ ^ 2 / (2 * beta)) =
      (1 / 2) * ((α / beta) * ‖diagMulVec d z‖ ^ 2) := by field_simp [hbeta.ne']
  have hmul_mcp := mul_le_mul_of_nonneg_left hmcp_ge hα.le
  linarith

/-- Exact singleton characterization of the unweighted proximal minimizer set for
`z ↦ mcp beta lam ‖diagMulVec d z‖`. -/
theorem proxSet_mcp_comp_diag_eq_singleton {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι) :
    proxSet α (fun z ↦ mcp beta lam ‖diagMulVec d z‖) x =
      {mcpUnweightedFormula d α beta lam x} := by
  by_cases h₁ : beta * lam < ‖diagMulVec d x‖
  · rw [mcpUnweightedFormula_of_lt d h₁]
    exact proxSet_mcp_comp_diag_regime1 hα hbeta hdb x h₁
  · push Not at h₁
    by_cases h₂ : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖
    · rw [mcpUnweightedFormula_of_le_of_lt d h₁ h₂]
      exact proxSet_mcp_comp_diag_regime2 hα hbeta hlam hd hdb x h₁ h₂
    · push Not at h₂
      rw [mcpUnweightedFormula_of_le_of_le d h₁ h₂]
      exact proxSet_mcp_comp_diag_regime3 hα hbeta hlam hd hdb x h₂

/-- Closed-form / implicit formula for the unweighted proximal operator of
`z ↦ mcp beta lam ‖diagMulVec d z‖`. -/
theorem prox_mcp_comp_diag_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α * d i ^ 2 < beta) (x : EuclideanSpace ℝ ι) :
    prox α (fun z ↦ mcp beta lam ‖diagMulVec d z‖) x =
      mcpUnweightedFormula d α beta lam x :=
  prox_eq_of_eq_singleton (proxSet_mcp_comp_diag_eq_singleton hα hbeta hlam hd hdb x)

end UnweightedMCP

/-! ### Weighted $\mathrm{MCP} / \ell_2$ Secular Equation and Proximal Operator -/

section WeightedMCP

/-- Secular function `β^2 * ∑ i, (d_i x_i / ((d_i β - α) θ + α β λ))^2` for the diagonally
weighted proximal operator of `z ↦ mcp beta lam ‖z‖`. -/
noncomputable def mcpWeightedSecular {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  beta ^ 2 * ∑ i, (d i * x i / ((d i * beta - α) * θ + α * beta * lam)) ^ 2

/-- Definitional unfolding of `mcpWeightedSecular`. -/
lemma mcpWeightedSecular_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    mcpWeightedSecular d α beta lam x θ =
      beta ^ 2 * ∑ i, (d i * x i / ((d i * beta - α) * θ + α * beta * lam)) ^ 2 := rfl

/-- Evaluation formula for `mcpWeightedSecular`. -/
@[simp, grind =] lemma mcpWeightedSecular_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    mcpWeightedSecular d α beta lam x θ =
      beta ^ 2 * ∑ i, (d i * x i / ((d i * beta - α) * θ + α * beta * lam)) ^ 2 := rfl

/-- Reduction of `mcpUnweightedSecular` under `diagInvSqrt d` and `diagMulVec (diagSqrt d)` to
`mcpWeightedSecular`. -/
lemma mcpUnweightedSecular_diagInvSqrt_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    mcpUnweightedSecular (diagInvSqrt d) α beta lam (diagMulVec (diagSqrt d) x) θ =
      mcpWeightedSecular d α beta lam x θ := by
  rw [mcpUnweightedSecular_def, mcpWeightedSecular_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagInvSqrt_apply, diagMulVec_apply, diagSqrt_apply]
  have hsqrt_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  rw [inv_pow, Real.sq_sqrt (hd i).le]
  congr 1; field_simp [hsqrt_ne, (hd i).ne']

private lemma diagInvSqrt_sq_lt_iff {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 0 < d i) {α beta : ℝ} :
    (∀ i, α * (diagInvSqrt d i) ^ 2 < beta) ↔ (∀ i, α < beta * d i) := by
  refine forall_congr' fun i ↦ ?_
  simp only [diagInvSqrt_apply, inv_pow, Real.sq_sqrt (hd i).le]
  rw [← div_eq_mul_inv, div_lt_iff₀ (hd i)]

private lemma diagMulVec_inv_diagInvSqrt_diagSqrt {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x) = diagMulVec d x := by
  ext i
  simp only [diagMulVec_apply, diagInvSqrt_apply, diagSqrt_apply, inv_inv]
  rw [← mul_assoc, Real.mul_self_sqrt (hd i).le]

/-- Existence and uniqueness of a positive root `θ > 0` of `mcpWeightedSecular d α beta lam x θ = 1`
in the intermediate regime `‖x‖ ≤ β * λ` and `α * λ < ‖D x‖`. -/
theorem existsUnique_mcpWeightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    ∃! θ, 0 < θ ∧ mcpWeightedSecular d α beta lam x θ = 1 := by
  have hd_inv : ∀ i, 0 < diagInvSqrt d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have h_upper' : ‖diagMulVec (diagInvSqrt d) (diagMulVec (diagSqrt d) x)‖ ≤ beta * lam := by
    rwa [diagMulVec_diagInvSqrt_diagSqrt hd x]
  have h_lower' :
      α * lam < ‖diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x)‖ := by
    rwa [diagMulVec_inv_diagInvSqrt_diagSqrt hd x]
  simpa only [mcpUnweightedSecular_diagInvSqrt_eq hd] using
    existsUnique_mcpUnweightedSecular hα hbeta hlam hd_inv ((diagInvSqrt_sq_lt_iff hd).mpr hdb)
      (diagMulVec (diagSqrt d) x) h_upper' h_lower'

/-- Unique positive root `θ⋆ > 0` of `mcpWeightedSecular d α beta lam x θ = 1` (defaulting to
`0` outside the intermediate regime). -/
noncomputable def mcpWeightedTheta {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if h : ∃ θ, 0 < θ ∧ mcpWeightedSecular d α beta lam x θ = 1 then h.choose else 0

/-- Definitional unfolding of `mcpWeightedTheta`. -/
lemma mcpWeightedTheta_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mcpWeightedTheta d α beta lam x =
      (by classical
        exact if h : ∃ θ, 0 < θ ∧ mcpWeightedSecular d α beta lam x θ = 1 then h.choose else 0) :=
  rfl

/-- Equivalence between `mcpWeightedTheta` and `mcpUnweightedTheta` via `diagSqrt` and
`diagInvSqrt`. -/
lemma mcpWeightedTheta_eq_unweighted {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) :
    mcpWeightedTheta d α beta lam x =
      mcpUnweightedTheta (diagInvSqrt d) α beta lam (diagMulVec (diagSqrt d) x) := by
  classical
  have hpred : (fun θ ↦ 0 < θ ∧ mcpWeightedSecular d α beta lam x θ = 1) =
      (fun θ ↦ 0 < θ ∧
        mcpUnweightedSecular (diagInvSqrt d) α beta lam (diagMulVec (diagSqrt d) x) θ = 1) := by
    ext θ; rw [mcpUnweightedSecular_diagInvSqrt_eq hd]
  rw [mcpWeightedTheta_def, mcpUnweightedTheta_def]; simp only [hpred]

/-- Positivity of `mcpWeightedTheta` in the intermediate regime. -/
lemma mcpWeightedTheta_pos {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    0 < mcpWeightedTheta d α beta lam x := by
  classical
  obtain ⟨θ, hθ, _⟩ := existsUnique_mcpWeightedSecular hα hbeta hlam hd hdb x h_upper h_lower
  have hex : ∃ θ, 0 < θ ∧ mcpWeightedSecular d α beta lam x θ = 1 := ⟨θ, hθ⟩
  rw [mcpWeightedTheta_def]; split_ifs
  exact (Exists.choose_spec hex).1

/-- Secular equation satisfied by `mcpWeightedTheta` in the intermediate regime. -/
lemma mcpWeightedTheta_spec {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    mcpWeightedSecular d α beta lam x (mcpWeightedTheta d α beta lam x) = 1 := by
  classical
  obtain ⟨θ, hθ, _⟩ := existsUnique_mcpWeightedSecular hα hbeta hlam hd hdb x h_upper h_lower
  have hex : ∃ θ, 0 < θ ∧ mcpWeightedSecular d α beta lam x θ = 1 := ⟨θ, hθ⟩
  rw [mcpWeightedTheta_def]; split_ifs
  exact (Exists.choose_spec hex).2

/-- Upper bound `mcpWeightedTheta ≤ β * λ` in the intermediate regime. -/
lemma mcpWeightedTheta_le_mul {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    mcpWeightedTheta d α beta lam x ≤ beta * lam := by
  rw [mcpWeightedTheta_eq_unweighted hd]
  have hd_inv : ∀ i, 0 < diagInvSqrt d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have h_upper' : ‖diagMulVec (diagInvSqrt d) (diagMulVec (diagSqrt d) x)‖ ≤ beta * lam := by
    rwa [diagMulVec_diagInvSqrt_diagSqrt hd x]
  have h_lower' :
      α * lam < ‖diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x)‖ := by
    rwa [diagMulVec_inv_diagInvSqrt_diagSqrt hd x]
  exact mcpUnweightedTheta_le_mul hα hbeta hlam hd_inv ((diagInvSqrt_sq_lt_iff hd).mpr hdb)
    (diagMulVec (diagSqrt d) x) h_upper' h_lower'

/-- Uniqueness characterization of `mcpWeightedTheta`. -/
lemma mcpWeightedTheta_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam θ : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖)
    (hθ_pos : 0 < θ) (hθ_eq : mcpWeightedSecular d α beta lam x θ = 1) :
    mcpWeightedTheta d α beta lam x = θ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_mcpWeightedSecular hα hbeta hlam hd hdb x h_upper h_lower
  exact (huniq _ ⟨mcpWeightedTheta_pos hα hbeta hlam hd hdb x h_upper h_lower,
    mcpWeightedTheta_spec hα hbeta hlam hd hdb x h_upper h_lower⟩).trans
    (huniq θ ⟨hθ_pos, hθ_eq⟩).symm

/-- Closed-form / implicit expression for the diagonally weighted proximal operator of
`z ↦ mcp beta lam ‖z‖`. -/
noncomputable def mcpWeightedFormula {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if beta * lam < ‖x‖ then x
  else if α * lam < ‖diagMulVec d x‖ then
    let θ := mcpWeightedTheta d α beta lam x
    WithLp.toLp 2 (fun i ↦ d i * beta * θ * x i / ((d i * beta - α) * θ + α * beta * lam))
  else 0

/-- Definitional unfolding of `mcpWeightedFormula`. -/
lemma mcpWeightedFormula_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mcpWeightedFormula d α beta lam x =
      if beta * lam < ‖x‖ then x
      else if α * lam < ‖diagMulVec d x‖ then
        let θ := mcpWeightedTheta d α beta lam x
        WithLp.toLp 2 (fun i ↦ d i * beta * θ * x i / ((d i * beta - α) * θ + α * beta * lam))
      else 0 := rfl

/-- Coordinate evaluation of `mcpWeightedFormula`. -/
@[simp, grind =] lemma mcpWeightedFormula_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    mcpWeightedFormula d α beta lam x i =
      if beta * lam < ‖x‖ then x i
      else if α * lam < ‖diagMulVec d x‖ then
        let θ := mcpWeightedTheta d α beta lam x
        d i * beta * θ * x i / ((d i * beta - α) * θ + α * beta * lam)
      else 0 := by
  rw [mcpWeightedFormula_def]; split_ifs <;> rfl

/-- Branch 1 evaluation of `mcpWeightedFormula` when `β * λ < ‖x‖`. -/
lemma mcpWeightedFormula_of_lt {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    {x : EuclideanSpace ℝ ι} (h : beta * lam < ‖x‖) :
    mcpWeightedFormula d α beta lam x = x := by
  rw [mcpWeightedFormula_def]; split_ifs; rfl

/-- Branch 2 evaluation of `mcpWeightedFormula` when `‖x‖ ≤ β * λ` and `α * λ < ‖D x‖`. -/
lemma mcpWeightedFormula_of_le_of_lt {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    {x : EuclideanSpace ℝ ι} (h₁ : ‖x‖ ≤ beta * lam) (h₂ : α * lam < ‖diagMulVec d x‖) :
    mcpWeightedFormula d α beta lam x =
      let θ := mcpWeightedTheta d α beta lam x
      WithLp.toLp 2 (fun i ↦ d i * beta * θ * x i / ((d i * beta - α) * θ + α * beta * lam)) := by
  rw [mcpWeightedFormula_def, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]

/-- Branch 3 evaluation of `mcpWeightedFormula` when `‖x‖ ≤ β * λ` and `‖D x‖ ≤ α * λ`. -/
lemma mcpWeightedFormula_of_le_of_le {ι : Type*} [Fintype ι] (d : ι → ℝ) {α beta lam : ℝ}
    {x : EuclideanSpace ℝ ι} (h₁ : ‖x‖ ≤ beta * lam) (h₂ : ‖diagMulVec d x‖ ≤ α * lam) :
    mcpWeightedFormula d α beta lam x = 0 := by
  rw [mcpWeightedFormula_def, ite_eq_right (not_lt.mpr h₁), ite_eq_right (not_lt.mpr h₂)]

/-- Reduction identity expressing `mcpWeightedFormula` in terms of `mcpUnweightedFormula` via
`diagSqrt` and `diagInvSqrt`. -/
lemma mcpWeightedFormula_eq_diagInvSqrt {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (α beta lam : ℝ) (x : EuclideanSpace ℝ ι) :
    mcpWeightedFormula d α beta lam x =
      diagMulVec (diagInvSqrt d)
        (mcpUnweightedFormula (diagInvSqrt d) α beta lam (diagMulVec (diagSqrt d) x)) := by
  ext i
  rw [mcpWeightedFormula_apply, diagMulVec_apply, mcpUnweightedFormula_apply,
    diagMulVec_diagInvSqrt_diagSqrt hd x, diagMulVec_inv_diagInvSqrt_diagSqrt hd x]
  split_ifs with h₁ h₂
  · simp [diagInvSqrt_apply, diagMulVec_apply, diagSqrt_apply,
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hd i)).ne']
  · simp only [diagInvSqrt_apply, diagMulVec_apply, diagSqrt_apply,
      mcpWeightedTheta_eq_unweighted hd α beta lam x, inv_pow, Real.sq_sqrt (hd i).le]
    have hsqrt_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
    field_simp [hsqrt_ne, (hd i).ne']; ring
  · simp

/-- Exact singleton characterization of the diagonally weighted proximal minimizer set for
`z ↦ mcp beta lam ‖z‖`. -/
theorem diagWeightedProxSet_mcp_eq_singleton {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι) :
    diagWeightedProxSet d α (fun z ↦ mcp beta lam ‖z‖) x =
      {mcpWeightedFormula d α beta lam x} := by
  have hd_inv : ∀ i, 0 < diagInvSqrt d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hsing := proxSet_mcp_comp_diag_eq_singleton hα hbeta hlam hd_inv
    ((diagInvSqrt_sq_lt_iff hd).mpr hdb) (diagMulVec (diagSqrt d) x)
  ext z
  rw [Set.mem_singleton_iff, mem_diagWeightedProxSet_iff,
    isMinOn_diagWeightedProxObj_iff_sqrt hd α (fun w ↦ mcp beta lam ‖w‖) x z]
  change diagMulVec (diagSqrt d) z ∈
    proxSet α (fun w ↦ mcp beta lam ‖diagMulVec (diagInvSqrt d) w‖) (diagMulVec (diagSqrt d) x) ↔
    z = mcpWeightedFormula d α beta lam x
  rw [hsing, Set.mem_singleton_iff, mcpWeightedFormula_eq_diagInvSqrt hd α beta lam x]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · calc z = diagMulVec (diagInvSqrt d) (diagMulVec (diagSqrt d) z) :=
          (diagMulVec_diagInvSqrt_diagSqrt hd z).symm
      _ = diagMulVec (diagInvSqrt d)
            (mcpUnweightedFormula (diagInvSqrt d) α beta lam (diagMulVec (diagSqrt d) x)) := by
          rw [hz]
  · rw [hz, diagMulVec_diagSqrt_diagInvSqrt hd]

/-- Closed-form / implicit formula for the diagonally weighted proximal operator of
`z ↦ mcp beta lam ‖z‖`. -/
theorem diagWeightedProx_mcp_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι) :
    diagWeightedProx d α (fun z ↦ mcp beta lam ‖z‖) x =
      mcpWeightedFormula d α beta lam x :=
  diagWeightedProx_eq_of_eq_singleton
    (diagWeightedProxSet_mcp_eq_singleton hd hα hbeta hlam hdb x)

/-- Matrix-weighted proximal operator of `z ↦ mcp beta lam ‖z‖` for a positive-definite diagonal
matrix `Matrix.diagonal d`. -/
theorem weightedProx_diagonal_mcp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam)
    (hdb : ∀ i, α < beta * d i) (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α (fun z ↦ mcp beta lam ‖z‖) x =
      mcpWeightedFormula d α beta lam x := by
  rw [weightedProx_diagonal_eq_diagWeightedProx, diagWeightedProx_mcp_eq hd hα hbeta hlam hdb]

end WeightedMCP

/-! ### Unweighted $\mathrm{MCP} / \ell_2$ and Group MCP Specializations -/

section Specializations

private lemma proxSet_one_eq_diagWeightedProxSet_one {ι : Type*} [Fintype ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    proxSet α h x = diagWeightedProxSet (fun _ ↦ 1) α h x := by
  ext z
  simp only [mem_proxSet_iff, mem_diagWeightedProxSet_iff, isMinOn_iff, Set.mem_univ,
    forall_true_left, proxObj_def, diagWeightedProxObj_def, EuclideanSpace.real_norm_sq_eq,
    PiLp.sub_apply, one_mul]

private lemma prox_one_eq_diagWeightedProx_one {ι : Type*} [Fintype ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    prox α h x = diagWeightedProx (fun _ ↦ 1) α h x := by
  rw [prox_def, diagWeightedProx_def]
  exact dite_nonempty_congr (proxSet_one_eq_diagWeightedProxSet_one α h x) x

/-- Closed-form unweighted proximal operator of the $\mathrm{MCP} / \ell_2$ penalty
`z ↦ mcp beta lam ‖z‖` for `0 < α < β` and `0 ≤ λ`. -/
theorem prox_mcp_l2_eq {ι : Type*} [Fintype ι] {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hlam : 0 ≤ lam) (hαβ : α < beta) (x : EuclideanSpace ℝ ι) :
    prox α (fun z ↦ mcp beta lam ‖z‖) x =
      if beta * lam < ‖x‖ then x
      else ((beta / (beta - α)) * max 0 (1 - α * lam / ‖x‖)) • x := by
  have hd : ∀ _ : ι, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hdb : ∀ _ : ι, α < beta * 1 := fun _ ↦ by simpa using hαβ
  rw [prox_one_eq_diagWeightedProx_one, diagWeightedProx_mcp_eq hd hα hbeta hlam hdb]
  have hdiag1 : diagMulVec (fun _ : ι ↦ (1 : ℝ)) x = x := by ext i; simp
  by_cases h₁ : beta * lam < ‖x‖
  · rw [mcpWeightedFormula_of_lt _ h₁, ite_eq_left h₁]
  · push Not at h₁
    by_cases h₂ : α * lam < ‖diagMulVec (fun _ : ι ↦ (1 : ℝ)) x‖
    · have h₂' : α * lam < ‖x‖ := by rwa [hdiag1] at h₂
      have hx_pos : 0 < ‖x‖ := (mul_nonneg hα.le hlam).trans_lt h₂'
      have hba_pos : 0 < beta - α := sub_pos.mpr hαβ
      let θ₀ : ℝ := beta * (‖x‖ - α * lam) / (beta - α)
      have hθ₀_pos : 0 < θ₀ := div_pos (mul_pos hbeta (sub_pos.mpr h₂')) hba_pos
      have hden_eq : (1 * beta - α) * θ₀ + α * beta * lam = beta * ‖x‖ := by
        dsimp only [θ₀]; field_simp [hba_pos.ne']; ring
      have hθ₀_spec : mcpWeightedSecular (fun _ ↦ 1) α beta lam x θ₀ = 1 := by
        rw [mcpWeightedSecular_def]
        simp_rw [hden_eq, one_mul, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
        field_simp [hbeta.ne', hx_pos.ne']
      have hθ_eq := mcpWeightedTheta_eq hα hbeta hlam hd hdb x h₁ h₂ hθ₀_pos hθ₀_spec
      have hmax : max 0 (1 - α * lam / ‖x‖) = 1 - α * lam / ‖x‖ :=
        max_eq_right (sub_nonneg.mpr ((div_le_one hx_pos).mpr h₂'.le))
      rw [mcpWeightedFormula_of_le_of_lt _ h₁ h₂, ite_eq_right (not_lt.mpr h₁), hmax]
      ext i
      simp only [hθ_eq, PiLp.smul_apply, smul_eq_mul]
      rw [hden_eq]; dsimp only [θ₀]; field_simp [hbeta.ne', hba_pos.ne', hx_pos.ne']
    · push Not at h₂
      rw [mcpWeightedFormula_of_le_of_le _ h₁ h₂, ite_eq_right (not_lt.mpr h₁)]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have h₂' : ‖x‖ ≤ α * lam := by rwa [hdiag1] at h₂
        have hmax : max 0 (1 - α * lam / ‖x‖) = 0 :=
          max_eq_left (sub_nonpos.mpr ((one_le_div hx_pos).mpr h₂'))
        rw [hmax, mul_zero, zero_smul]

private lemma groupRestrict_mcpWeightedFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α beta lam : ℝ) (g : Finset ι) (x : EuclideanSpace ℝ ι) :
    groupRestrict g (mcpWeightedFormula d α beta lam (groupRestrict g x)) =
      mcpWeightedFormula d α beta lam (groupRestrict g x) := by
  ext i
  by_cases hi : i ∈ g
  · simp [hi]
  · simp only [groupRestrict_apply, hi, ↓reduceIte, mcpWeightedFormula_apply]
    split_ifs <;> simp

private lemma diagWeightedProxSet_comp_groupRestrict_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {α beta lam : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hlam : 0 ≤ lam) (hdb : ∀ i, α < beta * d i) (g : Finset ι) (x : EuclideanSpace ℝ ι) :
    diagWeightedProxSet d α (fun w ↦ mcp beta lam ‖groupRestrict g w‖) (groupRestrict g x) =
      {mcpWeightedFormula d α beta lam (groupRestrict g x)} := by
  let zStar := mcpWeightedFormula d α beta lam (groupRestrict g x)
  have hzStar_res : groupRestrict g zStar = zStar :=
    groupRestrict_mcpWeightedFormula d α beta lam g x
  have hzStar_min : IsMinOn (diagWeightedProxObj d α (fun w ↦ mcp beta lam ‖w‖) (groupRestrict g x))
      Set.univ zStar := by
    have hm : zStar ∈ diagWeightedProxSet d α (fun w ↦ mcp beta lam ‖w‖) (groupRestrict g x) := by
      rw [diagWeightedProxSet_mcp_eq_singleton hd hα hbeta hlam hdb]; exact Set.mem_singleton _
    exact hm
  have hobj_le : ∀ w : EuclideanSpace ℝ ι,
      diagWeightedProxObj d α (fun u ↦ mcp beta lam ‖u‖) (groupRestrict g x) (groupRestrict g w) ≤
        diagWeightedProxObj d α (fun u ↦ mcp beta lam ‖groupRestrict g u‖)
          (groupRestrict g x) w := by
    intro w
    rw [diagWeightedProxObj_def, diagWeightedProxObj_def]
    have hsum : ∑ i, d i * (groupRestrict g w i - groupRestrict g x i) ^ 2 ≤
        ∑ i, d i * (w i - groupRestrict g x i) ^ 2 := by
      rw [← Finset.sum_add_sum_compl g
          (fun i ↦ d i * (groupRestrict g w i - groupRestrict g x i) ^ 2),
        ← Finset.sum_add_sum_compl g (fun i ↦ d i * (w i - groupRestrict g x i) ^ 2)]
      have hg_eq : ∑ i ∈ g, d i * (groupRestrict g w i - groupRestrict g x i) ^ 2 =
          ∑ i ∈ g, d i * (w i - groupRestrict g x i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      have hc_zero : ∑ i ∈ gᶜ, d i * (groupRestrict g w i - groupRestrict g x i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      rw [hg_eq, hc_zero, add_zero]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    linarith
  ext w
  rw [Set.mem_singleton_iff, mem_diagWeightedProxSet_iff]
  refine ⟨fun hw ↦ ?_, fun hwz u _ ↦ ?_⟩
  · have hw_res : groupRestrict g w = w :=
      groupRestrict_eq_self_of_isMinOn_diagWeightedProxObj hd α (fun u ↦ by rw [groupRestrict_idem])
        x w hw
    have hw_min : w ∈ diagWeightedProxSet d α (fun u ↦ mcp beta lam ‖u‖) (groupRestrict g x) := by
      rw [mem_diagWeightedProxSet_iff]
      intro u _
      have h1 : diagWeightedProxObj d α (fun v ↦ mcp beta lam ‖v‖) (groupRestrict g x) w =
          diagWeightedProxObj d α (fun v ↦ mcp beta lam ‖groupRestrict g v‖)
            (groupRestrict g x) w := by
        rw [diagWeightedProxObj_def, diagWeightedProxObj_def, hw_res]
      have h3 : diagWeightedProxObj d α (fun v ↦ mcp beta lam ‖groupRestrict g v‖)
          (groupRestrict g x) u ≤
          diagWeightedProxObj d α (fun v ↦ mcp beta lam ‖v‖) (groupRestrict g x) u := by
        rw [diagWeightedProxObj_def, diagWeightedProxObj_def]
        have hmcp := monotoneOn_mcp lam hbeta (Set.mem_Ici.mpr (norm_nonneg _))
          (Set.mem_Ici.mpr (norm_nonneg _)) (norm_groupRestrict_le g u)
        linarith [mul_le_mul_of_nonneg_left hmcp hα.le]
      exact h1 ▸ (hw (Set.mem_univ u)).trans h3
    rw [diagWeightedProxSet_mcp_eq_singleton hd hα hbeta hlam hdb, Set.mem_singleton_iff] at hw_min
    exact hw_min
  · rw [hwz]
    have h1 : diagWeightedProxObj d α (fun v ↦ mcp beta lam ‖groupRestrict g v‖)
        (groupRestrict g x) zStar =
        diagWeightedProxObj d α (fun v ↦ mcp beta lam ‖v‖) (groupRestrict g x) zStar := by
      rw [diagWeightedProxObj_def, diagWeightedProxObj_def, hzStar_res]
    exact h1.trans_le ((hzStar_min (Set.mem_univ (groupRestrict g u))).trans (hobj_le u))

/-- Group-separable closed-form / implicit expression for the diagonally weighted proximal
operator of `groupMCP G beta lam` over pairwise disjoint groups `G`. -/
theorem diagWeightedProx_groupMCP_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α beta : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hdb : ∀ i, α < beta * d i) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) {lam : Finset ι → ℝ}
    (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    diagWeightedProx d α (groupMCP G beta lam) x =
      (∑ g ∈ G, mcpWeightedFormula d α beta (lam g) (groupRestrict g x)) +
        groupRestrict (G.biUnion id)ᶜ x := by
  have heq : groupMCP G beta lam = fun w ↦ ∑ g ∈ G, mcp beta (lam g) ‖groupRestrict g w‖ := by
    ext w; exact groupMCP_def G beta lam w
  rw [heq]
  exact diagWeightedProx_group_eq hd α hG (fun g _ w ↦ by rw [groupRestrict_idem]) x
    (fun g ↦ mcpWeightedFormula d α beta (lam g) (groupRestrict g x))
    (fun g hg ↦ diagWeightedProxSet_comp_groupRestrict_eq hd hα hbeta (hlam g hg) hdb g x)
    (fun g _ ↦ groupRestrict_mcpWeightedFormula d α beta (lam g) g x)

/-- Specialization of `diagWeightedProx_groupMCP_eq` when the disjoint groups cover all
coordinates (`G.biUnion id = Finset.univ`). -/
theorem diagWeightedProx_groupMCP_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α beta : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hdb : ∀ i, α < beta * d i) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    diagWeightedProx d α (groupMCP G beta lam) x =
      ∑ g ∈ G, mcpWeightedFormula d α beta (lam g) (groupRestrict g x) := by
  rw [diagWeightedProx_groupMCP_eq hd hα hbeta hdb hG hlam x, hcover]
  have hempty : groupRestrict (Finset.univ : Finset ι)ᶜ x = 0 := by ext i; simp
  rw [hempty, add_zero]

/-- Matrix-weighted proximal operator of `groupMCP G beta lam` for a positive-definite diagonal
matrix `Matrix.diagonal d`. -/
theorem weightedProx_diagonal_groupMCP_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α beta : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hdb : ∀ i, α < beta * d i) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) {lam : Finset ι → ℝ}
    (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α (groupMCP G beta lam) x =
      (∑ g ∈ G, mcpWeightedFormula d α beta (lam g) (groupRestrict g x)) +
        groupRestrict (G.biUnion id)ᶜ x := by
  rw [weightedProx_diagonal_eq_diagWeightedProx,
    diagWeightedProx_groupMCP_eq hd hα hbeta hdb hG hlam x]

/-- Specialization of `weightedProx_diagonal_groupMCP_eq` when the disjoint groups cover all
coordinates (`G.biUnion id = Finset.univ`). -/
theorem weightedProx_diagonal_groupMCP_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α beta : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hdb : ∀ i, α < beta * d i) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α (groupMCP G beta lam) x =
      ∑ g ∈ G, mcpWeightedFormula d α beta (lam g) (groupRestrict g x) := by
  rw [weightedProx_diagonal_eq_diagWeightedProx,
    diagWeightedProx_groupMCP_eq_sum hd hα hbeta hdb hG hcover hlam x]

end Specializations

/-! ### Approximation Error Bound and Secular Root Bounds -/

section ApproximationAndBounds

/-- Approximate diagonally weighted proximal operator of `z ↦ mcp beta lam ‖z‖` obtained by
replacing the exact secular root `θ⋆` with an approximation `θ_tilde`. -/
noncomputable def mcpWeightedApproxFormula {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam θ_tilde : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if beta * lam < ‖x‖ then x
  else if α * lam < ‖diagMulVec d x‖ then
    WithLp.toLp 2 (fun i ↦
      d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam))
  else 0

/-- Definitional unfolding of `mcpWeightedApproxFormula`. -/
lemma mcpWeightedApproxFormula_def {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam θ_tilde : ℝ) (x : EuclideanSpace ℝ ι) :
    mcpWeightedApproxFormula d α beta lam θ_tilde x =
      if beta * lam < ‖x‖ then x
      else if α * lam < ‖diagMulVec d x‖ then
        WithLp.toLp 2 (fun i ↦
          d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam))
      else 0 := rfl

/-- Coordinate evaluation of `mcpWeightedApproxFormula`. -/
@[simp, grind =] lemma mcpWeightedApproxFormula_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α beta lam θ_tilde : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    mcpWeightedApproxFormula d α beta lam θ_tilde x i =
      if beta * lam < ‖x‖ then x i
      else if α * lam < ‖diagMulVec d x‖ then
        d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam)
      else 0 := by
  rw [mcpWeightedApproxFormula_def]; split_ifs <;> rfl

/-- `mcpWeightedFormula` equals `mcpWeightedApproxFormula` evaluated at `mcpWeightedTheta`. -/
lemma mcpWeightedFormula_eq_approx {ι : Type*} [Fintype ι] (d : ι → ℝ) (α beta lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mcpWeightedFormula d α beta lam x =
      mcpWeightedApproxFormula d α beta lam (mcpWeightedTheta d α beta lam x) x := by
  ext i; simp [mcpWeightedFormula_apply, mcpWeightedApproxFormula_apply]

/-- Branch 1 evaluation of `mcpWeightedApproxFormula` when `β * λ < ‖x‖`. -/
lemma mcpWeightedApproxFormula_of_lt {ι : Type*} [Fintype ι] (d : ι → ℝ)
    {α beta lam θ_tilde : ℝ} {x : EuclideanSpace ℝ ι} (h : beta * lam < ‖x‖) :
    mcpWeightedApproxFormula d α beta lam θ_tilde x = x := by
  rw [mcpWeightedApproxFormula_def]; split_ifs; rfl

/-- Branch 2 evaluation of `mcpWeightedApproxFormula` when `‖x‖ ≤ β * λ` and
`α * λ < ‖D x‖`. -/
lemma mcpWeightedApproxFormula_of_le_of_lt {ι : Type*} [Fintype ι] (d : ι → ℝ)
    {α beta lam θ_tilde : ℝ} {x : EuclideanSpace ℝ ι} (h₁ : ‖x‖ ≤ beta * lam)
    (h₂ : α * lam < ‖diagMulVec d x‖) :
    mcpWeightedApproxFormula d α beta lam θ_tilde x =
      WithLp.toLp 2 (fun i ↦
        d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam)) := by
  rw [mcpWeightedApproxFormula_def, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]

/-- Branch 3 evaluation of `mcpWeightedApproxFormula` when `‖x‖ ≤ β * λ` and
`‖D x‖ ≤ α * λ`. -/
lemma mcpWeightedApproxFormula_of_le_of_le {ι : Type*} [Fintype ι] (d : ι → ℝ)
    {α beta lam θ_tilde : ℝ} {x : EuclideanSpace ℝ ι} (h₁ : ‖x‖ ≤ beta * lam)
    (h₂ : ‖diagMulVec d x‖ ≤ α * lam) :
    mcpWeightedApproxFormula d α beta lam θ_tilde x = 0 := by
  rw [mcpWeightedApproxFormula_def, ite_eq_right (not_lt.mpr h₁), ite_eq_right (not_lt.mpr h₂)]

/-- Approximation error bound: if `|θ_tilde - θ⋆| ≤ ε` with `θ_tilde > 0` in the active
intermediate regime `‖x‖ ≤ β * λ` and `α * λ < ‖D x‖` (with `α < d_min * β`), then the
approximated weighted proximal operator is within `ε` in Euclidean norm of the exact weighted
proximal operator for all `x`. -/
theorem norm_mcpWeightedApproxFormula_sub_diagWeightedProx_le {ι : Type*} [Fintype ι]
    {d : ι → ℝ} {α beta lam d_min ε θ_tilde : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hlam : 0 ≤ lam) (hd_min : 0 < d_min) (hd_ge : ∀ i, d_min ≤ d i)
    (hαβ : α < d_min * beta) (hε : 0 < ε) (x : EuclideanSpace ℝ ι)
    (hθ : ‖x‖ ≤ beta * lam → α * lam < ‖diagMulVec d x‖ → 0 < θ_tilde)
    (happrox : ‖x‖ ≤ beta * lam → α * lam < ‖diagMulVec d x‖ →
      |θ_tilde - mcpWeightedTheta d α beta lam x| ≤ ε) :
    ‖mcpWeightedApproxFormula d α beta lam θ_tilde x -
      diagWeightedProx d α (fun z ↦ mcp beta lam ‖z‖) x‖ ≤ ε := by
  have hd : ∀ i, 0 < d i := fun i ↦ hd_min.trans_le (hd_ge i)
  have hdb : ∀ i, α < beta * d i := fun i ↦
    hαβ.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hd_ge i) hbeta.le)
  rw [diagWeightedProx_mcp_eq hd hα hbeta hlam hdb x]
  by_cases h₁ : beta * lam < ‖x‖
  · rw [mcpWeightedApproxFormula_of_lt d h₁, mcpWeightedFormula_of_lt d h₁, sub_self, norm_zero]
    exact hε.le
  · push Not at h₁
    by_cases h₂ : α * lam < ‖diagMulVec d x‖
    · have hθ' : 0 < θ_tilde := hθ h₁ h₂
      have happrox' : |θ_tilde - mcpWeightedTheta d α beta lam x| ≤ ε := happrox h₁ h₂
      rw [mcpWeightedApproxFormula_of_le_of_lt d h₁ h₂, mcpWeightedFormula_of_le_of_lt d h₁ h₂]
      set θ_star := mcpWeightedTheta d α beta lam x
      have hθs_pos : 0 < θ_star := mcpWeightedTheta_pos hα hbeta hlam hd hdb x h₁ h₂
      have hθs_spec : mcpWeightedSecular d α beta lam x θ_star = 1 :=
        mcpWeightedTheta_spec hα hbeta hlam hd hdb x h₁ h₂
      have hmin_pos : 0 < d_min * beta - α := sub_pos.mpr hαβ
      have hden_min : 0 < (d_min * beta - α) * θ_tilde + α * beta * lam := by
        have h1 : 0 < (d_min * beta - α) * θ_tilde := mul_pos hmin_pos hθ'
        have h2 : 0 ≤ α * beta * lam := by positivity
        linarith
      have hratio_le : α * beta * lam / ((d_min * beta - α) * θ_tilde + α * beta * lam) ≤ 1 := by
        rw [div_le_one hden_min]; linarith [mul_pos hmin_pos hθ']
      have hsq : ‖WithLp.toLp 2 (fun i ↦
            d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam)) -
          WithLp.toLp 2 (fun i ↦
            d i * beta * θ_star * x i / ((d i * beta - α) * θ_star + α * beta * lam))‖ ^ 2 ≤
          ε ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm_le : ∀ i, (d i * beta * θ_tilde * x i /
              ((d i * beta - α) * θ_tilde + α * beta * lam) -
            d i * beta * θ_star * x i / ((d i * beta - α) * θ_star + α * beta * lam)) ^ 2 ≤
            (θ_tilde - θ_star) ^ 2 *
              (beta ^ 2 * (d i * x i / ((d i * beta - α) * θ_star + α * beta * lam)) ^ 2) := by
          intro i
          have hdi_sub : d_min * beta - α ≤ d i * beta - α := by
            linarith [mul_le_mul_of_nonneg_right (hd_ge i) hbeta.le]
          have hden_tilde : 0 < (d i * beta - α) * θ_tilde + α * beta * lam := by
            have h1 : 0 < (d i * beta - α) * θ_tilde := mul_pos (hmin_pos.trans_le hdi_sub) hθ'
            have h2 : 0 ≤ α * beta * lam := by positivity
            linarith
          have hden_star : 0 < (d i * beta - α) * θ_star + α * beta * lam := by
            have h1 : 0 < (d i * beta - α) * θ_star := mul_pos (hmin_pos.trans_le hdi_sub) hθs_pos
            have h2 : 0 ≤ α * beta * lam := by positivity
            linarith
          have hdiff_id : d i * beta * θ_tilde * x i /
                ((d i * beta - α) * θ_tilde + α * beta * lam) -
              d i * beta * θ_star * x i / ((d i * beta - α) * θ_star + α * beta * lam) =
              (θ_tilde - θ_star) *
                (α * beta * lam / ((d i * beta - α) * θ_tilde + α * beta * lam)) *
                (beta * (d i * x i / ((d i * beta - α) * θ_star + α * beta * lam))) := by
            set A := (d i * beta - α) * θ_tilde + α * beta * lam
            set B := (d i * beta - α) * θ_star + α * beta * lam
            have hA : A ≠ 0 := hden_tilde.ne'
            have hB : B ≠ 0 := hden_star.ne'
            change d i * beta * θ_tilde * x i / A - d i * beta * θ_star * x i / B =
              (θ_tilde - θ_star) * (α * beta * lam / A) * (beta * (d i * x i / B))
            field_simp [hA, hB]; dsimp only [A, B]; ring
          have hden_ge : (d_min * beta - α) * θ_tilde + α * beta * lam ≤
              (d i * beta - α) * θ_tilde + α * beta * lam := by
            linarith [mul_le_mul_of_nonneg_right hdi_sub hθ'.le]
          have hfrac_le : (α * beta * lam / ((d i * beta - α) * θ_tilde + α * beta * lam)) ^ 2 ≤
              1 := by
            have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ α * beta * lam)
              hden_min hden_ge
            simpa using pow_le_pow_left₀ (by positivity) (h1.trans hratio_le) 2
          rw [hdiff_id, mul_pow, mul_pow, mul_pow]
          calc (θ_tilde - θ_star) ^ 2 *
                (α * beta * lam / ((d i * beta - α) * θ_tilde + α * beta * lam)) ^ 2 *
                (beta ^ 2 * (d i * x i / ((d i * beta - α) * θ_star + α * beta * lam)) ^ 2)
              ≤ (θ_tilde - θ_star) ^ 2 * 1 *
                  (beta ^ 2 * (d i * x i / ((d i * beta - α) * θ_star + α * beta * lam)) ^ 2) := by
                gcongr
            _ = (θ_tilde - θ_star) ^ 2 *
                  (beta ^ 2 * (d i * x i / ((d i * beta - α) * θ_star + α * beta * lam)) ^ 2) := by
                ring
        have hsum_le : ∑ i, (WithLp.toLp 2 (fun i ↦
              d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam)) i -
            WithLp.toLp 2 (fun i ↦
              d i * beta * θ_star * x i / ((d i * beta - α) * θ_star + α * beta * lam)) i) ^ 2 ≤
            (θ_tilde - θ_star) ^ 2 := by
          calc ∑ i, (WithLp.toLp 2 (fun i ↦
                  d i * beta * θ_tilde * x i / ((d i * beta - α) * θ_tilde + α * beta * lam)) i -
                WithLp.toLp 2 (fun i ↦
                  d i * beta * θ_star * x i / ((d i * beta - α) * θ_star + α * beta * lam)) i) ^ 2
              ≤ ∑ i, (θ_tilde - θ_star) ^ 2 *
                  (beta ^ 2 * (d i * x i / ((d i * beta - α) * θ_star + α * beta * lam)) ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ hterm_le i
            _ = (θ_tilde - θ_star) ^ 2 * mcpWeightedSecular d α beta lam x θ_star := by
                rw [mcpWeightedSecular_def, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = (θ_tilde - θ_star) ^ 2 := by rw [hθs_spec, mul_one]
        have happrox_sq : (θ_tilde - θ_star) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) happrox' 2
        exact hsum_le.trans happrox_sq
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at habs
    · push Not at h₂
      rw [mcpWeightedApproxFormula_of_le_of_le d h₁ h₂, mcpWeightedFormula_of_le_of_le d h₁ h₂,
        sub_self, norm_zero]
      exact hε.le

private lemma mcpWeightedSecular_denom_mono {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {α beta lam c₁ θ : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hθ : 0 < θ)
    (hc₁ : 0 < c₁ * beta - α)
    (hdiff : ∀ i, (c₁ * beta - α) * θ + α * beta * lam ≤ (d i * beta - α) * θ + α * beta * lam)
    (x : EuclideanSpace ℝ ι) :
    mcpWeightedSecular d α beta lam x θ ≤
      (beta * ‖diagMulVec d x‖ / ((c₁ * beta - α) * θ + α * beta * lam)) ^ 2 := by
  have hden_pos : 0 < (c₁ * beta - α) * θ + α * beta * lam := by
    have h1 : 0 < (c₁ * beta - α) * θ := mul_pos hc₁ hθ
    have h2 : 0 ≤ α * beta * lam := by positivity
    linarith
  have hid : (beta * ‖diagMulVec d x‖ / ((c₁ * beta - α) * θ + α * beta * lam)) ^ 2 =
      beta ^ 2 * ∑ i, (d i * x i / ((c₁ * beta - α) * θ + α * beta * lam)) ^ 2 := by
    rw [div_pow, mul_pow, norm_diagMulVec_sq, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]; ring
  rw [hid, mcpWeightedSecular_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
  have hrew : ∀ D : ℝ, (d i * x i / D) ^ 2 = (|d i * x i| / D) ^ 2 := fun D ↦ by
    rw [div_pow, div_pow, sq_abs]
  rw [hrew, hrew]
  exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hden_pos.trans_le (hdiff i)).le)
    (div_le_div_of_nonneg_left (abs_nonneg (d i * x i)) hden_pos (hdiff i)) 2

/-- Lower bound `β (‖D x‖ - α λ) / (d_max β - α) ≤ mcpWeightedTheta d α beta lam x`. -/
lemma le_mcpWeightedTheta {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ}
    {α beta lam d_min d_max : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam)
    (hd_min : 0 < d_min) (hd_ge : ∀ i, d_min ≤ d i) (hd_le : ∀ i, d i ≤ d_max)
    (hαβ : α < d_min * beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    beta * (‖diagMulVec d x‖ - α * lam) / (d_max * beta - α) ≤
      mcpWeightedTheta d α beta lam x := by
  have hd : ∀ i, 0 < d i := fun i ↦ hd_min.trans_le (hd_ge i)
  have hdb : ∀ i, α < beta * d i := fun i ↦
    hαβ.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hd_ge i) hbeta.le)
  set θ_star := mcpWeightedTheta d α beta lam x
  have hθs_pos : 0 < θ_star := mcpWeightedTheta_pos hα hbeta hlam hd hdb x h_upper h_lower
  have hθs_spec : mcpWeightedSecular d α beta lam x θ_star = 1 :=
    mcpWeightedTheta_spec hα hbeta hlam hd hdb x h_upper h_lower
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hminmax : d_min ≤ d_max := (hd_ge i₀).trans (hd_le i₀)
  have hmax_pos : 0 < d_max * beta - α := by
    linarith [mul_le_mul_of_nonneg_right hminmax hbeta.le]
  have hden_max : 0 < (d_max * beta - α) * θ_star + α * beta * lam := by
    have h1 : 0 < (d_max * beta - α) * θ_star := mul_pos hmax_pos hθs_pos
    have h2 : 0 ≤ α * beta * lam := by positivity
    linarith
  have hsum_le : beta ^ 2 * ∑ i, (d i * x i / ((d_max * beta - α) * θ_star + α * beta * lam)) ^ 2 ≤
      mcpWeightedSecular d α beta lam x θ_star := by
    rw [mcpWeightedSecular_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
    have hdi_pos : 0 < d i * beta - α :=
      sub_pos.mpr (hαβ.trans_le (mul_le_mul_of_nonneg_right (hd_ge i) hbeta.le))
    have hden_i : 0 < (d i * beta - α) * θ_star + α * beta * lam := by
      have h1 : 0 < (d i * beta - α) * θ_star := mul_pos hdi_pos hθs_pos
      have h2 : 0 ≤ α * beta * lam := by positivity
      linarith
    have hden_le : (d i * beta - α) * θ_star + α * beta * lam ≤
        (d_max * beta - α) * θ_star + α * beta * lam := by
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hd_le i) hbeta.le) hθs_pos.le]
    have hrew : ∀ D : ℝ, (d i * x i / D) ^ 2 = (|d i * x i| / D) ^ 2 := fun D ↦ by
      rw [div_pow, div_pow, sq_abs]
    rw [hrew, hrew]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hden_max.le)
      (div_le_div_of_nonneg_left (abs_nonneg (d i * x i)) hden_i hden_le) 2
  have hq_sq : (beta * ‖diagMulVec d x‖ / ((d_max * beta - α) * θ_star + α * beta * lam)) ^ 2 ≤
      1 ^ 2 := by
    have hid : (beta * ‖diagMulVec d x‖ / ((d_max * beta - α) * θ_star + α * beta * lam)) ^ 2 =
        beta ^ 2 * ∑ i, (d i * x i / ((d_max * beta - α) * θ_star + α * beta * lam)) ^ 2 := by
      rw [div_pow, mul_pow, norm_diagMulVec_sq, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow]; ring
    linarith [hsum_le, hθs_spec]
  have hq_le : beta * ‖diagMulVec d x‖ / ((d_max * beta - α) * θ_star + α * beta * lam) ≤ 1 := by
    have habs := sq_le_sq.mp hq_sq
    rwa [abs_of_nonneg (by positivity), abs_one] at habs
  exact (div_le_iff₀ hmax_pos).mpr (by linarith [(div_le_one hden_max).mp hq_le])

/-- Upper bound `mcpWeightedTheta d α beta lam x ≤ β (‖D x‖ - α λ) / (d_min β - α)`. -/
lemma mcpWeightedTheta_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {α beta lam d_min : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam) (hd_min : 0 < d_min)
    (hd_ge : ∀ i, d_min ≤ d i) (hαβ : α < d_min * beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    mcpWeightedTheta d α beta lam x ≤
      beta * (‖diagMulVec d x‖ - α * lam) / (d_min * beta - α) := by
  have hd : ∀ i, 0 < d i := fun i ↦ hd_min.trans_le (hd_ge i)
  have hdb : ∀ i, α < beta * d i := fun i ↦
    hαβ.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hd_ge i) hbeta.le)
  set θ_star := mcpWeightedTheta d α beta lam x
  have hθs_pos : 0 < θ_star := mcpWeightedTheta_pos hα hbeta hlam hd hdb x h_upper h_lower
  have hθs_spec : mcpWeightedSecular d α beta lam x θ_star = 1 :=
    mcpWeightedTheta_spec hα hbeta hlam hd hdb x h_upper h_lower
  have hmin_pos : 0 < d_min * beta - α := sub_pos.mpr hαβ
  have hden_min : 0 < (d_min * beta - α) * θ_star + α * beta * lam := by
    have h1 : 0 < (d_min * beta - α) * θ_star := mul_pos hmin_pos hθs_pos
    have h2 : 0 ≤ α * beta * lam := by positivity
    linarith
  have hq_sq : (1 : ℝ) ^ 2 ≤
      (beta * ‖diagMulVec d x‖ / ((d_min * beta - α) * θ_star + α * beta * lam)) ^ 2 := by
    have hle := mcpWeightedSecular_denom_mono (d := d) hα hbeta hlam hθs_pos hmin_pos
      (fun i ↦ by
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hd_ge i) hbeta.le) hθs_pos.le]) x
    linarith
  have hq_ge : 1 ≤ beta * ‖diagMulVec d x‖ / ((d_min * beta - α) * θ_star + α * beta * lam) := by
    have habs := sq_le_sq.mp hq_sq
    rwa [abs_one, abs_of_nonneg (by positivity)] at habs
  exact (le_div_iff₀ hmin_pos).mpr (by linarith [(one_le_div hden_min).mp hq_ge])

/-- Combined search-interval bounds on the secular root `mcpWeightedTheta d α beta lam x`:
`0 < β (‖D x‖ - α λ) / (d_max β - α) ≤ θ⋆ ≤ β (‖D x‖ - α λ) / (d_min β - α)`. -/
theorem bounds_mcpWeightedTheta {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ}
    {α beta lam d_min d_max : ℝ} (hα : 0 < α) (hbeta : 0 < beta) (hlam : 0 ≤ lam)
    (hd_min : 0 < d_min) (hd_ge : ∀ i, d_min ≤ d i) (hd_le : ∀ i, d i ≤ d_max)
    (hαβ : α < d_min * beta) (x : EuclideanSpace ℝ ι)
    (h_upper : ‖x‖ ≤ beta * lam) (h_lower : α * lam < ‖diagMulVec d x‖) :
    0 < beta * (‖diagMulVec d x‖ - α * lam) / (d_max * beta - α) ∧
      beta * (‖diagMulVec d x‖ - α * lam) / (d_max * beta - α) ≤
        mcpWeightedTheta d α beta lam x ∧
      mcpWeightedTheta d α beta lam x ≤
        beta * (‖diagMulVec d x‖ - α * lam) / (d_min * beta - α) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmax_pos : 0 < d_max * beta - α := by
    linarith [mul_le_mul_of_nonneg_right ((hd_ge i₀).trans (hd_le i₀)) hbeta.le]
  exact ⟨div_pos (mul_pos hbeta (sub_pos.mpr h_lower)) hmax_pos,
    le_mcpWeightedTheta hα hbeta hlam hd_min hd_ge hd_le hαβ x h_upper h_lower,
    mcpWeightedTheta_le hα hbeta hlam hd_min hd_ge hαβ x h_upper h_lower⟩

end ApproximationAndBounds

end Papers.arxiv_2102_03869
