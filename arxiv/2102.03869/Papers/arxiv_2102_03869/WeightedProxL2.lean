module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_03869.Penalties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Weighted Proximal Operator of the $\ell_2$ Norm and Newton-Raphson Solver

This module formalizes the closed-form unweighted $\ell_2$ proximal operator, the implicit
characterization of the proximal operator of the $\ell_2$ norm composed with a positive diagonal
scaling, the diagonally weighted proximal operator of the $\ell_2$ norm and the mixed
$\ell_1/\ell_2$ structured sparsity penalty, the approximation error bound for inexact root
finding, analytical lower and upper bounds on the auxiliary root $\theta^\star$, and the
monotone convergence of the Newton-Raphson solver.

## Main declarations

- **Unweighted $\ell_2$ proximal operator**: `unweightedL2ProxFormula`,
  `proxSet_l2_eq_singleton`, `prox_l2_eq`.
- **Diagonally composed $\ell_2$ proximal operator**: `l2UnweightedSecular`,
  `existsUnique_l2UnweightedSecular`, `l2UnweightedTheta`, `l2UnweightedFormula`,
  `proxSet_l2_comp_diag_eq_singleton`, `prox_l2_comp_diag_eq`.
- **Weighted $\ell_2$ and mixed $\ell_1/\ell_2$ proximal operators**: `l2WeightedSecular`,
  `existsUnique_l2WeightedSecular`, `l2WeightedTheta`, `l2WeightedFormula`,
  `diagWeightedProxSet_l2_eq_singleton`, `diagWeightedProx_l2_eq`,
  `weightedProx_diagonal_l2_eq`, `diagWeightedProx_mixedL1L2_eq`,
  `diagWeightedProx_mixedL1L2_eq_sum`.
- **Approximation error and root bounds**: `l2WeightedApproxFormula`,
  `norm_l2WeightedApproxFormula_sub_diagWeightedProx_le`, `l2WeightedTheta_lower_pos`,
  `le_l2WeightedTheta`, `l2WeightedTheta_le`, `bounds_l2WeightedTheta`.
- **Newton-Raphson solver**: `l2NewtonResidual`, `l2NewtonDeriv`,
  `hasDerivAt_l2NewtonResidual`, `l2NewtonDeriv_neg`, `l2NewtonResidual_ge_tangent`,
  `convexOn_l2NewtonResidual`, `newtonStepL2`, `newtonIterL2`, `newtonIterL2_mono`,
  `newtonIterL2_le_l2WeightedTheta`, `tendsto_newtonIterL2`,
  `tendsto_l2WeightedApproxFormula_newtonIterL2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- Section 3.3, eq. (6): `unweightedL2ProxFormula`, `proxSet_l2_eq_singleton`, `prox_l2_eq`.
- `\label{prop:prox-l2-unweighted}`, `\eqref{eq:condition-theta}` (Appendix A.1):
  `l2UnweightedSecular`, `existsUnique_l2UnweightedSecular`, `l2UnweightedTheta`,
  `l2UnweightedFormula`, `proxSet_l2_comp_diag_eq_singleton`, `prox_l2_comp_diag_eq`.
- `\label{thm:weighted-prox-l2}`, `\eqref{eq:weighted-prox-l2}`, `\eqref{eq:weighted-prox-l2-theta}`
  (Section 4 & Appendix A.1): `l2WeightedSecular`, `existsUnique_l2WeightedSecular`,
  `l2WeightedTheta`, `l2WeightedFormula`, `diagWeightedProxSet_l2_eq_singleton`,
  `diagWeightedProx_l2_eq`, `weightedProx_diagonal_l2_eq`, `diagWeightedProx_mixedL1L2_eq`,
  `diagWeightedProx_mixedL1L2_eq_sum`.
- `\label{prop:weighted-prox-l2-approx}` / `\label{prop:approx-weighted-prox-l2}` (Section 4 &
  Appendix A.2): `l2WeightedApproxFormula`,
  `norm_l2WeightedApproxFormula_sub_diagWeightedProx_le`.
- `\label{prop:bounds-theta-weighted-prox-l2}` (Appendix A.2): `l2WeightedTheta_lower_pos`,
  `le_l2WeightedTheta`, `l2WeightedTheta_le`, `bounds_l2WeightedTheta`.
- `\label{alg:newton-raphson-l2}` (Appendix C.2): `l2NewtonResidual`, `l2NewtonDeriv`,
  `hasDerivAt_l2NewtonResidual`, `l2NewtonDeriv_neg`, `l2NewtonResidual_ge_tangent`,
  `convexOn_l2NewtonResidual`, `newtonStepL2`, `newtonIterL2`, `newtonIterL2_mono`,
  `newtonIterL2_le_l2WeightedTheta`, `tendsto_newtonIterL2`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2102_03869

/-! ### Private Helpers -/

section Helpers

private lemma norm_diagMulVec_sq {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ‖diagMulVec d x‖ ^ 2 = ∑ i, (d i * x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

private lemma inner_eq_inner_diagMulVec {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, d i ≠ 0)
    (z x : EuclideanSpace ℝ ι) :
    inner ℝ z x = inner ℝ (diagMulVec d z) (diagMulVec (fun i ↦ (d i)⁻¹) x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, diagMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc x i * z i = (d i * (d i)⁻¹) * (x i * z i) := by rw [mul_inv_cancel₀ (hd i), one_mul]
    _ = (d i)⁻¹ * x i * (d i * z i) := by ring

private lemma eq_singleton_of_quad_gap {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {zStar : EuclideanSpace ℝ ι} (hgap : ∀ z, (1 / 2) * ‖z - zStar‖ ^ 2 ≤ f z - f zStar) :
    {z | IsMinOn f Set.univ z} = {zStar} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_iff, Set.mem_univ, forall_true_left]
  refine ⟨fun hz ↦ ?_, fun hzeq y ↦ hzeq ▸ by linarith [hgap y, sq_nonneg ‖y - zStar‖]⟩
  have hle : (1 / 2) * ‖z - zStar‖ ^ 2 ≤ 0 := by linarith [hgap z, hz zStar]
  have hnorm : ‖z - zStar‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma exists_nonzero_coord_of_norm_diagMulVec_pos {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hpos : 0 < ‖diagMulVec d x‖) : ∃ i₀ : ι, d i₀ * x i₀ ≠ 0 := by
  by_contra! hzero
  have hx0 : diagMulVec d x = 0 := by ext i; simp [hzero i]
  exact hpos.ne' (by simp [hx0])

private lemma norm_groupRestrict_le {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Finset ι)
    (x : EuclideanSpace ℝ ι) : ‖groupRestrict g x‖ ≤ ‖x‖ := by
  have hsq : ‖groupRestrict g x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_groupRestrict_sq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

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

private lemma continuousAt_finset_sum' {X α : Type*} [TopologicalSpace X] {x : X}
    (t : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ t, ContinuousAt (f a) x) :
    ContinuousAt (fun y ↦ ∑ a ∈ t, f a y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t ha ih =>
    convert (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
    ext y; simp [Finset.sum_insert ha]

end Helpers

/-! ### Unweighted $\ell_2$ Proximal Operator -/

section UnweightedL2

/-- Closed-form expression `max 0 (1 - α * λ / ‖x‖) • x` for the unweighted proximal operator of
`z ↦ λ * ‖z‖`. -/
noncomputable def unweightedL2ProxFormula {ι : Type*} [Fintype ι] (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  max 0 (1 - α * lam / ‖x‖) • x

/-- Definitional unfolding of `unweightedL2ProxFormula`. -/
lemma unweightedL2ProxFormula_def {ι : Type*} [Fintype ι] (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    unweightedL2ProxFormula α lam x = max 0 (1 - α * lam / ‖x‖) • x := rfl

/-- Coordinate evaluation of `unweightedL2ProxFormula`. -/
@[simp, grind =] lemma unweightedL2ProxFormula_apply {ι : Type*} [Fintype ι] (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    unweightedL2ProxFormula α lam x i = max 0 (1 - α * lam / ‖x‖) * x i := rfl

/-- The unweighted proximal minimizer set of `z ↦ λ * ‖z‖` is the singleton
`{unweightedL2ProxFormula α lam x}` when `0 < α` and `0 ≤ λ`. -/
theorem proxSet_l2_eq_singleton {ι : Type*} [Fintype ι] {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ ι) :
    proxSet α (fun z ↦ lam * ‖z‖) x = {unweightedL2ProxFormula α lam x} := by
  rw [proxSet_def]
  by_cases hx : α * lam < ‖x‖
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (mul_nonneg hα.le hlam) hx
    let c : ℝ := 1 - α * lam / ‖x‖
    have hc : 0 < c := sub_pos.mpr ((div_lt_one hx_pos).mpr hx)
    have hform : unweightedL2ProxFormula α lam x = c • x := by
      rw [unweightedL2ProxFormula_def, max_eq_right hc.le]
    rw [hform]
    refine eq_singleton_of_quad_gap fun z ↦ ?_
    have hzStar_norm : ‖c • x‖ = c * ‖x‖ := norm_smul_of_nonneg hc.le x
    have hzStar_sub : c • x - x = (-(α * lam / ‖x‖)) • x := by
      calc c • x - x = c • x - (1 : ℝ) • x := by rw [one_smul]
        _ = (c - 1) • x := (sub_smul c 1 x).symm
        _ = (-(α * lam / ‖x‖)) • x := by congr 1; simp only [c]; ring
    have hnorm_sq : ‖z - x‖ ^ 2 =
        ‖z - c • x‖ ^ 2 + 2 * inner ℝ (z - c • x) (c • x - x) + ‖c • x - x‖ ^ 2 := by
      rw [← sub_add_sub_cancel z (c • x) x, norm_add_sq_real]
    have hinner : inner ℝ (z - c • x) (c • x - x) =
        -(α * lam / ‖x‖) * inner ℝ z x + α * lam * ‖c • x‖ := by
      rw [hzStar_sub, inner_smul_right, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hzStar_norm]
      simp only [c]; field_simp [hx_pos.ne']; ring
    have hcs : inner ℝ z x ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
    have hgap_nonneg : 0 ≤ (α * lam / ‖x‖) * (‖z‖ * ‖x‖ - inner ℝ z x) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    rw [proxObj_def, proxObj_def, hnorm_sq, hinner]
    have halg : (1 / 2) * (‖z - c • x‖ ^ 2 + 2 * (-(α * lam / ‖x‖) * inner ℝ z x +
          α * lam * ‖c • x‖) + ‖c • x - x‖ ^ 2) + α * (lam * ‖z‖) -
        ((1 / 2) * ‖c • x - x‖ ^ 2 + α * (lam * ‖c • x‖)) =
        (1 / 2) * ‖z - c • x‖ ^ 2 + (α * lam / ‖x‖) * (‖z‖ * ‖x‖ - inner ℝ z x) := by
      field_simp [hx_pos.ne']; ring
    linarith
  · push Not at hx
    have hform : unweightedL2ProxFormula α lam x = 0 := by
      rw [unweightedL2ProxFormula_def]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hle : 1 - α * lam / ‖x‖ ≤ 0 := sub_nonpos.mpr ((one_le_div hx_pos).mpr hx)
        rw [max_eq_left hle, zero_smul]
    rw [hform]
    refine eq_singleton_of_quad_gap fun z ↦ ?_
    rw [sub_zero, proxObj_def, proxObj_def, norm_sub_sq_real]
    simp only [zero_sub, norm_neg, norm_zero, mul_zero, add_zero]
    have hcs : inner ℝ z x ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
    have hbound : ‖z‖ * ‖x‖ ≤ α * (lam * ‖z‖) := by nlinarith [norm_nonneg z]
    linarith

/-- Closed-form expression for the unweighted proximal operator of `z ↦ λ * ‖z‖` when `0 < α` and
`0 ≤ λ`. -/
theorem prox_l2_eq {ι : Type*} [Fintype ι] {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ ι) :
    prox α (fun z ↦ lam * ‖z‖) x = unweightedL2ProxFormula α lam x :=
  prox_eq_of_eq_singleton (proxSet_l2_eq_singleton hα hlam x)

end UnweightedL2

/-! ### Proximal Operator of the Diagonally Composed $\ell_2$ Norm -/

section ComposedL2

/-- Secular function `θ ↦ ∑ i, (d i * x i / (θ + α * λ * d i ^ 2)) ^ 2` characterizing the
proximal operator of `z ↦ λ * ‖diagMulVec d z‖`. -/
noncomputable def l2UnweightedSecular {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  ∑ i, (d i * x i / (θ + α * lam * d i ^ 2)) ^ 2

/-- Definitional unfolding of `l2UnweightedSecular`. -/
lemma l2UnweightedSecular_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2UnweightedSecular d α lam x θ = ∑ i, (d i * x i / (θ + α * lam * d i ^ 2)) ^ 2 := rfl

/-- Evaluation formula for `l2UnweightedSecular`. -/
@[simp, grind =] lemma l2UnweightedSecular_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2UnweightedSecular d α lam x θ = ∑ i, (d i * x i / (θ + α * lam * d i ^ 2)) ^ 2 := rfl

private lemma strictAntiOn_l2UnweightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    StrictAntiOn (l2UnweightedSecular d α lam x) (Set.Ioi 0) := by
  have hN_pos : 0 < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ :=
    lt_of_le_of_lt (mul_nonneg hα.le hlam) hx
  obtain ⟨i₀, hi₀⟩ := exists_nonzero_coord_of_norm_diagMulVec_pos hN_pos
  have hx₀ : x i₀ ≠ 0 := right_ne_zero_of_mul hi₀
  have hdx₀ : d i₀ * x i₀ ≠ 0 := mul_ne_zero (hd i₀).ne' hx₀
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hθ₁_pos : 0 < θ₁ := hθ₁
  simp only [l2UnweightedSecular_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hu₁ : 0 < θ₁ + α * lam * d i ^ 2 := by positivity
    have hu₁₂ : θ₁ + α * lam * d i ^ 2 < θ₂ + α * lam * d i ^ 2 := by linarith
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hu₁)
      (sq_le_sq.mpr (by rw [abs_of_pos hu₁, abs_of_pos (hu₁.trans hu₁₂)]; exact hu₁₂.le))
  · have hu₁ : 0 < θ₁ + α * lam * d i₀ ^ 2 := by positivity
    have hu₁₂ : θ₁ + α * lam * d i₀ ^ 2 < θ₂ + α * lam * d i₀ ^ 2 := by linarith
    rw [div_pow, div_pow]
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hdx₀) (sq_pos_of_pos hu₁)
      (sq_lt_sq.mpr (by rw [abs_of_pos hu₁, abs_of_pos (hu₁.trans hu₁₂)]; exact hu₁₂))

/-- Existence and uniqueness of a positive root `θ > 0` to `l2UnweightedSecular d α lam x θ = 1`
when `0 < α`, `0 ≤ λ`, `∀ i, 0 < d i`, and `α * λ < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖`. -/
theorem existsUnique_l2UnweightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    ∃! θ : ℝ, 0 < θ ∧ l2UnweightedSecular d α lam x θ = 1 := by
  let N : ℝ := ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖
  have hN_pos : 0 < N := lt_of_le_of_lt (mul_nonneg hα.le hlam) hx
  obtain ⟨i₀, _⟩ := exists_nonzero_coord_of_norm_diagMulVec_pos hN_pos
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let d_min : ℝ := Finset.univ.inf' hne d
  have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hd i
  have hd_min_le : ∀ i, d_min ≤ d i := fun i ↦ Finset.inf'_le d (Finset.mem_univ i)
  let a : ℝ := d_min ^ 2 * (N - α * lam)
  let b : ℝ := a + ‖diagMulVec d x‖ + 1
  have ha_pos : 0 < a := mul_pos (sq_pos_of_pos hd_min_pos) (sub_pos.mpr hx)
  have hab : a ≤ b := by linarith [norm_nonneg (diagMulVec d x)]
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hGa : 1 ≤ l2UnweightedSecular d α lam x a := by
    have hsum_N : ∑ i, ((d i)⁻¹ * x i / N) ^ 2 = 1 := by
      simp_rw [div_pow, ← Finset.sum_div, ← norm_diagMulVec_sq (fun i ↦ (d i)⁻¹) x]
      exact div_self (sq_pos_of_pos hN_pos).ne'
    rw [← hsum_N, l2UnweightedSecular_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi_pos : 0 < d i := hd i
    have hdenom_eq : a / d i ^ 2 + α * lam ≤ N := by
      have ha_div : a / d i ^ 2 ≤ a / d_min ^ 2 :=
        div_le_div_of_nonneg_left ha_pos.le (sq_pos_of_pos hd_min_pos)
          (sq_le_sq.mpr (by rw [abs_of_pos hd_min_pos, abs_of_pos hdi_pos]; exact hd_min_le i))
      have ha_min : a / d_min ^ 2 + α * lam = N := by
        simp only [a]; field_simp [hd_min_pos.ne']; ring
      linarith
    have hdenom_pos : 0 < a / d i ^ 2 + α * lam := by positivity
    have hrew : d i * x i / (a + α * lam * d i ^ 2) = (d i)⁻¹ * x i / (a / d i ^ 2 + α * lam) := by
      field_simp [hdi_pos.ne']
    rw [hrew, div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hdenom_pos)
      (sq_le_sq.mpr (by rw [abs_of_pos hdenom_pos, abs_of_pos hN_pos]; exact hdenom_eq))
  have hGb : l2UnweightedSecular d α lam x b ≤ 1 := by
    rw [l2UnweightedSecular_apply]
    have hle : ∑ i, (d i * x i / (b + α * lam * d i ^ 2)) ^ 2 ≤ ∑ i, (d i * x i / b) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hden : b ≤ b + α * lam * d i ^ 2 := le_add_of_nonneg_right (by positivity)
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb_pos)
        (sq_le_sq.mpr (by rw [abs_of_pos hb_pos, abs_of_pos (hb_pos.trans_le hden)]; exact hden))
    have hsum_b : ∑ i, (d i * x i / b) ^ 2 ≤ 1 := by
      simp_rw [div_pow, ← Finset.sum_div, ← norm_diagMulVec_sq d x]
      refine (div_le_one (sq_pos_of_pos hb_pos)).mpr ?_
      have hMb : ‖diagMulVec d x‖ ≤ b := by linarith
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hb_pos]; exact hMb)
    exact hle.trans hsum_b
  have hcont : ContinuousOn (l2UnweightedSecular d α lam x) (Set.Icc a b) := by
    refine continuousOn_finset_sum' Finset.univ fun i _ ↦ ContinuousOn.pow ?_ 2
    refine ContinuousOn.div continuousOn_const
      (continuousOn_id.add continuousOn_const) fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := lt_of_lt_of_le ha_pos hθ.1
    exact (by positivity : 0 < θ + α * lam * d i ^ 2).ne'
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc' hab hcont ⟨hGb, hGa⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le ha_pos hθ_mem.1
  have hanti := strictAntiOn_l2UnweightedSecular hα hlam hd hx
  refine ⟨θ, ⟨hθ_pos, hθ_eq⟩, fun θ' ⟨hθ'_pos, hθ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy θ' θ with hlt | rfl | hgt
  · exact absurd (hθ'_eq.trans hθ_eq.symm) (hanti hθ'_pos hθ_pos hlt).ne'
  · rfl
  · exact absurd (hθ_eq.trans hθ'_eq.symm) (hanti hθ_pos hθ'_pos hgt).ne'

/-- Unique positive solution `θ⋆ > 0` to `l2UnweightedSecular d α lam x θ = 1` in the active
regime `α * λ < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖` (and `0` otherwise). -/
noncomputable def l2UnweightedTheta {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if h : 0 < α ∧ 0 ≤ lam ∧ (∀ i, 0 < d i) ∧
      α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
    (existsUnique_l2UnweightedSecular h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

/-- Definitional unfolding of `l2UnweightedTheta`. -/
lemma l2UnweightedTheta_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    l2UnweightedTheta d α lam x =
      (by classical
        exact if h : 0 < α ∧ 0 ≤ lam ∧ (∀ i, 0 < d i) ∧
            α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
          (existsUnique_l2UnweightedSecular h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
        else 0) := rfl

/-- Specification of `l2UnweightedTheta`: positivity and secular equation satisfaction. -/
lemma l2UnweightedTheta_spec {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    0 < l2UnweightedTheta d α lam x ∧
      l2UnweightedSecular d α lam x (l2UnweightedTheta d α lam x) = 1 := by
  classical
  rw [l2UnweightedTheta_def, dite_eq_left ⟨hα, hlam, hd, hx⟩]
  exact (existsUnique_l2UnweightedSecular hα hlam hd hx).exists.choose_spec

/-- Positivity of `l2UnweightedTheta` in the active regime. -/
lemma l2UnweightedTheta_pos {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    0 < l2UnweightedTheta d α lam x :=
  (l2UnweightedTheta_spec hα hlam hd hx).1

/-- Secular equation satisfied by `l2UnweightedTheta` in the active regime. -/
lemma l2UnweightedSecular_l2UnweightedTheta {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    l2UnweightedSecular d α lam x (l2UnweightedTheta d α lam x) = 1 :=
  (l2UnweightedTheta_spec hα hlam hd hx).2

/-- Uniqueness characterization of `l2UnweightedTheta`: any positive solution to the secular
equation equals `l2UnweightedTheta`. -/
lemma l2UnweightedTheta_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam θ : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) (hθ : 0 < θ)
    (hsec : l2UnweightedSecular d α lam x θ = 1) :
    l2UnweightedTheta d α lam x = θ :=
  (existsUnique_l2UnweightedSecular hα hlam hd hx).unique
    (l2UnweightedTheta_spec hα hlam hd hx) ⟨hθ, hsec⟩

/-- Implicit formula for the unweighted proximal operator of `z ↦ λ * ‖diagMulVec d z‖`. -/
noncomputable def l2UnweightedFormula {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
    WithLp.toLp 2 (fun i ↦
      l2UnweightedTheta d α lam x * x i / (l2UnweightedTheta d α lam x + α * lam * d i ^ 2))
  else 0

/-- Definitional unfolding of `l2UnweightedFormula`. -/
lemma l2UnweightedFormula_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    l2UnweightedFormula d α lam x =
      if α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
        WithLp.toLp 2 (fun i ↦
          l2UnweightedTheta d α lam x * x i / (l2UnweightedTheta d α lam x + α * lam * d i ^ 2))
      else 0 := rfl

/-- Coordinate evaluation of `l2UnweightedFormula`. -/
@[simp, grind =] lemma l2UnweightedFormula_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    l2UnweightedFormula d α lam x i =
      if α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ then
        l2UnweightedTheta d α lam x * x i / (l2UnweightedTheta d α lam x + α * lam * d i ^ 2)
      else 0 := by
  rw [l2UnweightedFormula_def]; split_ifs <;> rfl

/-- Evaluation of `l2UnweightedFormula` in the active regime. -/
lemma l2UnweightedFormula_of_lt {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖) :
    l2UnweightedFormula d α lam x =
      WithLp.toLp 2 (fun i ↦
        l2UnweightedTheta d α lam x * x i / (l2UnweightedTheta d α lam x + α * lam * d i ^ 2)) := by
  rw [l2UnweightedFormula_def]; split_ifs; rfl

/-- Evaluation of `l2UnweightedFormula` in the zero-thresholded regime. -/
lemma l2UnweightedFormula_of_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ ≤ α * lam) :
    l2UnweightedFormula d α lam x = 0 := by
  rw [l2UnweightedFormula_def, ite_eq_right (not_lt.mpr hx)]

/-- The proximal minimizer set of `z ↦ λ * ‖diagMulVec d z‖` is the singleton
`{l2UnweightedFormula d α lam x}` when `0 < α`, `0 ≤ λ`, and `∀ i, 0 < d i`. -/
theorem proxSet_l2_comp_diag_eq_singleton {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    proxSet α (fun z ↦ lam * ‖diagMulVec d z‖) x = {l2UnweightedFormula d α lam x} := by
  rw [proxSet_def]
  by_cases hx : α * lam < ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖
  · let θ : ℝ := l2UnweightedTheta d α lam x
    obtain ⟨hθ_pos, hθ_sec⟩ := l2UnweightedTheta_spec hα hlam hd hx
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    let zStar : EuclideanSpace ℝ ι := l2UnweightedFormula d α lam x
    have hzStar_i : ∀ i, zStar i = θ * x i / (θ + α * lam * d i ^ 2) := fun i ↦ by
      simp [zStar, θ, hx]
    have hzStar_norm : ‖diagMulVec d zStar‖ = θ := by
      have hsq : ‖diagMulVec d zStar‖ ^ 2 = θ ^ 2 := by
        rw [norm_diagMulVec_sq]
        have hsum : ∑ i, (d i * zStar i) ^ 2 =
            θ ^ 2 * l2UnweightedSecular d α lam x θ := by
          rw [l2UnweightedSecular_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hzStar_i i]; ring
        rw [hsum, hθ_sec, mul_one]
      exact sq_eq_sq₀ (norm_nonneg _) hθ_pos.le |>.mp hsq
    refine eq_singleton_of_quad_gap fun z ↦ ?_
    have hnorm_sq : ‖z - x‖ ^ 2 =
        ‖z - zStar‖ ^ 2 + 2 * inner ℝ (z - zStar) (zStar - x) + ‖zStar - x‖ ^ 2 := by
      rw [← sub_add_sub_cancel z zStar x, norm_add_sq_real]
    have hinner : inner ℝ (z - zStar) (zStar - x) =
        -(α * lam / θ) * inner ℝ (diagMulVec d z) (diagMulVec d zStar) + α * lam * θ := by
      have hsub_inner : -(α * lam / θ) * inner ℝ (diagMulVec d z) (diagMulVec d zStar) +
          α * lam * θ = -(α * lam / θ) *
          (inner ℝ (diagMulVec d z) (diagMulVec d zStar) - ‖diagMulVec d zStar‖ ^ 2) := by
        rw [hzStar_norm]; field_simp [hθ_ne]; ring
      rw [hsub_inner, ← real_inner_self_eq_norm_sq, ← inner_sub_left,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, PiLp.sub_apply, diagMulVec_apply, hzStar_i]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hden : θ + α * lam * d i ^ 2 ≠ 0 := (by positivity : 0 < θ + α * lam * d i ^ 2).ne'
      field_simp [hθ_ne, hden]; ring
    have hcs : inner ℝ (diagMulVec d z) (diagMulVec d zStar) ≤
        ‖diagMulVec d z‖ * ‖diagMulVec d zStar‖ :=
      real_inner_le_norm (diagMulVec d z) (diagMulVec d zStar)
    have hgap_nonneg : 0 ≤ (α * lam / θ) *
        (‖diagMulVec d z‖ * ‖diagMulVec d zStar‖ -
          inner ℝ (diagMulVec d z) (diagMulVec d zStar)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    rw [hzStar_norm] at hgap_nonneg
    dsimp only [zStar] at hnorm_sq hinner hgap_nonneg ⊢
    rw [proxObj_def, proxObj_def, hnorm_sq, hinner, hzStar_norm]
    have hc1 : α * lam / θ * θ = α * lam := div_mul_cancel₀ _ hθ_ne
    have hc2 : α * lam / θ * (‖diagMulVec d z‖ * θ) = α * lam * ‖diagMulVec d z‖ := by
      rw [mul_comm ‖diagMulVec d z‖ θ, ← mul_assoc, hc1]
    linarith
  · push Not at hx
    rw [l2UnweightedFormula_of_le hx]
    refine eq_singleton_of_quad_gap fun z ↦ ?_
    rw [sub_zero, proxObj_def, proxObj_def, norm_sub_sq_real]
    simp only [zero_sub, norm_neg, diagMulVec_zero, norm_zero, mul_zero, add_zero]
    have hcs : inner ℝ z x ≤ ‖diagMulVec d z‖ * ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ := by
      rw [inner_eq_inner_diagMulVec (fun i ↦ (hd i).ne') z x]
      exact real_inner_le_norm _ _
    have hbound : ‖diagMulVec d z‖ * ‖diagMulVec (fun i ↦ (d i)⁻¹) x‖ ≤
        α * (lam * ‖diagMulVec d z‖) := by
      nlinarith [norm_nonneg (diagMulVec d z)]
    linarith

/-- Implicit formula for the proximal operator of `z ↦ λ * ‖diagMulVec d z‖` when `0 < α`,
`0 ≤ λ`, and `∀ i, 0 < d i`. -/
theorem prox_l2_comp_diag_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    prox α (fun z ↦ lam * ‖diagMulVec d z‖) x = l2UnweightedFormula d α lam x :=
  prox_eq_of_eq_singleton (proxSet_l2_comp_diag_eq_singleton hα hlam hd x)

end ComposedL2

/-! ### Weighted Proximal Operator of $\ell_2$ and Mixed $\ell_1/\ell_2$ Penalties -/

section WeightedL2

/-- Secular function `θ ↦ ∑ i, (d i * x i / (d i * θ + α * λ)) ^ 2` characterizing the
diagonally weighted proximal operator of the $\ell_2$ norm. -/
noncomputable def l2WeightedSecular {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  ∑ i, (d i * x i / (d i * θ + α * lam)) ^ 2

/-- Definitional unfolding of `l2WeightedSecular`. -/
lemma l2WeightedSecular_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2WeightedSecular d α lam x θ = ∑ i, (d i * x i / (d i * θ + α * lam)) ^ 2 := rfl

/-- Evaluation formula for `l2WeightedSecular`. -/
@[simp, grind =] lemma l2WeightedSecular_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2WeightedSecular d α lam x θ = ∑ i, (d i * x i / (d i * θ + α * lam)) ^ 2 := rfl

private lemma diagMulVec_inv_diagInvSqrt_diagSqrt {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x) = diagMulVec d x := by
  ext i
  simp only [diagMulVec_apply, diagInvSqrt_apply, diagSqrt_apply, inv_inv]
  rw [← mul_assoc, Real.mul_self_sqrt (hd i).le]

private lemma l2UnweightedSecular_diagInvSqrt_eq {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (α lam : ℝ) (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2UnweightedSecular (diagInvSqrt d) α lam (diagMulVec (diagSqrt d) x) θ =
      l2WeightedSecular d α lam x θ := by
  rw [l2UnweightedSecular_apply, l2WeightedSecular_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd i)
  have hdi_ne : d i ≠ 0 := (hd i).ne'
  simp only [diagInvSqrt_apply, diagMulVec_apply, diagSqrt_apply]
  congr 1
  have hnum : (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i) * x i) = x i :=
    inv_mul_cancel_left₀ hsqrt_pos.ne' (x i)
  have hsq : ((Real.sqrt (d i))⁻¹) ^ 2 = (d i)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (hd i).le]
  rw [hnum, hsq]
  field_simp [hdi_ne]

/-- Existence and uniqueness of a positive root `θ > 0` to `l2WeightedSecular d α lam x θ = 1`
when `0 < α`, `0 ≤ λ`, `∀ i, 0 < d i`, and `α * λ < ‖diagMulVec d x‖`. -/
theorem existsUnique_l2WeightedSecular {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) :
    ∃! θ : ℝ, 0 < θ ∧ l2WeightedSecular d α lam x θ = 1 := by
  have hd' : ∀ i, 0 < diagInvSqrt d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hx' : α * lam < ‖diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x)‖ := by
    rwa [diagMulVec_inv_diagInvSqrt_diagSqrt hd x]
  simpa only [l2UnweightedSecular_diagInvSqrt_eq hd α lam x] using
    existsUnique_l2UnweightedSecular hα hlam hd' hx'

/-- Unique positive solution `θ⋆ > 0` to `l2WeightedSecular d α lam x θ = 1` in the active
regime `α * λ < ‖diagMulVec d x‖` (and `0` otherwise). -/
noncomputable def l2WeightedTheta {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if h : 0 < α ∧ 0 ≤ lam ∧ (∀ i, 0 < d i) ∧ α * lam < ‖diagMulVec d x‖ then
    (existsUnique_l2WeightedSecular h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

/-- Definitional unfolding of `l2WeightedTheta`. -/
lemma l2WeightedTheta_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    l2WeightedTheta d α lam x =
      (by classical
        exact if h : 0 < α ∧ 0 ≤ lam ∧ (∀ i, 0 < d i) ∧ α * lam < ‖diagMulVec d x‖ then
          (existsUnique_l2WeightedSecular h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
        else 0) := rfl

/-- Specification of `l2WeightedTheta`: positivity and secular equation satisfaction. -/
lemma l2WeightedTheta_spec {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) :
    0 < l2WeightedTheta d α lam x ∧
      l2WeightedSecular d α lam x (l2WeightedTheta d α lam x) = 1 := by
  classical
  rw [l2WeightedTheta_def, dite_eq_left ⟨hα, hlam, hd, hx⟩]
  exact (existsUnique_l2WeightedSecular hα hlam hd hx).exists.choose_spec

/-- Positivity of `l2WeightedTheta` in the active regime. -/
lemma l2WeightedTheta_pos {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) :
    0 < l2WeightedTheta d α lam x :=
  (l2WeightedTheta_spec hα hlam hd hx).1

/-- Secular equation satisfied by `l2WeightedTheta` in the active regime. -/
lemma l2WeightedSecular_l2WeightedTheta {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) :
    l2WeightedSecular d α lam x (l2WeightedTheta d α lam x) = 1 :=
  (l2WeightedTheta_spec hα hlam hd hx).2

/-- Uniqueness characterization of `l2WeightedTheta`: any positive solution to the secular
equation equals `l2WeightedTheta`. -/
lemma l2WeightedTheta_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam θ : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) (hθ : 0 < θ)
    (hsec : l2WeightedSecular d α lam x θ = 1) :
    l2WeightedTheta d α lam x = θ :=
  (existsUnique_l2WeightedSecular hα hlam hd hx).unique
    (l2WeightedTheta_spec hα hlam hd hx) ⟨hθ, hsec⟩

/-- Implicit formula for the diagonally weighted proximal operator of `z ↦ λ * ‖z‖`. -/
noncomputable def l2WeightedFormula {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if α * lam < ‖diagMulVec d x‖ then
    WithLp.toLp 2 (fun i ↦
      d i * l2WeightedTheta d α lam x * x i / (d i * l2WeightedTheta d α lam x + α * lam))
  else 0

/-- Definitional unfolding of `l2WeightedFormula`. -/
lemma l2WeightedFormula_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    l2WeightedFormula d α lam x =
      if α * lam < ‖diagMulVec d x‖ then
        WithLp.toLp 2 (fun i ↦
          d i * l2WeightedTheta d α lam x * x i / (d i * l2WeightedTheta d α lam x + α * lam))
      else 0 := rfl

/-- Coordinate evaluation of `l2WeightedFormula`. -/
@[simp, grind =] lemma l2WeightedFormula_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    l2WeightedFormula d α lam x i =
      if α * lam < ‖diagMulVec d x‖ then
        d i * l2WeightedTheta d α lam x * x i / (d i * l2WeightedTheta d α lam x + α * lam)
      else 0 := by
  rw [l2WeightedFormula_def]; split_ifs <;> rfl

/-- Evaluation of `l2WeightedFormula` in the active regime. -/
lemma l2WeightedFormula_of_lt {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : α * lam < ‖diagMulVec d x‖) :
    l2WeightedFormula d α lam x =
      WithLp.toLp 2 (fun i ↦
        d i * l2WeightedTheta d α lam x * x i / (d i * l2WeightedTheta d α lam x + α * lam)) := by
  rw [l2WeightedFormula_def]; split_ifs; rfl

/-- Evaluation of `l2WeightedFormula` in the zero-thresholded regime. -/
lemma l2WeightedFormula_of_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : ‖diagMulVec d x‖ ≤ α * lam) :
    l2WeightedFormula d α lam x = 0 := by
  rw [l2WeightedFormula_def, ite_eq_right (not_lt.mpr hx)]

private lemma diagInvSqrt_l2UnweightedFormula_eq {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    diagMulVec (diagInvSqrt d)
        (l2UnweightedFormula (diagInvSqrt d) α lam (diagMulVec (diagSqrt d) x)) =
      l2WeightedFormula d α lam x := by
  have hd' : ∀ i, 0 < diagInvSqrt d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hnorm_eq :
      ‖diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x)‖ =
        ‖diagMulVec d x‖ := by
    rw [diagMulVec_inv_diagInvSqrt_diagSqrt hd x]
  by_cases hx : α * lam < ‖diagMulVec d x‖
  · have hx' : α * lam <
        ‖diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x)‖ := by
      rwa [hnorm_eq]
    obtain ⟨hθ_pos, hθ_sec⟩ := l2WeightedTheta_spec hα hlam hd hx
    have hθ_eq :
        l2UnweightedTheta (diagInvSqrt d) α lam (diagMulVec (diagSqrt d) x) =
          l2WeightedTheta d α lam x :=
      l2UnweightedTheta_eq hα hlam hd' hx' hθ_pos
        ((l2UnweightedSecular_diagInvSqrt_eq hd α lam x _).trans hθ_sec)
    ext i
    rw [diagMulVec_apply, l2UnweightedFormula_apply, l2WeightedFormula_apply,
      ite_eq_left hx', ite_eq_left hx, hθ_eq, diagInvSqrt_apply, diagMulVec_apply, diagSqrt_apply]
    have hsqrt_pos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd i)
    have hdi_ne : d i ≠ 0 := (hd i).ne'
    have hsq : ((Real.sqrt (d i))⁻¹) ^ 2 = (d i)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (hd i).le]
    rw [hsq]
    have hden_ne : l2WeightedTheta d α lam x + α * lam * (d i)⁻¹ ≠ 0 :=
      (add_pos_of_pos_of_nonneg hθ_pos
        (mul_nonneg (mul_nonneg hα.le hlam) (inv_nonneg.mpr (hd i).le))).ne'
    have hden2_ne : d i * l2WeightedTheta d α lam x + α * lam ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos (hd i) hθ_pos) (mul_nonneg hα.le hlam)).ne'
    field_simp [hsqrt_pos.ne', hdi_ne, hden_ne, hden2_ne]
  · have hx' : ¬ (α * lam <
        ‖diagMulVec (fun i ↦ (diagInvSqrt d i)⁻¹) (diagMulVec (diagSqrt d) x)‖) := by
      rwa [hnorm_eq]
    rw [l2UnweightedFormula_of_le (not_lt.mp hx'), diagMulVec_zero,
      l2WeightedFormula_of_le (not_lt.mp hx)]

/-- The diagonally weighted proximal minimizer set of `z ↦ λ * ‖z‖` is the singleton
`{l2WeightedFormula d α lam x}` when `0 < α`, `0 ≤ λ`, and `∀ i, 0 < d i`. -/
theorem diagWeightedProxSet_l2_eq_singleton {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    diagWeightedProxSet d α (fun z ↦ lam * ‖z‖) x = {l2WeightedFormula d α lam x} := by
  have hd' : ∀ i, 0 < diagInvSqrt d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hsing := proxSet_l2_comp_diag_eq_singleton hα hlam hd' (diagMulVec (diagSqrt d) x)
  ext z
  rw [Set.mem_singleton_iff, mem_diagWeightedProxSet_iff,
    isMinOn_diagWeightedProxObj_iff_sqrt hd α (fun w ↦ lam * ‖w‖) x z]
  have hm_iff :
      IsMinOn (proxObj α ((fun w ↦ lam * ‖w‖) ∘ diagMulVec (diagInvSqrt d))
          (diagMulVec (diagSqrt d) x)) Set.univ (diagMulVec (diagSqrt d) z) ↔
        diagMulVec (diagSqrt d) z =
          l2UnweightedFormula (diagInvSqrt d) α lam (diagMulVec (diagSqrt d) x) := by
    have heq : diagMulVec (diagSqrt d) z ∈ proxSet α (fun w ↦ lam * ‖diagMulVec (diagInvSqrt d) w‖)
        (diagMulVec (diagSqrt d) x) ↔
        diagMulVec (diagSqrt d) z =
          l2UnweightedFormula (diagInvSqrt d) α lam (diagMulVec (diagSqrt d) x) := by
      rw [hsing, Set.mem_singleton_iff]
    simpa [mem_proxSet_iff, Function.comp_def] using heq
  rw [hm_iff, ← diagInvSqrt_l2UnweightedFormula_eq hα hlam hd x]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, diagMulVec_diagSqrt_diagInvSqrt hd]⟩
  rw [← diagMulVec_diagInvSqrt_diagSqrt hd z, h]

/-- Implicit characterization of the diagonally weighted proximal operator of `z ↦ λ * ‖z‖`
when `0 < α`, `0 ≤ λ`, and `∀ i, 0 < d i`. -/
theorem diagWeightedProx_l2_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    diagWeightedProx d α (fun z ↦ lam * ‖z‖) x = l2WeightedFormula d α lam x :=
  diagWeightedProx_eq_of_eq_singleton (diagWeightedProxSet_l2_eq_singleton hα hlam hd x)

/-- Matrix-weighted proximal operator of `z ↦ λ * ‖z‖` for a positive diagonal matrix
`Matrix.diagonal d`. -/
theorem weightedProx_diagonal_l2_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α (fun z ↦ lam * ‖z‖) x = l2WeightedFormula d α lam x := by
  rw [weightedProx_diagonal_eq_diagWeightedProx, diagWeightedProx_l2_eq hα hlam hd x]

private lemma groupRestrict_l2WeightedFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α lam : ℝ) (g : Finset ι) (x : EuclideanSpace ℝ ι) :
    groupRestrict g (l2WeightedFormula d α lam (groupRestrict g x)) =
      l2WeightedFormula d α lam (groupRestrict g x) := by
  ext i
  rw [groupRestrict_apply, l2WeightedFormula_apply]
  by_cases hi : i ∈ g <;> simp [hi]

private lemma diagWeightedProxSet_group_l2_eq_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (g : Finset ι) (x : EuclideanSpace ℝ ι) :
    diagWeightedProxSet d α (fun w ↦ lam * ‖groupRestrict g w‖) (groupRestrict g x) =
      {l2WeightedFormula d α lam (groupRestrict g x)} := by
  let x_g := groupRestrict g x
  let z_g := l2WeightedFormula d α lam x_g
  have hsing := diagWeightedProxSet_l2_eq_singleton hα hlam hd x_g
  have h_le : ∀ w,
      diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g w ≤
        diagWeightedProxObj d α (fun u ↦ lam * ‖u‖) x_g w := fun w ↦ by
    rw [diagWeightedProxObj_def, diagWeightedProxObj_def]
    have hnorm : α * (lam * ‖groupRestrict g w‖) ≤ α * (lam * ‖w‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_groupRestrict_le g w) hlam) hα.le
    linarith
  have h_restrict_le : ∀ w,
      diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g (groupRestrict g w) ≤
        diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g w := fun w ↦ by
    rw [diagWeightedProxObj_def, diagWeightedProxObj_def, groupRestrict_idem]
    have hsum : ∑ i, d i * (groupRestrict g w i - x_g i) ^ 2 ≤ ∑ i, d i * (w i - x_g i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ g
      · simp [hi]
      · have hxi : x_g i = 0 := by simp [x_g, hi]
        simp only [groupRestrict_apply, hi, ↓reduceIte, hxi, sub_zero, zero_pow (by decide : 2 ≠ 0),
          mul_zero]
        exact mul_nonneg (hd i).le (sq_nonneg _)
    linarith
  ext w
  rw [Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hweq ↦ ?_⟩
  · have hw_min : IsMinOn (diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g)
        Set.univ w := (mem_diagWeightedProxSet_iff.mp hw)
    have hw_supp : groupRestrict g w = w :=
      groupRestrict_eq_self_of_isMinOn_diagWeightedProxObj hd α
        (fun u ↦ by rw [groupRestrict_idem]) x w hw_min
    have hw_l2 : w ∈ diagWeightedProxSet d α (fun u ↦ lam * ‖u‖) x_g := by
      rw [mem_diagWeightedProxSet_iff, isMinOn_iff]
      intro u _
      have heq_w : diagWeightedProxObj d α (fun u ↦ lam * ‖u‖) x_g w =
          diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g w := by
        rw [diagWeightedProxObj_def, diagWeightedProxObj_def, hw_supp]
      rw [heq_w]
      exact (hw_min (Set.mem_univ u)).trans (h_le u)
    rwa [hsing, Set.mem_singleton_iff] at hw_l2
  · rw [hweq, mem_diagWeightedProxSet_iff, isMinOn_iff]
    intro u _
    have hzg_l2 : IsMinOn (diagWeightedProxObj d α (fun u ↦ lam * ‖u‖) x_g) Set.univ z_g := by
      have hm : z_g ∈ diagWeightedProxSet d α (fun u ↦ lam * ‖u‖) x_g := by
        rw [hsing]; exact Set.mem_singleton _
      exact mem_diagWeightedProxSet_iff.mp hm
    have hzg_supp : groupRestrict g z_g = z_g := groupRestrict_l2WeightedFormula d α lam g x
    have heq_zg : diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g z_g =
        diagWeightedProxObj d α (fun u ↦ lam * ‖u‖) x_g z_g := by
      rw [diagWeightedProxObj_def, diagWeightedProxObj_def, hzg_supp]
    have heq_gu : diagWeightedProxObj d α (fun u ↦ lam * ‖u‖) x_g (groupRestrict g u) =
        diagWeightedProxObj d α (fun u ↦ lam * ‖groupRestrict g u‖) x_g (groupRestrict g u) := by
      rw [diagWeightedProxObj_def, diagWeightedProxObj_def, groupRestrict_idem]
    rw [heq_zg]
    exact (hzg_l2 (Set.mem_univ (groupRestrict g u))).trans
      (heq_gu.le.trans (h_restrict_le u))

/-- Group-separable weighted proximal operator of the mixed $\ell_1/\ell_2$ penalty
`mixedL1L2 G lam` for a pairwise-disjoint collection of groups `G`. -/
theorem diagWeightedProx_mixedL1L2_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) {lam : Finset ι → ℝ}
    (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    diagWeightedProx d α (mixedL1L2 G lam) x =
      (∑ g ∈ G, l2WeightedFormula d α (lam g) (groupRestrict g x)) +
        groupRestrict (G.biUnion id)ᶜ x := by
  have hfun : mixedL1L2 G lam = fun w ↦ ∑ g ∈ G, lam g * ‖groupRestrict g w‖ := by
    ext w; exact mixedL1L2_def G lam w
  rw [hfun]
  exact diagWeightedProx_group_eq hd α hG
    (fun g _ w ↦ by rw [groupRestrict_idem]) x
    (fun g ↦ l2WeightedFormula d α (lam g) (groupRestrict g x))
    (fun g hg ↦ diagWeightedProxSet_group_l2_eq_singleton hd hα (hlam g hg) g x)
    (fun g _ ↦ groupRestrict_l2WeightedFormula d α (lam g) g x)

/-- Specialization of `diagWeightedProx_mixedL1L2_eq` when the disjoint groups cover all
coordinates (`G.biUnion id = Finset.univ`). -/
theorem diagWeightedProx_mixedL1L2_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    diagWeightedProx d α (mixedL1L2 G lam) x =
      ∑ g ∈ G, l2WeightedFormula d α (lam g) (groupRestrict g x) := by
  have hfun : mixedL1L2 G lam = fun w ↦ ∑ g ∈ G, lam g * ‖groupRestrict g w‖ := by
    ext w; exact mixedL1L2_def G lam w
  rw [hfun]
  exact diagWeightedProx_group_eq_sum hd α hG hcover
    (fun g _ w ↦ by rw [groupRestrict_idem]) x
    (fun g ↦ l2WeightedFormula d α (lam g) (groupRestrict g x))
    (fun g hg ↦ diagWeightedProxSet_group_l2_eq_singleton hd hα (hlam g hg) g x)
    (fun g _ ↦ groupRestrict_l2WeightedFormula d α (lam g) g x)

/-- Matrix-weighted proximal operator of `mixedL1L2 G lam` for a positive diagonal matrix
`Matrix.diagonal d`. -/
theorem weightedProx_diagonal_mixedL1L2_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) {lam : Finset ι → ℝ}
    (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α (mixedL1L2 G lam) x =
      (∑ g ∈ G, l2WeightedFormula d α (lam g) (groupRestrict g x)) +
        groupRestrict (G.biUnion id)ᶜ x := by
  rw [weightedProx_diagonal_eq_diagWeightedProx,
    diagWeightedProx_mixedL1L2_eq hd hα hG hlam x]

/-- Specialization of `weightedProx_diagonal_mixedL1L2_eq` when the disjoint groups cover all
coordinates (`G.biUnion id = Finset.univ`). -/
theorem weightedProx_diagonal_mixedL1L2_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α (mixedL1L2 G lam) x =
      ∑ g ∈ G, l2WeightedFormula d α (lam g) (groupRestrict g x) := by
  rw [weightedProx_diagonal_eq_diagWeightedProx,
    diagWeightedProx_mixedL1L2_eq_sum hd hα hG hcover hlam x]

end WeightedL2

/-! ### Approximation Error and Bounds on $\theta^\star$ -/

section ApproximationAndBounds

/-- Approximate diagonally weighted proximal operator of `z ↦ λ * ‖z‖` obtained by replacing
`l2WeightedTheta d α lam x` with an estimate `θ_tilde`. -/
noncomputable def l2WeightedApproxFormula {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam θ_tilde : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if α * lam < ‖diagMulVec d x‖ then
    WithLp.toLp 2 (fun i ↦ d i * θ_tilde * x i / (d i * θ_tilde + α * lam))
  else 0

/-- Definitional unfolding of `l2WeightedApproxFormula`. -/
lemma l2WeightedApproxFormula_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam θ_tilde : ℝ)
    (x : EuclideanSpace ℝ ι) :
    l2WeightedApproxFormula d α lam θ_tilde x =
      if α * lam < ‖diagMulVec d x‖ then
        WithLp.toLp 2 (fun i ↦ d i * θ_tilde * x i / (d i * θ_tilde + α * lam))
      else 0 := rfl

/-- Coordinate evaluation of `l2WeightedApproxFormula`. -/
@[simp, grind =] lemma l2WeightedApproxFormula_apply {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (α lam θ_tilde : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    l2WeightedApproxFormula d α lam θ_tilde x i =
      if α * lam < ‖diagMulVec d x‖ then
        d i * θ_tilde * x i / (d i * θ_tilde + α * lam)
      else 0 := by
  rw [l2WeightedApproxFormula_def]; split_ifs <;> rfl

/-- Approximation error bound: if `0 < θ_tilde` and `|θ_tilde - θ⋆| ≤ ε` in the active regime
`α * λ < ‖diagMulVec d x‖`, then the Euclidean distance between
`l2WeightedApproxFormula d α lam θ_tilde x` and the exact weighted proximal operator
`diagWeightedProx d α (fun z ↦ lam * ‖z‖) x` is at most `ε` for all `x`. -/
theorem norm_l2WeightedApproxFormula_sub_diagWeightedProx_le {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {α lam ε θ_tilde : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hε : 0 < ε) (x : EuclideanSpace ℝ ι)
    (hθ_tilde : α * lam < ‖diagMulVec d x‖ → 0 < θ_tilde)
    (hθ_err : α * lam < ‖diagMulVec d x‖ → |θ_tilde - l2WeightedTheta d α lam x| ≤ ε) :
    ‖l2WeightedApproxFormula d α lam θ_tilde x -
        diagWeightedProx d α (fun z ↦ lam * ‖z‖) x‖ ≤ ε := by
  rw [diagWeightedProx_l2_eq hα hlam hd x]
  by_cases hx : α * lam < ‖diagMulVec d x‖
  · have hθ_tilde' : 0 < θ_tilde := hθ_tilde hx
    have hθ_err' : |θ_tilde - l2WeightedTheta d α lam x| ≤ ε := hθ_err hx
    obtain ⟨hθ_pos, hθ_sec⟩ := l2WeightedTheta_spec hα hlam hd hx
    let θ := l2WeightedTheta d α lam x
    have hsq :
        ‖l2WeightedApproxFormula d α lam θ_tilde x - l2WeightedFormula d α lam x‖ ^ 2 ≤
          ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord :
          ∑ i, (l2WeightedApproxFormula d α lam θ_tilde x i - l2WeightedFormula d α lam x i) ^ 2 ≤
            ∑ i, (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [l2WeightedApproxFormula_apply, l2WeightedFormula_apply,
          ite_eq_left hx, ite_eq_left hx]
        change (d i * θ_tilde * x i / (d i * θ_tilde + α * lam) -
            d i * θ * x i / (d i * θ + α * lam)) ^ 2 ≤
          (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2
        have hdi : 0 < d i := hd i
        have hden1 : 0 < d i * θ_tilde + α * lam :=
          add_pos_of_pos_of_nonneg (mul_pos hdi hθ_tilde') (mul_nonneg hα.le hlam)
        have hden2 : 0 < d i * θ + α * lam :=
          add_pos_of_pos_of_nonneg (mul_pos hdi hθ_pos) (mul_nonneg hα.le hlam)
        have hdiff :
            d i * θ_tilde * x i / (d i * θ_tilde + α * lam) -
              d i * θ * x i / (d i * θ + α * lam) =
            (θ_tilde - θ) * (α * lam / (d i * θ_tilde + α * lam)) *
              (d i * x i / (d i * θ + α * lam)) := by
          field_simp [hden1.ne', hden2.ne']; ring
        have hfrac_le : (α * lam / (d i * θ_tilde + α * lam)) ^ 2 ≤ 1 := by
          have h1 : 0 ≤ α * lam / (d i * θ_tilde + α * lam) := by positivity
          have h2 : α * lam / (d i * θ_tilde + α * lam) ≤ 1 :=
            (div_le_one hden1).mpr (by linarith [mul_pos hdi hθ_tilde'])
          nlinarith
        rw [hdiff, mul_pow, mul_pow]
        have hnonneg : 0 ≤ (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        calc (θ_tilde - θ) ^ 2 * (α * lam / (d i * θ_tilde + α * lam)) ^ 2 *
              (d i * x i / (d i * θ + α * lam)) ^ 2
            = (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2 *
                (α * lam / (d i * θ_tilde + α * lam)) ^ 2 := by ring
          _ ≤ (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hfrac_le hnonneg
          _ = (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2 := mul_one _
      calc ∑ i, (l2WeightedApproxFormula d α lam θ_tilde x i -
              l2WeightedFormula d α lam x i) ^ 2
          ≤ ∑ i, (θ_tilde - θ) ^ 2 * (d i * x i / (d i * θ + α * lam)) ^ 2 := hcoord
        _ = (θ_tilde - θ) ^ 2 * l2WeightedSecular d α lam x θ := by
            rw [l2WeightedSecular_apply, Finset.mul_sum]
        _ = (θ_tilde - θ) ^ 2 := by rw [hθ_sec, mul_one]
        _ ≤ ε ^ 2 := by
            have habs : |θ_tilde - θ| ≤ ε := hθ_err'
            exact sq_le_sq.mpr (by rwa [abs_of_pos hε])
    exact (abs_le_of_sq_le_sq' hsq hε.le).2
  · rw [l2WeightedApproxFormula_def, ite_eq_right hx,
      l2WeightedFormula_of_le (not_lt.mp hx), sub_zero, norm_zero]
    exact hε.le

/-- Positivity of the analytical lower bound `(‖diagMulVec d x‖ - α * λ) / d_max` in the
active regime. -/
theorem l2WeightedTheta_lower_pos {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ}
    {α lam d_min d_max : ℝ} {x : EuclideanSpace ℝ ι} (hd_min : 0 < d_min)
    (hle_min : ∀ i, d_min ≤ d i) (hle_max : ∀ i, d i ≤ d_max)
    (hx : α * lam < ‖diagMulVec d x‖) :
    0 < (‖diagMulVec d x‖ - α * lam) / d_max := by
  let i₀ : ι := Classical.arbitrary ι
  have hd_max_pos : 0 < d_max := lt_of_lt_of_le hd_min ((hle_min i₀).trans (hle_max i₀))
  exact div_pos (sub_pos.mpr hx) hd_max_pos

/-- Lower bound `(‖diagMulVec d x‖ - α * λ) / d_max ≤ l2WeightedTheta d α lam x` when
`d i ≤ d_max` for all `i`. -/
theorem le_l2WeightedTheta {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ}
    {α lam d_min d_max : ℝ} {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hd_min : 0 < d_min) (hle_min : ∀ i, d_min ≤ d i) (hle_max : ∀ i, d i ≤ d_max)
    (hx : α * lam < ‖diagMulVec d x‖) :
    (‖diagMulVec d x‖ - α * lam) / d_max ≤ l2WeightedTheta d α lam x := by
  let i₀ : ι := Classical.arbitrary ι
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hd_min (hle_min i)
  have hd_max_pos : 0 < d_max := lt_of_lt_of_le (hd_pos i₀) (hle_max i₀)
  obtain ⟨hθ_pos, hθ_sec⟩ := l2WeightedTheta_spec hα hlam hd_pos hx
  let θ := l2WeightedTheta d α lam x
  have hden_max : 0 < d_max * θ + α * lam :=
    add_pos_of_pos_of_nonneg (mul_pos hd_max_pos hθ_pos) (mul_nonneg hα.le hlam)
  have hsum : ‖diagMulVec d x‖ ^ 2 / (d_max * θ + α * lam) ^ 2 ≤ 1 := by
    rw [norm_diagMulVec_sq, Finset.sum_div, ← hθ_sec, l2WeightedSecular_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hden_i : 0 < d i * θ + α * lam :=
      add_pos_of_pos_of_nonneg (mul_pos (hd_pos i) hθ_pos) (mul_nonneg hα.le hlam)
    have hle : d i * θ + α * lam ≤ d_max * θ + α * lam := by nlinarith [hle_max i]
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_i)
      (sq_le_sq.mpr (by rw [abs_of_pos hden_i, abs_of_pos hden_max]; exact hle))
  have hnorm_le : ‖diagMulVec d x‖ ≤ d_max * θ + α * lam := by
    have hsq := (div_le_one (sq_pos_of_pos hden_max)).mp hsum
    exact (abs_le_of_sq_le_sq' hsq hden_max.le).2
  exact (div_le_iff₀ hd_max_pos).mpr (by linarith)

/-- Upper bound `l2WeightedTheta d α lam x ≤ (‖diagMulVec d x‖ - α * λ) / d_min` when
`0 < d_min ≤ d i` for all `i`. -/
theorem l2WeightedTheta_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam d_min : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd_min : 0 < d_min)
    (hle_min : ∀ i, d_min ≤ d i) (hx : α * lam < ‖diagMulVec d x‖) :
    l2WeightedTheta d α lam x ≤ (‖diagMulVec d x‖ - α * lam) / d_min := by
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hd_min (hle_min i)
  obtain ⟨hθ_pos, hθ_sec⟩ := l2WeightedTheta_spec hα hlam hd_pos hx
  let θ := l2WeightedTheta d α lam x
  have hden_min : 0 < d_min * θ + α * lam :=
    add_pos_of_pos_of_nonneg (mul_pos hd_min hθ_pos) (mul_nonneg hα.le hlam)
  have hsum : 1 ≤ ‖diagMulVec d x‖ ^ 2 / (d_min * θ + α * lam) ^ 2 := by
    rw [norm_diagMulVec_sq, Finset.sum_div, ← hθ_sec, l2WeightedSecular_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hden_i : 0 < d i * θ + α * lam :=
      add_pos_of_pos_of_nonneg (mul_pos (hd_pos i) hθ_pos) (mul_nonneg hα.le hlam)
    have hle : d_min * θ + α * lam ≤ d i * θ + α * lam := by nlinarith [hle_min i]
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_min)
      (sq_le_sq.mpr (by rw [abs_of_pos hden_min, abs_of_pos hden_i]; exact hle))
  have hle_norm : d_min * θ + α * lam ≤ ‖diagMulVec d x‖ := by
    have hsq := (one_le_div (sq_pos_of_pos hden_min)).mp hsum
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  exact (le_div_iff₀ hd_min).mpr (by linarith)

/-- Combined two-sided analytical bounds on `l2WeightedTheta d α lam x`. -/
theorem bounds_l2WeightedTheta {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ}
    {α lam d_min d_max : ℝ} {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hd_min : 0 < d_min) (hle_min : ∀ i, d_min ≤ d i) (hle_max : ∀ i, d i ≤ d_max)
    (hx : α * lam < ‖diagMulVec d x‖) :
    0 < (‖diagMulVec d x‖ - α * lam) / d_max ∧
      (‖diagMulVec d x‖ - α * lam) / d_max ≤ l2WeightedTheta d α lam x ∧
      l2WeightedTheta d α lam x ≤ (‖diagMulVec d x‖ - α * lam) / d_min :=
  ⟨l2WeightedTheta_lower_pos hd_min hle_min hle_max hx,
    le_l2WeightedTheta hα hlam hd_min hle_min hle_max hx,
    l2WeightedTheta_le hα hlam hd_min hle_min hx⟩

end ApproximationAndBounds

/-! ### Newton-Raphson Solver for the $\ell_2$ Secular Equation -/

section NewtonRaphson

/-- Residual function `G(θ) = l2WeightedSecular d α lam x θ - 1` for Newton-Raphson root
finding. -/
noncomputable def l2NewtonResidual {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  l2WeightedSecular d α lam x θ - 1

/-- Definitional unfolding of `l2NewtonResidual`. -/
lemma l2NewtonResidual_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2NewtonResidual d α lam x θ = l2WeightedSecular d α lam x θ - 1 := rfl

/-- Evaluation formula for `l2NewtonResidual`. -/
@[simp, grind =] lemma l2NewtonResidual_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2NewtonResidual d α lam x θ = l2WeightedSecular d α lam x θ - 1 := rfl

/-- Analytic derivative `G'(θ) = -2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ + α * λ) ^ 3` of
`l2NewtonResidual`. -/
noncomputable def l2NewtonDeriv {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  -2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3

/-- Definitional unfolding of `l2NewtonDeriv`. -/
lemma l2NewtonDeriv_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2NewtonDeriv d α lam x θ = -2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3 := rfl

/-- Evaluation formula for `l2NewtonDeriv`. -/
@[simp, grind =] lemma l2NewtonDeriv_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    l2NewtonDeriv d α lam x θ = -2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3 := rfl

/-- Derivative of `l2NewtonResidual d α lam x` at any `θ > 0` when `0 < α`, `0 ≤ λ`, and
`∀ i, 0 < d i`. -/
theorem hasDerivAt_l2NewtonResidual {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam θ : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (hθ : 0 < θ)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (l2NewtonResidual d α lam x) (l2NewtonDeriv d α lam x θ) θ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun t : ℝ ↦ (d i * x i / (d i * t + α * lam)) ^ 2)
        (-2 * (d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3)) θ := by
    intro i _
    have hdi : 0 < d i := hd i
    have hden_pos : 0 < d i * θ + α * lam := by positivity
    have hlin : HasDerivAt (fun t : ℝ ↦ d i * t + α * lam) (d i) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (d i)).add_const (α * lam)
    have hdiv : HasDerivAt (fun t : ℝ ↦ d i * x i / (d i * t + α * lam))
        ((0 * (d i * θ + α * lam) - (d i * x i) * d i) / (d i * θ + α * lam) ^ 2) θ :=
      (hasDerivAt_const θ (d i * x i)).div hlin hden_pos.ne'
    convert hdiv.pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hden_pos.ne']; ring
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i, (d i * x i / (d i * t + α * lam)) ^ 2)
      (∑ i, -2 * (d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3)) θ := by
    convert HasDerivAt.sum hterm using 1
    ext t; simp
  change HasDerivAt (fun t : ℝ ↦ (∑ i, (d i * x i / (d i * t + α * lam)) ^ 2) - 1)
    (-2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3) θ
  convert hsum.sub_const 1 using 1
  rw [Finset.mul_sum]

/-- `l2NewtonDeriv` is strictly negative at any `θ > 0` in the active regime
`α * λ < ‖diagMulVec d x‖`. -/
theorem l2NewtonDeriv_neg {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam θ : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) (hθ : 0 < θ) :
    l2NewtonDeriv d α lam x θ < 0 := by
  have hN_pos : 0 < ‖diagMulVec d x‖ := lt_of_le_of_lt (mul_nonneg hα.le hlam) hx
  obtain ⟨i₀, hi₀⟩ := exists_nonzero_coord_of_norm_diagMulVec_pos hN_pos
  have hx₀ : x i₀ ≠ 0 := right_ne_zero_of_mul hi₀
  have hsum_pos : 0 < ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ + α * lam) ^ 3 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hdi : 0 < d i := hd i
      positivity
    · have hdi₀ : 0 < d i₀ := hd i₀
      have hx₀_sq : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hx₀
      positivity
  rw [l2NewtonDeriv_def]
  linarith

/-- Tangent lower-bound inequality `G(θ₂) ≥ G(θ₁) + G'(θ₁) * (θ₂ - θ₁)` for `l2NewtonResidual`
on `(0, ∞)`. -/
theorem l2NewtonResidual_ge_tangent {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam θ₁ θ₂ : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (x : EuclideanSpace ℝ ι) :
    l2NewtonResidual d α lam x θ₁ + l2NewtonDeriv d α lam x θ₁ * (θ₂ - θ₁) ≤
      l2NewtonResidual d α lam x θ₂ := by
  rw [l2NewtonResidual_def, l2NewtonResidual_def, l2NewtonDeriv_def,
    l2WeightedSecular_apply, l2WeightedSecular_apply]
  have hsum :
      (∑ i, (d i * x i / (d i * θ₁ + α * lam)) ^ 2) +
        (-2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ₁ + α * lam) ^ 3) * (θ₂ - θ₁) ≤
        ∑ i, (d i * x i / (d i * θ₂ + α * lam)) ^ 2 := by
    have hmul :
        (-2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * θ₁ + α * lam) ^ 3) * (θ₂ - θ₁) =
          ∑ i, (-2 * (d i ^ 3 * x i ^ 2 / (d i * θ₁ + α * lam) ^ 3) * (θ₂ - θ₁)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : 0 < d i := hd i
    have hu₁ : 0 < d i * θ₁ + α * lam := by positivity
    have hu₂ : 0 < d i * θ₂ + α * lam := by positivity
    have hdiff :
        (d i * x i / (d i * θ₂ + α * lam)) ^ 2 -
          ((d i * x i / (d i * θ₁ + α * lam)) ^ 2 +
            -2 * (d i ^ 3 * x i ^ 2 / (d i * θ₁ + α * lam) ^ 3) * (θ₂ - θ₁)) =
          (d i * x i) ^ 2 * (d i * (θ₂ - θ₁)) ^ 2 *
            ((d i * θ₁ + α * lam) + 2 * (d i * θ₂ + α * lam)) /
            ((d i * θ₁ + α * lam) ^ 3 * (d i * θ₂ + α * lam) ^ 2) := by
      field_simp [hu₁.ne', hu₂.ne']; ring
    have hnonneg :
        0 ≤ (d i * x i) ^ 2 * (d i * (θ₂ - θ₁)) ^ 2 *
          ((d i * θ₁ + α * lam) + 2 * (d i * θ₂ + α * lam)) /
          ((d i * θ₁ + α * lam) ^ 3 * (d i * θ₂ + α * lam) ^ 2) := by
      positivity
    linarith
  linarith

/-- Convexity of `l2NewtonResidual d α lam x` on `(0, ∞)`. -/
theorem convexOn_l2NewtonResidual {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    ConvexOn ℝ (Set.Ioi 0) (l2NewtonResidual d α lam x) := by
  refine ⟨convex_Ioi 0, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  have hθ₁_pos : 0 < θ₁ := hθ₁
  have hθ₂_pos : 0 < θ₂ := hθ₂
  have hθ_pos : 0 < a * θ₁ + b * θ₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hθ₂_pos
    · have h1 : 0 < a * θ₁ := mul_pos ha_pos hθ₁_pos
      have h2 : 0 ≤ b * θ₂ := mul_nonneg hb hθ₂_pos.le
      linarith
  have ht1 := l2NewtonResidual_ge_tangent hα hlam hd hθ_pos hθ₁_pos x
  have ht2 := l2NewtonResidual_ge_tangent hα hlam hd hθ_pos hθ₂_pos x
  have hcomb :
      a * (l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
          l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) * (θ₁ - (a * θ₁ + b * θ₂))) +
        b * (l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
          l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) * (θ₂ - (a * θ₁ + b * θ₂))) ≤
        a * l2NewtonResidual d α lam x θ₁ + b * l2NewtonResidual d α lam x θ₂ :=
    add_le_add (mul_le_mul_of_nonneg_left ht1 ha) (mul_le_mul_of_nonneg_left ht2 hb)
  have hid :
      a * (l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
          l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) * (θ₁ - (a * θ₁ + b * θ₂))) +
        b * (l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
          l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) * (θ₂ - (a * θ₁ + b * θ₂))) =
        l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) := by
    calc a * (l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
            l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) * (θ₁ - (a * θ₁ + b * θ₂))) +
          b * (l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
            l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) * (θ₂ - (a * θ₁ + b * θ₂)))
        = (a + b) * l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) +
            l2NewtonDeriv d α lam x (a * θ₁ + b * θ₂) *
              (a * θ₁ + b * θ₂ - (a + b) * (a * θ₁ + b * θ₂)) := by ring
      _ = l2NewtonResidual d α lam x (a * θ₁ + b * θ₂) := by rw [hab]; ring
  simpa only [smul_eq_mul, hid] using hcomb

/-- Single Newton-Raphson step `θ ↦ θ - G(θ) / G'(θ)` for `l2NewtonResidual`. -/
noncomputable def newtonStepL2 {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) : ℝ :=
  θ - l2NewtonResidual d α lam x θ / l2NewtonDeriv d α lam x θ

/-- Definitional unfolding of `newtonStepL2`. -/
lemma newtonStepL2_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    newtonStepL2 d α lam x θ = θ - l2NewtonResidual d α lam x θ / l2NewtonDeriv d α lam x θ :=
  rfl

/-- Evaluation formula for `newtonStepL2`. -/
@[simp, grind =] lemma newtonStepL2_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    newtonStepL2 d α lam x θ = θ - l2NewtonResidual d α lam x θ / l2NewtonDeriv d α lam x θ :=
  rfl

/-- Newton-Raphson iterate sequence starting from `θ₀ = (‖diagMulVec d x‖ - α * λ) / d_max`,
where `d_max = Finset.univ.sup' Finset.univ_nonempty d`. -/
noncomputable def newtonIterL2 {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ) (α lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ℕ → ℝ
  | 0 => (‖diagMulVec d x‖ - α * lam) / Finset.univ.sup' Finset.univ_nonempty d
  | k + 1 => newtonStepL2 d α lam x (newtonIterL2 d α lam x k)

/-- Definitional unfolding of `newtonIterL2` at index `0`. -/
@[simp, grind =] lemma newtonIterL2_zero {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ)
    (α lam : ℝ) (x : EuclideanSpace ℝ ι) :
    newtonIterL2 d α lam x 0 =
      (‖diagMulVec d x‖ - α * lam) / Finset.univ.sup' Finset.univ_nonempty d := rfl

/-- Definitional unfolding of `newtonIterL2` at successor index `k + 1`. -/
@[simp, grind =] lemma newtonIterL2_succ {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ)
    (α lam : ℝ) (x : EuclideanSpace ℝ ι) (k : ℕ) :
    newtonIterL2 d α lam x (k + 1) = newtonStepL2 d α lam x (newtonIterL2 d α lam x k) := rfl

private lemma newtonStepL2_bounds {ι : Type*} [Fintype ι] {d : ι → ℝ} {α lam θ : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) (hθ_pos : 0 < θ)
    (hθ_le : θ ≤ l2WeightedTheta d α lam x) :
    θ ≤ newtonStepL2 d α lam x θ ∧ newtonStepL2 d α lam x θ ≤ l2WeightedTheta d α lam x := by
  let θStar := l2WeightedTheta d α lam x
  obtain ⟨hθStar_pos, hθStar_sec⟩ := l2WeightedTheta_spec hα hlam hd hx
  have hG_star : l2NewtonResidual d α lam x θStar = 0 := by
    rw [l2NewtonResidual_def, hθStar_sec, sub_self]
  have hG_ge : 0 ≤ l2NewtonResidual d α lam x θ := by
    rw [← hG_star, l2NewtonResidual_def, l2NewtonResidual_def,
      l2WeightedSecular_apply, l2WeightedSecular_apply]
    refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
    have hdi : 0 < d i := hd i
    have hu : 0 < d i * θ + α * lam := by positivity
    have hle : d i * θ + α * lam ≤ d i * θStar + α * lam := by nlinarith
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hu)
      (sq_le_sq.mpr (by rw [abs_of_pos hu, abs_of_pos (hu.trans_le hle)]; exact hle))
  have hderiv_neg : l2NewtonDeriv d α lam x θ < 0 := l2NewtonDeriv_neg hα hlam hd hx hθ_pos
  have hneg_pos : 0 < -l2NewtonDeriv d α lam x θ := neg_pos.mpr hderiv_neg
  have hstep_ge : θ ≤ newtonStepL2 d α lam x θ := by
    rw [newtonStepL2_def]
    have hdiv : 0 ≤ -(l2NewtonResidual d α lam x θ / l2NewtonDeriv d α lam x θ) := by
      rw [← div_neg]; exact div_nonneg hG_ge hneg_pos.le
    linarith
  have hstep_le : newtonStepL2 d α lam x θ ≤ θStar := by
    have htan := l2NewtonResidual_ge_tangent hα hlam hd hθ_pos hθStar_pos x
    rw [hG_star] at htan
    have hmul : l2NewtonResidual d α lam x θ ≤ (θStar - θ) * (-l2NewtonDeriv d α lam x θ) := by
      linarith
    have hdiv : l2NewtonResidual d α lam x θ / (-l2NewtonDeriv d α lam x θ) ≤ θStar - θ :=
      (div_le_iff₀ hneg_pos).mpr hmul
    rw [div_neg] at hdiv
    rw [newtonStepL2_def]
    linarith
  exact ⟨hstep_ge, hstep_le⟩

/-- Combined lower-bound, single-step monotonicity, and no-overshoot invariant for
`newtonIterL2`: `θ₀ ≤ newtonIterL2 d α lam x k ≤ newtonIterL2 d α lam x (k + 1) ≤ θ⋆`. -/
theorem newtonIterL2_invariants {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) (k : ℕ) :
    newtonIterL2 d α lam x 0 ≤ newtonIterL2 d α lam x k ∧
      newtonIterL2 d α lam x k ≤ newtonIterL2 d α lam x (k + 1) ∧
      newtonIterL2 d α lam x (k + 1) ≤ l2WeightedTheta d α lam x := by
  let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  let d_max : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hd_min : 0 < d_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
  have hle_min : ∀ i, d_min ≤ d i := fun i ↦ Finset.inf'_le d (Finset.mem_univ i)
  have hle_max : ∀ i, d i ≤ d_max := fun i ↦ Finset.le_sup' d (Finset.mem_univ i)
  have h0_pos : 0 < newtonIterL2 d α lam x 0 :=
    l2WeightedTheta_lower_pos hd_min hle_min hle_max hx
  have h0_le : newtonIterL2 d α lam x 0 ≤ l2WeightedTheta d α lam x :=
    le_l2WeightedTheta hα hlam hd_min hle_min hle_max hx
  have haux : ∀ m : ℕ, newtonIterL2 d α lam x 0 ≤ newtonIterL2 d α lam x m ∧
      newtonIterL2 d α lam x m ≤ l2WeightedTheta d α lam x := by
    intro m
    induction m with
    | zero => exact ⟨le_rfl, h0_le⟩
    | succ m ih =>
      have hm_pos : 0 < newtonIterL2 d α lam x m := lt_of_lt_of_le h0_pos ih.1
      obtain ⟨hstep_ge, hstep_le⟩ := newtonStepL2_bounds hα hlam hd hx hm_pos ih.2
      exact ⟨ih.1.trans hstep_ge, hstep_le⟩
  obtain ⟨hge0, hle_star⟩ := haux k
  have hk_pos : 0 < newtonIterL2 d α lam x k := lt_of_lt_of_le h0_pos hge0
  obtain ⟨hstep_ge, hstep_le⟩ := newtonStepL2_bounds hα hlam hd hx hk_pos hle_star
  exact ⟨hge0, hstep_ge, hstep_le⟩

/-- Monotonicity of the Newton-Raphson sequence `newtonIterL2 d α lam x`. -/
theorem newtonIterL2_mono {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) :
    Monotone (newtonIterL2 d α lam x) :=
  monotone_nat_of_le_succ fun k ↦ (newtonIterL2_invariants hα hlam hd hx k).2.1

/-- No-overshoot upper bound `newtonIterL2 d α lam x k ≤ l2WeightedTheta d α lam x` for all
`k`. -/
theorem newtonIterL2_le_l2WeightedTheta {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ}
    {α lam : ℝ} {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) (k : ℕ) :
    newtonIterL2 d α lam x k ≤ l2WeightedTheta d α lam x := by
  cases k with
  | zero =>
    exact (newtonIterL2_invariants hα hlam hd hx 0).1.trans
      ((newtonIterL2_invariants hα hlam hd hx 0).2.1.trans
        (newtonIterL2_invariants hα hlam hd hx 0).2.2)
  | succ k => exact (newtonIterL2_invariants hα hlam hd hx k).2.2

/-- Monotone convergence of the Newton-Raphson sequence `newtonIterL2 d α lam x` to
`l2WeightedTheta d α lam x`. -/
theorem tendsto_newtonIterL2 {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℝ} {α lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i)
    (hx : α * lam < ‖diagMulVec d x‖) :
    Tendsto (newtonIterL2 d α lam x) atTop (𝓝 (l2WeightedTheta d α lam x)) := by
  let u := newtonIterL2 d α lam x
  have hmono : Monotone u := newtonIterL2_mono hα hlam hd hx
  have hbdd : BddAbove (Set.range u) :=
    ⟨l2WeightedTheta d α lam x,
      by rintro _ ⟨k, rfl⟩; exact newtonIterL2_le_l2WeightedTheta hα hlam hd hx k⟩
  let L : ℝ := ⨆ k, u k
  have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have h0_pos : 0 < u 0 := by
    let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hd_min : 0 < d_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    exact l2WeightedTheta_lower_pos hd_min (fun i ↦ Finset.inf'_le d (Finset.mem_univ i))
      (fun i ↦ Finset.le_sup' d (Finset.mem_univ i)) hx
  have hL_pos : 0 < L := lt_of_lt_of_le h0_pos (le_ciSup hbdd 0)
  have hcont_res : ContinuousAt (l2NewtonResidual d α lam x) L := by
    change ContinuousAt (fun t : ℝ ↦ (∑ i, (d i * x i / (d i * t + α * lam)) ^ 2) - 1) L
    refine ContinuousAt.sub (continuousAt_finset_sum' Finset.univ fun i _ ↦ ContinuousAt.pow ?_ 2)
      continuousAt_const
    have hdi : 0 < d i := hd i
    have hden_pos : 0 < d i * L + α * lam := by positivity
    exact ContinuousAt.div continuousAt_const (by fun_prop) hden_pos.ne'
  have hcont_deriv : ContinuousAt (l2NewtonDeriv d α lam x) L := by
    change ContinuousAt (fun t : ℝ ↦ -2 * ∑ i, d i ^ 3 * x i ^ 2 / (d i * t + α * lam) ^ 3) L
    refine ContinuousAt.mul continuousAt_const
      (continuousAt_finset_sum' Finset.univ fun i _ ↦ ?_)
    have hdi : 0 < d i := hd i
    have hden_pos : 0 < d i * L + α * lam := by positivity
    exact ContinuousAt.div continuousAt_const (by fun_prop) (pow_pos hden_pos 3).ne'
  have hderiv_ne : l2NewtonDeriv d α lam x L ≠ 0 :=
    (l2NewtonDeriv_neg hα hlam hd hx hL_pos).ne
  have hcont_step : ContinuousAt (newtonStepL2 d α lam x) L := by
    change ContinuousAt (fun t : ℝ ↦ t - l2NewtonResidual d α lam x t / l2NewtonDeriv d α lam x t) L
    exact continuousAt_id.sub (hcont_res.div hcont_deriv hderiv_ne)
  have hlim_succ : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlim_step : Tendsto (fun k ↦ newtonStepL2 d α lam x (u k)) atTop
      (𝓝 (newtonStepL2 d α lam x L)) := hcont_step.tendsto.comp hlim
  have hfixed : L = newtonStepL2 d α lam x L := tendsto_nhds_unique hlim_succ hlim_step
  have hdiv_zero : l2NewtonResidual d α lam x L / l2NewtonDeriv d α lam x L = 0 := by
    rw [newtonStepL2_def] at hfixed; linarith
  have hres_zero : l2NewtonResidual d α lam x L = 0 :=
    (div_eq_zero_iff.mp hdiv_zero).resolve_right hderiv_ne
  have hsec_one : l2WeightedSecular d α lam x L = 1 := by
    rw [l2NewtonResidual_def] at hres_zero; linarith
  have hL_eq : l2WeightedTheta d α lam x = L := l2WeightedTheta_eq hα hlam hd hx hL_pos hsec_one
  rwa [hL_eq]

/-- Convergence of the approximate weighted proximal operator evaluated at the Newton-Raphson
iterates `newtonIterL2 d α lam x k` to `diagWeightedProx d α (fun z ↦ lam * ‖z‖) x`. -/
theorem tendsto_l2WeightedApproxFormula_newtonIterL2 {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ι → ℝ} {α lam : ℝ} {x : EuclideanSpace ℝ ι} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hd : ∀ i, 0 < d i) (hx : α * lam < ‖diagMulVec d x‖) :
    Tendsto (fun k ↦ l2WeightedApproxFormula d α lam (newtonIterL2 d α lam x k) x) atTop
      (𝓝 (diagWeightedProx d α (fun z ↦ lam * ‖z‖) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0_pos : 0 < newtonIterL2 d α lam x 0 := by
    let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hd_min : 0 < d_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    exact l2WeightedTheta_lower_pos hd_min (fun i ↦ Finset.inf'_le d (Finset.mem_univ i))
      (fun i ↦ Finset.le_sup' d (Finset.mem_univ i)) hx
  have hbound : ∀ k : ℕ,
      ‖l2WeightedApproxFormula d α lam (newtonIterL2 d α lam x k) x -
          diagWeightedProx d α (fun z ↦ lam * ‖z‖) x‖ ≤
        l2WeightedTheta d α lam x - newtonIterL2 d α lam x k := by
    intro k
    have hk_pos : 0 < newtonIterL2 d α lam x k :=
      lt_of_lt_of_le h0_pos (newtonIterL2_invariants hα hlam hd hx k).1
    have hk_le : newtonIterL2 d α lam x k ≤ l2WeightedTheta d α lam x :=
      newtonIterL2_le_l2WeightedTheta hα hlam hd hx k
    have herr : |newtonIterL2 d α lam x k - l2WeightedTheta d α lam x| ≤
        l2WeightedTheta d α lam x - newtonIterL2 d α lam x k := by
      rw [abs_of_nonpos (sub_nonpos.mpr hk_le)]; ring_nf; exact le_rfl
    by_cases heq : newtonIterL2 d α lam x k = l2WeightedTheta d α lam x
    · rw [heq, diagWeightedProx_l2_eq hα hlam hd x, sub_self]
      have hform : l2WeightedApproxFormula d α lam (l2WeightedTheta d α lam x) x =
          l2WeightedFormula d α lam x := by
        ext i; simp [l2WeightedApproxFormula_apply, l2WeightedFormula_apply]
      rw [hform, sub_self, norm_zero]
    · have hε : 0 < l2WeightedTheta d α lam x - newtonIterL2 d α lam x k :=
        sub_pos.mpr (lt_of_le_of_ne hk_le heq)
      exact norm_l2WeightedApproxFormula_sub_diagWeightedProx_le hα hlam hd hε x
        (fun _ ↦ hk_pos) (fun _ ↦ herr)
  have hlim_zero : Tendsto (fun k ↦ l2WeightedTheta d α lam x - newtonIterL2 d α lam x k) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := l2WeightedTheta d α lam x)).sub
      (tendsto_newtonIterL2 hα hlam hd hx)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_zero

end NewtonRaphson

end Papers.arxiv_2102_03869
