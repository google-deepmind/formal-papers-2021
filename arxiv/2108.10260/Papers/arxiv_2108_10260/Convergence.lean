module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Ufuk Topcu,
   Behçet Açıkmeşe, "Proportional-Integral Projected Gradient Method for Conic Optimization",
   arXiv:2108.10260, https://arxiv.org/abs/2108.10260. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10260.Algorithms

/-!
# Convergence Theory of PIPG

Formal proofs of the core iteration inequality, the `O(1/k)` convergence rate for convex objectives,
the PDHGc convergence transfer corollary, and the strongly convex `O(1/k^3)` constraint-violation
and `O(1/k^2)` primal-dual gap bounds in *Proportional-Integral Projected Gradient Method for Conic
Optimization* (`arXiv:2108.10260v2`), plus a concrete non-degenerate intended-domain witness
inhabiting `ConicProblem.Assumptions`.

## Main declarations

- `Papers.arxiv_2108_10260.ConicProblem.pipg_iteration_inequality`: key one-step PIPG inequality
  (`Lemma \ref{lem: iteration}`).
- `Papers.arxiv_2108_10260.ConicProblem.pipg_convex_rate`: `O(1/k)` convergence rate (`μ = 0`,
  `Theorem \ref{thm: convex}`).
- `Papers.arxiv_2108_10260.ConicProblem.pdhgc_convex_rate`: `O(1/k)` convergence of `PDHGc`
  (`Remark 2` and `Remark 3`).
- `Papers.arxiv_2108_10260.ConicProblem.pipg_stronglyConvex_rate`: repaired `Theorem \ref{thm:
  strongly convex}` (`μ > 0`), giving the exact verbatim `O(1/k^3)` bound on `d_K(H z̃^k - g)` and
  the sharp `(j + 2κ)`-weighted `O(1/k^2)` primal-dual gap bound for all `(z, w) ∈ D × K°`.
- `Papers.arxiv_2108_10260.ConicProblem.pipg_stronglyConvex_saddlePoint_gap`: verbatim
  `(j + 2)`-weighted `O(1/k^2)` primal-dual gap bound evaluated at the saddle point `(z⋆, w⋆)`.
- `Papers.arxiv_2108_10260.ConicProblem.nondegenerate_assumptions_witness`: non-degenerate
  intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with nontrivial orthant cone.

## Source correspondence

- `method/method.tex`: `Lemma \ref{lem: iteration}`, `Theorem \ref{thm: convex}`,
  `Theorem \ref{thm: strongly convex}`, `Remark 2`, and `Remark 3`.
- `appendix/lem.tex`: proof of `Lemma \ref{lem: iteration}`.
- `appendix/thm1.tex`: `Lemma \ref{lem: Jensen}` and proof of `Theorem \ref{thm: convex}`.
- `appendix/thm2.tex`: proof of `Theorem \ref{thm: strongly convex}`.

## Formalization Notes

In `Theorem \ref{thm: strongly convex}` (`method/method.tex:137, 144–145`, `appendix/thm2.tex:39`),
the source sets weights `j + 2` for `z̄^k, w̄^k` and claims
`L(z̄^k, w) - L(z, w̄^k) ≤ 4 λ V^1(z, w) / (μ k (k + 5))` for all `(z, w) ∈ D × K°`. The `O(1/k^3)`
constraint-violation bound for `z̃^k` and the `(j + 2)`-weighted gap bound at `(z, w) = (z⋆, w⋆)`
both hold verbatim, while the universal `(j + 2)`-weighted claim over arbitrary `(z, w) ∈ D × K°`
admits counterexamples because negative terms `L(z^{j+1}, w) - L(z, w^{j+1}) < 0` invalidate
replacing `(j + 2κ)` by `(j + 2)`. This module proves both the sharp `(j + 2κ)`-weighted inequality
for all `(z, w)` (`pipg_stronglyConvex_rate`) and the verbatim `(j + 2)`-weighted inequality at
`(z⋆, w⋆)` (`pipg_stronglyConvex_saddlePoint_gap`), while `Papers/arxiv_2108_10260/Errata.lean`
formalizes compiling rational counterexamples to the universal `(j + 2)`-weighted inequality.
-/

@[expose] public section

namespace Papers.arxiv_2108_10260

open scoped InnerProductSpace Matrix.Norms.L2Operator
open PaperLib.Optimization.FirstOrder

namespace ConicProblem

variable {n m : Type*} [Fintype n] [Fintype m]

/-! ### Convex-combination membership helpers (`Lemma \ref{lem: Jensen}`) -/

private lemma weighted_sum_mem_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) (k : ℕ) (γ : ℕ → ℝ) (hγ_nonneg : ∀ j < k, 0 ≤ γ j)
    (hγ_pos : 0 < ∑ j ∈ Finset.range k, γ j) (u : ℕ → E) (hu : ∀ j < k, u j ∈ D) :
    (∑ j ∈ Finset.range k, γ j)⁻¹ • ∑ j ∈ Finset.range k, γ j • u j ∈ D := by
  let S : ℝ := ∑ j ∈ Finset.range k, γ j
  let w : ℕ → ℝ := fun j ↦ γ j / S
  have hw_nonneg : ∀ j ∈ Finset.range k, 0 ≤ w j := fun j hj ↦
    div_nonneg (hγ_nonneg j (Finset.mem_range.mp hj)) hγ_pos.le
  have hw_sum : ∑ j ∈ Finset.range k, w j = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hγ_pos.ne'
  have hmem := hD.sum_mem hw_nonneg hw_sum (fun j hj ↦ hu j (Finset.mem_range.mp hj))
  have hlhs : ∑ j ∈ Finset.range k, w j • u j = S⁻¹ • ∑ j ∈ Finset.range k, γ j • u j := by
    simp only [w, div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
  rwa [hlhs] at hmem

private lemma weighted_sum_mem_polarCone (P : ConicProblem n m) (k : ℕ) (γ : ℕ → ℝ)
    (hγ_nonneg : ∀ j < k, 0 ≤ γ j) (hγ_pos : 0 < ∑ j ∈ Finset.range k, γ j)
    (u : ℕ → EuclideanSpace ℝ m) (hu : ∀ j < k, u j ∈ P.polarCone) :
    (∑ j ∈ Finset.range k, γ j)⁻¹ • ∑ j ∈ Finset.range k, γ j • u j ∈ P.polarCone :=
  weighted_sum_mem_convex P.polarCone.convex k γ hγ_nonneg hγ_pos u hu

/-! ### Key PIPG Iteration Inequality (`Lemma \ref{lem: iteration}`) -/

private lemma pipg_iteration_scalar_combine
    {a b mu lam sigma nz nzn ndz nv nvn nww nwv nvw b1 inn qd gap : ℝ}
    (hstep : lam / 2 + (b / 2) * sigma - 1 / (2 * a) = 0)
    (h_dist : b * qd ≤ (1 / (2 * b)) * nwv)
    (h_inner : gap ≤ b1 + (1 / (2 * a)) * (nz - nzn - ndz) +
      (1 / (2 * b)) * (nv - nww - nwv) +
      (1 / (2 * b)) * (nww - nvn - nvw) + inn)
    (h_sum1 : b1 ≤ lam / 2 * ndz - mu / 2 * nz)
    (h_sq : inn ≤ (1 / (2 * b)) * nvw + (b / 2) * (sigma * ndz)) :
    b * qd + gap ≤ (1 / (2 * a) - mu / 2) * nz + (1 / (2 * b)) * nv -
      (1 / (2 * a)) * nzn - (1 / (2 * b)) * nvn := by
  have h1 : b * qd + gap ≤ (1 / (2 * a) - mu / 2) * nz + (1 / (2 * b)) * nv -
      (1 / (2 * a)) * nzn - (1 / (2 * b)) * nvn +
      (lam / 2 + (b / 2) * sigma - 1 / (2 * a)) * ndz := by
    linarith
  rwa [hstep, zero_mul, add_zero] at h1


private lemma pipg_iteration_inner_product_bound (P : ConicProblem n m)
    (hDclosed : IsClosed P.domain) (hDconv : Convex ℝ P.domain)
    (alpha beta : ℕ → ℝ) (z1 : EuclideanSpace ℝ n) (v1 : EuclideanSpace ℝ m) (j : ℕ)
    (hα : 0 < alpha j) (hβ : 0 < beta j)
    {z : EuclideanSpace ℝ n} (hz : z ∈ P.domain)
    {w : EuclideanSpace ℝ m} (hw : w ∈ P.polarCone) :
    let traj := P.pipgIter alpha beta z1 v1
    let s := traj j
    let sNext := traj (j + 1)
    P.lagrangian sNext.z w - P.lagrangian z sNext.w ≤
      bregman P.obj P.grad sNext.z z + ⟪P.grad z - P.grad s.z, sNext.z - z⟫_ℝ +
        (1 / alpha j) * ⟪sNext.z - s.z, z - sNext.z⟫_ℝ +
        (1 / beta j) * ⟪sNext.w - s.v, w - sNext.w⟫_ℝ +
        (1 / beta j) * ⟪sNext.v - sNext.w, w - sNext.v⟫_ℝ +
        ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ := by
  intro traj s sNext
  have hDne : P.domain.Nonempty := ⟨z, hz⟩
  have h_primal_gap : P.lagrangian sNext.z w - P.lagrangian z w =
      bregman P.obj P.grad sNext.z z +
        ⟪P.grad z + P.applyMatrixTranspose w, sNext.z - z⟫_ℝ := by
    simp only [lagrangian_def, bregman_def, inner_add_left]
    rw [real_inner_comm (sNext.z - z) (P.applyMatrixTranspose w),
      ← P.inner_applyMatrix_eq_inner_transpose (sNext.z - z) w, P.applyMatrix_sub]
    have hdiff : ⟪P.applyMatrix sNext.z - P.constraintVec, w⟫_ℝ -
        ⟪P.applyMatrix z - P.constraintVec, w⟫_ℝ =
        ⟪P.applyMatrix sNext.z - P.applyMatrix z, w⟫_ℝ := by
      rw [← inner_sub_left]
      congr 1
      abel_nf
    linarith
  have h_dual_gap : P.lagrangian z w - P.lagrangian z sNext.w =
      ⟪P.applyMatrix z - P.constraintVec, w - sNext.w⟫_ℝ := by
    simp only [lagrangian_def, inner_sub_right]
    ring
  have h_proj_v : 0 ≤
      ⟪sNext.w - s.v - beta j • (P.applyMatrix s.z - P.constraintVec), w - sNext.w⟫_ℝ := by
    have hvi := P.polarCone.inner_sub_proj_le_zero
      (z := s.v + beta j • (P.applyMatrix s.z - P.constraintVec)) hw
    have hw_eq :
        P.polarCone.proj (s.v + beta j • (P.applyMatrix s.z - P.constraintVec)) = sNext.w :=
      rfl
    rw [hw_eq] at hvi
    have hneg : 0 ≤ ⟪sNext.w - (s.v + beta j • (P.applyMatrix s.z - P.constraintVec)),
        w - sNext.w⟫_ℝ := by
      have hsub : sNext.w - (s.v + beta j • (P.applyMatrix s.z - P.constraintVec)) =
          -(s.v + beta j • (P.applyMatrix s.z - P.constraintVec) - sNext.w) := by abel
      rw [hsub, inner_neg_left]
      linarith
    simpa [sub_sub] using hneg
  have h_proj_z : 0 ≤
      ⟪sNext.z - s.z + alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w), z - sNext.z⟫_ℝ := by
    have hvi := Optimization.inner_sub_metricProj_le_zero hDne hDclosed hDconv
      (s.z - alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w)) hz
    have hz_eq : Optimization.metricProj P.domain
        (s.z - alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w)) = sNext.z := rfl
    rw [hz_eq] at hvi
    have hsub : sNext.z - s.z + alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w) =
        -(s.z - alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w) - sNext.z) := by abel
    rw [hsub, inner_neg_left]
    linarith
  have h_eq_w : 0 =
      ⟪sNext.v - sNext.w - beta j • P.applyMatrix (sNext.z - s.z), w - sNext.v⟫_ℝ := by
    have hv : sNext.v = sNext.w + beta j • P.applyMatrix (sNext.z - s.z) := rfl
    rw [hv]
    simp [sub_self]
  have h_proj_v_div : 0 ≤ (1 / beta j) *
      ⟪sNext.w - s.v - beta j • (P.applyMatrix s.z - P.constraintVec), w - sNext.w⟫_ℝ :=
    mul_nonneg (one_div_nonneg.mpr hβ.le) h_proj_v
  have h_proj_z_div : 0 ≤ (1 / alpha j) *
      ⟪sNext.z - s.z + alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w), z - sNext.z⟫_ℝ :=
    mul_nonneg (one_div_nonneg.mpr hα.le) h_proj_z
  have h_pv_exp : (1 / beta j) *
      ⟪sNext.w - s.v - beta j • (P.applyMatrix s.z - P.constraintVec), w - sNext.w⟫_ℝ =
      (1 / beta j) * ⟪sNext.w - s.v, w - sNext.w⟫_ℝ -
        ⟪P.applyMatrix s.z - P.constraintVec, w - sNext.w⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
    field_simp [hβ.ne']
  have h_pz_exp : (1 / alpha j) *
      ⟪sNext.z - s.z + alpha j • (P.grad s.z + P.applyMatrixTranspose sNext.w), z - sNext.z⟫_ℝ =
      (1 / alpha j) * ⟪sNext.z - s.z, z - sNext.z⟫_ℝ +
        ⟪P.grad s.z + P.applyMatrixTranspose sNext.w, z - sNext.z⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
    field_simp [hα.ne']
  have h_eqw_exp : (1 / beta j) *
      ⟪sNext.v - sNext.w - beta j • P.applyMatrix (sNext.z - s.z), w - sNext.v⟫_ℝ =
      (1 / beta j) * ⟪sNext.v - sNext.w, w - sNext.v⟫_ℝ -
        ⟪P.applyMatrix (sNext.z - s.z), w - sNext.v⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
    field_simp [hβ.ne']
  have h_adj1 : ⟪P.grad z + P.applyMatrixTranspose w, sNext.z - z⟫_ℝ +
      ⟪P.grad s.z + P.applyMatrixTranspose sNext.w, z - sNext.z⟫_ℝ =
      ⟪P.grad z - P.grad s.z, sNext.z - z⟫_ℝ +
        ⟪P.applyMatrix (sNext.z - z), w - sNext.w⟫_ℝ := by
    have hg : ⟪P.grad z, sNext.z - z⟫_ℝ + ⟪P.grad s.z, z - sNext.z⟫_ℝ =
        ⟪P.grad z - P.grad s.z, sNext.z - z⟫_ℝ := by
      rw [show z - sNext.z = -(sNext.z - z) by abel, inner_neg_right, inner_sub_left]
      ring
    have hw1 : ⟪P.applyMatrixTranspose w, sNext.z - z⟫_ℝ =
        ⟪P.applyMatrix (sNext.z - z), w⟫_ℝ := by
      rw [real_inner_comm (sNext.z - z) (P.applyMatrixTranspose w),
        P.inner_applyMatrix_eq_inner_transpose]
    have hw2 : ⟪P.applyMatrixTranspose sNext.w, z - sNext.z⟫_ℝ =
        -⟪P.applyMatrix (sNext.z - z), sNext.w⟫_ℝ := by
      rw [show z - sNext.z = -(sNext.z - z) by abel, inner_neg_right,
        real_inner_comm (sNext.z - z) (P.applyMatrixTranspose sNext.w),
        P.inner_applyMatrix_eq_inner_transpose]
    have hw3 : ⟪P.applyMatrix (sNext.z - z), w⟫_ℝ +
        (-⟪P.applyMatrix (sNext.z - z), sNext.w⟫_ℝ) =
        ⟪P.applyMatrix (sNext.z - z), w - sNext.w⟫_ℝ := by
      rw [inner_sub_right]
      ring
    rw [inner_add_left, inner_add_left, hw1, hw2]
    linarith [hg, hw3]
  have h_adj2 : ⟪P.applyMatrix (sNext.z - z), w - sNext.w⟫_ℝ +
      ⟪P.applyMatrix z - P.constraintVec, w - sNext.w⟫_ℝ -
      ⟪P.applyMatrix s.z - P.constraintVec, w - sNext.w⟫_ℝ -
      ⟪P.applyMatrix (sNext.z - s.z), w - sNext.v⟫_ℝ =
      ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ := by
    have hHz : P.applyMatrix (sNext.z - z) + (P.applyMatrix z - P.constraintVec) -
        (P.applyMatrix s.z - P.constraintVec) = P.applyMatrix (sNext.z - s.z) := by
      rw [P.applyMatrix_sub, P.applyMatrix_sub]
      abel
    have hlin1 : ⟪P.applyMatrix (sNext.z - z), w - sNext.w⟫_ℝ +
        ⟪P.applyMatrix z - P.constraintVec, w - sNext.w⟫_ℝ -
        ⟪P.applyMatrix s.z - P.constraintVec, w - sNext.w⟫_ℝ =
        ⟪P.applyMatrix (sNext.z - s.z), w - sNext.w⟫_ℝ := by
      rw [← inner_add_left, ← inner_sub_left, hHz]
    have hvw : (w - sNext.w) - (w - sNext.v) = sNext.v - sNext.w := by abel
    rw [hlin1, ← inner_sub_right, hvw, real_inner_comm]
  have h_eq0 : (1 / beta j) *
      ⟪sNext.v - sNext.w - beta j • P.applyMatrix (sNext.z - s.z), w - sNext.v⟫_ℝ = 0 := by
    rw [← h_eq_w, mul_zero]
  linarith

/-- Key one-step inequality for PIPG (operator-action bound form):
under `P.Assumptions mu lam zStar wStar`, if `‖H u‖² ≤ σ ‖u‖²` for all `u` and at step `j` the
step sizes satisfy `0 < α^j`, `0 < β^j`, and `α^j (λ + σ β^j) = 1`, then for all `z ∈ D` and
`w ∈ K°` (with `z^{j+1}, w^{j+1}, v^{j+1}` the PIPG updates from `(z^j, v^j)`):
```
β^j d_K(H z^j - g) + L(z^{j+1}, w) - L(z, w^{j+1})
  ≤ (1 / (2 α^j) - μ / 2) ‖z^j - z‖² + (1 / (2 β^j)) ‖v^j - w‖²
    - (1 / (2 α^j)) ‖z^{j+1} - z‖² - (1 / (2 β^j)) ‖v^{j+1} - w‖².
```
Requiring positivity and `α^j (λ + σ β^j) = 1` only at the evaluated step `j` generalizes the
finite-horizon condition `∀ j ∈ {1, ..., k}`, and neither `z^1 ∈ D` nor `v^1 ∈ K°` is needed. -/
theorem pipg_iteration_inequality_of_norm_bound (P : ConicProblem n m) {mu lam sigma : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hsigma : ∀ u : EuclideanSpace ℝ n, ‖P.applyMatrix u‖ ^ 2 ≤ sigma * ‖u‖ ^ 2)
    (alpha beta : ℕ → ℝ) (z1 : EuclideanSpace ℝ n) (v1 : EuclideanSpace ℝ m) (j : ℕ)
    (hα : 0 < alpha j) (hβ : 0 < beta j)
    (hstep : alpha j * (lam + sigma * beta j) = 1)
    {z : EuclideanSpace ℝ n} (hz : z ∈ P.domain)
    {w : EuclideanSpace ℝ m} (hw : w ∈ P.polarCone) :
    let traj := P.pipgIter alpha beta z1 v1
    let s := traj j
    let sNext := traj (j + 1)
    beta j * P.quadDist (P.applyMatrix s.z - P.constraintVec) +
        (P.lagrangian sNext.z w - P.lagrangian z sNext.w) ≤
      (1 / (2 * alpha j) - mu / 2) * ‖s.z - z‖ ^ 2 + (1 / (2 * beta j)) * ‖s.v - w‖ ^ 2 -
        (1 / (2 * alpha j)) * ‖sNext.z - z‖ ^ 2 - (1 / (2 * beta j)) * ‖sNext.v - w‖ ^ 2 := by
  intro traj s sNext
  have hsc : IsStronglyConvex P.obj P.grad mu := hasp.2.2.2.2.1
  have hsm : IsSmooth P.obj P.grad lam := hasp.2.2.2.2.2.1
  have hDclosed : IsClosed P.domain := hasp.2.2.2.2.2.2.1
  have hDconv : Convex ℝ P.domain := hasp.2.2.2.2.2.2.2.1
  have h_inner_sum : P.lagrangian sNext.z w - P.lagrangian z sNext.w ≤
      bregman P.obj P.grad sNext.z z + ⟪P.grad z - P.grad s.z, sNext.z - z⟫_ℝ +
        (1 / alpha j) * ⟪sNext.z - s.z, z - sNext.z⟫_ℝ +
        (1 / beta j) * ⟪sNext.w - s.v, w - sNext.w⟫_ℝ +
        (1 / beta j) * ⟪sNext.v - sNext.w, w - sNext.v⟫_ℝ +
        ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ :=
    P.pipg_iteration_inner_product_bound hDclosed hDconv alpha beta z1 v1 j hα hβ hz hw
  have h_3pt_f := bregman_three_point P.obj P.grad z s.z sNext.z
  have h_3pt_z := two_mul_inner_eq_norm_sq_sub sNext.z s.z z
  have h_3pt_wv := two_mul_inner_eq_norm_sq_sub sNext.w s.v w
  have h_3pt_w := two_mul_inner_eq_norm_sq_sub sNext.v sNext.w w
  rw [norm_sub_rev z s.z, norm_sub_rev z sNext.z] at h_3pt_z
  rw [norm_sub_rev w s.v, norm_sub_rev w sNext.w] at h_3pt_wv
  rw [norm_sub_rev w sNext.w, norm_sub_rev w sNext.v] at h_3pt_w
  have h_sq_comp : 2 * beta j * ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ ≤
      ‖sNext.v - sNext.w‖ ^ 2 + beta j ^ 2 * ‖P.applyMatrix (sNext.z - s.z)‖ ^ 2 := by
    have h0 : 0 ≤ ‖(sNext.v - sNext.w) - beta j • P.applyMatrix (sNext.z - s.z)‖ ^ 2 :=
      sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
      at h0
    linarith
  have h_quad_upp : bregman P.obj P.grad sNext.z s.z ≤ lam / 2 * ‖sNext.z - s.z‖ ^ 2 :=
    hsm.2 sNext.z s.z
  have h_quad_low : -(bregman P.obj P.grad z s.z) ≤ -(mu / 2 * ‖s.z - z‖ ^ 2) := by
    rw [← norm_sub_rev z s.z]
    exact neg_le_neg (hsc.2 z s.z)
  have h_mat_norm : ‖P.applyMatrix (sNext.z - s.z)‖ ^ 2 ≤ sigma * ‖sNext.z - s.z‖ ^ 2 :=
    hsigma (sNext.z - s.z)
  let yj : EuclideanSpace ℝ m := (1 / beta j) •
    (s.v + beta j • (P.applyMatrix s.z - P.constraintVec) - sNext.w)
  have hyj_mem : yj ∈ P.cone := by
    have hpol : s.v + beta j • (P.applyMatrix s.z - P.constraintVec) - sNext.w ∈
        P.polarCone.polar :=
      P.polarCone.sub_proj_mem_polar _
    rw [polarCone_def, ProperCone.polar_polar] at hpol
    exact P.cone.smul_mem hpol (one_div_nonneg.mpr hβ.le)
  have h_dist_le : P.quadDist (P.applyMatrix s.z - P.constraintVec) ≤
      (1 / (2 * beta j ^ 2)) * ‖sNext.w - s.v‖ ^ 2 := by
    have h1 := P.quadDist_le_half_norm_sub_sq (P.applyMatrix s.z - P.constraintVec) hyj_mem
    have hdiff : (P.applyMatrix s.z - P.constraintVec) - yj = (1 / beta j) • (sNext.w - s.v) := by
      dsimp only [yj]
      rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hβ.ne', one_smul]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hβ.le), mul_pow] at h1
    have h2 : (1 / 2 : ℝ) * ((1 / beta j) ^ 2 * ‖sNext.w - s.v‖ ^ 2) =
        (1 / (2 * beta j ^ 2)) * ‖sNext.w - s.v‖ ^ 2 := by
      field_simp [hβ.ne']
    rwa [h2] at h1
  have h_dist_mul : beta j * P.quadDist (P.applyMatrix s.z - P.constraintVec) ≤
      (1 / (2 * beta j)) * ‖sNext.w - s.v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h_dist_le hβ.le
    have hsimp : beta j * ((1 / (2 * beta j ^ 2)) * ‖sNext.w - s.v‖ ^ 2) =
        (1 / (2 * beta j)) * ‖sNext.w - s.v‖ ^ 2 := by
      field_simp [hβ.ne']
    rwa [hsimp] at hmul
  have h_comb_inv : (1 / (2 * alpha j)) * (‖s.z - z‖ ^ 2 - ‖sNext.z - z‖ ^ 2 -
      ‖sNext.z - s.z‖ ^ 2) = (1 / alpha j) * ⟪sNext.z - s.z, z - sNext.z⟫_ℝ := by
    rw [← h_3pt_z]
    field_simp [hα.ne']
  have h_comb_wv : (1 / (2 * beta j)) * (‖s.v - w‖ ^ 2 - ‖sNext.w - w‖ ^ 2 -
      ‖sNext.w - s.v‖ ^ 2) = (1 / beta j) * ⟪sNext.w - s.v, w - sNext.w⟫_ℝ := by
    rw [← h_3pt_wv]
    field_simp [hβ.ne']
  have h_comb_w : (1 / (2 * beta j)) * (‖sNext.w - w‖ ^ 2 - ‖sNext.v - w‖ ^ 2 -
      ‖sNext.v - sNext.w‖ ^ 2) = (1 / beta j) * ⟪sNext.v - sNext.w, w - sNext.v⟫_ℝ := by
    rw [← h_3pt_w]
    field_simp [hβ.ne']
  have h_sq_div : ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ ≤
      (1 / (2 * beta j)) * ‖sNext.v - sNext.w‖ ^ 2 +
        (beta j / 2) * (sigma * ‖sNext.z - s.z‖ ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right h_sq_comp (by positivity : 0 ≤ 2 * beta j)
    have hlhs : 2 * beta j * ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ / (2 * beta j) =
        ⟪sNext.v - sNext.w, P.applyMatrix (sNext.z - s.z)⟫_ℝ := by
      field_simp [hβ.ne']
    have hrhs : (‖sNext.v - sNext.w‖ ^ 2 + beta j ^ 2 * ‖P.applyMatrix (sNext.z - s.z)‖ ^ 2) /
        (2 * beta j) = (1 / (2 * beta j)) * ‖sNext.v - sNext.w‖ ^ 2 +
          (beta j / 2) * ‖P.applyMatrix (sNext.z - s.z)‖ ^ 2 := by
      field_simp [hβ.ne']
    rw [hlhs, hrhs] at hdiv
    nlinarith [h_mat_norm]
  have h_step_eq : lam / 2 + (beta j / 2) * sigma - 1 / (2 * alpha j) = 0 := by
    field_simp [hα.ne']
    linarith
  have h_sum1 : bregman P.obj P.grad sNext.z z + ⟪P.grad z - P.grad s.z, sNext.z - z⟫_ℝ ≤
      lam / 2 * ‖sNext.z - s.z‖ ^ 2 - mu / 2 * ‖s.z - z‖ ^ 2 := by
    rw [h_3pt_f]
    linarith [h_quad_upp, h_quad_low]
  have h_sub1 : (1 / alpha j) * ⟪sNext.z - s.z, z - sNext.z⟫_ℝ =
      (1 / (2 * alpha j)) * (‖s.z - z‖ ^ 2 - ‖sNext.z - z‖ ^ 2 - ‖sNext.z - s.z‖ ^ 2) :=
    h_comb_inv.symm
  have h_sub2 : (1 / beta j) * ⟪sNext.w - s.v, w - sNext.w⟫_ℝ =
      (1 / (2 * beta j)) * (‖s.v - w‖ ^ 2 - ‖sNext.w - w‖ ^ 2 - ‖sNext.w - s.v‖ ^ 2) :=
    h_comb_wv.symm
  have h_sub3 : (1 / beta j) * ⟪sNext.v - sNext.w, w - sNext.v⟫_ℝ =
      (1 / (2 * beta j)) * (‖sNext.w - w‖ ^ 2 - ‖sNext.v - w‖ ^ 2 - ‖sNext.v - sNext.w‖ ^ 2) :=
    h_comb_w.symm
  rw [h_sub1, h_sub2, h_sub3] at h_inner_sum
  exact pipg_iteration_scalar_combine h_step_eq h_dist_mul h_inner_sum h_sum1 h_sq_div

/-- Key one-step inequality for PIPG (matrix operator-norm form):
replaces the operator-action bound by `[DecidableEq n]` and `‖P.constraintMatrix‖² ≤ σ`, requiring
positivity and `α^j (λ + σ β^j) = 1` only at the evaluated step `j`. -/
theorem pipg_iteration_inequality [DecidableEq n] (P : ConicProblem n m) {mu lam sigma : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hsigma : ‖P.constraintMatrix‖ ^ 2 ≤ sigma)
    (alpha beta : ℕ → ℝ) (z1 : EuclideanSpace ℝ n) (v1 : EuclideanSpace ℝ m) (j : ℕ)
    (hα : 0 < alpha j) (hβ : 0 < beta j)
    (hstep : alpha j * (lam + sigma * beta j) = 1)
    {z : EuclideanSpace ℝ n} (hz : z ∈ P.domain)
    {w : EuclideanSpace ℝ m} (hw : w ∈ P.polarCone) :
    let traj := P.pipgIter alpha beta z1 v1
    let s := traj j
    let sNext := traj (j + 1)
    beta j * P.quadDist (P.applyMatrix s.z - P.constraintVec) +
        (P.lagrangian sNext.z w - P.lagrangian z sNext.w) ≤
      (1 / (2 * alpha j) - mu / 2) * ‖s.z - z‖ ^ 2 + (1 / (2 * beta j)) * ‖s.v - w‖ ^ 2 -
        (1 / (2 * alpha j)) * ‖sNext.z - z‖ ^ 2 - (1 / (2 * beta j)) * ‖sNext.v - w‖ ^ 2 :=
  P.pipg_iteration_inequality_of_norm_bound hasp (P.norm_applyMatrix_sq_le hsigma)
    alpha beta z1 v1 j hα hβ hstep hz hw

/-! ### `Theorem \ref{thm: convex}`: `O(1/k)` convergence for convex objectives (`μ = 0`) -/

/-- PIPG `O(1/k)` ergodic convergence for convex objectives (`μ = 0`, operator-action bound form):
under `P.Assumptions 0 lam zStar wStar` with `α^j = 1 / (β σ + λ)`, `β^j = β > 0`,
`0 < β σ + λ` (guarding positivity of `α^j` when both `σ = 0` and `λ = 0`), and
`‖H u‖² ≤ σ ‖u‖²`, for any `k ≥ 1`, letting `z̃^k = (1/k) ∑_{j=0}^{k-1} z^j`,
`z̄^k = (1/k) ∑_{j=0}^{k-1} z^{j+1}`, `w̄^k = (1/k) ∑_{j=0}^{k-1} w^{j+1}`, and
`V^1(z, w) = (1/(2α)) ‖z^1 - z‖² + (1/(2β)) ‖v^1 - w‖²`,
if `z^1 ∈ D`, then `z̃^k, z̄^k ∈ D`, `w̄^k ∈ K°`, and
- `d_K(H z̃^k - g) ≤ V^1(z⋆, w⋆) / (β k)`,
- `L(z̄^k, w) - L(z, w̄^k) ≤ V^1(z, w) / k` for all `z ∈ D` and `w ∈ K°`. -/
theorem pipg_convex_rate_of_norm_bound (P : ConicProblem n m) {lam sigma beta : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions 0 lam zStar wStar)
    (hsigma : ∀ u : EuclideanSpace ℝ n, ‖P.applyMatrix u‖ ^ 2 ≤ sigma * ‖u‖ ^ 2)
    (hbeta : 0 < beta) (hsig_pos : 0 < beta * sigma + lam)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain) (v1 : EuclideanSpace ℝ m)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℝ := 1 / (beta * sigma + lam)
    let traj := P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1
    let zTilde : EuclideanSpace ℝ n := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj j).z
    let zBar : EuclideanSpace ℝ n := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ m := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj (j + 1)).w
    let V1 := fun z w ↦ (1 / (2 * alpha)) * ‖z1 - z‖ ^ 2 + (1 / (2 * beta)) * ‖v1 - w‖ ^ 2
    zTilde ∈ P.domain ∧ zBar ∈ P.domain ∧ wBar ∈ P.polarCone ∧
      P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤ V1 zStar wStar / (beta * k) ∧
      ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
        P.lagrangian zBar w - P.lagrangian z wBar ≤ V1 z w / k := by
  intro alpha traj zTilde zBar wBar V1
  have hα_pos : 0 < alpha := one_div_pos.mpr hsig_pos
  have hstep : ∀ j : ℕ, alpha * (lam + sigma * beta) = 1 := fun _ ↦ by
    dsimp only [alpha]
    have hne : beta * sigma + lam ≠ 0 := hsig_pos.ne'
    field_simp
    linarith
  have hDclosed : IsClosed P.domain := hasp.2.2.2.2.2.2.1
  have hDconv : Convex ℝ P.domain := hasp.2.2.2.2.2.2.2.1
  have hz_mem : ∀ j : ℕ, (traj j).z ∈ P.domain :=
    P.pipgIter_z_mem hDclosed hDconv (fun _ ↦ alpha) (fun _ ↦ beta) hz1 v1
  have hw_mem : ∀ j : ℕ, (traj (j + 1)).w ∈ P.polarCone :=
    fun j ↦ P.pipgIter_succ_w_mem (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 j
  have hγ_nonneg : ∀ j < k, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hγ_sum : ∑ _j ∈ Finset.range k, (1 : ℝ) = k := by simp
  have hγ_pos : 0 < ∑ _j ∈ Finset.range k, (1 : ℝ) := by simpa [hγ_sum] using hk_pos
  have hzTilde_mem : zTilde ∈ P.domain := by
    simpa only [zTilde, hγ_sum, one_smul] using
      weighted_sum_mem_convex hDconv k (fun _ ↦ 1) hγ_nonneg hγ_pos (fun j ↦ (traj j).z)
        (fun j _ ↦ hz_mem j)
  have hzBar_mem : zBar ∈ P.domain := by
    simpa only [zBar, hγ_sum, one_smul] using
      weighted_sum_mem_convex hDconv k (fun _ ↦ 1) hγ_nonneg hγ_pos (fun j ↦ (traj (j + 1)).z)
        (fun j _ ↦ hz_mem (j + 1))
  have hwBar_mem : wBar ∈ P.polarCone := by
    simpa only [wBar, hγ_sum, one_smul] using
      weighted_sum_mem_polarCone P k (fun _ ↦ 1) hγ_nonneg hγ_pos (fun j ↦ (traj (j + 1)).w)
        (fun j _ ↦ hw_mem j)
  have htel : ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
      ∑ j ∈ Finset.range k, (beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) +
        (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w)) ≤ V1 z w := by
    intro z hz w hw
    let V : ℕ → ℝ := fun j ↦
      (1 / (2 * alpha)) * ‖(traj j).z - z‖ ^ 2 + (1 / (2 * beta)) * ‖(traj j).v - w‖ ^ 2
    have hstep_le : ∀ j : ℕ,
        beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) +
          (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) ≤
          V j - V (j + 1) := fun j ↦ by
      have hlem := P.pipg_iteration_inequality_of_norm_bound hasp hsigma
        (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 j hα_pos hbeta (hstep j) hz hw
      dsimp only at hlem
      have hzero : 1 / (2 * alpha) - 0 / 2 = 1 / (2 * alpha) := by ring
      rw [hzero] at hlem
      dsimp only [V]
      linarith
    have hsum_le : ∑ j ∈ Finset.range k,
        (beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) +
          (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w)) ≤
        ∑ j ∈ Finset.range k, (V j - V (j + 1)) :=
      Finset.sum_le_sum fun j _ ↦ hstep_le j
    rw [Finset.sum_range_sub' V k] at hsum_le
    have hVk_nonneg : 0 ≤ V k := by
      dsimp only [V]
      positivity
    have hV0 : V 0 = V1 z w := rfl
    linarith
  have hdist_bound : P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤
      V1 zStar wStar / (beta * k) := by
    have hzStar : zStar ∈ P.domain := hasp.2.2.2.2.2.2.2.2.1
    have hwStar : wStar ∈ P.polarCone := hasp.2.2.2.2.2.2.2.2.2.1
    have hsaddle := hasp.2.2.2.2.2.2.2.2.2.2
    have ht := htel zStar hzStar wStar hwStar
    have hgap_nonneg : ∀ j : ℕ,
        0 ≤ P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w := by
      intro j
      have hsp := hsaddle (traj (j + 1)).z (hz_mem (j + 1)) (traj (j + 1)).w (hw_mem j)
      linarith
    have hsum_dist : beta * ∑ j ∈ Finset.range k,
        P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤ V1 zStar wStar := by
      have hle : ∑ j ∈ Finset.range k,
          beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
          ∑ j ∈ Finset.range k, (beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) +
            (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w)) :=
        Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_right (hgap_nonneg j)
      rw [← Finset.mul_sum] at hle
      exact hle.trans ht
    have hconv := P.convexOn_quadDist_comp
    have hjens := convexOn_weighted_sum_le hconv k (fun _ ↦ 1) hγ_nonneg hγ_pos
      (fun j ↦ (traj j).z)
    simp only [hγ_sum, one_smul, one_mul] at hjens
    have h1 : P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
          P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) := hjens
    have h2 : (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
        V1 zStar wStar / (beta * k) := by
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
      have hle := mul_le_mul_of_nonneg_left hsum_dist (by positivity : 0 ≤ (beta * k)⁻¹)
      have hleft : (beta * k)⁻¹ * (beta * ∑ j ∈ Finset.range k,
          P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) =
          (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
            P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) := by
        field_simp [hbeta.ne', hk_pos.ne']
      have hright : (beta * k)⁻¹ * V1 zStar wStar = V1 zStar wStar * (k : ℝ)⁻¹ * beta⁻¹ := by
        ring
      linarith
    exact h1.trans h2
  refine ⟨hzTilde_mem, hzBar_mem, hwBar_mem, hdist_bound, fun z hz w hw ↦ ?_⟩
  have ht := htel z hz w hw
  have hqd_nonneg : ∀ j : ℕ, 0 ≤ beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) :=
    fun j ↦ mul_nonneg hbeta.le (P.quadDist_nonneg _)
  have hsum_gap : ∑ j ∈ Finset.range k,
      (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) ≤ V1 z w := by
    have hle : ∑ j ∈ Finset.range k,
        (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) ≤
        ∑ j ∈ Finset.range k, (beta * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) +
          (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w)) :=
      Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_left (hqd_nonneg j)
    exact hle.trans ht
  have hf_conv : ConvexOn ℝ Set.univ P.obj :=
    convexOn_of_isStronglyConvex hasp.1 hasp.2.2.2.2.1
  have hjens_z := convexOn_weighted_sum_le (P.convexOn_lagrangian_fst hf_conv w) k
    (fun _ ↦ 1) hγ_nonneg hγ_pos (fun j ↦ (traj (j + 1)).z)
  have hjens_w := convexOn_weighted_sum_le (P.convexOn_neg_lagrangian_snd z) k
    (fun _ ↦ 1) hγ_nonneg hγ_pos (fun j ↦ (traj (j + 1)).w)
  simp only [hγ_sum, one_smul, one_mul] at hjens_z hjens_w
  have hsum_split : ∑ j ∈ Finset.range k,
      (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) =
      (∑ j ∈ Finset.range k, P.lagrangian (traj (j + 1)).z w) +
        (∑ j ∈ Finset.range k, -P.lagrangian z (traj (j + 1)).w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomb : P.lagrangian zBar w - P.lagrangian z wBar ≤
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) := by
    have hz1' : P.lagrangian zBar w ≤ (k : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k, P.lagrangian (traj (j + 1)).z w := hjens_z
    have hw1' : -P.lagrangian z wBar ≤ (k : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k, -P.lagrangian z (traj (j + 1)).w := hjens_w
    rw [hsum_split, mul_add]
    linarith
  have hdiv : (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
      (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) ≤ V1 z w / k := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_gap (by positivity)
  exact hcomb.trans hdiv

/-- PIPG `O(1/k)` ergodic convergence for convex objectives (`μ = 0`, matrix operator-norm form
with `‖P.constraintMatrix‖² ≤ σ` and `0 < β σ + λ`). -/
theorem pipg_convex_rate [DecidableEq n] (P : ConicProblem n m) {lam sigma beta : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions 0 lam zStar wStar)
    (hsigma : ‖P.constraintMatrix‖ ^ 2 ≤ sigma)
    (hbeta : 0 < beta) (hsig_pos : 0 < beta * sigma + lam)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain) (v1 : EuclideanSpace ℝ m)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℝ := 1 / (beta * sigma + lam)
    let traj := P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1
    let zTilde : EuclideanSpace ℝ n := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj j).z
    let zBar : EuclideanSpace ℝ n := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ m := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj (j + 1)).w
    let V1 := fun z w ↦ (1 / (2 * alpha)) * ‖z1 - z‖ ^ 2 + (1 / (2 * beta)) * ‖v1 - w‖ ^ 2
    zTilde ∈ P.domain ∧ zBar ∈ P.domain ∧ wBar ∈ P.polarCone ∧
      P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤ V1 zStar wStar / (beta * k) ∧
      ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
        P.lagrangian zBar w - P.lagrangian z wBar ≤ V1 z w / k :=
  P.pipg_convex_rate_of_norm_bound hasp (P.norm_applyMatrix_sq_le hsigma) hbeta hsig_pos hz1 v1 hk

/-- `O(1/k)` primal-dual gap and constraint-violation convergence for constant-step `PDHGc`:
for any `(z_P^1, w_P^1) ∈ D × K°`, initializing PIPG at `(z_P^1, v^1)` with
`v^1 = w_P^1 - β (H z_P^1 - g)` gives `z_PDHGc^j = z_PIPG^j` and `w_PDHGc^j = w_PIPG^{j+1}`, so the
ergodic averages of `PDHGc` satisfy the exact `O(1/k)` convergence bounds of `pipg_convex_rate`. -/
theorem pdhgc_convex_rate [DecidableEq n] (P : ConicProblem n m) {lam sigma beta : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions 0 lam zStar wStar)
    (hsigma : ‖P.constraintMatrix‖ ^ 2 ≤ sigma)
    (hbeta : 0 < beta) (hsig_pos : 0 < beta * sigma + lam)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain)
    {w1 : EuclideanSpace ℝ m} (hw1 : w1 ∈ P.polarCone)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℝ := 1 / (beta * sigma + lam)
    let traj := P.pdhgcIter alpha beta z1 w1
    let zTilde : EuclideanSpace ℝ n := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj j).z
    let zBar : EuclideanSpace ℝ n := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ m := (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (traj j).w
    let v1 : EuclideanSpace ℝ m := w1 - beta • (P.applyMatrix z1 - P.constraintVec)
    let V1 := fun z w ↦ (1 / (2 * alpha)) * ‖z1 - z‖ ^ 2 + (1 / (2 * beta)) * ‖v1 - w‖ ^ 2
    zTilde ∈ P.domain ∧ zBar ∈ P.domain ∧ wBar ∈ P.polarCone ∧
      P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤ V1 zStar wStar / (beta * k) ∧
      ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
        P.lagrangian zBar w - P.lagrangian z wBar ≤ V1 z w / k := by
  intro alpha traj zTilde zBar wBar v1 V1
  have hpipg := P.pipg_convex_rate hasp hsigma hbeta hsig_pos hz1 v1 hk
  have hz_eq : ∀ j : ℕ, (traj j).z =
      (P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 j).z :=
    fun j ↦ (P.pdhgc_eq_pipg_const alpha beta z1 hw1 j).1
  have hw_eq : ∀ j : ℕ, (traj j).w =
      (P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 (j + 1)).w :=
    fun j ↦ (P.pdhgc_eq_pipg_const alpha beta z1 hw1 j).2
  have hzT_eq : zTilde = (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k,
      (P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 j).z :=
    congrArg ((k : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ hz_eq j)
  have hzB_eq : zBar = (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k,
      (P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 (j + 1)).z :=
    congrArg ((k : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ hz_eq (j + 1))
  have hwB_eq : wBar = (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k,
      (P.pipgIter (fun _ ↦ alpha) (fun _ ↦ beta) z1 v1 (j + 1)).w :=
    congrArg ((k : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ hw_eq j)
  rw [hzT_eq, hzB_eq, hwB_eq]
  exact hpipg

/-! ### `Theorem \ref{thm: strongly convex}` (`O(1/k^3)` & `O(1/k^2)` bounds) -/

private lemma sum_stronglyConvex_dist_weights (k : ℕ) :
    3 * ∑ j ∈ Finset.range k, ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) =
      (k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_stronglyConvex_gap_weights (k : ℕ) (kappa : ℝ) :
    2 * ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) =
      (k : ℝ) * ((k : ℝ) + 1 + 4 * kappa) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma pipg_stronglyConvex_telescope (P : ConicProblem n m) {mu lam sigma : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hmu_pos : 0 < mu) (hsigma_pos : 0 < sigma)
    (hsigma : ∀ u : EuclideanSpace ℝ n, ‖P.applyMatrix u‖ ^ 2 ≤ sigma * ‖u‖ ^ 2)
    (z1 : EuclideanSpace ℝ n) (v1 : EuclideanSpace ℝ m) (k : ℕ)
    {z : EuclideanSpace ℝ n} (hz : z ∈ P.domain)
    {w : EuclideanSpace ℝ m} (hw : w ∈ P.polarCone) :
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let kappa : ℝ := lam / mu
    let traj := P.pipgIter alpha beta z1 v1
    let V1 : EuclideanSpace ℝ n → EuclideanSpace ℝ m → ℝ :=
      fun u v ↦ ((mu + 2 * lam) / 4) * ‖z1 - u‖ ^ 2 + (sigma / mu) * ‖v1 - v‖ ^ 2
    ∑ j ∈ Finset.range k,
      ((((j + 1 : ℕ) : ℝ) + 2 * kappa) *
          (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) +
        ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
          P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) ≤
      2 * kappa * V1 z w := by
  intro alpha beta kappa traj V1
  have hlam_nonneg : 0 ≤ lam := hasp.2.2.1.trans hasp.2.2.2.1
  have hkappa_ge_one : 1 ≤ kappa := by
    have hmulam : mu ≤ lam := hasp.2.2.2.1
    rw [show kappa = lam / mu from rfl, le_div_iff₀ hmu_pos]
    linarith
  have hkappa_pos : 0 < kappa := lt_of_lt_of_le zero_lt_one hkappa_ge_one
  have hpos : ∀ j : ℕ, 0 < alpha j ∧ 0 < beta j := fun j ↦ by
    dsimp only [alpha, beta]
    refine ⟨div_pos two_pos (by positivity), div_pos (by positivity) (by positivity)⟩
  have hstep : ∀ j : ℕ, alpha j * (lam + sigma * beta j) = 1 := fun j ↦ by
    dsimp only [alpha, beta]
    have hden : ((j + 2 : ℕ) : ℝ) * mu + 2 * lam ≠ 0 := by positivity
    field_simp [hsigma_pos.ne', hden]
    ring
  let αPrev : ℕ → ℝ := fun j ↦ 2 / (((j + 1 : ℕ) : ℝ) * mu + 2 * lam)
  let βPrev : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * mu / (2 * sigma)
  let V : ℕ → ℝ := fun j ↦
    (1 / (2 * αPrev j)) * ‖(traj j).z - z‖ ^ 2 + (1 / (2 * βPrev j)) * ‖(traj j).v - w‖ ^ 2
  have h_step_weighted : ∀ j : ℕ,
      (((j + 1 : ℕ) : ℝ) + 2 * kappa) *
          (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) +
        ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
          P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
        (((j : ℝ) + 2 * kappa)) * V j - (((j + 1 : ℕ) : ℝ) + 2 * kappa) * V (j + 1) := by
    intro j
    have hlem := P.pipg_iteration_inequality_of_norm_bound hasp hsigma alpha beta z1 v1 j
      (hpos j).1 (hpos j).2 (hstep j) hz hw
    dsimp only at hlem
    have hwt_pos : 0 ≤ ((j + 1 : ℕ) : ℝ) + 2 * kappa := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlem hwt_pos
    have h_lhs_β : (((j + 1 : ℕ) : ℝ) + 2 * kappa) *
        (beta j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) =
        ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
          P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) := by
      dsimp only [beta]
      ring
    have h_α_id : (((j + 1 : ℕ) : ℝ) + 2 * kappa) * (1 / (2 * alpha j) - mu / 2) =
        ((j : ℝ) + 2 * kappa) * (1 / (2 * αPrev j)) := by
      dsimp only [alpha, αPrev, kappa]
      push_cast
      field_simp [hmu_pos.ne']
      ring
    have h_β_le : (((j + 1 : ℕ) : ℝ) + 2 * kappa) * (1 / (2 * beta j)) ≤
        ((j : ℝ) + 2 * kappa) * (1 / (2 * βPrev j)) := by
      have h_diff : ((j : ℝ) + 2 * kappa) * (1 / (2 * βPrev j)) -
          (((j + 1 : ℕ) : ℝ) + 2 * kappa) * (1 / (2 * beta j)) =
          (2 * kappa - 1) * sigma / ((((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * mu) := by
        dsimp only [beta, βPrev]
        push_cast
        field_simp [hmu_pos.ne', hsigma_pos.ne']
        ring
      have h_nn : 0 ≤ (2 * kappa - 1) * sigma /
          ((((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * mu) := by
        apply div_nonneg
        · exact mul_nonneg (by linarith) hsigma_pos.le
        · positivity
      linarith
    have h_norm_v_nn : 0 ≤ ‖(traj j).v - w‖ ^ 2 := sq_nonneg _
    have h_v_le : (((j + 1 : ℕ) : ℝ) + 2 * kappa) *
        ((1 / (2 * alpha j) - mu / 2) * ‖(traj j).z - z‖ ^ 2 +
          (1 / (2 * beta j)) * ‖(traj j).v - w‖ ^ 2) ≤
        ((j : ℝ) + 2 * kappa) * V j := by
      dsimp only [V]
      have h1 : (((j + 1 : ℕ) : ℝ) + 2 * kappa) * (1 / (2 * alpha j) - mu / 2) *
          ‖(traj j).z - z‖ ^ 2 =
          ((j : ℝ) + 2 * kappa) * (1 / (2 * αPrev j)) * ‖(traj j).z - z‖ ^ 2 := by
        rw [h_α_id]
      have h2 : (((j + 1 : ℕ) : ℝ) + 2 * kappa) * (1 / (2 * beta j)) *
          ‖(traj j).v - w‖ ^ 2 ≤
          ((j : ℝ) + 2 * kappa) * (1 / (2 * βPrev j)) * ‖(traj j).v - w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h_β_le h_norm_v_nn
      linarith
    have h_next : (((j + 1 : ℕ) : ℝ) + 2 * kappa) *
        ((1 / (2 * alpha j)) * ‖(traj (j + 1)).z - z‖ ^ 2 +
          (1 / (2 * beta j)) * ‖(traj (j + 1)).v - w‖ ^ 2) =
        (((j + 1 : ℕ) : ℝ) + 2 * kappa) * V (j + 1) := by
      dsimp only [V]
    linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.range k) fun j _ ↦ h_step_weighted j
  let T : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 * kappa) * V j
  have hT_sub : ∀ j : ℕ, T j - T (j + 1) =
      ((j : ℝ) + 2 * kappa) * V j - (((j + 1 : ℕ) : ℝ) + 2 * kappa) * V (j + 1) :=
    fun j ↦ by simp [T]
  have hsum_tel : ∑ j ∈ Finset.range k,
      (((j : ℝ) + 2 * kappa) * V j - (((j + 1 : ℕ) : ℝ) + 2 * kappa) * V (j + 1)) =
      T 0 - T k := by
    calc
      ∑ j ∈ Finset.range k,
          (((j : ℝ) + 2 * kappa) * V j - (((j + 1 : ℕ) : ℝ) + 2 * kappa) * V (j + 1))
        = ∑ j ∈ Finset.range k, (T j - T (j + 1)) :=
            Finset.sum_congr rfl fun j _ ↦ (hT_sub j).symm
      _ = T 0 - T k := Finset.sum_range_sub' T k
  rw [hsum_tel] at hsum_le
  have hTk_nonneg : 0 ≤ T k := by
    have hαk : 0 < αPrev k := by dsimp [αPrev]; positivity
    have hβk : 0 < βPrev k := by dsimp [βPrev]; positivity
    have hVk : 0 ≤ V k := by dsimp [V]; positivity
    exact mul_nonneg (by positivity) hVk
  have hT0 : T 0 = 2 * kappa * V1 z w := by
    have hV0 : V 0 = V1 z w := by
      dsimp only [V, V1, αPrev, βPrev]
      simp only [traj, pipgIter_zero, zero_add]
      field_simp [hmu_pos.ne', hsigma_pos.ne']
      ring
    simp only [T, Nat.cast_zero, zero_add, hV0]
  linarith

/-- PIPG `O(1/k^3)` constraint-violation and `(j + 2κ)`-weighted `O(1/k^2)` primal-dual gap bounds
for strongly convex objectives (operator-action bound form):
under `P.Assumptions mu lam zStar wStar` with `μ > 0`, `0 < σ`, `‖H u‖² ≤ σ ‖u‖²`,
`α^j = 2 / ((j + 1) μ + 2 λ)` (`0`-based `2 / ((j + 2) μ + 2 λ)`),
`β^j = (j + 1) μ / (2 σ)` (`0`-based `(j + 2) μ / (2 σ)`), `κ = λ / μ ≥ 1`,
and `V^1(z, w) = ((μ + 2 λ)/4) ‖z^1 - z‖² + (σ / μ) ‖v^1 - w‖²`:
- `z̃^k = (3 / (k (k² + 6k + 11))) ∑_{j=1}^k (j + 1)(j + 2) z^j ∈ D` satisfies the verbatim
  `O(1/k^3)` bound `d_K(H z̃^k - g) ≤ 12 λ σ V^1(z⋆, w⋆) / (μ² k (k² + 6k + 11))`.
- Using the exact `(j + 2κ)` weights from the telescoping sum,
  `ẑ^k = (2 / (k (k + 1 + 4κ))) ∑_{j=1}^k (j + 2κ) z^{j+1} ∈ D` and
  `ŵ^k = (2 / (k (k + 1 + 4κ))) ∑_{j=1}^k (j + 2κ) w^{j+1} ∈ K°` satisfy
  `L(ẑ^k, w) - L(z, ŵ^k) ≤ (4 λ / (k ((k + 1) μ + 4 λ))) V^1(z, w)` for all `z ∈ D, w ∈ K°`. -/
theorem pipg_stronglyConvex_rate_of_norm_bound (P : ConicProblem n m) {mu lam sigma : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hmu_pos : 0 < mu) (hsigma_pos : 0 < sigma)
    (hsigma : ∀ u : EuclideanSpace ℝ n, ‖P.applyMatrix u‖ ^ 2 ≤ sigma * ‖u‖ ^ 2)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain) (v1 : EuclideanSpace ℝ m)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let kappa : ℝ := lam / mu
    let traj := P.pipgIter alpha beta z1 v1
    let zTilde : EuclideanSpace ℝ n :=
      (3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11))) •
        ∑ j ∈ Finset.range k, (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) • (traj j).z
    let zHat : EuclideanSpace ℝ n :=
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) •
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) • (traj (j + 1)).z
    let wHat : EuclideanSpace ℝ m :=
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) •
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ n → EuclideanSpace ℝ m → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖z1 - z‖ ^ 2 + (sigma / mu) * ‖v1 - w‖ ^ 2
    zTilde ∈ P.domain ∧ zHat ∈ P.domain ∧ wHat ∈ P.polarCone ∧
      P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤
        12 * lam * sigma * V1 zStar wStar / (mu ^ 2 * k * ((k : ℝ) ^ 2 + 6 * k + 11)) ∧
      ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
        P.lagrangian zHat w - P.lagrangian z wHat ≤
          4 * lam * V1 z w / (k * ((k + 1 : ℝ) * mu + 4 * lam)) := by
  intro alpha beta kappa traj zTilde zHat wHat V1
  have hkappa_ge_one : 1 ≤ kappa := by
    have hmulam : mu ≤ lam := hasp.2.2.2.1
    rw [show kappa = lam / mu from rfl, le_div_iff₀ hmu_pos]
    linarith
  have hkappa_pos : 0 < kappa := lt_of_lt_of_le zero_lt_one hkappa_ge_one
  have hlam_pos : 0 < lam := lt_of_lt_of_le hmu_pos hasp.2.2.2.1
  have hDclosed : IsClosed P.domain := hasp.2.2.2.2.2.2.1
  have hDconv : Convex ℝ P.domain := hasp.2.2.2.2.2.2.2.1
  have hz_mem : ∀ j : ℕ, (traj j).z ∈ P.domain :=
    P.pipgIter_z_mem hDclosed hDconv alpha beta hz1 v1
  have hw_mem : ∀ j : ℕ, (traj (j + 1)).w ∈ P.polarCone :=
    fun j ↦ P.pipgIter_succ_w_mem alpha beta z1 v1 j
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let wD : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)
  have hwD_nonneg : ∀ j < k, 0 ≤ wD j := fun j _ ↦ by dsimp [wD]; positivity
  have hwD_sum : ∑ j ∈ Finset.range k, wD j =
      (k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11) / 3 := by
    have hs := sum_stronglyConvex_dist_weights k
    dsimp only [wD]
    linarith
  have hwD_pos : 0 < ∑ j ∈ Finset.range k, wD j := by
    rw [hwD_sum]
    positivity
  have hwD_inv : (∑ j ∈ Finset.range k, wD j)⁻¹ =
      3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11)) := by
    rw [hwD_sum, inv_div]
  let wG : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) + 2 * kappa
  have hwG_nonneg : ∀ j < k, 0 ≤ wG j := fun j _ ↦ by dsimp [wG]; positivity
  have hwG_sum : ∑ j ∈ Finset.range k, wG j =
      (k : ℝ) * ((k : ℝ) + 1 + 4 * kappa) / 2 := by
    have hs := sum_stronglyConvex_gap_weights k kappa
    dsimp only [wG]
    linarith
  have hwG_pos : 0 < ∑ j ∈ Finset.range k, wG j := by
    rw [hwG_sum]
    positivity
  have hwG_inv : (∑ j ∈ Finset.range k, wG j)⁻¹ =
      2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa)) := by
    rw [hwG_sum, inv_div]
  have hzTilde_mem : zTilde ∈ P.domain := by
    have hm := weighted_sum_mem_convex hDconv k wD hwD_nonneg hwD_pos (fun j ↦ (traj j).z)
      (fun j _ ↦ hz_mem j)
    rwa [hwD_inv] at hm
  have hzHat_mem : zHat ∈ P.domain := by
    have hm := weighted_sum_mem_convex hDconv k wG hwG_nonneg hwG_pos (fun j ↦ (traj (j + 1)).z)
      (fun j _ ↦ hz_mem (j + 1))
    rwa [hwG_inv] at hm
  have hwHat_mem : wHat ∈ P.polarCone := by
    have hm := weighted_sum_mem_polarCone P k wG hwG_nonneg hwG_pos (fun j ↦ (traj (j + 1)).w)
      (fun j _ ↦ hw_mem j)
    rwa [hwG_inv] at hm
  have htel : ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
      ∑ j ∈ Finset.range k,
        ((((j + 1 : ℕ) : ℝ) + 2 * kappa) *
            (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) +
          ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
            P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) ≤
        2 * kappa * V1 z w :=
    fun z hz w hw ↦
      P.pipg_stronglyConvex_telescope hasp hmu_pos hsigma_pos hsigma z1 v1 k hz hw
  have hdist_bound : P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤
      12 * lam * sigma * V1 zStar wStar / (mu ^ 2 * k * ((k : ℝ) ^ 2 + 6 * k + 11)) := by
    have hzStar : zStar ∈ P.domain := hasp.2.2.2.2.2.2.2.2.1
    have hwStar : wStar ∈ P.polarCone := hasp.2.2.2.2.2.2.2.2.2.1
    have hsaddle := hasp.2.2.2.2.2.2.2.2.2.2
    have ht := htel zStar hzStar wStar hwStar
    have hgap_nonneg : ∀ j : ℕ, 0 ≤ (((j + 1 : ℕ) : ℝ) + 2 * kappa) *
        (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) := by
      intro j
      have hsp := hsaddle (traj (j + 1)).z (hz_mem (j + 1)) (traj (j + 1)).w (hw_mem j)
      exact mul_nonneg (by positivity) (by linarith)
    have hdist_mono : ∀ j : ℕ,
        (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) * mu / (2 * sigma)) *
          P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
          ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
            P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) := by
      intro j
      have hqd_nn := P.quadDist_nonneg (P.applyMatrix (traj j).z - P.constraintVec)
      have hcmp : ((j + 3 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 2 * kappa := by
        push_cast
        linarith
      have hcoef : ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) * mu / (2 * sigma) ≤
          ((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu / (2 * sigma) := by
        gcongr
      exact mul_le_mul_of_nonneg_right hcoef hqd_nn
    have hsum_dist : (mu / (2 * sigma)) * ∑ j ∈ Finset.range k,
        wD j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
        2 * kappa * V1 zStar wStar := by
      have hle : ∑ j ∈ Finset.range k,
          (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) * mu / (2 * sigma)) *
            P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
          2 * kappa * V1 zStar wStar := by
        have h1 : ∑ j ∈ Finset.range k,
            (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) * mu / (2 * sigma)) *
              P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
            ∑ j ∈ Finset.range k,
              ((((j + 1 : ℕ) : ℝ) + 2 * kappa) *
                  (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) +
                ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
                  P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) :=
          Finset.sum_le_sum fun j _ ↦
            (hdist_mono j).trans (le_add_of_nonneg_left (hgap_nonneg j))
        exact h1.trans ht
      have heq : (mu / (2 * sigma)) * ∑ j ∈ Finset.range k,
          wD j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) =
          ∑ j ∈ Finset.range k,
            (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) * mu / (2 * sigma)) *
              P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [wD]
        ring
      rwa [heq]
    have hjens := convexOn_weighted_sum_le P.convexOn_quadDist_comp k wD hwD_nonneg hwD_pos
      (fun j ↦ (traj j).z)
    rw [hwD_inv] at hjens
    change P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤
        (3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11))) * ∑ j ∈ Finset.range k,
          wD j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) at hjens
    have hsum_le2 : ∑ j ∈ Finset.range k,
        wD j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) ≤
        4 * sigma * kappa * V1 zStar wStar / mu := by
      have hmul := mul_le_mul_of_nonneg_left hsum_dist (by positivity : 0 ≤ 2 * sigma / mu)
      have hlhs : 2 * sigma / mu * ((mu / (2 * sigma)) * ∑ j ∈ Finset.range k,
          wD j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) =
          ∑ j ∈ Finset.range k,
            wD j * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) := by
        field_simp [hmu_pos.ne', hsigma_pos.ne']
      have hrhs : 2 * sigma / mu * (2 * kappa * V1 zStar wStar) =
          4 * sigma * kappa * V1 zStar wStar / mu := by ring
      linarith
    have hmul3 := mul_le_mul_of_nonneg_left hsum_le2
      (by positivity : 0 ≤ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11)))
    have hrhs3 : 3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11)) *
        (4 * sigma * kappa * V1 zStar wStar / mu) =
        12 * lam * sigma * V1 zStar wStar / (mu ^ 2 * k * ((k : ℝ) ^ 2 + 6 * k + 11)) := by
      dsimp only [kappa]
      field_simp [hmu_pos.ne', hk_pos.ne']
      ring
    linarith
  refine ⟨hzTilde_mem, hzHat_mem, hwHat_mem, hdist_bound, fun z hz w hw ↦ ?_⟩
  have ht := htel z hz w hw
  have hqd_nn : ∀ j : ℕ,
      0 ≤ ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
        P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) :=
    fun j ↦ mul_nonneg (by positivity) (P.quadDist_nonneg _)
  have hsum_gap : ∑ j ∈ Finset.range k,
      wG j * (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) ≤
      2 * kappa * V1 z w := by
    have hle : ∑ j ∈ Finset.range k,
        wG j * (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) ≤
        ∑ j ∈ Finset.range k,
          ((((j + 1 : ℕ) : ℝ) + 2 * kappa) *
              (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) +
            ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
              P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) :=
      Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_right (hqd_nn j)
    exact hle.trans ht
  have hf_conv : ConvexOn ℝ Set.univ P.obj :=
    convexOn_of_isStronglyConvex hasp.1 hasp.2.2.2.2.1
  have hjens_z := convexOn_weighted_sum_le (P.convexOn_lagrangian_fst hf_conv w) k wG hwG_nonneg
    hwG_pos (fun j ↦ (traj (j + 1)).z)
  have hjens_w := convexOn_weighted_sum_le (P.convexOn_neg_lagrangian_snd z) k wG hwG_nonneg
    hwG_pos (fun j ↦ (traj (j + 1)).w)
  rw [hwG_inv] at hjens_z hjens_w
  change P.lagrangian zHat w ≤ (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) *
      ∑ j ∈ Finset.range k, wG j * P.lagrangian (traj (j + 1)).z w at hjens_z
  change -P.lagrangian z wHat ≤ (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) *
      ∑ j ∈ Finset.range k, wG j * (-P.lagrangian z (traj (j + 1)).w) at hjens_w
  have hsum_split : ∑ j ∈ Finset.range k,
      wG j * (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) =
      (∑ j ∈ Finset.range k, wG j * P.lagrangian (traj (j + 1)).z w) +
        (∑ j ∈ Finset.range k, wG j * (-P.lagrangian z (traj (j + 1)).w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomb : P.lagrangian zHat w - P.lagrangian z wHat ≤
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) *
        ∑ j ∈ Finset.range k,
          wG j * (P.lagrangian (traj (j + 1)).z w - P.lagrangian z (traj (j + 1)).w) := by
    rw [hsum_split, mul_add]
    linarith
  have hmul_gap := mul_le_mul_of_nonneg_left hsum_gap
    (by positivity : 0 ≤ 2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa)))
  have hrhs_gap : 2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa)) * (2 * kappa * V1 z w) =
      4 * lam * V1 z w / (k * ((k + 1 : ℝ) * mu + 4 * lam)) := by
    dsimp only [kappa]
    have hden_pos : 0 < (k + 1 : ℝ) * mu + 4 * lam := by positivity
    field_simp [hmu_pos.ne', hk_pos.ne', hden_pos.ne']
    ring
  linarith

/-- PIPG `O(1/k^3)` constraint-violation and `(j + 2κ)`-weighted `O(1/k^2)` primal-dual gap bounds
for strongly convex objectives (matrix operator-norm form with `‖P.constraintMatrix‖² < σ` and
`0 < μ`). -/
theorem pipg_stronglyConvex_rate [DecidableEq n] (P : ConicProblem n m) {mu lam sigma : ℝ}
    {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hmu_pos : 0 < mu) (hsigma : ‖P.constraintMatrix‖ ^ 2 < sigma)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain) (v1 : EuclideanSpace ℝ m)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let kappa : ℝ := lam / mu
    let traj := P.pipgIter alpha beta z1 v1
    let zTilde : EuclideanSpace ℝ n :=
      (3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11))) •
        ∑ j ∈ Finset.range k, (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) • (traj j).z
    let zHat : EuclideanSpace ℝ n :=
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) •
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) • (traj (j + 1)).z
    let wHat : EuclideanSpace ℝ m :=
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) •
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ n → EuclideanSpace ℝ m → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖z1 - z‖ ^ 2 + (sigma / mu) * ‖v1 - w‖ ^ 2
    zTilde ∈ P.domain ∧ zHat ∈ P.domain ∧ wHat ∈ P.polarCone ∧
      P.quadDist (P.applyMatrix zTilde - P.constraintVec) ≤
        12 * lam * sigma * V1 zStar wStar / (mu ^ 2 * k * ((k : ℝ) ^ 2 + 6 * k + 11)) ∧
      ∀ z ∈ P.domain, ∀ w ∈ P.polarCone,
        P.lagrangian zHat w - P.lagrangian z wHat ≤
          4 * lam * V1 z w / (k * ((k + 1 : ℝ) * mu + 4 * lam)) :=
  P.pipg_stronglyConvex_rate_of_norm_bound hasp hmu_pos
    (lt_of_le_of_lt (sq_nonneg _) hsigma)
    (P.norm_applyMatrix_sq_le hsigma.le) hz1 v1 hk

/-- Verbatim `(j + 2)`-weighted `O(1/k^2)` primal-dual gap bound for strongly convex PIPG
evaluated at the saddle point `(z⋆, w⋆)` (operator-action bound form): since every iterate gap
`L(z^{j+1}, w⋆) - L(z⋆, w^{j+1})` is nonnegative at a saddle point, the `(j + 2)`-weighted
ergodic averages `z̄^k = (2 / (k (k + 5))) ∑_{j=1}^k (j + 2) z^{j+1}` and
`w̄^k = (2 / (k (k + 5))) ∑_{j=1}^k (j + 2) w^{j+1}` belong to `D` and `K°` and satisfy
`0 ≤ L(z̄^k, w⋆) - L(z⋆, w̄^k) ≤ 4 λ V^1(z⋆, w⋆) / (μ k (k + 5))`. -/
theorem pipg_stronglyConvex_saddlePoint_gap_of_norm_bound (P : ConicProblem n m)
    {mu lam sigma : ℝ} {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hmu_pos : 0 < mu) (hsigma_pos : 0 < sigma)
    (hsigma : ∀ u : EuclideanSpace ℝ n, ‖P.applyMatrix u‖ ^ 2 ≤ sigma * ‖u‖ ^ 2)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain) (v1 : EuclideanSpace ℝ m)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let traj := P.pipgIter alpha beta z1 v1
    let zBar : EuclideanSpace ℝ n :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ m :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ n → EuclideanSpace ℝ m → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖z1 - z‖ ^ 2 + (sigma / mu) * ‖v1 - w‖ ^ 2
    zBar ∈ P.domain ∧ wBar ∈ P.polarCone ∧
      0 ≤ P.lagrangian zBar wStar - P.lagrangian zStar wBar ∧
      P.lagrangian zBar wStar - P.lagrangian zStar wBar ≤
        4 * lam * V1 zStar wStar / (mu * k * ((k : ℝ) + 5)) := by
  intro alpha beta traj zBar wBar V1
  let kappa : ℝ := lam / mu
  have hkappa_ge_one : 1 ≤ kappa := by
    have hmulam : mu ≤ lam := hasp.2.2.2.1
    rw [show kappa = lam / mu from rfl, le_div_iff₀ hmu_pos]
    linarith
  have hDclosed : IsClosed P.domain := hasp.2.2.2.2.2.2.1
  have hDconv : Convex ℝ P.domain := hasp.2.2.2.2.2.2.2.1
  have hsaddle : P.IsSaddlePoint zStar wStar := hasp.2.2.2.2.2.2.2.2
  have hz_mem : ∀ j : ℕ, (traj j).z ∈ P.domain :=
    P.pipgIter_z_mem hDclosed hDconv alpha beta hz1 v1
  have hw_mem : ∀ j : ℕ, (traj (j + 1)).w ∈ P.polarCone :=
    fun j ↦ P.pipgIter_succ_w_mem alpha beta z1 v1 j
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let w2 : ℕ → ℝ := fun j ↦ ((j + 3 : ℕ) : ℝ)
  have hw2_nonneg : ∀ j < k, 0 ≤ w2 j := fun j _ ↦ by dsimp [w2]; positivity
  have hw2_sum : ∑ j ∈ Finset.range k, w2 j = (k : ℝ) * ((k : ℝ) + 5) / 2 := by
    have hs := sum_stronglyConvex_gap_weights k 1
    have heq : ∑ j ∈ Finset.range k, w2 j =
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w2]; push_cast; ring
    rw [heq, eq_div_iff two_ne_zero, mul_comm, hs]
    ring
  have hw2_pos : 0 < ∑ j ∈ Finset.range k, w2 j := by rw [hw2_sum]; positivity
  have hw2_inv : (∑ j ∈ Finset.range k, w2 j)⁻¹ = 2 / ((k : ℝ) * ((k : ℝ) + 5)) := by
    rw [hw2_sum, inv_div]
  have hzBar_mem : zBar ∈ P.domain := by
    have hm := weighted_sum_mem_convex hDconv k w2 hw2_nonneg hw2_pos (fun j ↦ (traj (j + 1)).z)
      (fun j _ ↦ hz_mem (j + 1))
    rwa [hw2_inv] at hm
  have hwBar_mem : wBar ∈ P.polarCone := by
    have hm := weighted_sum_mem_polarCone P k w2 hw2_nonneg hw2_pos (fun j ↦ (traj (j + 1)).w)
      (fun j _ ↦ hw_mem j)
    rwa [hw2_inv] at hm
  have htel := P.pipg_stronglyConvex_telescope hasp hmu_pos hsigma_pos hsigma z1 v1 k
    hsaddle.1 hsaddle.2.1
  have hsum_gap : ∑ j ∈ Finset.range k,
      w2 j * (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) ≤
      2 * kappa * V1 zStar wStar := by
    have hle : ∑ j ∈ Finset.range k,
        w2 j * (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) ≤
        ∑ j ∈ Finset.range k,
          ((((j + 1 : ℕ) : ℝ) + 2 * kappa) *
              (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) +
            ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) / (2 * sigma)) *
              P.quadDist (P.applyMatrix (traj j).z - P.constraintVec)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hgap_nn := P.primalDualGap_nonneg_of_isSaddlePoint hsaddle (hz_mem (j + 1)) (hw_mem j)
      have hwt_le : w2 j ≤ ((j + 1 : ℕ) : ℝ) + 2 * kappa := by
        dsimp only [w2]; push_cast; linarith
      have hqd_nn : 0 ≤ ((((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * kappa) * mu) /
          (2 * sigma)) * P.quadDist (P.applyMatrix (traj j).z - P.constraintVec) :=
        mul_nonneg (by positivity) (P.quadDist_nonneg _)
      exact (mul_le_mul_of_nonneg_right hwt_le hgap_nn).trans (le_add_of_nonneg_right hqd_nn)
    exact hle.trans htel
  have hf_conv : ConvexOn ℝ Set.univ P.obj :=
    convexOn_of_isStronglyConvex hasp.1 hasp.2.2.2.2.1
  have hjens_z := convexOn_weighted_sum_le (P.convexOn_lagrangian_fst hf_conv wStar) k w2
    hw2_nonneg hw2_pos (fun j ↦ (traj (j + 1)).z)
  have hjens_w := convexOn_weighted_sum_le (P.convexOn_neg_lagrangian_snd zStar) k w2
    hw2_nonneg hw2_pos (fun j ↦ (traj (j + 1)).w)
  rw [hw2_inv] at hjens_z hjens_w
  change P.lagrangian zBar wStar ≤ (2 / ((k : ℝ) * ((k : ℝ) + 5))) *
      ∑ j ∈ Finset.range k, w2 j * P.lagrangian (traj (j + 1)).z wStar at hjens_z
  change -P.lagrangian zStar wBar ≤ (2 / ((k : ℝ) * ((k : ℝ) + 5))) *
      ∑ j ∈ Finset.range k, w2 j * (-P.lagrangian zStar (traj (j + 1)).w) at hjens_w
  have hsum_split : ∑ j ∈ Finset.range k,
      w2 j * (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) =
      (∑ j ∈ Finset.range k, w2 j * P.lagrangian (traj (j + 1)).z wStar) +
        (∑ j ∈ Finset.range k, w2 j * (-P.lagrangian zStar (traj (j + 1)).w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomb : P.lagrangian zBar wStar - P.lagrangian zStar wBar ≤
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) *
        ∑ j ∈ Finset.range k,
          w2 j * (P.lagrangian (traj (j + 1)).z wStar - P.lagrangian zStar (traj (j + 1)).w) := by
    rw [hsum_split, mul_add]
    linarith
  have hmul_gap := mul_le_mul_of_nonneg_left hsum_gap
    (by positivity : 0 ≤ 2 / ((k : ℝ) * ((k : ℝ) + 5)))
  have hrhs_gap : 2 / ((k : ℝ) * ((k : ℝ) + 5)) * (2 * kappa * V1 zStar wStar) =
      4 * lam * V1 zStar wStar / (mu * k * ((k : ℝ) + 5)) := by
    dsimp only [kappa]
    field_simp [hmu_pos.ne', hk_pos.ne']
    ring
  exact ⟨hzBar_mem, hwBar_mem,
    P.primalDualGap_nonneg_of_isSaddlePoint hsaddle hzBar_mem hwBar_mem, by linarith⟩

/-- Verbatim `(j + 2)`-weighted `O(1/k^2)` primal-dual gap bound for strongly convex PIPG
evaluated at the saddle point `(z⋆, w⋆)` (matrix operator-norm form with
`‖P.constraintMatrix‖² < σ` and `0 < μ`). -/
theorem pipg_stronglyConvex_saddlePoint_gap [DecidableEq n] (P : ConicProblem n m)
    {mu lam sigma : ℝ} {zStar : EuclideanSpace ℝ n} {wStar : EuclideanSpace ℝ m}
    (hasp : P.Assumptions mu lam zStar wStar)
    (hmu_pos : 0 < mu) (hsigma : ‖P.constraintMatrix‖ ^ 2 < sigma)
    {z1 : EuclideanSpace ℝ n} (hz1 : z1 ∈ P.domain) (v1 : EuclideanSpace ℝ m)
    {k : ℕ} (hk : 0 < k) :
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let traj := P.pipgIter alpha beta z1 v1
    let zBar : EuclideanSpace ℝ n :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ m :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ n → EuclideanSpace ℝ m → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖z1 - z‖ ^ 2 + (sigma / mu) * ‖v1 - w‖ ^ 2
    zBar ∈ P.domain ∧ wBar ∈ P.polarCone ∧
      0 ≤ P.lagrangian zBar wStar - P.lagrangian zStar wBar ∧
      P.lagrangian zBar wStar - P.lagrangian zStar wBar ≤
        4 * lam * V1 zStar wStar / (mu * k * ((k : ℝ) + 5)) :=
  P.pipg_stronglyConvex_saddlePoint_gap_of_norm_bound hasp hmu_pos
    (lt_of_le_of_lt (sq_nonneg _) hsigma)
    (P.norm_applyMatrix_sq_le hsigma.le) hz1 v1 hk

/-! ### Non-degenerate intended-domain inhabitation witness -/

/-- Non-degenerate concrete witness showing that `ConicProblem.Assumptions` (with `0 < μ < λ`,
nontrivial domain `D`, non-diagonal matrix `H`, and nontrivial cone `K = nonnegOrthant (Fin 2)`)
is jointly inhabited on `EuclideanSpace ℝ (Fin 2)`:
`f(z) = (1/2)(z₀² + 2 z₁²)`, `H = [[1, 1], [0, 1]]`, `g = [2, 1]`,
`D = {z | 0 ≤ z₀ ∧ 0 ≤ z₁}`, `K = ℝ₊²`, with saddle point `z⋆ = [1, 1]`, `w⋆ = [-1, -1]`. -/
theorem nondegenerate_assumptions_witness :
    let obj : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * (z.ofLp 0 ^ 2 + 2 * z.ofLp 1 ^ 2)
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ !₂[z.ofLp 0, 2 * z.ofLp 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let g : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z.ofLp 0 ∧ 0 ≤ z.ofLp 1}
    let P : ConicProblem (Fin 2) (Fin 2) :=
      ⟨obj, grad, H, g, D, ProperCone.nonnegOrthant (Fin 2)⟩
    let zStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
    P.Assumptions 1 2 zStar wStar ∧ P.IsOptimal zStar := by
  intro obj grad H g D P zStar wStar
  have hdiff : ∀ z, HasGradientAt obj (grad z) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    rw [hasFDerivAt_iff_tendsto]
    have hdiff_id : ∀ y : EuclideanSpace ℝ (Fin 2),
        obj y - obj z - (innerSL ℝ (grad z)) (y - z) =
          (1 / 2 : ℝ) * ((y.ofLp 0 - z.ofLp 0) ^ 2 + 2 * (y.ofLp 1 - z.ofLp 1) ^ 2) := by
      intro y
      simp only [obj, grad, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    simp_rw [hdiff_id, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (1 / 2 : ℝ) * ((_ : ℝ) ^ 2 + 2 * (_ : ℝ) ^ 2))]
    have hbd : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖y - z‖⁻¹ * ((1 / 2 : ℝ) * ((y.ofLp 0 - z.ofLp 0) ^ 2 + 2 * (y.ofLp 1 - z.ofLp 1) ^ 2)) ≤
          ‖y - z‖ := by
      intro y
      rcases eq_or_ne y z with rfl | hne
      · simp
      · have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hsq : (y.ofLp 0 - z.ofLp 0) ^ 2 + (y.ofLp 1 - z.ofLp 1) ^ 2 = ‖y - z‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp [Real.norm_eq_abs]
        have hle : (1 / 2 : ℝ) * ((y.ofLp 0 - z.ofLp 0) ^ 2 + 2 * (y.ofLp 1 - z.ofLp 1) ^ 2) ≤
            ‖y - z‖ ^ 2 := by
          rw [← hsq]
          nlinarith [sq_nonneg (y.ofLp 0 - z.ofLp 0), sq_nonneg (y.ofLp 1 - z.ofLp 1)]
        rw [inv_mul_le_iff₀ hpos]
        linarith [show ‖y - z‖ * ‖y - z‖ = ‖y - z‖ ^ 2 from (sq _).symm]
    have htend : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - z‖) (nhds z) (nhds 0) := by
      simpa using (continuous_id.sub (continuous_const :
        Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ z)).norm.tendsto z
    refine squeeze_zero_norm' ?_ htend
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbd y
  have hcont : Continuous grad := by
    let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := grad
        map_add' := fun x y ↦ by
          ext i
          fin_cases i <;> simp [grad]; ring
        map_smul' := fun c x ↦ by
          ext i
          fin_cases i <;> simp [grad]; ring }
    exact T.continuous_of_finiteDimensional
  have hsc : IsStronglyConvex obj grad 1 := by
    refine ⟨zero_le_one, fun z z' ↦ ?_⟩
    rw [bregman_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [obj, grad, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z.ofLp 1 - z'.ofLp 1)]
  have hsm : IsSmooth obj grad 2 := by
    refine ⟨zero_le_two, fun z z' ↦ ?_⟩
    rw [bregman_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [obj, grad, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z.ofLp 0 - z'.ofLp 0)]
  have hDclosed : IsClosed D :=
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hDconv : Convex ℝ D := by
    intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have hzStar_mem : zStar ∈ D := by simp [D, zStar]
  have hwStar_mem : wStar ∈ P.polarCone := by
    rw [polarCone_def, ProperCone.mem_polar_iff]
    intro y hy
    have hy0 : 0 ≤ y.ofLp 0 := hy 0
    have hy1 : 0 ≤ y.ofLp 1 := hy 1
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      wStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have hHz_eq : P.applyMatrix zStar - P.constraintVec = 0 := by
    ext i
    fin_cases i <;>
      simp [P, H, g, zStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hsaddle : P.IsSaddlePoint zStar wStar := by
    refine ⟨hzStar_mem, hwStar_mem, fun z hz w hw ↦ ⟨?_, ?_⟩⟩
    · simp only [lagrangian_def, hHz_eq, inner_zero_left, add_zero, le_refl]
    · simp only [lagrangian_def, hHz_eq, inner_zero_left, add_zero]
      have hHz_eval : ⟪P.applyMatrix z - P.constraintVec, wStar⟫_ℝ =
          -(z.ofLp 0 + z.ofLp 1 - 2) - (z.ofLp 1 - 1) := by
        simp only [P, H, g, wStar, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
          RCLike.conj_to_real, applyMatrix_apply, WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec,
          dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hHz_eval]
      simp only [P, obj, zStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1 - 1)]
  refine ⟨⟨hdiff, hcont, zero_le_one, by norm_num, hsc, hsm, hDclosed, hDconv, hsaddle⟩, ?_⟩
  exact P.isOptimal_of_primalDualGap_nonpos hzStar_mem hwStar_mem fun z hz w hw ↦ by
    have hsp := hsaddle.2.2 z hz w hw
    linarith

end ConicProblem

end Papers.arxiv_2108_10260
