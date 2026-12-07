/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_11373.AtomIdentification
public import Papers.arxiv_2107_11373.FrobBridge

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Spectral Primal Retrieval, Hausdorff Error Bounds, and Complexity

Formalization of reduced spectral subproblems (asymmetric unconstrained and symmetric
positive-semidefinite constrained), truncated-SVD directed Hausdorff error bounds, conic
approximation of low-rank matrices, spectral primal-recovery objective bounds, `O(ε^{-4/r})`
iteration complexity across `(P₁)`–`(D₃)`, the `2 × 2` repeated-singular-value counterexample
showing necessity of an optimal spectral gap, and a concrete `3 × 3` joint non-vacuity witness.

## Main declarations

* **Reduced spectral subproblems**: `isConeRecoveredSol_essConeSpectralLp_iff`,
  `isConeRecoveredSol_essConeSymmSpectralLp_iff`.
* **Truncated-SVD Hausdorff error bounds**:
  `directedHausdorffDist_essConeSpectral_le_reducedSpectralAtoms`,
  `directedHausdorffDist_approxExposed_reducedSpectralAtoms_le`,
  `directedHausdorffDist_approxExposed_essConeSpectral_le`, `prop_svd_approx_score₁`,
  `prop_svd_approx_score₂`, `prop_svd_approx_score₃`.
* **Conic Hausdorff approximation**: `lemma_dist_to_sol`, `lemma_dist_to_sol_lp`.
* **Spectral primal-recovery objective bounds**: `spectralRecoveryConst`,
  `spectralRecoveryConst_def`, `prop_spectral₁`, `prop_spectral₂`, `prop_spectral₃`.
* **Spectral iteration complexity and gap necessity**: `not_coro_spectral_without_gap`,
  `coro_spectral₁`, `coro_spectral₂`, `coro_spectral₃`.
* **Joint spectral witness**: `exists_spectral_joint_witness_fin_three`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`):
* Section 6.2 (`\label{sec:spectral}`, `\eqref{eq:unsymm-recovered-soln}`,
  `\eqref{eq-spectral-reduced}`):
  `isConeRecoveredSol_essConeSpectralLp_iff`, `isConeRecoveredSol_essConeSymmSpectralLp_iff`.
* Section 6.2, Proposition 13 and Appendix E:
  `directedHausdorffDist_approxExposed_reducedSpectralAtoms_le`,
  `directedHausdorffDist_approxExposed_essConeSpectral_le`, `prop_svd_approx_score₁`,
  `prop_svd_approx_score₂`, `prop_svd_approx_score₃`.
* Appendix F, Lemma 19 and Section 6.2, Proposition 14: `lemma_dist_to_sol`,
  `lemma_dist_to_sol_lp`, `spectralRecoveryConst`,
  `prop_spectral₁`, `prop_spectral₂`, `prop_spectral₃`.
* Section 6.2, Corollary 15: `not_coro_spectral_without_gap`,
  `coro_spectral₁`, `coro_spectral₂`, `coro_spectral₃`,
  `exists_spectral_joint_witness_fin_three`.

## Formalization Notes

* In `arXiv:2107.11373v2`, Corollary 15 (`\label{coro:spectral}`, `main.tex:723–727`) omits the
  optimal singular-value gap condition `\sigma_1(M^*(Y^*)) > \sigma_{k+1}(M^*(Y^*))` needed to apply
  Proposition 14 along dual iterates `Y^{(t)} \to Y^*`. Without this gap,
  a concrete `2 × 2` problem (`not_coro_spectral_without_gap`) satisfies all stated hypotheses with
  `O(t^{-2})` dual objective convergence while `f(B - M(X^{(t)})) = 2 > 1 + 4⁻¹` at every iteration
  `t`. Adding `DStar.s ⟨k, hk⟩ < DStar.s ⟨0, _⟩` yields the polynomial `O(ε^{-4/r})` stopping bound
  (`coro_spectral₁`, `coro_spectral₂`, `coro_spectral₃`).
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_11373

/-! ### 1. Reduced Spectral Subproblems -/

section ReducedSpectralSubproblems

/-- Optimality of `toFrobLp m n (Uk * Chat * Vkᵀ)` over `essConeSpectralLp Uk Vk` is equivalent to
unconstrained minimization of `C ↦ f (B - M (toFrobLp m n (Uk * C * Vkᵀ)))` over `r × r` real
matrices. -/
theorem isConeRecoveredSol_essConeSpectralLp_iff {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) (M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F) (f : F → ℝ)
    (B : F) (Chat : Matrix (Fin r) (Fin r) ℝ) :
    IsConeRecoveredSol M f B (essConeSpectralLp Uk Vk) (toFrobLp m n (Uk * Chat * Vkᵀ)) ↔
      ∀ C : Matrix (Fin r) (Fin r) ℝ,
        f (B - M (toFrobLp m n (Uk * Chat * Vkᵀ))) ≤ f (B - M (toFrobLp m n (Uk * C * Vkᵀ))) := by
  rw [isConeRecoveredSol_iff, essConeSpectralLp_def]
  refine ⟨fun ⟨_, h⟩ C ↦ h _ ⟨Uk * C * Vkᵀ, mem_essConeSpectral_iff.2 ⟨C, rfl⟩, rfl⟩, fun h ↦
    ⟨⟨Uk * Chat * Vkᵀ, mem_essConeSpectral_iff.2 ⟨Chat, rfl⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨X, hX, rfl⟩; obtain ⟨C, rfl⟩ := mem_essConeSpectral_iff.1 hX; exact h C

/-- For positive-semidefinite `Chat`, optimality of `toFrobLp n n (Vk * Chat * Vkᵀ)` over
`essConeSymmSpectralLp Vk` is equivalent to minimizing `C ↦ f (B - M (toFrobLp n n (Vk * C * Vkᵀ)))`
over all positive-semidefinite `r × r` real matrices `C`. -/
theorem isConeRecoveredSol_essConeSymmSpectralLp_iff {n r : ℕ} {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] (Vk : Matrix (Fin n) (Fin r) ℝ)
    (M : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F) (f : F → ℝ) (B : F)
    {Chat : Matrix (Fin r) (Fin r) ℝ} (hChat : Chat.PosSemidef) :
    IsConeRecoveredSol M f B (essConeSymmSpectralLp Vk) (toFrobLp n n (Vk * Chat * Vkᵀ)) ↔
      ∀ C : Matrix (Fin r) (Fin r) ℝ, C.PosSemidef →
        f (B - M (toFrobLp n n (Vk * Chat * Vkᵀ))) ≤ f (B - M (toFrobLp n n (Vk * C * Vkᵀ))) := by
  rw [isConeRecoveredSol_iff, essConeSymmSpectralLp_def]
  refine ⟨fun ⟨_, h⟩ C hC ↦
    h _ ⟨Vk * C * Vkᵀ, mem_essConeSymmSpectral_iff.2 ⟨C, hC, rfl⟩, rfl⟩, fun h ↦
    ⟨⟨Vk * Chat * Vkᵀ, mem_essConeSymmSpectral_iff.2 ⟨Chat, hChat, rfl⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨X, hX, rfl⟩; obtain ⟨C, hC, rfl⟩ := mem_essConeSymmSpectral_iff.1 hX; exact h C hC

end ReducedSpectralSubproblems

/-! ### 2. Truncated-SVD Hausdorff Error Bounds -/

section TruncatedSVDBounds

private lemma sum_sq_mulVec_eq {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (p : Fin r → ℝ) : ∑ x : Fin m, (U *ᵥ p) x ^ 2 = ∑ j : Fin r, p j ^ 2 := by
  have h1 : ∀ x : Fin m, (U *ᵥ p) x ^ 2 = ∑ i, ∑ j, p i * p j * (U x i * U x j) := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∑ j, ∑ x, p i * p j * (U x i * U x j) =
      ∑ j, p i * p j * (if i = j then (1 : ℝ) else 0) := Finset.sum_congr rfl fun j _ ↦ by
    have hij := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    rw [← Finset.mul_sum, hij]
  rw [hrow, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [sq]

private lemma norm_toLp_mulVec_eq {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (p : EuclideanSpace ℝ (Fin r)) :
    ‖(WithLp.toLp 2 (U *ᵥ p.ofLp) : EuclideanSpace ℝ (Fin m))‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply]
  have hl : (∑ x : Fin m, @inner ℝ ℝ _ ((WithLp.toLp 2 (U *ᵥ p.ofLp)).ofLp x)
      ((WithLp.toLp 2 (U *ᵥ p.ofLp)).ofLp x)) = ∑ x, (U *ᵥ p.ofLp) x ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
  have hr : (∑ j : Fin r, @inner ℝ ℝ _ (p.ofLp j) (p.ofLp j)) = ∑ j, p.ofLp j ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
  rw [hl, hr]; exact sum_sq_mulVec_eq hU p.ofLp

private lemma inner_vecMulVec_self_mul {m n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.vecMulVec u₁.ofLp v₁.ofLp, Matrix.vecMulVec u₂.ofLp v₂.ofLp⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, PiLp.inner_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma reducedSpectralAtoms_nonempty {m n r : ℕ} (hr : 0 < r)
    {Uk : Matrix (Fin m) (Fin r) ℝ} {Vk : Matrix (Fin n) (Fin r) ℝ}
    (hU : Ukᵀ * Uk = 1) (hV : Vkᵀ * Vk = 1) : (reducedSpectralAtoms Uk Vk).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ 1
  exact ⟨_, mem_reducedSpectralAtoms_iff.2 ⟨WithLp.toLp 2 (Uk *ᵥ e₀.ofLp),
    WithLp.toLp 2 (Vk *ᵥ e₀.ofLp), ⟨e₀.ofLp, rfl⟩, ⟨e₀.ofLp, rfl⟩,
    by rw [norm_toLp_mulVec_eq hU]; simp [e₀], by rw [norm_toLp_mulVec_eq hV]; simp [e₀], rfl⟩⟩

private lemma bessel_sum_sq_le_one {m d : ℕ} {U : Matrix (Fin m) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) :
    ∑ i : Fin d, (∑ r : Fin m, u.ofLp r * U r i) ^ 2 ≤ 1 := by
  set p : Fin d → ℝ := fun i ↦ ∑ r : Fin m, u.ofLp r * U r i
  have hu_sq : ∑ r : Fin m, u.ofLp r ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      show (∑ r : Fin m, @inner ℝ ℝ _ (u.ofLp r) (u.ofLp r)) = ∑ r, u.ofLp r ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ by simp [sq]] at h1
  have hcross : ∑ r : Fin m, u.ofLp r * (U *ᵥ p) r = ∑ i : Fin d, p i ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ r : Fin m, u.ofLp r * (U r i * p i)
        = (∑ r : Fin m, u.ofLp r * U r i) * p i := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = p i ^ 2 := (sq (p i)).symm
  have hUp_sq : ∑ r : Fin m, (U *ᵥ p) r ^ 2 = ∑ i : Fin d, p i ^ 2 := sum_sq_mulVec_eq hU p
  have hexp : ∑ r : Fin m, (u.ofLp r - (U *ᵥ p) r) ^ 2 = 1 - ∑ i : Fin d, p i ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      hu_sq, hcross, hUp_sq]; ring
  linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ sq_nonneg (u.ofLp r - (U *ᵥ p) r)]

private lemma exists_unit_inner_eq_norm {r : ℕ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin r)) :
    ∃ y : EuclideanSpace ℝ (Fin r), ‖y‖ = 1 ∧ ⟪x, y⟫_ℝ = ‖x‖ := by
  by_cases hx : ‖x‖ = 0
  · exact ⟨EuclideanSpace.single ⟨0, hr⟩ 1, by simp,
      by rw [norm_eq_zero.mp hx, inner_zero_left, norm_zero]⟩
  · exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx],
      by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hx]⟩

private lemma directedHausdorffDist_le_of_forall_dist_le {X : Type*} [PseudoMetricSpace X]
    {S₁ S₂ : Set X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S₁, ∃ y ∈ S₂, dist x y ≤ r) :
    Metric.directedHausdorffDist S₁ S₂ ≤ r := by
  rw [Metric.directedHausdorffDist_def]
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁
  · simpa [Real.sSup_empty] using hr
  · refine csSup_le (hS₁.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact (Metric.infDist_le_dist_of_mem hy).trans hxy

private lemma exists_norm_sub_le_directedHausdorffDist_of_isCompact {G : Type*}
    [NormedAddCommGroup G] {S₁ S₂ : Set G} (hb₁ : IsBounded S₁) (hS₂ : S₂.Nonempty)
    (hc₂ : IsCompact S₂) {x : G} (hx : x ∈ S₁) :
    ∃ y ∈ S₂, ‖x - y‖ ≤ Metric.directedHausdorffDist S₁ S₂ := by
  obtain ⟨y₀, hy₀⟩ := hS₂
  obtain ⟨R, hR⟩ := hb₁.subset_closedBall y₀
  have hbdd : BddAbove ((fun z ↦ Metric.infDist z S₂) '' S₁) := ⟨R, by
    rintro _ ⟨z, hz, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hy₀).trans (Metric.mem_closedBall.mp (hR hz))⟩
  obtain ⟨y, hy, heq⟩ := hc₂.exists_infDist_eq_dist ⟨y₀, hy₀⟩ x
  exact ⟨y, hy, by
    rw [← dist_eq_norm, ← heq, Metric.directedHausdorffDist_def]
    exact le_csSup hbdd ⟨x, hx, rfl⟩⟩

/-- Monotonicity comparison between the reduced spectral dictionary and its generated spectral cone:
for any bounded set `S` and compact SVD `D` (`0 < k`, `0 < min m n`),
`Metric.directedHausdorffDist S (essConeSpectral (svdTopU D k) (svdTopV D k))` is at most
`Metric.directedHausdorffDist S (reducedSpectralAtoms (svdTopU D k) (svdTopV D k))`. -/
theorem directedHausdorffDist_essConeSpectral_le_reducedSpectralAtoms {m n : ℕ}
    {S : Set (Matrix (Fin m) (Fin n) ℝ)} (hb : IsBounded S) {Z : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsCompactSVD Z) {k : ℕ} (hk_pos : 0 < k)
    (hd_pos : 0 < min m n) :
    Metric.directedHausdorffDist S (essConeSpectral (svdTopU D k) (svdTopV D k)) ≤
      Metric.directedHausdorffDist S (reducedSpectralAtoms (svdTopU D k) (svdTopV D k)) := by
  have hr : 0 < min k (min m n) := lt_min hk_pos hd_pos
  have hU := svdTopU_transpose_mul_self hD k; have hV := svdTopV_transpose_mul_self hD k
  rw [← cone_reducedSpectralAtoms_eq_essConeSpectral hr hU hV]
  exact Metric.directedHausdorffDist_antitone_right hb (reducedSpectralAtoms_nonempty hr hU hV)
    (Convex.subset_cone _)

/-- Directed Hausdorff error bound from `ε`-exposed rank-1 matrix atoms to the top-`k` reduced
spectral dictionary `reducedSpectralAtoms (svdTopU D k) (svdTopV D k)` under singular-value gap
`D.s ⟨k, hk⟩ < D.s ⟨0, _⟩`. -/
theorem directedHausdorffDist_approxExposed_reducedSpectralAtoms_le {m n : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD Z) {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩) {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.directedHausdorffDist (Convex.approxExposedAtoms (rankOneMatrixAtoms m n) Z ε)
        (reducedSpectralAtoms (svdTopU D k) (svdTopV D k)) ≤
      Real.sqrt (2 * min (ε / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) 1) := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt hk
  have hm : 0 < m := (Nat.lt_min.1 h0).1; have hn : 0 < n := (Nat.lt_min.1 h0).2
  have hr_pos : 0 < min k (min m n) := lt_min hk_pos h0
  set σ₀ : ℝ := D.s ⟨0, h0⟩; set σₖ : ℝ := D.s ⟨k, hk⟩
  have hgap_pos : 0 < σ₀ - σₖ := sub_pos.2 hgap
  refine directedHausdorffDist_le_of_forall_dist_le (Real.sqrt_nonneg _) fun A hA_mem ↦ ?_
  obtain ⟨hA_atom, hA_exp⟩ := Convex.mem_approxExposedAtoms_iff.1 hA_mem
  have hA_norm : ‖A‖ = 1 := norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms hA_atom
  obtain ⟨u, v, hu_norm, hv_norm, rfl⟩ := mem_rankOneMatrixAtoms_iff.1 hA_atom
  rw [erealSupportFun_rankOneMatrixAtoms hm hn Z, ← hD.singularValues_zero_eq_l2_opNorm h0,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hA_exp
  obtain ⟨hU_orth, hV_orth, hs_nn, hZ_eval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Z).1 hD.1
  let p : Fin (min m n) → ℝ := fun i ↦ ∑ r : Fin m, u.ofLp r * D.U r i
  let q : Fin (min m n) → ℝ := fun i ↦ ∑ c : Fin n, v.ofLp c * D.V c i
  have hAZ_eq : ⟪Matrix.vecMulVec u.ofLp v.ofLp, Z⟫_ℝ = ∑ i, D.s i * (p i * q i) := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    have hentry : ∑ r, ∑ c, Matrix.vecMulVec u.ofLp v.ofLp r c * Z r c =
        ∑ r, ∑ c, ∑ i, D.s i * (u.ofLp r * D.U r i) * (v.ofLp c * D.V c i) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [hZ_eval, Matrix.CompactSVD.eval_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : ∑ r, ∑ c, ∑ i, D.s i * (u.ofLp r * D.U r i) * (v.ofLp c * D.V c i) =
        ∑ i, ∑ r, ∑ c, D.s i * (u.ofLp r * D.U r i) * (v.ofLp c * D.V c i) := by
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun c i ↦ D.s i * (u.ofLp _ * D.U _ i) * (v.ofLp c * D.V c i))]
      exact Finset.sum_comm
    rw [hentry, hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p, q]; simp_rw [mul_assoc, ← Finset.mul_sum]; rw [Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hp_sq := bessel_sum_sq_le_one hU_orth hu_norm
  have hq_sq := bessel_sum_sq_le_one hV_orth hv_norm
  let top : Finset (Fin (min m n)) := Finset.univ.filter fun i : Fin (min m n) ↦ i.1 < k
  let bot : Finset (Fin (min m n)) := Finset.univ.filter fun i : Fin (min m n) ↦ ¬ i.1 < k
  let pTop : EuclideanSpace ℝ (Fin (min k (min m n))) :=
    WithLp.toLp 2 fun j ↦ p (Fin.castLE (min_le_right k (min m n)) j)
  let qTop : EuclideanSpace ℝ (Fin (min k (min m n))) :=
    WithLp.toLp 2 fun j ↦ q (Fin.castLE (min_le_right k (min m n)) j)
  have hsum_top_eq : ∀ f : Fin (min m n) → ℝ,
      ∑ j : Fin (min k (min m n)), f (Fin.castLE (min_le_right k (min m n)) j) = ∑ i ∈ top, f i :=
    fun f ↦ Finset.sum_bij (fun j _ ↦ Fin.castLE (min_le_right k (min m n)) j)
      (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2.trans_le (min_le_left k (min m n))⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
      (fun i hi ↦ ⟨⟨i.1, lt_min (Finset.mem_filter.1 hi).2 i.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hpTop_sq : ‖pTop‖ ^ 2 = ∑ i ∈ top, p i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← hsum_top_eq (fun i ↦ p i ^ 2)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [pTop, sq]
  have hqTop_sq : ‖qTop‖ ^ 2 = ∑ i ∈ top, q i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← hsum_top_eq (fun i ↦ q i ^ 2)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [qTop, sq]
  have hpBot_sq : ∑ i ∈ bot, p i ^ 2 ≤ 1 - ‖pTop‖ ^ 2 := by
    linarith [hpTop_sq, Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (min m n) ↦ i.1 < k) (f := fun i ↦ p i ^ 2)]
  have hqBot_sq : ∑ i ∈ bot, q i ^ 2 ≤ 1 - ‖qTop‖ ^ 2 := by
    linarith [hqTop_sq, Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (min m n) ↦ i.1 < k) (f := fun i ↦ q i ^ 2)]
  have hpTop_le_one : ‖pTop‖ ≤ 1 := by
    nlinarith [norm_nonneg pTop, Finset.sum_nonneg (s := bot) fun i _ ↦ sq_nonneg (p i)]
  have hqTop_le_one : ‖qTop‖ ≤ 1 := by
    nlinarith [norm_nonneg qTop, Finset.sum_nonneg (s := bot) fun i _ ↦ sq_nonneg (q i)]
  have hcs_top : ∑ i ∈ top, |p i| * |q i| ≤ ‖pTop‖ * ‖qTop‖ :=
    (Real.sum_mul_le_sqrt_mul_sqrt top (fun i ↦ |p i|) (fun i ↦ |q i|)).trans_eq
      (by simp_rw [sq_abs, ← hpTop_sq, ← hqTop_sq, Real.sqrt_sq (norm_nonneg _)])
  have hcs_bot : ∑ i ∈ bot, |p i| * |q i| ≤ 1 - ‖pTop‖ * ‖qTop‖ := by
    have h1 : ∑ i ∈ bot, |p i| * |q i| ≤
        Real.sqrt (1 - ‖pTop‖ ^ 2) * Real.sqrt (1 - ‖qTop‖ ^ 2) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt bot (fun i ↦ |p i|) (fun i ↦ |q i|)).trans ?_
      simp_rw [sq_abs]
      exact mul_le_mul (Real.sqrt_le_sqrt hpBot_sq) (Real.sqrt_le_sqrt hqBot_sq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod_le : (1 - ‖pTop‖ ^ 2) * (1 - ‖qTop‖ ^ 2) ≤ (1 - ‖pTop‖ * ‖qTop‖) ^ 2 := by
      nlinarith [sq_nonneg (‖pTop‖ - ‖qTop‖)]
    have h1_nn : 0 ≤ 1 - ‖pTop‖ * ‖qTop‖ := by nlinarith [norm_nonneg pTop, norm_nonneg qTop]
    rw [← Real.sqrt_mul (by linarith [Finset.sum_nonneg (s := bot) fun i _ ↦ sq_nonneg (p i)])]
      at h1
    exact h1.trans ((Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq h1_nn))
  have hAZ_ub : ⟪Matrix.vecMulVec u.ofLp v.ofLp, Z⟫_ℝ ≤
      σ₀ * (‖pTop‖ * ‖qTop‖) + σₖ * (1 - ‖pTop‖ * ‖qTop‖) := by
    rw [hAZ_eq, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (min m n) ↦ i.1 < k)]
    have htop_ub : ∑ i ∈ top, D.s i * (p i * q i) ≤ σ₀ * (‖pTop‖ * ‖qTop‖) := by
      calc ∑ i ∈ top, D.s i * (p i * q i)
          ≤ ∑ i ∈ top, σ₀ * (|p i| * |q i|) := Finset.sum_le_sum fun i _ ↦
            (mul_le_mul_of_nonneg_left (abs_mul (p i) (q i) ▸ le_abs_self _) (hs_nn i)).trans
              (mul_le_mul_of_nonneg_right (hD.2 (Fin.mk_le_mk.2 (Nat.zero_le _))) (by positivity))
        _ = σ₀ * ∑ i ∈ top, |p i| * |q i| := (Finset.mul_sum _ _ _).symm
        _ ≤ σ₀ * (‖pTop‖ * ‖qTop‖) := mul_le_mul_of_nonneg_left hcs_top (hs_nn ⟨0, h0⟩)
    have hbot_ub : ∑ i ∈ bot, D.s i * (p i * q i) ≤ σₖ * (1 - ‖pTop‖ * ‖qTop‖) := by
      calc ∑ i ∈ bot, D.s i * (p i * q i)
          ≤ ∑ i ∈ bot, σₖ * (|p i| * |q i|) := Finset.sum_le_sum fun i hi ↦ by
            have hik : (⟨k, hk⟩ : Fin (min m n)) ≤ i := Nat.le_of_not_lt (Finset.mem_filter.1 hi).2
            exact (mul_le_mul_of_nonneg_left (abs_mul (p i) (q i) ▸ le_abs_self _) (hs_nn i)).trans
              (mul_le_mul_of_nonneg_right (hD.2 hik) (by positivity))
        _ = σₖ * ∑ i ∈ bot, |p i| * |q i| := (Finset.mul_sum _ _ _).symm
        _ ≤ σₖ * (1 - ‖pTop‖ * ‖qTop‖) := mul_le_mul_of_nonneg_left hcs_bot (hs_nn ⟨k, hk⟩)
    exact add_le_add htop_ub hbot_ub
  have h1_sub_le : 1 - ‖pTop‖ * ‖qTop‖ ≤ min (ε / (σ₀ - σₖ)) 1 :=
    le_min ((le_div_iff₀' hgap_pos).2 (by linarith [hA_exp, hAZ_ub]))
      (by nlinarith [norm_nonneg pTop, norm_nonneg qTop])
  obtain ⟨pHat, hpHat_norm, hpHat_in⟩ := exists_unit_inner_eq_norm hr_pos pTop
  obtain ⟨qHat, hqHat_norm, hqHat_in⟩ := exists_unit_inner_eq_norm hr_pos qTop
  have hUk := svdTopU_transpose_mul_self hD.1 k; have hVk := svdTopV_transpose_mul_self hD.1 k
  let uHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (svdTopU D k *ᵥ pHat.ofLp)
  let vHat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (svdTopV D k *ᵥ qHat.ofLp)
  let B : Matrix (Fin m) (Fin n) ℝ := Matrix.vecMulVec uHat.ofLp vHat.ofLp
  have hB_mem : B ∈ reducedSpectralAtoms (svdTopU D k) (svdTopV D k) :=
    mem_reducedSpectralAtoms_iff.2 ⟨uHat, vHat, ⟨pHat.ofLp, rfl⟩, ⟨qHat.ofLp, rfl⟩,
      (norm_toLp_mulVec_eq hUk pHat).trans hpHat_norm,
      (norm_toLp_mulVec_eq hVk qHat).trans hqHat_norm, rfl⟩
  have hB_norm : ‖B‖ = 1 :=
    norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms (reducedSpectralAtoms_subset _ _ hB_mem)
  have hu_in : ⟪u, uHat⟫_ℝ = ‖pTop‖ := by
    rw [← hpHat_in, PiLp.inner_apply, PiLp.inner_apply]
    simp only [uHat, pTop, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      svdTopU_apply]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [p]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hv_in : ⟪v, vHat⟫_ℝ = ‖qTop‖ := by
    rw [← hqHat_in, PiLp.inner_apply, PiLp.inner_apply]
    simp only [vHat, qTop, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      svdTopV_apply]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdist_sq : ‖Matrix.vecMulVec u.ofLp v.ofLp - B‖ ^ 2 ≤ 2 * min (ε / (σ₀ - σₖ)) 1 := by
    rw [norm_sub_sq_real, hA_norm, hB_norm, inner_vecMulVec_self_mul, hu_in, hv_in]; linarith
  have harg_nn : 0 ≤ 2 * min (ε / (σ₀ - σₖ)) 1 :=
    mul_nonneg two_pos.le (le_min (div_nonneg hε hgap_pos.le) zero_le_one)
  refine ⟨B, hB_mem, ?_⟩; rw [dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    (hdist_sq.trans_eq (Real.sq_sqrt harg_nn).symm)

/-- Directed Hausdorff error bound from `ε`-exposed rank-1 matrix atoms to the spectral essential
cone `essConeSpectral (svdTopU D k) (svdTopV D k)`. -/
theorem directedHausdorffDist_approxExposed_essConeSpectral_le {m n : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD Z) {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩) {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.directedHausdorffDist (Convex.approxExposedAtoms (rankOneMatrixAtoms m n) Z ε)
        (essConeSpectral (svdTopU D k) (svdTopV D k)) ≤
      Real.sqrt (2 * min (ε / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) 1) := by
  have hb : IsBounded (Convex.approxExposedAtoms (rankOneMatrixAtoms m n) Z ε) :=
    (isCompact_rankOneMatrixAtoms m n).isBounded.subset
      fun _ h ↦ (Convex.mem_approxExposedAtoms_iff.1 h).1
  exact (directedHausdorffDist_essConeSpectral_le_reducedSpectralAtoms hb hD.1 hk_pos
    (Nat.zero_lt_of_lt hk)).trans
    (directedHausdorffDist_approxExposed_reducedSpectralAtoms_le hD hk_pos hk hgap hε)

private lemma prop_svd_approx_score_of_subset {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))} {z : EuclideanSpace ℝ (Fin m × Fin n)}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n z))
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : S ⊆ Convex.approxExposedAtoms (rankOneFrobAtoms m n) z ε) :
    Metric.directedHausdorffDist S (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Metric.directedHausdorffDist (Convex.approxExposedAtoms (rankOneFrobAtoms m n) z ε)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ∧
      Metric.directedHausdorffDist (Convex.approxExposedAtoms (rankOneFrobAtoms m n) z ε)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Real.sqrt (2 * min (ε / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) 1) := by
  have hb : IsBounded (Convex.approxExposedAtoms (rankOneFrobAtoms m n) z ε) :=
    (isBounded_rankOneFrobAtoms m n).subset fun _ h ↦ (Convex.mem_approxExposedAtoms_iff.1 h).1
  refine ⟨Metric.directedHausdorffDist_mono_left hb hsub, ?_⟩
  have hz : z = toFrobLp m n (ofFrobLp m n z) := ((toFrobLp m n).apply_symm_apply z).symm
  conv_lhs =>
    rw [hz, rankOneFrobAtoms_def, approxExposedAtoms_toFrobLp, essConeSpectralLp_def,
      directedHausdorffDist_toFrobLp]
  exact directedHausdorffDist_approxExposed_essConeSpectral_le hD hk_pos hk hgap hε

section RelaxationApproxScores

variable {m n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F} {L : ℝ} {f : F → ℝ} {g : F → F}

/-- Truncated-SVD Hausdorff error bound for `(P₁)`–`(D₁)`: for any atomic support `S` of `xStar`
and `(D₁)`-feasible `y` with finite dual objective and singular-value gap `D.s ⟨k, hk⟩ < D.s ⟨0, _⟩`
on `ofFrobLp m n (M.adjoint y)`, both directed Hausdorff distances to
`essConeSpectralLp (svdTopU D k) (svdTopV D k)` are bounded by
`Real.sqrt (2 * min (ε₁ / (σ₁ - σ_{k+1})) 1)`. -/
theorem prop_svd_approx_score₁ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) {B : F} {lam : ℝ} (hlam : 0 < lam)
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F}
    (hOpt : IsPrimalDualOpt₁ (rankOneFrobAtoms m n) M f B lam xStar yStar)
    {y : F} (hy : dualFeas₁ (rankOneFrobAtoms m n) M lam y) (hy_top : dualObj₁ f B y ≠ ⊤)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hS : Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar S) :
    let ε₁ := epsTol₁ (rankOneFrobAtoms m n) M L f B y yStar
    Metric.directedHausdorffDist S (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Metric.directedHausdorffDist
          (Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε₁)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ∧
      Metric.directedHausdorffDist
          (Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε₁)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Real.sqrt (2 * min (ε₁ / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) 1) :=
  prop_svd_approx_score_of_subset hD hk_pos hk hgap
    (epsTol₁_nonneg (rankOneFrobAtoms m n) M L f B y yStar)
    (subset_approxExposedAtoms_epsTol₁ hL hf hLip (isBounded_rankOneFrobAtoms m n) hlam hOpt hy
      hy_top hS)

/-- Truncated-SVD Hausdorff error bound for `(P₂)`–`(D₂)`: for any atomic support `S` of `xStar`
and `y` with finite dual objective and singular-value gap `D.s ⟨k, hk⟩ < D.s ⟨0, _⟩` on
`ofFrobLp m n (M.adjoint y)`, both directed Hausdorff distances to
`essConeSpectralLp (svdTopU D k) (svdTopV D k)` are bounded by
`Real.sqrt (2 * min (ε₂ / (σ₁ - σ_{k+1})) 1)`. -/
theorem prop_svd_approx_score₂ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) {B : F} {τ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F}
    (hOpt : IsPrimalDualOpt₂ (rankOneFrobAtoms m n) M f B τ xStar yStar)
    {y : F} (hy_top : dualObj₂ (rankOneFrobAtoms m n) M f B τ y ≠ ⊤)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hS : Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar S) :
    let ε₂ := epsTol₂ (rankOneFrobAtoms m n) M L f B τ y yStar
    Metric.directedHausdorffDist S (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Metric.directedHausdorffDist
          (Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε₂)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ∧
      Metric.directedHausdorffDist
          (Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε₂)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Real.sqrt (2 * min (ε₂ / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) 1) := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt hk
  exact prop_svd_approx_score_of_subset hD hk_pos hk hgap
    (epsTol₂_nonneg (rankOneFrobAtoms m n) M L f B τ y yStar)
    (subset_approxExposedAtoms_epsTol₂ hL hf hLip (isBounded_rankOneFrobAtoms m n)
      (zero_mem_convexHull_rankOneFrobAtoms (Nat.lt_min.1 h0).1 (Nat.lt_min.1 h0).2) hOpt hy_top hS)

/-- Truncated-SVD Hausdorff error bound for `(P₃)`–`(D₃)`: under bracket bounds
`0 < betaLo ≤ betaStar ≤ betaHi`, for any atomic support `S` of `xStar` and `(D₃)`-feasible `y`
with finite parametric dual objectives and singular-value gap `D.s ⟨k, hk⟩ < D.s ⟨0, _⟩` on
`ofFrobLp m n (M.adjoint y)`, both directed Hausdorff distances to
`essConeSpectralLp (svdTopU D k) (svdTopV D k)` are bounded by
`Real.sqrt (2 * min (ε₃ / (σ₁ - σ_{k+1})) 1)`. -/
theorem prop_svd_approx_score₃ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) {B : F} {α : ℝ}
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F} {betaStar betaLo betaHi : ℝ}
    (hOpt : IsPrimalDualOpt₃ (rankOneFrobAtoms m n) M f B α xStar yStar betaStar)
    (hbetaLo : 0 < betaLo) (hLo_le : betaLo ≤ betaStar) (hHi_le : betaStar ≤ betaHi)
    {y : F} (hy : dualFeas₃ (rankOneFrobAtoms m n) M y)
    (hLo_top : dualObj₃Param f B α y betaLo ≠ ⊤) (hHi_top : dualObj₃Param f B α y betaHi ≠ ⊤)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hS : Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar S) :
    let ε₃ := epsTol₃ (rankOneFrobAtoms m n) M L f B α betaLo betaHi y yStar betaStar
    Metric.directedHausdorffDist S (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Metric.directedHausdorffDist
          (Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε₃)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ∧
      Metric.directedHausdorffDist
          (Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε₃)
          (essConeSpectralLp (svdTopU D k) (svdTopV D k)) ≤
        Real.sqrt (2 * min (ε₃ / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) 1) :=
  prop_svd_approx_score_of_subset hD hk_pos hk hgap
    (epsTol₃_nonneg (rankOneFrobAtoms m n) M L f B α betaLo betaHi y yStar betaStar)
    (subset_approxExposedAtoms_epsTol₃ hL hf hLip (isBounded_rankOneFrobAtoms m n) hOpt hbetaLo
      hLo_le hHi_le hy hLo_top hHi_top hS)

end RelaxationApproxScores

end TruncatedSVDBounds

/-! ### 3. Conic Hausdorff Approximation Bound -/

section HausdorffApproximation

private lemma sum_mem_cone_of_nonempty {E ι : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hA : A.Nonempty) (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, f i ∈ Convex.cone A) :
    ∑ i ∈ s, f i ∈ Convex.cone A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Convex.cone_def]
    exact subset_convexHull ℝ _ (Convex.zero_mem_ray_of_nonempty hA)
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    simpa [smul_smul] using Convex.convex_cone A
      (Convex.smul_mem_cone (by norm_num : (0 : ℝ) ≤ 2) (hf i (Finset.mem_insert_self i t)))
      (Convex.smul_mem_cone (by norm_num : (0 : ℝ) ≤ 2)
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

/-- Conic approximation bound in Frobenius norm: for any atomic support `S` of `XStar` in
`rankOneMatrixAtoms m n` (`0 < m`, `0 < n`) and any nonempty closed subset
`Ahat ⊆ rankOneMatrixAtoms m n`, there exists `X ∈ Convex.cone Ahat` satisfying
`‖X - XStar‖ ≤ Metric.directedHausdorffDist S Ahat * Real.sqrt (S.ncard : ℝ) * ‖XStar‖`. -/
theorem lemma_dist_to_sol {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (XStar : Matrix (Fin m) (Fin n) ℝ)
    {S Ahat : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hS : Convex.IsAtomicSupport (rankOneMatrixAtoms m n) XStar S)
    (hAhat_sub : Ahat ⊆ rankOneMatrixAtoms m n) (hAhat_ne : Ahat.Nonempty)
    (hAhat_closed : IsClosed Ahat) :
    ∃ X ∈ Convex.cone Ahat,
      ‖X - XStar‖ ≤ Metric.directedHausdorffDist S Ahat * Real.sqrt (S.ncard : ℝ) * ‖XStar‖ := by
  classical
  have hS_copy := hS
  obtain ⟨hSA, hSfin, c, hc_nn, hsupp, hsum, hwt⟩ := Convex.isAtomicSupport_iff.1 hS_copy
  have hwt_eq : c.sum (fun _ r ↦ r) = Matrix.nuclearNorm XStar := by
    rw [atomicGauge_rankOneMatrixAtoms hm hn XStar, EReal.coe_eq_coe_iff] at hwt; exact hwt
  have hrank_le : XStar.rank ≤ S.ncard := by
    have hcard := hS.encard_ge_atomicCard
    rwa [atomicCard_rankOneMatrixAtoms hm hn XStar, ← hSfin.cast_ncard_eq, Nat.cast_le] at hcard
  have hsum_le : c.sum (fun _ r ↦ r) ≤ Real.sqrt (S.ncard : ℝ) * ‖XStar‖ :=
    hwt_eq ▸ (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius XStar).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.2 hrank_le)) (norm_nonneg _))
  have hS_bdd : IsBounded S := (isCompact_rankOneMatrixAtoms m n).isBounded.subset hSA
  have hAhat_comp : IsCompact Ahat :=
    (isCompact_rankOneMatrixAtoms m n).of_isClosed_subset hAhat_closed hAhat_sub
  set d := Metric.directedHausdorffDist S Ahat
  have hex : ∀ a : rankOneMatrixAtoms m n, a ∈ c.support →
      ∃ b ∈ Ahat, ‖b - (a : Matrix (Fin m) (Fin n) ℝ)‖ ≤ d := fun a ha ↦ by
    have ha_pos : 0 < c a := (hc_nn a).lt_of_ne' (Finsupp.mem_support_iff.1 ha)
    obtain ⟨b, hb, hbd⟩ := exists_norm_sub_le_directedHausdorffDist_of_isCompact hS_bdd
      hAhat_ne hAhat_comp ((hsupp a).2 ha_pos)
    exact ⟨b, hb, by rwa [norm_sub_rev]⟩
  obtain ⟨a₀, ha₀⟩ := hAhat_ne
  let f : rankOneMatrixAtoms m n → Matrix (Fin m) (Fin n) ℝ := fun a ↦
    if ha : a ∈ c.support then (hex a ha).choose else a₀
  have hf_mem : ∀ a ∈ c.support, f a ∈ Ahat := fun a ha ↦ by
    simp only [f, dite_eq_left ha]; exact (hex a ha).choose_spec.1
  have hf_dist : ∀ a ∈ c.support, ‖f a - (a : Matrix (Fin m) (Fin n) ℝ)‖ ≤ d := fun a ha ↦ by
    simp only [f, dite_eq_left ha]; exact (hex a ha).choose_spec.2
  let X : Matrix (Fin m) (Fin n) ℝ := ∑ a ∈ c.support, c a • f a
  refine ⟨X, sum_mem_cone_of_nonempty ⟨a₀, ha₀⟩ c.support fun a ha ↦
    Convex.ray_subset_cone Ahat (Convex.mem_ray_iff.2 ⟨c a, hc_nn a, f a, hf_mem a ha, rfl⟩), ?_⟩
  have hdiff : X - XStar = ∑ a ∈ c.support, c a • (f a - (a : Matrix (Fin m) (Fin n) ℝ)) := by
    rw [← hsum, Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (smul_sub (c a) (f a) a.1).symm
  calc ‖X - XStar‖
      ≤ ∑ a ∈ c.support, ‖c a • (f a - (a : Matrix (Fin m) (Fin n) ℝ))‖ := hdiff ▸ norm_sum_le _ _
    _ = ∑ a ∈ c.support, c a * ‖f a - (a : Matrix (Fin m) (Fin n) ℝ)‖ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hc_nn a)]
    _ ≤ ∑ a ∈ c.support, c a * d :=
        Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hf_dist a ha) (hc_nn a)
    _ = d * c.sum (fun _ r ↦ r) := by rw [← Finset.sum_mul, mul_comm]; rfl
    _ ≤ d * Real.sqrt (S.ncard : ℝ) * ‖XStar‖ :=
        mul_assoc d _ _ ▸ mul_le_mul_of_nonneg_left hsum_le Metric.directedHausdorffDist_nonneg

/-- Frobenius Hilbert-space transfer of `lemma_dist_to_sol` on `EuclideanSpace ℝ (Fin m × Fin n)`.
-/
theorem lemma_dist_to_sol_lp {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (xStar : EuclideanSpace ℝ (Fin m × Fin n))
    {S Ahat : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hS : Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar S)
    (hAhat_sub : Ahat ⊆ rankOneFrobAtoms m n) (hAhat_ne : Ahat.Nonempty)
    (hAhat_closed : IsClosed Ahat) :
    ∃ x ∈ Convex.cone Ahat,
      ‖x - xStar‖ ≤ Metric.directedHausdorffDist S Ahat * Real.sqrt (S.ncard : ℝ) * ‖xStar‖ := by
  have himg : ∀ T : Set (EuclideanSpace ℝ (Fin m × Fin n)),
      toFrobLp m n '' (ofFrobLp m n '' T) = T := fun T ↦ by
    ext y; simp only [mem_image]
    refine ⟨?_, fun hy ↦ ⟨ofFrobLp m n y, ⟨y, hy, rfl⟩, (toFrobLp m n).apply_symm_apply y⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ((toFrobLp m n).apply_symm_apply z).symm ▸ hz
  set SM : Set (Matrix (Fin m) (Fin n) ℝ) := ofFrobLp m n '' S
  set AM : Set (Matrix (Fin m) (Fin n) ℝ) := ofFrobLp m n '' Ahat
  have hSM_img := himg S; have hAM_img := himg Ahat
  have hSM_supp : Convex.IsAtomicSupport (rankOneMatrixAtoms m n) (ofFrobLp m n xStar) SM := by
    rwa [← isAtomicSupport_image_linearEquiv_iff (toFrobLp m n), ← rankOneFrobAtoms_def,
      (toFrobLp m n).apply_symm_apply, hSM_img]
  have hAM_sub : AM ⊆ rankOneMatrixAtoms m n := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨X, hX, rfl⟩ : y ∈ toFrobLp m n '' rankOneMatrixAtoms m n :=
      rankOneFrobAtoms_def m n ▸ hAhat_sub hy
    exact ((toFrobLp m n).symm_apply_apply X).symm ▸ hX
  have hcont : Continuous (toFrobLp m n) :=
    (Isometry.of_dist_eq fun X Y ↦ dist_toFrobLp X Y).continuous
  have hAM_closed : IsClosed AM := by
    have heq : AM = toFrobLp m n ⁻¹' Ahat := by
      ext X; simp only [AM, mem_image, mem_preimage]
      refine ⟨?_, fun h ↦ ⟨toFrobLp m n X, h, (toFrobLp m n).symm_apply_apply X⟩⟩
      rintro ⟨y, hy, h⟩
      have hX : toFrobLp m n X = y := by
        simpa only [(toFrobLp m n).apply_symm_apply] using congrArg (toFrobLp m n) h.symm
      exact hX ▸ hy
    exact heq ▸ hAhat_closed.preimage hcont
  obtain ⟨X, hX_cone, hX_norm⟩ :=
    lemma_dist_to_sol hm hn (ofFrobLp m n xStar) hSM_supp hAM_sub (hAhat_ne.image _) hAM_closed
  refine ⟨toFrobLp m n X, by rw [← hAM_img, cone_image_linearEquiv]; exact ⟨X, hX_cone, rfl⟩, ?_⟩
  have hncard : SM.ncard = S.ncard := Set.ncard_image_of_injective S (ofFrobLp m n).injective
  have hdist : Metric.directedHausdorffDist SM AM = Metric.directedHausdorffDist S Ahat := by
    rw [← directedHausdorffDist_toFrobLp (S₁ := SM) (S₂ := AM), hSM_img, hAM_img]
  have hnorm : ‖toFrobLp m n X - xStar‖ = ‖X - ofFrobLp m n xStar‖ := by
    conv_lhs => rw [← (toFrobLp m n).apply_symm_apply xStar, ← map_sub, norm_toFrobLp]
  rw [hnorm, ← hdist, ← hncard, ← norm_ofFrobLp xStar]; exact hX_norm

end HausdorffApproximation

/-! ### 4. Spectral Primal-Recovery Objective Bounds -/

section SpectralObjectiveBounds

/-- Explicit constant governing the truncated-SVD primal-recovery objective error bound:
`2 * √(L * f (B - M xStar)) * ‖M‖ * √rank(xStar) * ‖xStar‖ + L * ‖M‖^2 * rank(xStar) * ‖xStar‖^2`.
-/
def spectralRecoveryConst {m n : ℕ} {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F) (L : ℝ) (f : F → ℝ) (B : F)
    (xStar : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ :=
  2 * Real.sqrt (L * f (B - M xStar)) * ‖M‖ * Real.sqrt ((ofFrobLp m n xStar).rank : ℝ) * ‖xStar‖ +
    L * ‖M‖ ^ 2 * ((ofFrobLp m n xStar).rank : ℝ) * ‖xStar‖ ^ 2

/-- Definitional formula for `spectralRecoveryConst`. -/
theorem spectralRecoveryConst_def {m n : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F) (L : ℝ) (f : F → ℝ) (B : F)
    (xStar : EuclideanSpace ℝ (Fin m × Fin n)) :
    spectralRecoveryConst M L f B xStar =
      2 * Real.sqrt (L * f (B - M xStar)) * ‖M‖ * Real.sqrt ((ofFrobLp m n xStar).rank : ℝ) *
          ‖xStar‖ +
        L * ‖M‖ ^ 2 * ((ofFrobLp m n xStar).rank : ℝ) * ‖xStar‖ ^ 2 := by rfl

private lemma min_one_le_sqrt {u : ℝ} (hu : 0 ≤ u) : min u 1 ≤ Real.sqrt u := by
  rcases le_total u 1 with hu1 | h1u
  · rw [min_eq_left hu1]; exact (Real.sqrt_sq hu).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  · rw [min_eq_right h1u, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1u

section RelaxationSpectralBounds

variable {m n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F} {L : ℝ} {f : F → ℝ} {g : F → F}

private lemma prop_spectral_of_subset (hL : 0 < L) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0) {B y : F}
    {xStar xHat : EuclideanSpace ℝ (Fin m × Fin n)} {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ S, Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar S →
      S ⊆ Convex.approxExposedAtoms (rankOneFrobAtoms m n) (M.adjoint y) ε)
    (hRec : IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU D k) (svdTopV D k)) xHat) :
    f (B - M xHat) ≤ f (B - M xStar) + spectralRecoveryConst M L f B xStar *
      Real.sqrt (ε / (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt hk
  have hm : 0 < m := (Nat.lt_min.1 h0).1; have hn : 0 < n := (Nat.lt_min.1 h0).2
  have hr_pos : 0 < min k (min m n) := lt_min hk_pos h0
  set XStar : Matrix (Fin m) (Fin n) ℝ := ofFrobLp m n xStar
  obtain ⟨SM, hSM_supp, hSM_card⟩ := exists_isAtomicSupport_rankOneMatrixAtoms hm hn XStar
  have hS_lp : Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar (toFrobLp m n '' SM) := by
    have hx : xStar = toFrobLp m n XStar := ((toFrobLp m n).apply_symm_apply xStar).symm
    rw [rankOneFrobAtoms_def, hx, isAtomicSupport_image_linearEquiv_iff]; exact hSM_supp
  have hSM_sub : SM ⊆ Convex.approxExposedAtoms (rankOneMatrixAtoms m n)
      (ofFrobLp m n (M.adjoint y)) ε := fun A hA ↦ by
    have hmem := hsub (toFrobLp m n '' SM) hS_lp ⟨A, hA, rfl⟩
    have hz : M.adjoint y = toFrobLp m n (ofFrobLp m n (M.adjoint y)) :=
      ((toFrobLp m n).apply_symm_apply _).symm
    rw [hz, rankOneFrobAtoms_def, approxExposedAtoms_toFrobLp] at hmem
    obtain ⟨A', hA', heq⟩ := hmem; exact (toFrobLp m n).injective heq ▸ hA'
  set Ahat : Set (Matrix (Fin m) (Fin n) ℝ) := reducedSpectralAtoms (svdTopU D k) (svdTopV D k)
  have hUk := svdTopU_transpose_mul_self hD.1 k; have hVk := svdTopV_transpose_mul_self hD.1 k
  obtain ⟨X, hX_cone, hX_dist⟩ := lemma_dist_to_sol hm hn XStar hSM_supp
    (reducedSpectralAtoms_subset _ _) (reducedSpectralAtoms_nonempty hr_pos hUk hVk)
    (isCompact_reducedSpectralAtoms hUk hVk).isClosed
  rw [cone_reducedSpectralAtoms_eq_essConeSpectral hr_pos hUk hVk] at hX_cone
  let xTilde : EuclideanSpace ℝ (Fin m × Fin n) := toFrobLp m n X
  have hfit_le : f (B - M xHat) ≤ f (B - M xTilde) :=
    hRec.2 xTilde (by rw [essConeSpectralLp_def]; exact ⟨X, hX_cone, rfl⟩)
  set u : ℝ := ε / (D.s ⟨0, h0⟩ - D.s ⟨k, hk⟩)
  have hu_nn : 0 ≤ u := div_nonneg hε (sub_pos.2 hgap).le
  set d : ℝ := Metric.directedHausdorffDist SM Ahat
  have hd_nn : 0 ≤ d := Metric.directedHausdorffDist_nonneg
  have hd_le : d ≤ Real.sqrt (2 * min u 1) :=
    (Metric.directedHausdorffDist_mono_left
      ((isCompact_rankOneMatrixAtoms m n).isBounded.subset
        fun _ h ↦ (Convex.mem_approxExposedAtoms_iff.1 h).1) hSM_sub).trans
      (directedHausdorffDist_approxExposed_reducedSpectralAtoms_le hD hk_pos hk hgap hε)
  have hd_sq : d ^ 2 ≤ 2 * min u 1 :=
    ((sq_le_sq₀ hd_nn (Real.sqrt_nonneg _)).2 hd_le).trans_eq
      (Real.sq_sqrt (mul_nonneg two_pos.le (le_min hu_nn zero_le_one)))
  have hd_sqrt : d ≤ Real.sqrt 2 * Real.sqrt u :=
    hd_le.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left u 1)
      two_pos.le)).trans_eq (Real.sqrt_mul two_pos.le u))
  have hnorm_diff : ‖xStar - xTilde‖ ≤ d * Real.sqrt (XStar.rank : ℝ) * ‖xStar‖ := by
    have heq : ‖xStar - xTilde‖ = ‖X - XStar‖ := by
      rw [norm_sub_rev]
      conv_lhs => rw [← (toFrobLp m n).apply_symm_apply xStar, ← map_sub, norm_toFrobLp]
    rw [heq, ← hSM_card, ← norm_ofFrobLp xStar]; exact hX_dist
  have hM_diff : ‖M (xStar - xTilde)‖ ≤ ‖M‖ * (d * Real.sqrt (XStar.rank : ℝ) * ‖xStar‖) :=
    (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg M))
  have hgrad_le : ‖g (B - M xStar)‖ ≤ Real.sqrt (2 * L * f (B - M xStar)) := by
    have hmin0 : IsMinOn f Set.univ 0 := fun w _ ↦ hf_zero.symm ▸ hf_nonneg w
    have hsq := hLip.norm_grad_sq_le_two_mul_sub_of_isMin hmin0 (B - M xStar)
    rw [hf_zero, sub_zero] at hsq
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq (B - M xStar) (B - M xTilde)
  rw [show B - M xTilde - (B - M xStar) = M (xStar - xTilde) by rw [map_sub]; abel] at hdesc
  have hin_le : ⟪g (B - M xStar), M (xStar - xTilde)⟫_ℝ ≤
      ‖g (B - M xStar)‖ * ‖M (xStar - xTilde)‖ := real_inner_le_norm _ _
  have hterm1 : ‖g (B - M xStar)‖ * ‖M (xStar - xTilde)‖ ≤
      (2 * Real.sqrt (L * f (B - M xStar)) * ‖M‖ * Real.sqrt (XStar.rank : ℝ) * ‖xStar‖) *
        Real.sqrt u := by
    calc ‖g (B - M xStar)‖ * ‖M (xStar - xTilde)‖
        ≤ Real.sqrt (2 * L * f (B - M xStar)) *
            (‖M‖ * ((Real.sqrt 2 * Real.sqrt u) * Real.sqrt (XStar.rank : ℝ) * ‖xStar‖)) :=
          mul_le_mul hgrad_le (hM_diff.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_sqrt (Real.sqrt_nonneg _))
              (norm_nonneg _)) (norm_nonneg M))) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (L * f (B - M xStar)) * ‖M‖ *
            Real.sqrt (XStar.rank : ℝ) * ‖xStar‖ * Real.sqrt u := by
          rw [show 2 * L * f (B - M xStar) = 2 * (L * f (B - M xStar)) by ring,
            Real.sqrt_mul two_pos.le]; ring
      _ = (2 * Real.sqrt (L * f (B - M xStar)) * ‖M‖ * Real.sqrt (XStar.rank : ℝ) * ‖xStar‖) *
            Real.sqrt u := by rw [Real.mul_self_sqrt two_pos.le]
  have hterm2 : L / 2 * ‖M (xStar - xTilde)‖ ^ 2 ≤
      (L * ‖M‖ ^ 2 * (XStar.rank : ℝ) * ‖xStar‖ ^ 2) * Real.sqrt u := by
    have hsq1 : ‖M (xStar - xTilde)‖ ^ 2 ≤ ‖M‖ ^ 2 * (d ^ 2 * (XStar.rank : ℝ) * ‖xStar‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) hM_diff 2).trans_eq
        (by rw [show (‖M‖ * (d * Real.sqrt (XStar.rank : ℝ) * ‖xStar‖)) ^ 2 =
            ‖M‖ ^ 2 * (d ^ 2 * Real.sqrt (XStar.rank : ℝ) ^ 2 * ‖xStar‖ ^ 2) by ring,
          Real.sq_sqrt (Nat.cast_nonneg _)])
    have hsq2 : d ^ 2 ≤ 2 * Real.sqrt u :=
      hd_sq.trans (mul_le_mul_of_nonneg_left (min_one_le_sqrt hu_nn) two_pos.le)
    calc L / 2 * ‖M (xStar - xTilde)‖ ^ 2
        ≤ L / 2 * (‖M‖ ^ 2 * ((2 * Real.sqrt u) * (XStar.rank : ℝ) * ‖xStar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 (Nat.cast_nonneg _))
              (sq_nonneg _)) (sq_nonneg _))) (half_pos hL).le
      _ = (L * ‖M‖ ^ 2 * (XStar.rank : ℝ) * ‖xStar‖ ^ 2) * Real.sqrt u := by ring
  rw [spectralRecoveryConst_def]; linarith

/-- Spectral primal-recovery objective bound for `(P₁)`–`(D₁)`. -/
theorem prop_spectral₁ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {lam : ℝ} (hlam : 0 < lam) {xStar xHat : EuclideanSpace ℝ (Fin m × Fin n)}
    {yStar y : F} (hOpt : IsPrimalDualOpt₁ (rankOneFrobAtoms m n) M f B lam xStar yStar)
    (hy : dualFeas₁ (rankOneFrobAtoms m n) M lam y) (hy_top : dualObj₁ f B y ≠ ⊤)
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    (hRec : IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU D k) (svdTopV D k)) xHat) :
    f (B - M xHat) ≤ f (B - M xStar) + spectralRecoveryConst M L f B xStar *
      Real.sqrt (epsTol₁ (rankOneFrobAtoms m n) M L f B y yStar /
        (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) :=
  prop_spectral_of_subset hL hLip hf_nonneg hf_zero hk_pos hk hD hgap
    (epsTol₁_nonneg _ M L f B y yStar)
    (fun _ hS ↦ subset_approxExposedAtoms_epsTol₁ hL hf hLip (isBounded_rankOneFrobAtoms m n) hlam
      hOpt hy hy_top hS) hRec

/-- Spectral primal-recovery objective bound for `(P₂)`–`(D₂)`. -/
theorem prop_spectral₂ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {τ : ℝ} {xStar xHat : EuclideanSpace ℝ (Fin m × Fin n)} {yStar y : F}
    (hOpt : IsPrimalDualOpt₂ (rankOneFrobAtoms m n) M f B τ xStar yStar)
    (hy_top : dualObj₂ (rankOneFrobAtoms m n) M f B τ y ≠ ⊤)
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    (hRec : IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU D k) (svdTopV D k)) xHat) :
    f (B - M xHat) ≤ f (B - M xStar) + spectralRecoveryConst M L f B xStar *
      Real.sqrt (epsTol₂ (rankOneFrobAtoms m n) M L f B τ y yStar /
        (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt hk
  exact prop_spectral_of_subset hL hLip hf_nonneg hf_zero hk_pos hk hD hgap
    (epsTol₂_nonneg _ M L f B τ y yStar)
    (fun _ hS ↦ subset_approxExposedAtoms_epsTol₂ hL hf hLip (isBounded_rankOneFrobAtoms m n)
      (zero_mem_convexHull_rankOneFrobAtoms (Nat.lt_min.1 h0).1 (Nat.lt_min.1 h0).2) hOpt hy_top
      hS) hRec

/-- Spectral primal-recovery objective bound for `(P₃)`–`(D₃)`. -/
theorem prop_spectral₃ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {α : ℝ} {xStar xHat : EuclideanSpace ℝ (Fin m × Fin n)} {yStar y : F}
    {betaStar betaLo betaHi : ℝ}
    (hOpt : IsPrimalDualOpt₃ (rankOneFrobAtoms m n) M f B α xStar yStar betaStar)
    (hbetaLo : 0 < betaLo) (hLo_le : betaLo ≤ betaStar) (hHi_le : betaStar ≤ betaHi)
    (hy : dualFeas₃ (rankOneFrobAtoms m n) M y)
    (hLo_top : dualObj₃Param f B α y betaLo ≠ ⊤) (hHi_top : dualObj₃Param f B α y betaHi ≠ ⊤)
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD (ofFrobLp m n (M.adjoint y)))
    (hgap : D.s ⟨k, hk⟩ < D.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    (hRec : IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU D k) (svdTopV D k)) xHat) :
    f (B - M xHat) ≤ f (B - M xStar) + spectralRecoveryConst M L f B xStar *
      Real.sqrt (epsTol₃ (rankOneFrobAtoms m n) M L f B α betaLo betaHi y yStar betaStar /
        (D.s ⟨0, Nat.zero_lt_of_lt hk⟩ - D.s ⟨k, hk⟩)) :=
  prop_spectral_of_subset hL hLip hf_nonneg hf_zero hk_pos hk hD hgap
    (epsTol₃_nonneg _ M L f B α betaLo betaHi y yStar betaStar)
    (fun _ hS ↦ subset_approxExposedAtoms_epsTol₃ hL hf hLip (isBounded_rankOneFrobAtoms m n) hOpt
      hbetaLo hLo_le hHi_le hy hLo_top hHi_top hS) hRec

end RelaxationSpectralBounds

end SpectralObjectiveBounds

/-! ### 5. Spectral Iteration Complexity and Necessity of Optimal Singular-Value Gap -/

section SpectralComplexityAndErratum

private lemma norm_sq_toFrobLp_diagonal {n : ℕ} (d : Fin n → ℝ) :
    ‖toFrobLp n n (Matrix.diagonal d)‖ ^ 2 = ∑ i : Fin n, d i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toFrobLp, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [sq]

private lemma norm_sq_toFrobLp_diagonal_sub {n : ℕ} (d₁ d₂ : Fin n → ℝ) :
    ‖toFrobLp n n (Matrix.diagonal d₁) - toFrobLp n n (Matrix.diagonal d₂)‖ ^ 2 =
      ∑ i : Fin n, (d₁ i - d₂ i) ^ 2 := by
  rw [← map_sub, Matrix.diagonal_sub, norm_sq_toFrobLp_diagonal]

private lemma inner_toFrobLp_diagonal {n : ℕ} (d₁ d₂ : Fin n → ℝ) :
    ⟪toFrobLp n n (Matrix.diagonal d₁), toFrobLp n n (Matrix.diagonal d₂)⟫_ℝ =
      ∑ i : Fin n, d₁ i * d₂ i := by
  rw [inner_toFrobLp, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp only [Matrix.diagonal_apply_eq]

private lemma fenchelConjugate_half_norm_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun w : H ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
  have heq := TauCeti.fenchelConjugate_half_mul_norm_sq (H := H) (L := 1) zero_lt_one y
  have hf : (fun w : H ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)) =
      fun w : H ↦ (((1 / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by ext w; congr 1; ring
  rw [hf, heq]; congr 1; ring

private lemma erealSupportFun_rankOneFrobAtoms_of_svd {m n : ℕ} (h0 : 0 < min m n)
    {Z : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD Z) :
    Convex.erealSupportFun (rankOneFrobAtoms m n) (toFrobLp m n Z) = (D.s ⟨0, h0⟩ : EReal) := by
  rw [rankOneFrobAtoms_def, erealSupportFun_toFrobLp,
    erealSupportFun_rankOneMatrixAtoms (Nat.lt_min.1 h0).1 (Nat.lt_min.1 h0).2 Z,
    hD.singularValues_zero_eq_l2_opNorm h0]

private lemma isAtomicSupport_singleton_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {a : E} (ha : a ∈ A) {w : ℝ} (hw : 0 < w)
    (hg : Convex.atomicGauge A (w • a) = (w : EReal)) : Convex.IsAtomicSupport A (w • a) {a} := by
  classical
  refine Convex.isAtomicSupport_iff.2 ⟨singleton_subset_iff.2 ha, finite_singleton a,
    Finsupp.single ⟨a, ha⟩ w, fun b ↦ ?_, fun b ↦ ?_,
    Finsupp.sum_single_index (zero_smul ℝ a), ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> [exact hw.le; exact le_rfl]
  · rw [mem_singleton_iff, Finsupp.single_apply]
    split_ifs with h
    · exact ⟨fun _ ↦ hw, fun _ ↦ (congrArg Subtype.val h).symm⟩
    · exact ⟨fun hb ↦ absurd (Subtype.ext hb.symm) h, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
  · rw [Finsupp.sum_single_index rfl, hg]

/-- Repeated-singular-value counterexample to polynomial-time spectral termination without an
optimal singular-value gap: on `2 × 2` real matrices with `k = 1`, `M = id`, `f w = ‖w‖ ^ 2 / 2`
(`L = 1`), `B = toFrobLp 2 2 (Matrix.diagonal ![2, 1])`, `τ = 1`, and `α = 1`, there exist
primal-dual optimal `(xStar, yStar)` (whose optimal dual matrix `I₂` has repeated singular values
`1 = 1`), atomic support `S`, dual iterates `y` achieving `O(t^{-2})` objective convergence,
ordered thin SVDs `D`, and cone-recovered primal iterates `x` satisfying all standing hypotheses
while `IsAlgStoppingAt M f B 1 (4⁻¹) (x t)` fails for every `t : ℕ`. -/
theorem not_coro_spectral_without_gap :
    let E := EuclideanSpace ℝ (Fin 2 × Fin 2)
    let A := rankOneFrobAtoms 2 2
    let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let f : E → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let B : E := toFrobLp 2 2 (Matrix.diagonal ![2, 1])
    ∃ (xStar yStar : E) (S : Set E) (DStar : Matrix.CompactSVD 2 2 (min 2 2))
      (y : ℕ → E) (D : ℕ → Matrix.CompactSVD 2 2 (min 2 2)) (x : ℕ → E),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f id ∧ (∀ w, 0 ≤ f w) ∧ f 0 = 0 ∧
      IsPrimalDualOpt₂ A M f B 1 xStar yStar ∧ IsBlanketFeasible A M f B 1 1 xStar S ∧
      DStar.IsOrderedThinSVD (ofFrobLp 2 2 (M.adjoint yStar)) ∧
      DStar.s ⟨0, by decide⟩ = DStar.s ⟨1, by decide⟩ ∧ (∀ t, dualObj₂ A M f B 1 (y t) ≠ ⊤) ∧
      (∀ t : ℕ, 1 ≤ t →
        (dualObj₂ A M f B 1 (y t) - dualObj₂ A M f B 1 yStar).toReal ≤ (t : ℝ) ^ (-2 : ℝ)) ∧
      (∀ t, (D t).IsOrderedThinSVD (ofFrobLp 2 2 (M.adjoint (y t)))) ∧
      (∀ t, IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU (D t) 1) (svdTopV (D t) 1))
        (x t)) ∧
      (∀ t, ¬ IsAlgStoppingAt M f B 1 (4⁻¹) (x t)) := by
  intro E A M f B
  let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let P : Matrix (Fin 2) (Fin (min 2 2)) ℝ := P₀
  let xStar : E := toFrobLp 2 2 (Matrix.diagonal ![1, 0])
  let yStar : E := toFrobLp 2 2 (Matrix.diagonal ![1, 1])
  let DStar : Matrix.CompactSVD 2 2 (min 2 2) := ⟨I₂, ![1, 1], I₂⟩
  let δ : ℕ → ℝ := fun t ↦ (2 * ((t : ℝ) + 2) ^ 2)⁻¹
  let y : ℕ → E := fun t ↦ toFrobLp 2 2 (Matrix.diagonal ![1 - δ t, 1])
  let D : ℕ → Matrix.CompactSVD 2 2 (min 2 2) := fun t ↦ ⟨P, ![1, 1 - δ t], P⟩
  let x : ℕ → E := fun _ ↦ toFrobLp 2 2 (Matrix.diagonal ![0, 1])
  have hMadj : ∀ w : E, M.adjoint w = w := fun w ↦ by
    dsimp only [M]; rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hδ_pos : ∀ t, 0 < δ t := fun _ ↦ inv_pos.2 (by positivity)
  have hδ_le : ∀ t, δ t ≤ 8⁻¹ := fun t ↦
    inv_anti₀ (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
  have hP_orth : P.IsOrthonormalCols := by
    change P₀.IsOrthonormalCols; rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hDStar : DStar.IsOrderedThinSVD (ofFrobLp 2 2 (M.adjoint yStar)) := by
    rw [hMadj]; change DStar.IsOrderedThinSVD ((toFrobLp 2 2).symm (toFrobLp 2 2 _))
    rw [(toFrobLp 2 2).symm_apply_apply]
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by change 0 ≤ (![1, 1] : Fin 2 → ℝ) i; fin_cases i <;> norm_num, ?_⟩,
      fun i j _ ↦ by
        rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;>
          simp [DStar] at hi hj ⊢⟩
    change Matrix.diagonal (![1, 1] : Fin 2 → ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (![1, 1] : Fin 2 → ℝ) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
    simp
  have hDt : ∀ t, (D t).IsOrderedThinSVD (ofFrobLp 2 2 (M.adjoint (y t))) := fun t ↦ by
    rw [hMadj]; change (D t).IsOrderedThinSVD ((toFrobLp 2 2).symm (toFrobLp 2 2 _))
    rw [(toFrobLp 2 2).symm_apply_apply]
    refine ⟨⟨hP_orth, hP_orth,
      fun i ↦ by change 0 ≤ (![1, 1 - δ t] : Fin 2 → ℝ) i; fin_cases i <;> simp; linarith [hδ_le t],
      ?_⟩, fun i j hij ↦ by
        rw [Fin.le_def] at hij
        rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;>
          simp [D] at hi hj hij ⊢; linarith [hδ_pos t]⟩
    change Matrix.diagonal (![1 - δ t, 1] : Fin 2 → ℝ) =
      P₀ * Matrix.diagonal (![1, 1 - δ t] : Fin 2 → ℝ) * P₀ᵀ
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hxStar_mem : xStar ∈ A := by
    dsimp only [A]; rw [rankOneFrobAtoms_def]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    refine ⟨Matrix.diagonal ![1, 0], mem_rankOneMatrixAtoms_iff.2 ⟨e₀, e₀, by simp [e₀],
      by simp [e₀], ?_⟩, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, Matrix.vecMulVec_apply]
  have hgauge_xStar : Convex.atomicGauge A xStar = 1 := by
    dsimp only [A, xStar]
    rw [rankOneFrobAtoms_def, atomicGauge_image_linearEquiv,
      atomicGauge_rankOneMatrixAtoms (by decide) (by decide), Matrix.nuclearNorm_diagonal,
      Fin.sum_univ_two]; norm_num
  have hS_supp : Convex.IsAtomicSupport A xStar {xStar} := by
    simpa using isAtomicSupport_singleton_smul hxStar_mem zero_lt_one (by simpa using hgauge_xStar)
  have hf_xStar : f (B - M xStar) = 1 := by
    dsimp only [f, B, M, xStar]
    rw [ContinuousLinearMap.id_apply, norm_sq_toFrobLp_diagonal_sub, Fin.sum_univ_two]; norm_num
  have hd_yStar : dualObj₂ A M f B 1 yStar = ((-1 : ℝ) : EReal) := by
    have hDStar' : DStar.IsOrderedThinSVD (Matrix.diagonal ![1, 1]) := by
      have h := hDStar; rwa [hMadj, (toFrobLp 2 2).symm_apply_apply] at h
    have hsup : Convex.erealSupportFun A (M.adjoint yStar) = ((1 : ℝ) : EReal) := by
      rw [hMadj]; dsimp only [A, yStar]
      rw [erealSupportFun_rankOneFrobAtoms_of_svd (by decide : 0 < min 2 2) hDStar']; simp [DStar]
    have hy_sq : ‖yStar‖ ^ 2 = 2 := by
      dsimp only [yStar]; rw [norm_sq_toFrobLp_diagonal, Fin.sum_univ_two]; norm_num
    have hBy : ⟪B, yStar⟫_ℝ = 3 := by
      dsimp only [B, yStar]; rw [inner_toFrobLp_diagonal, Fin.sum_univ_two]; norm_num
    rw [dualObj₂_def, fenchelConjugate_half_norm_sq_eq, hsup, hy_sq, hBy, ← EReal.coe_mul,
      ← EReal.coe_sub, ← EReal.coe_add]; congr 1; norm_num
  have hd_yt : ∀ t, dualObj₂ A M f B 1 (y t) = ((-1 + δ t + δ t ^ 2 / 2 : ℝ) : EReal) := fun t ↦ by
    have hDt' : (D t).IsOrderedThinSVD (Matrix.diagonal ![1 - δ t, 1]) := by
      have h := hDt t; rwa [hMadj, (toFrobLp 2 2).symm_apply_apply] at h
    have hsup : Convex.erealSupportFun A (M.adjoint (y t)) = ((1 : ℝ) : EReal) := by
      rw [hMadj]; dsimp only [A, y]
      rw [erealSupportFun_rankOneFrobAtoms_of_svd (by decide : 0 < min 2 2) hDt']; simp [D]
    have hyt_sq : ‖y t‖ ^ 2 = (1 - δ t) ^ 2 + 1 := by
      dsimp only [y]; rw [norm_sq_toFrobLp_diagonal, Fin.sum_univ_two]; norm_num
    have hByt : ⟪B, y t⟫_ℝ = 3 - 2 * δ t := by
      dsimp only [B, y]; rw [inner_toFrobLp_diagonal, Fin.sum_univ_two]; norm_num; ring
    rw [dualObj₂_def, fenchelConjugate_half_norm_sq_eq, hsup, hyt_sq, hByt, ← EReal.coe_mul,
      ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  have hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₂ A M f B 1 (y t) - dualObj₂ A M f B 1 yStar).toReal ≤ (t : ℝ) ^ (-2 : ℝ) := by
    intro t ht; rw [hd_yt t, hd_yStar, ← EReal.coe_sub, EReal.toReal_coe]
    have h1 : (-1 + δ t + δ t ^ 2 / 2) - (-1) ≤ 2 * δ t := by nlinarith [hδ_pos t, hδ_le t]
    have h2 : 2 * δ t = (((t : ℝ) + 2) ^ 2)⁻¹ := by dsimp only [δ]; field_simp
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    have h3 : (((t : ℝ) + 2) ^ 2)⁻¹ ≤ ((t : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ht_pos) (by nlinarith)
    have h4 : ((t : ℝ) ^ 2)⁻¹ = (t : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
    linarith
  have hUkVk : ∀ (t : ℕ) (C : Matrix (Fin (min 1 (min 2 2))) (Fin (min 1 (min 2 2))) ℝ),
      svdTopU (D t) 1 * C * (svdTopV (D t) 1)ᵀ =
        Matrix.diagonal ![0, C ⟨0, by decide⟩ ⟨0, by decide⟩] := fun t C ↦ by
    ext i j
    have hsum1 : ∀ g : Fin (min 1 (min 2 2)) → ℝ, ∑ a, g a = g ⟨0, by decide⟩ := fun g ↦
      Finset.sum_eq_single (⟨0, by decide⟩ : Fin (min 1 (min 2 2)))
        (fun b _ hb ↦ absurd (Fin.ext (by omega)) hb) (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [Matrix.mul_apply, hsum1, Matrix.mul_apply, hsum1]
    fin_cases i <;> fin_cases j <;> simp [svdTopU_apply, svdTopV_apply, D, P, P₀]
  have hrec : ∀ t, IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU (D t) 1) (svdTopV (D t) 1))
      (x t) := fun t ↦ by
    let C₁ : Matrix (Fin (min 1 (min 2 2))) (Fin (min 1 (min 2 2))) ℝ := Matrix.of fun _ _ ↦ 1
    have hx_eq : x t = toFrobLp 2 2 (svdTopU (D t) 1 * C₁ * (svdTopV (D t) 1)ᵀ) := by
      rw [hUkVk t C₁]; rfl
    rw [hx_eq, isConeRecoveredSol_essConeSpectralLp_iff]
    intro C; rw [hUkVk t C₁, hUkVk t C]
    set c : ℝ := C ⟨0, by decide⟩ ⟨0, by decide⟩
    dsimp only [f, B, M, C₁]
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, norm_sq_toFrobLp_diagonal_sub,
      norm_sq_toFrobLp_diagonal_sub, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
    nlinarith [sq_nonneg (1 - c)]
  have hnostop : ∀ t, ¬ IsAlgStoppingAt M f B 1 (4⁻¹) (x t) := fun t ↦ by
    rw [isAlgStoppingAt_iff]
    have hfx : f (B - M (x t)) = 2 := by
      dsimp only [f, B, M, x]
      rw [ContinuousLinearMap.id_apply, norm_sq_toFrobLp_diagonal_sub, Fin.sum_univ_two]; norm_num
    rw [hfx]; norm_num
  refine ⟨xStar, yStar, {xStar}, DStar, y, D, x, ?_, TauCeti.hasLipschitzGrad_half_norm_sq,
    fun w ↦ by positivity, by simp [f], ?_, ⟨hf_xStar.le, hS_supp, by simp⟩, hDStar, rfl,
    fun t ↦ by rw [hd_yt t]; exact EReal.coe_ne_top _, hrate, hDt, hrec, hnostop⟩
  · simpa [f, div_eq_inv_mul] using TauCeti.convexOn_half_mul_norm_sq (H := E) zero_le_one
  · refine ⟨by rw [primalFeas₂_iff, hgauge_xStar, EReal.coe_one], ?_⟩
    rw [primalObj₂_def, hf_xStar, hd_yStar, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

private lemma abs_svd_sub_le_frob {m n : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin n) ℝ}
    {D₁ D₂ : Matrix.CompactSVD m n (min m n)} (h₁ : D₁.IsOrderedThinSVD A₁)
    (h₂ : D₂.IsOrderedThinSVD A₂) (i : Fin (min m n)) : |D₁.s i - D₂.s i| ≤ ‖A₁ - A₂‖ := by
  refine (h₁.abs_sub_le_frobenius h₂ i).trans_eq ?_
  have hsq : ∑ r : Fin m, ∑ c : Fin n, (A₁ r c - A₂ r c) ^ 2 = ‖A₁ - A₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_mul_rpow_neg {C r t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    Real.sqrt (C * t ^ (-r)) = Real.sqrt C * t ^ (-r / 2) := by
  rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (t ^ (-r)), ← Real.rpow_mul ht.le]; congr 2; ring

private lemma lt_of_le_of_rpow_lt {T ε_max ε r t : ℝ} (hT : 0 < T) (hr : 0 < r) (hε : 0 < ε)
    (hle : ε ≤ ε_max) (hlt : T * ε_max ^ (4 / r) * ε ^ (-4 / r) < t) : T < t := by
  have h1 : 1 ≤ ε_max ^ (4 / r) * ε ^ (-4 / r) := by
    rw [show (-4 / r : ℝ) = -(4 / r) by ring, Real.rpow_neg hε.le, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos hε _)]
    exact Real.rpow_le_rpow hε.le hle (div_pos (by norm_num) hr).le
  nlinarith

private lemma mul_rpow_neg_half_lt_one {M₀ r t : ℝ} (hM₀ : 0 ≤ M₀) (hr : 0 < r) (ht : 0 < t)
    (hlt : (M₀ + 1) ^ (2 / r) < t) : M₀ * t ^ (-r / 2) < 1 := by
  have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hlt (div_pos hr two_pos)
  rw [← Real.rpow_mul (by linarith), show (2 / r) * (r / 2) = 1 by field_simp [hr.ne'],
    Real.rpow_one] at h1
  have ht_pos : 0 < t ^ (-r / 2) := Real.rpow_pos_of_pos ht _
  have h2 := mul_lt_mul_of_pos_right h1 ht_pos
  rw [← Real.rpow_add ht, show r / 2 + -r / 2 = 0 by ring, Real.rpow_zero] at h2; linarith

private lemma mul_rpow_neg_half_lt_sq_of_rpow_lt {B r ε t : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hε : 0 < ε) (ht : 0 < t) (hlt : B ^ (4 / r) * ε ^ (-4 / r) < t) :
    B ^ 2 * t ^ (-r / 2) < ε ^ 2 := by
  have h1 : (B / ε) ^ (4 / r) = B ^ (4 / r) * ε ^ (-4 / r) := by
    rw [div_eq_mul_inv, Real.mul_rpow hB.le (inv_nonneg.2 hε.le), Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le, show -(4 / r) = -4 / r by ring]
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hB.le hε.le) _) (h1 ▸ hlt)
    (div_pos hr two_pos)
  rw [← Real.rpow_mul (div_nonneg hB.le hε.le),
    show (4 / r) * (r / 2) = ((2 : ℕ) : ℝ) by field_simp [hr.ne']; norm_num,
    Real.rpow_natCast, div_pow] at h2
  have h3 := mul_lt_mul_of_pos_right h2
    (mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos ht (-r / 2)))
  have hlhs : B ^ 2 / ε ^ 2 * (ε ^ 2 * t ^ (-r / 2)) = B ^ 2 * t ^ (-r / 2) := by
    field_simp [hε.ne']
  have hrhs : t ^ (r / 2) * (ε ^ 2 * t ^ (-r / 2)) = ε ^ 2 := by
    rw [mul_comm (ε ^ 2), ← mul_assoc, ← Real.rpow_add ht, show r / 2 + -r / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  linarith

section RelaxationComplexity

variable {m n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] F} {L : ℝ} {f : F → ℝ} {g : F → F}

private lemma coro_spectral_core (hL : 0 < L) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {α : ℝ} {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F}
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hblanket : IsBlanketFeasible (rankOneFrobAtoms m n) M f B α k xStar S)
    (hexp : ∀ S', Convex.IsAtomicSupport (rankOneFrobAtoms m n) xStar S' →
      S' ⊆ Convex.exposedAtoms (rankOneFrobAtoms m n) (M.adjoint yStar))
    {DStar : Matrix.CompactSVD m n (min m n)}
    (hDStar : DStar.IsOrderedThinSVD (ofFrobLp m n (M.adjoint yStar)))
    (hgapStar : DStar.s ⟨k, hk⟩ < DStar.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {r : ℝ} (hr : 0 < r) {y : ℕ → F}
    (hnorm : xStar ≠ 0 → ∃ (T₀ C_y : ℝ), 0 ≤ T₀ ∧ 0 ≤ C_y ∧
      ∀ t : ℕ, 1 ≤ t → T₀ < (t : ℝ) → ‖y t - yStar‖ ≤ C_y * (t : ℝ) ^ (-r / 2))
    {D : ℕ → Matrix.CompactSVD m n (min m n)}
    (hD : ∀ t, (D t).IsOrderedThinSVD (ofFrobLp m n (M.adjoint (y t))))
    {x : ℕ → EuclideanSpace ℝ (Fin m × Fin n)}
    (hx : ∀ t, IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU (D t) k) (svdTopV (D t) k))
      (x t)) :
    ∃ K > 0, ∀ (ε : ℝ), 0 < ε → ∀ (t : ℕ), 1 ≤ t → K * ε ^ (-4 / r) < (t : ℝ) →
      IsMainFeasible (rankOneFrobAtoms m n) M f B (α + ε) k (x t) ∧
        IsAlgStoppingAt M f B α ε (x t) := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt hk
  have hm : 0 < m := (Nat.lt_min.1 h0).1; have hn : 0 < n := (Nat.lt_min.1 h0).2
  have hfB_le : ∀ t, f (B - M (x t)) ≤ f B := fun t ↦ by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin m × Fin n)) ∈
        essConeSpectralLp (svdTopU (D t) k) (svdTopV (D t) k) := by
      rw [essConeSpectralLp_def]; exact ⟨0, mem_essConeSpectral_iff.2 ⟨0, by simp⟩, map_zero _⟩
    simpa using (hx t).2 0 h0_mem
  have hcard : ∀ t, Convex.atomicCard (rankOneFrobAtoms m n) (x t) ≤ (k : ℕ∞) := fun t ↦
    (essConeSpectralLp_card_le hm hn _ _ (hx t).1).trans (Nat.cast_le.2 (min_le_left _ _))
  suffices hmain : ∃ K > 0, ∀ (ε : ℝ), 0 < ε → ∀ (t : ℕ), 1 ≤ t → K * ε ^ (-4 / r) < (t : ℝ) →
      f (B - M (x t)) ≤ α + ε by
    obtain ⟨K, hK, hfit⟩ := hmain
    exact ⟨K, hK, fun ε hε t ht hlt ↦ ⟨⟨hfit ε hε t ht hlt, hcard t⟩, hfit ε hε t ht hlt⟩⟩
  by_cases hx0 : xStar = 0
  · refine ⟨1, zero_lt_one, fun ε hε t _ _ ↦ ?_⟩
    have hf0 : f B ≤ α := by simpa [hx0] using hblanket.1
    linarith [hfB_le t]
  · obtain ⟨T₀, C_y, hT₀, hCy, hynorm⟩ := hnorm hx0
    set A := rankOneFrobAtoms m n
    set Δ : ℝ := DStar.s ⟨0, h0⟩ - DStar.s ⟨k, hk⟩
    have hΔ : 0 < Δ := sub_pos.2 hgapStar
    set C_spec : ℝ := spectralRecoveryConst M L f B xStar
    have hC_spec : 0 ≤ C_spec := by dsimp only [C_spec]; rw [spectralRecoveryConst_def]; positivity
    set ε_max : ℝ := max (f B - α) 1
    set M_gap : ℝ := 4 * ‖M.adjoint‖ * C_y / Δ
    have hM_gap : 0 ≤ M_gap := by positivity
    set T_warm : ℝ := max (T₀ + 1) ((M_gap + 1) ^ (2 / r))
    have hT_warm : 0 < T_warm := (by linarith : 0 < T₀ + 1).trans_le (le_max_left _ _)
    set Q : ℝ := C_spec ^ 2 * (4 * atomicOpNorm A M * C_y / Δ)
    have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (atomicOpNorm_nonneg A M)) hCy) hΔ.le)
    set B_rec : ℝ := Real.sqrt Q + 1
    have hB_rec : 0 < B_rec := by linarith [Real.sqrt_nonneg Q]
    set K : ℝ := max (T_warm * ε_max ^ (4 / r)) (B_rec ^ (4 / r))
    refine ⟨K, (Real.rpow_pos_of_pos hB_rec _).trans_le (le_max_right _ _),
      fun ε hε t ht hlt ↦ ?_⟩
    rcases le_or_gt ε_max ε with hbig | hsmall
    · linarith [hfB_le t, (le_max_left (f B - α) 1).trans hbig]
    · have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      have hTw_lt : T_warm < (t : ℝ) := lt_of_le_of_rpow_lt hT_warm hr hε hsmall.le
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.le _)).trans_lt hlt)
      have hT₀_lt : T₀ < (t : ℝ) :=
        (by linarith [le_max_left (T₀ + 1) ((M_gap + 1) ^ (2 / r))] : T₀ < T_warm).trans hTw_lt
      have hyn : ‖y t - yStar‖ ≤ C_y * (t : ℝ) ^ (-r / 2) := hynorm t ht hT₀_lt
      have hMg_one : M_gap * (t : ℝ) ^ (-r / 2) < 1 :=
        mul_rpow_neg_half_lt_one hM_gap hr ht_pos ((le_max_right _ _).trans_lt hTw_lt)
      have hpert_le : 2 * ‖M.adjoint‖ * ‖y t - yStar‖ ≤ Δ / 2 := by
        have hm := mul_lt_mul_of_pos_left hMg_one hΔ
        have heq : Δ * (M_gap * (t : ℝ) ^ (-r / 2)) =
            4 * ‖M.adjoint‖ * (C_y * (t : ℝ) ^ (-r / 2)) := by
          dsimp only [M_gap]; field_simp [hΔ.ne']
        have h2 := mul_le_mul_of_nonneg_left hyn (by positivity : 0 ≤ 4 * ‖M.adjoint‖)
        linarith
      have hZ_diff : ‖ofFrobLp m n (M.adjoint (y t)) - ofFrobLp m n (M.adjoint yStar)‖ ≤
          ‖M.adjoint‖ * ‖y t - yStar‖ := by
        rw [← map_sub, norm_ofFrobLp, ← map_sub]; exact M.adjoint.le_opNorm _
      have hs0 := (abs_svd_sub_le_frob (hD t) hDStar ⟨0, h0⟩).trans hZ_diff
      have hsk := (abs_svd_sub_le_frob (hD t) hDStar ⟨k, hk⟩).trans hZ_diff
      have hgap_t_ge : Δ / 2 ≤ (D t).s ⟨0, h0⟩ - (D t).s ⟨k, hk⟩ := by
        have h0' : DStar.s ⟨0, h0⟩ - (D t).s ⟨0, h0⟩ ≤ ‖M.adjoint‖ * ‖y t - yStar‖ := by
          linarith [neg_abs_le ((D t).s ⟨0, h0⟩ - DStar.s ⟨0, h0⟩)]
        have hk' := (le_abs_self ((D t).s ⟨k, hk⟩ - DStar.s ⟨k, hk⟩)).trans hsk
        dsimp only [Δ] at hpert_le ⊢; linarith
      have hgap_t : (D t).s ⟨k, hk⟩ < (D t).s ⟨0, h0⟩ := by linarith [half_pos hΔ]
      set tol_t : ℝ := 2 * atomicOpNorm A M * ‖y t - yStar‖
      have htol_nn : 0 ≤ tol_t :=
        mul_nonneg (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M)) (norm_nonneg _)
      have hobj := prop_spectral_of_subset hL hLip hf_nonneg hf_zero hk_pos hk (hD t) hgap_t
        htol_nn (fun S' hS' ↦ (hexp S' hS').trans
          (exposedAtoms_subset_approxExposedAtoms_of_norm_sub (isBounded_rankOneFrobAtoms m n)
            le_rfl)) (hx t)
      have hdiv_le : tol_t / ((D t).s ⟨0, h0⟩ - (D t).s ⟨k, hk⟩) ≤
          (4 * atomicOpNorm A M * C_y / Δ) * (t : ℝ) ^ (-r / 2) := by
        have htol_le : tol_t ≤ 2 * atomicOpNorm A M * (C_y * (t : ℝ) ^ (-r / 2)) :=
          mul_le_mul_of_nonneg_left hyn (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M))
        calc tol_t / ((D t).s ⟨0, h0⟩ - (D t).s ⟨k, hk⟩)
            ≤ tol_t / (Δ / 2) := div_le_div_of_nonneg_left htol_nn (half_pos hΔ) hgap_t_ge
          _ ≤ (2 * atomicOpNorm A M * (C_y * (t : ℝ) ^ (-r / 2))) / (Δ / 2) :=
              div_le_div_of_nonneg_right htol_le (half_pos hΔ).le
          _ = (4 * atomicOpNorm A M * C_y / Δ) * (t : ℝ) ^ (-r / 2) := by field_simp [hΔ.ne']; ring
      have hB_sq_lt : B_rec ^ 2 * (t : ℝ) ^ (-r / 2) < ε ^ 2 :=
        mul_rpow_neg_half_lt_sq_of_rpow_lt hB_rec hr hε ht_pos
          ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _)).trans_lt hlt)
      have hQ_le_B : Q ≤ B_rec ^ 2 := (Real.sq_sqrt hQ).symm ▸
        pow_le_pow_left₀ (Real.sqrt_nonneg Q) (by dsimp only [B_rec]; linarith) 2
      have hsq_err : (C_spec * Real.sqrt (tol_t / ((D t).s ⟨0, h0⟩ - (D t).s ⟨k, hk⟩))) ^ 2 ≤
          ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg htol_nn (sub_pos.2 hgap_t).le)]
        calc C_spec ^ 2 * (tol_t / ((D t).s ⟨0, h0⟩ - (D t).s ⟨k, hk⟩))
            ≤ C_spec ^ 2 * ((4 * atomicOpNorm A M * C_y / Δ) * (t : ℝ) ^ (-r / 2)) :=
              mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg _)
          _ = Q * (t : ℝ) ^ (-r / 2) := by dsimp only [Q]; ring
          _ ≤ B_rec ^ 2 * (t : ℝ) ^ (-r / 2) :=
              mul_le_mul_of_nonneg_right hQ_le_B (Real.rpow_nonneg ht_pos.le _)
          _ ≤ ε ^ 2 := hB_sq_lt.le
      have herr_le : C_spec * Real.sqrt (tol_t / ((D t).s ⟨0, h0⟩ - (D t).s ⟨k, hk⟩)) ≤ ε :=
        (sq_le_sq₀ (mul_nonneg hC_spec (Real.sqrt_nonneg _)) hε.le).1 hsq_err
      linarith [hblanket.1]

/-- Polynomial `O(ε^{-4/r})` spectral iteration complexity for `(P₁)`–`(D₁)` under an optimal
singular-value gap `DStar.s ⟨k, hk⟩ < DStar.s ⟨0, _⟩`. -/
theorem coro_spectral₁ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {lam α : ℝ} {k : ℕ} (hlam : 0 < lam) (hk_pos : 0 < k) (hk : k < min m n)
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F}
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hOpt : IsPrimalDualOpt₁ (rankOneFrobAtoms m n) M f B lam xStar yStar)
    (hblanket : IsBlanketFeasible (rankOneFrobAtoms m n) M f B α k xStar S)
    {DStar : Matrix.CompactSVD m n (min m n)}
    (hDStar : DStar.IsOrderedThinSVD (ofFrobLp m n (M.adjoint yStar)))
    (hgapStar : DStar.s ⟨k, hk⟩ < DStar.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {C_rate r : ℝ} (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    {y : ℕ → F} (hy_feas : ∀ t, 1 ≤ t → dualFeas₁ (rankOneFrobAtoms m n) M lam (y t))
    (hy_top : ∀ t, 1 ≤ t → dualObj₁ f B (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₁ f B (y t) - dualObj₁ f B yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    {D : ℕ → Matrix.CompactSVD m n (min m n)}
    (hD : ∀ t, (D t).IsOrderedThinSVD (ofFrobLp m n (M.adjoint (y t))))
    {x : ℕ → EuclideanSpace ℝ (Fin m × Fin n)}
    (hx : ∀ t, IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU (D t) k) (svdTopV (D t) k))
      (x t)) :
    ∃ K > 0, ∀ (ε : ℝ), 0 < ε → ∀ (t : ℕ), 1 ≤ t → K * ε ^ (-4 / r) < (t : ℝ) →
      IsMainFeasible (rankOneFrobAtoms m n) M f B (α + ε) k (x t) ∧
        IsAlgStoppingAt M f B α ε (x t) :=
  coro_spectral_core hL hLip hf_nonneg hf_zero hk_pos hk hblanket
    (fun _ hS' ↦ subset_exposedAtoms_of_isPrimalDualOpt₁ hlam hOpt hS') hDStar hgapStar hr
    (fun _ ↦ ⟨0, Real.sqrt (2 * L * C_rate), le_rfl, Real.sqrt_nonneg _, fun t ht _ ↦ by
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      exact (norm_sub_le_sqrt_dualGap₁ hL hf hLip (hOpt.isDualOpt₁ hlam) hOpt.dualObj₁_ne_top
        (hy_feas t ht) (hy_top t ht)).trans
        ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrate t ht) (by positivity))).trans_eq
          (by rw [← mul_assoc, sqrt_mul_rpow_neg (by positivity) ht_pos]))⟩)
    hD hx

/-- Polynomial `O(ε^{-4/r})` spectral iteration complexity for `(P₂)`–`(D₂)` under an optimal
singular-value gap `DStar.s ⟨k, hk⟩ < DStar.s ⟨0, _⟩`. -/
theorem coro_spectral₂ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {τ α : ℝ} {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F}
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hOpt : IsPrimalDualOpt₂ (rankOneFrobAtoms m n) M f B τ xStar yStar)
    (hblanket : IsBlanketFeasible (rankOneFrobAtoms m n) M f B α k xStar S)
    {DStar : Matrix.CompactSVD m n (min m n)}
    (hDStar : DStar.IsOrderedThinSVD (ofFrobLp m n (M.adjoint yStar)))
    (hgapStar : DStar.s ⟨k, hk⟩ < DStar.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {C_rate r : ℝ} (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    {y : ℕ → F} (hy_top : ∀ t, 1 ≤ t → dualObj₂ (rankOneFrobAtoms m n) M f B τ (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₂ (rankOneFrobAtoms m n) M f B τ (y t) -
        dualObj₂ (rankOneFrobAtoms m n) M f B τ yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    {D : ℕ → Matrix.CompactSVD m n (min m n)}
    (hD : ∀ t, (D t).IsOrderedThinSVD (ofFrobLp m n (M.adjoint (y t))))
    {x : ℕ → EuclideanSpace ℝ (Fin m × Fin n)}
    (hx : ∀ t, IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU (D t) k) (svdTopV (D t) k))
      (x t)) :
    ∃ K > 0, ∀ (ε : ℝ), 0 < ε → ∀ (t : ℕ), 1 ≤ t → K * ε ^ (-4 / r) < (t : ℝ) →
      IsMainFeasible (rankOneFrobAtoms m n) M f B (α + ε) k (x t) ∧
        IsAlgStoppingAt M f B α ε (x t) := by
  have h0 : 0 < min m n := Nat.zero_lt_of_lt hk
  have h0_hull := zero_mem_convexHull_rankOneFrobAtoms (Nat.lt_min.1 h0).1 (Nat.lt_min.1 h0).2
  have hAne : (rankOneFrobAtoms m n).Nonempty := convexHull_nonempty_iff.1 ⟨0, h0_hull⟩
  have hAbd := isBounded_rankOneFrobAtoms m n
  have hτ : 0 ≤ τ := EReal.coe_nonneg.1 ((Convex.atomicGauge_nonneg _ xStar).trans hOpt.1)
  exact coro_spectral_core hL hLip hf_nonneg hf_zero hk_pos hk hblanket
    (fun _ hS' ↦ subset_exposedAtoms_of_isPrimalDualOpt₂ h0_hull hAbd hOpt hS') hDStar hgapStar hr
    (fun _ ↦ ⟨0, Real.sqrt (2 * L * C_rate), le_rfl, Real.sqrt_nonneg _, fun t ht _ ↦ by
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      exact (norm_sub_le_sqrt_dualGap₂ hL hf hLip hAne hAbd hτ (hOpt.isDualOpt₂ h0_hull (.inr hAbd))
        hOpt.dualObj₂_ne_top (hy_top t ht)).trans
        ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrate t ht) (by positivity))).trans_eq
          (by rw [← mul_assoc, sqrt_mul_rpow_neg (by positivity) ht_pos]))⟩)
    hD hx

/-- Polynomial `O(ε^{-4/r})` spectral iteration complexity for `(P₃)`–`(D₃)` under an optimal
singular-value gap `DStar.s ⟨k, hk⟩ < DStar.s ⟨0, _⟩`. -/
theorem coro_spectral₃ (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_zero : f 0 = 0)
    {B : F} {α betaStar : ℝ} {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {xStar : EuclideanSpace ℝ (Fin m × Fin n)} {yStar : F}
    {S : Set (EuclideanSpace ℝ (Fin m × Fin n))}
    (hOpt : IsPrimalDualOpt₃ (rankOneFrobAtoms m n) M f B α xStar yStar betaStar)
    (hblanket : IsBlanketFeasible (rankOneFrobAtoms m n) M f B α k xStar S)
    {DStar : Matrix.CompactSVD m n (min m n)}
    (hDStar : DStar.IsOrderedThinSVD (ofFrobLp m n (M.adjoint yStar)))
    (hgapStar : DStar.s ⟨k, hk⟩ < DStar.s ⟨0, Nat.zero_lt_of_lt hk⟩)
    {C_rate r : ℝ} (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    {y : ℕ → F} (hy_feas : ∀ t, 1 ≤ t → dualFeas₃ (rankOneFrobAtoms m n) M (y t))
    (hy_top : ∀ t, 1 ≤ t → dualObj₃ f B α (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₃ f B α (y t) - dualObj₃ f B α yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    {D : ℕ → Matrix.CompactSVD m n (min m n)}
    (hD : ∀ t, (D t).IsOrderedThinSVD (ofFrobLp m n (M.adjoint (y t))))
    {x : ℕ → EuclideanSpace ℝ (Fin m × Fin n)}
    (hx : ∀ t, IsConeRecoveredSol M f B (essConeSpectralLp (svdTopU (D t) k) (svdTopV (D t) k))
      (x t)) :
    ∃ K > 0, ∀ (ε : ℝ), 0 < ε → ∀ (t : ℕ), 1 ≤ t → K * ε ^ (-4 / r) < (t : ℝ) →
      IsMainFeasible (rankOneFrobAtoms m n) M f B (α + ε) k (x t) ∧
        IsAlgStoppingAt M f B α ε (x t) :=
  coro_spectral_core hL hLip hf_nonneg hf_zero hk_pos hk hblanket
    (fun _ hS' ↦ subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hS') hDStar hgapStar hr
    (fun hx0 ↦ by
      obtain ⟨C₃, hC₃, hbound⟩ :=
        norm_sub_le_of_dualObj₃_gap (isBounded_rankOneFrobAtoms m n) hL hf hLip hOpt hx0
      refine ⟨(C_rate + 1) ^ (1 / r), 2 * C₃ * Real.sqrt C_rate,
        Real.rpow_nonneg (by positivity) _, by positivity, fun t ht hT₀ ↦ ?_⟩
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      have hCr_one : C_rate * (t : ℝ) ^ (-r) < 1 := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hT₀ hr
        rw [← Real.rpow_mul (by positivity), show (1 / r) * r = 1 by field_simp [hr.ne'],
          Real.rpow_one] at h1
        have ht_neg : 0 < (t : ℝ) ^ (-r) := Real.rpow_pos_of_pos ht_pos _
        have h2 := mul_lt_mul_of_pos_right h1 ht_neg
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero] at h2; linarith
      set gap : ℝ := (dualObj₃ f B α (y t) - dualObj₃ f B α yStar).toReal
      have hgap_nn : 0 ≤ gap := by
        by_contra hneg; rw [not_le] at hneg
        have hb := hbound (y t) (hy_feas t ht) (hy_top t ht)
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le, zero_add] at hb
        nlinarith [norm_nonneg (y t - yStar)]
      have hgap_le_sqrt : gap ≤ Real.sqrt gap := by
        have hs := Real.sqrt_one ▸ Real.sqrt_le_sqrt ((hrate t ht).trans hCr_one.le)
        nlinarith [Real.mul_self_sqrt hgap_nn, Real.sqrt_nonneg gap]
      exact (hbound (y t) (hy_feas t ht) (hy_top t ht)).trans
        ((by nlinarith : C₃ * (Real.sqrt gap + gap) ≤ 2 * C₃ * Real.sqrt gap).trans
          ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrate t ht)) (by positivity)).trans_eq
            (by rw [sqrt_mul_rpow_neg hC_rate ht_pos]; ring))))
    hD hx

end RelaxationComplexity

end SpectralComplexityAndErratum

/-! ### 6. Joint `3 × 3` Spectral Non-Vacuity Witness -/

section SpectralJointWitness

/-- Concrete `3 × 3` rank-1 recovery problem (`m = n = 3`, `k = 1`, `M = id`,
`f w = ‖w‖ ^ 2 / 2`, `B = toFrobLp 3 3 (Matrix.diagonal ![3, 2⁻¹, 0])`, `lam = 1`, `α = 5 / 8`)
satisfying all standing hypotheses of truncated-SVD Hausdorff bounds, spectral primal-recovery
bounds, and `O(ε^{-4/r})` iteration complexity simultaneously with `xStar ≠ 0` and strict optimal
singular-value gap `DStar.s 1 = 2⁻¹ < 1 = DStar.s 0`. -/
theorem exists_spectral_joint_witness_fin_three :
    let E := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let A := rankOneFrobAtoms 3 3
    let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let f : E → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let B : E := toFrobLp 3 3 (Matrix.diagonal ![3, 2⁻¹, 0])
    ∃ (xStar yStar : E) (S : Set E) (DStar : Matrix.CompactSVD 3 3 (min 3 3)),
      xStar ≠ 0 ∧ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f id ∧ (∀ w, 0 ≤ f w) ∧
      f 0 = 0 ∧ IsPrimalDualOpt₁ A M f B 1 xStar yStar ∧
      IsBlanketFeasible A M f B (5 / 8) 1 xStar S ∧
      DStar.IsOrderedThinSVD (ofFrobLp 3 3 (M.adjoint yStar)) ∧
      DStar.s ⟨1, by decide⟩ < DStar.s ⟨0, by decide⟩ := by
  intro E A M f B
  let I₃ : Matrix (Fin 3) (Fin (min 3 3)) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let a₀ : E := toFrobLp 3 3 (Matrix.diagonal ![1, 0, 0])
  let xStar : E := toFrobLp 3 3 (Matrix.diagonal ![2, 0, 0])
  let yStar : E := toFrobLp 3 3 (Matrix.diagonal ![1, 2⁻¹, 0])
  let DStar : Matrix.CompactSVD 3 3 (min 3 3) := ⟨I₃, ![1, 2⁻¹, 0], I₃⟩
  have hMadj : M.adjoint yStar = yStar := by
    dsimp only [M]; rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hDStar : DStar.IsOrderedThinSVD (ofFrobLp 3 3 (M.adjoint yStar)) := by
    rw [hMadj]; change DStar.IsOrderedThinSVD ((toFrobLp 3 3).symm (toFrobLp 3 3 _))
    rw [(toFrobLp 3 3).symm_apply_apply]
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by change 0 ≤ (![1, 2⁻¹, 0] : Fin 3 → ℝ) i; fin_cases i <;> norm_num, ?_⟩,
      fun i j hij ↦ by
        rw [Fin.le_def] at hij
        rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩ <;>
          simp [DStar] at hi hj hij ⊢; norm_num⟩
    change Matrix.diagonal (![1, 2⁻¹, 0] : Fin 3 → ℝ) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (![1, 2⁻¹, 0] : Fin 3 → ℝ) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
    simp
  have ha₀_mem : a₀ ∈ A := by
    dsimp only [A]; rw [rankOneFrobAtoms_def]
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    refine ⟨Matrix.diagonal ![1, 0, 0], mem_rankOneMatrixAtoms_iff.2 ⟨e₀, e₀, by simp [e₀],
      by simp [e₀], ?_⟩, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, Matrix.vecMulVec_apply]
  have hxStar_smul : xStar = (2 : ℝ) • a₀ := by
    dsimp only [xStar, a₀]; rw [← map_smul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hgauge_xStar : Convex.atomicGauge A xStar = ((2 : ℝ) : EReal) := by
    dsimp only [A, xStar]
    rw [rankOneFrobAtoms_def, atomicGauge_image_linearEquiv,
      atomicGauge_rankOneMatrixAtoms (by decide) (by decide), Matrix.nuclearNorm_diagonal,
      Fin.sum_univ_three]; norm_num
  have hS_supp : Convex.IsAtomicSupport A xStar {a₀} :=
    hxStar_smul ▸ isAtomicSupport_singleton_smul ha₀_mem two_pos (hxStar_smul ▸ hgauge_xStar)
  have hf_xStar : f (B - M xStar) = 5 / 8 := by
    dsimp only [f, B, M, xStar]
    rw [ContinuousLinearMap.id_apply, norm_sq_toFrobLp_diagonal_sub, Fin.sum_univ_three]; norm_num
  have hsup : Convex.erealSupportFun A (M.adjoint yStar) = ((1 : ℝ) : EReal) := by
    have hDStar' : DStar.IsOrderedThinSVD (Matrix.diagonal ![1, 2⁻¹, 0]) := by
      have h := hDStar; rwa [hMadj, (toFrobLp 3 3).symm_apply_apply] at h
    rw [hMadj]; dsimp only [A, yStar]
    rw [erealSupportFun_rankOneFrobAtoms_of_svd (by decide : 0 < min 3 3) hDStar']; simp [DStar]
  have hopt : IsPrimalDualOpt₁ A M f B 1 xStar yStar := by
    refine ⟨by rw [dualFeas₁_iff, hsup], ?_⟩
    rw [primalObj₁_def, dualObj₁_def, hf_xStar, hgauge_xStar, fenchelConjugate_half_norm_sq_eq]
    have hy_sq : ‖yStar‖ ^ 2 = 5 / 4 := by
      dsimp only [yStar]; rw [norm_sq_toFrobLp_diagonal, Fin.sum_univ_three]; norm_num
    have hBy : ⟪B, yStar⟫_ℝ = 13 / 4 := by
      dsimp only [B, yStar]; rw [inner_toFrobLp_diagonal, Fin.sum_univ_three]; norm_num
    rw [hy_sq, hBy, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_eq_coe_iff]; norm_num
  have hx_ne : xStar ≠ 0 := fun h ↦ by
    have h00 : (toFrobLp 3 3).symm xStar 0 0 = 0 := by rw [h, map_zero]; rfl
    dsimp only [xStar] at h00; rw [(toFrobLp 3 3).symm_apply_apply] at h00; norm_num at h00
  refine ⟨xStar, yStar, {a₀}, DStar, hx_ne, ?_, TauCeti.hasLipschitzGrad_half_norm_sq,
    fun w ↦ by positivity, by simp [f], hopt, ⟨hf_xStar.le, hS_supp, by simp⟩, hDStar,
    by norm_num [DStar]⟩
  simpa [f, div_eq_inv_mul] using TauCeti.convexOn_half_mul_norm_sq (H := E) zero_le_one

end SpectralJointWitness

end Papers.arxiv_2107_11373

end
