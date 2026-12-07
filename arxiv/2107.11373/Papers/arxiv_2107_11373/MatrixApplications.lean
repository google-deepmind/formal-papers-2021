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

public import Papers.arxiv_2107_11373.AtomIdentification
public import Papers.arxiv_2107_11373.FrobBridge

/-!
# Matrix Applications: Low-Rank Matrix Completion, Partial SVD Limitation, and RPCA

Concrete matrix specializations of the cardinality-constrained structured data-fitting framework:
low-rank matrix completion via coordinate-masking operators, the arbitrary-dimension counterexample
showing that partial singular value decompositions of arbitrarily accurate dual approximations fail
to contain the true primal support, and robust principal component analysis via the Minkowski sum
of scaled rank-one and signed-entry matrix dictionaries.

## Main declarations

* **LRMC**: `Papers.arxiv_2107_11373.matrixMaskCLM`, `adjoint_matrixMaskCLM`,
  `matrixMaskCLM_idem`, `norm_matrixMaskCLM_le_one`,
  `atomicOpNorm_rankOneFrobAtoms_matrixMaskCLM_le_one`, `isMainFeasible_lrmc_iff`,
  `isPrimalOpt₃_lrmc_iff`, `isConeRecoveredSol_lrmc_iff`.
* **Partial SVD limitation**: `Papers.arxiv_2107_11373.partialSvdU`,
  `partialSvdU_mem_orthogonalGroup`, `partialSvdB`, `partialSvdXStar`, `partialSvdYStar`,
  `partialSvdYHat`, `partialSvd_isPrimalDualOpt₂`, `partialSvd_exposedAtoms_and_support_unique`,
  `partialSvd_norm_YHat_sub_YStar`, `partialSvd_not_mem_essConeSpectral_canonical`,
  `partialSvd_not_mem_essConeSpectral_any_thinSVD`.
* **RPCA**: `Papers.arxiv_2107_11373.matrixSignedUnitAtoms`, `matrixEntryL1Norm`, `rpcaAtoms`,
  `atomicGauge_matrixSignedUnitAtoms`, `atomicGauge_rpcaAtoms`, `rpca_min_equiv`,
  `rpca_isPrimalOpt₃_equiv`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`): Section 6.2,
Example 11 (`\label{ex:mc}`, `\eqref{eq:lrmc}`, `\eqref{eq:mc}`, `main.tex:570-600`); Section 6.2,
Example 12 (`\label{ex:partial-svd}`, `\eqref{eq:example_P}`, `\eqref{eq:example_D}`,
`main.tex:606-638`); Section 7.3 (`\label{sec:rpca}`, `\eqref{eq:rpca}`, `main.tex:824-838`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise

namespace Papers.arxiv_2107_11373

/-! ### 1. Low-Rank Matrix Completion -/
section LowRankMatrixCompletion

private def matrixMaskLinearMap (m n : ℕ) (Ω : Finset (Fin m × Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun x := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ if p ∈ Ω then x.ofLp p else 0)
  map_add' x y := by ext p; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext p; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;>
      ring

/-- Coordinate-mask continuous linear operator on `EuclideanSpace ℝ (Fin m × Fin n)`, retaining
entries indexed by `Ω` and zeroing out entries outside `Ω`. -/
def matrixMaskCLM (m n : ℕ) (Ω : Finset (Fin m × Fin n)) :
    EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  (matrixMaskLinearMap m n Ω).toContinuousLinearMap
/-- Coordinatewise evaluation of `Papers.arxiv_2107_11373.matrixMaskCLM`. -/
@[simp, grind =] theorem matrixMaskCLM_apply (m n : ℕ) (Ω : Finset (Fin m × Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) (p : Fin m × Fin n) :
    (matrixMaskCLM m n Ω x).ofLp p = if p ∈ Ω then x.ofLp p else 0 := by rfl
/-- The coordinate-mask continuous linear map `matrixMaskCLM m n Ω` is self-adjoint. -/
theorem adjoint_matrixMaskCLM (m n : ℕ) (Ω : Finset (Fin m × Fin n)) :
    (matrixMaskCLM m n Ω).adjoint = matrixMaskCLM m n Ω := by
  ext y : 1; refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [RCLike.inner_apply, conj_trivial]
  change y.ofLp p * (matrixMaskCLM m n Ω x).ofLp p = (matrixMaskCLM m n Ω y).ofLp p * x.ofLp p
  rw [matrixMaskCLM_apply, matrixMaskCLM_apply]; split_ifs <;> ring
/-- The coordinate-mask continuous linear map `matrixMaskCLM m n Ω` is idempotent. -/
@[simp, grind =] theorem matrixMaskCLM_idem (m n : ℕ) (Ω : Finset (Fin m × Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    matrixMaskCLM m n Ω (matrixMaskCLM m n Ω x) = matrixMaskCLM m n Ω x := by
  ext p
  change (matrixMaskCLM m n Ω (matrixMaskCLM m n Ω x)).ofLp p = (matrixMaskCLM m n Ω x).ofLp p
  rw [matrixMaskCLM_apply, matrixMaskCLM_apply]; split_ifs <;> rfl
private lemma norm_sq_matrixMaskCLM (m n : ℕ) (Ω : Finset (Fin m × Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    ‖matrixMaskCLM m n Ω x‖ ^ 2 = ∑ p ∈ Ω, (x.ofLp p) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ p : Fin m × Fin n, ‖matrixMaskCLM m n Ω x p‖ ^ 2 =
      ∑ p : Fin m × Fin n, (if p ∈ Ω then (x.ofLp p) ^ 2 else 0) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [matrixMaskCLM_apply]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]
private lemma norm_matrixMaskCLM_apply_le (m n : ℕ) (Ω : Finset (Fin m × Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : ‖matrixMaskCLM m n Ω x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x); rw [norm_sq_matrixMaskCLM, PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω)
    fun p _ _ ↦ sq_nonneg _).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
  change (x.ofLp p) ^ 2 = ‖x.ofLp p‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]
/-- The operator norm of `matrixMaskCLM m n Ω` is at most `1`. -/
theorem norm_matrixMaskCLM_le_one (m n : ℕ) (Ω : Finset (Fin m × Fin n)) :
    ‖matrixMaskCLM m n Ω‖ ≤ 1 := (matrixMaskCLM m n Ω).opNorm_le_bound zero_le_one fun x ↦ by
  simpa only [one_mul] using norm_matrixMaskCLM_apply_le m n Ω x
/-- Induced atomic operator norm of `matrixMaskCLM m n Ω` on `rankOneFrobAtoms m n` is `≤ 1`. -/
theorem atomicOpNorm_rankOneFrobAtoms_matrixMaskCLM_le_one (m n : ℕ) (Ω : Finset (Fin m × Fin n)) :
    atomicOpNorm (rankOneFrobAtoms m n) (matrixMaskCLM m n Ω) ≤ 1 := by
  rw [atomicOpNorm_def]; refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨a, ha, rfl⟩; rw [rankOneFrobAtoms_def] at ha; obtain ⟨X, hX, rfl⟩ := ha
  exact (norm_matrixMaskCLM_apply_le m n Ω (toFrobLp m n X)).trans_eq
    ((norm_toFrobLp X).trans (norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms hX))
private lemma half_norm_sq_matrixMaskCLM_sub (m n : ℕ) (Ω : Finset (Fin m × Fin n))
    (B X : Matrix (Fin m) (Fin n) ℝ) :
    ‖matrixMaskCLM m n Ω (toFrobLp m n B) - matrixMaskCLM m n Ω (toFrobLp m n X)‖ ^ 2 / 2 =
      ∑ p ∈ Ω, (X p.1 p.2 - B p.1 p.2) ^ 2 / 2 := by
  rw [← map_sub, ← map_sub, norm_sq_matrixMaskCLM, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [toFrobLp_ofLp_apply, Matrix.sub_apply]; ring
/-- Feasibility of `X` (`0 < m`, `0 < n`) for `IsMainFeasible` with `rankOneFrobAtoms m n`,
`matrixMaskCLM m n Ω`, and loss `‖w‖ ^ 2 / 2` is equivalent to masked residual `≤ α` and
`X.rank ≤ k`. -/
theorem isMainFeasible_lrmc_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Ω : Finset (Fin m × Fin n)) (B X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (k : ℕ) :
    IsMainFeasible (rankOneFrobAtoms m n) (matrixMaskCLM m n Ω) (fun w ↦ ‖w‖ ^ 2 / 2)
        (matrixMaskCLM m n Ω (toFrobLp m n B)) α k (toFrobLp m n X) ↔
      (∑ p ∈ Ω, (X p.1 p.2 - B p.1 p.2) ^ 2 / 2 ≤ α) ∧ X.rank ≤ k := by
  rw [isMainFeasible_iff, half_norm_sq_matrixMaskCLM_sub, rankOneFrobAtoms_def,
    atomicCard_image_linearEquiv, atomicCard_rankOneMatrixAtoms hm hn, Nat.cast_le]
/-- Optimality of `XStar` (`0 < m`, `0 < n`) for `IsPrimalOpt₃` with `rankOneFrobAtoms m n`,
`matrixMaskCLM m n Ω`, and loss `‖w‖ ^ 2 / 2` is equivalent to minimizing `Matrix.nuclearNorm X`
subject to `∑ p ∈ Ω, (X p.1 p.2 - B p.1 p.2) ^ 2 / 2 ≤ α`. -/
theorem isPrimalOpt₃_lrmc_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Ω : Finset (Fin m × Fin n)) (B XStar : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    IsPrimalOpt₃ (rankOneFrobAtoms m n) (matrixMaskCLM m n Ω) (fun w ↦ ‖w‖ ^ 2 / 2)
        (matrixMaskCLM m n Ω (toFrobLp m n B)) α (toFrobLp m n XStar) ↔
      (∑ p ∈ Ω, (XStar p.1 p.2 - B p.1 p.2) ^ 2 / 2 ≤ α) ∧
        ∀ X : Matrix (Fin m) (Fin n) ℝ, (∑ p ∈ Ω, (X p.1 p.2 - B p.1 p.2) ^ 2 / 2 ≤ α) →
          Matrix.nuclearNorm XStar ≤ Matrix.nuclearNorm X := by
  have hobj (Y : Matrix (Fin m) (Fin n) ℝ) :
      primalObj₃ (rankOneFrobAtoms m n) (toFrobLp m n Y) = (Matrix.nuclearNorm Y : EReal) := by
    rw [primalObj₃_apply, rankOneFrobAtoms_def, atomicGauge_image_linearEquiv,
      atomicGauge_rankOneMatrixAtoms hm hn]
  rw [isPrimalOpt₃_iff, primalFeas₃_iff, half_norm_sq_matrixMaskCLM_sub]
  refine and_congr_right fun _ ↦ ⟨fun h X hX ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := h (toFrobLp m n X) (by rwa [primalFeas₃_iff, half_norm_sq_matrixMaskCLM_sub])
    rwa [hobj, hobj, EReal.coe_le_coe_iff] at hle
  · let X : Matrix (Fin m) (Fin n) ℝ := ofFrobLp m n x
    have hx_eq : x = toFrobLp m n X := ((toFrobLp m n).apply_symm_apply x).symm
    rw [hx_eq, primalFeas₃_iff, half_norm_sq_matrixMaskCLM_sub] at hx
    rw [hx_eq, hobj, hobj, EReal.coe_le_coe_iff]; exact h X hx
/-- Optimality of `Uk * Chat * Vkᵀ` for `IsConeRecoveredSol` over `essConeSpectralLp Uk Vk` under
`matrixMaskCLM m n Ω` and loss `‖w‖ ^ 2 / 2` is equivalent to `Chat` minimizing
`∑ p ∈ Ω, ((Uk * C * Vkᵀ) p.1 p.2 - B p.1 p.2) ^ 2 / 2` over `C : Matrix (Fin r) (Fin r) ℝ`. -/
theorem isConeRecoveredSol_lrmc_iff {m n r : ℕ} (Ω : Finset (Fin m × Fin n))
    (B : Matrix (Fin m) (Fin n) ℝ) (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) (Chat : Matrix (Fin r) (Fin r) ℝ) :
    IsConeRecoveredSol (matrixMaskCLM m n Ω) (fun w ↦ ‖w‖ ^ 2 / 2)
        (matrixMaskCLM m n Ω (toFrobLp m n B)) (essConeSpectralLp Uk Vk)
        (toFrobLp m n (Uk * Chat * Vkᵀ)) ↔ ∀ C : Matrix (Fin r) (Fin r) ℝ,
      ∑ p ∈ Ω, ((Uk * Chat * Vkᵀ) p.1 p.2 - B p.1 p.2) ^ 2 / 2 ≤
        ∑ p ∈ Ω, ((Uk * C * Vkᵀ) p.1 p.2 - B p.1 p.2) ^ 2 / 2 := by
  have hmem (C : Matrix (Fin r) (Fin r) ℝ) :
      toFrobLp m n (Uk * C * Vkᵀ) ∈ essConeSpectralLp Uk Vk := by
    rw [essConeSpectralLp_def]; exact ⟨Uk * C * Vkᵀ, mem_essConeSpectral_iff.2 ⟨C, rfl⟩, rfl⟩
  rw [isConeRecoveredSol_iff]; refine ⟨fun ⟨_, h⟩ C ↦ ?_, fun h ↦ ⟨hmem Chat, fun x hx ↦ ?_⟩⟩
  · have hle := h (toFrobLp m n (Uk * C * Vkᵀ)) (hmem C)
    rwa [half_norm_sq_matrixMaskCLM_sub, half_norm_sq_matrixMaskCLM_sub] at hle
  · rw [essConeSpectralLp_def] at hx; obtain ⟨_, hX, rfl⟩ := hx
    obtain ⟨C, rfl⟩ := mem_essConeSpectral_iff.1 hX
    rw [half_norm_sq_matrixMaskCLM_sub, half_norm_sq_matrixMaskCLM_sub]; exact h C
end LowRankMatrixCompletion

/-! ### 2. Limitation of Partial SVD -/
section LimitationOfPartialSVD

/-- Rotation matrix on `Fin n` (`2 ≤ n`) acting as `[[√(1 - ε), -√ε], [√ε, √(1 - ε)]]` on the plane
spanned by coordinate `0` and coordinate `n - 1` and as the identity on intermediate coordinates. -/
def partialSvdU (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let i₀ : Fin n := ⟨0, by omega⟩; let iₙ : Fin n := ⟨n - 1, by omega⟩; Matrix.of fun i j ↦
    if i = i₀ ∧ j = i₀ then Real.sqrt (1 - ε) else if i = i₀ ∧ j = iₙ then -Real.sqrt ε
    else if i = iₙ ∧ j = i₀ then Real.sqrt ε else if i = iₙ ∧ j = iₙ then Real.sqrt (1 - ε)
    else if i = j then 1 else 0
private lemma partialSvdU_col_zero {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (i : Fin n) :
    partialSvdU n hn ε i ⟨0, by omega⟩ = if i = ⟨0, by omega⟩ then Real.sqrt (1 - ε)
      else if i = ⟨n - 1, by omega⟩ then Real.sqrt ε else 0 := by
  by_cases h1 : i = ⟨0, by omega⟩
  · subst h1; simp [partialSvdU]
  · by_cases h2 : i = ⟨n - 1, by omega⟩
    · subst h2; simp [partialSvdU, h1]
    · simp [partialSvdU, h1, h2]
private lemma partialSvdU_transpose_mul_self {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : (partialSvdU n hn ε)ᵀ * partialSvdU n hn ε = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let iₙ : Fin n := ⟨n - 1, by omega⟩
  have h0n : i₀ ≠ iₙ := by simp [i₀, iₙ, Fin.ext_iff]; omega
  have hsq1 : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε := Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0
  have hrow {i : Fin n} (h1 : i ≠ i₀) (h2 : i ≠ iₙ) (k : Fin n) :
      partialSvdU n hn ε i k = if i = k then 1 else 0 := by simp [partialSvdU, i₀, iₙ, h1, h2]
  have hcol {j : Fin n} (h1 : j ≠ i₀) (h2 : j ≠ iₙ) (i : Fin n) :
      partialSvdU n hn ε i j = if i = j then 1 else 0 := by simp [partialSvdU, i₀, iₙ, h1, h2]
  have horth_other {j : Fin n} (hj0 : j ≠ i₀) (hjn : j ≠ iₙ) (k : Fin n) :
      ∑ i : Fin n, partialSvdU n hn ε i j * partialSvdU n hn ε i k = if j = k then 1 else 0 := by
    simp_rw [hcol hj0 hjn, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hrow hj0 hjn k]
  have hpair (a b : Fin n) (ha : a = i₀ ∨ a = iₙ) :
      ∑ i : Fin n, partialSvdU n hn ε i a * partialSvdU n hn ε i b =
        partialSvdU n hn ε i₀ a * partialSvdU n hn ε i₀ b +
          partialSvdU n hn ε iₙ a * partialSvdU n hn ε iₙ b := by
    trans ∑ i ∈ ({i₀, iₙ} : Finset (Fin n)), partialSvdU n hn ε i a * partialSvdU n hn ε i b
    · refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases ha with rfl | rfl <;> simp [hrow hi.1 hi.2, hi.1, hi.2]
    · exact Finset.sum_pair h0n
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.transpose_apply]
  by_cases hj : j = i₀ ∨ j = iₙ
  · by_cases hk : k = i₀ ∨ k = iₙ
    · rw [hpair j k hj]; rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
        simp only [partialSvdU, Matrix.of_apply, i₀, iₙ, h0n, h0n.symm, and_self, and_false,
          false_and, ↓reduceIte, neg_mul_neg, hsq1, hsq2] <;> ring
    · push Not at hk; rw [show (∑ i, partialSvdU n hn ε i j * partialSvdU n hn ε i k) =
        ∑ i, partialSvdU n hn ε i k * partialSvdU n hn ε i j from
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, horth_other hk.1 hk.2 j]
      by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  · push Not at hj; exact horth_other hj.1 hj.2 k
/-- For `2 ≤ n` and `ε ∈ [0, 1]`, `partialSvdU n hn ε ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem partialSvdU_mem_orthogonalGroup (n : ℕ) (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : partialSvdU n hn ε ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact mul_eq_one_comm.mpr (partialSvdU_transpose_mul_self hn hε0 hε1)
/-- Target data matrix `B = U * diagonal (2, 1/10, ..., 1/10) * Uᵀ` (`2 ≤ n`). -/
def partialSvdB (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  partialSvdU n hn ε * Matrix.diagonal
    (fun i : Fin n ↦ if i = ⟨0, by omega⟩ then (2 : ℝ) else (1 / 10 : ℝ)) * (partialSvdU n hn ε)ᵀ
/-- Optimal rank-one primal matrix `X* = U * diagonal (1, 0, ..., 0) * Uᵀ` (`2 ≤ n`). -/
def partialSvdXStar (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  partialSvdU n hn ε * Matrix.diagonal
    (fun i : Fin n ↦ if i = ⟨0, by omega⟩ then (1 : ℝ) else 0) * (partialSvdU n hn ε)ᵀ
/-- Optimal dual matrix `Y* = B - X*` in the partial-SVD counterexample (`2 ≤ n`). -/
def partialSvdYStar (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  partialSvdB n hn ε - partialSvdXStar n hn ε
/-- Diagonal dual approximation `YHat = diagonal (1, 1/10, ..., 1/10)` (`2 ≤ n`). -/
def partialSvdYHat (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ if i = ⟨0, by omega⟩ then (1 : ℝ) else (1 / 10 : ℝ))
private def partialSvdTopVec (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ partialSvdU n hn ε i ⟨0, by omega⟩)
private lemma norm_partialSvdTopVec {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖partialSvdTopVec n hn ε‖ = 1 := by
  have h00 := congrFun (congrFun (partialSvdU_transpose_mul_self hn hε0 hε1) ⟨0, by omega⟩)
    ⟨0, by omega⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h00
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_; rw [PiLp.norm_sq_eq_of_L2, one_pow, ← h00]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change ‖partialSvdU n hn ε i ⟨0, by omega⟩‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs, sq]
private lemma partialSvdXStar_eq_vecMulVec {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) : partialSvdXStar n hn ε =
    Matrix.vecMulVec (partialSvdTopVec n hn ε).ofLp (partialSvdTopVec n hn ε).ofLp := by
  let i₀ : Fin n := ⟨0, by omega⟩; ext i j
  rw [partialSvdXStar, Matrix.mul_apply, Finset.sum_eq_single i₀]
  · rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp [partialSvdTopVec, Matrix.vecMulVec_apply, i₀]
  · intro k _ hk; rw [Matrix.mul_diagonal]; simp [hk, i₀]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
private lemma partialSvdXStar_mem_rankOneMatrixAtoms {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : partialSvdXStar n hn ε ∈ rankOneMatrixAtoms n n :=
  mem_rankOneMatrixAtoms_iff.2 ⟨partialSvdTopVec n hn ε, partialSvdTopVec n hn ε,
    norm_partialSvdTopVec hn hε0 hε1, norm_partialSvdTopVec hn hε0 hε1,
    partialSvdXStar_eq_vecMulVec hn ε⟩
private lemma partialSvdYHat_diag_split {n : ℕ} (hn : 2 ≤ n) :
    partialSvdYHat n hn =
      (9 / 10 : ℝ) • Matrix.diagonal (fun i : Fin n ↦ if i = ⟨0, by omega⟩ then (1 : ℝ) else 0) +
        (1 / 10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; rw [partialSvdYHat]; by_cases hij : i = j
  · subst hij; by_cases hi0 : i = ⟨0, by omega⟩ <;> simp [hi0]; norm_num
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
private lemma partialSvdYHat_decomp {n : ℕ} (hn : 2 ≤ n) : partialSvdYHat n hn =
    (9 / 10 : ℝ) • Matrix.vecMulVec (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)).ofLp
      (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)).ofLp +
      (1 / 10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [partialSvdYHat_diag_split hn]; congr 2; ext i j; by_cases hij : i = j
  · subst hij; by_cases hi0 : i = ⟨0, by omega⟩ <;> simp [Matrix.vecMulVec_apply, hi0]
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply]
    by_cases hi0 : i = ⟨0, by omega⟩ <;>
      simp [hi0, show i = ⟨0, by omega⟩ → j ≠ ⟨0, by omega⟩ from fun h1 h2 ↦ hij (h1.trans h2.symm)]
private lemma partialSvdYStar_decomp {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    partialSvdYStar n hn ε =
      (9 / 10 : ℝ) • Matrix.vecMulVec (partialSvdTopVec n hn ε).ofLp
        (partialSvdTopVec n hn ε).ofLp + (1 / 10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hconj : partialSvdYStar n hn ε =
      partialSvdU n hn ε * partialSvdYHat n hn * (partialSvdU n hn ε)ᵀ := by
    rw [partialSvdYStar, partialSvdB, partialSvdXStar, partialSvdYHat, ← Matrix.sub_mul,
      ← Matrix.mul_sub]; congr 2; ext i j; by_cases hij : i = j
    · subst hij; by_cases hi0 : i = ⟨0, by omega⟩ <;> simp [hi0]; norm_num
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hconj, ← partialSvdXStar_eq_vecMulVec, partialSvdYHat_diag_split hn, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, mul_eq_one_comm.mpr (partialSvdU_transpose_mul_self hn hε0 hε1),
    ← partialSvdXStar]
private lemma partialSvdYStar_toEuclideanLin_apply {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (v : EuclideanSpace ℝ (Fin n)) :
    (partialSvdYStar n hn ε).toEuclideanLin v =
      ((9 / 10 : ℝ) * ⟪partialSvdTopVec n hn ε, v⟫_ℝ) • partialSvdTopVec n hn ε +
        (1 / 10 : ℝ) • v := by
  set u₁ := partialSvdTopVec n hn ε; ext i; rw [partialSvdYStar_decomp hn hε0 hε1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  have hsum : ∑ j : Fin n, u₁.ofLp i * u₁.ofLp j * v.ofLp j =
      (∑ j : Fin n, v.ofLp j * u₁.ofLp j) * u₁.ofLp i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, mul_assoc]
private lemma norm_sq_partialSvdYStar_toEuclideanLin {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(partialSvdYStar n hn ε).toEuclideanLin v‖ ^ 2 =
      (99 / 100 : ℝ) * ⟪partialSvdTopVec n hn ε, v⟫_ℝ ^ 2 + (1 / 100 : ℝ) * ‖v‖ ^ 2 := by
  set u₁ := partialSvdTopVec n hn ε; have hu₁ : ‖u₁‖ = 1 := norm_partialSvdTopVec hn hε0 hε1
  rw [partialSvdYStar_toEuclideanLin_apply hn hε0 hε1 v, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, hu₁]
  nlinarith [sq_abs ((9 / 10 : ℝ) * ⟪u₁, v⟫_ℝ), sq_abs (1 / 10 : ℝ)]
private lemma opNorm_partialSvdYStar {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖(partialSvdYStar n hn ε).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  set T := (partialSvdYStar n hn ε).toEuclideanLin.toContinuousLinearMap
  set u₁ := partialSvdTopVec n hn ε; have hu₁ : ‖u₁‖ = 1 := norm_partialSvdTopVec hn hε0 hε1
  refine le_antisymm (T.opNorm_le_bound zero_le_one fun v ↦ ?_) ?_
  · rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
    have hcs : ⟪u₁, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h := abs_real_inner_le_norm u₁ v; rw [hu₁, one_mul] at h
      exact sq_le_sq.2 (by rwa [abs_norm])
    have hsq := norm_sq_partialSvdYStar_toEuclideanLin hn hε0 hε1 v
    change ‖(partialSvdYStar n hn ε).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2; linarith
  · have hTu₁ : ‖T u₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
      change ‖(partialSvdYStar n hn ε).toEuclideanLin u₁‖ ^ 2 = 1 ^ 2
      rw [norm_sq_partialSvdYStar_toEuclideanLin hn hε0 hε1 u₁, real_inner_self_eq_norm_sq, hu₁]
      norm_num
    have hle := T.le_opNorm u₁; rwa [hTu₁, hu₁, mul_one] at hle
private lemma inner_vecMulVec_eq_inner_toEuclideanLin {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    ⟪Matrix.vecMulVec u.ofLp v.ofLp, Z⟫_ℝ = ⟪u, Z.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma inner_partialSvdXStar_YStar {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ⟪partialSvdXStar n hn ε, partialSvdYStar n hn ε⟫_ℝ = 1 := by
  set u₁ := partialSvdTopVec n hn ε; have hu₁_inner : ⟪u₁, u₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_partialSvdTopVec hn hε0 hε1, one_pow]
  rw [partialSvdXStar_eq_vecMulVec, inner_vecMulVec_eq_inner_toEuclideanLin,
    partialSvdYStar_toEuclideanLin_apply hn hε0 hε1 u₁, hu₁_inner, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hu₁_inner]; norm_num
/-- Primal-dual zero-gap optimality of `(partialSvdXStar n hn ε, partialSvdYStar n hn ε)` for
`IsPrimalDualOpt₂` with `A = rankOneFrobAtoms n n`, `M = id`, `f w = ‖w‖ ^ 2 / 2`, `τ = 1`,
`2 ≤ n`, and `ε ∈ (0, 1)`. -/
theorem partialSvd_isPrimalDualOpt₂ {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPrimalDualOpt₂ (rankOneFrobAtoms n n) (ContinuousLinearMap.id ℝ _) (fun w ↦ ‖w‖ ^ 2 / 2)
      (toFrobLp n n (partialSvdB n hn ε)) 1 (toFrobLp n n (partialSvdXStar n hn ε))
      (toFrobLp n n (partialSvdYStar n hn ε)) := by
  have hn0 : 0 < n := by omega
  rw [isPrimalDualOpt₂_iff, primalFeas₂_iff, rankOneFrobAtoms_def, atomicGauge_image_linearEquiv]
  refine ⟨Convex.atomicGauge_le_of_mem (partialSvdXStar_mem_rankOneMatrixAtoms hn hε0.le hε1.le),
    ?_⟩
  rw [primalObj₂_apply, dualObj₂_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, erealSupportFun_toFrobLp,
    erealSupportFun_rankOneMatrixAtoms hn0 hn0, opNorm_partialSvdYStar hn hε0.le hε1.le]
  have hsub : toFrobLp n n (partialSvdB n hn ε) - toFrobLp n n (partialSvdXStar n hn ε) =
      toFrobLp n n (partialSvdYStar n hn ε) := by rw [← map_sub, ← partialSvdYStar]
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n × Fin n)))
      (fun w : EuclideanSpace ℝ (Fin n × Fin n) ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal))
      (toFrobLp n n (partialSvdYStar n hn ε)) =
      ((‖toFrobLp n n (partialSvdYStar n hn ε)‖ ^ 2 / 2 : ℝ) : EReal) := by
    have heq := TauCeti.fenchelConjugate_half_mul_norm_sq
      (H := EuclideanSpace ℝ (Fin n × Fin n)) (L := 1) zero_lt_one
      (toFrobLp n n (partialSvdYStar n hn ε))
    have hf_eq : (fun w : EuclideanSpace ℝ (Fin n × Fin n) ↦ ((‖w‖ ^ 2 / 2 : ℝ) : EReal)) =
        fun w ↦ (((1 / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by ext w; congr 1; ring
    rw [hf_eq, heq]; congr 1; ring
  have hinner_B : ⟪toFrobLp n n (partialSvdB n hn ε), toFrobLp n n (partialSvdYStar n hn ε)⟫_ℝ =
      1 + ‖toFrobLp n n (partialSvdYStar n hn ε)‖ ^ 2 := by
    have hB_eq : partialSvdB n hn ε = partialSvdXStar n hn ε + partialSvdYStar n hn ε := by
      rw [partialSvdYStar, add_sub_cancel]
    rw [inner_toFrobLp, hB_eq, inner_add_left, inner_partialSvdXStar_YStar hn hε0.le hε1.le,
      real_inner_self_eq_norm_sq, norm_toFrobLp]
  rw [hsub, hconj, hinner_B, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff]; ring
private lemma exposedAtoms_partialSvdYStar {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Convex.exposedAtoms (rankOneMatrixAtoms n n) (partialSvdYStar n hn ε) =
      {partialSvdXStar n hn ε} := by
  have hn0 : 0 < n := by omega
  set u₁ := partialSvdTopVec n hn ε; have hu₁ : ‖u₁‖ = 1 := norm_partialSvdTopVec hn hε0 hε1
  ext A; rw [Convex.mem_exposedAtoms_iff, erealSupportFun_rankOneMatrixAtoms hn0 hn0,
    opNorm_partialSvdYStar hn hε0 hε1, EReal.coe_eq_coe_iff, mem_singleton_iff]
  refine ⟨fun ⟨hA, hinner⟩ ↦ ?_, fun hEq ↦ hEq ▸
    ⟨partialSvdXStar_mem_rankOneMatrixAtoms hn hε0 hε1, inner_partialSvdXStar_YStar hn hε0 hε1⟩⟩
  obtain ⟨u, v, hu, hv, rfl⟩ := mem_rankOneMatrixAtoms_iff.1 hA
  have hiv : ⟪u, (partialSvdYStar n hn ε).toEuclideanLin v⟫_ℝ = 1 := by
    rwa [← inner_vecMulVec_eq_inner_toEuclideanLin]
  have hYv_ge : 1 ≤ ‖(partialSvdYStar n hn ε).toEuclideanLin v‖ := by
    have hcs := real_inner_le_norm u ((partialSvdYStar n hn ε).toEuclideanLin v)
    rwa [hiv, hu, one_mul] at hcs
  have hYv_sq_ge : 1 ≤ ‖(partialSvdYStar n hn ε).toEuclideanLin v‖ ^ 2 := by nlinarith
  rw [norm_sq_partialSvdYStar_toEuclideanLin hn hε0 hε1 v, hv, one_pow] at hYv_sq_ge
  have hc_le : ⟪u₁, v⟫_ℝ ^ 2 ≤ 1 := by
    have h := abs_real_inner_le_norm u₁ v; rw [hu₁, hv, one_mul] at h
    exact (sq_abs _).symm.trans_le (by nlinarith [abs_nonneg ⟪u₁, v⟫_ℝ])
  have hc_sq : ⟪u₁, v⟫_ℝ ^ 2 = 1 := by linarith
  set c : ℝ := ⟪u₁, v⟫_ℝ; have hvu : ⟪v, u₁⟫_ℝ = c := real_inner_comm u₁ v
  have hv_eq : v = c • u₁ := sub_eq_zero.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, hvu, hv, hu₁]
    nlinarith [hc_sq, sq_abs c]
  have hYv_eq : (partialSvdYStar n hn ε).toEuclideanLin v = v := by
    rw [partialSvdYStar_toEuclideanLin_apply hn hε0 hε1 v]
    change ((9 / 10 : ℝ) * c) • u₁ + (1 / 10 : ℝ) • v = v; rw [hv_eq]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hYv_eq] at hiv
  have hu_eq : u = v := sub_eq_zero.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
    rw [norm_sub_sq_real, hu, hv, hiv]; norm_num
  rw [hu_eq, hv_eq, partialSvdXStar_eq_vecMulVec]; ext i j
  simp only [Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  calc (c * u₁.ofLp i) * (c * u₁.ofLp j) = c ^ 2 * (u₁.ofLp i * u₁.ofLp j) := by ring
    _ = u₁.ofLp i * u₁.ofLp j := by rw [hc_sq, one_mul]
/-- For `2 ≤ n` and `ε ∈ (0, 1)`, exposed atoms of `rankOneMatrixAtoms n n` at
`partialSvdYStar n hn ε` equal `{partialSvdXStar n hn ε}`, which is also the unique atomic support
of `partialSvdXStar n hn ε`. -/
theorem partialSvd_exposedAtoms_and_support_unique {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Convex.exposedAtoms (rankOneMatrixAtoms n n) (partialSvdYStar n hn ε) =
        {partialSvdXStar n hn ε} ∧
      ∀ S, Convex.IsAtomicSupport (rankOneMatrixAtoms n n) (partialSvdXStar n hn ε) S ↔
        S = {partialSvdXStar n hn ε} := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hexp := exposedAtoms_partialSvdYStar hn hε0.le hε1.le
  refine ⟨hexp, fun S ↦ ⟨fun hS ↦ ?_, fun hEq ↦ ?_⟩⟩
  · have hS_lp : Convex.IsAtomicSupport (rankOneFrobAtoms n n)
        (toFrobLp n n (partialSvdXStar n hn ε)) (toFrobLp n n '' S) := by
      rwa [rankOneFrobAtoms_def, isAtomicSupport_image_linearEquiv_iff]
    have hsub_lp := subset_exposedAtoms_of_isPrimalDualOpt₂
      (zero_mem_convexHull_rankOneFrobAtoms hn0 hn0) (isBounded_rankOneFrobAtoms n n)
      (partialSvd_isPrimalDualOpt₂ hn hε0 hε1) hS_lp
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, rankOneFrobAtoms_def,
      exposedAtoms_toFrobLp, hexp, image_singleton] at hsub_lp
    have hsub : S ⊆ {partialSvdXStar n hn ε} := fun A hA ↦
      mem_singleton_iff.2 ((toFrobLp n n).injective (mem_singleton_iff.1 (hsub_lp ⟨A, hA, rfl⟩)))
    rcases Set.subset_singleton_iff_eq.1 hsub with rfl | hEq
    · exfalso; rw [Convex.isAtomicSupport_iff] at hS; obtain ⟨_, _, c, hc, hsupp, hsum, _⟩ := hS
      have hc0 : c = 0 := by
        ext b; by_contra hcb; exact (hsupp b).2 (lt_of_le_of_ne (hc b) (Ne.symm hcb))
      rw [hc0, Finsupp.sum_zero_index] at hsum
      have hnorm := norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms
        (partialSvdXStar_mem_rankOneMatrixAtoms hn hε0.le hε1.le)
      rw [← hsum, norm_zero] at hnorm; norm_num at hnorm
    · exact hEq
  · subst hEq; have hX_mem := partialSvdXStar_mem_rankOneMatrixAtoms hn hε0.le hε1.le
    have hnuc : Matrix.nuclearNorm (partialSvdXStar n hn ε) = 1 := by
      rw [partialSvdXStar_eq_vecMulVec, Matrix.nuclearNorm_vecMulVec, WithLp.toLp_ofLp,
        norm_partialSvdTopVec hn hε0.le hε1.le, mul_one]
    rw [Convex.isAtomicSupport_iff, atomicGauge_rankOneMatrixAtoms hn0 hn0, hnuc]; classical
    refine ⟨singleton_subset_iff.2 hX_mem, finite_singleton _,
      Finsupp.single ⟨partialSvdXStar n hn ε, hX_mem⟩ 1,
      fun b ↦ by rw [Finsupp.single_apply]; split_ifs <;> norm_num, fun b ↦ ?_, by simp, by simp⟩
    rw [mem_singleton_iff, Finsupp.single_apply]
    by_cases hb : b = ⟨partialSvdXStar n hn ε, hX_mem⟩
    · subst hb; simp
    · simp [Ne.symm hb, show (b : Matrix (Fin n) (Fin n) ℝ) ≠ partialSvdXStar n hn ε from
        fun h ↦ hb (Subtype.ext h)]
/-- Exact Frobenius error `‖partialSvdYHat n hn - partialSvdYStar n hn ε‖ = (9 / 10) * √(2 * ε)`
for `2 ≤ n` and `ε ∈ (0, 1)`. -/
theorem partialSvd_norm_YHat_sub_YStar {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖partialSvdYHat n hn - partialSvdYStar n hn ε‖ = (9 / 10 : ℝ) * Real.sqrt (2 * ε) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set u₁ := partialSvdTopVec n hn ε; have hu₁ : ‖u₁‖ = 1 := norm_partialSvdTopVec hn hε0.le hε1.le
  have hdiff : partialSvdYHat n hn - partialSvdYStar n hn ε =
      (9 / 10 : ℝ) • (Matrix.vecMulVec e₀.ofLp e₀.ofLp - Matrix.vecMulVec u₁.ofLp u₁.ofLp) := by
    rw [partialSvdYHat_decomp hn, partialSvdYStar_decomp hn hε0.le hε1.le, smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  congr 1; symm; refine (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).2 ?_; symm
  let E₀ := Matrix.vecMulVec e₀.ofLp e₀.ofLp; let U₁ := Matrix.vecMulVec u₁.ofLp u₁.ofLp
  have hE₀ : ‖E₀‖ = 1 := norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms
    (mem_rankOneMatrixAtoms_iff.2 ⟨e₀, e₀, he₀, he₀, rfl⟩)
  have hU₁ : ‖U₁‖ = 1 := norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms
    (mem_rankOneMatrixAtoms_iff.2 ⟨u₁, u₁, hu₁, hu₁, rfl⟩)
  have hinner : ⟪E₀, U₁⟫_ℝ = 1 - ε := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [E₀, U₁, e₀, u₁, partialSvdTopVec, Matrix.vecMulVec_apply, PiLp.single_apply,
          ↓reduceIte, WithLp.ofLp_toLp, partialSvdU_col_zero, one_mul]
        exact Real.mul_self_sqrt (by linarith)
      · intro j _ hj; simp [E₀, e₀, Matrix.vecMulVec_apply, hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [E₀, e₀, Matrix.vecMulVec_apply, hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  change ‖E₀ - U₁‖ ^ 2 = 2 * ε; rw [norm_sub_sq_real, hE₀, hU₁, hinner]; ring
private lemma partialSvdXStar_last_zero_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < partialSvdXStar n hn ε ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [partialSvdXStar_eq_vecMulVec, Matrix.vecMulVec_apply]
  simp only [partialSvdTopVec, WithLp.ofLp_toLp, partialSvdU_col_zero, hne, ↓reduceIte]
  exact mul_pos (Real.sqrt_pos.2 hε0) (Real.sqrt_pos.2 (by linarith))
/-- For `2 ≤ n`, `ε ∈ (0, 1)`, and `r < n`, `partialSvdXStar n hn ε` does not lie in the spectral
essential cone generated by the first `r` columns of `1 : Matrix (Fin n) (Fin n) ℝ`. -/
theorem partialSvd_not_mem_essConeSpectral_canonical {n r : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hr : r < n) :
    let IdTop := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr.le)
    partialSvdXStar n hn ε ∉ essConeSpectral IdTop IdTop := by
  intro IdTop hmem; obtain ⟨C, hC⟩ := mem_essConeSpectral_iff.1 hmem
  have hpos := partialSvdXStar_last_zero_pos hn hε0 hε1
  rw [hC, Matrix.mul_assoc, Matrix.mul_apply] at hpos
  have hzero : ∑ k : Fin r, IdTop ⟨n - 1, by omega⟩ k * (C * IdTopᵀ) k ⟨0, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ Fin.castLE hr.le k := by simp [Fin.ext_iff]; omega
    have hId : IdTop ⟨n - 1, by omega⟩ k =
        (1 : Matrix (Fin n) (Fin n) ℝ) ⟨n - 1, by omega⟩ (Fin.castLE hr.le k) := rfl
    rw [hId, Matrix.one_apply_ne hne, zero_mul]
  linarith
private def canonicalThinSVD_partialSvdYHat (n : ℕ) : Matrix.CompactSVD n n (min n n) where
  U := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.min_self n))
  s := fun k : Fin (min n n) ↦ if (k : ℕ) = 0 then (1 : ℝ) else (1 / 10 : ℝ)
  V := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.min_self n))
private lemma isOrderedThinSVD_canonicalThinSVD_partialSvdYHat {n : ℕ} (hn : 2 ≤ n) :
    (canonicalThinSVD_partialSvdYHat n).IsOrderedThinSVD (partialSvdYHat n hn) := by
  let D₀ := canonicalThinSVD_partialSvdYHat n; let e := finCongr (Nat.min_self n)
  have hU_eq (p : Fin n) (q : Fin (min n n)) :
      D₀.U p q = (1 : Matrix (Fin n) (Fin n) ℝ) p (e q) := rfl
  have hV_eq (p : Fin n) (q : Fin (min n n)) :
      D₀.V p q = (1 : Matrix (Fin n) (Fin n) ℝ) p (e q) := rfl
  have hs_eq (q : Fin (min n n)) : D₀.s q = if (q : ℕ) = 0 then (1 : ℝ) else 1 / 10 := rfl
  have horth : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e)ᵀ *
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e = 1 := by
    ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      EmbeddingLike.apply_eq_iff_eq]
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨⟨horth, horth, fun k ↦ by rw [hs_eq]; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · ext i j; rw [Matrix.CompactSVD.eval_apply, partialSvdYHat, Finset.sum_eq_single (e.symm i)]
    · rw [hU_eq, hV_eq, hs_eq, Equiv.apply_symm_apply, Matrix.one_apply_eq, one_mul]
      by_cases hij : j = i
      · subst hij; rw [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
        have hval : (e.symm j : ℕ) = (j : ℕ) := rfl; rw [hval]; simp only [Fin.ext_iff]
      · rw [Matrix.one_apply_ne hij, mul_zero, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · intro k _ hk; rw [hU_eq,
        Matrix.one_apply_ne (fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])), zero_mul, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a b hab; rw [hs_eq, hs_eq]; have hle : (a : ℕ) ≤ (b : ℕ) := hab
    by_cases hb0 : (b : ℕ) = 0
    · simp [show (a : ℕ) = 0 by omega, hb0]
    · simp only [hb0, ↓reduceIte]; split_ifs <;> norm_num
/-- For `2 ≤ n`, `ε ∈ (0, 1)`, and every ordered thin SVD `D` of `partialSvdYHat n hn`,
`partialSvdXStar n hn ε` does not lie in `essConeSpectral (svdTopU D 1) (svdTopV D 1)`. -/
theorem partialSvd_not_mem_essConeSpectral_any_thinSVD {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (D : Matrix.CompactSVD n n (min n n))
    (hD : D.IsOrderedThinSVD (partialSvdYHat n hn)) :
    partialSvdXStar n hn ε ∉ essConeSpectral (svdTopU D 1) (svdTopV D 1) := by
  let D₀ := canonicalThinSVD_partialSvdYHat n
  have hD₀ := isOrderedThinSVD_canonicalThinSVD_partialSvdYHat hn
  let k₀ : Fin (min n n) := ⟨0, by omega⟩; have hs_eq : D₀.s = D.s := hD₀.singularValues_unique hD
  have hk₀_pos : 0 < D₀.s k₀ := by simp [D₀, canonicalThinSVD_partialSvdYHat, k₀]
  have hsimple : ∀ j ≠ k₀, D₀.s j ≠ D₀.s k₀ := fun j hj ↦ by
    simp [D₀, canonicalThinSVD_partialSvdYHat, k₀, show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
  obtain ⟨σ, _, hU_col, _⟩ := hD₀.1.exists_sign_col_eq_of_simple_pos hD.1 k₀ hk₀_pos hs_eq hsimple
  have hU_last : D.U ⟨n - 1, by omega⟩ k₀ = 0 := by
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
    have h1 : D.U ⟨n - 1, by omega⟩ k₀ =
        σ * (1 : Matrix (Fin n) (Fin n) ℝ) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ :=
      congrFun hU_col ⟨n - 1, by omega⟩
    rw [Matrix.one_apply_ne hne, mul_zero] at h1; exact h1
  intro hmem; obtain ⟨C, hC⟩ := mem_essConeSpectral_iff.1 hmem
  have hpos := partialSvdXStar_last_zero_pos hn hε0 hε1
  rw [hC, Matrix.mul_assoc, Matrix.mul_apply] at hpos
  have hzero : ∑ x : Fin (min 1 (min n n)),
      svdTopU D 1 ⟨n - 1, by omega⟩ x * (C * (svdTopV D 1)ᵀ) x ⟨0, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx_eq : Fin.castLE (min_le_right 1 (min n n)) x = k₀ := by ext; simp [k₀]; omega
    rw [svdTopU_apply, hx_eq, hU_last, zero_mul]
  linarith
end LimitationOfPartialSVD

/-! ### 3. Robust Principal Component Analysis -/
section RPCA

/-- Dictionary `{± E_{ij}}` of signed canonical basis matrices in `Matrix (Fin m) (Fin n) ℝ`. -/
def matrixSignedUnitAtoms (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | ∃ (i : Fin m) (j : Fin n) (s : ℝ), (s = 1 ∨ s = -1) ∧ X = s • Matrix.single i j 1}
/-- Membership characterization for `Papers.arxiv_2107_11373.matrixSignedUnitAtoms`. -/
@[simp, grind =] theorem mem_matrixSignedUnitAtoms_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ matrixSignedUnitAtoms m n ↔
      ∃ (i : Fin m) (j : Fin n) (s : ℝ), (s = 1 ∨ s = -1) ∧ X = s • Matrix.single i j 1 := by rfl
/-- Entrywise `ℓ¹` norm `∑ i, ∑ j, |S i j|` on `Matrix (Fin m) (Fin n) ℝ`. -/
def matrixEntryL1Norm {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |S i j|
/-- Minkowski-sum dictionary `lam • rankOneMatrixAtoms m n + matrixSignedUnitAtoms m n` for RPCA. -/
def rpcaAtoms (m n : ℕ) (lam : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  lam • rankOneMatrixAtoms m n + matrixSignedUnitAtoms m n
private lemma matrixEntryL1Norm_zero (m n : ℕ) :
    matrixEntryL1Norm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [matrixEntryL1Norm]
private lemma matrixEntryL1Norm_nonneg {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixEntryL1Norm S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma matrixEntryL1Norm_smul {m n : ℕ} (c : ℝ) (S : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryL1Norm (c • S) = |c| * matrixEntryL1Norm S := by
  simp only [matrixEntryL1Norm, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
private lemma matrixEntryL1Norm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryL1Norm (A + B) ≤ matrixEntryL1Norm A + matrixEntryL1Norm B := by
  simp only [matrixEntryL1Norm, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_add_le (A i j) (B i j)
private lemma continuous_matrixEntryL1Norm (m n : ℕ) :
    Continuous (matrixEntryL1Norm (m := m) (n := n)) := by unfold matrixEntryL1Norm; fun_prop
private lemma matrixEntryL1Norm_of_mem_matrixSignedUnitAtoms {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ matrixSignedUnitAtoms m n) :
    matrixEntryL1Norm X = 1 := by
  obtain ⟨i₀, j₀, s, hs, rfl⟩ := hX
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [matrixEntryL1Norm_smul, hs_abs, one_mul, matrixEntryL1Norm, Finset.sum_eq_single i₀]
  · refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Matrix.single, hj.symm])
      fun hj₀ ↦ absurd (Finset.mem_univ _) hj₀).trans (by simp)
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hi.symm]
  · intro hi₀; exact absurd (Finset.mem_univ _) hi₀
private lemma le_atomicGauge_of_seminorm_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {ν : E → ℝ} (h0 : ν 0 = 0) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y)
    (hsmul : ∀ (r : ℝ) (x : E), 0 ≤ r → ν (r • x) = r * ν x) (hA : ∀ a ∈ A, ν a ≤ 1)
    (x : E) : (ν x : EReal) ≤ Convex.atomicGauge A x := by classical
  rw [Convex.atomicGauge_def]
  refine le_sInf fun t ⟨c, hc_nn, hsum, ht⟩ ↦ ht ▸ EReal.coe_le_coe_iff.2 ?_
  rw [← hsum, Finsupp.sum, Finsupp.sum]
  suffices ∀ s : Finset A, ν (∑ b ∈ s, c b • (b : E)) ≤ ∑ b ∈ s, c b from this c.support
  intro s; induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert b t hbt ih =>
    rw [Finset.sum_insert hbt, Finset.sum_insert hbt]
    calc ν (c b • (b : E) + ∑ a ∈ t, c a • (a : E))
        ≤ ν (c b • (b : E)) + ν (∑ a ∈ t, c a • (a : E)) := hadd _ _
      _ = c b * ν (b : E) + ν (∑ a ∈ t, c a • (a : E)) := by rw [hsmul (c b) b.1 (hc_nn b)]
      _ ≤ c b * 1 + ∑ a ∈ t, c a :=
          add_le_add (mul_le_mul_of_nonneg_left (hA b.1 b.2) (hc_nn b)) ih
      _ = c b + ∑ a ∈ t, c a := by ring
private lemma atomicGauge_finset_sum_smul_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (s : Finset ι) (w : ι → ℝ) (g : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, g i ∈ A) :
    Convex.atomicGauge A (∑ i ∈ s, w i • g i) ≤ ((∑ i ∈ s, w i : ℝ) : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp [Convex.atomicGauge_zero]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit, EReal.coe_add]
    refine (Convex.atomicGauge_add_le A _ _).trans (add_le_add ?_
      (ih (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))))
    have hwi : 0 ≤ w i := hw i (Finset.mem_insert_self i t)
    rw [Convex.atomicGauge_smul_of_nonneg A hwi]
    exact (mul_le_mul_of_nonneg_left (Convex.atomicGauge_le_of_mem
      (hg i (Finset.mem_insert_self i t))) (EReal.coe_nonneg.2 hwi)).trans_eq (mul_one _)
private def signedMatrixEntryAtom {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  (if 0 ≤ X i j then (1 : ℝ) else -1) • Matrix.single i j 1
private lemma signedMatrixEntryAtom_mem {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : signedMatrixEntryAtom X i j ∈ matrixSignedUnitAtoms m n := by
  refine ⟨i, j, if 0 ≤ X i j then 1 else -1, ?_, rfl⟩
  split_ifs <;> [exact .inl rfl; exact .inr rfl]
private lemma single_eq_abs_smul_signedMatrixEntryAtom {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    Matrix.single i j (X i j) = |X i j| • signedMatrixEntryAtom X i j := by
  ext p q; simp only [signedMatrixEntryAtom, Matrix.smul_apply, smul_eq_mul]
  by_cases hp : i = p <;> by_cases hq : j = q
  · subst hp; subst hq; by_cases h0 : 0 ≤ X i j
    · simp [Matrix.single, h0, abs_of_nonneg h0]
    · simp [Matrix.single, h0, abs_of_neg (not_le.1 h0)]
  · simp [Matrix.single, hp, hq]
  · simp [Matrix.single, hp]
  · simp [Matrix.single, hp]
/-- Atomic gauge of `matrixSignedUnitAtoms m n` equals `matrixEntryL1Norm X`. -/
theorem atomicGauge_matrixSignedUnitAtoms (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Convex.atomicGauge (matrixSignedUnitAtoms m n) X = (matrixEntryL1Norm X : EReal) := by
  refine le_antisymm ?_ ?_
  · have hX : X = ∑ p : Fin m × Fin n, |X p.1 p.2| • signedMatrixEntryAtom X p.1 p.2 := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
        fun j _ ↦ single_eq_abs_smul_signedMatrixEntryAtom X i j
    conv_lhs => rw [hX]
    refine (atomicGauge_finset_sum_smul_le _ _ _ _ (fun _ _ ↦ abs_nonneg _)
      (fun p _ ↦ signedMatrixEntryAtom_mem X p.1 p.2)).trans_eq ?_
    congr 1; rw [Fintype.sum_prod_type]; rfl
  · exact le_atomicGauge_of_seminorm_le_one (matrixEntryL1Norm_zero m n) matrixEntryL1Norm_add_le
      (fun r Y hr ↦ by rw [matrixEntryL1Norm_smul, abs_of_nonneg hr])
      (fun Y hY ↦ (matrixEntryL1Norm_of_mem_matrixSignedUnitAtoms hY).le) X
private lemma zero_mem_convexHull_matrixSignedUnitAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (0 : Matrix (Fin m) (Fin n) ℝ) ∈ convexHull ℝ (matrixSignedUnitAtoms m n) := by
  let e : Matrix (Fin m) (Fin n) ℝ := (1 : ℝ) • Matrix.single ⟨0, hm⟩ ⟨0, hn⟩ 1
  have he_pos : e ∈ matrixSignedUnitAtoms m n := ⟨⟨0, hm⟩, ⟨0, hn⟩, 1, .inl rfl, rfl⟩
  have he_neg : -e ∈ matrixSignedUnitAtoms m n := ⟨⟨0, hm⟩, ⟨0, hn⟩, -1, .inr rfl, by simp [e]⟩
  simpa [smul_neg] using convex_convexHull ℝ (matrixSignedUnitAtoms m n)
    (subset_convexHull ℝ _ he_pos) (subset_convexHull ℝ _ he_neg)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
private lemma mem_smul_convexHull_of_atomicGauge_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : Set E} (h0 : (0 : E) ∈ convexHull ℝ U) {r : ℝ} (hr : 0 < r) {x : E}
    (hlt : Convex.atomicGauge U x < (r : EReal)) : x ∈ r • convexHull ℝ U := by
  rw [Convex.atomicGauge_eq_minkowskiGaugeEReal_convexHull (convexHull_nonempty_iff.1 ⟨0, h0⟩),
    Convex.minkowskiGaugeEReal_def] at hlt
  obtain ⟨_, ⟨r₁, hr₁, ⟨u, hu, hru⟩, rfl⟩, hr₁_lt⟩ := sInf_lt_iff.1 hlt
  dsimp only at hru; subst hru; rw [EReal.coe_lt_coe_iff] at hr₁_lt
  refine ⟨(r₁ / r) • u, ?_, by dsimp only; rw [smul_smul, mul_div_cancel₀ r₁ hr.ne']⟩
  simpa using convex_convexHull ℝ U hu h0 (div_nonneg hr₁ hr.le)
    (sub_nonneg.2 ((div_le_one hr).2 hr₁_lt.le)) (by ring)
private lemma atomicGauge_add_le_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U V : Set E} (h0U : (0 : E) ∈ convexHull ℝ U) (h0V : (0 : E) ∈ convexHull ℝ V)
    {t : ℝ} (ht : 0 ≤ t) {L S : E} (hL : Convex.atomicGauge U L ≤ (t : EReal))
    (hS : Convex.atomicGauge V S ≤ (t : EReal)) :
    Convex.atomicGauge (U + V) (L + S) ≤ (t : EReal) := by
  have hUVne := (convexHull_nonempty_iff.1 ⟨0, h0U⟩).add (convexHull_nonempty_iff.1 ⟨0, h0V⟩)
  have hfor (ε : ℝ) (hε : 0 < ε) :
      Convex.atomicGauge (U + V) (L + S) ≤ ((t + ε : ℝ) : EReal) := by
    set r := t + ε; have hr : 0 < r := by linarith
    have hlt : (t : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨u, hu, hru⟩ := mem_smul_convexHull_of_atomicGauge_lt h0U hr (hL.trans_lt hlt)
    obtain ⟨v, hv, hrv⟩ := mem_smul_convexHull_of_atomicGauge_lt h0V hr (hS.trans_lt hlt)
    dsimp only at hru hrv; rw [← hru, ← hrv]
    rw [Convex.atomicGauge_eq_minkowskiGaugeEReal_convexHull hUVne, convexHull_add]
    exact Convex.minkowskiGaugeEReal_le_of_mem_smul hr.le
      ⟨u + v, ⟨u, hu, v, hv, rfl⟩, smul_add r u v⟩
  cases hg : Convex.atomicGauge (U + V) (L + S) using EReal.rec with
  | bot => exact absurd hg (Convex.atomicGauge_ne_bot _ _)
  | coe s => exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.1 (hg ▸ hfor ε hε))
  | top => exact absurd (top_le_iff.1 (hg ▸ hfor 1 zero_lt_one)) (EReal.coe_ne_top _)
private lemma atomicGauge_smul_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) (L : Matrix (Fin m) (Fin n) ℝ) :
    Convex.atomicGauge (lam • rankOneMatrixAtoms m n) L =
      ((lam⁻¹ * Matrix.nuclearNorm L : ℝ) : EReal) := by
  let e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := (lam • ·), invFun := (lam⁻¹ • ·),
      map_add' := smul_add lam, map_smul' := fun r Y ↦ smul_comm lam r Y,
      left_inv := fun Y ↦ inv_smul_smul₀ hlam.ne' Y,
      right_inv := fun Y ↦ smul_inv_smul₀ hlam.ne' Y }
  have hset : lam • rankOneMatrixAtoms m n = e '' rankOneMatrixAtoms m n := by ext Y; rfl
  conv_lhs => rw [hset, ← e.apply_symm_apply L]
  rw [atomicGauge_image_linearEquiv, show e.symm L = lam⁻¹ • L from rfl,
    atomicGauge_rankOneMatrixAtoms hm hn, Matrix.nuclearNorm_smul, abs_of_pos (inv_pos.2 hlam)]
private lemma exists_min_rpca_split {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin m) (Fin n) ℝ) : ∃ L₀ S₀ : Matrix (Fin m) (Fin n) ℝ, L₀ + S₀ = X ∧
      ∀ L S : Matrix (Fin m) (Fin n) ℝ, L + S = X →
        max (lam⁻¹ * Matrix.nuclearNorm L₀) (matrixEntryL1Norm S₀) ≤
          max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) := by
  let R : ℝ := lam * matrixEntryL1Norm X
  have hR : 0 ≤ R := mul_nonneg hlam.le (matrixEntryL1Norm_nonneg X)
  let K := (toFrobLinearIsometryEquiv m n).symm '' Metric.closedBall 0 R
  have hK_comp := (isCompact_closedBall 0 R).image (toFrobLinearIsometryEquiv m n).symm.continuous
  have h0_mem : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ K :=
    ⟨0, Metric.mem_closedBall.2 (by simpa using hR), map_zero _⟩
  let φ : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun L ↦ max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm (X - L))
  have hφ_cont : Continuous φ := (continuous_const.mul Matrix.continuous_nuclearNorm).max
    ((continuous_matrixEntryL1Norm m n).comp (continuous_const.sub continuous_id))
  obtain ⟨L₀, _, hL₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩ hφ_cont.continuousOn
  refine ⟨L₀, X - L₀, add_sub_cancel L₀ X, fun L S hLS ↦ ?_⟩
  have hS_eq : S = X - L := eq_sub_of_add_eq' hLS; subst hS_eq; change φ L₀ ≤ φ L
  by_cases hnorm : ‖L‖ ≤ R
  · refine hL₀_min ⟨toFrobLinearIsometryEquiv m n L, ?_,
      (toFrobLinearIsometryEquiv m n).symm_apply_apply L⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((toFrobLinearIsometryEquiv m n).norm_map L).trans_le hnorm
  · push Not at hnorm; have hφ0 : φ L₀ ≤ matrixEntryL1Norm X := (hL₀_min h0_mem).trans_eq
      (by simp [φ, Matrix.nuclearNorm_zero, matrixEntryL1Norm_nonneg X])
    have h1 : R < Matrix.nuclearNorm L := hnorm.trans_le (Matrix.frobenius_norm_le_nuclearNorm L)
    exact hφ0.trans (((lt_inv_mul_iff₀ hlam).2 (by simpa [R] using h1)).le.trans (le_max_left _ _))
/-- Infimal-maximum gauge formula and attainment for `rpcaAtoms m n lam` (`0 < m`, `0 < n`,
`0 < lam`): `Convex.atomicGauge (rpcaAtoms m n lam) X` is attained at a decomposition `L + S = X`
and equals the infimum of `max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S)`. -/
theorem atomicGauge_rpcaAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin m) (Fin n) ℝ) : (∃ L S : Matrix (Fin m) (Fin n) ℝ, L + S = X ∧
      Convex.atomicGauge (rpcaAtoms m n lam) X =
        ((max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) : ℝ) : EReal)) ∧
    Convex.atomicGauge (rpcaAtoms m n lam) X =
      ⨅ (L : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin n) ℝ) (_ : L + S = X),
        ((max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) : ℝ) : EReal) := by
  obtain ⟨L₀, S₀, hLS₀, hmin₀⟩ := exists_min_rpca_split hlam X
  set v₀ : ℝ := max (lam⁻¹ * Matrix.nuclearNorm L₀) (matrixEntryL1Norm S₀)
  have hv₀_nn : 0 ≤ v₀ := (matrixEntryL1Norm_nonneg S₀).trans (le_max_right _ _)
  let U := lam • rankOneMatrixAtoms m n; let V := matrixSignedUnitAtoms m n
  have h0U : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ convexHull ℝ U := by
    rw [convexHull_smul]; exact ⟨0, zero_mem_convexHull_rankOneMatrixAtoms hm hn, smul_zero lam⟩
  have h0V := zero_mem_convexHull_matrixSignedUnitAtoms hm hn
  have hgauge_eq : Convex.atomicGauge (rpcaAtoms m n lam) X = (v₀ : EReal) := by
    rw [rpcaAtoms]; refine le_antisymm ?_ ?_
    · rw [← hLS₀]; refine atomicGauge_add_le_of_le h0U h0V hv₀_nn ?_ ?_
      · rw [atomicGauge_smul_rankOneMatrixAtoms hm hn hlam, EReal.coe_le_coe_iff]
        exact le_max_left _ _
      · rw [atomicGauge_matrixSignedUnitAtoms, EReal.coe_le_coe_iff]; exact le_max_right _ _
    · have hUVne := (convexHull_nonempty_iff.1 ⟨0, h0U⟩).add (convexHull_nonempty_iff.1 ⟨0, h0V⟩)
      rw [Convex.atomicGauge_eq_minkowskiGaugeEReal_convexHull hUVne, convexHull_add,
        Convex.minkowskiGaugeEReal_def]
      refine le_sInf fun _ ⟨r, hr, hmem, ht⟩ ↦ ht ▸ ?_
      obtain ⟨z, ⟨u, hu, v, hv, huv⟩, hrz⟩ := hmem; dsimp only at huv hrz
      have hLu : lam⁻¹ * Matrix.nuclearNorm (r • u) ≤ r := by
        have h := Convex.minkowskiGaugeEReal_le_of_mem_smul hr ⟨u, hu, rfl⟩
        rwa [← Convex.atomicGauge_eq_minkowskiGaugeEReal_convexHull
          (convexHull_nonempty_iff.1 ⟨0, h0U⟩), atomicGauge_smul_rankOneMatrixAtoms hm hn hlam,
          EReal.coe_le_coe_iff] at h
      have hSv : matrixEntryL1Norm (r • v) ≤ r := by
        have h := Convex.minkowskiGaugeEReal_le_of_mem_smul hr ⟨v, hv, rfl⟩
        rwa [← Convex.atomicGauge_eq_minkowskiGaugeEReal_convexHull
          (convexHull_nonempty_iff.1 ⟨0, h0V⟩), atomicGauge_matrixSignedUnitAtoms,
          EReal.coe_le_coe_iff] at h
      exact EReal.coe_le_coe_iff.2
        ((hmin₀ (r • u) (r • v) (by rw [← smul_add, huv, hrz])).trans (max_le hLu hSv))
  have hiInf_eq : (⨅ (L : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin n) ℝ) (_ : L + S = X),
      ((max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) : ℝ) : EReal)) = (v₀ : EReal) :=
    le_antisymm (iInf_le_of_le L₀ (iInf_le_of_le S₀ (iInf_le_of_le hLS₀ le_rfl)))
      (le_iInf fun L ↦ le_iInf fun S ↦ le_iInf fun hLS ↦ EReal.coe_le_coe_iff.2 (hmin₀ L S hLS))
  exact ⟨⟨L₀, S₀, hLS₀, hgauge_eq⟩, hgauge_eq.trans hiInf_eq.symm⟩
private lemma max_nuclearNorm_eq_lam_mul_max {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L S : Matrix (Fin m) (Fin n) ℝ) : max (Matrix.nuclearNorm L) (lam * matrixEntryL1Norm S) =
      lam * max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) := by
  rw [mul_max_of_nonneg _ _ hlam.le, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
/-- Equivalence between RPCA minimizing `max (Matrix.nuclearNorm L) (lam * matrixEntryL1Norm S)`
over `‖L + S - M₀‖ ≤ α` and minimizing `Convex.atomicGauge (rpcaAtoms m n lam) X` over
`‖X - M₀‖ ≤ α` (`0 < m`, `0 < n`, `0 < lam`). -/
theorem rpca_min_equiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (M₀ : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (LStar SStar : Matrix (Fin m) (Fin n) ℝ) :
    (‖LStar + SStar - M₀‖ ≤ α ∧ ∀ L S : Matrix (Fin m) (Fin n) ℝ, ‖L + S - M₀‖ ≤ α →
        max (Matrix.nuclearNorm LStar) (lam * matrixEntryL1Norm SStar) ≤
          max (Matrix.nuclearNorm L) (lam * matrixEntryL1Norm S)) ↔
      (‖(LStar + SStar) - M₀‖ ≤ α ∧ ∀ X : Matrix (Fin m) (Fin n) ℝ, ‖X - M₀‖ ≤ α →
          Convex.atomicGauge (rpcaAtoms m n lam) (LStar + SStar) ≤
            Convex.atomicGauge (rpcaAtoms m n lam) X) ∧
        ((max (Matrix.nuclearNorm LStar) (lam * matrixEntryL1Norm SStar) : ℝ) : EReal) =
          (lam : EReal) * Convex.atomicGauge (rpcaAtoms m n lam) (LStar + SStar) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨⟨L₁, S₁, hLS₁, hg₁⟩, hg_inf⟩ := atomicGauge_rpcaAtoms hm hn hlam (LStar + SStar)
    have hle₁ : Convex.atomicGauge (rpcaAtoms m n lam) (LStar + SStar) ≤
        ((max (lam⁻¹ * Matrix.nuclearNorm LStar) (matrixEntryL1Norm SStar) : ℝ) : EReal) := by
      rw [hg_inf]; exact iInf_le_of_le LStar (iInf_le_of_le SStar (iInf_le_of_le rfl le_rfl))
    have hge₁ : ((max (lam⁻¹ * Matrix.nuclearNorm LStar) (matrixEntryL1Norm SStar) : ℝ) : EReal) ≤
        Convex.atomicGauge (rpcaAtoms m n lam) (LStar + SStar) := by
      rw [hg₁, EReal.coe_le_coe_iff]; have hopt₁ := hmin L₁ S₁ (by rwa [hLS₁])
      rw [max_nuclearNorm_eq_lam_mul_max hlam LStar SStar,
        max_nuclearNorm_eq_lam_mul_max hlam L₁ S₁] at hopt₁
      exact le_of_mul_le_mul_left hopt₁ hlam
    have hg_star := le_antisymm hle₁ hge₁; refine ⟨⟨hfeas, fun X hX ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨L, S, rfl, hgX⟩, _⟩ := atomicGauge_rpcaAtoms hm hn hlam X
      rw [hg_star, hgX, EReal.coe_le_coe_iff]; have hopt := hmin L S hX
      rw [max_nuclearNorm_eq_lam_mul_max hlam LStar SStar,
        max_nuclearNorm_eq_lam_mul_max hlam L S] at hopt
      exact le_of_mul_le_mul_left hopt hlam
    · rw [hg_star, ← EReal.coe_mul, max_nuclearNorm_eq_lam_mul_max hlam]
  · rintro ⟨⟨hfeas, hgmin⟩, hval_eq⟩; refine ⟨hfeas, fun L S hLS ↦ ?_⟩
    obtain ⟨_, hg_inf⟩ := atomicGauge_rpcaAtoms hm hn hlam (L + S)
    have hle_LS : Convex.atomicGauge (rpcaAtoms m n lam) (L + S) ≤
        ((max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) : ℝ) : EReal) := by
      rw [hg_inf]; exact iInf_le_of_le L (iInf_le_of_le S (iInf_le_of_le rfl le_rfl))
    refine EReal.coe_le_coe_iff.1 ?_
    calc ((max (Matrix.nuclearNorm LStar) (lam * matrixEntryL1Norm SStar) : ℝ) : EReal)
        = (lam : EReal) * Convex.atomicGauge (rpcaAtoms m n lam) (LStar + SStar) := hval_eq
      _ ≤ (lam : EReal) * Convex.atomicGauge (rpcaAtoms m n lam) (L + S) :=
          mul_le_mul_of_nonneg_left (hgmin (L + S) hLS) (EReal.coe_nonneg.2 hlam.le)
      _ ≤ (lam : EReal) *
            ((max (lam⁻¹ * Matrix.nuclearNorm L) (matrixEntryL1Norm S) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hle_LS (EReal.coe_nonneg.2 hlam.le)
      _ = ((max (Matrix.nuclearNorm L) (lam * matrixEntryL1Norm S) : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← max_nuclearNorm_eq_lam_mul_max hlam]
/-- Bridge from `rpca_min_equiv` to `IsPrimalOpt₃` on `EuclideanSpace ℝ (Fin m × Fin n)` under
`toFrobLp m n` (`0 < m`, `0 < n`, `0 < lam`). -/
theorem rpca_isPrimalOpt₃_equiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (M₀ : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (LStar SStar : Matrix (Fin m) (Fin n) ℝ) :
    (‖LStar + SStar - M₀‖ ≤ α ∧ ∀ L S : Matrix (Fin m) (Fin n) ℝ, ‖L + S - M₀‖ ≤ α →
        max (Matrix.nuclearNorm LStar) (lam * matrixEntryL1Norm SStar) ≤
          max (Matrix.nuclearNorm L) (lam * matrixEntryL1Norm S)) ↔
      IsPrimalOpt₃ (toFrobLp m n '' rpcaAtoms m n lam) (ContinuousLinearMap.id ℝ _)
          (fun w ↦ ‖w‖) (toFrobLp m n M₀) α (toFrobLp m n (LStar + SStar)) ∧
        ((max (Matrix.nuclearNorm LStar) (lam * matrixEntryL1Norm SStar) : ℝ) : EReal) =
          (lam : EReal) * Convex.atomicGauge (rpcaAtoms m n lam) (LStar + SStar) := by
  rw [rpca_min_equiv hm hn hlam M₀ α LStar SStar]; refine and_congr_left fun _ ↦ ?_
  rw [isPrimalOpt₃_iff, primalFeas₃_iff, ContinuousLinearMap.id_apply, ← map_sub, norm_toFrobLp,
    norm_sub_rev M₀ (LStar + SStar)]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h X hX ↦ ?_⟩
  · let X : Matrix (Fin m) (Fin n) ℝ := ofFrobLp m n x
    have hx_eq : x = toFrobLp m n X := ((toFrobLp m n).apply_symm_apply x).symm
    rw [hx_eq, primalFeas₃_iff, ContinuousLinearMap.id_apply, ← map_sub, norm_toFrobLp,
      norm_sub_rev M₀ X] at hx
    rw [hx_eq, primalObj₃_apply, primalObj₃_apply, atomicGauge_image_linearEquiv,
      atomicGauge_image_linearEquiv]; exact h X hx
  · have hle := h (toFrobLp m n X) (by
      rwa [primalFeas₃_iff, ContinuousLinearMap.id_apply, ← map_sub, norm_toFrobLp,
        norm_sub_rev M₀ X])
    rwa [primalObj₃_apply, primalObj₃_apply, atomicGauge_image_linearEquiv,
      atomicGauge_image_linearEquiv] at hle

end RPCA
end Papers.arxiv_2107_11373
end
