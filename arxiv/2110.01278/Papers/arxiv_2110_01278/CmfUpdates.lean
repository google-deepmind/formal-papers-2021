module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2110_01278.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Coupled-Matrix-Factorization ADMM Updates for `A` and `D_k` and Penalty Heuristics

Exact quadratic decompositions, Moreau–Yosida resolvent characterizations, Khatri–Rao / Hadamard
normal-equation identities, and trace-based feasibility penalty parameter heuristics for the
non-evolving `A` and `D_k` modes in PARAFAC2 AO-ADMM.

## Main declarations

* `Papers.arxiv_2110_01278.aRidgeProxUpdate_zero_eq_aCmfProxUpdate`,
  `Papers.arxiv_2110_01278.posDef_aRidgeNormalMatrix`,
  `Papers.arxiv_2110_01278.aRidgeProxUpdate_quad_decomp`,
  `Papers.arxiv_2110_01278.aRidgeProxUpdate_isUniqueMin`,
  `Papers.arxiv_2110_01278.aCmfProxUpdate_isUniqueMin`,
  `Papers.arxiv_2110_01278.mem_moreauYosidaResolvent_aCmfProxUpdate_iff` — closed-form CMF and
  ridge-augmented proximal updates for `A`.
* `Papers.arxiv_2110_01278.khatriRao_vec_loss_eq_parafac2Slice_norm_sq`,
  `Papers.arxiv_2110_01278.transpose_khatriRao_mul_self_eq_hadamard`,
  `Papers.arxiv_2110_01278.transpose_khatriRao_mulVec_eq_diag`,
  `Papers.arxiv_2110_01278.posDef_dNormalMatrix`,
  `Papers.arxiv_2110_01278.dCmfProxUpdate_quad_decomp`,
  `Papers.arxiv_2110_01278.dCmfProxUpdate_isUniqueMin` — vectorized Khatri–Rao / Hadamard
  normal equations and unique global optimality for `D_k`.
* `Papers.arxiv_2110_01278.rhoAHeuristic_eq_inv_mul_sum_norm_sq`,
  `Papers.arxiv_2110_01278.rhoBHeuristic_eq_inv_mul_norm_sq`,
  `Papers.arxiv_2110_01278.rhoDHeuristic_eq_inv_mul_norm_sq`,
  `Papers.arxiv_2110_01278.rhoAHeuristic_nonneg`,
  `Papers.arxiv_2110_01278.rhoBHeuristic_nonneg`,
  `Papers.arxiv_2110_01278.rhoDHeuristic_nonneg`,
  `Papers.arxiv_2110_01278.rhoAHeuristic_pos_iff`,
  `Papers.arxiv_2110_01278.rhoBHeuristic_pos_iff`,
  `Papers.arxiv_2110_01278.rhoDHeuristic_pos_iff` — trace-based penalty parameter heuristics.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* ``, ``, ``,
  ``, `` (lines 328–376): `aCmfProxUpdate_isUniqueMin`
  through `dCmfProxUpdate_isUniqueMin`.
* `` (lines 395–402): `rhoAHeuristic_eq_inv_mul_sum_norm_sq`
  through `rhoDHeuristic_pos_iff`.
* `` (lines 449–452): `aRidgeProxUpdate_zero_eq_aCmfProxUpdate`,
  `posDef_aRidgeNormalMatrix`, `aRidgeProxUpdate_quad_decomp`, `aRidgeProxUpdate_isUniqueMin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Matrix Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Matrix Trace and Positive-Definite Quadratic Helpers -/

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

private lemma frobenius_inner_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) : ⟪M, N⟫_ℝ = (M * Nᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose (Mᵀ * N),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

private lemma norm_add_mul_transpose_sq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m n ℝ) (B Δ : Matrix m r ℝ) (L : Matrix n r ℝ) :
    ‖(B + Δ) * Lᵀ - U‖ ^ 2 = ‖B * Lᵀ - U‖ ^ 2 + 2 * ((B * (Lᵀ * L) - U * L) * Δᵀ).trace +
      (Δ * (Lᵀ * L) * Δᵀ).trace := by
  have hsub : (B + Δ) * Lᵀ - U = (B * Lᵀ - U) + Δ * Lᵀ := by rw [Matrix.add_mul]; abel
  rw [hsub, norm_add_sq_real (B * Lᵀ - U) (Δ * Lᵀ), frobenius_inner_eq_trace_mul_transpose,
    frobenius_norm_sq_eq_trace_mul_transpose (Δ * Lᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc (B * Lᵀ - U), Matrix.sub_mul,
    Matrix.mul_assoc B Lᵀ L, Matrix.mul_assoc Δ Lᵀ (L * Δᵀ), ← Matrix.mul_assoc Lᵀ L Δᵀ,
    ← Matrix.mul_assoc Δ (Lᵀ * L) Δᵀ]

private lemma norm_add_sub_sq_trace {m r : Type*} [Fintype m] [Fintype r]
    (U B Δ : Matrix m r ℝ) :
    ‖B + Δ - U‖ ^ 2 = ‖B - U‖ ^ 2 + 2 * ((B - U) * Δᵀ).trace + (Δ * Δᵀ).trace := by
  rw [show B + Δ - U = (B - U) + Δ by abel, norm_add_sq_real (B - U) Δ,
    frobenius_inner_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose Δ]

private lemma mul_posDef_mul_transpose_diag_eq {m R : ℕ} (H : Matrix (Fin R) (Fin R) ℝ)
    (Δ : Matrix (Fin m) (Fin R) ℝ) (i : Fin m) :
    (Δ * H * Δᵀ) i i = (Δ i) ⬝ᵥ (H *ᵥ (Δ i)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_mul_posDef_mul_transpose_nonneg {m R : ℕ} {H : Matrix (Fin R) (Fin R) ℝ}
    (hH : H.PosDef) (Δ : Matrix (Fin m) (Fin R) ℝ) : 0 ≤ (Δ * H * Δᵀ).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq]
  simpa using hH.posSemidef.dotProduct_mulVec_nonneg (Δ i)

private lemma trace_mul_posDef_mul_transpose_eq_zero_iff {m R : ℕ}
    {H : Matrix (Fin R) (Fin R) ℝ} (hH : H.PosDef) (Δ : Matrix (Fin m) (Fin R) ℝ) :
    (Δ * H * Δᵀ).trace = 0 ↔ Δ = 0 := by
  refine ⟨fun htr ↦ ?_, fun h ↦ by simp [h]⟩
  rw [Matrix.trace] at htr
  have hall : ∀ i ∈ Finset.univ, (Δ * H * Δᵀ).diag i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq]
      simpa using hH.posSemidef.dotProduct_mulVec_nonneg (Δ i)).mp htr
  ext i r
  have hi : Δ i = 0 := by
    by_contra hne
    have hpos : 0 < star (Δ i) ⬝ᵥ (H *ᵥ (Δ i)) := hH.dotProduct_mulVec_pos hne
    have hzero := hall i (Finset.mem_univ i)
    rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq] at hzero
    simp only [star_trivial] at hpos; linarith
  exact congrFun hi r

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)))

/-! ### 2. Closed-Form CMF and Ridge Proximal Updates for `A` -/

/-- At zero ridge weight `γ = 0`, `aRidgeProxUpdate` reduces identically to `aCmfProxUpdate`. -/
theorem aRidgeProxUpdate_zero_eq_aCmfProxUpdate {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (ρ_A : ℝ) (M : Matrix (Fin I) (Fin R) ℝ) :
    aRidgeProxUpdate X B d 0 ρ_A M = aCmfProxUpdate X B d ρ_A M := by
  rw [aRidgeProxUpdate_def, aCmfProxUpdate_def, mul_zero, zero_add]

/-- Positive definiteness of the normal matrix in `aRidgeProxUpdate` when `0 < 2 * γ + ρ_A`. -/
theorem posDef_aRidgeNormalMatrix {K R : ℕ} {J : Fin K → ℕ}
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    {γ ρ_A : ℝ} (hγρ : 0 < 2 * γ + ρ_A) :
    ((∑ k : Fin K, (B k * diagonal (d k))ᵀ * (B k * diagonal (d k))) +
      ((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef := by
  have hpsd : (∑ k : Fin K, (B k * diagonal (d k))ᵀ * (B k * diagonal (d k))).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact Matrix.PosDef.posSemidef_add hpsd (posDef_smul_one (div_pos hγρ zero_lt_two))

/-- Exact quadratic decomposition of the ridge-augmented `A`-mode proximal objective around
`aRidgeProxUpdate` whenever `0 < 2 * γ + ρ_A`. -/
theorem aRidgeProxUpdate_quad_decomp {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) {γ ρ_A : ℝ} (hγρ : 0 < 2 * γ + ρ_A) (M A : Matrix (Fin I) (Fin R) ℝ) :
    let A_star := aRidgeProxUpdate X B d γ ρ_A M
    let H_A := (∑ k : Fin K, (B k * diagonal (d k))ᵀ * (B k * diagonal (d k))) +
      ((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)
    parafac2DataLoss X A B d + γ * ‖A‖ ^ 2 + (ρ_A / 2) * ‖A - M‖ ^ 2 =
      (parafac2DataLoss X A_star B d + γ * ‖A_star‖ ^ 2 + (ρ_A / 2) * ‖A_star - M‖ ^ 2) +
        ((A - A_star) * H_A * (A - A_star)ᵀ).trace := by
  intro A_star H_A
  let Γ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ := fun k ↦ B k * diagonal (d k)
  let Δ : Matrix (Fin I) (Fin R) ℝ := A - A_star
  have hA : A = A_star + Δ := (add_sub_cancel A_star A).symm
  have hdet : IsUnit H_A.det :=
    (Matrix.isUnit_iff_isUnit_det H_A).mp (posDef_aRidgeNormalMatrix B d hγρ).isUnit
  have hnormal : A_star * H_A = (∑ k : Fin K, X k * Γ k) + (ρ_A / 2) • M := by
    change aRidgeProxUpdate X B d γ ρ_A M * H_A = _
    rw [aRidgeProxUpdate_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul H_A hdet, Matrix.mul_one]
  have hslice : ∀ U : Matrix (Fin I) (Fin R) ℝ, ∀ k : Fin K,
      parafac2Slice U (d k) (B k) = U * (Γ k)ᵀ := fun U k ↦ by
    rw [parafac2Slice_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hloss : parafac2DataLoss X A B d = parafac2DataLoss X A_star B d +
      2 * (((A_star * ∑ k : Fin K, (Γ k)ᵀ * Γ k) - ∑ k : Fin K, X k * Γ k) * Δᵀ).trace +
      (Δ * (∑ k : Fin K, (Γ k)ᵀ * Γ k) * Δᵀ).trace := by
    rw [parafac2DataLoss_def, parafac2DataLoss_def]
    have hterm : ∀ k : Fin K, ‖parafac2Slice A (d k) (B k) - X k‖ ^ 2 =
        ‖parafac2Slice A_star (d k) (B k) - X k‖ ^ 2 +
          2 * ((A_star * ((Γ k)ᵀ * Γ k) - X k * Γ k) * Δᵀ).trace +
          (Δ * ((Γ k)ᵀ * Γ k) * Δᵀ).trace := fun k ↦ by
      rw [hslice A k, hslice A_star k, hA, norm_add_mul_transpose_sq (X k) A_star Δ (Γ k)]
    have hsum1 : (∑ k : Fin K, (A_star * ((Γ k)ᵀ * Γ k) - X k * Γ k) * Δᵀ) =
        ((A_star * ∑ k : Fin K, (Γ k)ᵀ * Γ k) - ∑ k : Fin K, X k * Γ k) * Δᵀ := by
      rw [← Matrix.sum_mul, Finset.sum_sub_distrib, ← Matrix.mul_sum]
    have hsum2 : (∑ k : Fin K, Δ * ((Γ k)ᵀ * Γ k) * Δᵀ) =
        Δ * (∑ k : Fin K, (Γ k)ᵀ * Γ k) * Δᵀ := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Matrix.trace_sum, hsum1, hsum2]
  have hridge : γ * ‖A‖ ^ 2 =
      γ * ‖A_star‖ ^ 2 + 2 * ((γ • A_star) * Δᵀ).trace + γ * (Δ * Δᵀ).trace := by
    have h0 := norm_add_sub_sq_trace 0 A_star Δ
    simp only [sub_zero] at h0
    rw [hA, h0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
  have hprox : (ρ_A / 2) * ‖A - M‖ ^ 2 = (ρ_A / 2) * ‖A_star - M‖ ^ 2 +
      2 * (((ρ_A / 2) • (A_star - M)) * Δᵀ).trace + (ρ_A / 2) * (Δ * Δᵀ).trace := by
    rw [hA, norm_add_sub_sq_trace M A_star Δ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hloss, hridge, hprox]
  have hquad : (Δ * (∑ k : Fin K, (Γ k)ᵀ * Γ k) * Δᵀ).trace + γ * (Δ * Δᵀ).trace +
      (ρ_A / 2) * (Δ * Δᵀ).trace = (Δ * H_A * Δᵀ).trace := by
    have hsm : (Δ * (((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) * Δᵀ).trace =
        ((2 * γ + ρ_A) / 2) * (Δ * Δᵀ).trace := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hadd : (Δ * H_A * Δᵀ).trace = (Δ * (∑ k : Fin K, (Γ k)ᵀ * Γ k) * Δᵀ).trace +
        (Δ * (((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) * Δᵀ).trace := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add]
    rw [hadd, hsm]; ring
  have hmat : ((A_star * ∑ k : Fin K, (Γ k)ᵀ * Γ k) - ∑ k : Fin K, X k * Γ k) +
      γ • A_star + (ρ_A / 2) • (A_star - M) = 0 := by
    have hA_sm : γ • A_star + (ρ_A / 2) • A_star =
        A_star * (((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) := by
      rw [← add_smul, show γ + ρ_A / 2 = (2 * γ + ρ_A) / 2 by ring, Matrix.mul_smul, Matrix.mul_one]
    have hAH : A_star * (∑ k : Fin K, (Γ k)ᵀ * Γ k) +
        A_star * (((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) = A_star * H_A :=
      (Matrix.mul_add A_star _ _).symm
    calc ((A_star * ∑ k : Fin K, (Γ k)ᵀ * Γ k) - ∑ k : Fin K, X k * Γ k) +
          γ • A_star + (ρ_A / 2) • (A_star - M)
        = (A_star * (∑ k : Fin K, (Γ k)ᵀ * Γ k) + (γ • A_star + (ρ_A / 2) • A_star)) -
            ((∑ k : Fin K, X k * Γ k) + (ρ_A / 2) • M) := by rw [smul_sub]; abel
      _ = A_star * H_A - ((∑ k : Fin K, X k * Γ k) + (ρ_A / 2) • M) := by rw [hA_sm, hAH]
      _ = 0 := sub_eq_zero.mpr hnormal
  have htr0 : ((((A_star * ∑ k : Fin K, (Γ k)ᵀ * Γ k) - ∑ k : Fin K, X k * Γ k) +
      γ • A_star + (ρ_A / 2) • (A_star - M)) * Δᵀ).trace = 0 := by
    rw [hmat, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add] at htr0
  linarith [hquad, htr0]

/-- Unique global minimizer characterization of `aRidgeProxUpdate` when `0 < 2 * γ + ρ_A`. -/
theorem aRidgeProxUpdate_isUniqueMin {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) {γ ρ_A : ℝ} (hγρ : 0 < 2 * γ + ρ_A) (M A : Matrix (Fin I) (Fin R) ℝ) :
    IsMinOn (fun A' ↦ parafac2DataLoss X A' B d + γ * ‖A'‖ ^ 2 + (ρ_A / 2) * ‖A' - M‖ ^ 2)
      Set.univ A ↔ A = aRidgeProxUpdate X B d γ ρ_A M := by
  set A_star := aRidgeProxUpdate X B d γ ρ_A M
  have hH := posDef_aRidgeNormalMatrix B d hγρ
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin A_star
    rw [aRidgeProxUpdate_quad_decomp X B d hγρ M A] at hle
    have hnonneg := trace_mul_posDef_mul_transpose_nonneg hH (A - A_star)
    have hzero : ((A - A_star) * ((∑ k : Fin K, (B k * diagonal (d k))ᵀ * (B k * diagonal (d k))) +
        ((2 * γ + ρ_A) / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) * (A - A_star)ᵀ).trace = 0 := by
      linarith
    exact sub_eq_zero.mp ((trace_mul_posDef_mul_transpose_eq_zero_iff hH (A - A_star)).mp hzero)
  · rintro rfl A'
    rw [aRidgeProxUpdate_quad_decomp X B d hγρ M A']
    linarith [trace_mul_posDef_mul_transpose_nonneg hH (A' - A_star)]

/-- Unique global minimizer characterization of `aCmfProxUpdate` when `0 < ρ_A`. -/
theorem aCmfProxUpdate_isUniqueMin {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) {ρ_A : ℝ} (hρ : 0 < ρ_A) (M A : Matrix (Fin I) (Fin R) ℝ) :
    IsMinOn (fun A' ↦ parafac2DataLoss X A' B d + (ρ_A / 2) * ‖A' - M‖ ^ 2)
      Set.univ A ↔ A = aCmfProxUpdate X B d ρ_A M := by
  have hγρ : (0 : ℝ) < 2 * 0 + ρ_A := by linarith
  simpa only [zero_mul, add_zero, aRidgeProxUpdate_zero_eq_aCmfProxUpdate] using
    aRidgeProxUpdate_isUniqueMin X B d hγρ M A

/-- Membership in the Moreau–Yosida resolvent of `A' ↦ parafac2DataLoss X A' B d` with step
`ρ_A⁻¹` at `M` uniquely characterizes `aCmfProxUpdate X B d ρ_A M` for `0 < ρ_A`. -/
theorem mem_moreauYosidaResolvent_aCmfProxUpdate_iff {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) {ρ_A : ℝ} (hρ : 0 < ρ_A) (M A : Matrix (Fin I) (Fin R) ℝ) :
    A ∈ TauCeti.moreauYosidaResolvent
        (fun A' ↦ ((parafac2DataLoss X A' B d : ℝ) : EReal))
        ⟨ρ_A⁻¹, inv_nonneg.mpr hρ.le⟩ M ↔ A = aCmfProxUpdate X B d ρ_A M := by
  let τ : ℝ≥0 := ⟨ρ_A⁻¹, inv_nonneg.mpr hρ.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hρ)
  change A ∈ TauCeti.moreauYosidaResolvent
      (fun A' ↦ ((parafac2DataLoss X A' B d : ℝ) : EReal)) τ M ↔
    A = aCmfProxUpdate X B d ρ_A M
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, ← aCmfProxUpdate_isUniqueMin X B d hρ M A,
    isMinOn_univ_iff, isMinOn_univ_iff]
  have hterm : ∀ U : Matrix (Fin I) (Fin R) ℝ,
      ((parafac2DataLoss X U B d : ℝ) : EReal) + ((edist M U ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) =
        ((parafac2DataLoss X U B d + (ρ_A / 2) * ‖U - M‖ ^ 2 : ℝ) : EReal) := fun U ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev M U,
      ← EReal.coe_add]
    congr 2
    change ‖U - M‖ ^ 2 / (2 * ρ_A⁻¹) = (ρ_A / 2) * ‖U - M‖ ^ 2; field_simp [hρ.ne']
  refine forall_congr' fun A' ↦ ?_; rw [hterm A, hterm A', EReal.coe_le_coe_iff]

/-! ### 3. Khatri–Rao Identities and Closed-Form Proximal Update for `D_k` -/

/-- Vectorized slice-fidelity identity: the squared Euclidean residual of `(A.khatriRao B_k) *ᵥ c`
against the vectorized slice `X_k` equals `‖parafac2Slice A c B_k - X_k‖ ^ 2`. -/
theorem khatriRao_vec_loss_eq_parafac2Slice_norm_sq {I J_k R : ℕ}
    (X_k : Matrix (Fin I) (Fin J_k) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) (c : Fin R → ℝ) :
    ∑ p : Fin I × Fin J_k, (((A.khatriRao B_k) *ᵥ c) p - X_k p.1 p.2) ^ 2 =
      ‖parafac2Slice A c B_k - X_k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec : ((A.khatriRao B_k) *ᵥ c) (i, j) = parafac2Slice A c B_k i j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.khatriRao_apply, parafac2Slice_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hvec, Matrix.sub_apply, sq]

/-- Gram–Hadamard identity: `(A.khatriRao B_k)ᵀ * (A.khatriRao B_k) = (Aᵀ * A) ⊙ (B_kᵀ * B_k)`. -/
theorem transpose_khatriRao_mul_self_eq_hadamard {I J_k R : ℕ}
    (A : Matrix (Fin I) (Fin R) ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    (A.khatriRao B_k)ᵀ * (A.khatriRao B_k) = (Aᵀ * A) ⊙ (B_kᵀ * B_k) := by
  rw [Matrix.transpose_khatriRao_mul_khatriRao]; ext r s; simp [Matrix.hadamard_apply]

/-- Cross-term vectorization identity: `(A.khatriRao B_k)ᵀ` applied to the vectorized slice `X_k`
equals `diag (Aᵀ * X_k * B_k)`. -/
theorem transpose_khatriRao_mulVec_eq_diag {I J_k R : ℕ}
    (X_k : Matrix (Fin I) (Fin J_k) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    (A.khatriRao B_k)ᵀ *ᵥ (fun p : Fin I × Fin J_k ↦ X_k p.1 p.2) = diag (Aᵀ * X_k * B_k) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.khatriRao_apply,
    Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive definiteness of `(Aᵀ * A) ⊙ (B_kᵀ * B_k) + (ρ_Dk / 2) • 1` for `0 < ρ_Dk`. -/
theorem posDef_dNormalMatrix {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) {ρ_Dk : ℝ} (hρ : 0 < ρ_Dk) :
    ((Aᵀ * A) ⊙ (B_kᵀ * B_k) + (ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef := by
  rw [← transpose_khatriRao_mul_self_eq_hadamard, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self (A.khatriRao B_k))
    (posDef_smul_one (div_pos hρ zero_lt_two))

/-- Exact quadratic decomposition of the `D_k` proximal objective around `dCmfProxUpdate`. -/
theorem dCmfProxUpdate_quad_decomp {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ)
    {ρ_Dk : ℝ} (hρ : 0 < ρ_Dk) (v c : Fin R → ℝ) :
    let d_star := dCmfProxUpdate X_k A B_k ρ_Dk v
    let H_d := (Aᵀ * A) ⊙ (B_kᵀ * B_k) + (ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)
    ‖parafac2Slice A c B_k - X_k‖ ^ 2 + (ρ_Dk / 2) * ∑ r : Fin R, (c r - v r) ^ 2 =
      (‖parafac2Slice A d_star B_k - X_k‖ ^ 2 + (ρ_Dk / 2) * ∑ r : Fin R, (d_star r - v r) ^ 2) +
        (c - d_star) ⬝ᵥ (H_d *ᵥ (c - d_star)) := by
  intro d_star H_d
  let K_mat := A.khatriRao B_k
  let x_vec : Fin I × Fin J_k → ℝ := fun p ↦ X_k p.1 p.2
  let δ : Fin R → ℝ := c - d_star
  have hc : c = d_star + δ := (add_sub_cancel d_star c).symm
  have hdet : IsUnit H_d.det :=
    (Matrix.isUnit_iff_isUnit_det H_d).mp (posDef_dNormalMatrix A B_k hρ).isUnit
  have hnormal : H_d *ᵥ d_star = K_matᵀ *ᵥ x_vec + (ρ_Dk / 2) • v := by
    change H_d *ᵥ dCmfProxUpdate X_k A B_k ρ_Dk v = _
    rw [dCmfProxUpdate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_d hdet,
      Matrix.one_mulVec, transpose_khatriRao_mulVec_eq_diag]
  rw [← khatriRao_vec_loss_eq_parafac2Slice_norm_sq X_k A B_k c,
    ← khatriRao_vec_loss_eq_parafac2Slice_norm_sq X_k A B_k d_star]
  have hvec_loss : ∑ p : Fin I × Fin J_k, ((K_mat *ᵥ c) p - x_vec p) ^ 2 =
      (∑ p : Fin I × Fin J_k, ((K_mat *ᵥ d_star) p - x_vec p) ^ 2) +
        2 * (δ ⬝ᵥ (K_matᵀ *ᵥ (K_mat *ᵥ d_star - x_vec))) + δ ⬝ᵥ ((K_matᵀ * K_mat) *ᵥ δ) := by
    have hp : ∀ p : Fin I × Fin J_k, ((K_mat *ᵥ c) p - x_vec p) ^ 2 =
        ((K_mat *ᵥ d_star) p - x_vec p) ^ 2 +
          2 * (((K_mat *ᵥ d_star) p - x_vec p) * (K_mat *ᵥ δ) p) +
          ((K_mat *ᵥ δ) p) ^ 2 := fun p ↦ by
      rw [hc, Matrix.mulVec_add, Pi.add_apply]; ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdot1 : ∑ p : Fin I × Fin J_k, ((K_mat *ᵥ d_star) p - x_vec p) * (K_mat *ᵥ δ) p =
        δ ⬝ᵥ (K_matᵀ *ᵥ (K_mat *ᵥ d_star - x_vec)) := by
      change (K_mat *ᵥ d_star - x_vec) ⬝ᵥ (K_mat *ᵥ δ) = _
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    have hdot2 : ∑ p : Fin I × Fin J_k, ((K_mat *ᵥ δ) p) ^ 2 = δ ⬝ᵥ ((K_matᵀ * K_mat) *ᵥ δ) := by
      simp_rw [sq]; change (K_mat *ᵥ δ) ⬝ᵥ (K_mat *ᵥ δ) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm]
    rw [hdot1, hdot2]
  have hpen : (ρ_Dk / 2) * ∑ r : Fin R, (c r - v r) ^ 2 =
      (ρ_Dk / 2) * (∑ r : Fin R, (d_star r - v r) ^ 2) + 2 * (δ ⬝ᵥ ((ρ_Dk / 2) • (d_star - v))) +
        δ ⬝ᵥ (((ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) *ᵥ δ) := by
    have hr : ∀ r : Fin R, (c r - v r) ^ 2 =
        (d_star r - v r) ^ 2 + 2 * ((d_star r - v r) * δ r) + δ r ^ 2 := fun r ↦ by
      rw [hc, Pi.add_apply]; ring
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : δ ⬝ᵥ ((ρ_Dk / 2) • (d_star - v)) = (ρ_Dk / 2) * ∑ r, (d_star r - v r) * δ r := by
      simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : δ ⬝ᵥ (((ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) *ᵥ δ) =
        (ρ_Dk / 2) * ∑ r, δ r ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  rw [hvec_loss, hpen]
  have hquad : δ ⬝ᵥ ((K_matᵀ * K_mat) *ᵥ δ) +
      δ ⬝ᵥ (((ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) *ᵥ δ) = δ ⬝ᵥ (H_d *ᵥ δ) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, transpose_khatriRao_mul_self_eq_hadamard]
  have hcross : δ ⬝ᵥ (K_matᵀ *ᵥ (K_mat *ᵥ d_star - x_vec)) +
      δ ⬝ᵥ ((ρ_Dk / 2) • (d_star - v)) = 0 := by
    rw [← dotProduct_add]
    have hvec_zero : K_matᵀ *ᵥ (K_mat *ᵥ d_star - x_vec) + (ρ_Dk / 2) • (d_star - v) = 0 := by
      have hHd_app : (K_matᵀ * K_mat) *ᵥ d_star + (ρ_Dk / 2) • d_star = H_d *ᵥ d_star := by
        rw [transpose_khatriRao_mul_self_eq_hadamard, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      calc K_matᵀ *ᵥ (K_mat *ᵥ d_star - x_vec) + (ρ_Dk / 2) • (d_star - v)
          = ((K_matᵀ * K_mat) *ᵥ d_star + (ρ_Dk / 2) • d_star) -
              (K_matᵀ *ᵥ x_vec + (ρ_Dk / 2) • v) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub]; abel
        _ = H_d *ᵥ d_star - (K_matᵀ *ᵥ x_vec + (ρ_Dk / 2) • v) := by rw [hHd_app]
        _ = 0 := sub_eq_zero.mpr hnormal
    rw [hvec_zero, dotProduct_zero]
  linarith [hquad, hcross]

/-- Unique global minimizer characterization of `dCmfProxUpdate` when `0 < ρ_Dk`. -/
theorem dCmfProxUpdate_isUniqueMin {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ)
    {ρ_Dk : ℝ} (hρ : 0 < ρ_Dk) (v c : Fin R → ℝ) :
    IsMinOn (fun c' ↦ ‖parafac2Slice A c' B_k - X_k‖ ^ 2 +
        (ρ_Dk / 2) * ∑ r : Fin R, (c' r - v r) ^ 2)
      Set.univ c ↔ c = dCmfProxUpdate X_k A B_k ρ_Dk v := by
  set d_star := dCmfProxUpdate X_k A B_k ρ_Dk v
  have hHd := posDef_dNormalMatrix A B_k hρ
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin d_star
    rw [dCmfProxUpdate_quad_decomp X_k A B_k hρ v c] at hle
    by_contra hne
    have hpos : 0 < star (c - d_star) ⬝ᵥ
        (((Aᵀ * A) ⊙ (B_kᵀ * B_k) + (ρ_Dk / 2) • (1 : Matrix (Fin R) (Fin R) ℝ)) *ᵥ
          (c - d_star)) :=
      hHd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos; linarith
  · rintro rfl c'
    rw [dCmfProxUpdate_quad_decomp X_k A B_k hρ v c']
    have hnonneg := hHd.posSemidef.dotProduct_mulVec_nonneg (c' - d_star)
    simp only [star_trivial] at hnonneg; linarith

/-! ### 4. Trace-Based Feasibility Penalty Parameter Heuristics -/

/-- Squared Frobenius norm formula `(R : ℝ)⁻¹ * ∑ k, ‖B k * diagonal (d k)‖²` for
`rhoAHeuristic`. -/
theorem rhoAHeuristic_eq_inv_mul_sum_norm_sq {K R : ℕ} {J : Fin K → ℕ}
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) :
    rhoAHeuristic B d = (R : ℝ)⁻¹ * ∑ k : Fin K, ‖B k * diagonal (d k)‖ ^ 2 := by
  rw [rhoAHeuristic_def, Matrix.trace_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul (B k * diagonal (d k)), Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Squared Frobenius norm formula for `rhoBHeuristic`: `(R : ℝ)⁻¹ * ‖A * diagonal d_k‖ ^ 2`. -/
theorem rhoBHeuristic_eq_inv_mul_norm_sq {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (d_k : Fin R → ℝ) : rhoBHeuristic A d_k = (R : ℝ)⁻¹ * ‖A * diagonal d_k‖ ^ 2 := by
  rw [rhoBHeuristic_def, frobenius_norm_sq_eq_trace_transpose_mul (A * diagonal d_k),
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Squared Frobenius norm formula for `rhoDHeuristic`: `(R : ℝ)⁻¹ * ‖A.khatriRao B_k‖ ^ 2`. -/
theorem rhoDHeuristic_eq_inv_mul_norm_sq {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    rhoDHeuristic A B_k = (R : ℝ)⁻¹ * ‖A.khatriRao B_k‖ ^ 2 := by
  rw [rhoDHeuristic_def, ← transpose_khatriRao_mul_self_eq_hadamard,
    frobenius_norm_sq_eq_trace_transpose_mul]

/-- Nonnegativity of `rhoAHeuristic`. -/
theorem rhoAHeuristic_nonneg {K R : ℕ} {J : Fin K → ℕ}
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) :
    0 ≤ rhoAHeuristic B d := by
  rw [rhoAHeuristic_eq_inv_mul_sum_norm_sq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `rhoBHeuristic`. -/
theorem rhoBHeuristic_nonneg {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) :
    0 ≤ rhoBHeuristic A d_k := by
  rw [rhoBHeuristic_eq_inv_mul_norm_sq]; positivity

/-- Nonnegativity of `rhoDHeuristic`. -/
theorem rhoDHeuristic_nonneg {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) : 0 ≤ rhoDHeuristic A B_k := by
  rw [rhoDHeuristic_eq_inv_mul_norm_sq]; positivity

private lemma frobenius_norm_sq_pos_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : 0 < ‖M‖ ^ 2 ↔ M ≠ 0 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hne ↦ lt_of_le_of_ne ?_ ?_⟩
  · exact (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
  · exact Ne.symm (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr hne)

/-- Strict positivity characterization of `rhoAHeuristic`. -/
theorem rhoAHeuristic_pos_iff {K R : ℕ} {J : Fin K → ℕ}
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (d : Fin K → Fin R → ℝ) :
    0 < rhoAHeuristic B d ↔ 0 < R ∧ (fun k : Fin K ↦ B k * diagonal (d k)) ≠ 0 := by
  rw [rhoAHeuristic_eq_inv_mul_sum_norm_sq]
  have hsum_pos : 0 < ∑ k : Fin K, ‖B k * diagonal (d k)‖ ^ 2 ↔
      (fun k : Fin K ↦ B k * diagonal (d k)) ≠ 0 := by
    refine ⟨fun h h0 ↦ ?_, fun hne ↦ ?_⟩
    · have hz : ∑ k : Fin K, ‖B k * diagonal (d k)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [congrFun h0 k]
      linarith
    · obtain ⟨k, hk⟩ : ∃ k, B k * diagonal (d k) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k, Finset.mem_univ k, (frobenius_norm_sq_pos_iff _).mpr hk⟩
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · have hR_pos : 0 < R := Nat.pos_of_ne_zero hR
    rw [mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr hR_pos)), hsum_pos]
    simp [hR_pos]

/-- Strict positivity characterization of `rhoBHeuristic`. -/
theorem rhoBHeuristic_pos_iff {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) :
    0 < rhoBHeuristic A d_k ↔ 0 < R ∧ A * diagonal d_k ≠ 0 := by
  rw [rhoBHeuristic_eq_inv_mul_norm_sq]
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · have hR_pos : 0 < R := Nat.pos_of_ne_zero hR
    rw [mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr hR_pos)), frobenius_norm_sq_pos_iff]
    simp [hR_pos]

/-- Strict positivity characterization of `rhoDHeuristic`. -/
theorem rhoDHeuristic_pos_iff {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    0 < rhoDHeuristic A B_k ↔ 0 < R ∧ A.khatriRao B_k ≠ 0 := by
  rw [rhoDHeuristic_eq_inv_mul_norm_sq]
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · have hR_pos : 0 < R := Nat.pos_of_ne_zero hR
    rw [mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr hR_pos)), frobenius_norm_sq_pos_iff]
    simp [hR_pos]

end

end Papers.arxiv_2110_01278
