/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2103_17029.DoubleUnitary
public import Papers.arxiv_2103_17029.OrthogonalHeterogeneous
public import Papers.arxiv_2103_17029.OrthogonalModel
public import Papers.arxiv_2103_17029.UnitaryAggDefs
public import Papers.arxiv_2103_17029.UnitaryEstimates
public import Papers.arxiv_2103_17029.UnitaryRelativeEstimates
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Genuine-Carrier Counterexamples: Unitary & Orthogonal Estimates (`arXiv:2103.17029v1`)

Public counterexample theorems under standard Lean axioms for the repaired differential-inequality
and threshold discrepancies in Section 4 and Appendices A–C (documented in `README.md` under
`## Formalization Notes`; formal disproofs for `Theorem 4.1`, `Proposition 4.1`, and
`Theorem 4.2(1),(3),(4)` are exported from `UnitaryEmergence.lean`):
1. `lemmaA_2_counterexample` (`Lemma A.2` `Eq. (A.8)`, `main.tex:1404–1412`).
2. `lemma4_1_counterexample` (`Lemma 4.1` `Eq. (4.6)`, `main.tex:773–780`).
3. `lemmaB_1_B_2_4_2_counterexample` (`Lemma B.1` `Eq. (B.1)`, `main.tex:1561–1571`;
   `Lemma B.2` `Eq. (B.4)`, `main.tex:1662–1672`; `Lemma 4.2` `Eq. (4.12)`,
   `main.tex:866–875`).
4. `theoremC_1_printed_alpha_ne_root` & `theoremC_1_counterexample_omitted_m_le_n`
   (`Theorem C.1` `Eq. (C.5)`, `main.tex:1818–1827`).
5. `lemmaC_1_counterexample_single_L` (`Lemma C.1(2)` `Eq. (C.11)_2`, `main.tex:1896`).

## Main declarations

- **Unitary differential-inequality counterexamples**: `lemmaA_2_counterexample`,
  `lemma4_1_counterexample`, `lemmaB_1_B_2_4_2_counterexample`.
- **Special-orthogonal threshold & relative-functional counterexamples**:
  `theoremC_1_printed_alpha_ne_root`, `theoremC_1_counterexample_omitted_m_le_n`,
  `lemmaC_1_counterexample_single_L`.

## Source correspondence

- `Lemma 4.1`, `Lemma 4.2`, `Lemma A.2`, `Lemma B.1`, `Lemma B.2`, `Theorem C.1`, `Lemma C.1(2)`
  (`main.tex` ll. 773–875, 1404–1710, 1818–1899):
  `lemmaA_2_counterexample`, `lemma4_1_counterexample`, `lemmaB_1_B_2_4_2_counterexample`,
  `theoremC_1_printed_alpha_ne_root`, `theoremC_1_counterexample_omitted_m_le_n`,
  `lemmaC_1_counterexample_single_L`.

## Formalization notes

Documents repairable differential-inequality and threshold discrepancies in Section 4 and
Appendices A–C accompanied by repaired theorems across `UnitaryEstimates.lean`,
`UnitaryRelativeEstimates.lean`, `OrthogonalModel.lean`, and `OrthogonalHeterogeneous.lean`;
see `Papers/arxiv_2103_17029/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
  (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j

private lemma smul_one_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {z : ℂ} (hz : ‖z‖ = 1) :
    z • (1 : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hmul : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  rw [hmul, one_smul]

private lemma inner_smul_one_matrix {α : Type*} [Fintype α] [DecidableEq α] (z w : ℂ) :
    ⟪z • (1 : Matrix α α ℂ), w • (1 : Matrix α α ℂ)⟫_ℂ =
      (Fintype.card α : ℂ) * star z * w := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul]; ring

private lemma norm_smul_one_matrix {α : Type*} [Fintype α] [DecidableEq α] (z : ℂ) :
    ‖z • (1 : Matrix α α ℂ)‖ = ‖z‖ * Real.sqrt (Fintype.card α : ℝ) := by
  rw [norm_smul]
  have h1 : ‖(1 : Matrix α α ℂ)‖ = Real.sqrt (Fintype.card α : ℝ) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [unitary_norm_sq (one_mem (Matrix.unitaryGroup α ℂ)), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [h1]

private lemma dmDiam_pair_smul_one {α : Type*} [Fintype α] [DecidableEq α] (z : ℂ) :
    dmDiam (![(1 : Matrix α α ℂ), z • 1]) = Real.sqrt (Fintype.card α : ℝ) * ‖1 - z‖ := by
  have hle : dmDiam (![(1 : Matrix α α ℂ), z • 1]) ≤ Real.sqrt (Fintype.card α : ℝ) * ‖1 - z‖ := by
    rw [dmDiam_def, Finset.sup'_le_iff]
    rintro ⟨a, b⟩ _
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [Matrix.cons_val_zero, sub_self, norm_zero]; positivity
    · change ‖(1 : Matrix α α ℂ) - z • 1‖ ≤ _
      rw [show (1 : Matrix α α ℂ) - z • 1 = (1 - z) • (1 : Matrix α α ℂ) by
        rw [sub_smul, one_smul], norm_smul_one_matrix, mul_comm]
    · change ‖z • (1 : Matrix α α ℂ) - 1‖ ≤ _
      rw [norm_sub_rev, show (1 : Matrix α α ℂ) - z • 1 = (1 - z) • (1 : Matrix α α ℂ) by
        rw [sub_smul, one_smul], norm_smul_one_matrix, mul_comm]
    · rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, norm_zero]; positivity
  have hge : Real.sqrt (Fintype.card α : ℝ) * ‖1 - z‖ ≤ dmDiam (![(1 : Matrix α α ℂ), z • 1]) := by
    rw [dmDiam_def]
    have h01 := Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖(![(1 : Matrix α α ℂ), z • 1] p.1) -
      (![(1 : Matrix α α ℂ), z • 1] p.2)‖) (Finset.mem_univ (0, 1))
    refine le_trans ?_ h01
    change _ ≤ ‖(1 : Matrix α α ℂ) - z • 1‖
    rw [show (1 : Matrix α α ℂ) - z • 1 = (1 - z) • (1 : Matrix α α ℂ) by
      rw [sub_smul, one_smul], norm_smul_one_matrix, mul_comm]
  exact le_antisymm hle hge

private lemma dmSkew_fin2_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Fin 2 → Matrix α α ℂ} (hU : ∀ j, U j ∈ Matrix.unitaryGroup α ℂ) :
    dmSkew U = ‖(Fintype.card α : ℂ) - ⟪U 0, U 1⟫_ℂ‖ := by
  have hdiag : ∀ j : Fin 2, ⟪U j, U j⟫_ℂ = (Fintype.card α : ℂ) := fun j ↦ by
    have hmul : (U j)ᴴ * U j = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU j)
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hmul, Matrix.trace_one]
  have hle : dmSkew U ≤ ‖(Fintype.card α : ℂ) - ⟪U 0, U 1⟫_ℂ‖ := by
    rw [dmSkew_def, Finset.sup'_le_iff]
    rintro ⟨a, b⟩ _
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · dsimp only; rw [hdiag 0, sub_self, norm_zero]; exact norm_nonneg _
    · exact le_rfl
    · change ‖(Fintype.card α : ℂ) - ⟪U 1, U 0⟫_ℂ‖ ≤ _
      have hst : star ((Fintype.card α : ℂ) - ⟪U 0, U 1⟫_ℂ) =
          (Fintype.card α : ℂ) - ⟪U 1, U 0⟫_ℂ := by
        rw [RCLike.star_def, map_sub, Complex.conj_natCast, inner_conj_symm]
      rw [← hst, norm_star]
    · dsimp only; rw [hdiag 1, sub_self, norm_zero]; exact norm_nonneg _
  have hge : ‖(Fintype.card α : ℂ) - ⟪U 0, U 1⟫_ℂ‖ ≤ dmSkew U := by
    rw [dmSkew_def]
    exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖(Fintype.card α : ℂ) - ⟪U p.1, U p.2⟫_ℂ‖)
      (Finset.mem_univ (0, 1))
  exact le_antisymm hle hge

private lemma dmSkew_pair_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {z : ℂ} (hz : ‖z‖ = 1) :
    dmSkew (![(1 : Matrix α α ℂ), z • 1]) = (Fintype.card α : ℝ) * ‖1 - z‖ := by
  have hU : ∀ j : Fin 2, (![(1 : Matrix α α ℂ), z • 1] j) ∈ Matrix.unitaryGroup α ℂ := fun j ↦ by
    rcases fin2_cases j with rfl | rfl
    · exact one_mem (Matrix.unitaryGroup α ℂ)
    · exact smul_one_mem_unitaryGroup hz
  rw [dmSkew_fin2_unitary hU]
  change ‖(Fintype.card α : ℂ) - ⟪(1 : Matrix α α ℂ), z • 1⟫_ℂ‖ = _
  have hin : ⟪(1 : Matrix α α ℂ), z • 1⟫_ℂ = (Fintype.card α : ℂ) * z := by
    simpa using inner_smul_one_matrix (α := α) 1 z
  rw [hin, show (Fintype.card α : ℂ) - (Fintype.card α : ℂ) * z =
    (Fintype.card α : ℂ) * (1 - z) by ring, norm_mul, Complex.norm_natCast]

private lemma continuousOn_sum_fin2 {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set ℝ} {f : Fin 2 → ℝ → E}
    (hf : ∀ k, ContinuousOn (f k) s) :
    ContinuousOn (fun x ↦ ∑ k : Fin 2, f k x) s := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

/-- On `U(25) × U(25)` (`N = 2`, `κ = 1`, zero frequencies), there exist a forward DUM trajectory
`(U, V)` and `t > 0` where no right-hand derivative `dS` of `dmSkew (U ·)` at `t` satisfies the
`-2m κ S(U) + 2m κ D(U)^2 + 6 κ S(U) S(V) + 2 κ S(V) D(U)^2 + 4 κ √n S(V)` upper bound. -/
theorem lemmaA_2_counterexample :
    ∃ (U V : ℝ → Fin 2 → Matrix (Fin 25) (Fin 25) ℂ) (t : ℝ),
      0 < t ∧ IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
      ¬ (∃ dS : ℝ, HasDerivWithinAt (fun s ↦ dmSkew (U s)) dS (Set.Ici t) t ∧
        dS ≤ -2 * (25 : ℝ) * 1 * dmSkew (U t) +
          2 * (25 : ℝ) * 1 * dmDiam (U t) ^ 2 +
          6 * 1 * dmSkew (U t) * dmSkew (V t) +
          2 * 1 * dmSkew (V t) * dmDiam (U t) ^ 2 +
          4 * 1 * Real.sqrt 25 * dmSkew (V t)) := by
  let z : ℂ := ((9999 : ℝ) / 10001 : ℝ) + ((200 : ℝ) / 10001 : ℝ) * Complex.I
  let w : ℂ := star (z ^ 2)
  have hz_norm : ‖z‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← Complex.normSq_eq_norm_sq]
    dsimp [z]; rw [Complex.normSq_apply]; simp; norm_num
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_star, norm_pow, hz_norm, one_pow]
  let U₀ : Fin 2 → Matrix (Fin 25) (Fin 25) ℂ := ![1, z • 1]
  let V₀ : Fin 2 → Matrix (Fin 25) (Fin 25) ℂ := ![1, w • 1]
  obtain ⟨U, V, hU0, hV0, hUV, hd, hunit, _⟩ := existsUnique_isDUMSol
    (H := fun _ : Fin 2 ↦ (0 : Matrix (Fin 25) (Fin 25) ℂ)) (fun _ ↦ by simp)
    (G := fun _ : Fin 2 ↦ (0 : Matrix (Fin 25) (Fin 25) ℂ)) (fun _ ↦ by simp) 1
    (U₀ := U₀) (fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact one_mem (Matrix.unitaryGroup (Fin 25) ℂ)
      · exact smul_one_mem_unitaryGroup hz_norm)
    (V₀ := V₀) (fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact one_mem (Matrix.unitaryGroup (Fin 25) ℂ)
      · exact smul_one_mem_unitaryGroup hw_norm)
  let φ : ℝ → ℂ := fun s ↦ (25 : ℂ) - ⟪U s 0, U s 1⟫_ℂ
  let φ' : ℝ → ℂ := fun s ↦ -⟪dumRhsU (fun _ ↦ 0) 1 (U s) (V s) 0, U s 1⟫_ℂ -
    ⟪U s 0, dumRhsU (fun _ ↦ 0) 1 (U s) (V s) 1⟫_ℂ
  have hφ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hd0 := hasDerivAt_pi.mp (hd s hs).1 0
    have hd1 := hasDerivAt_pi.mp (hd s hs).1 1
    have hdin := hd0.inner ℂ hd1
    exact ((hasDerivAt_const s (25 : ℂ)).sub hdin).congr_deriv (by dsimp [φ']; ring)
  let g : ℝ → ℝ := fun s ↦ ‖φ s‖ ^ 2
  let g' : ℝ → ℝ := fun s ↦ 2 * (⟪φ s, φ' s⟫_ℂ).re
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' s) s := fun s hs ↦ by
    have hdin := (hφ_deriv s hs).inner ℂ (hφ_deriv s hs)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdin
    have hfn : (Complex.reCLM ∘ fun r ↦ ⟪φ r, φ r⟫_ℂ) = g :=
      funext fun r ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (φ r)).symm
    have hdv : Complex.reCLM (⟪φ s, φ' s⟫_ℂ + ⟪φ' s, φ s⟫_ℂ) = g' s := by
      simp only [Complex.reCLM_apply, Complex.add_re, g']
      rw [← inner_conj_symm (φ s) (φ' s)]; simp only [Complex.conj_re]; ring
    rwa [hfn, hdv] at hre
  have hg_eq : ∀ s ∈ Set.Ici (0 : ℝ), g s = dmSkew (U s) ^ 2 := fun s hs ↦ by
    dsimp [g, φ]
    rw [dmSkew_fin2_unitary (fun j ↦ (hunit s hs j).1), Fintype.card_fin, Nat.cast_ofNat]
  have hg'0_pos : 0 < g' 0 := by
    have hzz : z * star z = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, one_pow,
        Complex.ofReal_one]
    have hww : w * star w = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow,
        Complex.ofReal_one]
    have hwz : w * z = star z := by
      dsimp only [w]; rw [star_pow, sq, mul_assoc, mul_comm (star z) z, hzz, mul_one]
    have hrhs0 : dumRhsU (fun _ ↦ 0) 1 U₀ V₀ 0 =
        (((25 : ℂ) / 2) * (star z - z)) • (1 : Matrix (Fin 25) (Fin 25) ℂ) := by
      rw [dumRhsU_def, Fin.sum_univ_two]
      have h00 : ⟪V₀ 0, V₀ 0⟫_ℂ = 25 := by
        simpa [V₀, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 1
      have h01 : ⟪V₀ 0, V₀ 1⟫_ℂ = 25 * w := by
        simpa [V₀, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 w
      have h10 : ⟪V₀ 1, V₀ 0⟫_ℂ = 25 * star w := by
        simpa [V₀, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) w 1
      rw [h00, h01, h10]
      simp only [U₀, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero,
        neg_zero, zero_add, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.conjTranspose_smul, smul_smul, Complex.ofReal_one, Nat.cast_ofNat]
      rw [sub_self, zero_add, ← sub_smul, smul_smul]
      congr 1
      have hsw : star w * star z = z := by
        dsimp only [w]; rw [star_star, sq, mul_assoc, hzz, mul_one]
      rw [mul_assoc 25 w z, hwz, mul_assoc 25 (star w) (star z), hsw, div_eq_mul_inv]; ring
    have hrhs1 : dumRhsU (fun _ ↦ 0) 1 U₀ V₀ 1 =
        (-(((25 : ℂ) / 2) * (star z - z)) * z) • (1 : Matrix (Fin 25) (Fin 25) ℂ) := by
      rw [dumRhsU_def, Fin.sum_univ_two]
      have h11 : ⟪V₀ 1, V₀ 1⟫_ℂ = 25 := by
        have := inner_smul_one_matrix (α := Fin 25) w w
        rw [Fintype.card_fin, Nat.cast_ofNat, mul_assoc, mul_comm (star w) w, hww, mul_one] at this
        dsimp only [V₀]; rw [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact this
      have h10 : ⟪V₀ 1, V₀ 0⟫_ℂ = 25 * star w := by
        simpa [V₀, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) w 1
      have h01 : ⟪V₀ 0, V₀ 1⟫_ℂ = 25 * w := by
        simpa [V₀, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 w
      rw [h10, h01, h11]
      simp only [U₀, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero,
        neg_zero, zero_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul,
        Complex.ofReal_one, Nat.cast_ofNat]
      have h2 : z * (star z * z) = z := by rw [← mul_assoc, hzz, one_mul]
      rw [h2, sub_self, add_zero, ← sub_smul, smul_smul]
      congr 1
      have hwz2 : w * (z * z) = 1 := by
        calc w * (z * z) = (w * z) * z := by ring
          _ = star z * z := by rw [hwz]
          _ = 1 := by rw [mul_comm, hzz]
      have hsw : star w = z * z := by dsimp only [w]; rw [star_star, sq]
      have hRHS : -(((25 : ℂ) / 2) * (star z - z)) * z =
          ((25 : ℂ) / 2) * (z * z - (z * star z)) := by ring
      rw [mul_assoc 25 w (z * z), hwz2, hsw, hRHS, hzz, div_eq_mul_inv]; ring
    have hφ0 : φ 0 = (25 : ℂ) * (1 - z) := by
      dsimp [φ]; rw [hU0]
      have hin : ⟪U₀ 0, U₀ 1⟫_ℂ = 25 * z := by
        simpa [U₀, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 z
      rw [hin]; ring
    have hφ'0 : φ' 0 = (625 : ℂ) * (star z - z) * z := by
      dsimp [φ']; rw [hU0, hV0, hrhs0, hrhs1]
      have hi1 := inner_smul_one_matrix (α := Fin 25) (((25 : ℂ) / 2) * (star z - z)) z
      simp only [U₀, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin,
        Nat.cast_ofNat] at hi1 ⊢
      rw [← one_smul ℂ (1 : Matrix (Fin 25) (Fin 25) ℂ)]
      have hi2' := inner_smul_one_matrix (α := Fin 25) 1 (-(((25 : ℂ) / 2) * (star z - z)) * z)
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hi2'
      rw [one_smul] at hi2' ⊢
      rw [hi1, hi2']
      apply Complex.ext <;> simp <;> ring
    have hst_z : star z = ((9999 : ℝ) / 10001 : ℝ) - ((200 : ℝ) / 10001 : ℝ) * Complex.I := by
      dsimp [z]
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hst_φ0 : star ((25 : ℂ) * (1 - z)) =
        (25 : ℂ) * (1 - (((9999 : ℝ) / 10001 : ℝ) - ((200 : ℝ) / 10001 : ℝ) * Complex.I)) := by
      have h25 : star (25 : ℂ) = 25 := by rw [RCLike.star_def, map_ofNat]
      rw [star_mul', star_sub, star_one, hst_z, h25]
    dsimp [g']
    rw [hφ0, hφ'0, ← RCLike.star_def, hst_φ0, hst_z]
    dsimp [z]
    simp; norm_num
  let rhs : ℝ → ℝ := fun s ↦
    -2 * (25 : ℝ) * 1 * dmSkew (U s) +
      2 * (25 : ℝ) * 1 * dmDiam (U s) ^ 2 +
      6 * 1 * dmSkew (U s) * dmSkew (V s) +
      2 * 1 * dmSkew (V s) * dmDiam (U s) ^ 2 +
      4 * 1 * Real.sqrt 25 * dmSkew (V s)
  have hδ_pos : 0 < ‖1 - z‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    have him := congrArg Complex.im heq
    simp [z] at him; norm_num at him
  have hδ_le : ‖1 - z‖ ≤ 1 / 50 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [← Complex.normSq_eq_norm_sq]
    dsimp [z]; rw [Complex.normSq_apply]; simp; norm_num
  have hw_le : ‖1 - w‖ ≤ 2 * ‖1 - z‖ := by
    have h1w : ‖1 - w‖ = ‖1 - z ^ 2‖ := by
      dsimp only [w]
      have : 1 - star (z ^ 2) = star (1 - z ^ 2) := by apply Complex.ext <;> simp
      rw [this, norm_star]
    rw [h1w, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
      _ = 2 := by rw [norm_one, hz_norm]; norm_num
  have hrhs0_neg : rhs 0 < 0 := by
    dsimp [rhs]
    rw [hU0, hV0, dmSkew_pair_smul_one hz_norm, dmDiam_pair_smul_one,
      dmSkew_pair_smul_one hw_norm, Fintype.card_fin, Nat.cast_ofNat]
    have hsqrt25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt25]
    have hsq_le : ‖1 - z‖ ^ 2 ≤ (1 / 50) * ‖1 - z‖ := by nlinarith
    have hw_nn : 0 ≤ ‖1 - w‖ := norm_nonneg _
    have hcub : ‖1 - w‖ * ‖1 - z‖ ^ 2 ≤ 2 * (1 / 50) ^ 2 * ‖1 - z‖ := by
      calc ‖1 - w‖ * ‖1 - z‖ ^ 2
          ≤ (2 * ‖1 - z‖) * ((1 / 50) * ‖1 - z‖) :=
            mul_le_mul hw_le hsq_le (sq_nonneg _) (by positivity)
        _ = (2 * (1 / 50)) * ‖1 - z‖ ^ 2 := by ring
        _ ≤ (2 * (1 / 50)) * ((1 / 50) * ‖1 - z‖) :=
            mul_le_mul_of_nonneg_left hsq_le (by norm_num)
        _ = 2 * (1 / 50) ^ 2 * ‖1 - z‖ := by ring
    have hquad_wz : ‖1 - z‖ * ‖1 - w‖ ≤ 2 * (1 / 50) * ‖1 - z‖ := by
      calc ‖1 - z‖ * ‖1 - w‖ ≤ ‖1 - z‖ * (2 * ‖1 - z‖) :=
            mul_le_mul_of_nonneg_left hw_le hδ_pos.le
        _ = 2 * ‖1 - z‖ ^ 2 := by ring
        _ ≤ 2 * ((1 / 50) * ‖1 - z‖) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
        _ = 2 * (1 / 50) * ‖1 - z‖ := by ring
    linarith [show (5 * ‖1 - z‖) ^ 2 = 25 * ‖1 - z‖ ^ 2 by ring]
  have hS0_pos : 0 < dmSkew (U 0) := by
    rw [hU0, dmSkew_pair_smul_one hz_norm, Fintype.card_fin]; positivity
  have hcU : ContinuousOn U (Set.Ici 0) := fun s hs ↦ (hd s hs).1.continuousAt.continuousWithinAt
  have hcV : ContinuousOn V (Set.Ici 0) := fun s hs ↦ (hd s hs).2.continuousAt.continuousWithinAt
  have hcDU : ContinuousOn (fun s ↦ dmDiam (U s)) (Set.Ici 0) := by
    simp only [dmDiam_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      (((continuous_apply p.1).comp_continuousOn hcU).sub
        ((continuous_apply p.2).comp_continuousOn hcU)).norm
  have hcSU : ContinuousOn (fun s ↦ dmSkew (U s)) (Set.Ici 0) := by
    simp only [dmSkew_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      (continuousOn_const.sub (((continuous_apply p.1).comp_continuousOn hcU).inner
        ((continuous_apply p.2).comp_continuousOn hcU))).norm
  have hcSV : ContinuousOn (fun s ↦ dmSkew (V s)) (Set.Ici 0) := by
    simp only [dmSkew_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
      (continuousOn_const.sub (((continuous_apply p.1).comp_continuousOn hcV).inner
        ((continuous_apply p.2).comp_continuousOn hcV))).norm
  have hcrhs : ContinuousOn rhs (Set.Ici 0) := by
    dsimp [rhs]
    exact (((((continuousOn_const.mul hcSU).add (continuousOn_const.mul (hcDU.pow 2))).add
      ((continuousOn_const.mul hcSU).mul hcSV)).add
        ((continuousOn_const.mul hcSV).mul (hcDU.pow 2))).add (continuousOn_const.mul hcSV))
  have hc_rhsU : ∀ j, ContinuousOn (fun s ↦ dumRhsU (fun _ ↦ 0) 1 (U s) (V s) j) (Set.Ici 0) :=
    fun j ↦ by
      simp only [dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add]
      refine (continuous_const_smul (1 : ℂ)).comp_continuousOn
        ((continuous_const_smul (2 : ℂ)⁻¹).comp_continuousOn
          (continuousOn_sum_fin2 (E := Matrix (Fin 25) (Fin 25) ℂ) fun k ↦ ?_))
      have hjU : ContinuousOn (fun s ↦ U s j) (Set.Ici 0) :=
        (continuous_apply j).comp_continuousOn hcU
      have hkU : ContinuousOn (fun s ↦ U s k) (Set.Ici 0) :=
        (continuous_apply k).comp_continuousOn hcU
      have hjV : ContinuousOn (fun s ↦ V s j) (Set.Ici 0) :=
        (continuous_apply j).comp_continuousOn hcV
      have hkV : ContinuousOn (fun s ↦ V s k) (Set.Ici 0) :=
        (continuous_apply k).comp_continuousOn hcV
      have hkUh : ContinuousOn (fun s ↦ (U s k)ᴴ) (Set.Ici 0) :=
        (Continuous.matrix_conjTranspose continuous_id).comp_continuousOn hkU
      exact (((hjV.inner (𝕜 := ℂ) hkV).smul hkU).sub
        ((hkV.inner (𝕜 := ℂ) hjV).smul ((hjU.mul hkUh).mul hjU))).congr (fun _ _ ↦ rfl)
  have hcg' : ContinuousOn g' (Set.Ici 0) := by
    dsimp [g', φ, φ']
    have hcφ : ContinuousOn (fun s ↦ (25 : ℂ) - ⟪U s 0, U s 1⟫_ℂ) (Set.Ici 0) :=
      continuousOn_const.sub (((continuous_apply 0).comp_continuousOn hcU).inner
        ((continuous_apply 1).comp_continuousOn hcU))
    have hcφ' : ContinuousOn (fun s ↦ -⟪dumRhsU (fun _ ↦ 0) 1 (U s) (V s) 0, U s 1⟫_ℂ -
        ⟪U s 0, dumRhsU (fun _ ↦ 0) 1 (U s) (V s) 1⟫_ℂ) (Set.Ici 0) :=
      (((hc_rhsU 0).inner ((continuous_apply 1).comp_continuousOn hcU)).neg).sub
        (((continuous_apply 0).comp_continuousOn hcU).inner (hc_rhsU 1))
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hcφ.inner hcφ'))
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hcSU 0 le_rfl)
    (dmSkew (U 0) / 2) (half_pos hS0_pos)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hcg' 0 le_rfl)
    (g' 0 / 2) (half_pos hg'0_pos)
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.continuousWithinAt_iff.mp (hcrhs 0 le_rfl)
    (-rhs 0 / 2) (by linarith)
  let t := min (min δ₁ δ₂) δ₃ / 2
  have ht_pos : 0 < t := half_pos (lt_min (lt_min hδ₁ hδ₂) hδ₃)
  have ht_lt₁ : dist t 0 < δ₁ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact (half_lt_self (lt_min (lt_min hδ₁ hδ₂) hδ₃)).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have ht_lt₂ : dist t 0 < δ₂ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact (half_lt_self (lt_min (lt_min hδ₁ hδ₂) hδ₃)).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt₃ : dist t 0 < δ₃ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact (half_lt_self (lt_min (lt_min hδ₁ hδ₂) hδ₃)).trans_le (min_le_right _ _)
  have hSt_pos : 0 < dmSkew (U t) := by
    have hb := hb₁ ht_pos.le ht_lt₁; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
  have hg't_pos : 0 < g' t := by
    have hb := hb₂ ht_pos.le ht_lt₂; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
  have hrhst_neg : rhs t < 0 := by
    have hb := hb₃ ht_pos.le ht_lt₃; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
  refine ⟨U, V, t, ht_pos, hUV, ?_⟩
  rintro ⟨dS, hdS, hle⟩
  have hsq_d :
      HasDerivWithinAt (fun s ↦ dmSkew (U s) ^ 2) (2 * dmSkew (U t) * dS) (Set.Ici t) t :=
    (hdS.pow 2).congr_deriv (by push_cast; ring)
  have hg_within : HasDerivWithinAt (fun s ↦ dmSkew (U s) ^ 2) (g' t) (Set.Ici t) t :=
    ((hg_deriv t ht_pos.le).hasDerivWithinAt).congr
      (fun s hs ↦ (hg_eq s (ht_pos.le.trans hs)).symm) (hg_eq t ht_pos.le).symm
  have heq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici t) hsq_d hg_within
  have hdS_neg : dS < 0 := hle.trans_lt hrhst_neg
  nlinarith

private noncomputable def cayleyUnit (r : ℝ) : ℂ :=
  (((1 - r ^ 2) / (1 + r ^ 2) : ℝ) : ℂ) + (((2 * r) / (1 + r ^ 2) : ℝ) : ℂ) * Complex.I

private lemma norm_cayleyUnit (r : ℝ) : ‖cayleyUnit r‖ = 1 := by
  have hden : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← Complex.normSq_eq_norm_sq]
  dsimp [cayleyUnit]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  field_simp [hden]; ring

private lemma norm_one_sub_cayleyUnit_le {r : ℝ} (hr : 0 ≤ r) :
    ‖1 - cayleyUnit r‖ ≤ 2 * r := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← Complex.normSq_eq_norm_sq]
  dsimp [cayleyUnit]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, mul_one, zero_add, zero_sub]
  have h1 : (1 - (1 - r ^ 2) / (1 + r ^ 2)) * (1 - (1 - r ^ 2) / (1 + r ^ 2)) +
      -(2 * r / (1 + r ^ 2)) * -(2 * r / (1 + r ^ 2)) = 4 * r ^ 2 / (1 + r ^ 2) := by
    field_simp [hden.ne']; ring
  rw [h1, div_le_iff₀ hden]
  nlinarith [sq_nonneg r]

private lemma norm_one_sub_cayleyUnit_pos {r : ℝ} (hr : 0 < r) :
    0 < ‖1 - cayleyUnit r‖ := by
  rw [norm_pos_iff, sub_ne_zero]; intro heq
  have him := congrArg Complex.im heq
  simp only [cayleyUnit, Complex.one_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, zero_add] at him
  have hpos : 0 < 2 * r / (1 + r ^ 2) := by positivity
  linarith

private lemma dumRhsU_stationary_conj_eq_zero {α β : Type u}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {z : ℂ} (hzz : z * star z = 1) (κ : ℝ) (j : Fin 2) :
    dumRhsU (fun _ : Fin 2 ↦ (0 : Matrix α α ℂ)) κ
      (![(1 : Matrix α α ℂ), z • 1]) (![(1 : Matrix β β ℂ), star z • 1]) j = 0 := by
  have h00 : ⟪(1 : Matrix β β ℂ), 1⟫_ℂ = Fintype.card β := by
    simpa using inner_smul_one_matrix (α := β) 1 1
  have h01 : ⟪(1 : Matrix β β ℂ), star z • 1⟫_ℂ = (Fintype.card β : ℂ) * star z := by
    simpa using inner_smul_one_matrix (α := β) 1 (star z)
  have h10 : ⟪star z • (1 : Matrix β β ℂ), 1⟫_ℂ = (Fintype.card β : ℂ) * z := by
    simpa using inner_smul_one_matrix (α := β) (star z) 1
  have h11 : ⟪star z • (1 : Matrix β β ℂ), star z • 1⟫_ℂ = Fintype.card β := by
    have := inner_smul_one_matrix (α := β) (star z) (star z)
    rwa [star_star, mul_assoc, hzz, mul_one] at this
  rw [dumRhsU_def, Fin.sum_univ_two]
  rcases fin2_cases j with rfl | rfl
  · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hm0 : (1 : Matrix α α ℂ) * 1ᴴ * 1 = 1 := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
    have hm1 : (1 : Matrix α α ℂ) * (z • 1)ᴴ * 1 = star z • 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.zero_mul, smul_zero, neg_zero, zero_add, h00, h01, h10, hm0, hm1,
      sub_self, zero_add]
    simp only [smul_smul]
    rw [show (Fintype.card β : ℂ) * star z * z = (Fintype.card β : ℂ) * z * star z by ring,
      sub_self, smul_zero]
  · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hz1 : z • (1 : Matrix α α ℂ) * 1ᴴ * (z • 1) = (z * z) • 1 := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
    have hz2 : z • (1 : Matrix α α ℂ) * (z • 1)ᴴ * (z • 1) = z • 1 := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul]
      congr 1; linear_combination z * hzz
    have hsc : (Fintype.card β : ℂ) * star z * (z * z) = (Fintype.card β : ℂ) * z := by
      linear_combination ((Fintype.card β : ℂ) * z) * hzz
    rw [Matrix.zero_mul, smul_zero, neg_zero, zero_add, h10, h01, h11, hz1, hz2,
      sub_self, add_zero]
    simp only [smul_smul]
    rw [hsc, sub_self, smul_zero]

private lemma stationary_conjugate_isDUMSol {α β : Type u}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {z : ℂ} (hz : ‖z‖ = 1) (κ : ℝ) :
    IsDUMSol (fun _ : Fin 2 ↦ (0 : Matrix α α ℂ)) (fun _ : Fin 2 ↦ (0 : Matrix β β ℂ)) κ
      (fun _ ↦ ![(1 : Matrix α α ℂ), z • 1])
      (fun _ ↦ ![(1 : Matrix β β ℂ), star z • 1]) := by
  have hzz : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hsz_norm : ‖star z‖ = 1 := by rw [norm_star, hz]
  rw [isDUMSol_iff]
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
    fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact one_mem (Matrix.unitaryGroup α ℂ)
      · exact smul_one_mem_unitaryGroup hz,
    fun j ↦ by
      rcases fin2_cases j with rfl | rfl
      · exact one_mem (Matrix.unitaryGroup β ℂ)
      · exact smul_one_mem_unitaryGroup hsz_norm,
    fun t _ ↦ ⟨?_, ?_⟩⟩
  · have h0 : (fun j ↦ dumRhsU (fun _ ↦ 0) κ
        (![(1 : Matrix α α ℂ), z • 1]) (![(1 : Matrix β β ℂ), star z • 1]) j) = 0 :=
      funext (dumRhsU_stationary_conj_eq_zero hzz κ)
    rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (![(1 : Matrix α α ℂ), z • 1])
  · have h0 : (fun j ↦ dumRhsV (fun _ ↦ 0) κ
        (![(1 : Matrix α α ℂ), z • 1]) (![(1 : Matrix β β ℂ), star z • 1]) j) = 0 := by
      funext j
      rw [dumRhsV_def]
      have hss : (![(1 : Matrix α α ℂ), z • 1]) = ![1, star (star z) • 1] := by rw [star_star]
      rw [hss]
      exact dumRhsU_stationary_conj_eq_zero (by rw [star_star, mul_comm, hzz]) κ j
    rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (![(1 : Matrix β β ℂ), star z • 1])

/-- On `U(25) × U(21)` (`25 ≥ 21 > 4 √25 = 20`, `N = 2`, `κ = 1`, zero frequencies), a stationary
phase-conjugate solution `(U, V)` has zero derivative of `dmTotalAgg` at `t = 1 > 0`, whereas
`-2 κ (m - 4 √n) L + κ (4n + 9) L^2 + κ (2n + 8/3) L^3` is strictly negative. -/
theorem lemma4_1_counterexample :
    ∃ (U : ℝ → Fin 2 → Matrix (Fin 25) (Fin 25) ℂ)
      (V : ℝ → Fin 2 → Matrix (Fin 21) (Fin 21) ℂ),
      IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
      ¬ (∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dmTotalAgg (U s) (V s)) dL (Set.Ici 1) 1 ∧
        dL ≤ -2 * 1 * ((21 : ℝ) - 4 * Real.sqrt 25) * dmTotalAgg (U 1) (V 1) +
          1 * (4 * (25 : ℝ) + 9) * dmTotalAgg (U 1) (V 1) ^ 2 +
          1 * (2 * (25 : ℝ) + 8 / 3) * dmTotalAgg (U 1) (V 1) ^ 3) := by
  let z := cayleyUnit (1 / 10000)
  have hz : ‖z‖ = 1 := norm_cayleyUnit (1 / 10000)
  have hsz : ‖star z‖ = 1 := by rw [norm_star, hz]
  let U : ℝ → Fin 2 → Matrix (Fin 25) (Fin 25) ℂ := fun _ ↦ ![1, z • 1]
  let V : ℝ → Fin 2 → Matrix (Fin 21) (Fin 21) ℂ := fun _ ↦ ![1, star z • 1]
  have hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V := stationary_conjugate_isDUMSol hz 1
  have hδ_pos : 0 < ‖1 - z‖ := norm_one_sub_cayleyUnit_pos (by norm_num)
  have hδ_le : ‖1 - z‖ ≤ 1 / 5000 :=
    (norm_one_sub_cayleyUnit_le (by norm_num)).trans_eq (by norm_num)
  have h1sz : ‖1 - star z‖ = ‖1 - z‖ := by
    have : 1 - star z = star (1 - z) := by apply Complex.ext <;> simp
    rw [this, norm_star]
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt21_le : Real.sqrt 21 ≤ 5 := by
    rw [← hsqrt25]; exact Real.sqrt_le_sqrt (by norm_num)
  let L₀ := dmTotalAgg (U 1) (V 1)
  have hL₀_pos : 0 < L₀ := by
    dsimp [L₀]; rw [dmTotalAgg_def]
    have h1 : 0 ≤ dmDiam (U 1) := by dsimp only [U]; rw [dmDiam_pair_smul_one]; positivity
    have h2 : 0 ≤ dmDiam (V 1) := by dsimp only [V]; rw [dmDiam_pair_smul_one]; positivity
    have h3 : 0 < dmSkew (U 1) := by
      dsimp only [U]; rw [dmSkew_pair_smul_one hz, Fintype.card_fin]; positivity
    have h4 : 0 ≤ dmSkew (V 1) := by
      dsimp only [V]; rw [dmSkew_pair_smul_one hsz, Fintype.card_fin]; positivity
    linarith
  have hL₀_le : L₀ ≤ 56 / 5000 := by
    dsimp [L₀]; rw [dmTotalAgg_def]
    dsimp only [U, V]
    rw [dmDiam_pair_smul_one, dmDiam_pair_smul_one, dmSkew_pair_smul_one hz,
      dmSkew_pair_smul_one hsz, h1sz, Fintype.card_fin, Fintype.card_fin, Nat.cast_ofNat,
      Nat.cast_ofNat, hsqrt25]
    nlinarith
  refine ⟨U, V, hUV, ?_⟩
  rintro ⟨dL, hdL, hle⟩
  have hconst : HasDerivWithinAt (fun s ↦ dmTotalAgg (U s) (V s)) 0 (Set.Ici 1) 1 :=
    hasDerivWithinAt_const 1 (Set.Ici 1) L₀
  have hdL0 : dL = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 1) hdL hconst
  rw [hdL0, hsqrt25] at hle
  change 0 ≤ -2 * 1 * (21 - 4 * 5) * L₀ + 1 * (4 * 25 + 9) * L₀ ^ 2 +
    1 * (2 * 25 + 8 / 3) * L₀ ^ 3 at hle
  have hneg : -2 * 1 * (21 - 4 * 5) * L₀ + 1 * (4 * 25 + 9) * L₀ ^ 2 +
      1 * (2 * 25 + 8 / 3) * L₀ ^ 3 < 0 := by
    have h1 : 109 * L₀ + (158 / 3) * L₀ ^ 2 < 2 := by nlinarith [sq_nonneg L₀]
    nlinarith
  linarith

/-- On `U(25) × U(21)` (`25 ≥ 21 > 4 √25 = 20`, `N = 2`, `κ = 1`, `H = G = 0`), the stationary
solutions `(U, V) ≡ (![1, 1], ![1, 1])` (`L ≡ 0`) and `(Ũ, Ṽ) ≡ (![1, -1], ![1, 1])` have constant
positive `dmDiff U Ũ`, `dmSkewDiff U Ũ`, and `dmRelAgg U Ũ V Ṽ`, refuting the single-`L` upper
bounds for all three quantities at `t = 1 > 0`. -/
theorem lemmaB_1_B_2_4_2_counterexample :
    ∃ (U Utilde : ℝ → Fin 2 → Matrix (Fin 25) (Fin 25) ℂ)
      (V Vtilde : ℝ → Fin 2 → Matrix (Fin 21) (Fin 21) ℂ),
      IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
      IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 Utilde Vtilde ∧
      dmTotalAgg (U 1) (V 1) = 0 ∧
      ¬ (∃ dd : ℝ, HasDerivWithinAt (fun s ↦ dmDiff (U s) (Utilde s)) dd (Set.Ici 1) 1 ∧
        dd ≤ -2 * (21 : ℝ) * 1 * dmDiff (U 1) (Utilde 1) +
          4 * (21 : ℝ) * 1 * dmTotalAgg (U 1) (V 1) * dmDiff (U 1) (Utilde 1) +
          6 * dmTotalAgg (U 1) (V 1) * (dmDiff (U 1) (Utilde 1) + dmSkewDiff (V 1) (Vtilde 1)) +
          2 * dmTotalAgg (U 1) (V 1) ^ 2 *
            (4 * dmDiff (U 1) (Utilde 1) + dmSkewDiff (V 1) (Vtilde 1)) +
          4 * Real.sqrt 25 * dmSkewDiff (V 1) (Vtilde 1)) ∧
      ¬ (∃ dS : ℝ, HasDerivWithinAt (fun s ↦ dmSkewDiff (U s) (Utilde s)) dS (Set.Ici 1) 1 ∧
        dS ≤ -2 * (21 : ℝ) * 1 * dmSkewDiff (U 1) (Utilde 1) +
          4 * dmTotalAgg (U 1) (V 1) * dmDiff (U 1) (Utilde 1) +
          6 * dmTotalAgg (U 1) (V 1) *
            (dmSkewDiff (U 1) (Utilde 1) + dmSkewDiff (V 1) (Vtilde 1)) +
          8 * dmTotalAgg (U 1) (V 1) ^ 2 * dmDiff (U 1) (Utilde 1) +
          2 * dmTotalAgg (U 1) (V 1) ^ 2 * dmSkewDiff (V 1) (Vtilde 1) +
          4 * Real.sqrt 25 * dmSkewDiff (V 1) (Vtilde 1)) ∧
      ¬ (∃ dF : ℝ,
        HasDerivWithinAt (fun s ↦ dmRelAgg (U s) (Utilde s) (V s) (Vtilde s)) dF (Set.Ici 1) 1 ∧
        dF ≤ -1 * (2 * (21 : ℝ) - 8 * Real.sqrt 25) *
            dmRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1) +
          1 * (4 * (25 : ℝ) + 22) * dmTotalAgg (U 1) (V 1) *
            dmRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1) +
          20 * 1 * dmTotalAgg (U 1) (V 1) ^ 2 *
            dmRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1)) := by
  let U : ℝ → Fin 2 → Matrix (Fin 25) (Fin 25) ℂ :=
    fun _ ↦ ![(1 : Matrix (Fin 25) (Fin 25) ℂ), (1 : ℂ) • 1]
  let V : ℝ → Fin 2 → Matrix (Fin 21) (Fin 21) ℂ :=
    fun _ ↦ ![(1 : Matrix (Fin 21) (Fin 21) ℂ), star (1 : ℂ) • 1]
  let Utilde : ℝ → Fin 2 → Matrix (Fin 25) (Fin 25) ℂ :=
    fun _ ↦ ![(1 : Matrix (Fin 25) (Fin 25) ℂ), (-1 : ℂ) • 1]
  let Vtilde : ℝ → Fin 2 → Matrix (Fin 21) (Fin 21) ℂ :=
    fun _ ↦ ![(1 : Matrix (Fin 21) (Fin 21) ℂ), (1 : ℂ) • 1]
  have hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V :=
    stationary_conjugate_isDUMSol (by simp) 1
  have hneg1_unit : (-1 : ℂ) • (1 : Matrix (Fin 25) (Fin 25) ℂ) ∈
      Matrix.unitaryGroup (Fin 25) ℂ :=
    smul_one_mem_unitaryGroup (by simp)
  have hUVt : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 Utilde Vtilde := by
    rw [isDUMSol_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
      fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact one_mem (Matrix.unitaryGroup (Fin 25) ℂ)
        · exact hneg1_unit,
      fun j ↦ by
        rcases fin2_cases j with rfl | rfl <;>
          simp only [Vtilde, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] <;>
          exact one_mem (Matrix.unitaryGroup (Fin 21) ℂ),
      fun t _ ↦ ⟨?_, ?_⟩⟩
    · have h0 : (fun j ↦ dumRhsU (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) j) = 0 := by
        ext j a b
        have hin : ∀ p q : Fin 2, ⟪Vtilde t p, Vtilde t q⟫_ℂ = 21 := fun p q ↦ by
          rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl <;>
            simpa [Vtilde, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 21) 1 1
        rcases fin2_cases j with rfl | rfl
        · change (dumRhsU (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) 0) a b = 0
          rw [dumRhsU_def, Fin.sum_univ_two, hin 0 0, hin 0 1, hin 1 0]
          simp [Utilde]
        · change (dumRhsU (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) 1) a b = 0
          rw [dumRhsU_def, Fin.sum_univ_two, hin 1 0, hin 0 1, hin 1 1]
          simp [Utilde]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (Utilde 0)
    · have h0 : (fun j ↦ dumRhsV (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) j) = 0 := by
        ext j a b
        have hin00 : ⟪Utilde t 0, Utilde t 0⟫_ℂ = 25 := by
          simpa [Utilde, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 1
        have hin01 : ⟪Utilde t 0, Utilde t 1⟫_ℂ = -25 := by
          simpa [Utilde, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 (-1)
        have hin10 : ⟪Utilde t 1, Utilde t 0⟫_ℂ = -25 := by
          simpa [Utilde, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) (-1) 1
        have hin11 : ⟪Utilde t 1, Utilde t 1⟫_ℂ = 25 := by
          simpa [Utilde, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) (-1) (-1)
        rcases fin2_cases j with rfl | rfl
        · change (dumRhsV (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) 0) a b = 0
          rw [dumRhsV_def, dumRhsU_def, Fin.sum_univ_two, hin00, hin01, hin10]
          simp [Vtilde]
        · change (dumRhsV (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) 1) a b = 0
          rw [dumRhsV_def, dumRhsU_def, Fin.sum_univ_two, hin10, hin01, hin11]
          simp [Vtilde]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (Vtilde 0)
  have hL0 : dmTotalAgg (U 1) (V 1) = 0 := by
    rw [dmTotalAgg_def]
    dsimp only [U, V]
    rw [dmDiam_pair_smul_one, dmDiam_pair_smul_one, dmSkew_pair_smul_one (by simp),
      dmSkew_pair_smul_one (by simp)]
    simp
  have hSV_zero : dmSkewDiff (V 1) (Vtilde 1) = 0 := by
    have hVeq : V 1 = Vtilde 1 := by ext j a b; fin_cases j <;> simp [V, Vtilde]
    rw [hVeq, dmSkewDiff_def]
    simp
  have hdV_nn : 0 ≤ dmDiff (V 1) (Vtilde 1) := by
    rw [dmDiff_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (0, 0)) (norm_nonneg _)
  have hdU_pos : 0 < dmDiff (U 1) (Utilde 1) := by
    have h01 : ‖U 1 0 * (U 1 1)ᴴ - Utilde 1 0 * (Utilde 1 1)ᴴ‖ ≤ dmDiff (U 1) (Utilde 1) := by
      rw [dmDiff_def]
      exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦
        ‖U 1 p.1 * (U 1 p.2)ᴴ - Utilde 1 p.1 * (Utilde 1 p.2)ᴴ‖) (Finset.mem_univ (0, 1))
    refine lt_of_lt_of_le ?_ h01
    have heq : U 1 0 * (U 1 1)ᴴ - Utilde 1 0 * (Utilde 1 1)ᴴ =
        (2 : ℂ) • (1 : Matrix (Fin 25) (Fin 25) ℂ) := by
      ext a b; simp [U, Utilde]; ring
    rw [heq, norm_smul_one_matrix, Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat]
    positivity
  have hSU_pos : 0 < dmSkewDiff (U 1) (Utilde 1) := by
    have h01 : ‖⟪U 1 0, U 1 1⟫_ℂ - ⟪Utilde 1 0, Utilde 1 1⟫_ℂ‖ ≤ dmSkewDiff (U 1) (Utilde 1) := by
      rw [dmSkewDiff_def]
      exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦
        ‖⟪U 1 p.1, U 1 p.2⟫_ℂ - ⟪Utilde 1 p.1, Utilde 1 p.2⟫_ℂ‖) (Finset.mem_univ (0, 1))
    refine lt_of_lt_of_le ?_ h01
    have hi1 : ⟪U 1 0, U 1 1⟫_ℂ = 25 := by
      simpa [U, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 1
    have hi2 : ⟪Utilde 1 0, Utilde 1 1⟫_ℂ = -25 := by
      simpa [Utilde, Fintype.card_fin] using inner_smul_one_matrix (α := Fin 25) 1 (-1)
    rw [hi1, hi2]; norm_num
  have hF_pos : 0 < dmRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1) := by
    rw [dmRelAgg_def]; linarith
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨U, Utilde, V, Vtilde, hUV, hUVt, hL0, ?_, ?_, ?_⟩
  · rintro ⟨dd, hdd, hle⟩
    have hc : HasDerivWithinAt (fun s ↦ dmDiff (U s) (Utilde s)) 0 (Set.Ici 1) 1 :=
      hasDerivWithinAt_const 1 (Set.Ici 1) (dmDiff (U 1) (Utilde 1))
    have hdd0 : dd = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 1) hdd hc
    rw [hdd0, hL0, hSV_zero] at hle; linarith
  · rintro ⟨dS, hdS, hle⟩
    have hc : HasDerivWithinAt (fun s ↦ dmSkewDiff (U s) (Utilde s)) 0 (Set.Ici 1) 1 :=
      hasDerivWithinAt_const 1 (Set.Ici 1) (dmSkewDiff (U 1) (Utilde 1))
    have hdS0 : dS = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 1) hdS hc
    rw [hdS0, hL0, hSV_zero] at hle; linarith
  · rintro ⟨dF, hdF, hle⟩
    have hc :
        HasDerivWithinAt (fun s ↦ dmRelAgg (U s) (Utilde s) (V s) (Vtilde s)) 0 (Set.Ici 1) 1 :=
      hasDerivWithinAt_const 1 (Set.Ici 1) (dmRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1))
    have hdF0 : dF = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 1) hdF hc
    rw [hdF0, hL0, hsqrt25] at hle; linarith

/-- Replacing the denominator `4(3n + 4)` of `dsomAlpha n m` with `4(4n + 3)` does not give a root
of `(2n + 8/3) s^2 + (4n + 9) s - 2m = 0` whenever `1 ≤ m` and `2 ≤ n`. -/
theorem theoremC_1_printed_alpha_ne_root {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    let α_printed := (-(12 * (n : ℝ) + 27) +
      Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 24 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
      (4 * (4 * (n : ℝ) + 3))
    α_printed ≠ dsomAlpha n m ∧
      (2 * (n : ℝ) + 8 / 3) * α_printed ^ 2 + (4 * (n : ℝ) + 9) * α_printed - 2 * (m : ℝ) ≠ 0 := by
  intro α_printed
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnum_pos : 0 < -(12 * (n : ℝ) + 27) +
      Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 24 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
    have hlt : (12 * (n : ℝ) + 27) ^ 2 <
        (12 * (n : ℝ) + 27) ^ 2 + 24 * (m : ℝ) * (3 * (n : ℝ) + 4) := by
      have : 0 < 3 * (n : ℝ) + 4 := by positivity
      nlinarith
    have hsq : 12 * (n : ℝ) + 27 <
        Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 24 * (m : ℝ) * (3 * (n : ℝ) + 4)) := by
      calc 12 * (n : ℝ) + 27 = Real.sqrt ((12 * (n : ℝ) + 27) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ < _ := Real.sqrt_lt_sqrt (by positivity) hlt
    linarith
  have hlt_α : α_printed < dsomAlpha n m := by
    dsimp [α_printed]; rw [dsomAlpha_def]
    calc (-(12 * (n : ℝ) + 27) +
            Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 24 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
            (4 * (4 * (n : ℝ) + 3))
        < (-(12 * (n : ℝ) + 27) +
            Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 24 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
            (4 * (3 * (n : ℝ) + 4)) :=
          div_lt_div_of_pos_left hnum_pos (by positivity) (by linarith)
      _ < (-(12 * (n : ℝ) + 27) +
            Real.sqrt ((12 * (n : ℝ) + 27) ^ 2 + 48 * (m : ℝ) * (3 * (n : ℝ) + 4))) /
            (4 * (3 * (n : ℝ) + 4)) := by
          refine div_lt_div_of_pos_right ?_ (by positivity)
          have hpos_3n4 : 0 < 3 * (n : ℝ) + 4 := by positivity
          gcongr
          nlinarith
  have hα_pos : 0 < α_printed := by dsimp [α_printed]; exact div_pos hnum_pos (by positivity)
  refine ⟨hlt_α.ne, ?_⟩
  have hroot := dsomAlpha_quad_eq n m
  have hdiff : ((2 * (n : ℝ) + 8 / 3) * dsomAlpha n m ^ 2 +
      (4 * (n : ℝ) + 9) * dsomAlpha n m - 2 * (m : ℝ)) -
      ((2 * (n : ℝ) + 8 / 3) * α_printed ^ 2 + (4 * (n : ℝ) + 9) * α_printed - 2 * (m : ℝ)) =
      (dsomAlpha n m - α_printed) *
        ((2 * (n : ℝ) + 8 / 3) * (dsomAlpha n m + α_printed) + (4 * (n : ℝ) + 9)) := by ring
  have hpos_rhs : 0 < (dsomAlpha n m - α_printed) *
      ((2 * (n : ℝ) + 8 / 3) * (dsomAlpha n m + α_printed) + (4 * (n : ℝ) + 9)) :=
    mul_pos (sub_pos.mpr hlt_α) (by have := hα_pos.trans hlt_α; positivity)
  intro hz; linarith

private lemma neg_one_mem_so2 :
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]

/-- Without `m ≤ n`, on `SO(2) × SO(600)` (`N = 2`, `κ = 1`, zero frequencies), the stationary
solution `U ≡ ![1, -1]`, `V ≡ ![1, 1]` satisfies both `L(0) < α_printed` and
`L(0) < dsomAlpha 2 600`, yet `L(t)` stays positive and does not converge to `0`. -/
theorem theoremC_1_counterexample_omitted_m_le_n :
    ∃ (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (V : ℝ → Fin 2 → Matrix (Fin 600) (Fin 600) ℝ),
      IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
      dsomTotalAgg (U 0) (V 0) <
        (-(12 * (2 : ℝ) + 27) +
          Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4))) /
          (4 * (4 * (2 : ℝ) + 3)) ∧
      dsomTotalAgg (U 0) (V 0) < dsomAlpha 2 600 ∧
      ¬ Tendsto (fun t ↦ dsomTotalAgg (U t) (V t)) atTop (nhds 0) := by
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
  let V₀ : Fin 2 → Matrix (Fin 600) (Fin 600) ℝ := ![1, 1]
  let U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ U₀
  let V : ℝ → Fin 2 → Matrix (Fin 600) (Fin 600) ℝ := fun _ ↦ V₀
  have hUV : IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V := by
    rw [isDSOMSol_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
      fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact one_mem (Matrix.specialUnitaryGroup (Fin 2) ℝ)
        · exact neg_one_mem_so2,
      fun j ↦ by
        rcases fin2_cases j with rfl | rfl <;>
          exact one_mem (Matrix.specialUnitaryGroup (Fin 600) ℝ),
      fun t _ ↦ ⟨?_, ?_⟩⟩
    · have h0 : (fun j ↦ dsomRhsU (fun _ ↦ 0) 1 (U t) (V t) j) = 0 := by
        ext j a b
        rcases fin2_cases j with rfl | rfl
        · change (dsomRhsU (fun _ ↦ 0) 1 U₀ V₀ 0) a b = 0
          rw [dsomRhsU_def, Fin.sum_univ_two]; simp [U₀, V₀]
        · change (dsomRhsU (fun _ ↦ 0) 1 U₀ V₀ 1) a b = 0
          rw [dsomRhsU_def, Fin.sum_univ_two]; simp [U₀, V₀]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) U₀
    · have h0 : (fun j ↦ dsomRhsV (fun _ ↦ 0) 1 (U t) (V t) j) = 0 := by
        ext j a b
        rcases fin2_cases j with rfl | rfl
        · change (dsomRhsV (fun _ ↦ 0) 1 U₀ V₀ 0) a b = 0
          rw [dsomRhsV_def, dsomRhsU_def, Fin.sum_univ_two]; simp [V₀]
        · change (dsomRhsV (fun _ ↦ 0) 1 U₀ V₀ 1) a b = 0
          rw [dsomRhsV_def, dsomRhsU_def, Fin.sum_univ_two]; simp [V₀]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) V₀
  have hDV : dsomDiam V₀ = 0 := by
    have hVeq : V₀ = fun _ ↦ 1 := by ext j a b; fin_cases j <;> simp [V₀]
    rw [hVeq, dsomDiam_def]; simp
  have hSV : dsomSkew V₀ = 0 := by
    have hVeq : V₀ = fun _ ↦ 1 := by ext j a b; fin_cases j <;> simp [V₀]
    have hnorm600 : ‖(1 : Matrix (Fin 600) (Fin 600) ℝ)‖ ^ 2 = 600 := by
      rw [← norm_realToComplexMat, realToComplexMat_one,
        unitary_norm_sq (one_mem (Matrix.unitaryGroup (Fin 600) ℂ)),
        Fintype.card_fin, Nat.cast_ofNat]
    rw [hVeq, dsomSkew_def]; simp [hnorm600, Fintype.card_fin]
  have hL_pos : 0 < dsomTotalAgg U₀ V₀ := by
    rw [dsomTotalAgg_def, hDV, hSV]
    have hDU_nn : 0 ≤ dsomDiam U₀ := by
      rw [dsomDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ (0, 0)) (norm_nonneg _)
    have hSU_pos : 0 < dsomSkew U₀ := by
      have h01 : |(2 : ℝ) - ⟪U₀ 0, U₀ 1⟫_ℝ| ≤ dsomSkew U₀ := by
        rw [dsomSkew_def]
        exact Finset.le_sup'
          (fun p : Fin 2 × Fin 2 ↦ |(Fintype.card (Fin 2) : ℝ) - ⟪U₀ p.1, U₀ p.2⟫_ℝ|)
          (Finset.mem_univ (0, 1))
      have hin : ⟪U₀ 0, U₀ 1⟫_ℝ = -2 := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [U₀, Fin.sum_univ_two]; norm_num
      rw [hin] at h01; linarith [abs_of_pos (by norm_num : (0 : ℝ) < 2 - -2)]
    linarith
  have hL_lt_7 : dsomTotalAgg U₀ V₀ < 7 := by
    have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
    have hmem := fun j ↦ (mem_unitaryGroup_of_isDUMSol hdum le_rfl j).1
    have hDU : dsomDiam U₀ ≤ 2 * Real.sqrt 2 := by
      have := dmDiam_le_two_sqrt_card hmem
      rwa [dmDiam_realToComplexMat, Fintype.card_fin] at this
    have hSU : dsomSkew U₀ ≤ 4 := by
      have := dmSkew_le_two_card hmem
      rw [dmSkew_realToComplexMat, Fintype.card_fin, Nat.cast_ofNat] at this
      dsimp only [U] at this; linarith
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      calc Real.sqrt 2 < Real.sqrt (9 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 / 2 := by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [dsomTotalAgg_def, hDV, hSV]; linarith
  have h7_lt_printed : 7 < (-(12 * (2 : ℝ) + 27) +
      Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4))) /
      (4 * (4 * (2 : ℝ) + 3)) := by
    have hsq : (382 : ℝ) <
        Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4)) := by
      calc (382 : ℝ) = Real.sqrt (382 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have hprinted_lt_true : (-(12 * (2 : ℝ) + 27) +
      Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4))) /
      (4 * (4 * (2 : ℝ) + 3)) < dsomAlpha 2 600 := by
    rw [dsomAlpha_def]
    have h7 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4 * (4 * (2 : ℝ) + 3))).mp h7_lt_printed
    have hnum_pos : 0 < -(12 * (2 : ℝ) + 27) +
        Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4)) := by linarith
    calc (-(12 * (2 : ℝ) + 27) +
            Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4))) /
            (4 * (4 * (2 : ℝ) + 3))
        < (-(12 * (2 : ℝ) + 27) +
            Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 24 * (600 : ℝ) * (3 * (2 : ℝ) + 4))) /
            (4 * (3 * (2 : ℝ) + 4)) :=
          div_lt_div_of_pos_left hnum_pos (by norm_num) (by norm_num)
      _ < (-(12 * (2 : ℝ) + 27) +
            Real.sqrt ((12 * (2 : ℝ) + 27) ^ 2 + 48 * (600 : ℝ) * (3 * (2 : ℝ) + 4))) /
            (4 * (3 * (2 : ℝ) + 4)) := by
          refine div_lt_div_of_pos_right ?_ (by norm_num)
          gcongr; norm_num
  refine ⟨U, V, hUV, hL_lt_7.trans h7_lt_printed,
    (hL_lt_7.trans h7_lt_printed).trans hprinted_lt_true, fun htend ↦ ?_⟩
  have hlim := tendsto_nhds_unique htend (tendsto_const_nhds (x := dsomTotalAgg U₀ V₀))
  linarith

/-- On `SO(2) × SO(2)` (`N = 2`, `κ = 1`, zero frequencies), the stationary solutions
`(U, V) ≡ (![1, 1], ![1, 1])` (`L ≡ 0`) and `(Ũ, Ṽ) ≡ (![1, -1], ![1, 1])` have constant positive
`dsomRelAgg`, so `d/dt F = 0` at `t = 1 > 0` exceeds the single-`L` bound `-4 F`. -/
theorem lemmaC_1_counterexample_single_L :
    ∃ (U Utilde V Vtilde : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V ∧
      IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 Utilde Vtilde ∧
      dsomTotalAgg (U 1) (V 1) = 0 ∧
      ¬ (∃ dF : ℝ,
        HasDerivWithinAt (fun s ↦ dsomRelAgg (U s) (Utilde s) (V s) (Vtilde s)) dF (Set.Ici 1) 1 ∧
        dF ≤ -1 * (2 * (2 : ℝ) - 0) * dsomRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1) +
          1 * (4 * (2 : ℝ) + 22) * dsomTotalAgg (U 1) (V 1) *
            dsomRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1) +
          20 * 1 * dsomTotalAgg (U 1) (V 1) ^ 2 *
            dsomRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1)) := by
  let U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let V : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let Utilde : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ ![1, -1]
  let Vtilde : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  have hUV : IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 U V := by
    rw [isDSOMSol_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ one_mem (Matrix.specialUnitaryGroup (Fin 2) ℝ),
      fun _ ↦ one_mem (Matrix.specialUnitaryGroup (Fin 2) ℝ),
      fun t _ ↦ ⟨?_, ?_⟩⟩
    · have h0 : (fun j ↦ dsomRhsU (fun _ ↦ 0) 1 (U t) (V t) j) = 0 := by
        ext j a b; rw [dsomRhsU_def, Fin.sum_univ_two]; simp [U]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (U 0)
    · have h0 : (fun j ↦ dsomRhsV (fun _ ↦ 0) 1 (U t) (V t) j) = 0 := by
        ext j a b; rw [dsomRhsV_def, dsomRhsU_def, Fin.sum_univ_two]; simp [V]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (V 0)
  have hUVt : IsDSOMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 Utilde Vtilde := by
    rw [isDSOMSol_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp,
      fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact one_mem (Matrix.specialUnitaryGroup (Fin 2) ℝ)
        · exact neg_one_mem_so2,
      fun _ ↦ one_mem (Matrix.specialUnitaryGroup (Fin 2) ℝ),
      fun t _ ↦ ⟨?_, ?_⟩⟩
    · have h0 : (fun j ↦ dsomRhsU (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) j) = 0 := by
        ext j a b
        rcases fin2_cases j with rfl | rfl
        · change (dsomRhsU (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) 0) a b = 0
          rw [dsomRhsU_def, Fin.sum_univ_two]; simp [Utilde, Vtilde]
        · change (dsomRhsU (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) 1) a b = 0
          rw [dsomRhsU_def, Fin.sum_univ_two]; simp [Utilde, Vtilde]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (Utilde 0)
    · have h0 : (fun j ↦ dsomRhsV (fun _ ↦ 0) 1 (Utilde t) (Vtilde t) j) = 0 := by
        ext j a b; rw [dsomRhsV_def, dsomRhsU_def, Fin.sum_univ_two]; simp [Vtilde]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) (Vtilde 0)
  have htr2 : ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), 1⟫_ℝ = 2 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_two]; norm_num
  have hL0 : dsomTotalAgg (U 1) (V 1) = 0 := by
    rw [dsomTotalAgg_def, dsomDiam_def, dsomSkew_def]
    simp only [U, sub_self, norm_zero, Finset.sup'_const, htr2, Fintype.card_fin,
      Nat.cast_ofNat, abs_zero, add_zero]
  have hF_pos : 0 < dsomRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1) := by
    rw [dsomRelAgg_def]
    have hdU_nn : 0 ≤ dsomDiff (U 1) (Utilde 1) := by
      rw [dsomDiff_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ (0, 0)) (norm_nonneg _)
    have hdV_nn : 0 ≤ dsomDiff (V 1) (Vtilde 1) := by
      rw [dsomDiff_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ (0, 0)) (norm_nonneg _)
    have hsV_nn : 0 ≤ dsomSkewDiff (V 1) (Vtilde 1) := by
      rw [dsomSkewDiff_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ (0, 0)) (abs_nonneg _)
    have hsU_pos : 0 < dsomSkewDiff (U 1) (Utilde 1) := by
      have h01 : |⟪U 1 0, U 1 1⟫_ℝ - ⟪Utilde 1 0, Utilde 1 1⟫_ℝ| ≤
          dsomSkewDiff (U 1) (Utilde 1) := by
        rw [dsomSkewDiff_def]
        exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦
          |⟪U 1 p.1, U 1 p.2⟫_ℝ - ⟪Utilde 1 p.1, Utilde 1 p.2⟫_ℝ|) (Finset.mem_univ (0, 1))
      have hi2 : ⟪Utilde 1 0, Utilde 1 1⟫_ℝ = -2 := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [Utilde, Fin.sum_univ_two]; norm_num
      have hi1 : ⟪U 1 0, U 1 1⟫_ℝ = 2 := htr2
      rw [hi1, hi2] at h01
      linarith [abs_of_pos (by norm_num : (0 : ℝ) < 2 - -2)]
    linarith
  refine ⟨U, Utilde, V, Vtilde, hUV, hUVt, hL0, ?_⟩
  rintro ⟨dF, hdF, hle⟩
  have hc :
      HasDerivWithinAt (fun s ↦ dsomRelAgg (U s) (Utilde s) (V s) (Vtilde s)) 0 (Set.Ici 1) 1 :=
    hasDerivWithinAt_const 1 (Set.Ici 1) (dsomRelAgg (U 1) (Utilde 1) (V 1) (Vtilde 1))
  have hdF0 : dF = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 1) hdF hc
  rw [hdF0, hL0] at hle; linarith

end Papers.arxiv_2103_17029
