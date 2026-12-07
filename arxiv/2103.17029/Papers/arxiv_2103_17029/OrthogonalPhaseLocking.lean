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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2103_17029.OrthogonalHeterogeneous
public import Papers.arxiv_2103_17029.OrthogonalModel
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Papers.arxiv_2103_17029.UnitaryRelativeEstimates
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Heterogeneous DSOM Asymptotic Phase-Locking (`arXiv:2103.17029v1` App. C.2)

Formalization of the second half of Appendix C.2 (`ll. 1950–1990`) of Ha–Kim–Park
(*Existence and emergent dynamics of quadratically separable states to the Lohe tensor model*,
`arXiv:2103.17029v1`):
- Explicit phase-locking coupling threshold `dsomKappaP` (`l. 1953`).
- Repaired `Theorem C.2(1)–(4)` (`ll. 1963–1989`): exponential decay of the two-solution relative
  functional `F(t)`, synchronization of normalized right-invariant velocities, existence of common
  special-orthogonal alignment matrices `(X_∞, Y_∞) ∈ SO(n) × SO(m)`, and emergence of asymptotic
  phase-locking (`TendsToDSOMPhaseLockedState`).
- Concrete non-zero-frequency heterogeneous `SO(3) × SO(2)` witness jointly inhabiting all
  hypotheses of `Proposition C.1` and Repaired `Theorem C.2`.

## Main declarations

- **Threshold**: `dsomKappaP`, `dsomKappaC_le_dsomKappaP`, `dsomKappaC_lt_dsomKappaP_of_pos`.
- **Phase-locking (`Theorem C.2`)**: `repaired_theoremC_2_exp_relAgg_decay`,
  `repaired_theoremC_2_normVel_sync`, `repaired_theoremC_2_common_alignment`,
  `repaired_theoremC_2_phase_locking`.
- **Witness**: `dsom_hetero_so3_so2_witness`.

## Source correspondence

- Repaired `Theorem C.2` (`main.tex` ll. 1963–1989):
  `dsomKappaP`, `repaired_theoremC_2_exp_relAgg_decay`, `repaired_theoremC_2_normVel_sync`,
  `repaired_theoremC_2_common_alignment`, `repaired_theoremC_2_phase_locking`.

## Formalization Notes

- `Theorem C.2` (`main.tex:1966`) preserves the exact initial-data basin `max(L^0, L̃^0) ≤ ν₂`
  (using strict negative drift at `L^0 = ν₂` on `SO(n) × SO(m)`) and incorporates the sharp
  `(8|n| + 18) M F` linear-in-`M` coefficient from Repaired `Lemma C.1(2)` into `dsomKappaP`.
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### 1. Explicit Phase-Locking Threshold `dsomKappaP` & Relative Synchronization -/

private lemma conjTranspose_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A ∈ Matrix.unitaryGroup α ℂ) :
    Aᴴ ∈ Matrix.unitaryGroup α ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA)

private lemma transpose_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ Matrix.unitaryGroup α ℝ) :
    Aᵀ ∈ Matrix.unitaryGroup α ℝ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA)

private noncomputable def transposeCLM {α β : Type*} [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] Matrix β α ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
    1 fun M ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Matrix.frobenius_norm_transpose]

/-- Explicit phase-locking coupling threshold ensuring
`(8n + 18) L(t) + 20 L(t)^2 < (1/2) (2m - DΩ / κ)` after the finite-time entrance barrier. -/
noncomputable def dsomKappaP (n m : ℕ) (DΩ : ℝ) : ℝ :=
  let s := dsomCritS n m
  let b := min (s / 2) ((m : ℝ) / (4 * ((8 * (n : ℝ) + 18) + 20 * s)))
  max (max (dsomKappaC n m DΩ) (DΩ / (m : ℝ))) (s * dsomKappaC n m DΩ / b)

theorem dsomKappaP_def (n m : ℕ) (DΩ : ℝ) :
    dsomKappaP n m DΩ =
      let s := dsomCritS n m
      let b := min (s / 2) ((m : ℝ) / (4 * ((8 * (n : ℝ) + 18) + 20 * s)))
      max (max (dsomKappaC n m DΩ) (DΩ / (m : ℝ))) (s * dsomKappaC n m DΩ / b) := by rfl

/-- The phase-locking threshold `dsomKappaP` dominates the critical threshold `dsomKappaC`. -/
theorem dsomKappaC_le_dsomKappaP (n m : ℕ) (DΩ : ℝ) :
    dsomKappaC n m DΩ ≤ dsomKappaP n m DΩ := by
  rw [dsomKappaP_def]; exact (le_max_left _ _).trans (le_max_left _ _)

/-- Strict dominance `dsomKappaC n m DΩ < dsomKappaP n m DΩ` when `1 ≤ m` and `0 < DΩ`. -/
theorem dsomKappaC_lt_dsomKappaP_of_pos {n m : ℕ} (hm : 1 ≤ m) {DΩ : ℝ} (hDΩ : 0 < DΩ) :
    dsomKappaC n m DΩ < dsomKappaP n m DΩ := by
  obtain ⟨hs_pos, hg_pos, _, _, _, _⟩ := dsomCritS_pos_and_dsomCubicG_pos hm
  have hκc_pos : 0 < dsomKappaC n m DΩ := by rw [dsomKappaC_def]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [dsomKappaP_def]
  dsimp only
  set s := dsomCritS n m
  set b := min (s / 2) ((m : ℝ) / (4 * ((8 * (n : ℝ) + 18) + 20 * s)))
  have hb_pos : 0 < b := lt_min (half_pos hs_pos) (by positivity)
  have hb_le : b ≤ s / 2 := min_le_left _ _
  have h2 : dsomKappaC n m DΩ < s * dsomKappaC n m DΩ / b := by
    rw [lt_div_iff₀ hb_pos]; nlinarith
  exact h2.trans_le (le_max_right _ _)

private lemma continuousOn_dsomRelAgg {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U Utilde : ℝ → Fin N → Matrix n n ℝ} {V Vtilde : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hUVt : IsDSOMSol Ω Ψ κ Utilde Vtilde) :
    ContinuousOn (fun t ↦ dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)) (Set.Ici 0) := by
  obtain ⟨_, _, _, _, hdUV⟩ := (isDSOMSol_iff Ω Ψ κ U V).mp hUV
  obtain ⟨_, _, _, _, hdUVt⟩ := (isDSOMSol_iff Ω Ψ κ Utilde Vtilde).mp hUVt
  have hcU : ContinuousOn U (Set.Ici 0) := fun t ht ↦ (hdUV t ht).1.continuousWithinAt
  have hcUt : ContinuousOn Utilde (Set.Ici 0) := fun t ht ↦ (hdUVt t ht).1.continuousWithinAt
  have hcV : ContinuousOn V (Set.Ici 0) := fun t ht ↦ (hdUV t ht).2.continuousWithinAt
  have hcVt : ContinuousOn Vtilde (Set.Ici 0) := fun t ht ↦ (hdUVt t ht).2.continuousWithinAt
  have hc_trU : ∀ j, ContinuousOn (fun t ↦ (U t j)ᵀ) (Set.Ici 0) := fun j ↦
    ((transposeCLM (α := n) (β := n)).continuous.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hcU)).congr (fun _ _ ↦ rfl)
  have hc_trUt : ∀ j, ContinuousOn (fun t ↦ (Utilde t j)ᵀ) (Set.Ici 0) := fun j ↦
    ((transposeCLM (α := n) (β := n)).continuous.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hcUt)).congr (fun _ _ ↦ rfl)
  have hc_trV : ∀ j, ContinuousOn (fun t ↦ (V t j)ᵀ) (Set.Ici 0) := fun j ↦
    ((transposeCLM (α := m) (β := m)).continuous.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hcV)).congr (fun _ _ ↦ rfl)
  have hc_trVt : ∀ j, ContinuousOn (fun t ↦ (Vtilde t j)ᵀ) (Set.Ici 0) := fun j ↦
    ((transposeCLM (α := m) (β := m)).continuous.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hcVt)).congr (fun _ _ ↦ rfl)
  have hcdU : ContinuousOn (fun t ↦ dsomDiff (U t) (Utilde t)) (Set.Ici 0) := by
    simp only [dsomDiff_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      ((((continuous_apply p.1).comp_continuousOn hcU).mul (hc_trU p.2)).sub
        (((continuous_apply p.1).comp_continuousOn hcUt).mul (hc_trUt p.2))).norm
  have hcdV : ContinuousOn (fun t ↦ dsomDiff (V t) (Vtilde t)) (Set.Ici 0) := by
    simp only [dsomDiff_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      ((((continuous_apply p.1).comp_continuousOn hcV).mul (hc_trV p.2)).sub
        (((continuous_apply p.1).comp_continuousOn hcVt).mul (hc_trVt p.2))).norm
  have hcsU : ContinuousOn (fun t ↦ dsomSkewDiff (U t) (Utilde t)) (Set.Ici 0) := by
    simp only [dsomSkewDiff_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      ((((continuous_apply p.1).comp_continuousOn hcU).inner
          ((continuous_apply p.2).comp_continuousOn hcU)).sub
        (((continuous_apply p.1).comp_continuousOn hcUt).inner
          ((continuous_apply p.2).comp_continuousOn hcUt))).abs
  have hcsV : ContinuousOn (fun t ↦ dsomSkewDiff (V t) (Vtilde t)) (Set.Ici 0) := by
    simp only [dsomSkewDiff_def]
    exact ContinuousOn.finset_sup'_apply _ fun (p : Fin N × Fin N) _ ↦
      ((((continuous_apply p.1).comp_continuousOn hcV).inner
          ((continuous_apply p.2).comp_continuousOn hcV)).sub
        (((continuous_apply p.1).comp_continuousOn hcVt).inner
          ((continuous_apply p.2).comp_continuousOn hcVt))).abs
  simp only [dsomRelAgg_def]
  exact (((hcdU.add hcdV).add hcsU).add hcsV)

private lemma dsomRelAgg_nonneg {N : ℕ} {n m : Type u} [NeZero N] [Fintype n] [Fintype m]
    (U Utilde : Fin N → Matrix n n ℝ) (V Vtilde : Fin N → Matrix m m ℝ) :
    0 ≤ dsomRelAgg U Utilde V Vtilde := by
  have h1 : 0 ≤ dsomDiff U Utilde := by
    rw [dsomDiff_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have h2 : 0 ≤ dsomDiff V Vtilde := by
    rw [dsomDiff_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have h3 : 0 ≤ dsomSkewDiff U Utilde := by
    rw [dsomSkewDiff_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
  have h4 : 0 ≤ dsomSkewDiff V Vtilde := by
    rw [dsomSkewDiff_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
  rw [dsomRelAgg_def]; linarith

private lemma dsomRelAgg_upper_bound {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {U Utilde : Fin N → Matrix n n ℝ} {V Vtilde : Fin N → Matrix m m ℝ}
    (hU : ∀ i, U i ∈ Matrix.specialUnitaryGroup n ℝ)
    (hUt : ∀ i, Utilde i ∈ Matrix.specialUnitaryGroup n ℝ)
    (hV : ∀ i, V i ∈ Matrix.specialUnitaryGroup m ℝ)
    (hVt : ∀ i, Vtilde i ∈ Matrix.specialUnitaryGroup m ℝ) :
    dsomRelAgg U Utilde V Vtilde ≤
      2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
        2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ) := by
  have hUc : ∀ i, realToComplexMat (U i) ∈ Matrix.unitaryGroup n ℂ := fun i ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hU i))
  have hUtc : ∀ i, realToComplexMat (Utilde i) ∈ Matrix.unitaryGroup n ℂ := fun i ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hUt i))
  have hVc : ∀ i, realToComplexMat (V i) ∈ Matrix.unitaryGroup m ℂ := fun i ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hV i))
  have hVtc : ∀ i, realToComplexMat (Vtilde i) ∈ Matrix.unitaryGroup m ℂ := fun i ↦
    (realToComplexMat_mem_unitaryGroup_iff _).mpr
      (Matrix.specialUnitaryGroup_le_unitaryGroup (hVt i))
  rw [← dmRelAgg_realToComplexMat, dmRelAgg_def]
  have hdU : dmDiff (fun j ↦ realToComplexMat (U j)) (fun j ↦ realToComplexMat (Utilde j)) ≤
      2 * Real.sqrt (Fintype.card n : ℝ) := by
    rw [dmDiff_def, Finset.sup'_le_iff]; intro p _
    have hm1 : realToComplexMat (U p.1) * (realToComplexMat (U p.2))ᴴ ∈ Matrix.unitaryGroup n ℂ :=
      mul_mem (hUc p.1) (conjTranspose_mem_unitaryGroup (hUc p.2))
    have hm2 : realToComplexMat (Utilde p.1) * (realToComplexMat (Utilde p.2))ᴴ ∈
        Matrix.unitaryGroup n ℂ :=
      mul_mem (hUtc p.1) (conjTranspose_mem_unitaryGroup (hUtc p.2))
    have hn1 : ‖realToComplexMat (U p.1) * (realToComplexMat (U p.2))ᴴ‖ =
        Real.sqrt (Fintype.card n : ℝ) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [unitary_norm_sq hm1, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hn2 : ‖realToComplexMat (Utilde p.1) * (realToComplexMat (Utilde p.2))ᴴ‖ =
        Real.sqrt (Fintype.card n : ℝ) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [unitary_norm_sq hm2, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [norm_sub_le (realToComplexMat (U p.1) * (realToComplexMat (U p.2))ᴴ)
      (realToComplexMat (Utilde p.1) * (realToComplexMat (Utilde p.2))ᴴ)]
  have hdV : dmDiff (fun j ↦ realToComplexMat (V j)) (fun j ↦ realToComplexMat (Vtilde j)) ≤
      2 * Real.sqrt (Fintype.card m : ℝ) := by
    rw [dmDiff_def, Finset.sup'_le_iff]; intro p _
    have hm1 : realToComplexMat (V p.1) * (realToComplexMat (V p.2))ᴴ ∈ Matrix.unitaryGroup m ℂ :=
      mul_mem (hVc p.1) (conjTranspose_mem_unitaryGroup (hVc p.2))
    have hm2 : realToComplexMat (Vtilde p.1) * (realToComplexMat (Vtilde p.2))ᴴ ∈
        Matrix.unitaryGroup m ℂ :=
      mul_mem (hVtc p.1) (conjTranspose_mem_unitaryGroup (hVtc p.2))
    have hn1 : ‖realToComplexMat (V p.1) * (realToComplexMat (V p.2))ᴴ‖ =
        Real.sqrt (Fintype.card m : ℝ) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [unitary_norm_sq hm1, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hn2 : ‖realToComplexMat (Vtilde p.1) * (realToComplexMat (Vtilde p.2))ᴴ‖ =
        Real.sqrt (Fintype.card m : ℝ) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [unitary_norm_sq hm2, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [norm_sub_le (realToComplexMat (V p.1) * (realToComplexMat (V p.2))ᴴ)
      (realToComplexMat (Vtilde p.1) * (realToComplexMat (Vtilde p.2))ᴴ)]
  have hsU : dmSkewDiff (fun j ↦ realToComplexMat (U j)) (fun j ↦ realToComplexMat (Utilde j)) ≤
      2 * (Fintype.card n : ℝ) := by
    rw [dmSkewDiff_def, Finset.sup'_le_iff]; intro p _
    have hi1 : ‖⟪realToComplexMat (U p.1), realToComplexMat (U p.2)⟫_ℂ‖ ≤ (Fintype.card n : ℝ) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have hsq : (‖realToComplexMat (U p.1)‖ * ‖realToComplexMat (U p.2)‖) ^ 2 =
          (Fintype.card n : ℝ) ^ 2 := by
        rw [mul_pow, unitary_norm_sq (hUc p.1), unitary_norm_sq (hUc p.2), sq]
      exact ((sq_eq_sq₀ (by positivity) (Nat.cast_nonneg _)).mp hsq).le
    have hi2 : ‖⟪realToComplexMat (Utilde p.1), realToComplexMat (Utilde p.2)⟫_ℂ‖ ≤
        (Fintype.card n : ℝ) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have hsq : (‖realToComplexMat (Utilde p.1)‖ * ‖realToComplexMat (Utilde p.2)‖) ^ 2 =
          (Fintype.card n : ℝ) ^ 2 := by
        rw [mul_pow, unitary_norm_sq (hUtc p.1), unitary_norm_sq (hUtc p.2), sq]
      exact ((sq_eq_sq₀ (by positivity) (Nat.cast_nonneg _)).mp hsq).le
    linarith [norm_sub_le ⟪realToComplexMat (U p.1), realToComplexMat (U p.2)⟫_ℂ
      ⟪realToComplexMat (Utilde p.1), realToComplexMat (Utilde p.2)⟫_ℂ]
  have hsV : dmSkewDiff (fun j ↦ realToComplexMat (V j)) (fun j ↦ realToComplexMat (Vtilde j)) ≤
      2 * (Fintype.card m : ℝ) := by
    rw [dmSkewDiff_def, Finset.sup'_le_iff]; intro p _
    have hi1 : ‖⟪realToComplexMat (V p.1), realToComplexMat (V p.2)⟫_ℂ‖ ≤ (Fintype.card m : ℝ) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have hsq : (‖realToComplexMat (V p.1)‖ * ‖realToComplexMat (V p.2)‖) ^ 2 =
          (Fintype.card m : ℝ) ^ 2 := by
        rw [mul_pow, unitary_norm_sq (hVc p.1), unitary_norm_sq (hVc p.2), sq]
      exact ((sq_eq_sq₀ (by positivity) (Nat.cast_nonneg _)).mp hsq).le
    have hi2 : ‖⟪realToComplexMat (Vtilde p.1), realToComplexMat (Vtilde p.2)⟫_ℂ‖ ≤
        (Fintype.card m : ℝ) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have hsq : (‖realToComplexMat (Vtilde p.1)‖ * ‖realToComplexMat (Vtilde p.2)‖) ^ 2 =
          (Fintype.card m : ℝ) ^ 2 := by
        rw [mul_pow, unitary_norm_sq (hVtc p.1), unitary_norm_sq (hVtc p.2), sq]
      exact ((sq_eq_sq₀ (by positivity) (Nat.cast_nonneg _)).mp hsq).le
    linarith [norm_sub_le ⟪realToComplexMat (V p.1), realToComplexMat (V p.2)⟫_ℂ
      ⟪realToComplexMat (Vtilde p.1), realToComplexMat (Vtilde p.2)⟫_ℂ]
  linarith

private lemma dsomKappaP_window {n m : ℕ} (hm : 1 ≤ m) {DΩ κ ν₁ ν₂ : ℝ}
    (hDΩ : 0 ≤ DΩ) (hκ : 0 < κ) (hκp : dsomKappaP n m DΩ < κ)
    (hpair : IsDSOMCubicRootPair n m DΩ κ ν₁ ν₂) :
    ∃ b ∈ Set.Ioo ν₁ ν₂,
      0 < (1 / 2 : ℝ) * (2 * (m : ℝ) * κ - DΩ) ∧
      (-2 * (m : ℝ) * κ + DΩ) + κ * (8 * (n : ℝ) + 18) * b + 20 * κ * b ^ 2 ≤
        -((1 / 2 : ℝ) * (2 * (m : ℝ) * κ - DΩ)) := by
  obtain ⟨hs_pos, _, _, _, _, _⟩ := dsomCritS_pos_and_dsomCubicG_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [dsomKappaP_def] at hκp
  dsimp only at hκp
  set s := dsomCritS n m
  set b := min (s / 2) ((m : ℝ) / (4 * ((8 * (n : ℝ) + 18) + 20 * s)))
  have hb_pos : 0 < b := lt_min (half_pos hs_pos) (by positivity)
  have hb_lt_s : b < s := (min_le_left _ _).trans_lt (half_lt_self hs_pos)
  have hκc : dsomKappaC n m DΩ < κ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hκp
  have hD_div : DΩ / (m : ℝ) < κ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hκp
  have hs_div : s * dsomKappaC n m DΩ / b < κ := (le_max_right _ _).trans_lt hκp
  obtain ⟨ν₁', ν₂', hpair', hν₁'_bd, huniq⟩ := existsUnique_dsomCubicRootPair hm hDΩ hκ hκc
  obtain ⟨rfl, rfl⟩ := huniq ν₁ ν₂ hpair
  have hν₁_lt_b : ν₁ < b := by
    refine hν₁'_bd.trans_lt ?_
    rw [div_lt_iff₀ hb_pos] at hs_div
    have hmul : s * (dsomKappaC n m DΩ / κ) * κ < κ * b := by
      calc s * (dsomKappaC n m DΩ / κ) * κ = s * dsomKappaC n m DΩ := by
            field_simp [hκ.ne']
        _ < κ * b := hs_div
    nlinarith
  have hD_lt_mκ : DΩ < (m : ℝ) * κ := by linarith [(div_lt_iff₀ hm_pos).mp hD_div]
  have hb_small : ((8 * (n : ℝ) + 18) + 20 * b) * b ≤ (m : ℝ) / 4 := by
    have hb2 : b ≤ (m : ℝ) / (4 * ((8 * (n : ℝ) + 18) + 20 * s)) := min_le_right _ _
    have hden_pos : 0 < 4 * ((8 * (n : ℝ) + 18) + 20 * s) := by positivity
    have h1 : 4 * ((8 * (n : ℝ) + 18) + 20 * b) * b ≤
        4 * ((8 * (n : ℝ) + 18) + 20 * s) * b := by
      have hbs : b ≤ s := hb_lt_s.le
      nlinarith
    have h2 : 4 * ((8 * (n : ℝ) + 18) + 20 * s) * b ≤ (m : ℝ) := by
      have := (le_div_iff₀ hden_pos).mp hb2
      linarith
    linarith
  have hp' := (isDSOMCubicRootPair_iff n m DΩ κ ν₁ ν₂).mp hpair'
  refine ⟨b, ⟨hν₁_lt_b, hb_lt_s.trans hp'.2.2.1⟩, by linarith, ?_⟩
  have hmul_κ : κ * (((8 * (n : ℝ) + 18) + 20 * b) * b) ≤ κ * ((m : ℝ) / 4) :=
    mul_le_mul_of_nonneg_left hb_small hκ.le
  nlinarith

/-- For `1 ≤ |m| ≤ |n|`, `dsomFreqDiam Ψ ≤ dsomFreqDiam Ω`, `0 < κ`, `dsomKappaP < κ`, and
`max(L(0), L̃(0)) ≤ ν₂`, the two-solution relative functional `F(t)` decays exponentially to `0`. -/
theorem repaired_theoremC_2_exp_relAgg_decay {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ ν₁ ν₂ : ℝ}
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω) (hκ : 0 < κ)
    (hκp : dsomKappaP (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) < κ)
    (hpair : IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂)
    {U Utilde : ℝ → Fin N → Matrix n n ℝ} {V Vtilde : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hUVt : IsDSOMSol Ω Ψ κ Utilde Vtilde)
    (hinit : max (dsomTotalAgg (U 0) (V 0)) (dsomTotalAgg (Utilde 0) (Vtilde 0)) ≤ ν₂) :
    ∃ C₀ ≥ 0, ∃ μ > 0,
      (∀ t ≥ 0, dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) ≤ C₀ * Real.exp (-μ * t)) ∧
      Tendsto (fun t ↦ dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)) atTop (nhds 0) := by
  have hDΩ_nn : 0 ≤ dsomFreqDiam Ω := by
    rw [dsomFreqDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  obtain ⟨b, hb_mem, hμ_pos, hrate⟩ := dsomKappaP_window hm hDΩ_nn hκ hκp hpair
  let μ := (1 / 2 : ℝ) * (2 * (Fintype.card m : ℝ) * κ - dsomFreqDiam Ω)
  obtain ⟨T₁, hT₁, hLT₁⟩ := (dsomTotalAgg_eventually_lt_of_le_nu2 hm hmn hFΨ hκ hpair hUV
    ((le_max_left _ _).trans hinit)).1 b hb_mem
  obtain ⟨T₂, hT₂, hLT₂⟩ := (dsomTotalAgg_eventually_lt_of_le_nu2 hm hmn hFΨ hκ hpair hUVt
    ((le_max_right _ _).trans hinit)).1 b hb_mem
  let Tstar := max T₁ T₂
  have hTstar_nn : 0 ≤ Tstar := hT₁.trans (le_max_left _ _)
  let F : ℝ → ℝ := fun t ↦ dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)
  have hd_ex : ∀ s ∈ Set.Ici Tstar, ∃ dF : ℝ,
      HasDerivWithinAt F dF (Set.Ici s) s ∧ dF ≤ -μ * F s := fun s hs ↦ by
    obtain ⟨dF, hdF, hle⟩ := repaired_lemmaC_1_dsomRelAgg_hasDerivWithinAt hκ.le hmn hUV hUVt
      (hTstar_nn.trans hs)
    refine ⟨dF, hdF, hle.trans ?_⟩
    have hM_le : max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ≤ b :=
      max_le (hLT₁ s ((le_max_left _ _).trans hs)).le (hLT₂ s ((le_max_right _ _).trans hs)).le
    have hM_nn : 0 ≤ max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) :=
      (dsomTotalAgg_nonneg (U s) (V s)).trans (le_max_left _ _)
    have hM_sq : max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ hM_nn hM_le 2
    have hmax_freq : max (dsomFreqDiam Ω) (dsomFreqDiam Ψ) = dsomFreqDiam Ω :=
      max_eq_left hFΨ
    have hFs_nn : 0 ≤ F s := dsomRelAgg_nonneg (U s) (Utilde s) (V s) (Vtilde s)
    rw [hmax_freq]
    have hcoef_le : (-2 * (Fintype.card m : ℝ) * κ + dsomFreqDiam Ω) +
        κ * (8 * (Fintype.card n : ℝ) + 18) *
          max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) +
        20 * κ * max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ^ 2 ≤ -μ := by
      have hc1 : κ * (8 * (Fintype.card n : ℝ) + 18) *
          max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ≤
          κ * (8 * (Fintype.card n : ℝ) + 18) * b :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have hc2 : 20 * κ *
          max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ^ 2 ≤
          20 * κ * b ^ 2 :=
        mul_le_mul_of_nonneg_left hM_sq (by positivity)
      dsimp [μ]; linarith
    calc ((-2 * (Fintype.card m : ℝ) * κ + dsomFreqDiam Ω) * F s +
          κ * (8 * (Fintype.card n : ℝ) + 18) *
            max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) * F s +
          20 * κ *
            max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ^ 2 * F s)
        = ((-2 * (Fintype.card m : ℝ) * κ + dsomFreqDiam Ω) +
            κ * (8 * (Fintype.card n : ℝ) + 18) *
              max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) +
            20 * κ *
              max (dsomTotalAgg (U s) (V s)) (dsomTotalAgg (Utilde s) (Vtilde s)) ^ 2) * F s := by
          ring
      _ ≤ -μ * F s := mul_le_mul_of_nonneg_right hcoef_le hFs_nn
  let F' : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Ici Tstar then Classical.choose (hd_ex s hs) else 0
  have hFd : ∀ s ∈ Set.Ici Tstar, HasDerivWithinAt F (F' s) (Set.Ici s) s := fun s hs ↦ by
    dsimp [F']; simp only [hs, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex s hs)).1
  have hF_le : ∀ s ∈ Set.Ici Tstar, F' s ≤ -μ * F s := fun s hs ↦ by
    dsimp [F']; simp only [hs, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex s hs)).2
  have htail : ∀ t ≥ Tstar, F t ≤ F Tstar * Real.exp (-μ * (t - Tstar)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      ((continuousOn_dsomRelAgg hUV hUVt).mono (Set.Ici_subset_Ici.mpr hTstar_nn)) hFd hF_le ht
  let Bmax : ℝ := 2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
    2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ)
  let C₀ := Bmax * Real.exp (μ * Tstar)
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀, Bmax]; positivity
  have hF_all : ∀ t ≥ 0, F t ≤ C₀ * Real.exp (-μ * t) := fun t ht ↦ by
    have hFt_max : F t ≤ Bmax := dsomRelAgg_upper_bound
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).1)
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUVt ht i).1)
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).2)
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUVt ht i).2)
    rcases le_or_gt Tstar t with hge | hlt
    · have hFT_max : F Tstar ≤ Bmax := dsomRelAgg_upper_bound
        (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV hTstar_nn i).1)
        (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUVt hTstar_nn i).1)
        (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV hTstar_nn i).2)
        (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUVt hTstar_nn i).2)
      calc F t ≤ F Tstar * Real.exp (-μ * (t - Tstar)) := htail t hge
        _ ≤ Bmax * Real.exp (-μ * (t - Tstar)) :=
            mul_le_mul_of_nonneg_right hFT_max (Real.exp_nonneg _)
        _ = C₀ * Real.exp (-μ * t) := by
            dsimp [C₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · have hexp_ge : 1 ≤ Real.exp (μ * (Tstar - t)) :=
        Real.one_le_exp (mul_nonneg hμ_pos.le (by linarith))
      calc F t ≤ Bmax * 1 := by linarith
        _ ≤ Bmax * Real.exp (μ * (Tstar - t)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by dsimp [Bmax]; positivity)
        _ = C₀ * Real.exp (-μ * t) := by
            dsimp only [C₀]; rw [mul_assoc Bmax, ← Real.exp_add]; dsimp only [μ]; congr 2; ring
  have htend_exp : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-μ * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ_pos)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₀
  exact ⟨C₀, hC₀_nn, μ, hμ_pos, hF_all,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
      (Eventually.of_forall fun t ↦ dsomRelAgg_nonneg (U t) (Utilde t) (V t) (Vtilde t))
      (Filter.eventually_atTop.mpr ⟨0, hF_all⟩)⟩

/-- Pointwise bound `‖U̇_i U_iᵀ - Ũ̇_i Ũ_iᵀ‖_F ≤ 2κ(|m| + |n|) F` (and similarly for `V`), together
with asymptotic synchronization of normalized right-invariant velocities when `dsomKappaP < κ` and
`max(L(0), L̃(0)) ≤ ν₂`. -/
theorem repaired_theoremC_2_normVel_sync {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ ν₁ ν₂ : ℝ}
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω) (hκ : 0 < κ)
    (hκp : dsomKappaP (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) < κ)
    (hpair : IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂)
    {U Utilde : ℝ → Fin N → Matrix n n ℝ} {V Vtilde : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hUVt : IsDSOMSol Ω Ψ κ Utilde Vtilde)
    (hinit : max (dsomTotalAgg (U 0) (V 0)) (dsomTotalAgg (Utilde 0) (Vtilde 0)) ≤ ν₂) :
    (∀ t ≥ 0, ∀ i : Fin N,
      ‖dsomRhsU Ω κ (U t) (V t) i * (U t i)ᵀ -
          dsomRhsU Ω κ (Utilde t) (Vtilde t) i * (Utilde t i)ᵀ‖ ≤
        2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) *
          dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) ∧
      ‖dsomRhsV Ψ κ (U t) (V t) i * (V t i)ᵀ -
          dsomRhsV Ψ κ (Utilde t) (Vtilde t) i * (Vtilde t i)ᵀ‖ ≤
        2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) *
          dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)) ∧
    ∀ i : Fin N,
      Tendsto (fun t ↦ ‖dsomRhsU Ω κ (U t) (V t) i * (U t i)ᵀ -
        dsomRhsU Ω κ (Utilde t) (Vtilde t) i * (Utilde t i)ᵀ‖) atTop (nhds 0) ∧
      Tendsto (fun t ↦ ‖dsomRhsV Ψ κ (U t) (V t) i * (V t i)ᵀ -
        dsomRhsV Ψ κ (Utilde t) (Vtilde t) i * (Vtilde t i)ᵀ‖) atTop (nhds 0) := by
  have hbd : ∀ t ≥ 0, ∀ i : Fin N,
      ‖dsomRhsU Ω κ (U t) (V t) i * (U t i)ᵀ -
          dsomRhsU Ω κ (Utilde t) (Vtilde t) i * (Utilde t i)ᵀ‖ ≤
        2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) *
          dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) ∧
      ‖dsomRhsV Ψ κ (U t) (V t) i * (V t i)ᵀ -
          dsomRhsV Ψ κ (Utilde t) (Vtilde t) i * (Vtilde t i)ᵀ‖ ≤
        2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) *
          dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) := fun t ht i ↦ by
    have hdum := isDUMSol_realToComplexMat_of_isDSOMSol hUV
    have hdumt := isDUMSol_realToComplexMat_of_isDSOMSol hUVt
    have hmem := fun j ↦ mem_unitaryGroup_of_isDUMSol hdum ht j
    have hmemt := fun j ↦ mem_unitaryGroup_of_isDUMSol hdumt ht j
    constructor
    · rw [← norm_realToComplexMat, realToComplexMat_sub, realToComplexMat_mul, realToComplexMat_mul,
        ← realToComplexMat_conjTranspose, ← realToComplexMat_conjTranspose,
        realToComplexMat_dsomRhsU, realToComplexMat_dsomRhsU, ← dmRelAgg_realToComplexMat]
      exact norm_dumRhs_mul_conjTranspose_sub_le _ hκ.le
        (fun j ↦ (hmem j).1) (fun j ↦ (hmemt j).1) (fun j ↦ (hmem j).2) i
    · rw [← norm_realToComplexMat, realToComplexMat_sub, realToComplexMat_mul, realToComplexMat_mul,
        ← realToComplexMat_conjTranspose, ← realToComplexMat_conjTranspose,
        dsomRhsV_def, dsomRhsV_def, realToComplexMat_dsomRhsU, realToComplexMat_dsomRhsU]
      refine (norm_dumRhs_mul_conjTranspose_sub_le _ hκ.le
        (fun j ↦ (hmem j).2) (fun j ↦ (hmemt j).2) (fun j ↦ (hmem j).1) i).trans_eq ?_
      rw [dmRelAgg_realToComplexMat, dsomRelAgg_def, dsomRelAgg_def]; ring
  obtain ⟨_, _, _, _, _, htendF⟩ :=
    repaired_theoremC_2_exp_relAgg_decay hm hmn hFΨ hκ hκp hpair hUV hUVt hinit
  have htend_rhs : Tendsto (fun t ↦ 2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) *
      dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)) atTop (nhds 0) := by
    simpa using htendF.const_mul (2 * κ * ((Fintype.card m : ℝ) + Fintype.card n))
  refine ⟨hbd, fun i ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht i).1⟩)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht i).2⟩)

private lemma frobeniusRealComplete {p q : Type*} [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := p) (n := q) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → ℝ))

private lemma exists_tendsto_of_exp_cauchy {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} {T K μ : ℝ} (hμ : 0 < μ)
    (hdist : ∀ ⦃s t : ℝ⦄, T ≤ s → s ≤ t → ‖f t - f s‖ ≤ K * Real.exp (-μ * s)) :
    ∃ x : E, Tendsto f atTop (nhds x) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun S : ℝ ↦ 2 * K * Real.exp (-μ * S)) atTop (nhds 0) := by
    have h1 : Tendsto (fun S : ℝ ↦ -μ * S) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * K)
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let S := max T S₁
  refine ⟨f '' Set.Ici S, Filter.image_mem_map (Filter.Ici_mem_atTop S), ?_⟩
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
  have hTS : T ≤ S := le_max_left _ _
  have hd1 : dist (f t₁) (f S) ≤ K * Real.exp (-μ * S) := by
    rw [dist_eq_norm]; exact hdist hTS ht₁
  have hd2 : dist (f S) (f t₂) ≤ K * Real.exp (-μ * S) := by
    rw [dist_comm, dist_eq_norm]; exact hdist hTS ht₂
  have hlt_ε : 2 * K * Real.exp (-μ * S) < ε := hS₁ S (le_max_right _ _)
  linarith [dist_triangle (f t₁) (f S) (f t₂)]

attribute [local instance] frobeniusRealComplete in
private lemma exists_tendsto_of_exp_rightDeriv {α : Type*} [Fintype α]
    {f f' : ℝ → Matrix α α ℝ} {K μ : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ)
    (hf : ContinuousOn f (Set.Ici 0))
    (hfd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hbd : ∀ s ∈ Set.Ici (0 : ℝ), ‖f' s‖ ≤ K * Real.exp (-μ * s)) :
    ∃ X : Matrix α α ℝ, Tendsto f atTop (nhds X) := by
  let rtc : Matrix α α ℝ →L[ℝ] Matrix α α ℂ :=
    LinearMap.mkContinuous
      { toFun := realToComplexMat
        map_add' := realToComplexMat_add
        map_smul' := realToComplexMat_real_smul }
      1 fun A ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, norm_realToComplexMat]
  have hrtc_apply : ∀ A, rtc A = realToComplexMat A := fun _ ↦ rfl
  let fe : ℝ → EuclideanSpace ℂ (α × α) := fun r ↦ toFrobEuc (rtc (f r))
  let fe' : ℝ → EuclideanSpace ℂ (α × α) := fun r ↦ toFrobEuc (rtc (f' r))
  have hfe_sub_norm : ∀ r s, ‖fe r - fe s‖ = ‖f r - f s‖ := fun r s ↦ by
    have hsub : fe r - fe s = toFrobEuc (realToComplexMat (f r - f s)) := by
      dsimp only [fe]; rw [← map_sub, hrtc_apply, hrtc_apply, realToComplexMat_sub]
    rw [hsub, norm_toFrobEuc, norm_realToComplexMat]
  have hfe'_norm : ∀ r, ‖fe' r‖ = ‖f' r‖ := fun r ↦ by
    dsimp only [fe']; rw [norm_toFrobEuc]; exact norm_realToComplexMat (f' r)
  refine exists_tendsto_of_exp_cauchy (T := 0) (K := K / μ) hμ fun s t (hs : 0 ≤ s) hst ↦ ?_
  let g : ℝ → ℝ := fun r ↦ ‖fe r - fe s‖ + (K / μ) * Real.exp (-μ * r)
  have hg_cont : ContinuousOn g (Set.Icc s t) := by
    have hsub_c : ContinuousOn (fun r ↦ f r - f s) (Set.Icc s t) :=
      (hf.mono fun r (hr : r ∈ Set.Icc s t) ↦ hs.trans hr.1).sub continuousOn_const
    have hnorm_c : ContinuousOn (fun r ↦ ‖fe r - fe s‖) (Set.Icc s t) :=
      hsub_c.norm.congr fun r _ ↦ hfe_sub_norm r s
    exact hnorm_c.add (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id)))
  have hg_deriv : ∀ r ∈ Set.Ico s t,
      HasDerivWithinAt g
        (NormedSpace.normTangentPos (fe r - fe s) (fe' r) - K * Real.exp (-μ * r))
        (Set.Ici r) r := fun r hr ↦ by
    have hdf : HasDerivWithinAt fe (fe' r) (Set.Ici r) r :=
      hasDerivWithinAt_toFrobEuc
        (rtc.hasFDerivAt.comp_hasDerivWithinAt r (hfd r (hs.trans hr.1)))
    have hd1 := ODE.hasDerivWithinAt_norm (hdf.sub_const (fe s))
    have hd2 : HasDerivAt (fun u : ℝ ↦ (K / μ) * Real.exp (-μ * u))
        (-K * Real.exp (-μ * r)) r := by
      have hexp := (Real.hasDerivAt_exp (-μ * r)).comp r ((hasDerivAt_id r).const_mul (-μ))
      refine (hexp.const_mul (K / μ)).congr_deriv ?_
      field_simp [hμ.ne']
    exact (hd1.add hd2.hasDerivWithinAt).congr_deriv (by ring)
  have hg_nonpos : ∀ r ∈ Set.Ico s t,
      NormedSpace.normTangentPos (fe r - fe s) (fe' r) - K * Real.exp (-μ * r) ≤ -0 * g r :=
    fun r hr ↦ by
      have h1 := (NormedSpace.normTangentPos_le_norm (fe r - fe s) (fe' r)).trans
        ((hfe'_norm r).trans_le (hbd r (hs.trans hr.1)))
      linarith
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hg_cont hg_deriv hg_nonpos
    ⟨hst, le_rfl⟩
  simp only [g, sub_self, norm_zero, zero_add, zero_mul, neg_zero, Real.exp_zero, mul_one,
    hfe_sub_norm] at hle
  have hpos : 0 ≤ (K / μ) * Real.exp (-μ * t) := by positivity
  linarith

private lemma dsomRhsU_mul_transpose_skew {N : ℕ} {α β : Type u}
    [Fintype α] [Fintype β] [DecidableEq α]
    {Ω : Fin N → Matrix α α ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (κ : ℝ)
    {U : Fin N → Matrix α α ℝ} (hU : ∀ j, U j * (U j)ᵀ = 1)
    (V : Fin N → Matrix β β ℝ) (j : Fin N) :
    (dsomRhsU Ω κ U V j * (U j)ᵀ)ᵀ = -(dsomRhsU Ω κ U V j * (U j)ᵀ) := by
  have hexp : dsomRhsU Ω κ U V j * (U j)ᵀ = Ω j +
      (κ * (N : ℝ)⁻¹) • ∑ k : Fin N, ⟪V j, V k⟫_ℝ • (U k * (U j)ᵀ - U j * (U k)ᵀ) := by
    rw [dsomRhsU_def, Matrix.add_mul, Matrix.mul_assoc (Ω j) (U j) (U j)ᵀ, hU j, Matrix.mul_one,
      Matrix.smul_mul, Matrix.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc (U j * (U k)ᵀ) (U j) (U j)ᵀ, hU j,
      Matrix.mul_one]
  rw [hexp, Matrix.transpose_add, hΩ j, Matrix.transpose_smul, Matrix.transpose_sum, neg_add,
    ← smul_neg, ← Finset.sum_neg_distrib]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_smul, ← smul_neg, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, neg_sub]

attribute [local instance] frobeniusRealComplete in
private lemma dsom_common_alignment_factor {N : ℕ} {α β : Type u}
    [NeZero N] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {Ω : Fin N → Matrix α α ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) {κ C₀ μ : ℝ}
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hμ : 0 < μ)
    {U Utilde : ℝ → Fin N → Matrix α α ℝ} {V Vtilde : ℝ → Fin N → Matrix β β ℝ}
    (hU_so : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, U t i ∈ Matrix.specialUnitaryGroup α ℝ)
    (hUt_so : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, Utilde t i ∈ Matrix.specialUnitaryGroup α ℝ)
    (hV_so : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, V t i ∈ Matrix.specialUnitaryGroup β ℝ)
    (hdU : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ U s i) (dsomRhsU Ω κ (U t) (V t) i) (Set.Ici 0) t)
    (hdUt : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ Utilde s i) (dsomRhsU Ω κ (Utilde t) (Vtilde t) i) (Set.Ici 0) t)
    (hF_exp : ∀ t ≥ 0, dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) ≤ C₀ * Real.exp (-μ * t)) :
    ∃ Xinf : Matrix α α ℝ, Xinf ∈ Matrix.specialUnitaryGroup α ℝ ∧
      ∀ i : Fin N,
        Tendsto (fun t ↦ (U t i)ᵀ * Utilde t i) atTop (nhds Xinf) ∧
        Tendsto (fun t ↦ ‖Utilde t i - U t i * Xinf‖) atTop (nhds 0) := by
  let W0 : ℝ → Matrix α α ℝ := fun t ↦ (U t 0)ᵀ * Utilde t 0
  let W0' : ℝ → Matrix α α ℝ := fun t ↦
    (dsomRhsU Ω κ (U t) (V t) 0)ᵀ * Utilde t 0 +
      (U t 0)ᵀ * dsomRhsU Ω κ (Utilde t) (Vtilde t) 0
  have hW0_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W0 (W0' t) (Set.Ici t) t :=
    fun t ht ↦ by
      have hd1 : HasDerivWithinAt (fun s ↦ (U s 0)ᵀ) (dsomRhsU Ω κ (U t) (V t) 0)ᵀ (Set.Ici t) t :=
        (((transposeCLM (α := α) (β := α)).hasFDerivAt.comp_hasDerivWithinAt t
          (hdU t ht 0)).mono (Set.Ici_subset_Ici.mpr ht)).congr (fun _ _ ↦ rfl) rfl
      have hd2 := (hdUt t ht 0).mono (Set.Ici_subset_Ici.mpr ht)
      exact hd1.mul hd2
  have hW0_cont : ContinuousOn W0 (Set.Ici 0) := fun t ht ↦ by
    have hd1 : HasDerivWithinAt (fun s ↦ (U s 0)ᵀ) (dsomRhsU Ω κ (U t) (V t) 0)ᵀ (Set.Ici 0) t :=
      ((transposeCLM (α := α) (β := α)).hasFDerivAt.comp_hasDerivWithinAt t
        (hdU t ht 0)).congr (fun _ _ ↦ rfl) rfl
    exact (hd1.mul (hdUt t ht 0)).continuousWithinAt
  let K := 2 * κ * ((Fintype.card β : ℝ) + Fintype.card α) * C₀
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hW0'_bd : ∀ t ∈ Set.Ici (0 : ℝ), ‖W0' t‖ ≤ K * Real.exp (-μ * t) := fun t ht ↦ by
    have hU_orth : ∀ j, U t j ∈ Matrix.unitaryGroup α ℝ := fun j ↦
      Matrix.specialUnitaryGroup_le_unitaryGroup (hU_so t ht j)
    have hUt_orth : ∀ j, Utilde t j ∈ Matrix.unitaryGroup α ℝ := fun j ↦
      Matrix.specialUnitaryGroup_le_unitaryGroup (hUt_so t ht j)
    have hUt_tr_orth : (Utilde t 0)ᵀ ∈ Matrix.unitaryGroup α ℝ :=
      transpose_mem_unitaryGroup (hUt_orth 0)
    have hnorm_eq : ‖W0' t‖ = ‖U t 0 * W0' t * (Utilde t 0)ᵀ‖ := by
      rw [Matrix.frobenius_norm_mul_unitary _ ⟨(Utilde t 0)ᵀ, hUt_tr_orth⟩,
        Matrix.frobenius_norm_unitary_mul ⟨U t 0, hU_orth 0⟩]
    have hU_mul : ∀ j, U t j * (U t j)ᵀ = 1 := fun j ↦ by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU_orth j)
    have hUt_mul : Utilde t 0 * (Utilde t 0)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hUt_orth 0)
    have hid : U t 0 * W0' t * (Utilde t 0)ᵀ =
        dsomRhsU Ω κ (Utilde t) (Vtilde t) 0 * (Utilde t 0)ᵀ -
          dsomRhsU Ω κ (U t) (V t) 0 * (U t 0)ᵀ := by
      dsimp [W0']
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      rw [hUt_mul, Matrix.mul_one, ← Matrix.mul_assoc (U t 0) (U t 0)ᵀ, hU_mul 0, Matrix.one_mul]
      have htr_skew : U t 0 * (dsomRhsU Ω κ (U t) (V t) 0)ᵀ =
          -(dsomRhsU Ω κ (U t) (V t) 0 * (U t 0)ᵀ) := by
        calc U t 0 * (dsomRhsU Ω κ (U t) (V t) 0)ᵀ
            = (dsomRhsU Ω κ (U t) (V t) 0 * (U t 0)ᵀ)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = -(dsomRhsU Ω κ (U t) (V t) 0 * (U t 0)ᵀ) :=
              dsomRhsU_mul_transpose_skew hΩ κ hU_mul (V t) 0
      rw [htr_skew]; abel
    rw [hnorm_eq, hid, norm_sub_rev]
    have hUc : ∀ j, realToComplexMat (U t j) ∈ Matrix.unitaryGroup α ℂ := fun j ↦
      (realToComplexMat_mem_unitaryGroup_iff _).mpr (hU_orth j)
    have hUtc : ∀ j, realToComplexMat (Utilde t j) ∈ Matrix.unitaryGroup α ℂ := fun j ↦
      (realToComplexMat_mem_unitaryGroup_iff _).mpr (hUt_orth j)
    have hVc : ∀ j, realToComplexMat (V t j) ∈ Matrix.unitaryGroup β ℂ := fun j ↦
      (realToComplexMat_mem_unitaryGroup_iff _).mpr
        (Matrix.specialUnitaryGroup_le_unitaryGroup (hV_so t ht j))
    have hvel : ‖dsomRhsU Ω κ (U t) (V t) 0 * (U t 0)ᵀ -
          dsomRhsU Ω κ (Utilde t) (Vtilde t) 0 * (Utilde t 0)ᵀ‖ ≤
        2 * κ * ((Fintype.card β : ℝ) + Fintype.card α) *
          dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) := by
      rw [← norm_realToComplexMat, realToComplexMat_sub, realToComplexMat_mul, realToComplexMat_mul,
        ← realToComplexMat_conjTranspose, ← realToComplexMat_conjTranspose,
        realToComplexMat_dsomRhsU, realToComplexMat_dsomRhsU, ← dmRelAgg_realToComplexMat]
      exact norm_dumRhs_mul_conjTranspose_sub_le _ hκ.le hUc hUtc hVc 0
    calc _ ≤ 2 * κ * ((Fintype.card β : ℝ) + Fintype.card α) *
          dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t) := hvel
      _ ≤ 2 * κ * ((Fintype.card β : ℝ) + Fintype.card α) * (C₀ * Real.exp (-μ * t)) :=
          mul_le_mul_of_nonneg_left (hF_exp t ht) (by positivity)
      _ = K * Real.exp (-μ * t) := by dsimp [K]; ring
  obtain ⟨Xinf, hW0_tend⟩ := exists_tendsto_of_exp_rightDeriv hK_nn hμ hW0_cont hW0_deriv hW0'_bd
  have hW0_so : ∀ᶠ t in atTop, W0 t ∈ (Matrix.specialUnitaryGroup α ℝ : Set (Matrix α α ℝ)) :=
    Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
      have h1 : (U t 0)ᵀ ∈ Matrix.specialUnitaryGroup α ℝ := by
        have hso := hU_so t ht 0
        rw [Matrix.mem_specialUnitaryGroup_iff] at hso ⊢
        exact ⟨transpose_mem_unitaryGroup hso.1, by rw [Matrix.det_transpose, hso.2]⟩
      exact mul_mem h1 (hUt_so t ht 0)⟩
  have hXinf_so : Xinf ∈ Matrix.specialUnitaryGroup α ℝ :=
    TauCeti.Matrix.isClosed_specialUnitaryGroup.mem_of_tendsto hW0_tend hW0_so
  have htend_F0 : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-μ * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₀
  refine ⟨Xinf, hXinf_so, fun i ↦ ?_⟩
  have hWi_diff : ∀ t ≥ 0, ‖(U t i)ᵀ * Utilde t i - W0 t‖ ≤ C₀ * Real.exp (-μ * t) := fun t ht ↦ by
    have hUi_orth : U t i ∈ Matrix.unitaryGroup α ℝ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup (hU_so t ht i)
    have hUt0_orth : Utilde t 0 ∈ Matrix.unitaryGroup α ℝ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup (hUt_so t ht 0)
    have hUi_mul : U t i * (U t i)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUi_orth
    have hU0_mul : U t 0 * (U t 0)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
        (Matrix.specialUnitaryGroup_le_unitaryGroup (hU_so t ht 0))
    have hUt0_mul : (Utilde t 0)ᵀ * Utilde t 0 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUt0_orth
    have hid : U t i * ((U t i)ᵀ * Utilde t i - W0 t) =
        (Utilde t i * (Utilde t 0)ᵀ - U t i * (U t 0)ᵀ) * Utilde t 0 := by
      dsimp [W0]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (U t i) (U t i)ᵀ, hUi_mul, Matrix.one_mul,
        Matrix.sub_mul, Matrix.mul_assoc (Utilde t i) (Utilde t 0)ᵀ (Utilde t 0), hUt0_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.frobenius_norm_unitary_mul ⟨U t i, hUi_orth⟩, hid,
      Matrix.frobenius_norm_mul_unitary _ ⟨Utilde t 0, hUt0_orth⟩, norm_sub_rev]
    have hd_le : ‖U t i * (U t 0)ᵀ - Utilde t i * (Utilde t 0)ᵀ‖ ≤ dsomDiff (U t) (Utilde t) := by
      rw [dsomDiff_def]
      exact Finset.le_sup'
        (fun q : Fin N × Fin N ↦ ‖U t q.1 * (U t q.2)ᵀ - Utilde t q.1 * (Utilde t q.2)ᵀ‖)
        (Finset.mem_univ (i, 0))
    have hd2 : 0 ≤ dsomDiff (V t) (Vtilde t) := by
      rw [dsomDiff_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
    have hs1 : 0 ≤ dsomSkewDiff (U t) (Utilde t) := by
      rw [dsomSkewDiff_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
    have hs2 : 0 ≤ dsomSkewDiff (V t) (Vtilde t) := by
      rw [dsomSkewDiff_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
    have hF_bd := hF_exp t ht
    rw [dsomRelAgg_def] at hF_bd
    linarith
  have hWi_sub_tend : Tendsto (fun t ↦ (U t i)ᵀ * Utilde t i - W0 t) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_F0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨0, hWi_diff⟩))
  have hWi_tend : Tendsto (fun t ↦ (U t i)ᵀ * Utilde t i) atTop (nhds Xinf) := by
    simpa using hWi_sub_tend.add hW0_tend
  refine ⟨hWi_tend, ?_⟩
  have hnorm_tend : Tendsto (fun t ↦ ‖(U t i)ᵀ * Utilde t i - Xinf‖) atTop (nhds 0) := by
    simpa using (hWi_tend.sub_const Xinf).norm
  refine hnorm_tend.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  have hUi_orth : U t i ∈ Matrix.unitaryGroup α ℝ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (hU_so t ht i)
  have hUi_mul : U t i * (U t i)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUi_orth
  rw [← Matrix.frobenius_norm_unitary_mul ⟨U t i, hUi_orth⟩
    ((U t i)ᵀ * Utilde t i - Xinf), Matrix.mul_sub,
    ← Matrix.mul_assoc (U t i) (U t i)ᵀ (Utilde t i), hUi_mul, Matrix.one_mul]

/-- Existence of common special-orthogonal alignment matrices `X_∞ ∈ SO(n)` and `Y_∞ ∈ SO(m)` such
that `U_i(t)ᵀ Ũ_i(t) → X_∞`, `‖Ũ_i(t) - U_i(t) X_∞‖_F → 0`, `V_i(t)ᵀ Ṽ_i(t) → Y_∞`, and
`‖Ṽ_i(t) - V_i(t) Y_∞‖_F → 0` for all `i` when `dsomKappaP < κ` and `max(L(0), L̃(0)) ≤ ν₂`. -/
theorem repaired_theoremC_2_common_alignment {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ ν₁ ν₂ : ℝ}
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω) (hκ : 0 < κ)
    (hκp : dsomKappaP (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) < κ)
    (hpair : IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂)
    {U Utilde : ℝ → Fin N → Matrix n n ℝ} {V Vtilde : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) (hUVt : IsDSOMSol Ω Ψ κ Utilde Vtilde)
    (hinit : max (dsomTotalAgg (U 0) (V 0)) (dsomTotalAgg (Utilde 0) (Vtilde 0)) ≤ ν₂) :
    ∃ (Xinf : Matrix n n ℝ) (Yinf : Matrix m m ℝ),
      Xinf ∈ Matrix.specialUnitaryGroup n ℝ ∧
      Yinf ∈ Matrix.specialUnitaryGroup m ℝ ∧
      ∀ i : Fin N,
        Tendsto (fun t ↦ (U t i)ᵀ * Utilde t i) atTop (nhds Xinf) ∧
        Tendsto (fun t ↦ ‖Utilde t i - U t i * Xinf‖) atTop (nhds 0) ∧
        Tendsto (fun t ↦ (V t i)ᵀ * Vtilde t i) atTop (nhds Yinf) ∧
        Tendsto (fun t ↦ ‖Vtilde t i - V t i * Yinf‖) atTop (nhds 0) := by
  obtain ⟨hΩ, hΨ, _, _, hdUV⟩ := (isDSOMSol_iff Ω Ψ κ U V).mp hUV
  obtain ⟨_, _, _, _, hdUVt⟩ := (isDSOMSol_iff Ω Ψ κ Utilde Vtilde).mp hUVt
  obtain ⟨C₀, hC₀, μ, hμ, hF_exp, _⟩ :=
    repaired_theoremC_2_exp_relAgg_decay hm hmn hFΨ hκ hκp hpair hUV hUVt hinit
  obtain ⟨Xinf, hX_so, hX⟩ := dsom_common_alignment_factor hΩ hκ hC₀ hμ
    (fun t ht i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).1)
    (fun t ht i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUVt ht i).1)
    (fun t ht i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).2)
    (fun t ht i ↦ hasDerivWithinAt_pi.mp (hdUV t ht).1 i)
    (fun t ht i ↦ hasDerivWithinAt_pi.mp (hdUVt t ht).1 i) hF_exp
  have hF_swap : ∀ t ≥ 0, dsomRelAgg (V t) (Vtilde t) (U t) (Utilde t) ≤ C₀ * Real.exp (-μ * t) :=
    fun t ht ↦ by
      refine (hF_exp t ht).trans_eq' ?_
      rw [dsomRelAgg_def, dsomRelAgg_def]; ring
  obtain ⟨Yinf, hY_so, hY⟩ := dsom_common_alignment_factor hΨ hκ hC₀ hμ
    (fun t ht i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).2)
    (fun t ht i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUVt ht i).2)
    (fun t ht i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).1)
    (fun t ht i ↦ (hasDerivWithinAt_pi.mp (hdUV t ht).2 i).congr_deriv (dsomRhsV_def _ _ _ _ _))
    (fun t ht i ↦ (hasDerivWithinAt_pi.mp (hdUVt t ht).2 i).congr_deriv (dsomRhsV_def _ _ _ _ _))
    hF_swap
  exact ⟨Xinf, Yinf, hX_so, hY_so, fun i ↦ ⟨(hX i).1, (hX i).2, (hY i).1, (hY i).2⟩⟩

private lemma isDSOMSol_shift {N : ℕ} {n m : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsDSOMSol Ω Ψ κ (fun t ↦ U (t + τ)) (fun t ↦ V (t + τ)) := by
  obtain ⟨hΩ, hΨ, _, _, hdUV⟩ := (isDSOMSol_iff Ω Ψ κ U V).mp hUV
  rw [isDSOMSol_iff]
  refine ⟨hΩ, hΨ,
    fun j ↦ by rw [zero_add]; exact (mem_specialUnitaryGroup_of_isDSOMSol hUV hτ j).1,
    fun j ↦ by rw [zero_add]; exact (mem_specialUnitaryGroup_of_isDSOMSol hUV hτ j).2,
    fun t ht ↦ ?_⟩
  have htτ : t + τ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (add_nonneg ht hτ)
  have hshift : HasDerivWithinAt (fun s : ℝ ↦ s + τ) 1 (Set.Ici 0) t := by
    simpa using ((hasDerivAt_id t).add_const τ).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s + τ) (Set.Ici 0) (Set.Ici 0) :=
    fun s hs ↦ Set.mem_Ici.mpr (add_nonneg hs hτ)
  have hdU := (hdUV (t + τ) htτ).1.scomp t hshift hmaps
  have hdV := (hdUV (t + τ) htτ).2.scomp t hshift hmaps
  exact ⟨hdU.congr_deriv (one_smul ℝ _), hdV.congr_deriv (one_smul ℝ _)⟩

attribute [local instance] frobeniusRealComplete in
/-- Emergence of asymptotic phase-locking (`TendsToDSOMPhaseLockedState U V`, with pairwise limit
matrices in `SO(n)` and `SO(m)`) along any heterogeneous double-sphere special-orthogonal trajectory
satisfying `1 ≤ |m| ≤ |n|`, `dsomFreqDiam Ψ ≤ dsomFreqDiam Ω`, `0 < κ`, `dsomKappaP < κ`, and
`L(0) ≤ ν₂`. -/
theorem repaired_theoremC_2_phase_locking {N : ℕ} {n m : Type u}
    [NeZero N] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Fin N → Matrix n n ℝ} {Ψ : Fin N → Matrix m m ℝ} {κ ν₁ ν₂ : ℝ}
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hFΨ : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω) (hκ : 0 < κ)
    (hκp : dsomKappaP (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) < κ)
    (hpair : IsDSOMCubicRootPair (Fintype.card n) (Fintype.card m) (dsomFreqDiam Ω) κ ν₁ ν₂)
    {U : ℝ → Fin N → Matrix n n ℝ} {V : ℝ → Fin N → Matrix m m ℝ}
    (hUV : IsDSOMSol Ω Ψ κ U V)
    (hinit : dsomTotalAgg (U 0) (V 0) ≤ ν₂) :
    TendsToDSOMPhaseLockedState U V ∧
      ∀ i j : Fin N,
        (∃ Uinf ∈ Matrix.specialUnitaryGroup n ℝ,
          Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (nhds Uinf)) ∧
        (∃ Vinf ∈ Matrix.specialUnitaryGroup m ℝ,
          Tendsto (fun t ↦ V t i * (V t j)ᵀ) atTop (nhds Vinf)) := by
  have hDΩ_nn : 0 ≤ dsomFreqDiam Ω := by
    rw [dsomFreqDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  obtain ⟨b, hb_mem, hμ_pos, hrate⟩ := dsomKappaP_window hm hDΩ_nn hκ hκp hpair
  let μ := (1 / 2 : ℝ) * (2 * (Fintype.card m : ℝ) * κ - dsomFreqDiam Ω)
  obtain ⟨T₁, hT₁, hLT₁⟩ := (dsomTotalAgg_eventually_lt_of_le_nu2 hm hmn hFΨ hκ hpair hUV
    hinit).1 b hb_mem
  let Bmax : ℝ := 2 * Real.sqrt (Fintype.card n : ℝ) + 2 * Real.sqrt (Fintype.card m : ℝ) +
    2 * (Fintype.card n : ℝ) + 2 * (Fintype.card m : ℝ)
  let K := Bmax * Real.exp (μ * T₁)
  have hshift_decay : ∀ ⦃s t : ℝ⦄, T₁ ≤ s → s ≤ t →
      dsomRelAgg (U s) (U t) (V s) (V t) ≤ K * Real.exp (-μ * s) := by
    intro s t hs hst
    let τ := t - s
    have hτ : 0 ≤ τ := sub_nonneg.mpr hst
    have hUVτ := isDSOMSol_shift hUV hτ
    let Fτ : ℝ → ℝ := fun r ↦ dsomRelAgg (U r) (U (r + τ)) (V r) (V (r + τ))
    have hd_ex : ∀ r ∈ Set.Ici T₁, ∃ dF : ℝ,
        HasDerivWithinAt Fτ dF (Set.Ici r) r ∧ dF ≤ -μ * Fτ r := fun r hr ↦ by
      obtain ⟨dF, hdF, hle⟩ := repaired_lemmaC_1_dsomRelAgg_hasDerivWithinAt hκ.le hmn hUV hUVτ
        (hT₁.trans hr)
      refine ⟨dF, hdF, hle.trans ?_⟩
      have hrτ : T₁ ≤ r + τ := by have : T₁ ≤ r := hr; linarith
      have hM_le : max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) ≤ b :=
        max_le (hLT₁ r hr).le (hLT₁ (r + τ) hrτ).le
      have hM_nn : 0 ≤ max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) :=
        (dsomTotalAgg_nonneg (U r) (V r)).trans (le_max_left _ _)
      have hM_sq := pow_le_pow_left₀ hM_nn hM_le 2
      have hmax_freq : max (dsomFreqDiam Ω) (dsomFreqDiam Ψ) = dsomFreqDiam Ω :=
        max_eq_left hFΨ
      have hFr_nn : 0 ≤ Fτ r := dsomRelAgg_nonneg (U r) (U (r + τ)) (V r) (V (r + τ))
      rw [hmax_freq]
      have hc1 : κ * (8 * (Fintype.card n : ℝ) + 18) *
          max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) ≤
          κ * (8 * (Fintype.card n : ℝ) + 18) * b :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have hc2 : 20 * κ *
          max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) ^ 2 ≤
          20 * κ * b ^ 2 :=
        mul_le_mul_of_nonneg_left hM_sq (by positivity)
      have hcoef : (-2 * (Fintype.card m : ℝ) * κ + dsomFreqDiam Ω) +
          κ * (8 * (Fintype.card n : ℝ) + 18) *
            max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) +
          20 * κ *
            max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) ^ 2 ≤ -μ := by
        dsimp [μ]; linarith
      calc ((-2 * (Fintype.card m : ℝ) * κ + dsomFreqDiam Ω) * Fτ r +
            κ * (8 * (Fintype.card n : ℝ) + 18) *
              max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) * Fτ r +
            20 * κ *
              max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) ^ 2 * Fτ r)
          = ((-2 * (Fintype.card m : ℝ) * κ + dsomFreqDiam Ω) +
              κ * (8 * (Fintype.card n : ℝ) + 18) *
                max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) +
              20 * κ *
                max (dsomTotalAgg (U r) (V r)) (dsomTotalAgg (U (r + τ)) (V (r + τ))) ^ 2) *
              Fτ r := by ring
        _ ≤ -μ * Fτ r := mul_le_mul_of_nonneg_right hcoef hFr_nn
    let Fτ' : ℝ → ℝ := fun r ↦
      if hr : r ∈ Set.Ici T₁ then Classical.choose (hd_ex r hr) else 0
    have hFd : ∀ r ∈ Set.Ici T₁, HasDerivWithinAt Fτ (Fτ' r) (Set.Ici r) r := fun r hr ↦ by
      dsimp [Fτ']; simp only [hr, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex r hr)).1
    have hFle : ∀ r ∈ Set.Ici T₁, Fτ' r ≤ -μ * Fτ r := fun r hr ↦ by
      dsimp [Fτ']; simp only [hr, ↓reduceDIte]; exact (Classical.choose_spec (hd_ex r hr)).2
    have hFs := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      ((continuousOn_dsomRelAgg hUV hUVτ).mono (Set.Ici_subset_Ici.mpr hT₁)) hFd hFle hs
    have hFT₁_max : Fτ T₁ ≤ Bmax := dsomRelAgg_upper_bound
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV hT₁ i).1)
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV (add_nonneg hT₁ hτ) i).1)
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV hT₁ i).2)
      (fun i ↦ (mem_specialUnitaryGroup_of_isDSOMSol hUV (add_nonneg hT₁ hτ) i).2)
    have hsτ : s + τ = t := add_sub_cancel s t
    change dsomRelAgg (U s) (U (s + τ)) (V s) (V (s + τ)) ≤ Fτ T₁ * Real.exp (-μ * (s - T₁)) at hFs
    rw [hsτ] at hFs
    calc dsomRelAgg (U s) (U t) (V s) (V t)
        ≤ Fτ T₁ * Real.exp (-μ * (s - T₁)) := hFs
      _ ≤ Bmax * Real.exp (-μ * (s - T₁)) :=
          mul_le_mul_of_nonneg_right hFT₁_max (Real.exp_nonneg _)
      _ = K * Real.exp (-μ * s) := by
          dsimp [K]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hall : ∀ i j : Fin N,
      (∃ Uinf ∈ Matrix.specialUnitaryGroup n ℝ,
        Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (nhds Uinf)) ∧
      (∃ Vinf ∈ Matrix.specialUnitaryGroup m ℝ,
        Tendsto (fun t ↦ V t i * (V t j)ᵀ) atTop (nhds Vinf)) := fun i j ↦ by
    constructor
    · obtain ⟨Uinf, hU_tend⟩ :=
          exists_tendsto_of_exp_cauchy (f := fun t ↦ U t i * (U t j)ᵀ) (T := T₁) (K := K) hμ_pos
            fun s t hs hst ↦ by
        rw [norm_sub_rev]
        have hdU : ‖U s i * (U s j)ᵀ - U t i * (U t j)ᵀ‖ ≤ dsomDiff (U s) (U t) := by
          rw [dsomDiff_def]
          exact Finset.le_sup'
            (fun q : Fin N × Fin N ↦ ‖U s q.1 * (U s q.2)ᵀ - U t q.1 * (U t q.2)ᵀ‖)
            (Finset.mem_univ (i, j))
        have hdV : 0 ≤ dsomDiff (V s) (V t) := by
          rw [dsomDiff_def]
          exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
        have hsU : 0 ≤ dsomSkewDiff (U s) (U t) := by
          rw [dsomSkewDiff_def]
          exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
        have hsV : 0 ≤ dsomSkewDiff (V s) (V t) := by
          rw [dsomSkewDiff_def]
          exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
        have hrel := hshift_decay hs hst
        rw [dsomRelAgg_def] at hrel; linarith
      have hso : ∀ᶠ t in atTop,
          U t i * (U t j)ᵀ ∈ (Matrix.specialUnitaryGroup n ℝ : Set (Matrix n n ℝ)) :=
        Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
          have hi_so := (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).1
          have hj_so := (mem_specialUnitaryGroup_of_isDSOMSol hUV ht j).1
          have hj_tr : (U t j)ᵀ ∈ Matrix.specialUnitaryGroup n ℝ := by
            rw [Matrix.mem_specialUnitaryGroup_iff] at hj_so ⊢
            exact ⟨transpose_mem_unitaryGroup hj_so.1, by rw [Matrix.det_transpose, hj_so.2]⟩
          exact mul_mem hi_so hj_tr⟩
      exact ⟨Uinf, TauCeti.Matrix.isClosed_specialUnitaryGroup.mem_of_tendsto hU_tend hso, hU_tend⟩
    · obtain ⟨Vinf, hV_tend⟩ :=
          exists_tendsto_of_exp_cauchy (f := fun t ↦ V t i * (V t j)ᵀ) (T := T₁) (K := K) hμ_pos
            fun s t hs hst ↦ by
        rw [norm_sub_rev]
        have hdV : ‖V s i * (V s j)ᵀ - V t i * (V t j)ᵀ‖ ≤ dsomDiff (V s) (V t) := by
          rw [dsomDiff_def]
          exact Finset.le_sup'
            (fun q : Fin N × Fin N ↦ ‖V s q.1 * (V s q.2)ᵀ - V t q.1 * (V t q.2)ᵀ‖)
            (Finset.mem_univ (i, j))
        have hdU : 0 ≤ dsomDiff (U s) (U t) := by
          rw [dsomDiff_def]
          exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
        have hsU : 0 ≤ dsomSkewDiff (U s) (U t) := by
          rw [dsomSkewDiff_def]
          exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
        have hsV : 0 ≤ dsomSkewDiff (V s) (V t) := by
          rw [dsomSkewDiff_def]
          exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (abs_nonneg _)
        have hrel := hshift_decay hs hst
        rw [dsomRelAgg_def] at hrel; linarith
      have hso : ∀ᶠ t in atTop,
          V t i * (V t j)ᵀ ∈ (Matrix.specialUnitaryGroup m ℝ : Set (Matrix m m ℝ)) :=
        Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
          have hi_so := (mem_specialUnitaryGroup_of_isDSOMSol hUV ht i).2
          have hj_so := (mem_specialUnitaryGroup_of_isDSOMSol hUV ht j).2
          have hj_tr : (V t j)ᵀ ∈ Matrix.specialUnitaryGroup m ℝ := by
            rw [Matrix.mem_specialUnitaryGroup_iff] at hj_so ⊢
            exact ⟨transpose_mem_unitaryGroup hj_so.1, by rw [Matrix.det_transpose, hj_so.2]⟩
          exact mul_mem hi_so hj_tr⟩
      exact ⟨Vinf, TauCeti.Matrix.isClosed_specialUnitaryGroup.mem_of_tendsto hV_tend hso, hV_tend⟩
  refine ⟨?_, hall⟩
  rw [tendsToDSOMPhaseLockedState_iff]
  intro i j
  obtain ⟨⟨Uinf, _, hU⟩, ⟨Vinf, _, hV⟩⟩ := hall i j
  exact ⟨⟨Uinf, hU⟩, ⟨Vinf, hV⟩⟩

/-! ### 2. Concrete Heterogeneous `SO(3) × SO(2)` Phase-Locking Witness -/

private noncomputable def heteroRot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else if i = 1 ∧ j = 1 then Real.cos θ
    else if i = 2 ∧ j = 2 then 1
    else 0

private lemma heteroRot3_mem_so3 (θ : ℝ) :
    heteroRot3 θ ∈ Matrix.specialUnitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heteroRot3, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ
  · simp only [heteroRot3, Matrix.det_fin_three, Matrix.of_apply]
    norm_num
    linear_combination Real.cos_sq_add_sin_sq θ

/-- Concrete non-zero-frequency heterogeneous `SO(3) × SO(2)` witness with `0 < D_F(Ψ) ≤ D_F(Ω)`
and `U 0 ≠ Ũ 0`, exhibiting exponential relative synchronization and asymptotic phase-locking. -/
theorem dsom_hetero_so3_so2_witness :
    ∃ (Ω : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (κ ν₁ ν₂ : ℝ) (U Utilde : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (V Vtilde : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      0 < dsomFreqDiam Ψ ∧ dsomFreqDiam Ψ ≤ dsomFreqDiam Ω ∧
      dsomKappaC 3 2 (dsomFreqDiam Ω) < dsomKappaP 3 2 (dsomFreqDiam Ω) ∧
      dsomKappaP 3 2 (dsomFreqDiam Ω) < κ ∧ 0 < κ ∧
      IsDSOMCubicRootPair 3 2 (dsomFreqDiam Ω) κ ν₁ ν₂ ∧
      IsDSOMSol Ω Ψ κ U V ∧ IsDSOMSol Ω Ψ κ Utilde Vtilde ∧
      U 0 ≠ Utilde 0 ∧
      max (dsomTotalAgg (U 0) (V 0)) (dsomTotalAgg (Utilde 0) (Vtilde 0)) < ν₂ ∧
      Tendsto (fun t ↦ dsomRelAgg (U t) (Utilde t) (V t) (Vtilde t)) atTop (nhds 0) ∧
      TendsToDSOMPhaseLockedState U V := by
  let Ω₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let Ψ₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then -(1 / 2) else if i = 1 ∧ j = 0 then (1 / 2) else 0
  let Ω : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![0, Ω₁]
  let Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, Ψ₁]
  have hΩ : ∀ j, (Ω j)ᵀ = -Ω j := fun j ↦ by
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Ω, Ω₁]
  have hΨ : ∀ j, (Ψ j)ᵀ = -Ψ j := fun j ↦ by
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Ψ, Ψ₁]
  have hnorm_Ω₁ : ‖Ω₁‖ ^ 2 = 2 := by
    rw [← norm_realToComplexMat, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [Ω₁, Fin.sum_univ_three, Complex.normSq_ofReal]; norm_num
  have hnorm_Ψ₁ : ‖Ψ₁‖ ^ 2 = 1 / 2 := by
    rw [← norm_realToComplexMat, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [Ψ₁, Fin.sum_univ_two, Complex.normSq_ofReal]; norm_num
  have hDΨ_pos : 0 < dsomFreqDiam Ψ := by
    have hΨ_pos : 0 < ‖Ψ₁‖ := by nlinarith [norm_nonneg Ψ₁]
    have hle : ‖Ψ 1 - Ψ 0‖ ≤ dsomFreqDiam Ψ := by
      rw [dsomFreqDiam_def]
      exact Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖Ψ q.1 - Ψ q.2‖) (Finset.mem_univ (1, 0))
    dsimp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    rw [sub_zero] at hle
    exact hΨ_pos.trans_le hle
  have hDΨ_le : dsomFreqDiam Ψ ≤ dsomFreqDiam Ω := by
    have hle_Ω : ‖Ω₁‖ ≤ dsomFreqDiam Ω := by
      have h := Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖Ω q.1 - Ω q.2‖) (Finset.mem_univ (1, 0))
      rw [← dsomFreqDiam_def] at h; simpa [Ω] using h
    have hΨ_eq : dsomFreqDiam Ψ ≤ ‖Ψ₁‖ := by
      rw [dsomFreqDiam_def, Finset.sup'_le_iff]; rintro ⟨a, b⟩ _
      fin_cases a <;> fin_cases b <;> simp [Ψ]
    have hlt_sq : ‖Ψ₁‖ ^ 2 ≤ ‖Ω₁‖ ^ 2 := by linarith
    have hΨ_le_Ω : ‖Ψ₁‖ ≤ ‖Ω₁‖ := by
      nlinarith [norm_nonneg Ψ₁, norm_nonneg Ω₁]
    exact hΨ_eq.trans (hΨ_le_Ω.trans hle_Ω)
  have hDΩ_pos : 0 < dsomFreqDiam Ω := hDΨ_pos.trans_le hDΨ_le
  have hκc_lt_p : dsomKappaC 3 2 (dsomFreqDiam Ω) < dsomKappaP 3 2 (dsomFreqDiam Ω) :=
    dsomKappaC_lt_dsomKappaP_of_pos (by norm_num) hDΩ_pos
  have hκc_pos : 0 < dsomKappaC 3 2 (dsomFreqDiam Ω) := by
    have hg_pos := (dsomCritS_pos_and_dsomCubicG_pos (n := 3) (m := 2) (by norm_num)).2.1
    rw [dsomKappaC_def]; positivity
  let κ := dsomKappaP 3 2 (dsomFreqDiam Ω) + 1
  have hκp_lt : dsomKappaP 3 2 (dsomFreqDiam Ω) < κ := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := (hκc_pos.trans hκc_lt_p).trans hκp_lt
  obtain ⟨ν₁, ν₂, hpair, _, _⟩ := existsUnique_dsomCubicRootPair (n := 3) (m := 2) (by norm_num)
    hDΩ_pos.le hκ_pos (hκc_lt_p.trans hκp_lt)
  have hν₂_pos : 0 < ν₂ :=
    (dsomCritS_pos_and_dsomCubicG_pos (n := 3) (m := 2) (by norm_num)).1.trans
      ((isDSOMCubicRootPair_iff 3 2 (dsomFreqDiam Ω) κ ν₁ ν₂).mp hpair).2.2.1
  let Uinit : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun θ ↦ ![1, heteroRot3 θ]
  let Vinit : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
  have hcont_rot : Continuous heteroRot3 := by
    apply continuous_matrix; intro i j
    dsimp only [heteroRot3, Matrix.of_apply]; split_ifs <;> fun_prop
  have hcU : Continuous Uinit := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · simpa [Uinit] using continuous_const
    · simpa [Uinit] using hcont_rot
  have hcL : Continuous (fun θ : ℝ ↦ dsomTotalAgg (Uinit θ) Vinit) := by
    have hcDU : Continuous (fun θ : ℝ ↦ dsomDiam (Uinit θ)) := by
      simp only [dsomDiam_def]
      exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
        (((continuous_apply p.1).comp hcU).sub ((continuous_apply p.2).comp hcU)).norm
    have hcSU : Continuous (fun θ : ℝ ↦ dsomSkew (Uinit θ)) := by
      simp only [dsomSkew_def]
      exact Continuous.finset_sup'_apply _ fun (p : Fin 2 × Fin 2) _ ↦
        (continuous_const.sub
          (((continuous_apply p.1).comp hcU).inner ((continuous_apply p.2).comp hcU))).abs
    simp only [dsomTotalAgg_def]
    exact (((hcDU.add continuous_const).add hcSU).add continuous_const)
  have hrot0 : heteroRot3 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [heteroRot3]
  have htr3 : ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), 1⟫_ℝ = 3 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_three]; norm_num
  have htr2 : ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), 1⟫_ℝ = 2 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_two]; norm_num
  have hL0 : dsomTotalAgg (Uinit 0) Vinit = 0 := by
    have hU0 : Uinit 0 = fun _ ↦ 1 := by ext j i k; fin_cases j <;> simp [Uinit, hrot0]
    have hV0 : Vinit = fun _ ↦ 1 := by ext j i k; fin_cases j <;> simp [Vinit]
    rw [hU0, hV0, dsomTotalAgg_def, dsomDiam_def, dsomDiam_def, dsomSkew_def, dsomSkew_def]
    simp only [sub_self, norm_zero, Finset.sup'_const, htr3, htr2, Fintype.card_fin,
      Nat.cast_ofNat, abs_zero, add_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcL.continuousAt ν₂ hν₂_pos
  let θ := min (δ / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hδ) one_pos
  have hθ_lt_pi : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hθ_lt_ν : dsomTotalAgg (Uinit θ) Vinit < ν₂ := by
    have hd : dist θ 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hθ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hb := hball hd
    rw [hL0, Real.dist_0_eq_abs] at hb
    exact (le_abs_self _).trans_lt hb
  obtain ⟨U, V, hU_init, hV_init, hUV, _, _, _⟩ := existsUnique_isDSOMSol hΩ hΨ κ
    (U₀ := Uinit 0)
    (fun j ↦ by
      fin_cases j
      · simp [Uinit]
      · simpa [Uinit] using heteroRot3_mem_so3 0)
    (V₀ := Vinit)
    (fun j ↦ by fin_cases j <;> simp [Vinit])
  obtain ⟨Utilde, Vtilde, hUt_init, hVt_init, hUVt, _, _, _⟩ := existsUnique_isDSOMSol hΩ hΨ κ
    (U₀ := Uinit θ)
    (fun j ↦ by
      fin_cases j
      · simp [Uinit]
      · simpa [Uinit] using heteroRot3_mem_so3 θ)
    (V₀ := Vinit)
    (fun j ↦ by fin_cases j <;> simp [Vinit])
  have hUne : U 0 ≠ Utilde 0 := by
    rw [hU_init, hUt_init]; intro heq
    have h10 : Real.sin θ = 0 := by
      simpa [Uinit, heteroRot3] using congrFun (congrFun (congrFun heq.symm 1) 1) 0
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne' h10
  have hmax_lt : max (dsomTotalAgg (U 0) (V 0)) (dsomTotalAgg (Utilde 0) (Vtilde 0)) < ν₂ := by
    rw [hU_init, hV_init, hUt_init, hVt_init]
    exact max_lt (hL0.trans_lt hν₂_pos) hθ_lt_ν
  have hpair_card : IsDSOMCubicRootPair (Fintype.card (Fin 3)) (Fintype.card (Fin 2))
      (dsomFreqDiam Ω) κ ν₁ ν₂ := by simpa [Fintype.card_fin] using hpair
  have hκp_card : dsomKappaP (Fintype.card (Fin 3)) (Fintype.card (Fin 2)) (dsomFreqDiam Ω) < κ :=
    by simpa [Fintype.card_fin] using hκp_lt
  obtain ⟨_, _, _, _, _, htendF⟩ := repaired_theoremC_2_exp_relAgg_decay
    (by simp) (by simp) hDΨ_le hκ_pos hκp_card hpair_card hUV hUVt hmax_lt.le
  obtain ⟨hpl, _⟩ := repaired_theoremC_2_phase_locking
    (by simp) (by simp) hDΨ_le hκ_pos hκp_card hpair_card hUV
    ((le_max_left _ _).trans_lt hmax_lt).le
  exact ⟨Ω, Ψ, κ, ν₁, ν₂, U, Utilde, V, Vtilde, hDΨ_pos, hDΨ_le, hκc_lt_p, hκp_lt, hκ_pos,
    hpair, hUV, hUVt, hUne, hmax_lt, htendF, hpl⟩

end Papers.arxiv_2103_17029
