module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11244.LeastSquares
public import Papers.arxiv_2110_11244.MissingPower

/-!
# Three-Phase Infeasibility Analysis: Unbalanced 4-Bus Network Models and Feasibility

Unbalanced, mutually coupled 4-bus three-phase AC distribution network models (`Fin 4 × ThreePhase`)
capturing the IEEE 4-bus benchmark geometry, together with exact PQ-bus TPF feasibility on the
nominal network and strict TPF infeasibility on the overloaded network:

1. **4-bus three-phase network constructions**: `chainG`, `fourBusG`, `fourBusB`,
   `feasibleFourBusNet`, `overloadedFourBusNet`, `fourBusG_fourBusB_properties`, and
   `fourBusNets_unbalanced_and_nondegenerate`.
2. **Nominal 4-bus TPF & zero-slack TPIA**: `feasibleFourBusNet_isPQTPFSolution`,
   `feasibleFourBusNet_leastSquaresPQNLP_zero_min`, `feasibleFourBusNet_splitL1PQNLP_zero_min`.
3. **Overloaded 4-bus TPF infeasibility**: `overloadedFourBusNet_not_exists_isTPFSolution`,
   `overloadedFourBusNet_not_exists_isPQTPFSolution`, and `overloaded_phaseA_weighted_sq_ge`.

## Main declarations

- `Papers.arxiv_2110_11244.chainG`, `Papers.arxiv_2110_11244.fourBusG`,
  `Papers.arxiv_2110_11244.fourBusB`
- `Papers.arxiv_2110_11244.feasibleFourBusNet`,
  `Papers.arxiv_2110_11244.overloadedFourBusNet`
- `Papers.arxiv_2110_11244.fourBusG_fourBusB_properties`,
  `Papers.arxiv_2110_11244.fourBusNets_unbalanced_and_nondegenerate`
- `Papers.arxiv_2110_11244.feasibleFourBusNet_isPQTPFSolution`,
  `Papers.arxiv_2110_11244.feasibleFourBusNet_leastSquaresPQNLP_zero_min`,
  `Papers.arxiv_2110_11244.feasibleFourBusNet_splitL1PQNLP_zero_min`
- `Papers.arxiv_2110_11244.overloadedFourBusNet_not_exists_isTPFSolution`,
  `Papers.arxiv_2110_11244.overloadedFourBusNet_not_exists_isPQTPFSolution`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Introduction.tex`: unbalanced 4-bus three-phase network model with nodal infeasibility
  current sources.
- `Results.tex` (line 57): zero-slack TPIA equivalence on nominal feasible feeders vs. TPF
  infeasibility under increased load.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. Unbalanced Coupled 4-Bus Three-Phase Network Matrices and Models -/

/-- Grounded 4-bus tridiagonal chain conductance matrix
`[[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]]`. -/
@[expose] def chainG : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional unfolding of `chainG`. -/
theorem chainG_def :
    chainG = Matrix.of fun i j : Fin 4 ↦
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

/-- Unbalanced three-phase conductance matrix on `Fin 4 × ThreePhase` with distinct per-phase
line conductances and symmetric cross-phase coupling between phases `B` and `C`. -/
@[expose] noncomputable def fourBusG : Matrix (Fin 4 × ThreePhase) (Fin 4 × ThreePhase) ℝ :=
  Matrix.of fun p q : Fin 4 × ThreePhase ↦
    match p.2, q.2 with
    | .A, .A => chainG p.1 q.1
    | .B, .B => (1 / 2 : ℝ) * chainG p.1 q.1 + (if p.1 = q.1 then 1 / 2 else 0)
    | .C, .C => (3 / 2 : ℝ) * chainG p.1 q.1 + (if p.1 = q.1 then 1 / 2 else 0)
    | .B, .C => if p.1 = q.1 then 1 / 4 else 0
    | .C, .B => if p.1 = q.1 then 1 / 4 else 0
    | _, _ => 0

/-- Definitional unfolding of `fourBusG`. -/
theorem fourBusG_def :
    fourBusG = Matrix.of fun p q : Fin 4 × ThreePhase ↦
      match p.2, q.2 with
      | .A, .A => chainG p.1 q.1
      | .B, .B => (1 / 2 : ℝ) * chainG p.1 q.1 + (if p.1 = q.1 then 1 / 2 else 0)
      | .C, .C => (3 / 2 : ℝ) * chainG p.1 q.1 + (if p.1 = q.1 then 1 / 2 else 0)
      | .B, .C => if p.1 = q.1 then 1 / 4 else 0
      | .C, .B => if p.1 = q.1 then 1 / 4 else 0
      | _, _ => 0 := rfl

/-- Unbalanced symmetric three-phase susceptance matrix on `Fin 4 × ThreePhase` with nonzero
line susceptances and cross-phase coupling between phases `B` and `C`. -/
@[expose] noncomputable def fourBusB : Matrix (Fin 4 × ThreePhase) (Fin 4 × ThreePhase) ℝ :=
  Matrix.of fun p q : Fin 4 × ThreePhase ↦
    match p.2, q.2 with
    | .B, .B => -(1 / 2 : ℝ) * chainG p.1 q.1
    | .C, .C => -(3 / 4 : ℝ) * chainG p.1 q.1
    | .B, .C => if p.1 = q.1 then -1 / 4 else 0
    | .C, .B => if p.1 = q.1 then -1 / 4 else 0
    | _, _ => 0

/-- Definitional unfolding of `fourBusB`. -/
theorem fourBusB_def :
    fourBusB = Matrix.of fun p q : Fin 4 × ThreePhase ↦
      match p.2, q.2 with
      | .B, .B => -(1 / 2 : ℝ) * chainG p.1 q.1
      | .C, .C => -(3 / 4 : ℝ) * chainG p.1 q.1
      | .B, .C => if p.1 = q.1 then -1 / 4 else 0
      | .C, .B => if p.1 = q.1 then -1 / 4 else 0
      | _, _ => 0 := rfl

/-- Feasible unbalanced 4-bus three-phase `ACNetwork` admitting flat-voltage TPF dispatch. -/
@[expose] noncomputable def feasibleFourBusNet : ACNetwork (Fin 4 × ThreePhase) where
  conductance := fourBusG
  susceptance := fourBusB
  activePower := fun p ↦ match p.2 with
    | .A => if p.1 = 0 ∨ p.1 = 3 then -1 else 0
    | .B => if p.1 = 0 ∨ p.1 = 3 then -5 / 4 else -3 / 4
    | .C => if p.1 = 0 ∨ p.1 = 3 then -9 / 4 else -3 / 4
  reactivePower := fun p ↦ match p.2 with
    | .A => 0
    | .B => if p.1 = 0 ∨ p.1 = 3 then -3 / 4 else -1 / 4
    | .C => if p.1 = 0 ∨ p.1 = 3 then -1 else -1 / 4

/-- Definitional unfolding of `feasibleFourBusNet`. -/
theorem feasibleFourBusNet_def :
    feasibleFourBusNet =
      { conductance := fourBusG
        susceptance := fourBusB
        activePower := fun p ↦ match p.2 with
          | .A => if p.1 = 0 ∨ p.1 = 3 then -1 else 0
          | .B => if p.1 = 0 ∨ p.1 = 3 then -5 / 4 else -3 / 4
          | .C => if p.1 = 0 ∨ p.1 = 3 then -9 / 4 else -3 / 4
        reactivePower := fun p ↦ match p.2 with
          | .A => 0
          | .B => if p.1 = 0 ∨ p.1 = 3 then -3 / 4 else -1 / 4
          | .C => if p.1 = 0 ∨ p.1 = 3 then -1 else -1 / 4 } := rfl

/-- Overloaded unbalanced 4-bus three-phase `ACNetwork` with heavy active demand `5 / 4` at
bus `(0, .A)`, rendering TPF unconditionally infeasible. -/
@[expose] noncomputable def overloadedFourBusNet : ACNetwork (Fin 4 × ThreePhase) where
  conductance := fourBusG
  susceptance := fourBusB
  activePower := fun p ↦ match p.2 with
    | .A => if p.1 = 0 then 5 / 4 else 0
    | .B => if p.1 = 0 ∨ p.1 = 3 then -5 / 4 else -3 / 4
    | .C => if p.1 = 0 ∨ p.1 = 3 then -9 / 4 else -3 / 4
  reactivePower := feasibleFourBusNet.reactivePower

/-- Definitional unfolding of `overloadedFourBusNet`. -/
theorem overloadedFourBusNet_def :
    overloadedFourBusNet =
      { conductance := fourBusG
        susceptance := fourBusB
        activePower := fun p ↦ match p.2 with
          | .A => if p.1 = 0 then 5 / 4 else 0
          | .B => if p.1 = 0 ∨ p.1 = 3 then -5 / 4 else -3 / 4
          | .C => if p.1 = 0 ∨ p.1 = 3 then -9 / 4 else -3 / 4
        reactivePower := feasibleFourBusNet.reactivePower } := rfl

private lemma chainG_transpose : chainG.transpose = chainG := by
  ext i j; simp only [Matrix.transpose_apply, chainG_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma chainG_dot_self_nonneg (u : Fin 4 → ℝ) : 0 ≤ u ⬝ᵥ (chainG *ᵥ u) := by
  have hid : u ⬝ᵥ (chainG *ᵥ u) =
      (u 0) ^ 2 + (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 3) ^ 2 + (u 3) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, chainG_def, Matrix.of_apply]
    norm_num; ring
  rw [hid]; positivity

/-- Action of `fourBusG` on phase `A` via `chainG`. -/
theorem fourBusG_mulVec_A (v : Fin 4 × ThreePhase → ℝ) (i : Fin 4) :
    (fourBusG *ᵥ v) (i, .A) = ∑ j : Fin 4, chainG i j * v (j, .A) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [ThreePhase.sum_eq]; simp only [fourBusG_def, Matrix.of_apply, zero_mul, add_zero]

private lemma fourBusG_mulVec_B (v : Fin 4 × ThreePhase → ℝ) (i : Fin 4) :
    (fourBusG *ᵥ v) (i, .B) =
      (1 / 2 : ℝ) * (∑ j : Fin 4, chainG i j * v (j, .B)) +
        (1 / 2 : ℝ) * v (i, .B) + (1 / 4 : ℝ) * v (i, .C) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [ThreePhase.sum_eq]; simp only [fourBusG_def, Matrix.of_apply, zero_mul, zero_add]
  fin_cases i <;> simp only [Fin.sum_univ_four] <;> norm_num <;> ring

private lemma fourBusG_mulVec_C (v : Fin 4 × ThreePhase → ℝ) (i : Fin 4) :
    (fourBusG *ᵥ v) (i, .C) =
      (3 / 2 : ℝ) * (∑ j : Fin 4, chainG i j * v (j, .C)) +
        (1 / 2 : ℝ) * v (i, .C) + (1 / 4 : ℝ) * v (i, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [ThreePhase.sum_eq]; simp only [fourBusG_def, Matrix.of_apply, zero_mul, zero_add]
  fin_cases i <;> simp only [Fin.sum_univ_four] <;> norm_num <;> ring

/-- Action of `fourBusB` on phase `A` via `chainG`. -/
theorem fourBusB_mulVec_A (v : Fin 4 × ThreePhase → ℝ) (i : Fin 4) :
    (fourBusB *ᵥ v) (i, .A) = 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [ThreePhase.sum_eq]
  simp only [fourBusB_def, Matrix.of_apply, zero_mul, add_zero, Finset.sum_const_zero]

private lemma fourBusB_mulVec_B (v : Fin 4 × ThreePhase → ℝ) (i : Fin 4) :
    (fourBusB *ᵥ v) (i, .B) =
      -(1 / 2 : ℝ) * (∑ j : Fin 4, chainG i j * v (j, .B)) - (1 / 4 : ℝ) * v (i, .C) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [ThreePhase.sum_eq]; simp only [fourBusB_def, Matrix.of_apply, zero_mul, zero_add]
  fin_cases i <;> simp only [Fin.sum_univ_four] <;> norm_num <;> ring

private lemma fourBusB_mulVec_C (v : Fin 4 × ThreePhase → ℝ) (i : Fin 4) :
    (fourBusB *ᵥ v) (i, .C) =
      -(3 / 4 : ℝ) * (∑ j : Fin 4, chainG i j * v (j, .C)) - (1 / 4 : ℝ) * v (i, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [ThreePhase.sum_eq]; simp only [fourBusB_def, Matrix.of_apply, zero_mul, zero_add]
  fin_cases i <;> simp only [Fin.sum_univ_four] <;> norm_num <;> ring

/-- Structural properties of the 4-bus three-phase network matrices `fourBusG` and `fourBusB`:
both are symmetric and nonzero, `fourBusG` is passive (`0 ≤ u ⬝ᵥ (fourBusG *ᵥ u)`), and both
exhibit nonzero off-diagonal inter-bus and cross-phase coupling. -/
theorem fourBusG_fourBusB_properties :
    fourBusG.transpose = fourBusG ∧ fourBusB.transpose = fourBusB ∧
    (∀ u : Fin 4 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (fourBusG *ᵥ u)) ∧
    fourBusG ≠ 0 ∧ fourBusB ≠ 0 ∧
    fourBusG (0, .A) (1, .A) ≠ 0 ∧ fourBusG (0, .B) (0, .C) ≠ 0 ∧
    fourBusB (0, .B) (1, .B) ≠ 0 ∧ fourBusB (0, .B) (0, .C) ≠ 0 := by
  have hGt : fourBusG.transpose = fourBusG := by
    ext ⟨i, φ⟩ ⟨j, ψ⟩
    have hct := congr_fun (congr_fun chainG_transpose i) j
    rw [Matrix.transpose_apply] at hct ⊢
    cases φ <;> cases ψ <;> simp only [fourBusG_def, Matrix.of_apply] <;> simp only [hct, eq_comm]
  have hBt : fourBusB.transpose = fourBusB := by
    ext ⟨i, φ⟩ ⟨j, ψ⟩
    have hct := congr_fun (congr_fun chainG_transpose i) j
    rw [Matrix.transpose_apply] at hct ⊢
    cases φ <;> cases ψ <;> simp only [fourBusB_def, Matrix.of_apply] <;> simp only [hct, eq_comm]
  have hpsd : ∀ u : Fin 4 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (fourBusG *ᵥ u) := fun u ↦ by
    let uA : Fin 4 → ℝ := fun i ↦ u (i, .A)
    let uB : Fin 4 → ℝ := fun i ↦ u (i, .B)
    let uC : Fin 4 → ℝ := fun i ↦ u (i, .C)
    have hsum : u ⬝ᵥ (fourBusG *ᵥ u) =
        uA ⬝ᵥ (chainG *ᵥ uA) + (1 / 2 : ℝ) * (uB ⬝ᵥ (chainG *ᵥ uB)) +
        (3 / 2 : ℝ) * (uC ⬝ᵥ (chainG *ᵥ uC)) +
        ∑ i : Fin 4, ((1 / 4 : ℝ) * (uB i + uC i) ^ 2 +
          (1 / 4 : ℝ) * (uB i) ^ 2 + (1 / 4 : ℝ) * (uC i) ^ 2) := by
      rw [dotProduct, Fintype.sum_prod_type]
      simp_rw [ThreePhase.sum_eq, fourBusG_mulVec_A, fourBusG_mulVec_B, fourBusG_mulVec_C]
      simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, uA, uB, uC, Fin.sum_univ_four]
      ring
    rw [hsum]
    have hBC : 0 ≤ ∑ i : Fin 4, ((1 / 4 : ℝ) * (uB i + uC i) ^ 2 +
        (1 / 4 : ℝ) * (uB i) ^ 2 + (1 / 4 : ℝ) * (uC i) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [chainG_dot_self_nonneg uA, chainG_dot_self_nonneg uB, chainG_dot_self_nonneg uC]
  refine ⟨hGt, hBt, hpsd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (congr_fun (congr_fun h (0, .A)) (0, .A)) (by norm_num [fourBusG_def, chainG_def])
  · intro h
    exact absurd (congr_fun (congr_fun h (0, .B)) (0, .B)) (by norm_num [fourBusB_def, chainG_def])
  · norm_num [fourBusG_def, chainG_def]
  · norm_num [fourBusG_def]
  · norm_num [fourBusB_def, chainG_def]
  · norm_num [fourBusB_def]

/-- Non-degeneracy and three-phase unbalance of `feasibleFourBusNet` and
`overloadedFourBusNet`. -/
theorem fourBusNets_unbalanced_and_nondegenerate :
    feasibleFourBusNet.conductance ≠ 0 ∧ feasibleFourBusNet.susceptance ≠ 0 ∧
    feasibleFourBusNet.activePower ≠ 0 ∧ feasibleFourBusNet.reactivePower ≠ 0 ∧
    feasibleFourBusNet.activePower (0, .A) ≠ feasibleFourBusNet.activePower (0, .B) ∧
    feasibleFourBusNet.activePower (0, .B) ≠ feasibleFourBusNet.activePower (0, .C) ∧
    overloadedFourBusNet.conductance ≠ 0 ∧ overloadedFourBusNet.susceptance ≠ 0 ∧
    overloadedFourBusNet.activePower ≠ 0 ∧ overloadedFourBusNet.reactivePower ≠ 0 ∧
    overloadedFourBusNet.activePower (0, .A) ≠ overloadedFourBusNet.activePower (0, .B) ∧
    overloadedFourBusNet.activePower (0, .B) ≠ overloadedFourBusNet.activePower (0, .C) := by
  obtain ⟨_, _, _, hG0, hB0, _⟩ := fourBusG_fourBusB_properties
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [feasibleFourBusNet_def] using hG0
  · simpa [feasibleFourBusNet_def] using hB0
  · intro h; exact absurd (congr_fun h (0, .A)) (by norm_num [feasibleFourBusNet_def])
  · intro h; exact absurd (congr_fun h (0, .B)) (by norm_num [feasibleFourBusNet_def])
  · norm_num [feasibleFourBusNet_def]
  · norm_num [feasibleFourBusNet_def]
  · simpa [overloadedFourBusNet_def] using hG0
  · simpa [overloadedFourBusNet_def] using hB0
  · intro h; exact absurd (congr_fun h (0, .A)) (by norm_num [overloadedFourBusNet_def])
  · intro h
    exact absurd (congr_fun h (0, .B))
      (by norm_num [overloadedFourBusNet_def, feasibleFourBusNet_def])
  · norm_num [overloadedFourBusNet_def]
  · norm_num [overloadedFourBusNet_def]

/-! ### 2. Feasible 4-Bus TPF Solution and Zero-Slack TPIA Equivalence -/

/-- Zero KCL residuals on phases `B` and `C` at flat voltage `(1, 0)`. -/
theorem phaseBC_kcl_zero_of_flat {net : ACNetwork (Fin 4 × ThreePhase)}
    (hG : net.conductance = fourBusG) (hB : net.susceptance = fourBusB)
    (hPB : ∀ k : Fin 4, net.activePower (k, .B) = if k = 0 ∨ k = 3 then -5 / 4 else -3 / 4)
    (hPC : ∀ k : Fin 4, net.activePower (k, .C) = if k = 0 ∨ k = 3 then -9 / 4 else -3 / 4)
    (hQB : ∀ k : Fin 4, net.reactivePower (k, .B) = if k = 0 ∨ k = 3 then -3 / 4 else -1 / 4)
    (hQC : ∀ k : Fin 4, net.reactivePower (k, .C) = if k = 0 ∨ k = 3 then -1 else -1 / 4)
    {vR : Fin 4 × ThreePhase → ℝ}
    (hvRB : ∀ k, vR (k, .B) = 1) (hvRC : ∀ k, vR (k, .C) = 1) :
    (∀ k : Fin 4,
      kclResidualReal net vR 0 net.reactivePower (k, .B) = 0 ∧
      kclResidualImag net vR 0 net.reactivePower (k, .B) = 0) ∧
    (∀ k : Fin 4,
      kclResidualReal net vR 0 net.reactivePower (k, .C) = 0 ∧
      kclResidualImag net vR 0 net.reactivePower (k, .C) = 0) := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [kclResidualReal_apply, hG, hB, fourBusG_mulVec_B, fourBusB_mulVec_B,
      nonlinearCurrentReal_apply, voltageMagSq_apply, hPB k, hQB k]
    fin_cases k <;> simp [chainG_def, Fin.sum_univ_four, hvRB, hvRC] <;> norm_num
  · rw [kclResidualImag_apply, hG, hB, fourBusG_mulVec_B, fourBusB_mulVec_B,
      nonlinearCurrentImag_apply, voltageMagSq_apply, hPB k, hQB k]
    fin_cases k <;> simp [chainG_def, Fin.sum_univ_four, hvRB, hvRC] <;> norm_num
  · rw [kclResidualReal_apply, hG, hB, fourBusG_mulVec_C, fourBusB_mulVec_C,
      nonlinearCurrentReal_apply, voltageMagSq_apply, hPC k, hQC k]
    fin_cases k <;> simp [chainG_def, Fin.sum_univ_four, hvRB, hvRC] <;> norm_num
  · rw [kclResidualImag_apply, hG, hB, fourBusG_mulVec_C, fourBusB_mulVec_C,
      nonlinearCurrentImag_apply, voltageMagSq_apply, hPC k, hQC k]
    fin_cases k <;> simp [chainG_def, Fin.sum_univ_four, hvRB, hvRC] <;> norm_num

/-- Flat voltage `(fun _ ↦ 1, 0)` is an exact PQ-bus TPF solution of `feasibleFourBusNet`. -/
theorem feasibleFourBusNet_isPQTPFSolution :
    IsPQTPFSolution feasibleFourBusNet (fun _ ↦ 1) 0 := by
  have hBC := phaseBC_kcl_zero_of_flat (net := feasibleFourBusNet) rfl rfl
    (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
    (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
    (vR := fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [isPQTPFSolution_iff, isTPFSolution_iff]
  refine ⟨(isNonvanishingVoltage_iff_ne_zero _ _).2 fun _ ↦ Or.inl one_ne_zero, ?_, ?_⟩
  · ext ⟨i, φ⟩; rw [Pi.zero_apply]
    cases φ
    · rw [kclResidualReal_apply, feasibleFourBusNet_def, fourBusG_mulVec_A, fourBusB_mulVec_A,
        nonlinearCurrentReal_apply, voltageMagSq_apply]
      fin_cases i <;> simp [chainG_def, Fin.sum_univ_four] <;> norm_num
    · exact (hBC.1 i).1
    · exact (hBC.2 i).1
  · ext ⟨i, φ⟩; rw [Pi.zero_apply]
    cases φ
    · rw [kclResidualImag_apply, feasibleFourBusNet_def, fourBusG_mulVec_A, fourBusB_mulVec_A,
        nonlinearCurrentImag_apply, voltageMagSq_apply]
      fin_cases i <;> simp [chainG_def]
    · exact (hBC.1 i).2
    · exact (hBC.2 i).2

/-- On `feasibleFourBusNet`, `leastSquaresPQNLP` attains global minimum `0` at
`(0, 0, fun _ ↦ 1, 0)` with zero thresholded infeasible nodes. -/
theorem feasibleFourBusNet_leastSquaresPQNLP_zero_min :
    (0, 0, fun _ ↦ 1, 0) ∈ (leastSquaresPQNLP feasibleFourBusNet).feasibleSet ∧
    IsMinOn (leastSquaresPQNLP feasibleFourBusNet).obj
      (leastSquaresPQNLP feasibleFourBusNet).feasibleSet (0, 0, fun _ ↦ 1, 0) ∧
    (leastSquaresPQNLP feasibleFourBusNet).obj (0, 0, fun _ ↦ 1, 0) = 0 ∧
    thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
      (0 : Fin 4 × ThreePhase → ℝ) 0 = 0 := by
  obtain ⟨_, hmem, hmin, hobj⟩ :=
    (isPQTPFSolution_iff_leastSquaresPQNLP_zero feasibleFourBusNet (fun _ ↦ 1) 0).1
      feasibleFourBusNet_isPQTPFSolution
  have hcnt : thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
      (0 : Fin 4 × ThreePhase → ℝ) 0 = 0 :=
    (thresholdedInfeasibleNodeCount_eq_zero_iff defaultInfeasibilityThreshold
      (0 : Fin 4 × ThreePhase → ℝ) 0).2 fun b ↦ by
      rw [(maxPhaseCurrentMag_eq_zero_iff (0 : Fin 4 × ThreePhase → ℝ) 0 b).2 fun _ ↦ ⟨rfl, rfl⟩]
      exact defaultInfeasibilityThreshold_pos.le
  exact ⟨hmem, hmin, hobj, hcnt⟩

/-- On `feasibleFourBusNet`, `splitL1PQNLP` attains global minimum `0` at
`(0, 0, 0, 0, fun _ ↦ 1, 0)` with zero thresholded infeasible nodes. -/
theorem feasibleFourBusNet_splitL1PQNLP_zero_min :
    (0, 0, 0, 0, fun _ ↦ 1, 0) ∈ (splitL1PQNLP feasibleFourBusNet).feasibleSet ∧
    IsMinOn (splitL1PQNLP feasibleFourBusNet).obj
      (splitL1PQNLP feasibleFourBusNet).feasibleSet (0, 0, 0, 0, fun _ ↦ 1, 0) ∧
    (splitL1PQNLP feasibleFourBusNet).obj (0, 0, 0, 0, fun _ ↦ 1, 0) = 0 ∧
    thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
      (0 : Fin 4 × ThreePhase → ℝ) 0 = 0 := by
  obtain ⟨_, hmem, hmin, hobj⟩ :=
    (isPQTPFSolution_iff_splitL1PQNLP_zero feasibleFourBusNet (fun _ ↦ 1) 0).1
      feasibleFourBusNet_isPQTPFSolution
  exact ⟨hmem, hmin, hobj, feasibleFourBusNet_leastSquaresPQNLP_zero_min.2.2.2⟩

/-! ### 3. Overloaded 4-Bus TPF Infeasibility and Phase-A Elimination -/

/-- Conductance matrix of `overloadedFourBusNet`. -/
theorem overloaded_G_eq : overloadedFourBusNet.conductance = fourBusG := rfl
/-- Susceptance matrix of `overloadedFourBusNet`. -/
theorem overloaded_B_eq : overloadedFourBusNet.susceptance = fourBusB := rfl
/-- Active power profile of `overloadedFourBusNet` on phase `A`. -/
theorem overloaded_PA (k : Fin 4) :
    overloadedFourBusNet.activePower (k, .A) = if k = 0 then 5 / 4 else 0 := by
  fin_cases k <;> rfl
/-- Reactive power profile of `overloadedFourBusNet` on phase `A`. -/
theorem overloaded_QA (k : Fin 4) :
    overloadedFourBusNet.reactivePower (k, .A) = 0 := by
  fin_cases k <;> rfl

/-- `overloadedFourBusNet` admits no variable-`Q` three-phase power flow solution. -/
theorem overloadedFourBusNet_not_exists_isTPFSolution :
    ¬ ∃ vR vI q, IsTPFSolution overloadedFourBusNet vR vI q := by
  rintro ⟨vR, vI, q, hsol⟩
  rw [isTPFSolution_iff] at hsol
  rcases hsol with ⟨hV, hresR, hresI⟩
  let uR : Fin 4 → ℝ := fun k ↦ vR (k, .A)
  let uI : Fin 4 → ℝ := fun k ↦ vI (k, .A)
  have hpt : ∀ k : Fin 4,
      uR k * (chainG *ᵥ uR) k + uI k * (chainG *ᵥ uI) k +
        overloadedFourBusNet.activePower (k, .A) = 0 := fun k ↦ by
    have hRk := congr_fun hresR (k, .A)
    have hIk := congr_fun hresI (k, .A)
    rw [Pi.zero_apply, kclResidualReal_apply, overloaded_G_eq, overloaded_B_eq,
      fourBusG_mulVec_A, fourBusB_mulVec_A, sub_zero] at hRk
    rw [Pi.zero_apply, kclResidualImag_apply, overloaded_G_eq, overloaded_B_eq,
      fourBusG_mulVec_A, fourBusB_mulVec_A, zero_add] at hIk
    have hp := voltage_mul_nonlinearCurrentReal_add_imag
      (p := overloadedFourBusNet.activePower) (q := q) hV (k, .A)
    dsimp only [uR, uI]
    simp only [Matrix.mulVec, dotProduct] at hRk hIk ⊢
    linear_combination vR (k, .A) * hRk + vI (k, .A) * hIk - hp
  have htot := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ hpt k
  have hP : ∑ k : Fin 4, overloadedFourBusNet.activePower (k, .A) = (5 / 4 : ℝ) := by
    simp_rw [overloaded_PA, Fin.sum_univ_four]; norm_num
  simp only [Finset.sum_add_distrib] at htot
  rw [hP] at htot
  change uR ⬝ᵥ (chainG *ᵥ uR) + uI ⬝ᵥ (chainG *ᵥ uI) + (5 / 4 : ℝ) = 0 at htot
  linarith [chainG_dot_self_nonneg uR, chainG_dot_self_nonneg uI]

/-- `overloadedFourBusNet` admits no PQ-bus three-phase power flow solution. -/
theorem overloadedFourBusNet_not_exists_isPQTPFSolution :
    ¬ ∃ vR vI, IsPQTPFSolution overloadedFourBusNet vR vI := by
  rintro ⟨vR, vI, hsol⟩
  exact overloadedFourBusNet_not_exists_isTPFSolution
    ⟨vR, vI, overloadedFourBusNet.reactivePower, hsol⟩

/-- Linear Green's-function weight `(4 - k) / 4` on the 4-bus chain. -/
@[expose] noncomputable def phaseAWeight (k : Fin 4) : ℝ := (4 - (k : ℝ)) / 4

/-- Definitional unfolding of `phaseAWeight`. -/
theorem phaseAWeight_def (k : Fin 4) : phaseAWeight k = (4 - (k : ℝ)) / 4 := rfl

/-- Nonnegativity of `phaseAWeight`. -/
theorem phaseAWeight_nonneg (k : Fin 4) : 0 ≤ phaseAWeight k := by
  fin_cases k <;> norm_num [phaseAWeight]

/-- Upper bound `phaseAWeight k ≤ 1`. -/
theorem phaseAWeight_le_one (k : Fin 4) : phaseAWeight k ≤ 1 := by
  fin_cases k <;> norm_num [phaseAWeight]

private lemma chainG_mulVec_phaseAWeight (j : Fin 4) :
    (∑ k : Fin 4, phaseAWeight k * chainG k j) = if j = 0 then (5 / 4 : ℝ) else 0 := by
  fin_cases j <;> simp only [Fin.sum_univ_four, chainG_def, Matrix.of_apply, phaseAWeight] <;>
    norm_num

private lemma overloaded_phaseA_weighted_sum {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI) :
    let x := vR (0, .A)
    let y := vI (0, .A)
    let s := x ^ 2 + y ^ 2
    0 < s ∧
    (∑ k : Fin 4, phaseAWeight k * ifR (k, .A)) = (5 / 4 : ℝ) * (x + x / s) ∧
    (∑ k : Fin 4, phaseAWeight k * ifI (k, .A)) = (5 / 4 : ℝ) * (y + y / s) := by
  rw [isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff] at hfeas
  rcases hfeas with ⟨hV, hR, hI⟩
  have hs_pos : 0 < vR (0, .A) ^ 2 + vI (0, .A) ^ 2 := by
    simpa only [voltageMagSq_apply] using hV (0, .A)
  have hifR : ∀ k : Fin 4, ifR (k, .A) =
      (∑ j : Fin 4, chainG k j * vR (j, .A)) +
        (if k = 0 then (5 / 4 : ℝ) * vR (0, .A) / (vR (0, .A) ^ 2 + vI (0, .A) ^ 2) else 0) := by
    intro k; have hk := congr_fun hR (k, .A)
    rw [Pi.zero_apply, Pi.sub_apply, kclResidualReal_apply, overloaded_G_eq, overloaded_B_eq,
      fourBusG_mulVec_A, fourBusB_mulVec_A, sub_zero, nonlinearCurrentReal_apply,
      voltageMagSq_apply, overloaded_PA k, overloaded_QA k, zero_mul, add_zero] at hk
    by_cases hk0 : k = 0 <;> simp [hk0] at hk ⊢ <;> linarith
  have hifI : ∀ k : Fin 4, ifI (k, .A) =
      (∑ j : Fin 4, chainG k j * vI (j, .A)) +
        (if k = 0 then (5 / 4 : ℝ) * vI (0, .A) / (vR (0, .A) ^ 2 + vI (0, .A) ^ 2) else 0) := by
    intro k; have hk := congr_fun hI (k, .A)
    rw [Pi.zero_apply, Pi.sub_apply, kclResidualImag_apply, overloaded_G_eq, overloaded_B_eq,
      fourBusG_mulVec_A, fourBusB_mulVec_A, zero_add, nonlinearCurrentImag_apply,
      voltageMagSq_apply, overloaded_PA k, overloaded_QA k, zero_mul, sub_zero] at hk
    by_cases hk0 : k = 0 <;> simp [hk0] at hk ⊢ <;> linarith
  have hweighted (f : Fin 4 → ℝ) :
      (∑ k : Fin 4, phaseAWeight k * ((∑ j : Fin 4, chainG k j * f j) +
        (if k = 0 then (5 / 4 : ℝ) * f 0 / (vR (0, .A) ^ 2 + vI (0, .A) ^ 2) else 0))) =
      (5 / 4 : ℝ) * (f 0 + f 0 / (vR (0, .A) ^ 2 + vI (0, .A) ^ 2)) := by
    have hswap : (∑ k : Fin 4, phaseAWeight k * ∑ j : Fin 4, chainG k j * f j) =
        ∑ j : Fin 4, (∑ k : Fin 4, phaseAWeight k * chainG k j) * f j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hw0 : phaseAWeight 0 = 1 := by norm_num [phaseAWeight]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap]; simp_rw [chainG_mulVec_phaseAWeight, Fin.sum_univ_four]
    simp [hw0]; ring
  exact ⟨hs_pos, by simp_rw [hifR]; exact hweighted (fun j ↦ vR (j, .A)),
    by simp_rw [hifI]; exact hweighted (fun j ↦ vI (j, .A))⟩

/-- Weighted quadratic lower bound on phase-`A` slack currents for `overloadedFourBusNet`. -/
theorem overloaded_phaseA_weighted_sq_ge {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI) :
    (25 / 4 : ℝ) ≤
      (∑ k : Fin 4, phaseAWeight k * ifR (k, .A)) ^ 2 +
        (∑ k : Fin 4, phaseAWeight k * ifI (k, .A)) ^ 2 := by
  obtain ⟨hs_pos, hSR, hSI⟩ := overloaded_phaseA_weighted_sum hfeas
  rw [hSR, hSI]
  set x := vR (0, .A); set y := vI (0, .A); set s := x ^ 2 + y ^ 2
  have hid :
      ((5 / 4 : ℝ) * (x + x / s)) ^ 2 + ((5 / 4 : ℝ) * (y + y / s)) ^ 2 =
        (25 / 4 : ℝ) + (25 / 16 : ℝ) * ((s - 1) ^ 2 / s) := by
    have hxy : x ^ 2 + y ^ 2 = s := rfl
    field_simp [hs_pos.ne']; nlinarith [hxy]
  rw [hid]
  have hnn : 0 ≤ (25 / 16 : ℝ) * ((s - 1) ^ 2 / s) := by positivity
  linarith


end Papers.arxiv_2110_11244
