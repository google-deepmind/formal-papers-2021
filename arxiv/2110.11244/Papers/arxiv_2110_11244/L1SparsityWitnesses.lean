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

public import Papers.arxiv_2110_11244.L1Sparsity

/-!
# Three-Phase Infeasibility Analysis: Concrete $L_1$ Sparsity and Perturbed-KKT Witnesses

Concrete coupled unbalanced three-phase network witnesses certifying:
1. Exact KKT and global-$L_1$-minimizer dual screening separating a saturated infeasible node
   (`|lamR (0, .A)| = 1`) from a strictly interior screened node (`maxPhaseCurrentMag = 0`).
2. Nondegenerate interior-point perturbed-KKT behavior (`0 < ε`, `0 < δ`) with sub-threshold
   currents (`thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold = 0`).

## Main declarations

- `Papers.arxiv_2110_11244.exists_kkt_dual_screening_witness_threePhase`
- `Papers.arxiv_2110_11244.exists_perturbed_kkt_zero_threshold_witness_threePhase`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (Subsection III-D, lines 71, 146–155) and `Results.tex` (lines 65, 69, 83):
  concrete verification of $L_1$ dual screening and interior-point perturbed complementary
  slackness below `defaultInfeasibilityThreshold`.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 5. Concrete Unbalanced Three-Phase Sparsity and Perturbed-KKT Witnesses -/

section SparsityWitnesses

private def spChain2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else -1

private noncomputable def spG : Matrix (Fin 2 × ThreePhase) (Fin 2 × ThreePhase) ℝ :=
  Matrix.of fun p q : Fin 2 × ThreePhase ↦
    match p.2, q.2 with
    | .A, .A => spChain2 p.1 q.1
    | .B, .B => (1 / 8 : ℝ) * spChain2 p.1 q.1
    | .C, .C => (1 / 8 : ℝ) * spChain2 p.1 q.1
    | .B, .C => if p.1 = q.1 then 1 / 8 else 0
    | .C, .B => if p.1 = q.1 then 1 / 8 else 0
    | _, _ => 0

private noncomputable def spB : Matrix (Fin 2 × ThreePhase) (Fin 2 × ThreePhase) ℝ :=
  Matrix.of fun p q : Fin 2 × ThreePhase ↦
    match p.2, q.2 with
    | .B, .B => -(1 / 4 : ℝ) * spChain2 p.1 q.1
    | .C, .C => -(1 / 2 : ℝ) * spChain2 p.1 q.1
    | .B, .C => if p.1 = q.1 then -1 / 8 else 0
    | .C, .B => if p.1 = q.1 then -1 / 8 else 0
    | _, _ => 0

private noncomputable def spNet : ACNetwork (Fin 2 × ThreePhase) where
  conductance := spG
  susceptance := spB
  activePower := fun p ↦ match p.2 with
    | .A => if p.1 = 0 then 3 / 2 else 0 | .B => -1 / 4 | .C => -1 / 4
  reactivePower := fun p ↦ match p.2 with
    | .A => 0 | .B => -3 / 8 | .C => -5 / 8

private noncomputable def spVR : Fin 2 × ThreePhase → ℝ := fun p ↦
  match p.1, p.2 with | 1, .A => 1 / 2 | _, _ => 1

private noncomputable def spIfRPos : Fin 2 × ThreePhase → ℝ := fun p ↦
  if p = (0, .A) then 3 else 0

private noncomputable def spLamR : Fin 2 × ThreePhase → ℝ := fun p ↦
  match p.1, p.2 with | 0, .A => 1 | 1, .A => 1 / 2 | _, _ => 0

private lemma spG_mulVec_eval (u : Fin 2 × ThreePhase → ℝ) (k : Fin 2) (φ : ThreePhase) :
    (spG *ᵥ u) (k, φ) =
      match k, φ with
      | 0, .A => 2 * u (0, .A) - u (1, .A)
      | 1, .A => -u (0, .A) + 2 * u (1, .A)
      | 0, .B => (1 / 4 : ℝ) * u (0, .B) - (1 / 8 : ℝ) * u (1, .B) + (1 / 8 : ℝ) * u (0, .C)
      | 1, .B => -(1 / 8 : ℝ) * u (0, .B) + (1 / 4 : ℝ) * u (1, .B) + (1 / 8 : ℝ) * u (1, .C)
      | 0, .C => (1 / 4 : ℝ) * u (0, .C) - (1 / 8 : ℝ) * u (1, .C) + (1 / 8 : ℝ) * u (0, .B)
      | 1, .C => -(1 / 8 : ℝ) * u (0, .C) + (1 / 4 : ℝ) * u (1, .C) + (1 / 8 : ℝ) * u (1, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [ThreePhase.sum_eq]
  fin_cases k <;> cases φ <;> simp [spG, spChain2] <;> ring

private lemma spB_mulVec_eval (u : Fin 2 × ThreePhase → ℝ) (k : Fin 2) (φ : ThreePhase) :
    (spB *ᵥ u) (k, φ) =
      match k, φ with
      | _, .A => 0
      | 0, .B => -(1 / 2 : ℝ) * u (0, .B) + (1 / 4 : ℝ) * u (1, .B) - (1 / 8 : ℝ) * u (0, .C)
      | 1, .B => (1 / 4 : ℝ) * u (0, .B) - (1 / 2 : ℝ) * u (1, .B) - (1 / 8 : ℝ) * u (1, .C)
      | 0, .C => -u (0, .C) + (1 / 2 : ℝ) * u (1, .C) - (1 / 8 : ℝ) * u (0, .B)
      | 1, .C => (1 / 2 : ℝ) * u (0, .C) - u (1, .C) - (1 / 8 : ℝ) * u (1, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [ThreePhase.sum_eq]
  fin_cases k <;> cases φ <;> simp [spB, spChain2] <;> ring

private lemma spG_passive (u : Fin 2 × ThreePhase → ℝ) : 0 ≤ u ⬝ᵥ (spG *ᵥ u) := by
  have hid : u ⬝ᵥ (spG *ᵥ u) =
      (u (0, .A)) ^ 2 + (u (0, .A) - u (1, .A)) ^ 2 + (u (1, .A)) ^ 2 +
      (1 / 8 : ℝ) * ((u (0, .B) + u (0, .C)) ^ 2 + (u (1, .B) + u (1, .C)) ^ 2 +
        (u (0, .B) - u (1, .B)) ^ 2 + (u (0, .C) - u (1, .C)) ^ 2) := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [ThreePhase.sum_eq, spG_mulVec_eval]
    ring
  rw [hid]; positivity

/-- **Concrete KKT and dual-screening witness on a coupled unbalanced three-phase network**:
on `spNet : ACNetwork (Fin 2 × ThreePhase)` (with passive symmetric `conductance`, symmetric
coupled `susceptance`, positive total active demand certifying TPF infeasibility, and nonzero
inter-bus/cross-phase off-diagonal coupling), `(spIfRPos, 0, 0, 0, spVR, 0)` is an exact global
minimizer of `splitL1PQNLP spNet` satisfying `IsKKTPoint` with explicit multipliers
`(spLamR, 0, muRPos, muRNeg, 1, 1)`: `(0, .A)` is saturated (`lamR = 1`, `maxPhaseCurrentMag = 3`),
node `1` is strictly interior (`|lamR (1, φ)| ≤ 1 / 2 < 1`, `|lamI (1, φ)| = 0 < 1`,
`maxPhaseCurrentMag = 0`), `thresholdedInfeasibleNodeCount = 1`, and `restoredNetwork` leaves
node `1` unchanged while restoring PQ-bus TPF dispatchability. -/
theorem exists_kkt_dual_screening_witness_threePhase :
    ∃ (net : ACNetwork (Fin 2 × ThreePhase))
      (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg :
        Fin 2 × ThreePhase → ℝ),
      net.conductance.transpose = net.conductance ∧
      net.susceptance.transpose = net.susceptance ∧
      (∀ u : Fin 2 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u)) ∧
      net.conductance (0, .A) (1, .A) ≠ 0 ∧ net.conductance (0, .B) (0, .C) ≠ 0 ∧
      net.susceptance (0, .B) (1, .B) ≠ 0 ∧ net.susceptance (0, .B) (0, .C) ≠ 0 ∧
      0 < ∑ i, net.activePower i ∧
      (¬ ∃ vR' vI', IsPQTPFSolution net vR' vI') ∧
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      IsMinOn (splitL1PQNLP net).obj
        {y | IsSplitL1PQFeasible net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) ∧
      (splitL1PQNLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ∧
      |lamR (0, .A)| = 1 ∧
      (∀ φ : ThreePhase, |lamR (1, φ)| < 1 ∧ |lamI (1, φ)| < 1) ∧
      maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) 0 = 3 ∧
      maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) 1 = 0 ∧
      thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
        (ifRPos - ifRNeg) (ifIPos - ifINeg) = 1 ∧
      IsPQTPFSolution (restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)) vR vI ∧
      ∀ φ : ThreePhase,
        (restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)).activePower (1, φ) =
          net.activePower (1, φ) ∧
        (restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)).reactivePower (1, φ) =
          net.reactivePower (1, φ) := by
  have hGt : spG.transpose = spG := by
    ext ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩
    rw [Matrix.transpose_apply]
    fin_cases k₁ <;> fin_cases k₂ <;> cases φ₁ <;> cases φ₂ <;> simp [spG, spChain2]
  have hBt : spB.transpose = spB := by
    ext ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩
    rw [Matrix.transpose_apply]
    fin_cases k₁ <;> fin_cases k₂ <;> cases φ₁ <;> cases φ₂ <;> simp [spB, spChain2]
  have hPsum : 0 < ∑ i, spNet.activePower i := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [ThreePhase.sum_eq]
    norm_num [spNet]
  have hV : IsNonvanishingVoltage spVR 0 := fun ⟨k, φ⟩ ↦ by
    rw [voltageMagSq_apply]; fin_cases k <;> cases φ <;> norm_num [spVR]
  have hfeas : IsSplitL1PQFeasible spNet spIfRPos 0 0 0 spVR 0 := by
    rw [isSplitL1PQFeasible_iff, isSplitL1Feasible_iff]
    refine ⟨hV, ?_, ?_, fun ⟨k, φ⟩ ↦ by fin_cases k <;> cases φ <;> norm_num [spIfRPos],
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · ext ⟨k, φ⟩
      rw [Pi.zero_apply, Pi.sub_apply, sub_zero, kclResidualReal_apply, spNet, spG_mulVec_eval,
        spB_mulVec_eval, nonlinearCurrentReal_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [spVR, spIfRPos]
    · ext ⟨k, φ⟩
      rw [Pi.zero_apply, Pi.sub_apply, sub_zero, kclResidualImag_apply, spNet, spG_mulVec_eval,
        spB_mulVec_eval, nonlinearCurrentImag_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [spVR]
  have hlb : ∀ y : SplitL1PQPrimal (Fin 2 × ThreePhase),
      IsSplitL1PQFeasible spNet y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 →
      (3 : ℝ) ≤ splitL1Obj y.1 y.2.1 y.2.2.1 y.2.2.2.1 := by
    rintro ⟨a1, a2, a3, a4, vR, vI⟩ hy
    have hL2 := isL2PQTPIAFeasible_of_isSplitL1PQFeasible hy
    have hL2' : IsL2TPIAFeasible spNet (a1 - a2) (a3 - a4) vR vI spNet.reactivePower :=
      (isL2PQTPIAFeasible_iff spNet (a1 - a2) (a3 - a4) vR vI).1 hL2
    rw [isL2TPIAFeasible_iff] at hL2'
    have hs_pos : 0 < (vR (0, .A)) ^ 2 + (vI (0, .A)) ^ 2 := by
      simpa [voltageMagSq_apply] using hL2'.1 (0, .A)
    have h0R := congr_fun hL2'.2.1 (0, .A)
    have h1R := congr_fun hL2'.2.1 (1, .A)
    have h0I := congr_fun hL2'.2.2 (0, .A)
    have h1I := congr_fun hL2'.2.2 (1, .A)
    simp only [Pi.zero_apply, Pi.sub_apply, kclResidualReal_apply, kclResidualImag_apply,
      spNet, spG_mulVec_eval, spB_mulVec_eval, nonlinearCurrentReal_apply,
      nonlinearCurrentImag_apply, voltageMagSq_apply, zero_mul, add_zero, sub_zero,
      ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide, zero_div]
      at h0R h1R h0I h1I
    have hwR : (a1 (0, .A) - a2 (0, .A)) + (1 / 2 : ℝ) * (a1 (1, .A) - a2 (1, .A)) =
        (3 / 2 : ℝ) * (vR (0, .A) + vR (0, .A) / ((vR (0, .A)) ^ 2 + (vI (0, .A)) ^ 2)) := by
      rw [mul_add, ← mul_div_assoc]
      linarith
    have hwI : (a3 (0, .A) - a4 (0, .A)) + (1 / 2 : ℝ) * (a3 (1, .A) - a4 (1, .A)) =
        (3 / 2 : ℝ) * (vI (0, .A) + vI (0, .A) / ((vR (0, .A)) ^ 2 + (vI (0, .A)) ^ 2)) := by
      rw [mul_add, ← mul_div_assoc]
      linarith
    set s0 := (vR (0, .A)) ^ 2 + (vI (0, .A)) ^ 2
    have hsq : (9 : ℝ) ≤
        ((a1 (0, .A) - a2 (0, .A)) + (1 / 2 : ℝ) * (a1 (1, .A) - a2 (1, .A))) ^ 2 +
        ((a3 (0, .A) - a4 (0, .A)) + (1 / 2 : ℝ) * (a3 (1, .A) - a4 (1, .A))) ^ 2 := by
      rw [hwR, hwI]
      have hid : ((3 / 2 : ℝ) * (vR (0, .A) + vR (0, .A) / s0)) ^ 2 +
          ((3 / 2 : ℝ) * (vI (0, .A) + vI (0, .A) / s0)) ^ 2 =
          (9 : ℝ) + (9 / 4 : ℝ) * ((s0 - 1) ^ 2 / s0) := by
        have hv : (vR (0, .A)) ^ 2 + (vI (0, .A)) ^ 2 = s0 := rfl
        field_simp [hs_pos.ne']; nlinarith [hv]
      rw [hid]
      have hnn : 0 ≤ (9 / 4 : ℝ) * ((s0 - 1) ^ 2 / s0) := by positivity
      linarith
    have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
      ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hy)).2.2.2
    have hR0 : |a1 (0, .A) - a2 (0, .A)| ≤ a1 (0, .A) + a2 (0, .A) :=
      abs_le.2 ⟨by linarith [hnn.1 (0, .A), hnn.2.1 (0, .A)],
        by linarith [hnn.1 (0, .A), hnn.2.1 (0, .A)]⟩
    have hR1 : |a1 (1, .A) - a2 (1, .A)| ≤ a1 (1, .A) + a2 (1, .A) :=
      abs_le.2 ⟨by linarith [hnn.1 (1, .A), hnn.2.1 (1, .A)],
        by linarith [hnn.1 (1, .A), hnn.2.1 (1, .A)]⟩
    have hI0 : |a3 (0, .A) - a4 (0, .A)| ≤ a3 (0, .A) + a4 (0, .A) :=
      abs_le.2 ⟨by linarith [hnn.2.2.1 (0, .A), hnn.2.2.2 (0, .A)],
        by linarith [hnn.2.2.1 (0, .A), hnn.2.2.2 (0, .A)]⟩
    have hI1 : |a3 (1, .A) - a4 (1, .A)| ≤ a3 (1, .A) + a4 (1, .A) :=
      abs_le.2 ⟨by linarith [hnn.2.2.1 (1, .A), hnn.2.2.2 (1, .A)],
        by linarith [hnn.2.2.1 (1, .A), hnn.2.2.2 (1, .A)]⟩
    have hwr : |(a1 (0, .A) - a2 (0, .A)) + (1 / 2 : ℝ) * (a1 (1, .A) - a2 (1, .A))| ≤
        a1 (0, .A) + a2 (0, .A) + (a1 (1, .A) + a2 (1, .A)) := by
      have h1 := abs_add_le (a1 (0, .A) - a2 (0, .A)) ((1 / 2 : ℝ) * (a1 (1, .A) - a2 (1, .A)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith [abs_nonneg (a1 (1, .A) - a2 (1, .A))]
    have hwi : |(a3 (0, .A) - a4 (0, .A)) + (1 / 2 : ℝ) * (a3 (1, .A) - a4 (1, .A))| ≤
        a3 (0, .A) + a4 (0, .A) + (a3 (1, .A) + a4 (1, .A)) := by
      have h1 := abs_add_le (a3 (0, .A) - a4 (0, .A)) ((1 / 2 : ℝ) * (a3 (1, .A) - a4 (1, .A)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith [abs_nonneg (a3 (1, .A) - a4 (1, .A))]
    have hpart_le :
        a1 (0, .A) + a2 (0, .A) + a3 (0, .A) + a4 (0, .A) +
          (a1 (1, .A) + a2 (1, .A) + a3 (1, .A) + a4 (1, .A)) ≤
        splitL1Obj a1 a2 a3 a4 := by
      rw [splitL1Obj_def, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp_rw [ThreePhase.sum_eq]
      have hB0 : 0 ≤ a1 (0, .B) + a2 (0, .B) + a3 (0, .B) + a4 (0, .B) := by
        linarith [hnn.1 (0, .B), hnn.2.1 (0, .B), hnn.2.2.1 (0, .B), hnn.2.2.2 (0, .B)]
      have hC0 : 0 ≤ a1 (0, .C) + a2 (0, .C) + a3 (0, .C) + a4 (0, .C) := by
        linarith [hnn.1 (0, .C), hnn.2.1 (0, .C), hnn.2.2.1 (0, .C), hnn.2.2.2 (0, .C)]
      have hB1 : 0 ≤ a1 (1, .B) + a2 (1, .B) + a3 (1, .B) + a4 (1, .B) := by
        linarith [hnn.1 (1, .B), hnn.2.1 (1, .B), hnn.2.2.1 (1, .B), hnn.2.2.2 (1, .B)]
      have hC1 : 0 ≤ a1 (1, .C) + a2 (1, .C) + a3 (1, .C) + a4 (1, .C) := by
        linarith [hnn.1 (1, .C), hnn.2.1 (1, .C), hnn.2.2.1 (1, .C), hnn.2.2.2 (1, .C)]
      linarith
    have hsqrt3 : (3 : ℝ) ≤
        |(a1 (0, .A) - a2 (0, .A)) + (1 / 2 : ℝ) * (a1 (1, .A) - a2 (1, .A))| +
        |(a3 (0, .A) - a4 (0, .A)) + (1 / 2 : ℝ) * (a3 (1, .A) - a4 (1, .A))| := by
      have h1 : (3 : ℝ) ≤ Real.sqrt (
          ((a1 (0, .A) - a2 (0, .A)) + (1 / 2 : ℝ) * (a1 (1, .A) - a2 (1, .A))) ^ 2 +
          ((a3 (0, .A) - a4 (0, .A)) + (1 / 2 : ℝ) * (a3 (1, .A) - a4 (1, .A))) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by linarith)
      exact h1.trans (phasorMag_le_abs_add_abs _ _)
    linarith
  have hobj : splitL1Obj spIfRPos 0 0 0 = 3 := by
    rw [splitL1Obj_def, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [ThreePhase.sum_eq]
    norm_num [spIfRPos]
  have hmin : IsMinOn (splitL1PQNLP spNet).obj
      {y | IsSplitL1PQFeasible spNet y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}
      (spIfRPos, 0, 0, 0, spVR, 0) := fun y hy ↦ by
    simpa [splitL1PQNLP_obj, hobj] using hlb y hy
  let muRP : Fin 2 × ThreePhase → ℝ := fun p ↦ 1 - spLamR p
  let muRN : Fin 2 × ThreePhase → ℝ := fun p ↦ 1 + spLamR p
  have hbr : IsRepairedSplitL1BranchStationary spLamR 0 muRP muRN (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [isRepairedSplitL1BranchStationary_iff]
    exact ⟨fun p ↦ by dsimp [muRP]; ring, fun p ↦ by dsimp [muRN]; ring,
      fun p ↦ by simp, fun p ↦ by simp⟩
  have hmu_nn : ∀ p, 0 ≤ muRP p ∧ 0 ≤ muRN p ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 := fun ⟨k, φ⟩ ↦ by
    fin_cases k <;> cases φ <;> norm_num [muRP, muRN, spLamR]
  have hcomp : ∀ p, muRP p * spIfRPos p = 0 ∧ muRN p * (0 : ℝ) = 0 ∧
      (1 : ℝ) * 0 = 0 ∧ (1 : ℝ) * 0 = 0 := fun ⟨k, φ⟩ ↦ by
    fin_cases k <;> cases φ <;> norm_num [muRP, muRN, spLamR, spIfRPos]
  have hstat : IsPQNetworkStationary spNet spVR 0 spLamR 0 := by
    rw [isPQNetworkStationary_iff]
    refine ⟨funext fun ⟨k, φ⟩ ↦ ?_, funext fun ⟨k, φ⟩ ↦ ?_⟩
    · rw [spNet, hGt, hBt]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.mul_apply, spG_mulVec_eval, spB_mulVec_eval,
        nonlinearCurrentRealDerivVR_apply, nonlinearCurrentImagDerivVR_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [spVR, spLamR]
    · rw [spNet, hGt, hBt]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, spG_mulVec_eval,
        spB_mulVec_eval, nonlinearCurrentRealDerivVI_apply, nonlinearCurrentImagDerivVI_apply,
        voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [spVR, spLamR]
  have hkkt : (splitL1PQNLP spNet).IsKKTPoint (spIfRPos, 0, 0, 0, spVR, 0)
      (Sum.elim (-spLamR) (-(0 : Fin 2 × ThreePhase → ℝ)))
      (splitBranchVec muRP muRN (fun _ ↦ 1) (fun _ ↦ 1)) :=
    (isKKTPoint_splitL1PQNLP_iff spNet hV spLamR 0 muRP muRN
      (fun _ ↦ 1) (fun _ ↦ 1)).2 ⟨hfeas, hmu_nn, hcomp, hbr, hstat⟩
  have hint1 : ∀ φ : ThreePhase, |spLamR (1, φ)| < 1 ∧ |(0 : Fin 2 × ThreePhase → ℝ) (1, φ)| < 1 :=
    fun φ ↦ by cases φ <;> norm_num [spLamR]
  obtain ⟨_, hmax1, hrest1⟩ :=
    maxPhaseCurrentMag_eq_zero_and_restoredNetwork_eq_of_strict_interior_dual
      spNet hbr hcomp hint1
  have hmax0 : maxPhaseCurrentMag (spIfRPos - 0) (0 - 0) 0 = 3 := by
    refine le_antisymm ((maxPhaseCurrentMag_le_iff _ _ 0).2 fun φ ↦ ?_) ?_
    · rw [phasorMag_def, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      refine Real.sqrt_le_sqrt ?_
      cases φ <;> norm_num [spIfRPos]
    · have hA : phasorMag ((spIfRPos - (0 : Fin 2 × ThreePhase → ℝ)) (0, .A))
          (((0 : Fin 2 × ThreePhase → ℝ) - 0) (0, .A)) = 3 := by
        rw [phasorMag_def, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply]
        rw [show (spIfRPos (0, .A) - 0) ^ 2 + (0 - 0 : ℝ) ^ 2 = 3 ^ 2 by norm_num [spIfRPos],
          Real.sqrt_sq (by norm_num)]
      exact hA.symm.trans_le (phasorMag_le_maxPhaseCurrentMag (spIfRPos - 0) (0 - 0) 0 .A)
  have hcount : thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
      (spIfRPos - 0) (0 - 0) = 1 := by
    rw [thresholdedInfeasibleNodeCount_def]
    have hset : @Finset.filter (Fin 2)
        (fun b ↦ defaultInfeasibilityThreshold < maxPhaseCurrentMag (spIfRPos - 0) (0 - 0) b)
        (Classical.decPred _) Finset.univ = {0} := by
      have hmax0' : maxPhaseCurrentMag spIfRPos 0 0 = 3 := by
        simpa only [sub_zero] using hmax0
      have h0eq : (fun _ : Fin 2 × ThreePhase ↦ (0 : ℝ)) = 0 := rfl
      have hmax1' : maxPhaseCurrentMag spIfRPos 0 1 = 0 := by
        simpa only [h0eq, sub_zero] using hmax1
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        sub_zero]
      fin_cases b <;> dsimp only
      · change defaultInfeasibilityThreshold < maxPhaseCurrentMag spIfRPos 0 0 ↔ (0 : Fin 2) = 0
        rw [hmax0', defaultInfeasibilityThreshold_def]; norm_num
      · change defaultInfeasibilityThreshold < maxPhaseCurrentMag spIfRPos 0 1 ↔ (1 : Fin 2) = 0
        rw [hmax1', defaultInfeasibilityThreshold_def]; norm_num
    rw [hset, Finset.card_singleton]
  exact ⟨spNet, spIfRPos, 0, 0, 0, spVR, 0, spLamR, 0, muRP, muRN, fun _ ↦ 1, fun _ ↦ 1,
    hGt, hBt, spG_passive, by norm_num [spNet, spG, spChain2], by norm_num [spNet, spG, spChain2],
    by norm_num [spNet, spB, spChain2], by norm_num [spNet, spB, spChain2], hPsum,
    not_exists_isPQTPFSolution_of_pos_sum_activePower hBt spG_passive hPsum,
    hfeas, hmin, hkkt, by norm_num [spLamR], hint1, hmax0, hmax1, hcount,
    isPQTPFSolution_restoredNetwork_of_isSplitL1PQFeasible spNet hfeas, hrest1⟩

private noncomputable def pertG : Matrix (Fin 2 × ThreePhase) (Fin 2 × ThreePhase) ℝ :=
  Matrix.of fun p q : Fin 2 × ThreePhase ↦
    match p.2, q.2 with
    | .A, .A =>
        if p.1 = 0 ∧ q.1 = 0 then (3 / 8 : ℝ) + 1 / 10000
        else if p.1 = 1 ∧ q.1 = 1 then 3 / 16
        else -1 / 4
    | .B, .B => (1 / 8 : ℝ) * spChain2 p.1 q.1
    | .C, .C => (1 / 8 : ℝ) * spChain2 p.1 q.1
    | .B, .C => if p.1 = q.1 then 1 / 8 else 0
    | .C, .B => if p.1 = q.1 then 1 / 8 else 0
    | _, _ => 0

private noncomputable def pertNet : ACNetwork (Fin 2 × ThreePhase) where
  conductance := pertG
  susceptance := spB
  activePower := fun p ↦ match p.2 with
    | .A => if p.1 = 0 then -(1 / 8 : ℝ) + 1 / 10000 else 1 / 16
    | .B => -1 / 4
    | .C => -1 / 4
  reactivePower := fun p ↦ match p.2 with
    | .A => 0
    | .B => -3 / 8
    | .C => -5 / 8

private noncomputable def pertIfRPos : Fin 2 × ThreePhase → ℝ := fun p ↦
  if p = (0, .A) then 1 / 5000 else 0

private noncomputable def pertLamR : Fin 2 × ThreePhase → ℝ := fun p ↦
  match p.1, p.2 with | 0, .A => 1 / 4 | 1, .A => 1 / 2 | _, _ => 0

private lemma pertG_mulVec_eval (u : Fin 2 × ThreePhase → ℝ) (k : Fin 2) (φ : ThreePhase) :
    (pertG *ᵥ u) (k, φ) =
      match k, φ with
      | 0, .A => ((3 / 8 : ℝ) + 1 / 10000) * u (0, .A) - (1 / 4 : ℝ) * u (1, .A)
      | 1, .A => -(1 / 4 : ℝ) * u (0, .A) + (3 / 16 : ℝ) * u (1, .A)
      | 0, .B => (1 / 4 : ℝ) * u (0, .B) - (1 / 8 : ℝ) * u (1, .B) + (1 / 8 : ℝ) * u (0, .C)
      | 1, .B => -(1 / 8 : ℝ) * u (0, .B) + (1 / 4 : ℝ) * u (1, .B) + (1 / 8 : ℝ) * u (1, .C)
      | 0, .C => (1 / 4 : ℝ) * u (0, .C) - (1 / 8 : ℝ) * u (1, .C) + (1 / 8 : ℝ) * u (0, .B)
      | 1, .C => -(1 / 8 : ℝ) * u (0, .C) + (1 / 4 : ℝ) * u (1, .C) + (1 / 8 : ℝ) * u (1, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [ThreePhase.sum_eq]
  fin_cases k <;> cases φ <;> simp [pertG, spChain2] <;> ring

private lemma pertG_passive (u : Fin 2 × ThreePhase → ℝ) : 0 ≤ u ⬝ᵥ (pertG *ᵥ u) := by
  have hid : u ⬝ᵥ (pertG *ᵥ u) =
      (1 / 24 : ℝ) * (u (0, .A)) ^ 2 + (1 / 10000 : ℝ) * (u (0, .A)) ^ 2 +
      (1 / 3 : ℝ) * (u (0, .A) - (3 / 4 : ℝ) * u (1, .A)) ^ 2 +
      (1 / 8 : ℝ) * ((u (0, .B) + u (0, .C)) ^ 2 + (u (1, .B) + u (1, .C)) ^ 2 +
        (u (0, .B) - u (1, .B)) ^ 2 + (u (0, .C) - u (1, .C)) ^ 2) := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [ThreePhase.sum_eq, pertG_mulVec_eval]
    ring
  rw [hid]; positivity

/-- **Concrete interior-point perturbed-KKT `(15)` and threshold elimination witness on a coupled
unbalanced three-phase network**: on `pertNet : ACNetwork (Fin 2 × ThreePhase)` (with passive
symmetric `conductance` and coupled symmetric `susceptance`), `(pertIfRPos, 0, 0, 0, fun _ ↦ 1,
0)` satisfies `IsSplitL1PQFeasible`, `IsPQNetworkStationary` with nonzero `pertLamR`,
`IsRepairedSplitL1BranchStationary`, dual nonnegativity, strict interior dual margin `δ = 1 / 2`,
positive complementary slackness perturbation `ε = 3 / 20000 < δ * defaultInfeasibilityThreshold`,
and `thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold = 0`. -/
theorem exists_perturbed_kkt_zero_threshold_witness_threePhase :
    ∃ (net : ACNetwork (Fin 2 × ThreePhase))
      (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg :
        Fin 2 × ThreePhase → ℝ)
      (δ ε : ℝ),
      net.conductance.transpose = net.conductance ∧
      net.susceptance.transpose = net.susceptance ∧
      (∀ u : Fin 2 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u)) ∧
      0 < δ ∧ 0 < ε ∧ ε < δ * defaultInfeasibilityThreshold ∧
      ifRPos ≠ 0 ∧ lamR ≠ 0 ∧
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      IsPQNetworkStationary net vR vI lamR lamI ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      (∀ i, |lamR i| ≤ 1 - δ ∧ |lamI i| ≤ 1 - δ) ∧
      perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε ∧
      thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
        (ifRPos - ifRNeg) (ifIPos - ifINeg) = 0 := by
  have hGt : pertG.transpose = pertG := by
    ext ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩
    rw [Matrix.transpose_apply]
    fin_cases k₁ <;> fin_cases k₂ <;> cases φ₁ <;> cases φ₂ <;> simp [pertG, spChain2]
  have hBt : spB.transpose = spB := by
    ext ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩
    rw [Matrix.transpose_apply]
    fin_cases k₁ <;> fin_cases k₂ <;> cases φ₁ <;> cases φ₂ <;> simp [spB, spChain2]
  have hV : IsNonvanishingVoltage (fun _ : Fin 2 × ThreePhase ↦ (1 : ℝ)) 0 := fun _ ↦ by
    rw [voltageMagSq_apply]; norm_num
  have hfeas : IsSplitL1PQFeasible pertNet pertIfRPos 0 0 0 (fun _ ↦ 1) 0 := by
    rw [isSplitL1PQFeasible_iff, isSplitL1Feasible_iff]
    refine ⟨hV, ?_, ?_, fun ⟨k, φ⟩ ↦ by fin_cases k <;> cases φ <;> norm_num [pertIfRPos],
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · ext ⟨k, φ⟩
      rw [Pi.zero_apply, Pi.sub_apply, sub_zero, kclResidualReal_apply, pertNet, pertG_mulVec_eval,
        spB_mulVec_eval, nonlinearCurrentReal_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [pertIfRPos]
    · ext ⟨k, φ⟩
      rw [Pi.zero_apply, Pi.sub_apply, sub_zero, kclResidualImag_apply, pertNet, pertG_mulVec_eval,
        spB_mulVec_eval, nonlinearCurrentImag_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num
  have hstat : IsPQNetworkStationary pertNet (fun _ ↦ 1) 0 pertLamR 0 := by
    rw [isPQNetworkStationary_iff]
    refine ⟨funext fun ⟨k, φ⟩ ↦ ?_, funext fun ⟨k, φ⟩ ↦ ?_⟩
    · rw [pertNet, hGt, hBt]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.mul_apply, pertG_mulVec_eval, spB_mulVec_eval,
        nonlinearCurrentRealDerivVR_apply, nonlinearCurrentImagDerivVR_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [pertLamR]
    · rw [pertNet, hGt, hBt]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, pertG_mulVec_eval,
        spB_mulVec_eval, nonlinearCurrentRealDerivVI_apply, nonlinearCurrentImagDerivVI_apply,
        voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [pertLamR]
  let muRP : Fin 2 × ThreePhase → ℝ := fun p ↦ 1 - pertLamR p
  let muRN : Fin 2 × ThreePhase → ℝ := fun p ↦ 1 + pertLamR p
  have hbr : IsRepairedSplitL1BranchStationary pertLamR 0 muRP muRN (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [isRepairedSplitL1BranchStationary_iff]
    exact ⟨fun p ↦ by dsimp [muRP]; ring, fun p ↦ by dsimp [muRN]; ring,
      fun p ↦ by simp, fun p ↦ by simp⟩
  have hmu_nn : ∀ p, 0 ≤ muRP p ∧ 0 ≤ muRN p ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 := fun ⟨k, φ⟩ ↦ by
    fin_cases k <;> cases φ <;> norm_num [muRP, muRN, pertLamR]
  have hf_nn : ∀ p, 0 ≤ pertIfRPos p ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 := fun ⟨k, φ⟩ ↦ by
    fin_cases k <;> cases φ <;> norm_num [pertIfRPos]
  have hmargin : ∀ p, |pertLamR p| ≤ 1 - (1 / 2 : ℝ) ∧
      |(0 : Fin 2 × ThreePhase → ℝ) p| ≤ 1 - (1 / 2 : ℝ) := fun ⟨k, φ⟩ ↦ by
    fin_cases k <;> cases φ <;> norm_num [pertLamR]
  have hpert : perturbedComplSlackness muRP muRN (fun _ ↦ 1) (fun _ ↦ 1) pertIfRPos 0 0 0 =
      3 / 20000 := by
    simp only [perturbedComplSlackness_def, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, ThreePhase.sum_eq]
    norm_num [muRP, muRN, pertLamR, pertIfRPos]
  have hcount := thresholdedInfeasibleNodeCount_eq_zero_of_perturbedComplSlackness
    (εIf := defaultInfeasibilityThreshold) (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [defaultInfeasibilityThreshold_def]; norm_num)
    hbr hmu_nn hf_nn hmargin hpert
  exact ⟨pertNet, pertIfRPos, 0, 0, 0, fun _ ↦ 1, 0, pertLamR, 0, muRP, muRN,
    fun _ ↦ 1, fun _ ↦ 1, 1 / 2, 3 / 20000, hGt, hBt, pertG_passive,
    by norm_num, by norm_num, by rw [defaultInfeasibilityThreshold_def]; norm_num,
    fun h ↦ by have h0 := congr_fun h (0, .A); norm_num [pertIfRPos] at h0,
    fun h ↦ by have h0 := congr_fun h (0, .A); norm_num [pertLamR] at h0,
    hfeas, hstat, hbr, hmu_nn, hmargin, hpert, hcount⟩

end SparsityWitnesses

end Papers.arxiv_2110_11244
