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

public import Papers.arxiv_2110_11244.FourBusNetworks
public import Papers.arxiv_2110_11244.L1Formulation

/-!
# Three-Phase Infeasibility Analysis: 4-Bus $L_1$ Localization vs. Least-Squares Spread

Exact global optimality and thresholded nodal support theorems on `overloadedFourBusNet`
contrasting $L_1$-norm localization against least-squares spreading:

1. **Exact $L_1$-TPIA optimal value & 1-of-4 node localization**: both `l1NormPQNLP` and
   `splitL1PQNLP` on `overloadedFourBusNet` attain exact global minimum value `5 / 2`, and every
   global minimizer on the nonvanishing-voltage feasible set localizes nonzero infeasibility
   currents strictly to node `0`
   (`thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold = 1`).
2. **Exact least-squares TPIA optimal value & all-4-of-4 node spread**: `leastSquaresPQNLP` on
   `overloadedFourBusNet` attains exact global minimum value `5 / 3`, and every global minimizer
   spreads nonzero infeasibility currents `(4 - k) / 3` across all four nodes
   (`thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold = 4`).

## Main declarations

- `Papers.arxiv_2110_11244.fourBusL1IfR`, `Papers.arxiv_2110_11244.fourBusL1IfI`,
  `Papers.arxiv_2110_11244.fourBusL1VR`, `Papers.arxiv_2110_11244.fourBusL1VI`
- `Papers.arxiv_2110_11244.fourBusL1_l1NormPQNLP_min`,
  `Papers.arxiv_2110_11244.fourBusL1_splitL1PQNLP_min`
- `Papers.arxiv_2110_11244.overloadedFourBusNet_l1NormPQNLP_localization`,
  `Papers.arxiv_2110_11244.overloadedFourBusNet_splitL1PQNLP_localization`
- `Papers.arxiv_2110_11244.fourBusL2IfR`, `Papers.arxiv_2110_11244.fourBusL2IfI`,
  `Papers.arxiv_2110_11244.fourBusL2VR`, `Papers.arxiv_2110_11244.fourBusL2VI`
- `Papers.arxiv_2110_11244.fourBusL2_leastSquaresPQNLP_min`,
  `Papers.arxiv_2110_11244.overloadedFourBusNet_leastSquaresPQNLP_spread`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (lines 4, 60, 71) and `Results.tex` (lines 65–69): $L_1$-norm localization to
  a single weak bus vs. least-squares spreading of infeasibility currents across all coupled nodes
  with threshold `\epsilon_{If} = 1\text{e-}3`.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 4. Exact L1-TPIA Optimality and 1-of-4 Node Localization -/

/-- Canonical $L_1$-TPIA optimal slack real current vector on `overloadedFourBusNet`, supported
solely at `(0, .A)` with value `5 / 2`. -/
@[expose] noncomputable def fourBusL1IfR : Fin 4 × ThreePhase → ℝ :=
  fun p ↦ if p = (0, .A) then 5 / 2 else 0

/-- Definitional unfolding of `fourBusL1IfR`. -/
theorem fourBusL1IfR_def :
    fourBusL1IfR = fun p ↦ if p = (0, .A) then 5 / 2 else 0 := rfl

/-- Canonical $L_1$-TPIA optimal slack imaginary current vector (`0`) on `overloadedFourBusNet`. -/
@[expose] def fourBusL1IfI : Fin 4 × ThreePhase → ℝ := 0

/-- Definitional unfolding of `fourBusL1IfI`. -/
theorem fourBusL1IfI_def : fourBusL1IfI = 0 := rfl

/-- Canonical $L_1$-TPIA optimal real voltage profile on `overloadedFourBusNet`, strictly
positive at all twelve node-phase coordinates. -/
@[expose] noncomputable def fourBusL1VR : Fin 4 × ThreePhase → ℝ :=
  fun p ↦ if p.2 = .A then (4 - (p.1 : ℝ)) / 4 else 1

/-- Definitional unfolding of `fourBusL1VR`. -/
theorem fourBusL1VR_def :
    fourBusL1VR = fun p ↦ if p.2 = .A then (4 - (p.1 : ℝ)) / 4 else 1 := rfl

/-- Canonical $L_1$-TPIA optimal imaginary voltage profile (`0`) on `overloadedFourBusNet`. -/
@[expose] def fourBusL1VI : Fin 4 × ThreePhase → ℝ := 0

/-- Definitional unfolding of `fourBusL1VI`. -/
theorem fourBusL1VI_def : fourBusL1VI = 0 := rfl

/-- Strict positivity of `fourBusL1VR`. -/
theorem fourBusL1VR_pos (i : Fin 4 × ThreePhase) : 0 < fourBusL1VR i := by
  rcases i with ⟨k, φ⟩; cases φ <;> fin_cases k <;> norm_num [fourBusL1VR_def]

private lemma overloaded_l1_chain {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI) :
    let SR := ∑ k : Fin 4, phaseAWeight k * ifR (k, .A)
    let SI := ∑ k : Fin 4, phaseAWeight k * ifI (k, .A)
    (5 / 2 : ℝ) ≤ Real.sqrt (SR ^ 2 + SI ^ 2) ∧
    Real.sqrt (SR ^ 2 + SI ^ 2) ≤ |SR| + |SI| ∧
    |SR| + |SI| ≤ ∑ k : Fin 4, phaseAWeight k * (|ifR (k, .A)| + |ifI (k, .A)|) ∧
    ∑ k : Fin 4, phaseAWeight k * (|ifR (k, .A)| + |ifI (k, .A)|) ≤
      ∑ k : Fin 4, (|ifR (k, .A)| + |ifI (k, .A)|) ∧
    ∑ k : Fin 4, (|ifR (k, .A)| + |ifI (k, .A)|) ≤ l1NormObj ifR ifI := by
  have hsq := overloaded_phaseA_weighted_sq_ge hfeas
  set SR := ∑ k : Fin 4, phaseAWeight k * ifR (k, .A)
  set SI := ∑ k : Fin 4, phaseAWeight k * ifI (k, .A)
  have h1 : (5 / 2 : ℝ) ≤ Real.sqrt (SR ^ 2 + SI ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (SR ^ 2 + SI ^ 2) ≤ |SR| + |SI| := by
    rw [Real.sqrt_le_left (add_nonneg (abs_nonneg SR) (abs_nonneg SI))]
    have hcross : 0 ≤ 2 * (|SR| * |SI|) := by positivity
    calc SR ^ 2 + SI ^ 2 = |SR| ^ 2 + |SI| ^ 2 := by rw [sq_abs, sq_abs]
      _ ≤ |SR| ^ 2 + 2 * (|SR| * |SI|) + |SI| ^ 2 := by linarith
      _ = (|SR| + |SI|) ^ 2 := by ring
  have h3 : |SR| + |SI| ≤ ∑ k : Fin 4, phaseAWeight k * (|ifR (k, .A)| + |ifI (k, .A)|) := by
    have hR : |SR| ≤ ∑ k : Fin 4, phaseAWeight k * |ifR (k, .A)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (phaseAWeight_nonneg k)]
    have hI : |SI| ≤ ∑ k : Fin 4, phaseAWeight k * |ifI (k, .A)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (phaseAWeight_nonneg k)]
    simp_rw [mul_add, Finset.sum_add_distrib]; linarith
  have h4 : ∑ k : Fin 4, phaseAWeight k * (|ifR (k, .A)| + |ifI (k, .A)|) ≤
      ∑ k : Fin 4, (|ifR (k, .A)| + |ifI (k, .A)|) :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) (phaseAWeight_le_one k)
  have h5 : ∑ k : Fin 4, (|ifR (k, .A)| + |ifI (k, .A)|) ≤ l1NormObj ifR ifI := by
    rw [l1NormObj_def, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp_rw [ThreePhase.sum_eq, Finset.sum_add_distrib]
    have hB : 0 ≤ (∑ k : Fin 4, |ifR (k, .B)|) + (∑ k : Fin 4, |ifI (k, .B)|) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hC : 0 ≤ (∑ k : Fin 4, |ifR (k, .C)|) + (∑ k : Fin 4, |ifI (k, .C)|) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma overloaded_l1NormObj_ge {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI) :
    (5 / 2 : ℝ) ≤ l1NormObj ifR ifI := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := overloaded_l1_chain hfeas; linarith

private lemma fourBus_feasible_of_phaseA_kcl {ifR ifI vR : Fin 4 × ThreePhase → ℝ}
    (hvpos : ∀ i, 0 < vR i) (hvRB : ∀ k, vR (k, .B) = 1) (hvRC : ∀ k, vR (k, .C) = 1)
    (hifI : ifI = 0) (hifRBC : ∀ k, ifR (k, .B) = 0 ∧ ifR (k, .C) = 0)
    (hA : ∀ k : Fin 4,
      (∑ j : Fin 4, chainG k j * vR (j, .A)) +
        (if k = 0 then (5 / 4 : ℝ) / vR (0, .A) else 0) - ifR (k, .A) = 0) :
    IsNonvanishingVoltage vR 0 ∧ IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR 0 := by
  have hV : IsNonvanishingVoltage vR 0 :=
    (isNonvanishingVoltage_iff_ne_zero _ _).2 fun i ↦ Or.inl (hvpos i).ne'
  have hBC := phaseBC_kcl_zero_of_flat (net := overloadedFourBusNet) rfl rfl
    (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
    (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl) hvRB hvRC
  rw [isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff]
  refine ⟨hV, hV, ?_, ?_⟩
  · ext ⟨i, φ⟩; rw [Pi.zero_apply, Pi.sub_apply]
    cases φ
    · rw [kclResidualReal_apply, overloaded_G_eq, overloaded_B_eq, fourBusG_mulVec_A,
        fourBusB_mulVec_A, sub_zero, nonlinearCurrentReal_apply, voltageMagSq_apply,
        overloaded_PA i, overloaded_QA i]
      simp only [Pi.zero_apply, zero_mul, add_zero, sq]
      by_cases hi : i = 0
      · subst hi; simpa [mul_div_mul_right _ _ (hvpos (0, .A)).ne'] using hA 0
      · simpa [hi] using hA i
    · rw [(hBC.1 i).1, (hifRBC i).1, sub_zero]
    · rw [(hBC.2 i).1, (hifRBC i).2, sub_zero]
  · ext ⟨i, φ⟩; rw [Pi.zero_apply, Pi.sub_apply, hifI, Pi.zero_apply, sub_zero]
    cases φ
    · rw [kclResidualImag_apply, overloaded_G_eq, overloaded_B_eq, fourBusG_mulVec_A,
        fourBusB_mulVec_A, zero_add, nonlinearCurrentImag_apply, voltageMagSq_apply,
        overloaded_PA i, overloaded_QA i]
      simp
    · exact (hBC.1 i).2
    · exact (hBC.2 i).2

/-- Feasibility of the canonical $L_1$ 4-bus solution. -/
theorem fourBusL1_feasible_aux :
    IsNonvanishingVoltage fourBusL1VR fourBusL1VI ∧
    IsL2PQTPIAFeasible overloadedFourBusNet fourBusL1IfR fourBusL1IfI fourBusL1VR fourBusL1VI := by
  simpa only [fourBusL1VI_def] using
    fourBus_feasible_of_phaseA_kcl fourBusL1VR_pos (fun _ ↦ rfl) (fun _ ↦ rfl)
      fourBusL1IfI_def (fun _ ↦ ⟨by simp [fourBusL1IfR_def], by simp [fourBusL1IfR_def]⟩)
      fun k ↦ by
        fin_cases k <;> simp [chainG_def, Fin.sum_univ_four, fourBusL1VR_def, fourBusL1IfR_def] <;>
          norm_num

/-- `(fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI)` has strictly positive voltages,
satisfies `l1NormPQNLP` feasibility on `overloadedFourBusNet`, achieves exact objective value
`5 / 2`, and globally minimizes `(l1NormPQNLP overloadedFourBusNet).obj` over the nonvanishing-
voltage feasible set. -/
theorem fourBusL1_l1NormPQNLP_min :
    (∀ i, 0 < fourBusL1VR i) ∧
    IsL2PQTPIAFeasible overloadedFourBusNet fourBusL1IfR fourBusL1IfI fourBusL1VR fourBusL1VI ∧
    (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) ∈
      (l1NormPQNLP overloadedFourBusNet).feasibleSet ∧
    (l1NormPQNLP overloadedFourBusNet).obj
      (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) = 5 / 2 ∧
    IsMinOn (l1NormPQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧ (l1NormPQNLP overloadedFourBusNet).IsFeasible x}
      (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) := by
  obtain ⟨hV, hfeas⟩ := fourBusL1_feasible_aux
  have hmem : (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) ∈
      (l1NormPQNLP overloadedFourBusNet).feasibleSet :=
    (NonlinearProgram.mem_feasibleSet_iff _).2
      ((isL2PQTPIAFeasible_iff_l1NormPQNLP_isFeasible overloadedFourBusNet hV).1 hfeas)
  have hobj : (l1NormPQNLP overloadedFourBusNet).obj
      (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) = 5 / 2 := by
    rw [l1NormPQNLP_obj, l1NormObj_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [ThreePhase.sum_eq, Fin.sum_univ_four]
    norm_num [fourBusL1IfR_def, fourBusL1IfI_def]
  refine ⟨fourBusL1VR_pos, hfeas, hmem, hobj, fun y hy ↦ ?_⟩
  change (l1NormPQNLP overloadedFourBusNet).obj
      (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) ≤
    (l1NormPQNLP overloadedFourBusNet).obj y
  rw [hobj, l1NormPQNLP_obj]
  exact overloaded_l1NormObj_ge
    ((isL2PQTPIAFeasible_iff_l1NormPQNLP_isFeasible overloadedFourBusNet hy.1).2 hy.2)

/-- `(fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI)` satisfies `IsSplitL1PQFeasible`
and globally minimizes `(splitL1PQNLP overloadedFourBusNet).obj` with value `5 / 2` over the
nonvanishing-voltage feasible set. -/
theorem fourBusL1_splitL1PQNLP_min :
    IsSplitL1PQFeasible overloadedFourBusNet fourBusL1IfR 0 fourBusL1IfI 0
      fourBusL1VR fourBusL1VI ∧
    (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) ∈
      (splitL1PQNLP overloadedFourBusNet).feasibleSet ∧
    (splitL1PQNLP overloadedFourBusNet).obj
      (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) = 5 / 2 ∧
    IsMinOn (splitL1PQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2 ∧
        (splitL1PQNLP overloadedFourBusNet).IsFeasible x}
      (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) := by
  obtain ⟨hV, hfeas⟩ := fourBusL1_feasible_aux
  have hsplit : IsSplitL1PQFeasible overloadedFourBusNet fourBusL1IfR 0 fourBusL1IfI 0
      fourBusL1VR fourBusL1VI := by
    rw [isSplitL1PQFeasible_iff, isSplitL1Feasible_iff]
    rw [isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff] at hfeas
    refine ⟨hfeas.1, by simpa only [sub_zero] using hfeas.2.1,
      by simpa only [sub_zero] using hfeas.2.2, fun i ↦ ?_, fun _ ↦ le_rfl, fun i ↦ ?_,
      fun _ ↦ le_rfl⟩
    · by_cases hi : i = (0, .A) <;> simp [fourBusL1IfR_def, hi]; norm_num
    · simp [fourBusL1IfI_def]
  have hmem : (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) ∈
      (splitL1PQNLP overloadedFourBusNet).feasibleSet :=
    (NonlinearProgram.mem_feasibleSet_iff _).2
      ((isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible overloadedFourBusNet hV).1 hsplit)
  have hobj : (splitL1PQNLP overloadedFourBusNet).obj
      (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) = 5 / 2 := by
    rw [splitL1PQNLP_obj, splitL1Obj_def, Fintype.sum_prod_type]
    simp_rw [ThreePhase.sum_eq, Fin.sum_univ_four]
    norm_num [fourBusL1IfR_def, fourBusL1IfI_def]
  refine ⟨hsplit, hmem, hobj, fun y hy ↦ ?_⟩
  change (splitL1PQNLP overloadedFourBusNet).obj
      (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) ≤
    (splitL1PQNLP overloadedFourBusNet).obj y
  rw [hobj, splitL1PQNLP_obj]
  have hyS := (isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible overloadedFourBusNet hy.1).2 hy.2
  have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
    ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hyS)).2.2.2
  exact (overloaded_l1NormObj_ge (isL2PQTPIAFeasible_of_isSplitL1PQFeasible hyS)).trans
    (l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)

private lemma four_abs_eq_zero {a b c d : ℝ} (h : |a| + |b| + |c| + |d| = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha := abs_nonneg a; have hb := abs_nonneg b
  have hc := abs_nonneg c; have hd := abs_nonneg d
  exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith),
    abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩

private lemma overloaded_l1_BC_zero {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI)
    (hle : l1NormObj ifR ifI ≤ 5 / 2) :
    ∀ k : Fin 4, ∀ φ : ThreePhase, φ ≠ .A → ifR (k, φ) = 0 ∧ ifI (k, φ) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := overloaded_l1_chain hfeas
  simp_rw [Finset.sum_add_distrib] at h4
  rw [l1NormObj_def, ← Finset.sum_add_distrib, Fintype.sum_prod_type] at hle h5
  simp_rw [ThreePhase.sum_eq, Finset.sum_add_distrib] at hle h5
  have hsum_zero : ∑ k : Fin 4,
      (|ifR (k, .B)| + |ifI (k, .B)| + |ifR (k, .C)| + |ifI (k, .C)|) = 0 := by
    simp_rw [Finset.sum_add_distrib]; linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at hsum_zero
  intro k φ hφ
  obtain ⟨hBR, hBI, hCR, hCI⟩ := four_abs_eq_zero (hsum_zero k (Finset.mem_univ k))
  cases φ
  · exact absurd rfl hφ
  · exact ⟨hBR, hBI⟩
  · exact ⟨hCR, hCI⟩

private lemma overloaded_l1_localization_aux {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI)
    (hle : l1NormObj ifR ifI ≤ 5 / 2) :
    l1NormObj ifR ifI = 5 / 2 ∧
    (∀ b : Fin 4, b ≠ 0 → maxPhaseCurrentMag ifR ifI b = 0) ∧
    (∀ φ : ThreePhase, φ ≠ .A → ifR (0, φ) = 0 ∧ ifI (0, φ) = 0) ∧
    phasorMag (ifR (0, .A)) (ifI (0, .A)) = 5 / 2 ∧
    maxPhaseCurrentMag ifR ifI 0 = 5 / 2 ∧
    thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold ifR ifI = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := overloaded_l1_chain hfeas
  have hobj_eq : l1NormObj ifR ifI = 5 / 2 := le_antisymm hle (by linarith)
  have hBC := overloaded_l1_BC_zero hfeas hle
  have hA_tail_zero : ∀ k : Fin 4, k ≠ 0 → ifR (k, .A) = 0 ∧ ifI (k, .A) = 0 := by
    have hdiff_zero : ∑ k : Fin 4, (1 - phaseAWeight k) * (|ifR (k, .A)| + |ifI (k, .A)|) = 0 := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.2 (phaseAWeight_le_one k))
        (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hdiff_zero
    intro k hk
    have hpos : 0 < 1 - phaseAWeight k := by
      fin_cases k
      · exact absurd rfl hk
      all_goals norm_num [phaseAWeight_def]
    have hsum0 : |ifR (k, .A)| + |ifI (k, .A)| = 0 :=
      (mul_eq_zero.1 (hdiff_zero k (Finset.mem_univ k))).resolve_left hpos.ne'
    exact ⟨abs_eq_zero.1 (by linarith [abs_nonneg (ifR (k, .A)), abs_nonneg (ifI (k, .A))]),
      abs_eq_zero.1 (by linarith [abs_nonneg (ifR (k, .A)), abs_nonneg (ifI (k, .A))])⟩
  have hmax_tail : ∀ b : Fin 4, b ≠ 0 → maxPhaseCurrentMag ifR ifI b = 0 := fun b hb ↦
    (maxPhaseCurrentMag_eq_zero_iff ifR ifI b).2 fun φ ↦
      if hφ : φ = .A then hφ ▸ hA_tail_zero b hb else hBC b φ hφ
  have hw0 : phaseAWeight 0 = 1 := by norm_num [phaseAWeight_def]
  have hSR0 : (∑ k : Fin 4, phaseAWeight k * ifR (k, .A)) = ifR (0, .A) := by
    rw [Fin.sum_univ_four]; simp [(hA_tail_zero 1 (by decide)).1,
      (hA_tail_zero 2 (by decide)).1, (hA_tail_zero 3 (by decide)).1, hw0]
  have hSI0 : (∑ k : Fin 4, phaseAWeight k * ifI (k, .A)) = ifI (0, .A) := by
    rw [Fin.sum_univ_four]; simp [(hA_tail_zero 1 (by decide)).2,
      (hA_tail_zero 2 (by decide)).2, (hA_tail_zero 3 (by decide)).2, hw0]
  have hmag0A : phasorMag (ifR (0, .A)) (ifI (0, .A)) = 5 / 2 := by
    rw [phasorMag_def, ← hSR0, ← hSI0]; linarith
  have hmax0 : maxPhaseCurrentMag ifR ifI 0 = 5 / 2 := by
    refine le_antisymm ((maxPhaseCurrentMag_le_iff ifR ifI 0).2 fun φ ↦ ?_)
      (hmag0A.symm.trans_le (phasorMag_le_maxPhaseCurrentMag ifR ifI 0 .A))
    cases φ
    · exact hmag0A.le
    · rw [(phasorMag_eq_zero_iff _ _).2 (hBC 0 .B (by decide))]; norm_num
    · rw [(phasorMag_eq_zero_iff _ _).2 (hBC 0 .C (by decide))]; norm_num
  have hcount : thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold ifR ifI = 1 := by
    rw [thresholdedInfeasibleNodeCount_def]
    have hset : @Finset.filter (Fin 4)
        (fun b ↦ defaultInfeasibilityThreshold < maxPhaseCurrentMag ifR ifI b)
        (Classical.decPred _) Finset.univ = {0} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases b
      · simp [hmax0, defaultInfeasibilityThreshold_def]; norm_num
      · simp [hmax_tail 1 (by decide), defaultInfeasibilityThreshold_pos.le]
      · simp [hmax_tail 2 (by decide), defaultInfeasibilityThreshold_pos.le]
      · simp [hmax_tail 3 (by decide), defaultInfeasibilityThreshold_pos.le]
    rw [hset, Finset.card_singleton]
  exact ⟨hobj_eq, hmax_tail, hBC 0, hmag0A, hmax0, hcount⟩

/-- **Universal $L_1$-TPIA localization on `overloadedFourBusNet`**: every global minimizer of
`l1NormPQNLP overloadedFourBusNet` on the nonvanishing-voltage feasible set attains value `5 / 2`,
has vanishing slack currents at nodes `1, 2, 3` and on phases `B, C` at node `0`, attains phasor
magnitude `5 / 2` at `(0, .A)`, and yields `thresholdedInfeasibleNodeCount = 1`. -/
theorem overloadedFourBusNet_l1NormPQNLP_localization {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI)
    (hmin : IsMinOn (l1NormPQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧ (l1NormPQNLP overloadedFourBusNet).IsFeasible x}
      (ifR, ifI, vR, vI)) :
    (l1NormPQNLP overloadedFourBusNet).obj (ifR, ifI, vR, vI) = 5 / 2 ∧
    (∀ b : Fin 4, b ≠ 0 → maxPhaseCurrentMag ifR ifI b = 0) ∧
    (∀ φ : ThreePhase, φ ≠ .A → ifR (0, φ) = 0 ∧ ifI (0, φ) = 0) ∧
    phasorMag (ifR (0, .A)) (ifI (0, .A)) = 5 / 2 ∧
    maxPhaseCurrentMag ifR ifI 0 = 5 / 2 ∧
    thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold ifR ifI = 1 := by
  have hmem_wit : (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI) ∈
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧
        (l1NormPQNLP overloadedFourBusNet).IsFeasible x} :=
    ⟨fourBusL1_feasible_aux.1,
      (NonlinearProgram.mem_feasibleSet_iff _).1 fourBusL1_l1NormPQNLP_min.2.2.1⟩
  have hle : l1NormObj ifR ifI ≤ 5 / 2 := by
    have h1 := hmin hmem_wit
    change (l1NormPQNLP overloadedFourBusNet).obj (ifR, ifI, vR, vI) ≤
      (l1NormPQNLP overloadedFourBusNet).obj (fourBusL1IfR, fourBusL1IfI, fourBusL1VR, fourBusL1VI)
      at h1
    rwa [fourBusL1_l1NormPQNLP_min.2.2.2.1, l1NormPQNLP_obj] at h1
  simpa only [l1NormPQNLP_obj] using overloaded_l1_localization_aux hfeas hle

/-- **Universal split-source $L_1$-TPIA localization on `overloadedFourBusNet`**: every global
minimizer of `splitL1PQNLP overloadedFourBusNet` on the nonvanishing-voltage feasible set attains
value `5 / 2`, annihilates all four split-source branches at nodes `1, 2, 3` and phases `B, C` at
node `0`, attains net phasor magnitude `5 / 2` at `(0, .A)`, and yields
`thresholdedInfeasibleNodeCount = 1`. -/
theorem overloadedFourBusNet_splitL1PQNLP_localization
    {ifRPos ifRNeg ifIPos ifINeg vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsSplitL1PQFeasible overloadedFourBusNet ifRPos ifRNeg ifIPos ifINeg vR vI)
    (hmin : IsMinOn (splitL1PQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2 ∧
        (splitL1PQNLP overloadedFourBusNet).IsFeasible x}
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) :
    (splitL1PQNLP overloadedFourBusNet).obj (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) = 5 / 2 ∧
    (∀ b : Fin 4, b ≠ 0 → maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b = 0) ∧
    (∀ b : Fin 4, b ≠ 0 → ∀ φ : ThreePhase,
      ifRPos (b, φ) = 0 ∧ ifRNeg (b, φ) = 0 ∧ ifIPos (b, φ) = 0 ∧ ifINeg (b, φ) = 0) ∧
    (∀ φ : ThreePhase, φ ≠ .A →
      ifRPos (0, φ) = 0 ∧ ifRNeg (0, φ) = 0 ∧ ifIPos (0, φ) = 0 ∧ ifINeg (0, φ) = 0) ∧
    phasorMag ((ifRPos - ifRNeg) (0, .A)) ((ifIPos - ifINeg) (0, .A)) = 5 / 2 ∧
    thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold
      (ifRPos - ifRNeg) (ifIPos - ifINeg) = 1 := by
  have hmem_wit : (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) ∈
      {x | IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2 ∧
        (splitL1PQNLP overloadedFourBusNet).IsFeasible x} :=
    ⟨fourBusL1_feasible_aux.1,
      (NonlinearProgram.mem_feasibleSet_iff _).1 fourBusL1_splitL1PQNLP_min.2.1⟩
  have hle_split : splitL1Obj ifRPos ifRNeg ifIPos ifINeg ≤ 5 / 2 := by
    have h1 := hmin hmem_wit
    change (splitL1PQNLP overloadedFourBusNet).obj (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) ≤
      (splitL1PQNLP overloadedFourBusNet).obj
        (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI) at h1
    rwa [fourBusL1_splitL1PQNLP_min.2.2.1, splitL1PQNLP_obj] at h1
  have hnn := ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
    ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas)).2.2.2
  have hL2 := isL2PQTPIAFeasible_of_isSplitL1PQFeasible hfeas
  have hsub_le := l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2
  obtain ⟨hl1_eq, hmax_tail, h0BC, hmag0A, _, hcount⟩ :=
    overloaded_l1_localization_aux hL2 (hsub_le.trans hle_split)
  have hsplit_eq : splitL1Obj ifRPos ifRNeg ifIPos ifINeg = 5 / 2 := by linarith
  have hpt_eq : ∀ p : Fin 4 × ThreePhase,
      |(ifRPos - ifRNeg) p| + |(ifIPos - ifINeg) p| =
        ifRPos p + ifRNeg p + ifIPos p + ifINeg p := by
    have hdiff : ∑ p : Fin 4 × ThreePhase,
        ((ifRPos p + ifRNeg p + ifIPos p + ifINeg p) -
          (|(ifRPos - ifRNeg) p| + |(ifIPos - ifINeg) p|)) = 0 := by
      rw [l1NormObj_def] at hl1_eq
      rw [splitL1Obj_def] at hsplit_eq
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hl1_eq hsplit_eq ⊢
      linarith
    have hpt_nn : ∀ p : Fin 4 × ThreePhase,
        0 ≤ (ifRPos p + ifRNeg p + ifIPos p + ifINeg p) -
          (|(ifRPos - ifRNeg) p| + |(ifIPos - ifINeg) p|) := fun p ↦ by
      simp only [Pi.sub_apply]
      have h1 : |ifRPos p - ifRNeg p| ≤ ifRPos p + ifRNeg p :=
        abs_le.2 ⟨by linarith [hnn.1 p, hnn.2.1 p], by linarith [hnn.1 p, hnn.2.1 p]⟩
      have h2 : |ifIPos p - ifINeg p| ≤ ifIPos p + ifINeg p :=
        abs_le.2 ⟨by linarith [hnn.2.2.1 p, hnn.2.2.2 p], by linarith [hnn.2.2.1 p, hnn.2.2.2 p]⟩
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hpt_nn p] at hdiff
    intro p; linarith [hdiff p (Finset.mem_univ p)]
  have hzero_of_sub_zero : ∀ p : Fin 4 × ThreePhase,
      (ifRPos - ifRNeg) p = 0 → (ifIPos - ifINeg) p = 0 →
      ifRPos p = 0 ∧ ifRNeg p = 0 ∧ ifIPos p = 0 ∧ ifINeg p = 0 := fun p hR hI ↦ by
    have hp := hpt_eq p
    rw [hR, hI, abs_zero, add_zero] at hp
    exact ⟨by linarith [hnn.1 p, hnn.2.1 p, hnn.2.2.1 p, hnn.2.2.2 p],
      by linarith [hnn.1 p, hnn.2.1 p, hnn.2.2.1 p, hnn.2.2.2 p],
      by linarith [hnn.1 p, hnn.2.1 p, hnn.2.2.1 p, hnn.2.2.2 p],
      by linarith [hnn.1 p, hnn.2.1 p, hnn.2.2.1 p, hnn.2.2.2 p]⟩
  refine ⟨by rwa [splitL1PQNLP_obj], hmax_tail, fun b hb φ ↦ ?_, fun φ hφ ↦ ?_, hmag0A, hcount⟩
  · have hsub := (maxPhaseCurrentMag_eq_zero_iff _ _ b).1 (hmax_tail b hb) φ
    exact hzero_of_sub_zero (b, φ) hsub.1 hsub.2
  · obtain ⟨hR, hI⟩ := h0BC φ hφ
    exact hzero_of_sub_zero (0, φ) hR hI

/-! ### 5. Exact Least-Squares TPIA Optimality and All-4-of-4 Node Spread -/

/-- Canonical least-squares TPIA optimal slack real current vector on `overloadedFourBusNet`:
`(4 - k) / 3` across all four buses on phase `A`, and `0` on phases `B, C`. -/
@[expose] noncomputable def fourBusL2IfR : Fin 4 × ThreePhase → ℝ :=
  fun p ↦ if p.2 = .A then (4 - (p.1 : ℝ)) / 3 else 0

/-- Definitional unfolding of `fourBusL2IfR`. -/
theorem fourBusL2IfR_def :
    fourBusL2IfR = fun p ↦ if p.2 = .A then (4 - (p.1 : ℝ)) / 3 else 0 := rfl

/-- Canonical least-squares TPIA optimal slack imaginary current vector (`0`) on
`overloadedFourBusNet`. -/
@[expose] def fourBusL2IfI : Fin 4 × ThreePhase → ℝ := 0

/-- Definitional unfolding of `fourBusL2IfI`. -/
theorem fourBusL2IfI_def : fourBusL2IfI = 0 := rfl

/-- Canonical least-squares TPIA optimal real voltage profile on `overloadedFourBusNet`, strictly
positive at all twelve node-phase coordinates. -/
@[expose] noncomputable def fourBusL2VR : Fin 4 × ThreePhase → ℝ :=
  fun p ↦ if p.2 = .A then
    match p.1 with | 0 => 1 | 1 => 23 / 12 | 2 => 11 / 6 | 3 => 13 / 12
  else 1

/-- Definitional unfolding of `fourBusL2VR`. -/
theorem fourBusL2VR_def :
    fourBusL2VR = fun p ↦ if p.2 = .A then
      match p.1 with | 0 => 1 | 1 => 23 / 12 | 2 => 11 / 6 | 3 => 13 / 12 else 1 := rfl

/-- Canonical least-squares TPIA optimal imaginary voltage profile (`0`) on
`overloadedFourBusNet`. -/
@[expose] def fourBusL2VI : Fin 4 × ThreePhase → ℝ := 0

/-- Definitional unfolding of `fourBusL2VI`. -/
theorem fourBusL2VI_def : fourBusL2VI = 0 := rfl

/-- Strict positivity of `fourBusL2VR`. -/
theorem fourBusL2VR_pos (i : Fin 4 × ThreePhase) : 0 < fourBusL2VR i := by
  rcases i with ⟨k, φ⟩; cases φ <;> fin_cases k <;> norm_num [fourBusL2VR_def]

private lemma sum_sq_sub_weighted_eq (f : Fin 4 → ℝ) :
    let S := ∑ k : Fin 4, phaseAWeight k * f k
    let c := (8 / 15 : ℝ) * S
    ∑ k : Fin 4, (f k) ^ 2 =
      (8 / 15 : ℝ) * S ^ 2 + ∑ k : Fin 4, (f k - c * phaseAWeight k) ^ 2 := by
  dsimp only
  have hw2 : ∑ k : Fin 4, (phaseAWeight k) ^ 2 = (15 / 8 : ℝ) := by
    rw [Fin.sum_univ_four]; norm_num [phaseAWeight_def]
  set S := ∑ k : Fin 4, phaseAWeight k * f k
  set c := (8 / 15 : ℝ) * S
  have hRHS : ∑ k : Fin 4, (f k - c * phaseAWeight k) ^ 2 =
      (∑ k : Fin 4, (f k) ^ 2) - 2 * c * S + c ^ 2 * (15 / 8 : ℝ) := by
    simp_rw [sub_sq]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid : ∑ k : Fin 4, 2 * f k * (c * phaseAWeight k) = 2 * c * S := by
      simp_rw [show ∀ k : Fin 4, 2 * f k * (c * phaseAWeight k) =
        (2 * c) * (phaseAWeight k * f k) from fun _ ↦ by ring, ← Finset.mul_sum]; rfl
    have hsq : ∑ k : Fin 4, (c * phaseAWeight k) ^ 2 = c ^ 2 * (15 / 8 : ℝ) := by
      simp_rw [mul_pow, ← Finset.mul_sum, hw2]
    rw [hmid, hsq]
  rw [hRHS]; dsimp only [c]; ring

private lemma overloaded_l2_decomp {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI) :
    let SR := ∑ k : Fin 4, phaseAWeight k * ifR (k, .A)
    let SI := ∑ k : Fin 4, phaseAWeight k * ifI (k, .A)
    let cR := (8 / 15 : ℝ) * SR
    let cI := (8 / 15 : ℝ) * SI
    leastSquaresObj ifR ifI =
      (4 / 15 : ℝ) * (SR ^ 2 + SI ^ 2) +
      (1 / 2 : ℝ) * ∑ k : Fin 4,
        ((ifR (k, .A) - cR * phaseAWeight k) ^ 2 +
          (ifI (k, .A) - cI * phaseAWeight k) ^ 2) +
      (1 / 2 : ℝ) * ∑ k : Fin 4,
        ((ifR (k, .B)) ^ 2 + (ifI (k, .B)) ^ 2 +
          (ifR (k, .C)) ^ 2 + (ifI (k, .C)) ^ 2) ∧
    (5 / 3 : ℝ) ≤ leastSquaresObj ifR ifI := by
  have hSR_SI := overloaded_phaseA_weighted_sq_ge hfeas
  have hR := sum_sq_sub_weighted_eq (fun k ↦ ifR (k, .A))
  have hI := sum_sq_sub_weighted_eq (fun k ↦ ifI (k, .A))
  have hobj : leastSquaresObj ifR ifI =
      (4 / 15 : ℝ) * ((∑ k : Fin 4, phaseAWeight k * ifR (k, .A)) ^ 2 +
        (∑ k : Fin 4, phaseAWeight k * ifI (k, .A)) ^ 2) +
      (1 / 2 : ℝ) * ∑ k : Fin 4,
        ((ifR (k, .A) - (8 / 15 : ℝ) * (∑ k : Fin 4, phaseAWeight k * ifR (k, .A)) *
          phaseAWeight k) ^ 2 +
          (ifI (k, .A) - (8 / 15 : ℝ) * (∑ k : Fin 4, phaseAWeight k * ifI (k, .A)) *
          phaseAWeight k) ^ 2) +
      (1 / 2 : ℝ) * ∑ k : Fin 4,
        ((ifR (k, .B)) ^ 2 + (ifI (k, .B)) ^ 2 + (ifR (k, .C)) ^ 2 + (ifI (k, .C)) ^ 2) := by
    rw [leastSquaresObj_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [ThreePhase.sum_eq, Finset.sum_add_distrib]; rw [hR, hI]; ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ k : Fin 4,
      ((ifR (k, .A) - (8 / 15 : ℝ) * (∑ k : Fin 4, phaseAWeight k * ifR (k, .A)) *
        phaseAWeight k) ^ 2 +
        (ifI (k, .A) - (8 / 15 : ℝ) * (∑ k : Fin 4, phaseAWeight k * ifI (k, .A)) *
        phaseAWeight k) ^ 2) +
      (1 / 2 : ℝ) * ∑ k : Fin 4,
        ((ifR (k, .B)) ^ 2 + (ifI (k, .B)) ^ 2 + (ifR (k, .C)) ^ 2 + (ifI (k, .C)) ^ 2) := by
    positivity
  exact ⟨hobj, by linarith⟩

/-- Feasibility of the canonical least-squares 4-bus solution. -/
theorem fourBusL2_feasible_aux :
    IsNonvanishingVoltage fourBusL2VR fourBusL2VI ∧
    IsL2PQTPIAFeasible overloadedFourBusNet fourBusL2IfR fourBusL2IfI fourBusL2VR fourBusL2VI := by
  simpa only [fourBusL2VI_def] using
    fourBus_feasible_of_phaseA_kcl fourBusL2VR_pos (fun _ ↦ rfl) (fun _ ↦ rfl)
      fourBusL2IfI_def (fun _ ↦ ⟨by simp [fourBusL2IfR_def], by simp [fourBusL2IfR_def]⟩)
      fun k ↦ by
        fin_cases k <;> simp [chainG_def, Fin.sum_univ_four, fourBusL2VR_def, fourBusL2IfR_def] <;>
          norm_num

/-- Global minimality on the positive-`vR` locus yields local minimality on the full feasible
set. -/
theorem isLocalMinOn_of_pos_vR {E : Type*} [TopologicalSpace E]
    (obj : E → ℝ) (feas : E → Prop) (vRProj : E → Fin 4 × ThreePhase → ℝ)
    (vIProj : E → Fin 4 × ThreePhase → ℝ)
    (hcont : ∀ i, Continuous fun y : E ↦ vRProj y i)
    {x : E} (hxpos : ∀ i, 0 < vRProj x i)
    (hmin : IsMinOn obj {y | IsNonvanishingVoltage (vRProj y) (vIProj y) ∧ feas y} x) :
    IsLocalMinOn obj {y | feas y} x := by
  let U : Set E := {y | ∀ i, 0 < vRProj y i}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin 4 × ThreePhase, {y : E | 0 < vRProj y i} := by ext y; simp [U]
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcont i)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hU_open.mem_nhds hxpos] with y hyU hyfeas
  exact hmin ⟨(isNonvanishingVoltage_iff_ne_zero _ _).2 fun i ↦ Or.inl (hyU i).ne', hyfeas⟩

/-- `(fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI)` has strictly positive voltages,
globally minimizes `leastSquaresPQNLP overloadedFourBusNet` with value `5 / 3` on the
nonvanishing-voltage feasible set, and satisfies both `IsKKTPoint` and `IsPQNetworkStationary`. -/
theorem fourBusL2_leastSquaresPQNLP_min :
    (∀ i, 0 < fourBusL2VR i) ∧
    IsL2PQTPIAFeasible overloadedFourBusNet fourBusL2IfR fourBusL2IfI fourBusL2VR fourBusL2VI ∧
    (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) ∈
      (leastSquaresPQNLP overloadedFourBusNet).feasibleSet ∧
    (leastSquaresPQNLP overloadedFourBusNet).obj
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) = 5 / 3 ∧
    IsMinOn (leastSquaresPQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧
        (leastSquaresPQNLP overloadedFourBusNet).IsFeasible x}
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) ∧
    (leastSquaresPQNLP overloadedFourBusNet).IsKKTPoint
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI)
      (Sum.elim (-fourBusL2IfR) (-fourBusL2IfI)) Empty.elim ∧
    IsPQNetworkStationary overloadedFourBusNet
      fourBusL2VR fourBusL2VI fourBusL2IfR fourBusL2IfI := by
  obtain ⟨hV, hfeas⟩ := fourBusL2_feasible_aux
  have hmem : (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) ∈
      (leastSquaresPQNLP overloadedFourBusNet).feasibleSet :=
    (NonlinearProgram.mem_feasibleSet_iff _).2
      ((isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible overloadedFourBusNet hV).1 hfeas)
  have hobj : (leastSquaresPQNLP overloadedFourBusNet).obj
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) = 5 / 3 := by
    rw [leastSquaresPQNLP_obj, leastSquaresObj_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [ThreePhase.sum_eq, Fin.sum_univ_four]
    norm_num [fourBusL2IfR_def, fourBusL2IfI_def]
  have hmin : IsMinOn (leastSquaresPQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧
        (leastSquaresPQNLP overloadedFourBusNet).IsFeasible x}
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) := by
    intro y hy
    change (leastSquaresPQNLP overloadedFourBusNet).obj
        (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) ≤
      (leastSquaresPQNLP overloadedFourBusNet).obj y
    rw [hobj, leastSquaresPQNLP_obj]
    exact (overloaded_l2_decomp
      ((isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible overloadedFourBusNet hy.1).2 hy.2)).2
  have hloc : IsLocalMinOn (leastSquaresPQNLP overloadedFourBusNet).obj
      (leastSquaresPQNLP overloadedFourBusNet).feasibleSet
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) := by
    rw [NonlinearProgram.feasibleSet_def]
    exact isLocalMinOn_of_pos_vR (leastSquaresPQNLP overloadedFourBusNet).obj
      (leastSquaresPQNLP overloadedFourBusNet).IsFeasible (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2)
      (fun i ↦ (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      fourBusL2VR_pos hmin
  obtain ⟨hkkt, hstat⟩ :=
    isKKTPoint_self_and_isPQNetworkStationary_of_isLocalMinOn overloadedFourBusNet hfeas hloc
  exact ⟨fourBusL2VR_pos, hfeas, hmem, hobj, hmin, hkkt, hstat⟩

/-- **Universal least-squares spreading on `overloadedFourBusNet`**: every global minimizer of
`leastSquaresPQNLP overloadedFourBusNet` on the nonvanishing-voltage feasible set attains value
`5 / 3`, vanishes on phases `B, C`, and attains maximal phase current magnitude `(4 - k) / 3` at
every node `k : Fin 4`, yielding `thresholdedInfeasibleNodeCount = 4`. -/
theorem overloadedFourBusNet_leastSquaresPQNLP_spread
    {ifR ifI vR vI : Fin 4 × ThreePhase → ℝ}
    (hfeas : IsL2PQTPIAFeasible overloadedFourBusNet ifR ifI vR vI)
    (hmin : IsMinOn (leastSquaresPQNLP overloadedFourBusNet).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧
        (leastSquaresPQNLP overloadedFourBusNet).IsFeasible x}
      (ifR, ifI, vR, vI)) :
    (leastSquaresPQNLP overloadedFourBusNet).obj (ifR, ifI, vR, vI) = 5 / 3 ∧
    (∀ k : Fin 4, ∀ φ : ThreePhase, φ ≠ .A → ifR (k, φ) = 0 ∧ ifI (k, φ) = 0) ∧
    (∀ k : Fin 4, maxPhaseCurrentMag ifR ifI k = (4 - (k : ℝ)) / 3) ∧
    (∀ k : Fin 4, defaultInfeasibilityThreshold < maxPhaseCurrentMag ifR ifI k) ∧
    thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold ifR ifI = 4 := by
  have hmem_wit : (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) ∈
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧
        (leastSquaresPQNLP overloadedFourBusNet).IsFeasible x} :=
    ⟨fourBusL2_feasible_aux.1,
      (NonlinearProgram.mem_feasibleSet_iff _).1 fourBusL2_leastSquaresPQNLP_min.2.2.1⟩
  have hle : leastSquaresObj ifR ifI ≤ 5 / 3 := by
    have h1 := hmin hmem_wit
    change (leastSquaresPQNLP overloadedFourBusNet).obj (ifR, ifI, vR, vI) ≤
      (leastSquaresPQNLP overloadedFourBusNet).obj
        (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) at h1
    rwa [fourBusL2_leastSquaresPQNLP_min.2.2.2.1, leastSquaresPQNLP_obj] at h1
  obtain ⟨hdecomp, hge⟩ := overloaded_l2_decomp hfeas
  have hobj_eq : leastSquaresObj ifR ifI = 5 / 3 := le_antisymm hle hge
  have hSR_SI_ge := overloaded_phaseA_weighted_sq_ge hfeas
  set SR := ∑ k : Fin 4, phaseAWeight k * ifR (k, .A)
  set SI := ∑ k : Fin 4, phaseAWeight k * ifI (k, .A)
  set cR := (8 / 15 : ℝ) * SR; set cI := (8 / 15 : ℝ) * SI
  have hA_diff_nn : 0 ≤ ∑ k : Fin 4,
      ((ifR (k, .A) - cR * phaseAWeight k) ^ 2 + (ifI (k, .A) - cI * phaseAWeight k) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hBC_nn : 0 ≤ ∑ k : Fin 4,
      ((ifR (k, .B)) ^ 2 + (ifI (k, .B)) ^ 2 + (ifR (k, .C)) ^ 2 + (ifI (k, .C)) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSR_SI_eq : SR ^ 2 + SI ^ 2 = 25 / 4 := by linarith
  have hA_diff_zero : ∑ k : Fin 4, ((ifR (k, .A) - cR * phaseAWeight k) ^ 2 +
      (ifI (k, .A) - cI * phaseAWeight k) ^ 2) = 0 := by linarith
  have hBC_zero : ∑ k : Fin 4, ((ifR (k, .B)) ^ 2 + (ifI (k, .B)) ^ 2 +
      (ifR (k, .C)) ^ 2 + (ifI (k, .C)) ^ 2) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at hA_diff_zero hBC_zero
  have hBC_pt : ∀ k : Fin 4, ∀ φ : ThreePhase, φ ≠ .A → ifR (k, φ) = 0 ∧ ifI (k, φ) = 0 := by
    intro k φ hφ
    have hk := hBC_zero k (Finset.mem_univ k)
    have hrB := sq_nonneg (ifR (k, .B)); have hiB := sq_nonneg (ifI (k, .B))
    have hrC := sq_nonneg (ifR (k, .C)); have hiC := sq_nonneg (ifI (k, .C))
    cases φ
    · exact absurd rfl hφ
    · exact ⟨sq_eq_zero_iff.1 (by linarith), sq_eq_zero_iff.1 (by linarith)⟩
    · exact ⟨sq_eq_zero_iff.1 (by linarith), sq_eq_zero_iff.1 (by linarith)⟩
  have hA_pt : ∀ k : Fin 4,
      ifR (k, .A) = cR * phaseAWeight k ∧ ifI (k, .A) = cI * phaseAWeight k := by
    intro k; have hk := hA_diff_zero k (Finset.mem_univ k)
    have hr := sq_nonneg (ifR (k, .A) - cR * phaseAWeight k)
    have hi := sq_nonneg (ifI (k, .A) - cI * phaseAWeight k)
    exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 (by linarith)),
      sub_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))⟩
  have hc_sq : cR ^ 2 + cI ^ 2 = 16 / 9 := by
    dsimp only [cR, cI]; linear_combination (64 / 225 : ℝ) * hSR_SI_eq
  have hmagA : ∀ k : Fin 4, phasorMag (ifR (k, .A)) (ifI (k, .A)) = (4 - (k : ℝ)) / 3 := by
    intro k; obtain ⟨hRk, hIk⟩ := hA_pt k; rw [phasorMag_def, hRk, hIk]
    have hsq : (cR * phaseAWeight k) ^ 2 + (cI * phaseAWeight k) ^ 2 = ((4 - (k : ℝ)) / 3) ^ 2 := by
      calc (cR * phaseAWeight k) ^ 2 + (cI * phaseAWeight k) ^ 2
          = (cR ^ 2 + cI ^ 2) * (phaseAWeight k) ^ 2 := by ring
        _ = (16 / 9 : ℝ) * ((4 - (k : ℝ)) / 4) ^ 2 := by rw [hc_sq]; rfl
        _ = ((4 - (k : ℝ)) / 3) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by fin_cases k <;> norm_num)]
  have hmax : ∀ k : Fin 4, maxPhaseCurrentMag ifR ifI k = (4 - (k : ℝ)) / 3 := by
    intro k
    refine le_antisymm ((maxPhaseCurrentMag_le_iff ifR ifI k).2 fun φ ↦ ?_)
      ((hmagA k).symm.trans_le (phasorMag_le_maxPhaseCurrentMag ifR ifI k .A))
    cases φ
    · exact (hmagA k).le
    · rw [(phasorMag_eq_zero_iff _ _).2 (hBC_pt k .B (by decide))]; fin_cases k <;> norm_num
    · rw [(phasorMag_eq_zero_iff _ _).2 (hBC_pt k .C (by decide))]; fin_cases k <;> norm_num
  have hgt : ∀ k : Fin 4, defaultInfeasibilityThreshold < maxPhaseCurrentMag ifR ifI k := fun k ↦ by
    rw [hmax k, defaultInfeasibilityThreshold_def]; fin_cases k <;> norm_num
  have hcount : thresholdedInfeasibleNodeCount defaultInfeasibilityThreshold ifR ifI = 4 := by
    rw [thresholdedInfeasibleNodeCount_def]
    have hset : @Finset.filter (Fin 4)
        (fun b ↦ defaultInfeasibilityThreshold < maxPhaseCurrentMag ifR ifI b)
        (Classical.decPred _) Finset.univ = Finset.univ := by ext b; simp [hgt b]
    rw [hset, Finset.card_univ, Fintype.card_fin]
  exact ⟨by rwa [leastSquaresPQNLP_obj], hBC_pt, hmax, hgt, hcount⟩

end Papers.arxiv_2110_11244
