module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingqing Wu, Xiaobo Zhou, Robert Schober,
   "IRS-Assisted Wireless Powered NOMA: Do We Really Need Different Phase Shifts in DL and UL?",
   arXiv:2102.08739 (v4), https://arxiv.org/abs/2102.08739. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2102_08739.StaticPhaseSufficiency

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IRS-Assisted Wireless Powered NOMA: Joint Optimization via SCA and SDR

Formalization of Section III-B (`Proposed Joint Optimization Algorithm`, equations `(7)`--`(10)`)
and the Section IV-A rank-one spectral equivalence of Qingqing Wu, Xiaobo Zhou, and Robert Schober,
*IRS-Assisted Wireless Powered NOMA: Do We Really Need Different Phase Shifts in DL and UL?*
(arXiv:2102.08739v4), in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2102.08739».IsJOFeasible`, `Papers.«arxiv-2102.08739».joObjective`,
  `Papers.«arxiv-2102.08739».joValueSet`, `Papers.«arxiv-2102.08739».joOptimalVal`, and
  `Papers.«arxiv-2102.08739».IsOptimalJO`: slack-variable reformulation `(7)` of the static-phase
  problem `(6)`, together with exact value equivalence `joOptimalVal_eq_staticP1OptimalVal`,
  active slackness `eq_slack_upperBound_of_isOptimalJO`, global maximizer existence
  `exists_isOptimalJO`, and joint concavity `concaveOn_joObjective`.
- `Papers.«arxiv-2102.08739».augPhaseVec`, `Papers.«arxiv-2102.08739».augChannelVec`,
  `Papers.«arxiv-2102.08739».channelLiftMatrix`, `Papers.«arxiv-2102.08739».phaseLiftMatrix`,
  `Papers.«arxiv-2102.08739».trace_phaseLiftMatrix_mul_channelLiftMatrix_eq`, and
  `Papers.«arxiv-2102.08739».exists_unitPhase_of_rank_one_posSemidef_diag_one`: rank-one Hermitian
  positive-semidefinite matrix lifting `(8)` and its converse factorization.
- `Papers.«arxiv-2102.08739».convexOn_quadOverInv`,
  `Papers.«arxiv-2102.08739».scaQuadOverInvLowerBound`,
  `Papers.«arxiv-2102.08739».scaQuadOverInvLowerBound_le`,
  `Papers.«arxiv-2102.08739».scaQuadOverInvLowerBound_concaveOn`, and
  `Papers.«arxiv-2102.08739».not_le_of_uncorrected_sca_taylor_bound`: joint convexity of
  `x ^ 2 / y`, the first-order Taylor minorant `(9)`, and a counterexample to the missing square
  in the denominator of `(9)` printed in the source.
- `Papers.«arxiv-2102.08739».scaSurrogateChannelGain`,
  `Papers.«arxiv-2102.08739».IsSCASubproblemFeasible`,
  `Papers.«arxiv-2102.08739».IsSDRSubproblemFeasible`,
  `Papers.«arxiv-2102.08739».sdr_relaxes_sca`,
  `Papers.«arxiv-2102.08739».sca_feasible_gives_staticP1_feasible_ge`,
  `Papers.«arxiv-2102.08739».concaveOn_scaSurrogateChannelGain`,
  `Papers.«arxiv-2102.08739».convex_sdrSubproblemFeasibleSet`,
  `Papers.«arxiv-2102.08739».isSCASubproblemFeasible_self`, and
  `Papers.«arxiv-2102.08739».exists_isOptimalJO_and_scaFeasible_pos`: SCA/SDR subproblem `(10)`,
  convexity of the rank-relaxed SDR subproblem, self-feasibility at the expansion point, and
  non-degenerate positive witness.
- `Papers.«arxiv-2102.08739».hermitian_posSemidef_rank_le_one_iff_trace_sub_maxEigenvalue_le_zero`
  and `Papers.«arxiv-2102.08739».hermitian_posSemidef_diag_one_rank_eq_one_iff`: Section IV-A
  rank-one trace-minus-largest-eigenvalue equivalences.

## Source correspondence

Corresponds to Section III-B (`Proposed Joint Optimization Algorithm`, lines 369--408) and
Section IV-A (`Performance Comparison`, lines 481--482) of
`IRS_WPCN_NOMA2_two_column_arXive.tex` (`arXiv:2102.08739v4`):
- Slack reformulation `(7)` (`\label{probm:JO:20}`): `IsJOFeasible`, `joObjective`, `joValueSet`,
  `joOptimalVal`, `IsOptimalJO`, `isJOFeasible_exact_slack`, `joObjective_le_staticP1Objective`,
  `joOptimalVal_eq_staticP1OptimalVal`, `eq_slack_upperBound_of_isOptimalJO`,
  `exists_isOptimalJO`, `concaveOn_joObjective`.
- Matrix lifting `(8)` (`\label{eq:AO:slack}`): `augPhaseVec`, `augChannelVec`,
  `channelLiftMatrix`, `phaseLiftMatrix`, `trace_phaseLiftMatrix_mul_channelLiftMatrix_eq`,
  `exists_unitPhase_of_rank_one_posSemidef_diag_one`.
- SCA Taylor bound `(9)` and subproblem `(10)` (`\label{probm:SDR:20}`): `convexOn_quadOverInv`,
  `scaQuadOverInvLowerBound`, `scaQuadOverInvLowerBound_le`, `scaSurrogateChannelGain`,
  `IsSCASubproblemFeasible`, `IsSDRSubproblemFeasible`, `sdr_relaxes_sca`,
  `sca_feasible_gives_staticP1_feasible_ge`, `concaveOn_scaSurrogateChannelGain`,
  `convex_sdrSubproblemFeasibleSet`, `isSCASubproblemFeasible_self`,
  `exists_isOptimalJO_and_scaFeasible_pos`.
- Section IV-A rank-one penalty equivalence:
  `hermitian_posSemidef_rank_le_one_iff_trace_sub_maxEigenvalue_le_zero`,
  `hermitian_posSemidef_diag_one_rank_eq_one_iff`.

## Formalization notes

- **Line 390 (missing square in the denominator of the SCA Taylor minorant)**: The source prints
  $\frac{[\mathrm{Tr}(\hat{\bm{V}}_0\bm{Q}_k)]^2}{1/\hat{\tau}_0} -
  \frac{[\mathrm{Tr}(\hat{\bm{V}}_0\bm{Q}_k)]^2}{1/\hat{\tau}_0}(\frac{1}{\tau_0} -
  \frac{1}{\hat{\tau}_0}) + \cdots$, omitting the square on $1/\hat{\tau}_0$ in the second
  denominator (the derivative of $x^2 / y$ with respect to $y$ is $-x^2 / y^2$, requiring
  $(1/\hat{\tau}_0)^2$). Theorem `not_le_of_uncorrected_sca_taylor_bound` gives an explicit
  witness where the un-squared formula violates the lower-bound inequality.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2102_08739

/-! ### Slack-Variable Reformulation `(7)` -/

/-- Feasibility predicate for the slack-variable reformulation `(7)` (`\label{probm:JO:20}`). -/
def IsJOFeasible {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : Prop :=
  S ≤ ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq ∧
    τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ IsUnitPhase v₀

lemma isJOFeasible_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ =
      (S ≤ ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq ∧
        τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ IsUnitPhase v₀) := by
  delta IsJOFeasible; rfl

@[simp, grind =]
lemma isJOFeasible_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ↔
      S ≤ ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq ∧
        τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ IsUnitPhase v₀ := by
  rw [isJOFeasible_def]

/-- Objective function `(7a)` of the slack-variable reformulation. -/
noncomputable def joObjective (τ₁ S : ℝ) : ℝ :=
  τ₁ * Real.logb 2 (1 + S / τ₁)

lemma joObjective_def (τ₁ S : ℝ) :
    joObjective τ₁ S = τ₁ * Real.logb 2 (1 + S / τ₁) := by
  delta joObjective; rfl

@[simp]
theorem joObjective_zero_time (S : ℝ) : joObjective 0 S = 0 := by
  simp [joObjective_def]

/-- Set of achievable objective values of `(7)` over nonnegative slack variables `0 ≤ S`. -/
noncomputable def joValueSet {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
    IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧ 0 ≤ S ∧ r = joObjective τ₁ S}

lemma joValueSet_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) :
    joValueSet g hr hd η PA σSq Tmax =
      {r : ℝ | ∃ (τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
        IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧ 0 ≤ S ∧ r = joObjective τ₁ S} := by
  delta joValueSet; rfl

@[simp, grind =]
lemma mem_joValueSet_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax r : ℝ) :
    r ∈ joValueSet g hr hd η PA σSq Tmax ↔
      ∃ (τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
        IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧ 0 ≤ S ∧ r = joObjective τ₁ S := by
  rw [joValueSet_def, Set.mem_ofPred_eq]

/-- Optimal value `sSup (joValueSet ...)` of the slack-variable reformulation `(7)`. -/
noncomputable def joOptimalVal {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) : ℝ :=
  sSup (joValueSet g hr hd η PA σSq Tmax)

lemma joOptimalVal_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) :
    joOptimalVal g hr hd η PA σSq Tmax = sSup (joValueSet g hr hd η PA σSq Tmax) := by
  delta joOptimalVal; rfl

/-- Global optimality predicate for `(τ₀, τ₁, S, v₀)` in problem `(7)`. -/
def IsOptimalJO {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) : Prop :=
  IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧ 0 ≤ S ∧
    ∀ τ₀' τ₁' S' v₀',
      IsJOFeasible g hr hd η PA σSq Tmax τ₀' τ₁' S' v₀' → 0 ≤ S' →
      joObjective τ₁' S' ≤ joObjective τ₁ S

lemma isOptimalJO_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsOptimalJO g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ =
      (IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧ 0 ≤ S ∧
        ∀ τ₀' τ₁' S' v₀',
          IsJOFeasible g hr hd η PA σSq Tmax τ₀' τ₁' S' v₀' → 0 ≤ S' →
          joObjective τ₁' S' ≤ joObjective τ₁ S) := by
  delta IsOptimalJO; rfl

@[simp, grind =]
lemma isOptimalJO_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)) :
    IsOptimalJO g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ↔
      IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧ 0 ≤ S ∧
        ∀ τ₀' τ₁' S' v₀',
          IsJOFeasible g hr hd η PA σSq Tmax τ₀' τ₁' S' v₀' → 0 ≤ S' →
          joObjective τ₁' S' ≤ joObjective τ₁ S := by
  rw [isOptimalJO_def]

/-- Any feasible point `(τ₀, τ₁, v₀)` of `(6)` lifts with equality in `(7a)` to a feasible
point of `(7)` with the exact same objective value. -/
theorem isJOFeasible_exact_slack {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ : ℝ} {v₀ : EuclideanSpace ℂ (Fin N)}
    (hfeas : IsStaticP1Feasible Tmax τ₀ τ₁ v₀) :
    let S := ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq
    IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧
      joObjective τ₁ S = staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ := by
  dsimp only
  rcases hfeas with ⟨hsumT, hτ₀, hτ₁, hv₀⟩
  refine ⟨⟨le_rfl, hsumT, hτ₀, hτ₁, hv₀⟩, ?_⟩
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · simp
  · rw [joObjective_def, staticP1Objective_def]
    congr 3
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hτ₁_pos.ne']

/-- Every feasible tuple of `(7)` with `0 ≤ S` has objective bounded above by
`staticP1Objective`. -/
theorem joObjective_le_staticP1Objective {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ S : ℝ} {v₀ : EuclideanSpace ℂ (Fin N)}
    (hσ : 0 < σSq) (hS : 0 ≤ S)
    (hfeas : IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀) :
    joObjective τ₁ S ≤ staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ := by
  rcases hfeas with ⟨hSlack, -, -, hτ₁, -⟩
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos
  · simp
  · rw [joObjective_def, staticP1Objective_def]
    have hpos₁ : 0 < 1 + S / τ₁ := by
      have hdiv : 0 ≤ S / τ₁ := div_nonneg hS hτ₁_pos.le
      linarith
    have hdiv_le :
        S / τ₁ ≤
          (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (τ₁ * σSq) := by
      calc
        S / τ₁ ≤
            (∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq) / τ₁ :=
          div_le_div_of_nonneg_right hSlack hτ₁_pos.le
        _ = (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (τ₁ * σSq) := by
          rw [← Finset.sum_div]
          field_simp [hτ₁_pos.ne', hσ.ne']
    have harg :
        1 + S / τ₁ ≤
          1 + (∑ k : Fin K, τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / (τ₁ * σSq) :=
      by linarith
    exact mul_le_mul_of_nonneg_left
      ((Real.logb_le_logb one_lt_two hpos₁ (lt_of_lt_of_le hpos₁ harg)).2 harg) hτ₁_pos.le

/-- Value equivalence between `(7)` and `(6)` when system parameters are nonnegative. -/
theorem joOptimalVal_eq_staticP1OptimalVal {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) :
    joOptimalVal g hr hd η PA σSq Tmax = staticP1OptimalVal g hr hd η PA σSq Tmax := by
  have hsub : staticP1ValueSet g hr hd η PA σSq Tmax ⊆ joValueSet g hr hd η PA σSq Tmax := by
    rintro r ⟨τ₀, τ₁, v₀, hfeas, rfl⟩
    rcases hfeas with ⟨hsumT, hτ₀, hτ₁, hv₀⟩
    obtain ⟨hjo, heq⟩ := isJOFeasible_exact_slack g hr hd η (PA := PA) (σSq := σSq)
      ⟨hsumT, hτ₀, hτ₁, hv₀⟩
    have hS : 0 ≤ ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hτ₀ hPA) (hη k)) (by positivity)) hσ.le
    exact ⟨τ₀, τ₁, _, v₀, hjo, hS, heq.symm⟩
  by_cases hT : Tmax < 0
  · have hemp_jo : joValueSet g hr hd η PA σSq Tmax = ∅ := by
      ext r
      simp only [mem_joValueSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro τ₀ τ₁ S v₀ ⟨-, hsumT, hτ₀, hτ₁, -⟩ - -
      linarith
    have hemp_st : staticP1ValueSet g hr hd η PA σSq Tmax = ∅ := by
      ext r
      simp only [staticP1ValueSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro τ₀ τ₁ v₀ ⟨hsumT, hτ₀, hτ₁, -⟩ -
      linarith
    rw [joOptimalVal_def, staticP1OptimalVal_def, hemp_jo, hemp_st]
  · push Not at hT
    have hne_st : (staticP1ValueSet g hr hd η PA σSq Tmax).Nonempty :=
      ⟨0, 0, 0, WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)),
        ⟨by simpa using hT, le_rfl, le_rfl, isUnitPhase_one⟩,
        (staticP1Objective_zero_time g hr hd η PA σSq 0 _).symm⟩
    have hbdd_p1 : BddAbove (p1ValueSet g hr hd η PA σSq Tmax) :=
      bddAbove_p1ValueSet g hr hd η hη hPA hσ hT
    have hsub_st_p1 :
        staticP1ValueSet g hr hd η PA σSq Tmax ⊆ p1ValueSet g hr hd η PA σSq Tmax := by
      rintro r ⟨τ₀, τ₁, v₀, ⟨hsumT, hτ₀, hτ₁, hv₀⟩, rfl⟩
      exact ⟨τ₀, τ₁, optimalPower g hr hd η PA τ₀ τ₁ v₀, v₀, v₀,
        isP1Feasible_optimalPower g hr hd η hη hPA hsumT hτ₀ hτ₁ hv₀ hv₀,
        staticP1Objective_eq_sumThroughput_optimalPower g hr hd η hσ v₀⟩
    have hbdd_st : BddAbove (staticP1ValueSet g hr hd η PA σSq Tmax) := hbdd_p1.mono hsub_st_p1
    have hbdd_jo : BddAbove (joValueSet g hr hd η PA σSq Tmax) := by
      obtain ⟨B, hB⟩ := hbdd_st
      refine ⟨B, ?_⟩
      rintro r ⟨τ₀, τ₁, S, v₀, hfeas, hS, rfl⟩
      refine (joObjective_le_staticP1Objective g hr hd η hσ hS hfeas).trans (hB ?_)
      exact ⟨τ₀, τ₁, v₀, ⟨hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩, rfl⟩
    rw [joOptimalVal_def, staticP1OptimalVal_def]
    refine (csSup_le (hne_st.mono hsub) ?_).antisymm (csSup_le_csSup hbdd_jo hne_st hsub)
    rintro r ⟨τ₀, τ₁, S, v₀, hfeas, hS, rfl⟩
    refine (joObjective_le_staticP1Objective g hr hd η hσ hS hfeas).trans (le_csSup hbdd_st ?_)
    exact ⟨τ₀, τ₁, v₀, ⟨hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩, rfl⟩

/-- At any optimal solution of `(7)` with `0 < τ₁`, constraint `(7a)` holds with equality. -/
theorem eq_slack_upperBound_of_isOptimalJO {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τ₀ τ₁ S : ℝ} {v₀ : EuclideanSpace ℂ (Fin N)}
    (hτ₁ : 0 < τ₁)
    (hopt : IsOptimalJO g hr hd η PA σSq Tmax τ₀ τ₁ S v₀) :
    S = ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq := by
  rcases hopt with ⟨⟨hSlack, hsumT, hτ₀, -, hv₀⟩, hS, hmax⟩
  refine hSlack.antisymm ?_
  by_contra! hlt
  let U := ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq
  have hU_nonneg : 0 ≤ U := le_trans hS hlt.le
  have hfeasU : IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ U v₀ :=
    ⟨le_rfl, hsumT, hτ₀, hτ₁.le, hv₀⟩
  have hle_obj := hmax τ₀ τ₁ U v₀ hfeasU hU_nonneg
  rw [joObjective_def, joObjective_def] at hle_obj
  have hpos₁ : 0 < 1 + S / τ₁ := by
    have : 0 ≤ S / τ₁ := div_nonneg hS hτ₁.le
    linarith
  have hlt_arg : 1 + S / τ₁ < 1 + U / τ₁ := by
    linarith [div_lt_div_of_pos_right hlt hτ₁]
  have hlt_log : Real.logb 2 (1 + S / τ₁) < Real.logb 2 (1 + U / τ₁) :=
    Real.logb_lt_logb one_lt_two hpos₁ hlt_arg
  linarith [mul_lt_mul_of_pos_left hlt_log hτ₁]

/-- Existence of a globally optimal solution `(τ₀, τ₁, S, v₀)` of the slack-variable
reformulation `(7)` whenever system parameters are nonnegative and `0 < σSq`. -/
theorem exists_isOptimalJO {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq) (hT : 0 ≤ Tmax) :
    ∃ (τ₀ τ₁ S : ℝ) (v₀ : EuclideanSpace ℂ (Fin N)),
      IsOptimalJO g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ := by
  obtain ⟨τ₀, τ₁, v₀, hfeas_st, hmax_st⟩ :=
    exists_isOptimalStaticP1 g hr hd η hη hPA hσ hT
  let S : ℝ :=
    ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq
  obtain ⟨hfeas_jo, heq⟩ :=
    isJOFeasible_exact_slack g hr hd η (PA := PA) (σSq := σSq) hfeas_st
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hfeas_st.2.1 hPA) (hη k)) (by positivity))
        hσ.le
  refine ⟨τ₀, τ₁, S, v₀, hfeas_jo, hS, fun τ₀' τ₁' S' v₀' hfeas' hS' ↦ ?_⟩
  have hfeas_st' : IsStaticP1Feasible Tmax τ₀' τ₁' v₀' :=
    ⟨hfeas'.2.1, hfeas'.2.2.1, hfeas'.2.2.2.1, hfeas'.2.2.2.2⟩
  calc
    joObjective τ₁' S'
        ≤ staticP1Objective g hr hd η PA σSq τ₀' τ₁' v₀' :=
          joObjective_le_staticP1Objective g hr hd η hσ hS' hfeas'
    _ ≤ staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ :=
          hmax_st τ₀' τ₁' v₀' hfeas_st'
    _ = joObjective τ₁ S := heq.symm

/-- Joint concavity of `(τ₁, S) ↦ joObjective τ₁ S = τ₁ * logb 2 (1 + S / τ₁)` on
`{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}` (perspective of `log₂(1 + ·)`). -/
theorem concaveOn_joObjective :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} (fun p ↦ joObjective p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    refine ⟨?_, add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hq.1
    · linarith [mul_pos ha_pos hp.1, mul_nonneg hb hq.1.le]
  · rintro ⟨τ₁, S₁⟩ h₁ ⟨τ₂, S₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    rcases h₁ with ⟨hτ₁, hS₁⟩
    rcases h₂ with ⟨hτ₂, hS₂⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    set τ : ℝ := a * τ₁ + b * τ₂
    have hτ : 0 < τ := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa [τ] using hτ₂
      · linarith [mul_pos ha_pos hτ₁, mul_nonneg hb hτ₂.le]
    let w₁ : ℝ := (a * τ₁) / τ
    let w₂ : ℝ := (b * τ₂) / τ
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ha hτ₁.le) hτ.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hb hτ₂.le) hτ.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp [w₁, w₂]
      rw [← add_div, div_self hτ.ne']
    let u₁ : ℝ := 1 + S₁ / τ₁
    let u₂ : ℝ := 1 + S₂ / τ₂
    have hu₁ : 0 < u₁ := by
      have : 0 ≤ S₁ / τ₁ := div_nonneg hS₁ hτ₁.le
      linarith
    have hu₂ : 0 < u₂ := by
      have : 0 ≤ S₂ / τ₂ := div_nonneg hS₂ hτ₂.le
      linarith
    have hu_comb : w₁ * u₁ + w₂ * u₂ = 1 + (a * S₁ + b * S₂) / τ := by
      dsimp [w₁, w₂, u₁, u₂]
      field_simp [hτ₁.ne', hτ₂.ne', hτ.ne']
      ring
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hu₁ hu₂ hw₁ hw₂ hw_sum
    simp only [smul_eq_mul] at hlog
    rw [hu_comb] at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmul :
        (τ / Real.log 2) * (w₁ * Real.log u₁ + w₂ * Real.log u₂) ≤
          (τ / Real.log 2) * Real.log (1 + (a * S₁ + b * S₂) / τ) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg hτ.le hlog2.le)
    have hLHS :
        (τ / Real.log 2) * (w₁ * Real.log u₁ + w₂ * Real.log u₂) =
          a * joObjective τ₁ S₁ + b * joObjective τ₂ S₂ := by
      rw [joObjective_def, joObjective_def, Real.logb, Real.logb]
      dsimp [w₁, w₂, u₁, u₂]
      field_simp [hτ.ne', hlog2.ne']
    have hRHS :
        (τ / Real.log 2) * Real.log (1 + (a * S₁ + b * S₂) / τ) =
          joObjective τ (a * S₁ + b * S₂) := by
      rw [joObjective_def, Real.logb]
      ring
    linarith

/-! ### Augmented Vectors and Rank-One Hermitian PSD Matrix Lifting `(8)` -/

/-- Augmented phase-shift vector $\bar{\bm{v}}_0 = [\bm{v}_0^T, 1]^T \in \mathbb{C}^{N+1}$. -/
noncomputable def augPhaseVec {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc v₀.ofLp 1)

lemma augPhaseVec_def {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    augPhaseVec v₀ = WithLp.toLp 2 (Fin.snoc v₀.ofLp 1) := by
  delta augPhaseVec; rfl

@[simp]
lemma augPhaseVec_apply_castSucc {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    augPhaseVec v₀ (Fin.castSucc n) = v₀ n := by
  simp [augPhaseVec_def]

@[simp]
lemma augPhaseVec_apply_last {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    augPhaseVec v₀ (Fin.last N) = 1 := by
  simp [augPhaseVec_def]

/-- Augmented channel vector $\bar{\bm{q}}_k = [\bm{q}_k^T, h_{d,k}]^T \in \mathbb{C}^{N+1}$. -/
noncomputable def augChannelVec {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc (cascadeChannel g hrk).ofLp hdk)

lemma augChannelVec_def {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    augChannelVec g hrk hdk = WithLp.toLp 2 (Fin.snoc (cascadeChannel g hrk).ofLp hdk) := by
  delta augChannelVec; rfl

@[simp]
lemma augChannelVec_apply_castSucc {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ)
    (n : Fin N) :
    augChannelVec g hrk hdk (Fin.castSucc n) = cascadeChannel g hrk n := by
  simp [augChannelVec_def]

@[simp]
lemma augChannelVec_apply_last {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    augChannelVec g hrk hdk (Fin.last N) = hdk := by
  simp [augChannelVec_def]

/-- Inner product of `augChannelVec` and `augPhaseVec` equals `effectiveChannel`. -/
theorem inner_augChannelVec_augPhaseVec {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v₀ : EuclideanSpace ℂ (Fin N)) :
    ⟪augChannelVec g (hr k) (hd k), augPhaseVec v₀⟫_ℂ = effectiveChannel g hr hd k v₀ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, effectiveChannel_def, PiLp.inner_apply]
  simp only [augChannelVec_apply_castSucc, augPhaseVec_apply_castSucc, augChannelVec_apply_last,
    augPhaseVec_apply_last, RCLike.inner_apply, starRingEnd_apply, one_mul]
  ring

private lemma isHermitian_vecMulVec_star {m : Type*} (u : m → ℂ) :
    (Matrix.vecMulVec u (star u)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_star {m : Type*} (u : m → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  refine ⟨isHermitian_vecMulVec_star u, fun x ↦ ?_⟩
  have hfac :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec u (star u) i j * xj) =
      (x.sum fun j xj ↦ star (u j) * xj) *
        starRingEnd ℂ (x.sum fun j xj ↦ star (u j) * xj) := by
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, map_finsuppSum, map_mul, starRingEnd_apply,
      star_star, Finsupp.sum_mul, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
    ring
  rw [hfac, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg _

/-- Lifted channel matrix $\bm{Q}_k = \bar{\bm{q}}_k \bar{\bm{q}}_k^H$. -/
noncomputable def channelLiftMatrix {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (augChannelVec g hrk hdk).ofLp (star (augChannelVec g hrk hdk).ofLp)

lemma channelLiftMatrix_def {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    channelLiftMatrix g hrk hdk =
      Matrix.vecMulVec (augChannelVec g hrk hdk).ofLp (star (augChannelVec g hrk hdk).ofLp) := by
  delta channelLiftMatrix; rfl

theorem isHermitian_channelLiftMatrix {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    (channelLiftMatrix g hrk hdk).IsHermitian := by
  rw [channelLiftMatrix_def]
  exact isHermitian_vecMulVec_star _

theorem posSemidef_channelLiftMatrix {N : ℕ} (g hrk : EuclideanSpace ℂ (Fin N)) (hdk : ℂ) :
    (channelLiftMatrix g hrk hdk).PosSemidef := by
  rw [channelLiftMatrix_def]
  exact posSemidef_vecMulVec_star _

/-- Lifted rank-one phase-shift matrix $\bm{V}_0 = \bar{\bm{v}}_0 \bar{\bm{v}}_0^H$. -/
noncomputable def phaseLiftMatrix {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (augPhaseVec v₀).ofLp (star (augPhaseVec v₀).ofLp)

lemma phaseLiftMatrix_def {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    phaseLiftMatrix v₀ =
      Matrix.vecMulVec (augPhaseVec v₀).ofLp (star (augPhaseVec v₀).ofLp) := by
  delta phaseLiftMatrix; rfl

theorem isHermitian_phaseLiftMatrix {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    (phaseLiftMatrix v₀).IsHermitian := by
  rw [phaseLiftMatrix_def]
  exact isHermitian_vecMulVec_star _

theorem posSemidef_phaseLiftMatrix {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    (phaseLiftMatrix v₀).PosSemidef := by
  rw [phaseLiftMatrix_def]
  exact posSemidef_vecMulVec_star _

/-- Unit-modulus phase shifts yield unit diagonal entries `[\bm{V}_0]_{i,i} = 1` `(10e)`. -/
theorem phaseLiftMatrix_diag_eq_one {N : ℕ} {v₀ : EuclideanSpace ℂ (Fin N)}
    (hv₀ : IsUnitPhase v₀) (i : Fin (N + 1)) :
    phaseLiftMatrix v₀ i i = 1 := by
  rw [phaseLiftMatrix_def, Matrix.vecMulVec_apply, Pi.star_apply, ← starRingEnd_apply,
    Complex.mul_conj]
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro n
    simp [Complex.normSq_eq_norm_sq, hv₀ n]

/-- Every lifted phase-shift matrix has rank `1` `(10f)`. -/
theorem rank_phaseLiftMatrix_eq_one {N : ℕ} (v₀ : EuclideanSpace ℂ (Fin N)) :
    (phaseLiftMatrix v₀).rank = 1 := by
  rw [phaseLiftMatrix_def]
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  dsimp [Matrix.rank]
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  let u := (augPhaseVec v₀).ofLp
  refine ⟨⟨Matrix.vecMulVec u (star u) *ᵥ Pi.single (Fin.last N) 1,
    ⟨Pi.single (Fin.last N) 1, rfl⟩⟩, ?_⟩
  intro hzero
  have hcomp := congrFun (congrArg Subtype.val hzero) (Fin.last N)
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, u, augPhaseVec_apply_last, star_one, mul_one] at hcomp
  exact one_ne_zero hcomp

/-- Trace identity `(8)`: $\mathrm{Tr}(\bm{V}_0 \bm{Q}_k) = |h_{d,k}^H + \bm{q}_k^H \bm{v}_0|^2$. -/
theorem trace_phaseLiftMatrix_mul_channelLiftMatrix_eq {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (k : Fin K)
    (v₀ : EuclideanSpace ℂ (Fin N)) :
    ((phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k)).trace).re =
      ‖effectiveChannel g hr hd k v₀‖ ^ 2 ∧
    ((phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k)).trace).im = 0 := by
  let v := (augPhaseVec v₀).ofLp
  let q := (augChannelVec g (hr k) (hd k)).ofLp
  have hprod : phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k) =
      Matrix.vecMulVec v ((star v ⬝ᵥ q) • star q) := by
    rw [phaseLiftMatrix_def, channelLiftMatrix_def, Matrix.vecMulVec_mul_vecMulVec]
  have htr : (phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k)).trace =
      (star q ⬝ᵥ v) * star (star q ⬝ᵥ v) := by
    rw [hprod, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Pi.star_apply, star_sum, star_mul, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_
    ring
  have hdot : star q ⬝ᵥ v = effectiveChannel g hr hd k v₀ := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact inner_augChannelVec_augPhaseVec g hr hd k v₀
  rw [htr, hdot, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

/-- Converse rank-one factorization: any Hermitian PSD matrix `V` with unit diagonal and
`V.rank = 1` factors as `phaseLiftMatrix v₀` for a unit-modulus phase-shift vector `v₀`. -/
theorem exists_unitPhase_of_rank_one_posSemidef_diag_one {N : ℕ}
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hV : V.PosSemidef) (hdiag : ∀ i, V i i = 1) (hrank : V.rank = 1) :
    ∃ v₀ : EuclideanSpace ℂ (Fin N), IsUnitPhase v₀ ∧ V = phaseLiftMatrix v₀ := by
  have hfinrank : Module.finrank ℂ (LinearMap.range V.mulVecLin) ≤ 1 := by
    dsimp [Matrix.rank] at hrank
    exact hrank.le
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hfinrank
  have hcol_mem : ∀ j : Fin (N + 1), (fun i ↦ V i j) ∈ LinearMap.range V.mulVecLin := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec_single]
  have hcol_eq : ∀ j : Fin (N + 1), ∃ a : ℂ, ∀ i : Fin (N + 1), V i j = a * w.1 i := by
    intro j
    obtain ⟨a, ha⟩ := hw ⟨fun i ↦ V i j, hcol_mem j⟩
    refine ⟨a, fun i ↦ ?_⟩
    exact (congrFun (congrArg Subtype.val ha) i).symm
  choose α hα using hcol_eq
  have hlast : α (Fin.last N) * w.1 (Fin.last N) = 1 := by
    rw [← hα (Fin.last N) (Fin.last N), hdiag]
  have hα_ne : α (Fin.last N) ≠ 0 := left_ne_zero_of_mul_eq_one hlast
  let c : Fin (N + 1) → ℂ := fun i ↦ V i (Fin.last N)
  have hc_last : c (Fin.last N) = 1 := hdiag (Fin.last N)
  have hw_eq : ∀ i, w.1 i = c i / α (Fin.last N) := by
    intro i
    dsimp [c]
    rw [hα (Fin.last N) i, mul_div_cancel_left₀ _ hα_ne]
  have hα_div : ∀ j, α j / α (Fin.last N) = star (c j) := by
    intro j
    have hherm : V (Fin.last N) j = star (c j) := by
      dsimp [c]
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hV.1 (Fin.last N)) j).symm
    have hval : V (Fin.last N) j = α j / α (Fin.last N) := by
      rw [hα j (Fin.last N), hw_eq (Fin.last N), hc_last, one_div, div_eq_mul_inv]
    exact hval.symm.trans hherm
  have hV_fac : ∀ i j, V i j = c i * star (c j) := by
    intro i j
    rw [hα j i, hw_eq i, ← hα_div j]
    ring
  have hc_norm : ∀ i, ‖c i‖ = 1 := by
    intro i
    have hmul1 : c i * star (c i) = 1 := by
      rw [← hV_fac i i, hdiag i]
    have hsq : ‖c i‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul1
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        at hre
      exact hre
    nlinarith [norm_nonneg (c i)]
  let v₀ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Fin.init c)
  have hv₀_unit : IsUnitPhase v₀ := by
    intro n
    simpa [v₀, Fin.init] using hc_norm (Fin.castSucc n)
  have haug : (augPhaseVec v₀).ofLp = c := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [hc_last]
    · intro n
      simp [v₀, Fin.init]
  refine ⟨v₀, hv₀_unit, ?_⟩
  ext i j
  rw [phaseLiftMatrix_def, haug, Matrix.vecMulVec_apply, Pi.star_apply, hV_fac i j]

/-! ### Joint Convexity of `x ^ 2 / y`, SCA Taylor Bound `(9)`, and Erratum 3 -/

/-- Joint convexity of `(x, y) ↦ x ^ 2 / y` on `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem convexOn_quadOverInv :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2} (fun p ↦ p.1 ^ 2 / p.2) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hq
    · have : 0 < a * p.2 := mul_pos ha_pos hp
      have : 0 ≤ b * q.2 := mul_nonneg hb hq.le
      linarith
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hden : 0 < a * p.2 + b * q.2 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hq
      · linarith [mul_pos ha_pos hp, mul_nonneg hb hq.le]
    rw [div_le_iff₀ hden]
    have hp_eq : p.1 ^ 2 / p.2 * p.2 = p.1 ^ 2 := div_mul_cancel₀ _ hp.ne'
    have hq_eq : q.1 ^ 2 / q.2 * q.2 = q.1 ^ 2 := div_mul_cancel₀ _ hq.ne'
    have hdiff :
        (a * (p.1 ^ 2 / p.2) + b * (q.1 ^ 2 / q.2)) * (a * p.2 + b * q.2) * (p.2 * q.2) -
          (a * p.1 + b * q.1) ^ 2 * (p.2 * q.2) =
        a * b * (p.1 * q.2 - q.1 * p.2) ^ 2 := by
      calc
        (a * (p.1 ^ 2 / p.2) + b * (q.1 ^ 2 / q.2)) * (a * p.2 + b * q.2) * (p.2 * q.2) -
            (a * p.1 + b * q.1) ^ 2 * (p.2 * q.2)
            = (a * (p.1 ^ 2 / p.2 * p.2) * q.2 + b * (q.1 ^ 2 / q.2 * q.2) * p.2) *
                (a * p.2 + b * q.2) - (a * p.1 + b * q.1) ^ 2 * (p.2 * q.2) := by ring
        _ = (a * p.1 ^ 2 * q.2 + b * q.1 ^ 2 * p.2) * (a * p.2 + b * q.2) -
              (a * p.1 + b * q.1) ^ 2 * (p.2 * q.2) := by rw [hp_eq, hq_eq]
        _ = a * b * (p.1 * q.2 - q.1 * p.2) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (p.1 * q.2 - q.1 * p.2) ^ 2 := by positivity
    nlinarith [mul_pos hp hq]

/-- First-order Taylor lower bound `(9)` for `τ * x ^ 2 = x ^ 2 / (1 / τ)` at `(xHat, τHat)`. -/
noncomputable def scaQuadOverInvLowerBound (xHat τHat x τ : ℝ) : ℝ :=
  xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ - 1 / τHat) + 2 * xHat * τHat * (x - xHat)

lemma scaQuadOverInvLowerBound_def (xHat τHat x τ : ℝ) :
    scaQuadOverInvLowerBound xHat τHat x τ =
      xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ - 1 / τHat) +
        2 * xHat * τHat * (x - xHat) := by
  delta scaQuadOverInvLowerBound; rfl

/-- Exactness of `scaQuadOverInvLowerBound` at the expansion point `(xHat, τHat)`. -/
theorem scaQuadOverInvLowerBound_self (xHat : ℝ) {τHat : ℝ} (hτHat : τHat ≠ 0) :
    scaQuadOverInvLowerBound xHat τHat xHat τHat = τHat * xHat ^ 2 := by
  rw [scaQuadOverInvLowerBound_def]
  field_simp [hτHat]
  ring

/-- Global minorant property of `scaQuadOverInvLowerBound` for `0 < τ` and `0 < τHat`. -/
theorem scaQuadOverInvLowerBound_le (xHat : ℝ) {τHat : ℝ} (x : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hτHat : 0 < τHat) :
    scaQuadOverInvLowerBound xHat τHat x τ ≤ τ * x ^ 2 := by
  rw [scaQuadOverInvLowerBound_def]
  have hdiff :
      τ * x ^ 2 -
        (xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ - 1 / τHat) +
          2 * xHat * τHat * (x - xHat)) =
      (τ * x - xHat * τHat) ^ 2 / τ := by
    field_simp [hτ.ne', hτHat.ne']
    ring
  have hnonneg : 0 ≤ (τ * x - xHat * τHat) ^ 2 / τ := by positivity
  linarith

/-- Joint concavity of `(x, τ) ↦ scaQuadOverInvLowerBound xHat τHat x τ` on `ℝ × (0, ∞)`. -/
theorem scaQuadOverInvLowerBound_concaveOn (xHat τHat : ℝ) :
    ConcaveOn ℝ (Set.univ ×ˢ Set.Ioi 0)
      (fun p : ℝ × ℝ ↦ scaQuadOverInvLowerBound xHat τHat p.1 p.2) := by
  refine ⟨convex_univ.prod (convex_Ioi 0), ?_⟩
  rintro ⟨x₁, τ₁⟩ h₁ ⟨x₂, τ₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and] at h₁ h₂
  have hden : 0 < a * τ₁ + b * τ₂ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using h₂
    · linarith [mul_pos ha_pos h₁, mul_nonneg hb h₂.le]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, scaQuadOverInvLowerBound_def]
  have hinv_diff :
      (a * (1 / τ₁) + b * (1 / τ₂) - 1 / (a * τ₁ + b * τ₂)) *
        (τ₁ * τ₂ * (a * τ₁ + b * τ₂)) =
      a * b * (τ₁ - τ₂) ^ 2 := by
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    field_simp [h₁.ne', h₂.ne', hden.ne']
    rw [hb_eq]
    ring
  have hinv_ge : 1 / (a * τ₁ + b * τ₂) ≤ a * (1 / τ₁) + b * (1 / τ₂) := by
    have hnonneg : 0 ≤ a * b * (τ₁ - τ₂) ^ 2 := by positivity
    have hpos_prod : 0 < τ₁ * τ₂ * (a * τ₁ + b * τ₂) := by positivity
    nlinarith
  have hlin :
      a * (xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ₁ - 1 / τHat) +
          2 * xHat * τHat * (x₁ - xHat)) +
        b * (xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ₂ - 1 / τHat) +
          2 * xHat * τHat * (x₂ - xHat)) =
      xHat ^ 2 * τHat -
        xHat ^ 2 * τHat ^ 2 * ((a * (1 / τ₁) + b * (1 / τ₂)) - 1 / τHat) +
        2 * xHat * τHat * ((a * x₁ + b * x₂) - xHat) := by
    calc
      a * (xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ₁ - 1 / τHat) +
            2 * xHat * τHat * (x₁ - xHat)) +
          b * (xHat ^ 2 * τHat - xHat ^ 2 * τHat ^ 2 * (1 / τ₂ - 1 / τHat) +
            2 * xHat * τHat * (x₂ - xHat))
          = (a + b) * (xHat ^ 2 * τHat + xHat ^ 2 * τHat ^ 2 * (1 / τHat) -
              2 * xHat * τHat * xHat) -
            xHat ^ 2 * τHat ^ 2 * (a * (1 / τ₁) + b * (1 / τ₂)) +
            2 * xHat * τHat * (a * x₁ + b * x₂) := by ring
      _ = 1 * (xHat ^ 2 * τHat + xHat ^ 2 * τHat ^ 2 * (1 / τHat) -
              2 * xHat * τHat * xHat) -
            xHat ^ 2 * τHat ^ 2 * (a * (1 / τ₁) + b * (1 / τ₂)) +
            2 * xHat * τHat * (a * x₁ + b * x₂) := by rw [hab]
      _ = xHat ^ 2 * τHat -
            xHat ^ 2 * τHat ^ 2 * ((a * (1 / τ₁) + b * (1 / τ₂)) - 1 / τHat) +
            2 * xHat * τHat * ((a * x₁ + b * x₂) - xHat) := by ring
  rw [hlin]
  nlinarith [mul_nonneg (sq_nonneg xHat) (sq_nonneg τHat)]

/-- Erratum 3 witness: the literal Taylor expression printed on line 390 (omitting the square on
`1 / τHat` in the second denominator) is not a global lower bound on `τ * x ^ 2`. -/
theorem not_le_of_uncorrected_sca_taylor_bound :
    ∃ (xHat τHat x τ : ℝ), 0 < τ ∧ 0 < τHat ∧
      ¬ (xHat ^ 2 / (1 / τHat) - (xHat ^ 2 / (1 / τHat)) * (1 / τ - 1 / τHat) +
          (2 * xHat / (1 / τHat)) * (x - xHat) ≤ τ * x ^ 2) := by
  refine ⟨1, 2, 1, 3 / 2, by norm_num, by norm_num, ?_⟩
  norm_num

/-! ### SCA/SDR Subproblem `(10)` and Section IV-A Rank-One Equivalence -/

/-- Surrogate channel gain right-hand side of `(10b)` around `(VHat, τHat)`. -/
noncomputable def scaSurrogateChannelGain {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τ₀ : ℝ) : ℝ :=
  ∑ k : Fin K, (PA * η k / σSq) *
    scaQuadOverInvLowerBound
      ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
      ((V * channelLiftMatrix g (hr k) (hd k)).trace).re τ₀

lemma scaSurrogateChannelGain_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τ₀ : ℝ) :
    scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V τ₀ =
      ∑ k : Fin K, (PA * η k / σSq) *
        scaQuadOverInvLowerBound
          ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
          ((V * channelLiftMatrix g (hr k) (hd k)).trace).re τ₀ := by
  delta scaSurrogateChannelGain; rfl

/-- Feasibility predicate for the rank-relaxed semidefinite program (SDR) subproblem of `(10)`. -/
def IsSDRSubproblemFeasible {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (τ₀ τ₁ : ℝ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (S : ℝ) : Prop :=
  S ≤ scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V τ₀ ∧
    τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ (∀ i : Fin (N + 1), V i i = 1) ∧ V.PosSemidef

lemma isSDRSubproblemFeasible_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (τ₀ τ₁ : ℝ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (S : ℝ) :
    IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S =
      (S ≤ scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V τ₀ ∧
        τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ (∀ i : Fin (N + 1), V i i = 1) ∧ V.PosSemidef) := by
  delta IsSDRSubproblemFeasible; rfl

@[simp, grind =]
lemma isSDRSubproblemFeasible_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (τ₀ τ₁ : ℝ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (S : ℝ) :
    IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S ↔
      S ≤ scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V τ₀ ∧
        τ₀ + τ₁ ≤ Tmax ∧ 0 ≤ τ₀ ∧ 0 ≤ τ₁ ∧ (∀ i : Fin (N + 1), V i i = 1) ∧ V.PosSemidef := by
  rw [isSDRSubproblemFeasible_def]

/-- Feasibility predicate for the rank-constrained SCA subproblem `(10)`
(`\label{probm:SDR:20}`). -/
def IsSCASubproblemFeasible {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (τ₀ τ₁ : ℝ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (S : ℝ) : Prop :=
  IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S ∧ V.rank = 1

lemma isSCASubproblemFeasible_def {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (τ₀ τ₁ : ℝ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (S : ℝ) :
    IsSCASubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S =
      (IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S ∧ V.rank = 1) := by
  delta IsSCASubproblemFeasible; rfl

@[simp, grind =]
lemma isSCASubproblemFeasible_iff {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    (PA σSq Tmax : ℝ) (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ)
    (τ₀ τ₁ : ℝ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (S : ℝ) :
    IsSCASubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S ↔
      IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S ∧ V.rank = 1 := by
  rw [isSCASubproblemFeasible_def]

/-- Dropping the rank-one constraint relaxes the SCA subproblem `(10)` to the SDR subproblem. -/
theorem sdr_relaxes_sca {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} {VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {τHat : ℝ}
    {τ₀ τ₁ : ℝ} {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {S : ℝ}
    (h : IsSCASubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S) :
    IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S :=
  h.1

/-- Every rank-one feasible tuple of the SCA subproblem `(10)` with `0 < τ₀`, `0 < τHat`, and
`0 ≤ S` recovers a feasible static phase-shift vector `v₀` of `(6)` achieving at least the
surrogate objective `joObjective τ₁ S`. -/
theorem sca_feasible_gives_staticP1_feasible_ge {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} {VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {τHat : ℝ}
    {τ₀ τ₁ : ℝ} {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {S : ℝ}
    (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (hτ₀ : 0 < τ₀) (hτHat : 0 < τHat) (hS : 0 ≤ S)
    (hfeas : IsSCASubproblemFeasible g hr hd η PA σSq Tmax VHat τHat τ₀ τ₁ V S) :
    ∃ v₀ : EuclideanSpace ℂ (Fin N),
      IsStaticP1Feasible Tmax τ₀ τ₁ v₀ ∧
      V = phaseLiftMatrix v₀ ∧
      joObjective τ₁ S ≤ staticP1Objective g hr hd η PA σSq τ₀ τ₁ v₀ := by
  rcases hfeas with ⟨⟨hSurr, hsumT, hτ₀_nonneg, hτ₁, hdiag, hpsd⟩, hrank⟩
  obtain ⟨v₀, hv₀, rfl⟩ := exists_unitPhase_of_rank_one_posSemidef_diag_one hpsd hdiag hrank
  have hSlack :
      S ≤ ∑ k : Fin K, (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq := by
    refine hSurr.trans ?_
    rw [scaSurrogateChannelGain_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hw_nonneg : 0 ≤ PA * η k / σSq := div_nonneg (mul_nonneg hPA (hη k)) hσ.le
    have hlb := scaQuadOverInvLowerBound_le
      ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re
      ((phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k)).trace).re hτ₀ hτHat
    have htr := (trace_phaseLiftMatrix_mul_channelLiftMatrix_eq g hr hd k v₀).1
    calc
      (PA * η k / σSq) *
          scaQuadOverInvLowerBound
            ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
            ((phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k)).trace).re τ₀
          ≤ (PA * η k / σSq) *
              (τ₀ * ((phaseLiftMatrix v₀ * channelLiftMatrix g (hr k) (hd k)).trace).re ^ 2) :=
        mul_le_mul_of_nonneg_left hlb hw_nonneg
      _ = (τ₀ * PA * η k * ‖effectiveChannel g hr hd k v₀‖ ^ 4) / σSq := by
        rw [htr]
        ring
  have hjo : IsJOFeasible g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ :=
    ⟨hSlack, hsumT, hτ₀_nonneg, hτ₁, hv₀⟩
  exact ⟨v₀, ⟨hsumT, hτ₀_nonneg, hτ₁, hv₀⟩, rfl,
    joObjective_le_staticP1Objective g hr hd η hσ hS hjo⟩

/-- Joint concavity of `(V, τ₀) ↦ scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V τ₀`
over `ℝ` on `Set.univ ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem concaveOn_scaSurrogateChannelGain {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ) :
    ConcaveOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun p : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × ℝ ↦
        scaSurrogateChannelGain g hr hd η PA σSq VHat τHat p.1 p.2) := by
  refine ⟨convex_univ.prod (convex_Ioi 0), ?_⟩
  rintro ⟨V₁, τ₁⟩ h₁ ⟨V₂, τ₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and] at h₁ h₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, scaSurrogateChannelGain_def]
  have hlin : ∀ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      (((a • V₁ + b • V₂) * Q).trace).re =
        a * ((V₁ * Q).trace).re + b * ((V₂ * Q).trace).re := fun Q ↦ by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
  calc
    a * ∑ k : Fin K, (PA * η k / σSq) *
          scaQuadOverInvLowerBound
            ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
            ((V₁ * channelLiftMatrix g (hr k) (hd k)).trace).re τ₁ +
        b * ∑ k : Fin K, (PA * η k / σSq) *
          scaQuadOverInvLowerBound
            ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
            ((V₂ * channelLiftMatrix g (hr k) (hd k)).trace).re τ₂
        = ∑ k : Fin K, (PA * η k / σSq) *
            (a * scaQuadOverInvLowerBound
              ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
              ((V₁ * channelLiftMatrix g (hr k) (hd k)).trace).re τ₁ +
            b * scaQuadOverInvLowerBound
              ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
              ((V₂ * channelLiftMatrix g (hr k) (hd k)).trace).re τ₂) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ ≤ ∑ k : Fin K, (PA * η k / σSq) *
          scaQuadOverInvLowerBound
            ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat
            (((a • V₁ + b • V₂) * channelLiftMatrix g (hr k) (hd k)).trace).re
            (a * τ₁ + b * τ₂) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [hlin (channelLiftMatrix g (hr k) (hd k))]
          have hw_nonneg : 0 ≤ PA * η k / σSq := div_nonneg (mul_nonneg hPA (hη k)) hσ.le
          have hconc :=
            (scaQuadOverInvLowerBound_concaveOn
              ((VHat * channelLiftMatrix g (hr k) (hd k)).trace).re τHat).2
              (x := (((V₁ * channelLiftMatrix g (hr k) (hd k)).trace).re, τ₁))
              (y := (((V₂ * channelLiftMatrix g (hr k) (hd k)).trace).re, τ₂))
              ⟨trivial, h₁⟩ ⟨trivial, h₂⟩ ha hb hab
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc
          exact mul_le_mul_of_nonneg_left hconc hw_nonneg

/-- Convexity over `ℝ` of the SDR feasible set with positive downlink duration `0 < τ₀`. -/
theorem convex_sdrSubproblemFeasibleSet {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax : ℝ} (hη : ∀ k, 0 ≤ η k) (hPA : 0 ≤ PA) (hσ : 0 < σSq)
    (VHat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (τHat : ℝ) :
    Convex ℝ {q : ℝ × ℝ × Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × ℝ |
      IsSDRSubproblemFeasible g hr hd η PA σSq Tmax VHat τHat q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      0 < q.1} := by
  rintro ⟨τ₀₁, τ₁₁, V₁, S₁⟩ h₁ ⟨τ₀₂, τ₁₂, V₂, S₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isSDRSubproblemFeasible_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨⟨hS₁, hsum₁, hτ₀₁_nonneg, hτ₁₁, hdiag₁, hpsd₁⟩, hτ₀₁_pos⟩
  rcases h₂ with ⟨⟨hS₂, hsum₂, hτ₀₂_nonneg, hτ₁₂, hdiag₂, hpsd₂⟩, hτ₀₂_pos⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨⟨?_, ?_, by positivity, by positivity, ?_, (hpsd₁.smul ha).add (hpsd₂.smul hb)⟩, ?_⟩
  · have hconc :=
      (concaveOn_scaSurrogateChannelGain g hr hd η hη hPA hσ VHat τHat).2
        (x := (V₁, τ₀₁)) (y := (V₂, τ₀₂)) ⟨trivial, hτ₀₁_pos⟩ ⟨trivial, hτ₀₂_pos⟩ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc
    have hcomb :
        a * S₁ + b * S₂ ≤
          a * scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V₁ τ₀₁ +
            b * scaSurrogateChannelGain g hr hd η PA σSq VHat τHat V₂ τ₀₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hS₁ ha) (mul_le_mul_of_nonneg_left hS₂ hb)
    exact hcomb.trans hconc
  · calc
      (a * τ₀₁ + b * τ₀₂) + (a * τ₁₁ + b * τ₁₂)
          = a * (τ₀₁ + τ₁₁) + b * (τ₀₂ + τ₁₂) := by ring
      _ ≤ a * Tmax + b * Tmax :=
            add_le_add (mul_le_mul_of_nonneg_left hsum₁ ha) (mul_le_mul_of_nonneg_left hsum₂ hb)
      _ = (a + b) * Tmax := by ring
      _ = Tmax := by rw [hab, one_mul]
  · intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hdiag₁ i, hdiag₂ i, mul_one]
    exact_mod_cast hab
  · rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hτ₀₂_pos
    · linarith [mul_pos ha_pos hτ₀₁_pos, mul_nonneg hb hτ₀₂_nonneg]

/-- Self-feasibility of the expansion point `(τHat, τ₁, phaseLiftMatrix vHat, S)` in the
SCA subproblem `(10)`, achieving exact equality with `staticP1Objective`. -/
theorem isSCASubproblemFeasible_self {K N : ℕ} (g : EuclideanSpace ℂ (Fin N))
    (hr : Fin K → EuclideanSpace ℂ (Fin N)) (hd : Fin K → ℂ) (η : Fin K → ℝ)
    {PA σSq Tmax τHat τ₁ : ℝ} {vHat : EuclideanSpace ℂ (Fin N)}
    (hτHat : 0 < τHat) (hfeas : IsStaticP1Feasible Tmax τHat τ₁ vHat) :
    let S := ∑ k : Fin K, (τHat * PA * η k * ‖effectiveChannel g hr hd k vHat‖ ^ 4) / σSq
    IsSCASubproblemFeasible g hr hd η PA σSq Tmax (phaseLiftMatrix vHat) τHat
      τHat τ₁ (phaseLiftMatrix vHat) S ∧
      joObjective τ₁ S = staticP1Objective g hr hd η PA σSq τHat τ₁ vHat := by
  dsimp only
  obtain ⟨-, heq⟩ := isJOFeasible_exact_slack g hr hd η (PA := PA) (σSq := σSq) hfeas
  rcases hfeas with ⟨hsumT, hτHat_nonneg, hτ₁, hvHat⟩
  refine ⟨⟨⟨?_, hsumT, hτHat_nonneg, hτ₁, phaseLiftMatrix_diag_eq_one hvHat,
    posSemidef_phaseLiftMatrix vHat⟩, rank_phaseLiftMatrix_eq_one vHat⟩, heq⟩
  rw [scaSurrogateChannelGain_def]
  refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [scaQuadOverInvLowerBound_self _ hτHat.ne',
    (trace_phaseLiftMatrix_mul_channelLiftMatrix_eq g hr hd k vHat).1]
  ring

/-- Unconditional non-degenerate witness for `IsOptimalJO` and `IsSCASubproblemFeasible` with
strictly positive parameters and strictly positive optimal objective value. -/
theorem exists_isOptimalJO_and_scaFeasible_pos :
    ∃ (g : EuclideanSpace ℂ (Fin 1)) (hr : Fin 1 → EuclideanSpace ℂ (Fin 1))
      (hd : Fin 1 → ℂ) (η : Fin 1 → ℝ) (PA σSq Tmax τ₀ τ₁ S : ℝ)
      (v₀ : EuclideanSpace ℂ (Fin 1))
      (V : Matrix (Fin 2) (Fin 2) ℂ),
      0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
      IsOptimalJO g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧
      0 < joObjective τ₁ S ∧
      IsSCASubproblemFeasible g hr hd η PA σSq Tmax V 1 1 1 V 1 := by
  let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  obtain ⟨τ₀, τ₁, S, v₀, hopt⟩ :=
    exists_isOptimalJO u (fun _ : Fin 1 ↦ u) (0 : Fin 1 → ℂ) (fun _ : Fin 1 ↦ (1 : ℝ))
      (PA := 1) (σSq := 1) (Tmax := 2) (fun _ ↦ zero_le_one) zero_le_one one_pos (by norm_num)
  have heff : effectiveChannel u (fun _ : Fin 1 ↦ u) 0 (0 : Fin 1) u = 1 := by
    simp [effectiveChannel_def, PiLp.inner_apply, u]
  refine ⟨u, fun _ ↦ u, 0, fun _ ↦ 1, 1, 1, 2, τ₀, τ₁, S, v₀, phaseLiftMatrix u,
    one_pos, one_pos, two_pos, fun _ ↦ ⟨one_pos, le_rfl⟩, hopt, ?_, ?_⟩
  · have hfeas_jo : IsJOFeasible u (fun _ : Fin 1 ↦ u) 0 (fun _ ↦ 1) 1 1 2 1 1 1 u := by
      refine ⟨?_, by norm_num, zero_le_one, zero_le_one, isUnitPhase_one⟩
      simp [heff]
    have hval_jo : joObjective 1 1 = 1 := by
      rw [joObjective_def, one_div_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
        Real.logb_self_eq_one one_lt_two]
    calc
      (0 : ℝ) < 1 := one_pos
      _ = joObjective 1 1 := hval_jo.symm
      _ ≤ joObjective τ₁ S := hopt.2.2 1 1 1 u hfeas_jo zero_le_one
  · have hfeas_st : IsStaticP1Feasible 2 1 1 u :=
      ⟨by norm_num, zero_le_one, zero_le_one, isUnitPhase_one⟩
    have hself :=
      (isSCASubproblemFeasible_self u (fun _ : Fin 1 ↦ u) 0 (fun _ ↦ 1)
        (PA := 1) (σSq := 1) one_pos hfeas_st).1
    convert hself using 1
    simp [heff]

/-- Section IV-A spectral rank-one equivalence: for a positive-semidefinite matrix
`V : Matrix (Fin m) (Fin m) ℂ` with `1 ≤ m`, `V.rank ≤ 1` if and only if
`Re(Tr(V)) - λ_max(V) ≤ 0`. -/
theorem hermitian_posSemidef_rank_le_one_iff_trace_sub_maxEigenvalue_le_zero {m : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin m) ℂ} (hV : V.PosSemidef) :
    V.rank ≤ 1 ↔ (V.trace).re - (⨆ i, hV.1.eigenvalues i) ≤ 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let ev : Fin m → ℝ := hV.1.eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ ev i := fun i ↦ hV.eigenvalues_nonneg i
  have htr : (V.trace).re = ∑ i : Fin m, ev i := by
    rw [hV.1.trace_eq_sum_eigenvalues]
    simp [ev]
  have hrank : V.rank = Fintype.card {i : Fin m // ev i ≠ 0} := hV.1.rank_eq_card_non_zero_eigs
  rw [hrank, htr, sub_nonpos]
  constructor
  · intro hcard
    by_cases hall : ∀ i : Fin m, ev i = 0
    · simp only [hall, Finset.sum_const_zero]
      obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
      exact le_trans (hev_nonneg i₀) (le_ciSup (Finite.bddAbove_range ev) i₀)
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hother : ∀ i : Fin m, i ≠ j → ev i = 0 := by
        intro i hij
        by_contra hne
        have hsub : Subsingleton {i : Fin m // ev i ≠ 0} :=
          Fintype.card_le_one_iff_subsingleton.mp hcard
        exact hij (congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨i, hne⟩ ⟨j, hj⟩))
      have hsum : ∑ i : Fin m, ev i = ev j :=
        Finset.sum_eq_single j (fun i _ hij ↦ hother i hij)
          (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)
      rw [hsum]
      exact le_ciSup (Finite.bddAbove_range ev) j
  · intro hle
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := ev)
    rw [← hi₀, ← Finset.add_sum_erase Finset.univ ev (Finset.mem_univ i₀)] at hle
    have herase_zero : ∑ i ∈ Finset.univ.erase i₀, ev i = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hev_nonneg i)
    have hother : ∀ i : Fin m, i ≠ i₀ → ev i = 0 := by
      intro i hij
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hev_nonneg j)).mp herase_zero i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    rw [Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha : a.1 = i₀ := by
      by_contra hne
      exact a.2 (hother a.1 hne)
    have hb : b.1 = i₀ := by
      by_contra hne
      exact b.2 (hother b.1 hne)
    exact ha.trans hb.symm

/-- Section IV-A exact rank-one equivalence for unit-diagonal Hermitian PSD matrices:
for `V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ` with `V.PosSemidef` and unit diagonal
`V i i = 1`, `V.rank = 1` if and only if `Re(Tr(V)) - λ_max(V) ≤ 0`. -/
theorem hermitian_posSemidef_diag_one_rank_eq_one_iff {N : ℕ}
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hV : V.PosSemidef) (hdiag : ∀ i, V i i = 1) :
    V.rank = 1 ↔ (V.trace).re - (⨆ i, hV.1.eigenvalues i) ≤ 0 := by
  have hle :=
    hermitian_posSemidef_rank_le_one_iff_trace_sub_maxEigenvalue_le_zero (Nat.succ_pos N) hV
  have hone_le : 1 ≤ V.rank := by
    dsimp [Matrix.rank]
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨V *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩, ?_⟩
    intro hzero
    have hcomp := congrFun (congrArg Subtype.val hzero) 0
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      hdiag 0] at hcomp
    exact one_ne_zero hcomp
  exact ⟨fun h ↦ hle.mp h.le, fun h ↦ le_antisymm (hle.mpr h) hone_le⟩

/-- Unconditional non-degenerate witness for `IsOptimalJO` and `IsSCASubproblemFeasible` with
nonzero direct channels (`hd ≠ 0`), strictly positive parameters, and strictly positive optimal
and surrogate objective values for `K = 2, N = 2`. -/
theorem exists_isOptimalJO_and_scaFeasible_nontrivial_witness :
    ∃ (g : EuclideanSpace ℂ (Fin 2)) (hr : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hd : Fin 2 → ℂ)
      (η : Fin 2 → ℝ) (PA σSq Tmax τ₀ τ₁ S S_sca : ℝ)
      (v₀ : EuclideanSpace ℂ (Fin 2))
      (V : Matrix (Fin 3) (Fin 3) ℂ),
      hd ≠ 0 ∧ 0 < PA ∧ 0 < σSq ∧ 0 < Tmax ∧ (∀ k, 0 < η k ∧ η k ≤ 1) ∧
        IsOptimalJO g hr hd η PA σSq Tmax τ₀ τ₁ S v₀ ∧
        0 < joObjective τ₁ S ∧
        0 < S_sca ∧
        IsSCASubproblemFeasible g hr hd η PA σSq Tmax V 1 1 1 V S_sca ∧
        0 < joObjective 1 S_sca := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let hr : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u
  let hd : Fin 2 → ℂ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun _ ↦ 1
  have hhd : hd ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  obtain ⟨τ₀, τ₁, S, v₀, hopt⟩ :=
    exists_isOptimalJO u hr hd η (PA := 1) (σSq := 1) (Tmax := 2)
      (fun _ ↦ zero_le_one) zero_le_one one_pos (by norm_num)
  have heff : ∀ k : Fin 2, effectiveChannel u hr hd k u = 3 := by
    intro k
    rw [effectiveChannel_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [cascadeChannel_apply, RCLike.inner_apply, starRingEnd_apply, u, hr, hd]
    norm_num
  have hsum162 :
      (∑ k : Fin 2, (1 * 1 * η k * ‖effectiveChannel u hr hd k u‖ ^ 4) / 1) = 162 := by
    rw [Fin.sum_univ_two, heff 0, heff 1]
    simp only [η]
    norm_num
  have hjo_pos : 0 < joObjective τ₁ S := by
    have hfeas_jo : IsJOFeasible u hr hd η 1 1 2 1 1 162 u :=
      ⟨hsum162.ge, by norm_num, zero_le_one, zero_le_one, isUnitPhase_one⟩
    have hval_jo : joObjective 1 162 = Real.logb 2 163 := by
      rw [joObjective_def]
      norm_num
    calc
      (0 : ℝ) < Real.logb 2 163 := Real.logb_pos one_lt_two (by norm_num)
      _ = joObjective 1 162 := hval_jo.symm
      _ ≤ joObjective τ₁ S := hopt.2.2 1 1 162 u hfeas_jo (by norm_num)
  have hsca_feas :
      IsSCASubproblemFeasible u hr hd η 1 1 2
        (phaseLiftMatrix u) 1 1 1 (phaseLiftMatrix u) 162 := by
    have hfeas_st : IsStaticP1Feasible 2 1 1 u :=
      ⟨by norm_num, zero_le_one, zero_le_one, isUnitPhase_one⟩
    have hself :=
      (isSCASubproblemFeasible_self u hr hd η (PA := 1) (σSq := 1) one_pos hfeas_st).1
    rwa [hsum162] at hself
  have hsca_obj_pos : 0 < joObjective 1 162 := by
    rw [joObjective_def]
    exact mul_pos one_pos (Real.logb_pos one_lt_two (by norm_num))
  exact ⟨u, hr, hd, η, 1, 1, 2, τ₀, τ₁, S, 162, v₀, phaseLiftMatrix u,
    hhd, one_pos, one_pos, two_pos, fun _ ↦ ⟨one_pos, le_rfl⟩,
    hopt, hjo_pos, by norm_num, hsca_feas, hsca_obj_pos⟩

end Papers.arxiv_2102_08739
