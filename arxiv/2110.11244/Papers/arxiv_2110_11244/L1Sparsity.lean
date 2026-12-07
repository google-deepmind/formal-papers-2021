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

public import Papers.arxiv_2110_11244.L1Formulation
public import Papers.arxiv_2110_11244.L1KKT
public import Papers.arxiv_2110_11244.MissingPower

/-!
# Three-Phase Infeasibility Analysis: Dual Screening, Perturbed KKT, and $L_1$ Sparsity

Dual-multiplier screening rules, nonsmooth subgradient KKT necessity, and perturbed complementary
slackness threshold bounds for the $L_1$-norm Three-Phase Infeasibility Analysis (TPIA)
formulations (`l1NormNLP`, `l1NormPQNLP`, `splitL1NLP`, `splitL1PQNLP`).

## Main declarations

- `Papers.arxiv_2110_11244.splitL1_dual_sum_eq_two`,
  `Papers.arxiv_2110_11244.abs_dual_le_one_of_isRepairedSplitL1BranchStationary`
- `Papers.arxiv_2110_11244.splitL1_sign_locking_of_compl`,
  `Papers.arxiv_2110_11244.splitL1_strict_interior_dual_screening`
- `Papers.arxiv_2110_11244.exists_kkt_dual_screening_of_isLocalMinOn_splitL1NLP`,
  `Papers.arxiv_2110_11244.exists_kkt_dual_screening_of_isLocalMinOn_splitL1PQNLP`
- `Papers.arxiv_2110_11244.exists_subgradient_kkt_screening_of_isLocalMinOn_l1Norm`,
  `Papers.arxiv_2110_11244.exists_subgradient_kkt_screening_of_isLocalMinOn_l1NormPQ`
- Screening & node-count bounds (`thresholdedInfeasibleNodeCount_le_card_saturated`)
- `Papers.arxiv_2110_11244.sum_split_le_div_of_perturbedComplSlackness`,
  `Papers.arxiv_2110_11244.l1NormObj_le_div_of_perturbedComplSlackness`,
  `Papers.arxiv_2110_11244.maxPhaseCurrentMag_le_div_of_perturbedComplSlackness`,
  `Papers.arxiv_2110_11244.thresholdedInfeasibleNodeCount_eq_zero_of_perturbedComplSlackness`,
  `Papers.arxiv_2110_11244.thresholdedInfeasibleNodeCount_le_card_of_perturbedComplSlackness`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (Subsection III-D, lines 71, 130–155): split-$L_1$ dual feasibility,
  subgradient/KKT screening of sparse infeasibility currents, and perturbed complementary
  slackness.
- `Results.tex` (lines 65, 69, 83): classification of small perturbed currents below
  `defaultInfeasibilityThreshold` (`1e-3`), localization via nonzero phase magnitudes, and
  preservation of zero-current nodes under missing-power restoration.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. Dual Sum Identities, Unit Box Bounds, and Sign Locking -/

section DualBoxBounds

/-- From `IsRepairedSplitL1BranchStationary`, the split-branch inequality multiplier pairs at
every index sum to `2`: `muRPos i + muRNeg i = 2` and `muIPos i + muINeg i = 2`. -/
theorem splitL1_dual_sum_eq_two {ι : Type*}
    {lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg) :
    ∀ i, muRPos i + muRNeg i = 2 ∧ muIPos i + muINeg i = 2 := by
  rw [isRepairedSplitL1BranchStationary_iff] at hbr
  intro i
  exact ⟨by linarith [hbr.1 i, hbr.2.1 i], by linarith [hbr.2.2.1 i, hbr.2.2.2 i]⟩

/-- From `IsRepairedSplitL1BranchStationary` and dual nonnegativity, the equality multipliers lie
in `[-1, 1]` (`|lamR i| ≤ 1`, `|lamI i| ≤ 1`) and all inequality multipliers lie in `[0, 2]`. -/
theorem abs_dual_le_one_of_isRepairedSplitL1BranchStationary {ι : Type*}
    {lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hnn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) :
    ∀ i, |lamR i| ≤ 1 ∧ |lamI i| ≤ 1 ∧
      muRPos i ≤ 2 ∧ muRNeg i ≤ 2 ∧ muIPos i ≤ 2 ∧ muINeg i ≤ 2 := by
  rw [isRepairedSplitL1BranchStationary_iff] at hbr
  intro i
  obtain ⟨hRP, hRN, hIP, hIN⟩ := hnn i
  refine ⟨abs_le.2 ⟨by linarith [hbr.2.1 i], by linarith [hbr.1 i]⟩,
    abs_le.2 ⟨by linarith [hbr.2.2.2 i], by linarith [hbr.2.2.1 i]⟩,
    by linarith [hbr.1 i, hbr.2.1 i], by linarith [hbr.1 i, hbr.2.1 i],
    by linarith [hbr.2.2.1 i, hbr.2.2.2 i], by linarith [hbr.2.2.1 i, hbr.2.2.2 i]⟩

/-- **Branch sign locking under exact complementarity**: whenever a split branch current component
is nonzero under `IsRepairedSplitL1BranchStationary` and exact complementary slackness, its own
inequality multiplier vanishes, the opposite inequality multiplier equals `2`, and the dual
variable is locked to `±1`. -/
theorem splitL1_sign_locking_of_compl {ι : Type*}
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hcomp : ∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
      muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) (i : ι) :
    (ifRPos i ≠ 0 → lamR i = 1 ∧ muRPos i = 0 ∧ muRNeg i = 2) ∧
    (ifRNeg i ≠ 0 → lamR i = -1 ∧ muRNeg i = 0 ∧ muRPos i = 2) ∧
    (ifIPos i ≠ 0 → lamI i = 1 ∧ muIPos i = 0 ∧ muINeg i = 2) ∧
    (ifINeg i ≠ 0 → lamI i = -1 ∧ muINeg i = 0 ∧ muIPos i = 2) := by
  rw [isRepairedSplitL1BranchStationary_iff] at hbr
  obtain ⟨hcRP, hcRN, hcIP, hcIN⟩ := hcomp i
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_, fun hne ↦ ?_, fun hne ↦ ?_⟩
  · have hm : muRPos i = 0 := (mul_eq_zero.1 hcRP).resolve_right hne
    exact ⟨by linarith [hbr.1 i], hm, by linarith [hbr.1 i, hbr.2.1 i]⟩
  · have hm : muRNeg i = 0 := (mul_eq_zero.1 hcRN).resolve_right hne
    exact ⟨by linarith [hbr.2.1 i], hm, by linarith [hbr.1 i, hbr.2.1 i]⟩
  · have hm : muIPos i = 0 := (mul_eq_zero.1 hcIP).resolve_right hne
    exact ⟨by linarith [hbr.2.2.1 i], hm, by linarith [hbr.2.2.1 i, hbr.2.2.2 i]⟩
  · have hm : muINeg i = 0 := (mul_eq_zero.1 hcIN).resolve_right hne
    exact ⟨by linarith [hbr.2.2.2 i], hm, by linarith [hbr.2.2.1 i, hbr.2.2.2 i]⟩

/-- **Strict-interior dual screening under exact complementarity**: whenever `|lamR i| < 1` (resp.
`|lamI i| < 1`), both positive and negative split branch currents and the net slack current
vanish at index `i`. -/
theorem splitL1_strict_interior_dual_screening {ι : Type*}
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hcomp : ∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
      muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) (i : ι) :
    (|lamR i| < 1 → ifRPos i = 0 ∧ ifRNeg i = 0 ∧ (ifRPos - ifRNeg) i = 0) ∧
    (|lamI i| < 1 → ifIPos i = 0 ∧ ifINeg i = 0 ∧ (ifIPos - ifINeg) i = 0) := by
  rw [isRepairedSplitL1BranchStationary_iff] at hbr
  obtain ⟨hcRP, hcRN, hcIP, hcIN⟩ := hcomp i
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
    have hm1 : muRPos i ≠ 0 := by linarith [hbr.1 i]
    have hm2 : muRNeg i ≠ 0 := by linarith [hbr.2.1 i]
    have h1 : ifRPos i = 0 := (mul_eq_zero.1 hcRP).resolve_left hm1
    have h2 : ifRNeg i = 0 := (mul_eq_zero.1 hcRN).resolve_left hm2
    exact ⟨h1, h2, by simp [h1, h2]⟩
  · obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
    have hm1 : muIPos i ≠ 0 := by linarith [hbr.2.2.1 i]
    have hm2 : muINeg i ≠ 0 := by linarith [hbr.2.2.2 i]
    have h1 : ifIPos i = 0 := (mul_eq_zero.1 hcIP).resolve_left hm1
    have h2 : ifINeg i = 0 := (mul_eq_zero.1 hcIN).resolve_left hm2
    exact ⟨h1, h2, by simp [h1, h2]⟩

end DualBoxBounds

/-! ### 2. End-to-End KKT Screening for Smooth Split-$L_1$ and Nonsmooth $L_1$ Minimizers -/

section MinimizerScreening

/-- **KKT dual screening for `splitL1NLP` local minimizers**: every feasible local minimizer on
`(splitL1NLP net).feasibleSet` admits KKT multipliers `(lamR, lamI, muRPos, muRNeg, muIPos,
muINeg)` with `|lamR i| ≤ 1`, `|lamI i| ≤ 1`, dual sum `= 2`, branch sign locking, and strict
interior dual screening. -/
theorem exists_kkt_dual_screening_of_isLocalMinOn_splitL1NLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hfeas : IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q)
    (hmin : IsLocalMinOn (splitL1NLP net).obj (splitL1NLP net).feasibleSet
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)) :
    ∃ lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ,
      (splitL1NLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ∧
      IsNetworkStationary net vR vI q lamR lamI ∧
      (∀ i, |lamR i| ≤ 1 ∧ |lamI i| ≤ 1 ∧
        0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i ∧
        muRPos i + muRNeg i = 2 ∧ muIPos i + muINeg i = 2) ∧
      (∀ i, (ifRPos i ≠ 0 → lamR i = 1) ∧ (ifRNeg i ≠ 0 → lamR i = -1) ∧
        (ifIPos i ≠ 0 → lamI i = 1) ∧ (ifINeg i ≠ 0 → lamI i = -1)) ∧
      (∀ i, (|lamR i| < 1 → ifRPos i = 0 ∧ ifRNeg i = 0 ∧ (ifRPos - ifRNeg) i = 0) ∧
        (|lamI i| < 1 → ifIPos i = 0 ∧ ifINeg i = 0 ∧ (ifIPos - ifINeg) i = 0)) := by
  obtain ⟨lamR, lamI, muRPos, muRNeg, muIPos, muINeg, hkkt, hnn, hcomp, hbr, hstat⟩ :=
    exists_isKKTPoint_splitL1NLP_of_isLocalMinOn net hfeas hmin
  have hsum := splitL1_dual_sum_eq_two hbr
  have hbd := abs_dual_le_one_of_isRepairedSplitL1BranchStationary hbr hnn
  refine ⟨lamR, lamI, muRPos, muRNeg, muIPos, muINeg, hkkt, hstat, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ splitL1_strict_interior_dual_screening hbr hcomp i⟩
  · exact ⟨(hbd i).1, (hbd i).2.1, (hnn i).1, (hnn i).2.1, (hnn i).2.2.1, (hnn i).2.2.2,
      (hsum i).1, (hsum i).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := splitL1_sign_locking_of_compl hbr hcomp i
    exact ⟨fun h ↦ (h1 h).1, fun h ↦ (h2 h).1, fun h ↦ (h3 h).1, fun h ↦ (h4 h).1⟩

/-- **PQ-bus KKT dual screening for `splitL1PQNLP` local minimizers**. -/
theorem exists_kkt_dual_screening_of_isLocalMinOn_splitL1PQNLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hfeas : IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI)
    (hmin : IsLocalMinOn (splitL1PQNLP net).obj (splitL1PQNLP net).feasibleSet
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) :
    ∃ lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ,
      (splitL1PQNLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ∧
      IsPQNetworkStationary net vR vI lamR lamI ∧
      (∀ i, |lamR i| ≤ 1 ∧ |lamI i| ≤ 1 ∧
        0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i ∧
        muRPos i + muRNeg i = 2 ∧ muIPos i + muINeg i = 2) ∧
      (∀ i, (ifRPos i ≠ 0 → lamR i = 1) ∧ (ifRNeg i ≠ 0 → lamR i = -1) ∧
        (ifIPos i ≠ 0 → lamI i = 1) ∧ (ifINeg i ≠ 0 → lamI i = -1)) ∧
      (∀ i, (|lamR i| < 1 → ifRPos i = 0 ∧ ifRNeg i = 0 ∧ (ifRPos - ifRNeg) i = 0) ∧
        (|lamI i| < 1 → ifIPos i = 0 ∧ ifINeg i = 0 ∧ (ifIPos - ifINeg) i = 0)) := by
  obtain ⟨lamR, lamI, muRPos, muRNeg, muIPos, muINeg, hkkt, hnn, hcomp, hbr, hstat⟩ :=
    exists_isKKTPoint_splitL1PQNLP_of_isLocalMinOn net hfeas hmin
  have hsum := splitL1_dual_sum_eq_two hbr
  have hbd := abs_dual_le_one_of_isRepairedSplitL1BranchStationary hbr hnn
  refine ⟨lamR, lamI, muRPos, muRNeg, muIPos, muINeg, hkkt, hstat, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ splitL1_strict_interior_dual_screening hbr hcomp i⟩
  · exact ⟨(hbd i).1, (hbd i).2.1, (hnn i).1, (hnn i).2.1, (hnn i).2.2.1, (hnn i).2.2.2,
      (hsum i).1, (hsum i).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := splitL1_sign_locking_of_compl hbr hcomp i
    exact ⟨fun h ↦ (h1 h).1, fun h ↦ (h2 h).1, fun h ↦ (h3 h).1, fun h ↦ (h4 h).1⟩

/-- **Subgradient KKT necessity for nonsmooth `l1NormNLP` local minimizers**: every local
minimizer of `(l1NormNLP net).obj` on the nonvanishing-voltage feasible set admits adjoint
multipliers `(lamR, lamI)` satisfying `IsNetworkStationary net vR vI q lamR lamI`, dual box
bounds `|lamR i| ≤ 1`, `|lamI i| ≤ 1`, subgradient sign locking (`0 < ifR i → lamR i = 1`,
`ifR i < 0 → lamR i = -1`), and strict-interior screening (`|lamR i| < 1 → ifR i = 0`). -/
theorem exists_subgradient_kkt_screening_of_isLocalMinOn_l1Norm {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI q : ι → ℝ}
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q)
    (hmin : IsLocalMinOn (l1NormNLP net).obj
      {x | IsL2TPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} (ifR, ifI, vR, vI, q)) :
    ∃ lamR lamI : ι → ℝ,
      IsNetworkStationary net vR vI q lamR lamI ∧
      (∀ i, |lamR i| ≤ 1 ∧ |lamI i| ≤ 1) ∧
      (∀ i, (0 < ifR i → lamR i = 1) ∧ (ifR i < 0 → lamR i = -1) ∧
        (0 < ifI i → lamI i = 1) ∧ (ifI i < 0 → lamI i = -1)) ∧
      (∀ i, (|lamR i| < 1 → ifR i = 0) ∧ (|lamI i| < 1 → ifI i = 0)) := by
  have hV := (isL2TPIAFeasible_iff net ifR ifI vR vI q).1 hfeas |>.1
  have hsplit_feas := isSplitL1Feasible_of_isL2TPIAFeasible hfeas
  have hsplit_min := (isLocalMinOn_isSplitL1Feasible_iff_splitL1NLP net hV).1
    (isLocalMinOn_splitL1_posPart_negPart_of_l1Norm net hmin)
  obtain ⟨lamR, lamI, _, _, _, _, _, hstat, hbd, hlock, hscr⟩ :=
    exists_kkt_dual_screening_of_isLocalMinOn_splitL1NLP net hsplit_feas hsplit_min
  refine ⟨lamR, lamI, hstat, fun i ↦ ⟨(hbd i).1, (hbd i).2.1⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine ⟨fun h ↦ (hlock i).1 (by simp [max_eq_left h.le, h.ne']),
      fun h ↦ (hlock i).2.1 (by simp [max_eq_left (neg_pos.2 h).le, (neg_pos.2 h).ne']),
      fun h ↦ (hlock i).2.2.1 (by simp [max_eq_left h.le, h.ne']),
      fun h ↦ (hlock i).2.2.2 (by simp [max_eq_left (neg_pos.2 h).le, (neg_pos.2 h).ne'])⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs := (hscr i).1 h |>.2.2
      rw [Pi.sub_apply] at hs
      simpa [max_eq_left, max_eq_right] using by
        rcases le_total (ifR i) 0 with hr | hr
        · simpa [max_eq_right hr, max_eq_left (neg_nonneg.2 hr)] using hs
        · simpa [max_eq_left hr, max_eq_right (neg_nonpos.2 hr)] using hs
    · have hs := (hscr i).2 h |>.2.2
      rw [Pi.sub_apply] at hs
      rcases le_total (ifI i) 0 with hi | hi
      · simpa [max_eq_right hi, max_eq_left (neg_nonneg.2 hi)] using hs
      · simpa [max_eq_left hi, max_eq_right (neg_nonpos.2 hi)] using hs

/-- **PQ-bus subgradient KKT necessity for nonsmooth `l1NormPQNLP` local minimizers**. -/
theorem exists_subgradient_kkt_screening_of_isLocalMinOn_l1NormPQ {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI)
    (hmin : IsLocalMinOn (l1NormPQNLP net).obj
      {x | IsL2PQTPIAFeasible net x.1 x.2.1 x.2.2.1 x.2.2.2} (ifR, ifI, vR, vI)) :
    ∃ lamR lamI : ι → ℝ,
      IsPQNetworkStationary net vR vI lamR lamI ∧
      (∀ i, |lamR i| ≤ 1 ∧ |lamI i| ≤ 1) ∧
      (∀ i, (0 < ifR i → lamR i = 1) ∧ (ifR i < 0 → lamR i = -1) ∧
        (0 < ifI i → lamI i = 1) ∧ (ifI i < 0 → lamI i = -1)) ∧
      (∀ i, (|lamR i| < 1 → ifR i = 0) ∧ (|lamI i| < 1 → ifI i = 0)) := by
  have hV := (isL2TPIAFeasible_iff net ifR ifI vR vI net.reactivePower).1
    ((isL2PQTPIAFeasible_iff net ifR ifI vR vI).1 hfeas) |>.1
  have hsplit_feas := isSplitL1PQFeasible_of_isL2PQTPIAFeasible hfeas
  have hsplit_min := (isLocalMinOn_isSplitL1PQFeasible_iff_splitL1PQNLP net hV).1
    (isLocalMinOn_splitL1PQ_posPart_negPart_of_l1Norm net hmin)
  obtain ⟨lamR, lamI, _, _, _, _, _, hstat, hbd, hlock, hscr⟩ :=
    exists_kkt_dual_screening_of_isLocalMinOn_splitL1PQNLP net hsplit_feas hsplit_min
  refine ⟨lamR, lamI, hstat, fun i ↦ ⟨(hbd i).1, (hbd i).2.1⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine ⟨fun h ↦ (hlock i).1 (by simp [max_eq_left h.le, h.ne']),
      fun h ↦ (hlock i).2.1 (by simp [max_eq_left (neg_pos.2 h).le, (neg_pos.2 h).ne']),
      fun h ↦ (hlock i).2.2.1 (by simp [max_eq_left h.le, h.ne']),
      fun h ↦ (hlock i).2.2.2 (by simp [max_eq_left (neg_pos.2 h).le, (neg_pos.2 h).ne'])⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs := (hscr i).1 h |>.2.2
      rw [Pi.sub_apply] at hs
      rcases le_total (ifR i) 0 with hr | hr
      · simpa [max_eq_right hr, max_eq_left (neg_nonneg.2 hr)] using hs
      · simpa [max_eq_left hr, max_eq_right (neg_nonpos.2 hr)] using hs
    · have hs := (hscr i).2 h |>.2.2
      rw [Pi.sub_apply] at hs
      rcases le_total (ifI i) 0 with hi | hi
      · simpa [max_eq_right hi, max_eq_left (neg_nonneg.2 hi)] using hs
      · simpa [max_eq_left hi, max_eq_right (neg_nonpos.2 hi)] using hs

end MinimizerScreening

/-! ### 3. Three-Phase Nodewise Screening and Sparsity Count Bounds -/

section NodewiseScreening

/-- On a three-phase distribution network `β × ThreePhase`, if node `b` has strictly interior dual
multipliers `|lamR (b, φ)| < 1` and `|lamI (b, φ)| < 1` on every phase `φ`, then under
`IsRepairedSplitL1BranchStationary` and complementary slackness all four split currents vanish at
node `b`, `maxPhaseCurrentMag = 0`, and `restoredNetwork` leaves active and reactive power
unchanged across all phases at node `b`. -/
theorem maxPhaseCurrentMag_eq_zero_and_restoredNetwork_eq_of_strict_interior_dual {β : Type*}
    (net : ACNetwork (β × ThreePhase))
    {ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg :
      β × ThreePhase → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hcomp : ∀ p, muRPos p * ifRPos p = 0 ∧ muRNeg p * ifRNeg p = 0 ∧
      muIPos p * ifIPos p = 0 ∧ muINeg p * ifINeg p = 0)
    {b : β} (hint : ∀ φ : ThreePhase, |lamR (b, φ)| < 1 ∧ |lamI (b, φ)| < 1) :
    (∀ φ : ThreePhase,
      ifRPos (b, φ) = 0 ∧ ifRNeg (b, φ) = 0 ∧ ifIPos (b, φ) = 0 ∧ ifINeg (b, φ) = 0) ∧
    maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b = 0 ∧
    ∀ φ : ThreePhase,
      (restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)).activePower (b, φ) =
        net.activePower (b, φ) ∧
      (restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)).reactivePower (b, φ) =
        net.reactivePower (b, φ) := by
  have hzero : ∀ φ : ThreePhase,
      ifRPos (b, φ) = 0 ∧ ifRNeg (b, φ) = 0 ∧ ifIPos (b, φ) = 0 ∧ ifINeg (b, φ) = 0 := fun φ ↦ by
    obtain ⟨h1, h2⟩ := splitL1_strict_interior_dual_screening hbr hcomp (b, φ)
    obtain ⟨hr1, hr2, _⟩ := h1 (hint φ).1
    obtain ⟨hi1, hi2, _⟩ := h2 (hint φ).2
    exact ⟨hr1, hr2, hi1, hi2⟩
  have hmax : maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b = 0 :=
    (maxPhaseCurrentMag_eq_zero_iff (ifRPos - ifRNeg) (ifIPos - ifINeg) b).2 fun φ ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hzero φ
      simp [h1, h2, h3, h4]
  exact ⟨hzero, hmax, fun φ ↦ restoredNetwork_eq_of_maxPhaseCurrentMag_eq_zero net hmax φ⟩

/-- For any nonnegative threshold `εIf ≥ 0`, `thresholdedInfeasibleNodeCount` is bounded above by
the number of nodes possessing at least one saturated dual phase (`¬ (|lamR (b, φ)| < 1 ∧
|lamI (b, φ)| < 1)`). -/
theorem thresholdedInfeasibleNodeCount_le_card_saturated {β : Type*} [Fintype β] {εIf : ℝ}
    (hεIf : 0 ≤ εIf)
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : β × ThreePhase → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hcomp : ∀ p, muRPos p * ifRPos p = 0 ∧ muRNeg p * ifRNeg p = 0 ∧
      muIPos p * ifIPos p = 0 ∧ muINeg p * ifINeg p = 0) :
    thresholdedInfeasibleNodeCount εIf (ifRPos - ifRNeg) (ifIPos - ifINeg) ≤
      (@Finset.filter β (fun b ↦ ∃ φ : ThreePhase, ¬ (|lamR (b, φ)| < 1 ∧ |lamI (b, φ)| < 1))
        (Classical.decPred _) Finset.univ).card := by
  rw [thresholdedInfeasibleNodeCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  by_contra hnone
  push Not at hnone
  have hmax : maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b = 0 :=
    (maxPhaseCurrentMag_eq_zero_iff _ _ b).2 fun φ ↦ by
      obtain ⟨h1, h2⟩ := splitL1_strict_interior_dual_screening hbr hcomp (b, φ)
      exact ⟨(h1 (hnone φ).1).2.2, (h2 (hnone φ).2).2.2⟩
  linarith

end NodewiseScreening

/-! ### 4. Perturbed Complementary Slackness `(15)` and Threshold Bounds -/

section PerturbedComplementarity

/-- Pointwise inequality-multiplier lower bound: under `IsRepairedSplitL1BranchStationary`,
`|lamR i| ≤ 1 - δ` implies `δ ≤ muRPos i` and `δ ≤ muRNeg i` (and analogously for `lamI`). -/
theorem splitL1_dual_margin_ge_of_abs_le {ι : Type*}
    {lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    {i : ι} {δ : ℝ} :
    (|lamR i| ≤ 1 - δ → δ ≤ muRPos i ∧ δ ≤ muRNeg i) ∧
    (|lamI i| ≤ 1 - δ → δ ≤ muIPos i ∧ δ ≤ muINeg i) := by
  rw [isRepairedSplitL1BranchStationary_iff] at hbr
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := abs_le.1 h
    exact ⟨by linarith [hbr.1 i], by linarith [hbr.2.1 i]⟩
  · obtain ⟨hlo, hhi⟩ := abs_le.1 h
    exact ⟨by linarith [hbr.2.2.1 i], by linarith [hbr.2.2.2 i]⟩

/-- **Partial $L_1$-current bound from perturbed complementary slackness `(15)`**: on any subset
`s : Finset ι` whose dual variables satisfy the strict interior margin `|lamR i| ≤ 1 - δ` and
`|lamI i| ≤ 1 - δ`, nonnegative multipliers and split currents with
`perturbedComplSlackness = ε` force `δ * ∑ i ∈ s, (ifRPos i + ifRNeg i + ifIPos i + ifINeg i) ≤ ε`.
-/
theorem sum_split_le_div_of_perturbedComplSlackness {ι : Type*} [Fintype ι] (s : Finset ι)
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ} {δ ε : ℝ}
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hmargin : ∀ i ∈ s, |lamR i| ≤ 1 - δ ∧ |lamI i| ≤ 1 - δ)
    (hpert : perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε) :
    δ * ∑ i ∈ s, (ifRPos i + ifRNeg i + ifIPos i + ifINeg i) ≤ ε := by
  have ht_nn : ∀ i : ι, 0 ≤
      muRPos i * ifRPos i + muRNeg i * ifRNeg i + muIPos i * ifIPos i + muINeg i * ifINeg i :=
    fun i ↦ add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (hm_nn i).1 (hf_nn i).1) (mul_nonneg (hm_nn i).2.1 (hf_nn i).2.1))
      (mul_nonneg (hm_nn i).2.2.1 (hf_nn i).2.2.1))
      (mul_nonneg (hm_nn i).2.2.2 (hf_nn i).2.2.2)
  have hsum_eq :
      ∑ i : ι, (muRPos i * ifRPos i + muRNeg i * ifRNeg i +
        muIPos i * ifIPos i + muINeg i * ifINeg i) = ε := by
    rw [← hpert, perturbedComplSlackness_def]
    simp only [dotProduct, Finset.sum_add_distrib]
  have hs_le : ∑ i ∈ s, (muRPos i * ifRPos i + muRNeg i * ifRNeg i +
      muIPos i * ifIPos i + muINeg i * ifINeg i) ≤ ε := by
    rw [← hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ ht_nn i
  have hmul_le : δ * ∑ i ∈ s, (ifRPos i + ifRNeg i + ifIPos i + ifINeg i) ≤
      ∑ i ∈ s, (muRPos i * ifRPos i + muRNeg i * ifRNeg i +
        muIPos i * ifIPos i + muINeg i * ifINeg i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := (splitL1_dual_margin_ge_of_abs_le hbr).1 (hmargin i hi).1
    obtain ⟨h3, h4⟩ := (splitL1_dual_margin_ge_of_abs_le hbr).2 (hmargin i hi).2
    have hm1 := mul_le_mul_of_nonneg_right h1 (hf_nn i).1
    have hm2 := mul_le_mul_of_nonneg_right h2 (hf_nn i).2.1
    have hm3 := mul_le_mul_of_nonneg_right h3 (hf_nn i).2.2.1
    have hm4 := mul_le_mul_of_nonneg_right h4 (hf_nn i).2.2.2
    linarith
  exact hmul_le.trans hs_le

/-- **Global split-$L_1$ objective bound from perturbed complementary slackness `(15)`**: if
every coordinate satisfies `|lamR i| ≤ 1 - δ` and `|lamI i| ≤ 1 - δ` with `0 < δ`, then
`splitL1Obj ifRPos ifRNeg ifIPos ifINeg ≤ ε / δ`. -/
theorem splitL1Obj_le_div_of_perturbedComplSlackness {ι : Type*} [Fintype ι]
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ} {δ ε : ℝ}
    (hδ : 0 < δ) (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hmargin : ∀ i, |lamR i| ≤ 1 - δ ∧ |lamI i| ≤ 1 - δ)
    (hpert : perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε) :
    splitL1Obj ifRPos ifRNeg ifIPos ifINeg ≤ ε / δ := by
  rw [splitL1Obj_def, le_div_iff₀ hδ, mul_comm]
  exact sum_split_le_div_of_perturbedComplSlackness Finset.univ hbr hm_nn hf_nn
    (fun i _ ↦ hmargin i) hpert

/-- **Global net-$L_1$ norm bound from perturbed complementary slackness `(15)`**:
`l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) ≤ ε / δ`. -/
theorem l1NormObj_le_div_of_perturbedComplSlackness {ι : Type*} [Fintype ι]
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ} {δ ε : ℝ}
    (hδ : 0 < δ) (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hmargin : ∀ i, |lamR i| ≤ 1 - δ ∧ |lamI i| ≤ 1 - δ)
    (hpert : perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε) :
    l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) ≤ ε / δ :=
  (l1NormObj_sub_le_splitL1Obj_of_nonneg (fun i ↦ (hf_nn i).1) (fun i ↦ (hf_nn i).2.1)
    (fun i ↦ (hf_nn i).2.2.1) (fun i ↦ (hf_nn i).2.2.2)).trans
    (splitL1Obj_le_div_of_perturbedComplSlackness hδ hbr hm_nn hf_nn hmargin hpert)

/-- **Nodewise perturbed-KKT current bound**: on `β × ThreePhase`, if node `b` has uniform
dual margin `|lamR (b, φ)| ≤ 1 - δ` and `|lamI (b, φ)| ≤ 1 - δ` (`0 < δ`) across all three phases,
then `maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b ≤ ε / δ`. -/
theorem maxPhaseCurrentMag_le_div_of_perturbedComplSlackness {β : Type*} [Fintype β] (b : β)
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : β × ThreePhase → ℝ}
    {δ ε : ℝ} (hδ : 0 < δ)
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hmargin : ∀ φ : ThreePhase, |lamR (b, φ)| ≤ 1 - δ ∧ |lamI (b, φ)| ≤ 1 - δ)
    (hpert : perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε) :
    maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b ≤ ε / δ := by
  classical
  refine (maxPhaseCurrentMag_le_iff (ifRPos - ifRNeg) (ifIPos - ifINeg) b).2 fun φ ↦ ?_
  have hsingle := sum_split_le_div_of_perturbedComplSlackness {(b, φ)} hbr hm_nn hf_nn
    (fun p hp ↦ by rw [Finset.mem_singleton] at hp; subst hp; exact hmargin φ) hpert
  rw [Finset.sum_singleton] at hsingle
  have htri := phasorMag_le_abs_add_abs ((ifRPos - ifRNeg) (b, φ)) ((ifIPos - ifINeg) (b, φ))
  have hsubR : |(ifRPos - ifRNeg) (b, φ)| ≤ ifRPos (b, φ) + ifRNeg (b, φ) := by
    rw [Pi.sub_apply]
    exact abs_le.2 ⟨by linarith [(hf_nn (b, φ)).1, (hf_nn (b, φ)).2.1],
      by linarith [(hf_nn (b, φ)).1, (hf_nn (b, φ)).2.1]⟩
  have hsubI : |(ifIPos - ifINeg) (b, φ)| ≤ ifIPos (b, φ) + ifINeg (b, φ) := by
    rw [Pi.sub_apply]
    exact abs_le.2 ⟨by linarith [(hf_nn (b, φ)).2.2.1, (hf_nn (b, φ)).2.2.2],
      by linarith [(hf_nn (b, φ)).2.2.1, (hf_nn (b, φ)).2.2.2]⟩
  have hδsum : δ * (phasorMag ((ifRPos - ifRNeg) (b, φ)) ((ifIPos - ifINeg) (b, φ))) ≤ ε :=
    (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hsubR hsubI)) hδ.le).trans
      (by simpa [add_assoc] using hsingle)
  exact (le_div_iff₀ hδ).2 (by linarith)

/-- **Uniform interior-point threshold elimination**: when every node and phase satisfies dual
margin `|lamR i| ≤ 1 - δ` and `|lamI i| ≤ 1 - δ` (`0 < δ`) and `ε ≤ δ * εIf`, the thresholded
infeasible node count is identically zero (`thresholdedInfeasibleNodeCount εIf = 0`). -/
theorem thresholdedInfeasibleNodeCount_eq_zero_of_perturbedComplSlackness {β : Type*} [Fintype β]
    {εIf : ℝ}
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : β × ThreePhase → ℝ}
    {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ≤ δ * εIf)
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hmargin : ∀ i, |lamR i| ≤ 1 - δ ∧ |lamI i| ≤ 1 - δ)
    (hpert : perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε) :
    thresholdedInfeasibleNodeCount εIf (ifRPos - ifRNeg) (ifIPos - ifINeg) = 0 :=
  (thresholdedInfeasibleNodeCount_eq_zero_iff εIf _ _).2 fun b ↦
    (maxPhaseCurrentMag_le_div_of_perturbedComplSlackness b hδ hbr hm_nn hf_nn
      (fun φ ↦ hmargin (b, φ)) hpert).trans ((div_le_iff₀ hδ).2 (by linarith))

/-- **Perturbed-KKT sparsity preservation outside a saturated node subset**: if every node outside
`s : Finset β` satisfies strict dual margin `|lamR (b, φ)| ≤ 1 - δ` and `|lamI (b, φ)| ≤ 1 - δ`
(`0 < δ`) with `ε ≤ δ * εIf`, then `thresholdedInfeasibleNodeCount εIf ≤ s.card`. -/
theorem thresholdedInfeasibleNodeCount_le_card_of_perturbedComplSlackness {β : Type*} [Fintype β]
    (s : Finset β) {εIf : ℝ}
    {ifRPos ifRNeg ifIPos ifINeg lamR lamI muRPos muRNeg muIPos muINeg : β × ThreePhase → ℝ}
    {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ≤ δ * εIf)
    (hbr : IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hmargin : ∀ b, b ∉ s → ∀ φ : ThreePhase, |lamR (b, φ)| ≤ 1 - δ ∧ |lamI (b, φ)| ≤ 1 - δ)
    (hpert : perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = ε) :
    thresholdedInfeasibleNodeCount εIf (ifRPos - ifRNeg) (ifIPos - ifINeg) ≤ s.card := by
  rw [thresholdedInfeasibleNodeCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  by_contra hb_not
  have hle : maxPhaseCurrentMag (ifRPos - ifRNeg) (ifIPos - ifINeg) b ≤ εIf :=
    (maxPhaseCurrentMag_le_div_of_perturbedComplSlackness b hδ hbr hm_nn hf_nn
      (hmargin b hb_not) hpert).trans ((div_le_iff₀ hδ).2 (by linarith))
  linarith

end PerturbedComplementarity

end Papers.arxiv_2110_11244
