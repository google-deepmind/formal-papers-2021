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

public import Papers.arxiv_2110_11244.L1Defs

/-!
# Three-Phase Infeasibility Analysis: Unconditional Solvability and Zero-Slack Equivalences

Unconditional solvability of Three-Phase Infeasibility Analysis (TPIA) and exact zero-slack
three-phase power flow (TPF) equivalences across general, least-squares, nonsmooth $L_1$, and
split-source $L_1$ formulations:

1. **Unconditional TPIA solvability**: every nonvanishing voltage state admits canonical L2 and
   split-source L1 slack currents satisfying the TPIA KCL constraints (`isL2TPIAFeasible_self`,
   `isL2PQTPIAFeasible_self`, `isSplitL1Feasible_self`, `isSplitL1PQFeasible_self`).
2. **Zero-slack TPF equivalences**: TPF feasibility (`IsTPFSolution`, `IsPQTPFSolution`) is
   equivalent to `(0, 0)` (resp. `(0, 0, 0, 0)`) achieving objective value `0` as a global
   minimizer across `leastSquaresNLP`, `l1NormNLP`, `splitL1NLP`, `leastSquaresPQNLP`,
   `l1NormPQNLP`, and `splitL1PQNLP`.
3. **TPF infeasibility certificates from nonzero minimizers**: any global minimizer on the
   nonvanishing-voltage feasible set with strictly positive objective value certifies that no TPF
   solution exists (`not_exists_isTPFSolution_of_leastSquaresNLP_min`,
   `not_exists_isPQTPFSolution_of_leastSquaresPQNLP_min`, etc.).

## Main declarations

- `Papers.arxiv_2110_11244.isL2TPIAFeasible_self`,
  `Papers.arxiv_2110_11244.isL2PQTPIAFeasible_self`
- `Papers.arxiv_2110_11244.isSplitL1Feasible_self`,
  `Papers.arxiv_2110_11244.isSplitL1PQFeasible_self`
- `Papers.arxiv_2110_11244.isTPFSolution_iff_leastSquaresNLP_zero`,
  `Papers.arxiv_2110_11244.isTPFSolution_iff_l1NormNLP_zero`,
  `Papers.arxiv_2110_11244.isTPFSolution_iff_splitL1NLP_zero`
- `Papers.arxiv_2110_11244.isPQTPFSolution_iff_leastSquaresPQNLP_zero`,
  `Papers.arxiv_2110_11244.isPQTPFSolution_iff_l1NormPQNLP_zero`,
  `Papers.arxiv_2110_11244.isPQTPFSolution_iff_splitL1PQNLP_zero`
- `Papers.arxiv_2110_11244.not_exists_isPQTPFSolution_of_leastSquaresPQNLP_min`,
  `Papers.arxiv_2110_11244.not_exists_isPQTPFSolution_of_l1NormPQNLP_min`,
  `Papers.arxiv_2110_11244.not_exists_isPQTPFSolution_of_splitL1PQNLP_min`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Abstract.tex` (line 3), `Introduction.tex` (line 16), and `Methodology.tex` (lines 4–15):
  unconditional feasibility of TPIA under arbitrary operating conditions, equivalence to standard
  three-phase power flow when feasible, and TPF infeasibility certification when nonzero slack
  currents are required.

## Formalization Notes

None.
-/

public section

open Optimization
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. Unconditional TPIA Solvability and Zero-Slack Equivalences -/

section SolvabilityAndEquivalence

private lemma max_pos_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), zero_sub, neg_neg]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]

private lemma max_pos_add_max_neg (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), zero_add, abs_of_nonpos hx]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), add_zero, abs_of_nonneg hx]

private lemma not_exists_of_isMinOn_pos {E : Type*} {f : E → ℝ} {S : Set E} {x₀ x : E}
    (hpos : 0 < f x) (hmin : IsMinOn f S x) (hx₀ : x₀ ∈ S) (hf0 : f x₀ = 0) : False := by
  have hle : f x ≤ f x₀ := hmin hx₀
  linarith

private lemma tpf_iff_nlp_zero {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (x₀ : E) {A B V : Prop}
    (hAB : A ↔ B) (hBV : B → V) (hBfeas : V → (B ↔ P.IsFeasible x₀))
    (h0 : P.obj x₀ = 0) (hnn : ∀ y ∈ P.feasibleSet, 0 ≤ P.obj y) :
    A ↔ V ∧ x₀ ∈ P.feasibleSet ∧ IsMinOn P.obj P.feasibleSet x₀ ∧ P.obj x₀ = 0 := by
  rw [hAB]
  refine ⟨fun hB ↦ ?_, fun ⟨hV, hmem, _, _⟩ ↦
    (hBfeas hV).2 ((NonlinearProgram.mem_feasibleSet_iff P).1 hmem)⟩
  have hV := hBV hB
  refine ⟨hV, (NonlinearProgram.mem_feasibleSet_iff P).2 ((hBfeas hV).1 hB), fun y hy ↦ ?_, h0⟩
  change P.obj x₀ ≤ P.obj y
  rw [h0]
  exact hnn y hy

private lemma leastSquaresObj_pos_of_ne_zero {ι : Type*} [Fintype ι] {ifR ifI : ι → ℝ}
    (hne : (ifR, ifI) ≠ (0, 0)) : 0 < leastSquaresObj ifR ifI :=
  lt_of_le_of_ne (leastSquaresObj_nonneg ifR ifI) fun h0 ↦ hne <| by
    rcases (leastSquaresObj_eq_zero_iff ifR ifI).1 h0.symm with ⟨rfl, rfl⟩
    rfl

private lemma l1NormObj_pos_of_ne_zero {ι : Type*} [Fintype ι] {ifR ifI : ι → ℝ}
    (hne : (ifR, ifI) ≠ (0, 0)) : 0 < l1NormObj ifR ifI :=
  lt_of_le_of_ne (l1NormObj_nonneg ifR ifI) fun h0 ↦ hne <| by
    rcases (l1NormObj_eq_zero_iff ifR ifI).1 h0.symm with ⟨rfl, rfl⟩
    rfl

/-- Every nonvanishing voltage state `(vR, vI, q)` satisfies `IsL2TPIAFeasible` upon setting
the infeasibility currents equal to the KCL residuals. -/
theorem isL2TPIAFeasible_self {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2TPIAFeasible net (kclResidualReal net vR vI q) (kclResidualImag net vR vI q) vR vI q := by
  rw [isL2TPIAFeasible_iff]
  exact ⟨hV, sub_self _, sub_self _⟩

/-- Every nonvanishing voltage state `(vR, vI)` satisfies `IsL2PQTPIAFeasible` upon setting
the infeasibility currents equal to the PQ-bus KCL residuals. -/
theorem isL2PQTPIAFeasible_self {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2PQTPIAFeasible net (kclResidualReal net vR vI net.reactivePower)
      (kclResidualImag net vR vI net.reactivePower) vR vI := by
  rw [isL2PQTPIAFeasible_iff]
  exact isL2TPIAFeasible_self net hV

/-- Splitting `(ifR, ifI)` into positive and negative parts preserves the $L_1$ objective value:
`splitL1Obj (max ifR 0) (max (-ifR) 0) (max ifI 0) (max (-ifI) 0) = l1NormObj ifR ifI`. -/
theorem splitL1Obj_pos_neg_eq_l1NormObj {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    splitL1Obj (fun i ↦ max (ifR i) 0) (fun i ↦ max (-ifR i) 0)
      (fun i ↦ max (ifI i) 0) (fun i ↦ max (-ifI i) 0) = l1NormObj ifR ifI := by
  rw [splitL1Obj_def, l1NormObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    max (ifR i) 0 + max (-ifR i) 0 + max (ifI i) 0 + max (-ifI i) 0
        = (max (ifR i) 0 + max (-ifR i) 0) + (max (ifI i) 0 + max (-ifI i) 0) := by ring
    _ = |ifR i| + |ifI i| := by rw [max_pos_add_max_neg, max_pos_add_max_neg]

/-- Any feasible state for the unsplit TPIA constraints lifts to a feasible state of
`IsSplitL1Feasible` via positive/negative parts `(max · 0, max (-·) 0)`. -/
theorem isSplitL1Feasible_of_isL2TPIAFeasible {ι : Type*} [Fintype ι] {net : ACNetwork ι}
    {ifR ifI vR vI q : ι → ℝ} (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    IsSplitL1Feasible net (fun i ↦ max (ifR i) 0) (fun i ↦ max (-ifR i) 0)
      (fun i ↦ max (ifI i) 0) (fun i ↦ max (-ifI i) 0) vR vI q := by
  rw [isL2TPIAFeasible_iff] at hfeas
  rw [isSplitL1Feasible_iff]
  have hRsub : (fun i ↦ max (ifR i) 0) - (fun i ↦ max (-ifR i) 0) = ifR :=
    funext fun i ↦ max_pos_sub_max_neg (ifR i)
  have hIsub : (fun i ↦ max (ifI i) 0) - (fun i ↦ max (-ifI i) 0) = ifI :=
    funext fun i ↦ max_pos_sub_max_neg (ifI i)
  rw [hRsub, hIsub]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2, fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_right _ 0,
    fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_right _ 0⟩

/-- Every nonvanishing voltage state `(vR, vI, q)` satisfies `IsSplitL1Feasible` using the
positive/negative parts of the KCL residuals. -/
theorem isSplitL1Feasible_self {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsSplitL1Feasible net
      (fun i ↦ max (kclResidualReal net vR vI q i) 0)
      (fun i ↦ max (-kclResidualReal net vR vI q i) 0)
      (fun i ↦ max (kclResidualImag net vR vI q i) 0)
      (fun i ↦ max (-kclResidualImag net vR vI q i) 0) vR vI q :=
  isSplitL1Feasible_of_isL2TPIAFeasible (isL2TPIAFeasible_self net hV)

/-- Any PQ-bus TPIA feasible state lifts to `IsSplitL1PQFeasible` via positive/negative parts. -/
theorem isSplitL1PQFeasible_of_isL2PQTPIAFeasible {ι : Type*} [Fintype ι] {net : ACNetwork ι}
    {ifR ifI vR vI : ι → ℝ} (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI) :
    IsSplitL1PQFeasible net (fun i ↦ max (ifR i) 0) (fun i ↦ max (-ifR i) 0)
      (fun i ↦ max (ifI i) 0) (fun i ↦ max (-ifI i) 0) vR vI := by
  rw [isSplitL1PQFeasible_iff]
  rw [isL2PQTPIAFeasible_iff] at hfeas
  exact isSplitL1Feasible_of_isL2TPIAFeasible hfeas

/-- Every nonvanishing voltage state `(vR, vI)` satisfies `IsSplitL1PQFeasible` using the
positive/negative parts of the PQ-bus KCL residuals. -/
theorem isSplitL1PQFeasible_self {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsSplitL1PQFeasible net
      (fun i ↦ max (kclResidualReal net vR vI net.reactivePower i) 0)
      (fun i ↦ max (-kclResidualReal net vR vI net.reactivePower i) 0)
      (fun i ↦ max (kclResidualImag net vR vI net.reactivePower i) 0)
      (fun i ↦ max (-kclResidualImag net vR vI net.reactivePower i) 0) vR vI :=
  isSplitL1PQFeasible_of_isL2PQTPIAFeasible (isL2PQTPIAFeasible_self net hV)

/-- Every split-source $L_1$ feasible state projects to an unsplit TPIA feasible state with
net infeasibility currents `(ifRPos - ifRNeg, ifIPos - ifINeg)`. -/
theorem isL2TPIAFeasible_of_isSplitL1Feasible {ι : Type*} [Fintype ι] {net : ACNetwork ι}
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hfeas : IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q) :
    IsL2TPIAFeasible net (ifRPos - ifRNeg) (ifIPos - ifINeg) vR vI q := by
  rw [isSplitL1Feasible_iff] at hfeas
  rw [isL2TPIAFeasible_iff]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1⟩

/-- Every PQ-bus split-source $L_1$ feasible state projects to `IsL2PQTPIAFeasible`. -/
theorem isL2PQTPIAFeasible_of_isSplitL1PQFeasible {ι : Type*} [Fintype ι] {net : ACNetwork ι}
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hfeas : IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI) :
    IsL2PQTPIAFeasible net (ifRPos - ifRNeg) (ifIPos - ifINeg) vR vI := by
  rw [isSplitL1PQFeasible_iff] at hfeas
  rw [isL2PQTPIAFeasible_iff]
  exact isL2TPIAFeasible_of_isSplitL1Feasible hfeas

/-- For nonnegative split-source currents, `l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg)` is
bounded above by `splitL1Obj ifRPos ifRNeg ifIPos ifINeg`. -/
theorem l1NormObj_sub_le_splitL1Obj_of_nonneg {ι : Type*} [Fintype ι]
    {ifRPos ifRNeg ifIPos ifINeg : ι → ℝ}
    (hRP : ∀ i, 0 ≤ ifRPos i) (hRN : ∀ i, 0 ≤ ifRNeg i)
    (hIP : ∀ i, 0 ≤ ifIPos i) (hIN : ∀ i, 0 ≤ ifINeg i) :
    l1NormObj (ifRPos - ifRNeg) (ifIPos - ifINeg) ≤
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg := by
  rw [l1NormObj_def, splitL1Obj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  have h1 : |ifRPos i - ifRNeg i| ≤ ifRPos i + ifRNeg i :=
    abs_le.2 ⟨by linarith [hRP i, hRN i], by linarith [hRP i, hRN i]⟩
  have h2 : |ifIPos i - ifINeg i| ≤ ifIPos i + ifINeg i :=
    abs_le.2 ⟨by linarith [hIP i, hIN i], by linarith [hIP i, hIN i]⟩
  linarith

/-- For nonnegative split-source currents, `splitL1Obj` vanishes iff all four branch current
vectors vanish. -/
theorem splitL1Obj_eq_zero_iff_of_nonneg {ι : Type*} [Fintype ι]
    {ifRPos ifRNeg ifIPos ifINeg : ι → ℝ}
    (hRP : ∀ i, 0 ≤ ifRPos i) (hRN : ∀ i, 0 ≤ ifRNeg i)
    (hIP : ∀ i, 0 ≤ ifIPos i) (hIN : ∀ i, 0 ≤ ifINeg i) :
    splitL1Obj ifRPos ifRNeg ifIPos ifINeg = 0 ↔
      ifRPos = 0 ∧ ifRNeg = 0 ∧ ifIPos = 0 ∧ ifINeg = 0 := by
  rw [splitL1Obj_def]
  have hnn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ ifRPos i + ifRNeg i + ifIPos i + ifINeg i := fun i _ ↦
    add_nonneg (add_nonneg (add_nonneg (hRP i) (hRN i)) (hIP i)) (hIN i)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
      have hi := h i (Finset.mem_univ i) <;>
      rw [Pi.zero_apply] <;>
      linarith [hRP i, hRN i, hIP i, hIN i]
  · rintro ⟨rfl, rfl, rfl, rfl⟩ i _
    simp

/-- `IsTPFSolution net vR vI q` holds iff `(0, 0, vR, vI, q)` satisfies `IsL2TPIAFeasible`. -/
theorem isTPFSolution_iff_isL2TPIAFeasible_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q ↔ IsL2TPIAFeasible net 0 0 vR vI q := by
  rw [isTPFSolution_iff net, isL2TPIAFeasible_iff net, sub_zero, sub_zero]

/-- `IsPQTPFSolution net vR vI` holds iff `(0, 0, vR, vI)` satisfies `IsL2PQTPIAFeasible`. -/
theorem isPQTPFSolution_iff_isL2PQTPIAFeasible_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔ IsL2PQTPIAFeasible net 0 0 vR vI := by
  rw [isPQTPFSolution_iff, isL2PQTPIAFeasible_iff]
  exact isTPFSolution_iff_isL2TPIAFeasible_zero net vR vI net.reactivePower

/-- `IsTPFSolution net vR vI q` holds iff `(0, 0, 0, 0, vR, vI, q)` satisfies
`IsSplitL1Feasible`. -/
theorem isTPFSolution_iff_isSplitL1Feasible_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q ↔ IsSplitL1Feasible net 0 0 0 0 vR vI q := by
  rw [isTPFSolution_iff net, isSplitL1Feasible_iff net, sub_zero, sub_zero, sub_zero]
  simp only [Pi.zero_apply, le_refl, implies_true, and_true]

/-- `IsPQTPFSolution net vR vI` holds iff `(0, 0, 0, 0, vR, vI)` satisfies
`IsSplitL1PQFeasible`. -/
theorem isPQTPFSolution_iff_isSplitL1PQFeasible_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔ IsSplitL1PQFeasible net 0 0 0 0 vR vI := by
  rw [isPQTPFSolution_iff, isSplitL1PQFeasible_iff]
  exact isTPFSolution_iff_isSplitL1Feasible_zero net vR vI net.reactivePower

/-- Exact zero-slack global-optimality equivalence for `leastSquaresNLP`: `(vR, vI, q)` is a
TPF solution iff `(vR, vI)` is nonvanishing and `(0, 0, vR, vI, q)` is a feasible global
minimizer of `leastSquaresNLP net` with objective value `0`. -/
theorem isTPFSolution_iff_leastSquaresNLP_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q ↔
      IsNonvanishingVoltage vR vI ∧
      (0, 0, vR, vI, q) ∈ (leastSquaresNLP net).feasibleSet ∧
      IsMinOn (leastSquaresNLP net).obj (leastSquaresNLP net).feasibleSet (0, 0, vR, vI, q) ∧
      (leastSquaresNLP net).obj (0, 0, vR, vI, q) = 0 :=
  tpf_iff_nlp_zero (leastSquaresNLP net) (0, 0, vR, vI, q)
    (isTPFSolution_iff_isL2TPIAFeasible_zero net vR vI q)
    (fun h ↦ ((isL2TPIAFeasible_iff _ _ _ _ _ _).1 h).1)
    (fun hV ↦ isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible net hV)
    (by rw [leastSquaresNLP_obj]; exact (leastSquaresObj_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩)
    (fun y _ ↦ by rw [leastSquaresNLP_obj]; exact leastSquaresObj_nonneg y.1 y.2.1)

/-- Exact zero-slack global-optimality equivalence for `l1NormNLP`. -/
theorem isTPFSolution_iff_l1NormNLP_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q ↔
      IsNonvanishingVoltage vR vI ∧
      (0, 0, vR, vI, q) ∈ (l1NormNLP net).feasibleSet ∧
      IsMinOn (l1NormNLP net).obj (l1NormNLP net).feasibleSet (0, 0, vR, vI, q) ∧
      (l1NormNLP net).obj (0, 0, vR, vI, q) = 0 :=
  tpf_iff_nlp_zero (l1NormNLP net) (0, 0, vR, vI, q)
    (isTPFSolution_iff_isL2TPIAFeasible_zero net vR vI q)
    (fun h ↦ ((isL2TPIAFeasible_iff _ _ _ _ _ _).1 h).1)
    (fun hV ↦ isL2TPIAFeasible_iff_l1NormNLP_isFeasible net hV)
    (by rw [l1NormNLP_obj]; exact (l1NormObj_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩)
    (fun y _ ↦ by rw [l1NormNLP_obj]; exact l1NormObj_nonneg y.1 y.2.1)

/-- Exact zero-slack global-optimality equivalence for `splitL1NLP`. -/
theorem isTPFSolution_iff_splitL1NLP_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI q : ι → ℝ) :
    IsTPFSolution net vR vI q ↔
      IsNonvanishingVoltage vR vI ∧
      (0, 0, 0, 0, vR, vI, q) ∈ (splitL1NLP net).feasibleSet ∧
      IsMinOn (splitL1NLP net).obj (splitL1NLP net).feasibleSet (0, 0, 0, 0, vR, vI, q) ∧
      (splitL1NLP net).obj (0, 0, 0, 0, vR, vI, q) = 0 :=
  tpf_iff_nlp_zero (splitL1NLP net) (0, 0, 0, 0, vR, vI, q)
    (isTPFSolution_iff_isSplitL1Feasible_zero net vR vI q)
    (fun h ↦ ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 h).1)
    (fun hV ↦ isSplitL1Feasible_iff_splitL1NLP_isFeasible net hV)
    (by
      rw [splitL1NLP_obj]
      exact (splitL1Obj_eq_zero_iff_of_nonneg (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).2 ⟨rfl, rfl, rfl, rfl⟩)
    (fun y hy ↦ by
      rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff] at hy
      have hnn := (splitBranchVec_nonneg_iff y.1 y.2.1 y.2.2.1 y.2.2.2.1).1 fun j ↦ by
        simpa only [splitL1NLP_ineqCon] using hy.2 j
      rw [splitL1NLP_obj]
      exact splitL1Obj_nonneg_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)

/-- Exact zero-slack global-optimality equivalence for `leastSquaresPQNLP`. -/
theorem isPQTPFSolution_iff_leastSquaresPQNLP_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔
      IsNonvanishingVoltage vR vI ∧
      (0, 0, vR, vI) ∈ (leastSquaresPQNLP net).feasibleSet ∧
      IsMinOn (leastSquaresPQNLP net).obj (leastSquaresPQNLP net).feasibleSet (0, 0, vR, vI) ∧
      (leastSquaresPQNLP net).obj (0, 0, vR, vI) = 0 :=
  tpf_iff_nlp_zero (leastSquaresPQNLP net) (0, 0, vR, vI)
    (isPQTPFSolution_iff_isL2PQTPIAFeasible_zero net vR vI)
    (fun h ↦ ((isL2TPIAFeasible_iff _ _ _ _ _ _).1
      ((isL2PQTPIAFeasible_iff _ _ _ _ _).1 h)).1)
    (fun hV ↦ isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible net hV)
    (by rw [leastSquaresPQNLP_obj]; exact (leastSquaresObj_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩)
    (fun y _ ↦ by rw [leastSquaresPQNLP_obj]; exact leastSquaresObj_nonneg y.1 y.2.1)

/-- Exact zero-slack global-optimality equivalence for `l1NormPQNLP`. -/
theorem isPQTPFSolution_iff_l1NormPQNLP_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔
      IsNonvanishingVoltage vR vI ∧
      (0, 0, vR, vI) ∈ (l1NormPQNLP net).feasibleSet ∧
      IsMinOn (l1NormPQNLP net).obj (l1NormPQNLP net).feasibleSet (0, 0, vR, vI) ∧
      (l1NormPQNLP net).obj (0, 0, vR, vI) = 0 :=
  tpf_iff_nlp_zero (l1NormPQNLP net) (0, 0, vR, vI)
    (isPQTPFSolution_iff_isL2PQTPIAFeasible_zero net vR vI)
    (fun h ↦ ((isL2TPIAFeasible_iff _ _ _ _ _ _).1
      ((isL2PQTPIAFeasible_iff _ _ _ _ _).1 h)).1)
    (fun hV ↦ isL2PQTPIAFeasible_iff_l1NormPQNLP_isFeasible net hV)
    (by rw [l1NormPQNLP_obj]; exact (l1NormObj_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩)
    (fun y _ ↦ by rw [l1NormPQNLP_obj]; exact l1NormObj_nonneg y.1 y.2.1)

/-- Exact zero-slack global-optimality equivalence for `splitL1PQNLP`. -/
theorem isPQTPFSolution_iff_splitL1PQNLP_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔
      IsNonvanishingVoltage vR vI ∧
      (0, 0, 0, 0, vR, vI) ∈ (splitL1PQNLP net).feasibleSet ∧
      IsMinOn (splitL1PQNLP net).obj (splitL1PQNLP net).feasibleSet (0, 0, 0, 0, vR, vI) ∧
      (splitL1PQNLP net).obj (0, 0, 0, 0, vR, vI) = 0 :=
  tpf_iff_nlp_zero (splitL1PQNLP net) (0, 0, 0, 0, vR, vI)
    (isPQTPFSolution_iff_isSplitL1PQFeasible_zero net vR vI)
    (fun h ↦ ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
      ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 h)).1)
    (fun hV ↦ isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible net hV)
    (by
      rw [splitL1PQNLP_obj]
      exact (splitL1Obj_eq_zero_iff_of_nonneg (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).2 ⟨rfl, rfl, rfl, rfl⟩)
    (fun y hy ↦ by
      rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff] at hy
      have hnn := (splitBranchVec_nonneg_iff y.1 y.2.1 y.2.2.1 y.2.2.2.1).1 fun j ↦ by
        simpa only [splitL1PQNLP_ineqCon] using hy.2 j
      rw [splitL1PQNLP_obj]
      exact splitL1Obj_nonneg_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)

/-- Any nonvanishing-voltage feasible point of `leastSquaresNLP net` with objective `0` has
vanishing slack currents and yields a TPF solution. -/
theorem isTPFSolution_of_leastSquaresNLP_obj_eq_zero {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (hfeas : (leastSquaresNLP net).IsFeasible (ifR, ifI, vR, vI, q))
    (h0 : (leastSquaresNLP net).obj (ifR, ifI, vR, vI, q) = 0) :
    ifR = 0 ∧ ifI = 0 ∧ IsTPFSolution net vR vI q := by
  rw [leastSquaresNLP_obj, leastSquaresObj_eq_zero_iff] at h0
  rcases h0 with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, (isTPFSolution_iff_isL2TPIAFeasible_zero net vR vI q).2 ?_⟩
  exact (isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible net hV).2 hfeas

/-- Any nonvanishing-voltage feasible point of `l1NormNLP net` with objective `0` has
vanishing slack currents and yields a TPF solution. -/
theorem isTPFSolution_of_l1NormNLP_obj_eq_zero {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (hfeas : (l1NormNLP net).IsFeasible (ifR, ifI, vR, vI, q))
    (h0 : (l1NormNLP net).obj (ifR, ifI, vR, vI, q) = 0) :
    ifR = 0 ∧ ifI = 0 ∧ IsTPFSolution net vR vI q := by
  rw [l1NormNLP_obj, l1NormObj_eq_zero_iff] at h0
  rcases h0 with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, (isTPFSolution_iff_isL2TPIAFeasible_zero net vR vI q).2 ?_⟩
  exact (isL2TPIAFeasible_iff_l1NormNLP_isFeasible net hV).2 hfeas

/-- Any nonvanishing-voltage feasible point of `splitL1NLP net` with objective `0` has
vanishing split-branch slack currents and yields a TPF solution. -/
theorem isTPFSolution_of_splitL1NLP_obj_eq_zero {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hfeas : (splitL1NLP net).IsFeasible (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q))
    (h0 : (splitL1NLP net).obj (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) = 0) :
    ifRPos = 0 ∧ ifRNeg = 0 ∧ ifIPos = 0 ∧ ifINeg = 0 ∧ IsTPFSolution net vR vI q := by
  have hS := (isSplitL1Feasible_iff_splitL1NLP_isFeasible net hV).2 hfeas
  have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hS |>.2.2.2
  rw [splitL1NLP_obj, splitL1Obj_eq_zero_iff_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2] at h0
  rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, (isTPFSolution_iff_isSplitL1Feasible_zero net vR vI q).2 hS⟩

/-- Any nonvanishing-voltage feasible point of `leastSquaresPQNLP net` with objective `0` has
vanishing slack currents and yields a PQ-bus TPF solution. -/
theorem isPQTPFSolution_of_leastSquaresPQNLP_obj_eq_zero {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (hfeas : (leastSquaresPQNLP net).IsFeasible (ifR, ifI, vR, vI))
    (h0 : (leastSquaresPQNLP net).obj (ifR, ifI, vR, vI) = 0) :
    ifR = 0 ∧ ifI = 0 ∧ IsPQTPFSolution net vR vI := by
  rw [leastSquaresPQNLP_obj, leastSquaresObj_eq_zero_iff] at h0
  rcases h0 with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, (isPQTPFSolution_iff_isL2PQTPIAFeasible_zero net vR vI).2 ?_⟩
  exact (isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible net hV).2 hfeas

/-- Any nonvanishing-voltage feasible point of `l1NormPQNLP net` with objective `0` has
vanishing slack currents and yields a PQ-bus TPF solution. -/
theorem isPQTPFSolution_of_l1NormPQNLP_obj_eq_zero {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (hfeas : (l1NormPQNLP net).IsFeasible (ifR, ifI, vR, vI))
    (h0 : (l1NormPQNLP net).obj (ifR, ifI, vR, vI) = 0) :
    ifR = 0 ∧ ifI = 0 ∧ IsPQTPFSolution net vR vI := by
  rw [l1NormPQNLP_obj, l1NormObj_eq_zero_iff] at h0
  rcases h0 with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, (isPQTPFSolution_iff_isL2PQTPIAFeasible_zero net vR vI).2 ?_⟩
  exact (isL2PQTPIAFeasible_iff_l1NormPQNLP_isFeasible net hV).2 hfeas

/-- Any nonvanishing-voltage feasible point of `splitL1PQNLP net` with objective `0` has
vanishing split-branch slack currents and yields a PQ-bus TPF solution. -/
theorem isPQTPFSolution_of_splitL1PQNLP_obj_eq_zero {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hfeas : (splitL1PQNLP net).IsFeasible (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI))
    (h0 : (splitL1PQNLP net).obj (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) = 0) :
    ifRPos = 0 ∧ ifRNeg = 0 ∧ ifIPos = 0 ∧ ifINeg = 0 ∧ IsPQTPFSolution net vR vI := by
  have hS := (isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible net hV).2 hfeas
  have hnn :=
    ((isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
      ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hS)).2.2.2
  rw [splitL1PQNLP_obj, splitL1Obj_eq_zero_iff_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2] at h0
  rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, (isPQTPFSolution_iff_isSplitL1PQFeasible_zero net vR vI).2 hS⟩

/-- Converse infeasibility certificate for `leastSquaresPQNLP`: if `(ifR, ifI, vR, vI)` achieves
a global minimum of `(leastSquaresPQNLP net).obj` over the nonvanishing-voltage feasible set with
nonzero infeasibility currents `(ifR, ifI) ≠ (0, 0)`, then no PQ-bus TPF solution exists. -/
theorem not_exists_isPQTPFSolution_of_leastSquaresPQNLP_min {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI : ι → ℝ}
    (hmin : IsMinOn (leastSquaresPQNLP net).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧ (leastSquaresPQNLP net).IsFeasible x}
      (ifR, ifI, vR, vI))
    (hne : (ifR, ifI) ≠ (0, 0)) :
    ¬ ∃ vR' vI', IsPQTPFSolution net vR' vI' := by
  rintro ⟨vR', vI', hsol⟩
  obtain ⟨hV', hmem', _, h0'⟩ := (isPQTPFSolution_iff_leastSquaresPQNLP_zero net vR' vI').1 hsol
  rw [NonlinearProgram.mem_feasibleSet_iff] at hmem'
  exact not_exists_of_isMinOn_pos
    (by rw [leastSquaresPQNLP_obj]; exact leastSquaresObj_pos_of_ne_zero hne)
    hmin ⟨hV', hmem'⟩ h0'

/-- Converse infeasibility certificate for `l1NormPQNLP`: a global minimizer over the
nonvanishing-voltage feasible set with `(ifR, ifI) ≠ (0, 0)` certifies that no PQ-bus TPF
solution exists. -/
theorem not_exists_isPQTPFSolution_of_l1NormPQNLP_min {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI : ι → ℝ}
    (hmin : IsMinOn (l1NormPQNLP net).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2 ∧ (l1NormPQNLP net).IsFeasible x}
      (ifR, ifI, vR, vI))
    (hne : (ifR, ifI) ≠ (0, 0)) :
    ¬ ∃ vR' vI', IsPQTPFSolution net vR' vI' := by
  rintro ⟨vR', vI', hsol⟩
  obtain ⟨hV', hmem', _, h0'⟩ := (isPQTPFSolution_iff_l1NormPQNLP_zero net vR' vI').1 hsol
  rw [NonlinearProgram.mem_feasibleSet_iff] at hmem'
  exact not_exists_of_isMinOn_pos (by rw [l1NormPQNLP_obj]; exact l1NormObj_pos_of_ne_zero hne)
    hmin ⟨hV', hmem'⟩ h0'

/-- Converse infeasibility certificate for `splitL1PQNLP`: a global minimizer over the
nonvanishing-voltage feasible set with strictly positive `splitL1Obj` certifies that no PQ-bus
TPF solution exists. -/
theorem not_exists_isPQTPFSolution_of_splitL1PQNLP_min {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hmin : IsMinOn (splitL1PQNLP net).obj
      {x | IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2 ∧ (splitL1PQNLP net).IsFeasible x}
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI))
    (hpos : 0 < splitL1Obj ifRPos ifRNeg ifIPos ifINeg) :
    ¬ ∃ vR' vI', IsPQTPFSolution net vR' vI' := by
  rintro ⟨vR', vI', hsol⟩
  obtain ⟨hV', hmem', _, h0'⟩ := (isPQTPFSolution_iff_splitL1PQNLP_zero net vR' vI').1 hsol
  rw [NonlinearProgram.mem_feasibleSet_iff] at hmem'
  exact not_exists_of_isMinOn_pos (by rwa [splitL1PQNLP_obj]) hmin ⟨hV', hmem'⟩ h0'

/-- Converse infeasibility certificate for `leastSquaresNLP`: a global minimizer over the
nonvanishing-voltage feasible set with `(ifR, ifI) ≠ (0, 0)` certifies that no variable-`Q` TPF
solution exists. -/
theorem not_exists_isTPFSolution_of_leastSquaresNLP_min {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hmin : IsMinOn (leastSquaresNLP net).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2.1 ∧ (leastSquaresNLP net).IsFeasible x}
      (ifR, ifI, vR, vI, q))
    (hne : (ifR, ifI) ≠ (0, 0)) :
    ¬ ∃ vR' vI' q', IsTPFSolution net vR' vI' q' := by
  rintro ⟨vR', vI', q', hsol⟩
  obtain ⟨hV', hmem', _, h0'⟩ := (isTPFSolution_iff_leastSquaresNLP_zero net vR' vI' q').1 hsol
  rw [NonlinearProgram.mem_feasibleSet_iff] at hmem'
  exact not_exists_of_isMinOn_pos
    (by rw [leastSquaresNLP_obj]; exact leastSquaresObj_pos_of_ne_zero hne)
    hmin ⟨hV', hmem'⟩ h0'

/-- Converse infeasibility certificate for `l1NormNLP`: a global minimizer over the
nonvanishing-voltage feasible set with `(ifR, ifI) ≠ (0, 0)` certifies that no variable-`Q` TPF
solution exists. -/
theorem not_exists_isTPFSolution_of_l1NormNLP_min {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hmin : IsMinOn (l1NormNLP net).obj
      {x | IsNonvanishingVoltage x.2.2.1 x.2.2.2.1 ∧ (l1NormNLP net).IsFeasible x}
      (ifR, ifI, vR, vI, q))
    (hne : (ifR, ifI) ≠ (0, 0)) :
    ¬ ∃ vR' vI' q', IsTPFSolution net vR' vI' q' := by
  rintro ⟨vR', vI', q', hsol⟩
  obtain ⟨hV', hmem', _, h0'⟩ := (isTPFSolution_iff_l1NormNLP_zero net vR' vI' q').1 hsol
  rw [NonlinearProgram.mem_feasibleSet_iff] at hmem'
  exact not_exists_of_isMinOn_pos (by rw [l1NormNLP_obj]; exact l1NormObj_pos_of_ne_zero hne)
    hmin ⟨hV', hmem'⟩ h0'

/-- Converse infeasibility certificate for `splitL1NLP`: a global minimizer over the
nonvanishing-voltage feasible set with strictly positive `splitL1Obj` certifies that no
variable-`Q` TPF solution exists. -/
theorem not_exists_isTPFSolution_of_splitL1NLP_min {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hmin : IsMinOn (splitL1NLP net).obj
      {x | IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2.1 ∧ (splitL1NLP net).IsFeasible x}
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q))
    (hpos : 0 < splitL1Obj ifRPos ifRNeg ifIPos ifINeg) :
    ¬ ∃ vR' vI' q', IsTPFSolution net vR' vI' q' := by
  rintro ⟨vR', vI', q', hsol⟩
  obtain ⟨hV', hmem', _, h0'⟩ := (isTPFSolution_iff_splitL1NLP_zero net vR' vI' q').1 hsol
  rw [NonlinearProgram.mem_feasibleSet_iff] at hmem'
  exact not_exists_of_isMinOn_pos (by rwa [splitL1NLP_obj]) hmin ⟨hV', hmem'⟩ h0'

end SolvabilityAndEquivalence

end Papers.arxiv_2110_11244
