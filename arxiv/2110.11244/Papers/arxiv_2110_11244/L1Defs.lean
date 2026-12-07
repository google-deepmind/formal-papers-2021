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

public import Papers.arxiv_2110_11244.Defs

/-!
# Three-Phase Infeasibility Analysis: Nonsmooth and Split-Source $L_1$ Definitions

Definitions and exact Lagrangian sign bridges for the nonsmooth and smooth split-source
$L_1$-norm Three-Phase Infeasibility Analysis (TPIA) formulations:

1. **Nonsmooth $L_1$-norm TPIA**: `l1NormObj`, `l1NormObj_nonneg`, `l1NormObj_eq_zero_iff`,
   `l1NormObj_eq_piLp_norm`, `l1NormNLP`, `l1NormPQNLP`, and feasibility equivalences.
2. **Smooth split-source $L_1$ TPIA**: `SplitL1Primal`, `SplitL1PQPrimal`, `splitL1Obj`,
   `splitL1Obj_nonneg_of_nonneg`, `IsSplitL1Feasible`, `IsSplitL1PQFeasible`, `splitL1NLP`,
   `splitL1PQNLP`, and feasibility equivalences.
3. **Literal vs. repaired split-$L_1$ Lagrangians & perturbed complementarity**:
   `literalSplitL1Lagrangian`, `IsLiteralSplitL1StationaryDualFeasible`,
   `not_isLiteralSplitL1StationaryDualFeasible`, `repairedSplitL1Lagrangian`,
   `sum_splitBranch_mul`, `splitL1NLP_lagrangian_eq`, `splitL1PQNLP_lagrangian_eq`,
   `perturbedComplSlackness`, `repairedSplitL1Lagrangian_eq_literal_sub`,
   `perturbedComplSlackness_nonneg_of_nonneg`, `perturbedComplSlackness_eq_zero_iff_of_nonneg`.

## Main declarations

- `Papers.arxiv_2110_11244.l1NormObj`, `Papers.arxiv_2110_11244.l1NormNLP`,
  `Papers.arxiv_2110_11244.l1NormPQNLP`
- `Papers.arxiv_2110_11244.SplitL1Primal`, `Papers.arxiv_2110_11244.SplitL1PQPrimal`
- `Papers.arxiv_2110_11244.splitL1Obj`, `Papers.arxiv_2110_11244.IsSplitL1Feasible`,
  `Papers.arxiv_2110_11244.IsSplitL1PQFeasible`
- `Papers.arxiv_2110_11244.splitL1NLP`, `Papers.arxiv_2110_11244.splitL1PQNLP`
- `Papers.arxiv_2110_11244.literalSplitL1Lagrangian`,
  `Papers.arxiv_2110_11244.IsLiteralSplitL1StationaryDualFeasible`,
  `Papers.arxiv_2110_11244.not_isLiteralSplitL1StationaryDualFeasible`
- `Papers.arxiv_2110_11244.repairedSplitL1Lagrangian`,
  `Papers.arxiv_2110_11244.splitL1NLP_lagrangian_eq`,
  `Papers.arxiv_2110_11244.splitL1PQNLP_lagrangian_eq`
- `Papers.arxiv_2110_11244.perturbedComplSlackness`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (Subsection III-D, lines 77–115): `l1NormObj`, `l1NormNLP`, `l1NormPQNLP`,
  `SplitL1Primal`, `SplitL1PQPrimal`, `splitL1Obj`, `IsSplitL1Feasible`,
  `IsSplitL1PQFeasible`, `splitL1NLP`, `splitL1PQNLP`.
- `Methodology.tex` (Subsection III-D, lines 116–154):
  `literalSplitL1Lagrangian`, `IsLiteralSplitL1StationaryDualFeasible`,
  `not_isLiteralSplitL1StationaryDualFeasible`, `repairedSplitL1Lagrangian`,
  `splitL1NLP_lagrangian_eq`, `splitL1PQNLP_lagrangian_eq`, `perturbedComplSlackness`.

## Formalization Notes

In `Methodology.tex` (Subsection III-D), the split-source Lagrangian adds the
inequality multiplier pairing `+\mu^T i_f` for the nonnegativity constraints `i_f >= 0`, rather
than subtracting `-\mu^T i_f`. Differentiating with `+` produces stationarity equations
(`1 - \lambda_R + \mu_{R+} = 0`, `1 + \lambda_R + \mu_{R-} = 0`,
`1 - \lambda_I + \mu_{I+} = 0`, `1 + \lambda_I + \mu_{I-} = 0`),
which are jointly unsatisfiable with dual nonnegativity (`\mu >= 0`) on any
nonempty index set because summing the first two gives `2 + \mu_{R+} + \mu_{R-} = 0`
(`not_isLiteralSplitL1StationaryDualFeasible`). Subtracting the inequality multiplier pairing yields
`repairedSplitL1Lagrangian`, which agrees with `NonlinearProgram.lagrangian`
(`splitL1NLP_lagrangian_eq`).
-/

public section

namespace Papers.arxiv_2110_11244

open Optimization
open scoped BigOperators Matrix

/-! ### 1. Nonsmooth $L_1$-Norm TPIA Programs -/

/-- $L_1$-norm TPIA objective `(∑ i, |ifR i|) + (∑ i, |ifI i|)`. -/
@[expose] def l1NormObj {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) : ℝ :=
  (∑ i, |ifR i|) + (∑ i, |ifI i|)

/-- Definitional unfolding of `l1NormObj`. -/
theorem l1NormObj_def {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    l1NormObj ifR ifI = (∑ i, |ifR i|) + (∑ i, |ifI i|) := rfl

/-- The $L_1$-norm objective is everywhere nonnegative. -/
theorem l1NormObj_nonneg {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    0 ≤ l1NormObj ifR ifI := by
  rw [l1NormObj_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

/-- The $L_1$-norm objective vanishes iff both slack current vectors vanish. -/
theorem l1NormObj_eq_zero_iff {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    l1NormObj ifR ifI = 0 ↔ ifR = 0 ∧ ifI = 0 := by
  rw [l1NormObj_def]
  have hR : 0 ≤ ∑ i, |ifR i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hI : 0 ≤ ∑ i, |ifI i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  constructor
  · intro h
    have hR0 : ∑ i, |ifR i| = 0 := by linarith
    have hI0 : ∑ i, |ifI i| = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (ifR i))] at hR0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (ifI i))] at hI0
    exact ⟨funext fun i ↦ abs_eq_zero.1 (hR0 i (Finset.mem_univ i)),
      funext fun i ↦ abs_eq_zero.1 (hI0 i (Finset.mem_univ i))⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Bridge expressing `l1NormObj` via `PiLp 1` norms. -/
theorem l1NormObj_eq_piLp_norm {ι : Type*} [Fintype ι] (ifR ifI : ι → ℝ) :
    l1NormObj ifR ifI = ‖WithLp.toLp 1 ifR‖ + ‖WithLp.toLp 1 ifI‖ := by
  rw [l1NormObj_def, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- `NonlinearProgram` encoding the nonsmooth $L_1$-norm TPIA problem. -/
@[expose] noncomputable def l1NormNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    NonlinearProgram (TPIAPrimal ι) (ι ⊕ ι) Empty where
  obj x := l1NormObj x.1 x.2.1
  eqCon := (leastSquaresNLP net).eqCon
  ineqCon := (leastSquaresNLP net).ineqCon

/-- Definitional unfolding of `l1NormNLP`. -/
theorem l1NormNLP_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    l1NormNLP net =
      { obj := fun x ↦ l1NormObj x.1 x.2.1
        eqCon := (leastSquaresNLP net).eqCon
        ineqCon := (leastSquaresNLP net).ineqCon } := rfl

@[simp, grind =] theorem l1NormNLP_obj {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPrimal ι) :
    (l1NormNLP net).obj x = l1NormObj x.1 x.2.1 := rfl

@[simp, grind =] theorem l1NormNLP_eqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (c : ι ⊕ ι) (x : TPIAPrimal ι) :
    (l1NormNLP net).eqCon c x = (leastSquaresNLP net).eqCon c x := rfl

@[simp, grind =] theorem l1NormNLP_ineqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (j : Empty) (x : TPIAPrimal ι) :
    (l1NormNLP net).ineqCon j x = Empty.elim j := rfl

/-- `NonlinearProgram` encoding the nonsmooth PQ-bus $L_1$-norm TPIA problem. -/
@[expose] noncomputable def l1NormPQNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    NonlinearProgram (TPIAPQPrimal ι) (ι ⊕ ι) Empty where
  obj x := l1NormObj x.1 x.2.1
  eqCon := (leastSquaresPQNLP net).eqCon
  ineqCon := (leastSquaresPQNLP net).ineqCon

/-- Definitional unfolding of `l1NormPQNLP`. -/
theorem l1NormPQNLP_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    l1NormPQNLP net =
      { obj := fun x ↦ l1NormObj x.1 x.2.1
        eqCon := (leastSquaresPQNLP net).eqCon
        ineqCon := (leastSquaresPQNLP net).ineqCon } := rfl

@[simp, grind =] theorem l1NormPQNLP_obj {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : TPIAPQPrimal ι) :
    (l1NormPQNLP net).obj x = l1NormObj x.1 x.2.1 := rfl

@[simp, grind =] theorem l1NormPQNLP_eqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (c : ι ⊕ ι) (x : TPIAPQPrimal ι) :
    (l1NormPQNLP net).eqCon c x = (leastSquaresPQNLP net).eqCon c x := rfl

@[simp, grind =] theorem l1NormPQNLP_ineqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (j : Empty) (x : TPIAPQPrimal ι) :
    (l1NormPQNLP net).ineqCon j x = Empty.elim j := rfl

/-- Under `IsNonvanishingVoltage`, `IsL2TPIAFeasible` coincides with feasibility of
`l1NormNLP`. -/
theorem isL2TPIAFeasible_iff_l1NormNLP_isFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2TPIAFeasible net ifR ifI vR vI q ↔
      (l1NormNLP net).IsFeasible (ifR, ifI, vR, vI, q) := by
  rw [isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible net hV]
  simp [NonlinearProgram.isFeasible_iff]

/-- Under `IsNonvanishingVoltage`, `IsL2PQTPIAFeasible` coincides with feasibility of
`l1NormPQNLP`. -/
theorem isL2PQTPIAFeasible_iff_l1NormPQNLP_isFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2PQTPIAFeasible net ifR ifI vR vI ↔
      (l1NormPQNLP net).IsFeasible (ifR, ifI, vR, vI) := by
  rw [isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible net hV]
  simp [NonlinearProgram.isFeasible_iff]

/-! ### 2. Smooth Split-Source $L_1$ Reformulation -/

/-- Primal variable space `(ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)` for the split-source
smooth $L_1$ TPIA formulation. -/
abbrev SplitL1Primal (ι : Type*) :=
  (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

/-- Primal variable space `(ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)` for the split-source
smooth PQ-bus $L_1$ TPIA formulation. -/
abbrev SplitL1PQPrimal (ι : Type*) :=
  (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

/-- Linear objective `∑ i, (ifRPos i + ifRNeg i + ifIPos i + ifINeg i)` for the split-source
$L_1$ formulation. -/
@[expose] def splitL1Obj {ι : Type*} [Fintype ι] (ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) : ℝ :=
  ∑ i, (ifRPos i + ifRNeg i + ifIPos i + ifINeg i)

/-- Definitional unfolding of `splitL1Obj`. -/
theorem splitL1Obj_def {ι : Type*} [Fintype ι] (ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) :
    splitL1Obj ifRPos ifRNeg ifIPos ifINeg =
      ∑ i, (ifRPos i + ifRNeg i + ifIPos i + ifINeg i) := rfl

/-- Nonnegativity of `splitL1Obj` when all four split-branch currents are nonnegative. -/
theorem splitL1Obj_nonneg_of_nonneg {ι : Type*} [Fintype ι]
    {ifRPos ifRNeg ifIPos ifINeg : ι → ℝ}
    (hRP : ∀ i, 0 ≤ ifRPos i) (hRN : ∀ i, 0 ≤ ifRNeg i)
    (hIP : ∀ i, 0 ≤ ifIPos i) (hIN : ∀ i, 0 ≤ ifINeg i) :
    0 ≤ splitL1Obj ifRPos ifRNeg ifIPos ifINeg :=
  Finset.sum_nonneg fun i _ ↦
    add_nonneg (add_nonneg (add_nonneg (hRP i) (hRN i)) (hIP i)) (hIN i)

/-- Primal feasibility predicate for the split-source $L_1$ formulation with nonvanishing voltage
magnitudes. -/
@[expose] def IsSplitL1Feasible {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) : Prop :=
  IsNonvanishingVoltage vR vI ∧
    kclResidualReal net vR vI q - (ifRPos - ifRNeg) = 0 ∧
    kclResidualImag net vR vI q - (ifIPos - ifINeg) = 0 ∧
    (∀ i, 0 ≤ ifRPos i) ∧ (∀ i, 0 ≤ ifRNeg i) ∧
    (∀ i, 0 ≤ ifIPos i) ∧ (∀ i, 0 ≤ ifINeg i)

/-- Definitional unfolding of `IsSplitL1Feasible`. -/
theorem isSplitL1Feasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) :
    IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q =
      (IsNonvanishingVoltage vR vI ∧
        kclResidualReal net vR vI q - (ifRPos - ifRNeg) = 0 ∧
        kclResidualImag net vR vI q - (ifIPos - ifINeg) = 0 ∧
        (∀ i, 0 ≤ ifRPos i) ∧ (∀ i, 0 ≤ ifRNeg i) ∧
        (∀ i, 0 ≤ ifIPos i) ∧ (∀ i, 0 ≤ ifINeg i)) := rfl

@[grind =] theorem isSplitL1Feasible_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) :
    IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ↔
      IsNonvanishingVoltage vR vI ∧
        kclResidualReal net vR vI q - (ifRPos - ifRNeg) = 0 ∧
        kclResidualImag net vR vI q - (ifIPos - ifINeg) = 0 ∧
        (∀ i, 0 ≤ ifRPos i) ∧ (∀ i, 0 ≤ ifRNeg i) ∧
        (∀ i, 0 ≤ ifIPos i) ∧ (∀ i, 0 ≤ ifINeg i) := Iff.rfl

/-- PQ-bus primal feasibility predicate for the split-source $L_1$ formulation. -/
@[expose] def IsSplitL1PQFeasible {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) : Prop :=
  IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower

/-- Definitional unfolding of `IsSplitL1PQFeasible`. -/
theorem isSplitL1PQFeasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) :
    IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI =
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower := rfl

@[simp, grind =] theorem isSplitL1PQFeasible_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) :
    IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ↔
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower := Iff.rfl

/-- Smooth `NonlinearProgram` encoding the split-source $L_1$ TPIA problem. -/
@[expose] noncomputable def splitL1NLP {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    NonlinearProgram (SplitL1Primal ι) (ι ⊕ ι) (SplitBranch × ι) where
  obj x := splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1
  eqCon c x := match c with
    | .inl i => kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 i -
        (x.1 i - x.2.1 i)
    | .inr i => kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 i -
        (x.2.2.1 i - x.2.2.2.1 i)
  ineqCon j x := splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j

/-- Definitional unfolding of `splitL1NLP`. -/
theorem splitL1NLP_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    splitL1NLP net =
      { obj := fun x ↦ splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1
        eqCon := fun c x ↦ match c with
          | .inl i => kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 i -
              (x.1 i - x.2.1 i)
          | .inr i => kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 i -
              (x.2.2.1 i - x.2.2.2.1 i)
        ineqCon := fun j x ↦ splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j } := rfl

@[simp, grind =] theorem splitL1NLP_obj {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1Primal ι) :
    (splitL1NLP net).obj x = splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1 := rfl

@[simp, grind =] theorem splitL1NLP_eqCon_inl {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1Primal ι) (i : ι) :
    (splitL1NLP net).eqCon (.inl i) x =
      kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 i - (x.1 i - x.2.1 i) := rfl

@[simp, grind =] theorem splitL1NLP_eqCon_inr {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1Primal ι) (i : ι) :
    (splitL1NLP net).eqCon (.inr i) x =
      kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 i -
        (x.2.2.1 i - x.2.2.2.1 i) := rfl

@[simp, grind =] theorem splitL1NLP_ineqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (j : SplitBranch × ι) (x : SplitL1Primal ι) :
    (splitL1NLP net).ineqCon j x = splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j := rfl

/-- Under `IsNonvanishingVoltage`, `IsSplitL1Feasible` coincides with feasibility of
`splitL1NLP`. -/
theorem isSplitL1Feasible_iff_splitL1NLP_isFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ↔
      (splitL1NLP net).IsFeasible (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) := by
  simp only [isSplitL1Feasible_iff, NonlinearProgram.isFeasible_iff, Sum.forall,
    splitL1NLP_eqCon_inl, splitL1NLP_eqCon_inr, splitL1NLP_ineqCon,
    splitBranchVec_nonneg_iff, hV, true_and]
  constructor
  · rintro ⟨hR, hI, hRP, hRN, hIP, hIN⟩
    exact ⟨⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i⟩, hRP, hRN, hIP, hIN⟩
  · rintro ⟨⟨hR, hI⟩, hRP, hRN, hIP, hIN⟩
    exact ⟨funext hR, funext hI, hRP, hRN, hIP, hIN⟩

/-- Smooth `NonlinearProgram` encoding the PQ-bus split-source $L_1$ TPIA problem. -/
@[expose] noncomputable def splitL1PQNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    NonlinearProgram (SplitL1PQPrimal ι) (ι ⊕ ι) (SplitBranch × ι) where
  obj x := splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1
  eqCon c x := match c with
    | .inl i => kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
        (x.1 i - x.2.1 i)
    | .inr i => kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
        (x.2.2.1 i - x.2.2.2.1 i)
  ineqCon j x := splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j

/-- Definitional unfolding of `splitL1PQNLP`. -/
theorem splitL1PQNLP_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) :
    splitL1PQNLP net =
      { obj := fun x ↦ splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1
        eqCon := fun c x ↦ match c with
          | .inl i => kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
              (x.1 i - x.2.1 i)
          | .inr i => kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
              (x.2.2.1 i - x.2.2.2.1 i)
        ineqCon := fun j x ↦ splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j } := rfl

@[simp, grind =] theorem splitL1PQNLP_obj {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) :
    (splitL1PQNLP net).obj x = splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1 := rfl

@[simp, grind =] theorem splitL1PQNLP_eqCon_inl {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) (i : ι) :
    (splitL1PQNLP net).eqCon (.inl i) x =
      kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i - (x.1 i - x.2.1 i) := rfl

@[simp, grind =] theorem splitL1PQNLP_eqCon_inr {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) (i : ι) :
    (splitL1PQNLP net).eqCon (.inr i) x =
      kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
        (x.2.2.1 i - x.2.2.2.1 i) := rfl

@[simp, grind =] theorem splitL1PQNLP_ineqCon {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (j : SplitBranch × ι) (x : SplitL1PQPrimal ι) :
    (splitL1PQNLP net).ineqCon j x = splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j := rfl

/-- Under `IsNonvanishingVoltage`, `IsSplitL1PQFeasible` coincides with feasibility of
`splitL1PQNLP`. -/
theorem isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ↔
      (splitL1PQNLP net).IsFeasible (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
  simp only [isSplitL1PQFeasible_iff, isSplitL1Feasible_iff, NonlinearProgram.isFeasible_iff,
    Sum.forall, splitL1PQNLP_eqCon_inl, splitL1PQNLP_eqCon_inr, splitL1PQNLP_ineqCon,
    splitBranchVec_nonneg_iff, hV, true_and]
  constructor
  · rintro ⟨hR, hI, hRP, hRN, hIP, hIN⟩
    exact ⟨⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i⟩, hRP, hRN, hIP, hIN⟩
  · rintro ⟨⟨hR, hI⟩, hRP, hRN, hIP, hIN⟩
    exact ⟨funext hR, funext hI, hRP, hRN, hIP, hIN⟩

/-! ### 3. Literal vs. Repaired Split-$L_1$ Lagrangians and Perturbed Complementarity -/

/-- Literal split-source $L_1$ Lagrangian from the source text, adding `+(muRPos ⬝ᵥ ifRPos + ...)`
for the nonnegativity multipliers. -/
@[expose] noncomputable def literalSplitL1Lagrangian {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) : ℝ :=
  splitL1Obj ifRPos ifRNeg ifIPos ifINeg +
    lamR ⬝ᵥ (kclResidualReal net vR vI q - (ifRPos - ifRNeg)) +
    lamI ⬝ᵥ (kclResidualImag net vR vI q - (ifIPos - ifINeg)) +
    (muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg)

/-- Definitional unfolding of `literalSplitL1Lagrangian`. -/
theorem literalSplitL1Lagrangian_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    literalSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg +
        lamR ⬝ᵥ (kclResidualReal net vR vI q - (ifRPos - ifRNeg)) +
        lamI ⬝ᵥ (kclResidualImag net vR vI q - (ifIPos - ifINeg)) +
        (muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg) := rfl

@[simp, grind =] theorem literalSplitL1Lagrangian_apply {ι : Type*} [Fintype ι]
    (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    literalSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg +
        lamR ⬝ᵥ (kclResidualReal net vR vI q - (ifRPos - ifRNeg)) +
        lamI ⬝ᵥ (kclResidualImag net vR vI q - (ifIPos - ifINeg)) +
        (muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg) := rfl

/-- Literal stationarity and dual-feasibility conditions from `literalSplitL1Lagrangian`. -/
@[expose] def IsLiteralSplitL1StationaryDualFeasible {ι : Type*}
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) : Prop :=
  (∀ i, 1 - lamR i + muRPos i = 0) ∧
  (∀ i, 1 + lamR i + muRNeg i = 0) ∧
  (∀ i, 1 - lamI i + muIPos i = 0) ∧
  (∀ i, 1 + lamI i + muINeg i = 0) ∧
  (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)

/-- Definitional unfolding of `IsLiteralSplitL1StationaryDualFeasible`. -/
theorem isLiteralSplitL1StationaryDualFeasible_def {ι : Type*}
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    IsLiteralSplitL1StationaryDualFeasible lamR lamI muRPos muRNeg muIPos muINeg =
      ((∀ i, 1 - lamR i + muRPos i = 0) ∧
       (∀ i, 1 + lamR i + muRNeg i = 0) ∧
       (∀ i, 1 - lamI i + muIPos i = 0) ∧
       (∀ i, 1 + lamI i + muINeg i = 0) ∧
       (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)) := rfl

@[grind =] theorem isLiteralSplitL1StationaryDualFeasible_iff {ι : Type*}
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    IsLiteralSplitL1StationaryDualFeasible lamR lamI muRPos muRNeg muIPos muINeg ↔
      (∀ i, 1 - lamR i + muRPos i = 0) ∧
      (∀ i, 1 + lamR i + muRNeg i = 0) ∧
      (∀ i, 1 - lamI i + muIPos i = 0) ∧
      (∀ i, 1 + lamI i + muINeg i = 0) ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) := Iff.rfl

/-- Over any nonempty index type `ι`, the literal split-source stationarity equations combined
with dual nonnegativity are jointly unsatisfiable. -/
theorem not_isLiteralSplitL1StationaryDualFeasible {ι : Type*} [Nonempty ι]
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    ¬ IsLiteralSplitL1StationaryDualFeasible lamR lamI muRPos muRNeg muIPos muINeg := by
  rintro ⟨hRP, hRN, _, _, hnn⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  linarith [hRP i, hRN i, (hnn i).1, (hnn i).2.1]

/-- Sign-repaired split-source $L_1$ Lagrangian subtracting `-(muRPos ⬝ᵥ ifRPos + ...)` for the
nonnegativity inequality multipliers. -/
@[expose] noncomputable def repairedSplitL1Lagrangian {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) : ℝ :=
  splitL1Obj ifRPos ifRNeg ifIPos ifINeg +
    lamR ⬝ᵥ (kclResidualReal net vR vI q - (ifRPos - ifRNeg)) +
    lamI ⬝ᵥ (kclResidualImag net vR vI q - (ifIPos - ifINeg)) -
    (muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg)

/-- Definitional unfolding of `repairedSplitL1Lagrangian`. -/
theorem repairedSplitL1Lagrangian_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    repairedSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg +
        lamR ⬝ᵥ (kclResidualReal net vR vI q - (ifRPos - ifRNeg)) +
        lamI ⬝ᵥ (kclResidualImag net vR vI q - (ifIPos - ifINeg)) -
        (muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg) := rfl

@[simp, grind =] theorem repairedSplitL1Lagrangian_apply {ι : Type*} [Fintype ι]
    (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    repairedSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      splitL1Obj ifRPos ifRNeg ifIPos ifINeg +
        lamR ⬝ᵥ (kclResidualReal net vR vI q - (ifRPos - ifRNeg)) +
        lamI ⬝ᵥ (kclResidualImag net vR vI q - (ifIPos - ifINeg)) -
        (muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg) := rfl

/-- Exact bridge between `(splitL1NLP net).lagrangian` and `repairedSplitL1Lagrangian`. -/
theorem splitL1NLP_lagrangian_eq {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    (splitL1NLP net).lagrangian (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) =
      repairedSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg := by
  simp only [NonlinearProgram.lagrangian_apply, splitL1NLP_obj net, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, splitL1NLP_eqCon_inl net, splitL1NLP_eqCon_inr net,
    splitL1NLP_ineqCon net, sum_splitBranch_mul, repairedSplitL1Lagrangian_apply net,
    dotProduct, Pi.neg_apply, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Exact bridge between `(splitL1PQNLP net).lagrangian` and `repairedSplitL1Lagrangian`. -/
theorem splitL1PQNLP_lagrangian_eq {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    (splitL1PQNLP net).lagrangian (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) =
      repairedSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower
        lamR lamI muRPos muRNeg muIPos muINeg := by
  simp only [NonlinearProgram.lagrangian_apply, splitL1PQNLP_obj net, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, splitL1PQNLP_eqCon_inl net, splitL1PQNLP_eqCon_inr net,
    splitL1PQNLP_ineqCon net, sum_splitBranch_mul, repairedSplitL1Lagrangian_apply net,
    dotProduct, Pi.neg_apply, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Perturbed complementary slackness sum `muRPos ⬝ᵥ ifRPos + ...`. -/
@[expose] def perturbedComplSlackness {ι : Type*} [Fintype ι]
    (muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) : ℝ :=
  muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg

/-- Definitional unfolding of `perturbedComplSlackness`. -/
theorem perturbedComplSlackness_def {ι : Type*} [Fintype ι]
    (muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) :
    perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg =
      muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg := rfl

@[simp, grind =] theorem perturbedComplSlackness_apply {ι : Type*} [Fintype ι]
    (muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg : ι → ℝ) :
    perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg =
      muRPos ⬝ᵥ ifRPos + muRNeg ⬝ᵥ ifRNeg + muIPos ⬝ᵥ ifIPos + muINeg ⬝ᵥ ifINeg := rfl

/-- Exact discrepancy identity `repairedSplitL1Lagrangian = literalSplitL1Lagrangian -
2 * perturbedComplSlackness`. -/
theorem repairedSplitL1Lagrangian_eq_literal_sub {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    repairedSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      literalSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
          lamR lamI muRPos muRNeg muIPos muINeg -
        2 * perturbedComplSlackness muRPos muRNeg muIPos muINeg
          ifRPos ifRNeg ifIPos ifINeg := by
  simp only [repairedSplitL1Lagrangian_apply net, literalSplitL1Lagrangian_apply net,
    perturbedComplSlackness_apply]
  ring

/-- Nonnegativity of `perturbedComplSlackness` when all multipliers and split currents are
nonnegative. -/
theorem perturbedComplSlackness_nonneg_of_nonneg {ι : Type*} [Fintype ι]
    {muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg : ι → ℝ}
    (hmRP : ∀ i, 0 ≤ muRPos i) (hmRN : ∀ i, 0 ≤ muRNeg i)
    (hmIP : ∀ i, 0 ≤ muIPos i) (hmIN : ∀ i, 0 ≤ muINeg i)
    (hfRP : ∀ i, 0 ≤ ifRPos i) (hfRN : ∀ i, 0 ≤ ifRNeg i)
    (hfIP : ∀ i, 0 ≤ ifIPos i) (hfIN : ∀ i, 0 ≤ ifINeg i) :
    0 ≤ perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg := by
  rw [perturbedComplSlackness_def]
  exact add_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmRP i) (hfRP i))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmRN i) (hfRN i)))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmIP i) (hfIP i)))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmIN i) (hfIN i))

/-- Exact zero-perturbation complementary slackness equivalence under nonnegativity of multipliers
and split currents. -/
theorem perturbedComplSlackness_eq_zero_iff_of_nonneg {ι : Type*} [Fintype ι]
    {muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg : ι → ℝ}
    (hmRP : ∀ i, 0 ≤ muRPos i) (hmRN : ∀ i, 0 ≤ muRNeg i)
    (hmIP : ∀ i, 0 ≤ muIPos i) (hmIN : ∀ i, 0 ≤ muINeg i)
    (hfRP : ∀ i, 0 ≤ ifRPos i) (hfRN : ∀ i, 0 ≤ ifRNeg i)
    (hfIP : ∀ i, 0 ≤ ifIPos i) (hfIN : ∀ i, 0 ≤ ifINeg i) :
    perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = 0 ↔
      ∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
        muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0 := by
  rw [perturbedComplSlackness_def]
  have h1 : 0 ≤ muRPos ⬝ᵥ ifRPos := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmRP i) (hfRP i)
  have h2 : 0 ≤ muRNeg ⬝ᵥ ifRNeg := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmRN i) (hfRN i)
  have h3 : 0 ≤ muIPos ⬝ᵥ ifIPos := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmIP i) (hfIP i)
  have h4 : 0 ≤ muINeg ⬝ᵥ ifINeg := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hmIN i) (hfIN i)
  constructor
  · intro h i
    have hs1 : muRPos ⬝ᵥ ifRPos = 0 := by linarith
    have hs2 : muRNeg ⬝ᵥ ifRNeg = 0 := by linarith
    have hs3 : muIPos ⬝ᵥ ifIPos = 0 := by linarith
    have hs4 : muINeg ⬝ᵥ ifINeg = 0 := by linarith
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hmRP j) (hfRP j))] at hs1
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hmRN j) (hfRN j))] at hs2
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hmIP j) (hfIP j))] at hs3
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hmIN j) (hfIN j))] at hs4
    exact ⟨hs1 i (Finset.mem_univ i), hs2 i (Finset.mem_univ i),
      hs3 i (Finset.mem_univ i), hs4 i (Finset.mem_univ i)⟩
  · intro h
    simp only [dotProduct]
    rw [Finset.sum_eq_zero (fun i _ ↦ (h i).1), Finset.sum_eq_zero (fun i _ ↦ (h i).2.1),
      Finset.sum_eq_zero (fun i _ ↦ (h i).2.2.1), Finset.sum_eq_zero (fun i _ ↦ (h i).2.2.2)]
    ring

end Papers.arxiv_2110_11244
