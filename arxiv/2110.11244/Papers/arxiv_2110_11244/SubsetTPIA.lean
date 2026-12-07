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

public import Papers.arxiv_2110_11244.ZeroSlackEquivalence

/-!
# Three-Phase Infeasibility Analysis: Subset-Localized Infeasibility Sources

Formalization of candidate-subset Three-Phase Infeasibility Analysis (TPIA) where infeasibility
current sources are restricted to a predefined subset `S` of buses/phases (such as excluding the
slack bus):

1. **Support restriction predicates**: `IsSupportedOn`, `IsNodeSubsetSupported`, monotonicity in
   `S`, and specialization to `Set.univ` and `∅`.
2. **Subset-restricted TPIA formulations & reduced `NonlinearProgram`s**:
   `IsSubsetL2TPIAFeasible`, `IsSubsetL2PQTPIAFeasible`, `IsSubsetSplitL1Feasible`,
   `IsSubsetSplitL1PQFeasible`, `extendByZero`, `subsetLeastSquaresPQNLP`, and
   `subsetSplitL1PQNLP`.
3. **Monotonicity, zero-slack TPF equivalence & slack-bus exclusion**:
   `IsSubsetL2PQTPIAFeasible.mono`, `sInf_subsetL2PQ_le_of_subset`,
   `sInf_subsetSplitL1PQ_le_of_subset`, `isPQTPFSolution_iff_isSubsetL2PQTPIAFeasible_zero`,
   `exists_slackBusExcluded_feasible_of_slack_balance`, and
   `exists_subsetTPIA_infeasible_full_feasible`.

## Main declarations

- `Papers.arxiv_2110_11244.IsSupportedOn`, `Papers.arxiv_2110_11244.IsNodeSubsetSupported`
- `Papers.arxiv_2110_11244.IsSubsetL2TPIAFeasible`,
  `Papers.arxiv_2110_11244.IsSubsetL2PQTPIAFeasible`
- `Papers.arxiv_2110_11244.IsSubsetSplitL1Feasible`,
  `Papers.arxiv_2110_11244.IsSubsetSplitL1PQFeasible`
- `Papers.arxiv_2110_11244.extendByZero`, `Papers.arxiv_2110_11244.subsetLeastSquaresPQNLP`,
  `Papers.arxiv_2110_11244.subsetSplitL1PQNLP`
- `Papers.arxiv_2110_11244.sInf_subsetL2PQ_le_of_subset`,
  `Papers.arxiv_2110_11244.sInf_subsetSplitL1PQ_le_of_subset`
- `Papers.arxiv_2110_11244.isPQTPFSolution_iff_isSubsetL2PQTPIAFeasible_zero`
- `Papers.arxiv_2110_11244.exists_slackBusExcluded_feasible_of_slack_balance`
- `Papers.arxiv_2110_11244.exists_subsetTPIA_infeasible_full_feasible`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (Subsection III-B, lines 19–20, and line 60): restricting infeasibility
  current sources to a predefined subset of network nodes.
- `Results.tex` (line 28): adding infeasibility current sources at all nodes except the slack
  bus.

## Formalization Notes

None.
-/

public section

open Optimization Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. Support Restriction on Candidate Node/Phase Subsets -/

section SupportRestriction

/-- Predicate asserting that `v : ι → ℝ` vanishes outside the candidate subset `S : Set ι`. -/
@[expose] def IsSupportedOn {ι : Type*} (S : Set ι) (v : ι → ℝ) : Prop :=
  ∀ i, i ∉ S → v i = 0

/-- Definitional unfolding of `IsSupportedOn`. -/
theorem isSupportedOn_def {ι : Type*} (S : Set ι) (v : ι → ℝ) :
    IsSupportedOn S v = ∀ i, i ∉ S → v i = 0 := rfl

@[grind =] theorem isSupportedOn_iff {ι : Type*} (S : Set ι) (v : ι → ℝ) :
    IsSupportedOn S v ↔ ∀ i, i ∉ S → v i = 0 := Iff.rfl

/-- The zero vector is supported on every subset `S`. -/
theorem isSupportedOn_zero {ι : Type*} (S : Set ι) : IsSupportedOn S (0 : ι → ℝ) :=
  fun _ _ ↦ rfl

/-- Monotonicity of `IsSupportedOn` under subset inclusion `S₁ ⊆ S₂`. -/
theorem IsSupportedOn.mono {ι : Type*} {S₁ S₂ : Set ι} {v : ι → ℝ}
    (hsub : S₁ ⊆ S₂) (hv : IsSupportedOn S₁ v) : IsSupportedOn S₂ v :=
  fun i hi ↦ hv i fun hi₁ ↦ hi (hsub hi₁)

/-- Every vector is supported on `Set.univ`. -/
theorem isSupportedOn_univ {ι : Type*} (v : ι → ℝ) : IsSupportedOn Set.univ v :=
  fun _ hi ↦ False.elim (hi (Set.mem_univ _))

/-- A vector is supported on `∅` iff it is identically `0`. -/
theorem isSupportedOn_empty_iff {ι : Type*} (v : ι → ℝ) :
    IsSupportedOn (∅ : Set ι) v ↔ v = 0 := by
  simp only [isSupportedOn_iff, Set.mem_empty_iff_false, not_false_eq_true, true_implies]
  exact ⟨funext, fun h i ↦ congr_fun h i⟩

/-- Three-phase node-level support predicate: `v : β × ThreePhase → ℝ` vanishes on all three
phases at every bus `b ∉ B`. -/
@[expose] def IsNodeSubsetSupported {β : Type*} (B : Set β) (v : β × ThreePhase → ℝ) : Prop :=
  IsSupportedOn (B ×ˢ (Set.univ : Set ThreePhase)) v

/-- Definitional unfolding of `IsNodeSubsetSupported`. -/
theorem isNodeSubsetSupported_def {β : Type*} (B : Set β) (v : β × ThreePhase → ℝ) :
    IsNodeSubsetSupported B v = IsSupportedOn (B ×ˢ (Set.univ : Set ThreePhase)) v := rfl

@[grind =] theorem isNodeSubsetSupported_iff {β : Type*} (B : Set β)
    (v : β × ThreePhase → ℝ) :
    IsNodeSubsetSupported B v ↔ ∀ b φ, b ∉ B → v (b, φ) = 0 := by
  simp only [isNodeSubsetSupported_def, isSupportedOn_iff, Set.mem_prod, Set.mem_univ, and_true,
    Prod.forall]

/-- Monotonicity of `IsNodeSubsetSupported` under bus subset inclusion `B₁ ⊆ B₂`. -/
theorem IsNodeSubsetSupported.mono {β : Type*} {B₁ B₂ : Set β} {v : β × ThreePhase → ℝ}
    (hsub : B₁ ⊆ B₂) (hv : IsNodeSubsetSupported B₁ v) : IsNodeSubsetSupported B₂ v :=
  IsSupportedOn.mono (Set.prod_mono_left hsub) hv

end SupportRestriction

/-! ### 2. Subset-Restricted TPIA Feasibility and Reduced Nonlinear Programs -/

section SubsetFormulations

/-- Variable-`Q` TPIA feasibility with infeasibility current sources restricted to `S : Set ι`. -/
@[expose] def IsSubsetL2TPIAFeasible {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifR ifI vR vI q : ι → ℝ) : Prop :=
  IsL2TPIAFeasible net ifR ifI vR vI q ∧ IsSupportedOn S ifR ∧ IsSupportedOn S ifI

/-- Definitional unfolding of `IsSubsetL2TPIAFeasible`. -/
theorem isSubsetL2TPIAFeasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifR ifI vR vI q : ι → ℝ) :
    IsSubsetL2TPIAFeasible net S ifR ifI vR vI q =
      (IsL2TPIAFeasible net ifR ifI vR vI q ∧ IsSupportedOn S ifR ∧ IsSupportedOn S ifI) := rfl

@[grind =] theorem isSubsetL2TPIAFeasible_iff {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (S : Set ι) (ifR ifI vR vI q : ι → ℝ) :
    IsSubsetL2TPIAFeasible net S ifR ifI vR vI q ↔
      IsL2TPIAFeasible net ifR ifI vR vI q ∧ IsSupportedOn S ifR ∧ IsSupportedOn S ifI :=
  Iff.rfl

/-- PQ-bus TPIA feasibility with infeasibility current sources restricted to `S : Set ι`. -/
@[expose] def IsSubsetL2PQTPIAFeasible {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifR ifI vR vI : ι → ℝ) : Prop :=
  IsSubsetL2TPIAFeasible net S ifR ifI vR vI net.reactivePower

/-- Definitional unfolding of `IsSubsetL2PQTPIAFeasible`. -/
theorem isSubsetL2PQTPIAFeasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifR ifI vR vI : ι → ℝ) :
    IsSubsetL2PQTPIAFeasible net S ifR ifI vR vI =
      IsSubsetL2TPIAFeasible net S ifR ifI vR vI net.reactivePower := rfl

@[simp, grind =] theorem isSubsetL2PQTPIAFeasible_iff {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (S : Set ι) (ifR ifI vR vI : ι → ℝ) :
    IsSubsetL2PQTPIAFeasible net S ifR ifI vR vI ↔
      IsSubsetL2TPIAFeasible net S ifR ifI vR vI net.reactivePower := Iff.rfl

/-- Split-source $L_1$ TPIA feasibility with sources restricted to `S : Set ι`. -/
@[expose] def IsSubsetSplitL1Feasible {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) : Prop :=
  IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
    IsSupportedOn S ifRPos ∧ IsSupportedOn S ifRNeg ∧
    IsSupportedOn S ifIPos ∧ IsSupportedOn S ifINeg

/-- Definitional unfolding of `IsSubsetSplitL1Feasible`. -/
theorem isSubsetSplitL1Feasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) :
    IsSubsetSplitL1Feasible net S ifRPos ifRNeg ifIPos ifINeg vR vI q =
      (IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
        IsSupportedOn S ifRPos ∧ IsSupportedOn S ifRNeg ∧
        IsSupportedOn S ifIPos ∧ IsSupportedOn S ifINeg) := rfl

@[grind =] theorem isSubsetSplitL1Feasible_iff {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (S : Set ι) (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) :
    IsSubsetSplitL1Feasible net S ifRPos ifRNeg ifIPos ifINeg vR vI q ↔
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
        IsSupportedOn S ifRPos ∧ IsSupportedOn S ifRNeg ∧
        IsSupportedOn S ifIPos ∧ IsSupportedOn S ifINeg := Iff.rfl

/-- PQ-bus split-source $L_1$ TPIA feasibility with sources restricted to `S : Set ι`. -/
@[expose] def IsSubsetSplitL1PQFeasible {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) : Prop :=
  IsSubsetSplitL1Feasible net S ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower

/-- Definitional unfolding of `IsSubsetSplitL1PQFeasible`. -/
theorem isSubsetSplitL1PQFeasible_def {ι : Type*} [Fintype ι] (net : ACNetwork ι) (S : Set ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) :
    IsSubsetSplitL1PQFeasible net S ifRPos ifRNeg ifIPos ifINeg vR vI =
      IsSubsetSplitL1Feasible net S ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower := rfl

@[simp, grind =] theorem isSubsetSplitL1PQFeasible_iff {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (S : Set ι) (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) :
    IsSubsetSplitL1PQFeasible net S ifRPos ifRNeg ifIPos ifINeg vR vI ↔
      IsSubsetSplitL1Feasible net S ifRPos ifRNeg ifIPos ifINeg vR vI net.reactivePower := Iff.rfl

/-- Zero-extension of a subset-indexed vector `u : S → ℝ` to `ι → ℝ`. -/
@[expose] noncomputable def extendByZero {ι : Type*} (S : Set ι) (u : S → ℝ) : ι → ℝ :=
  fun i ↦ by
    classical
    exact if h : i ∈ S then u ⟨i, h⟩ else 0

/-- Definitional unfolding of `extendByZero`. -/
theorem extendByZero_def {ι : Type*} (S : Set ι) (u : S → ℝ) :
    extendByZero S u = fun i ↦ by
      classical
      exact if h : i ∈ S then u ⟨i, h⟩ else 0 := rfl

/-- `extendByZero S u` is always supported on `S`. -/
theorem isSupportedOn_extendByZero {ι : Type*} (S : Set ι) (u : S → ℝ) :
    IsSupportedOn S (extendByZero S u) := by
  intro i hi
  rw [extendByZero_def]
  simp [hi]

/-- Evaluation of `extendByZero S u` on `s : S`. -/
@[simp, grind =] theorem extendByZero_coe {ι : Type*} (S : Set ι) (u : S → ℝ) (s : S) :
    extendByZero S u s.1 = u s := by
  rw [extendByZero_def]
  simp [s.2]

/-- Every vector supported on `S` equals `extendByZero S` of its restriction to `S`. -/
theorem IsSupportedOn.extendByZero_restrict {ι : Type*} {S : Set ι} {v : ι → ℝ}
    (hv : IsSupportedOn S v) :
    extendByZero S (fun s : S ↦ v s.1) = v := by
  ext i
  rw [extendByZero_def]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, hv i hi]

/-- Reduced PQ-bus least-squares TPIA `NonlinearProgram` whose infeasibility current variables
exist solely on the candidate subset `S : Set ι`. -/
@[expose] noncomputable def subsetLeastSquaresPQNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (S : Set ι) :
    NonlinearProgram ((S → ℝ) × (S → ℝ) × (ι → ℝ) × (ι → ℝ)) (ι ⊕ ι) Empty where
  obj x := leastSquaresObj (extendByZero S x.1) (extendByZero S x.2.1)
  eqCon c x := match c with
    | .inl i => kclResidualReal net x.2.2.1 x.2.2.2 net.reactivePower i - extendByZero S x.1 i
    | .inr i => kclResidualImag net x.2.2.1 x.2.2.2 net.reactivePower i - extendByZero S x.2.1 i
  ineqCon j _ := Empty.elim j

/-- Reduced PQ-bus split-source $L_1$ TPIA `NonlinearProgram` whose infeasibility current
variables exist solely on the candidate subset `S : Set ι`. -/
@[expose] noncomputable def subsetSplitL1PQNLP {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (S : Set ι) :
    NonlinearProgram ((S → ℝ) × (S → ℝ) × (S → ℝ) × (S → ℝ) × (ι → ℝ) × (ι → ℝ))
      (ι ⊕ ι) (SplitBranch × S) where
  obj x := splitL1Obj (extendByZero S x.1) (extendByZero S x.2.1)
    (extendByZero S x.2.2.1) (extendByZero S x.2.2.2.1)
  eqCon c x := match c with
    | .inl i => kclResidualReal net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
        (extendByZero S x.1 i - extendByZero S x.2.1 i)
    | .inr i => kclResidualImag net x.2.2.2.2.1 x.2.2.2.2.2 net.reactivePower i -
        (extendByZero S x.2.2.1 i - extendByZero S x.2.2.2.1 i)
  ineqCon j x := splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j

/-- Under `IsNonvanishingVoltage`, `IsSubsetL2PQTPIAFeasible` coincides with feasibility of
`subsetLeastSquaresPQNLP` via restriction and `extendByZero`. -/
theorem isSubsetL2PQTPIAFeasible_iff_subsetLeastSquaresPQNLP {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (S : Set ι) {ifR ifI vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    IsSubsetL2PQTPIAFeasible net S ifR ifI vR vI ↔
      (IsSupportedOn S ifR ∧ IsSupportedOn S ifI ∧
        (subsetLeastSquaresPQNLP net S).IsFeasible
          (fun s : S ↦ ifR s.1, fun s : S ↦ ifI s.1, vR, vI)) := by
  simp only [isSubsetL2PQTPIAFeasible_iff, isSubsetL2TPIAFeasible_iff,
    isL2TPIAFeasible_iff, NonlinearProgram.isFeasible_iff, Sum.forall,
    subsetLeastSquaresPQNLP, IsEmpty.forall_iff, and_true, hV, true_and]
  constructor
  · rintro ⟨⟨hR, hI⟩, hsR, hsI⟩
    refine ⟨hsR, hsI, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hsR.extendByZero_restrict]; exact congr_fun hR i
    · rw [hsI.extendByZero_restrict]; exact congr_fun hI i
  · rintro ⟨hsR, hsI, hR, hI⟩
    refine ⟨⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, hsR, hsI⟩
    · have hi := hR i; rwa [hsR.extendByZero_restrict] at hi
    · have hi := hI i; rwa [hsI.extendByZero_restrict] at hi

end SubsetFormulations

/-! ### 3. Monotonicity, Zero-Slack Equivalence, and Slack-Bus Exclusion -/

section SubsetProperties

/-- Full-network recovery: `IsSubsetL2PQTPIAFeasible net Set.univ` coincides with
`IsL2PQTPIAFeasible net`. -/
theorem isSubsetL2PQTPIAFeasible_univ_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI : ι → ℝ) :
    IsSubsetL2PQTPIAFeasible net Set.univ ifR ifI vR vI ↔
      IsL2PQTPIAFeasible net ifR ifI vR vI := by
  simp [isSubsetL2TPIAFeasible_iff net, isSupportedOn_univ]

/-- Full-network recovery: `IsSubsetSplitL1PQFeasible net Set.univ` coincides with
`IsSplitL1PQFeasible net`. -/
theorem isSubsetSplitL1PQFeasible_univ_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) :
    IsSubsetSplitL1PQFeasible net Set.univ ifRPos ifRNeg ifIPos ifINeg vR vI ↔
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI := by
  simp [isSubsetSplitL1Feasible_iff net, isSupportedOn_univ]

/-- Subset monotonicity of `IsSubsetL2PQTPIAFeasible` for `S₁ ⊆ S₂`. -/
theorem IsSubsetL2PQTPIAFeasible.mono {ι : Type*} [Fintype ι] {net : ACNetwork ι}
    {S₁ S₂ : Set ι} (hsub : S₁ ⊆ S₂) {ifR ifI vR vI : ι → ℝ}
    (h : IsSubsetL2PQTPIAFeasible net S₁ ifR ifI vR vI) :
    IsSubsetL2PQTPIAFeasible net S₂ ifR ifI vR vI :=
  ⟨h.1, h.2.1.mono hsub, h.2.2.mono hsub⟩

/-- Subset monotonicity of `IsSubsetSplitL1PQFeasible` for `S₁ ⊆ S₂`. -/
theorem IsSubsetSplitL1PQFeasible.mono {ι : Type*} [Fintype ι] {net : ACNetwork ι}
    {S₁ S₂ : Set ι} (hsub : S₁ ⊆ S₂) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (h : IsSubsetSplitL1PQFeasible net S₁ ifRPos ifRNeg ifIPos ifINeg vR vI) :
    IsSubsetSplitL1PQFeasible net S₂ ifRPos ifRNeg ifIPos ifINeg vR vI :=
  ⟨h.1, h.2.1.mono hsub, h.2.2.1.mono hsub, h.2.2.2.1.mono hsub, h.2.2.2.2.mono hsub⟩

/-- Optimal-value monotonicity for subset least-squares TPIA: enlarging the candidate subset from
`S₁` to `S₂` cannot increase the infimal objective value. -/
theorem sInf_subsetL2PQ_le_of_subset {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {S₁ S₂ : Set ι} (hsub : S₁ ⊆ S₂)
    (hne : ∃ p : TPIAPQPrimal ι, IsSubsetL2PQTPIAFeasible net S₁ p.1 p.2.1 p.2.2.1 p.2.2.2) :
    sInf ((fun p : TPIAPQPrimal ι ↦ leastSquaresObj p.1 p.2.1) ''
        {p | IsSubsetL2PQTPIAFeasible net S₂ p.1 p.2.1 p.2.2.1 p.2.2.2}) ≤
      sInf ((fun p : TPIAPQPrimal ι ↦ leastSquaresObj p.1 p.2.1) ''
        {p | IsSubsetL2PQTPIAFeasible net S₁ p.1 p.2.1 p.2.2.1 p.2.2.2}) := by
  refine csInf_le_csInf ⟨0, ?_⟩ ?_ ?_
  · rintro _ ⟨p, _, rfl⟩
    exact leastSquaresObj_nonneg p.1 p.2.1
  · obtain ⟨p, hp⟩ := hne
    exact ⟨_, ⟨p, hp, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp.mono hsub, rfl⟩

/-- Optimal-value monotonicity for subset split-$L_1$ TPIA: enlarging the candidate subset from
`S₁` to `S₂` cannot increase the infimal objective value. -/
theorem sInf_subsetSplitL1PQ_le_of_subset {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {S₁ S₂ : Set ι} (hsub : S₁ ⊆ S₂)
    (hne : ∃ p : SplitL1PQPrimal ι,
      IsSubsetSplitL1PQFeasible net S₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :
    sInf ((fun p : SplitL1PQPrimal ι ↦ splitL1Obj p.1 p.2.1 p.2.2.1 p.2.2.2.1) ''
        {p | IsSubsetSplitL1PQFeasible net S₂
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2}) ≤
      sInf ((fun p : SplitL1PQPrimal ι ↦ splitL1Obj p.1 p.2.1 p.2.2.1 p.2.2.2.1) ''
        {p | IsSubsetSplitL1PQFeasible net S₁
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2}) := by
  refine csInf_le_csInf ⟨0, ?_⟩ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hnn := (isSubsetSplitL1PQFeasible_iff _ _ _ _ _ _ _ _).1 hp |>.1
    have hnn' := (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hnn |>.2.2.2
    exact splitL1Obj_nonneg_of_nonneg hnn'.1 hnn'.2.1 hnn'.2.2.1 hnn'.2.2.2
  · obtain ⟨p, hp⟩ := hne
    exact ⟨_, ⟨p, hp, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp.mono hsub, rfl⟩

/-- Zero-slack TPF equivalence holds on every candidate subset `S : Set ι`: `(0, 0, vR, vI)` is
subset-feasible on `S` iff `IsPQTPFSolution net vR vI`. -/
theorem isPQTPFSolution_iff_isSubsetL2PQTPIAFeasible_zero {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) (S : Set ι) (vR vI : ι → ℝ) :
    IsPQTPFSolution net vR vI ↔ IsSubsetL2PQTPIAFeasible net S 0 0 vR vI := by
  rw [isSubsetL2PQTPIAFeasible_iff, isPQTPFSolution_iff_isL2PQTPIAFeasible_zero]
  exact ⟨fun h ↦ ⟨h, isSupportedOn_zero S, isSupportedOn_zero S⟩, fun h ↦ h.1⟩

/-- **Slack-Bus Exclusion Solvability**: if a slack bus `b₀ : β` satisfies KCL balance at `(vR, vI)`
across all three phases (`kclResidualReal = 0`, `kclResidualImag = 0`), then canonical TPIA
infeasibility currents are supported strictly on the non-slack buses `{b | b ≠ b₀}`. -/
theorem exists_slackBusExcluded_feasible_of_slack_balance {β : Type*} [Fintype β]
    (net : ACNetwork (β × ThreePhase)) (b₀ : β) {vR vI : β × ThreePhase → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hslackR : ∀ φ : ThreePhase, kclResidualReal net vR vI net.reactivePower (b₀, φ) = 0)
    (hslackI : ∀ φ : ThreePhase, kclResidualImag net vR vI net.reactivePower (b₀, φ) = 0) :
    ∃ ifR ifI : β × ThreePhase → ℝ,
      IsNodeSubsetSupported {b | b ≠ b₀} ifR ∧
      IsNodeSubsetSupported {b | b ≠ b₀} ifI ∧
      IsSubsetL2PQTPIAFeasible net ({b | b ≠ b₀} ×ˢ Set.univ) ifR ifI vR vI := by
  refine ⟨kclResidualReal net vR vI net.reactivePower,
    kclResidualImag net vR vI net.reactivePower, ?_, ?_, ?_⟩
  · rw [isNodeSubsetSupported_iff]
    intro b φ hb
    simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hb
    subst hb
    exact hslackR φ
  · rw [isNodeSubsetSupported_iff]
    intro b φ hb
    simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hb
    subst hb
    exact hslackI φ
  · refine ⟨isL2PQTPIAFeasible_self net hV, ?_, ?_⟩
    · intro ⟨b, φ⟩ hnot
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, ne_eq, not_not] at hnot
      subst hnot
      exact hslackR φ
    · intro ⟨b, φ⟩ hnot
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, ne_eq, not_not] at hnot
      subst hnot
      exact hslackI φ

/-- **Subset Restriction Limitation Witness**: on a decoupled two-bus three-phase network where
bus `0` is overloaded while candidate sources are restricted solely to `{1}`, subset TPIA is
strictly infeasible even though full-network TPIA is feasible. -/
theorem exists_subsetTPIA_infeasible_full_feasible :
    ∃ (net : ACNetwork (Fin 2 × ThreePhase)) (S : Set (Fin 2 × ThreePhase)),
      S = ({(1 : Fin 2)} ×ˢ Set.univ) ∧
      (¬ ∃ ifR ifI vR vI, IsSubsetL2PQTPIAFeasible net S ifR ifI vR vI) ∧
      (∃ ifR ifI vR vI, IsL2PQTPIAFeasible net ifR ifI vR vI) := by
  let gDiag : Fin 2 × ThreePhase → ℝ := fun _ ↦ 1
  let bDiag : Fin 2 × ThreePhase → ℝ := fun _ ↦ 0
  let net : ACNetwork (Fin 2 × ThreePhase) :=
    { conductance := Matrix.diagonal gDiag
      susceptance := Matrix.diagonal bDiag
      activePower := fun p ↦ if p = (0, .A) then 5 else 0
      reactivePower := fun _ ↦ 0 }
  let S : Set (Fin 2 × ThreePhase) := {(1 : Fin 2)} ×ˢ Set.univ
  refine ⟨net, S, rfl, ?_, ?_⟩
  · rintro ⟨ifR, ifI, vR, vI, hsub⟩
    obtain ⟨⟨hV, hR, hI⟩, hsR, hsI⟩ := (isSubsetL2PQTPIAFeasible_iff net S ifR ifI vR vI).1 hsub
    have h0not : ((0 : Fin 2), ThreePhase.A) ∉ S := by simp [S]
    have hifR0 : ifR (0, .A) = 0 := hsR (0, .A) h0not
    have hifI0 : ifI (0, .A) = 0 := hsI (0, .A) h0not
    have hR0 := congr_fun hR (0, .A)
    rw [Pi.zero_apply, Pi.sub_apply, kclResidualReal_apply, hifR0, sub_zero] at hR0
    simp only [net, Matrix.mulVec_diagonal, gDiag, bDiag, one_mul, zero_mul, sub_zero,
      nonlinearCurrentReal_apply, ↓reduceIte, voltageMagSq_apply, add_zero] at hR0
    have hs_pos : 0 < vR (0, .A) ^ 2 + vI (0, .A) ^ 2 := by
      simpa [voltageMagSq_apply] using hV (0, .A)
    have hmul : vR (0, .A) + 5 * vR (0, .A) / (vR (0, .A) ^ 2 + vI (0, .A) ^ 2) = 0 := hR0
    have hnum : vR (0, .A) * (vR (0, .A) ^ 2 + vI (0, .A) ^ 2 + 5) = 0 := by
      field_simp [hs_pos.ne'] at hmul
      linarith
    rcases mul_eq_zero.1 hnum with hv0 | hpos0
    · have hI0 := congr_fun hI (0, .A)
      rw [Pi.zero_apply, Pi.sub_apply, kclResidualImag_apply, hifI0, sub_zero] at hI0
      simp only [net, Matrix.mulVec_diagonal, gDiag, bDiag, one_mul, zero_mul, zero_add,
        nonlinearCurrentImag_apply, ↓reduceIte, voltageMagSq_apply, sub_zero] at hI0
      have hnumI : vI (0, .A) * (vR (0, .A) ^ 2 + vI (0, .A) ^ 2 + 5) = 0 := by
        field_simp [hs_pos.ne'] at hI0
        linarith
      rcases mul_eq_zero.1 hnumI with hvI0 | hposI0
      · rw [hv0, hvI0] at hs_pos
        norm_num at hs_pos
      · nlinarith [sq_nonneg (vR (0, .A)), sq_nonneg (vI (0, .A))]
    · nlinarith [sq_nonneg (vR (0, .A)), sq_nonneg (vI (0, .A))]
  · have hV1 : IsNonvanishingVoltage (fun _ : Fin 2 × ThreePhase ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) :=
      fun _ ↦ by
        rw [voltageMagSq_apply]
        norm_num
    refine ⟨kclResidualReal net (fun _ ↦ 1) (fun _ ↦ 0) net.reactivePower,
      kclResidualImag net (fun _ ↦ 1) (fun _ ↦ 0) net.reactivePower,
      fun _ ↦ 1, fun _ ↦ 0, isL2PQTPIAFeasible_self net hV1⟩

end SubsetProperties

end Papers.arxiv_2110_11244
