module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rangel Baldasso, Roberto I. Oliveira, Alan
   Pereira, Guilherme Reis, "A proof of Sanov's Theorem via discretizations", arXiv:2112.04280v2,
   https://arxiv.org/abs/2112.04280v1, DOI: https://doi.org/10.1007/s10959-022-01174-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.PartitionRefinement
public import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric
public import Papers.arxiv_2112_04280.Discretization

import Papers.arxiv_2112_04280.MartingaleConvergence
import Papers.arxiv_2112_04280.Preliminaries

/-!
# Infimum-Over-Balls Entropy Approximation and Partition Recovery Measures

Lean 4 formalization of Section 6 (`\label{section:proof_supinf}`, lines 511–591) and the repaired
form of `\label{lemma:supinf}` (Section 4, lines 247–251) of Rangel Baldasso, Roberto I. Oliveira,
Alan Pereira, and Guilherme Reis, *A proof of Sanov's Theorem via discretizations*
(`Sanov.tex`, `arXiv:2112.04280`):

1. **Partition recovery measure (`\eqref{eq:sanov:defnu}`, lines 553–591)**: given a nested tagged
   partition sequence `D : TaggedPartitionSeq μ` on a Borel metric space `M` and a probability
   measure `σ` with `sanovRate (D.discMeasure m μ) σ ≠ ⊤`, `discRecoveryMeasure D m σ hfin`
   reweights `μ` on each partition cell `D.cell m i` by `(σ (D.cell m i)) / (μ (D.cell m i))` via
   `InformationTheory.partitionRecoveryMeasure`. Its `m`-th discretization recovers `σ`
   (`discMeasure_discRecoveryMeasure`), its full relative entropy against `μ` equals the discrete
   entropy `sanovRate (D.discMeasure m μ) σ` (`sanovRate_discRecoveryMeasure`), and on a
   second-countable Borel metric space its bounded-Lipschitz distance to `υ` is bounded by
   `(3 + 2 * α) / (m + 1) + 1 / √(m + 1)` whenever `σ ∈ boundedLipClosedBall υ (1 / √(m + 1))`
   and `(sanovRate (D.discMeasure m μ) σ : EReal) ≤ (α : EReal)`
   (`boundedLipDist_discRecoveryMeasure_le`).
2. **Section 6 recovery lemma (lines 538–543)**: whenever the `liminf` (or tail supremum over
   `m ≥ m₀`) of the closed-ball infima
   `⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), sanovRate (D.discMeasure m μ) σ` is strictly
   below `ENNReal.ofReal α`, every open bounded-Lipschitz ball `boundedLipBall υ ε` (`ε > 0`)
   contains a probability measure `ρ` with `sanovRate μ ρ ≤ ENNReal.ofReal α`
   (`exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt`,
   `exists_mem_boundedLipBall_sanovRate_le_of_iSup_lt`).
3. **Asymptotic and thresholded infimum-over-balls entropy approximation (`\label{lemma:supinf}`,
   lines 247–251 and 511–591)**: quantitative upper bound once
   `(3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ m + 1` (`iInf_boundedLipClosedBall_sanovRate_le_of_le`),
   `limsup` upper bound (`limsup_iInf_boundedLipClosedBall_sanovRate_le`), `liminf` lower bound
   from the recovery lemma and weak lower semicontinuity of relative entropy
   (`le_liminf_iInf_boundedLipClosedBall_sanovRate`), unconditional convergence as `m → ∞`
   (`tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`), and exact equality for the tail
   supremum `⨆ m ≥ m₀` above the explicit threshold `(3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ m₀ + 1`
   (`iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`,
   `exists_nat_iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`).
4. **Non-vacuity witnesses on `(ℝ, gaussianDiscretization)`**: concrete finite-entropy verification
   for `gaussianReal 1 1` against `gaussianReal 0 1` at explicit threshold `m₀ = 15` with limit
   `ENNReal.ofReal (1 / 2)` (`gaussianDiscretization_tendsto_iInf_sanovRate`), and singular Dirac
   witness `Measure.dirac 0` diverging to `⊤` with tail supremum `⊤` for every `m₀ : ℕ`
   (`gaussianDiscretization_iInf_dirac_eq_top`).

## Main declarations

- `Papers.arxiv_2112_04280.discRecoveryMeasure`,
  `Papers.arxiv_2112_04280.discRecoveryMeasure_def`,
  `Papers.arxiv_2112_04280.toMeasure_discRecoveryMeasure`,
  `Papers.arxiv_2112_04280.discRecoveryMeasure_apply`,
  `Papers.arxiv_2112_04280.discMeasure_discRecoveryMeasure`,
  `Papers.arxiv_2112_04280.sanovRate_discRecoveryMeasure`,
  `Papers.arxiv_2112_04280.boundedLipDist_discRecoveryMeasure_le`
- `Papers.arxiv_2112_04280.exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt`,
  `Papers.arxiv_2112_04280.exists_mem_boundedLipBall_sanovRate_le_of_iSup_lt`
- `Papers.arxiv_2112_04280.iInf_boundedLipClosedBall_sanovRate_le_of_le`,
  `Papers.arxiv_2112_04280.limsup_iInf_boundedLipClosedBall_sanovRate_le`,
  `Papers.arxiv_2112_04280.le_liminf_iInf_boundedLipClosedBall_sanovRate`,
  `Papers.arxiv_2112_04280.tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`,
  `Papers.arxiv_2112_04280.iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`,
  `Papers.arxiv_2112_04280.exists_nat_iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`
- `Papers.arxiv_2112_04280.gaussianDiscretization_tendsto_iInf_sanovRate`,
  `Papers.arxiv_2112_04280.gaussianDiscretization_iInf_dirac_eq_top`

## Source correspondence

- `Sanov.tex`:
  - Section 6 recovery construction (lines 551–591):
    `Papers.arxiv_2112_04280.discRecoveryMeasure`,
    `Papers.arxiv_2112_04280.discRecoveryMeasure_def`,
    `Papers.arxiv_2112_04280.discRecoveryMeasure_apply`,
    `Papers.arxiv_2112_04280.discMeasure_discRecoveryMeasure`,
    `Papers.arxiv_2112_04280.sanovRate_discRecoveryMeasure`,
    `Papers.arxiv_2112_04280.boundedLipDist_discRecoveryMeasure_le`.
  - Lemma 6.1 (lines 538–543):
    `Papers.arxiv_2112_04280.exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt`,
    `Papers.arxiv_2112_04280.exists_mem_boundedLipBall_sanovRate_le_of_iSup_lt`.
  - Lemma 4.3 and Section 6 proof (lines 247–251 and 511–591):
    `Papers.arxiv_2112_04280.iInf_boundedLipClosedBall_sanovRate_le_of_le`,
    `Papers.arxiv_2112_04280.limsup_iInf_boundedLipClosedBall_sanovRate_le`,
    `Papers.arxiv_2112_04280.le_liminf_iInf_boundedLipClosedBall_sanovRate`,
    `Papers.arxiv_2112_04280.tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`,
    `Papers.arxiv_2112_04280.iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`,
    `Papers.arxiv_2112_04280.exists_nat_iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`.

## Formalization Notes

- `Sanov.tex` lines 247–251 (Lemma 4.3) and lines 515–516 (Eq. (6.1))
  state the equality `sup_{m ≥ m₀} inf_{σ ∈ B̄_{1/√m}(υ)} H(σ | μ^m) = H(υ | μ)`
  for an arbitrary `m₀ ∈ ℕ`. Because line 521 (`d_BL(υ, υ^m) ≤ c / m ≤ 1 / √m`) holds only
  for `m ≥ c^2` rather than all `m ≥ m₀`, small `m₀` admits counterexamples where early terms
  exceed `H(υ | μ)` (`Errata.lean`). The repaired statements proved here establish unconditional
  convergence `Tendsto ... atTop (𝓝 (sanovRate μ υ))`
  (`tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure`) and the tail-supremum identity over
  `m ≥ m₀` whenever `(3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ m₀ + 1`
  (`iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`,
  `exists_nat_iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq`).
- `Sanov.tex` uses 1-based indexing `m ∈ ℕ \ {0}` with scale `1 / m`; this formalization uses
  Lean's 0-based `ℕ` with scale `1 / (m + 1 : ℝ)`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04280

open Filter Function InformationTheory MeasureTheory Metric ProbabilityTheory Set Topology
  TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Partition Recovery Measure -/

section PartitionRecovery

private lemma cell_ac_of_sanovRate_discMeasure_ne_top {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ)
    {σ : ProbabilityMeasure M} (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    ∀ i, (μ : Measure M) (D.cell m i) = 0 → (σ : Measure M) (D.cell m i) = 0 := by
  intro i hμi
  have hac : (σ : Measure M) ≪ (D.discMeasure m μ : Measure M) :=
    (klDiv_ne_top_iff.mp (by rwa [← sanovRate_def])).1
  exact hac (by rwa [D.discMeasure_cell])

private lemma discMeasure_eq_self_of_sanovRate_ne_top {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (m : ℕ) {σ : ProbabilityMeasure M} (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    D.discMeasure m σ = σ := by
  have hcompl : (σ : Measure M) (Set.range (D.tag m))ᶜ = 0 := by
    by_contra hne
    exact hfin (sanovRate_discMeasure_eq_top_of_compl_ne_zero D m hne)
  have hmeas : MeasurableSet (Set.range (D.tag m)) := (Set.finite_range _).measurableSet
  exact (D.discMeasure_eq_self_iff m σ).mpr ((prob_compl_eq_zero_iff hmeas).mp hcompl)

/-- Partition recovery probability measure associated to a nested tagged Borel partition `D` at
level `m` and a probability measure `σ` with `sanovRate (D.discMeasure m μ) σ ≠ ⊤`: reweights the
reference measure `μ` inside each cell `D.cell m i` by `(σ (D.cell m i)) / (μ (D.cell m i))`. -/
noncomputable def discRecoveryMeasure {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ)
    (σ : ProbabilityMeasure M) (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    ProbabilityMeasure M :=
  ⟨partitionRecoveryMeasure (D.cell m) (σ : Measure M) (μ : Measure M), by
    exact isProbabilityMeasure_partitionRecoveryMeasure (D.cell m) (D.measurableSet_cell m)
      (D.pairwise_disjoint_cell m) (D.iUnion_cell m) (σ : Measure M) (μ : Measure M)
      (cell_ac_of_sanovRate_discMeasure_ne_top D m hfin)⟩

/-- Definitional identification of the underlying measure of `discRecoveryMeasure` with
`InformationTheory.partitionRecoveryMeasure`. -/
theorem discRecoveryMeasure_def {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ) (σ : ProbabilityMeasure M)
    (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    (discRecoveryMeasure D m σ hfin : Measure M) =
      partitionRecoveryMeasure (D.cell m) (σ : Measure M) (μ : Measure M) :=
  rfl

/-- Underlying measure of `discRecoveryMeasure`. -/
@[simp]
theorem toMeasure_discRecoveryMeasure {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ)
    (σ : ProbabilityMeasure M) (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    (discRecoveryMeasure D m σ hfin : Measure M) =
      partitionRecoveryMeasure (D.cell m) (σ : Measure M) (μ : Measure M) :=
  rfl

/-- Cellwise conditional-measure expansion of `discRecoveryMeasure` on any measurable set `F`. -/
theorem discRecoveryMeasure_apply {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ) (σ : ProbabilityMeasure M)
    (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) {F : Set M} (hF : MeasurableSet F) :
    (discRecoveryMeasure D m σ hfin : Measure M) F =
      ∑ i : Fin (D.ellSucc m + 1),
        ((σ : Measure M) (D.cell m i) / (μ : Measure M) (D.cell m i)) *
          (μ : Measure M) (F ∩ D.cell m i) := by
  rw [discRecoveryMeasure_def,
    partitionRecoveryMeasure_apply (D.cell m) (D.measurableSet_cell m) _ _ hF]

/-- Projecting `discRecoveryMeasure D m σ hfin` to level `m` recovers `σ` exactly. -/
@[simp]
theorem discMeasure_discRecoveryMeasure {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ)
    (σ : ProbabilityMeasure M) (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    D.discMeasure m (discRecoveryMeasure D m σ hfin) = σ := by
  classical
  have hσ_self : D.discMeasure m σ = σ := discMeasure_eq_self_of_sanovRate_ne_top D m hfin
  have hac := cell_ac_of_sanovRate_discMeasure_ne_top D m hfin
  have hcell_eq : ∀ i : Fin (D.ellSucc m + 1),
      (discRecoveryMeasure D m σ hfin : Measure M) (D.cell m i) =
        (σ : Measure M) (D.cell m i) := fun i ↦ by
    by_cases hμi : (μ : Measure M) (D.cell m i) = 0
    · have hρ0 : (discRecoveryMeasure D m σ hfin : Measure M) (D.cell m i) = 0 := by
        rw [discRecoveryMeasure_def, partitionRecoveryMeasure_def]
        exact withDensity_absolutelyContinuous _ _ hμi
      rw [hρ0, hac i hμi]
    · rw [discRecoveryMeasure_def]
      exact partitionRecoveryMeasure_apply_cell (D.cell m) (D.measurableSet_cell m)
        (D.pairwise_disjoint_cell m) (σ : Measure M) (μ : Measure M) i hμi
  refine Eq.trans ?_ hσ_self
  refine ProbabilityMeasure.toMeasure_injective ?_
  ext s hs
  let S : Finset (Fin (D.ellSucc m + 1)) := Finset.univ.filter fun i ↦ D.tag m i ∈ s
  have hpre : D.proj m ⁻¹' s = ⋃ i ∈ S, D.cell m i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    refine ⟨fun hx ↦ ⟨D.cellIndex m x, ?_, D.mem_cell_cellIndex m x⟩, fun ⟨i, hi, hxi⟩ ↦ ?_⟩
    · simpa [D.proj_def] using hx
    · rwa [D.proj_eq_of_mem m hxi]
  have hdisj : (S : Set (Fin (D.ellSucc m + 1))).PairwiseDisjoint (D.cell m) := fun i _ j _ hij ↦
    D.pairwise_disjoint_cell m hij
  have hmeas_cell : ∀ i ∈ S, MeasurableSet (D.cell m i) := fun i _ ↦ D.measurableSet_cell m i
  rw [D.toMeasure_discMeasure, D.toMeasure_discMeasure,
    Measure.map_apply (D.measurable_proj m) hs, Measure.map_apply (D.measurable_proj m) hs, hpre,
    measure_biUnion_finset hdisj hmeas_cell, measure_biUnion_finset hdisj hmeas_cell]
  exact Finset.sum_congr rfl fun i _ ↦ hcell_eq i

/-- The relative entropy of `discRecoveryMeasure D m σ hfin` with respect to `μ` equals the
discretized relative entropy `sanovRate (D.discMeasure m μ) σ`. -/
@[simp]
theorem sanovRate_discRecoveryMeasure {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ)
    (σ : ProbabilityMeasure M) (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) :
    sanovRate μ (discRecoveryMeasure D m σ hfin) = sanovRate (D.discMeasure m μ) σ := by
  calc sanovRate μ (discRecoveryMeasure D m σ hfin)
      = klDiv (partitionRecoveryMeasure (D.cell m) (σ : Measure M) (μ : Measure M))
          (μ : Measure M) := by rw [sanovRate_def, discRecoveryMeasure_def]
    _ = klDiv ((σ : Measure M).trim (D.filtration.le m))
          ((μ : Measure M).trim (D.filtration.le m)) :=
        klDiv_partitionRecoveryMeasure_eq_trim (D.cell m) (D.measurableSet_cell m)
          (D.pairwise_disjoint_cell m) (D.iUnion_cell m) (D.filtration.le m)
          (σ : Measure M) (μ : Measure M) (cell_ac_of_sanovRate_discMeasure_ne_top D m hfin)
    _ = sanovRate (D.discMeasure m μ) (D.discMeasure m σ) :=
        (sanovRate_discMeasure_eq_klDiv_trim D m σ).symm
    _ = sanovRate (D.discMeasure m μ) σ := by
        rw [discMeasure_eq_self_of_sanovRate_ne_top D m hfin]

/-- Quantitative bounded-Lipschitz distance bound for `discRecoveryMeasure D m σ hfin` on a
second-countable Borel metric space: if `(sanovRate (D.discMeasure m μ) σ : EReal) ≤ (α : EReal)`
and `σ ∈ boundedLipClosedBall υ (1 / √(m + 1))`, then
`boundedLipDist (discRecoveryMeasure D m σ hfin) υ ≤ (3 + 2 * α) / (m + 1) + 1 / √(m + 1)`. -/
theorem boundedLipDist_discRecoveryMeasure_le {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (m : ℕ)
    {υ σ : ProbabilityMeasure M} (hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤) {α : ℝ}
    (hα : (sanovRate (D.discMeasure m μ) σ : EReal) ≤ (α : EReal))
    (hσ : σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ))) :
    boundedLipDist (discRecoveryMeasure D m σ hfin : Measure M) (υ : Measure M) ≤
      (3 + 2 * α) / (m + 1 : ℝ) + 1 / Real.sqrt (m + 1 : ℝ) := by
  let ρ : ProbabilityMeasure M := discRecoveryMeasure D m σ hfin
  have hρ_α : (sanovRate μ ρ : EReal) ≤ (α : EReal) := by
    simpa only [ρ, sanovRate_discRecoveryMeasure] using hα
  have hρ_disc : boundedLipDist (ρ : Measure M) (σ : Measure M) ≤ (3 + 2 * α) / (m + 1 : ℝ) := by
    have h1 := boundedLipDist_discMeasure_le_div_of_sanovRate_le D ρ m hρ_α
    rwa [boundedLipDist_comm, show D.discMeasure m ρ = σ from
      discMeasure_discRecoveryMeasure D m σ hfin] at h1
  have hσ_υ : boundedLipDist (σ : Measure M) (υ : Measure M) ≤ 1 / Real.sqrt (m + 1 : ℝ) :=
    mem_boundedLipClosedBall_iff.mp hσ
  exact (boundedLipDist_triangle (ρ : Measure M) (σ : Measure M) (υ : Measure M)).trans
    (add_le_add hρ_disc hσ_υ)

end PartitionRecovery

/-! ### 2. Open-Ball Entropy Recovery Lemma -/

section RecoveryLemma

variable {M : Type*} [MetricSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- If the `liminf` as `m → ∞` of the closed-ball discretized entropy infima around `υ` at radius
`1 / √(m + 1)` is strictly less than `ENNReal.ofReal α`, then every open bounded-Lipschitz ball
`boundedLipBall υ ε` (`ε > 0`) contains a probability measure `ρ` satisfying
`sanovRate μ ρ ≤ ENNReal.ofReal α`. -/
theorem exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {υ : ProbabilityMeasure M} {α : ℝ}
    (hlim : liminf (fun m : ℕ ↦
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ) atTop < ENNReal.ofReal α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ boundedLipBall υ ε, sanovRate μ ρ ≤ ENNReal.ofReal α := by
  have hα_pos : 0 < α := ENNReal.ofReal_pos.mp (bot_le.trans_lt hlim)
  let f : ℕ → ℝ≥0∞ := fun m ↦
    ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)), sanovRate (D.discMeasure m μ) σ
  have hfreq : ∃ᶠ m in atTop, f m < ENNReal.ofReal α := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hge : ENNReal.ofReal α ≤ liminf f atTop :=
      le_liminf_of_le (by isBoundedDefault) (hnot.mono fun _ hm ↦ not_lt.mp hm)
    exact (hlim.trans_le hge).false
  have h_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_first : Tendsto (fun m : ℕ ↦ (3 + 2 * α) / (m + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using h_inv.const_mul (3 + 2 * α)
  have h_second : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (m + 1 : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (1 / ((m : ℝ) + 1))) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h_inv
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun m ↦ ?_
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h_sum : Tendsto
      (fun m : ℕ ↦ (3 + 2 * α) / (m + 1 : ℝ) + 1 / Real.sqrt (m + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using h_first.add h_second
  have hev : ∀ᶠ m : ℕ in atTop, (3 + 2 * α) / (m + 1 : ℝ) + 1 / Real.sqrt (m + 1 : ℝ) < ε :=
    h_sum.eventually (gt_mem_nhds hε)
  obtain ⟨m, hm_inf, hm_dist⟩ := (hfreq.and_eventually hev).exists
  obtain ⟨σ, hσ_ball, hσ_lt⟩ : ∃ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
      sanovRate (D.discMeasure m μ) σ < ENNReal.ofReal α := by
    simpa only [f, iInf_lt_iff, exists_prop] using hm_inf
  have hfin : sanovRate (D.discMeasure m μ) σ ≠ ⊤ := (hσ_lt.trans ENNReal.ofReal_lt_top).ne
  have hα_ereal : (sanovRate (D.discMeasure m μ) σ : EReal) ≤ (α : EReal) := by
    rw [← EReal.coe_ennreal_toReal hfin, EReal.coe_le_coe_iff]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hσ_lt.le).trans_eq
      (ENNReal.toReal_ofReal hα_pos.le)
  refine ⟨discRecoveryMeasure D m σ hfin, ?_, ?_⟩
  · rw [mem_boundedLipBall_iff]
    exact (boundedLipDist_discRecoveryMeasure_le D m hfin hα_ereal hσ_ball).trans_lt hm_dist
  · rw [sanovRate_discRecoveryMeasure]
    exact hσ_lt.le

/-- Tail-supremum corollary of `exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt`: if
`(⨆ m ≥ m₀, ⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), sanovRate (D.discMeasure m μ) σ) <
ENNReal.ofReal α`, then every open ball `boundedLipBall υ ε` (`ε > 0`) contains `ρ` with
`sanovRate μ ρ ≤ ENNReal.ofReal α`. -/
theorem exists_mem_boundedLipBall_sanovRate_le_of_iSup_lt {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {υ : ProbabilityMeasure M} {m₀ : ℕ} {α : ℝ}
    (hsup : (⨆ (m : ℕ) (_ : m₀ ≤ m),
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ) < ENNReal.ofReal α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ boundedLipBall υ ε, sanovRate μ ρ ≤ ENNReal.ofReal α := by
  refine exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt D (lt_of_le_of_lt ?_ hsup) hε
  exact liminf_le_of_frequently_le'
    ((eventually_ge_atTop m₀).mono fun m hm ↦
      le_iSup₂ (f := fun (k : ℕ) (_ : m₀ ≤ k) ↦
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (k + 1 : ℝ)),
          sanovRate (D.discMeasure k μ) σ) m hm).frequently

end RecoveryLemma

/-! ### 3. Asymptotic and Thresholded Infimum-Over-Balls Entropy Approximation -/

section SupInfApprox

private lemma tendsto_probabilityMeasure_of_tendsto_boundedLipDist {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {ρ : ℕ → ProbabilityMeasure M} {υ : ProbabilityMeasure M}
    (hbl : Tendsto (fun n : ℕ ↦ boundedLipDist (ρ n : Measure M) (υ : Measure M)) atTop (𝓝 0)) :
    Tendsto ρ atTop (𝓝 υ) := by
  refine MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  obtain ⟨x₀⟩ := υ.nonempty
  let r : ℝ := |f x₀| + max C 0
  have hf_mem : f ∈ Metric.lipschitzBoundedBySet M (L : ℝ) r := by
    rw [Metric.mem_lipschitzBoundedBySet_iff]
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hdx : |f x - f x₀| ≤ C := by simpa only [Real.dist_eq] using hC x x₀
      have htri : |f x| ≤ |f x - f x₀| + |f x₀| := by
        simpa only [sub_add_cancel] using abs_add_le (f x - f x₀) (f x₀)
      linarith [le_max_left C 0]
    · simpa only [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hL x y
  have hzero : Tendsto (fun n : ℕ ↦ max (L : ℝ) r *
      boundedLipDist (ρ n : Measure M) (υ : Measure M)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hbl.const_mul (max (L : ℝ) r)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  rw [Real.norm_eq_abs]
  exact abs_integral_sub_le_of_mem_lipschitzBoundedBySet
    (μ := (ρ n : Measure M)) (ν := (υ : Measure M)) hf_mem

variable {M : Type*} [MetricSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Quantitative upper bound on the closed-ball discretized entropy infimum: whenever
`sanovRate μ υ ≠ ⊤` and `(3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ m + 1`, the discretized measure
`D.discMeasure m υ` lies in `boundedLipClosedBall υ (1 / √(m + 1))`, yielding
`⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), sanovRate (D.discMeasure m μ) σ ≤ sanovRate μ υ`. -/
theorem iInf_boundedLipClosedBall_sanovRate_le_of_le {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {υ : ProbabilityMeasure M} (hfin : sanovRate μ υ ≠ ⊤) {m : ℕ}
    (hm : (3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ (m + 1 : ℝ)) :
    (⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
        sanovRate (D.discMeasure m μ) σ) ≤ sanovRate μ υ := by
  let c : ℝ := 3 + 2 * (sanovRate μ υ).toReal
  have hc_nonneg : 0 ≤ c := by positivity
  have hx_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hc_le : c ≤ Real.sqrt (m + 1 : ℝ) := by
    rw [← Real.sqrt_sq hc_nonneg]
    exact Real.sqrt_le_sqrt hm
  have hdiv_le : c / (m + 1 : ℝ) ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
    calc c / (m + 1 : ℝ)
        ≤ Real.sqrt (m + 1 : ℝ) / (Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) := by
          rw [Real.mul_self_sqrt hx_pos.le]
          exact div_le_div_of_nonneg_right hc_le hx_pos.le
      _ = 1 / Real.sqrt (m + 1 : ℝ) := by
          rw [div_mul_eq_div_div, div_self hsqrt_pos.ne']
  have hmem : D.discMeasure m υ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)) :=
    mem_boundedLipClosedBall_iff.mpr
      ((boundedLipDist_discMeasure_le_div_of_ne_top D υ hfin m).trans hdiv_le)
  exact (iInf₂_le (D.discMeasure m υ) hmem).trans (sanovRate_discMeasure_le D υ m)

/-- Asymptotic `limsup` upper bound for the closed-ball discretized entropy infima:
`limsup_{m → ∞} ⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), sanovRate (D.discMeasure m μ) σ ≤
sanovRate μ υ`. -/
theorem limsup_iInf_boundedLipClosedBall_sanovRate_le {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) :
    limsup (fun m : ℕ ↦
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ) atTop ≤ sanovRate μ υ := by
  by_cases hfin : sanovRate μ υ = ⊤
  · rw [hfin]
    exact le_top
  · let N : ℕ := ⌈(3 + 2 * (sanovRate μ υ).toReal) ^ 2⌉₊
    refine limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop N).mono fun m hm ↦ ?_)
    have hm_real : (3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ (m + 1 : ℝ) := by
      calc (3 + 2 * (sanovRate μ υ).toReal) ^ 2
          ≤ (N : ℝ) := Nat.le_ceil _
        _ ≤ (m : ℝ) := Nat.cast_le.mpr hm
        _ ≤ (m + 1 : ℝ) := by linarith
    exact iInf_boundedLipClosedBall_sanovRate_le_of_le D hfin hm_real

/-- Asymptotic `liminf` lower bound for the closed-ball discretized entropy infima:
`sanovRate μ υ ≤ liminf_{m → ∞} ⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)),
sanovRate (D.discMeasure m μ) σ`. -/
theorem le_liminf_iInf_boundedLipClosedBall_sanovRate {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) :
    sanovRate μ υ ≤ liminf (fun m : ℕ ↦
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hLlt ↦ ?_
  set L : ℝ≥0∞ := liminf (fun m : ℕ ↦
      ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
        sanovRate (D.discMeasure m μ) σ) atTop
  let α : ℝ := L.toReal + (δ : ℝ)
  have hα_eq : ENNReal.ofReal α = L + δ := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg, ENNReal.ofReal_toReal hLlt.ne,
      ENNReal.ofReal_coe_nnreal]
  have hL_lt_α : L < ENNReal.ofReal α := by
    rw [hα_eq]
    exact ENNReal.lt_add_right hLlt.ne (ENNReal.coe_ne_zero.mpr hδ.ne')
  have hex : ∀ n : ℕ, ∃ ρ ∈ boundedLipBall υ (1 / (n + 1 : ℝ)),
      sanovRate μ ρ ≤ ENNReal.ofReal α := fun n ↦
    exists_mem_boundedLipBall_sanovRate_le_of_liminf_lt D hL_lt_α (by positivity)
  choose ρ hρ_ball hρ_rate using hex
  have hbl_tend : Tendsto (fun n : ℕ ↦ boundedLipDist (ρ n : Measure M) (υ : Measure M))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ boundedLipDist_nonneg _ _)
      (fun n ↦ (mem_boundedLipBall_iff.mp (hρ_ball n)).le)
  have hρ_tend : Tendsto ρ atTop (𝓝 υ) :=
    tendsto_probabilityMeasure_of_tendsto_boundedLipDist hbl_tend
  have hlsc : LowerSemicontinuous (sanovRate μ) := by
    rw [show sanovRate μ = fun ν : ProbabilityMeasure M ↦ klDiv (ν : Measure M) (μ : Measure M)
      from funext fun ν ↦ sanovRate_def μ ν]
    exact TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk continuous_const)
  rw [← hα_eq]
  exact (hlsc.isClosed_preimage (ENNReal.ofReal α)).mem_of_tendsto hρ_tend
    (Eventually.of_forall hρ_rate)

/-- Unconditional convergence of the closed-ball discretized entropy infima as `m → ∞` on any
second-countable Borel metric space:
`⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), sanovRate (D.discMeasure m μ) σ → sanovRate μ υ`. -/
theorem tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) :
    Tendsto (fun m : ℕ ↦
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ) atTop (𝓝 (sanovRate μ υ)) :=
  tendsto_of_le_liminf_of_limsup_le
    (le_liminf_iInf_boundedLipClosedBall_sanovRate D υ)
    (limsup_iInf_boundedLipClosedBall_sanovRate_le D υ)

/-- Repaired tail-supremum identity for closed-ball discretized entropy infima: for any `m₀ : ℕ`
satisfying `sanovRate μ υ ≠ ⊤ → (3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ m₀ + 1`,
`(⨆ m ≥ m₀, ⨅ σ ∈ boundedLipClosedBall υ (1 / √(m + 1)), sanovRate (D.discMeasure m μ) σ) =
sanovRate μ υ`. -/
theorem iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) (m₀ : ℕ)
    (hm₀ : sanovRate μ υ ≠ ⊤ → (3 + 2 * (sanovRate μ υ).toReal) ^ 2 ≤ (m₀ + 1 : ℝ)) :
    (⨆ (m : ℕ) (_ : m₀ ≤ m),
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (D.discMeasure m μ) σ) = sanovRate μ υ := by
  refine le_antisymm ?_ ?_
  · by_cases hfin : sanovRate μ υ = ⊤
    · rw [hfin]
      exact le_top
    · refine iSup₂_le fun m hm ↦ iInf_boundedLipClosedBall_sanovRate_le_of_le D hfin ?_
      exact (hm₀ hfin).trans (by gcongr)
  · exact (le_liminf_iInf_boundedLipClosedBall_sanovRate D υ).trans
      (liminf_le_of_frequently_le'
        ((eventually_ge_atTop m₀).mono fun m hm ↦
          le_iSup₂ (f := fun (k : ℕ) (_ : m₀ ≤ k) ↦
            ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (k + 1 : ℝ)),
              sanovRate (D.discMeasure k μ) σ) m hm).frequently)

/-- Existence of a threshold `m₀ : ℕ` above which every tail supremum `⨆ m ≥ m₁` (`m₁ ≥ m₀`) of
the closed-ball discretized entropy infima equals `sanovRate μ υ`. -/
theorem exists_nat_iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀,
      (⨆ (m : ℕ) (_ : m₁ ≤ m),
          ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
            sanovRate (D.discMeasure m μ) σ) = sanovRate μ υ := by
  by_cases hfin : sanovRate μ υ = ⊤
  · refine ⟨0, fun m₁ _ ↦ ?_⟩
    exact iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq D υ m₁ fun h ↦ (h hfin).elim
  · refine ⟨⌈(3 + 2 * (sanovRate μ υ).toReal) ^ 2⌉₊, fun m₁ hm₁ ↦ ?_⟩
    refine iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq D υ m₁ fun _ ↦ ?_
    calc (3 + 2 * (sanovRate μ υ).toReal) ^ 2
        ≤ (⌈(3 + 2 * (sanovRate μ υ).toReal) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (m₁ : ℝ) := Nat.cast_le.mpr hm₁
      _ ≤ (m₁ + 1 : ℝ) := by linarith

end SupInfApprox

/-! ### 4. Non-Vacuity Witnesses on `(ℝ, gaussianDiscretization)` -/

section Witnesses

/-- Concrete Gaussian non-vacuity witness on `(ℝ, gaussianDiscretization)`: for
`μ₀ := (gaussianReal 0 1).toProbabilityMeasure` and `υ := (gaussianReal 1 1).toProbabilityMeasure`,
the closed-ball discretized entropy infima converge to `ENNReal.ofReal (1 / 2)` as `m → ∞`, and the
tail supremum over `15 ≤ m` equals `ENNReal.ofReal (1 / 2)` (matching the threshold
`(3 + 2 * (1 / 2)) ^ 2 = 16 = 15 + 1`). -/
theorem gaussianDiscretization_tendsto_iInf_sanovRate :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let υ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    Tendsto (fun m : ℕ ↦
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (gaussianDiscretization.discMeasure m μ₀) σ)
      atTop (𝓝 (ENNReal.ofReal (1 / 2))) ∧
      (⨆ (m : ℕ) (_ : 15 ≤ m),
        ⨅ σ ∈ boundedLipClosedBall υ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (gaussianDiscretization.discMeasure m μ₀) σ) =
        ENNReal.ofReal (1 / 2) := by
  intro μ₀ υ
  obtain ⟨_, _, heq_rate, htoReal, _, hval, _⟩ := relEntropyVar_gaussianReal_one_zero
  have hrate : sanovRate μ₀ υ = ENNReal.ofReal (1 / 2) := heq_rate.symm.trans hval
  refine ⟨?_, ?_⟩
  · rw [← hrate]
    exact tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure gaussianDiscretization υ
  · rw [← hrate]
    refine iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq gaussianDiscretization υ 15 fun _ ↦ ?_
    rw [htoReal]
    norm_num

/-- Singular Dirac witness on `(ℝ, gaussianDiscretization)`: for
`δ₀ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure`, the closed-ball discretized entropy infima
diverge to `⊤` as `m → ∞`, and the tail supremum over `m₀ ≤ m` equals `⊤` for every `m₀ : ℕ`. -/
theorem gaussianDiscretization_iInf_dirac_eq_top :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    Tendsto (fun m : ℕ ↦
        ⨅ σ ∈ boundedLipClosedBall δ₀ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (gaussianDiscretization.discMeasure m μ₀) σ)
      atTop (𝓝 ⊤) ∧
      ∀ m₀ : ℕ, (⨆ (m : ℕ) (_ : m₀ ≤ m),
        ⨅ σ ∈ boundedLipClosedBall δ₀ (1 / Real.sqrt (m + 1 : ℝ)),
          sanovRate (gaussianDiscretization.discMeasure m μ₀) σ) = ⊤ := by
  intro μ₀ δ₀
  have htop : sanovRate μ₀ δ₀ = ⊤ := by
    rw [← relEntropyVar_eq_sanovRate]
    exact relEntropyVar_dirac_gaussianReal_eq_top
  refine ⟨?_, fun m₀ ↦ ?_⟩
  · rw [← htop]
    exact tendsto_iInf_boundedLipClosedBall_sanovRate_discMeasure gaussianDiscretization δ₀
  · rw [← htop]
    exact iSup_ge_iInf_boundedLipClosedBall_sanovRate_eq gaussianDiscretization δ₀ m₀
      fun h ↦ (h htop).elim

end Witnesses

end Papers.arxiv_2112_04280
