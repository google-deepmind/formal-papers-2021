module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pakman, Amin Nejatbakhsh, Dar Gilboa,
   Abdullah Makkeh, Luca Mazzucato, Michael Wibral, Elad Schneidman, "Estimating the Unique
   Information of Continuous Variables", arXiv:2102.00218 (v5),
   https://arxiv.org/abs/2102.00218. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.CondIndepProduct

import Mathlib.MeasureTheory.Integral.Prod

/-!
# BROJA Unique Information and Partial Information Decomposition

This module formalizes the BROJA partial information decomposition (PID) on triple product
measurable spaces `Y × X₁ × X₂` (following the paper's target-first convention `Y` followed by
sources `(X₁, X₂)`), together with its bivariate-marginal optimization space, consistency
equations, source-swap symmetries, non-negativity, marginal-vs-joint separation witnesses,
transfer entropy decomposition, and Euclidean probability-density specialization, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_00218.swapSourcesEquiv`, `Papers.arxiv_2102_00218.brojaFamily`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoTwo`: measurable source swap, marginal-preserving
  BROJA optimization family, and unique informations `U₁ = U(Y : X₁ \ X₂)` and
  `U₂ = U(Y : X₂ \ X₁)`.
* `Papers.arxiv_2102_00218.mutualInfo_fst_add_brojaUniqueInfoTwo_eq`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne_le_mutualInfo_fst`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoTwo_le_mutualInfo_snd`: coupling consistency and upper
  bounds via conditional-independence couplings `X₁ ⊥ X₂ | Y`.
* `Papers.arxiv_2102_00218.brojaRedundantInfo`,
  `Papers.arxiv_2102_00218.brojaSynergisticInfo`, `Papers.arxiv_2102_00218.brojaCoInfo`,
  `Papers.arxiv_2102_00218.pid_consistency_joint`,
  `Papers.arxiv_2102_00218.pid_consistency_fst`,
  `Papers.arxiv_2102_00218.pid_consistency_snd`, `Papers.arxiv_2102_00218.pid_coInfo_eq_sub`:
  redundant information `R`, synergy `S`, co-information `Δ`, consistency identities, source-swap
  symmetries, and non-negativity.
* `Papers.arxiv_2102_00218.brojaRedundantInfo_eq_of_marginals_eq`,
  `Papers.arxiv_2102_00218.exists_same_marginals_eq_unique_redundant_synergy_ne`: bivariate
  marginal invariance of `(U₁, U₂, R)` and explicit `Bool × Bool × Bool` parity vs independent
  witness separating `S`.
* `Papers.arxiv_2102_00218.transferEntropy_eq_unique_add_synergy`,
  `Papers.arxiv_2102_00218.mutualInfo_past_eq_unique_add_redundancy`: transfer entropy and
  past-information decompositions.
* `Papers.arxiv_2102_00218.IsJointDensity₃`, `Papers.arxiv_2102_00218.isJointDensity₃_def`,
  `Papers.arxiv_2102_00218.brojaDensityFamily`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOneDensity`,
  `Papers.arxiv_2102_00218.condIndepMutualInfo_withDensity_eq_integral`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne_withDensity_le_density`:
  Euclidean density-level BROJA optimization family and integral representation.

## Source correspondence

* `arXiv:2102.00218v5`, `unique_info_camera_ready.tex`:
  * ``–``, ``:
    `pid_consistency_joint`, `pid_consistency_fst`, `pid_consistency_snd`, `brojaCoInfo`,
    `pid_coInfo_eq_sub`.
  * ``, ``, ``, ``:
    `brojaFamily`, `brojaUniqueInfoOne`, `brojaUniqueInfoTwo`, `IsJointDensity₃`,
    `brojaDensityFamily`, `brojaUniqueInfoOneDensity`,
    `condIndepMutualInfo_withDensity_eq_integral`, `brojaUniqueInfoOne_withDensity_le_density`,
    and marginal-invariance results.
  * Appendix (`unique_info_camera_ready.tex`, lines 1413–1424) and `results.tex` (line 7):
    `transferEntropy_eq_unique_add_synergy`, `mutualInfo_past_eq_unique_add_redundancy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00218

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section SwapAndFamily

/-- Measurable equivalence swapping the two source coordinates `(y, x₁, x₂) ↦ (y, x₂, x₁)` on
triple product spaces `Y × X₁ × X₂`. -/
def swapSourcesEquiv (Y X₁ X₂ : Type*) [MeasurableSpace Y] [MeasurableSpace X₁]
    [MeasurableSpace X₂] : (Y × X₁ × X₂) ≃ᵐ (Y × X₂ × X₁) :=
  (MeasurableEquiv.refl Y).prodCongr MeasurableEquiv.prodComm

variable {Y X₁ X₂ : Type*} [MeasurableSpace Y] [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Application formula for `swapSourcesEquiv`. -/
@[simp, grind =]
theorem swapSourcesEquiv_apply (p : Y × X₁ × X₂) :
    swapSourcesEquiv Y X₁ X₂ p = (p.1, p.2.2, p.2.1) :=
  (rfl)

/-- Inverse application formula for `swapSourcesEquiv`. -/
@[simp, grind =]
theorem swapSourcesEquiv_symm_apply (p : Y × X₂ × X₁) :
    (swapSourcesEquiv Y X₁ X₂).symm p = (p.1, p.2.2, p.2.1) :=
  (rfl)

/-- Symmetry of `swapSourcesEquiv`: its inverse is `swapSourcesEquiv Y X₂ X₁`. -/
theorem swapSourcesEquiv_symm :
    (swapSourcesEquiv Y X₁ X₂).symm = swapSourcesEquiv Y X₂ X₁ := by
  ext ⟨y, x₂, x₁⟩ <;> rfl

private lemma klDiv_map_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Joint mutual information `I(Y : (X₁, X₂))` is invariant under swapping the two sources. -/
theorem mutualInfo_map_swapSourcesEquiv (μ : Measure (Y × X₁ × X₂)) [IsFiniteMeasure μ] :
    mutualInfo (μ.map (swapSourcesEquiv Y X₁ X₂)) = mutualInfo μ := by
  let e : (Y × X₁ × X₂) ≃ᵐ (Y × X₂ × X₁) := swapSourcesEquiv Y X₁ X₂
  have hfst : (μ.map e).fst = μ.fst := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst e.measurable]; rfl
  have hsnd : (μ.map e).snd = μ.snd.map Prod.swap := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd e.measurable,
      Measure.map_map measurable_swap measurable_snd]; rfl
  have hprod : (μ.fst.prod μ.snd).map e = (μ.map e).fst.prod (μ.map e).snd := by
    rw [hfst, hsnd]
    change (μ.fst.prod μ.snd).map (Prod.map id Prod.swap) = μ.fst.prod (μ.snd.map Prod.swap)
    rw [← Measure.map_prod_map μ.fst μ.snd measurable_id measurable_swap, Measure.map_id]
  rw [mutualInfo_def, mutualInfo_def, ← hprod]
  exact klDiv_map_measurableEquiv μ (μ.fst.prod μ.snd) e

/-- The `(Y, X₁)` mutual information is bounded above by `I(Y : (X₁, X₂))`. -/
theorem mutualInfo_fst_le_mutualInfo (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≤ mutualInfo μ :=
  mutualInfo_map_prodMap_le μ measurable_id measurable_fst

/-- The `(Y, X₂)` mutual information is bounded above by `I(Y : (X₁, X₂))`. -/
theorem mutualInfo_snd_le_mutualInfo (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≤ mutualInfo μ :=
  mutualInfo_map_prodMap_le μ measurable_id measurable_snd

/-- The BROJA optimization family `Q` of joint probability measures on `Y × X₁ × X₂` sharing the
same `(Y, X₁)` and `(Y, X₂)` bivariate marginals as `μ`. -/
def brojaFamily (μ : Measure (Y × X₁ × X₂)) : Set (Measure (Y × X₁ × X₂)) :=
  {q | IsProbabilityMeasure q ∧
    q.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, p.2.1)) ∧
    q.map (fun p ↦ (p.1, p.2.2)) = μ.map (fun p ↦ (p.1, p.2.2))}

/-- Definitional unfolding of `brojaFamily`. -/
theorem brojaFamily_def (μ : Measure (Y × X₁ × X₂)) :
    brojaFamily μ =
      {q | IsProbabilityMeasure q ∧
        q.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, p.2.1)) ∧
        q.map (fun p ↦ (p.1, p.2.2)) = μ.map (fun p ↦ (p.1, p.2.2))} :=
  (rfl)

/-- Membership characterization for `brojaFamily`. -/
@[simp, grind =]
theorem mem_brojaFamily_iff {μ q : Measure (Y × X₁ × X₂)} :
    q ∈ brojaFamily μ ↔
      IsProbabilityMeasure q ∧
      q.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, p.2.1)) ∧
      q.map (fun p ↦ (p.1, p.2.2)) = μ.map (fun p ↦ (p.1, p.2.2)) :=
  Iff.rfl

/-- Every measure in `brojaFamily μ` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_brojaFamily {μ q : Measure (Y × X₁ × X₂)}
    (hq : q ∈ brojaFamily μ) : IsProbabilityMeasure q :=
  hq.1

/-- Any probability measure `μ` belongs to its own BROJA family `brojaFamily μ`. -/
theorem self_mem_brojaFamily (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    μ ∈ brojaFamily μ :=
  ⟨inferInstance, rfl, rfl⟩

/-- Two joint measures with identical `(Y, X₁)` and `(Y, X₂)` marginals have identical BROJA
families. -/
theorem brojaFamily_eq_of_marginals_eq {μ ν : Measure (Y × X₁ × X₂)}
    (h₁ : μ.map (fun p ↦ (p.1, p.2.1)) = ν.map (fun p ↦ (p.1, p.2.1)))
    (h₂ : μ.map (fun p ↦ (p.1, p.2.2)) = ν.map (fun p ↦ (p.1, p.2.2))) :
    brojaFamily μ = brojaFamily ν := by
  ext q
  simp only [mem_brojaFamily_iff, h₁, h₂]

/-- Swapping sources maps the `(Y, X₁)` marginal of the pushed-forward measure to the `(Y, X₂)`
marginal of the original measure. -/
theorem map_swapSourcesEquiv_fst (ν : Measure (Y × X₁ × X₂)) :
    (ν.map (swapSourcesEquiv Y X₁ X₂)).map (fun p ↦ (p.1, p.2.1)) =
      ν.map (fun p ↦ (p.1, p.2.2)) := by
  rw [Measure.map_map (by fun_prop) (swapSourcesEquiv Y X₁ X₂).measurable]; rfl

/-- Swapping sources maps the `(Y, X₂)` marginal of the pushed-forward measure to the `(Y, X₁)`
marginal of the original measure. -/
theorem map_swapSourcesEquiv_snd (ν : Measure (Y × X₁ × X₂)) :
    (ν.map (swapSourcesEquiv Y X₁ X₂)).map (fun p ↦ (p.1, p.2.2)) =
      ν.map (fun p ↦ (p.1, p.2.1)) := by
  rw [Measure.map_map (by fun_prop) (swapSourcesEquiv Y X₁ X₂).measurable]; rfl

/-- Pushing forward along `swapSourcesEquiv` preserves membership in `brojaFamily`. -/
theorem map_swapSourcesEquiv_mem_brojaFamily_iff {μ q : Measure (Y × X₁ × X₂)} :
    q.map (swapSourcesEquiv Y X₁ X₂) ∈ brojaFamily (μ.map (swapSourcesEquiv Y X₁ X₂)) ↔
      q ∈ brojaFamily μ := by
  have hprob :
      IsProbabilityMeasure (q.map (swapSourcesEquiv Y X₁ X₂)) ↔ IsProbabilityMeasure q :=
    Measure.isProbabilityMeasure_map_iff (swapSourcesEquiv Y X₁ X₂).measurable.aemeasurable
  simp only [mem_brojaFamily_iff, hprob, map_swapSourcesEquiv_fst, map_swapSourcesEquiv_snd]
  tauto

end SwapAndFamily

section UniqueInfo

variable {Y X₁ X₂ : Type*} [MeasurableSpace Y] [MeasurableSpace X₁] [MeasurableSpace X₂]

section One

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₁] [Nonempty X₁]

/-- BROJA unique information `U(Y : X₁ \ X₂)` of source `X₁` about target `Y` relative to `X₂`,
defined as `⨅ q ∈ brojaFamily μ, I_q(Y : X₁ | X₂)`. -/
noncomputable def brojaUniqueInfoOne (μ : Measure (Y × X₁ × X₂)) : ℝ≥0∞ :=
  ⨅ q : {q : Measure (Y × X₁ × X₂) // q ∈ brojaFamily μ},
    let _ : IsProbabilityMeasure q.1 := isProbabilityMeasure_of_mem_brojaFamily q.2
    condIndepMutualInfo q.1

/-- Definitional unfolding of `brojaUniqueInfoOne`. -/
theorem brojaUniqueInfoOne_def (μ : Measure (Y × X₁ × X₂)) :
    brojaUniqueInfoOne μ =
      ⨅ q : {q : Measure (Y × X₁ × X₂) // q ∈ brojaFamily μ},
        let _ : IsProbabilityMeasure q.1 := isProbabilityMeasure_of_mem_brojaFamily q.2
        condIndepMutualInfo q.1 :=
  (rfl)

/-- Upper bound on `brojaUniqueInfoOne μ` from any member `q ∈ brojaFamily μ`. -/
theorem brojaUniqueInfoOne_le {μ q : Measure (Y × X₁ × X₂)}
    (hq : q ∈ brojaFamily μ) [IsFiniteMeasure q] :
    brojaUniqueInfoOne μ ≤ condIndepMutualInfo q := by
  rw [brojaUniqueInfoOne_def]
  exact iInf_le (fun r : {r : Measure (Y × X₁ × X₂) // r ∈ brojaFamily μ} ↦
    let _ : IsProbabilityMeasure r.1 := isProbabilityMeasure_of_mem_brojaFamily r.2
    condIndepMutualInfo r.1) ⟨q, hq⟩

/-- Lower bound characterization for `brojaUniqueInfoOne μ`. -/
theorem le_brojaUniqueInfoOne {μ : Measure (Y × X₁ × X₂)} {a : ℝ≥0∞}
    (h : ∀ q (hq : q ∈ brojaFamily μ),
      let _ : IsProbabilityMeasure q := isProbabilityMeasure_of_mem_brojaFamily hq
      a ≤ condIndepMutualInfo q) :
    a ≤ brojaUniqueInfoOne μ := by
  rw [brojaUniqueInfoOne_def]
  exact le_iInf fun q ↦ h q.1 q.2

/-- For a probability measure `μ`, `U(Y : X₁ \ X₂) ≤ I_μ(Y : X₁ | X₂)`. -/
theorem brojaUniqueInfoOne_le_self (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    brojaUniqueInfoOne μ ≤ condIndepMutualInfo μ :=
  brojaUniqueInfoOne_le (self_mem_brojaFamily μ)

/-- `brojaUniqueInfoOne` depends only on the `(Y, X₁)` and `(Y, X₂)` bivariate marginals. -/
theorem brojaUniqueInfoOne_eq_of_marginals_eq {μ ν : Measure (Y × X₁ × X₂)}
    (h₁ : μ.map (fun p ↦ (p.1, p.2.1)) = ν.map (fun p ↦ (p.1, p.2.1)))
    (h₂ : μ.map (fun p ↦ (p.1, p.2.2)) = ν.map (fun p ↦ (p.1, p.2.2))) :
    brojaUniqueInfoOne μ = brojaUniqueInfoOne ν := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_brojaUniqueInfoOne fun q hq ↦ ?_
    have _ : IsProbabilityMeasure q := isProbabilityMeasure_of_mem_brojaFamily hq
    first
    | (rw [← brojaFamily_eq_of_marginals_eq h₁ h₂] at hq; exact brojaUniqueInfoOne_le hq)
    | (rw [brojaFamily_eq_of_marginals_eq h₁ h₂] at hq; exact brojaUniqueInfoOne_le hq)

end One

section Two

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₂] [Nonempty X₂]

/-- BROJA unique information `U(Y : X₂ \ X₁)` of source `X₂` about target `Y` relative to `X₁`,
defined as `⨅ q ∈ brojaFamily μ, I_q(Y : X₂ | X₁)`. -/
noncomputable def brojaUniqueInfoTwo (μ : Measure (Y × X₁ × X₂)) : ℝ≥0∞ :=
  ⨅ q : {q : Measure (Y × X₁ × X₂) // q ∈ brojaFamily μ},
    let _ : IsProbabilityMeasure q.1 := isProbabilityMeasure_of_mem_brojaFamily q.2
    condIndepMutualInfo (q.1.map (swapSourcesEquiv Y X₁ X₂))

/-- Definitional unfolding of `brojaUniqueInfoTwo`. -/
theorem brojaUniqueInfoTwo_def (μ : Measure (Y × X₁ × X₂)) :
    brojaUniqueInfoTwo μ =
      ⨅ q : {q : Measure (Y × X₁ × X₂) // q ∈ brojaFamily μ},
        let _ : IsProbabilityMeasure q.1 := isProbabilityMeasure_of_mem_brojaFamily q.2
        condIndepMutualInfo (q.1.map (swapSourcesEquiv Y X₁ X₂)) :=
  (rfl)

/-- Upper bound on `brojaUniqueInfoTwo μ` from any member `q ∈ brojaFamily μ`. -/
theorem brojaUniqueInfoTwo_le {μ q : Measure (Y × X₁ × X₂)}
    (hq : q ∈ brojaFamily μ) [IsFiniteMeasure q] :
    brojaUniqueInfoTwo μ ≤ condIndepMutualInfo (q.map (swapSourcesEquiv Y X₁ X₂)) := by
  rw [brojaUniqueInfoTwo_def]
  exact iInf_le (fun r : {r : Measure (Y × X₁ × X₂) // r ∈ brojaFamily μ} ↦
    let _ : IsProbabilityMeasure r.1 := isProbabilityMeasure_of_mem_brojaFamily r.2
    condIndepMutualInfo (r.1.map (swapSourcesEquiv Y X₁ X₂))) ⟨q, hq⟩

/-- Lower bound characterization for `brojaUniqueInfoTwo μ`. -/
theorem le_brojaUniqueInfoTwo {μ : Measure (Y × X₁ × X₂)} {a : ℝ≥0∞}
    (h : ∀ q (hq : q ∈ brojaFamily μ),
      let _ : IsProbabilityMeasure q := isProbabilityMeasure_of_mem_brojaFamily hq
      a ≤ condIndepMutualInfo (q.map (swapSourcesEquiv Y X₁ X₂))) :
    a ≤ brojaUniqueInfoTwo μ := by
  rw [brojaUniqueInfoTwo_def]
  exact le_iInf fun q ↦ h q.1 q.2

/-- For a probability measure `μ`, `U(Y : X₂ \ X₁) ≤ I_μ(Y : X₂ | X₁)`. -/
theorem brojaUniqueInfoTwo_le_self (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    brojaUniqueInfoTwo μ ≤ condIndepMutualInfo (μ.map (swapSourcesEquiv Y X₁ X₂)) :=
  brojaUniqueInfoTwo_le (self_mem_brojaFamily μ)

/-- `brojaUniqueInfoTwo` depends only on the `(Y, X₁)` and `(Y, X₂)` bivariate marginals. -/
theorem brojaUniqueInfoTwo_eq_of_marginals_eq {μ ν : Measure (Y × X₁ × X₂)}
    (h₁ : μ.map (fun p ↦ (p.1, p.2.1)) = ν.map (fun p ↦ (p.1, p.2.1)))
    (h₂ : μ.map (fun p ↦ (p.1, p.2.2)) = ν.map (fun p ↦ (p.1, p.2.2))) :
    brojaUniqueInfoTwo μ = brojaUniqueInfoTwo ν := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_brojaUniqueInfoTwo fun q hq ↦ ?_
    have _ : IsProbabilityMeasure q := isProbabilityMeasure_of_mem_brojaFamily hq
    first
    | (rw [← brojaFamily_eq_of_marginals_eq h₁ h₂] at hq; exact brojaUniqueInfoTwo_le hq)
    | (rw [brojaFamily_eq_of_marginals_eq h₁ h₂] at hq; exact brojaUniqueInfoTwo_le hq)

/-- Swapping the two sources turns `brojaUniqueInfoTwo μ` into `brojaUniqueInfoOne` of the swapped
measure. -/
theorem brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv
    (μ : Measure (Y × X₁ × X₂)) :
    brojaUniqueInfoTwo μ = brojaUniqueInfoOne (μ.map (swapSourcesEquiv Y X₁ X₂)) := by
  refine le_antisymm ?_ ?_
  · refine le_brojaUniqueInfoOne fun q' hq' ↦ ?_
    have _ : IsProbabilityMeasure q' := isProbabilityMeasure_of_mem_brojaFamily hq'
    let q : Measure (Y × X₁ × X₂) := q'.map (swapSourcesEquiv Y X₂ X₁)
    have hq_map : q.map (swapSourcesEquiv Y X₁ X₂) = q' := by
      dsimp [q]; rw [← swapSourcesEquiv_symm]
      exact MeasurableEquiv.map_symm_map (swapSourcesEquiv Y X₂ X₁)
    have hq_mem : q ∈ brojaFamily μ := by
      rw [← map_swapSourcesEquiv_mem_brojaFamily_iff, hq_map]; exact hq'
    have _ : IsProbabilityMeasure q := isProbabilityMeasure_of_mem_brojaFamily hq_mem
    simpa [hq_map] using brojaUniqueInfoTwo_le hq_mem
  · refine le_brojaUniqueInfoTwo fun q hq ↦ ?_
    have _ : IsProbabilityMeasure q := isProbabilityMeasure_of_mem_brojaFamily hq
    exact brojaUniqueInfoOne_le (map_swapSourcesEquiv_mem_brojaFamily_iff.2 hq)

/-- Swapping the two sources turns `brojaUniqueInfoOne` of the swapped measure into
`brojaUniqueInfoTwo μ`. -/
theorem brojaUniqueInfoOne_map_swapSourcesEquiv (μ : Measure (Y × X₁ × X₂)) :
    brojaUniqueInfoOne (μ.map (swapSourcesEquiv Y X₁ X₂)) = brojaUniqueInfoTwo μ :=
  (brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv μ).symm

end Two

/-- Swapping the two sources turns `brojaUniqueInfoTwo` of the swapped measure into
`brojaUniqueInfoOne μ`. -/
theorem brojaUniqueInfoTwo_map_swapSourcesEquiv [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace X₁] [Nonempty X₁] (μ : Measure (Y × X₁ × X₂)) :
    brojaUniqueInfoTwo (μ.map (swapSourcesEquiv Y X₁ X₂)) = brojaUniqueInfoOne μ := by
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv,
    ← swapSourcesEquiv_symm, MeasurableEquiv.map_symm_map]

end UniqueInfo

section CouplingAndBounds

variable {Y X₁ X₂ : Type*} [MeasurableSpace Y] [MeasurableSpace X₁] [MeasurableSpace X₂]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₁] [Nonempty X₁]
  [StandardBorelSpace X₂] [Nonempty X₂]

/-- Fundamental `ℝ≥0∞` coupling identity for BROJA unique informations:
`I(Y : X₁) + U(Y : X₂ \ X₁) = I(Y : X₂) + U(Y : X₁ \ X₂)`. -/
theorem mutualInfo_fst_add_brojaUniqueInfoTwo_eq (μ : Measure (Y × X₁ × X₂))
    [IsProbabilityMeasure μ] :
    mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) + brojaUniqueInfoTwo μ =
      mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) + brojaUniqueInfoOne μ := by
  have : Nonempty {q : Measure (Y × X₁ × X₂) // q ∈ brojaFamily μ} :=
    ⟨⟨μ, self_mem_brojaFamily μ⟩⟩
  rw [brojaUniqueInfoTwo_def, brojaUniqueInfoOne_def, ENNReal.add_iInf, ENNReal.add_iInf]
  refine iInf_congr fun q ↦ ?_
  have _ : IsProbabilityMeasure q.1 := isProbabilityMeasure_of_mem_brojaFamily q.2
  have hchain₁ := mutualInfo_eq_add_condIndepMutualInfo q.1
  have hchain₂ := mutualInfo_eq_add_condIndepMutualInfo (q.1.map (swapSourcesEquiv Y X₁ X₂))
  rw [mutualInfo_map_swapSourcesEquiv, map_swapSourcesEquiv_snd] at hchain₂
  rw [← q.2.2.1, ← q.2.2.2, ← hchain₂, ← hchain₁]

omit [StandardBorelSpace Y] [Nonempty Y] in
private lemma condIndepMutualInfo_condIndepProduct
    (ρ : Measure (X₁ × X₂ × Y)) [IsFiniteMeasure ρ] :
    condIndepMutualInfo (condIndepProduct ρ) = 0 := by
  let σ : Measure (X₁ × X₂ × Y) := condIndepProduct ρ
  rw [condIndepMutualInfo_eq_zero_iff]
  have h₃ : σ.map (fun p ↦ p.2.2) = ρ.map (fun p ↦ p.2.2) := map_snd_snd_condIndepProduct ρ
  have hcd₁ :
      condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) σ =ᵐ[ρ.map fun p ↦ p.2.2]
        condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) ρ := by
    rw [← h₃]
    refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
    have h1 : σ.map (fun p ↦ (p.2.2, p.1)) = (σ.map fun p ↦ (p.1, p.2.2)).map Prod.swap := by
      rw [Measure.map_map measurable_swap (by fun_prop)]; rfl
    have h2 : ρ.map (fun p ↦ (p.2.2, p.1)) = (ρ.map fun p ↦ (p.1, p.2.2)).map Prod.swap := by
      rw [Measure.map_map measurable_swap (by fun_prop)]; rfl
    rw [h1, map_fst_snd_snd_condIndepProduct ρ, ← h2, h₃]
    exact (compProd_map_condDistrib (μ := ρ) (by fun_prop) (by fun_prop)).symm
  have hcd₂ :
      condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) σ =ᵐ[ρ.map fun p ↦ p.2.2]
        condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) ρ := by
    rw [← h₃]
    refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
    have h1 : σ.map (fun p ↦ (p.2.2, p.2.1)) = σ.snd.map Prod.swap := by
      rw [Measure.snd, Measure.map_map measurable_swap measurable_snd]; rfl
    have h2 : ρ.map (fun p ↦ (p.2.2, p.2.1)) = ρ.snd.map Prod.swap := by
      rw [Measure.snd, Measure.map_map measurable_swap measurable_snd]; rfl
    rw [h1, snd_condIndepProduct ρ, ← h2, h₃]
    exact (compProd_map_condDistrib (μ := ρ) (by fun_prop) (by fun_prop)).symm
  have hprod_ae :
      (condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) σ ×ₖ
          condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) σ) =ᵐ[ρ.map fun p ↦ p.2.2]
        (condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) ρ ×ₖ
          condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) ρ) := by
    filter_upwards [hcd₁, hcd₂] with z hz₁ hz₂
    rw [Kernel.prod_apply, Kernel.prod_apply, hz₁, hz₂]
  change σ = condIndepProduct σ
  rw [condIndepProduct_def σ, h₃, Measure.compProd_congr hprod_ae, ← condIndepProduct_def ρ]

/-- Unique information `U(Y : X₁ \ X₂)` never exceeds `I(Y : X₁)`, proved via the conditional
independence coupling `X₁ ⊥ X₂ | Y` inside `brojaFamily μ`. -/
theorem brojaUniqueInfoOne_le_mutualInfo_fst (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    brojaUniqueInfoOne μ ≤ mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) := by
  let e : (Y × X₁ × X₂) ≃ᵐ (X₁ × X₂ × Y) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.2.1, p.2.2, p.1)
          invFun := fun r ↦ (r.2.2, r.1, r.2.1)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  let ρ : Measure (X₁ × X₂ × Y) := μ.map e
  let σ : Measure (X₁ × X₂ × Y) := condIndepProduct ρ
  let q_ci : Measure (Y × X₁ × X₂) := σ.map e.symm
  have hq₁ : q_ci.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, p.2.1)) := by
    have h1 : q_ci.map (fun p ↦ (p.1, p.2.1)) = (σ.map fun r ↦ (r.1, r.2.2)).map Prod.swap := by
      dsimp [q_ci]
      rw [Measure.map_map (by fun_prop) e.symm.measurable,
        Measure.map_map measurable_swap (by fun_prop)]; rfl
    have h2 : (ρ.map fun r ↦ (r.1, r.2.2)).map Prod.swap = μ.map (fun p ↦ (p.1, p.2.1)) := by
      dsimp [ρ]
      rw [Measure.map_map (by fun_prop) e.measurable,
        Measure.map_map measurable_swap (by fun_prop)]; rfl
    rw [h1, map_fst_snd_snd_condIndepProduct ρ, h2]
  have hq₂ : q_ci.map (fun p ↦ (p.1, p.2.2)) = μ.map (fun p ↦ (p.1, p.2.2)) := by
    have h1 : q_ci.map (fun p ↦ (p.1, p.2.2)) = σ.snd.map Prod.swap := by
      dsimp [q_ci]
      rw [Measure.snd, Measure.map_map (by fun_prop) e.symm.measurable,
        Measure.map_map measurable_swap measurable_snd]; rfl
    have h2 : ρ.snd.map Prod.swap = μ.map (fun p ↦ (p.1, p.2.2)) := by
      dsimp [ρ]
      rw [Measure.snd, Measure.map_map measurable_swap measurable_snd,
        Measure.map_map (by fun_prop) e.measurable]; rfl
    rw [h1, snd_condIndepProduct ρ, h2]
  have hswap_q :
      q_ci.map (fun p ↦ (p.2.1, p.1, p.2.2)) = σ.map (swapSourcesEquiv X₁ X₂ Y) := by
    dsimp [q_ci]; rw [Measure.map_map (by fun_prop) e.symm.measurable]; rfl
  calc brojaUniqueInfoOne μ
      ≤ condIndepMutualInfo q_ci := brojaUniqueInfoOne_le ⟨inferInstance, hq₁, hq₂⟩
    _ = condIndepMutualInfo (q_ci.map fun p ↦ (p.2.1, p.1, p.2.2)) :=
        (condIndepMutualInfo_swap₁₂ q_ci).symm
    _ ≤ mutualInfo (q_ci.map fun p ↦ (p.2.1, p.1, p.2.2)) :=
        condIndepMutualInfo_le_mutualInfo _
    _ = mutualInfo σ := by rw [hswap_q, mutualInfo_map_swapSourcesEquiv]
    _ = mutualInfo (σ.map fun r ↦ (r.1, r.2.2)) + condIndepMutualInfo σ :=
        mutualInfo_eq_add_condIndepMutualInfo σ
    _ = mutualInfo (ρ.map fun r ↦ (r.1, r.2.2)) := by
        rw [map_fst_snd_snd_condIndepProduct ρ, condIndepMutualInfo_condIndepProduct ρ, add_zero]
    _ = mutualInfo ((μ.map fun p ↦ (p.1, p.2.1)).map Prod.swap) := by
        congr 1; dsimp [ρ]
        rw [Measure.map_map (by fun_prop) e.measurable,
          Measure.map_map measurable_swap (by fun_prop)]; rfl
    _ = mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) := mutualInfo_swap _

/-- Unique information `U(Y : X₂ \ X₁)` never exceeds `I(Y : X₂)`. -/
theorem brojaUniqueInfoTwo_le_mutualInfo_snd (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ] :
    brojaUniqueInfoTwo μ ≤ mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) := by
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv]
  calc brojaUniqueInfoOne (μ.map (swapSourcesEquiv Y X₁ X₂))
      ≤ mutualInfo ((μ.map (swapSourcesEquiv Y X₁ X₂)).map fun p ↦ (p.1, p.2.1)) :=
        brojaUniqueInfoOne_le_mutualInfo_fst _
    _ = mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) := by rw [map_swapSourcesEquiv_fst]

/-- Finiteness of `brojaUniqueInfoOne μ` when `I(Y : X₁) < ∞`. -/
theorem brojaUniqueInfoOne_ne_top {μ : Measure (Y × X₁ × X₂)} [IsProbabilityMeasure μ]
    (hfin : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞) :
    brojaUniqueInfoOne μ ≠ ∞ :=
  ne_top_of_le_ne_top hfin (brojaUniqueInfoOne_le_mutualInfo_fst μ)

/-- Finiteness of `brojaUniqueInfoTwo μ` when `I(Y : X₂) < ∞`. -/
theorem brojaUniqueInfoTwo_ne_top {μ : Measure (Y × X₁ × X₂)} [IsProbabilityMeasure μ]
    (hfin : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    brojaUniqueInfoTwo μ ≠ ∞ :=
  ne_top_of_le_ne_top hfin (brojaUniqueInfoTwo_le_mutualInfo_snd μ)

end CouplingAndBounds

section PIDIdentities

variable {Y X₁ X₂ : Type*} [MeasurableSpace Y] [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Real-valued co-information (interaction information)
`Δ(Y : (X₁, X₂)) = I(Y : (X₁, X₂)) - I(Y : X₁) - I(Y : X₂)`. -/
noncomputable def brojaCoInfo (μ : Measure (Y × X₁ × X₂)) : ℝ :=
  (mutualInfo μ).toReal - (mutualInfo (μ.map fun p ↦ (p.1, p.2.1))).toReal -
    (mutualInfo (μ.map fun p ↦ (p.1, p.2.2))).toReal

/-- Definitional unfolding of `brojaCoInfo`. -/
theorem brojaCoInfo_def (μ : Measure (Y × X₁ × X₂)) :
    brojaCoInfo μ =
      (mutualInfo μ).toReal - (mutualInfo (μ.map fun p ↦ (p.1, p.2.1))).toReal -
        (mutualInfo (μ.map fun p ↦ (p.1, p.2.2))).toReal :=
  (rfl)

/-- Symmetry of co-information `brojaCoInfo` under swapping the two sources. -/
theorem brojaCoInfo_map_swapSourcesEquiv (μ : Measure (Y × X₁ × X₂)) [IsFiniteMeasure μ] :
    brojaCoInfo (μ.map (swapSourcesEquiv Y X₁ X₂)) = brojaCoInfo μ := by
  rw [brojaCoInfo_def, mutualInfo_map_swapSourcesEquiv, map_swapSourcesEquiv_fst,
    map_swapSourcesEquiv_snd, brojaCoInfo_def]
  ring

section RedundantBorel

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₁] [Nonempty X₁]

/-- Real-valued BROJA redundant information `R(Y : (X₁, X₂)) = I(Y : X₁) - U(Y : X₁ \ X₂)`. -/
noncomputable def brojaRedundantInfo (μ : Measure (Y × X₁ × X₂)) : ℝ :=
  (mutualInfo (μ.map fun p ↦ (p.1, p.2.1))).toReal - (brojaUniqueInfoOne μ).toReal

/-- Definitional unfolding of `brojaRedundantInfo`. -/
theorem brojaRedundantInfo_def (μ : Measure (Y × X₁ × X₂)) :
    brojaRedundantInfo μ =
      (mutualInfo (μ.map fun p ↦ (p.1, p.2.1))).toReal - (brojaUniqueInfoOne μ).toReal :=
  (rfl)

/-- Non-negativity of `U(Y : X₁ \ X₂)`. -/
theorem brojaUniqueInfoOne_toReal_nonneg (μ : Measure (Y × X₁ × X₂)) :
    0 ≤ (brojaUniqueInfoOne μ).toReal :=
  ENNReal.toReal_nonneg

/-- First PID consistency equation: `I(Y : X₁) = R(Y : (X₁, X₂)) + U(Y : X₁ \ X₂)`. -/
theorem pid_consistency_fst (μ : Measure (Y × X₁ × X₂)) :
    (mutualInfo (μ.map fun p ↦ (p.1, p.2.1))).toReal =
      brojaRedundantInfo μ + (brojaUniqueInfoOne μ).toReal := by
  rw [brojaRedundantInfo_def]; ring

/-- Redundant information `R` depends only on the `(Y, X₁)` and `(Y, X₂)` bivariate marginals. -/
theorem brojaRedundantInfo_eq_of_marginals_eq {μ ν : Measure (Y × X₁ × X₂)}
    (h₁ : μ.map (fun p ↦ (p.1, p.2.1)) = ν.map (fun p ↦ (p.1, p.2.1)))
    (h₂ : μ.map (fun p ↦ (p.1, p.2.2)) = ν.map (fun p ↦ (p.1, p.2.2))) :
    brojaRedundantInfo μ = brojaRedundantInfo ν := by
  rw [brojaRedundantInfo_def, brojaRedundantInfo_def, h₁,
    brojaUniqueInfoOne_eq_of_marginals_eq h₁ h₂]

end RedundantBorel

/-- Non-negativity of `U(Y : X₂ \ X₁)`. -/
theorem brojaUniqueInfoTwo_toReal_nonneg [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace X₂] [Nonempty X₂] (μ : Measure (Y × X₁ × X₂)) :
    0 ≤ (brojaUniqueInfoTwo μ).toReal :=
  ENNReal.toReal_nonneg

section FullBorel

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X₁] [Nonempty X₁]
  [StandardBorelSpace X₂] [Nonempty X₂]

/-- Real-valued BROJA synergistic information
`S(Y : (X₁, X₂)) = I(Y : (X₁, X₂)) - U₁ - U₂ - R`. -/
noncomputable def brojaSynergisticInfo (μ : Measure (Y × X₁ × X₂)) : ℝ :=
  (mutualInfo μ).toReal - (brojaUniqueInfoOne μ).toReal - (brojaUniqueInfoTwo μ).toReal -
    brojaRedundantInfo μ

/-- Definitional unfolding of `brojaSynergisticInfo`. -/
theorem brojaSynergisticInfo_def (μ : Measure (Y × X₁ × X₂)) :
    brojaSynergisticInfo μ =
      (mutualInfo μ).toReal - (brojaUniqueInfoOne μ).toReal - (brojaUniqueInfoTwo μ).toReal -
        brojaRedundantInfo μ :=
  (rfl)

/-- Equivalent formula for redundant information from the second source:
`R(Y : (X₁, X₂)) = I(Y : X₂) - U(Y : X₂ \ X₁)`. -/
theorem brojaRedundantInfo_eq_snd_sub (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞)
    (hfin₂ : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    brojaRedundantInfo μ =
      (mutualInfo (μ.map fun p ↦ (p.1, p.2.2))).toReal - (brojaUniqueInfoTwo μ).toReal := by
  have hu₁ := brojaUniqueInfoOne_ne_top hfin₁
  have hu₂ := brojaUniqueInfoTwo_ne_top hfin₂
  have h_eq := congrArg ENNReal.toReal (mutualInfo_fst_add_brojaUniqueInfoTwo_eq μ)
  rw [ENNReal.toReal_add hfin₁ hu₂, ENNReal.toReal_add hfin₂ hu₁] at h_eq
  rw [brojaRedundantInfo_def]; linarith

/-- Non-negativity of BROJA redundant information `R(Y : (X₁, X₂))`. -/
theorem brojaRedundantInfo_nonneg (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞) :
    0 ≤ brojaRedundantInfo μ := by
  rw [brojaRedundantInfo_def, sub_nonneg]
  exact ENNReal.toReal_mono hfin₁ (brojaUniqueInfoOne_le_mutualInfo_fst μ)

/-- Second PID consistency equation: `I(Y : X₂) = R(Y : (X₁, X₂)) + U(Y : X₂ \ X₁)`. -/
theorem pid_consistency_snd (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞)
    (hfin₂ : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    (mutualInfo (μ.map fun p ↦ (p.1, p.2.2))).toReal =
      brojaRedundantInfo μ + (brojaUniqueInfoTwo μ).toReal := by
  rw [brojaRedundantInfo_eq_snd_sub μ hfin₁ hfin₂]; ring

/-- Joint PID consistency equation:
`I(Y : (X₁, X₂)) = U(Y : X₁ \ X₂) + U(Y : X₂ \ X₁) + R(Y : (X₁, X₂)) + S(Y : (X₁, X₂))`. -/
theorem pid_consistency_joint (μ : Measure (Y × X₁ × X₂)) :
    (mutualInfo μ).toReal =
      (brojaUniqueInfoOne μ).toReal + (brojaUniqueInfoTwo μ).toReal +
        brojaRedundantInfo μ + brojaSynergisticInfo μ := by
  rw [brojaSynergisticInfo_def]; ring

/-- Co-information decomposition `Δ = S - R`. -/
theorem pid_coInfo_eq_sub (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞)
    (hfin₂ : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    brojaCoInfo μ = brojaSynergisticInfo μ - brojaRedundantInfo μ := by
  have hc₁ := pid_consistency_fst μ
  have hc₂ := pid_consistency_snd μ hfin₁ hfin₂
  have hcj := pid_consistency_joint μ
  rw [brojaCoInfo_def]; linarith

/-- Transfer entropy decomposition:
`I(Y : X₁ | X₂) = U(Y : X₁ \ X₂) + S(Y : (X₁, X₂))`. -/
theorem transferEntropy_eq_unique_add_synergy (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hfin : mutualInfo μ ≠ ∞) :
    (condIndepMutualInfo μ).toReal =
      (brojaUniqueInfoOne μ).toReal + brojaSynergisticInfo μ := by
  have hfin₁ := ne_top_of_le_ne_top hfin (mutualInfo_fst_le_mutualInfo μ)
  have hfin₂ := ne_top_of_le_ne_top hfin (mutualInfo_snd_le_mutualInfo μ)
  have hcmi := toReal_condIndepMutualInfo_eq_sub hfin
  have hcj := pid_consistency_joint μ
  have hc₂ := pid_consistency_snd μ hfin₁ hfin₂
  linarith

/-- Past mutual information decomposition:
`I(Y : X₂) = U(Y : X₂ \ X₁) + R(Y : (X₁, X₂))`. -/
theorem mutualInfo_past_eq_unique_add_redundancy (μ : Measure (Y × X₁ × X₂))
    [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞)
    (hfin₂ : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    (mutualInfo (μ.map fun p ↦ (p.1, p.2.2))).toReal =
      (brojaUniqueInfoTwo μ).toReal + brojaRedundantInfo μ := by
  rw [add_comm]; exact pid_consistency_snd μ hfin₁ hfin₂

/-- Non-negativity of BROJA synergistic information `S(Y : (X₁, X₂))`. -/
theorem brojaSynergisticInfo_nonneg (μ : Measure (Y × X₁ × X₂)) [IsProbabilityMeasure μ]
    (hfin : mutualInfo μ ≠ ∞) :
    0 ≤ brojaSynergisticInfo μ := by
  have hte := transferEntropy_eq_unique_add_synergy μ hfin
  have hcmi_fin := ne_top_of_le_ne_top hfin (condIndepMutualInfo_le_mutualInfo μ)
  have hle := ENNReal.toReal_mono hcmi_fin (brojaUniqueInfoOne_le_self μ)
  linarith

/-- Symmetry of `brojaRedundantInfo` under swapping the two sources. -/
theorem brojaRedundantInfo_map_swapSourcesEquiv (μ : Measure (Y × X₁ × X₂))
    [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞)
    (hfin₂ : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    brojaRedundantInfo (μ.map (swapSourcesEquiv Y X₁ X₂)) = brojaRedundantInfo μ := by
  rw [brojaRedundantInfo_def, map_swapSourcesEquiv_fst,
    brojaUniqueInfoOne_map_swapSourcesEquiv, ← brojaRedundantInfo_eq_snd_sub μ hfin₁ hfin₂]

/-- Symmetry of `brojaSynergisticInfo` under swapping the two sources. -/
theorem brojaSynergisticInfo_map_swapSourcesEquiv (μ : Measure (Y × X₁ × X₂))
    [IsProbabilityMeasure μ]
    (hfin₁ : mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) ≠ ∞)
    (hfin₂ : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞) :
    brojaSynergisticInfo (μ.map (swapSourcesEquiv Y X₁ X₂)) = brojaSynergisticInfo μ := by
  rw [brojaSynergisticInfo_def, mutualInfo_map_swapSourcesEquiv,
    brojaUniqueInfoOne_map_swapSourcesEquiv, brojaUniqueInfoTwo_map_swapSourcesEquiv,
    brojaRedundantInfo_map_swapSourcesEquiv μ hfin₁ hfin₂, brojaSynergisticInfo_def]
  ring

end FullBorel

end PIDIdentities

section MarginalVsJointWitness

private lemma xorTripleBoolMeasure_map_swapSourcesEquiv :
    xorTripleBoolMeasure.map (swapSourcesEquiv Bool Bool Bool) = xorTripleBoolMeasure := by
  rw [xorTripleBoolMeasure_def,
    Measure.map_map (swapSourcesEquiv Bool Bool Bool).measurable (by fun_prop)]
  have hprod :
      (uniformBoolMeasure.prod uniformBoolMeasure).map Prod.swap =
        uniformBoolMeasure.prod uniformBoolMeasure :=
    Measure.prod_swap
  conv_rhs => rw [← hprod, Measure.map_map (by fun_prop) measurable_swap]
  congr 1; funext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl

private lemma map_fst_xorTripleBoolMeasure :
    xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.1)) =
      xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.2)) := by
  conv_lhs => rw [← xorTripleBoolMeasure_map_swapSourcesEquiv]
  exact map_swapSourcesEquiv_fst xorTripleBoolMeasure

private lemma brojaUniqueInfoOne_xorTripleBoolMeasure :
    brojaUniqueInfoOne xorTripleBoolMeasure = 0 := by
  refine le_antisymm ?_ bot_le
  calc brojaUniqueInfoOne xorTripleBoolMeasure
      ≤ mutualInfo (xorTripleBoolMeasure.map fun p ↦ (p.1, p.2.1)) :=
        brojaUniqueInfoOne_le_mutualInfo_fst xorTripleBoolMeasure
    _ = 0 := by
        rw [map_fst_xorTripleBoolMeasure, mutualInfo_map_fst_snd_snd_xorTripleBoolMeasure]

private lemma brojaUniqueInfoTwo_xorTripleBoolMeasure :
    brojaUniqueInfoTwo xorTripleBoolMeasure = 0 := by
  refine le_antisymm ?_ bot_le
  calc brojaUniqueInfoTwo xorTripleBoolMeasure
      ≤ mutualInfo (xorTripleBoolMeasure.map fun p ↦ (p.1, p.2.2)) :=
        brojaUniqueInfoTwo_le_mutualInfo_snd xorTripleBoolMeasure
    _ = 0 := mutualInfo_map_fst_snd_snd_xorTripleBoolMeasure

private lemma brojaRedundantInfo_xorTripleBoolMeasure :
    brojaRedundantInfo xorTripleBoolMeasure = 0 := by
  rw [brojaRedundantInfo_def, map_fst_xorTripleBoolMeasure,
    mutualInfo_map_fst_snd_snd_xorTripleBoolMeasure, brojaUniqueInfoOne_xorTripleBoolMeasure]
  simp

private lemma brojaSynergisticInfo_xorTripleBoolMeasure :
    brojaSynergisticInfo xorTripleBoolMeasure = Real.log 2 := by
  have hchain := mutualInfo_eq_add_condIndepMutualInfo xorTripleBoolMeasure
  rw [mutualInfo_map_fst_snd_snd_xorTripleBoolMeasure, zero_add,
    condIndepMutualInfo_xorTripleBoolMeasure] at hchain
  rw [brojaSynergisticInfo_def, hchain, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two),
    brojaUniqueInfoOne_xorTripleBoolMeasure, brojaUniqueInfoTwo_xorTripleBoolMeasure,
    brojaRedundantInfo_xorTripleBoolMeasure]
  simp

private lemma map_fst_uniformTripleBoolMeasure :
    (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)).map
        (fun p ↦ (p.1, p.2.1)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  change (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)).map
      (Prod.map id Prod.fst) =
    uniformBoolMeasure.prod uniformBoolMeasure
  rw [← Measure.map_prod_map uniformBoolMeasure (uniformBoolMeasure.prod uniformBoolMeasure)
      measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_uniformTripleBoolMeasure :
    (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)).map
        (fun p ↦ (p.1, p.2.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  change (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)).map
      (Prod.map id Prod.snd) =
    uniformBoolMeasure.prod uniformBoolMeasure
  rw [← Measure.map_prod_map uniformBoolMeasure (uniformBoolMeasure.prod uniformBoolMeasure)
      measurable_id measurable_snd, Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]

/-- Explicit `Bool × Bool × Bool` non-vacuity and separation witness: `xorTripleBoolMeasure` and
the independent uniform triple product share identical `(Y, X₁)` and `(Y, X₂)` bivariate
marginals and identical `(U₁, U₂, R) = (0, 0, 0)`, while their synergies strictly differ
(`Real.log 2` vs `0`). -/
theorem exists_same_marginals_eq_unique_redundant_synergy_ne :
    let ν : Measure (Bool × Bool × Bool) :=
      uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)
    IsProbabilityMeasure xorTripleBoolMeasure ∧ IsProbabilityMeasure ν ∧
      xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.1)) = ν.map (fun p ↦ (p.1, p.2.1)) ∧
      xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.2)) = ν.map (fun p ↦ (p.1, p.2.2)) ∧
      brojaUniqueInfoOne xorTripleBoolMeasure = 0 ∧
      brojaUniqueInfoTwo xorTripleBoolMeasure = 0 ∧
      brojaRedundantInfo xorTripleBoolMeasure = 0 ∧
      brojaSynergisticInfo xorTripleBoolMeasure = Real.log 2 ∧
      brojaUniqueInfoOne ν = 0 ∧
      brojaUniqueInfoTwo ν = 0 ∧
      brojaRedundantInfo ν = 0 ∧
      brojaSynergisticInfo ν = 0 ∧
      brojaSynergisticInfo xorTripleBoolMeasure ≠ brojaSynergisticInfo ν := by
  let ν : Measure (Bool × Bool × Bool) :=
    uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)
  have hmarg_snd :
      xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.2)) = ν.map (fun p ↦ (p.1, p.2.2)) := by
    rw [map_snd_uniformTripleBoolMeasure, xorTripleBoolMeasure_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    refine Measure.ext_of_singleton fun ⟨y, x₂⟩ ↦ ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (y, x₂)),
      ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
    have hpre :
        ((fun p : Bool × Bool × Bool ↦ (p.1, p.2.2)) ∘
          fun b : Bool × Bool ↦ (bne b.1 b.2, b.1, b.2)) ⁻¹' {(y, x₂)} =
          {(bne y x₂, x₂)} := by
      ext ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> cases y <;> cases x₂ <;> simp
    rw [Set.singleton_prod_singleton, hpre, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp)]
  have hmarg_fst :
      xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.1)) = ν.map (fun p ↦ (p.1, p.2.1)) := by
    rw [map_fst_xorTripleBoolMeasure, hmarg_snd, map_snd_uniformTripleBoolMeasure,
      map_fst_uniformTripleBoolMeasure]
  have hν_u₁ : brojaUniqueInfoOne ν = 0 := by
    refine le_antisymm ?_ bot_le
    calc brojaUniqueInfoOne ν
        ≤ mutualInfo (ν.map fun p ↦ (p.1, p.2.1)) := brojaUniqueInfoOne_le_mutualInfo_fst ν
      _ = 0 := by rw [map_fst_uniformTripleBoolMeasure, mutualInfo_prod]
  have hν_u₂ : brojaUniqueInfoTwo ν = 0 := by
    refine le_antisymm ?_ bot_le
    calc brojaUniqueInfoTwo ν
        ≤ mutualInfo (ν.map fun p ↦ (p.1, p.2.2)) := brojaUniqueInfoTwo_le_mutualInfo_snd ν
      _ = 0 := by rw [map_snd_uniformTripleBoolMeasure, mutualInfo_prod]
  have hν_r : brojaRedundantInfo ν = 0 := by
    rw [brojaRedundantInfo_def, map_fst_uniformTripleBoolMeasure, mutualInfo_prod, hν_u₁]; simp
  have hν_s : brojaSynergisticInfo ν = 0 := by
    rw [brojaSynergisticInfo_def, mutualInfo_prod, hν_u₁, hν_u₂, hν_r]; simp
  refine ⟨inferInstance, inferInstance, hmarg_fst, hmarg_snd,
    brojaUniqueInfoOne_xorTripleBoolMeasure, brojaUniqueInfoTwo_xorTripleBoolMeasure,
    brojaRedundantInfo_xorTripleBoolMeasure, brojaSynergisticInfo_xorTripleBoolMeasure,
    hν_u₁, hν_u₂, hν_r, hν_s, ?_⟩
  rw [brojaSynergisticInfo_xorTripleBoolMeasure, hν_s]
  exact (Real.log_pos one_lt_two).ne'

end MarginalVsJointWitness

section DensityBROJA

/-- Joint probability density predicate on `ℝ × ℝ × ℝ`: measurable, pointwise non-negative, and
integrating to `1` against Lebesgue measure. -/
def IsJointDensity₃ (p : ℝ × ℝ × ℝ → ℝ) : Prop :=
  Measurable p ∧ (∀ z, 0 ≤ p z) ∧ ∫ z, p z = 1

/-- Definitional unfolding of `IsJointDensity₃`. -/
theorem isJointDensity₃_def (p : ℝ × ℝ × ℝ → ℝ) :
    IsJointDensity₃ p ↔ Measurable p ∧ (∀ z, 0 ≤ p z) ∧ ∫ z, p z = 1 :=
  Iff.rfl

/-- Membership characterization for `IsJointDensity₃`. -/
@[simp, grind =]
theorem isJointDensity₃_iff {p : ℝ × ℝ × ℝ → ℝ} :
    IsJointDensity₃ p ↔ Measurable p ∧ (∀ z, 0 ≤ p z) ∧ ∫ z, p z = 1 :=
  Iff.rfl

/-- Measurability projection for `IsJointDensity₃`. -/
theorem IsJointDensity₃.measurable {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) : Measurable p :=
  hp.1

/-- Non-negativity projection for `IsJointDensity₃`. -/
theorem IsJointDensity₃.nonneg {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) (z : ℝ × ℝ × ℝ) :
    0 ≤ p z :=
  hp.2.1 z

/-- Normalization projection for `IsJointDensity₃`. -/
theorem IsJointDensity₃.integral_eq_one {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) :
    ∫ z, p z = 1 :=
  hp.2.2

/-- Integrability of any joint density satisfying `IsJointDensity₃`. -/
theorem IsJointDensity₃.integrable {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) :
    Integrable p volume := by
  by_contra hni
  have h0 := integral_undef hni
  rw [hp.integral_eq_one] at h0
  exact one_ne_zero h0

/-- A joint density `p` induces a probability measure via `volume.withDensity (ofReal ∘ p)`. -/
theorem IsJointDensity₃.isProbabilityMeasure_withDensity {p : ℝ × ℝ × ℝ → ℝ}
    (hp : IsJointDensity₃ p) :
    IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
  isProbabilityMeasure_withDensity_of_integral_eq_one hp.nonneg hp.integral_eq_one

/-- Density-level BROJA optimization family `Q` of joint densities `q` on `ℝ × ℝ × ℝ` sharing the
same `(y, x₁)` and `(y, x₂)` marginal integrals as `p`. -/
def brojaDensityFamily (p : ℝ × ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ → ℝ) :=
  {q | IsJointDensity₃ q ∧
    (∀ y x₁ : ℝ, ∫ x₂ : ℝ, q (y, x₁, x₂) = ∫ x₂ : ℝ, p (y, x₁, x₂)) ∧
    (∀ y x₂ : ℝ, ∫ x₁ : ℝ, q (y, x₁, x₂) = ∫ x₁ : ℝ, p (y, x₁, x₂))}

/-- Definitional unfolding of `brojaDensityFamily`. -/
theorem brojaDensityFamily_def (p : ℝ × ℝ × ℝ → ℝ) :
    brojaDensityFamily p =
      {q | IsJointDensity₃ q ∧
        (∀ y x₁ : ℝ, ∫ x₂ : ℝ, q (y, x₁, x₂) = ∫ x₂ : ℝ, p (y, x₁, x₂)) ∧
        (∀ y x₂ : ℝ, ∫ x₁ : ℝ, q (y, x₁, x₂) = ∫ x₁ : ℝ, p (y, x₁, x₂))} :=
  (rfl)

/-- Membership characterization for `brojaDensityFamily`. -/
@[simp, grind =]
theorem mem_brojaDensityFamily_iff {p q : ℝ × ℝ × ℝ → ℝ} :
    q ∈ brojaDensityFamily p ↔
      IsJointDensity₃ q ∧
      (∀ y x₁ : ℝ, ∫ x₂ : ℝ, q (y, x₁, x₂) = ∫ x₂ : ℝ, p (y, x₁, x₂)) ∧
      (∀ y x₂ : ℝ, ∫ x₁ : ℝ, q (y, x₁, x₂) = ∫ x₁ : ℝ, p (y, x₁, x₂)) :=
  Iff.rfl

/-- Every element of `brojaDensityFamily p` is a joint density. -/
theorem isJointDensity₃_of_mem_brojaDensityFamily {p q : ℝ × ℝ × ℝ → ℝ}
    (hq : q ∈ brojaDensityFamily p) : IsJointDensity₃ q :=
  hq.1

/-- Any joint density `p` belongs to its own density BROJA family `brojaDensityFamily p`. -/
theorem self_mem_brojaDensityFamily {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) :
    p ∈ brojaDensityFamily p :=
  ⟨hp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Density-level BROJA unique information `U(Y : X₁ \ X₂)` minimized over `brojaDensityFamily p`.
-/
noncomputable def brojaUniqueInfoOneDensity (p : ℝ × ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ q : {q : ℝ × ℝ × ℝ → ℝ // q ∈ brojaDensityFamily p},
    let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q.1 z)) :=
      (isJointDensity₃_of_mem_brojaDensityFamily q.2).isProbabilityMeasure_withDensity
    condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q.1 z))

/-- Definitional unfolding of `brojaUniqueInfoOneDensity`. -/
theorem brojaUniqueInfoOneDensity_def (p : ℝ × ℝ × ℝ → ℝ) :
    brojaUniqueInfoOneDensity p =
      ⨅ q : {q : ℝ × ℝ × ℝ → ℝ // q ∈ brojaDensityFamily p},
        let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q.1 z)) :=
          (isJointDensity₃_of_mem_brojaDensityFamily q.2).isProbabilityMeasure_withDensity
        condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q.1 z)) :=
  (rfl)

/-- Upper bound on `brojaUniqueInfoOneDensity p` from any `q ∈ brojaDensityFamily p`. -/
theorem brojaUniqueInfoOneDensity_le {p q : ℝ × ℝ × ℝ → ℝ} (hq : q ∈ brojaDensityFamily p) :
    let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
      (isJointDensity₃_of_mem_brojaDensityFamily hq).isProbabilityMeasure_withDensity
    brojaUniqueInfoOneDensity p ≤
      condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) := by
  rw [brojaUniqueInfoOneDensity_def]
  exact iInf_le (fun r : {r : ℝ × ℝ × ℝ → ℝ // r ∈ brojaDensityFamily p} ↦
    let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (r.1 z)) :=
      (isJointDensity₃_of_mem_brojaDensityFamily r.2).isProbabilityMeasure_withDensity
    condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (r.1 z))) ⟨q, hq⟩

/-- Lower bound characterization for `brojaUniqueInfoOneDensity p`. -/
theorem le_brojaUniqueInfoOneDensity {p : ℝ × ℝ × ℝ → ℝ} {a : ℝ≥0∞}
    (h : ∀ q (hq : q ∈ brojaDensityFamily p),
      let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
        (isJointDensity₃_of_mem_brojaDensityFamily hq).isProbabilityMeasure_withDensity
      a ≤ condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q z))) :
    a ≤ brojaUniqueInfoOneDensity p := by
  rw [brojaUniqueInfoOneDensity_def]
  exact le_iInf fun q ↦ h q.1 q.2

/-- For a joint density `p`, `brojaUniqueInfoOneDensity p` is bounded above by the conditional
mutual information of `p`. -/
theorem brojaUniqueInfoOneDensity_le_self {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) :
    let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
      hp.isProbabilityMeasure_withDensity
    brojaUniqueInfoOneDensity p ≤
      condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
  brojaUniqueInfoOneDensity_le (self_mem_brojaDensityFamily hp)

private lemma withDensity_fst_marginal_apply {f : ℝ × ℝ × ℝ → ℝ} (hf : IsJointDensity₃ f)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((volume.withDensity fun z ↦ ENNReal.ofReal (f z)).map (fun z ↦ (z.1, z.2.1))) (s ×ˢ t) =
      ENNReal.ofReal (∫ yx in s ×ˢ t, ∫ x₂ : ℝ, f (yx.1, yx.2, x₂)) := by
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun z : ℝ × ℝ × ℝ ↦ (z.1, z.2.1)) ⁻¹' (s ×ˢ t) = s ×ˢ t ×ˢ Set.univ := by
    ext ⟨y, x₁, x₂⟩; simp
  rw [hpre, withDensity_apply _ (hs.prod (ht.prod MeasurableSet.univ)),
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (Filter.Eventually.of_forall fun z ↦ hf.nonneg z)]
  congr 1
  have hmp :
      MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ))
        (volume : Measure (ℝ × ℝ × ℝ)) := by
    simpa [Measure.volume_eq_prod] using
      (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
  have hpre_prod :
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)) ⁻¹' (s ×ˢ t ×ˢ Set.univ) =
        (s ×ˢ t) ×ˢ Set.univ := by
    ext ⟨⟨y, x₁⟩, x₂⟩; simp [MeasurableEquiv.prodAssoc]
  have hmp_res :
      MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
        (((volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t)).prod (volume : Measure ℝ))
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (s ×ˢ t ×ˢ Set.univ)) := by
    have h1 := hmp.restrict_preimage_emb
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurableEmbedding
      (s ×ˢ t ×ˢ Set.univ)
    rw [hpre_prod, ← Measure.prod_restrict (s ×ˢ t) Set.univ, Measure.restrict_univ] at h1
    simpa [Measure.volume_eq_prod] using h1
  have hint_assoc :
      Integrable (fun u : (ℝ × ℝ) × ℝ ↦ f (u.1.1, u.1.2, u.2))
        (((volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t)).prod (volume : Measure ℝ)) := by
    change Integrable (fun u ↦ f (MeasurableEquiv.prodAssoc u)) _
    exact (hmp_res.integrable_comp_emb
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurableEmbedding).2
      hf.integrable.integrableOn
  rw [← hmp_res.integral_comp
    (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurableEmbedding f]
  exact integral_prod _ hint_assoc

private lemma withDensity_snd_marginal_apply {f : ℝ × ℝ × ℝ → ℝ} (hf : IsJointDensity₃ f)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((volume.withDensity fun z ↦ ENNReal.ofReal (f z)).map (fun z ↦ (z.1, z.2.2))) (s ×ˢ t) =
      ENNReal.ofReal (∫ yx in s ×ˢ t, ∫ x₁ : ℝ, f (yx.1, x₁, yx.2)) := by
  let sw : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := swapSourcesEquiv ℝ ℝ ℝ
  have hsw_mp :
      MeasurePreserving sw (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (ℝ × ℝ × ℝ)) := by
    refine ⟨sw.measurable, ?_⟩
    change (volume.prod (volume.prod volume)).map (Prod.map id Prod.swap) =
      volume.prod (volume.prod volume)
    rw [← Measure.map_prod_map volume (volume.prod volume) measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  have hf_sw : IsJointDensity₃ (fun z ↦ f (sw z)) := by
    refine ⟨hf.measurable.comp sw.measurable, fun z ↦ hf.nonneg (sw z), ?_⟩
    rw [hsw_mp.integral_comp sw.measurableEmbedding f]; exact hf.integral_eq_one
  have hmap :
      ((volume.withDensity fun z ↦ ENNReal.ofReal (f z)).map (fun z ↦ (z.1, z.2.2))) =
        ((volume.withDensity fun z ↦ ENNReal.ofReal (f (sw z))).map (fun z ↦ (z.1, z.2.1))) := by
    have hwd :
        (volume.withDensity fun z ↦ ENNReal.ofReal (f z)) =
          (volume.withDensity fun z ↦ ENNReal.ofReal (f (sw z))).map sw := by
      rw [MeasurableEquiv.map_withDensity, hsw_mp.map_eq]; congr 1
    rw [hwd, Measure.map_map (by fun_prop) sw.measurable]; rfl
  rw [hmap, withDensity_fst_marginal_apply hf_sw hs ht]; rfl

/-- Every density `q ∈ brojaDensityFamily p` induces a probability measure in `brojaFamily` of
the density measure of `p`. -/
theorem withDensity_mem_brojaFamily_of_mem_brojaDensityFamily {p q : ℝ × ℝ × ℝ → ℝ}
    (hp : IsJointDensity₃ p) (hq : q ∈ brojaDensityFamily p) :
    volume.withDensity (fun z ↦ ENNReal.ofReal (q z)) ∈
      brojaFamily (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) := by
  have hq_dens : IsJointDensity₃ q := isJointDensity₃_of_mem_brojaDensityFamily hq
  have hp_prob : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
    hp.isProbabilityMeasure_withDensity
  have hq_prob : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
    hq_dens.isProbabilityMeasure_withDensity
  refine ⟨hq_prob, ?_, ?_⟩
  · have : IsFiniteMeasure
        ((volume.withDensity fun z ↦ ENNReal.ofReal (q z)).map (fun z ↦ (z.1, z.2.1))) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure
        ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map (fun z ↦ (z.1, z.2.1))) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [withDensity_fst_marginal_apply hq_dens hs ht, withDensity_fst_marginal_apply hp hs ht]
    congr 1; exact setIntegral_congr_fun (hs.prod ht) fun yx _ ↦ hq.2.1 yx.1 yx.2
  · have : IsFiniteMeasure
        ((volume.withDensity fun z ↦ ENNReal.ofReal (q z)).map (fun z ↦ (z.1, z.2.2))) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure
        ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map (fun z ↦ (z.1, z.2.2))) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [withDensity_snd_marginal_apply hq_dens hs ht, withDensity_snd_marginal_apply hp hs ht]
    congr 1; exact setIntegral_congr_fun (hs.prod ht) fun yx _ ↦ hq.2.2 yx.1 yx.2

/-- Integral representation of conditional mutual information for Euclidean joint probability
densities on `ℝ × ℝ × ℝ`. -/
theorem condIndepMutualInfo_withDensity_eq_integral {q : ℝ × ℝ × ℝ → ℝ}
    (hq : IsJointDensity₃ q)
    (hfin :
      let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
        hq.isProbabilityMeasure_withDensity
      condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) ≠ ∞) :
    let _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
      hq.isProbabilityMeasure_withDensity
    (condIndepMutualInfo (volume.withDensity fun z ↦ ENNReal.ofReal (q z))).toReal =
      ∫ z : ℝ × ℝ × ℝ,
        q z *
          Real.log
            ((q z * ∫ yx : ℝ × ℝ, q (yx.1, yx.2, z.2.2)) /
              ((∫ x₁ : ℝ, q (z.1, x₁, z.2.2)) * ∫ y : ℝ, q (y, z.2.1, z.2.2))) := by
  simpa [Measure.volume_eq_prod] using
    toReal_condIndepMutualInfo_withDensity (volume : Measure ℝ) (volume : Measure ℝ)
      (volume : Measure ℝ) hq.measurable hq.nonneg hq.integral_eq_one
      (by simpa [Measure.volume_eq_prod] using hfin)

/-- The measure-theoretic BROJA unique information is always bounded above by the density-level
BROJA infimum. -/
theorem brojaUniqueInfoOne_withDensity_le_density {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) :
    brojaUniqueInfoOne (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) ≤
      brojaUniqueInfoOneDensity p := by
  refine le_brojaUniqueInfoOneDensity fun q hq ↦ ?_
  have _ : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) :=
    (isJointDensity₃_of_mem_brojaDensityFamily hq).isProbabilityMeasure_withDensity
  exact brojaUniqueInfoOne_le (withDensity_mem_brojaFamily_of_mem_brojaDensityFamily hp hq)

end DensityBROJA

end Papers.arxiv_2102_00218
