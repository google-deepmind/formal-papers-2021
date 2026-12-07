module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Andre Milzarek, Junwen Qiu,
   "Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality",
   arXiv:2110.04926 (v1), https://arxiv.org/abs/2110.04926. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04926.StrongConvergence
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Stochastic Framework, Almost Sure Convergence Rates, and Joint Non-Vacuity Witness

Stochastic sample space and i.i.d. uniform permutation measure, process measurability, almost sure
boundedness and Kurdyka--Łojasiewicz assumptions, sure weak convergence, almost sure strong
convergence and polynomial convergence rates for Random Reshuffling (`RR`) and the Shuffled
Proximal Point Method (`PPM`), and a 2D nonconvex finite-sum joint non-vacuity witness from Xiao
Li, Andre Milzarek, and Junwen Qiu, *Convergence of Random Reshuffling Under The
Kurdyka-{\L}ojasiewicz Inequality* (`arXiv:2110.04926v4`).

## Main declarations

* `Papers.arxiv_2110_04926.RRSampleSpace`,
  `Papers.arxiv_2110_04926.rrPermUniformMeasure`,
  `Papers.arxiv_2110_04926.rrUniformMeasure`: canonical infinite-product probability space of
  i.i.d. uniform permutations on `Fin N`.
* `Papers.arxiv_2110_04926.measurable_rrIter`,
  `Papers.arxiv_2110_04926.measurable_shuffledPPMIter`,
  `Papers.arxiv_2110_04926.measurableSet_satisfiesAssumptionB1`: measurability of finite-prefix
  iterates and the bounded-trajectory event.
* `Papers.arxiv_2110_04926.AlmostSureBounded`,
  `Papers.arxiv_2110_04926.AlmostSureKL`,
  `Papers.arxiv_2110_04926.stoRatePsi`,
  `Papers.arxiv_2110_04926.stoRateEvent`: stochastic boundedness and KL conditions,
  random-exponent rate function, and asymptotic rate event.
* `Papers.arxiv_2110_04926.rr_sure_weak_convergence_general`,
  `Papers.arxiv_2110_04926.rr_sure_weak_convergence`,
  `Papers.arxiv_2110_04926.ppm_weak_convergence_eventually`,
  `Papers.arxiv_2110_04926.ppm_weak_convergence`: sure weak convergence for Random Reshuffling and
  deterministic weak convergence for Shuffled PPM trajectories.
* `Papers.arxiv_2110_04926.rr_sto_convergence_rate_general`,
  `Papers.arxiv_2110_04926.rr_sto_convergence_rate`,
  `Papers.arxiv_2110_04926.ppm_sto_convergence_rate`,
  `Papers.arxiv_2110_04926.ppm_sto_convergence_rate_canonical`: almost sure strong convergence and
  polynomial convergence rates for Random Reshuffling and the Shuffled Proximal Point Method.
* `Papers.arxiv_2110_04926.nonconvexWitnessComp`,
  `Papers.arxiv_2110_04926.nonconvexWitnessComp_rr_joint_witness`,
  `Papers.arxiv_2110_04926.nonconvexWitnessComp_ppm_joint_witness`: 2D nonconvex finite-sum
  witness jointly satisfying all standing, boundedness, and KL hypotheses.

## Source correspondence

From `shuffling_kl_v10.tex`:

* `\label{sec:sto-sure}`: `RRSampleSpace`, `rrPermUniformMeasure`, `rrUniformMeasure`,
  `rrUniformMeasure_coord_hasLaw`, `rrUniformMeasure_coord_iIndepFun`,
  `rr_sure_weak_convergence_general`, `rr_sure_weak_convergence`.
* `\label{Assumption:3}`, `\label{C2}`: `AlmostSureBounded`, `AlmostSureKL`,
  `almostSureKL_iff_exists_ae_b3`.
* `\label{thm:sto-rate}`, `\label{eq:psi}`: `stoRatePsi`,
  `stoRateEvent`, `rr_sto_convergence_rate_general`, `rr_sto_convergence_rate`.
* `\label{coro:PPM}`: `ppm_weak_convergence_eventually`, `ppm_weak_convergence`,
  `ppm_sto_convergence_rate`, `ppm_sto_convergence_rate_canonical`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_04926

/-! ### Canonical Sample Space and I.I.D. Uniform Permutations -/

section SampleSpace

/-- Measurable space structure on `Equiv.Perm (Fin N)` in which every subset is measurable. -/
scoped instance instMeasurableSpacePerm (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

/-- Discrete measurable space instance for `Equiv.Perm (Fin N)`. -/
scoped instance instDiscreteMeasurableSpacePerm (N : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩

/-- Canonical sample space `ℕ → Equiv.Perm (Fin N)` of infinite sequences of permutations. -/
abbrev RRSampleSpace (N : ℕ) : Type := ℕ → Equiv.Perm (Fin N)

/-- Uniform probability measure on `Equiv.Perm (Fin N)`. -/
noncomputable def rrPermUniformMeasure (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  Measure.uniformOfFinset Finset.univ

/-- Defining formula for `rrPermUniformMeasure`. -/
theorem rrPermUniformMeasure_def (N : ℕ) :
    rrPermUniformMeasure N = Measure.uniformOfFinset Finset.univ := rfl

/-- Singleton mass under `rrPermUniformMeasure N` equals `(N!)⁻¹`. -/
@[simp, grind =]
theorem rrPermUniformMeasure_apply_singleton {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    rrPermUniformMeasure N {σ} = (Nat.factorial N : ℝ≥0∞)⁻¹ := by
  rw [rrPermUniformMeasure_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ σ),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- `rrPermUniformMeasure N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureRRPermUniform (N : ℕ) :
    IsProbabilityMeasure (rrPermUniformMeasure N) := by
  classical
  refine ⟨?_⟩
  rw [rrPermUniformMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)) (ENNReal.natCast_ne_top _)

/-- Infinite product probability measure on `RRSampleSpace N` with i.i.d. uniform permutation
coordinates. -/
noncomputable def rrUniformMeasure (N : ℕ) : Measure (RRSampleSpace N) :=
  Measure.infinitePi (fun _ : ℕ ↦ rrPermUniformMeasure N)

/-- Defining formula for `rrUniformMeasure`. -/
theorem rrUniformMeasure_def (N : ℕ) :
    rrUniformMeasure N = Measure.infinitePi (fun _ : ℕ ↦ rrPermUniformMeasure N) := rfl

/-- `rrUniformMeasure N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureRRUniform (N : ℕ) :
    IsProbabilityMeasure (rrUniformMeasure N) := by
  rw [rrUniformMeasure_def]
  infer_instance

/-- Every coordinate projection `ω ↦ ω t` under `rrUniformMeasure N` has law
`rrPermUniformMeasure N`. -/
theorem rrUniformMeasure_coord_hasLaw (N t : ℕ) :
    HasLaw (fun ω : RRSampleSpace N ↦ ω t) (rrPermUniformMeasure N) (rrUniformMeasure N) where
  aemeasurable := (measurable_pi_apply t).aemeasurable
  map_eq := by rw [rrUniformMeasure_def, Measure.infinitePi_map_eval]

/-- The coordinate permutations `t ↦ (ω ↦ ω t)` are mutually independent under
`rrUniformMeasure N`. -/
theorem rrUniformMeasure_coord_iIndepFun (N : ℕ) :
    iIndepFun (fun (t : ℕ) (ω : RRSampleSpace N) ↦ ω t) (rrUniformMeasure N) := by
  rw [rrUniformMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (X := fun (_ : ℕ) (σ : Equiv.Perm (Fin N)) ↦ σ) (fun _ ↦ measurable_id)

end SampleSpace

/-! ### Process Measurability, Stochastic Assumptions (C.1)--(C.2), and Rate Event -/

section MeasurabilityAndAssumptions

private lemma measurable_of_prefix_eq {N : ℕ} {α : Type*} [MeasurableSpace α]
    (X : (ℕ → Equiv.Perm (Fin N)) → ℕ → α)
    (hprefix : ∀ σ₁ σ₂ t, (∀ s ≤ t, σ₁ s = σ₂ s) → X σ₁ t = X σ₂ t)
    (t : ℕ) :
    Measurable (fun ω : RRSampleSpace N ↦ X ω t) := by
  let extPrefix : (Fin (t + 1) → Equiv.Perm (Fin N)) → ℕ → Equiv.Perm (Fin N) :=
    fun p s ↦ if hs : s < t + 1 then p ⟨s, hs⟩ else Equiv.refl (Fin N)
  let F : (Fin (t + 1) → Equiv.Perm (Fin N)) → α := fun p ↦ X (extPrefix p) t
  have hfac : (fun ω : RRSampleSpace N ↦ X ω t) =
      fun ω ↦ F (fun k : Fin (t + 1) ↦ ω k.val) := by
    funext ω
    refine hprefix ω (extPrefix (fun k : Fin (t + 1) ↦ ω k.val)) t fun s hs ↦ ?_
    dsimp only [extPrefix]
    split_ifs with hlt
    · rfl
    · exact absurd (Nat.lt_succ_of_le hs) hlt
  have hproj : Measurable (fun (ω : RRSampleSpace N) (k : Fin (t + 1)) ↦ ω k.val) :=
    measurable_pi_iff.2 fun k ↦
      (measurable_pi_apply k.val : Measurable (fun ω : RRSampleSpace N ↦ ω k.val))
  have hF : Measurable F := fun s _ ↦ by
    rw [← Set.biUnion_of_singleton (F ⁻¹' s)]
    refine MeasurableSet.biUnion (Set.to_countable (F ⁻¹' s)) fun f _ ↦ ?_
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ trivial
  rw [hfac]
  exact hF.comp hproj

private lemma rrIter_eq_of_eq_le {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ₁ σ₂ : ℕ → Equiv.Perm (Fin N)) :
    ∀ t : ℕ, (∀ s ≤ t, σ₁ s = σ₂ s) →
      rrIter fComp x₀ α σ₁ t = rrIter fComp x₀ α σ₂ t
  | 0, _ => by rw [rrIter_zero, rrIter_zero]
  | t + 1, h => by
      rw [rrIter_succ, rrIter_succ,
        rrIter_eq_of_eq_le fComp x₀ α σ₁ σ₂ t (fun s hs ↦ h s (Nat.le_succ_of_le hs)),
        h (t + 1) le_rfl]

private lemma shuffledPPMIter_eq_of_eq_le {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ₁ σ₂ : ℕ → Equiv.Perm (Fin N)) :
    ∀ t : ℕ, (∀ s ≤ t, σ₁ s = σ₂ s) →
      shuffledPPMIter fComp x₀ α σ₁ t = shuffledPPMIter fComp x₀ α σ₂ t
  | 0, _ => by rw [shuffledPPMIter_zero, shuffledPPMIter_zero]
  | t + 1, h => by
      rw [shuffledPPMIter_succ, shuffledPPMIter_succ,
        shuffledPPMIter_eq_of_eq_le fComp x₀ α σ₁ σ₂ t (fun s hs ↦ h s (Nat.le_succ_of_le hs)),
        h (t + 1) le_rfl]

/-- Measurability of the `t`-th Random Reshuffling iterate on `RRSampleSpace N`. -/
theorem measurable_rrIter {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (t : ℕ) :
    Measurable (fun ω : RRSampleSpace N ↦ rrIter fComp x₀ α ω t) :=
  measurable_of_prefix_eq (fun σ ↦ rrIter fComp x₀ α σ) (rrIter_eq_of_eq_le fComp x₀ α) t

/-- Measurability of the `t`-th canonical Shuffled Proximal Point iterate on `RRSampleSpace N`. -/
theorem measurable_shuffledPPMIter {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (t : ℕ) :
    Measurable (fun ω : RRSampleSpace N ↦ shuffledPPMIter fComp x₀ α ω t) :=
  measurable_of_prefix_eq (fun σ ↦ shuffledPPMIter fComp x₀ α σ)
    (shuffledPPMIter_eq_of_eq_le fComp x₀ α) t

private lemma measurable_rrIter_of_measurable {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Ω → Equiv.Perm (Fin N)) (hσ : ∀ t, Measurable (σ t)) (t : ℕ) :
    Measurable (fun ω ↦ rrIter fComp x₀ α (fun s ↦ σ s ω) t) :=
  (measurable_rrIter fComp x₀ α t).comp (measurable_pi_iff.2 hσ)

/-- When each coordinate `X t` is measurable, the bounded-trajectory event
`{ω | SatisfiesAssumptionB1 (fun t ↦ X t ω)}` is measurable. -/
theorem measurableSet_satisfiesAssumptionB1 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ t, Measurable (X t)) :
    MeasurableSet {ω | SatisfiesAssumptionB1 (fun t ↦ X t ω)} := by
  have heq : {ω | SatisfiesAssumptionB1 (fun t ↦ X t ω)} =
      ⋃ M : ℕ, ⋂ t : ℕ, {ω | ‖X (t + 1) ω‖ ≤ (M : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, satisfiesAssumptionB1_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hbdd
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      obtain ⟨M, hM⟩ := exists_nat_ge R
      refine ⟨M, fun t ↦ ?_⟩
      have ht := hR (Set.mem_range_self t)
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      exact ht.trans hM
    · rintro ⟨M, hM⟩
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := (M : ℝ))).subset ?_
      rintro _ ⟨t, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hM t
  rw [heq]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun t ↦ ?_
  have hmeas : Measurable (fun ω ↦ ‖X (t + 1) ω‖) := continuous_norm.measurable.comp (hX (t + 1))
  exact hmeas measurableSet_Iic

/-- Assumption `(C.1)`: the stochastic process `{X t}` is bounded almost surely under `P`. -/
def AlmostSureBounded {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᵐ ω ∂P, SatisfiesAssumptionB1 (fun t ↦ X t ω)

/-- Defining formula for `AlmostSureBounded`. -/
theorem almostSureBounded_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    AlmostSureBounded P X = (∀ᵐ ω ∂P, SatisfiesAssumptionB1 (fun t ↦ X t ω)) := rfl

/-- Simplification equivalence for `AlmostSureBounded`. -/
@[simp, grind =]
theorem almostSureBounded_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} :
    AlmostSureBounded P X ↔ ∀ᵐ ω ∂P, SatisfiesAssumptionB1 (fun t ↦ X t ω) := Iff.rfl

/-- Assumption `(C.2)`: there is a measurable event `K` of probability `1` such that `f` satisfies
the KL property with a Łojasiewicz desingularizing function at every accumulation point in
`⋃ ω ∈ K, accumPointSet (fun t ↦ X t ω)`. -/
def AlmostSureKL {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ K : Set Ω, MeasurableSet K ∧ P K = 1 ∧
    ∀ xBar ∈ ⋃ ω ∈ K, accumPointSet (fun t ↦ X t ω),
      ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
        SatisfiesKLWithFunAt f xBar η U ϱ

/-- Defining formula for `AlmostSureKL`. -/
theorem almostSureKL_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    AlmostSureKL P f X =
      (∃ K : Set Ω, MeasurableSet K ∧ P K = 1 ∧
        ∀ xBar ∈ ⋃ ω ∈ K, accumPointSet (fun t ↦ X t ω),
          ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
            SatisfiesKLWithFunAt f xBar η U ϱ) := rfl

/-- Simplification equivalence for `AlmostSureKL`. -/
@[simp, grind =]
theorem almostSureKL_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} :
    AlmostSureKL P f X ↔
      ∃ K : Set Ω, MeasurableSet K ∧ P K = 1 ∧
        ∀ xBar ∈ ⋃ ω ∈ K, accumPointSet (fun t ↦ X t ω),
          ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
            SatisfiesKLWithFunAt f xBar η U ϱ := Iff.rfl

/-- `AlmostSureKL P f X` holds if and only if there is a measurable event `K` with `P K = 1`
on every trajectory of which `SatisfiesAssumptionB3 f` holds. -/
theorem almostSureKL_iff_exists_ae_b3 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} :
    AlmostSureKL P f X ↔
      ∃ K : Set Ω, MeasurableSet K ∧ P K = 1 ∧
        ∀ ω ∈ K, SatisfiesAssumptionB3 f (fun t ↦ X t ω) := by
  constructor
  · rintro ⟨K, hKm, hPK, hKL⟩
    refine ⟨K, hKm, hPK, fun ω hω ↦ ?_⟩
    rw [satisfiesAssumptionB3_iff]
    intro xBar hxBar
    exact hKL xBar (Set.mem_biUnion hω hxBar)
  · rintro ⟨K, hKm, hPK, hB3⟩
    refine ⟨K, hKm, hPK, fun xBar hxBar ↦ ?_⟩
    obtain ⟨ω, hω, hxBar'⟩ := Set.mem_iUnion₂.1 hxBar
    exact (satisfiesAssumptionB3_iff.1 (hB3 ω hω)) xBar hxBar'

/-- On any probability space, `AlmostSureKL P f X` is equivalent to `SatisfiesAssumptionB3`
holding `P`-almost surely. -/
theorem almostSureKL_iff_ae_b3 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} :
    AlmostSureKL P f X ↔ ∀ᵐ ω ∂P, SatisfiesAssumptionB3 f (fun t ↦ X t ω) := by
  rw [almostSureKL_iff_exists_ae_b3]
  constructor
  · rintro ⟨K, hKm, hPK, hB3⟩
    have hK_ae : ∀ᵐ ω ∂P, ω ∈ K :=
      mem_ae_iff.2 ((prob_compl_eq_zero_iff hKm).2 hPK)
    exact hK_ae.mono hB3
  · intro hae
    obtain ⟨S, hsub, hSm, hPS⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
    refine ⟨Sᶜ, hSm.compl, ?_, fun ω hω ↦ ?_⟩
    · rw [measure_compl hSm (measure_ne_top P S), hPS, measure_univ, tsub_zero]
    · by_contra hnot
      exact hω (hsub hnot)

/-- Stochastic convergence-rate exponent `Ψ_γ(ω)` as a function of step-size exponent `γ` and
random KL exponent assignment `Θ : Ω → ℝ`. -/
noncomputable def stoRatePsi {Ω : Type*} (γ : ℝ) (Θ : Ω → ℝ) (ω : Ω) : ℝ :=
  if Θ ω < γ / (3 * γ - 1) then 2 * γ - 1
  else if ¬ (Θ ω = 1 / 2 ∧ γ = 1) then (1 - Θ ω) * (1 - γ) / (2 * Θ ω - 1)
  else 0

/-- Defining formula for `stoRatePsi`. -/
theorem stoRatePsi_def {Ω : Type*} (γ : ℝ) (Θ : Ω → ℝ) (ω : Ω) :
    stoRatePsi γ Θ ω =
      if Θ ω < γ / (3 * γ - 1) then 2 * γ - 1
      else if ¬ (Θ ω = 1 / 2 ∧ γ = 1) then (1 - Θ ω) * (1 - γ) / (2 * Θ ω - 1)
      else 0 := rfl

/-- Evaluation rule for `stoRatePsi`. -/
@[simp, grind =]
theorem stoRatePsi_apply {Ω : Type*} (γ : ℝ) (Θ : Ω → ℝ) (ω : Ω) :
    stoRatePsi γ Θ ω =
      if Θ ω < γ / (3 * γ - 1) then 2 * γ - 1
      else if ¬ (Θ ω = 1 / 2 ∧ γ = 1) then (1 - Θ ω) * (1 - γ) / (2 * Θ ω - 1)
      else 0 := rfl

/-- Branch formula for `stoRatePsi` when `Θ ω < γ / (3 * γ - 1)`. -/
theorem stoRatePsi_of_lt {Ω : Type*} {γ : ℝ} {Θ : Ω → ℝ} {ω : Ω}
    (h : Θ ω < γ / (3 * γ - 1)) :
    stoRatePsi γ Θ ω = 2 * γ - 1 := by
  rw [stoRatePsi_apply, ite_eq_left_iff]
  exact fun hnot ↦ absurd h hnot

/-- Branch formula for `stoRatePsi` when `γ / (3 * γ - 1) ≤ Θ ω` and `(Θ ω, γ) ≠ (1 / 2, 1)`. -/
theorem stoRatePsi_of_ge_ne {Ω : Type*} {γ : ℝ} {Θ : Ω → ℝ} {ω : Ω}
    (hge : γ / (3 * γ - 1) ≤ Θ ω) (hne : ¬ (Θ ω = 1 / 2 ∧ γ = 1)) :
    stoRatePsi γ Θ ω = (1 - Θ ω) * (1 - γ) / (2 * Θ ω - 1) := by
  rw [stoRatePsi_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hge.not_gt), ite_eq_left_iff]
  exact fun hnot ↦ absurd hne hnot

/-- Value of `stoRatePsi` in the exceptional case `(Θ ω, γ) = (1 / 2, 1)`. -/
theorem stoRatePsi_of_eq_half_one {Ω : Type*} {γ : ℝ} {Θ : Ω → ℝ} {ω : Ω}
    (hΘ : Θ ω = 1 / 2) (hγ : γ = 1) :
    stoRatePsi γ Θ ω = 0 := by
  rw [stoRatePsi_apply, hΘ, hγ]
  norm_num

/-- Nonnegativity of `stoRatePsi γ Θ ω` when `γ ∈ (1 / 2, 1]` and `Θ ω ∈ [0, 1)`. -/
theorem stoRatePsi_nonneg {Ω : Type*} {γ : ℝ} {Θ : Ω → ℝ} {ω : Ω}
    (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) (hΘ : Θ ω ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ stoRatePsi γ Θ ω := by
  by_cases hlt : Θ ω < γ / (3 * γ - 1)
  · rw [stoRatePsi_of_lt hlt]
    linarith [hγ.1]
  · have hge : γ / (3 * γ - 1) ≤ Θ ω := not_lt.1 hlt
    by_cases hne : ¬ (Θ ω = 1 / 2 ∧ γ = 1)
    · rw [stoRatePsi_of_ge_ne hge hne]
      have h3γ : 0 < 3 * γ - 1 := by linarith [hγ.1]
      have hcrit : 1 / 2 ≤ γ / (3 * γ - 1) := by
        rw [le_div_iff₀ h3γ]
        linarith [hγ.2]
      have hden : 0 ≤ 2 * Θ ω - 1 := by linarith
      exact div_nonneg (mul_nonneg (sub_nonneg.2 hΘ.2.le) (sub_nonneg.2 hγ.2)) hden
    · rw [not_not] at hne
      rw [stoRatePsi_of_eq_half_one hne.1 hne.2]

/-- Asymptotic convergence-rate event
`{ω | limsup (fun t ↦ ENNReal.ofReal ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖)) atTop < ⊤}`. -/
def stoRateEvent {Ω : Type*} {n : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (XStar : Ω → EuclideanSpace ℝ (Fin n)) (Ψ : Ω → ℝ) : Set Ω :=
  {ω | Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖))
    Filter.atTop < ⊤}

/-- Defining formula for `stoRateEvent`. -/
theorem stoRateEvent_def {Ω : Type*} {n : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (XStar : Ω → EuclideanSpace ℝ (Fin n)) (Ψ : Ω → ℝ) :
    stoRateEvent X XStar Ψ =
      {ω | Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖))
        Filter.atTop < ⊤} := rfl

/-- Membership characterization for `stoRateEvent`. -/
@[simp, grind =]
theorem mem_stoRateEvent_iff {Ω : Type*} {n : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {XStar : Ω → EuclideanSpace ℝ (Fin n)} {Ψ : Ω → ℝ} {ω : Ω} :
    ω ∈ stoRateEvent X XStar Ψ ↔
      Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖))
        Filter.atTop < ⊤ := Iff.rfl

/-- Equivalence between membership in `stoRateEvent X XStar Ψ` and the asymptotic bound
`(fun t ↦ ‖X t ω - XStar ω‖) =O[atTop] (fun t ↦ (t : ℝ) ^ (-Ψ ω))`. -/
theorem mem_stoRateEvent_iff_isBigO {Ω : Type*} {n : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {XStar : Ω → EuclideanSpace ℝ (Fin n)} {Ψ : Ω → ℝ} {ω : Ω} :
    ω ∈ stoRateEvent X XStar Ψ ↔
      (fun t : ℕ ↦ ‖X t ω - XStar ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-Ψ ω)) := by
  rw [mem_stoRateEvent_iff]
  let u : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖)
  constructor
  · intro hlt
    have hex : ∃ a : ℝ≥0∞, a < ⊤ ∧ ∀ᶠ t : ℕ in atTop, u t ≤ a := by
      by_contra hnot
      have htop : ⊤ ≤ atTop.limsup u := by
        rw [Filter.limsup_eq]
        refine le_sInf fun a ha ↦ ?_
        by_contra hlt_a
        exact hnot ⟨a, not_le.1 hlt_a, ha⟩
      exact hlt.not_ge htop
    obtain ⟨a, ha_lt, ha_ev⟩ := hex
    have ha_eq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha_lt.ne
    rw [Asymptotics.isBigO_iff]
    refine ⟨a.toReal, ?_⟩
    filter_upwards [ha_ev, eventually_ge_atTop (1 : ℕ)] with t hut ht1
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 ht1
    have hneg_pos : 0 < (t : ℝ) ^ (-Ψ ω) := Real.rpow_pos_of_pos ht_pos _
    have hut' : ENNReal.ofReal ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖) ≤ ENNReal.ofReal a.toReal := by
      simpa only [u, ha_eq] using hut
    have hreal : (t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖ ≤ a.toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hut'
    have hmul := mul_le_mul_of_nonneg_right hreal hneg_pos.le
    have hcancel : (t : ℝ) ^ (-Ψ ω) * (t : ℝ) ^ Ψ ω = 1 := by
      rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos hneg_pos]
    calc ‖X t ω - XStar ω‖
        = ((t : ℝ) ^ (-Ψ ω) * (t : ℝ) ^ Ψ ω) * ‖X t ω - XStar ω‖ := by rw [hcancel, one_mul]
      _ = ((t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖) * (t : ℝ) ^ (-Ψ ω) := by ring
      _ ≤ a.toReal * (t : ℝ) ^ (-Ψ ω) := hmul
  · intro hbig
    obtain ⟨C, _, hC⟩ := Asymptotics.isBigO_iff'.1 hbig
    have hev : ∀ᶠ t : ℕ in atTop, u t ≤ ENNReal.ofReal C := by
      filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with t hCt ht1
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 ht1
      have hpow_pos : 0 < (t : ℝ) ^ Ψ ω := Real.rpow_pos_of_pos ht_pos _
      have hneg_pos : 0 < (t : ℝ) ^ (-Ψ ω) := Real.rpow_pos_of_pos ht_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        abs_of_pos hneg_pos] at hCt
      have hmul := mul_le_mul_of_nonneg_left hCt hpow_pos.le
      have hcancel : (t : ℝ) ^ Ψ ω * (t : ℝ) ^ (-Ψ ω) = 1 := by
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      have hleC : (t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖ ≤ C := by
        calc (t : ℝ) ^ Ψ ω * ‖X t ω - XStar ω‖
            ≤ (t : ℝ) ^ Ψ ω * (C * (t : ℝ) ^ (-Ψ ω)) := hmul
          _ = C * ((t : ℝ) ^ Ψ ω * (t : ℝ) ^ (-Ψ ω)) := by ring
          _ = C := by rw [hcancel, mul_one]
      exact ENNReal.ofReal_le_ofReal hleC
    have hle : atTop.limsup u ≤ ENNReal.ofReal C := by
      rw [Filter.limsup_eq]
      exact sInf_le hev
    exact hle.trans_lt ENNReal.ofReal_lt_top

end MeasurabilityAndAssumptions

/-! ### Sure Weak Convergence for RR and Deterministic Weak Convergence for Shuffled PPM -/

section WeakConvergenceExtensions

/-- Sure weak convergence for Random Reshuffling with measurable random permutations on an
arbitrary measurable space `Ω`. -/
theorem rr_sure_weak_convergence_general {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Ω → Equiv.Perm (Fin N))
    (hσ : ∀ t, Measurable (σ t))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    ∃ FStar : Ω → ℝ,
      Measurable FStar ∧
      (∀ ω, Tendsto (fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α (fun s ↦ σ s ω) t))
        atTop (𝓝 (FStar ω))) ∧
      (∀ ω, Tendsto (fun t ↦
        ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α (fun s ↦ σ s ω) t)‖)
        atTop (𝓝 0)) ∧
      (∀ ω, accumPointSet (fun t ↦ rrIter fComp x₀ α (fun s ↦ σ s ω) t) ⊆
        critSet (finiteSumObj fComp)) := by
  have hpt : ∀ ω : Ω,
      (∃ fStar : ℝ, Tendsto (fun t ↦
        finiteSumObj fComp (rrIter fComp x₀ α (fun s ↦ σ s ω) t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦
        ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α (fun s ↦ σ s ω) t)‖)
        atTop (𝓝 0) ∧
      accumPointSet (fun t ↦ rrIter fComp x₀ α (fun s ↦ σ s ω) t) ⊆
        critSet (finiteSumObj fComp) := fun ω ↦
    rr_weak_convergence hN hA1 x₀ α (fun s ↦ σ s ω) hα_mem hα_div hα_cube
  let FStar : Ω → ℝ := fun ω ↦ (hpt ω).1.choose
  have hF_lim : ∀ ω : Ω,
      Tendsto (fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α (fun s ↦ σ s ω) t))
        atTop (𝓝 (FStar ω)) := fun ω ↦ (hpt ω).1.choose_spec
  have hF_meas : Measurable FStar := by
    have hcont : Continuous (finiteSumObj fComp) := (hA1.differentiable_finiteSumObj).continuous
    refine measurable_of_tendsto_metrizable
      (f := fun t ω ↦ finiteSumObj fComp (rrIter fComp x₀ α (fun s ↦ σ s ω) t))
      (fun t ↦ hcont.measurable.comp (measurable_rrIter_of_measurable fComp x₀ α σ hσ t))
      (tendsto_pi_nhds.2 hF_lim)
  exact ⟨FStar, hF_meas, hF_lim, fun ω ↦ (hpt ω).2.1, fun ω ↦ (hpt ω).2.2⟩

/-- Sure weak convergence for Random Reshuffling on the canonical sample space
`RRSampleSpace N`. -/
theorem rr_sure_weak_convergence {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    ∃ FStar : RRSampleSpace N → ℝ,
      Measurable FStar ∧
      (∀ ω : RRSampleSpace N,
        Tendsto (fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α ω t)) atTop (𝓝 (FStar ω))) ∧
      (∀ ω : RRSampleSpace N,
        Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α ω t)‖)
          atTop (𝓝 0)) ∧
      (∀ ω : RRSampleSpace N,
        accumPointSet (rrIter fComp x₀ α ω) ⊆ critSet (finiteSumObj fComp)) :=
  rr_sure_weak_convergence_general hN hA1 x₀ α (fun t (ω : RRSampleSpace N) ↦ ω t)
    (fun t ↦ measurable_pi_apply t) hα_mem hα_div hα_cube

/-- Eventual-step-size weak convergence for any Shuffled Proximal Point Method trajectory. -/
theorem ppm_weak_convergence_eventually {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hTraj : IsShuffledPPMTrajectory fComp x₀ α σ x)
    (hα_mem : ∃ t₁ ≥ 1, ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∃ fStar : ℝ, Tendsto (fun t ↦ finiteSumObj fComp (x t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (x t)‖) atTop (𝓝 0) ∧
      accumPointSet x ⊆ critSet (finiteSumObj fComp) := by
  obtain ⟨t₁, ht₁, hmem⟩ := hα_mem
  let k : ℕ := t₁ - 1
  let α' : ℕ → ℝ := fun m ↦ α (k + m)
  let σ' : ℕ → Equiv.Perm (Fin N) := fun m ↦ σ (k + m)
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ x (k + m)
  have hmem' : ∀ t ≥ 1, α' t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))) :=
    fun t ht ↦ hmem (k + t) (by omega)
  have hdiv' : ¬ Summable (fun m : ℕ ↦ α' (1 + m)) := by
    intro hs
    exact hα_div ((summable_nat_add_iff k).1 (hs.congr fun m ↦ by
      dsimp only [α']; rw [show k + (1 + m) = m + k + 1 by omega]))
  have hcube' : Summable (fun j : ℕ ↦ α' (1 + j) ^ 3) :=
    ((summable_nat_add_iff k).2 hα_cube).congr fun j ↦ by
      dsimp only [α']; rw [show j + k + 1 = k + (1 + j) by omega]
  have hcube_succ : Summable (fun t : ℕ ↦ α' (t + 1) ^ 3) :=
    hcube'.congr fun t ↦ by rw [add_comm]
  obtain ⟨fMin, hfMin, _⟩ := hA1.exists_common_lower_bound hN (x k)
  let G : ℝ := ppmConstG fComp (x k) fMin L α'
  have hG_nn : 0 ≤ G := ppmConstG_nonneg hN hfMin α'
  have hL : 0 < L := hA1.L_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hκ₁ : 0 < (N : ℝ) / 2 := half_pos hNpos
  have hκ₃ : 0 ≤ 2 * G * L ^ 3 * (N : ℝ) ^ 3 := by positivity
  have hTraj' := hTraj.shift k
  have hdesc_raw := (ppm_approx_descent hN hA1 hfMin hTraj' hmem' hcube_succ).2
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hdesc : ∀ t ≥ 1,
      finiteSumObj fComp (x' t) ≤
        finiteSumObj fComp (x' (t - 1)) -
          ((N : ℝ) / 2) * α' t * ‖gradient (finiteSumObj fComp) (x' (t - 1))‖ ^ 2 -
          ((0 : ℝ) / α' t) * ‖x' t - x' (t - 1)‖ ^ 2 +
          (2 * G * L ^ 3 * (N : ℝ) ^ 3) * α' t ^ 3 := fun t ht ↦ by
    have hαt : 0 < α' t := (hmem' t ht).1
    have hmul : α' t * (Real.sqrt 2 * L * (N : ℝ)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * L * (N : ℝ))).1 (hmem' t ht).2
    have hLNα : L * (N : ℝ) * α' t < 1 := by
      have h1 : Real.sqrt 2 * (L * (N : ℝ) * α' t) ≤ 1 := by linarith
      nlinarith [mul_pos (mul_pos hL hNpos) hαt]
    have hstep_nn : 0 ≤ ((1 - L * (N : ℝ) * α' t) / (2 * (N : ℝ) * α' t)) *
        ‖x' t - x' (t - 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hLNα.le) (by positivity)) (sq_nonneg _)
    have hr := hdesc_raw t ht
    rw [zero_div, zero_mul, sub_zero]
    dsimp only [G]
    linarith
  have hstep : ∃ cStep ≥ 0, ∀ t ≥ 1, ‖x' t - x' (t - 1)‖ ≤ cStep * α' t :=
    ⟨2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * G), by positivity, fun t ht ↦
      ppm_norm_iter_sub_le hN hA1 hfMin hTraj' hmem' hcube_succ ht⟩
  have hα_pos' : ∀ t ≥ 1, 0 < α' t := fun t ht ↦ (hmem' t ht).1
  obtain ⟨_, _, ⟨fStar, hlim_f', _, _⟩, _⟩ :=
    tendsto_obj_of_approx_descent (q := 3) (t₀ := 1) le_rfl (hA1.bddBelow_finiteSumObj hN)
      hκ₁.le le_rfl hκ₃ hα_pos' hcube' hdesc
  obtain ⟨hgrad', hcrit'⟩ :=
    tendsto_norm_gradient_zero_of_approx_descent (q := 3) (t₀ := 1) le_rfl
      (hA1.bddBelow_finiteSumObj hN) hκ₁ le_rfl hκ₃ hL.le (hA1.lipschitz_finiteSumObj hN)
      hα_pos' hdiv' hcube' hdesc hstep
  have hlim_f : Tendsto (fun t ↦ finiteSumObj fComp (x t)) atTop (𝓝 fStar) := by
    rw [← tendsto_add_atTop_iff_nat k]
    exact hlim_f'.congr fun s ↦ by dsimp only [x']; rw [add_comm k s]
  have hgrad : Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (x t)‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat k]
    exact hgrad'.congr fun s ↦ by dsimp only [x']; rw [add_comm k s]
  have hcrit : accumPointSet x ⊆ critSet (finiteSumObj fComp) := by
    rw [← accumPointSet_shift x k]
    simpa only [x', add_comm k] using hcrit'
  exact ⟨⟨fStar, hlim_f⟩, hgrad, hcrit⟩

/-- Weak convergence for any Shuffled Proximal Point Method trajectory under diminishing step
sizes. -/
theorem ppm_weak_convergence {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hTraj : IsShuffledPPMTrajectory fComp x₀ α σ x)
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∃ fStar : ℝ, Tendsto (fun t ↦ finiteSumObj fComp (x t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (x t)‖) atTop (𝓝 0) ∧
      accumPointSet x ⊆ critSet (finiteSumObj fComp) :=
  ppm_weak_convergence_eventually hN hA1 hTraj ⟨1, le_refl 1, hα_mem⟩ hα_div hα_cube

end WeakConvergenceExtensions

/-! ### Almost Sure Strong Convergence and Rates for RR and Shuffled PPM -/

section AlmostSureRates

private lemma measurable_limit_crit_and_sto_rate_of_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : ∀ t, Measurable (X t))
    {E : Set Ω} (hE_meas : MeasurableSet E) (hPE : P E = 1)
    {α γ : ℝ} (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hpt : ∀ ω ∈ E, ∃ xStar ∈ critSet f,
      Tendsto (fun t ↦ X t ω) atTop (𝓝 xStar) ∧
      ∀ θ : ℝ, HasKLExponentAt f xStar θ →
        (θ < γ / (3 * γ - 1) →
          (fun t : ℕ ↦ ‖X t ω - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
        (γ / (3 * γ - 1) ≤ θ → γ < 1 →
          (fun t : ℕ ↦ ‖X t ω - xStar‖) =O[atTop]
            (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - θ) * (1 - γ) / (2 * θ - 1))))) ∧
        (∀ C : ℝ, θ = 1 / 2 → γ = 1 →
          HasKLExponentWithConstAt f xStar (1 / 2) C → 2 * C ^ 2 / (N : ℝ) < α →
          (fun t : ℕ ↦ ‖X t ω - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ)))) :
    ∃ XStar : Ω → EuclideanSpace ℝ (Fin n),
      Measurable XStar ∧
      (∀ ω, XStar ω ∈ critSet f) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (XStar ω))) ∧
      (∀ Θ : Ω → ℝ,
        (∀ᵐ ω ∂P, HasKLExponentAt f (XStar ω) (Θ ω)) →
        (∀ᵐ ω ∂P, ω ∈ stoRateEvent X XStar (stoRatePsi γ Θ)) ∧
          P (stoRateEvent X XStar (stoRatePsi γ Θ)) = 1) ∧
      (γ = 1 → ∀ᵐ ω ∂P, ∀ C : ℝ,
        HasKLExponentWithConstAt f (XStar ω) (1 / 2) C →
        2 * C ^ 2 / (N : ℝ) < α →
        (fun t : ℕ ↦ ‖X t ω - XStar ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  classical
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty] at hPE
    exact zero_ne_one hPE
  obtain ⟨ω₀, hω₀⟩ := hE_ne
  let x₀Star : EuclideanSpace ℝ (Fin n) := (hpt ω₀ hω₀).choose
  have hx₀Star_crit : x₀Star ∈ critSet f := (hpt ω₀ hω₀).choose_spec.1
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ if ω ∈ E then X t ω else x₀Star
  let XStar : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ if h : ω ∈ E then (hpt ω h).choose else x₀Star
  have hY_meas : ∀ t : ℕ, Measurable (Y t) :=
    fun t ↦ (hX_meas t).ite hE_meas measurable_const
  have hY_lim : ∀ ω : Ω, Tendsto (fun t ↦ Y t ω) atTop (𝓝 (XStar ω)) := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Y, XStar]
      split_ifs
      exact (hpt ω hω).choose_spec.2.1
    · simp only [Y, XStar]
      split_ifs
      exact tendsto_const_nhds
  have hXStar_meas : Measurable XStar :=
    measurable_of_tendsto_metrizable hY_meas (tendsto_pi_nhds.2 hY_lim)
  have hXStar_crit : ∀ ω : Ω, XStar ω ∈ critSet f := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [XStar, dite_eq_left hω]
      exact (hpt ω hω).choose_spec.1
    · simp only [XStar, dite_eq_right hω]
      exact hx₀Star_crit
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E :=
    mem_ae_iff.2 ((prob_compl_eq_zero_iff hE_meas).2 hPE)
  have hX_ae_lim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (XStar ω)) := by
    filter_upwards [hE_ae] with ω hω
    simp only [XStar, dite_eq_left hω]
    exact (hpt ω hω).choose_spec.2.1
  refine ⟨XStar, hXStar_meas, hXStar_crit, hX_ae_lim, ?_, ?_⟩
  · intro Θ hΘ
    have hG_ae : ∀ᵐ ω ∂P, ω ∈ stoRateEvent X XStar (stoRatePsi γ Θ) := by
      filter_upwards [hE_ae, hΘ] with ω hω hKL_ω
      have hspec := (hpt ω hω).choose_spec
      have hXStar_eq : XStar ω = (hpt ω hω).choose := by simp only [XStar, dite_eq_left hω]
      have hlim_ω : Tendsto (fun t ↦ X t ω) atTop (𝓝 (XStar ω)) := hXStar_eq ▸ hspec.2.1
      have hrate := hspec.2.2 (Θ ω) (hXStar_eq ▸ hKL_ω)
      rw [mem_stoRateEvent_iff_isBigO]
      by_cases hlt : Θ ω < γ / (3 * γ - 1)
      · rw [stoRatePsi_of_lt hlt]
        simpa only [hXStar_eq] using hrate.1 hlt
      · have hge : γ / (3 * γ - 1) ≤ Θ ω := not_lt.1 hlt
        rcases lt_or_eq_of_le hγ.2 with hγlt | rfl
        · have hne : ¬ (Θ ω = 1 / 2 ∧ γ = 1) := fun hc ↦ hγlt.ne hc.2
          rw [stoRatePsi_of_ge_ne hge hne]
          simpa only [hXStar_eq] using hrate.2.1 hge hγlt
        · have hpsi0 : stoRatePsi 1 Θ ω = 0 := by
            by_cases hhalf : Θ ω = 1 / 2
            · exact stoRatePsi_of_eq_half_one hhalf rfl
            · rw [stoRatePsi_of_ge_ne hge (fun hc ↦ hhalf hc.1)]
              ring
          rw [hpsi0, neg_zero, Asymptotics.isBigO_iff]
          refine ⟨1, ?_⟩
          have hnorm0 : Tendsto (fun t ↦ ‖X t ω - XStar ω‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.1 hlim_ω
          filter_upwards [hnorm0.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)]
            with t ht _
          rw [Real.rpow_zero, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
            norm_one, mul_one]
          exact ht
    have hGc : P (stoRateEvent X XStar (stoRatePsi γ Θ))ᶜ = 0 := ae_iff.1 hG_ae
    have hG_ge : 1 ≤ P (stoRateEvent X XStar (stoRatePsi γ Θ)) := by
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P (stoRateEvent X XStar (stoRatePsi γ Θ) ∪
              (stoRateEvent X XStar (stoRatePsi γ Θ))ᶜ) := by rw [Set.union_compl_self]
        _ ≤ P (stoRateEvent X XStar (stoRatePsi γ Θ)) +
              P (stoRateEvent X XStar (stoRatePsi γ Θ))ᶜ := measure_union_le _ _
        _ = P (stoRateEvent X XStar (stoRatePsi γ Θ)) := by rw [hGc, add_zero]
    exact ⟨hG_ae, le_antisymm prob_le_one hG_ge⟩
  · intro hγ1
    filter_upwards [hE_ae] with ω hω C hKLc hC
    have hspec := (hpt ω hω).choose_spec
    have hXStar_eq : XStar ω = (hpt ω hω).choose := by simp only [XStar, dite_eq_left hω]
    have hKL : HasKLExponentAt f (hpt ω hω).choose (1 / 2) := ⟨C, hKLc.2.1, hXStar_eq ▸ hKLc⟩
    simpa only [hXStar_eq] using
      (hspec.2.2 (1 / 2) hKL).2.2 C rfl hγ1 (hXStar_eq ▸ hKLc) hC

private lemma measurableSet_and_prob_one_b1_inter_kl
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : ∀ t, Measurable (X t))
    (hC1 : AlmostSureBounded P X) (hC2 : AlmostSureKL P f X) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
      ∀ ω ∈ E, SatisfiesAssumptionB1 (fun t ↦ X t ω) ∧
        SatisfiesAssumptionB3 f (fun t ↦ X t ω) := by
  let B₁ : Set Ω := {ω | SatisfiesAssumptionB1 (fun t ↦ X t ω)}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_satisfiesAssumptionB1 hX_meas
  have hB₁_prob : P B₁ = 1 := by
    have hBc : P B₁ᶜ = 0 := mem_ae_iff.1 (almostSureBounded_iff.1 hC1)
    exact (prob_compl_eq_zero_iff hB₁_meas).1 hBc
  obtain ⟨K, hK_meas, hK_prob, hB3⟩ := almostSureKL_iff_exists_ae_b3.1 hC2
  refine ⟨B₁ ∩ K, hB₁_meas.inter hK_meas, ?_, fun ω ⟨hω1, hω2⟩ ↦ ⟨hω1, hB3 ω hω2⟩⟩
  have hB₁c : P B₁ᶜ = 0 := (prob_compl_eq_zero_iff hB₁_meas).2 hB₁_prob
  have hKc : P Kᶜ = 0 := (prob_compl_eq_zero_iff hK_meas).2 hK_prob
  have hic : P (B₁ ∩ K)ᶜ = 0 := by
    rw [Set.compl_inter]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hB₁c, hKc, add_zero])) bot_le
  exact (prob_compl_eq_zero_iff (hB₁_meas.inter hK_meas)).1 hic

/-- Almost sure strong convergence and polynomial convergence rates for Random Reshuffling on an
arbitrary probability space `(Ω, P)` with measurable random permutations. -/
theorem rr_sto_convergence_rate_general {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : ℕ → Ω → Equiv.Perm (Fin N))
    (hσ : ∀ t, Measurable (σ t))
    (hC1 : AlmostSureBounded P (fun t ω ↦ rrIter fComp x₀ (polyStepSchedule α β γ)
      (fun s ↦ σ s ω) t))
    (hC2 : AlmostSureKL P (finiteSumObj fComp)
      (fun t ω ↦ rrIter fComp x₀ (polyStepSchedule α β γ) (fun s ↦ σ s ω) t))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ XStar : Ω → EuclideanSpace ℝ (Fin n),
      Measurable XStar ∧
      (∀ ω, XStar ω ∈ critSet (finiteSumObj fComp)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ rrIter fComp x₀ (polyStepSchedule α β γ) (fun s ↦ σ s ω) t)
        atTop (𝓝 (XStar ω))) ∧
      (∀ Θ : Ω → ℝ,
        (∀ᵐ ω ∂P, HasKLExponentAt (finiteSumObj fComp) (XStar ω) (Θ ω)) →
        (∀ᵐ ω ∂P, ω ∈ stoRateEvent
          (fun t ω ↦ rrIter fComp x₀ (polyStepSchedule α β γ) (fun s ↦ σ s ω) t)
          XStar (stoRatePsi γ Θ)) ∧
        P (stoRateEvent
          (fun t ω ↦ rrIter fComp x₀ (polyStepSchedule α β γ) (fun s ↦ σ s ω) t)
          XStar (stoRatePsi γ Θ)) = 1) ∧
      (γ = 1 → ∀ᵐ ω ∂P, ∀ C : ℝ,
        HasKLExponentWithConstAt (finiteSumObj fComp) (XStar ω) (1 / 2) C →
        2 * C ^ 2 / (N : ℝ) < α →
        (fun t : ℕ ↦ ‖rrIter fComp x₀ (polyStepSchedule α β γ) (fun s ↦ σ s ω) t - XStar ω‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hX_meas : ∀ t, Measurable
      (fun ω ↦ rrIter fComp x₀ (polyStepSchedule α β γ) (fun s ↦ σ s ω) t) :=
    measurable_rrIter_of_measurable fComp x₀ (polyStepSchedule α β γ) σ hσ
  obtain ⟨E, hE_meas, hPE, hE_prop⟩ := measurableSet_and_prob_one_b1_inter_kl hX_meas hC1 hC2
  refine measurable_limit_crit_and_sto_rate_of_pointwise hX_meas hE_meas hPE hγ fun ω hω ↦ ?_
  obtain ⟨hB1, hB3⟩ := hE_prop ω hω
  exact (rr_convergence_rate_polyStepSchedule hN hA1 x₀ (fun s ↦ σ s ω) hB1 hB3 hα hβ hγ).2.2

/-- Almost sure strong convergence and polynomial convergence rates for Random Reshuffling on the
canonical sample space `(RRSampleSpace N, rrUniformMeasure N)`. -/
theorem rr_sto_convergence_rate {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hC1 : AlmostSureBounded (rrUniformMeasure N)
      (fun t (ω : RRSampleSpace N) ↦ rrIter fComp x₀ (polyStepSchedule α β γ) ω t))
    (hC2 : AlmostSureKL (rrUniformMeasure N) (finiteSumObj fComp)
      (fun t (ω : RRSampleSpace N) ↦ rrIter fComp x₀ (polyStepSchedule α β γ) ω t))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ XStar : RRSampleSpace N → EuclideanSpace ℝ (Fin n),
      Measurable XStar ∧
      (∀ ω : RRSampleSpace N, XStar ω ∈ critSet (finiteSumObj fComp)) ∧
      (∀ᵐ ω ∂(rrUniformMeasure N),
        Tendsto (fun t ↦ rrIter fComp x₀ (polyStepSchedule α β γ) ω t) atTop (𝓝 (XStar ω))) ∧
      (∀ Θ : RRSampleSpace N → ℝ,
        (∀ᵐ ω ∂(rrUniformMeasure N), HasKLExponentAt (finiteSumObj fComp) (XStar ω) (Θ ω)) →
        (∀ᵐ ω ∂(rrUniformMeasure N), ω ∈ stoRateEvent
          (fun t (ω : RRSampleSpace N) ↦ rrIter fComp x₀ (polyStepSchedule α β γ) ω t)
          XStar (stoRatePsi γ Θ)) ∧
        rrUniformMeasure N (stoRateEvent
          (fun t (ω : RRSampleSpace N) ↦ rrIter fComp x₀ (polyStepSchedule α β γ) ω t)
          XStar (stoRatePsi γ Θ)) = 1) ∧
      (γ = 1 → ∀ᵐ ω ∂(rrUniformMeasure N), ∀ C : ℝ,
        HasKLExponentWithConstAt (finiteSumObj fComp) (XStar ω) (1 / 2) C →
        2 * C ^ 2 / (N : ℝ) < α →
        (fun t : ℕ ↦ ‖rrIter fComp x₀ (polyStepSchedule α β γ) ω t - XStar ω‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) :=
  rr_sto_convergence_rate_general (rrUniformMeasure N) hN hA1 x₀
    (fun t (ω : RRSampleSpace N) ↦ ω t) (fun t ↦ measurable_pi_apply t) hC1 hC2 hα hβ hγ

/-- Almost sure strong convergence and polynomial convergence rates for any measurable Shuffled
Proximal Point Method process on a probability space `(Ω, P)`. -/
theorem ppm_sto_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (σ : ℕ → Ω → Equiv.Perm (Fin N)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hX_meas : ∀ t, Measurable (X t))
    (hTraj : ∀ ω, IsShuffledPPMTrajectory fComp x₀ (polyStepSchedule α β γ)
      (fun s ↦ σ s ω) (fun t ↦ X t ω))
    (hC1 : AlmostSureBounded P X) (hC2 : AlmostSureKL P (finiteSumObj fComp) X)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ XStar : Ω → EuclideanSpace ℝ (Fin n),
      Measurable XStar ∧
      (∀ ω, XStar ω ∈ critSet (finiteSumObj fComp)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (XStar ω))) ∧
      (∀ Θ : Ω → ℝ,
        (∀ᵐ ω ∂P, HasKLExponentAt (finiteSumObj fComp) (XStar ω) (Θ ω)) →
        (∀ᵐ ω ∂P, ω ∈ stoRateEvent X XStar (stoRatePsi γ Θ)) ∧
          P (stoRateEvent X XStar (stoRatePsi γ Θ)) = 1) ∧
      (γ = 1 → ∀ᵐ ω ∂P, ∀ C : ℝ,
        HasKLExponentWithConstAt (finiteSumObj fComp) (XStar ω) (1 / 2) C →
        2 * C ^ 2 / (N : ℝ) < α →
        (fun t : ℕ ↦ ‖X t ω - XStar ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  obtain ⟨E, hE_meas, hPE, hE_prop⟩ := measurableSet_and_prob_one_b1_inter_kl hX_meas hC1 hC2
  refine measurable_limit_crit_and_sto_rate_of_pointwise hX_meas hE_meas hPE hγ fun ω hω ↦ ?_
  obtain ⟨hB1, hB3⟩ := hE_prop ω hω
  exact (ppm_convergence_and_rate_polyStepSchedule hN hA1 (hTraj ω) hB1 hB3 hα hβ hγ).2.2

/-- Almost sure strong convergence and polynomial convergence rates for the canonical Shuffled
Proximal Point Method iterates `shuffledPPMIter` on `(RRSampleSpace N, rrUniformMeasure N)`. -/
theorem ppm_sto_convergence_rate_canonical {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hC1 : AlmostSureBounded (rrUniformMeasure N)
      (fun t (ω : RRSampleSpace N) ↦ shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t))
    (hC2 : AlmostSureKL (rrUniformMeasure N) (finiteSumObj fComp)
      (fun t (ω : RRSampleSpace N) ↦ shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ XStar : RRSampleSpace N → EuclideanSpace ℝ (Fin n),
      Measurable XStar ∧
      (∀ ω : RRSampleSpace N, XStar ω ∈ critSet (finiteSumObj fComp)) ∧
      (∀ᵐ ω ∂(rrUniformMeasure N),
        Tendsto (fun t ↦ shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t)
          atTop (𝓝 (XStar ω))) ∧
      (∀ Θ : RRSampleSpace N → ℝ,
        (∀ᵐ ω ∂(rrUniformMeasure N), HasKLExponentAt (finiteSumObj fComp) (XStar ω) (Θ ω)) →
        (∀ᵐ ω ∂(rrUniformMeasure N), ω ∈ stoRateEvent
          (fun t (ω : RRSampleSpace N) ↦ shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t)
          XStar (stoRatePsi γ Θ)) ∧
        rrUniformMeasure N (stoRateEvent
          (fun t (ω : RRSampleSpace N) ↦ shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t)
          XStar (stoRatePsi γ Θ)) = 1) ∧
      (γ = 1 → ∀ᵐ ω ∂(rrUniformMeasure N), ∀ C : ℝ,
        HasKLExponentWithConstAt (finiteSumObj fComp) (XStar ω) (1 / 2) C →
        2 * C ^ 2 / (N : ℝ) < α →
        (fun t : ℕ ↦ ‖shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t - XStar ω‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) :=
  ppm_sto_convergence_rate (rrUniformMeasure N) hN hA1 x₀
    (fun t (ω : RRSampleSpace N) ↦ ω t)
    (fun t (ω : RRSampleSpace N) ↦ shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) ω t)
    (fun t ↦ measurable_shuffledPPMIter fComp x₀ (polyStepSchedule α β γ) t)
    (fun ω ↦ isShuffledPPMTrajectory_shuffledPPMIter (α := polyStepSchedule α β γ) hA1 x₀
      (fun _ ht ↦ polyStepSchedule_pos (γ := γ) hα hβ ht) ω)
    hC1 hC2 hα hβ hγ

end AlmostSureRates

/-! ### 2D Nonconvex Joint Non-Vacuity Witness -/

section NonconvexJointWitness

/-- Explicit 2D nonconvex finite-sum component functions (`n = 2`, `N = 2`):
`f₀(x) = (1 / 4) * ‖x‖ ^ 2 + 2 * (1 - cos(x₀))` and
`f₁(x) = (1 / 4) * ‖x‖ ^ 2 + 2 * (1 - cos(x₁))`. -/
noncomputable def nonconvexWitnessComp (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  if i = 0 then (1 / 4 : ℝ) * ‖x‖ ^ 2 + 2 * (1 - Real.cos (x 0))
  else (1 / 4 : ℝ) * ‖x‖ ^ 2 + 2 * (1 - Real.cos (x 1))

/-- Defining formula for `nonconvexWitnessComp`. -/
theorem nonconvexWitnessComp_def (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    nonconvexWitnessComp x i =
      if i = 0 then (1 / 4 : ℝ) * ‖x‖ ^ 2 + 2 * (1 - Real.cos (x 0))
      else (1 / 4 : ℝ) * ‖x‖ ^ 2 + 2 * (1 - Real.cos (x 1)) := rfl

/-- Uniform coordinate evaluation formula for `nonconvexWitnessComp`. -/
@[simp, grind =]
theorem nonconvexWitnessComp_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    nonconvexWitnessComp x i = (1 / 4 : ℝ) * ‖x‖ ^ 2 + 2 * (1 - Real.cos (x i)) := by
  rw [nonconvexWitnessComp_def]
  fin_cases i <;> simp

private lemma nonconvexWitness_finiteSumObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    finiteSumObj nonconvexWitnessComp x =
      (1 / 4 : ℝ) * ‖x‖ ^ 2 + (1 - Real.cos (x 0)) + (1 - Real.cos (x 1)) := by
  rw [finiteSumObj_apply, Fin.sum_univ_two, nonconvexWitnessComp_apply, nonconvexWitnessComp_apply]
  push_cast
  ring

private lemma hasGradientAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (PiLp.single 2 i (1 : ℝ)) x := by
  have hinner : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (PiLp.single 2 i (1 : ℝ))) := by
    funext z
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp
  rw [hinner, hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (PiLp.single 2 i (1 : ℝ))).hasFDerivAt

private lemma hasGradientAt_nonconvexWitnessComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ nonconvexWitnessComp z i)
      ((1 / 2 : ℝ) • x + (2 * Real.sin (x i)) • PiLp.single 2 i (1 : ℝ)) x := by
  have hfun : (fun z ↦ nonconvexWitnessComp z i) =
      fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2 + 2 * (1 - Real.cos (z i)) := by
    funext z; exact nonconvexWitnessComp_apply z i
  rw [hfun]
  have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 4 : ℝ)
  have htrig1d : HasDerivAt (fun u : ℝ ↦ 2 * (1 - Real.cos u)) (2 * Real.sin (x i)) (x i) := by
    have hc := ((Real.hasDerivAt_cos (x i)).const_sub 1).const_mul 2
    convert hc using 1
    ring
  have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z i : ℝ))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (PiLp.single 2 i (1 : ℝ))) x :=
    (hasGradientAt_coord i x).hasFDerivAt
  have htrig := htrig1d.comp_hasFDerivAt x hcoord
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) * ‖z‖ ^ 2 + 2 * (1 - Real.cos (z i)))
      ((1 / 4 : ℝ) • (2 • innerSL ℝ x) +
        (2 * Real.sin (x i)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (PiLp.single 2 i (1 : ℝ))) x :=
    hq.add htrig
  have hg := hsum.hasGradientAt
  convert hg using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_add, map_smul, map_smul]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  ring

private lemma gradient_nonconvexWitnessComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ nonconvexWitnessComp z i) x =
      (1 / 2 : ℝ) • x + (2 * Real.sin (x i)) • PiLp.single 2 i (1 : ℝ) :=
  (hasGradientAt_nonconvexWitnessComp i x).gradient

private lemma gradient_nonconvexWitness_finiteSumObj_apply
    (hA1 : SatisfiesAssumptionA1 nonconvexWitnessComp (5 / 2))
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    gradient (finiteSumObj nonconvexWitnessComp) x j = (1 / 2 : ℝ) * x j + Real.sin (x j) := by
  rw [hA1.gradient_finiteSumObj x, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    PiLp.add_apply, gradient_nonconvexWitnessComp 0 x, gradient_nonconvexWitnessComp 1 x]
  fin_cases j <;> simp <;> ring

/-- Neither the finite-sum objective `finiteSumObj nonconvexWitnessComp` nor its first component
`x ↦ nonconvexWitnessComp x 0` is globally convex on `ℝ²`. -/
theorem nonconvexWitnessComp_not_convexOn :
    ¬ ConvexOn ℝ Set.univ (finiteSumObj nonconvexWitnessComp) ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ nonconvexWitnessComp x 0) := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 2, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[3 * Real.pi / 2, 0]
  let m : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi, 0]
  have hmid : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = m := by
    ext j; fin_cases j <;> simp [u, v, m]; ring
  have hu_norm : ‖u‖ ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
  have hv_norm : ‖v‖ ^ 2 = (3 * Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [v]
  have hm_norm : ‖m‖ ^ 2 = Real.pi ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [m]
  have hcos_3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
    ring
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  constructor
  · intro hconv
    have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul, nonconvexWitness_finiteSumObj_apply m,
      nonconvexWitness_finiteSumObj_apply u, nonconvexWitness_finiteSumObj_apply v,
      hu_norm, hv_norm, hm_norm] at hineq
    change _ ≤ _ at hineq
    change (1 / 4 : ℝ) * Real.pi ^ 2 + (1 - Real.cos Real.pi) + (1 - Real.cos 0) ≤
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Real.pi / 2) ^ 2 + (1 - Real.cos (Real.pi / 2)) +
        (1 - Real.cos 0)) + (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (3 * Real.pi / 2) ^ 2 +
        (1 - Real.cos (3 * Real.pi / 2)) + (1 - Real.cos 0)) at hineq
    rw [Real.cos_pi_div_two, hcos_3pi2, Real.cos_pi, Real.cos_zero] at hineq
    linarith
  · intro hconv
    have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hineq
    dsimp only at hineq
    rw [nonconvexWitnessComp_apply m 0, nonconvexWitnessComp_apply u 0,
      nonconvexWitnessComp_apply v 0, hu_norm, hv_norm, hm_norm] at hineq
    change (1 / 4 : ℝ) * Real.pi ^ 2 + 2 * (1 - Real.cos Real.pi) ≤
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Real.pi / 2) ^ 2 + 2 * (1 - Real.cos (Real.pi / 2))) +
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (3 * Real.pi / 2) ^ 2 +
          2 * (1 - Real.cos (3 * Real.pi / 2))) at hineq
    rw [Real.cos_pi_div_two, hcos_3pi2, Real.cos_pi] at hineq
    linarith

/-- `nonconvexWitnessComp` satisfies Assumption `(A.1)` with Lipschitz constant `L = 5 / 2`. -/
theorem nonconvexWitnessComp_satisfiesA1 :
    SatisfiesAssumptionA1 nonconvexWitnessComp (5 / 2) := by
  rw [satisfiesAssumptionA1_iff]
  refine ⟨by norm_num, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · exact fun x ↦ (hasGradientAt_nonconvexWitnessComp i x).differentiableAt
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [nonconvexWitnessComp_apply]
    have hcos : 0 ≤ 1 - Real.cos (x i) := sub_nonneg.2 (Real.cos_le_one _)
    positivity
  · intro x y
    rw [gradient_nonconvexWitnessComp i x, gradient_nonconvexWitnessComp i y]
    let gx : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • x + (2 * Real.sin (x i)) • PiLp.single 2 i (1 : ℝ)
    let gy : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • y + (2 * Real.sin (y i)) • PiLp.single 2 i (1 : ℝ)
    change ‖gx - gy‖ ≤ (5 / 2 : ℝ) * ‖x - y‖
    have hdiff_sq : ‖gx - gy‖ ^ 2 ≤ ((5 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
      have hcoord : ∀ j : Fin 2, (gx j - gy j) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 * (x j - y j) ^ 2 := fun j ↦ by
        have hsin : |Real.sin (x i) - Real.sin (y i)| ≤ |x i - y i| := by
          have hid : Real.sin (x i) - Real.sin (y i) =
              2 * Real.sin ((x i - y i) / 2) * Real.cos ((x i + y i) / 2) := by
            simpa using Real.sin_sub_sin (x i) (y i)
          rw [hid, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |Real.sin ((x i - y i) / 2)| * |Real.cos ((x i + y i) / 2)|
              ≤ 2 * |Real.sin ((x i - y i) / 2)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ ≤ 2 * |(x i - y i) / 2| * 1 := by
                have h1 : |Real.sin ((x i - y i) / 2)| ≤ |(x i - y i) / 2| := Real.abs_sin_le_abs
                linarith
            _ = |x i - y i| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        by_cases hj : j = i
        · subst hj
          have habs : |(1 / 2 : ℝ) * (x j - y j) + 2 * (Real.sin (x j) - Real.sin (y j))| ≤
              (5 / 2 : ℝ) * |x j - y j| :=
            (abs_add_le _ _).trans (by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs, mul_pow, sq_abs] at hsq
          have hgj : gx j - gy j =
              (1 / 2 : ℝ) * (x j - y j) + 2 * (Real.sin (x j) - Real.sin (y j)) := by
            simp only [gx, gy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              PiLp.single_eq_same, mul_one]
            ring
          rwa [hgj]
        · have hgj : gx j - gy j = (1 / 2 : ℝ) * (x j - y j) := by
            simp only [gx, gy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              PiLp.single_eq_of_ne 2 hj]
            ring
          rw [hgj, mul_pow]
          nlinarith [sq_nonneg (x j - y j)]
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [PiLp.sub_apply]
      exact hcoord j
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hdiff_sq

private lemma half_add_sin_eq_zero_iff {u : ℝ} : (1 / 2 : ℝ) * u + Real.sin u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsin : Real.sin u = -(1 / 2 : ℝ) * u := by linarith
    have habs : |u| ≤ 2 := by
      have h1 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      rw [hsin, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · have hpos : 0 < -u := neg_pos.2 hlt
      have hlt_pi : -u < Real.pi := by
        have hle : -u ≤ 2 := by linarith [abs_of_neg hlt]
        linarith [Real.pi_gt_three]
      have hs : 0 < Real.sin (-u) := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
      rw [Real.sin_neg, hsin] at hs
      linarith
    · rfl
    · have hlt_pi : u < Real.pi := by
        have hle : u ≤ 2 := by linarith [abs_of_pos hgt]
        linarith [Real.pi_gt_three]
      have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi
      linarith
  · rintro rfl; simp

/-- The critical set of `finiteSumObj nonconvexWitnessComp` is `{0}`. -/
theorem nonconvexWitnessComp_critSet :
    critSet (finiteSumObj nonconvexWitnessComp) = {0} := by
  ext x
  rw [mem_critSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hg
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) hg
    rw [gradient_nonconvexWitness_finiteSumObj_apply nonconvexWitnessComp_satisfiesA1 x j,
      PiLp.zero_apply] at hj
    exact half_add_sin_eq_zero_iff.1 hj
  · rintro rfl
    ext j
    rw [gradient_nonconvexWitness_finiteSumObj_apply nonconvexWitnessComp_satisfiesA1 0 j]
    simp

/-- `finiteSumObj nonconvexWitnessComp` satisfies the KL inequality at `0` with exponent `1 / 2`
and multiplier `2 * Real.sqrt 3`. -/
theorem nonconvexWitnessComp_hasKLExponent :
    HasKLExponentWithConstAt (finiteSumObj nonconvexWitnessComp) 0 (1 / 2) (2 * Real.sqrt 3) := by
  rw [hasKLExponentWithConstAt_iff_ineq]
  refine ⟨⟨by norm_num, by norm_num⟩, by positivity, ⊤, ENNReal.zero_lt_top,
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.ball_mem_nhds 0 zero_lt_one, ?_⟩
  intro x hx _ _
  have h1d : ∀ u : ℝ, |u| ≤ 1 →
      (1 / 4 : ℝ) * u ^ 2 + (1 - Real.cos u) ≤ 3 * ((1 / 2 : ℝ) * u + Real.sin u) ^ 2 := by
    intro u hu
    have hcos : 1 - Real.cos u ≤ u ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
    have hu_sq : (1 / 4 : ℝ) * u ^ 2 ≤ ((1 / 2 : ℝ) * u + Real.sin u) ^ 2 := by
      rcases le_total 0 u with hu0 | hu0
      · have hu1 : u ≤ 1 := (le_abs_self u).trans hu
        have hpi : u ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 hpi
        nlinarith
      · have hu1 : -u ≤ 1 := (neg_le_abs u).trans hu
        have hpi : -u ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hs : 0 ≤ Real.sin (-u) := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hu0) hpi
        rw [Real.sin_neg] at hs
        nlinarith
    linarith
  have hcoord_le : ∀ j : Fin 2, |x j| ≤ 1 := fun j ↦ by
    have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hj_sq : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
    have hsq1 : (x j) ^ 2 ≤ 1 ^ 2 := hj_sq.trans (by nlinarith [norm_nonneg x])
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq1 zero_le_one)
  have hf0 : finiteSumObj nonconvexWitnessComp 0 = 0 := by
    rw [nonconvexWitness_finiteSumObj_apply]
    simp
  have hfx_nn : 0 ≤ finiteSumObj nonconvexWitnessComp x := by
    rw [nonconvexWitness_finiteSumObj_apply]
    have h0 : 0 ≤ 1 - Real.cos (x 0) := sub_nonneg.2 (Real.cos_le_one _)
    have h1 : 0 ≤ 1 - Real.cos (x 1) := sub_nonneg.2 (Real.cos_le_one _)
    positivity
  have hsum_ineq : finiteSumObj nonconvexWitnessComp x ≤
      3 * ‖gradient (finiteSumObj nonconvexWitnessComp) x‖ ^ 2 := by
    rw [nonconvexWitness_finiteSumObj_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      gradient_nonconvexWitness_finiteSumObj_apply nonconvexWitnessComp_satisfiesA1 x 0,
      gradient_nonconvexWitness_finiteSumObj_apply nonconvexWitnessComp_satisfiesA1 x 1]
    have h0 := h1d (x 0) (hcoord_le 0)
    have h1 := h1d (x 1) (hcoord_le 1)
    linarith
  have hsq : |finiteSumObj nonconvexWitnessComp x - finiteSumObj nonconvexWitnessComp 0| ≤
      (2 * Real.sqrt 3 * (1 - 1 / 2 : ℝ) *
        ‖gradient (finiteSumObj nonconvexWitnessComp) x‖) ^ 2 := by
    rw [hf0, sub_zero, abs_of_nonneg hfx_nn]
    calc finiteSumObj nonconvexWitnessComp x
        ≤ 3 * ‖gradient (finiteSumObj nonconvexWitnessComp) x‖ ^ 2 := hsum_ineq
      _ = (2 * Real.sqrt 3 * (1 - 1 / 2 : ℝ) *
            ‖gradient (finiteSumObj nonconvexWitnessComp) x‖) ^ 2 := by
          rw [show (2 * Real.sqrt 3 * (1 - 1 / 2 : ℝ) *
                ‖gradient (finiteSumObj nonconvexWitnessComp) x‖) ^ 2 =
              (Real.sqrt 3) ^ 2 * ‖gradient (finiteSumObj nonconvexWitnessComp) x‖ ^ 2 by ring,
            Real.sq_sqrt (by norm_num)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  exact ⟨by positivity, hsq⟩

private lemma nonconvexWitnessComp_b1_b3_of_shifted_bdd
    {X : ℕ → EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hbdd : ∃ C : ℝ, ∀ s : ℕ, finiteSumObj nonconvexWitnessComp (X (k + s)) ≤ C)
    (hcrit : accumPointSet X ⊆ critSet (finiteSumObj nonconvexWitnessComp)) :
    SatisfiesAssumptionB1 X ∧ SatisfiesAssumptionB3 (finiteSumObj nonconvexWitnessComp) X := by
  obtain ⟨C, hC⟩ := hbdd
  have hB1_shift : SatisfiesAssumptionB1 (fun s ↦ X (s + k)) := by
    rw [satisfiesAssumptionB1_iff_isBounded_range]
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := Real.sqrt (max (4 * C) 0))).subset ?_
    rintro _ ⟨s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : (1 / 4 : ℝ) * ‖X (s + k)‖ ^ 2 ≤
        finiteSumObj nonconvexWitnessComp (X (s + k)) := by
      rw [nonconvexWitness_finiteSumObj_apply]
      have h0 : 0 ≤ 1 - Real.cos (X (s + k) 0) := sub_nonneg.2 (Real.cos_le_one _)
      have h1 : 0 ≤ 1 - Real.cos (X (s + k) 1) := sub_nonneg.2 (Real.cos_le_one _)
      linarith
    have hCs : finiteSumObj nonconvexWitnessComp (X (s + k)) ≤ C := by
      rw [add_comm s k]; exact hC s
    have hsq : ‖X (s + k)‖ ^ 2 ≤ max (4 * C) 0 :=
      (by linarith : ‖X (s + k)‖ ^ 2 ≤ 4 * C).trans (le_max_left _ _)
    exact Real.le_sqrt_of_sq_le hsq
  have hB1 : SatisfiesAssumptionB1 X := (satisfiesAssumptionB1_shift X k).1 hB1_shift
  have hB3 : SatisfiesAssumptionB3 (finiteSumObj nonconvexWitnessComp) X := by
    rw [satisfiesAssumptionB3_iff_forall_exists_hasKLExponentAt]
    intro xBar hxBar
    have hx0 : xBar = 0 := by simpa [nonconvexWitnessComp_critSet] using hcrit hxBar
    subst hx0
    exact ⟨1 / 2, 2 * Real.sqrt 3, by positivity, nonconvexWitnessComp_hasKLExponent⟩
  exact ⟨hB1, hB3⟩

private lemma nonconvexWitnessComp_zero_fMin :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), (0 : ℝ) ≤ nonconvexWitnessComp x i := by
  intro x i
  rw [nonconvexWitnessComp_apply]
  have hcos : 0 ≤ 1 - Real.cos (x i) := sub_nonneg.2 (Real.cos_le_one _)
  positivity

private lemma nonconvexWitnessComp_step_setup {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ t₁ ≥ 1,
      (∀ t ≥ t₁, polyStepSchedule α β γ t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * (5 / 2 : ℝ) * 2))) ∧
      (∀ s ≥ 1, polyStepSchedule α β γ (t₁ - 1 + s) ∈
        Set.Ioc 0 (1 / (Real.sqrt 2 * (5 / 2 : ℝ) * 2))) ∧
      Summable (fun s : ℕ ↦ polyStepSchedule α β γ (t₁ - 1 + (s + 1)) ^ 3) ∧
      ¬ Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1)) ∧
      Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) ^ 3) := by
  obtain ⟨t₁, ht₁, hmem⟩ := exists_polyStepSchedule_mem_Ioc (γ := γ) hα hβ (by linarith [hγ.1])
    (by positivity : 0 < 1 / (Real.sqrt 2 * (5 / 2 : ℝ) * (2 : ℕ)))
  have hmem' : ∀ s ≥ 1, polyStepSchedule α β γ (t₁ - 1 + s) ∈
      Set.Ioc 0 (1 / (Real.sqrt 2 * (5 / 2 : ℝ) * 2)) := fun s hs ↦ by
    simpa only [Nat.cast_ofNat] using hmem (t₁ - 1 + s) (by omega)
  have hcube_s : Summable (fun s : ℕ ↦ polyStepSchedule α β γ (t₁ - 1 + (s + 1)) ^ 3) :=
    (summable_cube_polyStepSchedule_shift (γ := γ) hα hβ (by linarith [hγ.1]) ht₁).congr
      fun s ↦ by rw [show t₁ + s = t₁ - 1 + (s + 1) by omega]
  have hdiv : ¬ Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1)) := by
    have hns := not_summable_polyStepSchedule_shift hα hβ hγ.2 (le_refl 1)
    exact fun hs ↦ hns (hs.congr fun m ↦ by rw [add_comm 1 m])
  have hcube : Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) ^ 3) :=
    (summable_cube_polyStepSchedule_shift (γ := γ) hα hβ (by linarith [hγ.1]) (le_refl 1)).congr
      fun m ↦ by rw [add_comm 1 m]
  exact ⟨t₁, ht₁, by simpa only [Nat.cast_ofNat] using hmem, hmem', hcube_s, hdiv, hcube⟩

private lemma nonconvexWitnessComp_extract_joint_rates
    {X : ℕ → RRSampleSpace 2 → EuclideanSpace ℝ (Fin 2)} {α γ : ℝ}
    (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hB1_all : ∀ ω, SatisfiesAssumptionB1 (fun t ↦ X t ω))
    (hB3_all : ∀ ω, SatisfiesAssumptionB3 (finiteSumObj nonconvexWitnessComp) (fun t ↦ X t ω))
    (hSto : AlmostSureBounded (rrUniformMeasure 2) X →
      AlmostSureKL (rrUniformMeasure 2) (finiteSumObj nonconvexWitnessComp) X →
      ∃ XStar : RRSampleSpace 2 → EuclideanSpace ℝ (Fin 2),
        Measurable XStar ∧
        (∀ ω : RRSampleSpace 2, XStar ω ∈ critSet (finiteSumObj nonconvexWitnessComp)) ∧
        (∀ᵐ ω ∂(rrUniformMeasure 2), Tendsto (fun t ↦ X t ω) atTop (𝓝 (XStar ω))) ∧
        (∀ Θ : RRSampleSpace 2 → ℝ,
          (∀ᵐ ω ∂(rrUniformMeasure 2),
            HasKLExponentAt (finiteSumObj nonconvexWitnessComp) (XStar ω) (Θ ω)) →
          (∀ᵐ ω ∂(rrUniformMeasure 2), ω ∈ stoRateEvent X XStar (stoRatePsi γ Θ)) ∧
            rrUniformMeasure 2 (stoRateEvent X XStar (stoRatePsi γ Θ)) = 1) ∧
        (γ = 1 → ∀ᵐ ω ∂(rrUniformMeasure 2), ∀ C : ℝ,
          HasKLExponentWithConstAt (finiteSumObj nonconvexWitnessComp) (XStar ω) (1 / 2) C →
          2 * C ^ 2 / (2 : ℝ) < α →
          (fun t : ℕ ↦ ‖X t ω - XStar ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ)))) :
    AlmostSureBounded (rrUniformMeasure 2) X ∧
    AlmostSureKL (rrUniformMeasure 2) (finiteSumObj nonconvexWitnessComp) X ∧
    (∀ᵐ ω ∂(rrUniformMeasure 2), Tendsto (fun t ↦ X t ω) atTop (𝓝 0)) ∧
    (γ < 1 →
      (∀ᵐ ω ∂(rrUniformMeasure 2),
        (fun t : ℕ ↦ ‖X t ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
      rrUniformMeasure 2 {ω |
        (fun t : ℕ ↦ ‖X t ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))} = 1) ∧
    (γ = 1 → 12 < α →
      ∀ᵐ ω ∂(rrUniformMeasure 2),
        (fun t : ℕ ↦ ‖X t ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hC1 : AlmostSureBounded (rrUniformMeasure 2) X :=
    almostSureBounded_iff.2 (Eventually.of_forall hB1_all)
  have hC2 : AlmostSureKL (rrUniformMeasure 2) (finiteSumObj nonconvexWitnessComp) X :=
    almostSureKL_iff_exists_ae_b3.2
      ⟨Set.univ, MeasurableSet.univ, measure_univ, fun ω _ ↦ hB3_all ω⟩
  obtain ⟨XStar, _, hXStar_crit, hlim, hrate, hhalf⟩ := hSto hC1 hC2
  have hXStar_zero : ∀ ω, XStar ω = 0 := fun ω ↦ by
    simpa only [nonconvexWitnessComp_critSet, Set.mem_singleton_iff] using hXStar_crit ω
  refine ⟨hC1, hC2, ?_, ?_, ?_⟩
  · filter_upwards [hlim] with ω hω
    rwa [hXStar_zero ω] at hω
  · intro hγlt
    have hΘ : ∀ᵐ ω ∂(rrUniformMeasure 2),
        HasKLExponentAt (finiteSumObj nonconvexWitnessComp) (XStar ω) (1 / 2) :=
      Eventually.of_forall fun ω ↦ by
        rw [hXStar_zero ω]
        exact ⟨2 * Real.sqrt 3, by positivity, nonconvexWitnessComp_hasKLExponent⟩
    obtain ⟨hEv_ae, hEv_prob⟩ := hrate (fun _ ↦ (1 / 2 : ℝ)) hΘ
    have hlt_crit : (1 / 2 : ℝ) < γ / (3 * γ - 1) := by
      rw [lt_div_iff₀ (by linarith [hγ.1] : 0 < 3 * γ - 1)]
      linarith
    have hEvent_eq : stoRateEvent X XStar (stoRatePsi γ (fun _ ↦ (1 / 2 : ℝ))) =
        {ω | (fun t : ℕ ↦ ‖X t ω‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_stoRateEvent_iff_isBigO,
        stoRatePsi_of_lt (Θ := fun _ ↦ (1 / 2 : ℝ)) (ω := ω) hlt_crit, hXStar_zero ω, sub_zero]
    rw [hEvent_eq] at hEv_ae hEv_prob
    exact ⟨hEv_ae, hEv_prob⟩
  · intro hγ1 hα12
    have hC12 : 2 * (2 * Real.sqrt 3) ^ 2 / (2 : ℝ) < α := by
      have hval : 2 * (2 * Real.sqrt 3) ^ 2 / (2 : ℝ) = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    filter_upwards [hhalf hγ1] with ω hω
    have hKLc : HasKLExponentWithConstAt (finiteSumObj nonconvexWitnessComp) (XStar ω)
        (1 / 2) (2 * Real.sqrt 3) := by
      rw [hXStar_zero ω]
      exact nonconvexWitnessComp_hasKLExponent
    simpa only [hXStar_zero ω, sub_zero] using hω (2 * Real.sqrt 3) hKLc hC12

/-- Joint non-vacuity witness for stochastic Random Reshuffling: on `nonconvexWitnessComp`
(`n = 2`, `N = 2`), for every `x₀` and `polyStepSchedule α β γ` with `α > 0`, `β ≥ 0`,
`γ ∈ (1 / 2, 1]`, both `AlmostSureBounded` and `AlmostSureKL` hold, and `rr_sto_convergence_rate`
yields almost sure convergence to `0` at rate `-(2 * γ - 1)` (`γ < 1`) and `O(t⁻¹)` (`γ = 1`,
`12 < α`). -/
theorem nonconvexWitnessComp_rr_joint_witness
    (x₀ : EuclideanSpace ℝ (Fin 2)) {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    AlmostSureBounded (rrUniformMeasure 2)
      (fun t (ω : RRSampleSpace 2) ↦ rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t) ∧
    AlmostSureKL (rrUniformMeasure 2) (finiteSumObj nonconvexWitnessComp)
      (fun t (ω : RRSampleSpace 2) ↦ rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t) ∧
    (∀ᵐ ω ∂(rrUniformMeasure 2),
      Tendsto (fun t ↦ rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t)
        atTop (𝓝 0)) ∧
    (γ < 1 →
      (∀ᵐ ω ∂(rrUniformMeasure 2),
        (fun t : ℕ ↦ ‖rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
      rrUniformMeasure 2 {ω |
        (fun t : ℕ ↦ ‖rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))} = 1) ∧
    (γ = 1 → 12 < α →
      ∀ᵐ ω ∂(rrUniformMeasure 2),
        (fun t : ℕ ↦ ‖rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hA1 := nonconvexWitnessComp_satisfiesA1
  obtain ⟨t₁, ht₁, hmem, hmem', hcube_s, hdiv, hcube⟩ := nonconvexWitnessComp_step_setup hα hβ hγ
  let k : ℕ := t₁ - 1
  let α' : ℕ → ℝ := fun s ↦ polyStepSchedule α β γ (k + s)
  have hprop : ∀ ω : RRSampleSpace 2,
      SatisfiesAssumptionB1 (rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω) ∧
      SatisfiesAssumptionB3 (finiteSumObj nonconvexWitnessComp)
        (rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω) := fun ω ↦ by
    refine nonconvexWitnessComp_b1_b3_of_shifted_bdd (k := k) ⟨rrConstG nonconvexWitnessComp
      (rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω k) 0 (5 / 2) α', fun s ↦ ?_⟩
      (rr_weak_convergence_eventually (by norm_num) hA1 x₀ (polyStepSchedule α β γ) ω
        ⟨t₁, ht₁, hmem⟩ hdiv hcube).2.2
    have hbd := (rr_approx_descent (by norm_num) hA1 nonconvexWitnessComp_zero_fMin
      (rrIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω k)
      α' (fun m ↦ ω (k + m)) hmem' hcube_s).1 s
    rwa [sub_zero, ← rrIter_add] at hbd
  exact nonconvexWitnessComp_extract_joint_rates hγ
    (fun ω ↦ (hprop ω).1) (fun ω ↦ (hprop ω).2)
    (fun hC1 hC2 ↦ rr_sto_convergence_rate (by norm_num) hA1 x₀ hC1 hC2 hα hβ hγ)

/-- Joint non-vacuity witness for the stochastic Shuffled Proximal Point Method: on
`nonconvexWitnessComp` (`n = 2`, `N = 2`), for every `x₀` and `polyStepSchedule α β γ` with
`α > 0`, `β ≥ 0`, `γ ∈ (1 / 2, 1]`, both `AlmostSureBounded` and `AlmostSureKL` hold, and
`ppm_sto_convergence_rate_canonical` yields almost sure convergence to `0` at rate `-(2 * γ - 1)`
(`γ < 1`) and `O(t⁻¹)` (`γ = 1`, `12 < α`). -/
theorem nonconvexWitnessComp_ppm_joint_witness
    (x₀ : EuclideanSpace ℝ (Fin 2)) {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    AlmostSureBounded (rrUniformMeasure 2) (fun t (ω : RRSampleSpace 2) ↦
      shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t) ∧
    AlmostSureKL (rrUniformMeasure 2) (finiteSumObj nonconvexWitnessComp)
      (fun t (ω : RRSampleSpace 2) ↦
        shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t) ∧
    (∀ᵐ ω ∂(rrUniformMeasure 2),
      Tendsto (fun t ↦ shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t)
        atTop (𝓝 0)) ∧
    (γ < 1 →
      (∀ᵐ ω ∂(rrUniformMeasure 2),
        (fun t : ℕ ↦ ‖shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
      rrUniformMeasure 2 {ω |
        (fun t : ℕ ↦ ‖shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))} = 1) ∧
    (γ = 1 → 12 < α →
      ∀ᵐ ω ∂(rrUniformMeasure 2),
        (fun t : ℕ ↦ ‖shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω t‖)
          =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hA1 := nonconvexWitnessComp_satisfiesA1
  obtain ⟨t₁, ht₁, hmem, hmem', hcube_s, hdiv, hcube⟩ := nonconvexWitnessComp_step_setup hα hβ hγ
  let k : ℕ := t₁ - 1
  let α' : ℕ → ℝ := fun s ↦ polyStepSchedule α β γ (k + s)
  have hprop : ∀ ω : RRSampleSpace 2,
      SatisfiesAssumptionB1
        (shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω) ∧
      SatisfiesAssumptionB3 (finiteSumObj nonconvexWitnessComp)
        (shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω) := fun ω ↦ by
    have hTraj := isShuffledPPMTrajectory_shuffledPPMIter (α := polyStepSchedule α β γ) hA1 x₀
      (fun _ ht ↦ polyStepSchedule_pos (γ := γ) hα hβ ht) ω
    refine nonconvexWitnessComp_b1_b3_of_shifted_bdd (k := k) ⟨ppmConstG nonconvexWitnessComp
      (shuffledPPMIter nonconvexWitnessComp x₀ (polyStepSchedule α β γ) ω k) 0 (5 / 2) α',
      fun s ↦ ?_⟩ (ppm_weak_convergence_eventually (by norm_num) hA1 hTraj
        ⟨t₁, ht₁, hmem⟩ hdiv hcube).2.2
    simpa only [sub_zero] using (ppm_approx_descent (by norm_num) hA1
      nonconvexWitnessComp_zero_fMin (hTraj.shift k) hmem' hcube_s).1 s
  exact nonconvexWitnessComp_extract_joint_rates hγ
    (fun ω ↦ (hprop ω).1) (fun ω ↦ (hprop ω).2)
    (fun hC1 hC2 ↦ ppm_sto_convergence_rate_canonical (by norm_num) hA1 x₀ hC1 hC2 hα hβ hγ)

end NonconvexJointWitness

end Papers.arxiv_2110_04926

end
