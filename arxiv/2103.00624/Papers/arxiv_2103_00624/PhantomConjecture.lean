module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donniell E. Fishkind, Felix Parker,
   Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey E. Priebe, Vince
   Lyzinski, "The Phantom Alignment Strength Conjecture: Practical use of graph matching
   alignment strength to indicate a meaningful graph match", arXiv:2103.00624v2,
   https://arxiv.org/abs/2103.00624, DOI: https://doi.org/10.1007/s41109-021-00398-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00624.CorrelatedBernoulli
public import Papers.arxiv_2103_00624.HockeyStick
public import Papers.arxiv_2103_00624.SeededGraphMatching

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The Phantom Alignment Strength Conjecture and Practitioner Null Calibration

This module formalizes Section 4 and the methodological caveat framework of Section 6 of Donniell
E. Fishkind, Felix Parker, Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey
E. Priebe, and Vince Lyzinski, *"The Phantom Alignment Strength Conjecture: Practical use of graph
matching alignment strength to indicate a meaningful graph match"* (`arXiv:2103.00624v2`):

1. **Discrete uniform seed selection and full seeded hierarchical generative measure**:
   `Papers.«arxiv-2103.00624».uniformSeedMeasure` and
   `Papers.«arxiv-2103.00624».seededParamGraphMeasure`, with probability normalization, singleton
   evaluation `((Fintype.card V).choose s)⁻¹`, boundary Dirac/zero laws,
   seed/parameter/`Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure` marginals,
   and `Lᵖ` integrability of discrete graph observables.
2. **Formal `Prop` statements of the Phantom Alignment Strength Conjecture**: quantitative `Prop`
   predicates under standard Lean axioms for exact matching
   (`Papers.«arxiv-2103.00624».SatisfiesExactPhantomHockeyStick`,
   `Papers.«arxiv-2103.00624».PhantomAlignmentStrengthConjectureAt`) and general seeded graph
   matchers (`Papers.«arxiv-2103.00624».IsSeededGraphMatcher`,
   `Papers.«arxiv-2103.00624».SatisfiesSGMPhantomHockeyStick`,
   `Papers.«arxiv-2103.00624».SGMPhantomAlignmentStrengthConjectureAt`, and
   `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt`), with tolerance
   monotonicity, equivalence at `qHatSGM = qHat`, and specialization from `optimalSeededMatch`
   to SGM.
3. **Unconditional Erdős–Rényi null calibration and practitioner decision theorems**: proved under
   standard Lean axioms, establishing `(G(V, q)).prod (G(V, q)) =
   correlatedBernoulliMeasure V (fun _ ↦ q) 0` with zero total correlation and phantom value `qHat`,
   high-probability null calibration at `Measure.dirac q`,
   `Papers.«arxiv-2103.00624».practitioner_gap_recovery`,
   `Papers.«arxiv-2103.00624».exists_practitioner_gap_recovery_witness`, and the exact expected
   restricted disagreement under `(G(V, q₁)).prod (G(V, q₂))`.

## Main declarations

- `Papers.«arxiv-2103.00624».uniformSeedMeasure`,
  `Papers.«arxiv-2103.00624».isProbabilityMeasure_uniformSeedMeasure`,
  `Papers.«arxiv-2103.00624».uniformSeedMeasure_singleton`,
  `Papers.«arxiv-2103.00624».uniformSeedMeasure_real_singleton`,
  `Papers.«arxiv-2103.00624».uniformSeedMeasure_zero`,
  `Papers.«arxiv-2103.00624».uniformSeedMeasure_card`,
  `Papers.«arxiv-2103.00624».uniformSeedMeasure_of_card_lt`.
- `Papers.«arxiv-2103.00624».seededParamGraphMeasure`,
  `Papers.«arxiv-2103.00624».isProbabilityMeasure_seededParamGraphMeasure`,
  `Papers.«arxiv-2103.00624».map_fst_seededParamGraphMeasure`,
  `Papers.«arxiv-2103.00624».map_param_seededParamGraphMeasure`,
  `Papers.«arxiv-2103.00624».map_graphs_seededParamGraphMeasure`,
  `Papers.«arxiv-2103.00624».memLp_seededParamGraphMeasure_of_finset_graphs`.
- `Papers.«arxiv-2103.00624».SatisfiesExactPhantomHockeyStick`,
  `Papers.«arxiv-2103.00624».PhantomAlignmentStrengthConjectureAt`,
  `Papers.«arxiv-2103.00624».IsSeededGraphMatcher`,
  `Papers.«arxiv-2103.00624».isSeededGraphMatcher_optimalSeededMatch`,
  `Papers.«arxiv-2103.00624».SatisfiesSGMPhantomHockeyStick`,
  `Papers.«arxiv-2103.00624».SGMPhantomAlignmentStrengthConjectureAt`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt.to_exact`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt.to_sgm`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt.mono`,
  `Papers.«arxiv-2103.00624».PhantomAlignmentStrengthConjectureAt.to_joint_optimalSeededMatch`,
  `Papers.«arxiv-2103.00624».satisfiesSGMPhantomHockeyStick_self_iff`.
- `Papers.«arxiv-2103.00624».prod_binomialRandom_eq_correlatedBernoulliMeasure_zero`,
  `Papers.«arxiv-2103.00624».erdosRenyi_null_calibration`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_dirac_zero`,
  `Papers.«arxiv-2103.00624».null_calibration_prob_of_satisfiesSGMPhantomHockeyStick`,
  `Papers.«arxiv-2103.00624».practitioner_gap_recovery`,
  `Papers.«arxiv-2103.00624».exists_practitioner_gap_recovery_witness`,
  `Papers.«arxiv-2103.00624».integral_restrictedDisagreements_prod_binomialRandom`,
  `Papers.«arxiv-2103.00624».integral_restrictedDisagreements_refl_prod_binomialRandom`,
  `Papers.«arxiv-2103.00624».integral_restrictedDisagreements_prod_eq_avg_seededBijections`.

## Source correspondence

`manuscript.tex` (`arXiv:2103.00624v2`):
- `\label{sec:ASC}` (lines 662–666): `Papers.«arxiv-2103.00624».uniformSeedMeasure`,
  `Papers.«arxiv-2103.00624».seededParamGraphMeasure`,
  `Papers.«arxiv-2103.00624».map_graphs_seededParamGraphMeasure`.
- `\label{eqn:one}`, `\label{eqn:two}`, `\label{sec:notable}`, `\label{sec:caveat}` (lines 666–695,
  1443–1458): `Papers.«arxiv-2103.00624».SatisfiesExactPhantomHockeyStick`,
  `Papers.«arxiv-2103.00624».PhantomAlignmentStrengthConjectureAt`,
  `Papers.«arxiv-2103.00624».IsSeededGraphMatcher`,
  `Papers.«arxiv-2103.00624».SatisfiesSGMPhantomHockeyStick`,
  `Papers.«arxiv-2103.00624».SGMPhantomAlignmentStrengthConjectureAt`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt.to_exact`,
  `Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt.to_sgm`,
  `Papers.«arxiv-2103.00624».PhantomAlignmentStrengthConjectureAt.to_joint_optimalSeededMatch`.
- `\label{sec:ASC}` (lines 697–724): `Papers.«arxiv-2103.00624».erdosRenyi_null_calibration`,
  `Papers.«arxiv-2103.00624».null_calibration_prob_of_satisfiesSGMPhantomHockeyStick`,
  `Papers.«arxiv-2103.00624».practitioner_gap_recovery`,
  `Papers.«arxiv-2103.00624».integral_restrictedDisagreements_prod_binomialRandom`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

/-! ### 1. Discrete uniform seed selection and full seeded generative measure -/

section GenerativeMeasure

/-- Discrete uniform probability measure on `s`-element seed subsets of `V`, defined as
`ProbabilityTheory.uniformOn {S : Finset V | #S = s}`. -/
noncomputable def uniformSeedMeasure (V : Type*) (s : ℕ) : Measure (Finset V) :=
  ProbabilityTheory.uniformOn {S : Finset V | #S = s}

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».uniformSeedMeasure`. -/
theorem uniformSeedMeasure_def (V : Type*) (s : ℕ) :
    uniformSeedMeasure V s = ProbabilityTheory.uniformOn {S : Finset V | #S = s} := rfl

private lemma uniformSeedMeasure_eq_uniformOn_powersetCard (V : Type*) [Fintype V] (s : ℕ) :
    uniformSeedMeasure V s = ProbabilityTheory.uniformOn
      (((Finset.univ : Finset V).powersetCard s : Finset (Finset V)) : Set (Finset V)) := by
  rw [uniformSeedMeasure_def]; congr 1; ext S; simp [Finset.mem_powersetCard]

/-- When `s ≤ Fintype.card V`, `uniformSeedMeasure V s` is a probability measure on `Finset V`. -/
theorem isProbabilityMeasure_uniformSeedMeasure {V : Type*} [Fintype V] {s : ℕ}
    (hs : s ≤ Fintype.card V) : IsProbabilityMeasure (uniformSeedMeasure V s) := by
  classical
  have _ : Countable V := Finite.to_countable
  rw [uniformSeedMeasure_eq_uniformOn_powersetCard]
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
  exact Nat.choose_pos hs

/-- Singleton `ℝ≥0∞` evaluation of `uniformSeedMeasure V s` at any `s`-element seed finset `S`. -/
theorem uniformSeedMeasure_singleton {V : Type*} [Fintype V] {s : ℕ} {S : Finset V} (hS : #S = s) :
    uniformSeedMeasure V s {S} = (((Fintype.card V).choose s : ℝ≥0∞))⁻¹ := by
  classical
  have _ : Countable V := Finite.to_countable
  have hmem : S ∈ (Finset.univ : Finset V).powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩
  rw [uniformSeedMeasure_eq_uniformOn_powersetCard, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left hmem, Finset.card_powersetCard, Finset.card_univ]

/-- Singleton real probability of `uniformSeedMeasure V s` at any `s`-element seed finset `S`. -/
theorem uniformSeedMeasure_real_singleton {V : Type*} [Fintype V] {s : ℕ} {S : Finset V}
    (hS : #S = s) :
    (uniformSeedMeasure V s).real {S} = (((Fintype.card V).choose s : ℝ))⁻¹ := by
  rw [measureReal_def, uniformSeedMeasure_singleton hS, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Singleton `ℝ≥0∞` evaluation of `uniformSeedMeasure V s` vanishes when `#S ≠ s`. -/
theorem uniformSeedMeasure_singleton_of_ne {V : Type*} [Countable V] {s : ℕ} {S : Finset V}
    (hS : #S ≠ s) : uniformSeedMeasure V s {S} = 0 := by
  rw [uniformSeedMeasure_def, ProbabilityTheory.uniformOn, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (measurableSet_singleton S),
    show ({S} : Set (Finset V)) ∩ {T | #T = s} = ∅ by ext T; simp [hS], measure_empty, smul_zero]

private lemma uniformOn_singleton_finset_eq_dirac {V : Type*} [Countable V] (S₀ : Finset V) :
    ProbabilityTheory.uniformOn ({S₀} : Set (Finset V)) = Measure.dirac S₀ := by
  ext A hA; classical
  rw [ProbabilityTheory.uniformOn_singleton, Measure.dirac_apply' S₀ hA]
  by_cases hmem : S₀ ∈ A <;> simp [hmem]

/-- For `s = 0` on a countable vertex type, `uniformSeedMeasure V 0` is the Dirac measure at `∅`. -/
@[simp]
theorem uniformSeedMeasure_zero (V : Type*) [Countable V] :
    uniformSeedMeasure V 0 = Measure.dirac ∅ := by
  rw [uniformSeedMeasure_def, show {S : Finset V | #S = 0} = {∅} by ext S; simp]
  exact uniformOn_singleton_finset_eq_dirac ∅

/-- At `s = Fintype.card V`, `uniformSeedMeasure V (Fintype.card V) = Measure.dirac Finset.univ`. -/
theorem uniformSeedMeasure_card (V : Type*) [Fintype V] :
    uniformSeedMeasure V (Fintype.card V) = Measure.dirac Finset.univ := by
  have _ : Countable V := Finite.to_countable
  rw [uniformSeedMeasure_def, show {S : Finset V | #S = Fintype.card V} = {Finset.univ} by
    ext S; simp [Finset.card_eq_iff_eq_univ]]
  exact uniformOn_singleton_finset_eq_dirac Finset.univ

/-- When `Fintype.card V < s`, `uniformSeedMeasure V s = 0`. -/
theorem uniformSeedMeasure_of_card_lt {V : Type*} [Fintype V] {s : ℕ} (hs : Fintype.card V < s) :
    uniformSeedMeasure V s = 0 := by
  rw [uniformSeedMeasure_def, show {S : Finset V | #S = s} = ∅ by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ((Finset.card_le_univ S).trans_lt hs).ne, ProbabilityTheory.uniformOn_empty_meas]

private lemma measurable_paramGraphKernel (V : Type*) [Fintype V] (ρe : unitInterval) :
    Measurable (fun p : Sym2 V → unitInterval ↦
      (correlatedBernoulliMeasure V p ρe).map (fun G ↦ (p, G))) := by
  let f : (Sym2 V → unitInterval) → SimpleGraph V × SimpleGraph V →
      (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) := fun p G ↦ (p, G)
  let κFin : (Sym2 V → unitInterval) → FiniteMeasure (SimpleGraph V × SimpleGraph V) :=
    fun p ↦ ⟨correlatedBernoulliMeasure V p ρe, inferInstance⟩
  exact (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry
    (f := f) measurable_id).comp (((measurable_correlatedBernoulliMeasure V ρe).subtype_mk
      : Measurable κFin).prodMk measurable_id)

private lemma isProbabilityMeasure_paramGraphBind (V : Type*) [Fintype V]
    (F : Measure unitInterval) [IsProbabilityMeasure F] (ρe : unitInterval) :
    IsProbabilityMeasure ((Measure.pi (fun _ : Sym2 V ↦ F)).bind
      (fun p ↦ (correlatedBernoulliMeasure V p ρe).map (fun G ↦ (p, G)))) := by
  refine ⟨?_⟩; rw [Measure.bind_apply .univ (measurable_paramGraphKernel V ρe).aemeasurable]
  simp only [lintegral_one, measure_univ]

/-- Parameter-retaining joint generative measure combining independent `uniformSeedMeasure V s`
seed selection with i.i.d. edge-parameter draws `p ~ Measure.pi (fun _ ↦ F)` and correlated
Bernoulli graph realizations `G ~ correlatedBernoulliMeasure V p ρe`. -/
noncomputable def seededParamGraphMeasure (V : Type*) [Fintype V] (s : ℕ)
    (F : Measure unitInterval) (ρe : unitInterval) :
    Measure (Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V)) :=
  (uniformSeedMeasure V s).prod ((Measure.pi (fun _ : Sym2 V ↦ F)).bind
    (fun p ↦ (correlatedBernoulliMeasure V p ρe).map (fun G ↦ (p, G))))

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».seededParamGraphMeasure`. -/
theorem seededParamGraphMeasure_def (V : Type*) [Fintype V] (s : ℕ)
    (F : Measure unitInterval) (ρe : unitInterval) :
    seededParamGraphMeasure V s F ρe =
      (uniformSeedMeasure V s).prod ((Measure.pi (fun _ : Sym2 V ↦ F)).bind
        (fun p ↦ (correlatedBernoulliMeasure V p ρe).map (fun G ↦ (p, G)))) := rfl

/-- Whenever `F` is a finite measure, `seededParamGraphMeasure V s F ρe` is a finite measure. -/
instance instIsFiniteMeasureSeededParamGraphMeasure (V : Type*) [Fintype V] (s : ℕ)
    (F : Measure unitInterval) [IsFiniteMeasure F] (ρe : unitInterval) :
    IsFiniteMeasure (seededParamGraphMeasure V s F ρe) := by
  have _ : IsFiniteMeasure (uniformSeedMeasure V s) := by
    rw [uniformSeedMeasure_def]; infer_instance
  have _ : IsFiniteMeasure ((Measure.pi (fun _ : Sym2 V ↦ F)).bind
      (fun p ↦ (correlatedBernoulliMeasure V p ρe).map (fun G ↦ (p, G)))) := by
    refine ⟨?_⟩; rw [Measure.bind_apply .univ (measurable_paramGraphKernel V ρe).aemeasurable]
    simp only [Measure.map_apply measurable_prodMk_left .univ, Set.preimage_univ, measure_univ,
      lintegral_one]
    exact measure_lt_top _ _
  rw [seededParamGraphMeasure_def]; infer_instance

/-- When `s ≤ Fintype.card V` and `F` is a probability measure, `seededParamGraphMeasure V s F ρe`
is a probability measure. -/
theorem isProbabilityMeasure_seededParamGraphMeasure {V : Type*} [Fintype V] {s : ℕ}
    (hs : s ≤ Fintype.card V) (F : Measure unitInterval) [IsProbabilityMeasure F]
    (ρe : unitInterval) : IsProbabilityMeasure (seededParamGraphMeasure V s F ρe) := by
  have _ := isProbabilityMeasure_uniformSeedMeasure hs
  have _ := isProbabilityMeasure_paramGraphBind V F ρe
  rw [seededParamGraphMeasure_def]; infer_instance

/-- Under `[IsProbabilityMeasure F]`, the seed-finset marginal of
`seededParamGraphMeasure V s F ρe` equals `uniformSeedMeasure V s`. -/
@[simp]
theorem map_fst_seededParamGraphMeasure (V : Type*) [Fintype V] (s : ℕ)
    (F : Measure unitInterval) [IsProbabilityMeasure F] (ρe : unitInterval) :
    (seededParamGraphMeasure V s F ρe).map Prod.fst = uniformSeedMeasure V s := by
  have _ := isProbabilityMeasure_paramGraphBind V F ρe
  rw [seededParamGraphMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- When `s ≤ Fintype.card V` and `[IsProbabilityMeasure F]`, the edge-parameter marginal
`ω ↦ ω.2.1` of `seededParamGraphMeasure V s F ρe` equals `Measure.pi (fun _ ↦ F)`. -/
theorem map_param_seededParamGraphMeasure {V : Type*} [Fintype V] {s : ℕ}
    (hs : s ≤ Fintype.card V) (F : Measure unitInterval) [IsProbabilityMeasure F]
    (ρe : unitInterval) :
    (seededParamGraphMeasure V s F ρe).map (fun ω ↦ ω.2.1) = Measure.pi (fun _ : Sym2 V ↦ F) := by
  have _ := isProbabilityMeasure_uniformSeedMeasure hs
  have _ := isProbabilityMeasure_paramGraphBind V F ρe
  rw [show (fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
      ω.2.1) = Prod.fst ∘ Prod.snd from rfl, ← Measure.map_map measurable_fst measurable_snd,
    seededParamGraphMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_bind (measurable_paramGraphKernel V ρe).aemeasurable measurable_fst.aemeasurable,
    show (fun p : Sym2 V → unitInterval ↦
      ((correlatedBernoulliMeasure V p ρe).map (fun G ↦ (p, G))).map Prod.fst) = Measure.dirac from
      funext fun p ↦ by rw [Measure.map_map measurable_fst measurable_prodMk_left,
        show Prod.fst ∘ Prod.mk p = fun _ : SimpleGraph V × SimpleGraph V ↦ p from rfl,
        Measure.map_const, measure_univ, one_smul],
    Measure.bind_dirac]

/-- When `s ≤ Fintype.card V` and `[IsProbabilityMeasure F]`, the graph-pair marginal `ω ↦ ω.2.2`
of `seededParamGraphMeasure V s F ρe` equals
`hierarchicalCorrelatedBernoulliMeasure V (fun _ ↦ F) ρe`. -/
theorem map_graphs_seededParamGraphMeasure {V : Type*} [Fintype V] {s : ℕ}
    (hs : s ≤ Fintype.card V) (F : Measure unitInterval) [IsProbabilityMeasure F]
    (ρe : unitInterval) :
    (seededParamGraphMeasure V s F ρe).map (fun ω ↦ ω.2.2) =
      hierarchicalCorrelatedBernoulliMeasure V (fun _ ↦ F) ρe := by
  have _ := isProbabilityMeasure_uniformSeedMeasure hs
  have _ := isProbabilityMeasure_paramGraphBind V F ρe
  rw [show (fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
      ω.2.2) = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd,
    seededParamGraphMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_bind (measurable_paramGraphKernel V ρe).aemeasurable measurable_snd.aemeasurable,
    hierarchicalCorrelatedBernoulliMeasure_def]
  congr 1; ext p : 1
  rw [Measure.map_map measurable_snd measurable_prodMk_left]; exact Measure.map_id

private lemma measurable_finset_graphs {V : Type*} [Finite V]
    (g : Finset V → SimpleGraph V × SimpleGraph V → ℝ) :
    Measurable (fun ω :
      Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦ g ω.1 ω.2.2) :=
  (measurable_of_countable fun x : Finset V × (SimpleGraph V × SimpleGraph V) ↦ g x.1 x.2).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- Any real observable depending only on `ω.1` and `ω.2.2` lies in
`MemLp · p (seededParamGraphMeasure V s F ρe)` for every `p ≠ ⊤` and finite measure `F`. -/
theorem memLp_seededParamGraphMeasure_of_finset_graphs {V : Type*} [Fintype V] (s : ℕ)
    (F : Measure unitInterval) [IsFiniteMeasure F] (ρe : unitInterval)
    (g : Finset V → SimpleGraph V × SimpleGraph V → ℝ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ g ω.1 ω.2.2) p (seededParamGraphMeasure V s F ρe) := by
  obtain ⟨C, hC⟩ := (Set.finite_range
    (fun x : Finset V × (SimpleGraph V × SimpleGraph V) ↦ ‖g x.1 x.2‖)).bddAbove
  have _ : Fact (p < ⊤) := ⟨hp.lt_top⟩
  exact MemLp.of_bound (measurable_finset_graphs g).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ hC ⟨(ω.1, ω.2.2), rfl⟩)

end GenerativeMeasure

/-! ### 2. Formal `Prop` statements of the Phantom Alignment Strength Conjecture -/

section ConjectureStatements

/-- Quantitative `Prop` predicate for the exact-matching Phantom Alignment Strength hockey-stick
law on a finite vertex type `V` with `s` uniform seeds and edge-parameter prior `F`. -/
def SatisfiesExactPhantomHockeyStick {V : Type*} [Fintype V] (s : ℕ)
    (F : Measure unitInterval) (qHat εVar εApprox δProb ηMatch : ℝ) : Prop :=
  ∀ ρe : unitInterval,
    let μ := seededParamGraphMeasure V s F ρe
    let str := fun ω ↦ restrictedAlignmentStrength ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)
      (optimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V))
    let ρT := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
      graphTotalCorr ω.2.1 ρe
    ProbabilityTheory.variance str μ ≤ εVar ∧
      1 - δProb ≤ μ.real {ω | |str ω - hockeyStick qHat (ρT ω)| ≤ εApprox ∧
        (qHat < ρT ω → ∀ φHat,
          IsOptimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V) φHat → φHat = Equiv.refl V) ∧
        (ρT ω ≤ qHat → matchRatio ω.1 (Equiv.refl V)
          (optimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)) ≤ ηMatch)}

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».SatisfiesExactPhantomHockeyStick`. -/
theorem satisfiesExactPhantomHockeyStick_def {V : Type*} [Fintype V] (s : ℕ)
    (F : Measure unitInterval) (qHat εVar εApprox δProb ηMatch : ℝ) :
    SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar εApprox δProb ηMatch =
      ∀ ρe : unitInterval,
        let μ := seededParamGraphMeasure V s F ρe
        let str := fun ω ↦ restrictedAlignmentStrength ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)
          (optimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V))
        let ρT := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
          graphTotalCorr ω.2.1 ρe
        ProbabilityTheory.variance str μ ≤ εVar ∧
          1 - δProb ≤ μ.real {ω | |str ω - hockeyStick qHat (ρT ω)| ≤ εApprox ∧
            (qHat < ρT ω → ∀ φHat,
              IsOptimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V) φHat → φHat = Equiv.refl V) ∧
            (ρT ω ≤ qHat → matchRatio ω.1 (Equiv.refl V)
              (optimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)) ≤ ηMatch)} := rfl

/-- Quantitative `Prop` formulation of the exact-matching Phantom Alignment Strength Conjecture at
`(n, s, μ')`, asserting existence of a distribution-invariant `qHat ∈ [0, 1]` across all `[0, 1]`
priors `F` of mean `μ'`. -/
def PhantomAlignmentStrengthConjectureAt.{u} (n s : ℕ)
    (μ' εVar εApprox δProb ηMatch : ℝ) : Prop :=
  ∃ qHat ∈ Set.Icc (0 : ℝ) 1, ∀ (V : Type u) [Fintype V], Fintype.card V = n + s →
    ∀ (F : Measure unitInterval) [IsProbabilityMeasure F], unitDistMean F = μ' →
      SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar εApprox δProb ηMatch

/-- Definitional unfolding of
`Papers.«arxiv-2103.00624».PhantomAlignmentStrengthConjectureAt`. -/
theorem phantomAlignmentStrengthConjectureAt_def.{u} (n s : ℕ)
    (μ' εVar εApprox δProb ηMatch : ℝ) :
    PhantomAlignmentStrengthConjectureAt.{u} n s μ' εVar εApprox δProb ηMatch =
      ∃ qHat ∈ Set.Icc (0 : ℝ) 1, ∀ (V : Type u) [Fintype V], Fintype.card V = n + s →
        ∀ (F : Measure unitInterval) [IsProbabilityMeasure F], unitDistMean F = μ' →
          SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar εApprox δProb ηMatch := rfl

/-- Predicate asserting that a polymorphic graph-matching algorithm family `alg` always outputs a
valid seeded bijection agreeing with `φStar` on the seed finset `S`. -/
def IsSeededGraphMatcher.{u}
    (alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V) :
    Prop :=
  ∀ {V : Type u} [Fintype V] (G₁ G₂ : SimpleGraph V) (S : Finset V) (φStar : V ≃ V),
    IsSeededBijection S φStar (alg G₁ G₂ S φStar)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».IsSeededGraphMatcher`. -/
theorem isSeededGraphMatcher_def.{u}
    (alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V) :
    IsSeededGraphMatcher alg =
      ∀ {V : Type u} [Fintype V] (G₁ G₂ : SimpleGraph V) (S : Finset V) (φStar : V ≃ V),
        IsSeededBijection S φStar (alg G₁ G₂ S φStar) := rfl

/-- `optimalSeededMatch` is a valid seeded graph matcher across all finite vertex types. -/
@[simp]
theorem isSeededGraphMatcher_optimalSeededMatch.{u} :
    IsSeededGraphMatcher.{u} (fun {V} [Fintype V] ↦ optimalSeededMatch (V₁ := V) (V₂ := V)) :=
  fun {_V} _ G₁ G₂ S φStar ↦ isSeededBijection_optimalSeededMatch G₁ G₂ S φStar

/-- Quantitative `Prop` predicate for the algorithmic broken-hockey-stick law on `V` for a seeded
graph matching procedure `matcher` with phantom value `qHat` and threshold `qHatSGM`. -/
def SatisfiesSGMPhantomHockeyStick {V : Type*} [Fintype V]
    (matcher : SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V) (s : ℕ)
    (F : Measure unitInterval) (qHat qHatSGM εVar εApprox δProb ηMatch : ℝ) : Prop :=
  ∀ ρe : unitInterval,
    let μ := seededParamGraphMeasure V s F ρe
    let φSGM := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
      matcher ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)
    let str := fun ω ↦ restrictedAlignmentStrength ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V) (φSGM ω)
    let ρT := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
      graphTotalCorr ω.2.1 ρe
    ProbabilityTheory.variance str μ ≤ εVar ∧
      1 - δProb ≤ μ.real {ω | |str ω - brokenHockeyStick qHat qHatSGM (ρT ω)| ≤ εApprox ∧
        (qHatSGM < ρT ω → φSGM ω = Equiv.refl V) ∧
        (ρT ω ≤ qHatSGM → matchRatio ω.1 (Equiv.refl V) (φSGM ω) ≤ ηMatch)}

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».SatisfiesSGMPhantomHockeyStick`. -/
theorem satisfiesSGMPhantomHockeyStick_def {V : Type*} [Fintype V]
    (matcher : SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V) (s : ℕ)
    (F : Measure unitInterval) (qHat qHatSGM εVar εApprox δProb ηMatch : ℝ) :
    SatisfiesSGMPhantomHockeyStick matcher s F qHat qHatSGM εVar εApprox δProb ηMatch =
      ∀ ρe : unitInterval,
        let μ := seededParamGraphMeasure V s F ρe
        let φSGM := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
          matcher ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)
        let str := fun ω ↦ restrictedAlignmentStrength ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V) (φSGM ω)
        let ρT := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
          graphTotalCorr ω.2.1 ρe
        ProbabilityTheory.variance str μ ≤ εVar ∧
          1 - δProb ≤ μ.real {ω | |str ω - brokenHockeyStick qHat qHatSGM (ρT ω)| ≤ εApprox ∧
            (qHatSGM < ρT ω → φSGM ω = Equiv.refl V) ∧
            (ρT ω ≤ qHatSGM → matchRatio ω.1 (Equiv.refl V) (φSGM ω) ≤ ηMatch)} := rfl

/-- Quantitative `Prop` formulation of the SGM Phantom Alignment Strength Conjecture at `(n, s, μ')`
for an algorithm family `alg`, asserting existence of distribution-invariant thresholds
`qHat, qHatSGM ∈ [0, 1]` with `qHat ≤ qHatSGM` across all `[0, 1]` priors `F` of mean `μ'`. -/
def SGMPhantomAlignmentStrengthConjectureAt.{u}
    (alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V)
    (n s : ℕ) (μ' εVar εApprox δProb ηMatch : ℝ) : Prop :=
  ∃ qHat ∈ Set.Icc (0 : ℝ) 1, ∃ qHatSGM ∈ Set.Icc (0 : ℝ) 1, qHat ≤ qHatSGM ∧
    ∀ (V : Type u) [Fintype V], Fintype.card V = n + s →
      ∀ (F : Measure unitInterval) [IsProbabilityMeasure F], unitDistMean F = μ' →
        SatisfiesSGMPhantomHockeyStick (V := V) alg s F qHat qHatSGM εVar εApprox δProb ηMatch

/-- Definitional unfolding of
`Papers.«arxiv-2103.00624».SGMPhantomAlignmentStrengthConjectureAt`. -/
theorem sgmPhantomAlignmentStrengthConjectureAt_def.{u}
    (alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V)
    (n s : ℕ) (μ' εVar εApprox δProb ηMatch : ℝ) :
    SGMPhantomAlignmentStrengthConjectureAt alg n s μ' εVar εApprox δProb ηMatch =
      ∃ qHat ∈ Set.Icc (0 : ℝ) 1, ∃ qHatSGM ∈ Set.Icc (0 : ℝ) 1, qHat ≤ qHatSGM ∧
        ∀ (V : Type u) [Fintype V], Fintype.card V = n + s →
          ∀ (F : Measure unitInterval) [IsProbabilityMeasure F], unitDistMean F = μ' →
            SatisfiesSGMPhantomHockeyStick (V := V) alg s F qHat qHatSGM
              εVar εApprox δProb ηMatch := rfl

/-- When `qHatSGM = qHat`, `SatisfiesSGMPhantomHockeyStick` is equivalent to the continuous
`hockeyStick qHat` concentration and phase-transition law via `brokenHockeyStick_self`. -/
theorem satisfiesSGMPhantomHockeyStick_self_iff {V : Type*} [Fintype V]
    (matcher : SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V) (s : ℕ)
    (F : Measure unitInterval) (qHat εVar εApprox δProb ηMatch : ℝ) :
    SatisfiesSGMPhantomHockeyStick matcher s F qHat qHat εVar εApprox δProb ηMatch ↔
      ∀ ρe : unitInterval,
        let μ := seededParamGraphMeasure V s F ρe
        let φSGM := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
          matcher ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)
        let str := fun ω ↦ restrictedAlignmentStrength ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V) (φSGM ω)
        let ρT := fun ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) ↦
          graphTotalCorr ω.2.1 ρe
        ProbabilityTheory.variance str μ ≤ εVar ∧
          1 - δProb ≤ μ.real {ω | |str ω - hockeyStick qHat (ρT ω)| ≤ εApprox ∧
            (qHat < ρT ω → φSGM ω = Equiv.refl V) ∧
            (ρT ω ≤ qHat → matchRatio ω.1 (Equiv.refl V) (φSGM ω) ≤ ηMatch)} := by
  rw [satisfiesSGMPhantomHockeyStick_def]; simp only [brokenHockeyStick_self]

/-- Monotonicity of `SatisfiesExactPhantomHockeyStick` in the four tolerance parameters. -/
theorem SatisfiesExactPhantomHockeyStick.mono {V : Type*} [Fintype V] {s : ℕ}
    {F : Measure unitInterval} [IsFiniteMeasure F]
    {qHat εVar₁ εVar₂ εApprox₁ εApprox₂ δProb₁ δProb₂ ηMatch₁ ηMatch₂ : ℝ}
    (h : SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar₁ εApprox₁ δProb₁ ηMatch₁)
    (hVar : εVar₁ ≤ εVar₂) (hApprox : εApprox₁ ≤ εApprox₂)
    (hProb : δProb₁ ≤ δProb₂) (hMatch : ηMatch₁ ≤ ηMatch₂) :
    SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar₂ εApprox₂ δProb₂ ηMatch₂ := by
  rw [satisfiesExactPhantomHockeyStick_def] at h ⊢; intro ρe; obtain ⟨hV, hP⟩ := h ρe
  exact ⟨hV.trans hVar, (sub_le_sub_left hProb 1).trans (hP.trans (measureReal_mono
    (fun _ ⟨ha, hrec, hm⟩ ↦ ⟨ha.trans hApprox, hrec, fun hle ↦ (hm hle).trans hMatch⟩)
    (measure_ne_top _ _)))⟩

/-- Monotonicity of `PhantomAlignmentStrengthConjectureAt` in the four tolerance parameters. -/
theorem PhantomAlignmentStrengthConjectureAt.mono.{u} {n s : ℕ}
    {μ' εVar₁ εVar₂ εApprox₁ εApprox₂ δProb₁ δProb₂ ηMatch₁ ηMatch₂ : ℝ}
    (h : PhantomAlignmentStrengthConjectureAt.{u} n s μ' εVar₁ εApprox₁ δProb₁ ηMatch₁)
    (hVar : εVar₁ ≤ εVar₂) (hApprox : εApprox₁ ≤ εApprox₂)
    (hProb : δProb₁ ≤ δProb₂) (hMatch : ηMatch₁ ≤ ηMatch₂) :
    PhantomAlignmentStrengthConjectureAt.{u} n s μ' εVar₂ εApprox₂ δProb₂ ηMatch₂ := by
  rw [phantomAlignmentStrengthConjectureAt_def.{u}] at h ⊢; obtain ⟨qHat, hq, hall⟩ := h
  exact ⟨qHat, hq, fun V _ hcard F _ hmean ↦
    (hall V hcard F hmean).mono hVar hApprox hProb hMatch⟩

/-- Monotonicity of `SatisfiesSGMPhantomHockeyStick` in the four tolerance parameters. -/
theorem SatisfiesSGMPhantomHockeyStick.mono {V : Type*} [Fintype V]
    {matcher : SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V} {s : ℕ}
    {F : Measure unitInterval} [IsFiniteMeasure F]
    {qHat qHatSGM εVar₁ εVar₂ εApprox₁ εApprox₂ δProb₁ δProb₂ ηMatch₁ ηMatch₂ : ℝ}
    (h : SatisfiesSGMPhantomHockeyStick matcher s F qHat qHatSGM εVar₁ εApprox₁ δProb₁ ηMatch₁)
    (hVar : εVar₁ ≤ εVar₂) (hApprox : εApprox₁ ≤ εApprox₂)
    (hProb : δProb₁ ≤ δProb₂) (hMatch : ηMatch₁ ≤ ηMatch₂) :
    SatisfiesSGMPhantomHockeyStick matcher s F qHat qHatSGM εVar₂ εApprox₂ δProb₂ ηMatch₂ := by
  rw [satisfiesSGMPhantomHockeyStick_def] at h ⊢; intro ρe; obtain ⟨hV, hP⟩ := h ρe
  exact ⟨hV.trans hVar, (sub_le_sub_left hProb 1).trans (hP.trans (measureReal_mono
    (fun _ ⟨ha, hrec, hm⟩ ↦ ⟨ha.trans hApprox, hrec, fun hle ↦ (hm hle).trans hMatch⟩)
    (measure_ne_top _ _)))⟩

/-- Monotonicity of `SGMPhantomAlignmentStrengthConjectureAt` in the four tolerance parameters. -/
theorem SGMPhantomAlignmentStrengthConjectureAt.mono.{u}
    {alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V}
    {n s : ℕ} {μ' εVar₁ εVar₂ εApprox₁ εApprox₂ δProb₁ δProb₂ ηMatch₁ ηMatch₂ : ℝ}
    (h : SGMPhantomAlignmentStrengthConjectureAt alg n s μ' εVar₁ εApprox₁ δProb₁ ηMatch₁)
    (hVar : εVar₁ ≤ εVar₂) (hApprox : εApprox₁ ≤ εApprox₂)
    (hProb : δProb₁ ≤ δProb₂) (hMatch : ηMatch₁ ≤ ηMatch₂) :
    SGMPhantomAlignmentStrengthConjectureAt alg n s μ' εVar₂ εApprox₂ δProb₂ ηMatch₂ := by
  rw [sgmPhantomAlignmentStrengthConjectureAt_def] at h ⊢
  obtain ⟨qHat, hq, qHatSGM, hqSGM, hle, hall⟩ := h
  exact ⟨qHat, hq, qHatSGM, hqSGM, hle, fun V _ hcard F _ hmean ↦
    (hall V hcard F hmean).mono hVar hApprox hProb hMatch⟩

/-- `SatisfiesExactPhantomHockeyStick` implies `SatisfiesSGMPhantomHockeyStick` for
`optimalSeededMatch` at `qHatSGM = qHat`. -/
theorem SatisfiesExactPhantomHockeyStick.to_sgm {V : Type*} [Fintype V] {s : ℕ}
    {F : Measure unitInterval} [IsFiniteMeasure F] {qHat εVar εApprox δProb ηMatch : ℝ}
    (h : SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar εApprox δProb ηMatch) :
    SatisfiesSGMPhantomHockeyStick (V := V) optimalSeededMatch s F qHat qHat
      εVar εApprox δProb ηMatch := by
  rw [satisfiesSGMPhantomHockeyStick_self_iff]; rw [satisfiesExactPhantomHockeyStick_def] at h
  intro ρe; obtain ⟨hV, hP⟩ := h ρe
  refine ⟨hV, hP.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  exact fun ω ⟨ha, hrec, hm⟩ ↦ ⟨ha, fun hgt ↦ hrec hgt _
    (isOptimalSeededMatch_optimalSeededMatch ω.2.2.1 ω.2.2.2 ω.1 (Equiv.refl V)), hm⟩

/-- `PhantomAlignmentStrengthConjectureAt` implies `SGMPhantomAlignmentStrengthConjectureAt` for
`optimalSeededMatch` with `qHatSGM = qHat`. -/
theorem PhantomAlignmentStrengthConjectureAt.to_sgm.{u} {n s : ℕ}
    {μ' εVar εApprox δProb ηMatch : ℝ}
    (h : PhantomAlignmentStrengthConjectureAt.{u} n s μ' εVar εApprox δProb ηMatch) :
    SGMPhantomAlignmentStrengthConjectureAt.{u}
      (fun {V : Type u} [Fintype V] ↦ optimalSeededMatch (V₁ := V) (V₂ := V))
      n s μ' εVar εApprox δProb ηMatch := by
  rw [phantomAlignmentStrengthConjectureAt_def.{u}] at h
  rw [sgmPhantomAlignmentStrengthConjectureAt_def.{u}]
  obtain ⟨qHat, hq, hall⟩ := h
  exact ⟨qHat, hq, qHat, hq, le_rfl, fun V _ hcard F _ hmean ↦ (hall V hcard F hmean).to_sgm⟩

/-- Joint quantitative `Prop` formulation of the Phantom Alignment Strength Conjecture at
`(n, s, μ')` for a seeded graph matching family `alg`, asserting that a single
distribution-invariant phantom value `qHat ∈ [0, 1]` simultaneously witnesses both the exact
`SatisfiesExactPhantomHockeyStick` law and the algorithmic `SatisfiesSGMPhantomHockeyStick` law
(with `qHat ≤ qHatSGM`) across all `[0, 1]` priors `F` of mean `μ'`. -/
def JointPhantomAlignmentStrengthConjectureAt.{u}
    (alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V)
    (n s : ℕ) (μ' εVar εApprox δProb ηMatch : ℝ) : Prop :=
  ∃ qHat ∈ Set.Icc (0 : ℝ) 1, ∃ qHatSGM ∈ Set.Icc (0 : ℝ) 1, qHat ≤ qHatSGM ∧
    ∀ (V : Type u) [Fintype V], Fintype.card V = n + s →
      ∀ (F : Measure unitInterval) [IsProbabilityMeasure F], unitDistMean F = μ' →
        SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar εApprox δProb ηMatch ∧
          SatisfiesSGMPhantomHockeyStick (V := V) alg s F qHat qHatSGM
            εVar εApprox δProb ηMatch

/-- Definitional unfolding of
`Papers.«arxiv-2103.00624».JointPhantomAlignmentStrengthConjectureAt`. -/
theorem jointPhantomAlignmentStrengthConjectureAt_def.{u}
    (alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V)
    (n s : ℕ) (μ' εVar εApprox δProb ηMatch : ℝ) :
    JointPhantomAlignmentStrengthConjectureAt alg n s μ' εVar εApprox δProb ηMatch =
      ∃ qHat ∈ Set.Icc (0 : ℝ) 1, ∃ qHatSGM ∈ Set.Icc (0 : ℝ) 1, qHat ≤ qHatSGM ∧
        ∀ (V : Type u) [Fintype V], Fintype.card V = n + s →
          ∀ (F : Measure unitInterval) [IsProbabilityMeasure F], unitDistMean F = μ' →
            SatisfiesExactPhantomHockeyStick (V := V) s F qHat εVar εApprox δProb ηMatch ∧
              SatisfiesSGMPhantomHockeyStick (V := V) alg s F qHat qHatSGM
                εVar εApprox δProb ηMatch := rfl

/-- Projection from `JointPhantomAlignmentStrengthConjectureAt` to the exact-matching
`PhantomAlignmentStrengthConjectureAt` with the shared `qHat`. -/
theorem JointPhantomAlignmentStrengthConjectureAt.to_exact.{u}
    {alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V}
    {n s : ℕ} {μ' εVar εApprox δProb ηMatch : ℝ}
    (h : JointPhantomAlignmentStrengthConjectureAt.{u} alg n s μ' εVar εApprox δProb ηMatch) :
    PhantomAlignmentStrengthConjectureAt.{u} n s μ' εVar εApprox δProb ηMatch := by
  rw [jointPhantomAlignmentStrengthConjectureAt_def.{u}] at h
  rw [phantomAlignmentStrengthConjectureAt_def.{u}]
  obtain ⟨qHat, hq, _, _, _, hall⟩ := h
  exact ⟨qHat, hq, fun V _ hcard F _ hmean ↦ (hall V hcard F hmean).1⟩

/-- Projection from `JointPhantomAlignmentStrengthConjectureAt` to the algorithmic
`SGMPhantomAlignmentStrengthConjectureAt` with the shared `qHat` and `qHatSGM`. -/
theorem JointPhantomAlignmentStrengthConjectureAt.to_sgm.{u}
    {alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V}
    {n s : ℕ} {μ' εVar εApprox δProb ηMatch : ℝ}
    (h : JointPhantomAlignmentStrengthConjectureAt.{u} alg n s μ' εVar εApprox δProb ηMatch) :
    SGMPhantomAlignmentStrengthConjectureAt.{u} alg n s μ' εVar εApprox δProb ηMatch := by
  rw [jointPhantomAlignmentStrengthConjectureAt_def.{u}] at h
  rw [sgmPhantomAlignmentStrengthConjectureAt_def.{u}]
  obtain ⟨qHat, hq, qHatSGM, hqSGM, hle, hall⟩ := h
  exact ⟨qHat, hq, qHatSGM, hqSGM, hle, fun V _ hcard F _ hmean ↦ (hall V hcard F hmean).2⟩

/-- Monotonicity of `JointPhantomAlignmentStrengthConjectureAt` in the four tolerance parameters. -/
theorem JointPhantomAlignmentStrengthConjectureAt.mono.{u}
    {alg : ∀ {V : Type u} [Fintype V], SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V}
    {n s : ℕ} {μ' εVar₁ εVar₂ εApprox₁ εApprox₂ δProb₁ δProb₂ ηMatch₁ ηMatch₂ : ℝ}
    (h : JointPhantomAlignmentStrengthConjectureAt.{u} alg n s μ' εVar₁ εApprox₁ δProb₁ ηMatch₁)
    (hVar : εVar₁ ≤ εVar₂) (hApprox : εApprox₁ ≤ εApprox₂)
    (hProb : δProb₁ ≤ δProb₂) (hMatch : ηMatch₁ ≤ ηMatch₂) :
    JointPhantomAlignmentStrengthConjectureAt.{u} alg n s μ' εVar₂ εApprox₂ δProb₂ ηMatch₂ := by
  rw [jointPhantomAlignmentStrengthConjectureAt_def.{u}] at h ⊢
  obtain ⟨qHat, hq, qHatSGM, hqSGM, hle, hall⟩ := h
  exact ⟨qHat, hq, qHatSGM, hqSGM, hle, fun V _ hcard F _ hmean ↦
    let hpair := hall V hcard F hmean
    ⟨hpair.1.mono hVar hApprox hProb hMatch, hpair.2.mono hVar hApprox hProb hMatch⟩⟩

/-- `PhantomAlignmentStrengthConjectureAt` implies `JointPhantomAlignmentStrengthConjectureAt` for
`optimalSeededMatch` with `qHatSGM = qHat`. -/
theorem PhantomAlignmentStrengthConjectureAt.to_joint_optimalSeededMatch.{u} {n s : ℕ}
    {μ' εVar εApprox δProb ηMatch : ℝ}
    (h : PhantomAlignmentStrengthConjectureAt.{u} n s μ' εVar εApprox δProb ηMatch) :
    JointPhantomAlignmentStrengthConjectureAt.{u}
      (fun {V : Type u} [Fintype V] ↦ optimalSeededMatch (V₁ := V) (V₂ := V))
      n s μ' εVar εApprox δProb ηMatch := by
  rw [phantomAlignmentStrengthConjectureAt_def.{u}] at h
  rw [jointPhantomAlignmentStrengthConjectureAt_def.{u}]
  obtain ⟨qHat, hq, hall⟩ := h
  exact ⟨qHat, hq, qHat, hq, le_rfl, fun V _ hcard F _ hmean ↦
    ⟨hall V hcard F hmean, (hall V hcard F hmean).to_sgm⟩⟩

end ConjectureStatements

/-! ### 3. Unconditional null calibration and practitioner decision theorems -/

section PractitionerNullCalibration

/-- Two independent homogeneous Erdős–Rényi random graphs `(G(V, q)).prod (G(V, q))` have the exact
joint distribution `correlatedBernoulliMeasure V (fun _ ↦ q) 0` at zero edge correlation. -/
theorem prod_binomialRandom_eq_correlatedBernoulliMeasure_zero (V : Type*) [Fintype V]
    (q : unitInterval) :
    (G(V, q)).prod (G(V, q)) = correlatedBernoulliMeasure V (fun _ ↦ q) 0 := by
  rw [correlatedBernoulliMeasure_zero_right, inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- **Independent Erdős–Rényi null calibration (`ρT = 0`)**: `(G(V, q)).prod (G(V, q))` equals
`correlatedBernoulliMeasure V (fun _ ↦ q) 0`, has zero total correlation, and evaluates
`brokenHockeyStick qHat qHatSGM` to `qHat` whenever `0 ≤ qHatSGM`. -/
theorem erdosRenyi_null_calibration (V : Type*) [Fintype V] (q : unitInterval) (qHat : ℝ)
    {qHatSGM : ℝ} (hqSGM : 0 ≤ qHatSGM) :
    (G(V, q)).prod (G(V, q)) = correlatedBernoulliMeasure V (fun _ ↦ q) 0 ∧
      graphTotalCorr (fun _ : Sym2 V ↦ q) 0 = 0 ∧
      brokenHockeyStick qHat qHatSGM (graphTotalCorr (fun _ : Sym2 V ↦ q) 0) = qHat := by
  refine ⟨prod_binomialRandom_eq_correlatedBernoulliMeasure_zero V q, by simp, ?_⟩
  rw [graphTotalCorr_const, Set.Icc.coe_zero, brokenHockeyStick_zero_of_nonneg qHat hqSGM]

private lemma pi_dirac_sym2 (V : Type*) [Fintype V] (q : unitInterval) :
    Measure.pi (fun _ : Sym2 V ↦ Measure.dirac q) = Measure.dirac (fun _ : Sym2 V ↦ q) := by
  symm; refine (Measure.pi_eq fun s hs ↦ ?_).symm; classical
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hall : ∀ e : Sym2 V, q ∈ s e
  · have hmem : (fun _ : Sym2 V ↦ q) ∈ Set.univ.pi s := fun e _ ↦ hall e
    rw [Set.indicator_of_mem hmem, Pi.one_apply]; refine (Finset.prod_eq_one fun e _ ↦ ?_).symm
    rw [Measure.dirac_apply' q (hs e), Set.indicator_of_mem (hall e), Pi.one_apply]
  · push Not at hall; obtain ⟨e₀, he₀⟩ := hall
    have hnot : (fun _ : Sym2 V ↦ q) ∉ Set.univ.pi s := fun hm ↦ he₀ (hm e₀ (Set.mem_univ e₀))
    rw [Set.indicator_of_notMem hnot]; refine (Finset.prod_eq_zero (Finset.mem_univ e₀) ?_).symm
    rw [Measure.dirac_apply' q (hs e₀), Set.indicator_of_notMem he₀]

/-- Under a point-mass prior `Measure.dirac q` and `ρe = 0`,
`hierarchicalCorrelatedBernoulliMeasure` has mean `q` and equals `(G(V, q)).prod (G(V, q))`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_dirac_zero (V : Type*) [Fintype V]
    (q : unitInterval) :
    unitDistMean (Measure.dirac q) = (q : ℝ) ∧
      hierarchicalCorrelatedBernoulliMeasure V (fun _ ↦ Measure.dirac q) 0 =
        (G(V, q)).prod (G(V, q)) := by
  refine ⟨by rw [unitDistMean_def, integral_dirac], ?_⟩
  rw [hierarchicalCorrelatedBernoulliMeasure_def, pi_dirac_sym2,
    Measure.dirac_bind (measurable_correlatedBernoulliMeasure V 0),
    prod_binomialRandom_eq_correlatedBernoulliMeasure_zero]

private lemma measurable_graphTotalCorr (V : Type*) [Fintype V] (ρe : unitInterval) :
    Measurable (fun p : Sym2 V → unitInterval ↦ graphTotalCorr p ρe) := by
  classical
  have hm : Measurable (bernoulliMean (V := V)) := by rw [funext bernoulliMean_def]; fun_prop
  have hv : Measurable (bernoulliVar (V := V)) := by rw [funext bernoulliVar_def]; fun_prop
  have hh : Measurable (heterogeneityCorr (V := V)) := by
    rw [funext heterogeneityCorr_def]; exact hv.div (hm.mul (measurable_const.sub hm))
  rw [show (fun p : Sym2 V → unitInterval ↦ graphTotalCorr p ρe) =
      fun p ↦ 1 - (1 - heterogeneityCorr p) * (1 - (ρe : ℝ)) from
      funext fun p ↦ (graphTotalCorr_def p ρe).trans (totalCorr_def _ _)]
  fun_prop

private lemma measurableSet_abs_sub_brokenHockeyStick_le {V : Type*} [Fintype V]
    (g : Finset V → SimpleGraph V × SimpleGraph V → ℝ) (ρe : unitInterval)
    (qHat qHatSGM εApprox : ℝ) :
    MeasurableSet {ω : Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) |
      |g ω.1 ω.2.2 - brokenHockeyStick qHat qHatSGM (graphTotalCorr ω.2.1 ρe)| ≤ εApprox} := by
  have hbhs : Measurable (brokenHockeyStick qHat qHatSGM) := by
    rw [funext (brokenHockeyStick_def qHat qHatSGM)]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_id measurable_const
  exact (continuous_abs.measurable.comp ((measurable_finset_graphs g).sub (hbhs.comp
    ((measurable_graphTotalCorr V ρe).comp (measurable_fst.comp measurable_snd)))))
    measurableSet_Iic

/-- High-probability null calibration from `SatisfiesSGMPhantomHockeyStick` at `Measure.dirac q`:
when `0 ≤ qHatSGM`, sampling `SH ~ uniformSeedMeasure V s` independently of
`(H₁, H₂) ~ (G(V, q)).prod (G(V, q))` estimates `qHat` within `εApprox` with probability at least
`1 - δProb`. -/
theorem null_calibration_prob_of_satisfiesSGMPhantomHockeyStick {V : Type*} [Fintype V]
    (matcher : SimpleGraph V → SimpleGraph V → Finset V → (V ≃ V) → V ≃ V) (s : ℕ)
    (q : unitInterval) {qHat qHatSGM εVar εApprox δProb ηMatch : ℝ} (hqSGM : 0 ≤ qHatSGM)
    (h : SatisfiesSGMPhantomHockeyStick matcher s (Measure.dirac q)
      qHat qHatSGM εVar εApprox δProb ηMatch) :
    1 - δProb ≤ ((uniformSeedMeasure V s).prod ((G(V, q)).prod (G(V, q)))).real
      {x | |restrictedAlignmentStrength x.2.1 x.2.2 x.1 (Equiv.refl V)
        (matcher x.2.1 x.2.2 x.1 (Equiv.refl V)) - qHat| ≤ εApprox} := by
  have _ : IsFiniteMeasure (uniformSeedMeasure V s) := by
    rw [uniformSeedMeasure_def]; infer_instance
  have _ : IsProbabilityMeasure G(V, q) := by
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]; infer_instance
  rw [satisfiesSGMPhantomHockeyStick_def] at h; obtain ⟨_, hP⟩ := h 0
  let g : Finset V → SimpleGraph V × SimpleGraph V → ℝ := fun S H ↦
    restrictedAlignmentStrength H.1 H.2 S (Equiv.refl V) (matcher H.1 H.2 S (Equiv.refl V))
  have hE' := measurableSet_abs_sub_brokenHockeyStick_le g 0 qHat qHatSGM εApprox
  have hle : 1 - δProb ≤ (seededParamGraphMeasure V s (Measure.dirac q) 0).real
      {ω | |g ω.1 ω.2.2 - brokenHockeyStick qHat qHatSGM (graphTotalCorr ω.2.1 0)| ≤ εApprox} :=
    hP.trans (measureReal_mono (fun _ hω ↦ hω.1) (measure_ne_top _ _))
  let Φ : Finset V × (SimpleGraph V × SimpleGraph V) →
      Finset V × (Sym2 V → unitInterval) × (SimpleGraph V × SimpleGraph V) :=
    Prod.map id (Prod.mk (fun _ : Sym2 V ↦ q))
  have hmap : ((uniformSeedMeasure V s).prod ((G(V, q)).prod (G(V, q)))).map Φ =
      seededParamGraphMeasure V s (Measure.dirac q) 0 :=
    (Measure.map_prod_map _ _ measurable_id measurable_prodMk_left).symm.trans (by
      rw [Measure.map_id, seededParamGraphMeasure_def, pi_dirac_sym2,
        Measure.dirac_bind (measurable_paramGraphKernel V 0),
        prod_binomialRandom_eq_correlatedBernoulliMeasure_zero])
  rw [← hmap, map_measureReal_apply (measurable_id.prodMap measurable_prodMk_left) hE'] at hle
  refine hle.trans (le_of_eq (congrArg _ ?_))
  ext ⟨S, H₁, H₂⟩
  simp only [Set.mem_preimage, g, Prod.map_apply, id_eq, Set.mem_ofPred_eq,
    graphTotalCorr_const, Set.Icc.coe_zero, brokenHockeyStick_zero_of_nonneg qHat hqSGM]

/-- **Practitioner gap-test recovery and total-correlation estimation**: suppose `0 ≤ qHat`,
`qHat ≤ qHatSGM`, and `2 * εApprox < εGap`. Whenever the observed alignment strength exceeds the
calibrated null alignment strength by more than `εGap` on the high-probability events,
`qHatSGM < ρTG`, `φHatG = Equiv.refl V`, and the observed alignment strength estimates `ρTG` within
`εApprox`. -/
theorem practitioner_gap_recovery {V : Type*} [Fintype V]
    {qHat qHatSGM ρTG εApprox εGap : ℝ}
    {H₁ H₂ G₁ G₂ : SimpleGraph V} {SH SG : Finset V} {φHatH φHatG : V ≃ V}
    (hq : 0 ≤ qHat) (hqSGM : qHat ≤ qHatSGM) (hGap : 2 * εApprox < εGap)
    (hNull : |restrictedAlignmentStrength H₁ H₂ SH (Equiv.refl V) φHatH -
      brokenHockeyStick qHat qHatSGM 0| ≤ εApprox)
    (hObs : |restrictedAlignmentStrength G₁ G₂ SG (Equiv.refl V) φHatG -
      brokenHockeyStick qHat qHatSGM ρTG| ≤ εApprox)
    (hRec : qHatSGM < ρTG → φHatG = Equiv.refl V)
    (hExceed : restrictedAlignmentStrength H₁ H₂ SH (Equiv.refl V) φHatH + εGap <
      restrictedAlignmentStrength G₁ G₂ SG (Equiv.refl V) φHatG) :
    qHatSGM < ρTG ∧ φHatG = Equiv.refl V ∧
      |restrictedAlignmentStrength G₁ G₂ SG (Equiv.refl V) φHatG - ρTG| ≤ εApprox := by
  rw [brokenHockeyStick_zero_of_nonneg qHat (hq.trans hqSGM)] at hNull
  have hgt : qHat + (εGap - 2 * εApprox) < brokenHockeyStick qHat qHatSGM ρTG := by
    linarith [(abs_le.mp hNull).1, (abs_le.mp hObs).2]
  obtain ⟨hρ_gt, hcurve_eq⟩ :=
    brokenHockeyStick_eq_self_of_gt_add (show 0 < εGap - 2 * εApprox by linarith) hgt
  exact ⟨hρ_gt, hRec hρ_gt, hcurve_eq ▸ hObs⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `practitioner_gap_recovery` on
`pathGraph 4` (`qHat = qHatSGM = 1 / 3`, `ρTG = 1`, `εApprox = 1 / 10`, `εGap = 1 / 2`). -/
theorem exists_practitioner_gap_recovery_witness :
    ∃ (qHat qHatSGM ρTG εApprox εGap : ℝ)
      (H₁ H₂ G₁ G₂ : SimpleGraph (Fin 4)) (SH SG : Finset (Fin 4))
      (φHatH φHatG : Fin 4 ≃ Fin 4),
      0 ≤ qHat ∧ qHat ≤ qHatSGM ∧ 2 * εApprox < εGap ∧
      |restrictedAlignmentStrength H₁ H₂ SH (Equiv.refl (Fin 4)) φHatH -
        brokenHockeyStick qHat qHatSGM 0| ≤ εApprox ∧
      |restrictedAlignmentStrength G₁ G₂ SG (Equiv.refl (Fin 4)) φHatG -
        brokenHockeyStick qHat qHatSGM ρTG| ≤ εApprox ∧
      (qHatSGM < ρTG → φHatG = Equiv.refl (Fin 4)) ∧
      restrictedAlignmentStrength H₁ H₂ SH (Equiv.refl (Fin 4)) φHatH + εGap <
        restrictedAlignmentStrength G₁ G₂ SG (Equiv.refl (Fin 4)) φHatG ∧
      qHatSGM < ρTG ∧ φHatG = Equiv.refl (Fin 4) ∧
      |restrictedAlignmentStrength G₁ G₂ SG (Equiv.refl (Fin 4)) φHatG - ρTG| ≤ εApprox := by
  have hq : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hqSGM : (1 / 3 : ℝ) ≤ 1 / 3 := le_rfl
  have hGap : (2 : ℝ) * (1 / 10) < 1 / 2 := by norm_num
  have hNull : |restrictedAlignmentStrength (pathGraph 4) (pathGraph 4) (∅ : Finset (Fin 4))
      (Equiv.refl (Fin 4)) (Equiv.swap (0 : Fin 4) 1) -
      brokenHockeyStick (1 / 3) (1 / 3) 0| ≤ 1 / 10 := by
    rw [restrictedAlignmentStrength_empty, fullAlignmentStrength_pathGraph_four_swap,
      brokenHockeyStick_zero_of_nonneg (1 / 3) (by norm_num)]
    norm_num
  have hObs : |restrictedAlignmentStrength (pathGraph 4) (pathGraph 4) (∅ : Finset (Fin 4))
      (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4)) -
      brokenHockeyStick (1 / 3) (1 / 3) 1| ≤ 1 / 10 := by
    rw [restrictedAlignmentStrength_empty, fullAlignmentStrength_pathGraph_four_refl,
      brokenHockeyStick_of_gt (by norm_num : (1 / 3 : ℝ) < 1)]
    norm_num
  have hRec : (1 / 3 : ℝ) < 1 → Equiv.refl (Fin 4) = Equiv.refl (Fin 4) := fun _ ↦ rfl
  have hExceed : restrictedAlignmentStrength (pathGraph 4) (pathGraph 4) (∅ : Finset (Fin 4))
      (Equiv.refl (Fin 4)) (Equiv.swap (0 : Fin 4) 1) + 1 / 2 <
      restrictedAlignmentStrength (pathGraph 4) (pathGraph 4) (∅ : Finset (Fin 4))
        (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4)) := by
    rw [restrictedAlignmentStrength_empty, restrictedAlignmentStrength_empty,
      fullAlignmentStrength_pathGraph_four_swap, fullAlignmentStrength_pathGraph_four_refl]
    norm_num
  exact ⟨1 / 3, 1 / 3, 1, 1 / 10, 1 / 2, pathGraph 4, pathGraph 4, pathGraph 4, pathGraph 4,
    ∅, ∅, Equiv.swap (0 : Fin 4) 1, Equiv.refl (Fin 4),
    hq, hqSGM, hGap, hNull, hObs, hRec, hExceed,
    practitioner_gap_recovery hq hqSGM hGap hNull hObs hRec hExceed⟩

private lemma integral_edgeIndicator_binomialRandom {V : Type*} [Finite V] (q : unitInterval)
    {e : Sym2 V} (he : ¬ e.IsDiag) [∀ G : SimpleGraph V, Decidable (e ∈ G.edgeSet)] :
    ∫ G, (if e ∈ G.edgeSet then (1 : ℝ) else 0) ∂G(V, q) = (q : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hEq : (fun G : SimpleGraph V ↦ if e ∈ G.edgeSet then (1 : ℝ) else 0) =
      ({G : SimpleGraph V | e ∈ G.edgeSet}).indicator (1 : SimpleGraph V → ℝ) := by
    ext G; by_cases hG : e ∈ G.edgeSet <;> simp [hG]
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom V q, hEq,
    integral_indicator_one (Set.toFinite _).measurableSet,
    inhomogeneousRandomMeasure_real_edge_mem (fun _ ↦ q) he]

private lemma card_filter_nonDiagSym2Finset_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    #((nonDiagSym2Finset V).filter (fun e ↦ ∀ v ∈ e, v ∉ S)) =
      (Fintype.card V - #S).choose 2 := by
  let emb : Sym2 {v : V // v ∉ S} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmap : (nonDiagSym2Finset {v : V // v ∉ S}).map emb =
      (nonDiagSym2Finset V).filter (fun e ↦ ∀ v ∈ e, v ∉ S) := by
    ext e; simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Finset.mem_filter,
      mem_nonDiagSym2Finset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ u v =>
      refine ⟨fun h ↦ he₀ (Sym2.mk_isDiag_iff.mpr (Subtype.ext (Sym2.mk_isDiag_iff.mp h))), ?_⟩
      intro x hx; rcases Sym2.mem_iff.mp (by simpa using hx) with rfl | rfl
      · exact u.2
      · exact v.2
    · rintro ⟨hnd, hS⟩; induction e using Sym2.ind with | _ u v =>
      refine ⟨s(⟨u, hS u (Sym2.mem_mk_left u v)⟩, ⟨v, hS v (Sym2.mem_mk_right u v)⟩), ?_, by simp⟩
      exact fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h)))
  rw [← hmap, Finset.card_map, card_nonDiagSym2Finset, Fintype.card_subtype_compl, Fintype.card_coe]

/-- **Two-density asymmetric Erdős–Rényi null expectation**: for independent homogeneous
Erdős–Rényi graphs `(H₁, H₂) ~ (G(V, q₁)).prod (G(V, q₂))`, any seed finset `S : Finset V`, and any
bijection `φ : V ≃ V`, the expected restricted disagreement count equals
`((Fintype.card V - #S).choose 2 : ℝ) * (q₁ * (1 - q₂) + (1 - q₁) * q₂)`. -/
theorem integral_restrictedDisagreements_prod_binomialRandom {V : Type*} [Fintype V]
    (q₁ q₂ : unitInterval) (S : Finset V) (φ : V ≃ V) :
    ∫ H, (restrictedDisagreements H.1 H.2 S φ : ℝ) ∂((G(V, q₁)).prod (G(V, q₂))) =
      ((Fintype.card V - #S).choose 2 : ℝ) *
        ((q₁ : ℝ) * (1 - (q₂ : ℝ)) + (1 - (q₁ : ℝ)) * (q₂ : ℝ)) := by
  classical
  have _ : Countable V := Finite.to_countable
  have _ : IsProbabilityMeasure G(V, q₁) :=
    inhomogeneousRandomMeasure_const_eq_binomialRandom V q₁ ▸ inferInstance
  have _ : IsProbabilityMeasure G(V, q₂) :=
    inhomogeneousRandomMeasure_const_eq_binomialRandom V q₂ ▸ inferInstance
  set E : Finset (Sym2 V) := (nonDiagSym2Finset V).filter (fun e ↦ ∀ v ∈ e, v ∉ S)
  rw [show (fun H : SimpleGraph V × SimpleGraph V ↦ (restrictedDisagreements H.1 H.2 S φ : ℝ)) =
      fun H ↦ ∑ e ∈ E, (edgeDisagreement H.1 H.2 φ e : ℝ) from funext fun H ↦ by
        rw [cast_restrictedDisagreements_real_eq_sum, Finset.sum_filter],
    integral_finsetSum E (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ e ∈ E,
      ∫ H, (edgeDisagreement H.1 H.2 φ e : ℝ) ∂((G(V, q₁)).prod (G(V, q₂))) =
        (q₁ : ℝ) * (1 - (q₂ : ℝ)) + (1 - (q₁ : ℝ)) * (q₂ : ℝ) := fun e heE ↦ by
    have he : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp heE).1
    have heφ : ¬ (Sym2.map φ e).IsDiag := by
      induction e using Sym2.ind with | _ u v => rw [Sym2.mk_isDiag_iff] at he; simp [he]
    let f₁ : SimpleGraph V → ℝ := fun G ↦ if e ∈ G.edgeSet then 1 else 0
    let f₂ : SimpleGraph V → ℝ := fun G ↦ if Sym2.map φ e ∈ G.edgeSet then 1 else 0
    rw [show (fun H : SimpleGraph V × SimpleGraph V ↦ (edgeDisagreement H.1 H.2 φ e : ℝ)) =
        fun H ↦ (f₁ H.1 + f₂ H.2) - 2 * (f₁ H.1 * f₂ H.2) from funext fun _ ↦ by
          rw [cast_edgeDisagreement_real]; ring,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_prod_mul (f := f₁) (g := f₂),
      integral_prod (f := fun H : SimpleGraph V × SimpleGraph V ↦ f₁ H.1) Integrable.of_finite,
      integral_prod (f := fun H : SimpleGraph V × SimpleGraph V ↦ f₂ H.2) Integrable.of_finite]
    simp only [f₁, f₂, integral_const, probReal_univ, one_smul,
      integral_edgeIndicator_binomialRandom q₁ he, integral_edgeIndicator_binomialRandom q₂ heφ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_nonDiagSym2Finset_notMem,
    nsmul_eq_mul]

/-- Specialization of `integral_restrictedDisagreements_prod_binomialRandom` to `Equiv.refl V`. -/
theorem integral_restrictedDisagreements_refl_prod_binomialRandom {V : Type*} [Fintype V]
    (q₁ q₂ : unitInterval) (S : Finset V) :
    ∫ H, (restrictedDisagreements H.1 H.2 S (Equiv.refl V) : ℝ) ∂((G(V, q₁)).prod (G(V, q₂))) =
      ((Fintype.card V - #S).choose 2 : ℝ) *
        ((q₁ : ℝ) * (1 - (q₂ : ℝ)) + (1 - (q₁ : ℝ)) * (q₂ : ℝ)) :=
  integral_restrictedDisagreements_prod_binomialRandom q₁ q₂ S (Equiv.refl V)

/-- When `(q₁, q₂)` match the restricted densities of `(G₁, G₂)`, the expected restricted
disagreement under `(G(V, q₁)).prod (G(V, q₂))` equals the `Π^S` permutation average. -/
theorem integral_restrictedDisagreements_prod_eq_avg_seededBijections {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) (S : Finset V) (φ : V ≃ V) {q₁ q₂ : unitInterval}
    (hq₁ : (q₁ : ℝ) = restrictedDensity G₁ S) (hq₂ : (q₂ : ℝ) = restrictedDensity G₂ S) :
    ∫ H, (restrictedDisagreements H.1 H.2 S φ : ℝ) ∂((G(V, q₁)).prod (G(V, q₂))) =
      ((Fintype.card V - #S).factorial : ℝ)⁻¹ *
        ∑ ϕ ∈ seededBijections S (Equiv.refl V), (restrictedDisagreements G₁ G₂ S ϕ : ℝ) := by
  rw [integral_restrictedDisagreements_prod_binomialRandom, hq₁, hq₂,
    inv_factorial_mul_sum_restrictedDisagreements]; simp

end PractitionerNullCalibration
end Papers.arxiv_2103_00624
