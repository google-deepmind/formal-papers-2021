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

import Mathlib.Analysis.PSeries
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Hierarchical Parameter Mixtures, Moment Specification, and Block Random Graph Models

Moment-specification theory, common-prior reduction and empirical consistency, scaled-Beta prior
indistinguishability, and block hierarchical extensions of correlated Bernoulli random graphs from
Donniell E. Fishkind, Felix Parker, Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti
Athreya, Carey E. Priebe, and Vince Lyzinski, *"The Phantom Alignment Strength Conjecture:
Practical use of graph matching alignment strength to indicate a meaningful graph match"*
(`arXiv:2103.00624v2`):

1. **Hierarchical $2 \times 2$ edge table and mixture law**:
   `Papers.«arxiv-2103.00624».hierarchicalEdgeProb`,
   `Papers.«arxiv-2103.00624».integral_correlatedEdgeProb`, product singleton law
   `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq`, and joint
   and marginal single-edge event probabilities.
2. **Moment specification, common-prior reduction, and empirical consistency**:
   `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_congr`,
   `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_congr_of_eq`, reduction under
   common `F₀` to `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure`, and almost-sure
   convergence of `Papers.«arxiv-2103.00624».bernoulliMean`,
   `Papers.«arxiv-2103.00624».bernoulliVar`, and `Papers.«arxiv-2103.00624».heterogeneityCorr`.
3. **Five benchmark scaled-Beta priors**:
   `Papers.«arxiv-2103.00624».exists_five_scaledBeta_hierarchical_eq`, matching all five Beta shape
   pairs `(1, 1)`, `(1/2, 1/2)`, `(2, 2)`, `(5, 1)`, `(2, 5)` at mean `1 / 2` across all finite
   vertex types `V` and edge correlations `ρe`.
4. **Block hierarchical model, non-specification, and stochastic twins**:
   `Papers.«arxiv-2103.00624».blockMeanMatrix`, `Papers.«arxiv-2103.00624».condBlockMeasure`, and
   `Papers.«arxiv-2103.00624».blockHierarchicalMeasure`; non-specification between two-block
   experiments A and B sharing `π = [1 / 5, 4 / 5]` and `M = [[3 / 10, 2 / 5], [2 / 5, 1 / 2]]` for
   `2 ≤ |V|` and `ρe < 1` (including `Fin 1040`); and stochastic-twins invariance on Dirac blocks
   at `ρe = 0`.

## Main declarations

- `Papers.«arxiv-2103.00624».hierarchicalEdgeProb`,
  `Papers.«arxiv-2103.00624».integral_correlatedEdgeProb`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_real_edgePair`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_real_mem_and_notMem`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_real_fst_mem`.
- `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_congr`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_congr_of_eq`,
  `hierarchicalCorrelatedBernoulliMeasure_const_eq_correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».tendsto_ae_bernoulliMean_unitDistMean`,
  `Papers.«arxiv-2103.00624».tendsto_ae_bernoulliVar_unitDistVar`,
  `Papers.«arxiv-2103.00624».tendsto_ae_heterogeneityCorr_unitDistHeterogeneityCorr`.
- `Papers.«arxiv-2103.00624».exists_five_scaledBeta_hierarchical_eq`.
- `Papers.«arxiv-2103.00624».blockMeanMatrix`, `Papers.«arxiv-2103.00624».condBlockMeasure`,
  `Papers.«arxiv-2103.00624».blockHierarchicalMeasure`, `Papers.«arxiv-2103.00624».blockExpPi`,
  `Papers.«arxiv-2103.00624».blockExpMeanMatrix`, `Papers.«arxiv-2103.00624».blockExpPriorA`,
  `Papers.«arxiv-2103.00624».blockExpPriorB`,
  `Papers.«arxiv-2103.00624».blockHierarchicalMeasure_blockExpPriorA_ne_B`,
  `Papers.«arxiv-2103.00624».blockHierarchicalMeasure_fin1040_blockExpPriorA_ne_B`,
  `Papers.«arxiv-2103.00624».map_comap_snd_condBlockMeasure_zero`,
  `Papers.«arxiv-2103.00624».map_comap_snd_condBlockMeasure_blockExpPriorB_zero`.

## Source correspondence

`manuscript.tex` (`arXiv:2103.00624v2`):
- `\label{sec:cbrg}`, `\label{thm:new}` (lines 576–650):
  `Papers.«arxiv-2103.00624».hierarchicalEdgeProb`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq`,
  `Papers.«arxiv-2103.00624».hierarchicalCorrelatedBernoulliMeasure_congr`,
  `hierarchicalCorrelatedBernoulliMeasure_const_eq_correlatedBernoulliMeasure`,
  `Papers.«arxiv-2103.00624».tendsto_ae_bernoulliMean_unitDistMean`,
  `Papers.«arxiv-2103.00624».tendsto_ae_heterogeneityCorr_unitDistHeterogeneityCorr`.
- `\label{sec:broken}` (lines 844–859, 946–956):
  `Papers.«arxiv-2103.00624».exists_five_scaledBeta_hierarchical_eq`.
- `\label{sec:block}` (lines 1032–1158): `Papers.«arxiv-2103.00624».blockMeanMatrix`,
  `Papers.«arxiv-2103.00624».condBlockMeasure`,
  `Papers.«arxiv-2103.00624».blockHierarchicalMeasure`,
  `Papers.«arxiv-2103.00624».blockHierarchicalMeasure_blockExpPriorA_ne_B`,
  `Papers.«arxiv-2103.00624».map_comap_snd_condBlockMeasure_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal Finset SimpleGraph Topology

private lemma measure_ext_real_singleton_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  ext A
  rw [(Set.Finite.coe_toFinset (Set.toFinite A)).symm, ← sum_measure_singleton,
    ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← ofReal_measureReal, h x, ofReal_measureReal]

private lemma integrable_of_continuous_unitInterval {F : Measure unitInterval}
    [IsFiniteMeasure F] {g : unitInterval → ℝ} (hg : Continuous g) : Integrable g F :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-! ### 1. Exact hierarchical $2 \times 2$ edge table and closed-form mixture law -/

section EdgeTable

/-- Joint probability of edge-presence indicators `(b₁, b₂) : Bool × Bool` for a single unordered
vertex pair under edge correlation `ρe : unitInterval`, prior mean `μF : ℝ`, and prior
heterogeneity correlation `ρF : ℝ`. -/
def hierarchicalEdgeProb (ρe : unitInterval) (μF ρF : ℝ) (b₁ b₂ : Bool) : ℝ :=
  match b₁, b₂ with
  | true, true => μF - μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF)
  | true, false | false, true => μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF)
  | false, false => 1 - μF - μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF)

section EdgeProbAPI
variable (ρe : unitInterval) (μF ρF : ℝ)
theorem hierarchicalEdgeProb_def (b₁ b₂ : Bool) :
    hierarchicalEdgeProb ρe μF ρF b₁ b₂ = match b₁, b₂ with
      | true, true => μF - μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF)
      | true, false | false, true => μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF)
      | false, false => 1 - μF - μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF) := rfl
@[simp, grind =] theorem hierarchicalEdgeProb_true_true :
    hierarchicalEdgeProb ρe μF ρF true true = μF - μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF) := rfl
@[simp, grind =] theorem hierarchicalEdgeProb_true_false :
    hierarchicalEdgeProb ρe μF ρF true false = μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF) := rfl
@[simp, grind =] theorem hierarchicalEdgeProb_false_true :
    hierarchicalEdgeProb ρe μF ρF false true = μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF) := rfl
@[simp, grind =] theorem hierarchicalEdgeProb_false_false :
    hierarchicalEdgeProb ρe μF ρF false false =
      1 - μF - μF * (1 - μF) * (1 - (ρe : ℝ)) * (1 - ρF) := rfl
/-- Symmetry of `hierarchicalEdgeProb` in `(b₁, b₂)`. -/
theorem hierarchicalEdgeProb_symm (b₁ b₂ : Bool) :
    hierarchicalEdgeProb ρe μF ρF b₂ b₁ = hierarchicalEdgeProb ρe μF ρF b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> rfl
@[simp] theorem sum_hierarchicalEdgeProb :
    ∑ b : Bool × Bool, hierarchicalEdgeProb ρe μF ρF b.1 b.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hierarchicalEdgeProb_true_true, hierarchicalEdgeProb_true_false,
    hierarchicalEdgeProb_false_true, hierarchicalEdgeProb_false_false]; ring
end EdgeProbAPI

private lemma hierarchicalEdgeProb_zero_zero (μF : ℝ) (b₁ b₂ : Bool) :
    hierarchicalEdgeProb 0 μF 0 b₁ b₂ =
      (if b₁ then μF else 1 - μF) * (if b₂ then μF else 1 - μF) := by
  cases b₁ <;> cases b₂ <;> simp only [hierarchicalEdgeProb_true_true,
    hierarchicalEdgeProb_true_false, hierarchicalEdgeProb_false_true,
    hierarchicalEdgeProb_false_false, Set.Icc.coe_zero, ↓reduceIte, Bool.false_eq_true] <;> ring

@[simp] theorem unitDistMean_dirac (m : unitInterval) :
    unitDistMean (Measure.dirac m) = (m : ℝ) := by rw [unitDistMean_def, integral_dirac]
@[simp] theorem unitDistVar_dirac (m : unitInterval) : unitDistVar (Measure.dirac m) = 0 := by
  rw [unitDistVar_def, integral_dirac, unitDistMean_dirac, sub_self, zero_pow two_ne_zero]
@[simp] theorem unitDistHeterogeneityCorr_dirac (m : unitInterval) :
    unitDistHeterogeneityCorr (Measure.dirac m) = 0 := by
  rw [unitDistHeterogeneityCorr_def, unitDistVar_dirac, zero_div]

/-- Integrating `correlatedEdgeProb x ρe b₁ b₂` with respect to any probability measure `F` on
`unitInterval` yields `hierarchicalEdgeProb ρe (unitDistMean F) (unitDistHeterogeneityCorr F)
b₁ b₂`. -/
theorem integral_correlatedEdgeProb (F : Measure unitInterval) [IsProbabilityMeasure F]
    (ρe : unitInterval) (b₁ b₂ : Bool) :
    ∫ x, correlatedEdgeProb x ρe b₁ b₂ ∂F =
      hierarchicalEdgeProb ρe (unitDistMean F) (unitDistHeterogeneityCorr F) b₁ b₂ := by
  have hi1 : Integrable (fun x : unitInterval ↦ (x : ℝ)) F :=
    integrable_of_continuous_unitInterval continuous_subtype_val
  have hi2 : Integrable (fun x : unitInterval ↦ (x : ℝ) ^ 2) F :=
    integrable_of_continuous_unitInterval (by fun_prop)
  have hidiff : ∫ x : unitInterval, ((x : ℝ) - (x : ℝ) ^ 2) ∂F =
      unitDistMean F * (1 - unitDistMean F) * (1 - unitDistHeterogeneityCorr F) := by
    rw [integral_sub hi1 hi2, ← unitDistMean_def, unitDistMean_sub_integral_sq]
  have hidiff_int : Integrable (fun x : unitInterval ↦ (x : ℝ) - (x : ℝ) ^ 2) F :=
    integrable_of_continuous_unitInterval (by fun_prop)
  have hmix : ∫ x : unitInterval, (1 - (ρe : ℝ)) * (x : ℝ) * (1 - (x : ℝ)) ∂F =
      unitDistMean F * (1 - unitDistMean F) * (1 - (ρe : ℝ)) *
        (1 - unitDistHeterogeneityCorr F) := by
    rw [show (fun x : unitInterval ↦ (1 - (ρe : ℝ)) * (x : ℝ) * (1 - (x : ℝ))) =
      fun x : unitInterval ↦ (1 - (ρe : ℝ)) * ((x : ℝ) - (x : ℝ) ^ 2) from funext fun _ ↦ by ring,
      integral_const_mul, hidiff]; ring
  cases b₁ <;> cases b₂
  · simp only [correlatedEdgeProb_false_false, hierarchicalEdgeProb_false_false]
    rw [show (fun x : unitInterval ↦ (1 - (x : ℝ)) ^ 2 + (ρe : ℝ) * (x : ℝ) * (1 - (x : ℝ))) =
      fun x : unitInterval ↦ (1 - (x : ℝ)) - (1 - (ρe : ℝ)) * ((x : ℝ) - (x : ℝ) ^ 2) from
      funext fun _ ↦ by ring, integral_sub (integrable_of_continuous_unitInterval (by fun_prop))
      (hidiff_int.const_mul _), integral_sub (integrable_const 1) hi1, integral_const,
      probReal_univ, one_smul, integral_const_mul, ← unitDistMean_def, hidiff]; ring
  · exact hmix
  · exact hmix
  · simp only [correlatedEdgeProb_true_true, hierarchicalEdgeProb_true_true]
    rw [show (fun x : unitInterval ↦ (x : ℝ) ^ 2 + (ρe : ℝ) * (x : ℝ) * (1 - (x : ℝ))) =
      fun x : unitInterval ↦ (x : ℝ) - (1 - (ρe : ℝ)) * ((x : ℝ) - (x : ℝ) ^ 2) from
      funext fun _ ↦ by ring, integral_sub hi1 (hidiff_int.const_mul _), integral_const_mul,
      ← unitDistMean_def, hidiff]; ring

end EdgeTable

section MixtureLaw

variable {V : Type*} [Fintype V]

/-- Closed-form singleton probability of `(G₁, G₂)` under `hierarchicalCorrelatedBernoulliMeasure`
as the product of `hierarchicalEdgeProb` over all non-diagonal unordered pairs `e`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq [DecidableEq V]
    (F : Sym2 V → Measure unitInterval) [∀ e, IsProbabilityMeasure (F e)]
    (ρe : unitInterval) (G₁ G₂ : SimpleGraph V)
    [DecidablePred (· ∈ G₁.edgeSet)] [DecidablePred (· ∈ G₂.edgeSet)] :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {(G₁, G₂)} =
      ∏ e ∈ nonDiagSym2Finset V,
        hierarchicalEdgeProb ρe (unitDistMean (F e)) (unitDistHeterogeneityCorr (F e))
          (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet)) := by
  rw [hierarchicalCorrelatedBernoulliMeasure_real_singleton]
  let f : Sym2 V → unitInterval → ℝ := fun e q ↦
    if e ∈ nonDiagSym2Finset V then
      correlatedEdgeProb q ρe (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet)) else 1
  have hprod : ∀ p : Sym2 V → unitInterval,
      correlatedBernoulliWeight p ρe G₁ G₂ = ∏ e : Sym2 V, f e (p e) := fun p ↦ by
    rw [correlatedBernoulliWeight_def]
    simpa [f] using (Finset.prod_ite_mem Finset.univ (nonDiagSym2Finset V) fun e ↦
      correlatedEdgeProb (p e) ρe (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet))).symm
  simp_rw [hprod]; rw [MeasureTheory.integral_fintype_prod_eq_prod f]
  have hf_int : ∀ e : Sym2 V, ∫ q, f e q ∂(F e) =
      if e ∈ nonDiagSym2Finset V then
        hierarchicalEdgeProb ρe (unitDistMean (F e)) (unitDistHeterogeneityCorr (F e))
          (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet)) else 1 := fun e ↦ by
    dsimp only [f]; split_ifs with he
    · exact integral_correlatedEdgeProb (F e) ρe _ _
    · rw [integral_const, probReal_univ, one_smul]
  simp_rw [hf_int]
  simpa using Finset.prod_ite_mem Finset.univ (nonDiagSym2Finset V) fun e ↦
    hierarchicalEdgeProb ρe (unitDistMean (F e)) (unitDistHeterogeneityCorr (F e))
      (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet))

section SingleEdge

variable (F : Sym2 V → Measure unitInterval) [∀ e, IsProbabilityMeasure (F e)] (ρe : unitInterval)

private lemma hierarchicalCorrelatedBernoulliMeasure_real_of_coord
    (e : Sym2 V) {A : Set (SimpleGraph V × SimpleGraph V)} {h : unitInterval → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ q, 0 ≤ h q)
    (hA : ∀ p : Sym2 V → unitInterval, (correlatedBernoulliMeasure V p ρe).real A = h (p e)) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real A = ∫ q, h q ∂(F e) := by
  rw [measureReal_def, hierarchicalCorrelatedBernoulliMeasure_apply]
  simp_rw [show ∀ p : Sym2 V → unitInterval,
    correlatedBernoulliMeasure V p ρe A = ENNReal.ofReal (h (p e)) from
    fun p ↦ by rw [← ofReal_measureReal, hA p]]
  refine (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun p : Sym2 V → unitInterval ↦ hh_nonneg (p e))
    (hh_meas.comp (measurable_pi_apply (a := e))).aestronglyMeasurable).symm.trans ?_
  rw [← (measurePreserving_eval F e).map_eq,
    integral_map (measurable_pi_apply e).aemeasurable hh_meas.aestronglyMeasurable]

/-- Joint marginal probability of `(decide (e ∈ x.1.edgeSet), decide (e ∈ x.2.edgeSet))` for any
non-diagonal pair `e` under `hierarchicalCorrelatedBernoulliMeasure V F ρe`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_real_edgePair
    {e : Sym2 V} (he : ¬ e.IsDiag) (b₁ b₂ : Bool) [∀ G : SimpleGraph V, Decidable (e ∈ G.edgeSet)] :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x : SimpleGraph V × SimpleGraph V |
      decide (e ∈ x.1.edgeSet) = b₁ ∧ decide (e ∈ x.2.edgeSet) = b₂} =
      hierarchicalEdgeProb ρe (unitDistMean (F e)) (unitDistHeterogeneityCorr (F e)) b₁ b₂ := by
  have hm : Measurable fun q : unitInterval ↦ correlatedEdgeProb q ρe b₁ b₂ := by
    cases b₁ <;> cases b₂ <;> simp only [correlatedEdgeProb_true_true,
      correlatedEdgeProb_true_false, correlatedEdgeProb_false_true,
      correlatedEdgeProb_false_false] <;> fun_prop
  rw [hierarchicalCorrelatedBernoulliMeasure_real_of_coord F ρe e hm
    (fun q ↦ correlatedEdgeProb_nonneg q ρe b₁ b₂)
    (fun p ↦ correlatedBernoulliMeasure_real_edgePair p ρe he b₁ b₂), integral_correlatedEdgeProb]

@[simp] theorem hierarchicalCorrelatedBernoulliMeasure_real_mem_and_mem
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x | e ∈ x.1.edgeSet ∧ e ∈ x.2.edgeSet} =
      unitDistMean (F e) - unitDistMean (F e) * (1 - unitDistMean (F e)) *
        (1 - (ρe : ℝ)) * (1 - unitDistHeterogeneityCorr (F e)) := by
  classical simpa using hierarchicalCorrelatedBernoulliMeasure_real_edgePair F ρe he true true
@[simp] theorem hierarchicalCorrelatedBernoulliMeasure_real_mem_and_notMem
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x | e ∈ x.1.edgeSet ∧ e ∉ x.2.edgeSet} =
      unitDistMean (F e) * (1 - unitDistMean (F e)) *
        (1 - (ρe : ℝ)) * (1 - unitDistHeterogeneityCorr (F e)) := by
  classical simpa using hierarchicalCorrelatedBernoulliMeasure_real_edgePair F ρe he true false
@[simp] theorem hierarchicalCorrelatedBernoulliMeasure_real_notMem_and_mem
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x | e ∉ x.1.edgeSet ∧ e ∈ x.2.edgeSet} =
      unitDistMean (F e) * (1 - unitDistMean (F e)) *
        (1 - (ρe : ℝ)) * (1 - unitDistHeterogeneityCorr (F e)) := by
  classical simpa using hierarchicalCorrelatedBernoulliMeasure_real_edgePair F ρe he false true
@[simp] theorem hierarchicalCorrelatedBernoulliMeasure_real_notMem_and_notMem
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x | e ∉ x.1.edgeSet ∧ e ∉ x.2.edgeSet} =
      1 - unitDistMean (F e) - unitDistMean (F e) * (1 - unitDistMean (F e)) *
        (1 - (ρe : ℝ)) * (1 - unitDistHeterogeneityCorr (F e)) := by
  classical simpa using hierarchicalCorrelatedBernoulliMeasure_real_edgePair F ρe he false false
@[simp] theorem hierarchicalCorrelatedBernoulliMeasure_real_fst_mem {e : Sym2 V} (he : ¬ e.IsDiag) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x | e ∈ x.1.edgeSet} =
      unitDistMean (F e) := by
  rw [hierarchicalCorrelatedBernoulliMeasure_real_of_coord F ρe e measurable_subtype_coe
    (fun q ↦ q.2.1) fun p ↦ ((isCorrelatedBernoulliPair_def _ _ _ _ _).mp
      (isCorrelatedBernoulliPair_fst_snd p ρe) |>.2.2.2.1 e he).1, ← unitDistMean_def]
@[simp] theorem hierarchicalCorrelatedBernoulliMeasure_real_snd_mem {e : Sym2 V} (he : ¬ e.IsDiag) :
    (hierarchicalCorrelatedBernoulliMeasure V F ρe).real {x | e ∈ x.2.edgeSet} =
      unitDistMean (F e) := by
  rw [hierarchicalCorrelatedBernoulliMeasure_real_of_coord F ρe e measurable_subtype_coe
    (fun q ↦ q.2.1) fun p ↦ ((isCorrelatedBernoulliPair_def _ _ _ _ _).mp
      (isCorrelatedBernoulliPair_fst_snd p ρe) |>.2.2.2.1 e he).2, ← unitDistMean_def]

end SingleEdge

end MixtureLaw

/-! ### 2. Moment specification, common-prior reduction, and empirical consistency -/

section MomentSpecification

/-- **Moment-specification theorem for hierarchical correlated Bernoulli random graphs**:
given edge correlation `ρe : unitInterval`, the joint distribution of `(G₁, G₂)` under independent
`[0, 1]`-valued edge-parameter priors `F` is completely determined by `unitDistMean (F e)` and
(whenever `unitDistMean (F e) ∉ {0, 1}`) `unitDistHeterogeneityCorr (F e)` across all non-diagonal
pairs `e : Sym2 V`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_congr {V : Type*} [Fintype V] (ρe : unitInterval)
    {F₁ F₂ : Sym2 V → Measure unitInterval} [∀ e, IsProbabilityMeasure (F₁ e)]
    [∀ e, IsProbabilityMeasure (F₂ e)]
    (hμ : ∀ e : Sym2 V, ¬ e.IsDiag → unitDistMean (F₁ e) = unitDistMean (F₂ e))
    (hρ : ∀ e : Sym2 V, ¬ e.IsDiag → unitDistMean (F₁ e) ≠ 0 → unitDistMean (F₁ e) ≠ 1 →
      unitDistHeterogeneityCorr (F₁ e) = unitDistHeterogeneityCorr (F₂ e)) :
    hierarchicalCorrelatedBernoulliMeasure V F₁ ρe =
      hierarchicalCorrelatedBernoulliMeasure V F₂ ρe := by
  classical
  refine measure_ext_real_singleton_finite fun ⟨G₁, G₂⟩ ↦ ?_
  rw [hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq,
    hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq]
  refine Finset.prod_congr rfl fun e heU ↦ ?_
  have he : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp heU
  rw [← hμ e he]
  by_cases h0 : unitDistMean (F₁ e) = 0
  · cases decide (e ∈ G₁.edgeSet) <;> cases decide (e ∈ G₂.edgeSet) <;> simp [h0]
  · by_cases h1 : unitDistMean (F₁ e) = 1
    · cases decide (e ∈ G₁.edgeSet) <;> cases decide (e ∈ G₂.edgeSet) <;> simp [h1]
    · rw [hρ e he h0 h1]

/-- Unconditional moment-specification corollary: if two prior families `F₁` and `F₂` agree in
`unitDistMean` and `unitDistHeterogeneityCorr` on all non-diagonal pairs, they induce the same
`hierarchicalCorrelatedBernoulliMeasure`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_congr_of_eq {V : Type*} [Fintype V]
    (ρe : unitInterval) {F₁ F₂ : Sym2 V → Measure unitInterval}
    [∀ e, IsProbabilityMeasure (F₁ e)] [∀ e, IsProbabilityMeasure (F₂ e)]
    (hμ : ∀ e : Sym2 V, ¬ e.IsDiag → unitDistMean (F₁ e) = unitDistMean (F₂ e))
    (hρ : ∀ e : Sym2 V, ¬ e.IsDiag →
      unitDistHeterogeneityCorr (F₁ e) = unitDistHeterogeneityCorr (F₂ e)) :
    hierarchicalCorrelatedBernoulliMeasure V F₁ ρe =
      hierarchicalCorrelatedBernoulliMeasure V F₂ ρe :=
  hierarchicalCorrelatedBernoulliMeasure_congr ρe hμ fun e he _ _ ↦ hρ e he

private lemma unitDistHeterogeneityCorr_mem_Icc_of_prob (F : Measure unitInterval)
    [IsProbabilityMeasure F] : unitDistHeterogeneityCorr F ∈ Set.Icc 0 1 := by
  by_cases h0 : unitDistMean F = 0
  · rw [unitDistHeterogeneityCorr_def, h0]; norm_num
  · by_cases h1 : unitDistMean F = 1
    · rw [unitDistHeterogeneityCorr_def, h1]; norm_num
    · exact unitDistHeterogeneityCorr_mem_Icc h0 h1

/-- For every probability measure `F` on `unitInterval` and `ρe : unitInterval`, the combined total
correlation `totalCorr (unitDistHeterogeneityCorr F) (ρe : ℝ)` lies in `[0, 1]`. -/
theorem totalCorr_unitDistHeterogeneityCorr_mem_Icc (F : Measure unitInterval)
    [IsProbabilityMeasure F] (ρe : unitInterval) :
    totalCorr (unitDistHeterogeneityCorr F) (ρe : ℝ) ∈ Set.Icc 0 1 :=
  totalCorr_mem_Icc (unitDistHeterogeneityCorr_mem_Icc_of_prob F) ρe.2

/-- **Common-prior reduction to correlated Erdős–Rényi**: when every edge parameter is drawn
independently from a common `[0, 1]`-distribution `F₀`, the resulting hierarchical correlated
Bernoulli random graph law coincides with `correlatedBernoulliMeasure` at constant parameter
`unitDistMean F₀` and effective correlation `totalCorr (unitDistHeterogeneityCorr F₀) (ρe : ℝ)`. -/
theorem hierarchicalCorrelatedBernoulliMeasure_const_eq_correlatedBernoulliMeasure
    (V : Type*) [Fintype V] (F₀ : Measure unitInterval) [IsProbabilityMeasure F₀]
    (ρe : unitInterval) :
    hierarchicalCorrelatedBernoulliMeasure V (fun _ ↦ F₀) ρe =
      correlatedBernoulliMeasure V (fun _ ↦ ⟨unitDistMean F₀, unitDistMean_mem_Icc F₀⟩)
        ⟨totalCorr (unitDistHeterogeneityCorr F₀) (ρe : ℝ),
          totalCorr_unitDistHeterogeneityCorr_mem_Icc F₀ ρe⟩ := by
  classical
  refine measure_ext_real_singleton_finite fun ⟨G₁, G₂⟩ ↦ ?_
  rw [hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq,
    correlatedBernoulliMeasure_real_singleton, correlatedBernoulliWeight_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases decide (e ∈ G₁.edgeSet) <;> cases decide (e ∈ G₂.edgeSet) <;>
    simp only [hierarchicalEdgeProb_true_true, hierarchicalEdgeProb_true_false,
      hierarchicalEdgeProb_false_true, hierarchicalEdgeProb_false_false,
      correlatedEdgeProb_true_true, correlatedEdgeProb_true_false,
      correlatedEdgeProb_false_true, correlatedEdgeProb_false_false, totalCorr_def] <;> ring

end MomentSpecification

section EmpiricalConsistency

open ProbabilityTheory

private lemma nat_sq_le_four_mul_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hnat : n * n ≤ 2 * (2 * n.choose 2) := by
    rw [hchoose]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + k - 1 = k + 1 by omega]; nlinarith
  have hcast : ((n * n : ℕ) : ℝ) ≤ ((2 * (2 * n.choose 2) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hcast; linarith

variable {V : ℕ → Type*} [∀ n, Fintype (V n)]

private lemma tendsto_ae_nonDiag_avg (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (F₀ : Measure unitInterval) [IsProbabilityMeasure F₀]
    {g : unitInterval → ℝ} (hg_cont : Continuous g) (hg_Icc : ∀ x, g x ∈ Set.Icc 0 1) :
    ∀ᵐ p ∂Measure.infinitePi (fun n ↦ Measure.pi (fun _ : Sym2 (V n) ↦ F₀)),
      Tendsto (fun n ↦
        (@Finset.sum _ _ _ (@nonDiagSym2Finset (V n) _ (Classical.decEq (V n)))
          fun e ↦ g (p n e)) / ((Fintype.card (V n)).choose 2 : ℝ))
        atTop (𝓝 (∫ x, g x ∂F₀)) := by
  set m : ℝ := ∫ x, g x ∂F₀
  let Y : ∀ n, (Sym2 (V n) → unitInterval) → ℝ := fun n q ↦
    (@Finset.sum _ _ _ (@nonDiagSym2Finset (V n) _ (Classical.decEq (V n))) fun e ↦ g (q e)) /
      ((Fintype.card (V n)).choose 2 : ℝ)
  have hae_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ p ∂Measure.infinitePi (fun n ↦ Measure.pi (fun _ : Sym2 (V n) ↦ F₀)),
        ∀ᶠ n in atTop, |Y n (p n) - m| < ε := fun ε hε ↦ by
    let s : ℕ → Set (∀ n, Sym2 (V n) → unitInterval) := fun n ↦ {p | ε ≤ |Y n (p n) - m|}
    let b : ℕ → ℝ := fun n ↦ (if n < 2 then (1 : ℝ) else 0) + (1 / ε ^ 2) * (1 / (n : ℝ) ^ 2)
    have hb_sum : Summable b :=
      (summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦
        ite_eq_right (by simpa [Finset.mem_range] using hn)).add
        ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (1 / ε ^ 2))
    have hbound : ∀ n : ℕ,
        Measure.infinitePi (fun k ↦ Measure.pi (fun _ : Sym2 (V k) ↦ F₀)) (s n) ≤
          ENNReal.ofReal (b n) := fun n ↦ by
      by_cases hn2 : n < 2
      · have hb1 : 1 ≤ b n := by
          dsimp only [b]; rw [ite_eq_left hn2]
          linarith [show 0 ≤ (1 / ε ^ 2) * (1 / (n : ℝ) ^ 2) by positivity]
        exact (measure_mono (Set.subset_univ _)).trans
          (by rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hb1)
      · have hn_ge : 2 ≤ n := Nat.le_of_not_lt hn2
        let _ : DecidableEq (V n) := Classical.decEq (V n)
        have hcn : Fintype.card (V n) = n := hcard n (by omega)
        set N : ℝ := (n.choose 2 : ℝ)
        have hNpos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn_ge)
        have hY_cont : Continuous (Y n) := by dsimp only [Y]; fun_prop
        have hmSet : MeasurableSet {q : Sym2 (V n) → unitInterval | ε ≤ |Y n q - m|} :=
          measurableSet_Ici.preimage ((hY_cont.sub continuous_const).abs.measurable)
        rw [show s n = (fun p : ∀ k, Sym2 (V k) → unitInterval ↦ p n) ⁻¹'
            {q | ε ≤ |Y n q - m|} from rfl,
          ← Measure.map_apply (measurable_pi_apply n) hmSet,
          Measure.infinitePi_map_eval (fun k ↦ Measure.pi (fun _ : Sym2 (V k) ↦ F₀)) n]
        set μn := Measure.pi (fun _ : Sym2 (V n) ↦ F₀)
        let X : Sym2 (V n) → (Sym2 (V n) → unitInterval) → ℝ := fun e q ↦ g (q e)
        have hX_meas : ∀ e, Measurable (X e) :=
          fun e ↦ hg_cont.measurable.comp (measurable_pi_apply e)
        have hX_bdd : ∀ e, ∀ᵐ q ∂μn, X e q ∈ Set.Icc 0 1 :=
          fun e ↦ Eventually.of_forall fun q ↦ hg_Icc (q e)
        have hX_lp : ∀ e, MemLp (X e) 2 μn :=
          fun e ↦ memLp_of_bounded (hX_bdd e) (hX_meas e).aestronglyMeasurable 2
        have hX_mean : ∀ e, μn[X e] = m := fun e ↦ by
          dsimp only [X, m]; rw [← (measurePreserving_eval (fun _ : Sym2 (V n) ↦ F₀) e).map_eq,
            integral_map (measurable_pi_apply e).aemeasurable hg_cont.aestronglyMeasurable]
        have hX_var : ∀ e, variance (X e) μn ≤ 1 / 4 := fun e ↦
          (variance_le_sq_of_bounded (hX_bdd e) (hX_meas e).aemeasurable).trans_eq (by norm_num)
        have hindep : iIndepFun X μn :=
          iIndepFun_pi (X := fun _ : Sym2 (V n) ↦ g) fun _ ↦ hg_cont.measurable.aemeasurable
        have hY_eq : Y n = fun q ↦ N⁻¹ * ∑ e ∈ nonDiagSym2Finset (V n), X e q := by
          ext q; dsimp only [Y, X, N]; rw [hcn, div_eq_inv_mul]
        have hY_bdd : ∀ᵐ q ∂μn, Y n q ∈ Set.Icc 0 1 := Eventually.of_forall fun q ↦ by
          rw [hY_eq]; refine ⟨mul_nonneg (inv_nonneg.mpr hNpos.le)
            (Finset.sum_nonneg fun e _ ↦ (hg_Icc (q e)).1), ?_⟩
          have hle : ∑ e ∈ nonDiagSym2Finset (V n), X e q ≤ N :=
            (Finset.sum_le_sum fun e _ ↦ (hg_Icc (q e)).2).trans_eq
              (by rw [Finset.sum_const, card_nonDiagSym2Finset, hcn, nsmul_eq_mul, mul_one])
          exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNpos.le)).trans_eq
            (inv_mul_cancel₀ hNpos.ne')
        have hY_lp : MemLp (Y n) 2 μn := memLp_of_bounded hY_bdd hY_cont.aestronglyMeasurable 2
        have hY_mean : μn[Y n] = m := by
          rw [hY_eq, integral_const_mul,
            integral_finsetSum _ fun e _ ↦ (hX_lp e).integrable one_le_two]
          simp_rw [hX_mean]; rw [Finset.sum_const, card_nonDiagSym2Finset, hcn, nsmul_eq_mul,
            inv_mul_cancel_left₀ hNpos.ne']
        have hY_var : variance (Y n) μn ≤ 1 / (n : ℝ) ^ 2 := by
          rw [hY_eq, variance_const_mul, show (fun q ↦ ∑ e ∈ nonDiagSym2Finset (V n), X e q) =
            ∑ e ∈ nonDiagSym2Finset (V n), X e by ext q; simp,
            IndepFun.variance_sum (fun e _ ↦ hX_lp e) (fun e₁ _ e₂ _ hne ↦ hindep.indepFun hne)]
          have hsum_le : ∑ e ∈ nonDiagSym2Finset (V n), variance (X e) μn ≤ N * (1 / 4) :=
            (Finset.sum_le_sum fun e _ ↦ hX_var e).trans_eq
              (by rw [Finset.sum_const, card_nonDiagSym2Finset, hcn, nsmul_eq_mul])
          have h1 : N⁻¹ ^ 2 * ∑ e ∈ nonDiagSym2Finset (V n), variance (X e) μn ≤ 1 / (4 * N) :=
            (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hNpos.ne'])
          exact h1.trans ((one_div_le_one_div (by positivity) (by positivity)).mpr
            (nat_sq_le_four_mul_choose_two hn_ge))
        rw [← hY_mean]
        refine (meas_ge_le_variance_div_sq hY_lp hε).trans (ENNReal.ofReal_le_ofReal ?_)
        dsimp only [b]; rw [ite_eq_right hn2, zero_add, div_eq_mul_inv, one_div,
          mul_comm (variance (Y n) μn)]
        exact mul_le_mul_of_nonneg_left hY_var (by positivity)
    have htsum : (∑' n, Measure.infinitePi (fun k ↦ Measure.pi (fun _ : Sym2 (V k) ↦ F₀)) (s n)) ≠
        ∞ := ne_top_of_le_ne_top hb_sum.tsum_ofReal_ne_top (tsum_le_tsum hbound)
    filter_upwards [ae_eventually_notMem htsum] with p hp using hp.mono fun _ hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ hae_eps (1 / ((k : ℝ) + 1)) (by positivity)] with p hp
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp k)
  exact ⟨N, fun n hn ↦ (hN n hn).trans hk⟩

/-- **Strong consistency of the empirical Bernoulli mean**: under independent draws from a common
`[0, 1]`-prior `F₀` along `V n` with `|V n| = n` for `1 ≤ n`, `bernoulliMean (p n)` converges
almost surely to `unitDistMean F₀` as `n → ∞`. -/
theorem tendsto_ae_bernoulliMean_unitDistMean (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (F₀ : Measure unitInterval) [IsProbabilityMeasure F₀] :
    ∀ᵐ p ∂Measure.infinitePi (fun n ↦ Measure.pi (fun _ : Sym2 (V n) ↦ F₀)),
      Tendsto (fun n ↦ bernoulliMean (p n)) atTop (𝓝 (unitDistMean F₀)) := by
  filter_upwards [tendsto_ae_nonDiag_avg hcard F₀ continuous_subtype_val (fun x ↦ x.2)] with p hp
  rw [unitDistMean_def]; refine hp.congr fun n ↦ ?_
  let _ : DecidableEq (V n) := Classical.decEq (V n); exact (bernoulliMean_def (p n)).symm

/-- **Strong consistency of the empirical Bernoulli variance**: under independent draws from a
common `[0, 1]`-prior `F₀` along `V n` with `|V n| = n` for `1 ≤ n`, `bernoulliVar (p n)` converges
almost surely to `unitDistVar F₀` as `n → ∞`. -/
theorem tendsto_ae_bernoulliVar_unitDistVar (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (F₀ : Measure unitInterval) [IsProbabilityMeasure F₀] :
    ∀ᵐ p ∂Measure.infinitePi (fun n ↦ Measure.pi (fun _ : Sym2 (V n) ↦ F₀)),
      Tendsto (fun n ↦ bernoulliVar (p n)) atTop (𝓝 (unitDistVar F₀)) := by
  filter_upwards [tendsto_ae_bernoulliMean_unitDistMean hcard F₀,
    tendsto_ae_nonDiag_avg hcard F₀ (g := fun x : unitInterval ↦ (x : ℝ) ^ 2) (by fun_prop)
      (fun x ↦ ⟨sq_nonneg _, by nlinarith [x.2.1, x.2.2]⟩)] with p hmean hsq
  rw [← unitDistVar_eq F₀]; refine (hsq.sub (hmean.pow 2)).congr fun n ↦ ?_
  let _ : DecidableEq (V n) := Classical.decEq (V n)
  exact (bernoulliVar_eq_mean_sq_sub_sq_mean (p n)).symm

/-- **Strong consistency of the empirical heterogeneity correlation**: when
`unitDistMean F₀ ∉ {0, 1}`, under independent draws from a common `[0, 1]`-prior `F₀` along `V n`
with `|V n| = n` for `1 ≤ n`, `heterogeneityCorr (p n)` converges almost surely to
`unitDistHeterogeneityCorr F₀` as `n → ∞`. -/
theorem tendsto_ae_heterogeneityCorr_unitDistHeterogeneityCorr
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    (F₀ : Measure unitInterval) [IsProbabilityMeasure F₀]
    (hμ0 : unitDistMean F₀ ≠ 0) (hμ1 : unitDistMean F₀ ≠ 1) :
    ∀ᵐ p ∂Measure.infinitePi (fun n ↦ Measure.pi (fun _ : Sym2 (V n) ↦ F₀)),
      Tendsto (fun n ↦ heterogeneityCorr (p n)) atTop (𝓝 (unitDistHeterogeneityCorr F₀)) := by
  have hden : unitDistMean F₀ * (1 - unitDistMean F₀) ≠ 0 :=
    mul_ne_zero hμ0 (sub_ne_zero.mpr hμ1.symm)
  filter_upwards [tendsto_ae_bernoulliMean_unitDistMean hcard F₀,
    tendsto_ae_bernoulliVar_unitDistVar hcard F₀] with p hmean hvar
  rw [unitDistHeterogeneityCorr_def]
  exact (hvar.div (hmean.mul (tendsto_const_nhds.sub hmean)) hden).congr fun n ↦
    (heterogeneityCorr_def (p n)).symm
end EmpiricalConsistency

/-! ### 3. Indistinguishability of the five benchmark scaled-Beta priors -/

section FiveBetaPriors
open ProbabilityTheory
private lemma hierarchical_scaledBeta_eq_of_moments
    {V : Type*} [Fintype V] (ρe : unitInterval) {α₁ β₁ δ₁ α₂ β₂ δ₂ μ' v : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁ : ∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure α₁ β₁ μ' δ₁ = μ')
    (hv₁ : ∫ x : unitInterval, ((x : ℝ) - μ') ^ 2 ∂scaledBetaUnitMeasure α₁ β₁ μ' δ₁ = v)
    (hm₂ : ∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure α₂ β₂ μ' δ₂ = μ')
    (hv₂ : ∫ x : unitInterval, ((x : ℝ) - μ') ^ 2 ∂scaledBetaUnitMeasure α₂ β₂ μ' δ₂ = v) :
    hierarchicalCorrelatedBernoulliMeasure V (fun _ ↦ scaledBetaUnitMeasure α₁ β₁ μ' δ₁) ρe =
      hierarchicalCorrelatedBernoulliMeasure V (fun _ ↦ scaledBetaUnitMeasure α₂ β₂ μ' δ₂) ρe := by
  have hprob₁ : ∀ _ : Sym2 V, IsProbabilityMeasure (scaledBetaUnitMeasure α₁ β₁ μ' δ₁) :=
    fun _ ↦ isProbabilityMeasure_scaledBetaUnitMeasure hα₁ hβ₁ μ' δ₁
  have hprob₂ : ∀ _ : Sym2 V, IsProbabilityMeasure (scaledBetaUnitMeasure α₂ β₂ μ' δ₂) :=
    fun _ ↦ isProbabilityMeasure_scaledBetaUnitMeasure hα₂ hβ₂ μ' δ₂
  have hm₁' : unitDistMean (scaledBetaUnitMeasure α₁ β₁ μ' δ₁) = μ' := by rw [unitDistMean_def, hm₁]
  have hm₂' : unitDistMean (scaledBetaUnitMeasure α₂ β₂ μ' δ₂) = μ' := by rw [unitDistMean_def, hm₂]
  refine @hierarchicalCorrelatedBernoulliMeasure_congr_of_eq V _ ρe _ _ hprob₁ hprob₂
    (fun _ _ ↦ by rw [hm₁', hm₂']) (fun _ _ ↦ ?_)
  rw [unitDistHeterogeneityCorr_def, unitDistHeterogeneityCorr_def, unitDistVar_def,
    unitDistVar_def, hm₁', hm₂', hv₁, hv₂]

/-- **Simultaneous hierarchical graph-law equality across all five benchmark Beta pairs**:
for every target variance `v ∈ (0, 1 / 140]`, there exist strictly positive admissible support
spans `δA, δB, δC, δD, δE` for Beta shape pairs `(1, 1)`, `(1/2, 1/2)`, `(2, 2)`, `(5, 1)`, and
`(2, 5)` at `μ' = 1 / 2` such that all five `hierarchicalCorrelatedBernoulliMeasure` laws coincide
on every finite vertex type `V` and at every edge correlation `ρe : unitInterval`. -/
theorem exists_five_scaledBeta_hierarchical_eq.{u} {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 140) :
    ∃ δA δB δC δD δE : ℝ,
      0 < δA ∧ δA ≤ betaMaxDelta 1 1 (1 / 2) ∧ 0 < δB ∧ δB ≤ betaMaxDelta (1 / 2) (1 / 2) (1 / 2) ∧
      0 < δC ∧ δC ≤ betaMaxDelta 2 2 (1 / 2) ∧ 0 < δD ∧ δD ≤ betaMaxDelta 5 1 (1 / 2) ∧
      0 < δE ∧ δE ≤ betaMaxDelta 2 5 (1 / 2) ∧
      ∀ (V : Type u) [Fintype V] (ρe : unitInterval),
        hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure (1 / 2) (1 / 2) (1 / 2) δB) ρe =
          hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 1 1 (1 / 2) δA) ρe ∧
        hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 2 2 (1 / 2) δC) ρe =
          hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 1 1 (1 / 2) δA) ρe ∧
        hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 5 1 (1 / 2) δD) ρe =
          hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 1 1 (1 / 2) δA) ρe ∧
        hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 2 5 (1 / 2) δE) ρe =
          hierarchicalCorrelatedBernoulliMeasure V
            (fun _ ↦ scaledBetaUnitMeasure 1 1 (1 / 2) δA) ρe := by
  obtain ⟨δA, δB, δC, δD, δE, hδA0, hδA, hδB0, hδB, hδC0, hδC, hδD0, hδD, hδE0, hδE,
    hmA, hvA, hmB, hvB, hmC, hvC, hmD, hvD, hmE, hvE⟩ :=
    exists_five_scaledBetaUnitMeasure_same_moments hv0 hv1
  exact ⟨δA, δB, δC, δD, δE, hδA0, hδA, hδB0, hδB, hδC0, hδC, hδD0, hδD, hδE0, hδE, fun _ _ ρe ↦
    ⟨hierarchical_scaledBeta_eq_of_moments ρe (by norm_num) (by norm_num) one_pos one_pos
      hmB hvB hmA hvA,
     hierarchical_scaledBeta_eq_of_moments ρe two_pos two_pos one_pos one_pos hmC hvC hmA hvA,
     hierarchical_scaledBeta_eq_of_moments ρe (by norm_num) one_pos one_pos one_pos hmD hvD hmA hvA,
     hierarchical_scaledBeta_eq_of_moments ρe two_pos (by norm_num) one_pos one_pos
      hmE hvE hmA hvA⟩⟩
end FiveBetaPriors

/-! ### 4. Block hierarchical random graph model, non-specification, and stochastic twins -/

section BlockModel
/-- Symmetric `K × K` matrix of block-pair prior means `M_{i, j} = unitDistMean (F i j)`. -/
noncomputable def blockMeanMatrix {K : ℕ} (F : Fin K → Fin K → Measure unitInterval) :
    Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦ unitDistMean (F i j)
theorem blockMeanMatrix_def {K : ℕ} (F : Fin K → Fin K → Measure unitInterval) :
    blockMeanMatrix F = Matrix.of fun i j ↦ unitDistMean (F i j) := rfl
@[simp, grind =] theorem blockMeanMatrix_apply {K : ℕ} (F : Fin K → Fin K → Measure unitInterval)
    (i j : Fin K) : blockMeanMatrix F i j = unitDistMean (F i j) := rfl
/-- When `F` is symmetric (`F i j = F j i`), `blockMeanMatrix F` is a symmetric matrix. -/
theorem isSymm_blockMeanMatrix {K : ℕ} {F : Fin K → Fin K → Measure unitInterval}
    (hSymm : ∀ i j, F i j = F j i) : (blockMeanMatrix F).IsSymm := by ext i j; simp [hSymm j i]

private lemma isProb_sym2Lift_block {V : Type*} {K : ℕ}
    (F : Fin K → Fin K → Measure unitInterval) [∀ i j, IsProbabilityMeasure (F i j)]
    (hSymm : ∀ i j, F i j = F j i) (b : V → Fin K) (e : Sym2 V) :
    IsProbabilityMeasure (Sym2.lift ⟨fun u v ↦ F (b u) (b v), fun u v ↦ hSymm (b u) (b v)⟩ e) := by
  induction e using Sym2.ind with | _ u v => dsimp only [Sym2.lift_mk]; infer_instance

section BlockMeasures
variable (V : Type*) [Fintype V] {K : ℕ}
/-- Conditional correlated Bernoulli random graph pair law given a vertex block assignment
`b : V → Fin K`. -/
noncomputable def condBlockMeasure (F : Fin K → Fin K → Measure unitInterval)
    (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval) (b : V → Fin K) :
    Measure (SimpleGraph V × SimpleGraph V) :=
  hierarchicalCorrelatedBernoulliMeasure V
    (fun e ↦ Sym2.lift ⟨fun u v ↦ F (b u) (b v), fun u v ↦ hSymm (b u) (b v)⟩ e) ρe
theorem condBlockMeasure_def (F : Fin K → Fin K → Measure unitInterval)
    (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval) (b : V → Fin K) :
    condBlockMeasure V F hSymm ρe b = hierarchicalCorrelatedBernoulliMeasure V
      (fun e ↦ Sym2.lift ⟨fun u v ↦ F (b u) (b v), fun u v ↦ hSymm (b u) (b v)⟩ e) ρe := rfl
instance instIsProbabilityMeasureCondBlockMeasure (F : Fin K → Fin K → Measure unitInterval)
    [∀ i j, IsProbabilityMeasure (F i j)] (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval)
    (b : V → Fin K) : IsProbabilityMeasure (condBlockMeasure V F hSymm ρe b) := by
  have := isProb_sym2Lift_block F hSymm b; rw [condBlockMeasure_def]; infer_instance
@[fun_prop] theorem measurable_condBlockMeasure (F : Fin K → Fin K → Measure unitInterval)
    (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval) :
    Measurable (condBlockMeasure V F hSymm ρe) := measurable_of_countable _

/-- Unconditional block hierarchical correlated Bernoulli random graph pair law obtained by
sampling `b : V → Fin K` independently at each vertex from `π : PMF (Fin K)` and then sampling
`(G₁, G₂)` from `condBlockMeasure V F hSymm ρe b`. -/
noncomputable def blockHierarchicalMeasure (π : PMF (Fin K))
    (F : Fin K → Fin K → Measure unitInterval) (hSymm : ∀ i j, F i j = F j i)
    (ρe : unitInterval) : Measure (SimpleGraph V × SimpleGraph V) :=
  (Measure.pi (fun _ : V ↦ π.toMeasure)).bind (condBlockMeasure V F hSymm ρe)
theorem blockHierarchicalMeasure_def (π : PMF (Fin K)) (F : Fin K → Fin K → Measure unitInterval)
    (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval) :
    blockHierarchicalMeasure V π F hSymm ρe =
      (Measure.pi (fun _ : V ↦ π.toMeasure)).bind (condBlockMeasure V F hSymm ρe) := rfl
instance instIsProbabilityMeasureBlockHierarchicalMeasure (π : PMF (Fin K))
    (F : Fin K → Fin K → Measure unitInterval) [∀ i j, IsProbabilityMeasure (F i j)]
    (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval) :
    IsProbabilityMeasure (blockHierarchicalMeasure V π F hSymm ρe) := by
  refine ⟨?_⟩
  rw [blockHierarchicalMeasure_def, Measure.bind_apply .univ
    (measurable_condBlockMeasure V F hSymm ρe).aemeasurable]; simp
end BlockMeasures

theorem blockHierarchicalMeasure_apply {V : Type*} [Fintype V] {K : ℕ} (π : PMF (Fin K))
    (F : Fin K → Fin K → Measure unitInterval) (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval)
    (A : Set (SimpleGraph V × SimpleGraph V)) :
    blockHierarchicalMeasure V π F hSymm ρe A =
      ∫⁻ b, condBlockMeasure V F hSymm ρe b A ∂(Measure.pi (fun _ : V ↦ π.toMeasure)) := by
  rw [blockHierarchicalMeasure_def, Measure.bind_apply (Set.toFinite A).measurableSet
    (measurable_condBlockMeasure V F hSymm ρe).aemeasurable]

/-- Finite mixture decomposition of real event probabilities under `blockHierarchicalMeasure` over
all vertex block assignments `b : V → Fin K`. -/
theorem blockHierarchicalMeasure_real_apply {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (π : PMF (Fin K)) (F : Fin K → Fin K → Measure unitInterval)
    [∀ i j, IsProbabilityMeasure (F i j)] (hSymm : ∀ i j, F i j = F j i) (ρe : unitInterval)
    (A : Set (SimpleGraph V × SimpleGraph V)) :
    (blockHierarchicalMeasure V π F hSymm ρe).real A =
      ∑ b : V → Fin K,
        (∏ v : V, (π (b v)).toReal) * (condBlockMeasure V F hSymm ρe b).real A := by
  rw [measureReal_def, blockHierarchicalMeasure_apply, lintegral_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm, Measure.pi_singleton, ENNReal.toReal_prod]; congr 1
  exact Finset.prod_congr rfl fun v _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ (b v) (measurableSet_singleton _)]
end BlockModel

section BenchmarkExperiments
open ProbabilityTheory
/-- Two-block vertex-assignment probability vector `π = [1 / 5, 4 / 5]`. -/
noncomputable def blockExpPi : PMF (Fin 2) :=
  ⟨fun i ↦ if i = 0 then ENNReal.ofReal (1 / 5) else ENNReal.ofReal (4 / 5), by
    refine (hasSum_fintype _).trans ?_
    rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right one_ne_zero,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
theorem blockExpPi_def (i : Fin 2) :
    blockExpPi i = if i = 0 then ENNReal.ofReal (1 / 5) else ENNReal.ofReal (4 / 5) := rfl
@[simp, grind =] theorem toReal_blockExpPi_zero : (blockExpPi 0).toReal = 1 / 5 := by
  rw [blockExpPi_def, ite_eq_left rfl, ENNReal.toReal_ofReal (by norm_num)]
@[simp, grind =] theorem toReal_blockExpPi_one : (blockExpPi 1).toReal = 4 / 5 := by
  rw [blockExpPi_def, ite_eq_right one_ne_zero, ENNReal.toReal_ofReal (by norm_num)]
/-- Benchmark two-block prior mean matrix `M = [[3 / 10, 2 / 5], [2 / 5, 1 / 2]]`. -/
noncomputable def blockExpMeanMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 3 / 10 | 0, 1 | 1, 0 => 2 / 5 | 1, 1 => 1 / 2
theorem blockExpMeanMatrix_def (i j : Fin 2) :
    blockExpMeanMatrix i j = match i, j with
      | 0, 0 => 3 / 10 | 0, 1 | 1, 0 => 2 / 5 | 1, 1 => 1 / 2 := rfl
/-- Benchmark two-block prior array A: point-mass Dirac priors at `3 / 10`, `2 / 5`, and `1 / 2`. -/
noncomputable def blockExpPriorA : Fin 2 → Fin 2 → Measure unitInterval
  | 0, 0 => Measure.dirac ⟨3 / 10, by norm_num, by norm_num⟩
  | 0, 1 | 1, 0 => Measure.dirac ⟨2 / 5, by norm_num, by norm_num⟩
  | 1, 1 => Measure.dirac ⟨1 / 2, by norm_num, by norm_num⟩
theorem blockExpPriorA_def (i j : Fin 2) : blockExpPriorA i j = match i, j with
    | 0, 0 => Measure.dirac ⟨3 / 10, by norm_num, by norm_num⟩
    | 0, 1 | 1, 0 => Measure.dirac ⟨2 / 5, by norm_num, by norm_num⟩
    | 1, 1 => Measure.dirac ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
theorem blockExpPriorA_symm (i j : Fin 2) : blockExpPriorA i j = blockExpPriorA j i := by
  fin_cases i <;> fin_cases j <;> rfl
instance instIsProbabilityMeasureBlockExpPriorA (i j : Fin 2) :
    IsProbabilityMeasure (blockExpPriorA i j) := by
  fin_cases i <;> fin_cases j <;> dsimp only [blockExpPriorA] <;> infer_instance
/-- Benchmark two-block prior array B: identical to `blockExpPriorA` except on `(1, 1)`, where
the prior is the uniform `[0, 1]` distribution `scaledBetaUnitMeasure 1 1 (1 / 2) 1`. -/
noncomputable def blockExpPriorB : Fin 2 → Fin 2 → Measure unitInterval
  | 0, 0 => Measure.dirac ⟨3 / 10, by norm_num, by norm_num⟩
  | 0, 1 | 1, 0 => Measure.dirac ⟨2 / 5, by norm_num, by norm_num⟩
  | 1, 1 => scaledBetaUnitMeasure 1 1 (1 / 2) 1
theorem blockExpPriorB_def (i j : Fin 2) : blockExpPriorB i j = match i, j with
    | 0, 0 => Measure.dirac ⟨3 / 10, by norm_num, by norm_num⟩
    | 0, 1 | 1, 0 => Measure.dirac ⟨2 / 5, by norm_num, by norm_num⟩
    | 1, 1 => scaledBetaUnitMeasure 1 1 (1 / 2) 1 := rfl
theorem blockExpPriorB_symm (i j : Fin 2) : blockExpPriorB i j = blockExpPriorB j i := by
  fin_cases i <;> fin_cases j <;> rfl
instance instIsProbabilityMeasureBlockExpPriorB (i j : Fin 2) :
    IsProbabilityMeasure (blockExpPriorB i j) := by
  fin_cases i <;> fin_cases j <;> dsimp only [blockExpPriorB]
  · infer_instance
  · infer_instance
  · infer_instance
  · exact isProbabilityMeasure_scaledBetaUnitMeasure one_pos one_pos (1 / 2) 1
@[simp] theorem blockMeanMatrix_blockExpPriorA :
    blockMeanMatrix blockExpPriorA = blockExpMeanMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockMeanMatrix_apply, blockExpPriorA, blockExpMeanMatrix]
@[simp] theorem blockMeanMatrix_blockExpPriorB :
    blockMeanMatrix blockExpPriorB = blockExpMeanMatrix := by
  have hm := (scaledBetaUnitMeasure_one_one_moments zero_le_one
    (show (1 : ℝ) ≤ betaMaxDelta 1 1 (1 / 2) by rw [betaMaxDelta_one_one]; norm_num)).2.1
  ext i j; fin_cases i <;> fin_cases j
  · simp [blockMeanMatrix_apply, blockExpPriorB, blockExpMeanMatrix]
  · simp [blockMeanMatrix_apply, blockExpPriorB, blockExpMeanMatrix]
  · simp [blockMeanMatrix_apply, blockExpPriorB, blockExpMeanMatrix]
  · simpa [blockMeanMatrix_apply, blockExpPriorB, blockExpMeanMatrix, unitDistMean_def] using hm

/-- **Non-specification of the block hierarchical random graph law by `(n, s, π, M)`**:
although `blockExpPriorA` and `blockExpPriorB` share the exact same block probability vector
`blockExpPi` and mean matrix `blockExpMeanMatrix`, their induced `blockHierarchicalMeasure` graph
distributions differ for every finite vertex type `V` with `2 ≤ Fintype.card V` and every edge
correlation `ρe : unitInterval` with `(ρe : ℝ) < 1`. -/
theorem blockHierarchicalMeasure_blockExpPriorA_ne_B {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {ρe : unitInterval} (hρe : (ρe : ℝ) < 1) :
    blockHierarchicalMeasure V blockExpPi blockExpPriorA blockExpPriorA_symm ρe ≠
      blockHierarchicalMeasure V blockExpPi blockExpPriorB blockExpPriorB_symm ρe := by
  classical
  intro hEq
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have he : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
  set E : Set (SimpleGraph V × SimpleGraph V) :=
    {x | s(u, v) ∈ x.1.edgeSet ∧ s(u, v) ∉ x.2.edgeSet}
  have hreal_eq := congrArg (fun μ : Measure (SimpleGraph V × SimpleGraph V) ↦ μ.real E) hEq.symm
  rw [blockHierarchicalMeasure_real_apply, blockHierarchicalMeasure_real_apply] at hreal_eq
  obtain ⟨_, hm11, hv11⟩ := scaledBetaUnitMeasure_one_one_moments zero_le_one
    (show (1 : ℝ) ≤ betaMaxDelta 1 1 (1 / 2) by rw [betaMaxDelta_one_one]; norm_num)
  have hmeanB11 : unitDistMean (blockExpPriorB 1 1) = 1 / 2 := by
    simpa [blockExpPriorB, unitDistMean_def] using hm11
  have hcorrB11 : unitDistHeterogeneityCorr (blockExpPriorB 1 1) = 1 / 3 := by
    rw [unitDistHeterogeneityCorr_def, unitDistVar_def, hmeanB11,
      show ∫ x : unitInterval, ((x : ℝ) - 1 / 2) ^ 2 ∂blockExpPriorB 1 1 = 1 / 12 by
        simpa [blockExpPriorB] using hv11]; norm_num
  have hpos : 0 < 1 - (ρe : ℝ) := sub_pos.mpr hρe
  have hcond : ∀ (F : Fin 2 → Fin 2 → Measure unitInterval) [∀ i j, IsProbabilityMeasure (F i j)]
      (hS : ∀ i j, F i j = F j i) (b : V → Fin 2),
      (condBlockMeasure V F hS ρe b).real E = unitDistMean (F (b u) (b v)) *
        (1 - unitDistMean (F (b u) (b v))) * (1 - (ρe : ℝ)) *
        (1 - unitDistHeterogeneityCorr (F (b u) (b v))) := fun F _ hS b ↦ by
    have := isProb_sym2Lift_block F hS b
    rw [condBlockMeasure_def, hierarchicalCorrelatedBernoulliMeasure_real_mem_and_notMem _ ρe he]
    rfl
  have h11_lt :
      unitDistMean (blockExpPriorB 1 1) * (1 - unitDistMean (blockExpPriorB 1 1)) *
          (1 - (ρe : ℝ)) * (1 - unitDistHeterogeneityCorr (blockExpPriorB 1 1)) <
        unitDistMean (blockExpPriorA 1 1) * (1 - unitDistMean (blockExpPriorA 1 1)) *
          (1 - (ρe : ℝ)) * (1 - unitDistHeterogeneityCorr (blockExpPriorA 1 1)) := by
    rw [hmeanB11, hcorrB11]
    simp only [blockExpPriorA, unitDistMean_dirac, unitDistHeterogeneityCorr_dirac]; linarith
  have hterm_le : ∀ b : V → Fin 2,
      (∏ w : V, (blockExpPi (b w)).toReal) *
        (condBlockMeasure V blockExpPriorB blockExpPriorB_symm ρe b).real E ≤
      (∏ w : V, (blockExpPi (b w)).toReal) *
        (condBlockMeasure V blockExpPriorA blockExpPriorA_symm ρe b).real E := fun b ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [hcond, hcond]; generalize b u = i, b v = j
    fin_cases i <;> fin_cases j <;> dsimp only
    · rfl
    · rfl
    · rfl
    · rw [Fin.mk_one]; exact h11_lt.le
  let b₁ : V → Fin 2 := fun _ ↦ 1
  have hterm_lt :
      (∏ w : V, (blockExpPi (b₁ w)).toReal) *
        (condBlockMeasure V blockExpPriorB blockExpPriorB_symm ρe b₁).real E <
      (∏ w : V, (blockExpPi (b₁ w)).toReal) *
        (condBlockMeasure V blockExpPriorA blockExpPriorA_symm ρe b₁).real E :=
    mul_lt_mul_of_pos_left (by rw [hcond, hcond]; exact h11_lt)
      (Finset.prod_pos fun _ _ ↦ by simp [b₁])
  exact (Finset.sum_lt_sum (fun b _ ↦ hterm_le b) ⟨b₁, Finset.mem_univ b₁, hterm_lt⟩).ne hreal_eq

/-- Concrete instantiation of two-block non-specification at the benchmark scale `n = 1000`
nonseeds and `s = 40` seeds (`V = Fin 1040`). -/
theorem blockHierarchicalMeasure_fin1040_blockExpPriorA_ne_B {ρe : unitInterval}
    (hρe : (ρe : ℝ) < 1) :
    blockHierarchicalMeasure (Fin 1040) blockExpPi blockExpPriorA blockExpPriorA_symm ρe ≠
      blockHierarchicalMeasure (Fin 1040) blockExpPi blockExpPriorB blockExpPriorB_symm ρe :=
  blockHierarchicalMeasure_blockExpPriorA_ne_B (by simp) hρe

end BenchmarkExperiments

section StochasticTwins

private lemma block_apply_perm_eq {V : Type*} {K : ℕ} {b : V → Fin K} {i₀ : Fin K}
    {σ : Equiv.Perm V} (hσ : ∀ v : V, b v ≠ i₀ → σ v = v) (v : V) : b (σ v) = b v := by
  by_cases hv : b v = i₀
  · rw [hv]; by_contra hne
    have hfix : σ v = v := σ.injective (hσ (σ v) hne)
    rw [hfix, hv] at hne; exact hne rfl
  · rw [hσ v hv]
private lemma block_apply_symm_perm_eq {V : Type*} {K : ℕ} {b : V → Fin K} {i₀ : Fin K}
    {σ : Equiv.Perm V} (hσ : ∀ v : V, b v ≠ i₀ → σ v = v) (v : V) : b (σ.symm v) = b v := by
  have h := block_apply_perm_eq hσ (σ.symm v); rw [σ.apply_symm_apply] at h; exact h.symm
private lemma symm_perm_eq_of_ne {V : Type*} {K : ℕ} {b : V → Fin K} {i₀ : Fin K}
    {σ : Equiv.Perm V} (hσ : ∀ v : V, b v ≠ i₀ → σ v = v) {v : V} (hv : b v ≠ i₀) :
    σ.symm v = v := σ.injective (by rw [σ.apply_symm_apply, hσ v hv])

/-- **Stochastic-twins symmetry in deterministic blocks at `ρe = 0`**:
given a block assignment `b : V → Fin K` and a block `i₀ : Fin K` whose priors `F i₀ j` are Dirac
point masses for every `j : Fin K`, relabeling the second graph via `SimpleGraph.comap σ` for any
permutation `σ : Equiv.Perm V` fixing all vertices outside `{u | b u = i₀}` preserves the
conditional graph-pair distribution `condBlockMeasure V F hSymm 0 b`. -/
theorem map_comap_snd_condBlockMeasure_zero {V : Type*} [Fintype V] {K : ℕ}
    (F : Fin K → Fin K → Measure unitInterval) [∀ i j, IsProbabilityMeasure (F i j)]
    (hSymm : ∀ i j, F i j = F j i) (b : V → Fin K) {i₀ : Fin K}
    (hDirac : ∀ j : Fin K, ∃ m : unitInterval, F i₀ j = Measure.dirac m)
    {σ : Equiv.Perm V} (hσ : ∀ v : V, b v ≠ i₀ → σ v = v) :
    (condBlockMeasure V F hSymm 0 b).map (fun x ↦ (x.1, x.2.comap σ)) =
      condBlockMeasure V F hSymm 0 b := by
  classical
  set T : SimpleGraph V × SimpleGraph V → SimpleGraph V × SimpleGraph V :=
    fun x ↦ (x.1, x.2.comap σ)
  have hT_meas : Measurable T := measurable_fst.prodMk ((measurable_comap σ).comp measurable_snd)
  have : IsProbabilityMeasure ((condBlockMeasure V F hSymm 0 b).map T) :=
    ⟨by rw [Measure.map_apply hT_meas .univ, Set.preimage_univ, measure_univ]⟩
  refine measure_ext_real_singleton_finite fun ⟨G₁, H₂⟩ ↦ ?_
  rw [map_measureReal_apply hT_meas (measurableSet_singleton (G₁, H₂))]
  have hpre : T ⁻¹' {(G₁, H₂)} = {(G₁, H₂.comap σ.symm)} := by
    ext ⟨K₁, K₂⟩; simp only [T, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · rw [← h2, SimpleGraph.comap_comap,
        show (σ : V → V) ∘ σ.symm = id from funext σ.apply_symm_apply, SimpleGraph.comap_id]
    · rw [h2, SimpleGraph.comap_comap,
        show (σ.symm : V → V) ∘ σ = id from funext σ.symm_apply_apply, SimpleGraph.comap_id]
  let P : Sym2 V → Measure unitInterval :=
    fun e ↦ Sym2.lift ⟨fun u v ↦ F (b u) (b v), fun u v ↦ hSymm (b u) (b v)⟩ e
  have hP_prob : ∀ e, IsProbabilityMeasure (P e) := isProb_sym2Lift_block F hSymm b
  rw [hpre, condBlockMeasure_def, hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq P 0,
    hierarchicalCorrelatedBernoulliMeasure_real_singleton_eq P 0]
  let isInBlock : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v ↦ b u = i₀ ∨ b v = i₀, fun _ _ ↦ propext or_comm⟩
  let S_in : Finset (Sym2 V) := (nonDiagSym2Finset V).filter isInBlock
  let S_out : Finset (Sym2 V) := (nonDiagSym2Finset V).filter (fun e ↦ ¬ isInBlock e)
  have hunion : nonDiagSym2Finset V = S_in ∪ S_out := by
    ext e; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_in S_out :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]; congr 1
  · have hcorr_zero : ∀ e ∈ S_in, unitDistHeterogeneityCorr (P e) = 0 := by
      intro e he; have hin : isInBlock e := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ u v =>
      rcases hin with hu | hv
      · obtain ⟨m, hm⟩ := hDirac (b v); simp [P, hu, hm]
      · obtain ⟨m, hm⟩ := hDirac (b u)
        rw [show P s(u, v) = F (b u) (b v) from rfl, hSymm (b u) (b v), hv, hm,
          unitDistHeterogeneityCorr_dirac]
    have hfac : ∀ (H : SimpleGraph V) [DecidablePred (· ∈ H.edgeSet)],
        (∏ e ∈ S_in, hierarchicalEdgeProb 0 (unitDistMean (P e)) (unitDistHeterogeneityCorr (P e))
          (decide (e ∈ G₁.edgeSet)) (decide (e ∈ H.edgeSet))) =
        (∏ e ∈ S_in, if decide (e ∈ G₁.edgeSet) then unitDistMean (P e)
          else 1 - unitDistMean (P e)) *
        (∏ e ∈ S_in, if decide (e ∈ H.edgeSet) then unitDistMean (P e)
          else 1 - unitDistMean (P e)) := fun H _ ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e he ↦ by
        rw [hcorr_zero e he, hierarchicalEdgeProb_zero_zero]
    rw [hfac (H₂.comap σ.symm), hfac H₂]; congr 1
    refine Finset.prod_bij (fun e _ ↦ Sym2.map σ.symm e) ?_ ?_ ?_ ?_
    · intro e he; rcases Finset.mem_filter.mp he with ⟨heU, hin⟩
      induction e using Sym2.ind with | _ u v =>
      refine Finset.mem_filter.mpr ⟨?_, by simpa [isInBlock, block_apply_symm_perm_eq hσ] using hin⟩
      simpa [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff, σ.symm.injective.eq_iff] using
        mem_nonDiagSym2Finset_iff.mp heU
    · intro _ _ _ _ hmap; exact Sym2.map.injective σ.symm.injective hmap
    · intro e' he'; refine ⟨Sym2.map σ e', ?_, by induction e' using Sym2.ind with | _ u v => simp⟩
      rcases Finset.mem_filter.mp he' with ⟨heU', hin'⟩
      induction e' using Sym2.ind with | _ u v =>
      refine Finset.mem_filter.mpr ⟨?_, by simpa [isInBlock, block_apply_perm_eq hσ] using hin'⟩
      simpa [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff, σ.injective.eq_iff] using
        mem_nonDiagSym2Finset_iff.mp heU'
    · intro e _; induction e using Sym2.ind with | _ u v =>
      rw [show P (Sym2.map σ.symm s(u, v)) = P s(u, v) by simp [P, block_apply_symm_perm_eq hσ],
        show decide (s(u, v) ∈ (H₂.comap σ.symm).edgeSet) =
          decide (Sym2.map σ.symm s(u, v) ∈ H₂.edgeSet) by simp [mem_edgeSet]]
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    have hnot : ¬ isInBlock e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with | _ u v =>
    have hed : (s(u, v) ∈ (H₂.comap σ.symm).edgeSet) ↔ s(u, v) ∈ H₂.edgeSet := by
      simp only [mem_edgeSet, comap_adj, symm_perm_eq_of_ne hσ (fun h ↦ hnot (Or.inl h)),
        symm_perm_eq_of_ne hσ (fun h ↦ hnot (Or.inr h))]
    congr 1
    rw [decide_eq_decide]
    exact hed

/-- Concrete stochastic-twins invariance for Experiment B at `ρe = 0`: every vertex permutation
`σ : Equiv.Perm V` supported on the first block `{v | b v = 0}` preserves `condBlockMeasure` of
`blockExpPriorB` when applied to the second graph. -/
theorem map_comap_snd_condBlockMeasure_blockExpPriorB_zero {V : Type*} [Fintype V]
    (b : V → Fin 2) {σ : Equiv.Perm V} (hσ : ∀ v : V, b v ≠ 0 → σ v = v) :
    (condBlockMeasure V blockExpPriorB blockExpPriorB_symm 0 b).map (fun x ↦ (x.1, x.2.comap σ)) =
      condBlockMeasure V blockExpPriorB blockExpPriorB_symm 0 b := by
  refine map_comap_snd_condBlockMeasure_zero blockExpPriorB blockExpPriorB_symm b ?_ hσ
  intro j; fin_cases j
  · exact ⟨⟨3 / 10, by norm_num, by norm_num⟩, rfl⟩
  · exact ⟨⟨2 / 5, by norm_num, by norm_num⟩, rfl⟩

end StochasticTwins
end Papers.arxiv_2103_00624
