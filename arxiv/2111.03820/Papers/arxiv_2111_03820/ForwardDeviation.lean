module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03820.Defs
public import Papers.arxiv_2111_03820.AppendixLemmas
public import Papers.arxiv_2111_03820.NetworkConsensus
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Forward Per-Epoch Deviation and Bregman Divergence Bounds (`arXiv:2111.03820v2`)

Formalizes the finite-horizon measurability and expectation bridge on `dpgRRMeasure`, the optimal
gradient variance and component Bregman divergence identities, and the forward per-epoch deviation
bounds (`Lemma \ref{in_V_lem}` and its exact and repaired forms) of Xia Jiang, Xianlin Zeng, Jian
Sun, Jie Chen, and Lihua Xie, *Distributed stochastic proximal algorithm with random reshuffling
for non-smooth finite-sum optimization* (`arXiv:2111.03820v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2111_03820.integrable_of_depends_on_prefix`,
  `Papers.arxiv_2111_03820.integral_eval_dpgRRMeasure`: finite-horizon Bochner integrability and
  single-epoch coordinate expectation bridge on `dpgRRMeasure`.
* `Papers.arxiv_2111_03820.epochMean_congr`, `Papers.arxiv_2111_03820.epochInner_congr`,
  `Papers.arxiv_2111_03820.epochInnerMean_congr`,
  `Papers.arxiv_2111_03820.forwardDeviation_congr`,
  `Papers.arxiv_2111_03820.avgOutput_congr`: finite-prefix congruence and `Integrable` lemmas.
* `Papers.arxiv_2111_03820.optGradVar`,
  `Papers.arxiv_2111_03820.bregmanDivergence_sampleAvgFun_eq`,
  `Papers.arxiv_2111_03820.inner_sub_xStar_grad_eq_bregman`,
  `Papers.arxiv_2111_03820.bregmanDivergence_sampleAvgFun_le`,
  `Papers.arxiv_2111_03820.bregmanDivergence_sampleAvgFun_nonneg`,
  `Papers.arxiv_2111_03820.norm_grad_sampleAvgFun_sub_sq_le_bregman`: optimal gradient variance
  and component Bregman divergence identities.
* `Papers.arxiv_2111_03820.forwardDeviation_le_pointwise`,
  `Papers.arxiv_2111_03820.in_V_lem_exact`,
  `Papers.arxiv_2111_03820.in_V_lem_repaired_n3`,
  `Papers.arxiv_2111_03820.in_V_lem_repaired_fermat`,
  `Papers.arxiv_2111_03820.in_V_lem_of_norm_grad_le`: pointwise and expected upper bounds on the
  forward per-epoch deviation `\mathcal{V}_t`.

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* Section IV-B Bregman divergence definition & `\eqref{fnablf}`, `\eqref{inabx}`, `\eqref{df}`
  (L735–741, L790–804): `bregmanDivergence_sampleAvgFun_eq`, `inner_sub_xStar_grad_eq_bregman`,
  `bregmanDivergence_sampleAvgFun_le`, `bregmanDivergence_sampleAvgFun_nonneg`,
  `norm_grad_sampleAvgFun_sub_sq_le_bregman`.
* `Lemma \ref{in_V_lem}` & Appendix D `\eqref{sumvt}`–`\eqref{sumnablaf}` (L762–772, L1338–1389):
  `optGradVar`, `forwardDeviation_le_pointwise`, `in_V_lem_exact`, `in_V_lem_repaired_n3`,
  `in_V_lem_repaired_fermat`, `in_V_lem_of_norm_grad_le`.

## Formalization Notes

* `in_V_lem_exact`, `in_V_lem_repaired_n3`, `in_V_lem_repaired_fermat`, and
  `in_V_lem_of_norm_grad_le` resolve the componentwise convexity, `n^2` gradient-sum factor, and
  `2 ≤ n` hypotheses in `Lemma \ref{in_V_lem}`; see `README.md#formalization-notes` Item 1 and
  counterexamples in `Papers/arxiv_2111_03820/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2111_03820

open Filter Finset MeasureTheory PaperLib Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Finite-horizon `dpgRRMeasure` integrability and coordinate-expectation bridge -/

section ProbabilityBridge

private def extendPrefix {n : ℕ} (K : ℕ)
    (p : (i : Finset.range K) → Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (Fin n) :=
  fun s ↦ if hs : s ∈ Finset.range K then p ⟨s, hs⟩ else 1

private lemma extendPrefix_restrict_apply {n K : ℕ} (ω : ℕ → Equiv.Perm (Fin n))
    {s : ℕ} (hs : s < K) : extendPrefix K ((Finset.range K).restrict ω) s = ω s := by
  simp [extendPrefix, Finset.mem_range.mpr hs]

private lemma discreteMeasurableSpace_perm (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

private lemma discreteMeasurableSpace_prefix (n K : ℕ) :
    DiscreteMeasurableSpace ((i : Finset.range K) → Equiv.Perm (Fin n)) := by
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact ⟨fun s ↦ Set.Countable.measurableSet (Set.toFinite s).countable⟩

/-- Any vector-valued observable on `(ℕ → Equiv.Perm (Fin n))` depending only on the first `K`
coordinates `ω 0, ..., ω (K - 1)` is Bochner integrable under `dpgRRMeasure n`. -/
theorem integrable_of_depends_on_prefix {n K : ℕ} {E : Type*}
    [NormedAddCommGroup E] {g : (ℕ → Equiv.Perm (Fin n)) → E}
    (hg : ∀ ω₁ ω₂, (∀ s < K, ω₁ s = ω₂ s) → g ω₁ = g ω₂) : Integrable g (dpgRRMeasure n) := by
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  have : DiscreteMeasurableSpace ((i : Finset.range K) → Equiv.Perm (Fin n)) :=
    discreteMeasurableSpace_prefix n K
  let F : ((i : Finset.range K) → Equiv.Perm (Fin n)) → E := fun p ↦ g (extendPrefix K p)
  have hF_meas : StronglyMeasurable F := StronglyMeasurable.of_discrete
  have hg_eq : g = F ∘ (Finset.range K).restrict := funext fun ω ↦
    hg ω (extendPrefix K ((Finset.range K).restrict ω)) fun s hs ↦
      (extendPrefix_restrict_apply ω hs).symm
  have hg_meas : StronglyMeasurable g :=
    hg_eq ▸ hF_meas.comp_measurable (Finset.measurable_restrict (Finset.range K))
  refine Integrable.of_bound hg_meas.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty (fun p ↦ ‖F p‖))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [congrFun hg_eq ω]; exact Finset.le_sup' (fun p ↦ ‖F p‖) (Finset.mem_univ _)

/-- Coordinate-projection expectation bridge: integrating a function of a single epoch permutation
`ω t` against `dpgRRMeasure n` reduces to integrating against `(uniformPermPMF n).toMeasure`. -/
theorem integral_eval_dpgRRMeasure {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Equiv.Perm (Fin n) → E) (t : ℕ) :
    ∫ ω, h (ω t) ∂dpgRRMeasure n =
      ∫ σ, h σ ∂(ProbabilityTheory.uniformPermPMF n).toMeasure := by
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := discreteMeasurableSpace_perm n
  have hh : StronglyMeasurable h := StronglyMeasurable.of_discrete
  have heval : Measurable (fun ω : ℕ → Equiv.Perm (Fin n) ↦ ω t) := measurable_pi_apply t
  rw [dpgRRMeasure_def, ← MeasureTheory.integral_map_of_stronglyMeasurable heval hh,
    MeasureTheory.Measure.infinitePi_map_eval]

private lemma integrable_finset_sum_real {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (ℕ → Equiv.Perm (Fin n)) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (dpgRRMeasure n)) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (dpgRRMeasure n) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_real {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (ℕ → Equiv.Perm (Fin n)) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (dpgRRMeasure n)) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂dpgRRMeasure n = ∑ i ∈ s, ∫ ω, f i ω ∂dpgRRMeasure n := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih =>
    have hs := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s)) (integrable_finset_sum_real s hs), ih hs]

end ProbabilityBridge

/-! ### 2. Finite-prefix congruence lemmas and `Integrable` corollaries -/

section PrefixCongrAndIntegrable

variable {m n d : ℕ} (P : FiniteSumProblem m n d) (N : TimeVaryingNetwork m) (γ : ℝ)
  (x₀ : Fin m → EuclideanSpace ℝ (Fin d))

/-- `epochMean ... ω t` depends only on permutations `ω s` with `s < t`. -/
theorem epochMean_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t, ω₁ s = ω₂ s) : epochMean P N γ x₀ ω₁ t = epochMean P N γ x₀ ω₂ t := by
  rw [epochMean_def, epochMean_def, outerIterates_congr P N γ x₀ hω]

/-- `epochInner ... ω t i` depends only on permutations `ω s` with `s < t + 1`. -/
theorem epochInner_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ} (i : ℕ)
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    epochInner P N γ x₀ ω₁ t i = epochInner P N γ x₀ ω₂ t i := by
  rw [epochInner_def, epochInner_def,
    outerIterates_congr P N γ x₀ (fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)),
    hω t (Nat.lt_succ_self t)]

/-- `epochConsensus ... ω t` depends only on permutations `ω s` with `s < t + 1`. -/
theorem epochConsensus_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    epochConsensus P N γ x₀ ω₁ t = epochConsensus P N γ x₀ ω₂ t := by
  rw [epochConsensus_def, epochConsensus_def, epochInner_congr P N γ x₀ n hω]

/-- `epochInnerMean ... ω t i` depends only on permutations `ω s` with `s < t + 1`. -/
theorem epochInnerMean_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ} (i : ℕ)
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    epochInnerMean P N γ x₀ ω₁ t i = epochInnerMean P N γ x₀ ω₂ t i := by
  rw [epochInnerMean_def, epochInnerMean_def, epochInner_congr P N γ x₀ i hω]

/-- `epochConsensusMean ... ω t` depends only on permutations `ω s` with `s < t + 1`. -/
theorem epochConsensusMean_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    epochConsensusMean P N γ x₀ ω₁ t = epochConsensusMean P N γ x₀ ω₂ t := by
  rw [epochConsensusMean_def, epochConsensusMean_def, epochConsensus_congr P N γ x₀ hω]

/-- `exactProxCenter ... ω t` depends only on permutations `ω s` with `s < t + 1`. -/
theorem exactProxCenter_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    exactProxCenter P N γ x₀ ω₁ t = exactProxCenter P N γ x₀ ω₂ t := by
  rw [exactProxCenter_def, exactProxCenter_def, epochConsensusMean_congr P N γ x₀ hω]

/-- `gradError ... ω t i` depends only on permutations `ω s` with `s < t + 1`. -/
theorem gradError_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ} (i : Fin n)
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    gradError P N γ x₀ ω₁ t i = gradError P N γ x₀ ω₂ t i := by
  rw [gradError_def, gradError_def, epochInner_congr P N γ x₀ i.val hω,
    epochInnerMean_congr P N γ x₀ i.val hω, hω t (Nat.lt_succ_self t)]

/-- `proxError ... ω t` depends only on permutations `ω s` with `s < t + 1`. -/
theorem proxError_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) : proxError P N γ x₀ ω₁ t = proxError P N γ x₀ ω₂ t := by
  rw [proxError_def, proxError_def, epochMean_congr P N γ x₀ hω,
    epochConsensusMean_congr P N γ x₀ hω, exactProxCenter_congr P N γ x₀ hω]

/-- `forwardDeviation ... ω t` depends only on permutations `ω s` with `s < t + 1`. -/
theorem forwardDeviation_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {t : ℕ}
    (hω : ∀ s < t + 1, ω₁ s = ω₂ s) :
    forwardDeviation P N γ x₀ ω₁ t = forwardDeviation P N γ x₀ ω₂ t := by
  rw [forwardDeviation_def, forwardDeviation_def, epochMean_congr P N γ x₀ hω]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [epochInnerMean_congr P N γ x₀ i.val hω]

/-- `avgOutput ... ω T` depends only on permutations `ω s` with `s < T`. -/
theorem avgOutput_congr {ω₁ ω₂ : ℕ → Equiv.Perm (Fin n)} {T : ℕ}
    (hω : ∀ s < T, ω₁ s = ω₂ s) : avgOutput P N γ x₀ ω₁ T = avgOutput P N γ x₀ ω₂ T := by
  rw [avgOutput_eq_mean_epochMean, avgOutput_eq_mean_epochMean]
  exact congrArg _ <| Finset.sum_congr rfl fun t ht ↦
    epochMean_congr P N γ x₀ fun s hs ↦ hω s (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)

/-- Bochner integrability of `forwardDeviation` at epoch `t` under `dpgRRMeasure n`. -/
theorem integrable_forwardDeviation (t : ℕ) :
    Integrable (fun ω ↦ forwardDeviation P N γ x₀ ω t) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t + 1) fun _ _ hω ↦ forwardDeviation_congr P N γ x₀ hω

/-- Bochner integrability of `bregmanDivergence (P.sampleAvgFun (ω t i)) x (epochInnerMean ...)`
under `dpgRRMeasure n`. -/
theorem integrable_bregman_epochInnerMean (x : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ bregmanDivergence (P.sampleAvgFun (ω t i)) x
      (epochInnerMean P N γ x₀ ω t i.val)) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t + 1) fun _ _ hω ↦ by
    rw [hω t (Nat.lt_succ_self t), epochInnerMean_congr P N γ x₀ i.val hω]

/-- Bochner integrability of
`bregmanDivergence (P.sampleAvgFun (ω t i)) (epochMean ... (t + 1)) (epochInnerMean ... t i)`
under `dpgRRMeasure n`. -/
theorem integrable_bregman_epochMean_epochInnerMean (t : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ bregmanDivergence (P.sampleAvgFun (ω t i))
      (epochMean P N γ x₀ ω (t + 1)) (epochInnerMean P N γ x₀ ω t i.val)) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t + 1) fun _ _ hω ↦ by
    rw [hω t (Nat.lt_succ_self t), epochMean_congr P N γ x₀ hω,
      epochInnerMean_congr P N γ x₀ i.val hω]

/-- Bochner integrability of `epochMean` at epoch `t` under `dpgRRMeasure n`. -/
theorem integrable_epochMean (t : ℕ) :
    Integrable (fun ω ↦ epochMean P N γ x₀ ω t) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t) fun _ _ hω ↦ epochMean_congr P N γ x₀ hω

/-- Bochner integrability of `P.globalSmooth (epochMean ... t)` under `dpgRRMeasure n`. -/
theorem integrable_globalSmooth_epochMean (t : ℕ) :
    Integrable (fun ω ↦ P.globalSmooth (epochMean P N γ x₀ ω t)) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t) fun _ _ hω ↦ by rw [epochMean_congr P N γ x₀ hω]

/-- Bochner integrability of `P.φ (epochMean ... t)` under `dpgRRMeasure n`. -/
theorem integrable_phi_epochMean (t : ℕ) :
    Integrable (fun ω ↦ P.φ (epochMean P N γ x₀ ω t)) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t) fun _ _ hω ↦ by rw [epochMean_congr P N γ x₀ hω]

/-- Bochner integrability of `P.objective (epochMean ... t)` under `dpgRRMeasure n`. -/
theorem integrable_objective_epochMean (t : ℕ) :
    Integrable (fun ω ↦ P.objective (epochMean P N γ x₀ ω t)) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t) fun _ _ hω ↦ by rw [epochMean_congr P N γ x₀ hω]

/-- Bochner integrability of `P.objective (avgOutput ... T)` under `dpgRRMeasure n`. -/
theorem integrable_objective_avgOutput (T : ℕ) :
    Integrable (fun ω ↦ P.objective (avgOutput P N γ x₀ ω T)) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := T) fun _ _ hω ↦ by rw [avgOutput_congr P N γ x₀ hω]

/-- Bochner integrability of `‖epochMean ... t - x‖ ^ 2` under `dpgRRMeasure n`. -/
theorem integrable_norm_epochMean_sub_sq (x : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖epochMean P N γ x₀ ω t - x‖ ^ 2) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t) fun _ _ hω ↦ by rw [epochMean_congr P N γ x₀ hω]

/-- Bochner integrability of `‖epochMean ... t - x‖` under `dpgRRMeasure n`. -/
theorem integrable_norm_epochMean_sub (x : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖epochMean P N γ x₀ ω t - x‖) (dpgRRMeasure n) :=
  integrable_of_depends_on_prefix (K := t) fun _ _ hω ↦ by rw [epochMean_congr P N γ x₀ hω]

end PrefixCongrAndIntegrable

/-! ### 3. Optimal gradient variance `σ_*^2` and Bregman divergence API -/

section BregmanAndOptGradVar

variable {m n d : ℕ}

/-- Population gradient variance at the optimum `x_*`:
`σ_*^2 = n⁻¹ ∑_{i=1}^n ‖∇ f̄_i(x_*) - n⁻¹ ∇ f(x_*)‖^2`. -/
noncomputable def optGradVar (P : FiniteSumProblem m n d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖gradient (P.sampleAvgFun i) P.xStar - (n : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2

/-- Definitional formula for `optGradVar`. -/
theorem optGradVar_def (P : FiniteSumProblem m n d) :
    optGradVar P = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (P.sampleAvgFun i) P.xStar -
        (n : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2 := by
  rfl

/-- Nonnegativity of `optGradVar P`. -/
theorem optGradVar_nonneg (P : FiniteSumProblem m n d) : 0 ≤ optGradVar P := by
  rw [optGradVar_def]; positivity

/-- Invariance of `optGradVar P` under any sample permutation `σ : Equiv.Perm (Fin n)`. -/
theorem optGradVar_eq_perm (P : FiniteSumProblem m n d) (σ : Equiv.Perm (Fin n)) :
    optGradVar P = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (P.sampleAvgFun (σ i)) P.xStar -
        (n : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2 := by
  rw [optGradVar_def]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm

/-- Under `Assumption1 P`, `optGradVar P` matches the sample-variance functional of
`i ↦ gradient (P.sampleAvgFun i) P.xStar`. -/
theorem optGradVar_eq_sum_sampleAvgFun {P : FiniteSumProblem m n d} (hA : Assumption1 P) :
    optGradVar P = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (P.sampleAvgFun i) P.xStar -
        (n : ℝ)⁻¹ • ∑ j : Fin n, gradient (P.sampleAvgFun j) P.xStar‖ ^ 2 := by
  rw [optGradVar_def, hA.gradient_globalSmooth_eq P.xStar]

/-- Inner-product representation of the Bregman divergence of `P.sampleAvgFun r` under
`Assumption1 P`: `D_{f̄_r}(x, y) = f̄_r(x) - f̄_r(y) - ⟪∇ f̄_r(y), x - y⟫`. -/
theorem bregmanDivergence_sampleAvgFun_eq {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (r : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDivergence (P.sampleAvgFun r) x y =
      P.sampleAvgFun r x - P.sampleAvgFun r y - ⟪gradient (P.sampleAvgFun r) y, x - y⟫ := by
  rw [((hA.hasLipschitzGrad_sampleAvgFun r).hasFDerivAt y).bregmanDivergence_eq x,
    innerSL_apply_apply]

/-- Three-point inner-product Bregman decomposition:
`⟪x - x_*, ∇ f̄_r(y)⟫ = (f̄_r(x) - f̄_r(x_*)) + D_{f̄_r}(x_*, y) - D_{f̄_r}(x, y)`. -/
theorem inner_sub_xStar_grad_eq_bregman {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (r : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x - P.xStar, gradient (P.sampleAvgFun r) y⟫ =
      (P.sampleAvgFun r x - P.sampleAvgFun r P.xStar) +
        bregmanDivergence (P.sampleAvgFun r) P.xStar y -
        bregmanDivergence (P.sampleAvgFun r) x y := by
  rw [bregmanDivergence_sampleAvgFun_eq hA r P.xStar y,
    bregmanDivergence_sampleAvgFun_eq hA r x y]
  have hinner : ⟪gradient (P.sampleAvgFun r) y, x - y⟫ -
      ⟪gradient (P.sampleAvgFun r) y, P.xStar - y⟫ =
      ⟪x - P.xStar, gradient (P.sampleAvgFun r) y⟫ := by
    rw [← inner_sub_right, show (x - y) - (P.xStar - y) = x - P.xStar by abel, real_inner_comm]
  linarith

/-- Permutation-sum identity: summing `f̄_{σ i}(x) - f̄_{σ i}(x_*)` over `i : Fin n` recovers
`f(x) - f(x_*)`. -/
theorem sum_sampleAvgFun_sub_xStar (P : FiniteSumProblem m n d) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (P.sampleAvgFun (σ i) x - P.sampleAvgFun (σ i) P.xStar) =
      P.globalSmooth x - P.globalSmooth P.xStar := by
  rw [Finset.sum_sub_distrib,
    Fintype.sum_equiv σ (fun i ↦ P.sampleAvgFun (σ i) x) (fun i ↦ P.sampleAvgFun i x)
      (fun _ ↦ rfl),
    Fintype.sum_equiv σ (fun i ↦ P.sampleAvgFun (σ i) P.xStar)
      (fun i ↦ P.sampleAvgFun i P.xStar) (fun _ ↦ rfl),
    ← P.globalSmooth_eq_sum_sampleAvgFun, ← P.globalSmooth_eq_sum_sampleAvgFun]

/-- Quadratic smoothness upper bound on component Bregman divergences:
`D_{f̄_r}(x, y) ≤ (L / 2) * ‖x - y‖^2`. -/
theorem bregmanDivergence_sampleAvgFun_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (r : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    bregmanDivergence (P.sampleAvgFun r) x y ≤ (P.L / 2) * ‖x - y‖ ^ 2 := by
  rw [bregmanDivergence_sampleAvgFun_eq hA r x y]
  linarith [(hA.hasLipschitzGrad_sampleAvgFun r).apply_le_add_inner_add_div_norm_sq y x]

/-- Nonnegativity of `bregmanDivergence (P.sampleAvgFun r) x y` when `P.sampleAvgFun r` is convex.
-/
theorem bregmanDivergence_sampleAvgFun_nonneg {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {r : Fin n} (hr : ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bregmanDivergence (P.sampleAvgFun r) x y := by
  rw [bregmanDivergence_sampleAvgFun_eq hA r x y]
  linarith [hr.add_inner_le_of_hasFDerivAt ((hA.hasLipschitzGrad_sampleAvgFun r).hasFDerivAt y) x]

/-- Cocoercivity / gradient-difference bound: under `Assumption1 P` and convexity of
`P.sampleAvgFun r`, `‖∇ f̄_r(y) - ∇ f̄_r(x)‖^2 ≤ 2 * L * D_{f̄_r}(x, y)`. -/
theorem norm_grad_sampleAvgFun_sub_sq_le_bregman {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {r : Fin n} (hr : ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (P.sampleAvgFun r) y - gradient (P.sampleAvgFun r) x‖ ^ 2 ≤
      2 * P.L * bregmanDivergence (P.sampleAvgFun r) x y := by
  have hL : 0 < 2 * P.L := by linarith [hA.L_pos]
  have hco := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hA.L_pos hr
    (hA.hasLipschitzGrad_sampleAvgFun r).hasFDerivAt
    (hA.hasLipschitzGrad_sampleAvgFun r).apply_le_add_inner_add_div_norm_sq y x
  rw [norm_sub_rev (gradient (P.sampleAvgFun r) x) (gradient (P.sampleAvgFun r) y),
    ← bregmanDivergence_sampleAvgFun_eq hA r x y, one_div_mul_eq_div, div_le_iff₀ hL] at hco
  linarith

end BregmanAndOptGradVar

/-! ### 4. Forward per-epoch deviation bound (`Lemma \ref{in_V_lem}`) -/

section ForwardDeviationBound

variable {m n d : ℕ}

private lemma norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] (u v : H) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_four_add_sq_le {H : Type*} [SeminormedAddCommGroup H] (a b c p : H) :
    ‖a + b + c + p‖ ^ 2 ≤ 6 * ‖a‖ ^ 2 + 6 * ‖b‖ ^ 2 + 6 * ‖c‖ ^ 2 + 2 * ‖p‖ ^ 2 := by
  have htri := (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  nlinarith [norm_add_sq_le_two (a + b + c) p, pow_le_pow_left₀ (norm_nonneg _) htri 2,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

private lemma norm_fin_sum_sq_le {H : Type*} [SeminormedAddCommGroup H] (w : Fin n → H) :
    ‖∑ i : Fin n, w i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ w) 2
  have h2 : (∑ i : Fin n, ‖w i‖) ^ 2 ≤
      (Finset.univ : Finset (Fin n)).card * ∑ i : Fin n, ‖w i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  simpa [Finset.card_univ, Fintype.card_fin] using h1.trans h2

private lemma epochInnerMean_eq_sub_sum_ite {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    (N : TimeVaryingNetwork m) (γ : ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    ∀ k ≤ n, epochInnerMean P N γ x₀ ω t k = epochMean P N γ x₀ ω t -
      γ • ∑ i : Fin n, if i.val < k then
        gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
          gradError P N γ x₀ ω t i else 0 := by
  intro k; induction k with
  | zero => intro _; simp [epochInnerMean_def, epochInner_def, epochMean_def]
  | succ k ih =>
    intro hk; have hk' : k < n := hk
    rw [barx_inner_step hA N γ x₀ ω t hk']; conv_lhs => arg 1; rw [ih hk'.le]
    let term : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
      gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
        gradError P N γ x₀ ω t i
    have hpoint : ∀ i : Fin n, (if i.val < k + 1 then term i else 0) =
        (if i.val < k then term i else 0) + (if i = ⟨k, hk'⟩ then term i else 0) := fun i ↦ by
      rcases lt_trichotomy i.val k with hlt | heq | hgt
      · simp [hlt, Nat.lt_succ_of_lt hlt, show i ≠ ⟨k, hk'⟩ by rintro rfl; exact lt_irrefl k hlt]
      · have hi : i = ⟨k, hk'⟩ := Fin.ext heq; rw [hi]; simp
      · simp [show ¬ i.val < k + 1 by omega, show ¬ i.val < k by omega,
          show i ≠ ⟨k, hk'⟩ by rintro rfl; exact lt_irrefl k hgt]
    have hsum : (∑ i : Fin n, if i.val < k + 1 then term i else 0) =
        (∑ i : Fin n, if i.val < k then term i else 0) + term ⟨k, hk'⟩ := by
      simp_rw [hpoint]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (epochMean P N γ x₀ ω t - γ • ∑ i : Fin n, if i.val < k then term i else 0) -
        γ • term ⟨k, hk'⟩ =
      epochMean P N γ x₀ ω t - γ • ∑ i : Fin n, if i.val < k + 1 then term i else 0
    rw [hsum]; module

/-- Explicit centralized perturbation and subgradient decomposition: at each outer epoch `t`,
there exist `p` and `dBar` such that
`epochMean ... t - epochMean ... (t + 1) = γ • gBar + γ • eSum + p + γ • dBar`,
`‖p‖ ≤ √(2 * γ * proxError ... t)`, `‖dBar‖ < P.Gφ`, and `dBar ∈ ∂_{ε_{t+1}} φ(x̄_{t+1})`. -/
theorem aver_up_subgrad_witness {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    ∃ p dBar : EuclideanSpace ℝ (Fin d),
      epochMean P N γ x₀ ω t - epochMean P N γ x₀ ω (t + 1) =
        γ • (∑ i : Fin n, gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val)) +
          γ • (∑ i : Fin n, gradError P N γ x₀ ω t i) + p + γ • dBar ∧
      ‖p‖ ≤ Real.sqrt (2 * γ * proxError P N γ x₀ ω t) ∧ ‖dBar‖ < P.Gφ ∧
      dBar ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (P.φ z : EReal)) (proxError P N γ x₀ ω t) (epochMean P N γ x₀ ω (t + 1)) := by
  obtain ⟨hp_norm, hd_exact, hd_eps⟩ :=
    pk_lemma_witness hA.φ_convex hA.continuous_phi hγ (aver_up hA hN hγ x₀ ω t).1
  set y := epochMean P N γ x₀ ω t - γ • ∑ i : Fin n,
    (gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
      gradError P N γ x₀ ω t i)
  set xBar := epochMean P N γ x₀ ω (t + 1)
  set p := proximalReal P.φ γ y - xBar
  set dBar := γ⁻¹ • (y - xBar - p)
  refine ⟨p, dBar, ?_, hp_norm, hA.subgrad_bound _ dBar hd_exact, hd_eps⟩
  have hgd : γ • dBar = y - xBar - p := by
    dsimp only [dBar]; rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  dsimp only [y, xBar] at hgd ⊢; rw [Finset.sum_add_distrib, smul_add] at hgd; rw [hgd]; abel

/-- Pointwise-in-`ω` upper bound on `forwardDeviation P N γ x₀ ω t`. -/
theorem forwardDeviation_le_pointwise {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    forwardDeviation P N γ x₀ ω t ≤
      24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * ∑ i : Fin n,
        bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar (epochInnerMean P N γ x₀ ω t i.val) +
      12 * γ ^ 2 * ∑ k ∈ Finset.range n,
        ‖∑ i : Fin n, if k ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0‖ ^ 2 +
      6 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
        γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
      4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t := by
  obtain ⟨p, dBar, hstep, hp_norm, hd_lt, -⟩ := aver_up_subgrad_witness hA hN hγ x₀ ω t
  obtain ⟨he_le, heps_le, -⟩ := e_sum_pro hA hN hγ hγMax x₀ ω t
  have heps_nn := proxError_nonneg hA N hγ x₀ ω t
  have hp_sq : 2 * ‖p‖ ^ 2 ≤ 4 * γ * seqBeps P N γ γMax x₀ t := by
    have h1 := pow_le_pow_left₀ (norm_nonneg p) hp_norm 2
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith [mul_le_mul_of_nonneg_left heps_le (by positivity : 0 ≤ 4 * γ)]
  have hd_sq : 6 * ‖γ • dBar‖ ^ 2 ≤ 6 * γ ^ 2 * P.Gφ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd_lt.le 2]
  set bregSum : ℝ := ∑ i : Fin n,
    bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar (epochInnerMean P N γ x₀ ω t i.val)
  set errConst : ℝ := γ ^ 2 * seqBe P N γMax x₀ t ^ 2 + γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2
  have hk_bound : ∀ k : Fin n,
      ‖epochInnerMean P N γ x₀ ω t k.val - epochMean P N γ x₀ ω (t + 1)‖ ^ 2 ≤
        24 * γ ^ 2 * P.L * (n : ℝ) * bregSum + 12 * γ ^ 2 * ‖∑ i : Fin n,
          if k.val ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0‖ ^ 2 +
        6 * γ ^ 2 * P.Gφ ^ 2 + 12 * (n : ℝ) ^ 2 * errConst +
        4 * γ * seqBeps P N γ γMax x₀ t := by
    intro k
    have hsplit : ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
        (∑ i : Fin n, f i) = (∑ i : Fin n, if i.val < k.val then f i else 0) +
          (∑ i : Fin n, if k.val ≤ i.val then f i else 0) := fun f ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hlt : i.val < k.val
      · simp [hlt, Nat.not_le.mpr hlt]
      · simp [hlt, Nat.le_of_not_lt hlt]
    have hdecomp : epochInnerMean P N γ x₀ ω t k.val - epochMean P N γ x₀ ω (t + 1) =
        (γ • ∑ i : Fin n, if k.val ≤ i.val then
            gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) else 0) +
          (γ • ∑ i : Fin n, if k.val ≤ i.val then gradError P N γ x₀ ω t i else 0) +
          (γ • dBar) + p := by
      have hinner := epochInnerMean_eq_sub_sum_ite hA N γ x₀ ω t k.val k.isLt.le
      have hite_add : (∑ i : Fin n, if i.val < k.val then
            gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
              gradError P N γ x₀ ω t i else 0) =
          (∑ i : Fin n, if i.val < k.val then
              gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) else 0) +
            (∑ i : Fin n, if i.val < k.val then gradError P N γ x₀ ω t i else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [show epochInnerMean P N γ x₀ ω t k.val - epochMean P N γ x₀ ω (t + 1) =
          (epochMean P N γ x₀ ω t - epochMean P N γ x₀ ω (t + 1)) -
            γ • ∑ i : Fin n, if i.val < k.val then
              gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) +
                gradError P N γ x₀ ω t i else 0 by rw [hinner]; abel,
        hstep, hsplit (fun i ↦ gradient (P.sampleAvgFun (ω t i))
          (epochInnerMean P N γ x₀ ω t i.val)),
        hsplit (fun i ↦ gradError P N γ x₀ ω t i), hite_add, smul_add, smul_add, smul_add]; abel
    have hfour := norm_four_add_sq_le
      (γ • ∑ i : Fin n, if k.val ≤ i.val then
        gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) else 0)
      (γ • ∑ i : Fin n, if k.val ≤ i.val then gradError P N γ x₀ ω t i else 0) (γ • dBar) p
    rw [← hdecomp] at hfour
    have hgrad_term :
        6 * ‖γ • ∑ i : Fin n, if k.val ≤ i.val then
            gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) else 0‖ ^ 2 ≤
          24 * γ ^ 2 * P.L * (n : ℝ) * bregSum + 12 * γ ^ 2 * ‖∑ i : Fin n,
            if k.val ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
      let u : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ if k.val ≤ i.val then
        gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) -
          gradient (P.sampleAvgFun (ω t i)) P.xStar else 0
      let v : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
        if k.val ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0
      have huv : (∑ i : Fin n, if k.val ≤ i.val then
            gradient (P.sampleAvgFun (ω t i)) (epochInnerMean P N γ x₀ ω t i.val) else 0) =
          (∑ i : Fin n, u i) + (∑ i : Fin n, v i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u, v]; split_ifs <;> abel
      have hsplit2 := norm_add_sq_le_two (∑ i : Fin n, u i) (∑ i : Fin n, v i)
      have hu_bound : ‖∑ i : Fin n, u i‖ ^ 2 ≤ 2 * P.L * (n : ℝ) * bregSum := by
        have hterm : ∀ i : Fin n, ‖u i‖ ^ 2 ≤ 2 * P.L * bregmanDivergence
            (P.sampleAvgFun (ω t i)) P.xStar (epochInnerMean P N γ x₀ ω t i.val) := fun i ↦ by
          dsimp only [u]; split_ifs
          · exact norm_grad_sampleAvgFun_sub_sq_le_bregman hA (hconv (ω t i))
              P.xStar (epochInnerMean P N γ x₀ ω t i.val)
          · rw [norm_zero, zero_pow two_ne_zero]
            exact mul_nonneg (by linarith [hA.L_pos])
              (bregmanDivergence_sampleAvgFun_nonneg hA (hconv (ω t i)) _ _)
        exact (norm_fin_sum_sq_le u).trans <| (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg n)).trans_eq
          (by rw [← Finset.mul_sum]; ring)
      rw [huv]; dsimp only [v] at hsplit2; nlinarith
    have herr_term :
        6 * ‖γ • ∑ i : Fin n, if k.val ≤ i.val then gradError P N γ x₀ ω t i else 0‖ ^ 2 ≤
          12 * (n : ℝ) ^ 2 * errConst := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
      let w : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
        if k.val ≤ i.val then gradError P N γ x₀ ω t i else 0
      have hw_each : ∀ i : Fin n, ‖w i‖ ^ 2 ≤
          2 * seqBe P N γMax x₀ t ^ 2 + 2 * (γ * (2 * P.L * (n : ℝ) * P.Gf)) ^ 2 := fun i ↦ by
        dsimp only [w]; split_ifs
        · nlinarith [pow_le_pow_left₀ (norm_nonneg _) (he_le i) 2,
            sq_nonneg (seqBe P N γMax x₀ t - γ * (2 * P.L * (n : ℝ) * P.Gf))]
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
      have hw_sum : ∑ i : Fin n, ‖w i‖ ^ 2 ≤
          (n : ℝ) * (2 * seqBe P N γMax x₀ t ^ 2 + 2 * (γ * (2 * P.L * (n : ℝ) * P.Gf)) ^ 2) :=
        (Finset.sum_le_sum fun i _ ↦ hw_each i).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
      have hw_tot : ‖∑ i : Fin n, w i‖ ^ 2 ≤ (n : ℝ) ^ 2 * (2 * seqBe P N γMax x₀ t ^ 2 +
          2 * (γ * (2 * P.L * (n : ℝ) * P.Gf)) ^ 2) := by
        nlinarith [norm_fin_sum_sq_le w, Nat.cast_nonneg (α := ℝ) n]
      dsimp only [w] at hw_tot; dsimp only [errConst]; nlinarith
    linarith
  rw [forwardDeviation_def]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk_bound k
  have hrange := Fin.sum_univ_eq_sum_range (fun k ↦
    ‖∑ i : Fin n, if k ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0‖ ^ 2) n
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hrange] at hsum
  dsimp only [bregSum, errConst] at hsum; linarith

/-- Expected forward per-epoch deviation bound (exact gradient-at-optimum form): under
`Assumption1 P`, `Assumption2 N`, component convexity of each `P.sampleAvgFun r`, `2 ≤ n`, and
`0 < γ ≤ γMax`, `∫ ω, forwardDeviation ... ∂dpgRRMeasure n` satisfies the variance-reduced bound
with `9 * γ^2 * n * ‖∇ f(x_*)‖^2`. -/
theorem in_V_lem_exact {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, forwardDeviation P N γ x₀ ω t ∂dpgRRMeasure n ≤
      24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * ∑ i : Fin n,
        ∫ ω, bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
          (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n +
      3 * γ ^ 2 * (n : ℝ) ^ 2 * optGradVar P +
      9 * γ ^ 2 * (n : ℝ) * ‖gradient P.globalSmooth P.xStar‖ ^ 2 +
      6 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
        γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
      4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t := by
  have : IsProbabilityMeasure (dpgRRMeasure n) := isProbabilityMeasure_dpgRRMeasure n
  let C : ℝ := 6 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
    12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
      γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) + 4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t
  let gBreg : (ℕ → Equiv.Perm (Fin n)) → ℝ := fun ω ↦ 24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 *
    ∑ i : Fin n, bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
      (epochInnerMean P N γ x₀ ω t i.val)
  let gTail : (ℕ → Equiv.Perm (Fin n)) → ℝ := fun ω ↦ 12 * γ ^ 2 * ∑ k ∈ Finset.range n,
    ‖∑ i : Fin n, if k ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0‖ ^ 2
  have hint_breg : Integrable gBreg (dpgRRMeasure n) :=
    integrable_of_depends_on_prefix (K := t + 1) fun _ _ hω ↦ by
      dsimp only [gBreg]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hω t (Nat.lt_succ_self t), epochInnerMean_congr P N γ x₀ i.val hω]
  have hint_tail_k : ∀ k : ℕ, Integrable (fun ω : ℕ → Equiv.Perm (Fin n) ↦
      ‖∑ i : Fin n, if k ≤ i.val then gradient (P.sampleAvgFun (ω t i)) P.xStar else 0‖ ^ 2)
      (dpgRRMeasure n) := fun k ↦
    integrable_of_depends_on_prefix (K := t + 1) fun _ _ hω ↦ by rw [hω t (Nat.lt_succ_self t)]
  have hint_tail : Integrable gTail (dpgRRMeasure n) :=
    integrable_of_depends_on_prefix (K := t + 1) fun _ _ hω ↦ by
      dsimp only [gTail]; rw [hω t (Nat.lt_succ_self t)]
  have hint_sum : Integrable (fun ω ↦ gBreg ω + gTail ω) (dpgRRMeasure n) :=
    hint_breg.add hint_tail
  have hmono : ∫ ω, forwardDeviation P N γ x₀ ω t ∂dpgRRMeasure n ≤
      ∫ ω, ((gBreg ω + gTail ω) + C) ∂dpgRRMeasure n := by
    refine integral_mono (integrable_forwardDeviation P N γ x₀ t)
      (hint_sum.add (integrable_const C)) fun ω ↦ ?_
    have hpt := forwardDeviation_le_pointwise hA hN hconv hγ hγMax x₀ ω t
    dsimp only [gBreg, gTail, C]; linarith
  rw [integral_add hint_sum (integrable_const C), integral_add hint_breg hint_tail,
    integral_const, probReal_univ, one_smul] at hmono
  have hbreg_int : ∫ ω, gBreg ω ∂dpgRRMeasure n = 24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * ∑ i : Fin n,
      ∫ ω, bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
        (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n := by
    dsimp only [gBreg]; rw [integral_const_mul, integral_finset_sum_real Finset.univ fun i _ ↦
      integrable_bregman_epochInnerMean P N γ x₀ P.xStar t i]
  have htail_int : ∫ ω, gTail ω ∂dpgRRMeasure n ≤ 3 * γ ^ 2 * (n : ℝ) ^ 2 * optGradVar P +
      9 * γ ^ 2 * (n : ℝ) * ‖gradient P.globalSmooth P.xStar‖ ^ 2 := by
    dsimp only [gTail]
    rw [integral_const_mul, integral_finset_sum_real (Finset.range n) fun k _ ↦ hint_tail_k k]
    let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ gradient (P.sampleAvgFun i) P.xStar
    have heval : ∀ k ∈ Finset.range n,
        (∫ ω, ‖∑ i : Fin n, if k ≤ i.val then X (ω t i) else 0‖ ^ 2 ∂dpgRRMeasure n) =
          ∫ σ, ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2
            ∂(ProbabilityTheory.uniformPermPMF n).toMeasure := fun k _ ↦
      integral_eval_dpgRRMeasure
        (fun σ : Equiv.Perm (Fin n) ↦ ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2) t
    change 12 * γ ^ 2 * ∑ k ∈ Finset.range n,
        (∫ ω, ‖∑ i : Fin n, if k ≤ i.val then X (ω t i) else 0‖ ^ 2 ∂dpgRRMeasure n) ≤ _
    rw [Finset.sum_congr rfl heval]
    have hxave := xavelem_tail_sum_sq_integral X hn2; dsimp only at hxave
    rw [(hA.gradient_globalSmooth_eq P.xStar).symm] at hxave; dsimp only [X] at hxave
    rw [← optGradVar_def P] at hxave
    linarith [mul_le_mul_of_nonneg_left hxave (by positivity : 0 ≤ 12 * γ ^ 2)]
  rw [hbreg_int] at hmono; dsimp only [C] at hmono; linarith

/-- Expected forward per-epoch deviation bound (`n^3 G_f^2` form): bounding `‖∇ f(x_*)‖ < n * G_f`
via `Assumption1.norm_gradient_globalSmooth_lt` yields `9 * γ^2 * n^3 * G_f^2` in place of the
`9 * γ^2 * n * ‖∇ f(x_*)‖^2` term. -/
theorem in_V_lem_repaired_n3 {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, forwardDeviation P N γ x₀ ω t ∂dpgRRMeasure n ≤
      24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * ∑ i : Fin n,
        ∫ ω, bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
          (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n +
      3 * γ ^ 2 * (n : ℝ) ^ 2 * optGradVar P + 9 * γ ^ 2 * (n : ℝ) ^ 3 * P.Gf ^ 2 +
      6 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
        γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
      4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t := by
  have hexact := in_V_lem_exact hA hN hconv hn2 hγ hγMax x₀ t
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hA.norm_gradient_globalSmooth_lt P.xStar).le 2
  linarith [(mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * γ ^ 2 * (n : ℝ))).trans_eq
    (by ring : 9 * γ ^ 2 * (n : ℝ) * ((n : ℝ) * P.Gf) ^ 2 = 9 * γ ^ 2 * (n : ℝ) ^ 3 * P.Gf ^ 2)]

/-- Expected forward per-epoch deviation bound (Fermat `15 γ^2 n G_φ^2` form): bounding
`‖∇ f(x_*)‖ < G_φ` at the composite minimizer `x_*` via Fermat's rule
(`Assumption1.norm_gradient_globalSmooth_xStar_lt_Gφ`) merges the `‖∇ f(x_*)‖^2` and `G_φ^2` terms
into `15 * γ^2 * n * G_φ^2`, preserving linear `O(n)` scaling in `n`. -/
theorem in_V_lem_repaired_fermat {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, forwardDeviation P N γ x₀ ω t ∂dpgRRMeasure n ≤
      24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * ∑ i : Fin n,
        ∫ ω, bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
          (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n +
      3 * γ ^ 2 * (n : ℝ) ^ 2 * optGradVar P + 15 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
        γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
      4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t := by
  have hexact := in_V_lem_exact hA hN hconv hn2 hγ hγMax x₀ t
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hA.norm_gradient_globalSmooth_xStar_lt_Gφ.le 2
  linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * γ ^ 2 * (n : ℝ))]

/-- Expected forward per-epoch deviation bound under the additional assumption `‖∇ f(x_*)‖ ≤ G_f`,
yielding `9 * γ^2 * n * G_f^2 + 6 * γ^2 * n * G_φ^2`. -/
theorem in_V_lem_of_norm_grad_le {P : FiniteSumProblem m n d} (hA : Assumption1 P)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N)
    (hconv : ∀ r : Fin n, ConvexOn ℝ Set.univ (P.sampleAvgFun r))
    (hn2 : 2 ≤ n) {γ γMax : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ γMax)
    (hgrad : ‖gradient P.globalSmooth P.xStar‖ ≤ P.Gf)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, forwardDeviation P N γ x₀ ω t ∂dpgRRMeasure n ≤
      24 * γ ^ 2 * P.L * (n : ℝ) ^ 2 * ∑ i : Fin n,
        ∫ ω, bregmanDivergence (P.sampleAvgFun (ω t i)) P.xStar
          (epochInnerMean P N γ x₀ ω t i.val) ∂dpgRRMeasure n +
      3 * γ ^ 2 * (n : ℝ) ^ 2 * optGradVar P + 9 * γ ^ 2 * (n : ℝ) * P.Gf ^ 2 +
      6 * γ ^ 2 * (n : ℝ) * P.Gφ ^ 2 +
      12 * (n : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γMax x₀ t ^ 2 +
        γ ^ 4 * (2 * P.L * (n : ℝ) * P.Gf) ^ 2) +
      4 * (n : ℝ) * γ * seqBeps P N γ γMax x₀ t := by
  have hexact := in_V_lem_exact hA hN hconv hn2 hγ hγMax x₀ t
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 * γ ^ 2 * (n : ℝ))]

end ForwardDeviationBound

end Papers.arxiv_2111_03820
