module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Estimation, Likelihood, and Scenario MLE Consistency

This module formalizes path likelihoods, log-likelihoods, and closed-form scenario maximum
likelihood estimation from Section 4.1 of Wang and Zhang (`arXiv:2101.04611v2`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».addedEdge`, `Papers.«arxiv-2101.04611».stepLikelihood`,
  `Papers.«arxiv-2101.04611».hrnLikelihood`, `Papers.«arxiv-2101.04611».hrnLikelihood_eq_path_prob`,
  `Papers.«arxiv-2101.04611».hrnLogLikelihood`, `Papers.«arxiv-2101.04611».hrnLogLikelihood_eq`,
  `Papers.«arxiv-2101.04611».exp_hrnLogLikelihood_eq_hrnLikelihood`,
  `Papers.«arxiv-2101.04611».hrnLogLikelihoodPrinted`,
  `Papers.«arxiv-2101.04611».hrnLogLikelihood_sub_printed`,
  `Papers.«arxiv-2101.04611».hrnLogLikelihoodPrinted_ne_of_sc2`,
  `Papers.«arxiv-2101.04611».exp_hrnLogLikelihoodPrinted_benchmarkParams_ne`:
  exact path likelihood, finite-cylinder probability identity, log-likelihood, verbatim printed
  log-likelihood formula with truncated summation ranges, and counterexample witnesses.
* `Papers.«arxiv-2101.04611».mleAlpha`, `Papers.«arxiv-2101.04611».mleBeta`,
  `Papers.«arxiv-2101.04611».mleGamma`, `Papers.«arxiv-2101.04611».hrnLikelihood_le_mle`,
  `Papers.«arxiv-2101.04611».mleAlpha_tendsto_ae`, `Papers.«arxiv-2101.04611».mleBeta_tendsto_ae`,
  `Papers.«arxiv-2101.04611».mleGamma_tendsto_ae`:
  closed-form maximum likelihood estimators for $(\alpha, \beta, \gamma)$, global likelihood
  maximality over $(\alpha, \beta, \gamma)$, and almost-sure strong consistency.

## Source correspondence

* Section 4 and Section 4.1 (exact likelihood, log-likelihood, and closed-form scenario MLEs) in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

* In `HRN-arxiv.tex` (`arXiv:2101.04611v2`), Section 4.1
  (lines 588–590), the printed log-likelihood writes $\sum_{k=1}^{n-1} \mathbb{I}_{\{J_k = 2\}}$
  and $\sum_{k=2}^{n} \mathbb{I}_{\{J_k = 3\}}$ instead of summing over all $1 \le k \le n$ as in
  the product likelihood immediately above (lines 562–580). `hrnLogLikelihood` uses the full
  range $1 \le k \le n$ (`k ∈ Finset.range n`), while `hrnLogLikelihoodPrinted` records the
  verbatim truncated limits and `hrnLogLikelihood_sub_printed` proves their exact difference.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Exact Path Likelihood and Log-Likelihood -/

/-- The directed edge $E_k = (v_{k, 1}, v_{k, 2})$ most recently appended to state `s'`. -/
def addedEdge (s' : HRNState) : ℕ × ℕ :=
  s'.edges.getLast s'.edges_nonempty

theorem addedEdge_def (s' : HRNState) :
    addedEdge s' = s'.edges.getLast s'.edges_nonempty := (rfl)

@[simp]
theorem addedEdge_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    addedEdge (applyStep s (.sc1 i)) = (s.vertexCount + 1, i.1) := by
  simp [addedEdge]

@[simp]
theorem addedEdge_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    addedEdge (applyStep s (.sc2 j i)) = (j.1, i.1) := by
  simp [addedEdge]

@[simp]
theorem addedEdge_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    addedEdge (applyStep s (.sc3 j)) = (j.1, s.vertexCount + 1) := by
  simp [addedEdge]

@[simp]
theorem addedEdge_reverse (s' : HRNState) :
    addedEdge s'.reverse = (addedEdge s').swap := by
  simp only [addedEdge, HRNState.edges_reverse]
  exact List.getLast_map (f := Prod.swap) (l := s'.edges) _

/-- Single-step transition likelihood factor $L_k(\bm{\theta} \mid s \to s')$ matching the
three hybrid attachment scenarios. -/
def stepLikelihood (θ : HRNParams) (s s' : HRNState) : ℝ :=
  if stepScenario s s' = 1 then
    θ.alpha * inAttachProb θ s (addedEdge s').2
  else if stepScenario s s' = 2 then
    θ.beta * (outAttachProb θ s (addedEdge s').1 * inAttachProb θ s (addedEdge s').2)
  else if stepScenario s s' = 3 then
    θ.gamma * outAttachProb θ s (addedEdge s').1
  else 0

theorem stepLikelihood_def (θ : HRNParams) (s s' : HRNState) :
    stepLikelihood θ s s' =
      if stepScenario s s' = 1 then
        θ.alpha * inAttachProb θ s (addedEdge s').2
      else if stepScenario s s' = 2 then
        θ.beta * (outAttachProb θ s (addedEdge s').1 * inAttachProb θ s (addedEdge s').2)
      else if stepScenario s s' = 3 then
        θ.gamma * outAttachProb θ s (addedEdge s').1
      else 0 := (rfl)

theorem stepLikelihood_nonneg (θ : HRNParams) (s s' : HRNState) :
    0 ≤ stepLikelihood θ s s' := by
  rw [stepLikelihood_def]
  split_ifs
  · exact mul_nonneg θ.alpha_nonneg (inAttachProb_nonneg θ s _)
  · exact mul_nonneg θ.beta_nonneg
      (mul_nonneg (outAttachProb_nonneg θ s _) (inAttachProb_nonneg θ s _))
  · exact mul_nonneg θ.gamma_nonneg (outAttachProb_nonneg θ s _)
  · exact le_rfl

/-- On any reachable transition `applyStep s c`, `stepLikelihood` coincides with `stepWeight`. -/
@[simp]
theorem stepLikelihood_applyStep (θ : HRNParams) (s : HRNState) (c : StepChoice s) :
    stepLikelihood θ s (applyStep s c) = (stepWeight θ s c : ℝ) := by
  cases c with
  | sc1 i => simp [stepLikelihood_def]
  | sc2 j i => simp [stepLikelihood_def, mul_assoc]
  | sc3 j => simp [stepLikelihood_def]

/-- Exact $n$-step path likelihood $L(\bm{\theta} \mid \mathbf{E}) = \prod_{k=0}^{n-1}
L(\bm{\theta} \mid \omega_k \to \omega_{k+1})$ of an HRN trajectory. -/
def hrnLikelihood (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, stepLikelihood θ (ω k) (ω (k + 1))

theorem hrnLikelihood_def (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    hrnLikelihood θ ω n = ∏ k ∈ Finset.range n, stepLikelihood θ (ω k) (ω (k + 1)) := (rfl)

@[simp]
theorem hrnLikelihood_zero (θ : HRNParams) (ω : ℕ → HRNState) :
    hrnLikelihood θ ω 0 = 1 := by
  simp [hrnLikelihood_def]

theorem hrnLikelihood_succ (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    hrnLikelihood θ ω (n + 1) = hrnLikelihood θ ω n * stepLikelihood θ (ω n) (ω (n + 1)) := by
  simp [hrnLikelihood_def, Finset.prod_range_succ]

theorem hrnLikelihood_nonneg (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    0 ≤ hrnLikelihood θ ω n :=
  Finset.prod_nonneg fun k _ => stepLikelihood_nonneg θ (ω k) (ω (k + 1))

private theorem markov_cylinder_prob (κ : Kernel HRNState HRNState) [IsMarkovKernel κ]
    {ω : ℕ → HRNState} (h0 : ω 0 = hrnInitialState) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw
      (Measure.dirac hrnInitialState) κ).real {η | ∀ k ≤ n, η k = ω k} =
      ∏ k ∈ Finset.range n, (κ (ω k) {ω (k + 1)}).toReal := by
  let w : Fin (n + 1) → HRNState := fun i => ω i.1
  have hmeas : Measurable (fun (η : ℕ → HRNState) (i : Fin (n + 1)) => η i.1) := by fun_prop
  have hpre : {η : ℕ → HRNState | ∀ k ≤ n, η k = ω k} =
      (fun (η : ℕ → HRNState) (i : Fin (n + 1)) => η i.1) ⁻¹' {w} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w]
    exact ⟨fun h i => h i.1 (Nat.lt_succ_iff.mp i.2),
      fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [hpre, ← map_measureReal_apply hmeas (measurableSet_singleton w),
    measureReal_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hw0 : (Measure.dirac hrnInitialState) {w 0} = 1 := by
    have : w 0 = hrnInitialState := h0
    rw [this, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hw0, one_mul, ENNReal.toReal_prod]
  dsimp only [w]
  simp only [Fin.val_castSucc, Fin.val_succ]
  exact Fin.prod_univ_eq_prod_range (fun k => (κ (ω k) {ω (k + 1)}).toReal) n

/-- The $n$-step HRN likelihood equals the exact finite-cylinder probability under `hrnPathLaw θ`
along any valid HRN trajectory. -/
theorem hrnLikelihood_eq_path_prob (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (n : ℕ) :
    (hrnPathLaw θ).real {η | ∀ k ≤ n, η k = ω k} = hrnLikelihood θ ω n := by
  rw [hrnPathLaw_def, markov_cylinder_prob (hrnKernel θ) hω.zero n, hrnLikelihood_def]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨c, hc⟩ := hω.step k
  rw [hc, hrnKernel_apply, ← Kernel.ofPMF_apply, Kernel.ofPMF_apply_singleton,
    hrnStepPMF_applyStep, stepLikelihood_applyStep]
  rfl

private def isScen12 (s s' : HRNState) : Bool :=
  decide (stepScenario s s' = 1 ∨ stepScenario s s' = 2)

private def isScen23 (s s' : HRNState) : Bool :=
  decide (stepScenario s s' = 2 ∨ stepScenario s s' = 3)

private noncomputable def attachLogSum (deg : HRNState → HRNState → ℕ) (p δ : ℝ)
    (ω : ℕ → HRNState) (n : ℕ) (P : HRNState → HRNState → Bool) : ℝ :=
  (∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      Real.log ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
        (1 - p) * ((k : ℝ) + 1))
    else 0) -
  (∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) + ((ω k).vertexCount : ℝ) ^ 2 * δ)
    else 0)

private def inEdgeDeg (s s' : HRNState) : ℕ := s.inDegree (addedEdge s').2

private def outEdgeDeg (s s' : HRNState) : ℕ := s.outDegree (addedEdge s').1

private noncomputable def scenLogSum (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  Real.log θ.alpha *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
  Real.log θ.beta *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
  Real.log (1 - θ.alpha - θ.beta) *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0)

/-- Exact log-likelihood $\log L(\bm{\theta} \mid \mathbf{E})$ with full summation ranges
$0 \le k < n$ (corresponding to $1 \le k \le n$ in 1-indexed notation). -/
noncomputable def hrnLogLikelihood (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scenLogSum θ ω n +
  attachLogSum inEdgeDeg θ.p θ.deltaIn ω n isScen12 +
  attachLogSum outEdgeDeg θ.p θ.deltaOut ω n isScen23

/-- Explicit expansion of `hrnLogLikelihood` without module-private helpers. -/
theorem hrnLogLikelihood_eq (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    hrnLogLikelihood θ ω n =
      (Real.log θ.alpha *
          (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
        Real.log θ.beta *
          (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
        Real.log (1 - θ.alpha - θ.beta) *
          (∑ k ∈ Finset.range n,
            if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0)) +
      ((∑ k ∈ Finset.range n,
          if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
            Real.log ((θ.p * ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.deltaIn) *
              ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1))
          else 0) -
        (∑ k ∈ Finset.range n,
          if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
            Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
              ((ω k).vertexCount : ℝ) ^ 2 * θ.deltaIn)
          else 0)) +
      ((∑ k ∈ Finset.range n,
          if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
            Real.log ((θ.p * ((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + θ.deltaOut) *
              ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1))
          else 0) -
        (∑ k ∈ Finset.range n,
          if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
            Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
              ((ω k).vertexCount : ℝ) ^ 2 * θ.deltaOut)
          else 0)) := by
  simp only [hrnLogLikelihood, scenLogSum, attachLogSum, isScen12, isScen23, inEdgeDeg,
    outEdgeDeg, decide_eq_true_eq]

/-- Verbatim printed log-likelihood formula with truncated limits `Finset.range (n - 1)` for
Scenario 2 and `Finset.Ico 1 n` for Scenario 3. -/
noncomputable def hrnLogLikelihoodPrinted (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  Real.log θ.alpha *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
  Real.log θ.beta *
      (∑ k ∈ Finset.range (n - 1), if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
  Real.log (1 - θ.alpha - θ.beta) *
      (∑ k ∈ Finset.Ico 1 n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) +
  attachLogSum inEdgeDeg θ.p θ.deltaIn ω n isScen12 +
  attachLogSum outEdgeDeg θ.p θ.deltaOut ω n isScen23

/-- Exact difference between `hrnLogLikelihood` and `hrnLogLikelihoodPrinted` for `1 ≤ n`:
the printed formula omits the final step $k = n - 1$ when $J_n = 2$ and the first step $k = 0$
when $J_1 = 3$. -/
theorem hrnLogLikelihood_sub_printed (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    hrnLogLikelihood θ ω n - hrnLogLikelihoodPrinted θ ω n =
      (if stepScenario (ω (n - 1)) (ω n) = 2 then Real.log θ.beta else 0) +
      (if stepScenario (ω 0) (ω 1) = 3 then Real.log (1 - θ.alpha - θ.beta) else 0) := by
  have hn_split : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsum2 : (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) -
      (∑ k ∈ Finset.range (n - 1), if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) =
      if stepScenario (ω (n - 1)) (ω n) = 2 then 1 else 0 := by
    conv_lhs => rw [← hn_split, Finset.sum_range_succ]
    rw [hn_split]; ring
  have hsum3 : (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) -
      (∑ k ∈ Finset.Ico 1 n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) =
      if stepScenario (ω 0) (ω 1) = 3 then 1 else 0 := by
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]; ring
  have hlin : hrnLogLikelihood θ ω n - hrnLogLikelihoodPrinted θ ω n =
      Real.log θ.beta *
        ((∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) -
         (∑ k ∈ Finset.range (n - 1), if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0)) +
      Real.log (1 - θ.alpha - θ.beta) *
        ((∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) -
         (∑ k ∈ Finset.Ico 1 n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0)) := by
    simp only [hrnLogLikelihood, scenLogSum, hrnLogLikelihoodPrinted]; ring
  rw [hlin, hsum2, hsum3]
  split_ifs <;> ring

private theorem attachNum_pos {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    (s : HRNState) (d k : ℕ) :
    0 < (p * (d : ℝ) + δ) * (s.vertexCount : ℝ) + (1 - p) * ((k : ℝ) + 1) := by
  have h1 : 0 ≤ p * (d : ℝ) * (s.vertexCount : ℝ) := by positivity
  have h2 : 0 < δ * (s.vertexCount : ℝ) := mul_pos hδ (Nat.cast_pos.mpr s.vertexCount_pos)
  have h3 : 0 ≤ (1 - p) * ((k : ℝ) + 1) := mul_nonneg (sub_nonneg.mpr hp1) (by positivity)
  linarith

private theorem attachDen_pos {δ : ℝ} (hδ : 0 < δ) (s : HRNState) (k : ℕ) :
    0 < ((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * δ := by
  have hv : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  positivity

private theorem inAttachProb_eq_div (θ : HRNParams) {s : HRNState} {k : ℕ}
    (hlen : s.edges.length = k + 1) (i : ℕ) :
    inAttachProb θ s i =
      ((θ.p * (s.inDegree i : ℝ) + θ.deltaIn) * (s.vertexCount : ℝ) +
        (1 - θ.p) * ((k : ℝ) + 1)) /
      (((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaIn) := by
  rw [inAttachProb_eq, hlen]; push_cast
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hden1 : ((k : ℝ) + 1) + θ.deltaIn * (s.vertexCount : ℝ) ≠ 0 := by
    have := θ.deltaIn_pos; positivity
  have hden2 : ((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaIn ≠ 0 :=
    (attachDen_pos θ.deltaIn_pos s k).ne'
  field_simp [hv_pos.ne', hden1, hden2]; ring

private theorem outAttachProb_eq_div (θ : HRNParams) {s : HRNState} {k : ℕ}
    (hlen : s.edges.length = k + 1) (j : ℕ) :
    outAttachProb θ s j =
      ((θ.p * (s.outDegree j : ℝ) + θ.deltaOut) * (s.vertexCount : ℝ) +
        (1 - θ.p) * ((k : ℝ) + 1)) /
      (((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaOut) := by
  rw [outAttachProb_eq, hlen]; push_cast
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hden1 : ((k : ℝ) + 1) + θ.deltaOut * (s.vertexCount : ℝ) ≠ 0 := by
    have := θ.deltaOut_pos; positivity
  have hden2 : ((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaOut ≠ 0 :=
    (attachDen_pos θ.deltaOut_pos s k).ne'
  field_simp [hv_pos.ne', hden1, hden2]; ring

/-- Exponentiating `hrnLogLikelihood` recovers the exact path likelihood `hrnLikelihood`
whenever $\alpha, \beta, \gamma > 0$ along any valid HRN trajectory. -/
theorem exp_hrnLogLikelihood_eq_hrnLikelihood (θ : HRNParams) (hα : 0 < θ.alpha)
    (hβ : 0 < θ.beta) (hγ : 0 < θ.gamma) {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) :
    Real.exp (hrnLogLikelihood θ ω n) = hrnLikelihood θ ω n := by
  have hmul : ∀ (x : ℝ) (j : ℕ),
      (∑ k ∈ Finset.range n, x * if stepScenario (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = j then x else 0 := by
    intro x j; refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> ring
  have hsum : hrnLogLikelihood θ ω n =
      ∑ k ∈ Finset.range n,
        ((if stepScenario (ω k) (ω (k + 1)) = 1 then Real.log θ.alpha else 0) +
         (if stepScenario (ω k) (ω (k + 1)) = 2 then Real.log θ.beta else 0) +
         (if stepScenario (ω k) (ω (k + 1)) = 3 then Real.log (1 - θ.alpha - θ.beta) else 0) +
         (if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
           Real.log ((θ.p * (inEdgeDeg (ω k) (ω (k + 1)) : ℝ) + θ.deltaIn) *
             ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) -
           Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
             ((ω k).vertexCount : ℝ) ^ 2 * θ.deltaIn)
         else 0) +
         (if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
           Real.log ((θ.p * (outEdgeDeg (ω k) (ω (k + 1)) : ℝ) + θ.deltaOut) *
             ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) -
           Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
             ((ω k).vertexCount : ℝ) ^ 2 * θ.deltaOut)
         else 0)) := by
    have hite_sub : ∀ (P : Prop) [Decidable P] (a b : ℝ),
        (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) :=
      fun P _ a b => by split_ifs <;> ring
    simp only [hrnLogLikelihood, scenLogSum, attachLogSum, isScen12, isScen23, decide_eq_true_eq,
      Finset.mul_sum, hmul, hite_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, Real.exp_sum, hrnLikelihood_def]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨c, hc⟩ := hω.step k
  have hlen : (ω k).edges.length = k + 1 := hω.edges_length k
  have h1ab : 1 - θ.alpha - θ.beta = θ.gamma := by linarith [θ.sum_scenarios]
  cases c with
  | sc1 i =>
    have hnum := attachNum_pos θ.p_nonneg θ.p_le_one θ.deltaIn_pos (ω k) ((ω k).inDegree i.1) k
    have hden := attachDen_pos θ.deltaIn_pos (ω k) k
    simp only [hc, inEdgeDeg, outEdgeDeg, stepScenario_applyStep_sc1, addedEdge_applyStep_sc1,
      stepLikelihood_applyStep, coe_stepWeight_sc1, inAttachProb_eq_div θ hlen i.1]
    norm_num
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hα, Real.exp_log hnum, Real.exp_log hden]
  | sc2 j i =>
    have hnumIn := attachNum_pos θ.p_nonneg θ.p_le_one θ.deltaIn_pos (ω k) ((ω k).inDegree i.1) k
    have hdenIn := attachDen_pos θ.deltaIn_pos (ω k) k
    have hnumOut := attachNum_pos θ.p_nonneg θ.p_le_one θ.deltaOut_pos (ω k) ((ω k).outDegree j.1) k
    have hdenOut := attachDen_pos θ.deltaOut_pos (ω k) k
    simp only [hc, inEdgeDeg, outEdgeDeg, stepScenario_applyStep_sc2, addedEdge_applyStep_sc2,
      stepLikelihood_applyStep, coe_stepWeight_sc2,
      inAttachProb_eq_div θ hlen i.1, outAttachProb_eq_div θ hlen j.1]
    norm_num
    rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hβ,
      Real.exp_log hnumIn, Real.exp_log hdenIn, Real.exp_log hnumOut, Real.exp_log hdenOut]
    ring
  | sc3 j =>
    have hnum := attachNum_pos θ.p_nonneg θ.p_le_one θ.deltaOut_pos (ω k) ((ω k).outDegree j.1) k
    have hden := attachDen_pos θ.deltaOut_pos (ω k) k
    simp only [hc, inEdgeDeg, outEdgeDeg, stepScenario_applyStep_sc3, addedEdge_applyStep_sc3,
      stepLikelihood_applyStep, coe_stepWeight_sc3, outAttachProb_eq_div θ hlen j.1, h1ab]
    norm_num
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hγ, Real.exp_log hnum, Real.exp_log hden]

/-- Whenever $0 < \beta < 1$, $n \ge 1$, the final step has $J_n = 2$, and the first step has
$J_1 \ne 3$, the printed log-likelihood formula `hrnLogLikelihoodPrinted` disagrees with
`hrnLogLikelihood`. -/
theorem hrnLogLikelihoodPrinted_ne_of_sc2 (θ : HRNParams) (hβ0 : 0 < θ.beta) (hβ1 : θ.beta < 1)
    {ω : ℕ → HRNState} {n : ℕ} (hn : 1 ≤ n)
    (hsc2 : stepScenario (ω (n - 1)) (ω n) = 2) (hne3 : stepScenario (ω 0) (ω 1) ≠ 3) :
    hrnLogLikelihoodPrinted θ ω n ≠ hrnLogLikelihood θ ω n := by
  intro heq
  have hdiff := hrnLogLikelihood_sub_printed θ ω hn
  rw [heq, sub_self] at hdiff
  simp [hsc2, hne3] at hdiff
  exact (Real.log_neg hβ0 hβ1).ne hdiff.symm

/-- Concrete witness on `benchmarkParams` showing that for a valid one-step Scenario 2 HRN
trajectory ($n = 1$, $J_1 = 2$), exponentiating the verbatim printed log-likelihood fails to
recover the exact path likelihood `hrnLikelihood`. -/
theorem exp_hrnLogLikelihoodPrinted_benchmarkParams_ne :
    ∃ ω : ℕ → HRNState, IsHRNTraj ω ∧
      Real.exp (hrnLogLikelihoodPrinted benchmarkParams ω 1) ≠
        hrnLikelihood benchmarkParams ω 1 := by
  let step2 : HRNState → HRNState := fun s =>
    applyStep s (.sc2 ⟨1, s.one_mem_vertexSet⟩ ⟨1, s.one_mem_vertexSet⟩)
  let ω : ℕ → HRNState := Nat.rec hrnInitialState (fun _ s => step2 s)
  have htraj : IsHRNTraj ω :=
    ⟨rfl, fun n => ⟨.sc2 ⟨1, (ω n).one_mem_vertexSet⟩ ⟨1, (ω n).one_mem_vertexSet⟩, rfl⟩⟩
  refine ⟨ω, htraj, ?_⟩
  have hα : 0 < benchmarkParams.alpha := by rw [benchmarkParams_alpha]; norm_num
  have hβ0 : 0 < benchmarkParams.beta := by rw [benchmarkParams_beta]; norm_num
  have hβ1 : benchmarkParams.beta < 1 := by rw [benchmarkParams_beta]; norm_num
  have hγ : 0 < benchmarkParams.gamma := by rw [benchmarkParams_gamma]; norm_num
  have hsc2 : stepScenario (ω (1 - 1)) (ω 1) = 2 := by
    change stepScenario hrnInitialState (step2 hrnInitialState) = 2
    exact stepScenario_applyStep_sc2 hrnInitialState
      ⟨1, hrnInitialState.one_mem_vertexSet⟩ ⟨1, hrnInitialState.one_mem_vertexSet⟩
  have hne3 : stepScenario (ω 0) (ω 1) ≠ 3 := by
    change stepScenario hrnInitialState (step2 hrnInitialState) ≠ 3
    rw [stepScenario_applyStep_sc2]
    norm_num
  have hne := hrnLogLikelihoodPrinted_ne_of_sc2 benchmarkParams hβ0 hβ1 le_rfl hsc2 hne3
  have hexp := exp_hrnLogLikelihood_eq_hrnLikelihood benchmarkParams hα hβ0 hγ htraj 1
  rw [← hexp]
  exact fun h => hne (Real.exp_injective h)

/-! ### Closed-Form Maximum Likelihood Estimators for $\alpha$, $\beta$, and $\gamma$ -/

/-- Closed-form maximum likelihood estimator $\hat{\alpha}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 1\}}$ for the Scenario 1 probability. -/
def mleAlpha (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then 1 else 0

/-- Closed-form maximum likelihood estimator $\hat{\beta}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 2\}}$ for the Scenario 2 probability. -/
def mleBeta (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then 1 else 0

/-- Closed-form maximum likelihood estimator $\hat{\gamma}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 3\}}$ for the Scenario 3 probability. -/
def mleGamma (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then 1 else 0

theorem mleAlpha_def (ω : ℕ → HRNState) (n : ℕ) : mleAlpha ω n =
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then 1 else 0 :=
  (rfl)

theorem mleBeta_def (ω : ℕ → HRNState) (n : ℕ) : mleBeta ω n =
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then 1 else 0 :=
  (rfl)

theorem mleGamma_def (ω : ℕ → HRNState) (n : ℕ) : mleGamma ω n =
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then 1 else 0 :=
  (rfl)

theorem mleAlpha_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleAlpha ω n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num)

theorem mleBeta_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleBeta ω n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num)

theorem mleGamma_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleGamma ω n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num)

private theorem stepScenario_mem_one_two_three (s s' : HRNState) :
    stepScenario s s' = 1 ∨ stepScenario s s' = 2 ∨ stepScenario s s' = 3 := by
  rw [stepScenario_def]
  cases h : s'.edges.getLast? with
  | none => exact False.elim (s'.edges_nonempty (List.getLast?_eq_none_iff.mp h))
  | some e =>
    rcases e with ⟨u, v⟩
    dsimp only
    split_ifs <;> simp

/-- For every horizon $n \ge 1$, the scenario frequency estimators satisfy
$\hat{\alpha}^{\mathrm{MLE}} + \hat{\beta}^{\mathrm{MLE}} + \hat{\gamma}^{\mathrm{MLE}} = 1$. -/
theorem mleAlpha_add_mleBeta_add_mleGamma (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    mleAlpha ω n + mleBeta ω n + mleGamma ω n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mleAlpha_def, mleBeta_def, mleGamma_def, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∀ k ∈ Finset.range n,
      (if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
      (if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
      (if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) = 1 := by
    intro k _
    rcases stepScenario_mem_one_two_three (ω k) (ω (k + 1)) with h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_div_mul_cancel hn_ne]

theorem mleAlpha_le_one (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) : mleAlpha ω n ≤ 1 := by
  linarith [mleBeta_nonneg ω n, mleGamma_nonneg ω n, mleAlpha_add_mleBeta_add_mleGamma ω hn]

theorem mleBeta_le_one (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) : mleBeta ω n ≤ 1 := by
  linarith [mleAlpha_nonneg ω n, mleGamma_nonneg ω n, mleAlpha_add_mleBeta_add_mleGamma ω hn]

theorem mleGamma_le_one (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) : mleGamma ω n ≤ 1 := by
  linarith [mleAlpha_nonneg ω n, mleBeta_nonneg ω n, mleAlpha_add_mleBeta_add_mleGamma ω hn]

/-- Parameter tuple replacing $(\alpha, \beta, \gamma)$ in `θ` by the closed-form maximum
likelihood estimators $(\hat{\alpha}^{\mathrm{MLE}}, \hat{\beta}^{\mathrm{MLE}},
\hat{\gamma}^{\mathrm{MLE}})$ at horizon $n \ge 1$. -/
def mleParams (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) : HRNParams where
  alpha := mleAlpha ω n
  beta := mleBeta ω n
  gamma := mleGamma ω n
  p := θ.p
  deltaIn := θ.deltaIn
  deltaOut := θ.deltaOut
  alpha_nonneg := mleAlpha_nonneg ω n
  beta_nonneg := mleBeta_nonneg ω n
  gamma_nonneg := mleGamma_nonneg ω n
  sum_scenarios := mleAlpha_add_mleBeta_add_mleGamma ω hn
  p_nonneg := θ.p_nonneg
  p_le_one := θ.p_le_one
  deltaIn_pos := θ.deltaIn_pos
  deltaOut_pos := θ.deltaOut_pos

@[simp] theorem mleParams_alpha (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams θ ω hn).alpha = mleAlpha ω n := by rfl

@[simp] theorem mleParams_beta (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams θ ω hn).beta = mleBeta ω n := by rfl

@[simp] theorem mleParams_gamma (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams θ ω hn).gamma = mleGamma ω n := by rfl

@[simp] theorem mleParams_p (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams θ ω hn).p = θ.p := by rfl

@[simp] theorem mleParams_deltaIn (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams θ ω hn).deltaIn = θ.deltaIn := by rfl

@[simp] theorem mleParams_deltaOut (θ : HRNParams) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams θ ω hn).deltaOut = θ.deltaOut := by rfl

private theorem pow_mul_le_of_freq (n : ℕ) (hn : 1 ≤ n) (c₁ c₂ c₃ : ℕ)
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) (hγ₁ : 0 ≤ γ₁)
    (hsum₁ : α₁ + β₁ + γ₁ = 1) (hsum₂ : α₂ + β₂ + γ₂ = 1)
    (hc₁ : (c₁ : ℝ) = (n : ℝ) * α₂) (hc₂ : (c₂ : ℝ) = (n : ℝ) * β₂)
    (hc₃ : (c₃ : ℝ) = (n : ℝ) * γ₂) :
    α₁ ^ c₁ * β₁ ^ c₂ * γ₁ ^ c₃ ≤ α₂ ^ c₁ * β₂ ^ c₂ * γ₂ ^ c₃ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα₂ : 0 ≤ α₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₁]
  have hβ₂ : 0 ≤ β₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₂]
  have hγ₂ : 0 ≤ γ₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₃]
  by_cases hz₁ : α₁ = 0 ∧ c₁ ≠ 0
  · rw [hz₁.1, zero_pow hz₁.2]; simp only [zero_mul]; positivity
  by_cases hz₂ : β₁ = 0 ∧ c₂ ≠ 0
  · rw [hz₂.1, zero_pow hz₂.2]; simp only [mul_zero, zero_mul]; positivity
  by_cases hz₃ : γ₁ = 0 ∧ c₃ ≠ 0
  · rw [hz₃.1, zero_pow hz₃.2]; simp only [mul_zero]; positivity
  push Not at hz₁ hz₂ hz₃
  let term : ℕ → ℝ → ℝ → ℝ := fun c x y => if c = 0 then 0 else (c : ℝ) * Real.log (x / y)
  have hterm_le : ∀ (c : ℕ) (x y : ℝ), 0 ≤ x → 0 ≤ y → (c : ℝ) = (n : ℝ) * y →
      (x = 0 → c = 0) → term c x y ≤ (n : ℝ) * (x - y) := by
    intro c x y hx hy hcy hxz
    dsimp only [term]
    by_cases hc0 : c = 0
    · subst hc0; simp only [ite_true, Nat.cast_zero] at hcy ⊢
      have hy0 : y = 0 := by nlinarith
      subst hy0; nlinarith
    · simp only [hc0, ite_false]
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hx_pos : 0 < x := lt_of_le_of_ne hx (fun h => hc0 (hxz h.symm))
      have hy_pos : 0 < y := by nlinarith
      calc
        (c : ℝ) * Real.log (x / y) ≤ (c : ℝ) * (x / y - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)) hc_pos.le
        _ = (n : ℝ) * y * (x / y - 1) := by rw [hcy]
        _ = (n : ℝ) * (x - y) := by field_simp [hy_pos.ne']
  have hsum_le : term c₁ α₁ α₂ + term c₂ β₁ β₂ + term c₃ γ₁ γ₂ ≤ 0 := by
    have ht1 := hterm_le c₁ α₁ α₂ hα₁ hα₂ hc₁ hz₁
    have ht2 := hterm_le c₂ β₁ β₂ hβ₁ hβ₂ hc₂ hz₂
    have ht3 := hterm_le c₃ γ₁ γ₂ hγ₁ hγ₂ hc₃ hz₃
    have h0 : (n : ℝ) * (α₁ - α₂) + (n : ℝ) * (β₁ - β₂) + (n : ℝ) * (γ₁ - γ₂) = 0 := by
      calc
        (n : ℝ) * (α₁ - α₂) + (n : ℝ) * (β₁ - β₂) + (n : ℝ) * (γ₁ - γ₂)
          = (n : ℝ) * ((α₁ + β₁ + γ₁) - (α₂ + β₂ + γ₂)) := by ring
        _ = 0 := by rw [hsum₁, hsum₂]; ring
    linarith
  have hexp_term : ∀ (c : ℕ) (x y : ℝ), 0 ≤ x → 0 ≤ y → (c : ℝ) = (n : ℝ) * y →
      (x = 0 → c = 0) → Real.exp (term c x y) = x ^ c / y ^ c := by
    intro c x y hx hy hcy hxz
    dsimp only [term]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · simp only [hc0, ite_false]
      have hx_pos : 0 < x := lt_of_le_of_ne hx (fun h => hc0 (hxz h.symm))
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hy_pos : 0 < y := by nlinarith
      rw [Real.exp_nat_mul, Real.exp_log (div_pos hx_pos hy_pos), div_pow]
  have hy_pow_pos : ∀ (c : ℕ) (y : ℝ), 0 ≤ y → (c : ℝ) = (n : ℝ) * y → 0 < y ^ c := by
    intro c y hy hcy
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      exact pow_pos (by nlinarith) c
  have hexp_le : Real.exp (term c₁ α₁ α₂ + term c₂ β₁ β₂ + term c₃ γ₁ γ₂) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hsum_le
  rw [Real.exp_add, Real.exp_add, hexp_term c₁ α₁ α₂ hα₁ hα₂ hc₁ hz₁,
    hexp_term c₂ β₁ β₂ hβ₁ hβ₂ hc₂ hz₂, hexp_term c₃ γ₁ γ₂ hγ₁ hγ₂ hc₃ hz₃] at hexp_le
  have hp1 := hy_pow_pos c₁ α₂ hα₂ hc₁
  have hp2 := hy_pow_pos c₂ β₂ hβ₂ hc₂
  have hp3 := hy_pow_pos c₃ γ₂ hγ₂ hc₃
  have hprod_pos : 0 < α₂ ^ c₁ * β₂ ^ c₂ * γ₂ ^ c₃ := by positivity
  refine (div_le_one hprod_pos).mp ?_
  calc
    (α₁ ^ c₁ * β₁ ^ c₂ * γ₁ ^ c₃) / (α₂ ^ c₁ * β₂ ^ c₂ * γ₂ ^ c₃)
      = (α₁ ^ c₁ / α₂ ^ c₁) * (β₁ ^ c₂ / β₂ ^ c₂) * (γ₁ ^ c₃ / γ₂ ^ c₃) := by ring
    _ ≤ 1 := hexp_le

/-- Global likelihood maximality over $(\alpha, \beta, \gamma)$: for fixed
$(p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$ and horizon $n \ge 1$, replacing
$(\alpha, \beta, \gamma)$ by the empirical scenario frequencies
$(\hat{\alpha}^{\mathrm{MLE}}, \hat{\beta}^{\mathrm{MLE}}, \hat{\gamma}^{\mathrm{MLE}})$
never decreases `hrnLikelihood`. -/
theorem hrnLikelihood_le_mle {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {n : ℕ} (hn : 1 ≤ n)
    (θ θ' : HRNParams) (hα : θ'.alpha = mleAlpha ω n) (hβ : θ'.beta = mleBeta ω n)
    (hp : θ'.p = θ.p) (hdin : θ'.deltaIn = θ.deltaIn) (hdout : θ'.deltaOut = θ.deltaOut) :
    hrnLikelihood θ ω n ≤ hrnLikelihood θ' ω n := by
  have hγ : θ'.gamma = mleGamma ω n := by
    linarith [θ'.sum_scenarios, mleAlpha_add_mleBeta_add_mleGamma ω hn, hα, hβ]
  let attachFactor : ℕ → ℝ := fun k =>
    if stepScenario (ω k) (ω (k + 1)) = 1 then
      inAttachProb θ (ω k) (addedEdge (ω (k + 1))).2
    else if stepScenario (ω k) (ω (k + 1)) = 2 then
      outAttachProb θ (ω k) (addedEdge (ω (k + 1))).1 *
        inAttachProb θ (ω k) (addedEdge (ω (k + 1))).2
    else if stepScenario (ω k) (ω (k + 1)) = 3 then
      outAttachProb θ (ω k) (addedEdge (ω (k + 1))).1
    else 0
  have hattach_nonneg : 0 ≤ ∏ k ∈ Finset.range n, attachFactor k := by
    refine Finset.prod_nonneg fun k _ => ?_
    dsimp only [attachFactor]; split_ifs
    · exact inAttachProb_nonneg θ (ω k) _
    · exact mul_nonneg (outAttachProb_nonneg θ (ω k) _) (inAttachProb_nonneg θ (ω k) _)
    · exact outAttachProb_nonneg θ (ω k) _
    · exact le_rfl
  let c₁ : ℕ := ((Finset.range n).filter (fun k => stepScenario (ω k) (ω (k + 1)) = 1)).card
  let c₂ : ℕ := ((Finset.range n).filter (fun k => stepScenario (ω k) (ω (k + 1)) = 2)).card
  let c₃ : ℕ := ((Finset.range n).filter (fun k => stepScenario (ω k) (ω (k + 1)) = 3)).card
  have hfactor : ∀ θ₁ : HRNParams, θ₁.p = θ.p → θ₁.deltaIn = θ.deltaIn →
      θ₁.deltaOut = θ.deltaOut → hrnLikelihood θ₁ ω n =
        (θ₁.alpha ^ c₁ * θ₁.beta ^ c₂ * θ₁.gamma ^ c₃) *
          ∏ k ∈ Finset.range n, attachFactor k := by
    intro θ₁ hp₁ hdin₁ hdout₁
    have hin : ∀ s i, inAttachProb θ₁ s i = inAttachProb θ s i := fun s i => by
      simp [inAttachProb_eq, hp₁, hdin₁]
    have hout : ∀ s j, outAttachProb θ₁ s j = outAttachProb θ s j := fun s j => by
      simp [outAttachProb_eq, hp₁, hdout₁]
    have hpow : ∀ (j : ℕ) (x : ℝ),
        x ^ ((Finset.range n).filter (fun k => stepScenario (ω k) (ω (k + 1)) = j)).card =
          ∏ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = j then x else 1 := fun j x => by
      rw [← Finset.prod_filter, Finset.prod_const]
    rw [hrnLikelihood_def, hpow 1 θ₁.alpha, hpow 2 θ₁.beta, hpow 3 θ₁.gamma,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨c, hc⟩ := hω.step k
    rw [hc, stepLikelihood_def]; dsimp only [attachFactor]; rw [hc]
    cases c with
    | sc1 i => simp [hin]
    | sc2 j i => simp [hin, hout]
    | sc3 j => simp [hout]
  have hcard_cast : ∀ j : ℕ,
      (((Finset.range n).filter (fun k => stepScenario (ω k) (ω (k + 1)) = j)).card : ℝ) =
        ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0 := by
    intro j; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc₁ : (c₁ : ℝ) = (n : ℝ) * θ'.alpha := by
    dsimp only [c₁]; rw [hcard_cast, hα, mleAlpha_def]; field_simp [hn_ne]
  have hc₂ : (c₂ : ℝ) = (n : ℝ) * θ'.beta := by
    dsimp only [c₂]; rw [hcard_cast, hβ, mleBeta_def]; field_simp [hn_ne]
  have hc₃ : (c₃ : ℝ) = (n : ℝ) * θ'.gamma := by
    dsimp only [c₃]; rw [hcard_cast, hγ, mleGamma_def]; field_simp [hn_ne]
  rw [hfactor θ rfl rfl rfl, hfactor θ' hp hdin hdout]
  exact mul_le_mul_of_nonneg_right
    (pow_mul_le_of_freq n hn c₁ c₂ c₃ θ.alpha θ.beta θ.gamma θ'.alpha θ'.beta θ'.gamma
      θ.alpha_nonneg θ.beta_nonneg θ.gamma_nonneg θ.sum_scenarios θ'.sum_scenarios hc₁ hc₂ hc₃)
    hattach_nonneg

/-- Global likelihood maximality instantiated on `mleParams θ ω hn`: for any trajectory `ω`,
horizon `n ≥ 1`, and fixed $(p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$, `mleParams θ ω hn`
achieves likelihood at least `hrnLikelihood θ ω n`. -/
theorem hrnLikelihood_le_mleParams {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {n : ℕ} (hn : 1 ≤ n)
    (θ : HRNParams) :
    hrnLikelihood θ ω n ≤ hrnLikelihood (mleParams θ ω hn) ω n :=
  hrnLikelihood_le_mle hω hn θ (mleParams θ ω hn)
    (mleParams_alpha θ ω hn) (mleParams_beta θ ω hn)
    (mleParams_p θ ω hn) (mleParams_deltaIn θ ω hn) (mleParams_deltaOut θ ω hn)

private def stepChoiceEquiv (s : HRNState) :
    StepChoice s ≃ (↥s.vertexSet ⊕ (↥s.vertexSet × ↥s.vertexSet) ⊕ ↥s.vertexSet) where
  toFun
    | .sc1 i => Sum.inl i
    | .sc2 j i => Sum.inr (Sum.inl (j, i))
    | .sc3 j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .sc1 i
    | Sum.inr (Sum.inl (j, i)) => .sc2 j i
    | Sum.inr (Sum.inr j) => .sc3 j
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with i | ⟨j, i⟩ | j <;> rfl

private theorem measurable_stepScenario_eval (k : ℕ) :
    Measurable (fun ω : ℕ → HRNState => stepScenario (ω k) (ω (k + 1))) :=
  ((measurable_of_countable (fun p : HRNState × HRNState => stepScenario p.1 p.2)).comp
    ((measurable_pi_apply (X := fun _ : ℕ => HRNState) k).prodMk
      (measurable_pi_apply (X := fun _ : ℕ => HRNState) (k + 1))) :
    Measurable (fun ω : ℕ → HRNState => stepScenario (ω k) (ω (k + 1))))

private theorem measurable_piLE_stepScenario_ind (j : ℕ) {k n : ℕ} (hkn : k + 1 ≤ n) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n]
      (fun ω : ℕ → HRNState =>
        if stepScenario (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  have hm1 : Measurable[ℱ n] (fun ω : ℕ → HRNState => ω (k + 1)) :=
    (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) (k + 1)).mono
      (ℱ.mono hkn) le_rfl
  have hm2 : Measurable[ℱ n] (fun ω : ℕ → HRNState => ω k) :=
    (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) k).mono
      (ℱ.mono ((Nat.le_succ k).trans hkn)) le_rfl
  exact ((measurable_of_countable
    (fun p : HRNState × HRNState => if stepScenario p.1 p.2 = j then (1 : ℝ) else 0)).comp
    (hm2.prodMk hm1) :
    Measurable[ℱ n] (fun ω : ℕ → HRNState =>
      if stepScenario (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0))

private theorem sum_stepWeight_scenario_ind (θ : HRNParams) (s : HRNState) (j : ℕ) :
    ∑ c : StepChoice s, (stepWeight θ s c : ℝ) *
      (if stepScenario s (applyStep s c) = j then (1 : ℝ) else 0) =
      if j = 1 then θ.alpha else if j = 2 then θ.beta else if j = 3 then θ.gamma else 0 := by
  rw [Fintype.sum_equiv (stepChoiceEquiv s) _
    (fun x => (stepWeight θ s ((stepChoiceEquiv s).symm x) : ℝ) *
      (if stepScenario s (applyStep s ((stepChoiceEquiv s).symm x)) = j then 1 else 0))
    (fun c => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i : ↥s.vertexSet, (stepWeight θ s (.sc1 i) : ℝ) *
      (if stepScenario s (applyStep s (.sc1 i)) = j then 1 else 0)) +
    ((∑ j' : ↥s.vertexSet, ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc2 j' i) : ℝ) *
      (if stepScenario s (applyStep s (.sc2 j' i)) = j then 1 else 0)) +
     (∑ j' : ↥s.vertexSet, (stepWeight θ s (.sc3 j') : ℝ) *
      (if stepScenario s (applyStep s (.sc3 j')) = j then 1 else 0))) = _
  simp only [stepScenario_applyStep_sc1, stepScenario_applyStep_sc2,
    stepScenario_applyStep_sc3, coe_stepWeight_sc1, coe_stepWeight_sc2, coe_stepWeight_sc3]
  rcases eq_or_ne j 1 with rfl | hj1
  · simp only [ite_true, mul_one, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega,
      ite_false, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.mul_sum, Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb,
      mul_one]
  · rcases eq_or_ne j 2 with rfl | hj2
    · norm_num
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_attach s.vertexSet (inAttachProb θ s), sum_inAttachProb]
      simp_rw [mul_one]
      rw [Finset.sum_attach s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
    · rcases eq_or_ne j 3 with rfl | hj3
      · norm_num
        rw [← Finset.mul_sum, Finset.sum_attach s.vertexSet (outAttachProb θ s),
          sum_outAttachProb, mul_one]
      · simp only [hj1.symm, hj2.symm, hj3.symm, hj1, hj2, hj3,
          ite_false, mul_zero, Finset.sum_const_zero, add_zero]

private theorem ae_tendsto_scenario_freq (θ : HRNParams) (j : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ =>
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
          if stepScenario (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0)
        atTop (nhds (if j = 1 then θ.alpha else
          if j = 2 then θ.beta else if j = 3 then θ.gamma else 0)) := by
  let q : ℝ := if j = 1 then θ.alpha else if j = 2 then θ.beta else if j = 3 then θ.gamma else 0
  let X : ℕ → (ℕ → HRNState) → ℝ := fun k ω =>
    (if stepScenario (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0) - q
  let S : ℕ → (ℕ → HRNState) → ℝ := fun n ω => ∑ k ∈ Finset.range n, X k ω
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  have hX_meas : ∀ k, Measurable (X k) := fun k =>
    ((measurable_of_countable (fun s : ℕ => if s = j then (1 : ℝ) else 0)).comp
      (measurable_stepScenario_eval k)).sub measurable_const
  have hX_abs : ∀ k ω, |X k ω| ≤ 1 := by
    intro k ω; dsimp only [X, q]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [θ.alpha_nonneg, θ.alpha_le_one, θ.beta_nonneg, θ.beta_le_one,
        θ.gamma_nonneg, θ.gamma_le_one]
  have hS_meas_piLE : ∀ n, Measurable[ℱ n] (S n) := by
    intro n; induction n with
    | zero =>
      have : S 0 = fun _ => 0 := by funext ω; simp [S]
      rw [this]; exact measurable_const
    | succ n ih =>
      have hrew : S (n + 1) = fun ω => S n ω + X n ω := by
        funext ω; simp [S, Finset.sum_range_succ]
      rw [hrew]
      exact (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).add
        ((measurable_piLE_stepScenario_ind j le_rfl).sub measurable_const)
  have hS_meas : ∀ n, Measurable (S n) := fun n => (hS_meas_piLE n).mono (ℱ.le n) le_rfl
  have hS_abs : ∀ n ω, |S n ω| ≤ n := by
    intro n ω; dsimp only [S]
    calc
      |∑ k ∈ Finset.range n, X k ω| ≤ ∑ k ∈ Finset.range n, |X k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hX_abs k ω
      _ = n := by simp
  have hX_int : ∀ k, Integrable (X k) (hrnPathLaw θ) := fun k =>
    (integrable_const (1 : ℝ)).mono' (hX_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hX_abs k ω)
  have hce_X : ∀ n, (hrnPathLaw θ)[X n | ℱ n] =ᵐ[hrnPathLaw θ] 0 := by
    intro n
    let g : HRNState → HRNState → ℝ := fun s s' => if stepScenario s s' = j then 1 else 0
    have hce := condExp_piLE_step θ n g ⟨1, fun s s' => by dsimp only [g]; split_ifs <;> norm_num⟩
    have hind_int : Integrable (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) (hrnPathLaw θ) :=
      (integrable_const (1 : ℝ)).mono'
        ((measurable_of_countable (fun s : ℕ => if s = j then (1 : ℝ) else 0)).comp
          (measurable_stepScenario_eval n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by dsimp only [g]; split_ifs <;> simp)
    have hsub := condExp_sub hind_int (integrable_const q) (ℱ n)
    have hconst : (hrnPathLaw θ)[fun _ : ℕ → HRNState => q | ℱ n] = fun _ => q :=
      condExp_const (ℱ.le n) q
    have hfun : X n = (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) - fun _ => q := rfl
    filter_upwards [hce, hsub] with ω h1 h2
    rw [hfun, h2, Pi.sub_apply, h1, hconst, sum_stepWeight_scenario_ind θ (ω n) j]
    dsimp only [q, Pi.zero_apply]; ring
  have hS2_int : ∀ n, Integrable (fun ω => S n ω ^ 2) (hrnPathLaw θ) := fun n =>
    (integrable_const ((n : ℝ) ^ 2)).mono' ((hS_meas n).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_abs n ω) 2)
  have hS2_le : ∀ n, ∫ ω, S n ω ^ 2 ∂(hrnPathLaw θ) ≤ n := by
    intro n; induction n with
    | zero =>
      have : (fun ω => S 0 ω ^ 2) = fun _ => (0 : ℝ) := by funext ω; simp [S]
      simp [this]
    | succ n ih =>
      have hX2_int : Integrable (fun ω => X n ω ^ 2) (hrnPathLaw θ) :=
        (integrable_const (1 : ℝ)).mono' ((hX_meas n).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hX_abs n ω) 2)
      have hSX_int : Integrable (fun ω => S n ω * X n ω) (hrnPathLaw θ) :=
        (integrable_const (n : ℝ)).mono' ((hS_meas n).mul (hX_meas n)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hS_abs n ω) (hX_abs n ω) (abs_nonneg _) (Nat.cast_nonneg n)).trans_eq
              (mul_one _))
      have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n)
        (hS_meas_piLE n).stronglyMeasurable (hX_int n) (n : ℝ)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hS_abs n ω)
      have horth : ∫ ω, S n ω * X n ω ∂(hrnPathLaw θ) = 0 := by
        rw [← integral_condExp (ℱ.le n)]
        have hae : (hrnPathLaw θ)[S n * X n | ℱ n] =ᵐ[hrnPathLaw θ] 0 := by
          filter_upwards [hpull, hce_X n] with ω h1 h2; simp [h1, h2]
        change ∫ ω, (hrnPathLaw θ)[S n * X n | ℱ n] ω ∂(hrnPathLaw θ) = 0
        rw [integral_congr_ae hae]; simp
      have hX2_le : ∫ ω, X n ω ^ 2 ∂(hrnPathLaw θ) ≤ 1 := by
        calc
          ∫ ω, X n ω ^ 2 ∂(hrnPathLaw θ) ≤ ∫ _ : ℕ → HRNState, (1 : ℝ) ∂(hrnPathLaw θ) :=
            integral_mono hX2_int (integrable_const 1) fun ω => by
              rw [← sq_abs]
              simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hX_abs n ω) 2
          _ = 1 := by simp
      have h12 : Integrable (fun ω => S n ω ^ 2 + 2 * (S n ω * X n ω)) (hrnPathLaw θ) :=
        (hS2_int n).add (hSX_int.const_mul 2)
      have hpt : ∀ ω, S (n + 1) ω ^ 2 = (S n ω ^ 2 + 2 * (S n ω * X n ω)) + X n ω ^ 2 := by
        intro ω
        have : S (n + 1) ω = S n ω + X n ω := by simp [S, Finset.sum_range_succ]
        rw [this]; ring
      simp_rw [hpt]
      rw [integral_add h12 hX2_int, integral_add (hS2_int n) (hSX_int.const_mul 2),
        integral_const_mul, horth]
      push_cast; linarith
  have hsubseq : ∀ k : ℕ, ∀ᵐ ω ∂(hrnPathLaw θ),
      ∀ᶠ m : ℕ in atTop, |S (m ^ 2) ω| / ((m ^ 2 : ℕ) : ℝ) < 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let B : ℕ → Set (ℕ → HRNState) := fun m => {ω | ε ≤ |S (m ^ 2) ω| / ((m ^ 2 : ℕ) : ℝ)}
    have hsum_real : Summable (fun m : ℕ => (1 / ε ^ 2) * ((m : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (1 / ε ^ 2)
    have hsum_meas : (∑' m : ℕ, (hrnPathLaw θ) (B m)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hsum_real.tsum_ofReal_ne_top (tsum_le_tsum fun m => ?_)
      rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hemp : B 0 = ∅ := by
          ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_zero,
            div_zero]; linarith
        simp [hemp]
      · have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by push_cast; positivity
        have hsub : B m ⊆ {ω | (ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2 ≤ S (m ^ 2) ω ^ 2} := by
          intro ω hω; simp only [B, Set.mem_ofPred_eq] at hω ⊢
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity)
            ((le_div_iff₀ hm2_pos).mp hω) 2
        have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
          (hS2_int (m ^ 2)) ((ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2)
        have hprob : (ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2 * (hrnPathLaw θ).real (B m) ≤
            ((m ^ 2 : ℕ) : ℝ) :=
          ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans hmark).trans
            (hS2_le (m ^ 2))
        calc
          (hrnPathLaw θ).real (B m)
            ≤ ((m ^ 2 : ℕ) : ℝ) / (ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2 :=
              (le_div_iff₀' (by positivity)).mpr hprob
          _ = (1 / ε ^ 2) * ((m : ℝ) ^ 2)⁻¹ := by push_cast; field_simp [hε.ne', hm_r.ne']
    filter_upwards [ae_eventually_notMem hsum_meas] with ω hω
    filter_upwards [hω] with m hm
    simpa only [B, Set.mem_ofPred_eq, not_le] using hm
  filter_upwards [ae_all_iff.mpr hsubseq] with ω hω
  have hS_zero : Tendsto (fun n : ℕ => S n ω / (n : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (6 / δ)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1k : 1 / ((k : ℝ) + 1) < δ / 6 := by
      rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 6)]
      have := (div_lt_iff₀ hδ).mp hk; nlinarith
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hω k)
    refine ⟨(max M₀ (k + 1)) ^ 2, fun n hn => ?_⟩
    let m : ℕ := Nat.sqrt n
    have hm_ge : max M₀ (k + 1) ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have hm_pos : 1 ≤ m := by omega
    have hm2_le : m ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm_pos.trans (by nlinarith))
    have hm2_r : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by push_cast; positivity
    have hdiff_nat : n - m ^ 2 ≤ 2 * m := by ring_nf at hn_lt; omega
    have hdiff_S : |S n ω - S (m ^ 2) ω| ≤ 2 * (m : ℝ) := by
      have hico : S n ω - S (m ^ 2) ω = ∑ i ∈ Finset.Ico (m ^ 2) n, X i ω := by
        dsimp only [S]; linarith [Finset.sum_range_add_sum_Ico (fun i => X i ω) hm2_le]
      rw [hico]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hX_abs i ω).trans
        (by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast hdiff_nat))
    have hgap : |S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)| ≤ 4 / (m : ℝ) := by
      have hid : S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ) =
          (S n ω - S (m ^ 2) ω) / (n : ℝ) -
            S (m ^ 2) ω * (((n - m ^ 2 : ℕ) : ℝ) / ((n : ℝ) * ((m ^ 2 : ℕ) : ℝ))) := by
        rw [Nat.cast_sub hm2_le]; field_simp [hn_r.ne', hm2_r.ne']; ring
      have hm2_le_n : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm2_le
      have h1 : |(S n ω - S (m ^ 2) ω) / (n : ℝ)| ≤ 2 / (m : ℝ) := by
        rw [abs_div, abs_of_pos hn_r, div_le_div_iff₀ hn_r (by positivity : (0 : ℝ) < (m : ℝ))]
        nlinarith
      have h2 : |S (m ^ 2) ω * (((n - m ^ 2 : ℕ) : ℝ) / ((n : ℝ) * ((m ^ 2 : ℕ) : ℝ)))| ≤
          2 / (m : ℝ) := by
        rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n - m ^ 2)),
          abs_of_pos (mul_pos hn_r hm2_r)]
        have hdn : ((n - m ^ 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hdiff_nat
        have hmul1 := mul_le_mul (hS_abs (m ^ 2) ω)
          (div_le_div_of_nonneg_right hdn (mul_pos hn_r hm2_r).le)
          (by positivity) (Nat.cast_nonneg _)
        have hsimp : ((m ^ 2 : ℕ) : ℝ) * ((2 * (m : ℝ)) / ((n : ℝ) * ((m ^ 2 : ℕ) : ℝ))) =
            2 * (m : ℝ) / (n : ℝ) := by field_simp [hn_r.ne', hm2_r.ne']
        have h2n : 2 * (m : ℝ) / (n : ℝ) ≤ 2 / (m : ℝ) := by
          rw [div_le_div_iff₀ hn_r (by positivity : (0 : ℝ) < (m : ℝ))]; nlinarith
        linarith
      rw [hid]; exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have h4m : 4 / (m : ℝ) ≤ 4 / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hk_pos
        (by exact_mod_cast (le_max_right _ _).trans hm_ge)
    have hm_sub := hM₀ m ((le_max_left _ _).trans hm_ge)
    rw [Real.dist_eq, sub_zero]
    have htri : |S n ω / (n : ℝ)| ≤
        |S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)| +
          |S (m ^ 2) ω| / ((m ^ 2 : ℕ) : ℝ) := by
      calc
        |S n ω / (n : ℝ)|
          = |(S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)) +
              S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)| := by ring_nf
        _ ≤ |S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)| +
              |S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)| := abs_add_le _ _
        _ = _ := by rw [abs_div, abs_of_pos hm2_r]
    linarith [show 4 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 5 * (1 / ((k : ℝ) + 1)) by ring]
  have hshift := hS_zero.add_const q; rw [zero_add] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [S, X]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne]; ring

/-- Strong consistency of $\hat{\alpha}^{\mathrm{MLE}}$: $\hat{\alpha}^{\mathrm{MLE}} \to \alpha$
almost surely under `hrnPathLaw θ`. -/
theorem mleAlpha_tendsto_ae (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ), Tendsto (mleAlpha ω) atTop (nhds θ.alpha) := by
  filter_upwards [ae_tendsto_scenario_freq θ 1] with ω hω
  exact hω.congr (fun n => (mleAlpha_def ω n).symm)

/-- Strong consistency of $\hat{\beta}^{\mathrm{MLE}}$: $\hat{\beta}^{\mathrm{MLE}} \to \beta$
almost surely under `hrnPathLaw θ`. -/
theorem mleBeta_tendsto_ae (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ), Tendsto (mleBeta ω) atTop (nhds θ.beta) := by
  filter_upwards [ae_tendsto_scenario_freq θ 2] with ω hω
  exact hω.congr (fun n => (mleBeta_def ω n).symm)

/-- Strong consistency of $\hat{\gamma}^{\mathrm{MLE}}$: $\hat{\gamma}^{\mathrm{MLE}} \to \gamma$
almost surely under `hrnPathLaw θ`. -/
theorem mleGamma_tendsto_ae (θ : HRNParams) :
    ∀ᵐ ω ∂(hrnPathLaw θ), Tendsto (mleGamma ω) atTop (nhds θ.gamma) := by
  filter_upwards [ae_tendsto_scenario_freq θ 3] with ω hω
  exact hω.congr (fun n => (mleGamma_def ω n).symm)

end
end arxiv_2101_04611
end Papers
