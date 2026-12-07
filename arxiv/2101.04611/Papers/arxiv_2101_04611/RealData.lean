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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.Estimation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Five-Scenario Real-Data HRN Model and Parameter Estimation

This module formalizes Section 6 (five-scenario real-data HRN extension, exact likelihood and
log-likelihood, closed-form scenario MLEs, strong consistency, score functions, and empirical
estimates for the Dutch Wikipedia talk and Facebook wall post networks) of Wang and Zhang
(`arXiv:2101.04611v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».HRNParams5`, `Papers.«arxiv-2101.04611».wikiParams5`,
  `Papers.«arxiv-2101.04611».wikiPAParams5`, `Papers.«arxiv-2101.04611».fbParams5`,
  `Papers.«arxiv-2101.04611».HRNParams5.ofHRNParams`,
  `Papers.«arxiv-2101.04611».HRNParams5.toAttachParams`:
  five-scenario parameter space $(\alpha, \beta, \gamma, \xi, \eta, p, \delta_{\mathrm{in}},
  \delta_{\mathrm{out}})$ and empirical estimates from Dutch Wikipedia talk (hybrid and pure-PA)
  and Facebook wall post networks.
* `Papers.«arxiv-2101.04611».StepChoice5`, `Papers.«arxiv-2101.04611».applyStep5`,
  `Papers.«arxiv-2101.04611».stepScenario5`, `Papers.«arxiv-2101.04611».stepWeight5`,
  `Papers.«arxiv-2101.04611».hrnStepPMF5`, `Papers.«arxiv-2101.04611».hrnKernel5`,
  `Papers.«arxiv-2101.04611».hrnPathLaw5`, `Papers.«arxiv-2101.04611».IsHRNTraj5`,
  `Papers.«arxiv-2101.04611».ae_isHRNTraj5`, `Papers.«arxiv-2101.04611».condExp_piLE_step5`:
  five-scenario one-step transition mechanism incorporating new nodes with self-loops ($J_n = 4$)
  and isolated two-node directed edges ($J_n = 5$), homogeneous Markov kernel, and path measure.
* `Papers.«arxiv-2101.04611».stepLikelihood5`, `Papers.«arxiv-2101.04611».hrnLikelihood5`,
  `Papers.«arxiv-2101.04611».hrnLikelihood5_eq_path_prob`,
  `Papers.«arxiv-2101.04611».hrnLogLikelihood5`,
  `Papers.«arxiv-2101.04611».exp_hrnLogLikelihood5_eq_hrnLikelihood5`:
  exact five-scenario path likelihood, cylinder probability identity, log-likelihood, and
  exponential recovery identity.
* `Papers.«arxiv-2101.04611».mleAlpha5`, `Papers.«arxiv-2101.04611».mleBeta5`,
  `Papers.«arxiv-2101.04611».mleGamma5`, `Papers.«arxiv-2101.04611».mleXi`,
  `Papers.«arxiv-2101.04611».mleEta`, `Papers.«arxiv-2101.04611».mleAlpha5_nonneg`,
  `Papers.«arxiv-2101.04611».mleBeta5_nonneg`, `Papers.«arxiv-2101.04611».mleGamma5_nonneg`,
  `Papers.«arxiv-2101.04611».mleXi_nonneg`, `Papers.«arxiv-2101.04611».mleEta_nonneg`,
  `Papers.«arxiv-2101.04611».mleParams5`, `Papers.«arxiv-2101.04611».hrnLikelihood5_le_mle`,
  `Papers.«arxiv-2101.04611».hrnLikelihood5_le_mleParams5`,
  `Papers.«arxiv-2101.04611».mleAlpha5_tendsto_ae`,
  `Papers.«arxiv-2101.04611».mleBeta5_tendsto_ae`,
  `Papers.«arxiv-2101.04611».mleGamma5_tendsto_ae`,
  `Papers.«arxiv-2101.04611».mleXi_tendsto_ae`,
  `Papers.«arxiv-2101.04611».mleEta_tendsto_ae`:
  closed-form scenario MLEs, instantiated MLE parameter tuple `mleParams5`, global likelihood
  maximality over $(\alpha, \beta, \gamma, \xi, \eta)$, and almost-sure strong consistency.
* `Papers.«arxiv-2101.04611».scoreDeltaIn5`, `Papers.«arxiv-2101.04611».scoreDeltaOut5`,
  `Papers.«arxiv-2101.04611».scoreP5`,
  `Papers.«arxiv-2101.04611».hasDerivAt_hrnLogLikelihood5_deltaIn`,
  `Papers.«arxiv-2101.04611».hasDerivAt_hrnLogLikelihood5_deltaOut`,
  `Papers.«arxiv-2101.04611».hasDerivWithinAt_hrnLogLikelihood5_p`,
  `Papers.«arxiv-2101.04611».hasDerivAt_hrnLogLikelihood5_p`,
  `Papers.«arxiv-2101.04611».score_p_delta_invariant_under_scenarios45`:
  exact five-scenario score functions, derivatives with respect to $\delta_{\mathrm{in}}$,
  $\delta_{\mathrm{out}}$, and $p$, and exact invariance under Scenarios 4 and 5.

## Source correspondence

* Section 6 (`\label{Sec:RDA}`, five-scenario real-data extension, lines 1149–1183), Section 6.1
  (`\label{Sec:wiki}`, Dutch Wikipedia talk network hybrid and pure-PA estimates, lines 1184–1240),
  and Section 6.2 (`\label{Sec:fb}`, Facebook wall posts estimates, lines 1286–1304) in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Five-Scenario Real-Data HRN Extension -/

/-- Parameter configuration $(\alpha, \beta, \gamma, \xi, \eta, p, \delta_{\mathrm{in}},
\delta_{\mathrm{out}})$ for the five-scenario real-data HRN model. -/
structure HRNParams5 where
  /-- Scenario 1 probability $\alpha \ge 0$. -/
  alpha : ℝ
  /-- Scenario 2 probability $\beta \ge 0$. -/
  beta : ℝ
  /-- Scenario 3 probability $\gamma \ge 0$. -/
  gamma : ℝ
  /-- Scenario 4 probability $\xi \ge 0$ (new node with a self-loop). -/
  xi : ℝ
  /-- Scenario 5 probability $\eta \ge 0$ (two new nodes connected by a directed edge). -/
  eta : ℝ
  /-- Preferential-attachment mixture weight $p \in [0, 1]$. -/
  p : ℝ
  /-- In-degree preferential-attachment offset $\delta_{\mathrm{in}} > 0$. -/
  deltaIn : ℝ
  /-- Out-degree preferential-attachment offset $\delta_{\mathrm{out}} > 0$. -/
  deltaOut : ℝ
  alpha_nonneg : 0 ≤ alpha
  beta_nonneg : 0 ≤ beta
  gamma_nonneg : 0 ≤ gamma
  xi_nonneg : 0 ≤ xi
  eta_nonneg : 0 ≤ eta
  sum_scenarios : alpha + beta + gamma + xi + eta = 1
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  deltaIn_pos : 0 < deltaIn
  deltaOut_pos : 0 < deltaOut

/-- Dutch Wikipedia talk network parameter estimates $\widehat{\bm{\theta}}_{\mathrm{WK}} =
(0.014, 0.745, 0.227, 0.006, 0.008, 0.999, 0.186, 0.149)$ from Section 6.1. -/
def wikiParams5 : HRNParams5 where
  alpha := 14 / 1000; beta := 745 / 1000; gamma := 227 / 1000
  xi := 6 / 1000; eta := 8 / 1000; p := 999 / 1000
  deltaIn := 186 / 1000; deltaOut := 149 / 1000
  alpha_nonneg := (by norm_num); beta_nonneg := (by norm_num); gamma_nonneg := (by norm_num)
  xi_nonneg := (by norm_num); eta_nonneg := (by norm_num); sum_scenarios := (by norm_num)
  p_nonneg := (by norm_num); p_le_one := (by norm_num)
  deltaIn_pos := (by norm_num); deltaOut_pos := (by norm_num)

/-- Pure preferential-attachment ($p = 1$) Dutch Wikipedia talk network parameter estimates
$\widehat{\bm{\theta}}_{\mathrm{WK}}^{\mathrm{(PA)}} =
(0.012, 0.784, 0.189, 0.006, 0.009, 1, 0.156, 0.152)$ from Section 6.1. -/
def wikiPAParams5 : HRNParams5 where
  alpha := 12 / 1000; beta := 784 / 1000; gamma := 189 / 1000
  xi := 6 / 1000; eta := 9 / 1000; p := 1
  deltaIn := 156 / 1000; deltaOut := 152 / 1000
  alpha_nonneg := (by norm_num); beta_nonneg := (by norm_num); gamma_nonneg := (by norm_num)
  xi_nonneg := (by norm_num); eta_nonneg := (by norm_num); sum_scenarios := (by norm_num)
  p_nonneg := (by norm_num); p_le_one := (by norm_num)
  deltaIn_pos := (by norm_num); deltaOut_pos := (by norm_num)

/-- Facebook wall post network parameter estimates $\widehat{\bm{\theta}}_{\mathrm{FB}} =
(0.071, 0.714, 0.114, 0.077, 0.024, 0.830, 0.172, 0.007)$ from Section 6.2. -/
def fbParams5 : HRNParams5 where
  alpha := 71 / 1000; beta := 714 / 1000; gamma := 114 / 1000
  xi := 77 / 1000; eta := 24 / 1000; p := 830 / 1000
  deltaIn := 172 / 1000; deltaOut := 7 / 1000
  alpha_nonneg := (by norm_num); beta_nonneg := (by norm_num); gamma_nonneg := (by norm_num)
  xi_nonneg := (by norm_num); eta_nonneg := (by norm_num); sum_scenarios := (by norm_num)
  p_nonneg := (by norm_num); p_le_one := (by norm_num)
  deltaIn_pos := (by norm_num); deltaOut_pos := (by norm_num)

instance instInhabitedHRNParams5 : Inhabited HRNParams5 := ⟨wikiParams5⟩

/-- Embedding of three-scenario `HRNParams` into five-scenario `HRNParams5` with
$\xi = \eta = 0$. -/
def HRNParams5.ofHRNParams (θ : HRNParams) : HRNParams5 where
  alpha := θ.alpha; beta := θ.beta; gamma := θ.gamma; xi := 0; eta := 0
  p := θ.p; deltaIn := θ.deltaIn; deltaOut := θ.deltaOut
  alpha_nonneg := θ.alpha_nonneg; beta_nonneg := θ.beta_nonneg; gamma_nonneg := θ.gamma_nonneg
  xi_nonneg := le_rfl; eta_nonneg := le_rfl; sum_scenarios := by linarith [θ.sum_scenarios]
  p_nonneg := θ.p_nonneg; p_le_one := θ.p_le_one
  deltaIn_pos := θ.deltaIn_pos; deltaOut_pos := θ.deltaOut_pos

/-- Auxiliary `HRNParams` carrying the attachment parameters $(p, \delta_{\mathrm{in}},
\delta_{\mathrm{out}})$ of `θ : HRNParams5`. -/
def HRNParams5.toAttachParams (θ : HRNParams5) : HRNParams where
  alpha := 1; beta := 0; gamma := 0
  p := θ.p; deltaIn := θ.deltaIn; deltaOut := θ.deltaOut
  alpha_nonneg := zero_le_one; beta_nonneg := le_rfl; gamma_nonneg := le_rfl
  sum_scenarios := by ring
  p_nonneg := θ.p_nonneg; p_le_one := θ.p_le_one
  deltaIn_pos := θ.deltaIn_pos; deltaOut_pos := θ.deltaOut_pos

/-- Discrete step choice in the five-scenario real-data HRN model:
* `sc1 i`, `sc2 j i`, `sc3 j`: the three standard HRN scenarios;
* `sc4`: adding a new vertex $|V| + 1$ with a self-loop $(|V| + 1, |V| + 1)$;
* `sc5`: adding two new vertices $|V| + 1, |V| + 2$ with directed edge $(|V| + 1, |V| + 2)$. -/
inductive StepChoice5 (s : HRNState) where
  | sc1 (i : ↥s.vertexSet)
  | sc2 (j i : ↥s.vertexSet)
  | sc3 (j : ↥s.vertexSet)
  | sc4
  | sc5

/-- Equivalence decomposing `StepChoice5 s` into finite vertex/pair/unit types. -/
def StepChoice5.equivSum (s : HRNState) :
    StepChoice5 s ≃
      (↥s.vertexSet ⊕ (↥s.vertexSet × ↥s.vertexSet) ⊕ ↥s.vertexSet ⊕ Unit ⊕ Unit) where
  toFun
    | .sc1 i => Sum.inl i
    | .sc2 j i => Sum.inr (Sum.inl (j, i))
    | .sc3 j => Sum.inr (Sum.inr (Sum.inl j))
    | .sc4 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .sc5 => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl i => .sc1 i
    | Sum.inr (Sum.inl (j, i)) => .sc2 j i
    | Sum.inr (Sum.inr (Sum.inl j)) => .sc3 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .sc4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .sc5
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with i | ⟨j, i⟩ | j | ⟨⟩ | ⟨⟩ <;> rfl

instance instDecidableEqStepChoice5 (s : HRNState) : DecidableEq (StepChoice5 s) :=
  fun a b => decidable_of_iff (StepChoice5.equivSum s a = StepChoice5.equivSum s b)
    ⟨fun h => (StepChoice5.equivSum s).injective h, congrArg (StepChoice5.equivSum s)⟩

instance instFintypeStepChoice5 (s : HRNState) : Fintype (StepChoice5 s) :=
  Fintype.ofEquiv _ (StepChoice5.equivSum s).symm

instance instMeasurableSpaceStepChoice5 (s : HRNState) : MeasurableSpace (StepChoice5 s) := ⊤

instance instMeasurableSingletonClassStepChoice5 (s : HRNState) :
    MeasurableSingletonClass (StepChoice5 s) :=
  ⟨fun _ => trivial⟩

private theorem sum_stepChoice5 (s : HRNState) {M : Type*} [AddCommMonoid M]
    (f : StepChoice5 s → M) :
    ∑ c : StepChoice5 s, f c =
      (∑ i : ↥s.vertexSet, f (.sc1 i)) +
      (∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, f (.sc2 j i)) +
      (∑ j : ↥s.vertexSet, f (.sc3 j)) +
      f .sc4 + f .sc5 := by
  rw [Fintype.sum_equiv (StepChoice5.equivSum s) f
    (fun x => f ((StepChoice5.equivSum s).symm x)) (fun c => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [StepChoice5.equivSum, Equiv.coe_fn_symm_mk, add_assoc]

/-- Updated vertex count after executing five-scenario step choice `c` from state `s`. -/
def stepVertexCount5 (s : HRNState) : StepChoice5 s → ℕ
  | .sc1 _ => s.vertexCount + 1
  | .sc2 _ _ => s.vertexCount
  | .sc3 _ => s.vertexCount + 1
  | .sc4 => s.vertexCount + 1
  | .sc5 => s.vertexCount + 2

/-- Directed edge appended when executing five-scenario step choice `c` from state `s`. -/
def stepEdge5 (s : HRNState) : StepChoice5 s → ℕ × ℕ
  | .sc1 i => (s.vertexCount + 1, i.1)
  | .sc2 j i => (j.1, i.1)
  | .sc3 j => (j.1, s.vertexCount + 1)
  | .sc4 => (s.vertexCount + 1, s.vertexCount + 1)
  | .sc5 => (s.vertexCount + 1, s.vertexCount + 2)

private theorem le_vertexCount_of_mem {s : HRNState} (i : ↥s.vertexSet) :
    i.1 ≤ s.vertexCount :=
  ((s.mem_vertexSet_iff i.1).mp i.2).2

private theorem stepEdge5_injective (s : HRNState) : Function.Injective (stepEdge5 s) := by
  intro c₁ c₂ h
  rcases c₁ with i₁ | ⟨j₁, i₁⟩ | j₁ | _ | _ <;> rcases c₂ with i₂ | ⟨j₂, i₂⟩ | j₂ | _ | _ <;>
    simp only [stepEdge5, Prod.mk.injEq, true_and, and_true] at h
  all_goals try obtain ⟨ha, hb⟩ := h
  all_goals first
    | exact congrArg StepChoice5.sc1 (Subtype.ext h)
    | exact congrArg₂ StepChoice5.sc2 (Subtype.ext ha) (Subtype.ext hb)
    | exact congrArg StepChoice5.sc3 (Subtype.ext h)
    | rfl
    | ((try have := le_vertexCount_of_mem i₁); (try have := le_vertexCount_of_mem j₁)
       (try have := le_vertexCount_of_mem i₂); (try have := le_vertexCount_of_mem j₂); omega)

/-- Deterministic state transition `applyStep5 s c` executing five-scenario choice `c` from `s`. -/
def applyStep5 (s : HRNState) (c : StepChoice5 s) : HRNState where
  vertexCount := stepVertexCount5 s c
  edges := s.edges ++ [stepEdge5 s c]
  vertexCount_pos := by cases c <;> dsimp [stepVertexCount5] <;> have := s.vertexCount_pos <;> omega
  edges_nonempty := by simp
  edges_mem := by
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨h1, h2⟩ := s.edges_mem e he
      simp only [Finset.mem_Icc] at h1 h2 ⊢
      cases c <;> dsimp [stepVertexCount5] <;> omega
    · rcases c with i | ⟨j, i⟩ | j | _ | _ <;>
        (try have := (s.mem_vertexSet_iff i.1).mp i.2) <;>
        (try have := (s.mem_vertexSet_iff j.1).mp j.2) <;>
        (simp only [stepEdge5, stepVertexCount5, Finset.mem_Icc]; omega)

@[simp]
theorem edges_applyStep5 (s : HRNState) (c : StepChoice5 s) :
    (applyStep5 s c).edges = s.edges ++ [stepEdge5 s c] := (rfl)

private theorem addedEdge_applyStep5_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    addedEdge (applyStep5 s (.sc1 i)) = (s.vertexCount + 1, i.1) := by
  rw [addedEdge_def]; simp [stepEdge5]

private theorem addedEdge_applyStep5_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    addedEdge (applyStep5 s (.sc2 j i)) = (j.1, i.1) := by
  rw [addedEdge_def]; simp [stepEdge5]

private theorem addedEdge_applyStep5_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    addedEdge (applyStep5 s (.sc3 j)) = (j.1, s.vertexCount + 1) := by
  rw [addedEdge_def]; simp [stepEdge5]

theorem applyStep5_injective (s : HRNState) : Function.Injective (applyStep5 s) := by
  intro c₁ c₂ h
  have he := congrArg HRNState.edges h
  simp only [edges_applyStep5, List.append_cancel_left_eq, List.singleton_inj] at he
  exact stepEdge5_injective s he

/-- Scenario index $J_n \in \{1, 2, 3, 4, 5\}$ inferred from the newly appended edge of a
five-scenario transition $s \to s'$. -/
def stepScenario5 (s s' : HRNState) : ℕ :=
  match s'.edges.getLast? with
  | some (u, v) =>
    if u ≤ s.vertexCount then
      if v ≤ s.vertexCount then 2 else 3
    else if v ≤ s.vertexCount then 1
    else if v = s.vertexCount + 1 then 4
    else 5
  | none => 0

@[simp]
theorem stepScenario5_applyStep5_sc1 (s : HRNState) (i : ↥s.vertexSet) :
    stepScenario5 s (applyStep5 s (.sc1 i)) = 1 := by
  have hi := le_vertexCount_of_mem i
  simp [stepScenario5, stepEdge5, hi]

@[simp]
theorem stepScenario5_applyStep5_sc2 (s : HRNState) (j i : ↥s.vertexSet) :
    stepScenario5 s (applyStep5 s (.sc2 j i)) = 2 := by
  have hj := le_vertexCount_of_mem j
  have hi := le_vertexCount_of_mem i
  simp [stepScenario5, stepEdge5, hj, hi]

@[simp]
theorem stepScenario5_applyStep5_sc3 (s : HRNState) (j : ↥s.vertexSet) :
    stepScenario5 s (applyStep5 s (.sc3 j)) = 3 := by
  have hj := le_vertexCount_of_mem j
  simp [stepScenario5, stepEdge5, hj]

@[simp]
theorem stepScenario5_applyStep5_sc4 (s : HRNState) :
    stepScenario5 s (applyStep5 s .sc4) = 4 := by
  simp [stepScenario5, stepEdge5]

@[simp]
theorem stepScenario5_applyStep5_sc5 (s : HRNState) :
    stepScenario5 s (applyStep5 s .sc5) = 5 := by
  simp [stepScenario5, stepEdge5]

/-- Nonnegative transition weight assigned to `c : StepChoice5 s` under `θ : HRNParams5`. -/
def stepWeight5 (θ : HRNParams5) (s : HRNState) : StepChoice5 s → ℝ≥0
  | .sc1 i => ⟨θ.alpha * inAttachProb θ.toAttachParams s i.1,
      mul_nonneg θ.alpha_nonneg (inAttachProb_nonneg θ.toAttachParams s i.1)⟩
  | .sc2 j i => ⟨θ.beta * outAttachProb θ.toAttachParams s j.1 *
      inAttachProb θ.toAttachParams s i.1,
      mul_nonneg (mul_nonneg θ.beta_nonneg (outAttachProb_nonneg θ.toAttachParams s j.1))
        (inAttachProb_nonneg θ.toAttachParams s i.1)⟩
  | .sc3 j => ⟨θ.gamma * outAttachProb θ.toAttachParams s j.1,
      mul_nonneg θ.gamma_nonneg (outAttachProb_nonneg θ.toAttachParams s j.1)⟩
  | .sc4 => ⟨θ.xi, θ.xi_nonneg⟩
  | .sc5 => ⟨θ.eta, θ.eta_nonneg⟩

@[simp]
theorem coe_stepWeight5_sc1 (θ : HRNParams5) (s : HRNState) (i : ↥s.vertexSet) :
    (stepWeight5 θ s (.sc1 i) : ℝ) = θ.alpha * inAttachProb θ.toAttachParams s i.1 := (rfl)

@[simp]
theorem coe_stepWeight5_sc2 (θ : HRNParams5) (s : HRNState) (j i : ↥s.vertexSet) :
    (stepWeight5 θ s (.sc2 j i) : ℝ) =
      θ.beta * outAttachProb θ.toAttachParams s j.1 * inAttachProb θ.toAttachParams s i.1 := (rfl)

@[simp]
theorem coe_stepWeight5_sc3 (θ : HRNParams5) (s : HRNState) (j : ↥s.vertexSet) :
    (stepWeight5 θ s (.sc3 j) : ℝ) = θ.gamma * outAttachProb θ.toAttachParams s j.1 := (rfl)

@[simp]
theorem coe_stepWeight5_sc4 (θ : HRNParams5) (s : HRNState) :
    (stepWeight5 θ s .sc4 : ℝ) = θ.xi := (rfl)

@[simp]
theorem coe_stepWeight5_sc5 (θ : HRNParams5) (s : HRNState) :
    (stepWeight5 θ s .sc5 : ℝ) = θ.eta := (rfl)

/-- The five-scenario transition weights over `StepChoice5 s` sum to `1`. -/
theorem sum_stepWeight5 (θ : HRNParams5) (s : HRNState) :
    ∑ c : StepChoice5 s, stepWeight5 θ s c = 1 := by
  have hin : ∑ i : ↥s.vertexSet, inAttachProb θ.toAttachParams s i.1 = 1 :=
    (Finset.sum_coe_sort s.vertexSet (inAttachProb θ.toAttachParams s)).trans (sum_inAttachProb _ _)
  have hout : ∑ i : ↥s.vertexSet, outAttachProb θ.toAttachParams s i.1 = 1 :=
    (Finset.sum_coe_sort s.vertexSet (outAttachProb θ.toAttachParams s)).trans
      (sum_outAttachProb _ _)
  apply NNReal.coe_injective; push_cast
  rw [sum_stepChoice5 s (fun c => (stepWeight5 θ s c : ℝ))]
  simp only [coe_stepWeight5_sc1, coe_stepWeight5_sc2, coe_stepWeight5_sc3,
    coe_stepWeight5_sc4, coe_stepWeight5_sc5, mul_assoc, ← Finset.mul_sum, hin, hout, mul_one]
  exact θ.sum_scenarios

/-- Probability mass function over `StepChoice5 s` for a single five-scenario HRN transition. -/
def stepChoicePMF5 (θ : HRNParams5) (s : HRNState) : PMF (StepChoice5 s) :=
  PMF.ofFintype (fun c => (stepWeight5 θ s c : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, sum_stepWeight5, ENNReal.coe_one])

@[simp]
theorem stepChoicePMF5_apply (θ : HRNParams5) (s : HRNState) (c : StepChoice5 s) :
    stepChoicePMF5 θ s c = stepWeight5 θ s c := by simp [stepChoicePMF5]

/-- One-step transition PMF on `HRNState` for the five-scenario real-data HRN model. -/
def hrnStepPMF5 (θ : HRNParams5) (s : HRNState) : PMF HRNState :=
  (stepChoicePMF5 θ s).map (applyStep5 s)

@[simp]
theorem hrnStepPMF5_applyStep5 (θ : HRNParams5) (s : HRNState) (c : StepChoice5 s) :
    hrnStepPMF5 θ s (applyStep5 s c) = stepWeight5 θ s c := by
  classical
  rw [hrnStepPMF5, PMF.map_apply, tsum_eq_single c]
  · simp
  · intro c' hc'
    have hne : applyStep5 s c ≠ applyStep5 s c' :=
      fun h => hc' ((applyStep5_injective s h).symm)
    simp [hne]

/-- Homogeneous Markov transition kernel of the five-scenario real-data HRN model. -/
def hrnKernel5 (θ : HRNParams5) : Kernel HRNState HRNState :=
  Kernel.ofPMF (hrnStepPMF5 θ)

theorem hrnKernel5_apply (θ : HRNParams5) (s : HRNState) :
    hrnKernel5 θ s = (hrnStepPMF5 θ s).toMeasure :=
  Kernel.ofPMF_apply (hrnStepPMF5 θ) s

instance instIsMarkovKernelHrnKernel5 (θ : HRNParams5) : IsMarkovKernel (hrnKernel5 θ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (hrnStepPMF5 θ)))

/-- Canonical path law on `ℕ → HRNState` of the five-scenario real-data HRN started at
$\mathcal{H}_0$. -/
def hrnPathLaw5 (θ : HRNParams5) : Measure (ℕ → HRNState) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac hrnInitialState) (hrnKernel5 θ)

theorem hrnPathLaw5_def (θ : HRNParams5) : hrnPathLaw5 θ =
    TauCeti.Probability.markovChainLaw (Measure.dirac hrnInitialState) (hrnKernel5 θ) := (rfl)

instance instIsProbabilityMeasureHrnPathLaw5 (θ : HRNParams5) :
    IsProbabilityMeasure (hrnPathLaw5 θ) :=
  inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw (Measure.dirac hrnInitialState) (hrnKernel5 θ)))

/-- Valid five-scenario HRN trajectory predicate. -/
structure IsHRNTraj5 (ω : ℕ → HRNState) : Prop where
  zero : ω 0 = hrnInitialState
  step : ∀ n : ℕ, ∃ c : StepChoice5 (ω n), ω (n + 1) = applyStep5 (ω n) c

theorem IsHRNTraj5.edges_length {ω : ℕ → HRNState} (hω : IsHRNTraj5 ω) (n : ℕ) :
    (ω n).edges.length = n + 1 := by
  induction n with
  | zero => rw [hω.zero, edges_hrnInitialState]; rfl
  | succ n ih =>
    obtain ⟨c, hc⟩ := hω.step n
    rw [hc, edges_applyStep5, List.length_append, List.length_singleton, ih]

/-- Almost every trajectory under `hrnPathLaw5 θ` is a valid five-scenario HRN evolution. -/
theorem ae_isHRNTraj5 (θ : HRNParams5) : ∀ᵐ ω ∂(hrnPathLaw5 θ), IsHRNTraj5 ω := by
  have h0 : ∀ᵐ ω ∂(hrnPathLaw5 θ), ω 0 = hrnInitialState :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (hrnKernel5 θ) hrnInitialState
  have hstep : ∀ᵐ ω ∂(hrnPathLaw5 θ),
      ∀ n, ∃ c : StepChoice5 (ω n), ω (n + 1) = applyStep5 (ω n) c := by
    refine ae_all_iff.2 fun n => ?_
    have hp : MeasurableSet {p : HRNState × HRNState |
        ∃ c : StepChoice5 p.1, p.2 = applyStep5 p.1 c} := (Set.to_countable _).measurableSet
    apply (ae_map_iff (μ := hrnPathLaw5 θ)
      (p := fun p : HRNState × HRNState => ∃ c : StepChoice5 p.1, p.2 = applyStep5 p.1 c)
      (f := fun ω : ℕ → HRNState => (ω n, ω (n + 1))) (by fun_prop) hp).1
    rw [hrnPathLaw5, TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
    refine ae_of_all _ fun y => ae_iff_of_countable.2 fun z hz => ?_
    rw [hrnKernel5, Kernel.ofPMF_apply_singleton, hrnStepPMF5, PMF.map_apply] at hz
    by_contra hno; push Not at hno
    exact hz (by rw [tsum_fintype]; exact Finset.sum_eq_zero fun c _ => by simp [hno c])
  filter_upwards [h0, hstep] with ω h0' hstep'
  exact ⟨h0', hstep'⟩

private theorem dirac_compProd_eq_map5 (s : HRNState) (κ : Kernel HRNState HRNState)
    [IsMarkovKernel κ] :
    Measure.dirac s ⊗ₘ κ = (κ s).map (Prod.mk s) := by
  ext E hE
  rw [Measure.dirac_compProd_apply hE, Measure.map_apply measurable_prodMk_left hE]

/-- One-step conditional expectation formula along `hrnPathLaw5 θ`. -/
theorem condExp_piLE_step5 (θ : HRNParams5) (n : ℕ) (g : HRNState → HRNState → ℝ)
    (hg_bdd : ∃ C : ℝ, ∀ s s', |g s s'| ≤ C) :
    (hrnPathLaw5 θ)[fun ω => g (ω n) (ω (n + 1)) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw5 θ]
      fun ω => ∑ c : StepChoice5 (ω n),
        (stepWeight5 θ (ω n) c : ℝ) * g (ω n) (applyStep5 (ω n) c) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let f : (ℕ → HRNState) → ℝ := fun y => g (y 0) (y 1)
  have hg_meas : Measurable (Function.uncurry g) := measurable_of_countable _
  have hf_meas : Measurable f :=
    (hg_meas.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable (Function.uncurry g ∘ fun y : ℕ → HRNState => (y 0, y 1)))
  have : IsFiniteMeasure (TauCeti.Probability.markovChainLaw
      (((hrnKernel5 θ) ^ n : Kernel HRNState HRNState) ∘ₘ Measure.dirac hrnInitialState)
      (hrnKernel5 θ)) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]; infer_instance
  have hf_int : Integrable f (TauCeti.Probability.markovChainLaw
      (((hrnKernel5 θ) ^ n : Kernel HRNState HRNState) ∘ₘ Measure.dirac hrnInitialState)
      (hrnKernel5 θ)) :=
    ⟨hf_meas.aestronglyMeasurable, .of_bounded (Eventually.of_forall fun y => by
      simpa [f, Real.norm_eq_abs] using hC (y 0) (y 1))⟩
  have hce := Measure.condExp_shift_iterate_markovChainLaw
    (Measure.dirac hrnInitialState) (hrnKernel5 θ) n hf_int
  have hshift : (fun ω : ℕ → HRNState => f ((TauCeti.Probability.shift HRNState)^[n] ω)) =
      fun ω => g (ω n) (ω (n + 1)) := by
    funext ω; simp [f, TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  have heval : ∀ s : HRNState,
      (∫ y : ℕ → HRNState, f y
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel5 θ)) =
        ∑ c : StepChoice5 s, (stepWeight5 θ s c : ℝ) * g s (applyStep5 s c) := by
    intro s
    have hpair : (TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel5 θ)).map
        (fun y : ℕ → HRNState => (y 0, y 1)) = (hrnKernel5 θ s).map (Prod.mk s) := by
      rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
        TauCeti.Probability.markovChainLaw_map_eval_zero, dirac_compProd_eq_map5]
    have h1 : (∫ y : ℕ → HRNState, f y
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac s) (hrnKernel5 θ)) =
        ∫ p : HRNState × HRNState, Function.uncurry g p
          ∂((hrnKernel5 θ s).map (Prod.mk s)) := by
      have hm : Measurable (fun y : ℕ → HRNState => (y 0, y 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      rw [← hpair, integral_map hm.aemeasurable hg_meas.aestronglyMeasurable]
      rfl
    rw [h1, integral_map measurable_prodMk_left.aemeasurable hg_meas.aestronglyMeasurable]
    simp only [Function.uncurry_apply_pair, hrnKernel5, Kernel.ofPMF_apply, hrnStepPMF5]
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable, PMF.integral_eq_sum]
    exact Finset.sum_congr rfl fun c _ => by simp [smul_eq_mul]
  rw [hshift] at hce
  filter_upwards [hce] with ω hω
  exact hω.trans (heval (ω n))

/-! ### Five-Scenario Likelihood, MLEs, Consistency, and Score Invariance -/

/-- Single-step likelihood factor for the five-scenario real-data HRN model. -/
def stepLikelihood5 (θ : HRNParams5) (s s' : HRNState) : ℝ :=
  if stepScenario5 s s' = 1 then
    θ.alpha * inAttachProb θ.toAttachParams s (addedEdge s').2
  else if stepScenario5 s s' = 2 then
    θ.beta * (outAttachProb θ.toAttachParams s (addedEdge s').1 *
      inAttachProb θ.toAttachParams s (addedEdge s').2)
  else if stepScenario5 s s' = 3 then
    θ.gamma * outAttachProb θ.toAttachParams s (addedEdge s').1
  else if stepScenario5 s s' = 4 then
    θ.xi
  else if stepScenario5 s s' = 5 then
    θ.eta
  else 0

theorem stepLikelihood5_nonneg (θ : HRNParams5) (s s' : HRNState) : 0 ≤ stepLikelihood5 θ s s' := by
  have := θ.alpha_nonneg; have := θ.beta_nonneg; have := θ.gamma_nonneg
  have := θ.xi_nonneg; have := θ.eta_nonneg
  have := inAttachProb_nonneg θ.toAttachParams s (addedEdge s').2
  have := outAttachProb_nonneg θ.toAttachParams s (addedEdge s').1
  unfold stepLikelihood5; split_ifs <;> positivity

@[simp]
theorem stepLikelihood5_applyStep5 (θ : HRNParams5) (s : HRNState) (c : StepChoice5 s) :
    stepLikelihood5 θ s (applyStep5 s c) = (stepWeight5 θ s c : ℝ) := by
  cases c with
  | sc1 i =>
    have hi := le_vertexCount_of_mem i
    simp [stepLikelihood5, stepScenario5, addedEdge_applyStep5_sc1, stepEdge5, hi]
  | sc2 j i =>
    have hj := le_vertexCount_of_mem j; have hi := le_vertexCount_of_mem i
    simp [stepLikelihood5, stepScenario5, addedEdge_applyStep5_sc2, stepEdge5, hj, hi, mul_assoc]
  | sc3 j =>
    have hj := le_vertexCount_of_mem j
    simp [stepLikelihood5, stepScenario5, addedEdge_applyStep5_sc3, stepEdge5, hj]
  | sc4 => simp [stepLikelihood5, stepScenario5, stepEdge5]
  | sc5 => simp [stepLikelihood5, stepScenario5, stepEdge5]

/-- Exact $n$-step path likelihood $L_5(\bm{\theta} \mid \mathbf{E})$ for the five-scenario
real-data HRN model. -/
def hrnLikelihood5 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, stepLikelihood5 θ (ω k) (ω (k + 1))

theorem hrnLikelihood5_nonneg (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) :
    0 ≤ hrnLikelihood5 θ ω n :=
  Finset.prod_nonneg fun k _ => stepLikelihood5_nonneg θ (ω k) (ω (k + 1))

/-- Exact cylinder probability identity for `hrnLikelihood5` under `hrnPathLaw5 θ`. -/
theorem hrnLikelihood5_eq_path_prob (θ : HRNParams5) {ω : ℕ → HRNState} (hω : IsHRNTraj5 ω)
    (n : ℕ) :
    (hrnPathLaw5 θ).real {η | ∀ k ≤ n, η k = ω k} = hrnLikelihood5 θ ω n := by
  let w : Fin (n + 1) → HRNState := fun i => ω i.1
  have hmeas : Measurable (fun (η : ℕ → HRNState) (i : Fin (n + 1)) => η i.1) := by fun_prop
  have hpre : {η : ℕ → HRNState | ∀ k ≤ n, η k = ω k} =
      (fun (η : ℕ → HRNState) (i : Fin (n + 1)) => η i.1) ⁻¹' {w} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w]
    exact ⟨fun h i => h i.1 (Nat.lt_succ_iff.mp i.2),
      fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [hrnPathLaw5_def, hpre, ← map_measureReal_apply hmeas (measurableSet_singleton w),
    measureReal_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hw0 : (Measure.dirac hrnInitialState) {w 0} = 1 := by
    have : w 0 = hrnInitialState := hω.zero
    rw [this, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hw0, one_mul, ENNReal.toReal_prod]
  dsimp only [w]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [Fin.prod_univ_eq_prod_range (fun k => (hrnKernel5 θ (ω k) {ω (k + 1)}).toReal) n,
    hrnLikelihood5]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨c, hc⟩ := hω.step k
  rw [hc, hrnKernel5_apply, ← Kernel.ofPMF_apply, Kernel.ofPMF_apply_singleton,
    hrnStepPMF5_applyStep5, stepLikelihood5_applyStep5]
  rfl

private def scen5Count (ω : ℕ → HRNState) (n j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if stepScenario5 (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0

private def isScen5_12 (s s' : HRNState) : Bool :=
  decide (stepScenario5 s s' = 1 ∨ stepScenario5 s s' = 2)

private def isScen5_23 (s s' : HRNState) : Bool :=
  decide (stepScenario5 s s' = 2 ∨ stepScenario5 s s' = 3)

private noncomputable def attachLogSum5 (deg : HRNState → HRNState → ℕ) (p δ : ℝ)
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

private noncomputable def scenLogSum5 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  Real.log θ.alpha * scen5Count ω n 1 +
  Real.log θ.beta * scen5Count ω n 2 +
  Real.log θ.gamma * scen5Count ω n 3 +
  Real.log θ.xi * scen5Count ω n 4 +
  Real.log θ.eta * scen5Count ω n 5

/-- Exact log-likelihood $\log L_5(\bm{\theta} \mid \mathbf{E})$ for the five-scenario
real-data HRN model. -/
noncomputable def hrnLogLikelihood5 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scenLogSum5 θ ω n +
  attachLogSum5 (fun s s' => s.inDegree (addedEdge s').2) θ.p θ.deltaIn ω n isScen5_12 +
  attachLogSum5 (fun s s' => s.outDegree (addedEdge s').1) θ.p θ.deltaOut ω n isScen5_23

private theorem attachNum5_pos_eq {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    (s : HRNState) (d k : ℕ) :
    0 < (p * (d : ℝ) + δ) * (s.vertexCount : ℝ) + (1 - p) * ((k : ℝ) + 1) := by
  have h1 : 0 ≤ p * (d : ℝ) * (s.vertexCount : ℝ) := by positivity
  have h2 : 0 < δ * (s.vertexCount : ℝ) := mul_pos hδ (Nat.cast_pos.mpr s.vertexCount_pos)
  have h3 : 0 ≤ (1 - p) * ((k : ℝ) + 1) := mul_nonneg (sub_nonneg.mpr hp1) (by positivity)
  linarith

private theorem attachDen5_pos {δ : ℝ} (hδ : 0 < δ) (s : HRNState) (k : ℕ) :
    0 < ((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * δ := by
  have hv : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  positivity

private theorem inAttachProb5_eq_div (θ : HRNParams5) {s : HRNState} {k : ℕ}
    (hlen : s.edges.length = k + 1) (i : ℕ) :
    inAttachProb θ.toAttachParams s i =
      ((θ.p * (s.inDegree i : ℝ) + θ.deltaIn) * (s.vertexCount : ℝ) +
        (1 - θ.p) * ((k : ℝ) + 1)) /
      (((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaIn) := by
  rw [inAttachProb_eq, hlen]
  simp only [HRNParams5.toAttachParams]
  push_cast
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hden1 : ((k : ℝ) + 1) + θ.deltaIn * (s.vertexCount : ℝ) ≠ 0 := by
    have := θ.deltaIn_pos; positivity
  have hden2 : ((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaIn ≠ 0 :=
    (attachDen5_pos θ.deltaIn_pos s k).ne'
  field_simp [hv_pos.ne', hden1, hden2]; ring

private theorem outAttachProb5_eq_div (θ : HRNParams5) {s : HRNState} {k : ℕ}
    (hlen : s.edges.length = k + 1) (j : ℕ) :
    outAttachProb θ.toAttachParams s j =
      ((θ.p * (s.outDegree j : ℝ) + θ.deltaOut) * (s.vertexCount : ℝ) +
        (1 - θ.p) * ((k : ℝ) + 1)) /
      (((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaOut) := by
  rw [outAttachProb_eq, hlen]
  simp only [HRNParams5.toAttachParams]
  push_cast
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hden1 : ((k : ℝ) + 1) + θ.deltaOut * (s.vertexCount : ℝ) ≠ 0 := by
    have := θ.deltaOut_pos; positivity
  have hden2 : ((k : ℝ) + 1) * (s.vertexCount : ℝ) + (s.vertexCount : ℝ) ^ 2 * θ.deltaOut ≠ 0 :=
    (attachDen5_pos θ.deltaOut_pos s k).ne'
  field_simp [hv_pos.ne', hden1, hden2]; ring

/-- Exponentiating `hrnLogLikelihood5` recovers `hrnLikelihood5` whenever
$\alpha, \beta, \gamma, \xi, \eta > 0$ along any valid five-scenario HRN trajectory. -/
theorem exp_hrnLogLikelihood5_eq_hrnLikelihood5 (θ : HRNParams5) (hα : 0 < θ.alpha)
    (hβ : 0 < θ.beta) (hγ : 0 < θ.gamma) (hξ : 0 < θ.xi) (hη : 0 < θ.eta)
    {ω : ℕ → HRNState} (hω : IsHRNTraj5 ω) (n : ℕ) :
    Real.exp (hrnLogLikelihood5 θ ω n) = hrnLikelihood5 θ ω n := by
  have hmul : ∀ (x : ℝ) (j : ℕ),
      x * scen5Count ω n j =
        ∑ k ∈ Finset.range n, if stepScenario5 (ω k) (ω (k + 1)) = j then x else 0 := by
    intro x j
    rw [scen5Count, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hite_sub : ∀ (P : Prop) [Decidable P] (a b : ℝ),
      (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) :=
    fun P _ a b => by split_ifs <;> ring
  have hsum : hrnLogLikelihood5 θ ω n =
      ∑ k ∈ Finset.range n,
        ((if stepScenario5 (ω k) (ω (k + 1)) = 1 then Real.log θ.alpha else 0) +
         (if stepScenario5 (ω k) (ω (k + 1)) = 2 then Real.log θ.beta else 0) +
         (if stepScenario5 (ω k) (ω (k + 1)) = 3 then Real.log θ.gamma else 0) +
         (if stepScenario5 (ω k) (ω (k + 1)) = 4 then Real.log θ.xi else 0) +
         (if stepScenario5 (ω k) (ω (k + 1)) = 5 then Real.log θ.eta else 0) +
         (if stepScenario5 (ω k) (ω (k + 1)) = 1 ∨ stepScenario5 (ω k) (ω (k + 1)) = 2 then
           Real.log ((θ.p * ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.deltaIn) *
             ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) -
           Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
             ((ω k).vertexCount : ℝ) ^ 2 * θ.deltaIn)
         else 0) +
         (if stepScenario5 (ω k) (ω (k + 1)) = 2 ∨ stepScenario5 (ω k) (ω (k + 1)) = 3 then
           Real.log ((θ.p * ((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + θ.deltaOut) *
             ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) -
           Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
             ((ω k).vertexCount : ℝ) ^ 2 * θ.deltaOut)
         else 0)) := by
    simp only [hrnLogLikelihood5, scenLogSum5, attachLogSum5, isScen5_12, isScen5_23,
      decide_eq_true_eq, hmul, hite_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, Real.exp_sum, hrnLikelihood5]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨c, hc⟩ := hω.step k
  have hlen : (ω k).edges.length = k + 1 := hω.edges_length k
  cases c with
  | sc1 i =>
    have hnum := attachNum5_pos_eq θ.p_nonneg θ.p_le_one θ.deltaIn_pos (ω k) ((ω k).inDegree i.1) k
    have hden := attachDen5_pos θ.deltaIn_pos (ω k) k
    simp only [hc, stepScenario5_applyStep5_sc1, addedEdge_applyStep5_sc1,
      stepLikelihood5_applyStep5, coe_stepWeight5_sc1, inAttachProb5_eq_div θ hlen i.1]
    norm_num
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hα, Real.exp_log hnum, Real.exp_log hden]
  | sc2 j i =>
    have hnumIn :=
      attachNum5_pos_eq θ.p_nonneg θ.p_le_one θ.deltaIn_pos (ω k) ((ω k).inDegree i.1) k
    have hdenIn := attachDen5_pos θ.deltaIn_pos (ω k) k
    have hnumOut :=
      attachNum5_pos_eq θ.p_nonneg θ.p_le_one θ.deltaOut_pos (ω k) ((ω k).outDegree j.1) k
    have hdenOut := attachDen5_pos θ.deltaOut_pos (ω k) k
    simp only [hc, stepScenario5_applyStep5_sc2, addedEdge_applyStep5_sc2,
      stepLikelihood5_applyStep5, coe_stepWeight5_sc2,
      inAttachProb5_eq_div θ hlen i.1, outAttachProb5_eq_div θ hlen j.1]
    norm_num
    rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hβ,
      Real.exp_log hnumIn, Real.exp_log hdenIn, Real.exp_log hnumOut, Real.exp_log hdenOut]
    ring
  | sc3 j =>
    have hnum :=
      attachNum5_pos_eq θ.p_nonneg θ.p_le_one θ.deltaOut_pos (ω k) ((ω k).outDegree j.1) k
    have hden := attachDen5_pos θ.deltaOut_pos (ω k) k
    simp only [hc, stepScenario5_applyStep5_sc3, addedEdge_applyStep5_sc3,
      stepLikelihood5_applyStep5, coe_stepWeight5_sc3, outAttachProb5_eq_div θ hlen j.1]
    norm_num
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hγ, Real.exp_log hnum, Real.exp_log hden]
  | sc4 =>
    simp only [hc, stepScenario5_applyStep5_sc4, stepLikelihood5_applyStep5, coe_stepWeight5_sc4]
    norm_num
    exact Real.exp_log hξ
  | sc5 =>
    simp only [hc, stepScenario5_applyStep5_sc5, stepLikelihood5_applyStep5, coe_stepWeight5_sc5]
    norm_num
    exact Real.exp_log hη

/-- Closed-form maximum likelihood estimator $\hat{\alpha}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 1\}}$ in the five-scenario model. -/
def mleAlpha5 (ω : ℕ → HRNState) (n : ℕ) : ℝ := (1 / (n : ℝ)) * scen5Count ω n 1

/-- Closed-form maximum likelihood estimator $\hat{\beta}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 2\}}$ in the five-scenario model. -/
def mleBeta5 (ω : ℕ → HRNState) (n : ℕ) : ℝ := (1 / (n : ℝ)) * scen5Count ω n 2

/-- Closed-form maximum likelihood estimator $\hat{\gamma}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 3\}}$ in the five-scenario model. -/
def mleGamma5 (ω : ℕ → HRNState) (n : ℕ) : ℝ := (1 / (n : ℝ)) * scen5Count ω n 3

/-- Closed-form maximum likelihood estimator $\hat{\xi}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 4\}}$ for Scenario 4 (new node with self-loop). -/
def mleXi (ω : ℕ → HRNState) (n : ℕ) : ℝ := (1 / (n : ℝ)) * scen5Count ω n 4

/-- Closed-form maximum likelihood estimator $\hat{\eta}^{\mathrm{MLE}} =
\frac{1}{n}\sum_{k=1}^n \mathbb{I}_{\{J_k = 5\}}$ for Scenario 5 (two new nodes with edge). -/
def mleEta (ω : ℕ → HRNState) (n : ℕ) : ℝ := (1 / (n : ℝ)) * scen5Count ω n 5

private theorem scen5Count_nonneg (ω : ℕ → HRNState) (n j : ℕ) : 0 ≤ scen5Count ω n j :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem mleAlpha5_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleAlpha5 ω n :=
  mul_nonneg (by positivity) (scen5Count_nonneg ω n 1)

theorem mleBeta5_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleBeta5 ω n :=
  mul_nonneg (by positivity) (scen5Count_nonneg ω n 2)

theorem mleGamma5_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleGamma5 ω n :=
  mul_nonneg (by positivity) (scen5Count_nonneg ω n 3)

theorem mleXi_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleXi ω n :=
  mul_nonneg (by positivity) (scen5Count_nonneg ω n 4)

theorem mleEta_nonneg (ω : ℕ → HRNState) (n : ℕ) : 0 ≤ mleEta ω n :=
  mul_nonneg (by positivity) (scen5Count_nonneg ω n 5)

private theorem stepScenario5_mem_one_to_five (s s' : HRNState) :
    stepScenario5 s s' = 1 ∨ stepScenario5 s s' = 2 ∨ stepScenario5 s s' = 3 ∨
      stepScenario5 s s' = 4 ∨ stepScenario5 s s' = 5 := by
  unfold stepScenario5
  cases h : s'.edges.getLast? with
  | none => exact False.elim (s'.edges_nonempty (List.getLast?_eq_none_iff.mp h))
  | some e =>
    rcases e with ⟨u, v⟩
    dsimp only
    split_ifs <;> simp

/-- For every horizon $n \ge 1$, the five scenario frequency estimators sum to `1`. -/
theorem mleAlpha5_sum_eq_one (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    mleAlpha5 ω n + mleBeta5 ω n + mleGamma5 ω n + mleXi ω n + mleEta ω n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold mleAlpha5 mleBeta5 mleGamma5 mleXi mleEta scen5Count
  simp only [← mul_add, ← Finset.sum_add_distrib]
  have h1 : ∀ k ∈ Finset.range n,
      (if stepScenario5 (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
      (if stepScenario5 (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
      (if stepScenario5 (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) +
      (if stepScenario5 (ω k) (ω (k + 1)) = 4 then (1 : ℝ) else 0) +
      (if stepScenario5 (ω k) (ω (k + 1)) = 5 then (1 : ℝ) else 0) = 1 := by
    intro k _
    rcases stepScenario5_mem_one_to_five (ω k) (ω (k + 1)) with h | h | h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_div_mul_cancel hn_ne]

/-- Five-scenario parameter tuple replacing $(\alpha, \beta, \gamma, \xi, \eta)$ in `θ` by the
closed-form maximum likelihood estimators $(\hat{\alpha}^{\mathrm{MLE}}, \hat{\beta}^{\mathrm{MLE}},
\hat{\gamma}^{\mathrm{MLE}}, \hat{\xi}^{\mathrm{MLE}}, \hat{\eta}^{\mathrm{MLE}})$ at horizon
$n \ge 1$. -/
def mleParams5 (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) : HRNParams5 where
  alpha := mleAlpha5 ω n; beta := mleBeta5 ω n; gamma := mleGamma5 ω n
  xi := mleXi ω n; eta := mleEta ω n
  p := θ.p; deltaIn := θ.deltaIn; deltaOut := θ.deltaOut
  alpha_nonneg := mleAlpha5_nonneg ω n; beta_nonneg := mleBeta5_nonneg ω n
  gamma_nonneg := mleGamma5_nonneg ω n; xi_nonneg := mleXi_nonneg ω n
  eta_nonneg := mleEta_nonneg ω n; sum_scenarios := mleAlpha5_sum_eq_one ω hn
  p_nonneg := θ.p_nonneg; p_le_one := θ.p_le_one
  deltaIn_pos := θ.deltaIn_pos; deltaOut_pos := θ.deltaOut_pos

@[simp] theorem mleParams5_alpha (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).alpha = mleAlpha5 ω n := by rfl

@[simp] theorem mleParams5_beta (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).beta = mleBeta5 ω n := by rfl

@[simp] theorem mleParams5_gamma (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).gamma = mleGamma5 ω n := by rfl

@[simp] theorem mleParams5_xi (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).xi = mleXi ω n := by rfl

@[simp] theorem mleParams5_eta (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).eta = mleEta ω n := by rfl

@[simp] theorem mleParams5_p (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).p = θ.p := by rfl

@[simp] theorem mleParams5_deltaIn (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).deltaIn = θ.deltaIn := by rfl

@[simp] theorem mleParams5_deltaOut (θ : HRNParams5) (ω : ℕ → HRNState) {n : ℕ} (hn : 1 ≤ n) :
    (mleParams5 θ ω hn).deltaOut = θ.deltaOut := by rfl

private theorem pow_le_pow_mul_exp (n c : ℕ) (hn : 1 ≤ n) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hcv : (c : ℝ) = (n : ℝ) * v) :
    u ^ c ≤ v ^ c * Real.exp ((n : ℝ) * (u - v)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hc0 : c = 0
  · subst hc0; simp only [pow_zero, Nat.cast_zero] at hcv ⊢
    have hv0 : v = 0 := by nlinarith
    subst hv0; simpa using Real.one_le_exp (by positivity)
  · by_cases hu0 : u = 0
    · subst hu0; rw [zero_pow hc0]; positivity
    · have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hv_pos : 0 < v := by nlinarith
      have hlog : (c : ℝ) * Real.log (u / v) ≤ (n : ℝ) * (u - v) := by
        calc
          (c : ℝ) * Real.log (u / v) ≤ (c : ℝ) * (u / v - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)) hc_pos.le
          _ = (n : ℝ) * v * (u / v - 1) := by rw [hcv]
          _ = (n : ℝ) * (u - v) := by field_simp [hv_pos.ne']
      calc
        u ^ c = v ^ c * (u / v) ^ c := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero c hv_pos.ne')]
        _ = v ^ c * Real.exp ((c : ℝ) * Real.log (u / v)) := by
          rw [Real.exp_nat_mul, Real.exp_log (div_pos hu_pos hv_pos)]
        _ ≤ v ^ c * Real.exp ((n : ℝ) * (u - v)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (by positivity)

private theorem pow_mul5_le_of_freq (n : ℕ) (hn : 1 ≤ n) (c₁ c₂ c₃ c₄ c₅ : ℕ)
    (a₁ b₁ g₁ x₁ e₁ a₂ b₂ g₂ x₂ e₂ : ℝ)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hg₁ : 0 ≤ g₁) (hx₁ : 0 ≤ x₁) (he₁ : 0 ≤ e₁)
    (hsum₁ : a₁ + b₁ + g₁ + x₁ + e₁ = 1) (hsum₂ : a₂ + b₂ + g₂ + x₂ + e₂ = 1)
    (hc₁ : (c₁ : ℝ) = (n : ℝ) * a₂) (hc₂ : (c₂ : ℝ) = (n : ℝ) * b₂)
    (hc₃ : (c₃ : ℝ) = (n : ℝ) * g₂) (hc₄ : (c₄ : ℝ) = (n : ℝ) * x₂)
    (hc₅ : (c₅ : ℝ) = (n : ℝ) * e₂) :
    a₁ ^ c₁ * b₁ ^ c₂ * g₁ ^ c₃ * x₁ ^ c₄ * e₁ ^ c₅ ≤
      a₂ ^ c₁ * b₂ ^ c₂ * g₂ ^ c₃ * x₂ ^ c₄ * e₂ ^ c₅ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha₂ : 0 ≤ a₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₁]
  have hb₂ : 0 ≤ b₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₂]
  have hg₂ : 0 ≤ g₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₃]
  have hx₂ : 0 ≤ x₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₄]
  have he₂ : 0 ≤ e₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) c₅]
  have h1 := pow_le_pow_mul_exp n c₁ hn ha₁ ha₂ hc₁
  have h2 := pow_le_pow_mul_exp n c₂ hn hb₁ hb₂ hc₂
  have h3 := pow_le_pow_mul_exp n c₃ hn hg₁ hg₂ hc₃
  have h4 := pow_le_pow_mul_exp n c₄ hn hx₁ hx₂ hc₄
  have h5 := pow_le_pow_mul_exp n c₅ hn he₁ he₂ hc₅
  have hprod : a₁ ^ c₁ * b₁ ^ c₂ * g₁ ^ c₃ * x₁ ^ c₄ * e₁ ^ c₅ ≤
      (a₂ ^ c₁ * Real.exp ((n : ℝ) * (a₁ - a₂))) *
      (b₂ ^ c₂ * Real.exp ((n : ℝ) * (b₁ - b₂))) *
      (g₂ ^ c₃ * Real.exp ((n : ℝ) * (g₁ - g₂))) *
      (x₂ ^ c₄ * Real.exp ((n : ℝ) * (x₁ - x₂))) *
      (e₂ ^ c₅ * Real.exp ((n : ℝ) * (e₁ - e₂))) := by
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
      h3 (by positivity) (by positivity)) h4 (by positivity) (by positivity))
      h5 (by positivity) (by positivity)
  have hexp : Real.exp ((n : ℝ) * (a₁ - a₂)) * Real.exp ((n : ℝ) * (b₁ - b₂)) *
      Real.exp ((n : ℝ) * (g₁ - g₂)) * Real.exp ((n : ℝ) * (x₁ - x₂)) *
      Real.exp ((n : ℝ) * (e₁ - e₂)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h0 : (n : ℝ) * (a₁ - a₂) + (n : ℝ) * (b₁ - b₂) + (n : ℝ) * (g₁ - g₂) +
        (n : ℝ) * (x₁ - x₂) + (n : ℝ) * (e₁ - e₂) =
        (n : ℝ) * ((a₁ + b₁ + g₁ + x₁ + e₁) - (a₂ + b₂ + g₂ + x₂ + e₂)) := by ring
    rw [h0, hsum₁, hsum₂]; simp
  calc
    a₁ ^ c₁ * b₁ ^ c₂ * g₁ ^ c₃ * x₁ ^ c₄ * e₁ ^ c₅
      ≤ (a₂ ^ c₁ * b₂ ^ c₂ * g₂ ^ c₃ * x₂ ^ c₄ * e₂ ^ c₅) *
          (Real.exp ((n : ℝ) * (a₁ - a₂)) * Real.exp ((n : ℝ) * (b₁ - b₂)) *
            Real.exp ((n : ℝ) * (g₁ - g₂)) * Real.exp ((n : ℝ) * (x₁ - x₂)) *
            Real.exp ((n : ℝ) * (e₁ - e₂))) := by linarith [hprod]
    _ = a₂ ^ c₁ * b₂ ^ c₂ * g₂ ^ c₃ * x₂ ^ c₄ * e₂ ^ c₅ := by rw [hexp, mul_one]

/-- Global likelihood maximality over $(\alpha, \beta, \gamma, \xi, \eta)$ in the five-scenario
real-data HRN model for fixed $(p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$ and $n \ge 1$. -/
theorem hrnLikelihood5_le_mle {ω : ℕ → HRNState} (hω : IsHRNTraj5 ω) {n : ℕ} (hn : 1 ≤ n)
    (θ θ' : HRNParams5)
    (hα : θ'.alpha = mleAlpha5 ω n) (hβ : θ'.beta = mleBeta5 ω n)
    (hγ : θ'.gamma = mleGamma5 ω n) (hξ : θ'.xi = mleXi ω n)
    (hp : θ'.p = θ.p) (hdin : θ'.deltaIn = θ.deltaIn) (hdout : θ'.deltaOut = θ.deltaOut) :
    hrnLikelihood5 θ ω n ≤ hrnLikelihood5 θ' ω n := by
  have hη : θ'.eta = mleEta ω n := by
    linarith [θ'.sum_scenarios, mleAlpha5_sum_eq_one ω hn, hα, hβ, hγ, hξ]
  have hatt : θ'.toAttachParams = θ.toAttachParams := by
    ext <;> simp [HRNParams5.toAttachParams, hp, hdin, hdout]
  let cnt : ℕ → ℕ := fun j =>
    (Finset.filter (fun k => stepScenario5 (ω k) (ω (k + 1)) = j) (Finset.range n)).card
  have hcnt_eq : ∀ j, (cnt j : ℝ) = (n : ℝ) * ((1 / (n : ℝ)) * scen5Count ω n j) := by
    intro j; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (cnt j : ℝ) = scen5Count ω n j := by simp [cnt, scen5Count, Finset.sum_boole]
    rw [hsum]; field_simp [hn_ne]
  have hfactor : ∀ ϑ : HRNParams5,
      hrnLikelihood5 ϑ ω n =
        (ϑ.alpha ^ cnt 1 * ϑ.beta ^ cnt 2 * ϑ.gamma ^ cnt 3 * ϑ.xi ^ cnt 4 * ϑ.eta ^ cnt 5) *
        ∏ k ∈ Finset.range n,
          (if stepScenario5 (ω k) (ω (k + 1)) = 1 then
            inAttachProb ϑ.toAttachParams (ω k) (addedEdge (ω (k + 1))).2
          else if stepScenario5 (ω k) (ω (k + 1)) = 2 then
            outAttachProb ϑ.toAttachParams (ω k) (addedEdge (ω (k + 1))).1 *
              inAttachProb ϑ.toAttachParams (ω k) (addedEdge (ω (k + 1))).2
          else if stepScenario5 (ω k) (ω (k + 1)) = 3 then
            outAttachProb ϑ.toAttachParams (ω k) (addedEdge (ω (k + 1))).1
          else 1) := by
    intro ϑ
    have hpow : ∀ j : ℕ, ∀ x : ℝ,
        x ^ cnt j = ∏ k ∈ Finset.range n, if stepScenario5 (ω k) (ω (k + 1)) = j then x else 1 :=
      fun j x => by rw [← Finset.prod_filter, Finset.prod_const]
    rw [hpow 1, hpow 2, hpow 3, hpow 4, hpow 5, hrnLikelihood5,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨c, hc⟩ := hω.step k
    rw [hc]; cases c <;> simp [stepLikelihood5]
  rw [hfactor θ, hfactor θ', hatt]
  refine mul_le_mul_of_nonneg_right
    (pow_mul5_le_of_freq n hn (cnt 1) (cnt 2) (cnt 3) (cnt 4) (cnt 5)
      θ.alpha θ.beta θ.gamma θ.xi θ.eta θ'.alpha θ'.beta θ'.gamma θ'.xi θ'.eta
      θ.alpha_nonneg θ.beta_nonneg θ.gamma_nonneg θ.xi_nonneg θ.eta_nonneg
      θ.sum_scenarios θ'.sum_scenarios
      (hα ▸ hcnt_eq 1) (hβ ▸ hcnt_eq 2) (hγ ▸ hcnt_eq 3) (hξ ▸ hcnt_eq 4) (hη ▸ hcnt_eq 5))
    (Finset.prod_nonneg fun k _ => by
      split_ifs
      · exact inAttachProb_nonneg _ _ _
      · exact mul_nonneg (outAttachProb_nonneg _ _ _) (inAttachProb_nonneg _ _ _)
      · exact outAttachProb_nonneg _ _ _
      · exact zero_le_one)

/-- Global likelihood maximality instantiated on `mleParams5 θ ω hn`: for any five-scenario
trajectory `ω`, horizon `n ≥ 1`, and fixed $(p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$,
`mleParams5 θ ω hn` achieves likelihood at least `hrnLikelihood5 θ ω n`. -/
theorem hrnLikelihood5_le_mleParams5 {ω : ℕ → HRNState} (hω : IsHRNTraj5 ω) {n : ℕ}
    (hn : 1 ≤ n) (θ : HRNParams5) :
    hrnLikelihood5 θ ω n ≤ hrnLikelihood5 (mleParams5 θ ω hn) ω n :=
  hrnLikelihood5_le_mle hω hn θ (mleParams5 θ ω hn)
    (mleParams5_alpha θ ω hn) (mleParams5_beta θ ω hn)
    (mleParams5_gamma θ ω hn) (mleParams5_xi θ ω hn)
    (mleParams5_p θ ω hn) (mleParams5_deltaIn θ ω hn) (mleParams5_deltaOut θ ω hn)

private theorem ae_tendsto_cesaro_of_condExp_zero {μ : Measure (ℕ → HRNState)}
    [IsProbabilityMeasure μ] (X : ℕ → (ℕ → HRNState) → ℝ)
    (hX_meas_piLE : ∀ k, Measurable[MeasureTheory.Filtration.piLE (k + 1)] (X k))
    (hX_abs : ∀ k ω, |X k ω| ≤ 1)
    (hce_X : ∀ n, μ[X n | MeasureTheory.Filtration.piLE n] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)) atTop (nhds 0) := by
  let S : ℕ → (ℕ → HRNState) → ℝ := fun n ω => ∑ k ∈ Finset.range n, X k ω
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  have hX_meas : ∀ k, Measurable (X k) := fun k => (hX_meas_piLE k).mono (ℱ.le (k + 1)) le_rfl
  have hS_meas_piLE : ∀ n, Measurable[ℱ n] (S n) := by
    intro n; induction n with
    | zero =>
      have : S 0 = fun _ => 0 := by funext ω; simp [S]
      rw [this]; exact measurable_const
    | succ n ih =>
      have hrew : S (n + 1) = fun ω => S n ω + X n ω := by
        funext ω; simp [S, Finset.sum_range_succ]
      rw [hrew]
      exact (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).add (hX_meas_piLE n)
  have hS_meas : ∀ n, Measurable (S n) := fun n => (hS_meas_piLE n).mono (ℱ.le n) le_rfl
  have hS_abs : ∀ n ω, |S n ω| ≤ n := fun n ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hX_abs k ω).trans
      (by simp))
  have hX_int : ∀ k, Integrable (X k) μ := fun k =>
    (integrable_const (1 : ℝ)).mono' (hX_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hX_abs k ω)
  have hS2_int : ∀ n, Integrable (fun ω => S n ω ^ 2) μ := fun n =>
    (integrable_const ((n : ℝ) ^ 2)).mono' ((hS_meas n).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_abs n ω) 2)
  have hS2_le : ∀ n, ∫ ω, S n ω ^ 2 ∂μ ≤ n := by
    intro n; induction n with
    | zero =>
      have : (fun ω => S 0 ω ^ 2) = fun _ => (0 : ℝ) := by funext ω; simp [S]
      simp [this]
    | succ n ih =>
      have hX2_bound : ∀ ω, X n ω ^ 2 ≤ 1 := fun ω => by
        rw [← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hX_abs n ω) 2
      have hX2_int : Integrable (fun ω => X n ω ^ 2) μ :=
        (integrable_const (1 : ℝ)).mono' ((hX_meas n).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hX2_bound ω)
      have hSX_int : Integrable (fun ω => S n ω * X n ω) μ :=
        (integrable_const (n : ℝ)).mono' ((hS_meas n).mul (hX_meas n)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hS_abs n ω) (hX_abs n ω) (abs_nonneg _) (Nat.cast_nonneg n)).trans_eq
              (mul_one _))
      have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n)
        (hS_meas_piLE n).stronglyMeasurable (hX_int n) (n : ℝ)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hS_abs n ω)
      have horth : ∫ ω, S n ω * X n ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le n)]
        have hae : μ[S n * X n | ℱ n] =ᵐ[μ] 0 := by
          filter_upwards [hpull, hce_X n] with ω h1 h2
          change μ[S n * X n | ℱ n] ω = 0
          rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
        change ∫ ω, μ[S n * X n | ℱ n] ω ∂μ = 0; rw [integral_congr_ae hae]; simp
      have hX2_le : ∫ ω, X n ω ^ 2 ∂μ ≤ 1 :=
        (integral_mono hX2_int (integrable_const 1) hX2_bound).trans_eq (by simp)
      have h12_int : Integrable (fun ω => S n ω ^ 2 + 2 * (S n ω * X n ω)) μ :=
        (hS2_int n).add (hSX_int.const_mul 2)
      have hpt : ∀ ω, S (n + 1) ω ^ 2 = (S n ω ^ 2 + 2 * (S n ω * X n ω)) + X n ω ^ 2 := by
        intro ω; have : S (n + 1) ω = S n ω + X n ω := by simp [S, Finset.sum_range_succ]
        rw [this]; ring
      simp_rw [hpt]
      rw [integral_add h12_int hX2_int,
        integral_add (hS2_int n) (hSX_int.const_mul 2), integral_const_mul, horth]
      push_cast; linarith
  have hsubseq : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      ∀ᶠ m : ℕ in atTop, |S (m ^ 2) ω| / ((m ^ 2 : ℕ) : ℝ) < 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let B : ℕ → Set (ℕ → HRNState) := fun m => {ω | ε ≤ |S (m ^ 2) ω| / ((m ^ 2 : ℕ) : ℝ)}
    have hsum_meas : (∑' m : ℕ, μ (B m)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (1 / ε ^ 2)).tsum_ofReal_ne_top
        (tsum_le_tsum fun m => ?_)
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
        have hprob : (ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2 * μ.real (B m) ≤ ((m ^ 2 : ℕ) : ℝ) :=
          ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
            (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
              (hS2_int (m ^ 2)) ((ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2))).trans (hS2_le (m ^ 2))
        exact ((le_div_iff₀' (by positivity)).mpr hprob).trans_eq
          (by push_cast; field_simp [hε.ne', hm_r.ne'])
    filter_upwards [ae_eventually_notMem hsum_meas] with ω hω
    filter_upwards [hω] with m hm
    simpa only [B, Set.mem_ofPred_eq, not_le] using hm
  filter_upwards [ae_all_iff.mpr hsubseq] with ω hω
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
    have hnum : |S n ω * ((m ^ 2 : ℕ) : ℝ) - (n : ℝ) * S (m ^ 2) ω| ≤ 4 * (m : ℝ) ^ 3 := by
      have hid : S n ω * ((m ^ 2 : ℕ) : ℝ) - (n : ℝ) * S (m ^ 2) ω =
          (S n ω - S (m ^ 2) ω) * ((m ^ 2 : ℕ) : ℝ) -
            S (m ^ 2) ω * ((n - m ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm2_le]; ring
      have hdn : ((n - m ^ 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hdiff_nat
      have h1 := mul_le_mul_of_nonneg_right hdiff_S hm2_r.le
      have h2 := mul_le_mul (hS_abs (m ^ 2) ω) hdn (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [hid]; refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hm2_r,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n - m ^ 2))]
      push_cast at h1 h2 ⊢; linarith
    have hm2_le_n : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm2_le
    rw [div_sub_div _ _ hn_r.ne' hm2_r.ne', abs_div, abs_of_pos (mul_pos hn_r hm2_r),
      div_le_div_iff₀ (mul_pos hn_r hm2_r) (by positivity : (0 : ℝ) < (m : ℝ))]
    push_cast at hnum ⊢; nlinarith
  have h4m : 4 / (m : ℝ) ≤ 4 / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) hk_pos
      (by exact_mod_cast (le_max_right _ _).trans hm_ge)
  have hm_sub := hM₀ m ((le_max_left _ _).trans hm_ge)
  rw [Real.dist_eq, sub_zero]
  have htri : |S n ω / (n : ℝ)| ≤
      |S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ)| +
        |S (m ^ 2) ω| / ((m ^ 2 : ℕ) : ℝ) := by
    have h1 := abs_add_le (S n ω / (n : ℝ) - S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ))
      (S (m ^ 2) ω / ((m ^ 2 : ℕ) : ℝ))
    rw [sub_add_cancel] at h1
    exact h1.trans_eq (by rw [abs_div, abs_of_pos hm2_r])
  linarith [show 4 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 5 * (1 / ((k : ℝ) + 1)) by ring]

private theorem sum_stepWeight5_scenario_ind (θ : HRNParams5) (s : HRNState) (j : ℕ) :
    (∑ c : StepChoice5 s, (stepWeight5 θ s c : ℝ) *
      if stepScenario5 s (applyStep5 s c) = j then (1 : ℝ) else 0) =
    if j = 1 then θ.alpha else if j = 2 then θ.beta else if j = 3 then θ.gamma
    else if j = 4 then θ.xi else if j = 5 then θ.eta else 0 := by
  have hin : ∑ i ∈ s.vertexSet.attach, inAttachProb θ.toAttachParams s i.1 = 1 :=
    (Finset.sum_attach s.vertexSet (inAttachProb θ.toAttachParams s)).trans (sum_inAttachProb _ _)
  have hout : ∑ i ∈ s.vertexSet.attach, outAttachProb θ.toAttachParams s i.1 = 1 :=
    (Finset.sum_attach s.vertexSet (outAttachProb θ.toAttachParams s)).trans (sum_outAttachProb _ _)
  rw [sum_stepChoice5 s]
  simp only [stepScenario5_applyStep5_sc1, stepScenario5_applyStep5_sc2,
    stepScenario5_applyStep5_sc3, stepScenario5_applyStep5_sc4, stepScenario5_applyStep5_sc5,
    coe_stepWeight5_sc1, coe_stepWeight5_sc2, coe_stepWeight5_sc3,
    coe_stepWeight5_sc4, coe_stepWeight5_sc5]
  rcases eq_or_ne j 1 with rfl | hj1
  · norm_num; rw [← Finset.mul_sum, hin, mul_one]
  · rcases eq_or_ne j 2 with rfl | hj2
    · norm_num; simp_rw [mul_assoc, ← Finset.mul_sum, hin, mul_one]; rw [hout, mul_one]
    · rcases eq_or_ne j 3 with rfl | hj3
      · norm_num; rw [← Finset.mul_sum, hout, mul_one]
      · rcases eq_or_ne j 4 with rfl | hj4
        · norm_num
        · rcases eq_or_ne j 5 with rfl | hj5
          · norm_num
          · simp [hj1.symm, hj2.symm, hj3.symm, hj4.symm, hj5.symm, hj1, hj2, hj3, hj4, hj5]

private theorem ae_tendsto_scenario5_freq (θ : HRNParams5) (j : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw5 θ),
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * scen5Count ω n j) atTop
        (nhds (if j = 1 then θ.alpha else if j = 2 then θ.beta else if j = 3 then θ.gamma
          else if j = 4 then θ.xi else if j = 5 then θ.eta else 0)) := by
  let q : ℝ := if j = 1 then θ.alpha else if j = 2 then θ.beta else if j = 3 then θ.gamma
    else if j = 4 then θ.xi else if j = 5 then θ.eta else 0
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let X : ℕ → (ℕ → HRNState) → ℝ := fun k ω =>
    (if stepScenario5 (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0) - q
  have hcoord : ∀ k, Measurable[ℱ k] (fun ω : ℕ → HRNState => ω k) := fun k _ hs =>
    MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) k hs
  have hmeas_ind : ∀ k, Measurable[ℱ (k + 1)] (fun ω : ℕ → HRNState =>
      if stepScenario5 (ω k) (ω (k + 1)) = j then (1 : ℝ) else 0) := fun k =>
    (measurable_of_countable (fun p : HRNState × HRNState =>
      if stepScenario5 p.1 p.2 = j then (1 : ℝ) else 0)).comp
      (((hcoord k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hcoord (k + 1)))
  have hX_meas : ∀ k, Measurable[ℱ (k + 1)] (X k) := fun k => (hmeas_ind k).sub measurable_const
  have hX_abs : ∀ k ω, |X k ω| ≤ 1 := by
    intro k ω; dsimp only [X, q]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [θ.alpha_nonneg, θ.beta_nonneg, θ.gamma_nonneg, θ.xi_nonneg, θ.eta_nonneg,
        θ.sum_scenarios]
  have hce_X : ∀ n, (hrnPathLaw5 θ)[X n | ℱ n] =ᵐ[hrnPathLaw5 θ] 0 := by
    intro n
    let g : HRNState → HRNState → ℝ := fun s s' => if stepScenario5 s s' = j then 1 else 0
    have hce := condExp_piLE_step5 θ n g ⟨1, fun s s' => by dsimp only [g]; split_ifs <;> norm_num⟩
    have hind_int : Integrable (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) (hrnPathLaw5 θ) :=
      (integrable_const (1 : ℝ)).mono'
        ((hmeas_ind n).mono (ℱ.le (n + 1)) le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun ω => by dsimp only [g]; split_ifs <;> simp)
    have hsub := condExp_sub hind_int (integrable_const q) (ℱ n)
    have hconst : (hrnPathLaw5 θ)[fun _ : ℕ → HRNState => q | ℱ n] = fun _ => q :=
      condExp_const (ℱ.le n) q
    filter_upwards [hce, hsub] with ω h1 h2
    change (hrnPathLaw5 θ)[(fun ω => g (ω n) (ω (n + 1))) - fun _ => q | ℱ n] ω = 0
    rw [h2, Pi.sub_apply, h1, hconst, sum_stepWeight5_scenario_ind θ (ω n) j]
    dsimp only [q]; ring
  filter_upwards [ae_tendsto_cesaro_of_condExp_zero X hX_meas hX_abs hce_X] with ω hω
  have hshift := hω.add_const q; rw [zero_add] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [X, scen5Count]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne]; ring

/-- Strong consistency of $\hat{\alpha}^{\mathrm{MLE}}$ in the five-scenario model. -/
theorem mleAlpha5_tendsto_ae (θ : HRNParams5) :
    ∀ᵐ ω ∂(hrnPathLaw5 θ), Tendsto (mleAlpha5 ω) atTop (nhds θ.alpha) :=
  ae_tendsto_scenario5_freq θ 1

/-- Strong consistency of $\hat{\beta}^{\mathrm{MLE}}$ in the five-scenario model. -/
theorem mleBeta5_tendsto_ae (θ : HRNParams5) :
    ∀ᵐ ω ∂(hrnPathLaw5 θ), Tendsto (mleBeta5 ω) atTop (nhds θ.beta) :=
  ae_tendsto_scenario5_freq θ 2

/-- Strong consistency of $\hat{\gamma}^{\mathrm{MLE}}$ in the five-scenario model. -/
theorem mleGamma5_tendsto_ae (θ : HRNParams5) :
    ∀ᵐ ω ∂(hrnPathLaw5 θ), Tendsto (mleGamma5 ω) atTop (nhds θ.gamma) :=
  ae_tendsto_scenario5_freq θ 3

/-- Strong consistency of $\hat{\xi}^{\mathrm{MLE}}$ in the five-scenario model. -/
theorem mleXi_tendsto_ae (θ : HRNParams5) :
    ∀ᵐ ω ∂(hrnPathLaw5 θ), Tendsto (mleXi ω) atTop (nhds θ.xi) :=
  ae_tendsto_scenario5_freq θ 4

/-- Strong consistency of $\hat{\eta}^{\mathrm{MLE}}$ in the five-scenario model. -/
theorem mleEta_tendsto_ae (θ : HRNParams5) :
    ∀ᵐ ω ∂(hrnPathLaw5 θ), Tendsto (mleEta ω) atTop (nhds θ.eta) :=
  ae_tendsto_scenario5_freq θ 5

private def scoreDeltaOfPred5 (deg : HRNState → HRNState → ℕ) (p δ : ℝ) (ω : ℕ → HRNState)
    (n : ℕ) (P : HRNState → HRNState → Bool) : ℝ :=
  (∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      ((ω k).vertexCount : ℝ) /
        ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
          (1 - p) * ((k : ℝ) + 1))
    else 0) -
  (∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * δ)
    else 0)

private def scorePOneOfPred5 (deg : HRNState → HRNState → ℕ) (p δ : ℝ) (ω : ℕ → HRNState)
    (n : ℕ) (P : HRNState → HRNState → Bool) : ℝ :=
  ∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      ((deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)) /
        ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
          (1 - p) * ((k : ℝ) + 1))
    else 0

/-- Exact $\delta_{\mathrm{in}}$-score function in the five-scenario real-data model. -/
def scoreDeltaIn5 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scoreDeltaOfPred5 (fun s s' => s.inDegree (addedEdge s').2) θ.p θ.deltaIn ω n isScen5_12

/-- Exact $\delta_{\mathrm{out}}$-score function in the five-scenario real-data model. -/
def scoreDeltaOut5 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scoreDeltaOfPred5 (fun s s' => s.outDegree (addedEdge s').1) θ.p θ.deltaOut ω n isScen5_23

/-- Exact $p$-score function in the five-scenario real-data model. -/
def scoreP5 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scorePOneOfPred5 (fun s s' => s.inDegree (addedEdge s').2) θ.p θ.deltaIn ω n isScen5_12 +
  scorePOneOfPred5 (fun s s' => s.outDegree (addedEdge s').1) θ.p θ.deltaOut ω n isScen5_23

private theorem hasDerivAt_log_affine5 (a b x : ℝ) (hpos : 0 < a * x + b) :
    HasDerivAt (fun t : ℝ => Real.log (a * t + b)) (a / (a * x + b)) x := by
  have haff : HasDerivAt (fun t : ℝ => a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp : HasDerivAt (Real.log ∘ fun t : ℝ => a * t + b) ((a * x + b)⁻¹ * a) x :=
    (Real.hasDerivAt_log hpos.ne').comp x haff
  exact hcomp.congr_deriv (by rw [div_eq_mul_inv, mul_comm])

private theorem hasDerivAt_sum_ite_log_affine (n : ℕ) (P : ℕ → Bool) (a b : ℕ → ℝ) (x : ℝ)
    (f : ℝ → ℕ → ℝ) (df : ℕ → ℝ)
    (hpos : ∀ k < n, P k = true → 0 < a k * x + b k)
    (hf : ∀ t k, Real.log (a k * t + b k) = f t k)
    (hdf : ∀ k, a k / (a k * x + b k) = df k) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range n, if P k then f t k else 0)
      (∑ k ∈ Finset.range n, if P k then df k else 0) x := by
  refine HasDerivAt.fun_sum fun k hk => ?_
  by_cases hP : P k
  · simp only [hP, ite_true, ← hf, ← hdf]
    exact hasDerivAt_log_affine5 (a k) (b k) x (hpos k (Finset.mem_range.mp hk) hP)
  · simp only [hP]; exact hasDerivAt_const x 0

private theorem hasDerivAt_attachLogSum5_delta (deg : HRNState → HRNState → ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (ω : ℕ → HRNState) (n : ℕ)
    (P : HRNState → HRNState → Bool) :
    HasDerivAt (fun x : ℝ => attachLogSum5 deg p x ω n P)
      (scoreDeltaOfPred5 deg p δ ω n P) δ := by
  let a₁ : ℕ → ℝ := fun k => ((ω k).vertexCount : ℝ)
  let b₁ : ℕ → ℝ := fun k =>
    p * (deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) + (1 - p) * ((k : ℝ) + 1)
  have h1 := hasDerivAt_sum_ite_log_affine n (fun k => P (ω k) (ω (k + 1))) a₁ b₁ δ
    (fun t k => Real.log ((p * (deg (ω k) (ω (k + 1)) : ℝ) + t) * ((ω k).vertexCount : ℝ) +
      (1 - p) * ((k : ℝ) + 1)))
    (fun k => ((ω k).vertexCount : ℝ) /
      ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
        (1 - p) * ((k : ℝ) + 1)))
    (fun k _ _ => by
      have := attachNum5_pos_eq hp0 hp1 hδ (ω k) (deg (ω k) (ω (k + 1))) k
      dsimp only [a₁, b₁]; linarith)
    (fun t k => by dsimp only [a₁, b₁]; ring_nf)
    (fun k => by dsimp only [a₁, b₁]; ring_nf)
  let a₂ : ℕ → ℝ := fun k => ((ω k).vertexCount : ℝ) ^ 2
  let b₂ : ℕ → ℝ := fun k => ((k : ℝ) + 1) * ((ω k).vertexCount : ℝ)
  have h2 := hasDerivAt_sum_ite_log_affine n (fun k => P (ω k) (ω (k + 1))) a₂ b₂ δ
    (fun t k =>
      Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) + ((ω k).vertexCount : ℝ) ^ 2 * t))
    (fun k => ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * δ))
    (fun k _ _ => by
      have hv : 0 < ((ω k).vertexCount : ℝ) := Nat.cast_pos.mpr (ω k).vertexCount_pos
      dsimp only [a₂, b₂]; positivity)
    (fun t k => by dsimp only [a₂, b₂]; ring_nf)
    (fun k => by
      dsimp only [a₂, b₂]
      have hv : ((ω k).vertexCount : ℝ) ≠ 0 := (Nat.cast_pos.mpr (ω k).vertexCount_pos).ne'
      have hd : ((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * δ ≠ 0 := by positivity
      field_simp [hv, hd]; ring)
  exact h1.sub h2

private theorem hasDerivAt_attachLogSum5_p (deg : HRNState → HRNState → ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (ω : ℕ → HRNState) (n : ℕ)
    (P : HRNState → HRNState → Bool) :
    HasDerivAt (fun x : ℝ => attachLogSum5 deg x δ ω n P) (scorePOneOfPred5 deg p δ ω n P) p := by
  let a : ℕ → ℝ := fun k =>
    (deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)
  let b : ℕ → ℝ := fun k => δ * ((ω k).vertexCount : ℝ) + ((k : ℝ) + 1)
  have h1 := hasDerivAt_sum_ite_log_affine n (fun k => P (ω k) (ω (k + 1))) a b p
    (fun t k => Real.log ((t * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
      (1 - t) * ((k : ℝ) + 1)))
    (fun k => ((deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)) /
      ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
        (1 - p) * ((k : ℝ) + 1)))
    (fun k _ _ => by
      have := attachNum5_pos_eq hp0 hp1 hδ (ω k) (deg (ω k) (ω (k + 1))) k
      dsimp only [a, b]; linarith)
    (fun t k => by dsimp only [a, b]; ring_nf)
    (fun k => by dsimp only [a, b]; ring_nf)
  exact (h1.sub (hasDerivAt_const p (∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) + ((ω k).vertexCount : ℝ) ^ 2 * δ)
    else 0))).congr_deriv (sub_zero _)

/-- Exact $\delta_{\mathrm{in}}$-derivative of `hrnLogLikelihood5`. -/
theorem hasDerivAt_hrnLogLikelihood5_deltaIn (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => if hx : 0 < x then
        hrnLogLikelihood5 { θ with deltaIn := x, deltaIn_pos := hx } ω n else 0)
      (scoreDeltaIn5 θ ω n) θ.deltaIn := by
  have hd := hasDerivAt_attachLogSum5_delta (fun s s' => s.inDegree (addedEdge s').2)
    θ.p_nonneg θ.p_le_one θ.deltaIn_pos ω n isScen5_12
  have htot := (((hasDerivAt_const θ.deltaIn (scenLogSum5 θ ω n)).add hd).add
    (hasDerivAt_const θ.deltaIn
      (attachLogSum5 (fun s s' => s.outDegree (addedEdge s').1) θ.p θ.deltaOut ω n isScen5_23)))
    |>.congr_deriv (by simp only [zero_add, add_zero]; rfl)
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds θ.deltaIn_pos] with x hx
  simp only [hx, ↓reduceDIte, hrnLogLikelihood5, scenLogSum5, Pi.add_apply]

/-- Exact $\delta_{\mathrm{out}}$-derivative of `hrnLogLikelihood5`. -/
theorem hasDerivAt_hrnLogLikelihood5_deltaOut (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => if hx : 0 < x then
        hrnLogLikelihood5 { θ with deltaOut := x, deltaOut_pos := hx } ω n else 0)
      (scoreDeltaOut5 θ ω n) θ.deltaOut := by
  have hd := hasDerivAt_attachLogSum5_delta (fun s s' => s.outDegree (addedEdge s').1)
    θ.p_nonneg θ.p_le_one θ.deltaOut_pos ω n isScen5_23
  have htot := ((hasDerivAt_const θ.deltaOut (scenLogSum5 θ ω n +
    attachLogSum5 (fun s s' => s.inDegree (addedEdge s').2) θ.p θ.deltaIn ω n isScen5_12)).add
    hd).congr_deriv (zero_add _)
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds θ.deltaOut_pos] with x hx
  simp only [hx, ↓reduceDIte, hrnLogLikelihood5, scenLogSum5, Pi.add_apply]

/-- Exact $p$-derivative of `hrnLogLikelihood5` on `Set.Icc 0 1`. -/
theorem hasDerivWithinAt_hrnLogLikelihood5_p (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivWithinAt
      (fun x : ℝ => if hx : 0 ≤ x ∧ x ≤ 1 then
        hrnLogLikelihood5 { θ with p := x, p_nonneg := hx.1, p_le_one := hx.2 } ω n else 0)
      (scoreP5 θ ω n) (Set.Icc 0 1) θ.p := by
  have hd1 := hasDerivAt_attachLogSum5_p (fun s s' => s.inDegree (addedEdge s').2)
    θ.p_nonneg θ.p_le_one θ.deltaIn_pos ω n isScen5_12
  have hd2 := hasDerivAt_attachLogSum5_p (fun s s' => s.outDegree (addedEdge s').1)
    θ.p_nonneg θ.p_le_one θ.deltaOut_pos ω n isScen5_23
  have htot := (((hasDerivAt_const θ.p (scenLogSum5 θ ω n)).add hd1).add hd2).congr_deriv
    (by simp only [zero_add]; rfl)
  refine htot.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · simp only [hx.1, hx.2, and_self, ↓reduceDIte, hrnLogLikelihood5, scenLogSum5, Pi.add_apply]
  · simp only [θ.p_nonneg, θ.p_le_one, and_self, ↓reduceDIte, hrnLogLikelihood5, scenLogSum5,
      Pi.add_apply]

/-- Exact $p$-derivative of `hrnLogLikelihood5` for interior $p \in (0, 1)$. -/
theorem hasDerivAt_hrnLogLikelihood5_p (θ : HRNParams5) (hp0 : 0 < θ.p) (hp1 : θ.p < 1)
    (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => if hx : 0 ≤ x ∧ x ≤ 1 then
        hrnLogLikelihood5 { θ with p := x, p_nonneg := hx.1, p_le_one := hx.2 } ω n else 0)
      (scoreP5 θ ω n) θ.p :=
  (hasDerivWithinAt_hrnLogLikelihood5_p θ ω n).hasDerivAt (Icc_mem_nhds hp0 hp1)

/-- Invariance of the $(p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}})$ score functions under
Scenarios 4 and 5: any transition with $J_{n+1} \in \{4, 5\}$ leaves `scoreDeltaIn5`,
`scoreDeltaOut5`, and `scoreP5` unchanged. -/
theorem score_p_delta_invariant_under_scenarios45 (θ : HRNParams5) (ω : ℕ → HRNState) (n : ℕ)
    (h45 : stepScenario5 (ω n) (ω (n + 1)) = 4 ∨ stepScenario5 (ω n) (ω (n + 1)) = 5) :
    scoreDeltaIn5 θ ω (n + 1) = scoreDeltaIn5 θ ω n ∧
    scoreDeltaOut5 θ ω (n + 1) = scoreDeltaOut5 θ ω n ∧
    scoreP5 θ ω (n + 1) = scoreP5 θ ω n := by
  have h12 : isScen5_12 (ω n) (ω (n + 1)) = false := by
    simp only [isScen5_12, decide_eq_false_iff_not]; omega
  have h23 : isScen5_23 (ω n) (ω (n + 1)) = false := by
    simp only [isScen5_23, decide_eq_false_iff_not]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp [scoreDeltaIn5, scoreDeltaOfPred5, Finset.sum_range_succ, h12]
  · simp [scoreDeltaOut5, scoreDeltaOfPred5, Finset.sum_range_succ, h23]
  · simp [scoreP5, scorePOneOfPred5, Finset.sum_range_succ, h12, h23]

end
end arxiv_2101_04611
end Papers
