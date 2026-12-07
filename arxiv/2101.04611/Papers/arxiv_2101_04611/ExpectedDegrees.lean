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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected In- and Out-Degrees in Directed Hybrid Random Networks

This module formalizes the one-step conditional degree distributions and expectations, the
deterministic-time shifted-degree recurrence, and the uniform polynomial growth bounds for expected
in-degrees and out-degrees in directed hybrid random networks (Theorem 1, `\label{thm:focus}`,
of Wang and Zhang) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».condExp_inDegree_inc_piLE`,
  `Papers.«arxiv-2101.04611».condExp_outDegree_inc_piLE`,
  `Papers.«arxiv-2101.04611».condExp_indicator_inDegree_inc_piLE`,
  `Papers.«arxiv-2101.04611».condExp_indicator_outDegree_inc_piLE`,
  `Papers.«arxiv-2101.04611».condExp_inDegree_succ_piLE`,
  `Papers.«arxiv-2101.04611».condExp_outDegree_succ_piLE`: one-step conditional increments,
  conditional attachment probabilities, and conditional degree expectations with respect to the
  natural filtration `MeasureTheory.Filtration.piLE`.
* `Papers.«arxiv-2101.04611».shiftedInDegInd`,
  `Papers.«arxiv-2101.04611».inDegree_le_shiftedInDegInd`,
  `Papers.«arxiv-2101.04611».shiftedInDegInd_le_on_traj`,
  `Papers.«arxiv-2101.04611».condExp_shiftedInDegInd_piLE`: deterministic-time shifted in-degree
  indicator observable
  $(D_i^{\mathrm{in}}(t) + \tilde{\delta}_{\mathrm{in}}) \mathbf{1}_{i \le |V_t|}$
  and its exact one-step conditional expectation identity.
* `Papers.«arxiv-2101.04611».exists_bound_integral_shiftedInDegInd_div_rpow`,
  `Papers.«arxiv-2101.04611».exists_bound_integral_inDegree_div_rpow`,
  `Papers.«arxiv-2101.04611».exists_bound_integral_outDegree_div_rpow`,
  `Papers.«arxiv-2101.04611».thm_focus`: uniform $O(n^{C_1})$ and $O(n^{C_2})$ upper bounds on
  expected in-degrees and out-degrees across all vertex indices $i \ge 1$ and steps $n \ge 1$.

## Source correspondence

* Section 3 (`\label{Sec:degdist}`),
  Equations `\eqref{eq:indegconddist}`–`\eqref{eq:outdegconddist}`,
  and Section 3.1 (`\label{thm:focus}`) in `HRN-arxiv.tex`
  (`arXiv:2101.04611v2`).
* Appendix A (`\label{sec:appthm1}`), Equation `\eqref{eq:indegcondexp}` and shifted-degree
  recurrence, proved here via the deterministic-time shifted indicator observable
  `shiftedInDegInd` to obtain a uniform bound across all $i \ge 1$ without random time-shift
  variance accumulation.

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### One-Step Conditional Increments and Conditional Expectations -/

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

private theorem sum_stepChoice_applyStep (s : HRNState) {M : Type*} [AddCommMonoid M]
    (f : StepChoice s → M) :
    ∑ c : StepChoice s, f c =
      (∑ i : ↥s.vertexSet, f (.sc1 i)) +
      (∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, f (.sc2 j i)) +
      (∑ j : ↥s.vertexSet, f (.sc3 j)) := by
  rw [Fintype.sum_equiv (stepChoiceEquiv s) f
    (fun x => f ((stepChoiceEquiv s).symm x)) (fun c => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [stepChoiceEquiv, Equiv.coe_fn_symm_mk, add_assoc]

private theorem sum_subtype_ite_eq {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (i : α) :
    ∑ x : ↥S, f x.1 * (if x.1 = i then 1 else 0) = if i ∈ S then f i else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left_iff.mpr (fun h => absurd hi h)]
    rw [Finset.sum_eq_single ⟨i, hi⟩
      (fun x _ hx => by
        have hne : x.1 ≠ i := fun h => hx (Subtype.ext h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x.1 ≠ i := fun h => hi (h ▸ x.2)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]

private theorem sum_stepWeight_sc1 (θ : HRNParams) (s : HRNState) :
    ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc1 i) : ℝ) = θ.alpha := by
  simp only [coe_stepWeight_sc1, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb, mul_one]

private theorem sum_stepWeight_sc2 (θ : HRNParams) (s : HRNState) :
    ∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, (stepWeight θ s (.sc2 j i) : ℝ) = θ.beta := by
  simp only [coe_stepWeight_sc2, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb]
  simp only [mul_one]
  rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]

private theorem sum_stepWeight_sc3 (θ : HRNParams) (s : HRNState) :
    ∑ j : ↥s.vertexSet, (stepWeight θ s (.sc3 j) : ℝ) = θ.gamma := by
  simp only [coe_stepWeight_sc3, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]

private theorem sum_stepWeight_sc1_inAttach_ite (θ : HRNParams) (s : HRNState) (i : ℕ) :
    ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc1 k) : ℝ) * (if k.1 = i then 1 else 0) =
      if i ∈ s.vertexSet then θ.alpha * inAttachProb θ s i else 0 := by
  simp only [coe_stepWeight_sc1, mul_assoc, ← Finset.mul_sum,
    sum_subtype_ite_eq s.vertexSet (inAttachProb θ s) i]
  split_ifs <;> ring

private theorem sum_stepWeight_sc2_inAttach_ite (θ : HRNParams) (s : HRNState) (i : ℕ) :
    ∑ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet,
        (stepWeight θ s (.sc2 j k) : ℝ) * (if k.1 = i then 1 else 0) =
      if i ∈ s.vertexSet then θ.beta * inAttachProb θ s i else 0 := by
  have hinner : ∀ j : ↥s.vertexSet,
      ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc2 j k) : ℝ) * (if k.1 = i then 1 else 0) =
        θ.beta * outAttachProb θ s j.1 *
          (if i ∈ s.vertexSet then inAttachProb θ s i else 0) := by
    intro j
    simp only [coe_stepWeight_sc2, mul_assoc, ← Finset.mul_sum,
      sum_subtype_ite_eq s.vertexSet (inAttachProb θ s) i]
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
  split_ifs <;> ring

private theorem sum_stepWeight_sc2_outAttach_ite (θ : HRNParams) (s : HRNState) (i : ℕ) :
    ∑ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet,
        (stepWeight θ s (.sc2 j k) : ℝ) * (if j.1 = i then 1 else 0) =
      if i ∈ s.vertexSet then θ.beta * outAttachProb θ s i else 0 := by
  have hinner : ∀ j : ↥s.vertexSet,
      ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc2 j k) : ℝ) * (if j.1 = i then 1 else 0) =
        θ.beta * (outAttachProb θ s j.1 * (if j.1 = i then 1 else 0)) := by
    intro j
    have hrew : ∀ k : ↥s.vertexSet,
        (stepWeight θ s (.sc2 j k) : ℝ) * (if j.1 = i then 1 else 0) =
          (θ.beta * (outAttachProb θ s j.1 * (if j.1 = i then 1 else 0))) *
            inAttachProb θ s k.1 := by
      intro k; simp only [coe_stepWeight_sc2]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb, mul_one]
  simp_rw [hinner, ← Finset.mul_sum, sum_subtype_ite_eq s.vertexSet (outAttachProb θ s) i]
  split_ifs <;> ring

private theorem sum_stepWeight_sc3_outAttach_ite (θ : HRNParams) (s : HRNState) (i : ℕ) :
    ∑ j : ↥s.vertexSet, (stepWeight θ s (.sc3 j) : ℝ) * (if j.1 = i then 1 else 0) =
      if i ∈ s.vertexSet then θ.gamma * outAttachProb θ s i else 0 := by
  simp only [coe_stepWeight_sc3, mul_assoc, ← Finset.mul_sum,
    sum_subtype_ite_eq s.vertexSet (outAttachProb θ s) i]
  split_ifs <;> ring

private theorem condExp_piLE_step_of_traj (θ : HRNParams) (n : ℕ) (g : HRNState → HRNState → ℝ)
    (hg_bdd : ∃ C : ℝ, ∀ s s', s.edges.length = n + 1 → s'.edges.length = n + 2 → |g s s'| ≤ C) :
    (hrnPathLaw θ)[fun ω => g (ω n) (ω (n + 1)) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw θ]
      fun ω => ∑ c : StepChoice (ω n),
        (stepWeight θ (ω n) c : ℝ) * g (ω n) (applyStep (ω n) c) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let g' : HRNState → HRNState → ℝ :=
    fun s s' => if s.edges.length = n + 1 ∧ s'.edges.length = n + 2 then g s s' else 0
  have hg'_bdd : ∃ C' : ℝ, ∀ s s', |g' s s'| ≤ C' := by
    refine ⟨|C| + 1, fun s s' => ?_⟩
    dsimp only [g']
    split_ifs with h
    · exact (hC s s' h.1 h.2).trans ((le_abs_self C).trans (by linarith))
    · simp only [abs_zero]; positivity
  have hce := condExp_piLE_step θ n g' hg'_bdd
  have hae_eq : (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) =ᵐ[hrnPathLaw θ]
      fun ω => g' (ω n) (ω (n + 1)) := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    dsimp only [g']
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hω.edges_length n, hω.edges_length (n + 1)⟩ h)]
  refine (condExp_congr_ae hae_eq).trans ?_
  filter_upwards [hce, ae_isHRNTraj θ] with ω hω_ce hω_traj
  refine hω_ce.trans (Finset.sum_congr rfl fun c _ => ?_)
  dsimp only [g']
  rw [ite_eq_left_iff.mpr (fun h => absurd
    ⟨hω_traj.edges_length n,
      (edges_length_applyStep (ω n) c).trans (by rw [hω_traj.edges_length n])⟩ h)]

private theorem sum_stepWeight_inDegree_inc (θ : HRNParams) (s : HRNState) (i : ℕ) :
    ∑ c : StepChoice s,
        (stepWeight θ s c : ℝ) * (((applyStep s c).inDegree i : ℝ) - (s.inDegree i : ℝ)) =
      if i ∈ s.vertexSet then (θ.alpha + θ.beta) * inAttachProb θ s i
      else if i = s.vertexCount + 1 then θ.gamma
      else 0 := by
  rw [sum_stepChoice_applyStep]
  have h1 : ∀ k : ↥s.vertexSet, (((applyStep s (.sc1 k)).inDegree i : ℝ) - (s.inDegree i : ℝ)) =
      if k.1 = i then 1 else 0 := fun k => by
    simp only [inDegree_applyStep_sc1, Nat.cast_add]; split_ifs <;> simp
  have h2 : ∀ j k : ↥s.vertexSet, (((applyStep s (.sc2 j k)).inDegree i : ℝ) - (s.inDegree i : ℝ)) =
      if k.1 = i then 1 else 0 := fun j k => by
    simp only [inDegree_applyStep_sc2, Nat.cast_add]; split_ifs <;> simp
  have h3 : ∀ j : ↥s.vertexSet, (((applyStep s (.sc3 j)).inDegree i : ℝ) - (s.inDegree i : ℝ)) =
      if s.vertexCount + 1 = i then 1 else 0 := fun j => by
    simp only [inDegree_applyStep_sc3, Nat.cast_add]; split_ifs <;> simp
  simp_rw [h1, h2, h3, sum_stepWeight_sc1_inAttach_ite, sum_stepWeight_sc2_inAttach_ite,
    ← Finset.sum_mul, sum_stepWeight_sc3]
  by_cases hi : i ∈ s.vertexSet
  · have hne : s.vertexCount + 1 ≠ i := by
      have := (HRNState.mem_vertexSet_iff s i).mp hi; omega
    simp [hi, hne, add_mul]
  · by_cases heq : i = s.vertexCount + 1
    · subst heq; simp [hi]
    · simp [hi, heq, Ne.symm heq]

private theorem sum_stepWeight_outDegree_inc (θ : HRNParams) (s : HRNState) (i : ℕ) :
    ∑ c : StepChoice s,
        (stepWeight θ s c : ℝ) * (((applyStep s c).outDegree i : ℝ) - (s.outDegree i : ℝ)) =
      if i ∈ s.vertexSet then (θ.beta + θ.gamma) * outAttachProb θ s i
      else if i = s.vertexCount + 1 then θ.alpha
      else 0 := by
  rw [sum_stepChoice_applyStep]
  have h1 : ∀ k : ↥s.vertexSet, (((applyStep s (.sc1 k)).outDegree i : ℝ) - (s.outDegree i : ℝ)) =
      if s.vertexCount + 1 = i then 1 else 0 := fun k => by
    simp only [outDegree_applyStep_sc1, Nat.cast_add]; split_ifs <;> simp
  have h2 : ∀ j k : ↥s.vertexSet,
      (((applyStep s (.sc2 j k)).outDegree i : ℝ) - (s.outDegree i : ℝ)) =
        if j.1 = i then 1 else 0 := fun j k => by
    simp only [outDegree_applyStep_sc2, Nat.cast_add]; split_ifs <;> simp
  have h3 : ∀ j : ↥s.vertexSet, (((applyStep s (.sc3 j)).outDegree i : ℝ) - (s.outDegree i : ℝ)) =
      if j.1 = i then 1 else 0 := fun j => by
    simp only [outDegree_applyStep_sc3, Nat.cast_add]; split_ifs <;> simp
  simp_rw [h1, h2, h3, sum_stepWeight_sc2_outAttach_ite, sum_stepWeight_sc3_outAttach_ite,
    ← Finset.sum_mul, sum_stepWeight_sc1]
  by_cases hi : i ∈ s.vertexSet
  · have hne : s.vertexCount + 1 ≠ i := by
      have := (HRNState.mem_vertexSet_iff s i).mp hi; omega
    simp [hi, hne, add_mul]
  · by_cases heq : i = s.vertexCount + 1
    · subst heq; simp [hi]
    · simp [hi, heq, Ne.symm heq]

private lemma condExp_degree_inc_bdd (deg : HRNState → ℕ) (hdeg : ∀ s, deg s ≤ s.edges.length)
    (n : ℕ) :
    ∃ C : ℝ, ∀ s s' : HRNState,
      s.edges.length = n + 1 → s'.edges.length = n + 2 →
        |((deg s' : ℝ) - (deg s : ℝ))| ≤ C := by
  refine ⟨(n : ℝ) + 2, fun s s' hs hs' => ?_⟩
  have h1 : (deg s : ℝ) ≤ (n : ℝ) + 1 := by
    have := hdeg s; rw [hs] at this; exact_mod_cast this
  have h2 : (deg s' : ℝ) ≤ (n : ℝ) + 2 := by
    have := hdeg s'; rw [hs'] at this; exact_mod_cast this
  have h1_nn : (0 : ℝ) ≤ deg s := Nat.cast_nonneg _
  have h2_nn : (0 : ℝ) ≤ deg s' := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- One-step conditional expectation of the in-degree increment
$D_i^{\mathrm{in}}(n+1) - D_i^{\mathrm{in}}(n)$ given the natural filtration $\mathcal{F}_n$. -/
theorem condExp_inDegree_inc_piLE (θ : HRNParams) (n i : ℕ) :
    (hrnPathLaw θ)[fun ω => ((ω (n + 1)).inDegree i : ℝ) - ((ω n).inDegree i : ℝ) |
        MeasureTheory.Filtration.piLE n] =ᵐ[hrnPathLaw θ]
      fun ω =>
        if i ∈ (ω n).vertexSet then (θ.alpha + θ.beta) * inAttachProb θ (ω n) i
        else if i = (ω n).vertexCount + 1 then θ.gamma
        else 0 := by
  filter_upwards [condExp_piLE_step_of_traj θ n
    (fun s s' => (s'.inDegree i : ℝ) - (s.inDegree i : ℝ))
    (condExp_degree_inc_bdd (fun s => s.inDegree i) (fun s => s.inDegree_le_edges_length i) n)]
    with ω hω
  exact hω.trans (sum_stepWeight_inDegree_inc θ (ω n) i)

/-- One-step conditional expectation of the out-degree increment
$D_i^{\mathrm{out}}(n+1) - D_i^{\mathrm{out}}(n)$ given the natural filtration $\mathcal{F}_n$. -/
theorem condExp_outDegree_inc_piLE (θ : HRNParams) (n i : ℕ) :
    (hrnPathLaw θ)[fun ω => ((ω (n + 1)).outDegree i : ℝ) - ((ω n).outDegree i : ℝ) |
        MeasureTheory.Filtration.piLE n] =ᵐ[hrnPathLaw θ]
      fun ω =>
        if i ∈ (ω n).vertexSet then (θ.beta + θ.gamma) * outAttachProb θ (ω n) i
        else if i = (ω n).vertexCount + 1 then θ.alpha
        else 0 := by
  filter_upwards [condExp_piLE_step_of_traj θ n
    (fun s s' => (s'.outDegree i : ℝ) - (s.outDegree i : ℝ))
    (condExp_degree_inc_bdd (fun s => s.outDegree i) (fun s => s.outDegree_le_edges_length i) n)]
    with ω hω
  exact hω.trans (sum_stepWeight_outDegree_inc θ (ω n) i)

/-- Conditional probability that the in-degree of node `i` increases by `1` at step `n + 1` given
the history $\mathcal{F}_n$, matching the hybrid preferential/uniform attachment formula for
$i \in V_n$. -/
theorem condExp_indicator_inDegree_inc_piLE (θ : HRNParams) (n i : ℕ) :
    (hrnPathLaw θ)[
        {ω : ℕ → HRNState | (ω (n + 1)).inDegree i - (ω n).inDegree i = 1}.indicator
          (fun _ => (1 : ℝ)) |
        MeasureTheory.Filtration.piLE n] =ᵐ[hrnPathLaw θ]
      fun ω =>
        if i ∈ (ω n).vertexSet then
          (θ.alpha + θ.beta) *
            (θ.p * ((((ω n).inDegree i : ℝ) + θ.deltaIn) /
              ∑ k ∈ (ω n).vertexSet, (((ω n).inDegree k : ℝ) + θ.deltaIn)) +
            (1 - θ.p) * (1 / ((ω n).vertexCount : ℝ)))
        else if i = (ω n).vertexCount + 1 then θ.gamma
        else 0 := by
  have hae : {ω : ℕ → HRNState | (ω (n + 1)).inDegree i - (ω n).inDegree i = 1}.indicator
        (fun _ => (1 : ℝ)) =ᵐ[hrnPathLaw θ]
      fun ω => ((ω (n + 1)).inDegree i : ℝ) - ((ω n).inDegree i : ℝ) := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    obtain ⟨c, hc⟩ := hω.2 n
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hc]
    cases c with
    | sc1 k =>
      simp only [inDegree_applyStep_sc1, add_tsub_cancel_left]
      by_cases h : k.1 = i <;> simp [h]
    | sc2 j k =>
      simp only [inDegree_applyStep_sc2, add_tsub_cancel_left]
      by_cases h : k.1 = i <;> simp [h]
    | sc3 j =>
      simp only [inDegree_applyStep_sc3, add_tsub_cancel_left]
      by_cases h : (ω n).vertexCount + 1 = i <;> simp [h]
  refine (condExp_congr_ae hae).trans ((condExp_inDegree_inc_piLE θ n i).trans ?_)
  filter_upwards with ω
  split_ifs with hi
  · rw [inAttachProb_eq, (ω n).sum_inDegree_add_delta]
  · rfl
  · rfl

/-- Conditional probability that the out-degree of node `i` increases by `1` at step `n + 1` given
the history $\mathcal{F}_n$, matching the hybrid preferential/uniform attachment formula for
$i \in V_n$. -/
theorem condExp_indicator_outDegree_inc_piLE (θ : HRNParams) (n i : ℕ) :
    (hrnPathLaw θ)[
        {ω : ℕ → HRNState | (ω (n + 1)).outDegree i - (ω n).outDegree i = 1}.indicator
          (fun _ => (1 : ℝ)) |
        MeasureTheory.Filtration.piLE n] =ᵐ[hrnPathLaw θ]
      fun ω =>
        if i ∈ (ω n).vertexSet then
          (θ.beta + θ.gamma) *
            (θ.p * ((((ω n).outDegree i : ℝ) + θ.deltaOut) /
              ∑ k ∈ (ω n).vertexSet, (((ω n).outDegree k : ℝ) + θ.deltaOut)) +
            (1 - θ.p) * (1 / ((ω n).vertexCount : ℝ)))
        else if i = (ω n).vertexCount + 1 then θ.alpha
        else 0 := by
  have hae : {ω : ℕ → HRNState | (ω (n + 1)).outDegree i - (ω n).outDegree i = 1}.indicator
        (fun _ => (1 : ℝ)) =ᵐ[hrnPathLaw θ]
      fun ω => ((ω (n + 1)).outDegree i : ℝ) - ((ω n).outDegree i : ℝ) := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    obtain ⟨c, hc⟩ := hω.2 n
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hc]
    cases c with
    | sc1 k =>
      simp only [outDegree_applyStep_sc1, add_tsub_cancel_left]
      by_cases h : (ω n).vertexCount + 1 = i <;> simp [h]
    | sc2 j k =>
      simp only [outDegree_applyStep_sc2, add_tsub_cancel_left]
      by_cases h : j.1 = i <;> simp [h]
    | sc3 j =>
      simp only [outDegree_applyStep_sc3, add_tsub_cancel_left]
      by_cases h : j.1 = i <;> simp [h]
  refine (condExp_congr_ae hae).trans ((condExp_outDegree_inc_piLE θ n i).trans ?_)
  filter_upwards with ω
  split_ifs with hi
  · rw [outAttachProb_eq, (ω n).sum_outDegree_add_delta]
  · rfl
  · rfl

private lemma integrable_degree_eval (θ : HRNParams) (deg : HRNState → ℕ)
    (hdeg : ∀ s, deg s ≤ s.edges.length) (n : ℕ) :
    Integrable (fun ω : ℕ → HRNState => (deg (ω n) : ℝ)) (hrnPathLaw θ) := by
  have hm : Measurable (fun ω : ℕ → HRNState => (deg (ω n) : ℝ)) :=
    (measurable_of_countable (fun s : HRNState => (deg s : ℝ))).comp (measurable_pi_apply n)
  refine (integrable_const ((n : ℝ) + 1)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have := (hdeg (ω n)).trans_eq (hω.edges_length n)
  exact_mod_cast this

private theorem condExp_succ_eq_inc_add (θ : HRNParams) (n : ℕ) (X : HRNState → ℝ)
    (hX_int : Integrable (fun ω => X (ω n)) (hrnPathLaw θ))
    (hX1_int : Integrable (fun ω => X (ω (n + 1))) (hrnPathLaw θ)) :
    (hrnPathLaw θ)[fun ω => X (ω (n + 1)) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw θ]
      fun ω => ((hrnPathLaw θ)[fun ω => X (ω (n + 1)) - X (ω n) |
        MeasureTheory.Filtration.piLE n] ω) + X (ω n) := by
  let d : (ℕ → HRNState) → ℝ := fun ω => X (ω (n + 1)) - X (ω n)
  let x : (ℕ → HRNState) → ℝ := fun ω => X (ω n)
  have hmeas : StronglyMeasurable[MeasureTheory.Filtration.piLE
      (X := fun _ : ℕ => HRNState) n] x :=
    ((measurable_of_countable X).comp
      (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) n)).stronglyMeasurable
  have hsum : (fun ω : ℕ → HRNState => X (ω (n + 1))) = d + x := by funext ω; simp [d, x]
  rw [hsum]
  filter_upwards [condExp_add (f := d) (g := x) (hX1_int.sub hX_int) hX_int
    (MeasureTheory.Filtration.piLE n)] with ω hω
  rw [hω, Pi.add_apply,
    condExp_of_stronglyMeasurable (MeasureTheory.Filtration.piLE.le n) hmeas hX_int]

/-- Conditional expectation of $D_i^{\mathrm{in}}(n + 1)$ given $\mathcal{F}_n$, using the
closed-form total shifted in-degree weight $n + 1 + \delta_{\mathrm{in}} |V_n|$. -/
theorem condExp_inDegree_succ_piLE (θ : HRNParams) (n i : ℕ) :
    (hrnPathLaw θ)[fun ω => ((ω (n + 1)).inDegree i : ℝ) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw θ]
      fun ω => ((ω n).inDegree i : ℝ) +
        if i ∈ (ω n).vertexSet then
          (θ.alpha + θ.beta) *
            (θ.p * ((((ω n).inDegree i : ℝ) + θ.deltaIn) /
              ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))) +
            (1 - θ.p) * (1 / ((ω n).vertexCount : ℝ)))
        else if i = (ω n).vertexCount + 1 then θ.gamma
        else 0 := by
  have hint := fun k => integrable_degree_eval θ (fun s => s.inDegree i)
    (fun s => s.inDegree_le_edges_length i) k
  filter_upwards [condExp_succ_eq_inc_add θ n (fun s => (s.inDegree i : ℝ)) (hint n)
    (hint (n + 1)), condExp_inDegree_inc_piLE θ n i, ae_isHRNTraj θ]
    with ω hω_sum hω_inc hω_traj
  rw [hω_sum, hω_inc, add_comm]
  congr 1
  split_ifs with hi
  · rw [inAttachProb_eq, hω_traj.edges_length n, Nat.cast_add_one]
  · rfl
  · rfl

/-- Conditional expectation of $D_i^{\mathrm{out}}(n + 1)$ given $\mathcal{F}_n$, using the
closed-form total shifted out-degree weight $n + 1 + \delta_{\mathrm{out}} |V_n|$. -/
theorem condExp_outDegree_succ_piLE (θ : HRNParams) (n i : ℕ) :
    (hrnPathLaw θ)[fun ω => ((ω (n + 1)).outDegree i : ℝ) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw θ]
      fun ω => ((ω n).outDegree i : ℝ) +
        if i ∈ (ω n).vertexSet then
          (θ.beta + θ.gamma) *
            (θ.p * ((((ω n).outDegree i : ℝ) + θ.deltaOut) /
              ((n : ℝ) + 1 + θ.deltaOut * ((ω n).vertexCount : ℝ))) +
            (1 - θ.p) * (1 / ((ω n).vertexCount : ℝ)))
        else if i = (ω n).vertexCount + 1 then θ.alpha
        else 0 := by
  have hint := fun k => integrable_degree_eval θ (fun s => s.outDegree i)
    (fun s => s.outDegree_le_edges_length i) k
  filter_upwards [condExp_succ_eq_inc_add θ n (fun s => (s.outDegree i : ℝ)) (hint n)
    (hint (n + 1)), condExp_outDegree_inc_piLE θ n i, ae_isHRNTraj θ]
    with ω hω_sum hω_inc hω_traj
  rw [hω_sum, hω_inc, add_comm]
  congr 1
  split_ifs with hi
  · rw [outAttachProb_eq, hω_traj.edges_length n, Nat.cast_add_one]
  · rfl
  · rfl

/-! ### Deterministic-Time Shifted In-Degree Indicator and Recurrence -/

/-- Deterministic-time shifted in-degree indicator observable
$(D_i^{\mathrm{in}}(t) + \tilde{\delta}_{\mathrm{in}}) \mathbf{1}_{i \le |V_t|}$. -/
def shiftedInDegInd (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) : ℝ :=
  (((ω t).inDegree i : ℝ) + θ.tildeDeltaIn) * (if i ≤ (ω t).vertexCount then 1 else 0)

theorem shiftedInDegInd_def (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) :
    shiftedInDegInd θ i t ω =
      (((ω t).inDegree i : ℝ) + θ.tildeDeltaIn) * (if i ≤ (ω t).vertexCount then 1 else 0) :=
  (rfl)

@[simp]
theorem shiftedInDegInd_apply (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) :
    shiftedInDegInd θ i t ω =
      (((ω t).inDegree i : ℝ) + θ.tildeDeltaIn) * (if i ≤ (ω t).vertexCount then 1 else 0) :=
  (rfl)

private lemma tildeDeltaIn_nonneg (θ : HRNParams) : 0 ≤ θ.tildeDeltaIn := by
  rw [θ.tildeDeltaIn_def]
  exact add_nonneg (div_nonneg θ.deltaIn_pos.le θ.p_nonneg)
    (div_nonneg θ.one_sub_p_nonneg (mul_nonneg θ.p_nonneg θ.one_sub_beta_nonneg))

/-- The shifted in-degree indicator is always nonnegative. -/
theorem shiftedInDegInd_nonneg (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) :
    0 ≤ shiftedInDegInd θ i t ω := by
  rw [shiftedInDegInd_def]
  have h1 : 0 ≤ ((ω t).inDegree i : ℝ) + θ.tildeDeltaIn :=
    add_nonneg (Nat.cast_nonneg _) (tildeDeltaIn_nonneg θ)
  split_ifs
  · linarith
  · simp

/-- For every node index $i \ge 1$, the raw in-degree $D_i^{\mathrm{in}}(t)$ is bounded above by
`shiftedInDegInd θ i t ω`. -/
theorem inDegree_le_shiftedInDegInd (θ : HRNParams) {i : ℕ} (hi : 1 ≤ i) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) (t : ℕ) (ω : ℕ → HRNState) :
    ((ω t).inDegree i : ℝ) ≤ shiftedInDegInd θ i t ω := by
  have _ := hi
  rw [shiftedInDegInd_def]
  by_cases hle : i ≤ (ω t).vertexCount
  · rw [ite_eq_left_iff.mpr (fun h => absurd hle h), mul_one]
    linarith [θ.tildeDeltaIn_pos hp hβ]
  · have hnot : i ∉ (ω t).vertexSet := by
      rw [HRNState.mem_vertexSet_iff]; exact fun h => hle h.2
    rw [(ω t).inDegree_eq_zero_of_not_mem hnot, ite_eq_right_iff.mpr (fun h => absurd h hle)]
    simp

/-- Along any valid HRN trajectory, `shiftedInDegInd θ i t ω` is at most
$t + 1 + \tilde{\delta}_{\mathrm{in}}$. -/
theorem shiftedInDegInd_le_on_traj (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (i t : ℕ) :
    shiftedInDegInd θ i t ω ≤ (t : ℝ) + 1 + θ.tildeDeltaIn := by
  rw [shiftedInDegInd_def]
  have hdeg : ((ω t).inDegree i : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hω.inDegree_le i t
  have htd : 0 ≤ θ.tildeDeltaIn := tildeDeltaIn_nonneg θ
  split_ifs
  · linarith
  · linarith [Nat.cast_nonneg (α := ℝ) t]

/-- `shiftedInDegInd θ i t` is measurable on trajectory space `ℕ → HRNState`. -/
theorem measurable_shiftedInDegInd (θ : HRNParams) (i t : ℕ) :
    Measurable (shiftedInDegInd θ i t) :=
  (measurable_of_countable (fun s : HRNState =>
    ((s.inDegree i : ℝ) + θ.tildeDeltaIn) * (if i ≤ s.vertexCount then 1 else 0))).comp
    (measurable_pi_apply t)

/-- `shiftedInDegInd θ i t` is Bochner integrable with respect to `hrnPathLaw θ`. -/
theorem integrable_shiftedInDegInd (θ : HRNParams) (i t : ℕ) :
    Integrable (shiftedInDegInd θ i t) (hrnPathLaw θ) := by
  refine (integrable_const ((t : ℝ) + 1 + θ.tildeDeltaIn)).mono'
    (measurable_shiftedInDegInd θ i t).aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_of_nonneg (shiftedInDegInd_nonneg θ i t ω)]
  exact shiftedInDegInd_le_on_traj θ hω i t

private def shiftedInDegState (θ : HRNParams) (i : ℕ) (s : HRNState) : ℝ :=
  ((s.inDegree i : ℝ) + θ.tildeDeltaIn) * (if i ≤ s.vertexCount then 1 else 0)

private theorem sum_stepWeight_shiftedInDegState (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    {i : ℕ} (hi : 1 ≤ i) (t : ℕ) (s : HRNState) (hs_len : s.edges.length = t + 1) :
    ∑ c : StepChoice s, (stepWeight θ s c : ℝ) * shiftedInDegState θ i (applyStep s c) =
      shiftedInDegState θ i s *
          (1 + θ.p * (θ.alpha + θ.beta) / ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) +
        (θ.alpha + θ.beta) * (1 - θ.p) *
          ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)) /
          ((1 - θ.beta) * (s.vertexCount : ℝ) *
            ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) *
          (if i ≤ s.vertexCount then 1 else 0) +
        (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
          (if s.vertexCount = i - 1 then 1 else 0) := by
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hv_ne : (s.vertexCount : ℝ) ≠ 0 := hv_pos.ne'
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have h1β_ne : 1 - θ.beta ≠ 0 := h1β_pos.ne'
  have hD_pos : 0 < (t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
    have : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hD_ne : (t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) ≠ 0 := hD_pos.ne'
  by_cases hle : i ≤ s.vertexCount
  · have hi_mem : i ∈ s.vertexSet := (HRNState.mem_vertexSet_iff s i).mpr ⟨hi, hle⟩
    have hnot_birth : s.vertexCount ≠ i - 1 := by omega
    have hsc1 : ∀ k : ↥s.vertexSet, shiftedInDegState θ i (applyStep s (.sc1 k)) =
        ((s.inDegree i : ℝ) + θ.tildeDeltaIn) + (if k.1 = i then 1 else 0) := by
      intro k; have hk_le : i ≤ (applyStep s (.sc1 k)).vertexCount := by simp; omega
      rw [shiftedInDegState, ite_eq_left_iff.mpr (fun h => absurd hk_le h), mul_one,
        inDegree_applyStep_sc1, Nat.cast_add]; split_ifs <;> ring
    have hsc2 : ∀ j k : ↥s.vertexSet, shiftedInDegState θ i (applyStep s (.sc2 j k)) =
        ((s.inDegree i : ℝ) + θ.tildeDeltaIn) + (if k.1 = i then 1 else 0) := by
      intro j k; have hk_le : i ≤ (applyStep s (.sc2 j k)).vertexCount := by simp [hle]
      rw [shiftedInDegState, ite_eq_left_iff.mpr (fun h => absurd hk_le h), mul_one,
        inDegree_applyStep_sc2, Nat.cast_add]; split_ifs <;> ring
    have hsc3 : ∀ j : ↥s.vertexSet, shiftedInDegState θ i (applyStep s (.sc3 j)) =
        (s.inDegree i : ℝ) + θ.tildeDeltaIn := by
      intro j; have hj_le : i ≤ (applyStep s (.sc3 j)).vertexCount := by simp; omega
      have hne_new : s.vertexCount + 1 ≠ i := by omega
      rw [shiftedInDegState, ite_eq_left_iff.mpr (fun h => absurd hj_le h), mul_one,
        inDegree_applyStep_sc3, ite_eq_right_iff.mpr (fun h => absurd h hne_new), add_zero]
    rw [sum_stepChoice_applyStep]
    simp_rw [hsc1, hsc2, hsc3, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_stepWeight_sc1, sum_stepWeight_sc2, sum_stepWeight_sc3,
      sum_stepWeight_sc1_inAttach_ite, sum_stepWeight_sc2_inAttach_ite, hi_mem, ite_true]
    have hsum_abc :
        θ.alpha * (s.inDegree i : ℝ) + θ.alpha * θ.tildeDeltaIn + θ.alpha * inAttachProb θ s i +
          (θ.beta * (s.inDegree i : ℝ) + θ.beta * θ.tildeDeltaIn + θ.beta * inAttachProb θ s i) +
          (θ.gamma * (s.inDegree i : ℝ) + θ.gamma * θ.tildeDeltaIn) =
        ((s.inDegree i : ℝ) + θ.tildeDeltaIn) + (θ.alpha + θ.beta) * inAttachProb θ s i := by
      linear_combination ((s.inDegree i : ℝ) + θ.tildeDeltaIn) * θ.sum_scenarios
    rw [hsum_abc, shiftedInDegState, ite_eq_left_iff.mpr (fun h => absurd hle h),
      ite_eq_right_iff.mpr (fun h => absurd h hnot_birth), mul_one, mul_zero, add_zero,
      inAttachProb_eq, hs_len, Nat.cast_add_one]
    have hdiff := θ.p_mul_tildeDeltaIn_sub_deltaIn hp hβ
    have hdeg_split :
        θ.p * (((s.inDegree i : ℝ) + θ.deltaIn) /
          ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) =
        θ.p * (((s.inDegree i : ℝ) + θ.tildeDeltaIn) /
          ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) -
        (θ.p * (θ.tildeDeltaIn - θ.deltaIn)) /
          ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) := by
      field_simp [hD_ne]; ring
    rw [hdeg_split, hdiff]; field_simp [hD_ne, hv_ne, h1β_ne]; ring
  · by_cases hbirth : s.vertexCount = i - 1
    · have hi_eq : i = s.vertexCount + 1 := by omega
      have hnot_mem : i ∉ s.vertexSet := by rw [HRNState.mem_vertexSet_iff]; omega
      have hsc1 : ∀ k : ↥s.vertexSet,
          shiftedInDegState θ i (applyStep s (.sc1 k)) = θ.tildeDeltaIn := by
        intro k; have hne : k.1 ≠ i := fun h => hnot_mem (h ▸ k.2)
        have hk_le : i ≤ (applyStep s (.sc1 k)).vertexCount := by simp; omega
        rw [shiftedInDegState, ite_eq_left_iff.mpr (fun h => absurd hk_le h), mul_one,
          inDegree_applyStep_sc1, s.inDegree_eq_zero_of_not_mem hnot_mem,
          ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.add_zero, Nat.cast_zero, zero_add]
      have hsc2 : ∀ j k : ↥s.vertexSet,
          shiftedInDegState θ i (applyStep s (.sc2 j k)) = 0 := by
        intro j k; have hnot_le : ¬ i ≤ (applyStep s (.sc2 j k)).vertexCount := by simp; omega
        rw [shiftedInDegState, ite_eq_right_iff.mpr (fun h => absurd h hnot_le), mul_zero]
      have hsc3 : ∀ j : ↥s.vertexSet,
          shiftedInDegState θ i (applyStep s (.sc3 j)) = 1 + θ.tildeDeltaIn := by
        intro j; have hj_le : i ≤ (applyStep s (.sc3 j)).vertexCount := by simp; omega
        rw [shiftedInDegState, ite_eq_left_iff.mpr (fun h => absurd hj_le h), mul_one,
          inDegree_applyStep_sc3, s.inDegree_eq_zero_of_not_mem hnot_mem,
          ite_eq_left_iff.mpr (fun h => absurd hi_eq.symm h), zero_add, Nat.cast_one]
      rw [sum_stepChoice_applyStep]
      simp_rw [hsc1, hsc2, hsc3, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
        sum_stepWeight_sc1, sum_stepWeight_sc3]
      rw [shiftedInDegState, ite_eq_right_iff.mpr (fun h => absurd h hle),
        ite_eq_left_iff.mpr (fun h => absurd hbirth h)]; ring
    · have hsc0 : ∀ c : StepChoice s, shiftedInDegState θ i (applyStep s c) = 0 := by
        intro c; have hnot_le : ¬ i ≤ (applyStep s c).vertexCount := by cases c <;> simp <;> omega
        rw [shiftedInDegState, ite_eq_right_iff.mpr (fun h => absurd h hnot_le), mul_zero]
      simp_rw [hsc0, mul_zero, Finset.sum_const_zero]
      rw [shiftedInDegState, ite_eq_right_iff.mpr (fun h => absurd h hle),
        ite_eq_right_iff.mpr (fun h => absurd h hbirth)]; ring

/-- Exact one-step conditional expectation identity for the deterministic-time shifted in-degree
indicator `shiftedInDegInd θ i t` with respect to $\mathcal{F}_t$. -/
theorem condExp_shiftedInDegInd_piLE (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    (hrnPathLaw θ)[shiftedInDegInd θ i (t + 1) | MeasureTheory.Filtration.piLE t]
      =ᵐ[hrnPathLaw θ]
      fun ω =>
        shiftedInDegInd θ i t ω *
            (1 + θ.p * (θ.alpha + θ.beta) /
              ((t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ))) +
          (θ.alpha + θ.beta) * (1 - θ.p) *
            ((1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)) /
            ((1 - θ.beta) * ((ω t).vertexCount : ℝ) *
              ((t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ))) *
            (if i ≤ (ω t).vertexCount then 1 else 0) +
          (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
            (if (ω t).vertexCount = i - 1 then 1 else 0) := by
  have hbdd : ∃ C : ℝ, ∀ s s' : HRNState,
      s.edges.length = t + 1 → s'.edges.length = t + 2 →
        |shiftedInDegState θ i s'| ≤ C := by
    refine ⟨(t : ℝ) + 2 + θ.tildeDeltaIn, fun s s' _ hs' => ?_⟩
    have hnn : 0 ≤ shiftedInDegState θ i s' := by
      dsimp only [shiftedInDegState]
      have h1 : 0 ≤ (s'.inDegree i : ℝ) + θ.tildeDeltaIn :=
        add_nonneg (Nat.cast_nonneg _) (tildeDeltaIn_nonneg θ)
      split_ifs <;> linarith
    rw [abs_of_nonneg hnn]
    dsimp only [shiftedInDegState]
    have hdeg : (s'.inDegree i : ℝ) ≤ (t : ℝ) + 2 := by
      have := s'.inDegree_le_edges_length i; rw [hs'] at this; exact_mod_cast this
    have htd : 0 ≤ θ.tildeDeltaIn := tildeDeltaIn_nonneg θ
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) t]
  have hce := condExp_piLE_step_of_traj θ t (fun _ s' => shiftedInDegState θ i s') hbdd
  filter_upwards [hce, ae_isHRNTraj θ] with ω hω_ce hω_traj
  exact hω_ce.trans (sum_stepWeight_shiftedInDegState θ hp hβ hi t (ω t) (hω_traj.edges_length t))

private lemma ratio_growth_le (θ : HRNParams) (hβ : θ.beta < 1) (t : ℕ) (s : HRNState) :
    1 + θ.p * (θ.alpha + θ.beta) / ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) ≤
      1 + θ.growthExpIn / ((t : ℝ) + 1) +
        θ.deltaIn * |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| /
          ((t : ℝ) + 1) ^ 2 := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hv_pos : (0 : ℝ) < (s.vertexCount : ℝ) := Nat.cast_pos.mpr s.vertexCount_pos
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hD_pos : 0 < (t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
    have : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos; linarith
  have hK_pos : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have : 0 < θ.deltaIn * (1 - θ.beta) := mul_pos θ.deltaIn_pos h1β_pos; linarith
  have hdiff :
      θ.p * (θ.alpha + θ.beta) / ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) -
        θ.growthExpIn / ((t : ℝ) + 1) =
      (θ.p * (θ.alpha + θ.beta)) * θ.deltaIn *
        ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)) /
        (((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
          (1 + θ.deltaIn * (1 - θ.beta)) * ((t : ℝ) + 1)) := by
    rw [θ.growthExpIn_def]; field_simp [hD_pos.ne', hK_pos.ne', ht1_pos.ne']; ring
  have hpab_le1 : θ.p * (θ.alpha + θ.beta) ≤ 1 := by
    simpa using mul_le_mul θ.p_le_one θ.alpha_add_beta_le_one θ.alpha_add_beta_nonneg zero_le_one
  have hnum_le :
      (θ.p * (θ.alpha + θ.beta)) * θ.deltaIn *
          ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)) ≤
        θ.deltaIn * |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_abs_self ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)))
      (mul_nonneg (mul_nonneg θ.p_nonneg θ.alpha_add_beta_nonneg) θ.deltaIn_pos.le)
    have h2 : (θ.p * (θ.alpha + θ.beta)) * θ.deltaIn *
          |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| ≤
        1 * θ.deltaIn * |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpab_le1 θ.deltaIn_pos.le)
        (abs_nonneg _)
    linarith
  have hden_ge :
      ((t : ℝ) + 1) ^ 2 ≤
        ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
          (1 + θ.deltaIn * (1 - θ.beta)) * ((t : ℝ) + 1) := by
    have h1 : (t : ℝ) + 1 ≤ (t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
      linarith [mul_nonneg θ.deltaIn_pos.le hv_pos.le]
    have h2 : (1 : ℝ) ≤ 1 + θ.deltaIn * (1 - θ.beta) := by
      linarith [mul_nonneg θ.deltaIn_pos.le h1β_pos.le]
    calc
      ((t : ℝ) + 1) ^ 2 = ((t : ℝ) + 1) * 1 * ((t : ℝ) + 1) := by ring
      _ ≤ ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
            (1 + θ.deltaIn * (1 - θ.beta)) * ((t : ℝ) + 1) := by gcongr
  have hden1_pos : 0 < ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
      (1 + θ.deltaIn * (1 - θ.beta)) * ((t : ℝ) + 1) := by positivity
  have hnum_nn : 0 ≤ θ.deltaIn * |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| :=
    mul_nonneg θ.deltaIn_pos.le (abs_nonneg _)
  have hfrac_le := (div_le_div_of_nonneg_right hnum_le hden1_pos.le).trans
    (div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos ht1_pos) hden_ge)
  linarith

private lemma birth_term_le_on_traj (θ : HRNParams) (hβ : θ.beta < 1) (t : ℕ) (s : HRNState)
    (i : ℕ) :
    |(θ.alpha + θ.beta) * (1 - θ.p) *
        ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)) /
        ((1 - θ.beta) * (s.vertexCount : ℝ) *
          ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) *
        (if i ≤ s.vertexCount then 1 else 0)| ≤
      ((1 - θ.beta) * ((t : ℝ) + 1))⁻¹ *
        (|(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| * (s.vertexCount : ℝ)⁻¹) := by
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hv_pos : (0 : ℝ) < (s.vertexCount : ℝ) := Nat.cast_pos.mpr s.vertexCount_pos
  have hD_ge : (t : ℝ) + 1 ≤ (t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
    linarith [mul_nonneg θ.deltaIn_pos.le hv_pos.le]
  have hD_pos : 0 < (t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := lt_of_lt_of_le ht1_pos hD_ge
  have hab_1p : |(θ.alpha + θ.beta) * (1 - θ.p)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg θ.alpha_add_beta_nonneg θ.one_sub_p_nonneg)]
    simpa using mul_le_mul θ.alpha_add_beta_le_one (by linarith [θ.p_nonneg] : 1 - θ.p ≤ 1)
      θ.one_sub_p_nonneg zero_le_one
  have hind : |(if i ≤ s.vertexCount then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hden_pos : 0 < (1 - θ.beta) * (s.vertexCount : ℝ) *
      ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) := by positivity
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hden_pos]
  have hnum_le :
      |(θ.alpha + θ.beta) * (1 - θ.p)| *
          |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| *
          |(if i ≤ s.vertexCount then (1 : ℝ) else 0)| ≤
        |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| := by
    calc
      |(θ.alpha + θ.beta) * (1 - θ.p)| *
          |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| *
          |(if i ≤ s.vertexCount then (1 : ℝ) else 0)|
        ≤ 1 * |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| * 1 := by gcongr
      _ = |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| := by ring
  have hden_ge :
      (1 - θ.beta) * (s.vertexCount : ℝ) * ((t : ℝ) + 1) ≤
        (1 - θ.beta) * (s.vertexCount : ℝ) * ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) := by
    gcongr
  calc
    |(θ.alpha + θ.beta) * (1 - θ.p)| *
        |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| /
        ((1 - θ.beta) * (s.vertexCount : ℝ) *
          ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) *
        |(if i ≤ s.vertexCount then (1 : ℝ) else 0)|
      = (|(θ.alpha + θ.beta) * (1 - θ.p)| *
          |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| *
          |(if i ≤ s.vertexCount then (1 : ℝ) else 0)|) /
          ((1 - θ.beta) * (s.vertexCount : ℝ) *
            ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) := by ring
    _ ≤ |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| /
          ((1 - θ.beta) * (s.vertexCount : ℝ) *
            ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ |(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| /
          ((1 - θ.beta) * (s.vertexCount : ℝ) * ((t : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
    _ = ((1 - θ.beta) * ((t : ℝ) + 1))⁻¹ *
          (|(1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)| * (s.vertexCount : ℝ)⁻¹) := by
        field_simp [h1β_pos.ne', hv_pos.ne', ht1_pos.ne']

private def shiftedStepF1 (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) : ℝ :=
  shiftedInDegInd θ i t ω *
    (1 + θ.p * (θ.alpha + θ.beta) / ((t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ)))

private def shiftedStepF2 (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) : ℝ :=
  (θ.alpha + θ.beta) * (1 - θ.p) *
    ((1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)) /
    ((1 - θ.beta) * ((ω t).vertexCount : ℝ) *
      ((t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ))) *
    (if i ≤ (ω t).vertexCount then 1 else 0)

private def shiftedStepF3 (θ : HRNParams) (i t : ℕ) (ω : ℕ → HRNState) : ℝ :=
  (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
    (if (ω t).vertexCount = i - 1 then 1 else 0)

private lemma f1_le_on_traj (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (i t : ℕ) :
    0 ≤ shiftedStepF1 θ i t ω ∧ shiftedStepF1 θ i t ω ≤ 2 * ((t : ℝ) + 1 + θ.tildeDeltaIn) := by
  have hv_pos : (0 : ℝ) < ((ω t).vertexCount : ℝ) := Nat.cast_pos.mpr (ω t).vertexCount_pos
  have hD_ge1 : (1 : ℝ) ≤ (t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) t, mul_nonneg θ.deltaIn_pos.le hv_pos.le]
  have hsh_nn := shiftedInDegInd_nonneg θ i t ω
  dsimp only [shiftedStepF1]
  refine ⟨mul_nonneg hsh_nn (by
    have : 0 < θ.deltaIn * ((ω t).vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos
    positivity [θ.p_nonneg, θ.alpha_add_beta_nonneg]), ?_⟩
  have hpab : θ.p * (θ.alpha + θ.beta) ≤ 1 := by
    simpa using mul_le_mul θ.p_le_one θ.alpha_add_beta_le_one θ.alpha_add_beta_nonneg zero_le_one
  have hdiv : θ.p * (θ.alpha + θ.beta) /
      ((t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ)) ≤ 1 :=
    (div_le_one (by linarith)).mpr (hpab.trans hD_ge1)
  have hsh := shiftedInDegInd_le_on_traj θ hω i t
  nlinarith

private lemma abs_dev_vertexCount_le_on_traj (θ : HRNParams) {ω : ℕ → HRNState}
    (hω : IsHRNTraj ω) (t : ℕ) :
    |(1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)| ≤ (t : ℝ) + 1 := by
  have h1 : (1 : ℝ) ≤ (ω t).vertexCount := by exact_mod_cast (ω t).vertexCount_pos
  have h2 : ((ω t).vertexCount : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hω.vertexCount_le t
  have hβ0 : 0 ≤ θ.beta := θ.beta_nonneg
  have hβ1 : θ.beta ≤ 1 := θ.beta_le_one
  have hn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [abs_le]; constructor <;> nlinarith

private theorem integral_f1_bound (θ : HRNParams) (hβ : θ.beta < 1) (i t : ℕ)
    (hf1_int : Integrable (shiftedStepF1 θ i t) (hrnPathLaw θ)) :
    (∫ ω, shiftedStepF1 θ i t ω ∂(hrnPathLaw θ)) ≤
      (1 + θ.growthExpIn / ((t : ℝ) + 1) +
        θ.deltaIn * Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) /
          ((t : ℝ) + 1) ^ 2) *
        (∫ ω, shiftedInDegInd θ i t ω ∂(hrnPathLaw θ)) +
      4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3 := by
  have htd_nn : 0 ≤ θ.tildeDeltaIn := tildeDeltaIn_nonneg θ
  let B : Set (ℕ → HRNState) := {ω |
    Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) ≤
      |((ω t).vertexCount : ℝ) - (1 - θ.beta) * ((t : ℝ) + 1)|}
  have hB_meas : MeasurableSet B :=
    measurableSet_Ici.preimage
      ((measurable_of_countable (fun s : HRNState =>
        |(s.vertexCount : ℝ) - (1 - θ.beta) * ((t : ℝ) + 1)|)).comp (measurable_pi_apply t))
  rw [← integral_add_compl hB_meas hf1_int]
  have h_on_B : ∫ ω in B, shiftedStepF1 θ i t ω ∂(hrnPathLaw θ) ≤
      4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3 := by
    have hae_B : ∀ᵐ ω ∂((hrnPathLaw θ).restrict B),
        shiftedStepF1 θ i t ω ≤ 2 * ((t : ℝ) + 1 + θ.tildeDeltaIn) := by
      filter_upwards [ae_restrict_of_ae (ae_isHRNTraj θ)] with ω hω
      exact (f1_le_on_traj θ hω i t).2
    have h1 := setIntegral_mono_ae_restrict hf1_int.integrableOn
      (integrableOn_const (measure_ne_top _ _)) hae_B
    have h2 : ∫ _ in B, (2 * ((t : ℝ) + 1 + θ.tildeDeltaIn)) ∂(hrnPathLaw θ) =
        (hrnPathLaw θ).real B * (2 * ((t : ℝ) + 1 + θ.tildeDeltaIn)) := by simp [measureReal_def]
    have hB_prob := measureReal_abs_dev_vertexCount_ge_le θ t
    have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hlin_t : (t : ℝ) + 1 + θ.tildeDeltaIn ≤ (1 + θ.tildeDeltaIn) * ((t : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    calc
      ∫ ω in B, shiftedStepF1 θ i t ω ∂(hrnPathLaw θ)
        ≤ (hrnPathLaw θ).real B * (2 * ((t : ℝ) + 1 + θ.tildeDeltaIn)) := h1.trans_eq h2
      _ ≤ (2 / ((t : ℝ) + 2) ^ 4) * (2 * ((t : ℝ) + 1 + θ.tildeDeltaIn)) :=
          mul_le_mul_of_nonneg_right hB_prob (by positivity)
      _ ≤ (2 / ((t : ℝ) + 2) ^ 4) * (2 * ((1 + θ.tildeDeltaIn) * ((t : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3 := by field_simp [ht2_pos.ne']; ring
  have h_on_Bc : ∫ ω in Bᶜ, shiftedStepF1 θ i t ω ∂(hrnPathLaw θ) ≤
      (1 + θ.growthExpIn / ((t : ℝ) + 1) +
        θ.deltaIn * Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) /
          ((t : ℝ) + 1) ^ 2) *
        (∫ ω, shiftedInDegInd θ i t ω ∂(hrnPathLaw θ)) := by
    let c_fac : ℝ := 1 + θ.growthExpIn / ((t : ℝ) + 1) +
      θ.deltaIn * Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) / ((t : ℝ) + 1) ^ 2
    have hc_nn : 0 ≤ c_fac := by
      have := θ.growthExpIn_nonneg; have := θ.deltaIn_pos; positivity
    have hpt : ∀ ω ∈ Bᶜ, shiftedStepF1 θ i t ω ≤ c_fac * shiftedInDegInd θ i t ω := by
      intro ω hω
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have habs : |(1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)| ≤
          Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) := by
        rw [abs_sub_comm]; exact hω.le
      have hr := ratio_growth_le θ hβ t (ω t)
      have hfac : 1 + θ.p * (θ.alpha + θ.beta) /
          ((t : ℝ) + 1 + θ.deltaIn * ((ω t).vertexCount : ℝ)) ≤ c_fac := by
        dsimp only [c_fac]
        have hdiv : θ.deltaIn * |(1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)| /
            ((t : ℝ) + 1) ^ 2 ≤
          θ.deltaIn * Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) /
            ((t : ℝ) + 1) ^ 2 := by gcongr; exact θ.deltaIn_pos.le
        linarith
      dsimp only [shiftedStepF1]; rw [mul_comm c_fac]
      exact mul_le_mul_of_nonneg_left hfac (shiftedInDegInd_nonneg θ i t ω)
    have hint_Bc := setIntegral_mono_on hf1_int.integrableOn
      ((integrable_shiftedInDegInd θ i t).const_mul c_fac).integrableOn hB_meas.compl hpt
    have hint_univ := setIntegral_le_integral (s := Bᶜ)
      ((integrable_shiftedInDegInd θ i t).const_mul c_fac)
      (Eventually.of_forall fun ω => mul_nonneg hc_nn (shiftedInDegInd_nonneg θ i t ω))
    exact (hint_Bc.trans hint_univ).trans_eq (integral_const_mul c_fac _)
  linarith

private theorem integral_f2_bound (θ : HRNParams) (hβ : θ.beta < 1) (C_inv : ℝ)
    (hCinv : ∀ n : ℕ, ∫ ω, (((ω n).vertexCount : ℝ)⁻¹) ^ 2 ∂(hrnPathLaw θ) ≤
      C_inv / ((n : ℝ) + 1) ^ 2)
    (i t : ℕ) (hf2_int : Integrable (shiftedStepF2 θ i t) (hrnPathLaw θ)) :
    (∫ ω, shiftedStepF2 θ i t ω ∂(hrnPathLaw θ)) ≤
      ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) := by
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  let u : ℝ := Real.sqrt ((t : ℝ) + 1)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ht1_pos
  have hu_sq : u ^ 2 = (t : ℝ) + 1 := Real.sq_sqrt ht1_pos.le
  let devSq : (ℕ → HRNState) → ℝ := fun ω =>
    ((1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)) ^ 2
  let invSq : (ℕ → HRNState) → ℝ := fun ω => (((ω t).vertexCount : ℝ)⁻¹) ^ 2
  have hdev_int : Integrable devSq (hrnPathLaw θ) := by
    have hm : Measurable devSq :=
      (measurable_of_countable (fun s : HRNState =>
        ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)) ^ 2)).comp (measurable_pi_apply t)
    refine (integrable_const (((t : ℝ) + 1) ^ 2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs := abs_dev_vertexCount_le_on_traj θ hω t
    change ((1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)) ^ 2 ≤ ((t : ℝ) + 1) ^ 2
    nlinarith [sq_abs ((1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)),
      abs_nonneg ((1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ))]
  have hinv_int : Integrable invSq (hrnPathLaw θ) := by
    have hm : Measurable invSq :=
      (measurable_of_countable (fun s : HRNState => ((s.vertexCount : ℝ)⁻¹) ^ 2)).comp
        (measurable_pi_apply t)
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hinv1 : ((ω t).vertexCount : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (ω t).vertexCount_pos)
    change (((ω t).vertexCount : ℝ)⁻¹) ^ 2 ≤ 1
    nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (ω t).vertexCount)]
  let c1 : ℝ := ((1 - θ.beta) * ((t : ℝ) + 1))⁻¹ * (1 / (2 * ((t : ℝ) + 1) * u))
  let c2 : ℝ := ((1 - θ.beta) * ((t : ℝ) + 1))⁻¹ * (((t : ℝ) + 1) ^ 2 / (2 * u))
  have hae_f2 : ∀ᵐ ω ∂(hrnPathLaw θ), shiftedStepF2 θ i t ω ≤ c1 * devSq ω + c2 * invSq ω := by
    filter_upwards with ω
    have hb := (le_abs_self _).trans (birth_term_le_on_traj θ hβ t (ω t) i)
    let a : ℝ := |(1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)|
    let b : ℝ := ((ω t).vertexCount : ℝ)⁻¹
    have hcs : a * b ≤
        (1 / (2 * ((t : ℝ) + 1) * u)) * a ^ 2 + (((t : ℝ) + 1) ^ 2 / (2 * u)) * b ^ 2 := by
      have hsq : 0 ≤ (a - ((t : ℝ) + 1) * u * b) ^ 2 := sq_nonneg _
      have h2 : 2 * ((t : ℝ) + 1) * u * (a * b) ≤ a ^ 2 + ((t : ℝ) + 1) ^ 3 * b ^ 2 := by
        have hexp : ((t : ℝ) + 1) ^ 2 * u ^ 2 * b ^ 2 = ((t : ℝ) + 1) ^ 3 * b ^ 2 := by
          rw [hu_sq]; ring
        nlinarith
      calc
        a * b = (2 * ((t : ℝ) + 1) * u * (a * b)) / (2 * ((t : ℝ) + 1) * u) := by
          field_simp [ht1_pos.ne', hu_pos.ne']
        _ ≤ (a ^ 2 + ((t : ℝ) + 1) ^ 3 * b ^ 2) / (2 * ((t : ℝ) + 1) * u) :=
          div_le_div_of_nonneg_right h2 (by positivity)
        _ = (1 / (2 * ((t : ℝ) + 1) * u)) * a ^ 2 + (((t : ℝ) + 1) ^ 2 / (2 * u)) * b ^ 2 := by
          field_simp [ht1_pos.ne', hu_pos.ne']
    have hlin : c1 * devSq ω + c2 * invSq ω =
        ((1 - θ.beta) * ((t : ℝ) + 1))⁻¹ *
          ((1 / (2 * ((t : ℝ) + 1) * u)) * a ^ 2 + (((t : ℝ) + 1) ^ 2 / (2 * u)) * b ^ 2) := by
      have hasq : a ^ 2 = devSq ω := sq_abs _
      have hbsq : b ^ 2 = invSq ω := rfl
      rw [hasq, hbsq]; dsimp only [c1, c2]; ring
    rw [hlin]
    exact hb.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  calc
    (∫ ω, shiftedStepF2 θ i t ω ∂(hrnPathLaw θ))
      ≤ ∫ ω, (c1 * devSq ω + c2 * invSq ω) ∂(hrnPathLaw θ) :=
        integral_mono_ae hf2_int ((hdev_int.const_mul c1).add (hinv_int.const_mul c2)) hae_f2
    _ = (∫ ω, c1 * devSq ω ∂(hrnPathLaw θ)) + (∫ ω, c2 * invSq ω ∂(hrnPathLaw θ)) :=
        integral_add (hdev_int.const_mul c1) (hinv_int.const_mul c2)
    _ = c1 * (∫ ω, devSq ω ∂(hrnPathLaw θ)) + c2 * (∫ ω, invSq ω ∂(hrnPathLaw θ)) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ c1 * ((t : ℝ) + 1) + c2 * (C_inv / ((t : ℝ) + 1) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (integral_sq_dev_vertexCount_le θ t) hc1_nn)
          (mul_le_mul_of_nonneg_left (hCinv t) hc2_nn)
    _ = ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * u) := by
        dsimp only [c1, c2]; field_simp [h1β_pos.ne', ht1_pos.ne', hu_pos.ne']

private theorem one_step_expectation_shiftedInDegInd (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∃ C_inv > 0, ∀ {i : ℕ}, 1 ≤ i → ∀ t : ℕ,
      (∫ ω, shiftedInDegInd θ i (t + 1) ω ∂(hrnPathLaw θ)) ≤
        (1 + θ.growthExpIn / ((t : ℝ) + 1) +
          θ.deltaIn * Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) /
            ((t : ℝ) + 1) ^ 2) *
          (∫ ω, shiftedInDegInd θ i t ω ∂(hrnPathLaw θ)) +
        (4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3 +
          ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) +
        (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
          (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1} := by
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_const_integral_inv_vertexCount_sq_le θ hβ
  refine ⟨C_inv, hCinv_pos, fun {i} hi t => ?_⟩
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have htd_nn : 0 ≤ θ.tildeDeltaIn := tildeDeltaIn_nonneg θ
  have hf1_int : Integrable (shiftedStepF1 θ i t) (hrnPathLaw θ) := by
    have hm : Measurable (shiftedStepF1 θ i t) :=
      (measurable_of_countable (fun s : HRNState =>
        (((s.inDegree i : ℝ) + θ.tildeDeltaIn) * (if i ≤ s.vertexCount then 1 else 0)) *
          (1 + θ.p * (θ.alpha + θ.beta) / ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))))).comp
        (measurable_pi_apply t)
    refine (integrable_const (2 * ((t : ℝ) + 1 + θ.tildeDeltaIn))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    obtain ⟨h0, h1⟩ := f1_le_on_traj θ hω i t
    rw [Real.norm_of_nonneg h0]; exact h1
  have hf2_int : Integrable (shiftedStepF2 θ i t) (hrnPathLaw θ) := by
    have hm : Measurable (shiftedStepF2 θ i t) :=
      (measurable_of_countable (fun s : HRNState =>
        (θ.alpha + θ.beta) * (1 - θ.p) *
          ((1 - θ.beta) * ((t : ℝ) + 1) - (s.vertexCount : ℝ)) /
          ((1 - θ.beta) * (s.vertexCount : ℝ) *
            ((t : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) *
          (if i ≤ s.vertexCount then 1 else 0))).comp
        (measurable_pi_apply t)
    refine (integrable_const (((1 - θ.beta) * ((t : ℝ) + 1))⁻¹ * ((t : ℝ) + 1))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_eq_abs]
    have hb := birth_term_le_on_traj θ hβ t (ω t) i
    have hdev := abs_dev_vertexCount_le_on_traj θ hω t
    have hinv_le1 : (((ω t).vertexCount : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (ω t).vertexCount_pos)
    have hprod_le : |(1 - θ.beta) * ((t : ℝ) + 1) - ((ω t).vertexCount : ℝ)| *
        ((ω t).vertexCount : ℝ)⁻¹ ≤ (t : ℝ) + 1 := by
      simpa using mul_le_mul hdev hinv_le1 (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
    exact hb.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hf3_int : Integrable (shiftedStepF3 θ i t) (hrnPathLaw θ) := by
    have hm : Measurable (shiftedStepF3 θ i t) :=
      (measurable_of_countable (fun s : HRNState =>
        (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
          (if s.vertexCount = i - 1 then 1 else 0))).comp
        (measurable_pi_apply t)
    refine (integrable_const (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with ω
    have hc : 0 ≤ θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn) := by
      positivity [θ.alpha_nonneg, θ.gamma_nonneg]
    have hnn : 0 ≤ shiftedStepF3 θ i t ω := by dsimp only [shiftedStepF3]; split_ifs <;> linarith
    rw [Real.norm_of_nonneg hnn]
    dsimp only [shiftedStepF3]; split_ifs <;> linarith
  have hy_eq : ∫ ω, shiftedInDegInd θ i (t + 1) ω ∂(hrnPathLaw θ) =
      (∫ ω, shiftedStepF1 θ i t ω ∂(hrnPathLaw θ)) +
        (∫ ω, shiftedStepF2 θ i t ω ∂(hrnPathLaw θ)) +
        (∫ ω, shiftedStepF3 θ i t ω ∂(hrnPathLaw θ)) := by
    calc
      ∫ ω, shiftedInDegInd θ i (t + 1) ω ∂(hrnPathLaw θ)
        = ∫ ω, (hrnPathLaw θ)[shiftedInDegInd θ i (t + 1) |
            MeasureTheory.Filtration.piLE t] ω ∂(hrnPathLaw θ) :=
          (integral_condExp (MeasureTheory.Filtration.piLE.le t)).symm
      _ = ∫ ω, (shiftedStepF1 θ i t ω + shiftedStepF2 θ i t ω +
            shiftedStepF3 θ i t ω) ∂(hrnPathLaw θ) :=
          integral_congr_ae (condExp_shiftedInDegInd_piLE θ hp hβ hi t)
      _ = (∫ ω, (shiftedStepF1 θ i t ω + shiftedStepF2 θ i t ω) ∂(hrnPathLaw θ)) +
            (∫ ω, shiftedStepF3 θ i t ω ∂(hrnPathLaw θ)) :=
          integral_add (hf1_int.add hf2_int) hf3_int
      _ = (∫ ω, shiftedStepF1 θ i t ω ∂(hrnPathLaw θ)) +
            (∫ ω, shiftedStepF2 θ i t ω ∂(hrnPathLaw θ)) +
            (∫ ω, shiftedStepF3 θ i t ω ∂(hrnPathLaw θ)) := by
          rw [integral_add hf1_int hf2_int]
  have hterm3 : ∫ ω, shiftedStepF3 θ i t ω ∂(hrnPathLaw θ) =
      (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
        (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1} := by
    let E : Set (ℕ → HRNState) := {ω | (ω t).vertexCount = i - 1}
    have hE_meas : MeasurableSet E :=
      (measurableSet_singleton (i - 1)).preimage
        ((measurable_of_countable HRNState.vertexCount).comp (measurable_pi_apply t))
    have hf3_eq : shiftedStepF3 θ i t = fun ω =>
        (θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)) *
          E.indicator (fun _ => (1 : ℝ)) ω := by
      funext ω; dsimp only [shiftedStepF3, E]; rw [Set.indicator_apply]; rfl
    rw [hf3_eq, integral_const_mul, integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
      mul_one]
  linarith [hy_eq, hterm3, integral_f1_bound θ hβ i t hf1_int,
    integral_f2_bound θ hβ C_inv hCinv i t hf2_int]

private theorem unroll_linear_recurrence (y a d : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hrec : ∀ t, y (t + 1) ≤ a t * y t + d t) (n : ℕ) :
    y n ≤ (∏ s ∈ Finset.Ico 0 n, a s) * y 0 +
      ∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hrec n
    have hmul : a n * y n ≤
        a n * ((∏ s ∈ Finset.Ico 0 n, a s) * y 0 +
          ∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t) :=
      mul_le_mul_of_nonneg_left ih (ha n)
    have hprod0 : a n * (∏ s ∈ Finset.Ico 0 n, a s) = ∏ s ∈ Finset.Ico 0 (n + 1), a s := by
      rw [Finset.prod_Ico_succ_top (Nat.zero_le n), mul_comm]
    have hsum :
        a n * (∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t) + d n =
          ∑ t ∈ Finset.range (n + 1), (∏ s ∈ Finset.Ico (t + 1) (n + 1), a s) * d t := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htn : t + 1 ≤ n := Finset.mem_range.mp ht
        rw [Finset.prod_Ico_succ_top htn]; ring
      · simp
    calc
      y (n + 1) ≤ a n * y n + d n := hstep
      _ ≤ a n * ((∏ s ∈ Finset.Ico 0 n, a s) * y 0 +
            ∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t) + d n := by linarith
      _ = (a n * (∏ s ∈ Finset.Ico 0 n, a s)) * y 0 +
            (a n * (∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t) + d n) := by
          ring
      _ = (∏ s ∈ Finset.Ico 0 (n + 1), a s) * y 0 +
            ∑ t ∈ Finset.range (n + 1), (∏ s ∈ Finset.Ico (t + 1) (n + 1), a s) * d t := by
          rw [hprod0, hsum]

private theorem sum_Ico_inv_add_one_le {r n : ℕ} (hrn : r ≤ n) (hn : 1 ≤ n) :
    ∑ s ∈ Finset.Ico r n, ((s : ℝ) + 1)⁻¹ ≤
      1 + Real.log (n : ℝ) - Real.log ((r : ℝ) + 1) := by
  have hlog_step : ∀ s : ℕ, 1 ≤ s →
      ((s : ℝ) + 1)⁻¹ ≤ Real.log ((s : ℝ) + 1) - Real.log (s : ℝ) := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs_pos hs1_pos)
    rw [Real.log_div hs_pos.ne' hs1_pos.ne'] at hlog
    have halg : (s : ℝ) / ((s : ℝ) + 1) - 1 = -((s : ℝ) + 1)⁻¹ := by
      field_simp [hs1_pos.ne']; ring
    linarith
  have htele : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ s ∈ Finset.Ico a b, ((s : ℝ) + 1)⁻¹ ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
    intro a b ha hab
    calc
      ∑ s ∈ Finset.Ico a b, ((s : ℝ) + 1)⁻¹
        ≤ ∑ s ∈ Finset.Ico a b, (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)) :=
          Finset.sum_le_sum fun s hs => hlog_step s (ha.trans (Finset.mem_Ico.mp hs).1)
      _ = (∑ s ∈ Finset.range b, (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ))) -
            (∑ s ∈ Finset.range a, (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ))) :=
          Finset.sum_Ico_eq_sub _ hab
      _ = (Real.log (b : ℝ) - Real.log (0 : ℝ)) - (Real.log (a : ℝ) - Real.log (0 : ℝ)) := by
          have hr : ∀ m : ℕ, ∑ s ∈ Finset.range m, (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)) =
              Real.log (m : ℝ) - Real.log (0 : ℝ) := fun m => by
            simpa [Nat.cast_add_one] using
              Finset.sum_range_sub (fun s : ℕ => Real.log (s : ℝ)) m
          rw [hr b, hr a]
      _ = Real.log (b : ℝ) - Real.log (a : ℝ) := by ring
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hsplit : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
      ext s; simp only [Finset.mem_Ico, zero_le, true_and, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest := htele le_rfl hn
    simp only [Nat.cast_zero, zero_add, inv_one, Nat.cast_one, Real.log_one, sub_zero] at hrest ⊢
    linarith
  · have hrest := htele hr_pos hrn
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hr1_pos_r : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hlog_step_r := Real.log_le_sub_one_of_pos (div_pos hr1_pos_r hr_pos_r)
    rw [Real.log_div hr1_pos_r.ne' hr_pos_r.ne'] at hlog_step_r
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have hdiff_le1 : ((r : ℝ) + 1) / (r : ℝ) - 1 ≤ 1 := by
      have : ((r : ℝ) + 1) / (r : ℝ) - 1 = (r : ℝ)⁻¹ := by field_simp [hr_pos_r.ne']; ring
      rw [this]; exact inv_le_one_of_one_le₀ hr_ge1
    linarith

private theorem sqrt_log_div_sq_le_rpow (s : ℕ) :
    Real.sqrt (24 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 2)) / ((s : ℝ) + 1) ^ 2 ≤
      10 / ((s : ℝ) + 1) ^ (5 / 4 : ℝ) := by
  let x : ℝ := (s : ℝ) + 1
  have hx1 : (1 : ℝ) ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hx_pos : 0 < x := by linarith
  have hs2_le : (s : ℝ) + 2 ≤ 2 * x := by dsimp only [x]; linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  let u : ℝ := x ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hu4 : u ^ 4 = x := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_s2 : Real.log ((s : ℝ) + 2) ≤ 4 * u := by
    calc
      Real.log ((s : ℝ) + 2) ≤ Real.log (2 * x) := Real.log_le_log hs2_pos hs2_le
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
      _ = Real.log 2 + Real.log (u ^ 4) := by rw [hu4]
      _ = Real.log 2 + 4 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 1 + 4 * (u - 1) := by linarith
      _ ≤ 4 * u := by linarith
  have hpow54 : x * u = x ^ (5 / 4 : ℝ) := by
    dsimp only [u]; nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos]; norm_num
  have hpow_le : x ^ (5 / 4 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hsq_34 : (10 * x ^ (3 / 4 : ℝ)) ^ 2 = 100 * x ^ (3 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
  have hinner : 24 * x * Real.log ((s : ℝ) + 2) ≤ (10 * x ^ (3 / 4 : ℝ)) ^ 2 := by
    calc
      24 * x * Real.log ((s : ℝ) + 2) ≤ 24 * x * (4 * u) := by gcongr
      _ = 96 * (x * u) := by ring
      _ = 96 * x ^ (5 / 4 : ℝ) := by rw [hpow54]
      _ ≤ 100 * x ^ (3 / 2 : ℝ) := by
          have : 0 ≤ x ^ (5 / 4 : ℝ) := Real.rpow_nonneg hx_pos.le _; linarith
      _ = (10 * x ^ (3 / 4 : ℝ)) ^ 2 := hsq_34.symm
  have hsqrt_le : Real.sqrt (24 * x * Real.log ((s : ℝ) + 2)) ≤ 10 * x ^ (3 / 4 : ℝ) :=
    (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
  have hx2_split : x ^ 2 = x ^ (3 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hx_pos, ← Real.rpow_natCast]; norm_num
  have h34_pos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have h54_pos : 0 < x ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  change Real.sqrt (24 * x * Real.log ((s : ℝ) + 2)) / x ^ 2 ≤ 10 / x ^ (5 / 4 : ℝ)
  calc
    Real.sqrt (24 * x * Real.log ((s : ℝ) + 2)) / x ^ 2
      ≤ (10 * x ^ (3 / 4 : ℝ)) / x ^ 2 := div_le_div_of_nonneg_right hsqrt_le (sq_nonneg x)
    _ = (10 * x ^ (3 / 4 : ℝ)) / (x ^ (3 / 4 : ℝ) * x ^ (5 / 4 : ℝ)) := by rw [hx2_split]
    _ = 10 / x ^ (5 / 4 : ℝ) := by field_simp [h34_pos.ne', h54_pos.ne']

private theorem prod_growth_factor_le (θ : HRNParams) :
    ∃ K > 0, ∀ {r n : ℕ}, r ≤ n → 1 ≤ n →
      ∏ s ∈ Finset.Ico r n,
        (1 + θ.growthExpIn / ((s : ℝ) + 1) +
          θ.deltaIn * Real.sqrt (24 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 2)) /
            ((s : ℝ) + 1) ^ 2) ≤
        K * ((n : ℝ) / ((r : ℝ) + 1)) ^ θ.growthExpIn := by
  have h54_sum : Summable (fun s : ℕ => (10 * θ.deltaIn) / ((s : ℝ) + 1) ^ (5 / 4 : ℝ)) := by
    have hbase : Summable (fun s : ℕ => (((s + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    have heq : (fun s : ℕ => (10 * θ.deltaIn) / ((s : ℝ) + 1) ^ (5 / 4 : ℝ)) =
        fun s : ℕ => (10 * θ.deltaIn) * (((s + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      funext s; rw [Nat.cast_add_one, div_eq_mul_inv]
    rw [heq]; exact hbase.mul_left (10 * θ.deltaIn)
  let S_eps : ℝ := ∑' s : ℕ, (10 * θ.deltaIn) / ((s : ℝ) + 1) ^ (5 / 4 : ℝ)
  refine ⟨Real.exp (θ.growthExpIn + S_eps), Real.exp_pos _, fun {r n} hrn hn => ?_⟩
  let eps : ℕ → ℝ := fun s =>
    θ.deltaIn * Real.sqrt (24 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 2)) / ((s : ℝ) + 1) ^ 2
  have heps_nn : ∀ s : ℕ, 0 ≤ eps s := fun s => by dsimp only [eps]; positivity [θ.deltaIn_pos]
  have hC1_nn : 0 ≤ θ.growthExpIn := θ.growthExpIn_nonneg
  have hprod_exp :
      ∏ s ∈ Finset.Ico r n, (1 + θ.growthExpIn / ((s : ℝ) + 1) + eps s) ≤
        Real.exp (∑ s ∈ Finset.Ico r n, (θ.growthExpIn / ((s : ℝ) + 1) + eps s)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun s _ => by have := heps_nn s; positivity) (fun s _ => ?_)
    have h1 := Real.add_one_le_exp (θ.growthExpIn / ((s : ℝ) + 1) + eps s)
    linarith
  have hsum1 : ∑ s ∈ Finset.Ico r n, θ.growthExpIn / ((s : ℝ) + 1) ≤
      θ.growthExpIn * (1 + Real.log (n : ℝ) - Real.log ((r : ℝ) + 1)) := by
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Ico_inv_add_one_le hrn hn) hC1_nn
  have hsum2 : ∑ s ∈ Finset.Ico r n, eps s ≤ S_eps := by
    have h1 : ∑ s ∈ Finset.Ico r n, eps s ≤ ∑ s ∈ Finset.range n, eps s :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs => Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) (fun s _ _ => heps_nn s)
    have h2 : ∑ s ∈ Finset.range n, eps s ≤
        ∑ s ∈ Finset.range n, (10 * θ.deltaIn) / ((s : ℝ) + 1) ^ (5 / 4 : ℝ) := by
      refine Finset.sum_le_sum fun s _ => ?_
      dsimp only [eps]; have hle := sqrt_log_div_sq_le_rpow s
      calc
        θ.deltaIn * Real.sqrt (24 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 2)) / ((s : ℝ) + 1) ^ 2
          = θ.deltaIn * (Real.sqrt (24 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 2)) /
              ((s : ℝ) + 1) ^ 2) := by ring
        _ ≤ θ.deltaIn * (10 / ((s : ℝ) + 1) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle θ.deltaIn_pos.le
        _ = (10 * θ.deltaIn) / ((s : ℝ) + 1) ^ (5 / 4 : ℝ) := by ring
    exact h1.trans (h2.trans (h54_sum.sum_le_tsum (Finset.range n)
      (fun s _ => by positivity [θ.deltaIn_pos])))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hexp_split :
      Real.exp (θ.growthExpIn * (1 + Real.log (n : ℝ) - Real.log ((r : ℝ) + 1)) + S_eps) =
        Real.exp (θ.growthExpIn + S_eps) * ((n : ℝ) / ((r : ℝ) + 1)) ^ θ.growthExpIn := by
    have harg : θ.growthExpIn * (1 + Real.log (n : ℝ) - Real.log ((r : ℝ) + 1)) + S_eps =
        (θ.growthExpIn + S_eps) + Real.log ((n : ℝ) / ((r : ℝ) + 1)) * θ.growthExpIn := by
      rw [Real.log_div hn_pos.ne' hr1_pos.ne']; ring
    rw [harg, Real.exp_add, Real.rpow_def_of_pos (div_pos hn_pos hr1_pos)]
  refine hprod_exp.trans ?_
  rw [Finset.sum_add_distrib]
  exact (Real.exp_le_exp.mpr (add_le_add hsum1 hsum2)).trans_eq hexp_split

private theorem sum_birth_prob_div_rpow_le (θ : HRNParams) (hβ : θ.beta < 1) {i : ℕ}
    (hi : 1 ≤ i) (n : ℕ) :
    ∑ t ∈ Finset.range n,
        (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1} / ((t : ℝ) + 2) ^ θ.growthExpIn ≤
      (1 - θ.beta)⁻¹ := by
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hzero : ∀ t ∈ Finset.range n,
        (hrnPathLaw θ).real {ω | (ω t).vertexCount = 1 - 1} /
          ((t : ℝ) + 2) ^ θ.growthExpIn = 0 := by
      intro t _
      have hemp : {ω : ℕ → HRNState | (ω t).vertexCount = 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := (ω t).vertexCount_pos; omega
      simp [hemp]
    rw [Finset.sum_eq_zero hzero]; positivity
  · have hi1 : 1 ≤ i - 1 := by omega
    have hle : ∑ t ∈ Finset.range n,
          (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1} /
            ((t : ℝ) + 2) ^ θ.growthExpIn ≤
        ∑ t ∈ Finset.range n, (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1} := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hpow_ge1 : (1 : ℝ) ≤ ((t : ℝ) + 2) ^ θ.growthExpIn :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) t]) θ.growthExpIn_nonneg
      exact div_le_self measureReal_nonneg hpow_ge1
    exact hle.trans (sum_range_measureReal_vertexCount_eq_le θ hβ (i - 1) hi1 n)

private theorem summable_eta_aux (θ : HRNParams) (C_inv : ℝ) :
    Summable (fun t : ℕ =>
      4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3 +
        ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) := by
  have h3 : Summable (fun t : ℕ => 4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3) := by
    have hb : Summable (fun t : ℕ => (((t + 2 : ℕ) : ℝ) ^ 3)⁻¹) :=
      (summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    simpa [Nat.cast_add, div_eq_mul_inv] using hb.mul_left (4 * (1 + θ.tildeDeltaIn))
  have h32 : Summable (fun t : ℕ =>
      ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) := by
    have hb : Summable (fun t : ℕ => (((t + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    have heq : (fun t : ℕ =>
          ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) =
        fun t : ℕ =>
          ((1 + C_inv) / (2 * (1 - θ.beta))) * (((t + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      funext t
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hpow : ((t : ℝ) + 1) ^ (3 / 2 : ℝ) = ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht1_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [Nat.cast_add_one, hpow, div_eq_mul_inv]
    rw [heq]; exact hb.mul_left _
  exact h3.add h32

/-! ### Uniform Degree Growth Bounds (Theorem 1) -/

/-- Uniform polynomial growth bound for the expected shifted in-degree indicator across all node
indices $i \ge 1$ and time steps $n \ge 1$:
$\mathbb{E}[(D_i^{\mathrm{in}}(n) + \tilde{\delta}_{\mathrm{in}})
\mathbf{1}_{i \le |V_n|}] / n^{C_1} \le M$. -/
theorem exists_bound_integral_shiftedInDegInd_div_rpow (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∃ M > 0, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 1 ≤ i →
      (∫ ω, shiftedInDegInd θ i n ω ∂(hrnPathLaw θ)) / ((n : ℝ) ^ θ.growthExpIn) ≤ M := by
  obtain ⟨C_inv, hCinv_pos, hrec⟩ := one_step_expectation_shiftedInDegInd θ hp hβ
  obtain ⟨K, hK_pos, hprod⟩ := prod_growth_factor_le θ
  have h1β_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have htd_nn : 0 ≤ θ.tildeDeltaIn := tildeDeltaIn_nonneg θ
  let eta : ℕ → ℝ := fun t =>
    4 * (1 + θ.tildeDeltaIn) / ((t : ℝ) + 2) ^ 3 +
      ((1 + C_inv) / (2 * (1 - θ.beta))) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))
  have heta_nn : ∀ t : ℕ, 0 ≤ eta t := fun t => by dsimp only [eta]; positivity
  let S_eta : ℝ := ∑' t : ℕ, eta t
  have hS_eta_nn : 0 ≤ S_eta := tsum_nonneg heta_nn
  let c_birth : ℝ := θ.alpha * θ.tildeDeltaIn + θ.gamma * (1 + θ.tildeDeltaIn)
  have hcb_nn : 0 ≤ c_birth := by
    dsimp only [c_birth]; positivity [θ.alpha_nonneg, θ.gamma_nonneg]
  let M : ℝ := K * (1 + θ.tildeDeltaIn) + K * S_eta + K * c_birth * (1 - θ.beta)⁻¹
  refine ⟨M, by positivity, fun n hn i hi => ?_⟩
  let y : ℕ → ℝ := fun t => ∫ ω, shiftedInDegInd θ i t ω ∂(hrnPathLaw θ)
  let a : ℕ → ℝ := fun t =>
    1 + θ.growthExpIn / ((t : ℝ) + 1) +
      θ.deltaIn * Real.sqrt (24 * ((t : ℝ) + 1) * Real.log ((t : ℝ) + 2)) / ((t : ℝ) + 1) ^ 2
  let p_birth : ℕ → ℝ := fun t => (hrnPathLaw θ).real {ω | (ω t).vertexCount = i - 1}
  let d : ℕ → ℝ := fun t => eta t + c_birth * p_birth t
  have ha_nn : ∀ t : ℕ, 0 ≤ a t := fun t => by
    dsimp only [a]; positivity [θ.growthExpIn_nonneg, θ.deltaIn_pos]
  have hy_rec : ∀ t : ℕ, y (t + 1) ≤ a t * y t + d t := fun t => by
    dsimp only [y, a, d, eta, p_birth]; linarith [hrec hi t]
  have hy0_le : y 0 ≤ 1 + θ.tildeDeltaIn := by
    have h1 : y 0 ≤ ∫ _, (1 + θ.tildeDeltaIn) ∂(hrnPathLaw θ) := by
      refine integral_mono_ae (integrable_shiftedInDegInd θ i 0) (integrable_const _) ?_
      filter_upwards [ae_isHRNTraj θ] with ω hω
      simpa using shiftedInDegInd_le_on_traj θ hω i 0
    simpa using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm0 : (∏ s ∈ Finset.Ico 0 n, a s) * y 0 ≤
      K * (1 + θ.tildeDeltaIn) * (n : ℝ) ^ θ.growthExpIn := by
    have hp0 := hprod (Nat.zero_le n) hn
    simp only [Nat.cast_zero, zero_add, div_one] at hp0
    have hy0_nn : 0 ≤ y 0 := integral_nonneg fun ω => shiftedInDegInd_nonneg θ i 0 ω
    exact (mul_le_mul hp0 hy0_le hy0_nn (by positivity)).trans_eq (by ring)
  have hsum_terms :
      ∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t ≤
        (K * S_eta + K * c_birth * (1 - θ.beta)⁻¹) * (n : ℝ) ^ θ.growthExpIn := by
    have hpt : ∀ t ∈ Finset.range n,
        (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t ≤
          (K * (eta t / ((t : ℝ) + 2) ^ θ.growthExpIn +
            c_birth * (p_birth t / ((t : ℝ) + 2) ^ θ.growthExpIn))) *
            (n : ℝ) ^ θ.growthExpIn := by
      intro t ht
      have hpt_prod := hprod (Finset.mem_range.mp ht) hn
      have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
      have hcast_t : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
      rw [hcast_t, Real.div_rpow hn_pos.le ht2_pos.le] at hpt_prod
      have hd_nn : 0 ≤ d t := add_nonneg (heta_nn t) (mul_nonneg hcb_nn measureReal_nonneg)
      exact (mul_le_mul_of_nonneg_right hpt_prod hd_nn).trans_eq (by dsimp only [d]; ring)
    have heta_bound : ∑ t ∈ Finset.range n, eta t / ((t : ℝ) + 2) ^ θ.growthExpIn ≤ S_eta :=
      (Finset.sum_le_sum fun t _ => div_le_self (heta_nn t)
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) t])
          θ.growthExpIn_nonneg)).trans
        ((summable_eta_aux θ C_inv).sum_le_tsum (Finset.range n) (fun t _ => heta_nn t))
    have hbirth_bound := sum_birth_prob_div_rpow_le θ hβ hi n
    calc
      ∑ t ∈ Finset.range n, (∏ s ∈ Finset.Ico (t + 1) n, a s) * d t
        ≤ ∑ t ∈ Finset.range n,
            (K * (eta t / ((t : ℝ) + 2) ^ θ.growthExpIn +
              c_birth * (p_birth t / ((t : ℝ) + 2) ^ θ.growthExpIn))) *
              (n : ℝ) ^ θ.growthExpIn := Finset.sum_le_sum hpt
      _ = (K * ((∑ t ∈ Finset.range n, eta t / ((t : ℝ) + 2) ^ θ.growthExpIn) +
            c_birth * (∑ t ∈ Finset.range n, p_birth t / ((t : ℝ) + 2) ^ θ.growthExpIn))) *
            (n : ℝ) ^ θ.growthExpIn := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (K * (S_eta + c_birth * (1 - θ.beta)⁻¹)) * (n : ℝ) ^ θ.growthExpIn := by gcongr
      _ = (K * S_eta + K * c_birth * (1 - θ.beta)⁻¹) * (n : ℝ) ^ θ.growthExpIn := by ring
  have hy_le : y n ≤ M * (n : ℝ) ^ θ.growthExpIn :=
    (unroll_linear_recurrence y a d ha_nn hy_rec n).trans
      ((add_le_add hterm0 hsum_terms).trans_eq (by dsimp only [M]; ring))
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr hy_le

/-- Uniform polynomial growth bound for expected in-degrees across all node indices $i \ge 1$
and time steps $n \ge 1$: $\mathbb{E}[D_i^{\mathrm{in}}(n)] / n^{C_1} \le M_1$. -/
theorem exists_bound_integral_inDegree_div_rpow (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∃ M₁ > 0, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 1 ≤ i →
      (∫ ω, ((ω n).inDegree i : ℝ) ∂(hrnPathLaw θ)) / ((n : ℝ) ^ θ.growthExpIn) ≤ M₁ := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_bound_integral_shiftedInDegInd_div_rpow θ hp hβ
  refine ⟨M₁, hM₁_pos, fun n hn i hi => ?_⟩
  have hn_pow_pos : 0 < (n : ℝ) ^ θ.growthExpIn :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hint_le : ∫ ω, ((ω n).inDegree i : ℝ) ∂(hrnPathLaw θ) ≤
      ∫ ω, shiftedInDegInd θ i n ω ∂(hrnPathLaw θ) :=
    integral_mono
      (integrable_degree_eval θ (fun s => s.inDegree i) (fun s => s.inDegree_le_edges_length i) n)
      (integrable_shiftedInDegInd θ i n) (fun ω => inDegree_le_shiftedInDegInd θ hi hp hβ n ω)
  exact (div_le_div_of_nonneg_right hint_le hn_pow_pos.le).trans (hM₁ n hn i hi)

/-- Uniform polynomial growth bound for expected out-degrees across all node indices $i \ge 1$
and time steps $n \ge 1$: $\mathbb{E}[D_i^{\mathrm{out}}(n)] / n^{C_2} \le M_2$, deduced from the
in-degree bound via edge-reversal duality. -/
theorem exists_bound_integral_outDegree_div_rpow (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∃ M₂ > 0, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 1 ≤ i →
      (∫ ω, ((ω n).outDegree i : ℝ) ∂(hrnPathLaw θ)) / ((n : ℝ) ^ θ.growthExpOut) ≤ M₂ := by
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    exists_bound_integral_inDegree_div_rpow θ.swapInOut (by simpa using hp) (by simpa using hβ)
  refine ⟨M₂, hM₂_pos, fun n hn i hi => ?_⟩
  have hrev_meas : Measurable (fun (ω : ℕ → HRNState) k => (ω k).reverse) :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  have hf_meas : Measurable (fun ω : ℕ → HRNState => ((ω n).inDegree i : ℝ)) :=
    (measurable_of_countable (fun s : HRNState => (s.inDegree i : ℝ))).comp (measurable_pi_apply n)
  have hint_eq : ∫ ω, ((ω n).outDegree i : ℝ) ∂(hrnPathLaw θ) =
      ∫ ω', ((ω' n).inDegree i : ℝ) ∂(hrnPathLaw θ.swapInOut) := by
    rw [← hrnPathLaw_map_reverse θ,
      integral_map hrev_meas.aemeasurable hf_meas.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp)
  rw [hint_eq, θ.growthExpOut_eq_swapInOut]
  exact hM₂ n hn i hi

/-- Uniform polynomial growth bounds for expected in-degrees and out-degrees across all node
indices $i \ge 1$ and time steps $n \ge 1$: there exist $M_1, M_2 > 0$ such that
$\sup_{i \ge 1} \mathbb{E}[D_i^{\mathrm{in}}(n)] / n^{C_1} \le M_1$ and
$\sup_{i \ge 1} \mathbb{E}[D_i^{\mathrm{out}}(n)] / n^{C_2} \le M_2$ for every $n \ge 1$. -/
theorem thm_focus (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ n : ℕ, 1 ≤ n →
      (⨆ i : {i : ℕ // 1 ≤ i},
        (∫ ω, ((ω n).inDegree i.1 : ℝ) ∂(hrnPathLaw θ)) / ((n : ℝ) ^ θ.growthExpIn)) ≤ M₁ ∧
      (⨆ i : {i : ℕ // 1 ≤ i},
        (∫ ω, ((ω n).outDegree i.1 : ℝ) ∂(hrnPathLaw θ)) / ((n : ℝ) ^ θ.growthExpOut)) ≤ M₂ := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_bound_integral_inDegree_div_rpow θ hp hβ
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_bound_integral_outDegree_div_rpow θ hp hβ
  have : Nonempty {i : ℕ // 1 ≤ i} := ⟨⟨1, le_rfl⟩⟩
  exact ⟨M₁, hM₁_pos, M₂, hM₂_pos, fun n hn =>
    ⟨ciSup_le fun i => hM₁ n hn i.1 i.2, ciSup_le fun i => hM₂ n hn i.1 i.2⟩⟩

end

end Papers.arxiv_2101_04611
