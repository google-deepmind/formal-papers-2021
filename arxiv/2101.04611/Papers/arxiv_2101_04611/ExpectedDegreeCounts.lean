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

public import Papers.arxiv_2101_04611.LimitDistribution
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Degree-Count Recurrence and $O_m(n^{-1/2})$ Convergence

This module formalizes the one-step conditional expectation recurrence for the in-degree counts
$N_m^{\mathrm{in}}(n)$, the deterministic approximation bound replacing $|V_n|$ by
$(1 - \beta)(n + 1)$, and the inductive $O_m(n^{-1/2})$ convergence
$\mathbb{E}[N_m^{\mathrm{in}}(n)] / n \to \tilde{\psi}_m^{\mathrm{in}}$ and
$\mathbb{E}[N_m^{\mathrm{out}}(n)] / n \to \tilde{\psi}_m^{\mathrm{out}}$ under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».degreeInWeight`: hybrid attachment weight assigned to any vertex of
  in-degree `k` in state `s`.
* `Papers.«arxiv-2101.04611».condExp_inDegCount_inc_piLE`: exact one-step conditional expectation
  of $N_m^{\mathrm{in}}(n + 1) - N_m^{\mathrm{in}}(n)$ given `MeasureTheory.Filtration.piLE n`.
* `Papers.«arxiv-2101.04611».degreeInWeight_sub_growthExpIn_eq`,
  `Papers.«arxiv-2101.04611».abs_degreeInWeight_mul_inDegCount_sub_le`,
  `Papers.«arxiv-2101.04611».abs_integral_degreeInWeight_mul_inDegCount_sub_le`: deterministic
  and $L^1$ approximation bounds replacing $|V_n|$ by $(1 - \beta)(n + 1)$.
* `Papers.«arxiv-2101.04611».limitDegreeProbIn_master_recurrence`: stationary master-equation
  identity for $\tilde{\psi}_m^{\mathrm{in}}$ in terms of the growth exponent $C_1$.
* `Papers.«arxiv-2101.04611».exists_const_abs_integral_inDegCount_div_succ_sub_le`,
  `Papers.«arxiv-2101.04611».tendsto_integral_inDegCount_div`,
  `Papers.«arxiv-2101.04611».tendsto_integral_outDegCount_div`: inductive $O_m(n^{-1/2})$ rate
  bound and convergence of $\mathbb{E}[N_m^{\mathrm{in}}(n)] / n$ and
  $\mathbb{E}[N_m^{\mathrm{out}}(n)] / n$ to $\tilde{\psi}_m^{\mathrm{in}}$ and
  $\tilde{\psi}_m^{\mathrm{out}}$.

## Source correspondence

* Section 3.3 (`\label{thm:degnum}`), Equations `\eqref{eq:psi_in}` and `\eqref{eq:psi_out}`, and
  Appendix C (`\label{sec:appthm3}`) in `HRN-arxiv.tex`
  (`arXiv:2101.04611v2`).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Degree-Indexed Attachment Weights -/

/-- Hybrid in-attachment probability assigned to any existing vertex of in-degree `k` in state
`s`. -/
def degreeInWeight (θ : HRNParams) (s : HRNState) (k : ℕ) : ℝ :=
  θ.p * ((k : ℝ) + θ.deltaIn) / ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ)) +
    (1 - θ.p) / (s.vertexCount : ℝ)

/-- Definitional expansion of `degreeInWeight`. -/
theorem degreeInWeight_def (θ : HRNParams) (s : HRNState) (k : ℕ) :
    degreeInWeight θ s k =
      θ.p * ((k : ℝ) + θ.deltaIn) / ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ)) +
        (1 - θ.p) / (s.vertexCount : ℝ) := by
  rfl

/-- Every vertex's hybrid in-attachment probability depends on the vertex only through its
in-degree. -/
theorem inAttachProb_eq_degreeInWeight (θ : HRNParams) (s : HRNState) (i : ℕ) :
    inAttachProb θ s i = degreeInWeight θ s (s.inDegree i) := by
  rw [inAttachProb_eq, degreeInWeight_def, mul_div_assoc, mul_one_div]

private theorem degreeInWeight_nonneg (θ : HRNParams) (s : HRNState) (k : ℕ) :
    0 ≤ degreeInWeight θ s k := by
  rw [degreeInWeight_def]
  have hnum : 0 ≤ θ.p * ((k : ℝ) + θ.deltaIn) :=
    mul_nonneg θ.p_nonneg (by positivity [θ.deltaIn_pos])
  have hden : 0 ≤ (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    positivity [θ.deltaIn_pos]
  exact add_nonneg (div_nonneg hnum hden)
    (div_nonneg θ.one_sub_p_nonneg (Nat.cast_nonneg _))

private theorem degreeInWeight_le_one_of_le (θ : HRNParams) (s : HRNState) {k : ℕ}
    (hk : k ≤ s.edges.length) :
    degreeInWeight θ s k ≤ 1 := by
  rw [degreeInWeight_def]
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hv_ge1 : (1 : ℝ) ≤ s.vertexCount := by exact_mod_cast s.vertexCount_pos
  have hden_pos : 0 < (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    have he : (0 : ℝ) < s.edges.length := Nat.cast_pos.mpr s.edges_length_pos
    have hd : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos
    linarith
  have hk_le : (k : ℝ) + θ.deltaIn ≤ (s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ) := by
    have hk' : (k : ℝ) ≤ s.edges.length := by exact_mod_cast hk
    have hd : θ.deltaIn ≤ θ.deltaIn * (s.vertexCount : ℝ) := by nlinarith [θ.deltaIn_pos]
    linarith
  have h1 : θ.p * ((k : ℝ) + θ.deltaIn) /
      ((s.edges.length : ℝ) + θ.deltaIn * (s.vertexCount : ℝ)) ≤ θ.p := by
    rw [div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hk_le θ.p_nonneg
  have h2 : (1 - θ.p) / (s.vertexCount : ℝ) ≤ 1 - θ.p :=
    div_le_self θ.one_sub_p_nonneg hv_ge1
  linarith

/-! ### One-Step Conditional Expectation of In-Degree Counts -/

private def stepChoiceEquivLocal (s : HRNState) :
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

private theorem sum_stepChoice_local (s : HRNState) {M : Type*} [AddCommMonoid M]
    (f : StepChoice s → M) :
    ∑ c : StepChoice s, f c =
      (∑ i : ↥s.vertexSet, f (.sc1 i)) +
      (∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet, f (.sc2 j i)) +
      (∑ j : ↥s.vertexSet, f (.sc3 j)) := by
  rw [Fintype.sum_equiv (stepChoiceEquivLocal s) f
    (fun x => f ((stepChoiceEquivLocal s).symm x)) (fun _ => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, stepChoiceEquivLocal,
    Equiv.coe_fn_symm_mk, add_assoc]

private theorem sum_inAttachProb_indicator (θ : HRNParams) (s : HRNState) (k : ℕ) :
    ∑ i : ↥s.vertexSet,
        inAttachProb θ s i.1 * (if s.inDegree i.1 = k then (1 : ℝ) else 0) =
      degreeInWeight θ s k * (s.inDegCount k : ℝ) := by
  rw [Finset.sum_coe_sort s.vertexSet
    (fun i => inAttachProb θ s i * (if s.inDegree i = k then (1 : ℝ) else 0))]
  have hterm : ∀ i ∈ s.vertexSet,
      inAttachProb θ s i * (if s.inDegree i = k then (1 : ℝ) else 0) =
        if s.inDegree i = k then degreeInWeight θ s k else 0 := by
    intro i _
    split_ifs with h
    · rw [mul_one, inAttachProb_eq_degreeInWeight, h]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← s.inDegCount_def k, mul_comm]

private theorem sum_inAttachProb_indicator_succ (θ : HRNParams) (s : HRNState) (m : ℕ) :
    ∑ i : ↥s.vertexSet,
        inAttachProb θ s i.1 * (if s.inDegree i.1 + 1 = m then (1 : ℝ) else 0) =
      if 1 ≤ m then degreeInWeight θ s (m - 1) * (s.inDegCount (m - 1) : ℝ) else 0 := by
  split_ifs with hm
  · have hiff : ∀ i : ↥s.vertexSet,
        (if s.inDegree i.1 + 1 = m then (1 : ℝ) else 0) =
          if s.inDegree i.1 = m - 1 then 1 else 0 := by
      intro i
      by_cases h : s.inDegree i.1 + 1 = m
      · have h' : s.inDegree i.1 = m - 1 := by omega
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : s.inDegree i.1 ≠ m - 1 := by omega
        rw [ite_eq_right h, ite_eq_right h']
    simp_rw [hiff]
    exact sum_inAttachProb_indicator θ s (m - 1)
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

private lemma one_le_inDegCount_of_inDegree_eq {s : HRNState} {m : ℕ}
    (i : ↥s.vertexSet) (hi : s.inDegree i.1 = m) :
    1 ≤ s.inDegCount m := by
  rw [s.inDegCount_def m]
  exact Finset.card_pos.mpr ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hi⟩⟩

private theorem sum_stepWeight_inDegCount_inc (θ : HRNParams) (s : HRNState) (m : ℕ) :
    ∑ c : StepChoice s,
        (stepWeight θ s c : ℝ) * (((applyStep s c).inDegCount m : ℝ) - (s.inDegCount m : ℝ)) =
      (θ.alpha + θ.beta) *
        ((if 1 ≤ m then degreeInWeight θ s (m - 1) * (s.inDegCount (m - 1) : ℝ) else 0) -
         degreeInWeight θ s m * (s.inDegCount m : ℝ)) +
      (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0) := by
  rw [sum_stepChoice_local]
  have hsc1_diff : ∀ i : ↥s.vertexSet,
      ((applyStep s (.sc1 i)).inDegCount m : ℝ) - (s.inDegCount m : ℝ) =
        (if m = 0 then (1 : ℝ) else 0) + (if s.inDegree i.1 + 1 = m then 1 else 0) -
          (if s.inDegree i.1 = m then 1 else 0) := by
    intro i
    rw [inDegCount_applyStep_sc1]
    have hle : (if s.inDegree i.1 = m then 1 else 0) ≤
        s.inDegCount m + (if m = 0 then 1 else 0) + (if s.inDegree i.1 + 1 = m then 1 else 0) := by
      by_cases h : s.inDegree i.1 = m
      · have h1 := one_le_inDegCount_of_inDegree_eq i h
        rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hsc2_diff : ∀ j i : ↥s.vertexSet,
      ((applyStep s (.sc2 j i)).inDegCount m : ℝ) - (s.inDegCount m : ℝ) =
        (if s.inDegree i.1 + 1 = m then (1 : ℝ) else 0) -
          (if s.inDegree i.1 = m then 1 else 0) := by
    intro j i
    rw [inDegCount_applyStep_sc2]
    have hle : (if s.inDegree i.1 = m then 1 else 0) ≤
        s.inDegCount m + (if s.inDegree i.1 + 1 = m then 1 else 0) := by
      by_cases h : s.inDegree i.1 = m
      · have h1 := one_le_inDegCount_of_inDegree_eq i h
        rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hsc3_diff : ∀ j : ↥s.vertexSet,
      ((applyStep s (.sc3 j)).inDegCount m : ℝ) - (s.inDegCount m : ℝ) =
        if m = 1 then (1 : ℝ) else 0 := by
    intro j
    rw [inDegCount_applyStep_sc3]
    push_cast
    ring
  have hsum_in : ∑ i : ↥s.vertexSet, inAttachProb θ s i.1 = 1 := by
    rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb]
  have hsum_out : ∑ j : ↥s.vertexSet, outAttachProb θ s j.1 = 1 := by
    rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb]
  have h1 : ∑ i : ↥s.vertexSet,
      (stepWeight θ s (.sc1 i) : ℝ) *
        (((applyStep s (.sc1 i)).inDegCount m : ℝ) - (s.inDegCount m : ℝ)) =
      (if m = 0 then θ.alpha else 0) +
        θ.alpha * (if 1 ≤ m then degreeInWeight θ s (m - 1) * (s.inDegCount (m - 1) : ℝ)
          else 0) -
        θ.alpha * (degreeInWeight θ s m * (s.inDegCount m : ℝ)) := by
    simp_rw [coe_stepWeight_sc1, hsc1_diff]
    have hexp : ∀ i : ↥s.vertexSet,
        θ.alpha * inAttachProb θ s i.1 *
          ((if m = 0 then (1 : ℝ) else 0) + (if s.inDegree i.1 + 1 = m then 1 else 0) -
            (if s.inDegree i.1 = m then 1 else 0)) =
        (θ.alpha * (if m = 0 then (1 : ℝ) else 0)) * inAttachProb θ s i.1 +
          θ.alpha * (inAttachProb θ s i.1 * (if s.inDegree i.1 + 1 = m then (1 : ℝ) else 0)) -
          θ.alpha * (inAttachProb θ s i.1 * (if s.inDegree i.1 = m then (1 : ℝ) else 0)) := by
      intro i; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_in, sum_inAttachProb_indicator_succ θ s m, sum_inAttachProb_indicator θ s m]
    split_ifs <;> ring
  have h2 : ∑ j : ↥s.vertexSet, ∑ i : ↥s.vertexSet,
      (stepWeight θ s (.sc2 j i) : ℝ) *
        (((applyStep s (.sc2 j i)).inDegCount m : ℝ) - (s.inDegCount m : ℝ)) =
      θ.beta * (if 1 ≤ m then degreeInWeight θ s (m - 1) * (s.inDegCount (m - 1) : ℝ)
        else 0) -
      θ.beta * (degreeInWeight θ s m * (s.inDegCount m : ℝ)) := by
    simp_rw [coe_stepWeight_sc2, hsc2_diff]
    have hexp : ∀ j i : ↥s.vertexSet,
        θ.beta * outAttachProb θ s j.1 * inAttachProb θ s i.1 *
          ((if s.inDegree i.1 + 1 = m then (1 : ℝ) else 0) -
            (if s.inDegree i.1 = m then 1 else 0)) =
        outAttachProb θ s j.1 *
          (θ.beta * (inAttachProb θ s i.1 * (if s.inDegree i.1 + 1 = m then (1 : ℝ) else 0)) -
           θ.beta * (inAttachProb θ s i.1 * (if s.inDegree i.1 = m then (1 : ℝ) else 0))) := by
      intro j i; ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_inAttachProb_indicator_succ θ s m, sum_inAttachProb_indicator θ s m,
      ← Finset.sum_mul, hsum_out, one_mul]
  have h3 : ∑ j : ↥s.vertexSet,
      (stepWeight θ s (.sc3 j) : ℝ) *
        (((applyStep s (.sc3 j)).inDegCount m : ℝ) - (s.inDegCount m : ℝ)) =
      if m = 1 then θ.gamma else 0 := by
    simp_rw [coe_stepWeight_sc3, hsc3_diff]
    have hexp : ∀ j : ↥s.vertexSet,
        θ.gamma * outAttachProb θ s j.1 * (if m = 1 then (1 : ℝ) else 0) =
          (θ.gamma * (if m = 1 then (1 : ℝ) else 0)) * outAttachProb θ s j.1 := by
      intro j; ring
    simp_rw [hexp, ← Finset.mul_sum, hsum_out]
    split_ifs <;> ring
  rw [h1, h2, h3]
  ring

/-- Exact one-step conditional expectation of the degree-`m` in-degree count increment
$N_m^{\mathrm{in}}(n + 1) - N_m^{\mathrm{in}}(n)$ given the natural history up to time `n`. -/
theorem condExp_inDegCount_inc_piLE (θ : HRNParams) (n m : ℕ) :
    (hrnPathLaw θ)[fun ω => ((ω (n + 1)).inDegCount m : ℝ) - ((ω n).inDegCount m : ℝ) |
      MeasureTheory.Filtration.piLE n] =ᵐ[hrnPathLaw θ]
    fun ω =>
      (θ.alpha + θ.beta) *
        ((if 1 ≤ m then degreeInWeight θ (ω n) (m - 1) * ((ω n).inDegCount (m - 1) : ℝ)
          else 0) -
         degreeInWeight θ (ω n) m * ((ω n).inDegCount m : ℝ)) +
      (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0) := by
  let g : HRNState → HRNState → ℝ := fun s s' =>
    if s.vertexCount ≤ n + 1 ∧ s'.vertexCount ≤ n + 2 then
      (s'.inDegCount m : ℝ) - (s.inDegCount m : ℝ)
    else 0
  have hg_bdd : ∃ C : ℝ, ∀ s s', |g s s'| ≤ C := by
    refine ⟨(n : ℝ) + 2, fun s s' => ?_⟩
    dsimp only [g]
    split_ifs with h
    · have h1 : (0 : ℝ) ≤ (s.inDegCount m : ℝ) := Nat.cast_nonneg _
      have h2 : (s.inDegCount m : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (s.inDegCount_le_vertexCount m).trans h.1
      have h3 : (0 : ℝ) ≤ (s'.inDegCount m : ℝ) := Nat.cast_nonneg _
      have h4 : (s'.inDegCount m : ℝ) ≤ (n : ℝ) + 2 := by
        exact_mod_cast (s'.inDegCount_le_vertexCount m).trans h.2
      rw [abs_le]
      constructor <;> linarith
    · rw [abs_zero]
      positivity
  have hce := condExp_piLE_step θ n g hg_bdd
  have hcongr_in : (fun ω : ℕ → HRNState => g (ω n) (ω (n + 1))) =ᵐ[hrnPathLaw θ]
      fun ω => ((ω (n + 1)).inDegCount m : ℝ) - ((ω n).inDegCount m : ℝ) := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    dsimp only [g]
    rw [ite_eq_left ⟨hω.vertexCount_le n, hω.vertexCount_le (n + 1)⟩]
  have hce' := (MeasureTheory.condExp_congr_ae hcongr_in).symm.trans hce
  filter_upwards [hce', ae_isHRNTraj θ] with ω hω_ce hω
  refine hω_ce.trans ?_
  have hstep : ∀ c : StepChoice (ω n),
      g (ω n) (applyStep (ω n) c) =
        ((applyStep (ω n) c).inDegCount m : ℝ) - ((ω n).inDegCount m : ℝ) := by
    intro c
    dsimp only [g]
    have hv1 : (ω n).vertexCount ≤ n + 1 := hω.vertexCount_le n
    have hv2 : (applyStep (ω n) c).vertexCount ≤ n + 2 := by
      cases c <;> simp <;> omega
    rw [ite_eq_left ⟨hv1, hv2⟩]
  simp_rw [hstep]
  exact sum_stepWeight_inDegCount_inc θ (ω n) m

/-! ### Deterministic and First-Moment Approximation Bounds -/

/-- Exact algebraic decomposition of the discrepancy obtained by replacing $|V_n|$ with
$(1 - \beta)(n + 1)$ in the hybrid attachment weight $(\alpha + \beta) w_n(k)$. -/
theorem degreeInWeight_sub_growthExpIn_eq (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n k : ℕ) :
    (θ.alpha + θ.beta) * degreeInWeight θ (ω n) k -
      θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) =
    (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
        (((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))) +
      (θ.alpha + θ.beta) * (1 - θ.p) /
        ((1 - θ.beta) * ((n : ℝ) + 1) * ((ω n).vertexCount : ℝ))) *
      ((1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)) := by
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have hq_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hq_ne : 1 - θ.beta ≠ 0 := hq_pos.ne'
  have hden1_pos : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_pos θ.deltaIn_pos hq_pos
    linarith
  have hden1_ne : 1 + θ.deltaIn * (1 - θ.beta) ≠ 0 := hden1_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  have hv_pos : (0 : ℝ) < ((ω n).vertexCount : ℝ) := Nat.cast_pos.mpr (ω n).vertexCount_pos
  have hv_ne : ((ω n).vertexCount : ℝ) ≠ 0 := hv_pos.ne'
  have hden2_pos : 0 < (n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ) := by
    have := mul_pos θ.deltaIn_pos hv_pos
    linarith
  have hden2_ne : (n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ) ≠ 0 := hden2_pos.ne'
  have helen : (((ω n).edges.length : ℝ)) = (n : ℝ) + 1 := by
    exact_mod_cast hω.edges_length n
  rw [degreeInWeight_def, helen, θ.growthExpIn_def, θ.tildeDeltaIn_def]
  field_simp [hp_ne, hq_ne, hden1_ne, hn1_ne, hv_ne, hden2_ne]
  ring

/-- Deterministic pathwise bound on the degree-`k` attachment drift error in terms of
$|(1 - \beta)(n + 1) - |V_n|| / (n + 1)$. -/
theorem abs_degreeInWeight_mul_inDegCount_sub_le (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) (k : ℕ) :
    ∃ C > 0, ∀ ω, IsHRNTraj ω → ∀ n : ℕ,
      |(θ.alpha + θ.beta) * degreeInWeight θ (ω n) k * ((ω n).inDegCount k : ℝ) -
        θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
          ((ω n).inDegCount k : ℝ)| ≤
        C * |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| / ((n : ℝ) + 1) := by
  let C : ℝ := θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) +
    (θ.alpha + θ.beta) * (1 - θ.p) / (1 - θ.beta) + 1
  have hq_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 : 0 ≤ θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) :=
      mul_nonneg (mul_nonneg θ.growthExpIn_nonneg θ.deltaIn_pos.le) (by positivity [θ.deltaIn_pos])
    have h2 : 0 ≤ (θ.alpha + θ.beta) * (1 - θ.p) / (1 - θ.beta) :=
      div_nonneg (mul_nonneg θ.alpha_add_beta_nonneg θ.one_sub_p_nonneg) hq_pos.le
    linarith
  refine ⟨C, hC_pos, fun ω hω n => ?_⟩
  have hid := degreeInWeight_sub_growthExpIn_eq θ hp hβ hω n k
  have hfac : (θ.alpha + θ.beta) * degreeInWeight θ (ω n) k * ((ω n).inDegCount k : ℝ) -
      θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
        ((ω n).inDegCount k : ℝ) =
      ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) k -
        θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1)) *
        ((ω n).inDegCount k : ℝ) := by ring
  rw [hfac, hid, abs_mul, abs_mul]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv_pos : (0 : ℝ) < ((ω n).vertexCount : ℝ) := Nat.cast_pos.mpr (ω n).vertexCount_pos
  have hden2_pos : 0 < (n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ) := by
    have := mul_pos θ.deltaIn_pos hv_pos
    linarith
  let A : ℝ := θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
      (((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))) +
    (θ.alpha + θ.beta) * (1 - θ.p) /
      ((1 - θ.beta) * ((n : ℝ) + 1) * ((ω n).vertexCount : ℝ))
  have hA_nonneg : 0 ≤ A := by
    dsimp only [A]
    have h1 : 0 ≤ θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
        (((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))) :=
      div_nonneg (mul_nonneg (mul_nonneg θ.growthExpIn_nonneg θ.deltaIn_pos.le)
        (by positivity [θ.deltaIn_pos])) (mul_pos hn1_pos hden2_pos).le
    have h2 : 0 ≤ (θ.alpha + θ.beta) * (1 - θ.p) /
        ((1 - θ.beta) * ((n : ℝ) + 1) * ((ω n).vertexCount : ℝ)) :=
      div_nonneg (mul_nonneg θ.alpha_add_beta_nonneg θ.one_sub_p_nonneg)
        (mul_pos (mul_pos hq_pos hn1_pos) hv_pos).le
    linarith
  have hN_nonneg : (0 : ℝ) ≤ ((ω n).inDegCount k : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg hA_nonneg, abs_of_nonneg hN_nonneg]
  have hN_le_V : ((ω n).inDegCount k : ℝ) ≤ ((ω n).vertexCount : ℝ) := by
    exact_mod_cast (ω n).inDegCount_le_vertexCount k
  have hV_le_N1 : ((ω n).vertexCount : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast hω.vertexCount_le n
  have hN_le_N1 : ((ω n).inDegCount k : ℝ) ≤ (n : ℝ) + 1 := hN_le_V.trans hV_le_N1
  have hterm1 : (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
      (((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ)))) *
      ((ω n).inDegCount k : ℝ) ≤
      (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn)) / ((n : ℝ) + 1) := by
    have hnum_nn : 0 ≤ θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) :=
      mul_nonneg (mul_nonneg θ.growthExpIn_nonneg θ.deltaIn_pos.le) (by positivity [θ.deltaIn_pos])
    have hden_ge : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤
        ((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ)) := by
      have : 0 ≤ θ.deltaIn * ((ω n).vertexCount : ℝ) := mul_nonneg θ.deltaIn_pos.le hv_pos.le
      nlinarith
    have hstep1 : θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
        (((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))) ≤
        θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) / (((n : ℝ) + 1) * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left hnum_nn (mul_pos hn1_pos hn1_pos) hden_ge
    calc
      (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
          (((n : ℝ) + 1) * ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ)))) *
          ((ω n).inDegCount k : ℝ)
        ≤ (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) /
            (((n : ℝ) + 1) * ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
          mul_le_mul hstep1 hN_le_N1 hN_nonneg (div_nonneg hnum_nn (by positivity))
      _ = (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn)) / ((n : ℝ) + 1) := by
          field_simp [hn1_pos.ne']
  have hterm2 : ((θ.alpha + θ.beta) * (1 - θ.p) /
      ((1 - θ.beta) * ((n : ℝ) + 1) * ((ω n).vertexCount : ℝ))) *
      ((ω n).inDegCount k : ℝ) ≤
      ((θ.alpha + θ.beta) * (1 - θ.p) / (1 - θ.beta)) / ((n : ℝ) + 1) := by
    have hnum_nn : 0 ≤ (θ.alpha + θ.beta) * (1 - θ.p) :=
      mul_nonneg θ.alpha_add_beta_nonneg θ.one_sub_p_nonneg
    calc
      ((θ.alpha + θ.beta) * (1 - θ.p) /
          ((1 - θ.beta) * ((n : ℝ) + 1) * ((ω n).vertexCount : ℝ))) *
          ((ω n).inDegCount k : ℝ)
        ≤ ((θ.alpha + θ.beta) * (1 - θ.p) /
            ((1 - θ.beta) * ((n : ℝ) + 1) * ((ω n).vertexCount : ℝ))) *
            ((ω n).vertexCount : ℝ) :=
          mul_le_mul_of_nonneg_left hN_le_V (by positivity)
      _ = ((θ.alpha + θ.beta) * (1 - θ.p) / (1 - θ.beta)) / ((n : ℝ) + 1) := by
          field_simp [hq_pos.ne', hn1_pos.ne', hv_pos.ne']
  have hAN_le : A * ((ω n).inDegCount k : ℝ) ≤ C / ((n : ℝ) + 1) := by
    have hadd : A * ((ω n).inDegCount k : ℝ) ≤
        (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn)) / ((n : ℝ) + 1) +
          ((θ.alpha + θ.beta) * (1 - θ.p) / (1 - θ.beta)) / ((n : ℝ) + 1) := by
      dsimp only [A]
      rw [add_mul]
      exact add_le_add hterm1 hterm2
    have hC_ge : (θ.growthExpIn * θ.deltaIn * ((k : ℝ) + θ.deltaIn) +
        (θ.alpha + θ.beta) * (1 - θ.p) / (1 - θ.beta)) / ((n : ℝ) + 1) ≤ C / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hn1_pos.le
    rw [← add_div] at hadd
    exact hadd.trans hC_ge
  calc
    A * |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| * ((ω n).inDegCount k : ℝ)
      = (A * ((ω n).inDegCount k : ℝ)) *
          |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| := by ring
    _ ≤ (C / ((n : ℝ) + 1)) *
          |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| :=
        mul_le_mul_of_nonneg_right hAN_le (abs_nonneg _)
    _ = C * |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| / ((n : ℝ) + 1) := by ring

private lemma measurable_state_eval {β : Type*} [MeasurableSpace β] (f : HRNState → β) (n : ℕ) :
    Measurable (fun ω : ℕ → HRNState => f (ω n)) :=
  (measurable_of_countable f).comp (measurable_pi_apply n)

private lemma integrable_of_ae_bound_traj (θ : HRNParams) (f : (ℕ → HRNState) → ℝ)
    (hf_meas : Measurable f) (B : ℝ)
    (hf_bdd : ∀ ω, IsHRNTraj ω → |f ω| ≤ B) :
    Integrable f (hrnPathLaw θ) := by
  refine (integrable_const (max B 0)).mono' hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_eq_abs]
  exact (hf_bdd ω hω).trans (le_max_left B 0)

/-- $O_k(n^{-1/2})$ expectation bound for the degree-`k` attachment drift error obtained by
combining `abs_degreeInWeight_mul_inDegCount_sub_le` with `integral_abs_dev_vertexCount_le`. -/
theorem abs_integral_degreeInWeight_mul_inDegCount_sub_le (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) (k : ℕ) :
    ∃ C > 0, ∀ n : ℕ,
      |∫ ω, ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) k * ((ω n).inDegCount k : ℝ) -
        θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
          ((ω n).inDegCount k : ℝ)) ∂(hrnPathLaw θ)| ≤
        C / Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_degreeInWeight_mul_inDegCount_sub_le θ hp hβ k
  refine ⟨C, hC_pos, fun n => ?_⟩
  let f : (ℕ → HRNState) → ℝ := fun ω =>
    (θ.alpha + θ.beta) * degreeInWeight θ (ω n) k * ((ω n).inDegCount k : ℝ) -
      θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) * ((ω n).inDegCount k : ℝ)
  have hf_meas : Measurable f :=
    measurable_state_eval (fun s : HRNState =>
      (θ.alpha + θ.beta) * degreeInWeight θ s k * (s.inDegCount k : ℝ) -
        θ.growthExpIn * ((k : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) * (s.inDegCount k : ℝ)) n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf_int : Integrable f (hrnPathLaw θ) := by
    refine integrable_of_ae_bound_traj θ f hf_meas C (fun ω hω => ?_)
    have hdev_le : |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| ≤ (n : ℝ) + 1 := by
      have hv1 : (1 : ℝ) ≤ ((ω n).vertexCount : ℝ) := by exact_mod_cast (ω n).vertexCount_pos
      have hv2 : ((ω n).vertexCount : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hω.vertexCount_le n
      have hβ0 : 0 ≤ θ.beta := θ.beta_nonneg
      have hβ1 : θ.beta ≤ 1 := θ.beta_le_one
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |f ω| ≤ C * |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)| / ((n : ℝ) + 1) :=
        hC ω hω n
      _ ≤ C * ((n : ℝ) + 1) / ((n : ℝ) + 1) := by gcongr
      _ = C := by field_simp [hn1_pos.ne']
  let g : (ℕ → HRNState) → ℝ := fun ω =>
    |(1 - θ.beta) * ((n : ℝ) + 1) - ((ω n).vertexCount : ℝ)|
  have hg_meas : Measurable g :=
    measurable_state_eval (fun s => |(1 - θ.beta) * ((n : ℝ) + 1) - (s.vertexCount : ℝ)|) n
  have hg_int : Integrable g (hrnPathLaw θ) := by
    refine integrable_of_ae_bound_traj θ g hg_meas ((n : ℝ) + 1) (fun ω hω => ?_)
    rw [abs_abs]
    have hv1 : (1 : ℝ) ≤ ((ω n).vertexCount : ℝ) := by exact_mod_cast (ω n).vertexCount_pos
    have hv2 : ((ω n).vertexCount : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hω.vertexCount_le n
    have hβ0 : 0 ≤ θ.beta := θ.beta_nonneg
    have hβ1 : θ.beta ≤ 1 := θ.beta_le_one
    rw [abs_le]
    constructor <;> nlinarith
  have hae : (fun ω => |f ω|) ≤ᵐ[hrnPathLaw θ] fun ω => (C / ((n : ℝ) + 1)) * g ω := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    calc
      |f ω| ≤ C * g ω / ((n : ℝ) + 1) := hC ω hω n
      _ = (C / ((n : ℝ) + 1)) * g ω := by ring
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt hn1_pos.le
  calc
    |∫ ω, f ω ∂(hrnPathLaw θ)|
      ≤ ∫ ω, |f ω| ∂(hrnPathLaw θ) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (C / ((n : ℝ) + 1)) * g ω ∂(hrnPathLaw θ) :=
        integral_mono_ae hf_int.abs (hg_int.const_mul _) hae
    _ = (C / ((n : ℝ) + 1)) * ∫ ω, g ω ∂(hrnPathLaw θ) := integral_const_mul _ _
    _ ≤ (C / ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (integral_abs_dev_vertexCount_le θ n) (by positivity)
    _ = C / Real.sqrt ((n : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hn1_pos.ne' hsqrt_pos.ne']
        calc
          C * Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)
            = C * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by ring
          _ = C * ((n : ℝ) + 1) := by rw [hsq]

/-! ### Stationary Master Recurrence and Inductive Rate Bound -/

private theorem growthExpIn_mul_expRateIn (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    θ.growthExpIn * expRateIn θ = 1 := by
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have hab_ne : θ.alpha + θ.beta ≠ 0 := hab.ne'
  have hq_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hq_ne : 1 - θ.beta ≠ 0 := hq_pos.ne'
  have hden1_pos : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have := mul_pos θ.deltaIn_pos hq_pos
    linarith
  have hden1_ne : 1 + θ.deltaIn * (1 - θ.beta) ≠ 0 := hden1_pos.ne'
  rw [θ.growthExpIn_def, expRateIn_eq_one_add_mul_tildeDeltaIn θ hp hβ, θ.tildeDeltaIn_def]
  field_simp [hp_ne, hab_ne, hq_ne, hden1_ne]
  ring

/-- Stationary balance recurrence satisfied by $\tilde{\psi}_m^{\mathrm{in}}$ across all
$m \ge 0$, matching the limiting drift of the degree-count recurrence. -/
theorem limitDegreeProbIn_master_recurrence (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    limitDegreeProbIn θ m =
      θ.growthExpIn *
        ((if 1 ≤ m then ((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn else 0) *
          (if 1 ≤ m then limitDegreeProbIn θ (m - 1) else 0) -
         ((m : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ m) +
      (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0) := by
  have hprod : θ.growthExpIn * expRateIn θ = 1 :=
    growthExpIn_mul_expRateIn θ hp hab hβ
  have hlam_pos : 0 < expRateIn θ := expRateIn_pos θ hp hab
  have htilde_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  cases m with
  | zero =>
    have hnot : ¬ (1 ≤ (0 : ℕ)) := by decide
    simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_add, zero_mul, zero_ne_one, add_zero]
    rw [limitDegreeProbIn_zero_eq θ hp hab hβ]
    have hden_ne : expRateIn θ + θ.tildeDeltaIn ≠ 0 := (add_pos hlam_pos htilde_pos).ne'
    have hC1_eq : θ.growthExpIn = (expRateIn θ)⁻¹ := eq_inv_of_mul_eq_one_left hprod
    rw [hC1_eq]
    field_simp [hlam_pos.ne', hden_ne]
    ring
  | succ m =>
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [h1, ↓reduceIte, Nat.add_sub_cancel, hm_ne, add_zero]
    have hrec := limitDegreeProbIn_recurrence θ hp hab hβ m
    have h1_iff : (if m + 1 = 1 then θ.gamma else 0) = if m = 0 then θ.gamma else 0 := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hne1 : ¬ (m + 1 = 1) := by omega
        rw [ite_eq_right hne1, ite_eq_right hm0]
    rw [h1_iff]
    have hmul := congrArg (fun x => θ.growthExpIn * x) hrec
    have hlhs : θ.growthExpIn *
        ((((m : ℝ) + 1 + θ.tildeDeltaIn + expRateIn θ) * limitDegreeProbIn θ (m + 1))) =
        θ.growthExpIn * (((m + 1 : ℕ) : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ (m + 1) +
          (θ.growthExpIn * expRateIn θ) * limitDegreeProbIn θ (m + 1) := by
      push_cast; ring
    have hrhs : θ.growthExpIn *
        (((m : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ m +
          if m = 0 then θ.gamma * expRateIn θ else 0) =
        θ.growthExpIn * (((m : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ m) +
          (θ.growthExpIn * expRateIn θ) * (if m = 0 then θ.gamma else 0) := by
      split_ifs <;> ring
    rw [hlhs, hrhs, hprod, one_mul, one_mul] at hmul
    linarith

private lemma integrable_inDegCount_real (θ : HRNParams) (n k : ℕ) :
    Integrable (fun ω : ℕ → HRNState => ((ω n).inDegCount k : ℝ)) (hrnPathLaw θ) := by
  refine integrable_of_ae_bound_traj θ _
    (measurable_state_eval (fun s : HRNState => (s.inDegCount k : ℝ)) n) ((n : ℝ) + 1)
    (fun ω hω => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ((ω n).inDegCount_le_vertexCount k).trans (hω.vertexCount_le n)

private lemma integrable_degreeInWeight_mul_inDegCount (θ : HRNParams) (n k : ℕ) :
    Integrable (fun ω : ℕ → HRNState =>
      (θ.alpha + θ.beta) * degreeInWeight θ (ω n) k * ((ω n).inDegCount k : ℝ))
      (hrnPathLaw θ) := by
  refine integrable_of_ae_bound_traj θ _
    (measurable_state_eval (fun s : HRNState =>
      (θ.alpha + θ.beta) * degreeInWeight θ s k * (s.inDegCount k : ℝ)) n)
    ((n : ℝ) + 1) (fun ω hω => ?_)
  have hab_nn : 0 ≤ θ.alpha + θ.beta := θ.alpha_add_beta_nonneg
  have hab_le1 : θ.alpha + θ.beta ≤ 1 := θ.alpha_add_beta_le_one
  have hw_nn : 0 ≤ degreeInWeight θ (ω n) k := degreeInWeight_nonneg θ (ω n) k
  have hN_nn : (0 : ℝ) ≤ ((ω n).inDegCount k : ℝ) := Nat.cast_nonneg _
  have hN_le : ((ω n).inDegCount k : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast ((ω n).inDegCount_le_vertexCount k).trans (hω.vertexCount_le n)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hab_nn hw_nn) hN_nn)]
  by_cases hk : k ≤ (ω n).edges.length
  · have hw_le1 := degreeInWeight_le_one_of_le θ (ω n) hk
    have hprod1 : (θ.alpha + θ.beta) * degreeInWeight θ (ω n) k ≤ 1 := by nlinarith
    calc
      (θ.alpha + θ.beta) * degreeInWeight θ (ω n) k * ((ω n).inDegCount k : ℝ)
        ≤ 1 * ((n : ℝ) + 1) := mul_le_mul hprod1 hN_le hN_nn zero_le_one
      _ = (n : ℝ) + 1 := by ring
  · push Not at hk
    have h0 : (ω n).inDegCount k = 0 := by
      rw [(ω n).inDegCount_def k, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have := (ω n).inDegree_le_edges_length i
      omega
    rw [h0, Nat.cast_zero, mul_zero]
    positivity

/-- Inductive $O_m(n^{-1/2})$ convergence rate for the normalized expected in-degree counts:
$|\mathbb{E}[N_m^{\mathrm{in}}(n)] / (n + 1) - \tilde{\psi}_m^{\mathrm{in}}| \le M / \sqrt{n + 1}$
for all $n \ge 0$. -/
theorem exists_const_abs_integral_inDegCount_div_succ_sub_le (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    ∃ M ≥ 0, ∀ n : ℕ,
      |(∫ ω, ((ω n).inDegCount m : ℝ) ∂(hrnPathLaw θ)) / ((n : ℝ) + 1) -
        limitDegreeProbIn θ m| ≤ M / Real.sqrt ((n : ℝ) + 1) := by
  let E : ℕ → ℕ → ℝ := fun k n => ∫ ω, ((ω n).inDegCount k : ℝ) ∂(hrnPathLaw θ)
  let ψ : ℕ → ℝ := fun k => limitDegreeProbIn θ k
  let u : ℕ → ℕ → ℝ := fun k n => |E k n / ((n : ℝ) + 1) - ψ k|
  change ∃ M ≥ 0, ∀ n : ℕ, u m n ≤ M / Real.sqrt ((n : ℝ) + 1)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨C_curr, hC_curr_pos, hC_curr⟩ :=
      abs_integral_degreeInWeight_mul_inDegCount_sub_le θ hp hβ m
    have hex_prev : ∃ K_prev ≥ 0, ∀ n : ℕ,
        (if 1 ≤ m then
          θ.growthExpIn * (((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn) * u (m - 1) n +
          |∫ ω, ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) (m - 1) *
            ((ω n).inDegCount (m - 1) : ℝ) -
            θ.growthExpIn * (((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
              ((ω n).inDegCount (m - 1) : ℝ)) ∂(hrnPathLaw θ)|
        else 0) ≤ K_prev / Real.sqrt ((n : ℝ) + 1) := by
      split_ifs with hm1
      · obtain ⟨M_prev, hM_prev_nn, hM_prev⟩ := ih (m - 1) (by omega)
        obtain ⟨C_prev, hC_prev_pos, hC_prev⟩ :=
          abs_integral_degreeInWeight_mul_inDegCount_sub_le θ hp hβ (m - 1)
        let coeff : ℝ := θ.growthExpIn * (((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn)
        have hcoeff_nn : 0 ≤ coeff :=
          mul_nonneg θ.growthExpIn_nonneg (by positivity [θ.tildeDeltaIn_pos hp hβ])
        refine ⟨coeff * M_prev + C_prev, by positivity, fun n => ?_⟩
        calc
          coeff * u (m - 1) n +
              |∫ ω, ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) (m - 1) *
                ((ω n).inDegCount (m - 1) : ℝ) -
                θ.growthExpIn * (((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
                  ((ω n).inDegCount (m - 1) : ℝ)) ∂(hrnPathLaw θ)|
            ≤ coeff * (M_prev / Real.sqrt ((n : ℝ) + 1)) +
                C_prev / Real.sqrt ((n : ℝ) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (hM_prev n) hcoeff_nn) (hC_prev n)
          _ = (coeff * M_prev + C_prev) / Real.sqrt ((n : ℝ) + 1) := by ring
      · exact ⟨0, le_rfl, fun _ => by simp⟩
    obtain ⟨K_prev, hK_prev_nn, hK_prev⟩ := hex_prev
    let μ : ℝ := θ.growthExpIn * ((m : ℝ) + θ.tildeDeltaIn) + 1
    have htilde_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
    have hμ_ge1 : 1 ≤ μ := by
      dsimp only [μ]
      have : 0 ≤ θ.growthExpIn * ((m : ℝ) + θ.tildeDeltaIn) :=
        mul_nonneg θ.growthExpIn_nonneg (by positivity)
      linarith
    have hμ_gt_half : (1 / 2 : ℝ) < μ := by linarith
    let K : ℝ := Real.sqrt 2 * (K_prev + C_curr)
    have hK_nn : 0 ≤ K := by positivity
    let n₀ : ℕ := Nat.ceil μ
    have hrec_chung : ∀ n ≥ n₀,
        u m (n + 1) ≤ (1 - μ / ((n : ℝ) + 2)) * u m n + K / ((n : ℝ) + 2) ^ (1 + (1 / 2 : ℝ)) := by
      intro n hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hμ_le_n : μ ≤ (n : ℝ) := (Nat.le_ceil μ).trans (by exact_mod_cast hn)
      have h1_sub_nn : 0 ≤ 1 - μ / ((n : ℝ) + 2) := by
        rw [sub_nonneg, div_le_one hn2_pos]
        linarith
      have htower : E m (n + 1) - E m n =
          ∫ ω, (((ω (n + 1)).inDegCount m : ℝ) - ((ω n).inDegCount m : ℝ)) ∂(hrnPathLaw θ) := by
        dsimp only [E]
        rw [← integral_sub (integrable_inDegCount_real θ (n + 1) m)
          (integrable_inDegCount_real θ n m)]
      have hce_int : ∫ ω, (((ω (n + 1)).inDegCount m : ℝ) - ((ω n).inDegCount m : ℝ))
            ∂(hrnPathLaw θ) =
          ∫ ω, ((θ.alpha + θ.beta) *
            ((if 1 ≤ m then degreeInWeight θ (ω n) (m - 1) * ((ω n).inDegCount (m - 1) : ℝ)
              else 0) -
             degreeInWeight θ (ω n) m * ((ω n).inDegCount m : ℝ)) +
            (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0))
            ∂(hrnPathLaw θ) := by
        rw [← integral_condExp ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)).le n),
          integral_congr_ae (condExp_inDegCount_inc_piLE θ n m)]
      let W_curr : (ℕ → HRNState) → ℝ := fun ω =>
        (θ.alpha + θ.beta) * degreeInWeight θ (ω n) m * ((ω n).inDegCount m : ℝ)
      let W_prev : (ℕ → HRNState) → ℝ := fun ω =>
        if 1 ≤ m then
          (θ.alpha + θ.beta) * degreeInWeight θ (ω n) (m - 1) * ((ω n).inDegCount (m - 1) : ℝ)
        else 0
      let b_m : ℝ := (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0)
      have hW_curr_int : Integrable W_curr (hrnPathLaw θ) :=
        integrable_degreeInWeight_mul_inDegCount θ n m
      have hW_prev_int : Integrable W_prev (hrnPathLaw θ) := by
        dsimp only [W_prev]
        split_ifs
        · exact integrable_degreeInWeight_mul_inDegCount θ n (m - 1)
        · exact integrable_const 0
      have hsplit_int : ∫ ω, ((θ.alpha + θ.beta) *
            ((if 1 ≤ m then degreeInWeight θ (ω n) (m - 1) * ((ω n).inDegCount (m - 1) : ℝ)
              else 0) -
             degreeInWeight θ (ω n) m * ((ω n).inDegCount m : ℝ)) +
            (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0))
            ∂(hrnPathLaw θ) =
          (∫ ω, W_prev ω ∂(hrnPathLaw θ)) - (∫ ω, W_curr ω ∂(hrnPathLaw θ)) + b_m := by
        have hfun : (fun ω : ℕ → HRNState => (θ.alpha + θ.beta) *
              ((if 1 ≤ m then degreeInWeight θ (ω n) (m - 1) * ((ω n).inDegCount (m - 1) : ℝ)
                else 0) -
               degreeInWeight θ (ω n) m * ((ω n).inDegCount m : ℝ)) +
              (if m = 0 then θ.alpha else 0) + (if m = 1 then θ.gamma else 0)) =
            fun ω => (W_prev ω - W_curr ω) + b_m := by
          funext ω
          dsimp only [W_prev, W_curr, b_m]
          split_ifs <;> ring
        rw [hfun,
          integral_add (f := fun ω => W_prev ω - W_curr ω) (g := fun _ => b_m)
            (hW_prev_int.sub hW_curr_int) (integrable_const b_m),
          integral_sub hW_prev_int hW_curr_int, integral_const, probReal_univ, one_smul]
      let c_curr : ℝ := (m : ℝ) + θ.tildeDeltaIn
      let c_prev : ℝ := if 1 ≤ m then ((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn else 0
      let E_prev : ℝ := if 1 ≤ m then E (m - 1) n else 0
      let ψ_prev : ℝ := if 1 ≤ m then ψ (m - 1) else 0
      let err_curr : ℝ := (∫ ω, W_curr ω ∂(hrnPathLaw θ)) -
        θ.growthExpIn * c_curr / ((n : ℝ) + 1) * E m n
      let err_prev : ℝ := if 1 ≤ m then
        (∫ ω, ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) (m - 1) *
          ((ω n).inDegCount (m - 1) : ℝ)) ∂(hrnPathLaw θ)) -
          θ.growthExpIn * (((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) * E (m - 1) n
      else 0
      have herr_curr_eq : err_curr = ∫ ω, ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) m *
          ((ω n).inDegCount m : ℝ) -
          θ.growthExpIn * ((m : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
            ((ω n).inDegCount m : ℝ)) ∂(hrnPathLaw θ) := by
        dsimp only [err_curr, W_curr, c_curr, E]
        rw [integral_sub hW_curr_int
          ((integrable_inDegCount_real θ n m).const_mul _), integral_const_mul]
      have herr_prev_eq : err_prev = if 1 ≤ m then
          ∫ ω, ((θ.alpha + θ.beta) * degreeInWeight θ (ω n) (m - 1) *
            ((ω n).inDegCount (m - 1) : ℝ) -
            θ.growthExpIn * (((m - 1 : ℕ) : ℝ) + θ.tildeDeltaIn) / ((n : ℝ) + 1) *
              ((ω n).inDegCount (m - 1) : ℝ)) ∂(hrnPathLaw θ)
        else 0 := by
        dsimp only [err_prev, E]
        split_ifs
        · rw [integral_sub (integrable_degreeInWeight_mul_inDegCount θ n (m - 1))
            ((integrable_inDegCount_real θ n (m - 1)).const_mul _), integral_const_mul]
        · rfl
      have hW_prev_val : (∫ ω, W_prev ω ∂(hrnPathLaw θ)) =
          θ.growthExpIn * c_prev / ((n : ℝ) + 1) * E_prev + err_prev := by
        dsimp only [W_prev, c_prev, E_prev, err_prev]
        split_ifs
        · ring
        · simp
      have hW_curr_val : (∫ ω, W_curr ω ∂(hrnPathLaw θ)) =
          θ.growthExpIn * c_curr / ((n : ℝ) + 1) * E m n + err_curr := by
        dsimp only [err_curr]; ring
      have hE_rec : E m (n + 1) = E m n +
          θ.growthExpIn * c_prev / ((n : ℝ) + 1) * E_prev -
          θ.growthExpIn * c_curr / ((n : ℝ) + 1) * E m n + b_m + err_prev - err_curr := by
        have h1 := htower.trans (hce_int.trans hsplit_int)
        rw [hW_prev_val, hW_curr_val] at h1
        linarith
      have hψ_rec : ψ m = θ.growthExpIn * (c_prev * ψ_prev - c_curr * ψ m) + b_m := by
        have h := limitDegreeProbIn_master_recurrence θ hp hab hβ m
        dsimp only [ψ, c_prev, ψ_prev, c_curr, b_m]
        linarith
      have hdiff_exact : E m (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) - ψ m =
          (1 - μ / ((n : ℝ) + 2)) * (E m n / ((n : ℝ) + 1) - ψ m) +
            (θ.growthExpIn * c_prev / ((n : ℝ) + 2)) * (E_prev / ((n : ℝ) + 1) - ψ_prev) +
            (err_prev - err_curr) / ((n : ℝ) + 2) := by
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast, hE_rec]
        have hb : b_m = ψ m - θ.growthExpIn * (c_prev * ψ_prev - c_curr * ψ m) := by linarith
        rw [hb]
        dsimp only [μ, c_curr]
        field_simp [hn1_pos.ne', hn2_pos.ne']
        ring
      have hcoeff_prev_nn : 0 ≤ θ.growthExpIn * c_prev / ((n : ℝ) + 2) := by
        have hc_nn : 0 ≤ c_prev := by
          dsimp only [c_prev]; split_ifs
          · positivity
          · exact le_rfl
        exact div_nonneg (mul_nonneg θ.growthExpIn_nonneg hc_nn) hn2_pos.le
      have habs_step : u m (n + 1) ≤
          (1 - μ / ((n : ℝ) + 2)) * u m n +
            (θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| +
              (|err_prev| + |err_curr|)) / ((n : ℝ) + 2) := by
        dsimp only [u]
        rw [hdiff_exact]
        have htri1 := abs_add_le
          ((1 - μ / ((n : ℝ) + 2)) * (E m n / ((n : ℝ) + 1) - ψ m) +
            (θ.growthExpIn * c_prev / ((n : ℝ) + 2)) * (E_prev / ((n : ℝ) + 1) - ψ_prev))
          ((err_prev - err_curr) / ((n : ℝ) + 2))
        have htri2 := abs_add_le
          ((1 - μ / ((n : ℝ) + 2)) * (E m n / ((n : ℝ) + 1) - ψ m))
          ((θ.growthExpIn * c_prev / ((n : ℝ) + 2)) * (E_prev / ((n : ℝ) + 1) - ψ_prev))
        rw [abs_div, abs_of_pos hn2_pos] at htri1
        rw [abs_mul, abs_mul, abs_of_nonneg h1_sub_nn, abs_of_nonneg hcoeff_prev_nn] at htri2
        have hsub_abs : |err_prev - err_curr| ≤ |err_prev| + |err_curr| := abs_sub _ _
        have hdiv_sub : |err_prev - err_curr| / ((n : ℝ) + 2) ≤
            (|err_prev| + |err_curr|) / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_right hsub_abs hn2_pos.le
        have hcomb : θ.growthExpIn * c_prev / ((n : ℝ) + 2) * |E_prev / ((n : ℝ) + 1) - ψ_prev| +
            (|err_prev| + |err_curr|) / ((n : ℝ) + 2) =
            (θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| +
              (|err_prev| + |err_curr|)) / ((n : ℝ) + 2) := by ring
        linarith
      have hnum_bound : θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| +
          (|err_prev| + |err_curr|) ≤ (K_prev + C_curr) / Real.sqrt ((n : ℝ) + 1) := by
        have hprev_term : θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| + |err_prev| ≤
            K_prev / Real.sqrt ((n : ℝ) + 1) := by
          have hk := hK_prev n
          rw [herr_prev_eq]
          dsimp only [c_prev, E_prev, ψ_prev, u, E, ψ]
          split_ifs at hk ⊢
          · exact hk
          · simpa using hk
        have hcurr_term : |err_curr| ≤ C_curr / Real.sqrt ((n : ℝ) + 1) := by
          rw [herr_curr_eq]
          exact hC_curr n
        calc
          θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| + (|err_prev| + |err_curr|)
            = (θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| + |err_prev|) +
                |err_curr| := by ring
          _ ≤ K_prev / Real.sqrt ((n : ℝ) + 1) + C_curr / Real.sqrt ((n : ℝ) + 1) :=
              add_le_add hprev_term hcurr_term
          _ = (K_prev + C_curr) / Real.sqrt ((n : ℝ) + 1) := by ring
      have hsqrt1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
      have hsqrt2_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr hn2_pos
      have hsqrt_le : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hrpow_eq : ((n : ℝ) + 2) ^ (1 + (1 / 2 : ℝ)) =
          ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) := by
        rw [Real.rpow_add hn2_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have htail_bound : ((K_prev + C_curr) / Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) + 2) ≤
          K / ((n : ℝ) + 2) ^ (1 + (1 / 2 : ℝ)) := by
        rw [hrpow_eq, div_div]
        have hKC_nn : 0 ≤ K_prev + C_curr := add_nonneg hK_prev_nn hC_curr_pos.le
        have hden_le : ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) ≤
            Real.sqrt 2 * (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          calc
            ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2)
              ≤ ((n : ℝ) + 2) * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hsqrt_le hn2_pos.le
            _ = Real.sqrt 2 * (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by ring
        have hden_pos1 : 0 < ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) :=
          mul_pos hn2_pos hsqrt2_pos
        calc
          (K_prev + C_curr) / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 2))
            = (Real.sqrt 2 * (K_prev + C_curr)) /
                (Real.sqrt 2 * (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
              field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
                hsqrt1_pos.ne', hn2_pos.ne']
          _ ≤ (Real.sqrt 2 * (K_prev + C_curr)) /
                (((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos1 hden_le
          _ = K / (((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2)) := rfl
      have hdiv_num : (θ.growthExpIn * c_prev * |E_prev / ((n : ℝ) + 1) - ψ_prev| +
          (|err_prev| + |err_curr|)) / ((n : ℝ) + 2) ≤
          ((K_prev + C_curr) / Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_right hnum_bound hn2_pos.le
      linarith
    obtain ⟨M, hM_nn, hM⟩ := ProbabilityTheory.chung_rate_harmonic_bigO
      (u := u m) (fun n => abs_nonneg _) (γ := 2) (q := 1 / 2) (μ := μ) (K := K)
      (by norm_num) (by norm_num) hμ_gt_half hK_nn (n₀ := n₀) hrec_chung
    refine ⟨M, hM_nn, fun n => ?_⟩
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hn1_pos.le (by linarith) (by norm_num)
    have hmul_le : Real.sqrt ((n : ℝ) + 1) * u m n ≤ M := by
      calc
        Real.sqrt ((n : ℝ) + 1) * u m n ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) * u m n :=
          mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
        _ ≤ M := hM n
    exact (le_div_iff₀' hsqrt_pos).mpr hmul_le

/-- Convergence of the expected normalized in-degree count
$\mathbb{E}[N_m^{\mathrm{in}}(n)] / n \to \tilde{\psi}_m^{\mathrm{in}}$ as $n \to \infty$. -/
theorem tendsto_integral_inDegCount_div (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (∫ ω, ((ω n).inDegCount m : ℝ) ∂(hrnPathLaw θ)) / (n : ℝ))
      Filter.atTop (nhds (limitDegreeProbIn θ m)) := by
  obtain ⟨M, _, hM⟩ :=
    exists_const_abs_integral_inDegCount_div_succ_sub_le θ hp hab hβ m
  let E : ℕ → ℝ := fun n => ∫ ω, ((ω n).inDegCount m : ℝ) ∂(hrnPathLaw θ)
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hM_zero : Tendsto (fun n : ℕ => M / Real.sqrt ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop hsqrt_atTop
  have hsucc : Tendsto (fun n : ℕ => E n / ((n : ℝ) + 1)) atTop (nhds (limitDegreeProbIn θ m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      hM_zero (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards with n
    rw [Real.norm_eq_abs]
    exact hM n
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  have hmul := hratio.mul hsucc
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  dsimp only [E]
  field_simp [hn_pos.ne', hn1_pos.ne']

/-- Convergence of the expected normalized out-degree count
$\mathbb{E}[N_m^{\mathrm{out}}(n)] / n \to \tilde{\psi}_m^{\mathrm{out}}$ as $n \to \infty$,
obtained from `tendsto_integral_inDegCount_div` by edge-reversal duality. -/
theorem tendsto_integral_outDegCount_div (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (∫ ω, ((ω n).outDegCount m : ℝ) ∂(hrnPathLaw θ)) / (n : ℝ))
      Filter.atTop (nhds (limitDegreeProbOut θ m)) := by
  have h := tendsto_integral_inDegCount_div θ.swapInOut
    (by simpa using hp) (by simpa [add_comm] using hbg) (by simpa using hβ) m
  let revPath : (ℕ → HRNState) → (ℕ → HRNState) := fun ω k => (ω k).reverse
  have hrev_meas : Measurable revPath :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  have hint_eq : ∀ n : ℕ,
      (∫ ω, ((ω n).inDegCount m : ℝ) ∂(hrnPathLaw θ.swapInOut)) =
        ∫ ω, ((ω n).outDegCount m : ℝ) ∂(hrnPathLaw θ) := by
    intro n
    have hf_meas : Measurable (fun ω : ℕ → HRNState => ((ω n).inDegCount m : ℝ)) :=
      measurable_state_eval (fun s : HRNState => (s.inDegCount m : ℝ)) n
    rw [← hrnPathLaw_map_reverse θ,
      integral_map hrev_meas.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [revPath]
  simpa only [hint_eq, ← limitDegreeProbOut_eq_swapInOut] using h

end

end Papers.arxiv_2101_04611
