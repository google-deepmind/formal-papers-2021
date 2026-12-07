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

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.ExpectedDegrees
public import Papers.arxiv_2101_04611.MartingaleConvergence
public import Papers.arxiv_2101_04611.DegreeCounts
public import Papers.arxiv_2101_04611.RealData

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Multigraph Bridges and Non-Degenerate Joint-Hypothesis Witnesses

This module connects `HRNState` to the shared `DirectedMultigraph` carrier from
`PaperLib.Combinatorics.MatrixTree.Directed` and provides unconditional, non-degenerate
joint-hypothesis witness theorems instantiating the main theorems of Wang and Zhang
(`arXiv:2101.04611v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».HRNState.toDirectedMultigraph`,
  `Papers.«arxiv-2101.04611».HRNState.toDirectedMultigraph_indeg`,
  `Papers.«arxiv-2101.04611».HRNState.toDirectedMultigraph_outdeg`: canonical bridge from `HRNState`
  to `DirectedMultigraph ℕ (Fin s.edges.length)` preserving vertex in-degrees and out-degrees.
* `Papers.«arxiv-2101.04611».thm_focus_nondegenerate_witness`: unconditional non-degenerate
  witness instantiating `thm_focus` on `benchmarkParams`.
* `Papers.«arxiv-2101.04611».thm_mtg_nondegenerate_witness`: unconditional non-degenerate
  witness instantiating `thm_mtg` on `benchmarkParams` at vertices `1` and `2`.
* `Papers.«arxiv-2101.04611».thm_degnum_nondegenerate_witness`: unconditional non-degenerate
  witness instantiating `thm_degnum` on `benchmarkParams` with positive zero-degree limits.
* `Papers.«arxiv-2101.04611».pureUniformParams`,
  `Papers.«arxiv-2101.04611».integral_inDegree_one_pureUniformParams`,
  `Papers.«arxiv-2101.04611».not_thm_focus_at_p_zero`: pure uniform-attachment counterexample
  showing that `thm_focus` fails at `p = 0` (`C₁ = 0`) because $\mathbb{E}[D_1^{\mathrm{in}}(n)]$
  grows as the harmonic series.
* `Papers.«arxiv-2101.04611».witnessTraj5`,
  `Papers.«arxiv-2101.04611».isHRNTraj5_witnessTraj5`: concrete five-scenario trajectory taking
  `.sc1`, `.sc4`, and `.sc5` steps from `hrnInitialState`.

## Source correspondence

* Section 2, Section 3, and Section 5 in `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Canonical `DirectedMultigraph` Bridge -/

namespace HRNState

/-- Canonical `DirectedMultigraph` representation of an HRN state `s`, with vertex type `ℕ` and
edge index type `Fin s.edges.length`. -/
def toDirectedMultigraph (s : HRNState) : DirectedMultigraph ℕ (Fin s.edges.length) where
  src e := (s.edges.get e).1
  tgt e := (s.edges.get e).2

/-- Source vertex projection of `s.toDirectedMultigraph`. -/
theorem toDirectedMultigraph_src (s : HRNState) (e : Fin s.edges.length) :
    s.toDirectedMultigraph.src e = (s.edges.get e).1 := by
  simp [toDirectedMultigraph]

/-- Target vertex projection of `s.toDirectedMultigraph`. -/
theorem toDirectedMultigraph_tgt (s : HRNState) (e : Fin s.edges.length) :
    s.toDirectedMultigraph.tgt e = (s.edges.get e).2 := by
  simp [toDirectedMultigraph]

private theorem card_fin_filter_get {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun idx : Fin L.length ↦ P (L.get idx)).card =
      (L.filter (fun x => decide (P x))).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons]
    rw [Finset.card_filter, Fin.sum_univ_succ]
    have hcons : (List.filter (fun x => decide (P x)) (a :: L)).length =
        (if P a then 1 else 0) + (List.filter (fun x => decide (P x)) L).length := by
      by_cases h : P a <;> simp [h, Nat.add_comm]
    rw [hcons, ← ih, Finset.card_filter]
    rfl

/-- In-degree of vertex `i` in `s.toDirectedMultigraph` agrees with `s.inDegree i`. -/
@[simp]
theorem toDirectedMultigraph_indeg (s : HRNState) (i : ℕ) :
    s.toDirectedMultigraph.indeg i = s.inDegree i := by
  rw [DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def, s.inDegree_def]
  simp only [toDirectedMultigraph]
  exact card_fin_filter_get s.edges (fun e => e.2 = i)

/-- Out-degree of vertex `i` in `s.toDirectedMultigraph` agrees with `s.outDegree i`. -/
@[simp]
theorem toDirectedMultigraph_outdeg (s : HRNState) (i : ℕ) :
    s.toDirectedMultigraph.outdeg i = s.outDegree i := by
  rw [DirectedMultigraph.outdeg_def, DirectedMultigraph.outEdges_def, s.outDegree_def]
  simp only [toDirectedMultigraph]
  exact card_fin_filter_get s.edges (fun e => e.1 = i)

/-- Sum of `toDirectedMultigraph.indeg` over `s.vertexSet` equals `s.edges.length`. -/
theorem toDirectedMultigraph_sum_indeg (s : HRNState) :
    ∑ i ∈ s.vertexSet, s.toDirectedMultigraph.indeg i = s.edges.length := by
  simp only [toDirectedMultigraph_indeg]
  exact s.sum_inDegree

/-- Sum of `toDirectedMultigraph.outdeg` over `s.vertexSet` equals `s.edges.length`. -/
theorem toDirectedMultigraph_sum_outdeg (s : HRNState) :
    ∑ i ∈ s.vertexSet, s.toDirectedMultigraph.outdeg i = s.edges.length := by
  simp only [toDirectedMultigraph_outdeg]
  exact s.sum_outDegree

end HRNState

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness for `thm_focus` instantiated on `benchmarkParams`. -/
theorem thm_focus_nondegenerate_witness :
    0 < benchmarkParams.p ∧ benchmarkParams.beta < 1 ∧
    0 < benchmarkParams.growthExpIn ∧ benchmarkParams.growthExpIn < 1 ∧
    0 < benchmarkParams.growthExpOut ∧ benchmarkParams.growthExpOut < 1 ∧
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ n : ℕ, 1 ≤ n →
      (⨆ i : {i : ℕ // 1 ≤ i},
        (∫ ω, ((ω n).inDegree i.1 : ℝ) ∂(hrnPathLaw benchmarkParams)) /
          ((n : ℝ) ^ benchmarkParams.growthExpIn)) ≤ M₁ ∧
      (⨆ i : {i : ℕ // 1 ≤ i},
        (∫ ω, ((ω n).outDegree i.1 : ℝ) ∂(hrnPathLaw benchmarkParams)) /
          ((n : ℝ) ^ benchmarkParams.growthExpOut)) ≤ M₂ := by
  have hp : 0 < benchmarkParams.p := by simp
  have hβ : benchmarkParams.beta < 1 := by simp only [benchmarkParams_beta]; norm_num
  have hc1_pos : 0 < benchmarkParams.growthExpIn := by
    rw [benchmarkParams.growthExpIn_def]; simp; norm_num
  have hc2_pos : 0 < benchmarkParams.growthExpOut := by
    rw [benchmarkParams.growthExpOut_def]; simp; norm_num
  exact ⟨hp, hβ, hc1_pos, benchmarkParams.growthExpIn_lt_one hβ,
    hc2_pos, benchmarkParams.growthExpOut_lt_one hβ, thm_focus benchmarkParams hp hβ⟩

/-- Unconditional non-degenerate witness for `thm_mtg` instantiated on `benchmarkParams` at
vertices `1` and `2`. -/
theorem thm_mtg_nondegenerate_witness :
    0 < benchmarkParams.p ∧ benchmarkParams.beta < 1 ∧
    (∃ ζ₁ ξ₁ : (ℕ → HRNState) → ℝ, Measurable ζ₁ ∧ Measurable ξ₁ ∧
      ∀ᵐ ω ∂(hrnPathLaw benchmarkParams),
        Filter.Tendsto
          (fun n : ℕ =>
            (((ω n).inDegree 1 : ℝ) / ((n : ℝ) ^ benchmarkParams.growthExpIn),
             ((ω n).outDegree 1 : ℝ) / ((n : ℝ) ^ benchmarkParams.growthExpOut)))
          Filter.atTop (nhds (ζ₁ ω, ξ₁ ω))) ∧
    (∃ ζ₂ ξ₂ : (ℕ → HRNState) → ℝ, Measurable ζ₂ ∧ Measurable ξ₂ ∧
      ∀ᵐ ω ∂(hrnPathLaw benchmarkParams),
        Filter.Tendsto
          (fun n : ℕ =>
            (((ω n).inDegree 2 : ℝ) / ((n : ℝ) ^ benchmarkParams.growthExpIn),
             ((ω n).outDegree 2 : ℝ) / ((n : ℝ) ^ benchmarkParams.growthExpOut)))
          Filter.atTop (nhds (ζ₂ ω, ξ₂ ω))) := by
  have hp : 0 < benchmarkParams.p := by simp
  have hβ : benchmarkParams.beta < 1 := by simp only [benchmarkParams_beta]; norm_num
  exact ⟨hp, hβ, thm_mtg benchmarkParams hp hβ 1 le_rfl,
    thm_mtg benchmarkParams hp hβ 2 (by omega)⟩

/-- Unconditional non-degenerate witness for `thm_degnum` instantiated on `benchmarkParams`,
including strict positivity of the stationary zero-degree limits. -/
theorem thm_degnum_nondegenerate_witness :
    0 < benchmarkParams.p ∧ 0 < benchmarkParams.alpha + benchmarkParams.beta ∧
    0 < benchmarkParams.beta + benchmarkParams.gamma ∧ benchmarkParams.beta < 1 ∧
    0 < limitDegreeProbIn benchmarkParams 0 ∧ 0 < limitDegreeProbOut benchmarkParams 0 ∧
    ∀ m : ℕ,
      MeasureTheory.TendstoInMeasure (hrnPathLaw benchmarkParams)
        (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).inDegCount m : ℝ) / (n : ℝ))
        Filter.atTop (fun _ => limitDegreeProbIn benchmarkParams m) ∧
      MeasureTheory.TendstoInMeasure (hrnPathLaw benchmarkParams)
        (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).outDegCount m : ℝ) / (n : ℝ))
        Filter.atTop (fun _ => limitDegreeProbOut benchmarkParams m) := by
  have hp : 0 < benchmarkParams.p := by simp
  have hab : 0 < benchmarkParams.alpha + benchmarkParams.beta := by simp; norm_num
  have hbg : 0 < benchmarkParams.beta + benchmarkParams.gamma := by simp; norm_num
  have hβ : benchmarkParams.beta < 1 := by simp only [benchmarkParams_beta]; norm_num
  have hα : 0 < benchmarkParams.alpha := by simp
  have hγ : 0 < benchmarkParams.gamma := by simp
  have hin0 : 0 < limitDegreeProbIn benchmarkParams 0 := by
    rw [limitDegreeProbIn_zero_eq benchmarkParams hp hab hβ]
    have hlam := expRateIn_pos benchmarkParams hp hab
    have hdel := benchmarkParams.tildeDeltaIn_pos hp hβ
    positivity
  have hout0 : 0 < limitDegreeProbOut benchmarkParams 0 := by
    rw [limitDegreeProbOut_zero_eq benchmarkParams hp hbg hβ]
    have hlam := expRateOut_pos benchmarkParams hp hbg
    have hdel := tildeDeltaOut_pos benchmarkParams hp hβ
    positivity
  exact ⟨hp, hab, hbg, hβ, hin0, hout0, fun m => thm_degnum benchmarkParams hp hab hbg hβ m⟩

/-! ### Non-Degeneracy Counterexample for Theorem 1 at `p = 0` -/

/-- Pure uniform-attachment parameter tuple
$(\alpha, \beta, \gamma, p, \delta_{\mathrm{in}}, \delta_{\mathrm{out}}) = (1, 0, 0, 0, 1, 1)$
with $0 < \alpha + \beta$, $\beta < 1$, and $p = 0$, giving $C_1 = 0$. -/
def pureUniformParams : HRNParams where
  alpha := 1
  beta := 0
  gamma := 0
  p := 0
  deltaIn := 1
  deltaOut := 1
  alpha_nonneg := zero_le_one
  beta_nonneg := le_rfl
  gamma_nonneg := le_rfl
  sum_scenarios := by norm_num
  p_nonneg := le_rfl
  p_le_one := zero_le_one
  deltaIn_pos := zero_lt_one
  deltaOut_pos := zero_lt_one

@[simp] theorem pureUniformParams_alpha : pureUniformParams.alpha = 1 := by rfl
@[simp] theorem pureUniformParams_beta : pureUniformParams.beta = 0 := by rfl
@[simp] theorem pureUniformParams_gamma : pureUniformParams.gamma = 0 := by rfl
@[simp] theorem pureUniformParams_p : pureUniformParams.p = 0 := by rfl
@[simp] theorem pureUniformParams_deltaIn : pureUniformParams.deltaIn = 1 := by rfl
@[simp] theorem pureUniformParams_deltaOut : pureUniformParams.deltaOut = 1 := by rfl

@[simp]
theorem pureUniformParams_growthExpIn : pureUniformParams.growthExpIn = 0 := by
  rw [pureUniformParams.growthExpIn_def]
  simp

private theorem integrable_inDegree_eval (θ : HRNParams) (i n : ℕ) :
    Integrable (fun ω : ℕ → HRNState => ((ω n).inDegree i : ℝ)) (hrnPathLaw θ) := by
  have hm : Measurable (fun ω : ℕ → HRNState => ((ω n).inDegree i : ℝ)) :=
    (measurable_of_countable (fun s : HRNState => (s.inDegree i : ℝ))).comp
      (measurable_pi_apply n)
  refine (integrable_const ((n : ℝ) + 1)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω.inDegree_le i n

private theorem ae_vertexCount_pureUniformParams (k : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw pureUniformParams), (ω k).vertexCount = k + 1 := by
  have hint_const : Integrable (fun _ : ℕ → HRNState => (k : ℝ) + 1)
      (hrnPathLaw pureUniformParams) := integrable_const _
  have hint_vc : Integrable (fun ω : ℕ → HRNState => ((ω k).vertexCount : ℝ))
      (hrnPathLaw pureUniformParams) := integrable_vertexCount pureUniformParams k
  have hnonneg : (fun _ : ℕ → HRNState => (0 : ℝ)) ≤ᵐ[hrnPathLaw pureUniformParams]
      fun ω => ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ) := by
    filter_upwards [ae_isHRNTraj pureUniformParams] with ω hω
    have hle : ((ω k).vertexCount : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast hω.vertexCount_le k
    linarith
  have hint_zero : ∫ ω, (((k : ℝ) + 1) - ((ω k).vertexCount : ℝ))
      ∂(hrnPathLaw pureUniformParams) = 0 := by
    rw [integral_sub hint_const hint_vc, integral_const, probReal_univ, one_smul,
      integral_vertexCount pureUniformParams k, pureUniformParams_beta]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_const.sub hint_vc)).mp hint_zero
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply] at hω
  have heq : ((ω k).vertexCount : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_injective heq

private theorem ae_forall_vertexCount_pureUniformParams :
    ∀ᵐ ω ∂(hrnPathLaw pureUniformParams), ∀ k : ℕ, (ω k).vertexCount = k + 1 :=
  ae_all_iff.mpr ae_vertexCount_pureUniformParams

/-- Exact expected in-degree of vertex `1` under `pureUniformParams`:
$\mathbb{E}[D_1^{\mathrm{in}}(n)] = 1 + \sum_{k=0}^{n-1} \frac{1}{k+1}$. -/
theorem integral_inDegree_one_pureUniformParams (n : ℕ) :
    ∫ ω, ((ω n).inDegree 1 : ℝ) ∂(hrnPathLaw pureUniformParams) =
      1 + ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction n with
  | zero =>
    have hae : (fun ω : ℕ → HRNState => ((ω 0).inDegree 1 : ℝ)) =ᵐ[hrnPathLaw pureUniformParams]
        fun _ => (1 : ℝ) := by
      filter_upwards [ae_isHRNTraj pureUniformParams] with ω hω
      simp [hω.zero]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    simp
  | succ n ih =>
    let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
    have hce := condExp_inDegree_succ_piLE pureUniformParams n 1
    have hae : (hrnPathLaw pureUniformParams)[
          fun ω => ((ω (n + 1)).inDegree 1 : ℝ) | ℱ n] =ᵐ[hrnPathLaw pureUniformParams]
        fun ω => ((ω n).inDegree 1 : ℝ) + (1 : ℝ) / ((n : ℝ) + 1) := by
      filter_upwards [hce, ae_forall_vertexCount_pureUniformParams] with ω hω hvc
      rw [hω]
      simp only [HRNState.one_mem_vertexSet, ite_true, pureUniformParams_alpha,
        pureUniformParams_beta, pureUniformParams_p, add_zero, zero_mul, sub_zero, zero_add,
        one_mul, hvc n, Nat.cast_add_one]
    have hint_n := integrable_inDegree_eval pureUniformParams 1 n
    have hint_c : Integrable (fun _ : ℕ → HRNState => (1 : ℝ) / ((n : ℝ) + 1))
        (hrnPathLaw pureUniformParams) := integrable_const _
    calc
      ∫ ω, ((ω (n + 1)).inDegree 1 : ℝ) ∂(hrnPathLaw pureUniformParams)
          = ∫ ω, (hrnPathLaw pureUniformParams)[
              fun ω => ((ω (n + 1)).inDegree 1 : ℝ) | ℱ n] ω
              ∂(hrnPathLaw pureUniformParams) :=
            (integral_condExp (ℱ.le n)).symm
      _ = ∫ ω, (((ω n).inDegree 1 : ℝ) + (1 : ℝ) / ((n : ℝ) + 1))
              ∂(hrnPathLaw pureUniformParams) :=
            integral_congr_ae hae
      _ = (∫ ω, ((ω n).inDegree 1 : ℝ) ∂(hrnPathLaw pureUniformParams)) +
            (1 : ℝ) / ((n : ℝ) + 1) := by
            rw [integral_add hint_n hint_c, integral_const, probReal_univ, one_smul]
      _ = 1 + ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k : ℝ) + 1) := by
            rw [ih, Finset.sum_range_succ]
            ring

/-- Non-degeneracy witness for `p > 0` in Theorem 1 (Section 3.1): under
`pureUniformParams` ($p = 0$, $\beta = 0 < 1$, $\alpha + \beta = 1 > 0$), $C_1 = 0$ while
$\mathbb{E}[D_1^{\mathrm{in}}(n)]$ diverges as the harmonic series, so no $M_1 > 0$ bounds
$\sup_{i \ge 1} \mathbb{E}[D_i^{\mathrm{in}}(n)] / n^{C_1}$ uniformly over $n \ge 1$. -/
theorem not_thm_focus_at_p_zero :
    ¬ ∃ M₁ > 0, ∀ n : ℕ, 1 ≤ n →
      (⨆ i : {i : ℕ // 1 ≤ i},
        (∫ ω, ((ω n).inDegree i.1 : ℝ) ∂(hrnPathLaw pureUniformParams)) /
          ((n : ℝ) ^ pureUniformParams.growthExpIn)) ≤ M₁ := by
  rintro ⟨M₁, _, hM₁⟩
  have hharm : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1))
      atTop atTop := by
    exact_mod_cast Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hharm.eventually_ge_atTop (M₁ + 1))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  let f : {i : ℕ // 1 ≤ i} → ℝ := fun i =>
    (∫ ω, ((ω n).inDegree i.1 : ℝ) ∂(hrnPathLaw pureUniformParams)) /
      ((n : ℝ) ^ pureUniformParams.growthExpIn)
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨(n : ℝ) + 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hae : (fun ω : ℕ → HRNState => ((ω n).inDegree i.1 : ℝ))
        ≤ᵐ[hrnPathLaw pureUniformParams] fun _ => (n : ℝ) + 1 := by
      filter_upwards [ae_isHRNTraj pureUniformParams] with ω hω
      exact_mod_cast hω.inDegree_le i.1 n
    have hmono := integral_mono_ae (integrable_inDegree_eval pureUniformParams i.1 n)
      (integrable_const ((n : ℝ) + 1)) hae
    rw [integral_const, probReal_univ, one_smul] at hmono
    dsimp only [f]
    rw [pureUniformParams_growthExpIn, Real.rpow_zero, div_one]
    exact hmono
  have hterm_le : f ⟨1, le_rfl⟩ ≤ M₁ :=
    (le_ciSup hbdd ⟨1, le_rfl⟩).trans (hM₁ n hn1)
  have hterm_eq : f ⟨1, le_rfl⟩ = 1 + ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
    dsimp only [f]
    rw [pureUniformParams_growthExpIn, Real.rpow_zero, div_one,
      integral_inDegree_one_pureUniformParams n]
  rw [hterm_eq] at hterm_le
  have hsum_ge : M₁ + 1 ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := hN n hnN
  linarith

/-- Concrete five-scenario trajectory starting at `hrnInitialState` and taking `.sc1`, `.sc4`,
and `.sc5` transitions in its first three steps. -/
def witnessTraj5 : ℕ → HRNState
  | 0 => hrnInitialState
  | 1 => applyStep5 hrnInitialState (.sc1 ⟨1, hrnInitialState.one_mem_vertexSet⟩)
  | 2 => applyStep5 (witnessTraj5 1) .sc4
  | n + 3 => applyStep5 (witnessTraj5 (n + 2)) .sc5

/-- `witnessTraj5` satisfies `IsHRNTraj5`. -/
theorem isHRNTraj5_witnessTraj5 : IsHRNTraj5 witnessTraj5 where
  zero := rfl
  step
    | 0 => ⟨.sc1 ⟨1, hrnInitialState.one_mem_vertexSet⟩, rfl⟩
    | 1 => ⟨.sc4, rfl⟩
    | _ + 2 => ⟨.sc5, rfl⟩

end Papers.arxiv_2101_04611
