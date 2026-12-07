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
public import Papers.arxiv_2101_04611.Estimation
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Score Equations, Remainder Bound, and Telescoping Identities

This module formalizes the score functions for $(\delta_{\mathrm{in}}, \delta_{\mathrm{out}}, p)$,
the score decompositions and remainder terms $R_{\mathrm{in}}(n)$ and $R_{\mathrm{out}}(n)$,
their Cesàro convergence, and the finite-$n$ degree-tail telescoping identities from Section 4.1
of Wang and Zhang (`arXiv:2101.04611v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».scoreDeltaIn`, `Papers.«arxiv-2101.04611».scoreDeltaOut`,
  `Papers.«arxiv-2101.04611».scoreP`,
  `Papers.«arxiv-2101.04611».scoreDeltaOut_eq_swapInOut_reverse`,
  `Papers.«arxiv-2101.04611».hasDerivAt_hrnLogLikelihood_deltaIn`,
  `Papers.«arxiv-2101.04611».hasDerivAt_hrnLogLikelihood_deltaOut`,
  `Papers.«arxiv-2101.04611».hasDerivWithinAt_hrnLogLikelihood_p`,
  `Papers.«arxiv-2101.04611».hasDerivAt_hrnLogLikelihood_p`:
  exact score functions, in/out reversal duality, and derivatives of `hrnLogLikelihood` with
  respect to $\delta_{\mathrm{in}}$, $\delta_{\mathrm{out}}$, and $p$.
* `Papers.«arxiv-2101.04611».scoreDeltaIn_fst_eq`, `Papers.«arxiv-2101.04611».scoreRemainderIn`,
  `Papers.«arxiv-2101.04611».scoreRemainderInPrinted`,
  `Papers.«arxiv-2101.04611».scoreRemainderIn_sub_printed`,
  `Papers.«arxiv-2101.04611».scoreRemainderInPrinted_decomposition_ne`,
  `Papers.«arxiv-2101.04611».scoreRemainderIn_abs_le`,
  `Papers.«arxiv-2101.04611».scoreRemainderIn_div_tendsto_zero_ae`:
  in-degree score decomposition (`HRN-arxiv.tex`, lines 663–675), remainder bound and almost-sure
  Cesàro convergence, verbatim printed $R_{\mathrm{in}}(n)$ (`HRN-arxiv.tex`, line 680), and
  decomposition counterexample witness.
* `Papers.«arxiv-2101.04611».scoreDeltaOut_fst_eq`,
  `Papers.«arxiv-2101.04611».scoreRemainderOut`,
  `Papers.«arxiv-2101.04611».scoreRemainderOut_eq_swapInOut_reverse`,
  `Papers.«arxiv-2101.04611».scoreRemainderOut_abs_le`,
  `Papers.«arxiv-2101.04611».scoreRemainderOut_div_tendsto_zero_ae`:
  out-degree score decomposition, remainder duality, deterministic bound, and almost-sure Cesàro
  convergence $|R_{\mathrm{out}}(n)| / n \to 0$.
* `Papers.«arxiv-2101.04611».sum_inv_inDegree_add_const_eq`,
  `Papers.«arxiv-2101.04611».sum_inv_outDegree_add_const_eq`:
  exact finite-$n$ degree-tail telescoping identities.

## Source correspondence

* Section 4.1 (`\label{subsec:MLE}`, score equations `\eqref{eq:score_din}`–`\eqref{eq:score_p}`,
  score approximation, remainder bound, and telescoping identities, lines 620–724) in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

* In Section 4.1 (`HRN-arxiv.tex`, lines 680, 689, and 692), when factoring $1/p$ out of the first
  sum of the $\delta_{\mathrm{in}}$ score function (lines 671–674), the printed definition of
  $R_{\mathrm{in}}(n)$ and the two lines of the upper bound omit the factor $1/p$ on
  $(1 - p)k / |V_{k-1}|$ in the denominator (whereas line 687 keeps $((1 - p)/p)$ in the
  numerator). Omitting $1/p$ in line 680 breaks the score decomposition of lines 671–674
  (disproved for `benchmarkParams` at $n = 1$ in `scoreRemainderInPrinted_decomposition_ne`),
  while line 692's upper bound remains valid for $0 < p \le 1$ because $(1 - p) \le (1 - p)/p$
  (`scoreRemainderIn_abs_le`).
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Exact Score Functions and Derivatives -/

private def isScen12 (s s' : HRNState) : Bool :=
  decide (stepScenario s s' = 1 ∨ stepScenario s s' = 2)

private def isScen23 (s s' : HRNState) : Bool :=
  decide (stepScenario s s' = 2 ∨ stepScenario s s' = 3)

private def inEdgeDeg (s s' : HRNState) : ℕ := s.inDegree (addedEdge s').2

private def outEdgeDeg (s s' : HRNState) : ℕ := s.outDegree (addedEdge s').1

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

private noncomputable def scenLogSum (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  Real.log θ.alpha *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
  Real.log θ.beta *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
  Real.log (1 - θ.alpha - θ.beta) *
      (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0)

private theorem hrnLogLikelihood_decomp (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    hrnLogLikelihood θ ω n =
      scenLogSum θ ω n +
      attachLogSum inEdgeDeg θ.p θ.deltaIn ω n isScen12 +
      attachLogSum outEdgeDeg θ.p θ.deltaOut ω n isScen23 := by
  rw [hrnLogLikelihood_eq]
  simp only [scenLogSum, attachLogSum, isScen12, isScen23, inEdgeDeg, outEdgeDeg,
    decide_eq_true_eq]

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

private def scoreDeltaOfPred (deg : HRNState → HRNState → ℕ) (p δ : ℝ) (ω : ℕ → HRNState)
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

private def scorePOneOfPred (deg : HRNState → HRNState → ℕ) (p δ : ℝ) (ω : ℕ → HRNState)
    (n : ℕ) (P : HRNState → HRNState → Bool) : ℝ :=
  ∑ k ∈ Finset.range n,
    if P (ω k) (ω (k + 1)) then
      ((deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)) /
        ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
          (1 - p) * ((k : ℝ) + 1))
    else 0

/-- Exact score function $\frac{\partial}{\partial \delta_{\mathrm{in}}}
\log L(\bm{\theta} \mid \mathbf{E})$. -/
def scoreDeltaIn (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scoreDeltaOfPred inEdgeDeg θ.p θ.deltaIn ω n isScen12

/-- Exact score function $\frac{\partial}{\partial \delta_{\mathrm{out}}}
\log L(\bm{\theta} \mid \mathbf{E})$. -/
def scoreDeltaOut (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scoreDeltaOfPred outEdgeDeg θ.p θ.deltaOut ω n isScen23

/-- Exact score function $\frac{\partial}{\partial p} \log L(\bm{\theta} \mid \mathbf{E})$. -/
def scoreP (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  scorePOneOfPred inEdgeDeg θ.p θ.deltaIn ω n isScen12 +
  scorePOneOfPred outEdgeDeg θ.p θ.deltaOut ω n isScen23

private theorem stepScenario_reverse_applyStep (s : HRNState) (c : StepChoice s) :
    stepScenario s.reverse (applyStep s c).reverse =
      if stepScenario s (applyStep s c) = 1 then 3
      else if stepScenario s (applyStep s c) = 3 then 1
      else 2 := by
  have hmem : ∀ i : ↥s.vertexSet, i.1 ≠ s.vertexCount + 1 := fun i => by
    have := (HRNState.mem_vertexSet_iff s i.1).mp i.2; omega
  cases c with
  | sc1 i =>
    simp [stepScenario_def, HRNState.edges_reverse, HRNState.vertexCount_reverse, hmem i]
  | sc2 j i =>
    simp [stepScenario_def, HRNState.edges_reverse, HRNState.vertexCount_reverse, hmem j, hmem i]
  | sc3 j =>
    simp [stepScenario_def, HRNState.edges_reverse, HRNState.vertexCount_reverse, hmem j]

/-- Exact in/out reversal duality for the $\delta_{\mathrm{out}}$ score function along any valid
HRN trajectory. -/
theorem scoreDeltaOut_eq_swapInOut_reverse (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (n : ℕ) :
    scoreDeltaOut θ ω n = scoreDeltaIn θ.swapInOut (fun k => (ω k).reverse) n := by
  simp only [scoreDeltaOut, scoreDeltaIn, scoreDeltaOfPred, HRNParams.swapInOut_p,
    HRNParams.swapInOut_deltaIn]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨ch, hch⟩ := hω.step k
    simp only [isScen23, isScen12, outEdgeDeg, inEdgeDeg, hch, stepScenario_reverse_applyStep,
      addedEdge_reverse, HRNState.inDegree_reverse, HRNState.vertexCount_reverse]
    cases ch <;> simp

private theorem hasDerivAt_log_affine (a b x : ℝ) (hpos : 0 < a * x + b) :
    HasDerivAt (fun t : ℝ => Real.log (a * t + b)) (a / (a * x + b)) x := by
  have haff : HasDerivAt (fun t : ℝ => a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp : HasDerivAt (Real.log ∘ fun t : ℝ => a * t + b) ((a * x + b)⁻¹ * a) x :=
    (Real.hasDerivAt_log hpos.ne').comp x haff
  exact hcomp.congr_deriv (by rw [div_eq_mul_inv, mul_comm])

private theorem hasDerivAt_attachLogSum_delta (deg : HRNState → HRNState → ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (ω : ℕ → HRNState) (n : ℕ)
    (P : HRNState → HRNState → Bool) :
    HasDerivAt (fun x : ℝ => attachLogSum deg p x ω n P)
      (scoreDeltaOfPred deg p δ ω n P) δ := by
  have h1 : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range n,
        if P (ω k) (ω (k + 1)) then
          Real.log ((p * (deg (ω k) (ω (k + 1)) : ℝ) + x) * ((ω k).vertexCount : ℝ) +
            (1 - p) * ((k : ℝ) + 1))
        else 0)
      (∑ k ∈ Finset.range n,
        if P (ω k) (ω (k + 1)) then
          ((ω k).vertexCount : ℝ) / ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) *
            ((ω k).vertexCount : ℝ) + (1 - p) * ((k : ℝ) + 1))
        else 0) δ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hP : P (ω k) (ω (k + 1))
    · simp only [hP, ite_true]
      let V : ℝ := ((ω k).vertexCount : ℝ)
      let b : ℝ := p * (deg (ω k) (ω (k + 1)) : ℝ) * V + (1 - p) * ((k : ℝ) + 1)
      have hpos : 0 < V * δ + b := by
        have := attachNum_pos hp0 hp1 hδ (ω k) (deg (ω k) (ω (k + 1))) k
        dsimp only [V, b]; linarith
      refine (hasDerivAt_log_affine V b δ hpos).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
      · dsimp only [V, b]; ring_nf
      · dsimp only [V, b]; ring_nf
    · simp only [hP]; exact hasDerivAt_const δ 0
  have h2 : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range n,
        if P (ω k) (ω (k + 1)) then
          Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) + ((ω k).vertexCount : ℝ) ^ 2 * x)
        else 0)
      (∑ k ∈ Finset.range n,
        if P (ω k) (ω (k + 1)) then
          ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * δ)
        else 0) δ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hP : P (ω k) (ω (k + 1))
    · simp only [hP, ite_true]
      let V : ℝ := ((ω k).vertexCount : ℝ)
      have hv_ne : V ≠ 0 := (Nat.cast_pos.mpr (ω k).vertexCount_pos).ne'
      have hpos : 0 < V ^ 2 * δ + ((k : ℝ) + 1) * V := by
        have := attachDen_pos hδ (ω k) k; dsimp only [V]; linarith
      refine (hasDerivAt_log_affine (V ^ 2) (((k : ℝ) + 1) * V) δ hpos).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
      · dsimp only [V]; ring_nf
      · dsimp only [V]
        have hden_ne : ((k : ℝ) + 1) + V * δ ≠ 0 := by positivity
        field_simp [hv_ne, hden_ne]; ring
    · simp only [hP]; exact hasDerivAt_const δ 0
  exact h1.sub h2

private theorem hasDerivAt_attachLogSum_p (deg : HRNState → HRNState → ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (ω : ℕ → HRNState) (n : ℕ)
    (P : HRNState → HRNState → Bool) :
    HasDerivAt (fun x : ℝ => attachLogSum deg x δ ω n P) (scorePOneOfPred deg p δ ω n P) p := by
  have h1 : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range n,
        if P (ω k) (ω (k + 1)) then
          Real.log ((x * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
            (1 - x) * ((k : ℝ) + 1))
        else 0)
      (scorePOneOfPred deg p δ ω n P) p := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hP : P (ω k) (ω (k + 1))
    · simp only [hP, ite_true]
      let V : ℝ := ((ω k).vertexCount : ℝ)
      let D : ℝ := (deg (ω k) (ω (k + 1)) : ℝ)
      let a : ℝ := D * V - ((k : ℝ) + 1)
      let b : ℝ := δ * V + ((k : ℝ) + 1)
      have hpos : 0 < a * p + b := by
        have := attachNum_pos hp0 hp1 hδ (ω k) (deg (ω k) (ω (k + 1))) k
        dsimp only [a, b, D, V]; linarith
      refine (hasDerivAt_log_affine a b p hpos).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
      · dsimp only [a, b, D, V]; ring_nf
      · dsimp only [a, b, D, V]; ring_nf
    · simp only [hP]; exact hasDerivAt_const p 0
  exact (h1.sub (hasDerivAt_const p
    (∑ k ∈ Finset.range n, if P (ω k) (ω (k + 1)) then
      Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) + ((ω k).vertexCount : ℝ) ^ 2 * δ)
    else 0))).congr_deriv (sub_zero _)

/-- Exact derivative of `hrnLogLikelihood` with respect to $\delta_{\mathrm{in}}$. -/
theorem hasDerivAt_hrnLogLikelihood_deltaIn (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => if hx : 0 < x then
        hrnLogLikelihood { θ with deltaIn := x, deltaIn_pos := hx } ω n else 0)
      (scoreDeltaIn θ ω n) θ.deltaIn := by
  have hd := hasDerivAt_attachLogSum_delta inEdgeDeg θ.p_nonneg θ.p_le_one θ.deltaIn_pos ω n
    isScen12
  have htot := (((hasDerivAt_const θ.deltaIn (scenLogSum θ ω n)).add hd).add
    (hasDerivAt_const θ.deltaIn (attachLogSum outEdgeDeg θ.p θ.deltaOut ω n isScen23))).congr_deriv
    (by simp only [zero_add, add_zero]; rfl)
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds θ.deltaIn_pos] with x hx
  simp only [hx, ↓reduceDIte, hrnLogLikelihood_decomp, scenLogSum, Pi.add_apply]

/-- Exact derivative of `hrnLogLikelihood` with respect to $\delta_{\mathrm{out}}$. -/
theorem hasDerivAt_hrnLogLikelihood_deltaOut (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => if hx : 0 < x then
        hrnLogLikelihood { θ with deltaOut := x, deltaOut_pos := hx } ω n else 0)
      (scoreDeltaOut θ ω n) θ.deltaOut := by
  have hd := hasDerivAt_attachLogSum_delta outEdgeDeg θ.p_nonneg θ.p_le_one θ.deltaOut_pos ω n
    isScen23
  have htot := ((hasDerivAt_const θ.deltaOut
    (scenLogSum θ ω n + attachLogSum inEdgeDeg θ.p θ.deltaIn ω n isScen12)).add hd).congr_deriv
    (zero_add _)
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds θ.deltaOut_pos] with x hx
  simp only [hx, ↓reduceDIte, hrnLogLikelihood_decomp, scenLogSum, Pi.add_apply]

/-- Exact derivative of `hrnLogLikelihood` with respect to $p \in [0, 1]$ on `Set.Icc 0 1`. -/
theorem hasDerivWithinAt_hrnLogLikelihood_p (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivWithinAt
      (fun x : ℝ => if hx : 0 ≤ x ∧ x ≤ 1 then
        hrnLogLikelihood { θ with p := x, p_nonneg := hx.1, p_le_one := hx.2 } ω n else 0)
      (scoreP θ ω n) (Set.Icc 0 1) θ.p := by
  have hd1 := hasDerivAt_attachLogSum_p inEdgeDeg θ.p_nonneg θ.p_le_one θ.deltaIn_pos ω n
    isScen12
  have hd2 := hasDerivAt_attachLogSum_p outEdgeDeg θ.p_nonneg θ.p_le_one θ.deltaOut_pos ω n
    isScen23
  have htot := (((hasDerivAt_const θ.p (scenLogSum θ ω n)).add hd1).add hd2).congr_deriv
    (by simp only [zero_add]; rfl)
  refine htot.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · simp only [hx.1, hx.2, and_self, ↓reduceDIte, hrnLogLikelihood_decomp, scenLogSum,
      Pi.add_apply]
  · simp only [θ.p_nonneg, θ.p_le_one, and_self, ↓reduceDIte, hrnLogLikelihood_decomp, scenLogSum,
      Pi.add_apply]

/-- Exact derivative of `hrnLogLikelihood` with respect to $p \in (0, 1)$. -/
theorem hasDerivAt_hrnLogLikelihood_p (θ : HRNParams) (hp0 : 0 < θ.p) (hp1 : θ.p < 1)
    (ω : ℕ → HRNState) (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => if hx : 0 ≤ x ∧ x ≤ 1 then
        hrnLogLikelihood { θ with p := x, p_nonneg := hx.1, p_le_one := hx.2 } ω n else 0)
      (scoreP θ ω n) θ.p :=
  (hasDerivWithinAt_hrnLogLikelihood_p θ ω n).hasDerivAt (Icc_mem_nhds hp0 hp1)

/-! ### Remainder Term, Decomposition, Printed Discrepancy, and Cesàro Convergence -/

/-- Remainder $R_{\mathrm{in}}(n)$ in the approximation of the $\delta_{\mathrm{in}}$ score
function when replacing $(k + 1) / |V_k|$ by $(1 - \beta)^{-1}$. Note that in the source
preprint (`HRN-arxiv.tex`, lines 680, 689, 692), the denominator omits the factor $1/p$ on
$(1 - p)k/|V_{k-1}|$ after factoring out $1/p$; with the exact factored denominator below, both
the score decomposition (`scoreDeltaIn_fst_eq`) and the upper bound (`scoreRemainderIn_abs_le`)
hold verbatim. -/
def scoreRemainderIn (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
      (1 / θ.p) *
        (1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) +
            θ.deltaIn / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))) -
          1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.tildeDeltaIn))
    else 0

/-- Exact decomposition of the first sum in the $\delta_{\mathrm{in}}$ score function
(`HRN-arxiv.tex`, lines 663–675):
$$\sum_{k=1}^n \frac{|V_{k-1}| \mathbb{I}_{\{J_k \in \{1,2\}\}}}
{(p D_{v_{k,2}}^{\mathrm{in}}(k-1) + \delta_{\mathrm{in}})|V_{k-1}| + (1 - p)k}
= \frac{1}{p}\sum_{k=1}^n \frac{\mathbb{I}_{\{J_k \in \{1,2\}\}}}
{D_{v_{k,2}}^{\mathrm{in}}(k-1) + \tilde{\delta}_{\mathrm{in}}} + R_{\mathrm{in}}(n).$$ -/
theorem scoreDeltaIn_fst_eq (θ : HRNParams) (hp : 0 < θ.p)
    (ω : ℕ → HRNState) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
        ((ω k).vertexCount : ℝ) /
          ((θ.p * ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.deltaIn) *
            ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1))
      else 0) =
    (1 / θ.p) *
      (∑ k ∈ Finset.range n,
        if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
          1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.tildeDeltaIn)
        else 0) +
      scoreRemainderIn θ ω n := by
  rw [scoreRemainderIn, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hJ : stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2
  · simp only [hJ, ite_true]
    let D : ℝ := ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ)
    let V : ℝ := ((ω k).vertexCount : ℝ)
    have hv_pos : 0 < V := Nat.cast_pos.mpr (ω k).vertexCount_pos
    have hnum_pos : 0 < (θ.p * D + θ.deltaIn) * V + (1 - θ.p) * ((k : ℝ) + 1) :=
      attachNum_pos θ.p_nonneg θ.p_le_one θ.deltaIn_pos (ω k) _ k
    have hA_pos : 0 < D + θ.deltaIn / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V) := by
      have h1 : 0 ≤ D := Nat.cast_nonneg _
      have h2 : 0 < θ.deltaIn / θ.p := div_pos θ.deltaIn_pos hp
      have h3 : 0 ≤ ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V) :=
        mul_nonneg (div_nonneg θ.one_sub_p_nonneg hp.le) (by positivity)
      linarith
    have hterm : V / ((θ.p * D + θ.deltaIn) * V + (1 - θ.p) * ((k : ℝ) + 1)) =
        (1 / θ.p) *
          (1 / (D + θ.deltaIn / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V))) := by
      field_simp [hp.ne', hv_pos.ne', hnum_pos.ne', hA_pos.ne']
    rw [hterm]
    ring
  · simp [hJ]

/-- Verbatim printed definition of $R_{\mathrm{in}}(n)$ in `HRN-arxiv.tex`, line 680, which omits
the factor $1/p$ on $(1 - p)(k + 1) / |V_k|$ in the first denominator. -/
def scoreRemainderInPrinted (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
      (1 / θ.p) *
        (1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) +
            θ.deltaIn / θ.p + (1 - θ.p) * (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))) -
          1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.tildeDeltaIn))
    else 0

/-- Exact difference between the corrected remainder `scoreRemainderIn` and the verbatim printed
expression `scoreRemainderInPrinted` (`HRN-arxiv.tex`, line 680). -/
theorem scoreRemainderIn_sub_printed (θ : HRNParams) (hp : 0 < θ.p) (ω : ℕ → HRNState)
    (n : ℕ) :
    scoreRemainderIn θ ω n - scoreRemainderInPrinted θ ω n =
      -((1 - θ.p) ^ 2 / θ.p ^ 2) *
        ∑ k ∈ Finset.range n,
          if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
            (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ)) /
              ((((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.deltaIn / θ.p +
                  ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))) *
                (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.deltaIn / θ.p +
                  (1 - θ.p) * (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))))
          else 0 := by
  rw [scoreRemainderIn, scoreRemainderInPrinted, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hJ : stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2
  · simp only [hJ, ite_true]
    let D : ℝ := ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ)
    let V : ℝ := ((ω k).vertexCount : ℝ)
    let A : ℝ := D + θ.deltaIn / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V)
    let B : ℝ := D + θ.deltaIn / θ.p + (1 - θ.p) * (((k : ℝ) + 1) / V)
    have hv_pos : 0 < V := Nat.cast_pos.mpr (ω k).vertexCount_pos
    have hD_nn : 0 ≤ D := Nat.cast_nonneg _
    have hdp : 0 < θ.deltaIn / θ.p := div_pos θ.deltaIn_pos hp
    have hA_pos : 0 < A := by
      have : 0 ≤ ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V) :=
        mul_nonneg (div_nonneg θ.one_sub_p_nonneg hp.le) (by positivity)
      dsimp only [A]; linarith
    have hB_pos : 0 < B := by
      have : 0 ≤ (1 - θ.p) * (((k : ℝ) + 1) / V) := mul_nonneg θ.one_sub_p_nonneg (by positivity)
      dsimp only [B]; linarith
    have hsub : (1 / θ.p) * (1 / A - 1 / (D + θ.tildeDeltaIn)) -
        (1 / θ.p) * (1 / B - 1 / (D + θ.tildeDeltaIn)) =
        (1 / θ.p) * (1 / A - 1 / B) := by ring
    change (1 / θ.p) * (1 / A - 1 / (D + θ.tildeDeltaIn)) -
        (1 / θ.p) * (1 / B - 1 / (D + θ.tildeDeltaIn)) =
      -((1 - θ.p) ^ 2 / θ.p ^ 2) * ((((k : ℝ) + 1) / V) / (A * B))
    rw [hsub, one_div A, one_div B, inv_sub_inv hA_pos.ne' hB_pos.ne']
    have hBA : B - A = -((1 - θ.p) ^ 2 / θ.p) * (((k : ℝ) + 1) / V) := by
      dsimp only [A, B]
      field_simp [hp.ne', hv_pos.ne']
      ring
    rw [hBA]
    ring
  · simp [hJ]

/-- Concrete counterexample on `benchmarkParams` ($p = 0.8 < 1$) and a valid one-step Scenario 1
HRN trajectory ($n = 1$, $J_1 = 1$): substituting the verbatim printed definition
`scoreRemainderInPrinted` (`HRN-arxiv.tex`, line 680) invalidates the score decomposition on
lines 671–674. -/
theorem scoreRemainderInPrinted_decomposition_ne :
    ∃ ω : ℕ → HRNState, IsHRNTraj ω ∧
      (∑ k ∈ Finset.range 1,
        if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
          ((ω k).vertexCount : ℝ) /
            ((benchmarkParams.p * ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) +
                benchmarkParams.deltaIn) * ((ω k).vertexCount : ℝ) +
              (1 - benchmarkParams.p) * ((k : ℝ) + 1))
        else 0) ≠
      (1 / benchmarkParams.p) *
        (∑ k ∈ Finset.range 1,
          if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
            1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) +
              benchmarkParams.tildeDeltaIn)
          else 0) +
        scoreRemainderInPrinted benchmarkParams ω 1 := by
  let step1 : HRNState → HRNState := fun s => applyStep s (.sc1 ⟨1, s.one_mem_vertexSet⟩)
  let ω : ℕ → HRNState := Nat.rec hrnInitialState (fun _ s => step1 s)
  have htraj : IsHRNTraj ω :=
    ⟨rfl, fun n => ⟨.sc1 ⟨1, (ω n).one_mem_vertexSet⟩, rfl⟩⟩
  refine ⟨ω, htraj, ?_⟩
  have hp : 0 < benchmarkParams.p := by rw [benchmarkParams_p]; norm_num
  have hp1 : benchmarkParams.p < 1 := by rw [benchmarkParams_p]; norm_num
  have hdecomp := scoreDeltaIn_fst_eq benchmarkParams hp ω 1
  intro heq
  have hrem_eq : scoreRemainderIn benchmarkParams ω 1 =
      scoreRemainderInPrinted benchmarkParams ω 1 := by linarith
  have hsub := scoreRemainderIn_sub_printed benchmarkParams hp ω 1
  rw [hrem_eq, sub_self] at hsub
  have hJ0 : stepScenario (ω 0) (ω 1) = 1 ∨ stepScenario (ω 0) (ω 1) = 2 := by
    left
    change stepScenario hrnInitialState (step1 hrnInitialState) = 1
    exact stepScenario_applyStep_sc1 hrnInitialState ⟨1, hrnInitialState.one_mem_vertexSet⟩
  simp only [Finset.sum_range_one, hJ0, ite_true, Nat.cast_zero, zero_add] at hsub
  have hfac_ne : -((1 - benchmarkParams.p) ^ 2 / benchmarkParams.p ^ 2) ≠ 0 := by
    have : 1 - benchmarkParams.p ≠ 0 := by linarith
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 this) (pow_ne_zero 2 hp.ne'))
  have hV_pos : (0 : ℝ) < ((ω 0).vertexCount : ℝ) := Nat.cast_pos.mpr (ω 0).vertexCount_pos
  have hD_nn : 0 ≤ ((ω 0).inDegree (addedEdge (ω 1)).2 : ℝ) := Nat.cast_nonneg _
  have hden1_pos : 0 < ((ω 0).inDegree (addedEdge (ω 1)).2 : ℝ) +
      benchmarkParams.deltaIn / benchmarkParams.p +
      ((1 - benchmarkParams.p) / benchmarkParams.p) * (1 / ((ω 0).vertexCount : ℝ)) := by
    have h1 : 0 < benchmarkParams.deltaIn / benchmarkParams.p :=
      div_pos benchmarkParams.deltaIn_pos hp
    have h2 : 0 ≤ ((1 - benchmarkParams.p) / benchmarkParams.p) *
        (1 / ((ω 0).vertexCount : ℝ)) :=
      mul_nonneg (div_nonneg benchmarkParams.one_sub_p_nonneg hp.le) (by positivity)
    linarith
  have hden2_pos : 0 < ((ω 0).inDegree (addedEdge (ω 1)).2 : ℝ) +
      benchmarkParams.deltaIn / benchmarkParams.p +
      (1 - benchmarkParams.p) * (1 / ((ω 0).vertexCount : ℝ)) := by
    have h1 : 0 < benchmarkParams.deltaIn / benchmarkParams.p :=
      div_pos benchmarkParams.deltaIn_pos hp
    have h2 : 0 ≤ (1 - benchmarkParams.p) * (1 / ((ω 0).vertexCount : ℝ)) :=
      mul_nonneg benchmarkParams.one_sub_p_nonneg (by positivity)
    linarith
  have hfrac_pos : 0 < (1 / ((ω 0).vertexCount : ℝ)) / _ :=
    div_pos (by positivity) (mul_pos hden1_pos hden2_pos)
  exact mul_ne_zero hfac_ne hfrac_pos.ne' hsub.symm

private theorem tildeDeltaIn_sub_step_den (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (d k V : ℝ) :
    (d + θ.tildeDeltaIn) - (d + θ.deltaIn / θ.p + ((1 - θ.p) / θ.p) * ((k + 1) / V)) =
      ((1 - θ.p) / θ.p) * ((1 - θ.beta)⁻¹ - (k + 1) / V) := by
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have hβ_ne : 1 - θ.beta ≠ 0 := (θ.one_sub_beta_pos hβ).ne'
  have hrel := θ.p_mul_tildeDeltaIn_sub_deltaIn hp hβ
  have htd : θ.tildeDeltaIn =
      θ.deltaIn + (1 - θ.p) * (1 + θ.deltaIn * (1 - θ.beta)) / (θ.p * (1 - θ.beta)) := by
    rw [mul_comm θ.p (1 - θ.beta), ← div_div, ← hrel, mul_div_cancel_left₀ _ hp_ne,
      add_sub_cancel]
  rw [htd]; field_simp [hp_ne, hβ_ne]; ring

/-- Deterministic upper bound on $|R_{\mathrm{in}}(n)|$ in terms of the empirical deviations
$|(k + 1)/|V_k| - (1 - \beta)^{-1}|$. -/
theorem scoreRemainderIn_abs_le (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (ω : ℕ → HRNState) (n : ℕ) :
    |scoreRemainderIn θ ω n| ≤
      ((1 - θ.p) / θ.p ^ 2) *
        ∑ k ∈ Finset.range n,
          |((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) - (1 - θ.beta)⁻¹| /
            ((θ.deltaIn / θ.p + (1 - θ.p) * ((k : ℝ) + 1) / ((ω k).vertexCount : ℝ)) *
              θ.tildeDeltaIn) := by
  have htd_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hp1 : 0 ≤ 1 - θ.p := θ.one_sub_p_nonneg
  rw [scoreRemainderIn, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hV_pos : (0 : ℝ) < ((ω k).vertexCount : ℝ) := Nat.cast_pos.mpr (ω k).vertexCount_pos
  have hA_low : 0 < θ.deltaIn / θ.p + (1 - θ.p) * ((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) := by
    have : 0 < θ.deltaIn / θ.p := div_pos θ.deltaIn_pos hp
    have : 0 ≤ (1 - θ.p) * ((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) := by positivity
    linarith
  by_cases hJ : stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2
  · simp only [hJ, ite_true]
    let D : ℝ := ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ)
    let V : ℝ := ((ω k).vertexCount : ℝ)
    let A : ℝ := D + θ.deltaIn / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V)
    let B : ℝ := D + θ.tildeDeltaIn
    have hD_nn : 0 ≤ D := Nat.cast_nonneg _
    have hA_ge : θ.deltaIn / θ.p + (1 - θ.p) * ((k : ℝ) + 1) / V ≤ A := by
      have hp_div : 1 - θ.p ≤ (1 - θ.p) / θ.p := by
        simpa only [div_one] using div_le_div_of_nonneg_left hp1 hp θ.p_le_one
      have hterm_le : (1 - θ.p) * ((k : ℝ) + 1) / V ≤
          ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hp_div (by positivity)
      dsimp only [A]; linarith
    have hA_pos : 0 < A := lt_of_lt_of_le hA_low hA_ge
    have hB_pos : 0 < B := by dsimp only [B]; linarith
    have hdiff : (1 / θ.p) * (1 / A - 1 / B) =
        ((1 - θ.p) / θ.p ^ 2) * (((1 - θ.beta)⁻¹ - ((k : ℝ) + 1) / V) / (A * B)) := by
      have hid : B - A = ((1 - θ.p) / θ.p) * ((1 - θ.beta)⁻¹ - ((k : ℝ) + 1) / V) :=
        tildeDeltaIn_sub_step_den θ hp hβ D k V
      rw [one_div A, one_div B, inv_sub_inv hA_pos.ne' hB_pos.ne', hid]
      ring
    change |(1 / θ.p) * (1 / A - 1 / B)| ≤ _
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity), abs_div,
      abs_of_pos (mul_pos hA_pos hB_pos), abs_sub_comm]
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hA_low htd_pos) ?_) (by positivity)
    exact mul_le_mul hA_ge (by dsimp only [B]; linarith) htd_pos.le hA_pos.le
  · simp only [hJ, ite_false, abs_zero]
    positivity

/-- Almost-sure Cesàro convergence $|R_{\mathrm{in}}(n)| / n \to 0$ whenever $p > 0$ and
$\beta < 1$. -/
theorem scoreRemainderIn_div_tendsto_zero_ae (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ => |scoreRemainderIn θ ω n| / (n : ℝ)) atTop (nhds 0) := by
  have htd_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hp1 : 0 ≤ 1 - θ.p := θ.one_sub_p_nonneg
  let C : ℝ := (1 - θ.p) / (θ.p * θ.deltaIn * θ.tildeDeltaIn)
  have hC_nn : 0 ≤ C := by have := θ.deltaIn_pos; positivity
  filter_upwards [ae_tendsto_natCast_div_vertexCount θ hβ] with ω hω
  let a : ℕ → ℝ := fun k => |((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) - (1 - θ.beta)⁻¹|
  have ha_tendsto : Tendsto a atTop (nhds 0) := by
    simpa [a] using (hω.sub_const (1 - θ.beta)⁻¹).norm
  have hbound : ∀ n : ℕ, |scoreRemainderIn θ ω n| / (n : ℝ) ≤
      C * ((∑ k ∈ Finset.range n, a k) / (n : ℝ)) := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have h1 := scoreRemainderIn_abs_le θ hp hβ ω n
      have h2 : ∑ k ∈ Finset.range n,
            a k / ((θ.deltaIn / θ.p + (1 - θ.p) * ((k : ℝ) + 1) / ((ω k).vertexCount : ℝ)) *
              θ.tildeDeltaIn) ≤
          ∑ k ∈ Finset.range n, a k / ((θ.deltaIn / θ.p) * θ.tildeDeltaIn) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hV_pos : (0 : ℝ) < ((ω k).vertexCount : ℝ) :=
          Nat.cast_pos.mpr (ω k).vertexCount_pos
        have hnonneg : 0 ≤ (1 - θ.p) * ((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) := by positivity
        refine div_le_div_of_nonneg_left (abs_nonneg _)
          (mul_pos (div_pos θ.deltaIn_pos hp) htd_pos)
          (mul_le_mul_of_nonneg_right (by linarith) htd_pos.le)
      have h3 : ((1 - θ.p) / θ.p ^ 2) *
            (∑ k ∈ Finset.range n, a k / ((θ.deltaIn / θ.p) * θ.tildeDeltaIn)) =
          C * ∑ k ∈ Finset.range n, a k := by
        dsimp only [C]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          field_simp [hp.ne', θ.deltaIn_pos.ne', htd_pos.ne']
      exact (div_le_div_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hn_r.le).trans_eq
        (by rw [h3]; ring)
  have hcesaro : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ha_tendsto.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    let M : ℝ := ∑ k ∈ Finset.range N, a k
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ => abs_nonneg _
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨max N (K + 1), fun n hn => ?_⟩
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : ∑ k ∈ Finset.range n, a k = M + ∑ k ∈ Finset.Ico N n, a k :=
      (Finset.sum_range_add_sum_Ico a ((le_max_left _ _).trans hn)).symm
    have htail : ∑ k ∈ Finset.Ico N n, a k ≤ (n : ℝ) * (ε / 2) := by
      have h1 : ∑ k ∈ Finset.Ico N n, a k ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
        simpa using Finset.sum_le_card_nsmul (Finset.Ico N n) a (ε / 2) fun k hk => by
          have hbk := hN k (Finset.mem_Ico.mp hk).1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hbk; exact hbk.le
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le n N) (half_pos hε).le)
    have htail_div : (∑ k ∈ Finset.Ico N n, a k) / (n : ℝ) ≤ ε / 2 :=
      (div_le_div_of_nonneg_right htail hn_r.le).trans_eq (by field_simp [hn_r.ne'])
    have hM_div : M / (n : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hn_r (by norm_num : (0 : ℝ) < 2)]
      have h1 := (div_lt_iff₀ hε).mp hK
      have h2 : (K : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ K |>.trans ((le_max_right _ _).trans hn))
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun k _ => abs_nonneg _) hn_r.le), hsplit, add_div]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hcesaro.const_mul C)
    (fun n => div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)) hbound

/-- Remainder $R_{\mathrm{out}}(n)$ in the approximation of the $\delta_{\mathrm{out}}$ score
function when replacing $(k + 1) / |V_k|$ by $(1 - \beta)^{-1}$. -/
def scoreRemainderOut (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
      (1 / θ.p) *
        (1 / (((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) +
            θ.deltaOut / θ.p +
            ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))) -
          1 / (((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + θ.tildeDeltaOut))
    else 0

/-- Edge-reversal duality relating `scoreRemainderOut` to `scoreRemainderIn` under
`HRNParams.swapInOut` and `HRNState.reverse`. -/
theorem scoreRemainderOut_eq_swapInOut_reverse (θ : HRNParams) {ω : ℕ → HRNState}
    (hω : IsHRNTraj ω) (n : ℕ) :
    scoreRemainderOut θ ω n = scoreRemainderIn θ.swapInOut (fun k => (ω k).reverse) n := by
  simp only [scoreRemainderOut, scoreRemainderIn, HRNParams.swapInOut_p,
    HRNParams.swapInOut_deltaIn, ← θ.tildeDeltaOut_eq_swapInOut]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨ch, hch⟩ := hω.step k
  simp only [hch, stepScenario_reverse_applyStep, addedEdge_reverse, HRNState.inDegree_reverse,
    HRNState.vertexCount_reverse]
  cases ch <;> simp

/-- Exact decomposition of the first sum in the $\delta_{\mathrm{out}}$ score function:
$$\sum_{k=1}^n \frac{|V_{k-1}| \mathbb{I}_{\{J_k \in \{2,3\}\}}}
{(p D_{v_{k,1}}^{\mathrm{out}}(k-1) + \delta_{\mathrm{out}})|V_{k-1}| + (1 - p)k}
= \frac{1}{p}\sum_{k=1}^n \frac{\mathbb{I}_{\{J_k \in \{2,3\}\}}}
{D_{v_{k,1}}^{\mathrm{out}}(k-1) + \tilde{\delta}_{\mathrm{out}}} + R_{\mathrm{out}}(n).$$ -/
theorem scoreDeltaOut_fst_eq (θ : HRNParams) (hp : 0 < θ.p)
    (ω : ℕ → HRNState) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
        ((ω k).vertexCount : ℝ) /
          ((θ.p * ((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + θ.deltaOut) *
            ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1))
      else 0) =
    (1 / θ.p) *
      (∑ k ∈ Finset.range n,
        if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
          1 / (((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + θ.tildeDeltaOut)
        else 0) +
      scoreRemainderOut θ ω n := by
  rw [scoreRemainderOut, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hJ : stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3
  · simp only [hJ, ite_true]
    let D : ℝ := ((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ)
    let V : ℝ := ((ω k).vertexCount : ℝ)
    have hv_pos : 0 < V := Nat.cast_pos.mpr (ω k).vertexCount_pos
    have hnum_pos : 0 < (θ.p * D + θ.deltaOut) * V + (1 - θ.p) * ((k : ℝ) + 1) :=
      attachNum_pos θ.p_nonneg θ.p_le_one θ.deltaOut_pos (ω k) _ k
    have hA_pos : 0 < D + θ.deltaOut / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V) := by
      have h1 : 0 ≤ D := Nat.cast_nonneg _
      have h2 : 0 < θ.deltaOut / θ.p := div_pos θ.deltaOut_pos hp
      have h3 : 0 ≤ ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V) :=
        mul_nonneg (div_nonneg θ.one_sub_p_nonneg hp.le) (by positivity)
      linarith
    have hterm : V / ((θ.p * D + θ.deltaOut) * V + (1 - θ.p) * ((k : ℝ) + 1)) =
        (1 / θ.p) *
          (1 / (D + θ.deltaOut / θ.p + ((1 - θ.p) / θ.p) * (((k : ℝ) + 1) / V))) := by
      field_simp [hp.ne', hv_pos.ne', hnum_pos.ne', hA_pos.ne']
    rw [hterm]
    ring
  · simp [hJ]

/-- Deterministic upper bound on $|R_{\mathrm{out}}(n)|$ along any valid HRN trajectory, deduced
from `scoreRemainderIn_abs_le` via edge-reversal duality. -/
theorem scoreRemainderOut_abs_le (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) :
    |scoreRemainderOut θ ω n| ≤
      ((1 - θ.p) / θ.p ^ 2) *
        ∑ k ∈ Finset.range n,
          |((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) - (1 - θ.beta)⁻¹| /
            ((θ.deltaOut / θ.p + (1 - θ.p) * (((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))) *
              θ.tildeDeltaOut) := by
  rw [scoreRemainderOut_eq_swapInOut_reverse θ hω n]
  have h := scoreRemainderIn_abs_le θ.swapInOut (θ.swapInOut_p.symm ▸ hp)
    (θ.swapInOut_beta.symm ▸ hβ) (fun k => (ω k).reverse) n
  simpa only [HRNParams.swapInOut_p, HRNParams.swapInOut_beta, HRNParams.swapInOut_deltaIn,
    ← θ.tildeDeltaOut_eq_swapInOut, HRNState.vertexCount_reverse, mul_div_assoc] using h

/-- Almost-sure Cesàro convergence $|R_{\mathrm{out}}(n)| / n \to 0$ whenever $p > 0$ and
$\beta < 1$, deduced from `scoreRemainderIn_div_tendsto_zero_ae` via `hrnPathLaw_map_reverse`. -/
theorem scoreRemainderOut_div_tendsto_zero_ae (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ => |scoreRemainderOut θ ω n| / (n : ℝ)) atTop (nhds 0) := by
  have hrev_meas : Measurable (fun (ω : ℕ → HRNState) k => (ω k).reverse) :=
    measurable_pi_iff.mpr fun k => (measurable_of_countable HRNState.reverse).comp
      (measurable_pi_apply k)
  have hIn : ∀ᵐ η ∂((hrnPathLaw θ).map (fun ω k => (ω k).reverse)),
      Tendsto (fun n : ℕ => |scoreRemainderIn θ.swapInOut η n| / (n : ℝ)) atTop (nhds 0) := by
    rw [hrnPathLaw_map_reverse]
    exact scoreRemainderIn_div_tendsto_zero_ae θ.swapInOut (θ.swapInOut_p.symm ▸ hp)
      (θ.swapInOut_beta.symm ▸ hβ)
  have hpull := ae_of_ae_map hrev_meas.aemeasurable hIn
  filter_upwards [ae_isHRNTraj θ, hpull] with ω hω hlim
  simpa only [scoreRemainderOut_eq_swapInOut_reverse θ hω] using hlim

/-! ### Finite-$n$ Degree-Tail Telescoping Identities -/

private theorem inDegGtCount_hrnInitialState_zero : hrnInitialState.inDegGtCount 0 = 1 := by
  rw [HRNState.inDegGtCount_def]
  have hv : hrnInitialState.vertexSet = {1} := by
    ext i; simp only [HRNState.mem_vertexSet_iff, vertexCount_hrnInitialState, Finset.mem_singleton]
    omega
  rw [hv, Finset.filter_singleton]; simp

private theorem card_filter_gt_vertexSet_split (s s' : HRNState) (i : ↥s.vertexSet) (m : ℕ)
    (hagree : ∀ k ∈ s.vertexSet, k ≠ i.1 → s'.inDegree k = s.inDegree k) :
    (s.vertexSet.filter (fun k => m < s'.inDegree k)).card +
        (if m < s.inDegree i.1 then 1 else 0) =
      s.inDegGtCount m + (if m < s'.inDegree i.1 then 1 else 0) := by
  classical
  have hins : insert i.1 (s.vertexSet.erase i.1) = s.vertexSet := Finset.insert_erase i.2
  have hsplit : ∀ d : ℕ → ℕ, (s.vertexSet.filter (fun k => m < d k)).card =
      ((s.vertexSet.erase i.1).filter (fun k => m < d k)).card + if m < d i.1 then 1 else 0 := by
    intro d; conv_lhs => rw [← hins]
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp)
    · rfl
  have herase : ((s.vertexSet.erase i.1).filter (fun k => m < s'.inDegree k)) =
      (s.vertexSet.erase i.1).filter (fun k => m < s.inDegree k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, hk⟩, hd⟩ => ⟨⟨hne, hk⟩, hagree k hk hne ▸ hd⟩,
      fun ⟨⟨hne, hk⟩, hd⟩ => ⟨⟨hne, hk⟩, (hagree k hk hne).symm ▸ hd⟩⟩
  rw [hsplit s'.inDegree, HRNState.inDegGtCount_def, hsplit s.inDegree, herase]; omega

private theorem inDegGtCount_step_of_inc (s s' : HRNState) (i : ↥s.vertexSet) (m : ℕ)
    (hfilt : s'.inDegGtCount m = (s.vertexSet.filter (fun k => m < s'.inDegree k)).card)
    (hagree : ∀ k ∈ s.vertexSet, k ≠ i.1 → s'.inDegree k = s.inDegree k)
    (hinc : s'.inDegree i.1 = s.inDegree i.1 + 1) :
    s'.inDegGtCount m = s.inDegGtCount m + if s.inDegree i.1 = m then 1 else 0 := by
  have hbase := card_filter_gt_vertexSet_split s s' i m hagree
  rw [hinc, ← hfilt] at hbase
  split_ifs at hbase ⊢ <;> omega

private theorem inDegGtCount_applyStep_sc1 (s : HRNState) (i : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc1 i)).inDegGtCount m =
      s.inDegGtCount m + if s.inDegree i.1 = m then 1 else 0 := by
  have hnew_not_mem : s.vertexCount + 1 ∉ s.vertexSet := by
    simp only [HRNState.mem_vertexSet_iff]; omega
  have hnew_deg : (applyStep s (.sc1 i)).inDegree (s.vertexCount + 1) = 0 := by
    have hne : i.1 ≠ s.vertexCount + 1 := fun h => hnew_not_mem (h ▸ i.2)
    simp [s.inDegree_eq_zero_of_not_mem hnew_not_mem, hne]
  refine inDegGtCount_step_of_inc s (applyStep s (.sc1 i)) i m ?_
    (fun k _ hne => by have hnk : i.1 ≠ k := Ne.symm hne; simp [hnk]) (by simp)
  rw [HRNState.inDegGtCount_def, vertexSet_applyStep_sc1, Finset.filter_insert, hnew_deg]; simp

private theorem inDegGtCount_applyStep_sc2 (s : HRNState) (j i : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc2 j i)).inDegGtCount m =
      s.inDegGtCount m + if s.inDegree i.1 = m then 1 else 0 :=
  inDegGtCount_step_of_inc s (applyStep s (.sc2 j i)) i m
    (by rw [HRNState.inDegGtCount_def, vertexSet_applyStep_sc2])
    (fun k _ hne => by have hnk : i.1 ≠ k := Ne.symm hne; simp [hnk]) (by simp)

private theorem inDegGtCount_applyStep_sc3 (s : HRNState) (j : ↥s.vertexSet) (m : ℕ) :
    (applyStep s (.sc3 j)).inDegGtCount m =
      s.inDegGtCount m + if m = 0 then 1 else 0 := by
  classical
  have hnew_not_mem : s.vertexCount + 1 ∉ s.vertexSet := by
    simp only [HRNState.mem_vertexSet_iff]; omega
  have hnew_deg : (applyStep s (.sc3 j)).inDegree (s.vertexCount + 1) = 1 := by
    simp [s.inDegree_eq_zero_of_not_mem hnew_not_mem]
  have hrest : (s.vertexSet.filter (fun k => m < (applyStep s (.sc3 j)).inDegree k)).card =
      s.inDegGtCount m := by
    rw [HRNState.inDegGtCount_def]; congr 1; ext k
    simp only [Finset.mem_filter, inDegree_applyStep_sc3]
    refine ⟨fun ⟨hk, hd⟩ => ⟨hk, ?_⟩, fun ⟨hk, hd⟩ => ⟨hk, ?_⟩⟩
    · have hne : s.vertexCount + 1 ≠ k := fun h => hnew_not_mem (h ▸ hk); simpa [hne] using hd
    · have hne : s.vertexCount + 1 ≠ k := fun h => hnew_not_mem (h ▸ hk); simpa [hne] using hd
  rw [HRNState.inDegGtCount_def, vertexSet_applyStep_sc3, Finset.filter_insert, hnew_deg]
  by_cases hm : m = 0
  · subst hm; simp only [Nat.zero_lt_one, ite_true]
    rw [Finset.card_insert_of_notMem (by simp [hnew_not_mem]), hrest]
  · have hlt : ¬ (m < 1) := by omega
    simp only [hlt, ite_false, hm, add_zero]; exact hrest

/-- Exact finite-$n$ telescoping identity linking the reciprocal shifted in-degree sum over
Scenarios 1–2 and the Scenario 3 count to the tail in-degree counts $N_{>m}^{\mathrm{in}}(n)$. -/
theorem sum_inv_inDegree_add_const_eq {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) {c : ℝ}
    (hc : ∀ m ≤ n, (m : ℝ) + c ≠ 0) :
    (∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
        1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + c)
      else 0) +
    (1 + ∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) / c =
    ∑ m ∈ Finset.range (n + 1), ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c) := by
  have hc0 : c ≠ 0 := by simpa using hc 0 (Nat.zero_le n)
  induction n with
  | zero => simp [hω.zero, inDegGtCount_hrnInitialState_zero]
  | succ n ih =>
    have hc' : ∀ m ≤ n, (m : ℝ) + c ≠ 0 := fun m hm => hc m (hm.trans (Nat.le_succ n))
    have hih := ih hc'
    have hgt_top : (ω n).inDegGtCount (n + 1) = 0 :=
      (ω n).inDegGtCount_eq_zero_of_ge (hω.edges_length n).le
    have hrhs_prev : ∑ m ∈ Finset.range (n + 1), ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c) =
        ∑ m ∈ Finset.range (n + 2), ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c) := by
      rw [Finset.sum_range_succ _ (n + 1), hgt_top]; simp
    have hstep_inc : ∀ (i : ↥(ω n).vertexSet),
        (∀ m, (ω (n + 1)).inDegGtCount m =
          (ω n).inDegGtCount m + if (ω n).inDegree i.1 = m then 1 else 0) →
        ∑ m ∈ Finset.range (n + 2), ((ω (n + 1)).inDegGtCount m : ℝ) / ((m : ℝ) + c) =
          (∑ m ∈ Finset.range (n + 2), ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c)) +
            1 / (((ω n).inDegree i.1 : ℝ) + c) := by
      intro i hcnt
      have hd_mem : (ω n).inDegree i.1 ∈ Finset.range (n + 2) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hω.inDegree_le i.1 n))
      have hterm : ∀ m ∈ Finset.range (n + 2),
          ((ω (n + 1)).inDegGtCount m : ℝ) / ((m : ℝ) + c) =
            ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c) +
              (if (ω n).inDegree i.1 = m then 1 / ((m : ℝ) + c) else 0) := by
        intro m _; rw [hcnt]; push_cast; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_ite_eq (Finset.range (n + 2)) ((ω n).inDegree i.1) (fun m => 1 / ((m : ℝ) + c))]
      simp [hd_mem]
    obtain ⟨ch, hch⟩ := hω.step n
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    cases ch with
    | sc1 i =>
      rw [hstep_inc i (fun m => hch ▸ inDegGtCount_applyStep_sc1 (ω n) i m),
        ← hrhs_prev, ← hih, hch]
      simp only [stepScenario_applyStep_sc1, addedEdge_applyStep_sc1]; norm_num; ring
    | sc2 j i =>
      rw [hstep_inc i (fun m => hch ▸ inDegGtCount_applyStep_sc2 (ω n) j i m),
        ← hrhs_prev, ← hih, hch]
      simp only [stepScenario_applyStep_sc2, addedEdge_applyStep_sc2]; norm_num; ring
    | sc3 j =>
      have h0_mem : 0 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hupd : ∑ m ∈ Finset.range (n + 2),
            (((ω (n + 1)).inDegGtCount m : ℝ) / ((m : ℝ) + c)) =
          (∑ m ∈ Finset.range (n + 2), ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c)) + 1 / c := by
        have hterm : ∀ m ∈ Finset.range (n + 2),
            ((ω (n + 1)).inDegGtCount m : ℝ) / ((m : ℝ) + c) =
              ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + c) +
                (if 0 = m then 1 / ((m : ℝ) + c) else 0) := by
          intro m _; rw [hch, inDegGtCount_applyStep_sc3]; push_cast
          by_cases hm : m = 0
          · subst hm; simp only [↓reduceIte, CharP.cast_eq_zero, zero_add]; ring
          · have h0m : ¬ (0 = m) := Ne.symm hm; simp [hm, h0m]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
          Finset.sum_ite_eq (Finset.range (n + 2)) 0 (fun m => 1 / ((m : ℝ) + c))]
        simp [h0_mem]
      rw [hupd, ← hrhs_prev, ← hih, hch]
      simp only [stepScenario_applyStep_sc3]; norm_num; ring

/-- Exact finite-$n$ telescoping identity for out-degrees, obtained from
`sum_inv_inDegree_add_const_eq` by edge-reversal duality `hω.reverse`. -/
theorem sum_inv_outDegree_add_const_eq {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) {c : ℝ}
    (hc : ∀ m ≤ n, (m : ℝ) + c ≠ 0) :
    (∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
        1 / (((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + c)
      else 0) +
    (1 + ∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) / c =
    ∑ m ∈ Finset.range (n + 1), ((ω n).outDegGtCount m : ℝ) / ((m : ℝ) + c) := by
  have hrev := sum_inv_inDegree_add_const_eq hω.reverse n hc
  have hsum1 : ∑ k ∈ Finset.range n,
        (if stepScenario (ω k).reverse (ω (k + 1)).reverse = 1 ∨
            stepScenario (ω k).reverse (ω (k + 1)).reverse = 2 then
          1 / (((ω k).reverse.inDegree (addedEdge (ω (k + 1)).reverse).2 : ℝ) + c)
        else 0) =
      ∑ k ∈ Finset.range n,
        if stepScenario (ω k) (ω (k + 1)) = 2 ∨ stepScenario (ω k) (ω (k + 1)) = 3 then
          1 / (((ω k).outDegree (addedEdge (ω (k + 1))).1 : ℝ) + c)
        else 0 := Finset.sum_congr rfl fun k _ => by
    obtain ⟨ch, hch⟩ := hω.step k
    rw [hch, stepScenario_reverse_applyStep, addedEdge_reverse, HRNState.inDegree_reverse]
    cases ch <;> simp
  have hsum2 : ∑ k ∈ Finset.range n,
        (if stepScenario (ω k).reverse (ω (k + 1)).reverse = 3 then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ => by
      obtain ⟨ch, hch⟩ := hω.step k
      rw [hch, stepScenario_reverse_applyStep]; cases ch <;> simp
  have hrhs : ∑ m ∈ Finset.range (n + 1), ((ω n).reverse.inDegGtCount m : ℝ) / ((m : ℝ) + c) =
      ∑ m ∈ Finset.range (n + 1), ((ω n).outDegGtCount m : ℝ) / ((m : ℝ) + c) :=
    Finset.sum_congr rfl fun m _ => by rw [(ω n).inDegGtCount_reverse m]
  simpa only [hsum1, hsum2, hrhs] using hrev

end

end Papers.arxiv_2101_04611
