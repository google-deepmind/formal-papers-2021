module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00135.ConstantSpeedOpt
public import Papers.arxiv_2104_00135.MultiSectionGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases

/-!
# Parametric Affine-Shift Fleet Cost Gradients, Steepest Descent, and Case Studies 2, 4, and 5

This module formalizes results from `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`) under
standard Lean axioms: the affine-shift fleet timetable specification `AffineShiftEntry` /
`AffineShiftSchedule`, the active index sets $\mathcal{F}_{i,k}$, the canonical realization
`fleetScheduleAffine` of the `(n + m - 2)`-parameter active-separation timetable `fleetSchedule`,
the realistic and constant-speed fleet cost-gradient expressions and their structural analogy, the
concrete multi-section fleet cost-gradient theorem and first-order optimality conditions directly
on `multiSectionCost` (both on general `AffineShiftSchedule`s and on `feasibleParamSet m n T`,
using local neighborhood time constraints and without distinct-speed restrictions), the unbuffered
Table 5 (`cs2Table5Schedule`) and buffered Table 7 (`cs4Table7Schedule`) twelve-component periodic
shuttle gradients, a differentiable `class385Train` fleet curve witness on `feasibleParamSet`,
steepest-descent cost reduction and finite-termination bounds, and the non-identical fleet
resistance and limiting-speed decoupling comparisons.

## Main declarations

* `Papers.arxiv_2104_00135.AffineShiftEntry`, `AffineShiftEntry.eval`, `AffineShiftEntry.varIdx?`,
  `AffineShiftSchedule`, `affineIndexSet`, `hasDerivAt_affineShiftEntry_coord`,
  `fleetScheduleAffine`, `fleetScheduleAffine_eval`, `affineIndexSet_fleetScheduleAffine`
* `Papers.arxiv_2104_00135.realisticGradientExpr`, `constSpeedGradientExpr`,
  `realisticGradientExpr_eq_constSpeedGradientExpr`, `realisticGradientExpr_interior`
* `Papers.arxiv_2104_00135.hasDerivAt_realisticFleetCost_coord`,
  `hasDerivAt_realisticFleetCost_coord_interior`, `hasDerivAt_realisticFleetCost_fleetSchedule`,
  `fleetCost_partial_eq_zero_of_isLocalMin`, `realisticFleetCost_gradient_eq_zero_of_isLocalMin`,
  `realisticFleetCost_gradient_eq_zero_of_isMinOn_feasibleParamSet`,
  `class385Train_realisticFleet_curve_witness`
* `Papers.arxiv_2104_00135.cs2Table5Schedule`, `cs2Table5Schedule_eval`,
  `affineIndexSet_cs2Table5Schedule`, `cs2RealisticGradient_eq_cs4GradientExpr`,
  `cs2ConstSpeedGradient_eq_cs4GradientExpr`, `cs4Table7Schedule`, `cs4GradientExpr`,
  `cs4Grad_component_0` through `cs4Grad_component_11`
* `Papers.arxiv_2104_00135.steepestDescentStep`, `hasDerivAt_steepestDescent_zero`,
  `hasDerivAt_steepestDescent_neg_sum_sq`, `exists_steepestDescent_strict_decrease`,
  `steepestDescent_termination_bound`
* `Papers.arxiv_2104_00135.altTrain_resistance_zero_lt_class385Train`,
  `altTrain_vSup_bounds`, `altTrain_vSup_lt_class385Train`

## Source correspondence

* `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`):
  * Section 1.10 and Case Study 5 (lines 312, 1089–1115):
    `altTrain_resistance_zero_lt_class385Train`, `altTrain_vSup_bounds`,
    `altTrain_vSup_lt_class385Train`.
  * Section 7, Problem 5, Equation (22) and Equation (23), and
    "A remarkable analogy" (lines 458–564): `AffineShiftEntry`, `AffineShiftSchedule`,
    `affineIndexSet`, `fleetScheduleAffine`, `fleetScheduleAffine_eval`,
    `affineIndexSet_fleetScheduleAffine`, `realisticGradientExpr`, `constSpeedGradientExpr`,
    `realisticGradientExpr_eq_constSpeedGradientExpr`, `realisticGradientExpr_interior`,
    `hasDerivAt_realisticFleetCost_coord`, `hasDerivAt_realisticFleetCost_coord_interior`,
    `hasDerivAt_realisticFleetCost_fleetSchedule`, `fleetCost_partial_eq_zero_of_isLocalMin`,
    `realisticFleetCost_gradient_eq_zero_of_isLocalMin`,
    `realisticFleetCost_gradient_eq_zero_of_isMinOn_feasibleParamSet`,
    `class385Train_realisticFleet_curve_witness`.
  * Section 9, Steps 5–7 (lines 590–604): `steepestDescentStep`,
    `hasDerivAt_steepestDescent_zero`, `hasDerivAt_steepestDescent_neg_sum_sq`,
    `exists_steepestDescent_strict_decrease`, `steepestDescent_termination_bound`.
  * Table 5 and Case Study 2 (lines 715–745), Table 7 and Case Study 4 (lines 783–802, 1008–1044):
    `cs2Table5Schedule`, `cs2Table5Schedule_eval`, `affineIndexSet_cs2Table5Schedule`,
    `cs2RealisticGradient_eq_cs4GradientExpr`, `cs2ConstSpeedGradient_eq_cs4GradientExpr`,
    `cs4Table7Schedule`, `cs4GradientExpr`, `cs4Grad_component_0` through `cs4Grad_component_11`.

## Formalization Notes

* In Section 7 Equation (23) (line 480 of `tsft_arxiv_20220616.tex`), just as in Section 6
  Equation (18) (lines 427–433), the partial derivative formula
  $\partial J_i / \partial h_k = \sum_{j \in \mathcal{F}_{i,k}}
  [\psi_i(V_{i,j+1}) - \psi_i(V_{i,j})]$
  treats every index in $\mathcal{F}_{i,k}$ as an interior signal. For trains $i \ge 2$ whose
  initial departure time $t_{i,0}$ or terminal arrival time $t_{i,n}$ depends on $h_k$, boundary
  terms contribute $+\psi_i(V_{i,1})$ at $j = 0$ and $-\psi_i(V_{i,n})$ at $j = n$.
  `hasDerivAt_realisticFleetCost_coord` and `hasDerivAt_realisticFleetCost_fleetSchedule` formalize
  the exact all-index difference over `j.castSucc ∈ ℱ_{i,k}` and `j.succ ∈ ℱ_{i,k}`, while
  `realisticGradientExpr_interior` and `hasDerivAt_realisticFleetCost_coord_interior` recover the
  interior formula when `0 ∉ ℱ_{i,k}` and `Fin.last n ∉ ℱ_{i,k}` (complementing
  `ConstantSpeedOpt.erratum2_partial_counterexample`).
-/

public section

namespace Papers.arxiv_2104_00135

/-! ### Parametric Affine-Shift Fleet Cost Gradient, Remarkable Analogy, and Shuttle Schedule -/

section AffineShiftFleet

/-- Affine signal-time specification: either a fixed timetable constant `c` or a shifted unknown
clearance-time parameter `h k + c` with constant offset `c`. -/
inductive AffineShiftEntry (p : ℕ) where
  | const (c : ℝ)
  | shifted (k : Fin p) (c : ℝ)

/-- Evaluate an `AffineShiftEntry p` at parameter vector `h : Fin p → ℝ`. -/
def AffineShiftEntry.eval {p : ℕ} (e : AffineShiftEntry p) (h : Fin p → ℝ) : ℝ :=
  match e with
  | .const c => c
  | .shifted k c => h k + c

/-- Definitional expansion of `AffineShiftEntry.eval`. -/
theorem AffineShiftEntry.eval_def {p : ℕ} (e : AffineShiftEntry p) (h : Fin p → ℝ) :
    e.eval h = match e with | .const c => c | .shifted k c => h k + c := by rfl

@[simp, grind =] theorem AffineShiftEntry.eval_const {p : ℕ} (c : ℝ) (h : Fin p → ℝ) :
    (AffineShiftEntry.const c : AffineShiftEntry p).eval h = c := by rfl

@[simp, grind =] theorem AffineShiftEntry.eval_shifted {p : ℕ} (k : Fin p) (c : ℝ)
    (h : Fin p → ℝ) : (AffineShiftEntry.shifted k c).eval h = h k + c := by rfl

/-- Fleet timetable schedule assigning an `AffineShiftEntry p` to every train `i : Fin m` and
signal location `r : Fin (n + 1)`. -/
abbrev AffineShiftSchedule (m n p : ℕ) := Fin m → Fin (n + 1) → AffineShiftEntry p

/-- Explicit variable index function for `AffineShiftEntry p`. -/
def AffineShiftEntry.varIdx? {p : ℕ} : AffineShiftEntry p → Option (Fin p)
  | .const _ => none
  | .shifted k _ => some k

/-- Equivalence between `∃ c, e = .shifted k c` and `e.varIdx? = some k`. -/
theorem AffineShiftEntry.varIdx?_eq_some_iff {p : ℕ} (e : AffineShiftEntry p) (k : Fin p) :
    e.varIdx? = some k ↔ ∃ c : ℝ, e = .shifted k c := by
  cases e <;> simp [AffineShiftEntry.varIdx?]

/-- Active index set $\mathcal{F}_{i, k}$ of signal indices $r : \mathrm{Fin}\,(n + 1)$ for
train `i` whose scheduled time depends on parameter `h_k`. -/
def affineIndexSet {m n p : ℕ} (S : AffineShiftSchedule m n p) (i : Fin m) (k : Fin p) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun r ↦ (S i r).varIdx? = some k

/-- Membership characterization for `affineIndexSet`. -/
theorem mem_affineIndexSet_iff {m n p : ℕ} (S : AffineShiftSchedule m n p)
    (i : Fin m) (k : Fin p) (r : Fin (n + 1)) :
    r ∈ affineIndexSet S i k ↔ ∃ c : ℝ, S i r = .shifted k c := by
  simp [affineIndexSet, AffineShiftEntry.varIdx?_eq_some_iff]

/-- Derivative of an `AffineShiftEntry.eval` along a coordinate variation of `h_k`. -/
theorem hasDerivAt_affineShiftEntry_coord {p : ℕ} (e : AffineShiftEntry p) (h : Fin p → ℝ)
    (k : Fin p) (s : ℝ) :
    HasDerivAt (fun u ↦ e.eval (Function.update h k u))
      (if e.varIdx? = some k then 1 else 0) s := by
  cases e with
  | const c => simp [AffineShiftEntry.varIdx?, hasDerivAt_const]
  | shifted k' c =>
    by_cases hk : k' = k
    · subst hk
      simpa [AffineShiftEntry.varIdx?] using (hasDerivAt_id s).fun_add (hasDerivAt_const s c)
    · simp only [AffineShiftEntry.eval_shifted, Function.update_of_ne hk,
        AffineShiftEntry.varIdx?, Option.some.injEq, hk, ↓reduceIte]
      exact hasDerivAt_const s _

/-- Realistic cost-gradient expression $\sum_{j : j.\mathrm{castSucc} \in \mathcal{F}_{i,k}}
\psi_{i,j} - \sum_{j : j.\mathrm{succ} \in \mathcal{F}_{i,k}} \psi_{i,j}$ for train `i` and
parameter `k`. -/
def realisticGradientExpr {m n p : ℕ} (S : AffineShiftSchedule m n p)
    (ψ : Fin m → Fin n → ℝ) (i : Fin m) (k : Fin p) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ affineIndexSet S i k), ψ i j) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ affineIndexSet S i k), ψ i j)

/-- Constant-speed cost-gradient expression $\sum_{j : j.\mathrm{castSucc} \in \mathcal{F}_{i,k}}
\psi_i(W_{i,j}) - \sum_{j : j.\mathrm{succ} \in \mathcal{F}_{i,k}} \psi_i(W_{i,j})$ for train
`i` and parameter `k`. -/
noncomputable def constSpeedGradientExpr {m n p : ℕ} (S : AffineShiftSchedule m n p)
    (M : Fin m → TrainPerformance) (W : Fin m → Fin n → ℝ) (i : Fin m) (k : Fin p) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ affineIndexSet S i k),
      (M i).psi (W i j)) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ affineIndexSet S i k),
      (M i).psi (W i j))

/-- Structural analogy between realistic and constant-speed gradients: when the effective section
sensitivities are $\psi_{i,j} = \psi_i(V_{i,j})$ evaluated at the constant-speed values
$V_{i,j} = W_{i,j}$, the realistic fleet cost gradient is identically equal to the constant-speed
fleet cost gradient for every `AffineShiftSchedule`. -/
theorem realisticGradientExpr_eq_constSpeedGradientExpr {m n p : ℕ} (S : AffineShiftSchedule m n p)
    (M : Fin m → TrainPerformance) (W : Fin m → Fin n → ℝ) (i : Fin m) (k : Fin p) :
    realisticGradientExpr S (fun a b ↦ (M a).psi (W a b)) i k =
      constSpeedGradientExpr S M W i k := by rfl

/-- Interior representation of `realisticGradientExpr` when `1 ≤ n`, `0 ∉ ℱ_{i,k}`, and
`Fin.last n ∉ ℱ_{i,k}`: equals
$\sum_{j=0}^{n-2} \mathbf{1}_{j+1 \in \mathcal{F}_{i,k}} (\psi_{i, j+1} - \psi_{i, j})$. -/
theorem realisticGradientExpr_interior {m n p : ℕ} (hn_pos : 1 ≤ n) (S : AffineShiftSchedule m n p)
    (ψ : Fin m → Fin n → ℝ) (i : Fin m) (k : Fin p)
    (h0 : (0 : Fin (n + 1)) ∉ affineIndexSet S i k)
    (hn : Fin.last n ∉ affineIndexSet S i k) :
    realisticGradientExpr S ψ i k =
      ∑ j : Fin (n - 1),
        if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ affineIndexSet S i k then
          ψ i ⟨j.val + 1, by omega⟩ - ψ i ⟨j.val, by omega⟩
        else 0 := by
  have hn_eq : n - 1 + 1 = n := by omega
  let heqv : Fin (n - 1 + 1) ≃ Fin n := finCongr hn_eq
  have hL :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ affineIndexSet S i k), ψ i j) =
        ∑ j : Fin (n - 1),
          if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ affineIndexSet S i k then
            ψ i ⟨j.val + 1, by omega⟩
          else 0 := by
    rw [Finset.sum_filter]
    let f : Fin n → ℝ := fun j ↦
      if j.castSucc ∈ affineIndexSet S i k then ψ i j else 0
    have hsplit : ∑ j : Fin n, f j =
        f ⟨0, by omega⟩ + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
      rw [← Equiv.sum_comp heqv, Fin.sum_univ_succ]; rfl
    change ∑ j : Fin n, f j = _
    rw [hsplit]
    have hfirst : f ⟨0, by omega⟩ = 0 := by
      have hc0 : (⟨0, by omega⟩ : Fin n).castSucc = 0 := rfl
      simp only [f, hc0, h0, ↓reduceIte]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcs : (⟨j.val + 1, by omega⟩ : Fin n).castSucc = ⟨j.val + 1, by omega⟩ := rfl
    simp only [f, hcs]
  have hR :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ affineIndexSet S i k), ψ i j) =
        ∑ j : Fin (n - 1),
          if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ affineIndexSet S i k then
            ψ i ⟨j.val, by omega⟩
          else 0 := by
    rw [Finset.sum_filter]
    let f : Fin n → ℝ := fun j ↦
      if j.succ ∈ affineIndexSet S i k then ψ i j else 0
    have hsplit : ∑ j : Fin n, f j =
        (∑ j : Fin (n - 1), f ⟨j.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
      rw [← Equiv.sum_comp heqv, Fin.sum_univ_castSucc]; rfl
    change ∑ j : Fin n, f j = _
    rw [hsplit]
    have hlast : f ⟨n - 1, by omega⟩ = 0 := by
      have hcs : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
      simp only [f, hcs, hn, ↓reduceIte]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (⟨j.val, by omega⟩ : Fin n).succ = ⟨j.val + 1, by omega⟩ := rfl
    simp only [f, hs]
  rw [realisticGradientExpr, hL, hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

private lemma sum_neg_psi_indicator {n : ℕ} (ψ : Fin n → ℝ) (A : Finset (Fin (n + 1))) :
    (-∑ j : Fin n, ψ j * ((if j.succ ∈ A then (1 : ℝ) else 0) -
        if j.castSucc ∈ A then (1 : ℝ) else 0)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ A), ψ j) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ A), ψ j) := by
  rw [← Finset.sum_neg_distrib]
  have hsplit :
      (∑ j : Fin n, -(ψ j * ((if j.succ ∈ A then (1 : ℝ) else 0) -
          if j.castSucc ∈ A then (1 : ℝ) else 0))) =
        (∑ j : Fin n, (if j.castSucc ∈ A then ψ j else 0)) -
          (∑ j : Fin n, (if j.succ ∈ A then ψ j else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_filter, Finset.sum_filter]

/-- Concrete fleet realistic cost-gradient formula: for a non-identical fleet of trains
`M : Fin m → TrainPerformance` on an `n`-section track (`2 ≤ n`) obeying affine-shift signal times
`S : AffineShiftSchedule m n p`, if the coordinate trajectories `(V i, U i, uLast i)` along
`Function.update h₀ k s` are differentiable at `s = h₀ k`, satisfy the section time constraints
`multiSectionTime` on a neighborhood of `h₀ k`, and achieve optimal switching speeds
`switchingSpeed` and optimal braking speed `brakingSpeed` at `s = h₀ k`, then the partial
derivative of the total fleet tractive cost $\sum_i \mathrm{multiSectionCost}_i$ with respect to
parameter $h_k$ equals
$\sum_i \mathrm{realisticGradientExpr}\, S\, (\lambda i\, j \mapsto (M\, i).\psi\,
(V\, i\, (h_0\, k)\, j))\, i\, k$. -/
theorem hasDerivAt_realisticFleetCost_coord {m n p : ℕ} (hn : 2 ≤ n)
    (P : TrackPartition n) (M : Fin m → TrainPerformance)
    (modes : Fin m → Fin (n - 1) → Bool)
    (S : AffineShiftSchedule m n p)
    (V : Fin m → ℝ → Fin n → ℝ) (U : Fin m → ℝ → Fin (n - 1) → ℝ)
    (uLast : Fin m → ℝ → ℝ)
    (V' : Fin m → Fin n → ℝ) (U' : Fin m → Fin (n - 1) → ℝ) (u' : Fin m → ℝ)
    (h₀ : Fin p → ℝ) (k : Fin p)
    (hV : ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun s ↦ V i s j) (V' i j) (h₀ k))
    (hU : ∀ (i : Fin m) (k' : Fin (n - 1)), HasDerivAt (fun s ↦ U i s k') (U' i k') (h₀ k))
    (hu : ∀ i : Fin m, HasDerivAt (uLast i) (u' i) (h₀ k))
    (hV_pos : ∀ (i : Fin m) (j : Fin n), 0 < V i (h₀ k) j)
    (hV_sup : ∀ (i : Fin m) (j : Fin n), V i (h₀ k) j < (M i).vSup)
    (htime : ∀ (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i) (V i s) (U i s) (uLast i s) j =
        (S i j.succ).eval (Function.update h₀ k s) -
          (S i j.castSucc).eval (Function.update h₀ k s))
    (hU_opt : ∀ (i : Fin m) (k' : Fin (n - 1)),
      U i (h₀ k) k' =
        (M i).switchingSpeed (V i (h₀ k) ⟨k'.val, by omega⟩)
          (V i (h₀ k) ⟨k'.val + 1, by omega⟩))
    (hu_opt : ∀ i : Fin m,
      uLast i (h₀ k) = (M i).brakingSpeed (V i (h₀ k) ⟨n - 1, by omega⟩)) :
    HasDerivAt
      (fun s ↦ ∑ i : Fin m,
        multiSectionCost P (M i) (modes i) (V i s) (U i s) (uLast i s))
      (∑ i : Fin m,
        realisticGradientExpr S (fun a b ↦ (M a).psi (V a (h₀ k) b)) i k)
      (h₀ k) := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  let g : ℝ → Fin (n + 1) → ℝ := fun s r ↦ (S i r).eval (Function.update h₀ k s)
  let g' : Fin (n + 1) → ℝ := fun r ↦ if r ∈ affineIndexSet S i k then 1 else 0
  have hg : ∀ r : Fin (n + 1), HasDerivAt (fun s ↦ g s r) (g' r) (h₀ k) := fun r ↦ by
    simpa [g, g', affineIndexSet] using hasDerivAt_affineShiftEntry_coord (S i r) h₀ k (h₀ k)
  have hsingle := hasDerivAt_multiSectionCost_of_switchingSpeed hn P (M i) (modes i)
    (V i) (U i) (uLast i) g (V' i) (U' i) g'
    (hV i) (hU i) (hu i) hg (hV_pos i) (hV_sup i) (htime i) (hU_opt i) (hu_opt i)
  refine hsingle.congr_deriv ?_
  exact sum_neg_psi_indicator (fun j ↦ (M i).psi (V i (h₀ k) j)) (affineIndexSet S i k)

/-- Interior specialization of `hasDerivAt_realisticFleetCost_coord` when neither initial nor
terminal signal times depend on parameter `k`. -/
theorem hasDerivAt_realisticFleetCost_coord_interior {m n p : ℕ} (hn : 2 ≤ n)
    (P : TrackPartition n) (M : Fin m → TrainPerformance)
    (modes : Fin m → Fin (n - 1) → Bool)
    (S : AffineShiftSchedule m n p)
    (V : Fin m → ℝ → Fin n → ℝ) (U : Fin m → ℝ → Fin (n - 1) → ℝ)
    (uLast : Fin m → ℝ → ℝ)
    (V' : Fin m → Fin n → ℝ) (U' : Fin m → Fin (n - 1) → ℝ) (u' : Fin m → ℝ)
    (h₀ : Fin p → ℝ) (k : Fin p)
    (h0 : ∀ i : Fin m, (0 : Fin (n + 1)) ∉ affineIndexSet S i k)
    (hlast : ∀ i : Fin m, Fin.last n ∉ affineIndexSet S i k)
    (hV : ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun s ↦ V i s j) (V' i j) (h₀ k))
    (hU : ∀ (i : Fin m) (k' : Fin (n - 1)), HasDerivAt (fun s ↦ U i s k') (U' i k') (h₀ k))
    (hu : ∀ i : Fin m, HasDerivAt (uLast i) (u' i) (h₀ k))
    (hV_pos : ∀ (i : Fin m) (j : Fin n), 0 < V i (h₀ k) j)
    (hV_sup : ∀ (i : Fin m) (j : Fin n), V i (h₀ k) j < (M i).vSup)
    (htime : ∀ (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i) (V i s) (U i s) (uLast i s) j =
        (S i j.succ).eval (Function.update h₀ k s) -
          (S i j.castSucc).eval (Function.update h₀ k s))
    (hU_opt : ∀ (i : Fin m) (k' : Fin (n - 1)),
      U i (h₀ k) k' =
        (M i).switchingSpeed (V i (h₀ k) ⟨k'.val, by omega⟩)
          (V i (h₀ k) ⟨k'.val + 1, by omega⟩))
    (hu_opt : ∀ i : Fin m,
      uLast i (h₀ k) = (M i).brakingSpeed (V i (h₀ k) ⟨n - 1, by omega⟩)) :
    HasDerivAt
      (fun s ↦ ∑ i : Fin m,
        multiSectionCost P (M i) (modes i) (V i s) (U i s) (uLast i s))
      (∑ i : Fin m, ∑ j : Fin (n - 1),
        if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ affineIndexSet S i k then
          (M i).psi (V i (h₀ k) ⟨j.val + 1, by omega⟩) -
            (M i).psi (V i (h₀ k) ⟨j.val, by omega⟩)
        else 0)
      (h₀ k) := by
  refine (hasDerivAt_realisticFleetCost_coord hn P M modes S V U uLast V' U' u' h₀ k
    hV hU hu hV_pos hV_sup htime hU_opt hu_opt).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦
    realisticGradientExpr_interior (by omega) S (fun a b ↦ (M a).psi (V a (h₀ k) b))
      i k (h0 i) (hlast i)

/-- First-order optimality condition $\nabla J(\mathbf{h}) = \mathbf{0}$: at any local minimum
`h₀` of a fleet cost `J : (Fin p → ℝ) → ℝ` with partial derivatives given by `grad`, every
coordinate of `grad` vanishes. -/
theorem fleetCost_partial_eq_zero_of_isLocalMin {p : ℕ} (J : (Fin p → ℝ) → ℝ)
    (h₀ : Fin p → ℝ) (grad : Fin p → ℝ)
    (hmin : IsLocalMin J h₀)
    (hpart : ∀ k : Fin p, HasDerivAt (fun s ↦ J (Function.update h₀ k s)) (grad k) (h₀ k)) :
    ∀ k : Fin p, grad k = 0 := by
  intro k
  have hloc1 : IsLocalMin (fun s ↦ J (Function.update h₀ k s)) (h₀ k) := by
    have hcont : Continuous (fun s ↦ Function.update h₀ k s) :=
      continuous_pi fun j ↦ by
        by_cases hj : j = k
        · subst hj
          simpa only [Function.update_self] using (continuous_id' : Continuous (fun s : ℝ ↦ s))
        · simp only [Function.update_of_ne hj]; exact continuous_const
    have hlim : Filter.Tendsto (fun s ↦ Function.update h₀ k s) (nhds (h₀ k)) (nhds h₀) := by
      have h0 : Function.update h₀ k (h₀ k) = h₀ := Function.update_eq_self k h₀
      simpa only [h0] using (hcont.continuousAt (x := h₀ k)).tendsto
    have hev : ∀ᶠ s in nhds (h₀ k), J h₀ ≤ J (Function.update h₀ k s) := hlim.eventually hmin
    simpa only [IsLocalMin, IsMinFilter, Function.update_eq_self] using hev
  exact hloc1.hasDerivAt_eq_zero (hpart k)

/-- Concrete necessary optimality condition $\nabla J(\mathbf{h}_0) = \mathbf{0}$ for the
unconstrained realistic fleet timetable optimization problem: at any local minimum `h₀` of the
fleet tractive cost `J h = ∑ i, multiSectionCost P (M i) (modes i) (V i h) (U i h) (uLast i h)`
whose coordinate restrictions along `Function.update h₀ k s` locally satisfy the time constraints
of schedule `S` and optimal switching/braking speed equations at `h₀`, every gradient component
`realisticGradientExpr S (fun a b ↦ (M a).psi (V a h₀ b)) i k` summed over the fleet vanishes. -/
theorem realisticFleetCost_gradient_eq_zero_of_isLocalMin {m n p : ℕ} (hn : 2 ≤ n)
    (P : TrackPartition n) (M : Fin m → TrainPerformance)
    (modes : Fin m → Fin (n - 1) → Bool)
    (S : AffineShiftSchedule m n p)
    (V : Fin m → (Fin p → ℝ) → Fin n → ℝ)
    (U : Fin m → (Fin p → ℝ) → Fin (n - 1) → ℝ)
    (uLast : Fin m → (Fin p → ℝ) → ℝ)
    (h₀ : Fin p → ℝ)
    (V' : Fin p → Fin m → Fin n → ℝ) (U' : Fin p → Fin m → Fin (n - 1) → ℝ)
    (u' : Fin p → Fin m → ℝ)
    (hmin : IsLocalMin
      (fun h ↦ ∑ i : Fin m,
        multiSectionCost P (M i) (modes i) (V i h) (U i h) (uLast i h)) h₀)
    (hV : ∀ (k : Fin p) (i : Fin m) (j : Fin n),
      HasDerivAt (fun s ↦ V i (Function.update h₀ k s) j) (V' k i j) (h₀ k))
    (hU : ∀ (k : Fin p) (i : Fin m) (k' : Fin (n - 1)),
      HasDerivAt (fun s ↦ U i (Function.update h₀ k s) k') (U' k i k') (h₀ k))
    (hu : ∀ (k : Fin p) (i : Fin m),
      HasDerivAt (fun s ↦ uLast i (Function.update h₀ k s)) (u' k i) (h₀ k))
    (hV_pos : ∀ (i : Fin m) (j : Fin n), 0 < V i h₀ j)
    (hV_sup : ∀ (i : Fin m) (j : Fin n), V i h₀ j < (M i).vSup)
    (htime : ∀ (k : Fin p) (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i)
          (V i (Function.update h₀ k s)) (U i (Function.update h₀ k s))
          (uLast i (Function.update h₀ k s)) j =
        (S i j.succ).eval (Function.update h₀ k s) -
          (S i j.castSucc).eval (Function.update h₀ k s))
    (hU_opt : ∀ (i : Fin m) (k' : Fin (n - 1)),
      U i h₀ k' =
        (M i).switchingSpeed (V i h₀ ⟨k'.val, by omega⟩)
          (V i h₀ ⟨k'.val + 1, by omega⟩))
    (hu_opt : ∀ i : Fin m,
      uLast i h₀ = (M i).brakingSpeed (V i h₀ ⟨n - 1, by omega⟩)) :
    ∀ k : Fin p,
      (∑ i : Fin m,
        realisticGradientExpr S (fun a b ↦ (M a).psi (V a h₀ b)) i k) = 0 := by
  let J : (Fin p → ℝ) → ℝ := fun h ↦
    ∑ i : Fin m, multiSectionCost P (M i) (modes i) (V i h) (U i h) (uLast i h)
  let grad : Fin p → ℝ := fun k ↦
    ∑ i : Fin m, realisticGradientExpr S (fun a b ↦ (M a).psi (V a h₀ b)) i k
  refine fleetCost_partial_eq_zero_of_isLocalMin J h₀ grad hmin fun k ↦ ?_
  have hcoord := hasDerivAt_realisticFleetCost_coord hn P M modes S
    (fun i s ↦ V i (Function.update h₀ k s))
    (fun i s ↦ U i (Function.update h₀ k s))
    (fun i s ↦ uLast i (Function.update h₀ k s))
    (V' k) (U' k) (u' k) h₀ k
    (hV k) (hU k) (hu k)
    (fun i j ↦ by simpa [Function.update_eq_self] using hV_pos i j)
    (fun i j ↦ by simpa [Function.update_eq_self] using hV_sup i j)
    (htime k)
    (fun i k' ↦ by simpa [Function.update_eq_self] using hU_opt i k')
    (fun i ↦ by simpa [Function.update_eq_self] using hu_opt i)
  simpa only [J, grad, Function.update_eq_self] using hcoord

/-! #### Specialization to the Parametric Active-Separation Timetable `fleetSchedule` -/

/-- Realization of the `(n + m - 2)`-parameter active-separation timetable `fleetSchedule m n T`
as an `AffineShiftSchedule m n (n + m - 2)` via `fleetScheduleCoord`. -/
def fleetScheduleAffine (m n : ℕ) (T : ℝ) : AffineShiftSchedule m n (n + m - 2) :=
  fun i j ↦
    match (fleetScheduleCoord m n i j).1 with
    | none => .const (((fleetScheduleCoord m n i j).2 : ℝ) * T)
    | some k => .shifted k (((fleetScheduleCoord m n i j).2 : ℝ) * T)

/-- Unfolding lemma for `fleetScheduleAffine`. -/
theorem fleetScheduleAffine_def (m n : ℕ) (T : ℝ) (i : Fin m) (j : Fin (n + 1)) :
    fleetScheduleAffine m n T i j =
      match (fleetScheduleCoord m n i j).1 with
      | none => .const (((fleetScheduleCoord m n i j).2 : ℝ) * T)
      | some k => .shifted k (((fleetScheduleCoord m n i j).2 : ℝ) * T) := by rfl

/-- Evaluating `fleetScheduleAffine m n T` at parameter vector `h` recovers
`fleetSchedule m n T h`. -/
@[simp, grind =]
theorem fleetScheduleAffine_eval (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ)
    (i : Fin m) (j : Fin (n + 1)) :
    (fleetScheduleAffine m n T i j).eval h = fleetSchedule m n T h i j := by
  rw [fleetSchedule_eq_coord m n T h i j, fleetScheduleAffine]
  cases (fleetScheduleCoord m n i j).1 <;> simp

/-- Active index set of `fleetScheduleAffine m n T` equals `fleetScheduleIndexSet m n`. -/
@[simp, grind =]
theorem affineIndexSet_fleetScheduleAffine (m n : ℕ) (T : ℝ)
    (i : Fin m) (k : Fin (n + m - 2)) :
    affineIndexSet (fleetScheduleAffine m n T) i k = fleetScheduleIndexSet m n i k := by
  ext j
  rw [mem_fleetScheduleIndexSet, affineIndexSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, fleetScheduleAffine]
  rcases h : (fleetScheduleCoord m n i j).1 with _ | k' <;>
    simp [AffineShiftEntry.varIdx?]

/-- Partial derivative of the realistic fleet tractive cost along parameter `h_k` of
`fleetSchedule m n T`, expressed directly over `fleetScheduleIndexSet m n i k` (matching the exact
`ψ`-difference form of `hasDerivAt_trainConstSpeedCost_update`). -/
theorem hasDerivAt_realisticFleetCost_fleetSchedule {m n : ℕ} (hn : 2 ≤ n)
    (P : TrackPartition n) (M : Fin m → TrainPerformance)
    (modes : Fin m → Fin (n - 1) → Bool) (T : ℝ)
    (V : Fin m → ℝ → Fin n → ℝ) (U : Fin m → ℝ → Fin (n - 1) → ℝ)
    (uLast : Fin m → ℝ → ℝ)
    (V' : Fin m → Fin n → ℝ) (U' : Fin m → Fin (n - 1) → ℝ) (u' : Fin m → ℝ)
    (h₀ : Fin (n + m - 2) → ℝ) (k : Fin (n + m - 2))
    (hV : ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun s ↦ V i s j) (V' i j) (h₀ k))
    (hU : ∀ (i : Fin m) (k' : Fin (n - 1)), HasDerivAt (fun s ↦ U i s k') (U' i k') (h₀ k))
    (hu : ∀ i : Fin m, HasDerivAt (uLast i) (u' i) (h₀ k))
    (hV_pos : ∀ (i : Fin m) (j : Fin n), 0 < V i (h₀ k) j)
    (hV_sup : ∀ (i : Fin m) (j : Fin n), V i (h₀ k) j < (M i).vSup)
    (htime : ∀ (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i) (V i s) (U i s) (uLast i s) j =
        fleetSchedule m n T (Function.update h₀ k s) i j.succ -
          fleetSchedule m n T (Function.update h₀ k s) i j.castSucc)
    (hU_opt : ∀ (i : Fin m) (k' : Fin (n - 1)),
      U i (h₀ k) k' =
        (M i).switchingSpeed (V i (h₀ k) ⟨k'.val, by omega⟩)
          (V i (h₀ k) ⟨k'.val + 1, by omega⟩))
    (hu_opt : ∀ i : Fin m,
      uLast i (h₀ k) = (M i).brakingSpeed (V i (h₀ k) ⟨n - 1, by omega⟩)) :
    HasDerivAt
      (fun s ↦ ∑ i : Fin m,
        multiSectionCost P (M i) (modes i) (V i s) (U i s) (uLast i s))
      (∑ i : Fin m,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ fleetScheduleIndexSet m n i k),
            (M i).psi (V i (h₀ k) j)) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ fleetScheduleIndexSet m n i k),
            (M i).psi (V i (h₀ k) j)))
      (h₀ k) := by
  have htime' : ∀ (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i) (V i s) (U i s) (uLast i s) j =
        (fleetScheduleAffine m n T i j.succ).eval (Function.update h₀ k s) -
          (fleetScheduleAffine m n T i j.castSucc).eval (Function.update h₀ k s) :=
    fun i j ↦ (htime i j).mono fun s hs ↦ by simpa only [fleetScheduleAffine_eval] using hs
  have hd := hasDerivAt_realisticFleetCost_coord hn P M modes (fleetScheduleAffine m n T)
    V U uLast V' U' u' h₀ k hV hU hu hV_pos hV_sup htime' hU_opt hu_opt
  simpa only [realisticGradientExpr, affineIndexSet_fleetScheduleAffine] using hd

/-- Necessary optimality condition $\nabla J(\mathbf{h}_0) = \mathbf{0}$ on `feasibleParamSet m n T`
for realistic multi-section fleet strategies: at any minimizer `h₀ ∈ feasibleParamSet m n T` of the
fleet tractive cost subject to `fleetSchedule m n T`, every active-separation gradient component
vanishes. -/
theorem realisticFleetCost_gradient_eq_zero_of_isMinOn_feasibleParamSet {m n : ℕ} (hn : 2 ≤ n)
    (P : TrackPartition n) (M : Fin m → TrainPerformance)
    (modes : Fin m → Fin (n - 1) → Bool) (T : ℝ)
    (V : Fin m → (Fin (n + m - 2) → ℝ) → Fin n → ℝ)
    (U : Fin m → (Fin (n + m - 2) → ℝ) → Fin (n - 1) → ℝ)
    (uLast : Fin m → (Fin (n + m - 2) → ℝ) → ℝ)
    {h₀ : Fin (n + m - 2) → ℝ} (hh₀ : h₀ ∈ feasibleParamSet m n T)
    (V' : Fin (n + m - 2) → Fin m → Fin n → ℝ)
    (U' : Fin (n + m - 2) → Fin m → Fin (n - 1) → ℝ)
    (u' : Fin (n + m - 2) → Fin m → ℝ)
    (hmin : IsMinOn
      (fun h ↦ ∑ i : Fin m,
        multiSectionCost P (M i) (modes i) (V i h) (U i h) (uLast i h))
      (feasibleParamSet m n T) h₀)
    (hV : ∀ (k : Fin (n + m - 2)) (i : Fin m) (j : Fin n),
      HasDerivAt (fun s ↦ V i (Function.update h₀ k s) j) (V' k i j) (h₀ k))
    (hU : ∀ (k : Fin (n + m - 2)) (i : Fin m) (k' : Fin (n - 1)),
      HasDerivAt (fun s ↦ U i (Function.update h₀ k s) k') (U' k i k') (h₀ k))
    (hu : ∀ (k : Fin (n + m - 2)) (i : Fin m),
      HasDerivAt (fun s ↦ uLast i (Function.update h₀ k s)) (u' k i) (h₀ k))
    (hV_pos : ∀ (i : Fin m) (j : Fin n), 0 < V i h₀ j)
    (hV_sup : ∀ (i : Fin m) (j : Fin n), V i h₀ j < (M i).vSup)
    (htime : ∀ (k : Fin (n + m - 2)) (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i)
          (V i (Function.update h₀ k s)) (U i (Function.update h₀ k s))
          (uLast i (Function.update h₀ k s)) j =
        fleetSchedule m n T (Function.update h₀ k s) i j.succ -
          fleetSchedule m n T (Function.update h₀ k s) i j.castSucc)
    (hU_opt : ∀ (i : Fin m) (k' : Fin (n - 1)),
      U i h₀ k' =
        (M i).switchingSpeed (V i h₀ ⟨k'.val, by omega⟩)
          (V i h₀ ⟨k'.val + 1, by omega⟩))
    (hu_opt : ∀ i : Fin m,
      uLast i h₀ = (M i).brakingSpeed (V i h₀ ⟨n - 1, by omega⟩)) :
    ∀ k : Fin (n + m - 2),
      (∑ i : Fin m,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ fleetScheduleIndexSet m n i k),
            (M i).psi (V i h₀ j)) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ fleetScheduleIndexSet m n i k),
            (M i).psi (V i h₀ j))) = 0 := by
  have hloc : IsLocalMin
      (fun h ↦ ∑ i : Fin m,
        multiSectionCost P (M i) (modes i) (V i h) (U i h) (uLast i h)) h₀ :=
    hmin.isLocalMin ((isOpen_feasibleParamSet m n T).mem_nhds hh₀)
  have htime' : ∀ (k : Fin (n + m - 2)) (i : Fin m) (j : Fin n), ∀ᶠ s in nhds (h₀ k),
      multiSectionTime P (M i) (modes i)
          (V i (Function.update h₀ k s)) (U i (Function.update h₀ k s))
          (uLast i (Function.update h₀ k s)) j =
        (fleetScheduleAffine m n T i j.succ).eval (Function.update h₀ k s) -
          (fleetScheduleAffine m n T i j.castSucc).eval (Function.update h₀ k s) :=
    fun k i j ↦ (htime k i j).mono fun s hs ↦ by simpa only [fleetScheduleAffine_eval] using hs
  have hgrad := realisticFleetCost_gradient_eq_zero_of_isLocalMin hn P M modes
    (fleetScheduleAffine m n T) V U uLast h₀ V' U' u' hloc hV hU hu
    hV_pos hV_sup htime' hU_opt hu_opt
  intro k
  simpa only [realisticGradientExpr, affineIndexSet_fleetScheduleAffine] using hgrad k

/-- Differentiable intended-domain fleet curve witness on `feasibleParamSet 2 2 T`: instantiates
`hasDerivAt_realisticFleetCost_fleetSchedule` on a 2-train, 2-section fleet of `class385Train`
trains on `class385TwoSectionTrack`, exhibiting a feasible parameter vector
`h₀ ∈ feasibleParamSet 2 2 T`, differentiable speed trajectories along coordinate `0`, local
active-separation section time constraints `∀ᶠ s in nhds (h₀ 0)`, and the strictly positive fleet
cost derivative `class385Train.psi 30 - class385Train.psi 20 > 0`. -/
theorem class385Train_realisticFleet_curve_witness :
    ∃ (T : ℝ) (h₀ : Fin 2 → ℝ)
      (V : Fin 2 → ℝ → Fin 2 → ℝ) (U : Fin 2 → ℝ → Fin 1 → ℝ) (uLast : Fin 2 → ℝ → ℝ)
      (V' : Fin 2 → Fin 2 → ℝ) (U' : Fin 2 → Fin 1 → ℝ) (u' : Fin 2 → ℝ),
      let P := class385TwoSectionTrack
      let M : Fin 2 → TrainPerformance := fun _ ↦ class385Train
      let modes : Fin 2 → Fin 1 → Bool := fun _ _ ↦ true
      h₀ ∈ feasibleParamSet 2 2 T ∧
      (∀ i : Fin 2, V i (h₀ 0) = ![20, 30]) ∧
      (∀ (i : Fin 2) (s : ℝ), U i s 0 = class385Train.switchingSpeed (V i s 0) (V i s 1)) ∧
      (∀ (i : Fin 2) (s : ℝ), uLast i s = class385Train.brakingSpeed (V i s 1)) ∧
      (∀ (i : Fin 2) (j : Fin 2), HasDerivAt (fun s ↦ V i s j) (V' i j) (h₀ 0)) ∧
      (∀ (i : Fin 2) (k' : Fin 1), HasDerivAt (fun s ↦ U i s k') (U' i k') (h₀ 0)) ∧
      (∀ i : Fin 2, HasDerivAt (uLast i) (u' i) (h₀ 0)) ∧
      (∀ (i : Fin 2) (j : Fin 2), ∀ᶠ s in nhds (h₀ 0),
        multiSectionTime P (M i) (modes i) (V i s) (U i s) (uLast i s) j =
          fleetSchedule 2 2 T (Function.update h₀ 0 s) i j.succ -
            fleetSchedule 2 2 T (Function.update h₀ 0 s) i j.castSucc) ∧
      HasDerivAt
        (fun s ↦ ∑ i : Fin 2, multiSectionCost P (M i) (modes i) (V i s) (U i s) (uLast i s))
        (class385Train.psi 30 - class385Train.psi 20) (h₀ 0) ∧
      0 < class385Train.psi 30 - class385Train.psi 20 := by
  let P := class385TwoSectionTrack
  let M : Fin 2 → TrainPerformance := fun _ ↦ class385Train
  let modes : Fin 2 → Fin 1 → Bool := fun _ _ ↦ true
  let V₀ : Fin 2 → ℝ := ![20, 30]
  let U₀ : Fin 1 → ℝ := fun _ ↦ class385Train.switchingSpeed 20 30
  let u₀ : ℝ := class385Train.brakingSpeed 30
  have hV_sup0 : (20 : ℝ) < class385Train.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  have hV_sup1 : (30 : ℝ) < class385Train.vSup := lt_trans (by norm_num) class385Train_vSup_bounds.1
  obtain ⟨hhold, htime_pos⟩ := class385TwoSectionTrack_twenty_thirty_pos
  let τ₀ : ℝ := multiSectionTime P class385Train (fun _ ↦ true) V₀ U₀ u₀ 0
  let τ₁ : ℝ := multiSectionTime P class385Train (fun _ ↦ true) V₀ U₀ u₀ 1
  let T : ℝ := τ₀ + τ₁
  let h₀ : Fin 2 → ℝ := ![τ₀, T + τ₀]
  have hc0 : ∀ j : Fin 3,
      fleetScheduleCoord 2 2 0 j = ![(none, 0), (some 0, 0), (none, 1)] j := fun j ↦ by
    have h0 := fleetScheduleCoord_zero 2 2 (by omega) j
    change fleetScheduleCoord 2 2 ⟨0, by omega⟩ j = _
    rw [h0]; fin_cases j <;> simp
  have hc1 : ∀ j : Fin 3,
      fleetScheduleCoord 2 2 1 j = ![(none, 1), (some 1, 0), (none, 2)] j := fun j ↦ by
    have h1 := fleetScheduleCoord_succ 2 2 (i := 0) (by omega) j
    change fleetScheduleCoord 2 2 ⟨0 + 1, by omega⟩ j = _
    rw [h1]; fin_cases j
    · simpa [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl] using hc0 2
    · simp
    · simpa [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl] using Prod.ext_iff.mp (hc0 2)
  have hf0 : ∀ (h : Fin 2 → ℝ) (j : Fin 3),
      fleetSchedule 2 2 T h 0 j = ![0, h 0, T] j := fun h j ↦ by
    rw [fleetSchedule_eq_coord, hc0 j]; fin_cases j <;> simp
  have hf1 : ∀ (h : Fin 2 → ℝ) (j : Fin 3),
      fleetSchedule 2 2 T h 1 j = ![T, h 1, 2 * T] j := fun h j ↦ by
    rw [fleetSchedule_eq_coord, hc1 j]; fin_cases j <;> simp
  have hh₀ : h₀ ∈ feasibleParamSet 2 2 T := by
    intro i; refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    fin_cases i
    · change fleetSchedule 2 2 T h₀ 0 j.castSucc < fleetSchedule 2 2 T h₀ 0 j.succ
      rw [hf0, hf0]; fin_cases j
      · simpa [h₀, τ₀] using htime_pos 0
      · dsimp [h₀, T, τ₀, τ₁]; linarith [htime_pos 1]
    · change fleetSchedule 2 2 T h₀ 1 j.castSucc < fleetSchedule 2 2 T h₀ 1 j.succ
      rw [hf1, hf1]; fin_cases j
      · dsimp [h₀, T, τ₀, τ₁]; linarith [htime_pos 0]
      · dsimp [h₀, T, τ₀, τ₁]; linarith [htime_pos 1]
  have hd₀_eval : ∀ s, fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 1 -
      fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 0 = s := fun s ↦ by
    rw [hf0, hf0]; simp
  have hd₁_eval : ∀ s, fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 2 -
      fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 1 = T - s := fun s ↦ by
    rw [hf0, hf0]; simp
  obtain ⟨Vc, Uc, uc, Vc', Uc', uc', hVc_at, hUc_all, huc_all, hVc_d, hUc_d, huc_d,
      htime0, htime1⟩ :=
    exists_class385Train_twoSection_implicit_curve P (v₀ := 20) (v₁ := 30) (s₀ := h₀ 0)
      (d₀ := fun s ↦ s) (d₁ := fun s ↦ T - s) (d₀' := 1) (d₁' := -1)
      (by norm_num) (by norm_num) hV_sup1 hhold
      (by rfl) (by dsimp only [h₀, T, τ₀, τ₁, Matrix.cons_val_zero]; ring)
      (hasDerivAt_id (h₀ 0)) (by simpa using (hasDerivAt_id (h₀ 0)).const_sub T)
  let V : Fin 2 → ℝ → Fin 2 → ℝ := fun i s ↦ if i = 0 then Vc s else V₀
  let U : Fin 2 → ℝ → Fin 1 → ℝ := fun i s ↦ if i = 0 then Uc s else U₀
  let uLast : Fin 2 → ℝ → ℝ := fun i s ↦ if i = 0 then uc s else u₀
  let V' : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 then Vc' j else 0
  let U' : Fin 2 → Fin 1 → ℝ := fun i k' ↦ if i = 0 then Uc' k' else 0
  let u' : Fin 2 → ℝ := fun i ↦ if i = 0 then uc' else 0
  have hV_at : ∀ i : Fin 2, V i (h₀ 0) = ![20, 30] := fun i ↦ by
    fin_cases i
    · simpa [V] using hVc_at
    · simp [V, V₀]
  have hU_all : ∀ (i : Fin 2) (s : ℝ),
      U i s 0 = class385Train.switchingSpeed (V i s 0) (V i s 1) := fun i s ↦ by
    fin_cases i
    · simpa [V, U] using hUc_all s
    · simp [V, U, V₀, U₀]
  have hu_all : ∀ (i : Fin 2) (s : ℝ), uLast i s = class385Train.brakingSpeed (V i s 1) :=
    fun i s ↦ by
      fin_cases i
      · simpa [V, uLast] using huc_all s
      · simp [V, uLast, V₀, u₀]
  have hVd : ∀ (i : Fin 2) (j : Fin 2), HasDerivAt (fun s ↦ V i s j) (V' i j) (h₀ 0) :=
    fun i j ↦ by
      fin_cases i
      · simpa [V, V'] using hVc_d j
      · simpa [V, V'] using hasDerivAt_const (h₀ 0) (V₀ j)
  have hUd : ∀ (i : Fin 2) (k' : Fin 1), HasDerivAt (fun s ↦ U i s k') (U' i k') (h₀ 0) :=
    fun i k' ↦ by
      fin_cases i
      · simpa [U, U'] using hUc_d k'
      · simpa [U, U'] using hasDerivAt_const (h₀ 0) (U₀ k')
  have hud : ∀ i : Fin 2, HasDerivAt (uLast i) (u' i) (h₀ 0) := fun i ↦ by
    fin_cases i
    · simpa [uLast, u'] using huc_d
    · simpa [uLast, u'] using hasDerivAt_const (h₀ 0) u₀
  have htime_all : ∀ (i : Fin 2) (j : Fin 2), ∀ᶠ s in nhds (h₀ 0),
      multiSectionTime P (M i) (modes i) (V i s) (U i s) (uLast i s) j =
        fleetSchedule 2 2 T (Function.update h₀ 0 s) i j.succ -
          fleetSchedule 2 2 T (Function.update h₀ 0 s) i j.castSucc := fun i j ↦ by
    fin_cases i
    · fin_cases j
      · exact htime0.mono fun s hs ↦ by
          change multiSectionTime P class385Train (fun _ ↦ true) (Vc s) (Uc s) (uc s) 0 =
            fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 1 -
              fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 0
          rw [hd₀_eval s]; exact hs
      · exact htime1.mono fun s hs ↦ by
          change multiSectionTime P class385Train (fun _ ↦ true) (Vc s) (Uc s) (uc s) 1 =
            fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 2 -
              fleetSchedule 2 2 T (Function.update h₀ 0 s) 0 1
          rw [hd₁_eval s]; exact hs
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      fin_cases j
      · change τ₀ = fleetSchedule 2 2 T (Function.update h₀ 0 s) 1 1 -
            fleetSchedule 2 2 T (Function.update h₀ 0 s) 1 0
        rw [hf1, hf1]; simp [h₀]
      · change τ₁ = fleetSchedule 2 2 T (Function.update h₀ 0 s) 1 2 -
            fleetSchedule 2 2 T (Function.update h₀ 0 s) 1 1
        rw [hf1, hf1]; simp only [Matrix.cons_val_two, Matrix.cons_val_one,
          Matrix.cons_val_zero, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        simp [h₀, T]; ring
  have hderiv := hasDerivAt_realisticFleetCost_fleetSchedule (by omega) P M modes T V U uLast
    V' U' u' h₀ 0 hVd hUd hud
    (fun i j ↦ by rw [hV_at i]; fin_cases j <;> norm_num)
    (fun i j ↦ by rw [hV_at i]; fin_cases j <;> simp [M, hV_sup0, hV_sup1])
    htime_all
    (fun i k' ↦ by rw [show k' = 0 from Fin.ext (by omega)]; simpa [M] using hU_all i (h₀ 0))
    (fun i ↦ by simpa [M] using hu_all i (h₀ 0))
  have hidx0 : fleetScheduleIndexSet 2 2 0 0 = {1} := by
    ext r; rw [mem_fleetScheduleIndexSet, hc0 r]; fin_cases r <;> simp
  have hidx1 : fleetScheduleIndexSet 2 2 1 0 = ∅ := by
    ext r; rw [mem_fleetScheduleIndexSet, hc1 r]; fin_cases r <;> simp
  have hderiv_simp : HasDerivAt
      (fun s ↦ ∑ i : Fin 2, multiSectionCost P (M i) (modes i) (V i s) (U i s) (uLast i s))
      (class385Train.psi 30 - class385Train.psi 20) (h₀ 0) := by
    refine hderiv.congr_deriv ?_
    rw [Fin.sum_univ_two, hidx0, hidx1]
    simp only [Finset.notMem_empty, Finset.filter_false, Finset.sum_empty, sub_self, add_zero,
      Fin.sum_univ_two, Finset.sum_filter, Finset.mem_singleton]
    have h00 : (0 : Fin 2).castSucc ≠ (1 : Fin 3) := by decide
    have h10 : (1 : Fin 2).castSucc = (1 : Fin 3) := by decide
    have h01 : (0 : Fin 2).succ = (1 : Fin 3) := by decide
    have h11 : (1 : Fin 2).succ ≠ (1 : Fin 3) := by decide
    simp only [h00, h10, h01, h11, ↓reduceIte, zero_add, add_zero, hV_at 0, M]
    simp
  exact ⟨T, h₀, V, U, uLast, V', U', u', hh₀, hV_at, hU_all, hu_all, hVd, hUd, hud, htime_all,
    hderiv_simp,
    sub_pos.mpr (class385Train.strictMonoOn_psi (by norm_num) (by norm_num) (by norm_num))⟩

/-! #### Periodic Four-Train Eight-Station Shuttle Schedules and Gradient Components -/

/-- Periodic 4-train, 8-station (`n = 7` composite sections, `p = 12` variables) unbuffered
minimal-separation shuttle timetable schedule (Table 5, Case Study 2) for stations
`[GLQ, LNZ, CRO, FKK, PMT, LIN, HYM, EDB]` with scheduled total journey times `T : Fin 4 → ℝ`. -/
def cs2Table5Schedule (T : Fin 4 → ℝ) : AffineShiftSchedule 4 7 12
  | 0 => ![.const 0, .shifted 0 0, .shifted 1 0, .shifted 2 0, .shifted 3 0,
      .shifted 4 0, .shifted 5 0, .const (T 0)]
  | 1 => ![.const 900, .shifted 2 0, .shifted 3 0, .shifted 6 0, .shifted 7 0,
      .shifted 5 0, .shifted 8 0, .const (900 + T 1)]
  | 2 => ![.const 1800, .shifted 6 0, .shifted 7 0, .shifted 9 0, .shifted 10 0,
      .shifted 8 0, .shifted 11 0, .const (1800 + T 2)]
  | 3 => ![.const 2700, .shifted 9 0, .shifted 10 0, .shifted 0 3600, .shifted 1 3600,
      .shifted 11 0, .shifted 4 3600, .const (2700 + T 3)]

/-- Evaluating `cs2Table5Schedule T` at parameter vector `h` recovers the first 4 rows of the
Table 5 minimal-separation template `cs2MinSepTemplate h T`. -/
@[simp, grind =]
theorem cs2Table5Schedule_eval (T : Fin 4 → ℝ) (h : Fin 12 → ℝ) (i : Fin 4) (j : Fin 8) :
    (cs2Table5Schedule T i j).eval h = cs2MinSepTemplate h T i.castSucc j := by
  rw [cs2MinSepTemplate_castSucc]
  fin_cases i <;> fin_cases j <;> simp [cs2Table5Schedule, AffineShiftEntry.eval]

/-- Periodic 4-train, 8-station (`n = 7` composite sections, `p = 12` variables) buffered shuttle
timetable schedule (Table 7, Case Study 4) for stations
`[GLQ, LNZ, CRO, FKK, PMT, LIN, HYM, EDB]` with scheduled total journey times `T : Fin 4 → ℝ` and
`60` s buffer offsets. -/
def cs4Table7Schedule (T : Fin 4 → ℝ) : AffineShiftSchedule 4 7 12
  | 0 => ![.const 0, .shifted 0 0, .shifted 1 0, .shifted 2 0, .shifted 3 0,
      .shifted 4 0, .shifted 5 0, .const (T 0)]
  | 1 => ![.const 900, .shifted 2 60, .shifted 3 60, .shifted 6 0, .shifted 7 0,
      .shifted 5 60, .shifted 8 0, .const (T 1 + 900)]
  | 2 => ![.const 1800, .shifted 6 60, .shifted 7 60, .shifted 9 0, .shifted 10 0,
      .shifted 8 60, .shifted 11 0, .const (T 2 + 1800)]
  | 3 => ![.const 2700, .shifted 9 60, .shifted 10 60, .shifted 0 3540, .shifted 1 3540,
      .shifted 11 60, .shifted 4 3540, .const (T 3 + 2700)]

/-- Total fleet gradient component for `cs4Table7Schedule` with respect to parameter `k : Fin 12`,
given composite-section sensitivities `ψ : Fin 4 → Fin 7 → ℝ`. -/
def cs4GradientExpr (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) (k : Fin 12) : ℝ :=
  ∑ i : Fin 4, realisticGradientExpr (cs4Table7Schedule T) ψ i k

private lemma varIdx?_cs2Table5Schedule (T : Fin 4 → ℝ) (i : Fin 4) (r : Fin 8) :
    (cs2Table5Schedule T i r).varIdx? = (cs4Table7Schedule T i r).varIdx? := by
  fin_cases i <;> fin_cases r <;>
    simp [cs2Table5Schedule, cs4Table7Schedule, AffineShiftEntry.varIdx?]

/-- The unbuffered Table 5 schedule `cs2Table5Schedule` and buffered Table 7 schedule
`cs4Table7Schedule` have identical active index sets $\mathcal{F}_{i,k}$ for every train and
parameter. -/
@[simp, grind =]
theorem affineIndexSet_cs2Table5Schedule (T : Fin 4 → ℝ) (i : Fin 4) (k : Fin 12) :
    affineIndexSet (cs2Table5Schedule T) i k = affineIndexSet (cs4Table7Schedule T) i k := by
  ext r; simp [affineIndexSet, varIdx?_cs2Table5Schedule]

/-- The realistic fleet gradient for the Table 5 schedule `cs2Table5Schedule` equals
`cs4GradientExpr` component-by-component for all `k : Fin 12`. -/
theorem cs2RealisticGradient_eq_cs4GradientExpr (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ)
    (k : Fin 12) :
    (∑ i : Fin 4, realisticGradientExpr (cs2Table5Schedule T) ψ i k) = cs4GradientExpr T ψ k := by
  simp only [cs4GradientExpr, realisticGradientExpr, affineIndexSet_cs2Table5Schedule]

/-- The constant-speed fleet gradient for the Table 5 schedule `cs2Table5Schedule` matches the
twelve-component symbolic gradient `cs4GradientExpr` evaluated at `(M a).psi (W a b)`. -/
theorem cs2ConstSpeedGradient_eq_cs4GradientExpr (T : Fin 4 → ℝ) (M : Fin 4 → TrainPerformance)
    (W : Fin 4 → Fin 7 → ℝ) (k : Fin 12) :
    (∑ i : Fin 4, constSpeedGradientExpr (cs2Table5Schedule T) M W i k) =
      cs4GradientExpr T (fun a b ↦ (M a).psi (W a b)) k := by
  simp only [constSpeedGradientExpr, cs4GradientExpr, realisticGradientExpr,
    affineIndexSet_cs2Table5Schedule]

private lemma realisticGradientExpr_eq_sum_ite {m n p : ℕ} (S : AffineShiftSchedule m n p)
    (ψ : Fin m → Fin n → ℝ) (i : Fin m) (k : Fin p) :
    realisticGradientExpr S ψ i k =
      (∑ j : Fin n, if (S i j.castSucc).varIdx? = some k then ψ i j else 0) -
        (∑ j : Fin n, if (S i j.succ).varIdx? = some k then ψ i j else 0) := by
  simp only [realisticGradientExpr, affineIndexSet, Finset.sum_filter, Finset.mem_filter,
    Finset.mem_univ, true_and]

private lemma cs4GradientExpr_expand (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) (k : Fin 12) :
    cs4GradientExpr T ψ k =
      ∑ i : Fin 4,
        ((∑ j : Fin 7,
            if (cs4Table7Schedule T i j.castSucc).varIdx? = some k then ψ i j else 0) -
          (∑ j : Fin 7,
            if (cs4Table7Schedule T i j.succ).varIdx? = some k then ψ i j else 0)) := by
  simp only [cs4GradientExpr, realisticGradientExpr_eq_sum_ite]

/-- Periodic shuttle gradient component `0` (`h₁`):
`ψ_{1,3}^\dag - ψ_{1,2} + ψ_{4,5}^\dag - ψ_{4,4}`. -/
theorem cs4Grad_component_0 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 0 = ψ 0 1 - ψ 0 0 + ψ 3 3 - ψ 3 2 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `1` (`h₂`):
`ψ_{1,4} - ψ_{1,3}^\dag + ψ_{4,6} - ψ_{4,5}^\dag`. -/
theorem cs4Grad_component_1 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 1 = ψ 0 2 - ψ 0 1 + ψ 3 4 - ψ 3 3 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `2` (`h₃`):
`ψ_{1,5} - ψ_{1,4} + ψ_{2,3} - ψ_{2,2}`. -/
theorem cs4Grad_component_2 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 2 = ψ 0 3 - ψ 0 2 + ψ 1 1 - ψ 1 0 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `3` (`h₄`):
`ψ_{1,6} - ψ_{1,5} + ψ_{2,4} - ψ_{2,3}`. -/
theorem cs4Grad_component_3 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 3 = ψ 0 4 - ψ 0 3 + ψ 1 2 - ψ 1 1 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `4` (`h₅`):
`ψ_{1,8} - ψ_{1,6} + ψ_{4,9}^\dag - ψ_{4,8}`. -/
theorem cs4Grad_component_4 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 4 = ψ 0 5 - ψ 0 4 + ψ 3 6 - ψ 3 5 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `5` (`h₆`):
`ψ_{1,9}^\dag - ψ_{1,8} + ψ_{2,8} - ψ_{2,6}`. -/
theorem cs4Grad_component_5 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 5 = ψ 0 6 - ψ 0 5 + ψ 1 5 - ψ 1 4 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `6` (`h₇`):
`ψ_{2,5}^\dag - ψ_{2,4} + ψ_{3,3}^\dag - ψ_{3,2}`. -/
theorem cs4Grad_component_6 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 6 = ψ 1 3 - ψ 1 2 + ψ 2 1 - ψ 2 0 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `7` (`h₈`):
`ψ_{2,6} - ψ_{2,5}^\dag + ψ_{3,4}^\dag - ψ_{3,3}^\dag`. -/
theorem cs4Grad_component_7 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 7 = ψ 1 4 - ψ 1 3 + ψ 2 2 - ψ 2 1 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `8` (`h₉`):
`ψ_{2,9} - ψ_{2,8} + ψ_{3,8} - ψ_{3,6}`. -/
theorem cs4Grad_component_8 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 8 = ψ 1 6 - ψ 1 5 + ψ 2 5 - ψ 2 4 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `9` (`h₁₀`):
`ψ_{3,5} - ψ_{3,4}^\dag + ψ_{4,3} - ψ_{4,2}`. -/
theorem cs4Grad_component_9 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 9 = ψ 2 3 - ψ 2 2 + ψ 3 1 - ψ 3 0 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `10` (`h₁₁`):
`ψ_{3,6} - ψ_{3,5} + ψ_{4,4} - ψ_{4,3}`. -/
theorem cs4Grad_component_10 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 10 = ψ 2 4 - ψ 2 3 + ψ 3 2 - ψ 3 1 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

/-- Periodic shuttle gradient component `11` (`h₁₂`):
`ψ_{3,9}^\dag - ψ_{3,8} + ψ_{4,8} - ψ_{4,6}^\dag`. -/
theorem cs4Grad_component_11 (T : Fin 4 → ℝ) (ψ : Fin 4 → Fin 7 → ℝ) :
    cs4GradientExpr T ψ 11 = ψ 2 6 - ψ 2 5 + ψ 3 5 - ψ 3 4 := by
  rw [cs4GradientExpr_expand]; simp [Fin.sum_univ_succ, cs4Table7Schedule, AffineShiftEntry.varIdx?]
  ring

end AffineShiftFleet

/-! ### Steepest Descent Cost Reduction, Finite Termination, and Non-Identical Fleet Bounds -/

section SteepestDescentAndFleet

/-- Steepest-descent line search update $\mathbf{h}_{\mathrm{new}}(r) = \mathbf{h} - r \nabla J$. -/
def steepestDescentStep {p : ℕ} (h grad : Fin p → ℝ) (r : ℝ) : Fin p → ℝ :=
  fun k ↦ h k - r * grad k

/-- Definitional expansion of `steepestDescentStep`. -/
theorem steepestDescentStep_def {p : ℕ} (h grad : Fin p → ℝ) (r : ℝ) :
    steepestDescentStep h grad r = fun k ↦ h k - r * grad k := by rfl

/-- Zero step size leaves the parameter vector unchanged. -/
@[simp, grind =] theorem steepestDescentStep_zero {p : ℕ} (h grad : Fin p → ℝ) :
    steepestDescentStep h grad 0 = h := by
  ext k; simp [steepestDescentStep]

/-- Directional derivative along steepest descent: for a cost functional `J : (Fin p → ℝ) → ℝ`
with Fréchet derivative $\sum_k \mathrm{grad}_k \, \mathrm{proj}_k$ at `h`, the line-search
objective $r \mapsto J(\mathbf{h} - r \nabla J)$ has derivative $-\sum_k \mathrm{grad}_k^2$ at
$r = 0$. -/
theorem hasDerivAt_steepestDescent_zero {p : ℕ} (J : (Fin p → ℝ) → ℝ) (h grad : Fin p → ℝ)
    (hderiv : HasFDerivAt J
      (∑ k : Fin p, grad k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k) h) :
    HasDerivAt (fun r ↦ J (steepestDescentStep h grad r)) (-∑ k : Fin p, grad k ^ 2) 0 := by
  have hpath : HasDerivAt (fun r ↦ steepestDescentStep h grad r) (-grad) 0 := by
    rw [hasDerivAt_pi]
    intro k
    have hk : HasDerivAt (fun r : ℝ ↦ h k - r * grad k) (-grad k) 0 := by
      simpa using
        (hasDerivAt_const (0 : ℝ) (h k)).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const (grad k))
    exact hk
  have hderiv0 : HasFDerivAt J
      (∑ k : Fin p, grad k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k)
      (steepestDescentStep h grad 0) := by
    simpa only [steepestDescentStep_zero] using hderiv
  have hcomp := hderiv0.comp_hasDerivAt 0 hpath
  refine hcomp.congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.neg_apply,
    smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Equivalently, starting from directional derivatives along every direction vector `dir`, the
steepest-descent directional derivative at `r = 0` equals `-∑ k, (grad k)^2`, and is strictly
negative whenever `grad ≠ 0`. -/
theorem hasDerivAt_steepestDescent_neg_sum_sq {p : ℕ} (J : (Fin p → ℝ) → ℝ) (h grad : Fin p → ℝ)
    (hdir : ∀ dir : Fin p → ℝ,
      HasDerivAt (fun r ↦ J (fun k ↦ h k + r * dir k)) (∑ k : Fin p, grad k * dir k) 0)
    (hgrad : grad ≠ 0) :
    HasDerivAt (fun r ↦ J (steepestDescentStep h grad r)) (-∑ k : Fin p, grad k ^ 2) 0 ∧
      -∑ k : Fin p, grad k ^ 2 < 0 := by
  have heq : (fun r ↦ J (steepestDescentStep h grad r)) =
      fun r ↦ J (fun k ↦ h k + r * (-grad k)) := by
    ext r; congr 1; ext k; simp [steepestDescentStep]; ring
  have h0 : HasDerivAt (fun r ↦ J (steepestDescentStep h grad r)) (-∑ k : Fin p, grad k ^ 2) 0 := by
    rw [heq]
    refine (hdir (-grad)).congr_deriv ?_
    simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hgrad
  have hk₀_pos : 0 < grad k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  have hsum_pos : 0 < ∑ k : Fin p, grad k ^ 2 :=
    lt_of_lt_of_le hk₀_pos
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (grad k)) (Finset.mem_univ k₀))
  exact ⟨h0, neg_lt_zero.mpr hsum_pos⟩

/-- Strict cost reduction for small positive step sizes: if the Fréchet derivative at `h` is
$\sum_k \mathrm{grad}_k \, \mathrm{proj}_k$ with `grad ≠ 0`, then there exists `r₀ > 0` such that
`J (steepestDescentStep h grad r) < J h` for all `r ∈ (0, r₀)`. -/
theorem exists_steepestDescent_strict_decrease {p : ℕ} (J : (Fin p → ℝ) → ℝ) (h grad : Fin p → ℝ)
    (hderiv : HasFDerivAt J
      (∑ k : Fin p, grad k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k) h)
    (hgrad : grad ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, J (steepestDescentStep h grad r) < J h := by
  have hd := hasDerivAt_steepestDescent_zero J h grad hderiv
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hgrad
  have hsum_pos : 0 < ∑ k : Fin p, grad k ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (grad k)) (Finset.mem_univ k₀))
  let D : ℝ := ∑ k : Fin p, grad k ^ 2
  have hD : 0 < D := hsum_pos
  have hbound : ∀ᶠ r in nhds (0 : ℝ),
      ‖J (steepestDescentStep h grad r) - J (steepestDescentStep h grad 0) -
          (r - 0) * (-D)‖ ≤ (D / 2) * ‖r - 0‖ := by
    simpa [smul_eq_mul, mul_comm] using hd.isLittleO.bound (half_pos hD)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hbound
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  have hmem : r ∈ Metric.ball (0 : ℝ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hb := hr₀ hmem
  rw [steepestDescentStep_zero, sub_zero, Real.norm_of_nonneg hr.1.le, Real.norm_eq_abs,
    abs_le] at hb
  nlinarith [hr.1]

/-- Algorithm finite termination bound: along any sequence of iterates `iter : ℕ → Fin p → ℝ`
bounded below by `B` where each active descent step reduces `J` by more than `ε > 0`, the number
of consecutive decreasing steps is bounded by `⌊(J (iter 0) - B) / ε⌋₊`. -/
theorem steepestDescent_termination_bound {p : ℕ} (J : (Fin p → ℝ) → ℝ) (iter : ℕ → Fin p → ℝ)
    {B ε : ℝ} (hε : 0 < ε) (hbound : ∀ m : ℕ, B ≤ J (iter m))
    (N : ℕ) (hdec : ∀ m < N, ε < J (iter m) - J (iter (m + 1))) :
    N ≤ Nat.floor ((J (iter 0) - B) / ε) := by
  have htel : ∀ k ≤ N, (k : ℝ) * ε ≤ J (iter 0) - J (iter k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      have hstep := (hdec k hk).le
      push_cast; linarith
  have hN := (htel N le_rfl).trans (sub_le_sub_left (hbound N) (J (iter 0)))
  exact Nat.le_floor ((le_div_iff₀ hε).mpr hN)

private lemma altTrain_resistance_eq (v : ℝ) :
    altTrain.resistance v = 7 / 100 + 0 * v + 5 / 100000 * v ^ 2 := by rfl

private lemma class385Train_resistance_eq (v : ℝ) :
    class385Train.resistance v = 12 / 100 + 1 / 10000 * v + 4 / 100000 * v ^ 2 := by rfl

private lemma altTrain_tractionBound_eq (v : ℝ) :
    altTrain.tractionBound v = powerLimitedBound 1 7 v := by rfl

/-- Static mechanical resistance comparison for the two rolling-stock models: `altTrain` has
strictly lower static resistance at rest than `class385Train` (`0.07 < 0.12`). -/
theorem altTrain_resistance_zero_lt_class385Train :
    altTrain.resistance 0 < class385Train.resistance 0 := by
  rw [altTrain_resistance_eq, class385Train_resistance_eq]; norm_num

/-- Quadratic resistance comparison: `altTrain` has a larger quadratic coefficient `r₂` than
`class385Train`, giving `altTrain.vSup ∈ (43.04, 43.05)`. -/
theorem altTrain_vSup_bounds :
    4304 / 100 < altTrain.vSup ∧ altTrain.vSup < 4305 / 100 := by
  refine ⟨(altTrain.lt_vSup_iff (by norm_num)).mpr ?_,
    (altTrain.vSup_lt_iff (by norm_num)).mpr ?_⟩ <;>
    (rw [altTrain_resistance_eq, altTrain_tractionBound_eq, powerLimitedBound_of_pos (by norm_num)]
     norm_num)

/-- Speed-limit decoupling: despite lower static resistance at rest, the higher quadratic
coefficient `r₂` in `altTrain` yields a strictly lower limiting speed `V_{\sup}` than
`class385Train`. -/
theorem altTrain_vSup_lt_class385Train : altTrain.vSup < class385Train.vSup := by
  linarith [altTrain_vSup_bounds.2, class385Train_vSup_bounds.1]

end SteepestDescentAndFleet

end Papers.arxiv_2104_00135
