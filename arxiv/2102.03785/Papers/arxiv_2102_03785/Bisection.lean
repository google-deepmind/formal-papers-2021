module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Mochaourab, Sugandh Sinha, Stanley
   Greenstein, Panagiotis Papapetrou, "Robust Explanations for Private Support Vector Machines",
   arXiv:2102.03785 (v2), https://arxiv.org/abs/2102.03785. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03785.Counterfactual
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prototype-Guided Bisection Method for Robust Counterfactual Explanations

This module formalizes the second half of Section 3.1 (repaired Eq. (18)–(19) and Algorithm 1) of
Rami Mochaourab, Sugandh Sinha, Stanley Greenstein, and Panagiotis Papapetrou, *"Robust
Explanations for Private Support Vector Machines"* (`arXiv:2102.03785v2`), together with concrete 2D
intended-domain non-vacuity witnesses:

1. **Boundary Root Qualification and Prototype Confidence (Section 3.1, Repaired Eq. (18)–(19))**:
   - Any root $g(\boldsymbol{x}) = 0$ of the sharp repaired `robustConstraintFun`
     (`IsRobustBoundaryRoot`, repaired Eq. (18)) qualifies as a robust counterfactual explanation
     satisfying both the repaired deterministic constraint (16b) with equality and the probabilistic
     constraint (15b) (`isRobustProbFeasible_of_isRoot`).
   - Positivity $g(\boldsymbol{x}') > 0$ at the instance $\boldsymbol{x}'$ to be explained
     (`robustConstraintFun_pos_of_sameClass`, `paper.tex:284`).
   - The sharp repaired class-prototype confidence condition
     $|f_\phi(\boldsymbol{z}_y, \tilde{\boldsymbol{w}})| \ge -\lambda \ln(2(1-p))
     \|\phi(\boldsymbol{z}_y)\|$ (`IsConfidentPrototype`, `IsStrictConfidentPrototype`,
     repaired `\label{eq:rob_proto}`, Eq. (19)) and its equivalence for opposite-class prototypes
     $\boldsymbol{z}_{-y'}$ to $g(\boldsymbol{z}_{-y'}) \le 0$ and $g(\boldsymbol{z}_{-y'}) < 0$
     (`robustConstraintFun_nonpos_iff_isConfidentPrototype`,
     `robustConstraintFun_neg_iff_isStrictConfidentPrototype`).
2. **Algorithm 1: Bisection Method for Finding an Explanation (`\label{alg:bisection}`)**:
   - The bisection state initialization `bisectionInit x' zOpp = (x', zOpp)` (`x^{lb} = x'`,
     `x^{ub} = z_{-y'}`), midpoint operator `bisectionPairMidpoint`, single-step update
     `bisectionStep`, $k$-step iteration `bisectionIter`, and $k$-step output explanation
     `bisectionMidpoint` (`\label{alg:bisection}`, `paper.tex:293-309`).
   - **Sign-bracketing invariant (`bisectionIter_sign_invariant`)**: if $g(\boldsymbol{x}') \ge 0$
     and $g(\boldsymbol{z}_{-y'}) < 0$, then $g(\boldsymbol{x}^{\mathrm{lb}}_k) \ge 0$ and
     $g(\boldsymbol{x}^{\mathrm{ub}}_k) < 0$ for all $k \in \mathbb{N}$; consequently every upper
     bound $\boldsymbol{x}^{\mathrm{ub}}_k$ is a valid robust counterfactual explanation
     (`isRobustProbFeasible_bisectionIter_ub`).
   - **Line-segment containment (`bisectionIter_mem_segment`, `bisectionMidpoint_mem_segment`)**:
     at every iteration $k$, the lower bound, upper bound, and midpoint explanation lie on the line
     segment between $\boldsymbol{x}'$ and the prototype $\boldsymbol{z}_{-y'}$ (Caption of
     Figure 5, `paper.tex:387`).
   - **Linear convergence and distance halving (`bisectionStep_norm_sub`, `bisectionIter_norm_sub`,
     `exists_bisectionIter_norm_sub_le`, `paper.tex:291, 299`)**: the distance
     $\|\boldsymbol{x}^{\mathrm{ub}}_k - \boldsymbol{x}^{\mathrm{lb}}_k\| = 2^{-k}
     \|\boldsymbol{z}_{-y'} - \boldsymbol{x}'\|$ is halved at each iteration and falls below any
     threshold $\epsilon > 0$ in finitely many steps.
   - **Continuous root existence and midpoint error bound (`continuous_robustConstraintFun`,
     `exists_root_near_bisectionMidpoint`)**: when $\phi$ is continuous, `robustConstraintFun` is
     continuous and every bracket $[\boldsymbol{x}^{\mathrm{lb}}_k, \boldsymbol{x}^{\mathrm{ub}}_k]$
     on the segment contains a root $\boldsymbol{x}^*$ of $g(\boldsymbol{x}^*) = 0$ within distance
     $2^{-(k+1)}\|\boldsymbol{z}_{-y'} - \boldsymbol{x}'\|$ of the Algorithm 1 output
     `bisectionMidpoint`.
3. **Intended-Domain Non-Vacuity Witnesses (`EuclideanSpace ℝ (Fin 2)`)**:
   - Concrete 2D private SVM instance and opposite-class prototype jointly inhabiting the
     hypotheses of repaired Proposition 1, the SOCP reformulation (Eq. (17)), the prototype
     confidence condition (Eq. (19)), and Algorithm 1 bisection convergence.

## Main declarations

- `Papers.«arxiv-2102.03785».IsRobustBoundaryRoot`
- `Papers.«arxiv-2102.03785».isRobustProbFeasible_of_isRoot`
- `Papers.«arxiv-2102.03785».robustConstraintFun_pos_of_sameClass`
- `Papers.«arxiv-2102.03785».IsConfidentPrototype`
- `Papers.«arxiv-2102.03785».IsStrictConfidentPrototype`
- `Papers.«arxiv-2102.03785».robustConstraintFun_nonpos_iff_isConfidentPrototype`
- `Papers.«arxiv-2102.03785».robustConstraintFun_neg_iff_isStrictConfidentPrototype`
- `Papers.«arxiv-2102.03785».bisectionInit`
- `Papers.«arxiv-2102.03785».bisectionPairMidpoint`
- `Papers.«arxiv-2102.03785».bisectionStep`
- `Papers.«arxiv-2102.03785».bisectionIter`
- `Papers.«arxiv-2102.03785».bisectionMidpoint`
- `Papers.«arxiv-2102.03785».bisectionIter_sign_invariant`
- `Papers.«arxiv-2102.03785».isRobustProbFeasible_bisectionIter_ub`
- `Papers.«arxiv-2102.03785».bisectionIter_mem_segment`
- `Papers.«arxiv-2102.03785».bisectionMidpoint_mem_segment`
- `Papers.«arxiv-2102.03785».bisectionStep_norm_sub`
- `Papers.«arxiv-2102.03785».bisectionIter_norm_sub`
- `Papers.«arxiv-2102.03785».exists_bisectionIter_norm_sub_le`
- `Papers.«arxiv-2102.03785».continuous_robustConstraintFun`
- `Papers.«arxiv-2102.03785».exists_root_near_bisectionMidpoint`
- `Papers.«arxiv-2102.03785».witness_robust_explanation_fin_two`

## Source correspondence

- Eq. (18) (`paper.tex:280-285`): `IsRobustBoundaryRoot`,
  `mem_robustDeterministicFeasibleSet_of_isRoot`, `isRobustProbFeasible_of_isRoot`,
  `robustConstraintFun_pos_of_sameClass`, `continuous_robustConstraintFun`
- `\label{eq:rob_proto}` Eq. (19) (`paper.tex:286-290`): `IsConfidentPrototype`,
  `IsStrictConfidentPrototype`, `robustConstraintFun_nonpos_iff_isConfidentPrototype`,
  `robustConstraintFun_neg_iff_isStrictConfidentPrototype`
- Algorithm 1 `\label{alg:bisection}` (`paper.tex:291-309, 387`, Figure 5): `bisectionInit`,
  `bisectionPairMidpoint`, `bisectionStep`, `bisectionIter`, `bisectionMidpoint`,
  `bisectionIter_sign_invariant`, `isRobustProbFeasible_bisectionIter_ub`,
  `bisectionIter_mem_segment`, `bisectionMidpoint_mem_segment`, `bisectionStep_norm_sub`,
  `bisectionIter_norm_sub`, `exists_bisectionIter_norm_sub_le`,
  `exists_root_near_bisectionMidpoint`

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2102.03785/Counterexamples.lean`:
Eqs. (18)–(19) inherit the spurious $\sqrt{2}$ from Proposition 1 (`paper.tex:261`); this module
uses the sharp repaired deterministic constraint `robustConstraintFun` and prototype condition
`IsConfidentPrototype` without the spurious $\sqrt{2}$.
-/

public section

namespace Papers.arxiv_2102_03785

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Boundary Roots and Prototype Confidence (Repaired Eq. (18)–(19)) -/

/-- A point $\boldsymbol{x} \in \mathbb{R}^L$ is a root of the sharp repaired robust constraint
boundary function $g(\boldsymbol{x}) = 0$ (repaired Eq. (18), `paper.tex:281-284`). -/
def IsRobustBoundaryRoot {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) : Prop :=
  robustConstraintFun φ wTilde lam y' p x = 0

/-- Definitional expansion of `IsRobustBoundaryRoot`. -/
theorem isRobustBoundaryRoot_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    IsRobustBoundaryRoot φ wTilde lam y' p x ↔
      robustConstraintFun φ wTilde lam y' p x = 0 := by
  rw [IsRobustBoundaryRoot]

/-- Every root of $g(\boldsymbol{x}) = 0$ satisfies the repaired deterministic robust constraint
with equality (`paper.tex:283-284`). -/
theorem mem_robustDeterministicFeasibleSet_of_isRoot {L F : ℕ}
    {φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F)}
    {wTilde : EuclideanSpace ℝ (Fin F)} {lam y' p : ℝ}
    {x : EuclideanSpace ℝ (Fin L)}
    (hroot : IsRobustBoundaryRoot φ wTilde lam y' p x) :
    x ∈ robustDeterministicFeasibleSet φ wTilde lam y' p := by
  rw [mem_robustDeterministicFeasibleSet_iff, (isRobustBoundaryRoot_def ..).mp hroot]

/-- Every root of $g(\boldsymbol{x}) = 0$ qualifies as a robust counterfactual explanation
satisfying the probabilistic constraint $\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge
p$ (`paper.tex:283-284`). -/
theorem isRobustProbFeasible_of_isRoot {L F : ℕ}
    {φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F)}
    {wTilde : EuclideanSpace ℝ (Fin F)} {lam y' p : ℝ}
    (hy' : IsBinaryLabel y') (hlam : 0 ≤ lam)
    (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    {x : EuclideanSpace ℝ (Fin L)}
    (hroot : IsRobustBoundaryRoot φ wTilde lam y' p x) :
    IsRobustProbFeasible φ wTilde lam y' p x :=
  (isRobustProbFeasible_iff_robustConstraintFun_nonpos φ wTilde hy' hlam hp_low hp_high x).mpr
    ((mem_robustDeterministicFeasibleSet_iff ..).mp
      (mem_robustDeterministicFeasibleSet_of_isRoot hroot))

/-- For the given data instance $\boldsymbol{x}'$ with positive margin $y' f_\phi(\boldsymbol{x}',
\tilde{\boldsymbol{w}}) > 0$, noise scale $\lambda \ge 0$, and confidence level $p \in [1/2, 1)$,
the boundary function $g(\boldsymbol{x}')$ is strictly positive (`paper.tex:284`). -/
theorem robustConstraintFun_pos_of_sameClass {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hlam : 0 ≤ lam) (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    {x' : EuclideanSpace ℝ (Fin L)} (hmargin : 0 < y' * svmScore φ x' wTilde) :
    0 < robustConstraintFun φ wTilde lam y' p x' := by
  rw [robustConstraintFun_apply]
  rw [svmScore_apply] at hmargin
  have hlog_nonpos : Real.log (2 * (1 - p)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hsecond_nonpos : lam * Real.log (2 * (1 - p)) * ‖φ x'‖ ≤ 0 := by
    have : 0 ≤ lam * ‖φ x'‖ := by positivity
    nlinarith
  linarith

/-- The sharp repaired prototype confidence condition
$|f_\phi(\boldsymbol{z}_y, \tilde{\boldsymbol{w}})| \ge -\lambda \ln(2(1-p))
\|\phi(\boldsymbol{z}_y)\|$ (repaired `\label{eq:rob_proto}`, Eq. (19), `paper.tex:287-289`). -/
def IsConfidentPrototype {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam p : ℝ)
    (z : EuclideanSpace ℝ (Fin L)) : Prop :=
  -lam * Real.log (2 * (1 - p)) * ‖φ z‖ ≤ |svmScore φ z wTilde|

/-- Definitional expansion of `IsConfidentPrototype`. -/
theorem isConfidentPrototype_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam p : ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    IsConfidentPrototype φ wTilde lam p z ↔
      -lam * Real.log (2 * (1 - p)) * ‖φ z‖ ≤ |svmScore φ z wTilde| := by
  rw [IsConfidentPrototype]

/-- Strict repaired prototype confidence condition
$|f_\phi(\boldsymbol{z}_y, \tilde{\boldsymbol{w}})| > -\lambda \ln(2(1-p))
\|\phi(\boldsymbol{z}_y)\|$ ensuring $g(\boldsymbol{z}_{-y'}) < 0$ for bisection initialization
(`paper.tex:284-289`). -/
def IsStrictConfidentPrototype {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam p : ℝ)
    (z : EuclideanSpace ℝ (Fin L)) : Prop :=
  -lam * Real.log (2 * (1 - p)) * ‖φ z‖ < |svmScore φ z wTilde|

/-- Definitional expansion of `IsStrictConfidentPrototype`. -/
theorem isStrictConfidentPrototype_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam p : ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    IsStrictConfidentPrototype φ wTilde lam p z ↔
      -lam * Real.log (2 * (1 - p)) * ‖φ z‖ < |svmScore φ z wTilde| := by
  rw [IsStrictConfidentPrototype]

/-- For a prototype $\boldsymbol{z}_{-y'}$ of the opposite class (so $y' \in \{-1, 1\}$ and
$y' f_\phi(\boldsymbol{z}_{-y'}, \tilde{\boldsymbol{w}}) \le 0$), the repaired prototype confidence
condition `\label{eq:rob_proto}` (Eq. (19)) is equivalent to $g(\boldsymbol{z}_{-y'}) \le 0$. -/
theorem robustConstraintFun_nonpos_iff_isConfidentPrototype {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hy' : IsBinaryLabel y')
    {zOpp : EuclideanSpace ℝ (Fin L)} (hopp : y' * svmScore φ zOpp wTilde ≤ 0) :
    robustConstraintFun φ wTilde lam y' p zOpp ≤ 0 ↔
      IsConfidentPrototype φ wTilde lam p zOpp := by
  rw [robustConstraintFun_apply, isConfidentPrototype_def, ← svmScore_apply]
  have habs : |svmScore φ zOpp wTilde| = -(y' * svmScore φ zOpp wTilde) := by
    rw [← one_mul |svmScore φ zOpp wTilde|, ← hy'.abs_eq_one, ← abs_mul,
      abs_of_nonpos hopp]
  rw [habs]
  constructor <;> intro h <;> linarith

/-- For a prototype $\boldsymbol{z}_{-y'}$ of the opposite class ($y' \in \{-1, 1\}$ and
$y' f_\phi(\boldsymbol{z}_{-y'}, \tilde{\boldsymbol{w}}) \le 0$), the strict repaired prototype
confidence condition is equivalent to $g(\boldsymbol{z}_{-y'}) < 0$ (`paper.tex:284-289`). -/
theorem robustConstraintFun_neg_iff_isStrictConfidentPrototype {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hy' : IsBinaryLabel y')
    {zOpp : EuclideanSpace ℝ (Fin L)} (hopp : y' * svmScore φ zOpp wTilde ≤ 0) :
    robustConstraintFun φ wTilde lam y' p zOpp < 0 ↔
      IsStrictConfidentPrototype φ wTilde lam p zOpp := by
  rw [robustConstraintFun_apply, isStrictConfidentPrototype_def, ← svmScore_apply]
  have habs : |svmScore φ zOpp wTilde| = -(y' * svmScore φ zOpp wTilde) := by
    rw [← one_mul |svmScore φ zOpp wTilde|, ← hy'.abs_eq_one, ← abs_mul,
      abs_of_nonpos hopp]
  rw [habs]
  constructor <;> intro h <;> linarith

/-! ### Algorithm 1: Bisection Method for Finding an Explanation -/

/-- Initial lower and upper bounds $(\boldsymbol{x}^{\mathrm{lb}}_0,
\boldsymbol{x}^{\mathrm{ub}}_0) = (\boldsymbol{x}', \boldsymbol{z}_{-y'})$ of Algorithm 1
(`\label{alg:bisection}`, Line 2, `paper.tex:298`). -/
def bisectionInit {L : ℕ} (x' zOpp : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L) :=
  (x', zOpp)

/-- Definitional expansion of `bisectionInit x' zOpp`. -/
@[simp, grind =]
theorem bisectionInit_def {L : ℕ} (x' zOpp : EuclideanSpace ℝ (Fin L)) :
    bisectionInit x' zOpp = (x', zOpp) := by
  rw [bisectionInit]

/-- The midpoint $\boldsymbol{x} \leftarrow (\boldsymbol{x}^{\mathrm{ub}} +
\boldsymbol{x}^{\mathrm{lb}}) / 2$ of a bisection pair `st = (x_lb, x_ub)`
(`\label{alg:bisection}`, Line 4, `paper.tex:300`). -/
noncomputable def bisectionPairMidpoint {L : ℕ}
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) :=
  (2⁻¹ : ℝ) • (st.2 + st.1)

/-- Definitional expansion of `bisectionPairMidpoint st`. -/
theorem bisectionPairMidpoint_def {L : ℕ}
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    bisectionPairMidpoint st = (2⁻¹ : ℝ) • (st.2 + st.1) := by
  rw [bisectionPairMidpoint]

/-- One iteration step of Algorithm 1 (`\label{alg:bisection}`, Lines 4–6, `paper.tex:300-305`):
compute the midpoint $\boldsymbol{x} = (\boldsymbol{x}^{\mathrm{ub}} +
\boldsymbol{x}^{\mathrm{lb}}) / 2$; if $g(\boldsymbol{x}) < 0$, update
$\boldsymbol{x}^{\mathrm{ub}} \leftarrow \boldsymbol{x}$, else update
$\boldsymbol{x}^{\mathrm{lb}} \leftarrow \boldsymbol{x}$. -/
noncomputable def bisectionStep {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L) :=
  let x := bisectionPairMidpoint st
  if g x < 0 then (st.1, x) else (x, st.2)

/-- Definitional expansion of `bisectionStep g st`. -/
theorem bisectionStep_def {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    bisectionStep g st =
      if g (bisectionPairMidpoint st) < 0 then
        (st.1, bisectionPairMidpoint st)
      else
        (bisectionPairMidpoint st, st.2) := by
  rw [bisectionStep]

/-- The $k$-th bisection pair $(\boldsymbol{x}^{\mathrm{lb}}_k, \boldsymbol{x}^{\mathrm{ub}}_k)$ of
Algorithm 1 (`\label{alg:bisection}`, `paper.tex:297-306`). -/
noncomputable def bisectionIter {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) :
    ℕ → EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)
  | 0 => bisectionInit x' zOpp
  | k + 1 => bisectionStep g (bisectionIter g x' zOpp k)

/-- Base case $k = 0$ of `bisectionIter`. -/
@[simp, grind =]
theorem bisectionIter_zero {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) :
    bisectionIter g x' zOpp 0 = (x', zOpp) := by
  rw [bisectionIter, bisectionInit_def]

/-- Successor step of `bisectionIter`. -/
@[simp, grind =]
theorem bisectionIter_succ {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    bisectionIter g x' zOpp (k + 1) =
      bisectionStep g (bisectionIter g x' zOpp k) := by
  rw [bisectionIter]

/-- The midpoint explanation $\boldsymbol{x}^{\mathrm{ro-ex}}_k =
(\boldsymbol{x}^{\mathrm{ub}}_k + \boldsymbol{x}^{\mathrm{lb}}_k) / 2$ produced at iteration $k$ of
Algorithm 1 (`\label{alg:bisection}`, Lines 4 and 7, `paper.tex:300, 307`). -/
noncomputable def bisectionMidpoint {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    EuclideanSpace ℝ (Fin L) :=
  bisectionPairMidpoint (bisectionIter g x' zOpp k)

/-- Definitional expansion of `bisectionMidpoint g x' zOpp k`. -/
theorem bisectionMidpoint_def {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    bisectionMidpoint g x' zOpp k =
      bisectionPairMidpoint (bisectionIter g x' zOpp k) := by
  rw [bisectionMidpoint]

/-- **Algorithm 1 Sign-Bracketing Invariant (`\label{alg:bisection}`, `paper.tex:284-291`)**: if
initially $g(\boldsymbol{x}') \ge 0$ and $g(\boldsymbol{z}_{-y'}) < 0$, then at every iteration
$k \in \mathbb{N}$ of Algorithm 1, $g(\boldsymbol{x}^{\mathrm{lb}}_k) \ge 0$ and
$g(\boldsymbol{x}^{\mathrm{ub}}_k) < 0$. -/
theorem bisectionIter_sign_invariant {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    {x' zOpp : EuclideanSpace ℝ (Fin L)}
    (hx' : 0 ≤ g x') (hz : g zOpp < 0) (k : ℕ) :
    0 ≤ g (bisectionIter g x' zOpp k).1 ∧ g (bisectionIter g x' zOpp k).2 < 0 := by
  induction k with
  | zero =>
    rw [bisectionIter_zero]
    exact ⟨hx', hz⟩
  | succ k ih =>
    rw [bisectionIter_succ, bisectionStep_def]
    split_ifs with hmid
    · exact ⟨ih.1, hmid⟩
    · exact ⟨not_lt.mp hmid, ih.2⟩

/-- At every iteration $k \in \mathbb{N}$ of Algorithm 1 (with $g = \mathrm{robustConstraintFun}$
and $g(\boldsymbol{x}') \ge 0 > g(\boldsymbol{z}_{-y'})$), the upper bound
$\boldsymbol{x}^{\mathrm{ub}}_k$ satisfies the probabilistic robust counterfactual constraint
$\Pr[y' f_\phi(\boldsymbol{x}^{\mathrm{ub}}_k, \boldsymbol{\xi}) \le 0] \ge p$. -/
theorem isRobustProbFeasible_bisectionIter_ub {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hy' : IsBinaryLabel y') (hlam : 0 ≤ lam)
    (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    {x' zOpp : EuclideanSpace ℝ (Fin L)}
    (hx' : 0 ≤ robustConstraintFun φ wTilde lam y' p x')
    (hz : robustConstraintFun φ wTilde lam y' p zOpp < 0) (k : ℕ) :
    IsRobustProbFeasible φ wTilde lam y' p
      (bisectionIter (robustConstraintFun φ wTilde lam y' p) x' zOpp k).2 := by
  rw [isRobustProbFeasible_iff_robustConstraintFun_nonpos φ wTilde hy' hlam hp_low hp_high]
  exact (bisectionIter_sign_invariant
    (robustConstraintFun φ wTilde lam y' p) hx' hz k).2.le

/-- The midpoint of any pair of points in a convex set lies in that convex set. -/
private lemma bisectionPairMidpoint_mem_of_convex {L : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin L))} (hS : Convex ℝ S)
    {st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)}
    (h1 : st.1 ∈ S) (h2 : st.2 ∈ S) :
    bisectionPairMidpoint st ∈ S := by
  rw [bisectionPairMidpoint_def, smul_add]
  exact hS h2 h1 (by norm_num) (by norm_num) (by norm_num)

/-- **Algorithm 1 Line-Segment Invariant (Caption of Figure 5, `paper.tex:387`)**: at every
iteration $k \in \mathbb{N}$, both bounds $\boldsymbol{x}^{\mathrm{lb}}_k$ and
$\boldsymbol{x}^{\mathrm{ub}}_k$ lie on the closed line segment `segment ℝ x' zOpp` between the
instance $\boldsymbol{x}'$ and the prototype $\boldsymbol{z}_{-y'}$. -/
theorem bisectionIter_mem_segment {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    (bisectionIter g x' zOpp k).1 ∈ segment ℝ x' zOpp ∧
      (bisectionIter g x' zOpp k).2 ∈ segment ℝ x' zOpp := by
  induction k with
  | zero =>
    rw [bisectionIter_zero]
    exact ⟨left_mem_segment ℝ x' zOpp, right_mem_segment ℝ x' zOpp⟩
  | succ k ih =>
    rw [bisectionIter_succ, bisectionStep_def]
    have hmid : bisectionPairMidpoint (bisectionIter g x' zOpp k) ∈ segment ℝ x' zOpp :=
      bisectionPairMidpoint_mem_of_convex (convex_segment x' zOpp) ih.1 ih.2
    split_ifs
    · exact ⟨ih.1, hmid⟩
    · exact ⟨hmid, ih.2⟩

/-- **Robust Explanations Lie Between the Instance and the Prototype (Caption of Figure 5,
`paper.tex:387`)**: at every iteration $k \in \mathbb{N}$ of Algorithm 1, the output explanation
`bisectionMidpoint g x' zOpp k` lies on `segment ℝ x' zOpp`. -/
theorem bisectionMidpoint_mem_segment {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    bisectionMidpoint g x' zOpp k ∈ segment ℝ x' zOpp := by
  have h := bisectionIter_mem_segment g x' zOpp k
  rw [bisectionMidpoint_def]
  exact bisectionPairMidpoint_mem_of_convex (convex_segment x' zOpp) h.1 h.2

/-- Algebraic identity for the difference between the midpoint and the lower bound. -/
private lemma bisectionPairMidpoint_sub_fst {L : ℕ}
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    bisectionPairMidpoint st - st.1 = (2⁻¹ : ℝ) • (st.2 - st.1) := by
  rw [bisectionPairMidpoint_def]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Algebraic identity for the difference between the upper bound and the midpoint. -/
private lemma snd_sub_bisectionPairMidpoint {L : ℕ}
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    st.2 - bisectionPairMidpoint st = (2⁻¹ : ℝ) • (st.2 - st.1) := by
  rw [bisectionPairMidpoint_def]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- **Distance Halving in One Iteration of Algorithm 1 (`paper.tex:291`)**: each step of
Algorithm 1 halves the Euclidean distance between the upper and lower bounds:
$\|\boldsymbol{x}^{\mathrm{ub}}_{k+1} - \boldsymbol{x}^{\mathrm{lb}}_{k+1}\| =
\frac{1}{2}\|\boldsymbol{x}^{\mathrm{ub}}_k - \boldsymbol{x}^{\mathrm{lb}}_k\|$. -/
theorem bisectionStep_norm_sub {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (st : EuclideanSpace ℝ (Fin L) × EuclideanSpace ℝ (Fin L)) :
    ‖(bisectionStep g st).2 - (bisectionStep g st).1‖ = ‖st.2 - st.1‖ / 2 := by
  rw [bisectionStep_def]
  split_ifs
  · dsimp only
    rw [bisectionPairMidpoint_sub_fst, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), inv_mul_eq_div]
  · dsimp only
    rw [snd_sub_bisectionPairMidpoint, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), inv_mul_eq_div]

/-- **Linear Convergence of Algorithm 1 (`\label{alg:bisection}`, `paper.tex:291`)**: after $k$
iterations of Algorithm 1, the Euclidean distance between the upper and lower bounds is exactly
$\|\boldsymbol{x}^{\mathrm{ub}}_k - \boldsymbol{x}^{\mathrm{lb}}_k\| =
2^{-k}\|\boldsymbol{z}_{-y'} - \boldsymbol{x}'\|$. -/
theorem bisectionIter_norm_sub {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    ‖(bisectionIter g x' zOpp k).2 - (bisectionIter g x' zOpp k).1‖ =
      ‖zOpp - x'‖ / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bisectionIter_succ, bisectionStep_norm_sub, ih, div_div, pow_succ]

/-- Distance from the $k$-th midpoint output `bisectionMidpoint` to the $k$-th lower bound. -/
theorem bisectionMidpoint_norm_sub_lb {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    ‖bisectionMidpoint g x' zOpp k - (bisectionIter g x' zOpp k).1‖ =
      ‖zOpp - x'‖ / (2 : ℝ) ^ (k + 1) := by
  rw [bisectionMidpoint_def, bisectionPairMidpoint_sub_fst, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), inv_mul_eq_div,
    bisectionIter_norm_sub, div_div, pow_succ]

/-- Distance from the $k$-th upper bound to the $k$-th midpoint output `bisectionMidpoint`. -/
theorem bisectionMidpoint_norm_sub_ub {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) (k : ℕ) :
    ‖(bisectionIter g x' zOpp k).2 - bisectionMidpoint g x' zOpp k‖ =
      ‖zOpp - x'‖ / (2 : ℝ) ^ (k + 1) := by
  rw [bisectionMidpoint_def, snd_sub_bisectionPairMidpoint, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), inv_mul_eq_div,
    bisectionIter_norm_sub, div_div, pow_succ]

/-- **Finite-Step Termination of Algorithm 1 (`\label{alg:bisection}`, Line 3, `paper.tex:299`)**:
for any threshold $\epsilon > 0$, there exists an iteration count $K \in \mathbb{N}$ such that for
all $k \ge K$, the bound width satisfies
$\|\boldsymbol{x}^{\mathrm{ub}}_k - \boldsymbol{x}^{\mathrm{lb}}_k\| \le \epsilon$. -/
theorem exists_bisectionIter_norm_sub_le {L : ℕ}
    (g : EuclideanSpace ℝ (Fin L) → ℝ)
    (x' zOpp : EuclideanSpace ℝ (Fin L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K,
      ‖(bisectionIter g x' zOpp k).2 - (bisectionIter g x' zOpp k).1‖ ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (‖zOpp - x'‖ / ε)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [bisectionIter_norm_sub]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hpow_pos]
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self
  have hK_le_k : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hdiv_lt : ‖zOpp - x'‖ / ε < (2 : ℝ) ^ k :=
    (hK.trans_le hK_le_k).trans hk_lt_pow
  have hmul := (div_lt_iff₀ hε).mp hdiv_lt
  linarith

/-- Any point $\boldsymbol{x}$ in `segment ℝ a b` lies within distance $\|b - a\| / 2$ of the
midpoint `(2⁻¹ : ℝ) • (b + a)`. -/
private lemma norm_sub_midpoint_le_of_mem_segment {L : ℕ}
    {a b x : EuclideanSpace ℝ (Fin L)} (hx : x ∈ segment ℝ a b) :
    ‖x - (2⁻¹ : ℝ) • (b + a)‖ ≤ ‖b - a‖ / 2 := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hdiff : ((1 - t) • a + t • b) - (2⁻¹ : ℝ) • (b + a) = (t - 2⁻¹) • (b - a) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have habs : |t - 2⁻¹| ≤ 2⁻¹ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc
    |t - 2⁻¹| * ‖b - a‖ ≤ 2⁻¹ * ‖b - a‖ :=
      mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ‖b - a‖ / 2 := by ring

/-- **Continuity of the Robust Constraint Function (Eq. (18), `paper.tex:274`)**: whenever the
feature map $\phi : \mathbb{R}^L \to \mathbb{R}^F$ is continuous, the robust constraint function
$g(\boldsymbol{x}) = y' \langle \phi(\boldsymbol{x}), \tilde{\boldsymbol{w}} \rangle -
\lambda \ln(2(1-p)) \|\phi(\boldsymbol{x})\|_2$ is continuous on $\mathbb{R}^L$. -/
theorem continuous_robustConstraintFun {L F : ℕ}
    {φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F)} (hφ : Continuous φ)
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ) :
    Continuous (robustConstraintFun φ wTilde lam y' p) := by
  have hfun : robustConstraintFun φ wTilde lam y' p = fun x ↦
      y' * ⟪φ x, wTilde⟫ - lam * Real.log (2 * (1 - p)) * ‖φ x‖ := by
    funext x
    exact robustConstraintFun_apply φ wTilde lam y' p x
  rw [hfun]
  fun_prop

/-- **Continuous Root Approximation by Algorithm 1 (`\label{alg:bisection}`, `paper.tex:283-292`)**:
for any continuous boundary function $g : \mathbb{R}^L \to \mathbb{R}$ with $g(\boldsymbol{x}') \ge
0$ and $g(\boldsymbol{z}_{-y'}) < 0$, at every iteration $k \in \mathbb{N}$ of Algorithm 1 there
exists a root $\boldsymbol{x}^* \in \mathrm{segment}(\boldsymbol{x}^{\mathrm{lb}}_k,
\boldsymbol{x}^{\mathrm{ub}}_k) \subseteq \mathrm{segment}(\boldsymbol{x}',
\boldsymbol{z}_{-y'})$ such that $g(\boldsymbol{x}^*) = 0$ and
$\|\boldsymbol{x}^* - \boldsymbol{x}^{\mathrm{ro-ex}}_k\| \le
2^{-(k+1)}\|\boldsymbol{z}_{-y'} - \boldsymbol{x}'\|$. -/
theorem exists_root_near_bisectionMidpoint {L : ℕ}
    {g : EuclideanSpace ℝ (Fin L) → ℝ} (hg : Continuous g)
    {x' zOpp : EuclideanSpace ℝ (Fin L)}
    (hx' : 0 ≤ g x') (hz : g zOpp < 0) (k : ℕ) :
    ∃ xRoot ∈ segment ℝ (bisectionIter g x' zOpp k).1 (bisectionIter g x' zOpp k).2,
      xRoot ∈ segment ℝ x' zOpp ∧
      g xRoot = 0 ∧
      ‖xRoot - bisectionMidpoint g x' zOpp k‖ ≤ ‖zOpp - x'‖ / (2 : ℝ) ^ (k + 1) := by
  set a := (bisectionIter g x' zOpp k).1
  set b := (bisectionIter g x' zOpp k).2
  have hsign := bisectionIter_sign_invariant g hx' hz k
  have hseg := bisectionIter_mem_segment g x' zOpp k
  let γ : ℝ → EuclideanSpace ℝ (Fin L) := fun t ↦ (1 - t) • a + t • b
  have hγ_cont : Continuous (g ∘ γ) :=
    hg.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hγ0 : (g ∘ γ) 0 = g a := by simp [γ]
  have hγ1 : (g ∘ γ) 1 = g b := by simp [γ]
  have h0_mem : (0 : ℝ) ∈ Icc ((g ∘ γ) 1) ((g ∘ γ) 0) := by
    rw [hγ1, hγ0]
    exact ⟨hsign.2.le, hsign.1⟩
  have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hγ_cont.continuousOn h0_mem
  rcases hivt with ⟨t, ht, hgt⟩
  refine ⟨γ t, ?_, ?_, hgt, ?_⟩
  · rw [segment_eq_image]
    exact ⟨t, ht, rfl⟩
  · have hsub : segment ℝ a b ⊆ segment ℝ x' zOpp :=
      (convex_segment x' zOpp).segment_subset hseg.1 hseg.2
    apply hsub
    rw [segment_eq_image]
    exact ⟨t, ht, rfl⟩
  · have hmem_ab : γ t ∈ segment ℝ a b := by
      rw [segment_eq_image]
      exact ⟨t, ht, rfl⟩
    calc
      ‖γ t - bisectionMidpoint g x' zOpp k‖
          = ‖γ t - (2⁻¹ : ℝ) • (b + a)‖ := by
            rw [bisectionMidpoint_def, bisectionPairMidpoint_def]
      _ ≤ ‖b - a‖ / 2 := norm_sub_midpoint_le_of_mem_segment hmem_ab
      _ = (‖zOpp - x'‖ / (2 : ℝ) ^ k) / 2 := by rw [bisectionIter_norm_sub]
      _ = ‖zOpp - x'‖ / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]

/-! ### Concrete Intended-Domain 2D Non-Vacuity Witnesses -/

/-- **Joint Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)`**:
for the 2D linear SVM ($\phi = \mathrm{id}$) with perturbed weight vector
$\tilde{\boldsymbol{w}} = e_0 = (1, 0)$, instance $\boldsymbol{x}' = 2 e_0 = (2, 0)$ of class
$y' = h_\phi(\boldsymbol{x}', \tilde{\boldsymbol{w}}) = 1$, opposite-class prototype
$\boldsymbol{z}_{-1} = -2 e_0 = (-2, 0)$ of class $-1$, noise scale $\lambda = 1/4$, and
confidence level $p = 3/4$:
1. $y' = 1$ is a valid binary label matching $h_\phi(\boldsymbol{x}', \tilde{\boldsymbol{w}})$;
2. $g(\boldsymbol{x}') > 0$ at the instance $\boldsymbol{x}'$;
3. $\boldsymbol{z}_{-1}$ satisfies the repaired strict prototype confidence condition (Eq. (19))
   and $g(\boldsymbol{z}_{-1}) < 0$;
4. $\boldsymbol{z}_{-1}$ satisfies the probabilistic robust counterfactual constraint
   $\Pr[y' f_\phi(\boldsymbol{z}_{-1}, \boldsymbol{\xi}) \le 0] \ge 3/4$;
5. Algorithm 1 converges linearly on $[\boldsymbol{x}', \boldsymbol{z}_{-1}]$ with every upper
   bound $\boldsymbol{x}^{\mathrm{ub}}_k$ probabilistically feasible and lying on the segment
   between $\boldsymbol{x}'$ and $\boldsymbol{z}_{-1}$. -/
theorem witness_robust_explanation_fin_two :
    let wTilde : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x' : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
    let zOpp : EuclideanSpace ℝ (Fin 2) := (-2 : ℝ) • EuclideanSpace.single 0 1
    let y' : ℝ := 1
    let lam : ℝ := 1 / 4
    let p : ℝ := 3 / 4
    let g := robustConstraintFun id wTilde lam y' p
    IsBinaryLabel y' ∧
      svmClassify id x' wTilde = y' ∧
      svmClassify id zOpp wTilde = -y' ∧
      0 < g x' ∧
      IsStrictConfidentPrototype id wTilde lam p zOpp ∧
      g zOpp < 0 ∧
      IsRobustProbFeasible id wTilde lam y' p zOpp ∧
      (∀ k : ℕ, IsRobustProbFeasible id wTilde lam y' p (bisectionIter g x' zOpp k).2 ∧
        bisectionMidpoint g x' zOpp k ∈ segment ℝ x' zOpp ∧
        ‖(bisectionIter g x' zOpp k).2 - (bisectionIter g x' zOpp k).1‖ =
          4 / (2 : ℝ) ^ k) := by
  intro wTilde x' zOpp y' lam p g
  have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  have hx'_score : svmScore id x' wTilde = 2 := by
    simp [svmScore_apply, x', wTilde, real_inner_smul_left]
  have hz_score : svmScore id zOpp wTilde = -2 := by
    simp [svmScore_apply, zOpp, wTilde, real_inner_smul_left]
  have hz_norm : ‖zOpp‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, he0_norm]
    norm_num
  have hdiff_norm : ‖zOpp - x'‖ = 4 := by
    have hsub : zOpp - x' = (-4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
      dsimp only [zOpp, x']
      rw [← sub_smul]
      norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, he0_norm]
    norm_num
  have hy' : IsBinaryLabel y' := isBinaryLabel_one
  have hx'_class : svmClassify id x' wTilde = y' := by
    dsimp only [y']
    rw [svmClassify_eq_one_iff, hx'_score]
    norm_num
  have hz_class : svmClassify id zOpp wTilde = -y' := by
    change svmClassify id zOpp wTilde = -1
    rw [svmClassify_eq_neg_one_iff, hz_score]
    norm_num
  have hgx'_pos : 0 < g x' := by
    refine robustConstraintFun_pos_of_sameClass id wTilde
      (by norm_num) (by norm_num) (by norm_num) ?_
    dsimp only [y']
    rw [hx'_score]
    norm_num
  have hz_strict : IsStrictConfidentPrototype id wTilde lam p zOpp := by
    rw [isStrictConfidentPrototype_def, id_eq, hz_score, hz_norm]
    have h2p : (2 : ℝ) * (1 - p) = 2⁻¹ := by
      dsimp only [p]
      norm_num
    rw [h2p, Real.log_inv]
    have hlog2 : Real.log 2 < 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr h2_lt_e
    dsimp only [lam]
    norm_num
    linarith
  have hgz_neg : g zOpp < 0 := by
    refine (robustConstraintFun_neg_iff_isStrictConfidentPrototype id wTilde hy' ?_).mpr hz_strict
    dsimp only [y']
    rw [hz_score]
    norm_num
  have hz_prob : IsRobustProbFeasible id wTilde lam y' p zOpp :=
    (isRobustProbFeasible_iff_robustConstraintFun_nonpos id wTilde hy'
      (by norm_num) (by norm_num) (by norm_num) zOpp).mpr hgz_neg.le
  refine ⟨hy', hx'_class, hz_class, hgx'_pos, hz_strict, hgz_neg, hz_prob, fun k ↦ ?_⟩
  refine ⟨isRobustProbFeasible_bisectionIter_ub id wTilde hy'
      (by norm_num) (by norm_num) (by norm_num) hgx'_pos.le hgz_neg k,
    bisectionMidpoint_mem_segment g x' zOpp k, ?_⟩
  rw [bisectionIter_norm_sub, hdiff_norm]

end Papers.arxiv_2102_03785
