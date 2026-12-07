module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Andre Milzarek, Junwen Qiu,
   "Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality",
   arXiv:2110.04926 (v1), https://arxiv.org/abs/2110.04926. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.ClusterPt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Sequences

/-!
# Core Definitions and Kurdyka--Łojasiewicz Preliminaries for Random Reshuffling

Core mathematical setup, algorithmic iterates, desingularizing function classes,
Kurdyka--Łojasiewicz (`KL`) predicates, and standing assumptions from Xiao Li, Andre Milzarek,
and Junwen Qiu, *Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality*
(`arXiv:2110.04926v4`).

## Main declarations

* `Papers.arxiv_2110_04926.finiteSumObj`, `Papers.arxiv_2110_04926.SatisfiesAssumptionA1`:
  the finite-sum objective `(1 / N) * ∑ i, fComp x i` and the componentwise `L`-smoothness and
  lower-boundedness assumption, together with componentwise/average descent lemmas, the
  self-bounding gradient variance inequality, and common lower-bound existence.
* `Papers.arxiv_2110_04926.rrEpochInner`, `Papers.arxiv_2110_04926.rrEpoch`,
  `Papers.arxiv_2110_04926.rrIter`, `Papers.arxiv_2110_04926.rrInner`,
  `Papers.arxiv_2110_04926.igIter`: inner and outer iterates of the Random Reshuffling (`RR`)
  and Incremental Gradient (`IG`) algorithms, `sum_perm_comp`, epoch-difference telescoping,
  continuity, and time-shift identities.
* `Papers.arxiv_2110_04926.klIco`, `Papers.arxiv_2110_04926.klIoo`,
  `Papers.arxiv_2110_04926.DesingularizingClass`, `Papers.arxiv_2110_04926.QuasiAdditiveClass`,
  `Papers.arxiv_2110_04926.lojasiewiczFun`, `Papers.arxiv_2110_04926.LojasiewiczClass`:
  desingularizing function classes, bridges to `TauCeti.IsDesingularizingOn` and
  `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn`, the `log (1 + x)` separation witness, and
  constant-rescaling bounds for quasi-additive functions.
* `Papers.arxiv_2110_04926.SatisfiesKLWithFunAt`, `Papers.arxiv_2110_04926.SatisfiesKLAt`,
  `Papers.arxiv_2110_04926.HasKLExponentWithConstAt`,
  `Papers.arxiv_2110_04926.HasKLExponentAt`: local KL predicates and exponent monotonicity.
* `Papers.arxiv_2110_04926.accumPointSet`, `Papers.arxiv_2110_04926.critSet`,
  `Papers.arxiv_2110_04926.SatisfiesAssumptionB1`,
  `Papers.arxiv_2110_04926.SatisfiesAssumptionB2`,
  `Papers.arxiv_2110_04926.SatisfiesAssumptionB3`: limit-point sets, critical sets, and KL /
  boundedness assumptions.

## Source correspondence

From `shuffling_kl_v10.tex`:

* `\label{eq:problem}`: `finiteSumObj`.
* `\label{algo:gm-shuff}`, `\label{eq:RS start}`--`\label{eq:RS end}`: `rrEpochInner`, `rrEpoch`,
  `rrIter`, `rrInner`, `igIter`, `rrInner_zero`, `rrInner_succ_of_lt`, `rrInner_N`.
* `\label{Def:KL-property}`,
  `\label{eq:Lojasiewicz function}`: `DesingularizingClass`, `QuasiAdditiveClass`,
  `lojasiewiczFun`, `LojasiewiczClass`, `SatisfiesKLWithFunAt`, `SatisfiesKLAt`,
  `HasKLExponentWithConstAt`, `HasKLExponentAt`,
  `log_one_add_mem_quasiAdditiveClass_and_not_mem_lojasiewiczClass`.
* `\label{Assumption:1}`, `\label{eq:grad upper bound}`:
  `SatisfiesAssumptionA1`, `SatisfiesAssumptionA1.descent_comp`,
  `SatisfiesAssumptionA1.descent_finiteSumObj`,
  `SatisfiesAssumptionA1.norm_gradient_comp_sq_le`,
  `SatisfiesAssumptionA1.exists_common_lower_bound`.
* `\label{eq:limit point set}`, `\label{B1}`--`\label{B3}`:
  `accumPointSet`, `isClosed_accumPointSet`, `critSet`, `SatisfiesAssumptionB1`,
  `SatisfiesAssumptionB2`, `SatisfiesAssumptionB3`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_04926

/-! ### Finite-Sum Objective and Assumption (A.1) -/

section FiniteSumAndA1

/-- The finite-sum objective `f(x) = (1 / N) * ∑ i, fComp x i` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def finiteSumObj {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, fComp x i

/-- Defining formula for `finiteSumObj`. -/
theorem finiteSumObj_def {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteSumObj fComp x = (1 / (N : ℝ)) * ∑ i : Fin N, fComp x i := rfl

/-- Evaluation rule for `finiteSumObj`. -/
@[simp, grind =]
theorem finiteSumObj_apply {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteSumObj fComp x = (1 / (N : ℝ)) * ∑ i : Fin N, fComp x i := rfl

/-- Componentwise smoothness and lower-boundedness assumption for the finite-sum problem:
`0 < L`, and every component `x ↦ fComp x i` is differentiable on `EuclideanSpace ℝ (Fin n)`,
bounded from below, and has `L`-Lipschitz gradient. -/
def SatisfiesAssumptionA1 {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ i : Fin N,
    Differentiable ℝ (fun x ↦ fComp x i) ∧
    BddBelow (Set.range fun x ↦ fComp x i) ∧
    ∀ x y, ‖gradient (fun z ↦ fComp z i) x - gradient (fun z ↦ fComp z i) y‖ ≤ L * ‖x - y‖

/-- Defining condition for `SatisfiesAssumptionA1`. -/
theorem satisfiesAssumptionA1_def {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) (L : ℝ) :
    SatisfiesAssumptionA1 fComp L =
      (0 < L ∧ ∀ i : Fin N,
        Differentiable ℝ (fun x ↦ fComp x i) ∧
        BddBelow (Set.range fun x ↦ fComp x i) ∧
        ∀ x y, ‖gradient (fun z ↦ fComp z i) x - gradient (fun z ↦ fComp z i) y‖ ≤
          L * ‖x - y‖) := rfl

/-- Characterization of `SatisfiesAssumptionA1`. -/
@[simp, grind =]
theorem satisfiesAssumptionA1_iff {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ} :
    SatisfiesAssumptionA1 fComp L ↔
      0 < L ∧ ∀ i : Fin N,
        Differentiable ℝ (fun x ↦ fComp x i) ∧
        BddBelow (Set.range fun x ↦ fComp x i) ∧
        ∀ x y, ‖gradient (fun z ↦ fComp z i) x - gradient (fun z ↦ fComp z i) y‖ ≤
          L * ‖x - y‖ := Iff.rfl

namespace SatisfiesAssumptionA1

/-- The smoothness parameter `L` is strictly positive. -/
theorem L_pos {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) : 0 < L := h.1

/-- Every component function `x ↦ fComp x i` is globally differentiable. -/
theorem differentiable_comp {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (i : Fin N) :
    Differentiable ℝ (fun x ↦ fComp x i) := (h.2 i).1

/-- Every component function `x ↦ fComp x i` is bounded below. -/
theorem bddBelow_comp {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (i : Fin N) :
    BddBelow (Set.range fun x ↦ fComp x i) := (h.2 i).2.1

/-- The gradient of each component function is `L`-Lipschitz. -/
theorem lipschitz_comp {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (i : Fin N) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun z ↦ fComp z i) x - gradient (fun z ↦ fComp z i) y‖ ≤ L * ‖x - y‖ :=
  (h.2 i).2.2 x y

/-- Each component function satisfies `TauCeti.HasLipschitzGrad` with constant `L`. -/
theorem hasLipschitzGrad_comp {n N : ℕ} {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (i : Fin N) :
    TauCeti.HasLipschitzGrad L (fun x ↦ fComp x i) (gradient fun x ↦ fComp x i) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨h.L_pos.le, fun x ↦ ?_, h.lipschitz_comp i⟩
  refine ((h.differentiable_comp i x).hasGradientAt.hasFDerivAt).congr_fderiv ?_
  ext v
  simp

/-- The finite-sum objective `finiteSumObj fComp` is globally differentiable. -/
theorem differentiable_finiteSumObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) : Differentiable ℝ (finiteSumObj fComp) := by
  intro x
  have hsum : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin N, fComp y i) x :=
    DifferentiableAt.fun_sum fun i _ ↦ h.differentiable_comp i x
  change DifferentiableAt ℝ (fun y ↦ (1 / (N : ℝ)) * ∑ i : Fin N, fComp y i) x
  exact hsum.const_mul (1 / (N : ℝ))

/-- The gradient of `finiteSumObj fComp` is the average of the component gradients. -/
theorem gradient_finiteSumObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (finiteSumObj fComp) x =
      (1 / (N : ℝ)) • ∑ i : Fin N, gradient (fun z ↦ fComp z i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin N, fComp y i)
      (∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (fun z ↦ fComp z i) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ ((h.differentiable_comp i x).hasGradientAt).hasFDerivAt
  have htot : HasFDerivAt (finiteSumObj fComp)
      ((1 / (N : ℝ)) • ∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (fun z ↦ fComp z i) x)) x :=
    hsum.const_smul (1 / (N : ℝ))
  have hdual : ((1 / (N : ℝ)) • ∑ i : Fin N, InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n)) (gradient (fun z ↦ fComp z i) x)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((1 / (N : ℝ)) • ∑ i : Fin N, gradient (fun z ↦ fComp z i) x) := by
    ext v
    simp [Finset.mul_sum]
  exact ((hasGradientAt_iff_hasFDerivAt).2 (hdual ▸ htot)).gradient

/-- When `0 < N`, `finiteSumObj fComp` has `L`-Lipschitz gradient in the sense of
`TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_finiteSumObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (hN : 0 < N) :
    TauCeti.HasLipschitzGrad L (finiteSumObj fComp) (gradient (finiteSumObj fComp)) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨h.L_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ((h.differentiable_finiteSumObj x).hasGradientAt.hasFDerivAt).congr_fderiv ?_
    ext v
    simp
  · rw [h.gradient_finiteSumObj x, h.gradient_finiteSumObj y, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ i : Fin N, (gradient (fun z ↦ fComp z i) x -
        gradient (fun z ↦ fComp z i) y)‖ ≤ (N : ℝ) * (L * ‖x - y‖) := by
      calc ‖∑ i : Fin N, (gradient (fun z ↦ fComp z i) x - gradient (fun z ↦ fComp z i) y)‖
          ≤ ∑ i : Fin N, ‖gradient (fun z ↦ fComp z i) x - gradient (fun z ↦ fComp z i) y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, L * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ h.lipschitz_comp i x y
        _ = (N : ℝ) * (L * ‖x - y‖) := by simp
    calc (1 / (N : ℝ)) * ‖∑ i : Fin N, (gradient (fun z ↦ fComp z i) x -
          gradient (fun z ↦ fComp z i) y)‖
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * (L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = L * ‖x - y‖ := by
          have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
          field_simp

/-- Lipschitz bound for the gradient of `finiteSumObj fComp` when `0 < N`. -/
theorem lipschitz_finiteSumObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (hN : 0 < N) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (finiteSumObj fComp) x - gradient (finiteSumObj fComp) y‖ ≤ L * ‖x - y‖ :=
  (h.hasLipschitzGrad_finiteSumObj hN).lipschitz x y

/-- Componentwise descent lemma: `f_i(y) ≤ f_i(x) + ⟪∇f_i(x), y - x⟫ + (L / 2) * ‖x - y‖ ^ 2`. -/
theorem descent_comp {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (i : Fin N) (x y : EuclideanSpace ℝ (Fin n)) :
    fComp y i ≤ fComp x i + inner ℝ (gradient (fun z ↦ fComp z i) x) (y - x) +
      L / 2 * ‖x - y‖ ^ 2 := by
  simpa [norm_sub_rev] using (h.hasLipschitzGrad_comp i).apply_le_add_inner_add_div_norm_sq x y

/-- Descent lemma for `finiteSumObj fComp` when `0 < N`. -/
theorem descent_finiteSumObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (hN : 0 < N) (x y : EuclideanSpace ℝ (Fin n)) :
    finiteSumObj fComp y ≤
      finiteSumObj fComp x + inner ℝ (gradient (finiteSumObj fComp) x) (y - x) +
        L / 2 * ‖x - y‖ ^ 2 := by
  simpa [norm_sub_rev] using
    (h.hasLipschitzGrad_finiteSumObj hN).apply_le_add_inner_add_div_norm_sq x y

/-- Variance-type gradient bound `‖∇f_i(x)‖ ^ 2 ≤ 2 * L * (f_i(x) - fMin)` from any common
lower bound `fMin` of the component functions. -/
theorem norm_gradient_comp_sq_le {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun z ↦ fComp z i) x‖ ^ 2 ≤ 2 * L * (fComp x i - fMin) := by
  set g := gradient (fun z ↦ fComp z i) x
  have hdesc := h.descent_comp i x (x - L⁻¹ • g)
  have hlow : fMin ≤ fComp (x - L⁻¹ • g) i := hfMin _ i
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 h.L_pos.le), mul_pow] at hdesc
  have hL_ne : L ≠ 0 := h.L_pos.ne'
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hdesc) (mul_pos two_pos h.L_pos).le
  have hrhs : 2 * L * (fComp x i + -(L⁻¹ * ‖g‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖g‖ ^ 2)) =
      2 * L * fComp x i - ‖g‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- When `0 < N`, there exists a common lower bound `fMin` of all components `fComp · i` strictly
below `finiteSumObj fComp x₀`. -/
theorem exists_common_lower_bound {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fMin : ℝ, (∀ x i, fMin ≤ fComp x i) ∧ fMin < finiteSumObj fComp x₀ := by
  have hex : ∀ i : Fin N, ∃ c : ℝ, ∀ x, c ≤ fComp x i := fun i ↦ by
    obtain ⟨c, hc⟩ := h.bddBelow_comp i
    exact ⟨c, fun x ↦ hc (Set.mem_range_self x)⟩
  choose c hc using hex
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let m : ℝ := (Finset.univ : Finset (Fin N)).inf' hne c
  refine ⟨m - 1, fun x i ↦ ?_, ?_⟩
  · have hm : m ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
    linarith [hc i x]
  · have hm_le : m ≤ finiteSumObj fComp x₀ := by
      have hsum : (N : ℝ) * m ≤ ∑ i : Fin N, fComp x₀ i := by
        calc (N : ℝ) * m = ∑ _i : Fin N, m := by simp
          _ ≤ ∑ i : Fin N, fComp x₀ i :=
            Finset.sum_le_sum fun i _ ↦ (Finset.inf'_le c (Finset.mem_univ i)).trans (hc i x₀)
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / (N : ℝ)))
      rw [← mul_assoc, one_div_mul_cancel hN0, one_mul, ← finiteSumObj_apply] at hmul
      exact hmul
    linarith

/-- When `0 < N`, the finite-sum objective `finiteSumObj fComp` is bounded below. -/
theorem bddBelow_finiteSumObj {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (h : SatisfiesAssumptionA1 fComp L) (hN : 0 < N) :
    BddBelow (Set.range (finiteSumObj fComp)) := by
  obtain ⟨fMin, hfMin, _⟩ := h.exists_common_lower_bound hN 0
  refine ⟨fMin, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hsum : (N : ℝ) * fMin ≤ ∑ i : Fin N, fComp x i := by
    calc (N : ℝ) * fMin = ∑ _i : Fin N, fMin := by simp
      _ ≤ ∑ i : Fin N, fComp x i := Finset.sum_le_sum fun i _ ↦ hfMin x i
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / (N : ℝ)))
  rw [← mul_assoc, one_div_mul_cancel hN0, one_mul, ← finiteSumObj_apply] at hmul
  exact hmul

end SatisfiesAssumptionA1

end FiniteSumAndA1

/-! ### Random Reshuffling and Incremental Gradient Iterates -/

section RandomReshufflingDefs

/-- Inner loop of one Random Reshuffling epoch starting at `xPrev` with step size `α` and
permutation `σ`. -/
noncomputable def rrEpochInner {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => xPrev
  | i + 1 =>
    if h : i < N then
      rrEpochInner fComp α σ xPrev i -
        α • gradient (fun z ↦ fComp z (σ ⟨i, h⟩)) (rrEpochInner fComp α σ xPrev i)
    else
      rrEpochInner fComp α σ xPrev i

/-- Output of one full Random Reshuffling epoch after `N` inner gradient steps. -/
noncomputable def rrEpoch {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  rrEpochInner fComp α σ xPrev N

/-- Outer iterate sequence `{x^t}` generated by Random Reshuffling starting at `x₀` with step
sizes `α` and permutations `σ`. -/
noncomputable def rrIter {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => rrEpoch fComp (α (t + 1)) (σ (t + 1)) (rrIter fComp x₀ α σ t)

/-- Inner iterate `x̃^t_i` during epoch `t` of Random Reshuffling (`t ≥ 1`). -/
noncomputable def rrInner {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) (t i : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  rrEpochInner fComp (α t) (σ t) (rrIter fComp x₀ α σ (t - 1)) i

/-- Outer iterate sequence generated by the Incremental Gradient (`IG`) method, obtained as
Random Reshuffling with the identity permutation in every epoch. -/
noncomputable def igIter {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  rrIter fComp x₀ α (fun _ ↦ Equiv.refl (Fin N))

/-- Initial step of an inner epoch returns `xPrev`. -/
@[simp, grind =]
theorem rrEpochInner_zero {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    rrEpochInner fComp α σ xPrev 0 = xPrev := rfl

/-- Inner gradient-step recurrence for `rrEpochInner` when `i < N`. -/
@[simp, grind =]
theorem rrEpochInner_succ_of_lt {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n))
    {i : ℕ} (h : i < N) :
    rrEpochInner fComp α σ xPrev (i + 1) =
      rrEpochInner fComp α σ xPrev i -
        α • gradient (fun z ↦ fComp z (σ ⟨i, h⟩)) (rrEpochInner fComp α σ xPrev i) := by
  rw [rrEpochInner]
  split_ifs
  rfl

/-- Defining formula for `rrEpoch`. -/
theorem rrEpoch_def {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    rrEpoch fComp α σ xPrev = rrEpochInner fComp α σ xPrev N := rfl

/-- Initial iterate of `rrIter` is `x₀`. -/
@[simp, grind =]
theorem rrIter_zero {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) :
    rrIter fComp x₀ α σ 0 = x₀ := rfl

/-- Outer epoch recurrence for `rrIter`. -/
@[simp, grind =]
theorem rrIter_succ {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    rrIter fComp x₀ α σ (t + 1) =
      rrEpoch fComp (α (t + 1)) (σ (t + 1)) (rrIter fComp x₀ α σ t) := rfl

/-- Defining formula for `rrInner`. -/
theorem rrInner_def {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) (t i : ℕ) :
    rrInner fComp x₀ α σ t i =
      rrEpochInner fComp (α t) (σ t) (rrIter fComp x₀ α σ (t - 1)) i := rfl

/-- Start of inner loop: `x̃^t_0 = x^{t-1}`. -/
@[simp, grind =]
theorem rrInner_zero {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    rrInner fComp x₀ α σ t 0 = rrIter fComp x₀ α σ (t - 1) := rfl

/-- Inner gradient-step update for `rrInner` when `i < N`. -/
@[simp, grind =]
theorem rrInner_succ_of_lt {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) (t : ℕ) {i : ℕ} (h : i < N) :
    rrInner fComp x₀ α σ t (i + 1) =
      rrInner fComp x₀ α σ t i -
        α t • gradient (fun z ↦ fComp z (σ t ⟨i, h⟩)) (rrInner fComp x₀ α σ t i) :=
  rrEpochInner_succ_of_lt fComp (α t) (σ t) (rrIter fComp x₀ α σ (t - 1)) h

/-- End of inner loop (`1 ≤ t`): `x̃^t_N = x^t`. -/
@[simp, grind =]
theorem rrInner_N {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) {t : ℕ} (ht : 1 ≤ t) :
    rrInner fComp x₀ α σ t N = rrIter fComp x₀ α σ t := by
  cases t with
  | zero => omega
  | succ k => simp [rrInner_def, rrEpoch_def]

/-- Defining formula for `igIter`. -/
theorem igIter_def {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    igIter fComp x₀ α = rrIter fComp x₀ α (fun _ ↦ Equiv.refl (Fin N)) := rfl

/-- Evaluation rule for `igIter`. -/
@[simp, grind =]
theorem igIter_apply {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (t : ℕ) :
    igIter fComp x₀ α t = rrIter fComp x₀ α (fun _ ↦ Equiv.refl (Fin N)) t := rfl

/-- Partial epoch displacement `x̃_i - xPrev` for `i ≤ N`, expressed via a filtered sum over
`Fin N` to avoid dependent `Fin` casts. -/
theorem rrEpochInner_sub_xPrev {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    ∀ {i : ℕ}, i ≤ N →
      rrEpochInner fComp α σ xPrev i - xPrev =
        -α • ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i),
          gradient (fun z ↦ fComp z (σ j)) (rrEpochInner fComp α σ xPrev j.val)
  | 0, _ => by simp
  | i + 1, hi => by
      have hilt : i < N := hi
      have ih := rrEpochInner_sub_xPrev fComp α σ xPrev (Nat.le_of_lt hilt)
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < i + 1) =
          insert ⟨i, hilt⟩ (Finset.univ.filter (fun j : Fin N ↦ j.val < i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨i, hilt⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < i) := by
        simp
      rw [rrEpochInner_succ_of_lt fComp α σ xPrev hilt, sub_right_comm, ih, hfilt,
        Finset.sum_insert hnot, add_comm, neg_smul, neg_smul, smul_add, sub_eq_add_neg, neg_add]

/-- Total displacement over one full Random Reshuffling epoch. -/
theorem rrEpoch_sub_xPrev {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (α : ℝ) (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    rrEpoch fComp α σ xPrev - xPrev =
      -α • ∑ j : Fin N,
        gradient (fun z ↦ fComp z (σ j)) (rrEpochInner fComp α σ xPrev j.val) := by
  have h := rrEpochInner_sub_xPrev fComp α σ xPrev le_rfl
  have huniv : Finset.univ.filter (fun j : Fin N ↦ j.val < N) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.isLt
  simpa [rrEpoch_def, huniv] using h

/-- Permuting indices in a sum over `Fin N` leaves the sum unchanged. -/
theorem sum_perm_comp {N : ℕ} {M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm (Fin N)) (g : Fin N → M) :
    ∑ j : Fin N, g (σ j) = ∑ j : Fin N, g j :=
  Equiv.sum_comp σ g

private lemma continuous_rrEpochInner {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hg : ∀ i : Fin N, Continuous (fun z ↦ gradient (fun w ↦ fComp w i) z))
    (α : ℝ) (σ : Equiv.Perm (Fin N)) :
    ∀ i : ℕ, Continuous (fun xPrev ↦ rrEpochInner fComp α σ xPrev i)
  | 0 => continuous_id
  | i + 1 => by
      have ih := continuous_rrEpochInner hg α σ i
      by_cases hi : i < N
      · have hfn : (fun xPrev ↦ rrEpochInner fComp α σ xPrev (i + 1)) =
            fun xPrev ↦ rrEpochInner fComp α σ xPrev i -
              α • gradient (fun w ↦ fComp w (σ ⟨i, hi⟩))
                (rrEpochInner fComp α σ xPrev i) := by
          funext xPrev
          exact rrEpochInner_succ_of_lt fComp α σ xPrev hi
        rw [hfn]
        exact ih.sub (((hg (σ ⟨i, hi⟩)).comp ih).const_smul α)
      · have hfn : (fun xPrev ↦ rrEpochInner fComp α σ xPrev (i + 1)) =
            fun xPrev ↦ rrEpochInner fComp α σ xPrev i := by
          funext xPrev
          rw [rrEpochInner]
          split_ifs
          rfl
        rw [hfn]
        exact ih

/-- Continuity of the single-epoch Random Reshuffling map `xPrev ↦ rrEpoch fComp α σ xPrev` when
each component gradient is continuous. -/
theorem continuous_rrEpoch {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hg : ∀ i : Fin N, Continuous (fun z ↦ gradient (fun w ↦ fComp w i) z))
    (α : ℝ) (σ : Equiv.Perm (Fin N)) :
    Continuous (rrEpoch fComp α σ) :=
  continuous_rrEpochInner hg α σ N

/-- Time-shift identity for Random Reshuffling iterates. -/
theorem rrIter_add {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (σ : ℕ → Equiv.Perm (Fin N)) (t₁ : ℕ) :
    ∀ s : ℕ,
      rrIter fComp x₀ α σ (t₁ + s) =
        rrIter fComp (rrIter fComp x₀ α σ t₁) (fun k ↦ α (t₁ + k)) (fun k ↦ σ (t₁ + k)) s
  | 0 => by simp
  | s + 1 => by
      rw [← add_assoc, rrIter_succ, rrIter_succ, rrIter_add fComp x₀ α σ t₁ s, ← add_assoc]

end RandomReshufflingDefs

/-! ### Desingularizing Function Classes and the Kurdyka--Łojasiewicz Property -/

section KLClasses

/-- Half-open KL domain `{x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < η}` corresponding to `[0, η)`. -/
def klIco (η : ℝ≥0∞) : Set ℝ := {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < η}

/-- Open KL domain `{x : ℝ | 0 < x ∧ ENNReal.ofReal x < η}` corresponding to `(0, η)`. -/
def klIoo (η : ℝ≥0∞) : Set ℝ := {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η}

/-- Defining formula for `klIco`. -/
theorem klIco_def (η : ℝ≥0∞) : klIco η = {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < η} := rfl

/-- Defining formula for `klIoo`. -/
theorem klIoo_def (η : ℝ≥0∞) : klIoo η = {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} := rfl

/-- Membership characterization for `klIco`. -/
@[simp, grind =]
theorem mem_klIco_iff {η : ℝ≥0∞} {x : ℝ} :
    x ∈ klIco η ↔ 0 ≤ x ∧ ENNReal.ofReal x < η := Iff.rfl

/-- Membership characterization for `klIoo`. -/
@[simp, grind =]
theorem mem_klIoo_iff {η : ℝ≥0∞} {x : ℝ} :
    x ∈ klIoo η ↔ 0 < x ∧ ENNReal.ofReal x < η := Iff.rfl

/-- `klIco (ENNReal.ofReal r)` coincides with `Set.Ico 0 r`. -/
@[simp, grind =]
theorem klIco_ofReal (r : ℝ) : klIco (ENNReal.ofReal r) = Set.Ico 0 r := by
  ext x
  simp only [mem_klIco_iff, Set.mem_Ico, and_congr_right_iff]
  intro hx
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx

/-- `klIoo (ENNReal.ofReal r)` coincides with `Set.Ioo 0 r`. -/
@[simp, grind =]
theorem klIoo_ofReal (r : ℝ) : klIoo (ENNReal.ofReal r) = Set.Ioo 0 r := by
  ext x
  simp only [mem_klIoo_iff, Set.mem_Ioo, and_congr_right_iff]
  intro hx
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le

/-- `klIco ⊤` coincides with `Set.Ici 0`. -/
@[simp, grind =]
theorem klIco_top : klIco ⊤ = Set.Ici 0 := by
  ext x
  simp

/-- `klIoo ⊤` coincides with `Set.Ioi 0`. -/
@[simp, grind =]
theorem klIoo_top : klIoo ⊤ = Set.Ioi 0 := by
  ext x
  simp

/-- The open KL domain `klIoo η` is open in `ℝ`. -/
theorem isOpen_klIoo {η : ℝ≥0∞} : IsOpen (klIoo η) := by
  rcases eq_or_ne η ⊤ with rfl | htop
  · rw [klIoo_top]
    exact isOpen_Ioi
  · rw [← ENNReal.ofReal_toReal htop, klIoo_ofReal]
    exact isOpen_Ioo

/-- The half-open KL domain `klIco η` is convex in `ℝ`. -/
theorem convex_klIco {η : ℝ≥0∞} : Convex ℝ (klIco η) := by
  rcases eq_or_ne η ⊤ with rfl | htop
  · rw [klIco_top]
    exact convex_Ici 0
  · rw [← ENNReal.ofReal_toReal htop, klIco_ofReal]
    exact convex_Ico 0 η.toReal

/-- The class `S_η` of continuous concave desingularizing functions `ϱ : [0, η) → ℝ₊` that are
`C¹` on `(0, η)` with `ϱ 0 = 0` and strictly positive derivative on `(0, η)`. -/
def DesingularizingClass (η : ℝ≥0∞) : Set (ℝ → ℝ) :=
  {ϱ | 0 < η ∧ (∀ x ∈ klIco η, 0 ≤ ϱ x) ∧ ContinuousOn ϱ (klIco η) ∧
    ConcaveOn ℝ (klIco η) ϱ ∧ ContDiffOn ℝ 1 ϱ (klIoo η) ∧ ϱ 0 = 0 ∧
    ∀ x ∈ klIoo η, 0 < deriv ϱ x}

/-- Membership characterization for `DesingularizingClass`. -/
theorem mem_desingularizingClass_iff {η : ℝ≥0∞} {ϱ : ℝ → ℝ} :
    ϱ ∈ DesingularizingClass η ↔
      0 < η ∧ (∀ x ∈ klIco η, 0 ≤ ϱ x) ∧ ContinuousOn ϱ (klIco η) ∧
        ConcaveOn ℝ (klIco η) ϱ ∧ ContDiffOn ℝ 1 ϱ (klIoo η) ∧ ϱ 0 = 0 ∧
        ∀ x ∈ klIoo η, 0 < deriv ϱ x := Iff.rfl

/-- The class `Q_η` of quasi-additive desingularizing functions in `DesingularizingClass η`
satisfying `(deriv ϱ (x + y))⁻¹ ≤ cRho * ((deriv ϱ x)⁻¹ + (deriv ϱ y)⁻¹)` on `klIoo η`. -/
def QuasiAdditiveClass (η : ℝ≥0∞) : Set (ℝ → ℝ) :=
  {ϱ | ϱ ∈ DesingularizingClass η ∧ ∃ cRho > 0,
    ∀ x ∈ klIoo η, ∀ y ∈ klIoo η, ENNReal.ofReal (x + y) < η →
      (deriv ϱ (x + y))⁻¹ ≤ cRho * ((deriv ϱ x)⁻¹ + (deriv ϱ y)⁻¹)}

/-- Membership characterization for `QuasiAdditiveClass`. -/
theorem mem_quasiAdditiveClass_iff {η : ℝ≥0∞} {ϱ : ℝ → ℝ} :
    ϱ ∈ QuasiAdditiveClass η ↔
      ϱ ∈ DesingularizingClass η ∧ ∃ cRho > 0,
        ∀ x ∈ klIoo η, ∀ y ∈ klIoo η, ENNReal.ofReal (x + y) < η →
          (deriv ϱ (x + y))⁻¹ ≤ cRho * ((deriv ϱ x)⁻¹ + (deriv ϱ y)⁻¹) := Iff.rfl

/-- Power Łojasiewicz function `x ↦ c * x ^ (1 - θ)` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
noncomputable def lojasiewiczFun (c θ x : ℝ) : ℝ :=
  if 0 ≤ x then c * x ^ (1 - θ) else 0

/-- Defining formula for `lojasiewiczFun`. -/
theorem lojasiewiczFun_def (c θ x : ℝ) :
    lojasiewiczFun c θ x = if 0 ≤ x then c * x ^ (1 - θ) else 0 := rfl

/-- Evaluation of `lojasiewiczFun` on `0 ≤ x`. -/
theorem lojasiewiczFun_of_nonneg {c θ x : ℝ} (hx : 0 ≤ x) :
    lojasiewiczFun c θ x = c * x ^ (1 - θ) := by
  rw [lojasiewiczFun_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- For `θ < 1`, `lojasiewiczFun c θ` vanishes at `0`. -/
@[simp, grind =]
theorem lojasiewiczFun_zero {c θ : ℝ} (hθ : θ < 1) : lojasiewiczFun c θ 0 = 0 := by
  rw [lojasiewiczFun_of_nonneg le_rfl, Real.zero_rpow (sub_ne_zero.2 hθ.ne'), mul_zero]

/-- The class `L` of Łojasiewicz desingularizing functions matching `x ↦ c * x ^ (1 - θ)` on
`[0, ∞)` for some `c > 0` and `θ ∈ [0, 1)`. -/
def LojasiewiczClass : Set (ℝ → ℝ) :=
  {ϱ | ∃ c > 0, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ x ≥ 0, ϱ x = c * x ^ (1 - θ)}

/-- Membership characterization for `LojasiewiczClass`. -/
theorem mem_lojasiewiczClass_iff {ϱ : ℝ → ℝ} :
    ϱ ∈ LojasiewiczClass ↔
      ∃ c > 0, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ x ≥ 0, ϱ x = c * x ^ (1 - θ) := Iff.rfl

/-- Bridge from `DesingularizingClass η` to `TauCeti.IsDesingularizingOn r` for `0 < r` with
`ENNReal.ofReal r ≤ η`. -/
theorem isDesingularizingOn_of_mem_desingularizingClass {η : ℝ≥0∞} {r : ℝ} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ DesingularizingClass η) (hr : 0 < r) (hrη : ENNReal.ofReal r ≤ η) :
    TauCeti.IsDesingularizingOn r ϱ := by
  rcases h with ⟨_, _, hcont, hconc, hcd, hzero, hderiv⟩
  have hsubIco : Set.Ico 0 r ⊆ klIco η := fun x hx ↦
    ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1 |>.2 hx.2).trans_le hrη⟩
  have hsubIoo : Set.Ioo 0 r ⊆ klIoo η := fun x hx ↦
    ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1.le |>.2 hx.2).trans_le hrη⟩
  have hdiff : DifferentiableOn ℝ ϱ (klIoo η) := hcd.differentiableOn (by simp)
  refine (TauCeti.isDesingularizingOn_iff).2
    ⟨hr, hzero, hcont.mono hsubIco, hconc.subset hsubIco (convex_Ico 0 r), fun s hs ↦ ?_⟩
  have hsη : s ∈ klIoo η := hsubIoo hs
  exact ⟨(hdiff s hsη).differentiableAt (isOpen_klIoo.mem_nhds hsη), hderiv s hsη⟩

/-- Reverse bridge from `TauCeti.IsDesingularizingOn r` to
`DesingularizingClass (ENNReal.ofReal r)`. -/
theorem mem_desingularizingClass_of_isDesingularizingOn {r : ℝ} {ϱ : ℝ → ℝ}
    (h : TauCeti.IsDesingularizingOn r ϱ) :
    ϱ ∈ DesingularizingClass (ENNReal.ofReal r) := by
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.2 h.eta_pos
  have hcd : ContDiffOn ℝ 1 ϱ (Set.Ioo 0 r) :=
    VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn h
  refine ⟨hη, ?_, ?_, ?_, ?_, h.map_zero, ?_⟩
  · intro x hx
    rw [klIco_ofReal] at hx
    exact h.nonneg hx
  · rw [klIco_ofReal]
    exact h.continuousOn
  · rw [klIco_ofReal]
    exact h.concaveOn
  · rw [klIoo_ofReal]
    exact hcd
  · intro x hx
    rw [klIoo_ofReal] at hx
    exact h.deriv_pos hx

/-- Equivalence between `TauCeti.IsDesingularizingOn r ϱ` and
`ϱ ∈ DesingularizingClass (ENNReal.ofReal r)` for `0 < r`. -/
theorem isDesingularizingOn_iff_mem_desingularizingClass {r : ℝ} {ϱ : ℝ → ℝ} (hr : 0 < r) :
    TauCeti.IsDesingularizingOn r ϱ ↔ ϱ ∈ DesingularizingClass (ENNReal.ofReal r) :=
  ⟨mem_desingularizingClass_of_isDesingularizingOn,
    fun h ↦ isDesingularizingOn_of_mem_desingularizingClass h hr le_rfl⟩

/-- Bridge from `QuasiAdditiveClass η` to `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn`
on `[0, r)` for `0 < r` with `ENNReal.ofReal r ≤ η`. -/
theorem isQuasiAdditiveDesingularizingOn_of_mem_quasiAdditiveClass {η : ℝ≥0∞} {r : ℝ} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ QuasiAdditiveClass η) (hr : 0 < r) (hrη : ENNReal.ofReal r ≤ η) :
    ∃ cRho > 0, VariationalAnalysis.IsQuasiAdditiveDesingularizingOn r cRho ϱ := by
  rcases h with ⟨hDes, cRho, hcRho, hqa⟩
  have hsubIoo : Set.Ioo 0 r ⊆ klIoo η := fun x hx ↦
    ⟨hx.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1.le |>.2 hx.2).trans_le hrη⟩
  refine ⟨cRho, hcRho, (VariationalAnalysis.isQuasiAdditiveDesingularizingOn_iff).2
    ⟨isDesingularizingOn_of_mem_desingularizingClass hDes hr hrη, hcRho, fun x hx y hy hxy ↦ ?_⟩⟩
  have hxyη : ENNReal.ofReal (x + y) < η :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_pos hx.1 hy.1).le |>.2 hxy).trans_le hrη
  exact hqa x (hsubIoo hx) y (hsubIoo hy) hxyη

/-- Reverse bridge from `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn r cRho ϱ` to
`QuasiAdditiveClass (ENNReal.ofReal r)`. -/
theorem mem_quasiAdditiveClass_of_isQuasiAdditiveDesingularizingOn {r cRho : ℝ} {ϱ : ℝ → ℝ}
    (h : VariationalAnalysis.IsQuasiAdditiveDesingularizingOn r cRho ϱ) :
    ϱ ∈ QuasiAdditiveClass (ENNReal.ofReal r) := by
  refine ⟨mem_desingularizingClass_of_isDesingularizingOn h.isDesingularizingOn,
    cRho, h.const_pos, fun x hx y hy hxy ↦ ?_⟩
  rw [klIoo_ofReal] at hx hy
  have hxy_lt : x + y < r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_pos hx.1 hy.1).le).1 hxy
  exact h.inv_deriv_add_le hx hy hxy_lt

private lemma exists_real_gt_mem_klIoo {η : ℝ≥0∞} {x : ℝ} (hx : x ∈ klIoo η) :
    ∃ r : ℝ, x < r ∧ ENNReal.ofReal r ≤ η := by
  rcases eq_or_ne η ⊤ with rfl | htop
  · exact ⟨x + 1, by linarith, le_top⟩
  · rw [← ENNReal.ofReal_toReal htop, klIoo_ofReal] at hx
    exact ⟨(x + η.toReal) / 2, by linarith [hx.2],
      (ENNReal.ofReal_le_ofReal (by linarith [hx.2])).trans ENNReal.ofReal_toReal_le⟩

/-- Every `ϱ ∈ DesingularizingClass η` is strictly monotone on `klIco η`. -/
theorem strictMonoOn_of_mem_desingularizingClass {η : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ DesingularizingClass η) : StrictMonoOn ϱ (klIco η) := by
  intro a ha b hb hab
  have hb_oo : b ∈ klIoo η := ⟨ha.1.trans_lt hab, hb.2⟩
  obtain ⟨r, hbr, hrη⟩ := exists_real_gt_mem_klIoo hb_oo
  have hr : 0 < r := hb_oo.1.trans hbr
  exact (isDesingularizingOn_of_mem_desingularizingClass h hr hrη).strictMonoOn
    ⟨ha.1, hab.trans hbr⟩ ⟨hb.1, hbr⟩ hab

/-- Every `ϱ ∈ DesingularizingClass η` is strictly positive on `klIoo η`. -/
theorem pos_of_mem_desingularizingClass {η : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ DesingularizingClass η) {x : ℝ} (hx : x ∈ klIoo η) : 0 < ϱ x := by
  rw [← h.2.2.2.2.2.1]
  exact strictMonoOn_of_mem_desingularizingClass h ⟨le_rfl, by simpa using h.1⟩
    ⟨hx.1.le, hx.2⟩ hx.1

/-- Every `ϱ ∈ DesingularizingClass η` is differentiable at every point of `klIoo η`. -/
theorem differentiableAt_of_mem_desingularizingClass {η : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ DesingularizingClass η) {x : ℝ} (hx : x ∈ klIoo η) :
    DifferentiableAt ℝ ϱ x := by
  obtain ⟨r, hxr, hrη⟩ := exists_real_gt_mem_klIoo hx
  exact (isDesingularizingOn_of_mem_desingularizingClass h (hx.1.trans hxr) hrη).differentiableAt
    ⟨hx.1, hxr⟩

/-- The derivative of `ϱ ∈ DesingularizingClass η` is antitone on `klIoo η`. -/
theorem antitoneOn_deriv_of_mem_desingularizingClass {η : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ DesingularizingClass η) : AntitoneOn (deriv ϱ) (klIoo η) := by
  intro a ha b hb hab
  obtain ⟨r, hbr, hrη⟩ := exists_real_gt_mem_klIoo hb
  have hr : 0 < r := hb.1.trans hbr
  exact (isDesingularizingOn_of_mem_desingularizingClass h hr hrη).antitoneOn_deriv
    ⟨ha.1, hab.trans_lt hbr⟩ ⟨hb.1, hbr⟩ hab

/-- Concave tangent inequality for `ϱ ∈ DesingularizingClass η`: for `0 ≤ a ≤ b` with
`b ∈ klIoo η`, `deriv ϱ b * (b - a) ≤ ϱ b - ϱ a`. -/
theorem mul_sub_le_sub_of_mem_desingularizingClass {η : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (h : ϱ ∈ DesingularizingClass η) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ∈ klIoo η) :
    deriv ϱ b * (b - a) ≤ ϱ b - ϱ a := by
  obtain ⟨r, hbr, hrη⟩ := exists_real_gt_mem_klIoo hb
  exact (isDesingularizingOn_of_mem_desingularizingClass h (hb.1.trans hbr) hrη).mul_sub_le_sub
    ha hab hbr hb.1

/-- Every power Łojasiewicz function `lojasiewiczFun c θ` (`0 < c`, `θ ∈ [0, 1)`) belongs to
`LojasiewiczClass`. -/
theorem lojasiewiczFun_mem_lojasiewiczClass {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : lojasiewiczFun c θ ∈ LojasiewiczClass :=
  ⟨c, hc, θ, hθ, fun _ hx ↦ lojasiewiczFun_of_nonneg hx⟩

private lemma lojasiewiczFun_eq_profile {c θ : ℝ} (hθ : θ < 1) :
    lojasiewiczFun c θ = TauCeti.lojasiewiczProfile (c * (1 - θ)) θ := by
  ext x
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.2 hθ.ne'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lojasiewiczFun_def, ite_eq_right_iff.2 fun h ↦ absurd h hx.not_ge,
      TauCeti.lojasiewiczProfile_of_nonpos hx.le]
  · rw [lojasiewiczFun_zero hθ, TauCeti.lojasiewiczProfile_zero]
  · rw [lojasiewiczFun_of_nonneg hx.le, TauCeti.lojasiewiczProfile_of_pos hx,
      mul_div_cancel_right₀ _ h1θ]

/-- Differentiability and derivative value for `lojasiewiczFun c θ` at `0 < x` when `θ < 1`. -/
theorem hasDerivAt_lojasiewiczFun {c θ x : ℝ} (hθ : θ < 1) (hx : 0 < x) :
    HasDerivAt (lojasiewiczFun c θ) (c * (1 - θ) * x ^ (-θ)) x := by
  rw [lojasiewiczFun_eq_profile hθ]
  exact TauCeti.hasDerivAt_lojasiewiczProfile hθ hx

/-- Derivative formula `deriv (lojasiewiczFun c θ) x = c * (1 - θ) * x ^ (-θ)` for `θ < 1` and
`0 < x`. -/
theorem deriv_lojasiewiczFun {c θ x : ℝ} (hθ : θ < 1) (hx : 0 < x) :
    deriv (lojasiewiczFun c θ) x = c * (1 - θ) * x ^ (-θ) :=
  (hasDerivAt_lojasiewiczFun hθ hx).deriv

/-- Every Łojasiewicz function belongs to `DesingularizingClass η` for any `0 < η`. -/
theorem lojasiewiczClass_subset_desingularizingClass {η : ℝ≥0∞} (hη : 0 < η) :
    LojasiewiczClass ⊆ DesingularizingClass η := by
  rintro ϱ ⟨c, hc, θ, hθ, hϱ⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  have heq_Ici : Set.EqOn ϱ (lojasiewiczFun c θ) (Set.Ici 0) := fun x hx ↦ by
    rw [hϱ x hx, lojasiewiczFun_of_nonneg hx]
  have hsubIco : klIco η ⊆ Set.Ici 0 := fun x hx ↦ hx.1
  have hsubIoo : klIoo η ⊆ Set.Ioi 0 := fun x hx ↦ hx.1
  have heq_deriv : ∀ x ∈ klIoo η, deriv ϱ x = deriv (lojasiewiczFun c θ) x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx.1)
      fun y hy ↦ heq_Ici hy.le)
  have hcont : ContinuousOn (lojasiewiczFun c θ) (Set.Ici 0) := by
    refine ContinuousOn.congr ?_ fun x hx ↦ lojasiewiczFun_of_nonneg hx
    exact continuousOn_const.mul (Real.continuous_rpow_const h1θ_pos.le).continuousOn
  have hconc : ConcaveOn ℝ (Set.Ici 0) (lojasiewiczFun c θ) := by
    have hpow : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ c * x ^ (1 - θ)) :=
      (Real.concaveOn_rpow h1θ_pos.le (by linarith [hθ.1])).smul hc.le
    exact hpow.congr fun x hx ↦ (lojasiewiczFun_of_nonneg hx).symm
  have hcd : ContDiffOn ℝ 1 (lojasiewiczFun c θ) (Set.Ioi 0) := by
    refine ContDiffOn.congr ?_ fun x hx ↦ lojasiewiczFun_of_nonneg hx.le
    exact contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne contDiffOn_id fun x hx ↦ hx.ne')
  refine ⟨hη, fun x hx ↦ ?_, (hcont.mono hsubIco).congr (heq_Ici.mono hsubIco),
    (hconc.subset hsubIco convex_klIco).congr (heq_Ici.mono hsubIco).symm,
    (hcd.mono hsubIoo).congr (heq_Ici.mono (hsubIoo.trans Ioi_subset_Ici_self)), ?_, fun x hx ↦ ?_⟩
  · rw [hϱ x hx.1]
    exact mul_nonneg hc.le (Real.rpow_nonneg hx.1 _)
  · rw [hϱ 0 le_rfl, Real.zero_rpow h1θ_pos.ne', mul_zero]
  · rw [heq_deriv x hx, deriv_lojasiewiczFun hθ.2 hx.1]
    exact mul_pos (mul_pos hc h1θ_pos) (Real.rpow_pos_of_pos hx.1 _)

/-- Every Łojasiewicz function belongs to `QuasiAdditiveClass η` with constant `cRho = 1` for
any `0 < η`. -/
theorem mem_quasiAdditiveClass_one_of_mem_lojasiewiczClass {η : ℝ≥0∞} (hη : 0 < η)
    {ϱ : ℝ → ℝ} (hϱ : ϱ ∈ LojasiewiczClass) :
    ϱ ∈ DesingularizingClass η ∧
      ∀ x ∈ klIoo η, ∀ y ∈ klIoo η, ENNReal.ofReal (x + y) < η →
        (deriv ϱ (x + y))⁻¹ ≤ 1 * ((deriv ϱ x)⁻¹ + (deriv ϱ y)⁻¹) := by
  refine ⟨lojasiewiczClass_subset_desingularizingClass hη hϱ, ?_⟩
  rcases hϱ with ⟨c, hc, θ, hθ, hϱ_eq⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  have hinv_eq : ∀ z > 0, (deriv ϱ z)⁻¹ = (c * (1 - θ))⁻¹ * z ^ θ := fun z hz ↦ by
    have hev : ϱ =ᶠ[𝓝 z] lojasiewiczFun c θ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz) fun w hw ↦ by
        rw [hϱ_eq w hw.le, lojasiewiczFun_of_nonneg hw.le]
    rw [hev.deriv_eq, deriv_lojasiewiczFun hθ.2 hz, mul_inv, Real.rpow_neg hz.le, inv_inv]
  intro x hx y hy _
  have hxy_pos : 0 < x + y := add_pos hx.1 hy.1
  rw [hinv_eq (x + y) hxy_pos, hinv_eq x hx.1, hinv_eq y hy.1, one_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_add_le_add_rpow hx.1.le hy.1.le hθ.1 hθ.2.le)
    (inv_pos.2 (mul_pos hc h1θ_pos)).le

/-- Every Łojasiewicz function belongs to `QuasiAdditiveClass η` for any `0 < η`. -/
theorem lojasiewiczClass_subset_quasiAdditiveClass {η : ℝ≥0∞} (hη : 0 < η) :
    LojasiewiczClass ⊆ QuasiAdditiveClass η := fun _ hϱ ↦
  let h := mem_quasiAdditiveClass_one_of_mem_lojasiewiczClass hη hϱ
  ⟨h.1, 1, zero_lt_one, h.2⟩

/-- Benchmark separation between `QuasiAdditiveClass` and `LojasiewiczClass`:
`x ↦ Real.log (1 + x)` lies in `QuasiAdditiveClass ⊤` (with constant `1`) but not in
`LojasiewiczClass`. -/
theorem log_one_add_mem_quasiAdditiveClass_and_not_mem_lojasiewiczClass :
    (fun x : ℝ ↦ Real.log (1 + x)) ∈ QuasiAdditiveClass ⊤ ∧
      (fun x : ℝ ↦ Real.log (1 + x)) ∉ LojasiewiczClass := by
  let ϱ : ℝ → ℝ := fun x ↦ Real.log (1 + x)
  have hderiv : ∀ x : ℝ, 0 < 1 + x → HasDerivAt ϱ (1 + x)⁻¹ x := fun x hx ↦ by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    simpa [ϱ, one_div] using hadd.log hx.ne'
  have hqa : ϱ ∈ QuasiAdditiveClass ⊤ := by
    have hnonneg : ∀ x ∈ klIco ⊤, 0 ≤ ϱ x := fun x hx ↦
      Real.log_nonneg (by linarith [hx.1])
    have hcont : ContinuousOn ϱ (klIco ⊤) := by
      rw [klIco_top]
      refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
      have hx0 : 0 ≤ x := hx
      linarith
    have hconc : ConcaveOn ℝ (klIco ⊤) ϱ := by
      rw [klIco_top]
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp only [ϱ, smul_eq_mul]
      have hx0 : 0 ≤ x := hx
      have hy0 : 0 ≤ y := hy
      have hx1 : 1 + x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
      have hy1 : 1 + y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
      have harg : 1 + (a * x + b * y) = a * (1 + x) + b * (1 + y) := by
        calc 1 + (a * x + b * y) = (a + b) * 1 + (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (1 + x) + b * (1 + y) := by ring
      rw [harg]
      exact strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
    have hcd : ContDiffOn ℝ 1 ϱ (klIoo ⊤) := by
      rw [klIoo_top]
      exact Real.contDiffOn_log.comp (contDiff_const.add contDiff_id).contDiffOn
        fun x hx ↦ by
          have hx0 : 0 < x := hx
          exact ne_of_gt (by linarith)
    have hzero : ϱ 0 = 0 := by simp [ϱ]
    have hpos : ∀ x ∈ klIoo ⊤, 0 < deriv ϱ x := fun x hx ↦ by
      rw [klIoo_top] at hx
      have hx0 : 0 < x := hx
      rw [(hderiv x (by linarith)).deriv]
      positivity
    refine ⟨⟨by simp, hnonneg, hcont, hconc, hcd, hzero, hpos⟩, 1, zero_lt_one,
      fun x hx y hy _ ↦ ?_⟩
    rw [klIoo_top] at hx hy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hdx : deriv ϱ x = (1 + x)⁻¹ := (hderiv x (by linarith)).deriv
    have hdy : deriv ϱ y = (1 + y)⁻¹ := (hderiv y (by linarith)).deriv
    have hdxy : deriv ϱ (x + y) = (1 + (x + y))⁻¹ := (hderiv (x + y) (by linarith)).deriv
    rw [hdxy, hdx, hdy, inv_inv, inv_inv, inv_inv, one_mul]
    linarith
  refine ⟨hqa, ?_⟩
  rintro ⟨c, hc, θ, hθ, heq⟩
  have hderiv_eq : ∀ x > 0, (1 + x)⁻¹ = c * (1 - θ) * x ^ (-θ) := fun x hx ↦ by
    have hev : ϱ =ᶠ[𝓝 x] lojasiewiczFun c θ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ by
        have hy_eq : Real.log (1 + y) = c * y ^ (1 - θ) := heq y hy.le
        change Real.log (1 + y) = lojasiewiczFun c θ y
        rw [hy_eq, lojasiewiczFun_of_nonneg hy.le]
    have hl : deriv ϱ x = (1 + x)⁻¹ := (hderiv x (by linarith)).deriv
    have hr : deriv ϱ x = c * (1 - θ) * x ^ (-θ) := by
      rw [hev.deriv_eq, deriv_lojasiewiczFun hθ.2 hx]
    linarith
  have h1 := hderiv_eq 1 zero_lt_one
  have h2 := hderiv_eq 2 (by norm_num)
  have h4 := hderiv_eq 4 (by norm_num)
  rw [Real.one_rpow, mul_one] at h1
  have hcθ : c * (1 - θ) = (2 : ℝ)⁻¹ := by linarith
  rw [hcθ] at h2 h4
  have h2pow : (2 : ℝ) ^ θ = 3 / 2 := by
    have hpos : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
    rw [Real.rpow_neg (by norm_num)] at h2
    have hm := congrArg (· * (2 : ℝ) ^ θ * 3) h2
    field_simp [hpos.ne'] at hm
    linarith
  have h4pow : (4 : ℝ) ^ θ = 5 / 2 := by
    have hpos : 0 < (4 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
    rw [Real.rpow_neg (by norm_num)] at h4
    have hm := congrArg (· * (4 : ℝ) ^ θ * 5) h4
    field_simp [hpos.ne'] at hm
    linarith
  have h4eq : (4 : ℝ) ^ θ = 9 / 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h2pow]
    norm_num
  linarith

/-- Constant-rescaling inequality for `QuasiAdditiveClass`: for `ϱ ∈ QuasiAdditiveClass η` and
`0 < K`, there exist `M > 0` and `s₀ > 0` such that `(deriv ϱ (K * s))⁻¹ ≤ M * (deriv ϱ s)⁻¹`
for all `s ∈ Set.Ioo 0 s₀`. -/
theorem exists_inv_deriv_mul_le_of_mem_quasiAdditiveClass {η : ℝ≥0∞} {ϱ : ℝ → ℝ} {K : ℝ}
    (h : ϱ ∈ QuasiAdditiveClass η) (hK : 0 < K) :
    ∃ M > 0, ∃ s₀ > 0, ∀ s ∈ Set.Ioo 0 s₀,
      s ∈ klIoo η ∧ K * s ∈ klIoo η ∧ (deriv ϱ (K * s))⁻¹ ≤ M * (deriv ϱ s)⁻¹ := by
  rcases h with ⟨hDes, cRho, hcRho, hqa⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hK_le : K ≤ (2 : ℝ) ^ m := hm.le
  obtain ⟨s₀, hs₀_pos, hs₀_mem⟩ :
      ∃ s₀ > 0, ∀ s ∈ Set.Ioo 0 s₀, (2 : ℝ) ^ m * s ∈ klIoo η := by
    rcases eq_or_ne η ⊤ with rfl | htop
    · refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩
      rw [klIoo_top]
      exact mul_pos h2m_pos hs.1
    · have hr_pos : 0 < η.toReal := ENNReal.toReal_pos hDes.1.ne' htop
      refine ⟨η.toReal / (2 : ℝ) ^ m, div_pos hr_pos h2m_pos, fun s hs ↦ ?_⟩
      rw [← ENNReal.ofReal_toReal htop, klIoo_ofReal]
      refine ⟨mul_pos h2m_pos hs.1, ?_⟩
      calc (2 : ℝ) ^ m * s < (2 : ℝ) ^ m * (η.toReal / (2 : ℝ) ^ m) :=
            mul_lt_mul_of_pos_left hs.2 h2m_pos
        _ = η.toReal := mul_div_cancel₀ _ h2m_pos.ne'
  have hk_mem : ∀ k ≤ m, ∀ s ∈ Set.Ioo 0 s₀, (2 : ℝ) ^ k * s ∈ klIoo η := by
    intro k hk s hs
    have hle : (2 : ℝ) ^ k * s ≤ (2 : ℝ) ^ m * s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hs.1.le
    have hlt_top := (hs₀_mem s hs).2
    refine ⟨mul_pos (by positivity) hs.1, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hle).trans_lt hlt_top
  have hpow : ∀ k ≤ m, ∀ s ∈ Set.Ioo 0 s₀,
      (deriv ϱ ((2 : ℝ) ^ k * s))⁻¹ ≤ (2 * cRho) ^ k * (deriv ϱ s)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro _ s _
      simp
    | succ k ih =>
      intro hk s hs
      have hkm : k ≤ m := Nat.le_of_succ_le hk
      have hu_mem : (2 : ℝ) ^ k * s ∈ klIoo η := hk_mem k hkm s hs
      have h2u_mem : (2 : ℝ) ^ (k + 1) * s ∈ klIoo η := hk_mem (k + 1) hk s hs
      have hadd : (2 : ℝ) ^ (k + 1) * s = (2 : ℝ) ^ k * s + (2 : ℝ) ^ k * s := by ring
      rw [hadd]
      have hdouble := hqa ((2 : ℝ) ^ k * s) hu_mem ((2 : ℝ) ^ k * s) hu_mem
        (hadd ▸ h2u_mem.2)
      have hih := ih hkm s hs
      calc (deriv ϱ ((2 : ℝ) ^ k * s + (2 : ℝ) ^ k * s))⁻¹
          ≤ cRho * ((deriv ϱ ((2 : ℝ) ^ k * s))⁻¹ + (deriv ϱ ((2 : ℝ) ^ k * s))⁻¹) := hdouble
        _ = (2 * cRho) * (deriv ϱ ((2 : ℝ) ^ k * s))⁻¹ := by ring
        _ ≤ (2 * cRho) * ((2 * cRho) ^ k * (deriv ϱ s)⁻¹) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (2 * cRho) ^ (k + 1) * (deriv ϱ s)⁻¹ := by ring
  refine ⟨(2 * cRho) ^ m, by positivity, s₀, hs₀_pos, fun s hs ↦ ?_⟩
  have hs_kl : s ∈ klIoo η := by
    simpa using hk_mem 0 (Nat.zero_le m) s hs
  have hKs_le : K * s ≤ (2 : ℝ) ^ m * s := mul_le_mul_of_nonneg_right hK_le hs.1.le
  have h2ms_kl : (2 : ℝ) ^ m * s ∈ klIoo η := hs₀_mem s hs
  have hKs_kl : K * s ∈ klIoo η :=
    ⟨mul_pos hK hs.1, (ENNReal.ofReal_le_ofReal hKs_le).trans_lt h2ms_kl.2⟩
  have hderiv_anti : deriv ϱ ((2 : ℝ) ^ m * s) ≤ deriv ϱ (K * s) :=
    antitoneOn_deriv_of_mem_desingularizingClass hDes hKs_kl h2ms_kl hKs_le
  have hderiv_pos : 0 < deriv ϱ ((2 : ℝ) ^ m * s) := hDes.2.2.2.2.2.2 _ h2ms_kl
  refine ⟨hs_kl, hKs_kl, (inv_anti₀ hderiv_pos hderiv_anti).trans (hpow m le_rfl s hs)⟩

/-- Smooth Kurdyka--Łojasiewicz inequality at `xBar` on `U` with desingularizing function
`ϱ ∈ DesingularizingClass η`. -/
def SatisfiesKLWithFunAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n))
    (η : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin n))) (ϱ : ℝ → ℝ) : Prop :=
  ϱ ∈ DesingularizingClass η ∧
    ∀ x ∈ U, 0 < |f x - f xBar| → ENNReal.ofReal |f x - f xBar| < η →
      1 ≤ deriv ϱ |f x - f xBar| * ‖gradient f x‖

/-- Defining formula for `SatisfiesKLWithFunAt`. -/
theorem satisfiesKLWithFunAt_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n))
    (η : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin n))) (ϱ : ℝ → ℝ) :
    SatisfiesKLWithFunAt f xBar η U ϱ =
      (ϱ ∈ DesingularizingClass η ∧
        ∀ x ∈ U, 0 < |f x - f xBar| → ENNReal.ofReal |f x - f xBar| < η →
          1 ≤ deriv ϱ |f x - f xBar| * ‖gradient f x‖) := rfl

/-- Simplification equivalence for `SatisfiesKLWithFunAt`. -/
@[simp, grind =]
theorem satisfiesKLWithFunAt_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {η : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))} {ϱ : ℝ → ℝ} :
    SatisfiesKLWithFunAt f xBar η U ϱ ↔
      ϱ ∈ DesingularizingClass η ∧
        ∀ x ∈ U, 0 < |f x - f xBar| → ENNReal.ofReal |f x - f xBar| < η →
          1 ≤ deriv ϱ |f x - f xBar| * ‖gradient f x‖ := Iff.rfl

/-- `f` satisfies the smooth Kurdyka--Łojasiewicz property at `xBar`. -/
def SatisfiesKLAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ : ℝ → ℝ, SatisfiesKLWithFunAt f xBar η U ϱ

/-- Defining formula for `SatisfiesKLAt`. -/
theorem satisfiesKLAt_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    SatisfiesKLAt f xBar =
      (∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ : ℝ → ℝ, SatisfiesKLWithFunAt f xBar η U ϱ) :=
  rfl

/-- Simplification equivalence for `SatisfiesKLAt`. -/
@[simp, grind =]
theorem satisfiesKLAt_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesKLAt f xBar ↔
      ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ : ℝ → ℝ, SatisfiesKLWithFunAt f xBar η U ϱ :=
  Iff.rfl

/-- `f` satisfies the KL inequality at `xBar` with Łojasiewicz exponent `θ ∈ [0, 1)` and explicit
multiplier `c > 0`. -/
def HasKLExponentWithConstAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n))
    (θ c : ℝ) : Prop :=
  θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
    ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, SatisfiesKLWithFunAt f xBar η U (lojasiewiczFun c θ)

/-- Defining formula for `HasKLExponentWithConstAt`. -/
theorem hasKLExponentWithConstAt_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n))
    (θ c : ℝ) :
    HasKLExponentWithConstAt f xBar θ c =
      (θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar,
          SatisfiesKLWithFunAt f xBar η U (lojasiewiczFun c θ)) := rfl

/-- Simplification equivalence for `HasKLExponentWithConstAt`. -/
@[simp, grind =]
theorem hasKLExponentWithConstAt_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} {θ c : ℝ} :
    HasKLExponentWithConstAt f xBar θ c ↔
      θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar,
          SatisfiesKLWithFunAt f xBar η U (lojasiewiczFun c θ) := Iff.rfl

/-- `f` satisfies the KL inequality at `xBar` with Łojasiewicz exponent `θ ∈ [0, 1)`. -/
def HasKLExponentAt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : Prop :=
  ∃ c > 0, HasKLExponentWithConstAt f xBar θ c

/-- Defining formula for `HasKLExponentAt`. -/
theorem hasKLExponentAt_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasKLExponentAt f xBar θ = (∃ c > 0, HasKLExponentWithConstAt f xBar θ c) := rfl

/-- Simplification equivalence for `HasKLExponentAt`. -/
@[simp, grind =]
theorem hasKLExponentAt_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} {θ : ℝ} :
    HasKLExponentAt f xBar θ ↔ ∃ c > 0, HasKLExponentWithConstAt f xBar θ c := Iff.rfl

/-- Equivalence between `HasKLExponentWithConstAt` and the explicit Łojasiewicz power inequality
`|f x - f xBar| ^ θ ≤ c * (1 - θ) * ‖gradient f x‖`. -/
theorem hasKLExponentWithConstAt_iff_ineq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} {θ c : ℝ} :
    HasKLExponentWithConstAt f xBar θ c ↔
      θ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar,
          ∀ x ∈ U, 0 < |f x - f xBar| → ENNReal.ofReal |f x - f xBar| < η →
            |f x - f xBar| ^ θ ≤ c * (1 - θ) * ‖gradient f x‖ := by
  constructor
  · rintro ⟨hθ, hc, η, hη, U, hU, _, hkl⟩
    refine ⟨hθ, hc, η, hη, U, hU, fun x hx hpos hlt ↦ ?_⟩
    have hineq := hkl x hx hpos hlt
    rw [deriv_lojasiewiczFun hθ.2 hpos] at hineq
    have hpow_pos : 0 < |f x - f xBar| ^ θ := Real.rpow_pos_of_pos hpos θ
    have hmul := mul_le_mul_of_nonneg_left hineq hpow_pos.le
    have hcancel : |f x - f xBar| ^ θ * |f x - f xBar| ^ (-θ) = 1 := by
      rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
    calc |f x - f xBar| ^ θ
        = |f x - f xBar| ^ θ * 1 := (mul_one _).symm
      _ ≤ |f x - f xBar| ^ θ * (c * (1 - θ) * |f x - f xBar| ^ (-θ) * ‖gradient f x‖) := hmul
      _ = (|f x - f xBar| ^ θ * |f x - f xBar| ^ (-θ)) * (c * (1 - θ) * ‖gradient f x‖) := by
          ring
      _ = c * (1 - θ) * ‖gradient f x‖ := by rw [hcancel, one_mul]
  · rintro ⟨hθ, hc, η, hη, U, hU, hineq⟩
    refine ⟨hθ, hc, η, hη, U, hU,
      lojasiewiczClass_subset_desingularizingClass hη (lojasiewiczFun_mem_lojasiewiczClass hc hθ),
      fun x hx hpos hlt ↦ ?_⟩
    rw [deriv_lojasiewiczFun hθ.2 hpos]
    have hneg_pos : 0 < |f x - f xBar| ^ (-θ) := Real.rpow_pos_of_pos hpos (-θ)
    have hmul := mul_le_mul_of_nonneg_left (hineq x hx hpos hlt) hneg_pos.le
    have hcancel : |f x - f xBar| ^ (-θ) * |f x - f xBar| ^ θ = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc 1 = |f x - f xBar| ^ (-θ) * |f x - f xBar| ^ θ := hcancel.symm
      _ ≤ |f x - f xBar| ^ (-θ) * (c * (1 - θ) * ‖gradient f x‖) := hmul
      _ = c * (1 - θ) * |f x - f xBar| ^ (-θ) * ‖gradient f x‖ := by ring

/-- If `f` has KL exponent `θ` at `xBar` and `θ < τ < 1`, then
`HasKLExponentWithConstAt f xBar τ c'` holds for every `c' > 0` (by shrinking `η`). -/
theorem HasKLExponentAt.hasKLExponentWithConstAt_of_lt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {θ τ c' : ℝ} (h : HasKLExponentAt f xBar θ) (hθτ : θ < τ) (hτ : τ < 1) (hc' : 0 < c') :
    HasKLExponentWithConstAt f xBar τ c' := by
  rcases h with ⟨c, -, hconst⟩
  obtain ⟨hθ, hc, η, hη, U, hU, hineq⟩ := hasKLExponentWithConstAt_iff_ineq.1 hconst
  have hτ_mem : τ ∈ Set.Ico (0 : ℝ) 1 := ⟨hθ.1.trans hθτ.le, hτ⟩
  have hA_pos : 0 < c * (1 - θ) := mul_pos hc (sub_pos.2 hθ.2)
  have hB_pos : 0 < c' * (1 - τ) := mul_pos hc' (sub_pos.2 hτ)
  have hdiff_pos : 0 < τ - θ := sub_pos.2 hθτ
  let δ : ℝ := (c' * (1 - τ) / (c * (1 - θ))) ^ (1 / (τ - θ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  refine hasKLExponentWithConstAt_iff_ineq.2
    ⟨hτ_mem, hc', min η (ENNReal.ofReal δ), lt_min hη (ENNReal.ofReal_pos.2 hδ_pos),
      U, hU, fun x hx hpos hlt ↦ ?_⟩
  have hltη : ENNReal.ofReal |f x - f xBar| < η := lt_of_lt_of_le hlt (min_le_left _ _)
  have hltδ_enn : ENNReal.ofReal |f x - f xBar| < ENNReal.ofReal δ :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  have hltδ : |f x - f xBar| < δ := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).1 hltδ_enn
  have hpow_le : |f x - f xBar| ^ (τ - θ) ≤ δ ^ (τ - θ) :=
    Real.rpow_le_rpow hpos.le hltδ.le hdiff_pos.le
  have hδ_eq : δ ^ (τ - θ) = c' * (1 - τ) / (c * (1 - θ)) := by
    dsimp [δ]
    rw [one_div, Real.rpow_inv_rpow (div_pos hB_pos hA_pos).le hdiff_pos.ne']
  have hθ_ineq := hineq x hx hpos hltη
  calc |f x - f xBar| ^ τ
      = |f x - f xBar| ^ (τ - θ) * |f x - f xBar| ^ θ := by
          rw [← Real.rpow_add hpos, sub_add_cancel]
    _ ≤ (c' * (1 - τ) / (c * (1 - θ))) * |f x - f xBar| ^ θ := by
          rw [← hδ_eq]
          exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hpos.le θ)
    _ ≤ (c' * (1 - τ) / (c * (1 - θ))) * (c * (1 - θ) * ‖gradient f x‖) :=
          mul_le_mul_of_nonneg_left hθ_ineq (div_pos hB_pos hA_pos).le
    _ = c' * (1 - τ) * ‖gradient f x‖ := by
          field_simp [hc.ne', (sub_pos.2 hθ.2).ne']

/-- Monotonicity of KL exponents: if `f` has KL exponent `θ` at `xBar`, then it has KL exponent
`τ` for every `θ ≤ τ < 1`. -/
theorem HasKLExponentAt.mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {θ τ : ℝ} (h : HasKLExponentAt f xBar θ) (hle : θ ≤ τ) (hτ : τ < 1) :
    HasKLExponentAt f xBar τ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h
  · exact ⟨1, zero_lt_one, h.hasKLExponentWithConstAt_of_lt hlt hτ zero_lt_one⟩

end KLClasses

/-! ### Accumulation Points, Critical Points, and Assumption 2.3 -/

section AccumAndB

/-- The set of accumulation (cluster) points of a sequence `x : ℕ → EuclideanSpace ℝ (Fin n)`. -/
def accumPointSet {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xBar | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun ℓ ↦ x (φ ℓ)) Filter.atTop (𝓝 xBar)}

/-- Membership characterization for `accumPointSet`. -/
theorem mem_accumPointSet_iff {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    xBar ∈ accumPointSet x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun ℓ ↦ x (φ ℓ)) Filter.atTop (𝓝 xBar) :=
  Iff.rfl

/-- The set of critical (stationary) points `{x | gradient f x = 0}` of `f`. -/
def critSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | gradient f x = 0}

/-- Membership characterization for `critSet`. -/
@[simp, grind =]
theorem mem_critSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ critSet f ↔ gradient f x = 0 := Iff.rfl

/-- Characterization of `accumPointSet x` via `MapClusterPt`. -/
theorem mem_accumPointSet_iff_mapClusterPt {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    xBar ∈ accumPointSet x ↔ MapClusterPt xBar Filter.atTop x := by
  constructor
  · rintro ⟨φ, hφ, ht⟩
    exact (ht.mapClusterPt).of_comp hφ.tendsto_atTop
  · intro h
    exact h.tendsto_subseq

/-- The accumulation point set `accumPointSet x` is closed. -/
theorem isClosed_accumPointSet {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsClosed (accumPointSet x) := by
  have heq : accumPointSet x = {xBar | ClusterPt xBar (Filter.map x Filter.atTop)} := by
    ext xBar
    exact mem_accumPointSet_iff_mapClusterPt
  rw [heq]
  exact isClosed_setOfPred_clusterPt

/-- Shifting a sequence by `k` does not change its accumulation point set. -/
theorem accumPointSet_shift {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    accumPointSet (fun t ↦ x (t + k)) = accumPointSet x := by
  ext xBar
  simp only [mem_accumPointSet_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop]
  constructor <;> intro h s hs N
  · obtain ⟨t, _, ht⟩ := h s hs N
    exact ⟨t + k, by omega, ht⟩
  · obtain ⟨m, hm, hms⟩ := h s hs (N + k)
    refine ⟨m - k, by omega, ?_⟩
    simpa [Nat.sub_add_cancel (by omega : k ≤ m)] using hms

/-- Assumption (B.1): the iterate sequence `{x^t}_{t ≥ 1}` is bounded. -/
def SatisfiesAssumptionB1 {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Bornology.IsBounded (Set.range fun t : ℕ ↦ x (t + 1))

/-- Defining formula for `SatisfiesAssumptionB1`. -/
theorem satisfiesAssumptionB1_def {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesAssumptionB1 x = Bornology.IsBounded (Set.range fun t : ℕ ↦ x (t + 1)) := rfl

/-- Simplification equivalence for `SatisfiesAssumptionB1`. -/
@[simp, grind =]
theorem satisfiesAssumptionB1_iff {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesAssumptionB1 x ↔ Bornology.IsBounded (Set.range fun t : ℕ ↦ x (t + 1)) := Iff.rfl

/-- `SatisfiesAssumptionB1 x` is equivalent to boundedness of the full range `Set.range x`. -/
theorem satisfiesAssumptionB1_iff_isBounded_range {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesAssumptionB1 x ↔ Bornology.IsBounded (Set.range x) := by
  have heq : Set.range x = insert (x 0) (Set.range fun t : ℕ ↦ x (t + 1)) := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨t, rfl⟩
      cases t with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, rfl⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨k + 1, rfl⟩
  rw [satisfiesAssumptionB1_iff, heq, Bornology.isBounded_insert]

/-- Boundedness of iterates is invariant under shifting the sequence index by `k`. -/
theorem satisfiesAssumptionB1_shift {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    SatisfiesAssumptionB1 (fun t ↦ x (t + k)) ↔ SatisfiesAssumptionB1 x := by
  rw [satisfiesAssumptionB1_iff_isBounded_range, satisfiesAssumptionB1_iff_isBounded_range]
  have heq : Set.range x = (x '' (Finset.range k : Set ℕ)) ∪ Set.range (fun t ↦ x (t + k)) := by
    ext y
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t < k
      · exact Or.inl ⟨t, ht, rfl⟩
      · refine Or.inr ⟨t - k, ?_⟩
        rw [Nat.sub_add_cancel (not_lt.1 ht)]
    · rintro (⟨t, _, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨t, rfl⟩
      · exact ⟨t + k, rfl⟩
  have hfin : Bornology.IsBounded (x '' (Finset.range k : Set ℕ)) :=
    ((Finset.finite_toSet (Finset.range k)).image x).isBounded
  exact ⟨fun h ↦ by rw [heq]; exact hfin.union h,
    fun h ↦ h.subset (by rw [heq]; exact Set.subset_union_right)⟩

/-- Assumption (B.2): at every accumulation point `xBar ∈ accumPointSet x`, `f` satisfies the KL
inequality with a quasi-additive desingularizing function `ϱ ∈ QuasiAdditiveClass η`. -/
def SatisfiesAssumptionB2 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xBar ∈ accumPointSet x,
    ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ QuasiAdditiveClass η,
      SatisfiesKLWithFunAt f xBar η U ϱ

/-- Defining formula for `SatisfiesAssumptionB2`. -/
theorem satisfiesAssumptionB2_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesAssumptionB2 f x =
      (∀ xBar ∈ accumPointSet x,
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ QuasiAdditiveClass η,
          SatisfiesKLWithFunAt f xBar η U ϱ) := rfl

/-- Simplification equivalence for `SatisfiesAssumptionB2`. -/
@[simp, grind =]
theorem satisfiesAssumptionB2_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesAssumptionB2 f x ↔
      ∀ xBar ∈ accumPointSet x,
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ QuasiAdditiveClass η,
          SatisfiesKLWithFunAt f xBar η U ϱ := Iff.rfl

/-- Assumption (B.3): at every accumulation point `xBar ∈ accumPointSet x`, `f` satisfies the KL
inequality with a Łojasiewicz desingularizing function `ϱ ∈ LojasiewiczClass`. -/
def SatisfiesAssumptionB3 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xBar ∈ accumPointSet x,
    ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
      SatisfiesKLWithFunAt f xBar η U ϱ

/-- Defining formula for `SatisfiesAssumptionB3`. -/
theorem satisfiesAssumptionB3_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesAssumptionB3 f x =
      (∀ xBar ∈ accumPointSet x,
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
          SatisfiesKLWithFunAt f xBar η U ϱ) := rfl

/-- Simplification equivalence for `SatisfiesAssumptionB3`. -/
@[simp, grind =]
theorem satisfiesAssumptionB3_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesAssumptionB3 f x ↔
      ∀ xBar ∈ accumPointSet x,
        ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
          SatisfiesKLWithFunAt f xBar η U ϱ := Iff.rfl

/-- Assumption (B.3) implies Assumption (B.2). -/
theorem SatisfiesAssumptionB3.satisfiesAssumptionB2 {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesAssumptionB3 f x) : SatisfiesAssumptionB2 f x := by
  intro xBar hxBar
  obtain ⟨η, hη, U, hU, ϱ, hϱL, hKL⟩ := h xBar hxBar
  exact ⟨η, hη, U, hU, ϱ, lojasiewiczClass_subset_quasiAdditiveClass hη hϱL, hKL⟩

/-- Assumption (B.3) holds if and only if `f` has a KL exponent `θ` at every accumulation point
`xBar ∈ accumPointSet x`. -/
theorem satisfiesAssumptionB3_iff_forall_exists_hasKLExponentAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesAssumptionB3 f x ↔
      ∀ xBar ∈ accumPointSet x, ∃ θ : ℝ, HasKLExponentAt f xBar θ := by
  constructor
  · intro h xBar hxBar
    obtain ⟨η, hη, U, hU, ϱ, ⟨c, hc, θ, hθ, hϱ_eq⟩, hDes, hkl⟩ := h xBar hxBar
    refine ⟨θ, c, hc, hθ, hc, η, hη, U, hU,
      lojasiewiczClass_subset_desingularizingClass hη (lojasiewiczFun_mem_lojasiewiczClass hc hθ),
      fun y hy hpos hlt ↦ ?_⟩
    have hev : ϱ =ᶠ[𝓝 |f y - f xBar|] lojasiewiczFun c θ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hpos) fun w hw ↦ by
        rw [hϱ_eq w hw.le, lojasiewiczFun_of_nonneg hw.le]
    rw [← hev.deriv_eq]
    exact hkl y hy hpos hlt
  · intro h xBar hxBar
    obtain ⟨θ, c, hc, hθ, _, η, hη, U, hU, hkl⟩ := h xBar hxBar
    exact ⟨η, hη, U, hU, lojasiewiczFun c θ, lojasiewiczFun_mem_lojasiewiczClass hc hθ, hkl⟩

end AccumAndB

end Papers.arxiv_2110_04926

end
