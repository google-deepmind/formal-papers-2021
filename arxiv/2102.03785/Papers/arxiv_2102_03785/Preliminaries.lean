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

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.Optimization.SupportVectorMachine.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Preliminaries: Support Vector Machines and Differential Privacy Mechanisms

This module formalizes Section 2 of Rami Mochaourab, Sugandh Sinha, Stanley Greenstein, and
Panagiotis Papapetrou, *"Robust Explanations for Private Support Vector Machines"*
(`arXiv:2102.03785v2`):

1. **Dataset and SVM Classification (Section 2.1)**:
   - Binary class labels $y_i \in \{-1, 1\}$ (`IsBinaryLabel`), feature vectors
     $\boldsymbol{x}_i \in \mathbb{R}^L$ (`EuclideanSpace ℝ (Fin L)`), training samples
     $(\boldsymbol{x}_i, y_i)$ (Eq. (1)), and finite-dimensional feature mappings
     $\phi : \mathbb{R}^L \to \mathbb{R}^F$ (`EuclideanSpace ℝ (Fin F)`).
   - Canonical reuse of `Optimization.hingeLoss`, `Optimization.svmScore`,
     `Optimization.svmBinaryPredict`, `Optimization.svmPrimalObj`, and
     `Optimization.svmKernelWeight` from `PaperLib.Optimization.SupportVectorMachine.Basic`
     specialized to the paper's zero-bias SVM with penalty $C / n$:
     classifier score $f_\phi(\boldsymbol{x}, \boldsymbol{w}) := \phi(\boldsymbol{x})^\top
     \boldsymbol{w}$ (`svmScore`, Eq. (3)), hinge-loss positive part $[a]_+ := \max\{0, a\}$
     (`hingePart`), primal hinge-loss SVM objective (`svmPrimalObj`, Eq. (2)), convexity, and
     existence and uniqueness of the optimal primal weight vector $\boldsymbol{w}^*$
     (`IsPrimalOptimal`, `existsUnique_isPrimalOptimal`).
   - The binary classification function $h_\phi(\boldsymbol{x}, \boldsymbol{w}) :=
     \mathrm{sign}[f_\phi(\boldsymbol{x}, \boldsymbol{w})]$ (`svmSign`, `svmClassify`, Eq. (4)).
   - The dual SVM objective (`svmDualObj`, `svmDualKernelObj`, Eq. (5a)), box constraint
     $0 \le \alpha_i \le C / n$ (`IsDualFeasible`, Eq. (5b)), dual optimality and existence of a
     dual maximizer (`IsDualOptimal`, `exists_isDualOptimal`), primal-from-dual weight
     reconstruction $\boldsymbol{w}^* = \sum_{i=1}^n \alpha_i^* y_i \phi(\boldsymbol{x}_i)$
     (`svmWeightsOfDual`, Eq. (6)), kernel equivalence, weak duality (`svmDualObj_le_svmPrimalObj`),
     and strong duality / primal optimality recovery (`svmDualObj_eq_svmPrimalObj_of_isDualOptimal`,
     `isPrimalOptimal_svmWeightsOfDual_of_isDualOptimal`,
     `eq_svmWeightsOfDual_of_isPrimalOptimal_of_isDualOptimal`).
2. **Privacy-Preserving Mechanism for SVM (Section 2.2)**:
   - Measure-theoretic $\beta$-differential privacy (`IsSvmDifferentiallyPrivate`, Eq. (7)) on
     neighboring binary-labeled datasets (`InformationTheory.AdjacentDatasets`) via
     `InformationTheory.IsDifferentiallyPrivate`.
   - End-to-end $\ell_2$-sensitivity bound
     $\|\boldsymbol{w}^*(\mathcal{D}_1) - \boldsymbol{w}^*(\mathcal{D}_2)\| \le 2 C \kappa / n \le
     4 C \kappa / n$ proved directly from primal SVM optimality via $1$-strong convexity and
     $1$-Lipschitzness of the hinge loss (`norm_sub_le_of_isPrimalOptimal_adjacent`).
   - The additive i.i.d. Laplace weight-perturbation mechanism $\tilde{\boldsymbol{w}} =
     \boldsymbol{w}^* + \boldsymbol{\mu}$ with $\mu_i \sim \mathrm{Lap}(0, \lambda)$
     (`privateSvmMechanism`, Eq. (8)–(9)) represented by
     `InformationTheory.laplaceEuclideanMeasure`, together with the Rubinstein et al. (2012,
     Theorem 10) differential privacy guarantee under $\lambda \ge 4 C \kappa \sqrt{F} / (\beta n)$
     (Eq. (10)) proved directly from primal SVM optimality
     (`isSvmDifferentiallyPrivate_privateSvm`).
   - The $(\epsilon, \delta)$-useful mechanism condition (`IsUsefulMechanism`, Eq. (11), with
     supremum characterization `sSup_image_abs_svmScore_sub_le_iff`) and the Rubinstein et al.
     (2012, Theorem 11) probabilistic accuracy theorem under
     $0 < \lambda \le \frac{\epsilon}{2 \Phi (F - \ln \delta)}$.

## Main declarations

- `Papers.«arxiv-2102.03785».IsBinaryLabel`
- `Papers.«arxiv-2102.03785».hingePart`
- `Papers.«arxiv-2102.03785».svmScore`
- `Papers.«arxiv-2102.03785».svmPrimalObj`
- `Papers.«arxiv-2102.03785».IsPrimalOptimal`
- `Papers.«arxiv-2102.03785».existsUnique_isPrimalOptimal`
- `Papers.«arxiv-2102.03785».convexOn_svmPrimalObj`
- `Papers.«arxiv-2102.03785».svmSign`
- `Papers.«arxiv-2102.03785».svmClassify`
- `Papers.«arxiv-2102.03785».svmDualObj`
- `Papers.«arxiv-2102.03785».svmDualKernelObj`
- `Papers.«arxiv-2102.03785».IsDualFeasible`
- `Papers.«arxiv-2102.03785».IsDualOptimal`
- `Papers.«arxiv-2102.03785».exists_isDualOptimal`
- `Papers.«arxiv-2102.03785».svmWeightsOfDual`
- `Papers.«arxiv-2102.03785».svmDualObj_le_svmPrimalObj`
- `Papers.«arxiv-2102.03785».svmDualObj_eq_svmPrimalObj_of_isDualOptimal`
- `Papers.«arxiv-2102.03785».isPrimalOptimal_svmWeightsOfDual_of_isDualOptimal`
- `Papers.«arxiv-2102.03785».eq_svmWeightsOfDual_of_isPrimalOptimal_of_isDualOptimal`
- `Papers.«arxiv-2102.03785».IsSvmDifferentiallyPrivate`
- `Papers.«arxiv-2102.03785».privateSvmMechanism`
- `Papers.«arxiv-2102.03785».norm_sub_le_of_isPrimalOptimal_adjacent`
- `Papers.«arxiv-2102.03785».isSvmDifferentiallyPrivate_privateSvm`
- `Papers.«arxiv-2102.03785».IsUsefulMechanism`
- `Papers.«arxiv-2102.03785».isUsefulMechanism_laplaceEuclideanMeasure`

## Source correspondence

- Eq. (1), `\label{eq:svm}` Eq. (2) (`paper.tex:138-148`): `hingePart`, `svmPrimalObj`,
  `IsPrimalOptimal`, `convexOn_svmPrimalObj`, `existsUnique_isPrimalOptimal`
- `\label{eq:f}` Eq. (3) (`paper.tex:152-154`): `svmScore`, `svmScore_def`
- `\label{eq:h}` Eq. (4) (`paper.tex:158-160`): `svmSign`, `svmClassify`,
  `isBinaryLabel_svmClassify`
- `\label{eq:dual}`, `\label{eq:dual_obj}` Eq. (5a)–(5b) (`paper.tex:163-167`): `svmDualObj`,
  `svmDualKernelObj`, `IsDualFeasible`, `IsDualOptimal`, `exists_isDualOptimal`,
  `svmDualKernelObj_eq_svmDualObj`
- Eq. (6) (`paper.tex:170-172`): `svmWeightsOfDual`, `norm_sq_svmWeightsOfDual`,
  `svmDualObj_eq_sum_sub_half_norm_sq`, `svmDualObj_le_svmPrimalObj`,
  `svmDualObj_eq_svmPrimalObj_of_isDualOptimal`,
  `isPrimalOptimal_svmWeightsOfDual_of_isDualOptimal`,
  `eq_svmWeightsOfDual_of_isPrimalOptimal_of_isDualOptimal`
- `\label{def:privacy}` Eq. (7) (`paper.tex:182-184`): `IsSvmDifferentiallyPrivate`,
  `isSvmDifferentiallyPrivate_iff`
- `\label{eq:privacy_mechanism}` Eq. (8), `\label{eq:mu}` Eq. (9), Eq. (10) (`paper.tex:188-197`):
  `privateSvmMechanism`, `l1_le_sqrt_mul_l2`, `norm_sub_le_of_isPrimalOptimal_adjacent`,
  `isSvmDifferentiallyPrivate_privateSvm`
- `\label{eq:useful_mechanism}` Eq. (11) (`paper.tex:204-206`): `IsUsefulMechanism`,
  `sSup_image_abs_svmScore_sub_le_iff`, `abs_svmScore_sub_le_of_coord_bound`,
  `isUsefulMechanism_laplaceEuclideanMeasure`

## Formalization notes

None in Section 2. See `README.md#formalization-notes` for Section 3.1 errata.
-/

public section

namespace Papers.arxiv_2102_03785

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Section 2.1: Dataset and SVM Classification -/

/-- A real scalar `y` is a binary class label if $y \in \{-1, 1\}$ (`paper.tex:141`). -/
def IsBinaryLabel (y : ℝ) : Prop :=
  y = -1 ∨ y = 1

/-- Definitional expansion of `IsBinaryLabel y`. -/
theorem isBinaryLabel_def (y : ℝ) : IsBinaryLabel y ↔ y = -1 ∨ y = 1 :=
  Iff.rfl

/-- Characterization of `IsBinaryLabel y`. -/
@[simp, grind =]
theorem isBinaryLabel_iff {y : ℝ} : IsBinaryLabel y ↔ y = -1 ∨ y = 1 :=
  Iff.rfl

/-- `-1` is a binary class label. -/
theorem isBinaryLabel_neg_one : IsBinaryLabel (-1) := Or.inl rfl

/-- `1` is a binary class label. -/
theorem isBinaryLabel_one : IsBinaryLabel 1 := Or.inr rfl

/-- Any binary class label $y \in \{-1, 1\}$ has unit square $y^2 = 1$. -/
theorem IsBinaryLabel.sq_eq_one {y : ℝ} (hy : IsBinaryLabel y) : y ^ 2 = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Any binary class label $y \in \{-1, 1\}$ has unit absolute value $|y| = 1$. -/
theorem IsBinaryLabel.abs_eq_one {y : ℝ} (hy : IsBinaryLabel y) : |y| = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Any binary class label $y \in \{-1, 1\}$ is nonzero. -/
theorem IsBinaryLabel.ne_zero {y : ℝ} (hy : IsBinaryLabel y) : y ≠ 0 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Negating a binary class label produces a binary class label. -/
theorem IsBinaryLabel.neg {y : ℝ} (hy : IsBinaryLabel y) : IsBinaryLabel (-y) := by
  rcases hy with rfl | rfl
  · exact Or.inr (by norm_num)
  · exact Or.inl (by norm_num)

/-- Positive part $[a]_+ := \max\{0, a\}$ used in the SVM hinge loss (`paper.tex:145-147`). -/
noncomputable def hingePart (a : ℝ) : ℝ :=
  Optimization.hingeLoss (1 - a)

/-- Definitional expansion of `hingePart a`. -/
theorem hingePart_def (a : ℝ) : hingePart a = max 0 a := by
  rw [hingePart, Optimization.hingeLoss_def, sub_sub_cancel]

/-- Simp evaluation of `hingePart a`. -/
@[simp, grind =]
theorem hingePart_apply (a : ℝ) : hingePart a = max 0 a :=
  hingePart_def a

/-- Connection between `hingePart (1 - m)` and canonical `Optimization.hingeLoss m`. -/
theorem hingePart_one_sub (m : ℝ) : hingePart (1 - m) = Optimization.hingeLoss m := by
  rw [hingePart_def, Optimization.hingeLoss_def]

/-- The hinge positive part $[a]_+$ is nonnegative for all $a \in \mathbb{R}$. -/
theorem hingePart_nonneg (a : ℝ) : 0 ≤ hingePart a := by
  rw [hingePart_def]
  exact le_max_left 0 a

/-- The hinge positive part dominates the identity: $a \le [a]_+$. -/
theorem le_hingePart (a : ℝ) : a ≤ hingePart a := by
  rw [hingePart_def]
  exact le_max_right 0 a

/-- The SVM classifier score $f_\phi(\boldsymbol{x}, \boldsymbol{w}) :=
\phi(\boldsymbol{x})^\top \boldsymbol{w}$ (`\label{eq:f}`, Eq. (3)), instantiated from the
canonical `Optimization.svmScore` with zero bias. -/
noncomputable def svmScore {L F : ℕ} (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) : ℝ :=
  Optimization.svmScore w 0 (φ x)

/-- Definitional expansion of `svmScore φ x w`. -/
theorem svmScore_def {L F : ℕ} (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) :
    svmScore φ x w = ⟪φ x, w⟫ := by
  rw [svmScore, Optimization.svmScore_apply, add_zero, real_inner_comm]

/-- Simp evaluation of `svmScore φ x w`. -/
@[simp, grind =]
theorem svmScore_apply {L F : ℕ} (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) :
    svmScore φ x w = ⟪φ x, w⟫ :=
  svmScore_def φ x w

/-- Linearity of `svmScore` in the weight vector: addition. -/
theorem svmScore_add_right {L F : ℕ} (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w₁ w₂ : EuclideanSpace ℝ (Fin F)) :
    svmScore φ x (w₁ + w₂) = svmScore φ x w₁ + svmScore φ x w₂ := by
  simp [inner_add_right]

/-- Linearity of `svmScore` in the weight vector: subtraction. -/
theorem svmScore_sub_right {L F : ℕ} (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w₁ w₂ : EuclideanSpace ℝ (Fin F)) :
    svmScore φ x (w₁ - w₂) = svmScore φ x w₁ - svmScore φ x w₂ := by
  simp [inner_sub_right]

/-- Linearity of `svmScore` in the weight vector: scalar multiplication. -/
theorem svmScore_smul_right {L F : ℕ} (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (c : ℝ) (w : EuclideanSpace ℝ (Fin F)) :
    svmScore φ x (c • w) = c * svmScore φ x w := by
  simp [inner_smul_right]

/-- The primal hinge-loss SVM objective
$\frac{1}{2}\|\boldsymbol{w}\|^2 + \frac{C}{n}\sum_{i=1}^n [1 - y_i f_\phi(\boldsymbol{x}_i,
\boldsymbol{w})]_+$ (`\label{eq:svm}`, Eq. (2)), instantiated from canonical
`Optimization.svmPrimalObj` with zero bias and regularization $C / n$. -/
noncomputable def svmPrimalObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ)
    (w : EuclideanSpace ℝ (Fin F)) : ℝ :=
  Optimization.svmPrimalObj (C / (n : ℝ)) (fun i ↦ φ (D i).1) (fun i ↦ (D i).2) (w, 0)

/-- Definitional expansion of `svmPrimalObj`. -/
theorem svmPrimalObj_def {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ)
    (w : EuclideanSpace ℝ (Fin F)) :
    svmPrimalObj φ D C w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        (C / (n : ℝ)) * ∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w) := by
  rw [svmPrimalObj, Optimization.svmPrimalObj_pair]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hingePart_one_sub, svmScore]

/-- Predicate expressing that `wStar` is an optimal solution to the primal SVM problem
(`\label{eq:svm}`, Eq. (2), `paper.tex:153`). -/
def IsPrimalOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ)
    (wStar : EuclideanSpace ℝ (Fin F)) : Prop :=
  IsMinOn (svmPrimalObj φ D C) Set.univ wStar

/-- Characterization of `IsPrimalOptimal`. -/
@[simp, grind =]
theorem isPrimalOptimal_iff {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ)
    (wStar : EuclideanSpace ℝ (Fin F)) :
    IsPrimalOptimal φ D C wStar ↔ ∀ w, svmPrimalObj φ D C wStar ≤ svmPrimalObj φ D C w := by
  simp [IsPrimalOptimal, isMinOn_univ_iff]

/-- For $C \ge 0$, the primal SVM objective `svmPrimalObj φ D C` is nonnegative everywhere. -/
theorem svmPrimalObj_nonneg {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} (hC : 0 ≤ C)
    (w : EuclideanSpace ℝ (Fin F)) :
    0 ≤ svmPrimalObj φ D C w := by
  rw [svmPrimalObj_def]
  refine add_nonneg (mul_nonneg (by norm_num) (sq_nonneg ‖w‖)) ?_
  exact mul_nonneg (div_nonneg hC (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hingePart_nonneg _)

/-- Continuity of the primal SVM objective `svmPrimalObj φ D C` in $\boldsymbol{w}$. -/
theorem continuous_svmPrimalObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ) :
    Continuous (svmPrimalObj φ D C) := by
  have hfun : svmPrimalObj φ D C = fun w ↦
      (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        (C / (n : ℝ)) * ∑ i : Fin n, Optimization.hingeLoss ((D i).2 * ⟪φ (D i).1, w⟫) := by
    funext w
    rw [svmPrimalObj_def]
    simp_rw [hingePart_one_sub, svmScore_apply]
  rw [hfun]
  refine (continuous_const.mul (continuous_norm.pow 2)).add (continuous_const.mul ?_)
  have hi : ∀ i : Fin n, Continuous fun w : EuclideanSpace ℝ (Fin F) ↦
      Optimization.hingeLoss ((D i).2 * ⟪φ (D i).1, w⟫) := fun i ↦
    Optimization.continuous_hingeLoss.comp
      (continuous_const.mul (continuous_const.inner continuous_id))
  fun_prop

/-- Each single-sample hinge-loss term $\boldsymbol{w} \mapsto [1 - y f_\phi(\boldsymbol{x},
\boldsymbol{w})]_+$ is convex on $\mathbb{R}^F$. -/
theorem convexOn_hingePart_svmScore {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin F) ↦
      hingePart (1 - y * svmScore φ x w)) := by
  refine ⟨convex_univ, ?_⟩
  intro w₁ _ w₂ _ a b ha hb hab
  simp only [hingePart_one_sub, svmScore_apply, smul_eq_mul]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hlin : y * (a * ⟪φ x, w₁⟫ + b * ⟪φ x, w₂⟫) =
      a • (y * ⟪φ x, w₁⟫) + b • (y * ⟪φ x, w₂⟫) := by
    simp only [smul_eq_mul]
    ring
  rw [hlin]
  exact Optimization.convexOn_hingeLoss.2 trivial trivial ha hb hab

/-- For $C \ge 0$, the primal SVM objective `svmPrimalObj φ D C` (`\label{eq:svm}`, Eq. (2)) is
convex on $\mathbb{R}^F$. -/
theorem convexOn_svmPrimalObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ConvexOn ℝ Set.univ (svmPrimalObj φ D C) := by
  have hbase := Optimization.convexOn_svmPrimalObj (div_nonneg hC (Nat.cast_nonneg n))
    (fun i : Fin n ↦ φ (D i).1) (fun i : Fin n ↦ (D i).2)
  refine ⟨convex_univ, ?_⟩
  intro w₁ _ w₂ _ a b ha hb hab
  have hpair : a • (w₁, (0 : ℝ)) + b • (w₂, (0 : ℝ)) = (a • w₁ + b • w₂, (0 : ℝ)) := by
    ext <;> simp
  have hstep := hbase.2 (Set.mem_univ (w₁, (0 : ℝ))) (Set.mem_univ (w₂, (0 : ℝ))) ha hb hab
  rw [hpair] at hstep
  exact hstep

/-- Quadratic strong-convexity identity for $\frac{1}{2}\|\cdot\|^2$:
$\frac{1}{2}\|(1-t)w_1 + t w_2\|^2 = (1-t)\frac{1}{2}\|w_1\|^2 + t\frac{1}{2}\|w_2\|^2 -
\frac{1}{2} t(1-t)\|w_1 - w_2\|^2$. -/
private lemma half_norm_sq_convex_comb {F : ℕ}
    (w₁ w₂ : EuclideanSpace ℝ (Fin F)) (t : ℝ) :
    (1 / 2 : ℝ) * ‖(1 - t) • w₁ + t • w₂‖ ^ 2 =
      (1 - t) * ((1 / 2 : ℝ) * ‖w₁‖ ^ 2) + t * ((1 / 2 : ℝ) * ‖w₂‖ ^ 2) -
        (1 / 2 : ℝ) * t * (1 - t) * ‖w₁ - w₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Quadratic growth at a primal SVM minimizer: for $C \ge 0$, any optimal $\boldsymbol{w}_1$
(`IsPrimalOptimal φ D C w₁`), and any $\boldsymbol{w}_2 \in \mathbb{R}^F$,
$\frac{1}{2}\|\boldsymbol{w}_1 - \boldsymbol{w}_2\|^2 \le J(\boldsymbol{w}_2) -
J(\boldsymbol{w}_1)$. -/
theorem half_norm_sub_sq_le_svmPrimalObj_sub {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} (hC : 0 ≤ C)
    {w₁ : EuclideanSpace ℝ (Fin F)} (hw₁ : IsPrimalOptimal φ D C w₁)
    (w₂ : EuclideanSpace ℝ (Fin F)) :
    (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2 ≤ svmPrimalObj φ D C w₂ - svmPrimalObj φ D C w₁ := by
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      (1 / 2 : ℝ) * (1 - t) * ‖w₁ - w₂‖ ^ 2 ≤ svmPrimalObj φ D C w₂ - svmPrimalObj φ D C w₁ := by
    intro t ht0 ht1
    have h1t : 0 ≤ 1 - t := by linarith
    have hmin : svmPrimalObj φ D C w₁ ≤ svmPrimalObj φ D C ((1 - t) • w₁ + t • w₂) :=
      (isPrimalOptimal_iff φ D C w₁).mp hw₁ _
    have hhinge :
        (C / (n : ℝ)) * ∑ i : Fin n,
          hingePart (1 - (D i).2 * svmScore φ (D i).1 ((1 - t) • w₁ + t • w₂)) ≤
        (1 - t) * ((C / (n : ℝ)) * ∑ i : Fin n,
          hingePart (1 - (D i).2 * svmScore φ (D i).1 w₁)) +
        t * ((C / (n : ℝ)) * ∑ i : Fin n,
          hingePart (1 - (D i).2 * svmScore φ (D i).1 w₂)) := by
      have hsum :
          ∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 ((1 - t) • w₁ + t • w₂)) ≤
          (1 - t) * (∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w₁)) +
          t * (∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w₂)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hc := (convexOn_hingePart_svmScore φ (D i).1 (D i).2).2
          (Set.mem_univ w₁) (Set.mem_univ w₂) h1t ht0.le (by ring)
        simpa [smul_eq_mul] using hc
      have hCn : 0 ≤ C / (n : ℝ) := div_nonneg hC (Nat.cast_nonneg n)
      calc
        (C / (n : ℝ)) * _ ≤ (C / (n : ℝ)) * _ := mul_le_mul_of_nonneg_left hsum hCn
        _ = _ := by ring
    rw [svmPrimalObj_def, svmPrimalObj_def, half_norm_sq_convex_comb] at hmin
    rw [svmPrimalObj_def, svmPrimalObj_def]
    have hineq : t * ((1 / 2 : ℝ) * (1 - t) * ‖w₁ - w₂‖ ^ 2) ≤
        t * (((1 / 2 : ℝ) * ‖w₂‖ ^ 2 +
            (C / (n : ℝ)) * ∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w₂)) -
          ((1 / 2 : ℝ) * ‖w₁‖ ^ 2 +
            (C / (n : ℝ)) * ∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w₁))) := by
      linarith
    exact le_of_mul_le_mul_left hineq ht0
  by_contra hlt
  push Not at hlt
  let δ : ℝ := (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2 - (svmPrimalObj φ D C w₂ - svmPrimalObj φ D C w₁)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hnorm_pos : 0 < (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
    have hdiff_nonneg : 0 ≤ svmPrimalObj φ D C w₂ - svmPrimalObj φ D C w₁ :=
      sub_nonneg.mpr ((isPrimalOptimal_iff φ D C w₁).mp hw₁ w₂)
    linarith
  let t : ℝ := min (1 / 2 : ℝ) (δ / ((1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2) / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_le : t ≤ δ / ((1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2) / 2 := min_le_right _ _
  have ht_mul : t * ((1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2) ≤ δ / 2 := by
    have := mul_le_mul_of_nonneg_right ht_le hnorm_pos.le
    rwa [div_right_comm, div_mul_cancel₀ _ hnorm_pos.ne'] at this
  have h := hstep t ht0 ht1
  have hrew : (1 / 2 : ℝ) * (1 - t) * ‖w₁ - w₂‖ ^ 2 =
      (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2 - t * ((1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2) := by ring
  dsimp only [δ] at hδ ht_mul
  linarith

/-- **Existence and Uniqueness of the Primal SVM Solution (Eq. (2), `paper.tex:153`)**:
for any $C \ge 0$, the primal hinge-loss SVM objective `svmPrimalObj φ D C` admits a unique global
minimizer $\boldsymbol{w}^* \in \mathbb{R}^F$. -/
theorem existsUnique_isPrimalOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃! wStar : EuclideanSpace ℝ (Fin F), IsPrimalOptimal φ D C wStar := by
  set R : ℝ := Real.sqrt (2 * svmPrimalObj φ D C 0) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hball_nonempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin F)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  have hball_compact : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin F)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
    hball_compact.exists_isMinOn hball_nonempty (continuous_svmPrimalObj φ D C).continuousOn
  have hwStar_opt : IsPrimalOptimal φ D C wStar := by
    rw [isPrimalOptimal_iff]
    intro w
    by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin F)) R
    · exact hwStar_min hw
    · have hgt : R < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hsq : 2 * svmPrimalObj φ D C 0 < ‖w‖ ^ 2 := by
        have h0 : 0 ≤ 2 * svmPrimalObj φ D C 0 :=
          mul_nonneg zero_le_two (svmPrimalObj_nonneg φ D hC 0)
        have hlt : Real.sqrt (2 * svmPrimalObj φ D C 0) < ‖w‖ := by linarith
        have hsq_lt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * svmPrimalObj φ D C 0)]) hlt
        rwa [Real.sq_sqrt h0] at hsq_lt
      have hhinge_nonneg :
          0 ≤ (C / (n : ℝ)) * ∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w) :=
        mul_nonneg (div_nonneg hC (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ ↦ hingePart_nonneg _)
      have hw0 : svmPrimalObj φ D C wStar ≤ svmPrimalObj φ D C 0 :=
        hwStar_min (Metric.mem_closedBall_self hR_nonneg)
      rw [svmPrimalObj_def φ D C w]
      linarith
  refine ⟨wStar, hwStar_opt, fun w₂ hw₂ ↦ ?_⟩
  have h1 := half_norm_sub_sq_le_svmPrimalObj_sub φ D hC hwStar_opt w₂
  have h2 := (isPrimalOptimal_iff φ D C w₂).mp hw₂ wStar
  have hnorm0 : ‖wStar - w₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖wStar - w₂‖]
  have hsub0 : wStar - w₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact (sub_eq_zero.mp hsub0).symm

/-- The binary sign rule $\mathrm{sign}[a] = -1$ if $a < 0$ and $\mathrm{sign}[a] = 1$ if $a \ge 0$
(`paper.tex:158`). -/
noncomputable def svmSign (a : ℝ) : ℝ :=
  if a < 0 then -1 else 1

/-- Definitional expansion of `svmSign a`. -/
theorem svmSign_def (a : ℝ) : svmSign a = if a < 0 then -1 else 1 := by
  rw [svmSign]

/-- Evaluation of `svmSign a` for negative inputs. -/
@[simp]
theorem svmSign_of_neg {a : ℝ} (ha : a < 0) : svmSign a = -1 := by
  rw [svmSign_def]
  exact ite_eq_left ha

/-- Evaluation of `svmSign a` for nonnegative inputs. -/
@[simp]
theorem svmSign_of_nonneg {a : ℝ} (ha : 0 ≤ a) : svmSign a = 1 := by
  rw [svmSign_def]
  exact ite_eq_right (not_lt.mpr ha)

/-- `svmSign a` always produces a binary class label in $\{-1, 1\}$. -/
theorem isBinaryLabel_svmSign (a : ℝ) : IsBinaryLabel (svmSign a) := by
  by_cases ha : a < 0
  · exact Or.inl (svmSign_of_neg ha)
  · exact Or.inr (svmSign_of_nonneg (not_lt.mp ha))

/-- For every $a \in \mathbb{R}$, $\mathrm{sign}[a] \cdot a = |a|$. -/
theorem svmSign_mul_self (a : ℝ) : svmSign a * a = |a| := by
  by_cases ha : a < 0
  · rw [svmSign_of_neg ha, abs_of_neg ha]
    ring
  · have ha' : 0 ≤ a := not_lt.mp ha
    rw [svmSign_of_nonneg ha', abs_of_nonneg ha', one_mul]

/-- The binary SVM classifier $h_\phi(\boldsymbol{x}, \boldsymbol{w}) :=
\mathrm{sign}[f_\phi(\boldsymbol{x}, \boldsymbol{w})]$ (`\label{eq:h}`, Eq. (4)), coinciding with
canonical `Optimization.svmBinaryPredict w 0 (φ x)`. -/
noncomputable def svmClassify {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) : ℝ :=
  Optimization.svmBinaryPredict w 0 (φ x)

/-- Definitional expansion of `svmClassify φ x w` in terms of `svmSign` and `svmScore`. -/
theorem svmClassify_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) :
    svmClassify φ x w = svmSign (svmScore φ x w) := by
  rw [svmClassify, Optimization.svmBinaryPredict_def, svmSign_def, svmScore]
  split_ifs with h1 h2
  · linarith
  · rfl
  · rfl
  · linarith

/-- `svmClassify φ x w` always produces a binary class label in $\{-1, 1\}$. -/
theorem isBinaryLabel_svmClassify {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) :
    IsBinaryLabel (svmClassify φ x w) := by
  rw [svmClassify_def]
  exact isBinaryLabel_svmSign (svmScore φ x w)

/-- `svmClassify φ x w = 1` if and only if $f_\phi(\boldsymbol{x}, \boldsymbol{w}) \ge 0$. -/
@[simp]
theorem svmClassify_eq_one_iff {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) :
    svmClassify φ x w = 1 ↔ 0 ≤ svmScore φ x w := by
  rw [svmClassify_def, svmSign_def]
  split_ifs with h
  · exact ⟨fun h1 ↦ by norm_num at h1, fun h2 ↦ absurd h (not_lt.mpr h2)⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

/-- `svmClassify φ x w = -1` if and only if $f_\phi(\boldsymbol{x}, \boldsymbol{w}) < 0$. -/
@[simp]
theorem svmClassify_eq_neg_one_iff {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (x : EuclideanSpace ℝ (Fin L)) (w : EuclideanSpace ℝ (Fin F)) :
    svmClassify φ x w = -1 ↔ svmScore φ x w < 0 := by
  rw [svmClassify_def, svmSign_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun h2 ↦ absurd h2 h⟩

/-- The dual SVM objective
$\sum_{i=1}^n \alpha_i - \frac{1}{2}\sum_{i=1}^n\sum_{j=1}^n \alpha_i \alpha_j y_i y_j
\phi(\boldsymbol{x}_i)^\top \phi(\boldsymbol{x}_j)$ (`\label{eq:dual_obj}`, Eq. (5a)). -/
noncomputable def svmDualObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i) -
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      α i * α j * (D i).2 * (D j).2 * ⟪φ (D i).1, φ (D j).1⟫

/-- Definitional expansion of `svmDualObj`. -/
theorem svmDualObj_def {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) :
    svmDualObj φ D α =
      (∑ i : Fin n, α i) -
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          α i * α j * (D i).2 * (D j).2 * ⟪φ (D i).1, φ (D j).1⟫ := by
  rw [svmDualObj]

/-- The kernelized dual SVM objective replacing $\phi(\boldsymbol{x}_i)^\top \phi(\boldsymbol{x}_j)$
by a kernel $k(\boldsymbol{x}_i, \boldsymbol{x}_j)$ (`paper.tex:167`). -/
noncomputable def svmDualKernelObj {n L : ℕ}
    (k : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i) -
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      α i * α j * (D i).2 * (D j).2 * k (D i).1 (D j).1

/-- When the kernel is given by the feature inner product $k(\boldsymbol{x}_1, \boldsymbol{x}_2) =
\phi(\boldsymbol{x}_1)^\top \phi(\boldsymbol{x}_2)$, the kernelized dual objective coincides with
`svmDualObj` (`paper.tex:167`). -/
theorem svmDualKernelObj_eq_svmDualObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) :
    svmDualKernelObj (fun x₁ x₂ ↦ ⟪φ x₁, φ x₂⟫) D α = svmDualObj φ D α := by
  rw [svmDualKernelObj, svmDualObj]

/-- Box constraints $0 \le \alpha_i \le C / n$ for $i = 1, \dots, n$ of the dual SVM problem
(`\label{eq:dual}`, Eq. (5b)). -/
def IsDualFeasible (C : ℝ) (n : ℕ) (α : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C / (n : ℝ)

/-- Definitional expansion of `IsDualFeasible C n α`. -/
theorem isDualFeasible_def (C : ℝ) (n : ℕ) (α : Fin n → ℝ) :
    IsDualFeasible C n α ↔ ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C / (n : ℝ) :=
  Iff.rfl

/-- Characterization of `IsDualFeasible C n α`. -/
@[simp, grind =]
theorem isDualFeasible_iff {C : ℝ} {n : ℕ} {α : Fin n → ℝ} :
    IsDualFeasible C n α ↔ ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C / (n : ℝ) :=
  Iff.rfl

/-- Predicate expressing that `αStar` is an optimal solution to the dual SVM problem
(`\label{eq:dual}`, `\label{eq:dual_obj}`, Eq. (5a)–(5b), `paper.tex:163-167`): `αStar` satisfies
the box constraints $0 \le \alpha_i^* \le C / n$ and maximizes `svmDualObj φ D` over all
dual-feasible vectors. -/
def IsDualOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ) (αStar : Fin n → ℝ) : Prop :=
  IsDualFeasible C n αStar ∧
    ∀ α : Fin n → ℝ, IsDualFeasible C n α → svmDualObj φ D α ≤ svmDualObj φ D αStar

/-- Definitional expansion of `IsDualOptimal φ D C αStar`. -/
theorem isDualOptimal_def {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ) (αStar : Fin n → ℝ) :
    IsDualOptimal φ D C αStar ↔
      IsDualFeasible C n αStar ∧
        ∀ α : Fin n → ℝ, IsDualFeasible C n α → svmDualObj φ D α ≤ svmDualObj φ D αStar :=
  Iff.rfl

/-- Characterization of `IsDualOptimal φ D C αStar`. -/
@[simp, grind =]
theorem isDualOptimal_iff {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (C : ℝ) (αStar : Fin n → ℝ) :
    IsDualOptimal φ D C αStar ↔
      IsDualFeasible C n αStar ∧
        ∀ α : Fin n → ℝ, IsDualFeasible C n α → svmDualObj φ D α ≤ svmDualObj φ D αStar :=
  Iff.rfl

/-- Continuity of the dual SVM objective `svmDualObj φ D` in $\boldsymbol{\alpha}$. -/
theorem continuous_svmDualObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) :
    Continuous (svmDualObj φ D) := by
  have hfun : svmDualObj φ D = fun α ↦
      (∑ i : Fin n, α i) -
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          α i * α j * (D i).2 * (D j).2 * ⟪φ (D i).1, φ (D j).1⟫ := by
    funext α
    exact svmDualObj_def φ D α
  rw [hfun]
  fun_prop

/-- **Existence of a Dual SVM Solution (Eq. (5a)–(5b), `paper.tex:163-167`)**: for any $C \ge 0$,
the dual objective `svmDualObj φ D` attains a maximum over the compact feasible box
$[0, C / n]^n$. -/
theorem exists_isDualOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ αStar : Fin n → ℝ, IsDualOptimal φ D C αStar := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) (C / (n : ℝ))
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_nonempty : S.Nonempty :=
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, div_nonneg hC (Nat.cast_nonneg n)⟩⟩
  obtain ⟨αStar, hαStar_mem, hαStar_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty (continuous_svmDualObj φ D).continuousOn
  refine ⟨αStar, fun i ↦ hαStar_mem i trivial, fun α hα ↦ ?_⟩
  exact hαStar_max (fun i _ ↦ hα i)

/-- Reconstruction of the primal weight vector from dual multipliers:
$\boldsymbol{w}(\boldsymbol{\alpha}) = \sum_{i=1}^n \alpha_i y_i \phi(\boldsymbol{x}_i)$
(Eq. (6), `paper.tex:170-172`), instantiated from canonical `Optimization.svmKernelWeight`. -/
noncomputable def svmWeightsOfDual {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin F) :=
  Optimization.svmKernelWeight φ (fun i ↦ (D i).1) (fun i ↦ (D i).2) α

/-- Definitional expansion of `svmWeightsOfDual φ D α`. -/
theorem svmWeightsOfDual_def {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) :
    svmWeightsOfDual φ D α = ∑ i : Fin n, (α i * (D i).2) • φ (D i).1 :=
  Optimization.svmKernelWeight_def φ (fun i ↦ (D i).1) (fun i ↦ (D i).2) α

/-- The squared Euclidean norm of `svmWeightsOfDual φ D α` equals the double sum in the dual SVM
objective (Eq. (5a)–(6)). -/
theorem norm_sq_svmWeightsOfDual {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) :
    ‖svmWeightsOfDual φ D α‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        α i * α j * (D i).2 * (D j).2 * ⟪φ (D i).1, φ (D j).1⟫ := by
  have h := Optimization.norm_svmKernelWeight_sq
    (K := fun u₁ u₂ ↦ ⟪φ u₁, φ u₂⟫) (fun _ _ ↦ rfl)
    (fun i : Fin n ↦ (D i).1) (fun i : Fin n ↦ (D i).2) α
  have hrew : ∑ i : Fin n, ∑ j : Fin n,
      α i * α j * ((D i).2 * (D j).2 * ⟪φ (D i).1, φ (D j).1⟫) =
    ∑ i : Fin n, ∑ j : Fin n,
      α i * α j * (D i).2 * (D j).2 * ⟪φ (D i).1, φ (D j).1⟫ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew] at h
  change (1 / 2 : ℝ) * ‖svmWeightsOfDual φ D α‖ ^ 2 = _ at h
  linarith

/-- The dual SVM objective equals $\sum_{i=1}^n \alpha_i - \frac{1}{2}\|\boldsymbol{w}(\alpha)\|^2$
where $\boldsymbol{w}(\alpha) = \sum_{i=1}^n \alpha_i y_i \phi(\boldsymbol{x}_i)$. -/
theorem svmDualObj_eq_sum_sub_half_norm_sq {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) :
    svmDualObj φ D α = (∑ i : Fin n, α i) - (1 / 2 : ℝ) * ‖svmWeightsOfDual φ D α‖ ^ 2 := by
  rw [svmDualObj_def, norm_sq_svmWeightsOfDual]

/-- **SVM Primal–Dual Weak Duality (Eq. (2)–(6))**: for any dual-feasible vector
$\boldsymbol{\alpha}$ satisfying $0 \le \alpha_i \le C / n$ and any primal weight vector
$\boldsymbol{w} \in \mathbb{R}^F$, the dual objective is bounded above by the primal objective:
`svmDualObj φ D α ≤ svmPrimalObj φ D C w`. -/
theorem svmDualObj_le_svmPrimalObj {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ}
    {α : Fin n → ℝ} (hα : IsDualFeasible C n α) (w : EuclideanSpace ℝ (Fin F)) :
    svmDualObj φ D α ≤ svmPrimalObj φ D C w := by
  rw [svmDualObj_eq_sum_sub_half_norm_sq, svmPrimalObj_def]
  have hinner : ⟪svmWeightsOfDual φ D α, w⟫ =
      ∑ i : Fin n, α i * ((D i).2 * svmScore φ (D i).1 w) := by
    rw [svmWeightsOfDual_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, svmScore_apply]
    ring
  have hsum_le :
      (∑ i : Fin n, α i) - ⟪svmWeightsOfDual φ D α, w⟫ ≤
        (C / (n : ℝ)) * ∑ i : Fin n, hingePart (1 - (D i).2 * svmScore φ (D i).1 w) := by
    rw [hinner, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hα i
    calc
      α i - α i * ((D i).2 * svmScore φ (D i).1 w)
          = α i * (1 - (D i).2 * svmScore φ (D i).1 w) := by ring
      _ ≤ α i * hingePart (1 - (D i).2 * svmScore φ (D i).1 w) :=
          mul_le_mul_of_nonneg_left (le_hingePart _) hi.1
      _ ≤ (C / (n : ℝ)) * hingePart (1 - (D i).2 * svmScore φ (D i).1 w) :=
          mul_le_mul_of_nonneg_right hi.2 (hingePart_nonneg _)
  have hquad :
      -(1 / 2 : ℝ) * ‖svmWeightsOfDual φ D α‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖w‖ ^ 2 - ⟪svmWeightsOfDual φ D α, w⟫ := by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖w - svmWeightsOfDual φ D α‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    rw [norm_sub_sq_real, real_inner_comm] at hnonneg
    linarith
  linarith

/-- One-coordinate perturbation formula for `svmDualObj`: perturbing coordinate `i` of `α` by `t`
changes the dual objective by
$t (1 - y_i f_\phi(\boldsymbol{x}_i, \boldsymbol{w}(\alpha))) - \frac{1}{2} t^2
\|y_i \phi(\boldsymbol{x}_i)\|^2$. -/
private lemma svmDualObj_update_sub {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) (α : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    svmDualObj φ D (Function.update α i (α i + t)) - svmDualObj φ D α =
      t * (1 - (D i).2 * svmScore φ (D i).1 (svmWeightsOfDual φ D α)) -
        (1 / 2 : ℝ) * t ^ 2 * ‖(D i).2 • φ (D i).1‖ ^ 2 := by
  set w := svmWeightsOfDual φ D α
  set v := (D i).2 • φ (D i).1
  have hsum : ∑ j : Fin n, Function.update α i (α i + t) j = (∑ j : Fin n, α j) + t := by
    have h1 := Finset.add_sum_erase Finset.univ (Function.update α i (α i + t)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    have herase :
        ∑ j ∈ Finset.univ.erase i, Function.update α i (α i + t) j =
          ∑ j ∈ Finset.univ.erase i, α j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [Function.update_self, herase] at h1
    linarith
  have hw_upd : svmWeightsOfDual φ D (Function.update α i (α i + t)) = w + t • v := by
    rw [svmWeightsOfDual_def, show w = ∑ j : Fin n, (α j * (D j).2) • φ (D j).1 from
      svmWeightsOfDual_def φ D α]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ (Function.update α i (α i + t) j * (D j).2) • φ (D j).1) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ (α j * (D j).2) • φ (D j).1) (Finset.mem_univ i)
    have herase :
        ∑ j ∈ Finset.univ.erase i, (Function.update α i (α i + t) j * (D j).2) • φ (D j).1 =
          ∑ j ∈ Finset.univ.erase i, (α j * (D j).2) • φ (D j).1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← h1, ← h2, Function.update_self, herase]
    have hsplit : ((α i + t) * (D i).2) • φ (D i).1 =
        (α i * (D i).2) • φ (D i).1 + t • v := by
      dsimp only [v]
      rw [add_mul, add_smul, smul_smul]
    rw [hsplit]
    abel
  have hinner : ⟪w, v⟫ = (D i).2 * svmScore φ (D i).1 w := by
    dsimp only [v]
    rw [real_inner_smul_right, real_inner_comm, svmScore_apply]
  rw [svmDualObj_eq_sum_sub_half_norm_sq, svmDualObj_eq_sum_sub_half_norm_sq, hsum, hw_upd,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hinner]
  ring

/-- **SVM Primal–Dual Strong Duality (Eq. (2), (5)–(6), `paper.tex:163-172`)**: at any dual
maximizer `αStar` (`IsDualOptimal φ D C αStar`), the dual objective equals the primal objective
evaluated at the reconstructed weight vector $\boldsymbol{w}^* = \sum_{i=1}^n \alpha_i^* y_i
\phi(\boldsymbol{x}_i)$. -/
theorem svmDualObj_eq_svmPrimalObj_of_isDualOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} {αStar : Fin n → ℝ}
    (hα : IsDualOptimal φ D C αStar) :
    svmDualObj φ D αStar = svmPrimalObj φ D C (svmWeightsOfDual φ D αStar) := by
  set w := svmWeightsOfDual φ D αStar
  have hnorm : ‖w‖ ^ 2 = ∑ i : Fin n, αStar i * ((D i).2 * svmScore φ (D i).1 w) := by
    rw [← real_inner_self_eq_norm_sq]
    have hinner : ⟪svmWeightsOfDual φ D αStar, w⟫ =
        ∑ i : Fin n, αStar i * ((D i).2 * svmScore φ (D i).1 w) := by
      rw [svmWeightsOfDual_def, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, svmScore_apply]
      ring
    exact hinner
  have hcomp : ∀ i : Fin n,
      (C / (n : ℝ)) * hingePart (1 - (D i).2 * svmScore φ (D i).1 w) =
        αStar i * (1 - (D i).2 * svmScore φ (D i).1 w) := by
    intro i
    set r := 1 - (D i).2 * svmScore φ (D i).1 w
    set q := ‖(D i).2 • φ (D i).1‖ ^ 2
    have hq_nonneg : 0 ≤ q := sq_nonneg _
    have hupd_le : ∀ t : ℝ, 0 ≤ αStar i + t → αStar i + t ≤ C / (n : ℝ) →
        t * r ≤ (1 / 2 : ℝ) * t ^ 2 * q := by
      intro t ht0 ht1
      have hfeas : IsDualFeasible C n (Function.update αStar i (αStar i + t)) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simpa only [Function.update_self] using ⟨ht0, ht1⟩
        · simpa only [Function.update_of_ne hj] using hα.1 j
      have hle := hα.2 _ hfeas
      have hsub := svmDualObj_update_sub φ D αStar i t
      dsimp only [w, r, q] at hsub ⊢
      linarith
    rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
    · have hhinge : hingePart r = 0 := by
        rw [hingePart_apply]
        exact max_eq_left hr_neg.le
      have hα0 : αStar i = 0 := by
        by_contra hne
        have hpos : 0 < αStar i := lt_of_le_of_ne (hα.1 i).1 (Ne.symm hne)
        let s : ℝ := min (αStar i) ((-r) / (q + 1))
        have hs_pos : 0 < s := lt_min hpos (div_pos (by linarith) (by linarith))
        have hstep := hupd_le (-s)
          (by linarith [min_le_left (αStar i) ((-r) / (q + 1))])
          (by linarith [(hα.1 i).2])
        have hdiv : -r ≤ (1 / 2 : ℝ) * s * q := by
          have hmul : s * (-r) ≤ s * ((1 / 2 : ℝ) * s * q) := by linarith
          exact le_of_mul_le_mul_left hmul hs_pos
        have hs_le : s * (q + 1) ≤ -r := by
          have h := mul_le_mul_of_nonneg_right
            (min_le_right (αStar i) ((-r) / (q + 1))) (by linarith : 0 ≤ q + 1)
          rwa [div_mul_cancel₀ _ (by linarith : q + 1 ≠ 0)] at h
        nlinarith
      rw [hhinge, hα0, mul_zero, zero_mul]
    · rw [hr_zero, hingePart_apply, max_self, mul_zero, mul_zero]
    · have hhinge : hingePart r = r := by
        rw [hingePart_apply]
        exact max_eq_right hr_pos.le
      have hαC : αStar i = C / (n : ℝ) := by
        by_contra hne
        have hgap : 0 < C / (n : ℝ) - αStar i :=
          sub_pos.mpr (lt_of_le_of_ne (hα.1 i).2 hne)
        let t : ℝ := min (C / (n : ℝ) - αStar i) (r / (q + 1))
        have ht_pos : 0 < t := lt_min hgap (div_pos hr_pos (by linarith))
        have hstep := hupd_le t
          (by linarith [(hα.1 i).1])
          (by linarith [min_le_left (C / (n : ℝ) - αStar i) (r / (q + 1))])
        have hdiv : r ≤ (1 / 2 : ℝ) * t * q := by
          have hmul : t * r ≤ t * ((1 / 2 : ℝ) * t * q) := by linarith
          exact le_of_mul_le_mul_left hmul ht_pos
        have ht_le : t * (q + 1) ≤ r := by
          have h := mul_le_mul_of_nonneg_right
            (min_le_right (C / (n : ℝ) - αStar i) (r / (q + 1))) (by linarith : 0 ≤ q + 1)
          rwa [div_mul_cancel₀ _ (by linarith : q + 1 ≠ 0)] at h
        nlinarith
      rw [hhinge, hαC]
  rw [svmDualObj_eq_sum_sub_half_norm_sq, svmPrimalObj_def, Finset.mul_sum]
  have hsum_eq :
      ∑ i : Fin n, (C / (n : ℝ)) * hingePart (1 - (D i).2 * svmScore φ (D i).1 w) =
        (∑ i : Fin n, αStar i) - ‖w‖ ^ 2 := by
    rw [hnorm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcomp i]
    ring
  dsimp only [w] at hsum_eq
  linarith

/-- **Primal Optimality from Dual Optimality (Eq. (6), `paper.tex:169-172`)**: for any dual
maximizer `αStar` of Eq. (5a)–(5b), the reconstructed weight vector
$\boldsymbol{w}^* = \sum_{i=1}^n \alpha_i^* y_i \phi(\boldsymbol{x}_i)$ is optimal for the primal
SVM problem Eq. (2). -/
theorem isPrimalOptimal_svmWeightsOfDual_of_isDualOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} {αStar : Fin n → ℝ}
    (hα : IsDualOptimal φ D C αStar) :
    IsPrimalOptimal φ D C (svmWeightsOfDual φ D αStar) := by
  rw [isPrimalOptimal_iff]
  intro w
  rw [← svmDualObj_eq_svmPrimalObj_of_isDualOptimal φ D hα]
  exact svmDualObj_le_svmPrimalObj φ D hα.1 w

/-- **Exact Primal–Dual Weight Recovery (Eq. (6), `paper.tex:169-172`)**: for $C \ge 0$, if
$\boldsymbol{w}^*$ is the unique primal optimal solution of Eq. (2) and $\boldsymbol{\alpha}^*$ is
any dual optimal solution of Eq. (5a)–(5b), then
$\boldsymbol{w}^* = \sum_{i=1}^n \alpha_i^* y_i \phi(\boldsymbol{x}_i)$. -/
theorem eq_svmWeightsOfDual_of_isPrimalOptimal_of_isDualOptimal {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (D : Fin n → EuclideanSpace ℝ (Fin L) × ℝ) {C : ℝ} (hC : 0 ≤ C)
    {wStar : EuclideanSpace ℝ (Fin F)} {αStar : Fin n → ℝ}
    (hw : IsPrimalOptimal φ D C wStar) (hα : IsDualOptimal φ D C αStar) :
    wStar = svmWeightsOfDual φ D αStar := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isPrimalOptimal φ D hC
  exact (huniq wStar hw).trans
    (huniq (svmWeightsOfDual φ D αStar)
      (isPrimalOptimal_svmWeightsOfDual_of_isDualOptimal φ D hα)).symm

/-! ### Section 2.2: Privacy-Preserving Mechanism for SVM -/

/-- The dataset domain $\mathfrak{D}$ of $n$ labeled training tuples $(\boldsymbol{x}_i, y_i)$ with
$\boldsymbol{x}_i \in \mathbb{R}^L$ and binary label $y_i \in \{-1, 1\}$ (`paper.tex:141, 180`). -/
abbrev SvmDataset (n L : ℕ) : Type :=
  Fin n → EuclideanSpace ℝ (Fin L) × {y : ℝ // IsBinaryLabel y}

/-- Forget the binary-label subtype proof to view an `SvmDataset n L` as real-labeled pairs. -/
def svmDatasetToReal {n L : ℕ} (D : SvmDataset n L) :
    Fin n → EuclideanSpace ℝ (Fin L) × ℝ :=
  fun i ↦ ((D i).1, (D i).2.1)

/-- Measure-theoretic $\beta$-differential privacy for a randomized SVM mechanism
$M : \mathfrak{D} \to \mathrm{Measure}(\mathbb{R}^F)$ (`\label{def:privacy}`, Eq. (7)): for any two
neighboring datasets $\mathcal{D}_1, \mathcal{D}_2 \in \mathfrak{D}$ differing in one data entry
(`InformationTheory.AdjacentDatasets`) and any measurable response subset $\mathcal{S} \subseteq
\mathbb{R}^F$, $\Pr[M(\mathcal{D}_1) \in \mathcal{S}] \le \exp(\beta)\,\Pr[M(\mathcal{D}_2) \in
\mathcal{S}]$. -/
def IsSvmDifferentiallyPrivate {n L F : ℕ}
    (M : SvmDataset n L → Measure (EuclideanSpace ℝ (Fin F)))
    (β : ℝ) : Prop :=
  InformationTheory.IsDifferentiallyPrivate M β 0

/-- Definitional expansion of `IsSvmDifferentiallyPrivate M β`. -/
theorem isSvmDifferentiallyPrivate_def {n L F : ℕ}
    (M : SvmDataset n L → Measure (EuclideanSpace ℝ (Fin F)))
    (β : ℝ) :
    IsSvmDifferentiallyPrivate M β ↔ InformationTheory.IsDifferentiallyPrivate M β 0 :=
  Iff.rfl

/-- Characterization of `IsSvmDifferentiallyPrivate M β` for finite-measure mechanisms directly in
terms of the paper's inequality
$\Pr[M(\mathcal{D}_1) \in \mathcal{S}] \le \exp(\beta)\,\Pr[M(\mathcal{D}_2) \in \mathcal{S}]$
on neighboring datasets (`\label{def:privacy}`, Eq. (7)). -/
theorem isSvmDifferentiallyPrivate_iff {n L F : ℕ}
    {M : SvmDataset n L → Measure (EuclideanSpace ℝ (Fin F))}
    [∀ D, IsFiniteMeasure (M D)] {β : ℝ} :
    IsSvmDifferentiallyPrivate M β ↔
      ∀ D₁ D₂ : SvmDataset n L,
        InformationTheory.AdjacentDatasets D₁ D₂ →
        ∀ S : Set (EuclideanSpace ℝ (Fin F)), MeasurableSet S →
          (M D₁).real S ≤ Real.exp β * (M D₂).real S := by
  rw [IsSvmDifferentiallyPrivate, InformationTheory.isDifferentiallyPrivate_iff]
  constructor
  · intro h D₁ D₂ hAdj S hS
    have hInd := (h D₁ D₂ hAdj).approxIndistinguishableReal hS
    simpa [InformationTheory.approxIndistinguishableReal_iff] using hInd.1
  · intro h D₁ D₂ hAdj
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨h D₁ D₂ hAdj S hS, h D₂ D₁ (InformationTheory.AdjacentDatasets.symm hAdj) S hS⟩

/-- The additive i.i.d. Laplace weight-perturbation mechanism $\tilde{\boldsymbol{w}} :=
\boldsymbol{w}^*(\mathcal{D}) + \boldsymbol{\mu}$ with $\mu_i \sim \mathrm{Lap}(0, \lambda)$ for
$i = 1, \dots, F$ (`\label{eq:privacy_mechanism}`, `\label{eq:mu}`, Eq. (8)–(9)), represented on
`EuclideanSpace ℝ (Fin F)` by `InformationTheory.laplaceEuclideanMeasure`. -/
noncomputable def privateSvmMechanism {n L F : ℕ}
    (wStar : SvmDataset n L → EuclideanSpace ℝ (Fin F))
    (lam : ℝ) (D : SvmDataset n L) :
    Measure (EuclideanSpace ℝ (Fin F)) :=
  InformationTheory.laplaceEuclideanMeasure (wStar D) lam

/-- Definitional expansion of `privateSvmMechanism wStar lam D`. -/
theorem privateSvmMechanism_def {n L F : ℕ}
    (wStar : SvmDataset n L → EuclideanSpace ℝ (Fin F))
    (lam : ℝ) (D : SvmDataset n L) :
    privateSvmMechanism wStar lam D =
      InformationTheory.laplaceEuclideanMeasure (wStar D) lam := by
  rw [privateSvmMechanism]

/-- For positive noise scale $\lambda > 0$, `privateSvmMechanism wStar lam D` is a probability
measure on `EuclideanSpace ℝ (Fin F)`. -/
theorem isProbabilityMeasure_privateSvmMechanism {n L F : ℕ}
    (wStar : SvmDataset n L → EuclideanSpace ℝ (Fin F))
    {lam : ℝ} (hlam : 0 < lam) (D : SvmDataset n L) :
    IsProbabilityMeasure (privateSvmMechanism wStar lam D) :=
  InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure hlam (wStar D)

/-- Cauchy–Schwarz $\ell_1$-to-$\ell_2$ norm inequality on `EuclideanSpace ℝ (Fin F)`:
$\sum_{i=1}^F |v_i| \le \sqrt{F}\,\|\boldsymbol{v}\|_2$. -/
theorem l1_le_sqrt_mul_l2 {F : ℕ} (v : EuclideanSpace ℝ (Fin F)) :
    ∑ i : Fin F, |v i| ≤ Real.sqrt (F : ℝ) * ‖v‖ := by
  have hcs : (∑ i : Fin F, (1 : ℝ) * |v i|) ^ 2 ≤
      (∑ i : Fin F, (1 : ℝ) ^ 2) * (∑ i : Fin F, |v i| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  have hnorm_sq : ∑ i : Fin F, |v i| ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
  have hones : (∑ i : Fin F, (1 : ℝ) ^ 2) = (F : ℝ) := by simp
  have hsq : (∑ i : Fin F, |v i|) ^ 2 ≤ (Real.sqrt (F : ℝ) * ‖v‖) ^ 2 := by
    calc
      (∑ i : Fin F, |v i|) ^ 2 = (∑ i : Fin F, (1 : ℝ) * |v i|) ^ 2 := by simp
      _ ≤ (∑ i : Fin F, (1 : ℝ) ^ 2) * (∑ i : Fin F, |v i| ^ 2) := hcs
      _ = (F : ℝ) * ‖v‖ ^ 2 := by rw [hones, hnorm_sq]
      _ = (Real.sqrt (F : ℝ) * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg F)]
  have hrhs_nonneg : 0 ≤ Real.sqrt (F : ℝ) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
  exact (abs_le_of_sq_le_sq' hsq hrhs_nonneg).2

/-- **$\ell_2$-Sensitivity of the Primal SVM Minimizer** (Rubinstein et al. 2012, Lemma 8 /
Thm. 10): for any two neighboring binary-labeled datasets $\mathcal{D}_1, \mathcal{D}_2$ differing
in at most one entry, $C \ge 0$, $\kappa \ge 0$ with $\phi(\boldsymbol{x})^\top \phi(\boldsymbol{x})
\le \kappa^2$ for all $\boldsymbol{x} \in \mathbb{R}^L$, and optimal primal weights
$\boldsymbol{w}_1^*, \boldsymbol{w}_2^*$ minimizing Eq. (2),
$\|\boldsymbol{w}_1^* - \boldsymbol{w}_2^*\| \le \frac{2 C \kappa}{n} \le \frac{4 C \kappa}{n}$. -/
theorem norm_sub_le_of_isPrimalOptimal_adjacent {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    {D₁ D₂ : SvmDataset n L} (hAdj : InformationTheory.AdjacentDatasets D₁ D₂)
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hφ : ∀ x : EuclideanSpace ℝ (Fin L), ⟪φ x, φ x⟫ ≤ κ ^ 2)
    {w₁ w₂ : EuclideanSpace ℝ (Fin F)}
    (hw₁ : IsPrimalOptimal φ (svmDatasetToReal D₁) C w₁)
    (hw₂ : IsPrimalOptimal φ (svmDatasetToReal D₂) C w₂) :
    ‖w₁ - w₂‖ ≤ 2 * C * κ / (n : ℝ) := by
  have hnorm_φ : ∀ x : EuclideanSpace ℝ (Fin L), ‖φ x‖ ≤ κ := fun x ↦ by
    have hsq : ‖φ x‖ ^ 2 ≤ κ ^ 2 := by
      simpa [real_inner_self_eq_norm_sq] using hφ x
    exact (abs_le_of_sq_le_sq' hsq hκ).2
  have h1 := half_norm_sub_sq_le_svmPrimalObj_sub φ (svmDatasetToReal D₁) hC hw₁ w₂
  have h2 := half_norm_sub_sq_le_svmPrimalObj_sub φ (svmDatasetToReal D₂) hC hw₂ w₁
  rw [norm_sub_rev] at h2
  have hadd : ‖w₁ - w₂‖ ^ 2 ≤
      (svmPrimalObj φ (svmDatasetToReal D₁) C w₂ - svmPrimalObj φ (svmDatasetToReal D₂) C w₂) +
      (svmPrimalObj φ (svmDatasetToReal D₂) C w₁ - svmPrimalObj φ (svmDatasetToReal D₁) C w₁) := by
    linarith
  obtain ⟨i₀, hi₀⟩ := (InformationTheory.adjacentDatasets_iff D₁ D₂).mp hAdj
  have hdiff_cancel :
      (svmPrimalObj φ (svmDatasetToReal D₁) C w₂ - svmPrimalObj φ (svmDatasetToReal D₂) C w₂) +
      (svmPrimalObj φ (svmDatasetToReal D₂) C w₁ - svmPrimalObj φ (svmDatasetToReal D₁) C w₁) =
      (C / (n : ℝ)) *
        ((Optimization.hingeLoss ((D₁ i₀).2.1 * ⟪φ (D₁ i₀).1, w₂⟫) -
          Optimization.hingeLoss ((D₁ i₀).2.1 * ⟪φ (D₁ i₀).1, w₁⟫)) +
         (Optimization.hingeLoss ((D₂ i₀).2.1 * ⟪φ (D₂ i₀).1, w₁⟫) -
          Optimization.hingeLoss ((D₂ i₀).2.1 * ⟪φ (D₂ i₀).1, w₂⟫))) := by
    simp only [svmPrimalObj_def, svmDatasetToReal, hingePart_one_sub, svmScore_apply]
    have hsum_eq :
        (∑ i : Fin n, Optimization.hingeLoss ((D₁ i).2.1 * ⟪φ (D₁ i).1, w₂⟫)) -
        (∑ i : Fin n, Optimization.hingeLoss ((D₂ i).2.1 * ⟪φ (D₂ i).1, w₂⟫)) +
        ((∑ i : Fin n, Optimization.hingeLoss ((D₂ i).2.1 * ⟪φ (D₂ i).1, w₁⟫)) -
        (∑ i : Fin n, Optimization.hingeLoss ((D₁ i).2.1 * ⟪φ (D₁ i).1, w₁⟫))) =
        (Optimization.hingeLoss ((D₁ i₀).2.1 * ⟪φ (D₁ i₀).1, w₂⟫) -
          Optimization.hingeLoss ((D₁ i₀).2.1 * ⟪φ (D₁ i₀).1, w₁⟫)) +
        (Optimization.hingeLoss ((D₂ i₀).2.1 * ⟪φ (D₂ i₀).1, w₁⟫) -
          Optimization.hingeLoss ((D₂ i₀).2.1 * ⟪φ (D₂ i₀).1, w₂⟫)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hsingle := Finset.sum_eq_single i₀ (s := Finset.univ)
        (f := fun i : Fin n ↦
          (Optimization.hingeLoss ((D₁ i).2.1 * ⟪φ (D₁ i).1, w₂⟫) -
            Optimization.hingeLoss ((D₂ i).2.1 * ⟪φ (D₂ i).1, w₂⟫)) +
          (Optimization.hingeLoss ((D₂ i).2.1 * ⟪φ (D₂ i).1, w₁⟫) -
            Optimization.hingeLoss ((D₁ i).2.1 * ⟪φ (D₁ i).1, w₁⟫)))
        (fun i _ hi ↦ by rw [hi₀ i hi]; ring)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
      rw [hsingle]
      ring
    rw [← hsum_eq]
    ring
  have hlip : ∀ (x : EuclideanSpace ℝ (Fin L)) (y : {y : ℝ // IsBinaryLabel y})
      (u v : EuclideanSpace ℝ (Fin F)),
      Optimization.hingeLoss (y.1 * ⟪φ x, u⟫) - Optimization.hingeLoss (y.1 * ⟪φ x, v⟫) ≤
        κ * ‖u - v‖ := by
    intro x y u v
    have hL := Optimization.lipschitzWith_hingeLoss.dist_le_mul (y.1 * ⟪φ x, u⟫) (y.1 * ⟪φ x, v⟫)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hL
    have h1 : Optimization.hingeLoss (y.1 * ⟪φ x, u⟫) - Optimization.hingeLoss (y.1 * ⟪φ x, v⟫) ≤
        |y.1 * ⟪φ x, u⟫ - y.1 * ⟪φ x, v⟫| := (le_abs_self _).trans hL
    have h2 : |y.1 * ⟪φ x, u⟫ - y.1 * ⟪φ x, v⟫| = |⟪φ x, u - v⟫| := by
      rw [← mul_sub, ← inner_sub_right, abs_mul, y.2.abs_eq_one, one_mul]
    have h3 : |⟪φ x, u - v⟫| ≤ κ * ‖u - v‖ :=
      (abs_real_inner_le_norm (φ x) (u - v)).trans
        (mul_le_mul_of_nonneg_right (hnorm_φ x) (norm_nonneg _))
    exact h1.trans (h2.le.trans h3)
  have hterm1 := hlip (D₁ i₀).1 (D₁ i₀).2 w₂ w₁
  rw [norm_sub_rev] at hterm1
  have hterm2 := hlip (D₂ i₀).1 (D₂ i₀).2 w₁ w₂
  have hCn : 0 ≤ C / (n : ℝ) := div_nonneg hC (Nat.cast_nonneg n)
  have hsq_le : ‖w₁ - w₂‖ ^ 2 ≤ (2 * C * κ / (n : ℝ)) * ‖w₁ - w₂‖ := by
    calc
      ‖w₁ - w₂‖ ^ 2
          ≤ (C / (n : ℝ)) *
              ((Optimization.hingeLoss ((D₁ i₀).2.1 * ⟪φ (D₁ i₀).1, w₂⟫) -
                Optimization.hingeLoss ((D₁ i₀).2.1 * ⟪φ (D₁ i₀).1, w₁⟫)) +
               (Optimization.hingeLoss ((D₂ i₀).2.1 * ⟪φ (D₂ i₀).1, w₁⟫) -
                Optimization.hingeLoss ((D₂ i₀).2.1 * ⟪φ (D₂ i₀).1, w₂⟫))) := by
            rwa [← hdiff_cancel]
      _ ≤ (C / (n : ℝ)) * (κ * ‖w₁ - w₂‖ + κ * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCn
      _ = (2 * C * κ / (n : ℝ)) * ‖w₁ - w₂‖ := by ring
  by_cases h0 : ‖w₁ - w₂‖ = 0
  · rw [h0]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) hκ) (Nat.cast_nonneg n)
  · have hpos : 0 < ‖w₁ - w₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : ‖w₁ - w₂‖ * ‖w₁ - w₂‖ ≤ (2 * C * κ / (n : ℝ)) * ‖w₁ - w₂‖ := by
      rwa [← sq]
    exact le_of_mul_le_mul_right hmul hpos

/-- **Differential Privacy of the Perturbed SVM Weight Mechanism (Eq. (10), Rubinstein et al. 2012,
Theorem 10)**: for any feature map $\phi$ with $\phi(\boldsymbol{x})^\top \phi(\boldsymbol{x}) \le
\kappa^2$, $C \ge 0$, $\kappa \ge 0$, $n > 0$, $\beta > 0$, $\lambda > 0$, and optimal primal SVM
weight selector $\boldsymbol{w}^*(\mathcal{D})$ minimizing Eq. (2), if the Laplace noise scale
satisfies $\lambda \ge 4 C \kappa \sqrt{F} / (\beta n)$, then `privateSvmMechanism wStar lam`
achieves $\beta$-differential privacy on `SvmDataset n L`. -/
theorem isSvmDifferentiallyPrivate_privateSvm {n L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wStar : SvmDataset n L → EuclideanSpace ℝ (Fin F))
    {C κ β lam : ℝ} (hn : 0 < n) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (hlam_pos : 0 < lam)
    (hφ : ∀ x : EuclideanSpace ℝ (Fin L), ⟪φ x, φ x⟫ ≤ κ ^ 2)
    (hopt : ∀ D : SvmDataset n L, IsPrimalOptimal φ (svmDatasetToReal D) C (wStar D))
    (hlam : 4 * C * κ * Real.sqrt (F : ℝ) / (β * (n : ℝ)) ≤ lam) :
    IsSvmDifferentiallyPrivate (privateSvmMechanism wStar lam) β := by
  rw [IsSvmDifferentiallyPrivate, InformationTheory.isDifferentiallyPrivate_iff]
  intro D₁ D₂ hAdj
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsens : ‖wStar D₁ - wStar D₂‖ ≤ 4 * C * κ / (n : ℝ) := by
    have h2 := norm_sub_le_of_isPrimalOptimal_adjacent φ hAdj hC hκ hφ (hopt D₁) (hopt D₂)
    have hnonneg : 0 ≤ C * κ / (n : ℝ) := div_nonneg (mul_nonneg hC hκ) hn_pos.le
    have hrew2 : 2 * C * κ / (n : ℝ) = 2 * (C * κ / (n : ℝ)) := by ring
    have hrew4 : 4 * C * κ / (n : ℝ) = 4 * (C * κ / (n : ℝ)) := by ring
    linarith
  have hl1 : ∑ i : Fin F, |wStar D₁ i - wStar D₂ i| ≤
      4 * C * κ * Real.sqrt (F : ℝ) / (n : ℝ) := by
    calc
      ∑ i : Fin F, |wStar D₁ i - wStar D₂ i|
          = ∑ i : Fin F, |(wStar D₁ - wStar D₂) i| := by rfl
      _ ≤ Real.sqrt (F : ℝ) * ‖wStar D₁ - wStar D₂‖ := l1_le_sqrt_mul_l2 (wStar D₁ - wStar D₂)
      _ ≤ Real.sqrt (F : ℝ) * (4 * C * κ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsens (Real.sqrt_nonneg _)
      _ = 4 * C * κ * Real.sqrt (F : ℝ) / (n : ℝ) := by ring
  have hdiv : (∑ i : Fin F, |wStar D₁ i - wStar D₂ i|) / lam ≤ β := by
    rw [div_le_iff₀ hlam_pos]
    have hmul : 4 * C * κ * Real.sqrt (F : ℝ) / (n : ℝ) ≤ β * lam := by
      have h1 : 4 * C * κ * Real.sqrt (F : ℝ) ≤ lam * (β * (n : ℝ)) :=
        (div_le_iff₀ (mul_pos hβ hn_pos)).mp hlam
      rw [div_le_iff₀ hn_pos]
      linarith
    exact hl1.trans hmul
  exact (InformationTheory.isApproxIndistinguishable_laplaceEuclideanMeasure hlam_pos
    (wStar D₁) (wStar D₂)).mono hdiv le_rfl

/-- The $(\epsilon, \delta)$-useful mechanism condition (`\label{eq:useful_mechanism}`, Eq. (11),
`paper.tex:204-206`): with probability at least $1 - \delta$ under the perturbed weight distribution
`μ`, the uniform score deviation over all $\boldsymbol{x} \in \mathcal{X}$ is at most $\epsilon$. -/
def IsUsefulMechanism {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (𝒳 : Set (EuclideanSpace ℝ (Fin L)))
    (wStar : EuclideanSpace ℝ (Fin F))
    (μ : Measure (EuclideanSpace ℝ (Fin F))) (ε δ : ℝ) : Prop :=
  1 - δ ≤ μ.real {wTilde | ∀ x ∈ 𝒳, |svmScore φ x wTilde - svmScore φ x wStar| ≤ ε}

/-- Definitional expansion of `IsUsefulMechanism`. -/
theorem isUsefulMechanism_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (𝒳 : Set (EuclideanSpace ℝ (Fin L)))
    (wStar : EuclideanSpace ℝ (Fin F))
    (μ : Measure (EuclideanSpace ℝ (Fin F))) (ε δ : ℝ) :
    IsUsefulMechanism φ 𝒳 wStar μ ε δ ↔
      1 - δ ≤ μ.real {wTilde | ∀ x ∈ 𝒳, |svmScore φ x wTilde - svmScore φ x wStar| ≤ ε} :=
  Iff.rfl

/-- Under the uniform coordinate bound $|\phi_i(\boldsymbol{x})| \le \Phi$ on $\mathcal{X}$, the
score perturbation $|f_\phi(\boldsymbol{x}, \tilde{\boldsymbol{w}}) -
f_\phi(\boldsymbol{x}, \boldsymbol{w}^*)|$ is bounded by
$\Phi \sum_{i=1}^F |\tilde{w}_i - w^*_i|$ for every $\boldsymbol{x} \in \mathcal{X}$. -/
theorem abs_svmScore_sub_le_of_coord_bound {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    {𝒳 : Set (EuclideanSpace ℝ (Fin L))} {Φ : ℝ}
    (hΦ : ∀ x ∈ 𝒳, ∀ i : Fin F, |φ x i| ≤ Φ)
    (wTilde wStar : EuclideanSpace ℝ (Fin F))
    {x : EuclideanSpace ℝ (Fin L)} (hx : x ∈ 𝒳) :
    |svmScore φ x wTilde - svmScore φ x wStar| ≤ Φ * ∑ i : Fin F, |wTilde i - wStar i| := by
  rw [← svmScore_sub_right, svmScore_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [star_trivial, PiLp.sub_apply, abs_mul, mul_comm |(wTilde i - wStar i)|]
  exact mul_le_mul_of_nonneg_right (hΦ x hx i) (abs_nonneg _)

/-- Equivalence between the supremum formulation
$\sup_{\boldsymbol{x} \in \mathcal{X}} |f_\phi(\boldsymbol{x}, \tilde{\boldsymbol{w}}) -
f_\phi(\boldsymbol{x}, \boldsymbol{w}^*)| \le \epsilon$ (Eq. (11)) and the pointwise bound
$\forall \boldsymbol{x} \in \mathcal{X}, |f_\phi(\boldsymbol{x}, \tilde{\boldsymbol{w}}) -
f_\phi(\boldsymbol{x}, \boldsymbol{w}^*)| \le \epsilon$ under bounded feature coordinates and
$\epsilon \ge 0$. -/
theorem sSup_image_abs_svmScore_sub_le_iff {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    {𝒳 : Set (EuclideanSpace ℝ (Fin L))} {Φ ε : ℝ} (hε : 0 ≤ ε)
    (hΦ : ∀ x ∈ 𝒳, ∀ i : Fin F, |φ x i| ≤ Φ)
    (wTilde wStar : EuclideanSpace ℝ (Fin F)) :
    sSup ((fun x ↦ |svmScore φ x wTilde - svmScore φ x wStar|) '' 𝒳) ≤ ε ↔
      ∀ x ∈ 𝒳, |svmScore φ x wTilde - svmScore φ x wStar| ≤ ε := by
  by_cases hne : 𝒳.Nonempty
  · have hbdd : BddAbove ((fun x ↦ |svmScore φ x wTilde - svmScore φ x wStar|) '' 𝒳) :=
      ⟨Φ * ∑ i : Fin F, |wTilde i - wStar i|, fun _ ⟨x, hx, hEq⟩ ↦
        hEq ▸ abs_svmScore_sub_le_of_coord_bound φ hΦ wTilde wStar hx⟩
    rw [csSup_le_iff hbdd (hne.image _)]
    simp [Set.mem_image]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [Real.sSup_empty, hε]

/-- For a 1D Laplace distribution `TauCeti.Probability.laplaceMeasure m lam` with $\lambda > 0$, the
exponential moment $\mathbb{E}[\exp(|Y - m| / (2\lambda))]$ equals $2$. -/
private lemma integral_exp_abs_div_two_laplaceMeasure (m : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y : ℝ, Real.exp (|y - m| / (2 * lam)) ∂TauCeti.Probability.laplaceMeasure m lam = 2 := by
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hrate : -(2 * lam)⁻¹ < (0 : ℝ) := neg_lt_zero.mpr (inv_pos.mpr (by linarith))
  rw [TauCeti.Probability.integral_laplaceMeasure_eq]
  simp_rw [smul_eq_mul]
  calc
    ∫ y : ℝ, TauCeti.Probability.laplacePDFReal m lam y * Real.exp (|y - m| / (2 * lam))
        = ∫ y : ℝ, (2 * lam)⁻¹ * Real.exp (-|y - m| / lam) * Real.exp (|y - m| / (2 * lam)) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp only [TauCeti.Probability.laplacePDFReal_of_pos hlam]
    _ = ∫ y : ℝ, (2 * lam)⁻¹ * Real.exp (-|y| / lam) * Real.exp (|y| / (2 * lam)) :=
        integral_sub_right_eq_self
          (fun u : ℝ ↦ (2 * lam)⁻¹ * Real.exp (-|u| / lam) * Real.exp (|u| / (2 * lam))) m
    _ = 2 * ∫ t in Ioi (0 : ℝ), (2 * lam)⁻¹ * Real.exp (-t / lam) * Real.exp (t / (2 * lam)) :=
        integral_comp_abs
          (f := fun t : ℝ ↦ (2 * lam)⁻¹ * Real.exp (-t / lam) * Real.exp (t / (2 * lam)))
    _ = 2 * ∫ t in Ioi (0 : ℝ), (2 * lam)⁻¹ * Real.exp (-(2 * lam)⁻¹ * t) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        field_simp
        ring
    _ = 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi hrate]
        simp
        field_simp

/-- Lower-integral version of `integral_exp_abs_div_two_laplaceMeasure`:
$\int^- \exp(|y - m| / (2\lambda))\,d\mathrm{Lap}(m, \lambda) = 2$. -/
private lemma lintegral_exp_abs_div_two_laplaceMeasure (m : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (|y - m| / (2 * lam)))
      ∂TauCeti.Probability.laplaceMeasure m lam = 2 := by
  have hrate : -(2 * lam)⁻¹ < (0 : ℝ) := neg_lt_zero.mpr (inv_pos.mpr (by linarith))
  have hint : Integrable (fun y : ℝ ↦ Real.exp (|y - m| / (2 * lam)))
      (TauCeti.Probability.laplaceMeasure m lam) := by
    rw [TauCeti.Probability.integrable_laplaceMeasure_iff]
    simp_rw [smul_eq_mul]
    have hIoi : IntegrableOn
        (fun t : ℝ ↦ (2 * lam)⁻¹ * Real.exp (-t / lam) * Real.exp (t / (2 * lam))) (Ioi 0) := by
      refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi hrate 0).const_mul (2 * lam)⁻¹)
        (fun t _ ↦ ?_) measurableSet_Ioi
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    have habs := TauCeti.MeasureTheory.integrable_comp_abs hIoi
    refine (habs.comp_sub_right m).congr (ae_of_all _ fun y ↦ ?_)
    simp only [TauCeti.Probability.laplacePDFReal_of_pos hlam]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_abs_div_two_laplaceMeasure m hlam]
  norm_num

/-- **Probabilistic Accuracy of the Perturbed SVM Mechanism
(`\label{eq:useful_mechanism}`, Eq. (11), Rubinstein et al. 2012, Theorem 11)**:
if $|\phi_i(\boldsymbol{x})| \le \Phi$ for all $\boldsymbol{x} \in \mathcal{X}$
and $i = 1, \dots, F$ with $\Phi > 0$, $\epsilon > 0$, $\delta \in (0, 1)$, and
the Laplace noise scale satisfies $0 < \lambda \le \frac{\epsilon}{2 \Phi (F - \ln \delta)}$,
then `InformationTheory.laplaceEuclideanMeasure wStar lam` is $(\epsilon, \delta)$-useful. -/
theorem isUsefulMechanism_laplaceEuclideanMeasure {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (𝒳 : Set (EuclideanSpace ℝ (Fin L)))
    (wStar : EuclideanSpace ℝ (Fin F))
    {Φ ε δ lam : ℝ} (hΦ : 0 < Φ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcoord : ∀ x ∈ 𝒳, ∀ i : Fin F, |φ x i| ≤ Φ)
    (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ ε / (2 * Φ * ((F : ℝ) - Real.log δ))) :
    IsUsefulMechanism φ 𝒳 wStar
      (InformationTheory.laplaceEuclideanMeasure wStar lam) ε δ := by
  rw [isUsefulMechanism_def]
  set μ := InformationTheory.laplaceEuclideanMeasure wStar lam
  have hprob_pi : IsProbabilityMeasure
      (InformationTheory.laplacePiMeasure (WithLp.ofLp wStar) lam) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hlam_pos (WithLp.ofLp wStar)
  have hprob : IsProbabilityMeasure μ :=
    InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos wStar
  let S_l1 : Set (EuclideanSpace ℝ (Fin F)) :=
    {wTilde | ∑ i : Fin F, |wTilde i - wStar i| ≤ ε / Φ}
  have hS_l1_meas : MeasurableSet S_l1 :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      ((PiLp.continuous_apply 2 _ i).measurable.sub measurable_const).norm) measurable_const
  have hsub : S_l1 ⊆ {wTilde | ∀ x ∈ 𝒳, |svmScore φ x wTilde - svmScore φ x wStar| ≤ ε} := by
    intro wTilde hw x hx
    calc
      |svmScore φ x wTilde - svmScore φ x wStar|
          ≤ Φ * ∑ i : Fin F, |wTilde i - wStar i| :=
        abs_svmScore_sub_le_of_coord_bound φ hcoord wTilde wStar hx
      _ ≤ Φ * (ε / Φ) := mul_le_mul_of_nonneg_left hw hΦ.le
      _ = ε := mul_div_cancel₀ ε hΦ.ne'
  let g : EuclideanSpace ℝ (Fin F) → ℝ≥0∞ :=
    fun wTilde ↦ ENNReal.ofReal (Real.exp ((∑ i : Fin F, |wTilde i - wStar i|) / (2 * lam)))
  have hg_meas : Measurable g := by
    unfold g
    refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const (2 * lam)
    exact ((PiLp.continuous_apply 2 _ i).measurable.sub measurable_const).norm
  have hlintegral_g : ∫⁻ wTilde, g wTilde ∂μ = (2 : ℝ≥0∞) ^ F := by
    have hto : Measurable (WithLp.toLp 2 : (Fin F → ℝ) → EuclideanSpace ℝ (Fin F)) :=
      WithLp.measurable_toLp 2 (Fin F → ℝ)
    dsimp only [μ]
    rw [InformationTheory.laplaceEuclideanMeasure_def,
      lintegral_map hg_meas hto, InformationTheory.laplacePiMeasure_def]
    have hprod_eq : (fun x : Fin F → ℝ ↦ g (WithLp.toLp 2 x)) =
        fun x : Fin F → ℝ ↦ ∏ i : Fin F,
          ENNReal.ofReal (Real.exp (|x i - wStar i| / (2 * lam))) := by
      funext x
      simp only [g, Finset.sum_div, Real.exp_sum]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le
    have : ∀ i : Fin F, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (wStar i) lam) :=
      fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hlam_pos (wStar i)
    rw [hprod_eq, TauCeti.lintegral_fintype_prod_eq_prod
      (f := fun (i : Fin F) (y : ℝ) ↦ ENNReal.ofReal (Real.exp (|y - wStar i| / (2 * lam))))
      _ fun i ↦ by fun_prop]
    have hterm : ∀ i : Fin F,
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (|y - wStar i| / (2 * lam)))
          ∂TauCeti.Probability.laplaceMeasure (wStar i) lam = 2 :=
      fun i ↦ lintegral_exp_abs_div_two_laplaceMeasure (wStar i) hlam_pos
    simp [hterm]
  have hmarkov :
      ENNReal.ofReal (Real.exp (ε / (2 * Φ * lam))) * μ S_l1ᶜ ≤ (2 : ℝ≥0∞) ^ F := by
    have hsub_markov :
        S_l1ᶜ ⊆ {wTilde | ENNReal.ofReal (Real.exp (ε / (2 * Φ * lam))) ≤ g wTilde} := by
      intro wTilde hw
      simp only [S_l1, mem_compl_iff, mem_ofPred_eq, not_le] at hw ⊢
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hdiv : (ε / Φ) / (2 * lam) ≤ (∑ i : Fin F, |wTilde i - wStar i|) / (2 * lam) :=
        div_le_div_of_nonneg_right hw.le (by linarith)
      have hrew : (ε / Φ) / (2 * lam) = ε / (2 * Φ * lam) := by
        rw [div_div]
        ring_nf
      rwa [← hrew]
    calc
      ENNReal.ofReal (Real.exp (ε / (2 * Φ * lam))) * μ S_l1ᶜ
          ≤ ENNReal.ofReal (Real.exp (ε / (2 * Φ * lam))) *
              μ {wTilde | ENNReal.ofReal (Real.exp (ε / (2 * Φ * lam))) ≤ g wTilde} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub_markov) zero_le
      _ ≤ ∫⁻ wTilde, g wTilde ∂μ :=
        mul_meas_ge_le_lintegral₀ hg_meas.aemeasurable _
      _ = (2 : ℝ≥0∞) ^ F := hlintegral_g
  have hmarkov_real :
      Real.exp (ε / (2 * Φ * lam)) * μ.real S_l1ᶜ ≤ (2 : ℝ) ^ F := by
    have hfin : (2 : ℝ≥0∞) ^ F ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have htoReal := ENNReal.toReal_mono hfin hmarkov
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      using htoReal
  have hcompl_le : μ.real S_l1ᶜ ≤ δ := by
    have h2_le_exp : (2 : ℝ) ^ F ≤ Real.exp (F : ℝ) := by
      rw [← Real.exp_one_rpow (F : ℝ), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) F
    have hlog_neg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
    have hdenom_pos : 0 < (F : ℝ) - Real.log δ := by
      have : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg F
      linarith
    have hF_sub_log : (F : ℝ) - Real.log δ ≤ ε / (2 * Φ * lam) := by
      have h1 : lam * (2 * Φ * ((F : ℝ) - Real.log δ)) ≤ ε :=
        (le_div_iff₀ (mul_pos (mul_pos zero_lt_two hΦ) hdenom_pos)).mp hlam_le
      rw [le_div_iff₀ (mul_pos (mul_pos zero_lt_two hΦ) hlam_pos)]
      linarith
    have hexp_bound : Real.exp (F : ℝ) ≤ δ * Real.exp (ε / (2 * Φ * lam)) := by
      rw [← Real.exp_log hδ0, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul : Real.exp (ε / (2 * Φ * lam)) * μ.real S_l1ᶜ ≤
        Real.exp (ε / (2 * Φ * lam)) * δ := by
      linarith
    exact le_of_mul_le_mul_left hmul (Real.exp_pos _)
  have hS_l1_ge : 1 - δ ≤ μ.real S_l1 := by
    have hsum : μ.real S_l1 + μ.real S_l1ᶜ = 1 :=
      probReal_add_probReal_compl hS_l1_meas
    linarith
  exact hS_l1_ge.trans (measureReal_mono hsub)

end Papers.arxiv_2102_03785
