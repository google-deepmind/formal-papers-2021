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

public import Papers.arxiv_2102_03785.Preliminaries
public import PaperLib.Probability.Distributions.MultivariateAsymmetricLaplace
public import PaperLib.Probability.Distributions.Elliptical
public import PaperLib.Optimization.Conic.SecondOrderCone
import TauCeti.Probability.Distributions.Laplace.Affine

/-!
# Counterfactual Explanations and Robust Deterministic Equivalence

This module formalizes Section 3 and the first half of Section 3.1 of Rami Mochaourab, Sugandh
Sinha, Stanley Greenstein, and Panagiotis Papapetrou, *"Robust Explanations for Private Support
Vector Machines"* (`arXiv:2102.03785v2`):

1. **Counterfactual Explanations (Section 3, Definition 1)**:
   - The deterministic counterfactual constraint $y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le 0$
     (`counterfactualFeasibleSet`, `\label{eq:constraint_reformulation}`, Eq. (12b)) and the
     counterfactual explanation optimization problem (`IsCounterfactualExplanation`,
     `\label{prob:explain}`, Eq. (12a)–(12b)).
   - The relationship between the linear inequality $y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le
     0$ and opposite binary classification $h_\phi(\boldsymbol{x}, \boldsymbol{w}) \ne y'$
     (`paper.tex:233`).
2. **Symmetric Multivariate Laplace Uncertainty Model (Section 3.1, Eq. (13))**:
   - The isotropic symmetric multivariate Laplace distribution
     $\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$ (`mvLaplaceIsoMeasure`,
     `\label{eq:xi}`, Eq. (13)) built directly on the canonical
     `ProbabilityTheory.multivariateAsymmetricLaplaceMeasure` carrier with mean
     $\tilde{\boldsymbol{w}}$ (`integral_id_mvLaplaceIsoMeasure`) and exact covariance matrix
     $2\lambda^2 \boldsymbol{I}$ (`covMatrix_mvLaplaceIsoMeasure`), characteristic function
     $\Psi(\boldsymbol{t}) = \exp(i\tilde{\boldsymbol{w}}^\top\boldsymbol{t}) /
     (1 + \lambda^2 \|\boldsymbol{t}\|^2)$ (`charFun_mvLaplaceIsoMeasure`), elliptical symmetry
     (`isEllipticallySymmetric_mvLaplaceIsoMeasure`, `isEllipticalWith_mvLaplaceIsoMeasure`),
     1D Laplace projections $\mathrm{Lap}(\langle \boldsymbol{v}, \tilde{\boldsymbol{w}} \rangle,
     \lambda \|\boldsymbol{v}\|)$ (`map_inner_mvLaplaceIsoMeasure`), and 1D coincidence with the
     coordinatewise i.i.d. Laplace law (`mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`).
3. **Deterministic Equivalent of Chance-Constrained Robust Explanations (Repaired Proposition 1)**:
   - The probabilistic counterfactual constraint
     $\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge p$ (`IsRobustProbFeasible`,
     `\label{eq:prob_constraint}`, `\label{prob:robust_explain_constraint}`, Eq. (14), (15b)).
   - The sharp repaired deterministic constraint function
     $g(\boldsymbol{x}) := y' \phi(\boldsymbol{x})^\top \tilde{\boldsymbol{w}} -
     \lambda \ln(2(1-p)) \|\phi(\boldsymbol{x})\|$ (`robustConstraintFun`) together with the
     paper's literal expression `paperLiteralRobustConstraintFun` (which includes a spurious
     factor $\sqrt{2}$; see `README.md#formalization-notes` and `Counterexamples.lean`).
   - **Repaired Proposition 1 (`\label{prop:chanceConst}`)**: exact equivalence between Eq. (15b)
     and $g(\boldsymbol{x}) \le 0$ for $p \in [1/2, 1)$, $\lambda \ge 0$, and $y' \in \{-1, 1\}$
     (`isRobustProbFeasible_iff_robustConstraintFun_nonpos`), exact equivalence of the
     minimization problems (`isRobustCounterfactualExplanation_iff`), and conservative sufficiency
     of the paper's literal Eq. (16b) constraint
     (`isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos`).
   - Reduction at $p = 1/2$ to the non-robust counterfactual problem (`paper.tex:272`),
     impossibility of $p = 1$ for $\lambda > 0$ and $\phi(\boldsymbol{x}) \ne 0$, and monotonicity
     of the robust feasible set in both $\lambda$ and $p$.
   - The repaired linear SVM ($\phi(\boldsymbol{x}) = \boldsymbol{x}$) second-order cone program
     (SOCP) reformulation (Eq. (17), `paper.tex:274-278`), its embedding into
     `ProperCone.secondOrderCone`, and convexity of the linear robust feasible set.

## Main declarations

- `Papers.«arxiv-2102.03785».counterfactualFeasibleSet`
- `Papers.«arxiv-2102.03785».IsCounterfactualExplanation`
- `Papers.«arxiv-2102.03785».mvLaplaceIsoMeasure`
- `Papers.«arxiv-2102.03785».charFun_mvLaplaceIsoMeasure`
- `Papers.«arxiv-2102.03785».integral_id_mvLaplaceIsoMeasure`
- `Papers.«arxiv-2102.03785».covMatrix_mvLaplaceIsoMeasure`
- `Papers.«arxiv-2102.03785».isEllipticallySymmetric_mvLaplaceIsoMeasure`
- `Papers.«arxiv-2102.03785».map_inner_mvLaplaceIsoMeasure`
- `Papers.«arxiv-2102.03785».mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`
- `Papers.«arxiv-2102.03785».IsRobustProbFeasible`
- `Papers.«arxiv-2102.03785».robustConstraintFun`
- `Papers.«arxiv-2102.03785».paperLiteralRobustConstraintFun`
- `Papers.«arxiv-2102.03785».robustDeterministicFeasibleSet`
- `Papers.«arxiv-2102.03785».isRobustProbFeasible_iff_robustConstraintFun_nonpos`
- `Papers.«arxiv-2102.03785».isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos`
- `Papers.«arxiv-2102.03785».IsRobustCounterfactualExplanation`
- `Papers.«arxiv-2102.03785».IsDeterministicRobustExplanation`
- `Papers.«arxiv-2102.03785».isRobustCounterfactualExplanation_iff`
- `Papers.«arxiv-2102.03785».linearRobustConstraint_iff_norm_le`
- `Papers.«arxiv-2102.03785».linearRobustConstraint_iff_mem_secondOrderCone`
- `Papers.«arxiv-2102.03785».convex_robustDeterministicFeasibleSet_id`

## Source correspondence

- Definition 1, `\label{prob:explain}`, `\label{eq:constraint_reformulation}` Eq. (12a)–(12b)
  (`paper.tex:222-234`): `counterfactualFeasibleSet`, `IsCounterfactualExplanation`,
  `mem_counterfactualFeasibleSet_iff_svmClassify_ne`
- `\label{eq:xi}` Eq. (13) (`paper.tex:241-244, 265`): `mvLaplaceIsoMeasure`,
  `charFun_mvLaplaceIsoMeasure`, `integral_id_mvLaplaceIsoMeasure`,
  `covMatrix_mvLaplaceIsoMeasure`, `isSphericallySymmetric_mvLaplaceIsoMeasure_zero`,
  `isEllipticalWith_mvLaplaceIsoMeasure`, `isEllipticallySymmetric_mvLaplaceIsoMeasure`,
  `map_inner_mvLaplaceIsoMeasure`, `mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`
- `\label{eq:prob_constraint}` Eq. (14), Proposition 1 `\label{prop:chanceConst}`,
  `\label{prob:robust_explain}`, `\label{prob:robust_explain_constraint}` Eq. (15a)–(15b),
  `\label{prob:robust_explain1}`, `\label{eq:prob_constraint_ref}` Eq. (16a)–(16b)
  (`paper.tex:245-273`): `IsRobustProbFeasible`, `robustConstraintFun`,
  `paperLiteralRobustConstraintFun`, `robustDeterministicFeasibleSet`,
  `isRobustProbFeasible_iff_robustConstraintFun_nonpos`,
  `isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos`,
  `IsRobustCounterfactualExplanation`, `IsDeterministicRobustExplanation`,
  `isRobustCounterfactualExplanation_iff`, `robustConstraintFun_half`,
  `robustDeterministicFeasibleSet_half`, `not_isRobustProbFeasible_one_of_ne_zero`
- Eq. (17) (`paper.tex:274-278`): `linearRobustConstraint_iff_norm_le`,
  `linearRobustConstraint_iff_mem_secondOrderCone`, `convex_robustDeterministicFeasibleSet_id`

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2102.03785/Counterexamples.lean`:
1. In `paper.tex:250-264` (Proposition 1 `\label{prop:chanceConst}`, Eq. (16b), and downstream
   Eqs. (17)–(19)), the deterministic equivalent omits the endpoint restriction $p < 1$ and
   includes a spurious factor $\sqrt{2}$ in $\lambda\sqrt{2}\ln(2(1-p))\|\phi(\boldsymbol{x})\|$.
   Under $\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2\boldsymbol{I})$, every 1D projection
   $\langle \boldsymbol{v}, \boldsymbol{\xi} \rangle$ has law
   $\mathrm{Lap}(\langle \boldsymbol{v}, \tilde{\boldsymbol{w}} \rangle,
   \lambda \|\boldsymbol{v}\|)$ with scale $\lambda \|\boldsymbol{v}\|$ (variance
   $2\lambda^2 \|\boldsymbol{v}\|^2$), so the exact deterministic equivalent for $p \in [1/2, 1)$
   is $y'\phi(\boldsymbol{x})^\top\tilde{\boldsymbol{w}} -
   \lambda\ln(2(1-p))\|\phi(\boldsymbol{x})\| \le 0$.
2. In `paper.tex:240-244`, the i.i.d. coordinate Laplace law Eq. (9) coincides with Eq. (13) for
   $F = 1$ (`mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`), but for $F \ge 2$ and
   $\lambda > 0$ it is distinct and not elliptically symmetric (proved in `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2102_03785

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Section 3: Counterfactual Explanations (Definition 1) -/

/-- The feasible set $\{\boldsymbol{x} \in \mathbb{R}^L \mid y' f_\phi(\boldsymbol{x},
\boldsymbol{w}) \le 0\}$ of the non-robust counterfactual explanation problem
(`\label{eq:constraint_reformulation}`, Eq. (12b)). -/
def counterfactualFeasibleSet {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (w : EuclideanSpace ℝ (Fin F)) (y' : ℝ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {x | y' * svmScore φ x w ≤ 0}

/-- Definitional membership in `counterfactualFeasibleSet φ w y'`. -/
@[simp, grind =]
theorem mem_counterfactualFeasibleSet_iff {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (w : EuclideanSpace ℝ (Fin F)) (y' : ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ counterfactualFeasibleSet φ w y' ↔ y' * svmScore φ x w ≤ 0 := by
  rw [counterfactualFeasibleSet]
  rfl

/-- **Definition 1 (`\label{prob:explain}`, Eq. (12a)–(12b))**: given an SVM classifier with weight
vector $\boldsymbol{w}$, a counterfactual explanation for the classification $y'$ of a data instance
$\boldsymbol{x}'$ with respect to distance $d$ is an optimal solution $\boldsymbol{x}^*$ minimizing
$d(\boldsymbol{x}, \boldsymbol{x}')$ over $\boldsymbol{x} \in \mathbb{R}^L$ subject to
$y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le 0$. -/
def IsCounterfactualExplanation {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (w : EuclideanSpace ℝ (Fin F)) (x' : EuclideanSpace ℝ (Fin L)) (y' : ℝ)
    (xStar : EuclideanSpace ℝ (Fin L)) : Prop :=
  xStar ∈ counterfactualFeasibleSet φ w y' ∧
    ∀ x ∈ counterfactualFeasibleSet φ w y', d xStar x' ≤ d x x'

/-- Definitional expansion of `IsCounterfactualExplanation`. -/
theorem isCounterfactualExplanation_def {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (w : EuclideanSpace ℝ (Fin F)) (x' : EuclideanSpace ℝ (Fin L)) (y' : ℝ)
    (xStar : EuclideanSpace ℝ (Fin L)) :
    IsCounterfactualExplanation d φ w x' y' xStar ↔
      xStar ∈ counterfactualFeasibleSet φ w y' ∧
        ∀ x ∈ counterfactualFeasibleSet φ w y', d xStar x' ≤ d x x' := by
  rw [IsCounterfactualExplanation]

/-- Whenever $\boldsymbol{x}$ achieves the opposite binary classification
$h_\phi(\boldsymbol{x}, \boldsymbol{w}) \ne y'$ for $y' \in \{-1, 1\}$, it satisfies the
counterfactual constraint $y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le 0$ (`paper.tex:233`). -/
theorem mem_counterfactualFeasibleSet_of_svmClassify_ne {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (w : EuclideanSpace ℝ (Fin F)) {y' : ℝ} (hy' : IsBinaryLabel y')
    {x : EuclideanSpace ℝ (Fin L)} (hne : svmClassify φ x w ≠ y') :
    x ∈ counterfactualFeasibleSet φ w y' := by
  rw [mem_counterfactualFeasibleSet_iff]
  rcases (isBinaryLabel_def y').mp hy' with rfl | rfl
  · have h1 : svmClassify φ x w = 1 := by
      rcases (isBinaryLabel_def _).mp (isBinaryLabel_svmClassify φ x w) with h | h
      · exact absurd h hne
      · exact h
    have hscore : 0 ≤ svmScore φ x w := (svmClassify_eq_one_iff φ x w).mp h1
    linarith
  · have h1 : svmClassify φ x w = -1 := by
      rcases (isBinaryLabel_def _).mp (isBinaryLabel_svmClassify φ x w) with h | h
      · exact h
      · exact absurd h hne
    have hscore : svmScore φ x w < 0 := (svmClassify_eq_neg_one_iff φ x w).mp h1
    linarith

/-- Away from the decision boundary $f_\phi(\boldsymbol{x}, \boldsymbol{w}) = 0$, the counterfactual
constraint $y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le 0$ is equivalent to opposite binary
classification $h_\phi(\boldsymbol{x}, \boldsymbol{w}) \ne y'$ (`paper.tex:233`). -/
theorem mem_counterfactualFeasibleSet_iff_svmClassify_ne {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (w : EuclideanSpace ℝ (Fin F)) {y' : ℝ} (hy' : IsBinaryLabel y')
    {x : EuclideanSpace ℝ (Fin L)} (hbd : svmScore φ x w ≠ 0) :
    x ∈ counterfactualFeasibleSet φ w y' ↔ svmClassify φ x w ≠ y' := by
  refine ⟨fun h hEq ↦ ?_, mem_counterfactualFeasibleSet_of_svmClassify_ne φ w hy'⟩
  rw [mem_counterfactualFeasibleSet_iff] at h
  rcases (isBinaryLabel_def y').mp hy' with rfl | rfl
  · have hscore : svmScore φ x w < 0 := (svmClassify_eq_neg_one_iff φ x w).mp hEq
    linarith
  · have hscore : 0 ≤ svmScore φ x w := (svmClassify_eq_one_iff φ x w).mp hEq
    have hpos : 0 < svmScore φ x w := lt_of_le_of_ne hscore hbd.symm
    linarith

/-! ### Section 3.1: Symmetric Multivariate Laplace Distribution (Eq. (13)) -/

/-- The scalar covariance matrix $(2 \lambda^2) \boldsymbol{I}_F$ is positive semidefinite for
every $\lambda \in \mathbb{R}$. -/
private lemma posSemidef_two_mul_sq_smul_one (F : ℕ) (lam : ℝ) :
    ((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 2 * lam ^ 2)

/-- The isotropic symmetric multivariate Laplace distribution
$\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$ (`\label{eq:xi}`, Eq. (13),
`paper.tex:241-244`) on `EuclideanSpace ℝ (Fin F)` with location (mean) $\tilde{\boldsymbol{w}}$
and exact covariance matrix $2\lambda^2 \boldsymbol{I}$, defined via the canonical
`ProbabilityTheory.multivariateAsymmetricLaplaceMeasure` carrier. -/
noncomputable def mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin F)) :=
  (ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
    ((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ))).map (fun z ↦ z + wTilde)

/-- Definitional expansion of `mvLaplaceIsoMeasure wTilde lam`. -/
theorem mvLaplaceIsoMeasure_def {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    mvLaplaceIsoMeasure wTilde lam =
      (ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
        ((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ))).map (fun z ↦ z + wTilde) := by
  rw [mvLaplaceIsoMeasure]

/-- `mvLaplaceIsoMeasure wTilde lam` is a probability measure on `EuclideanSpace ℝ (Fin F)` for all
parameters $\tilde{\boldsymbol{w}}$ and $\lambda$. -/
instance isProbabilityMeasure_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    IsProbabilityMeasure (mvLaplaceIsoMeasure wTilde lam) := by
  rw [mvLaplaceIsoMeasure_def]
  have : IsProbabilityMeasure
      (ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
        ((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ))) :=
    ProbabilityTheory.isProbabilityMeasure_multivariateAsymmetricLaplaceMeasure 0
      (posSemidef_two_mul_sq_smul_one F lam)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Quadratic form evaluation for $(2\lambda^2 \boldsymbol{I}_F)$. -/
private lemma dotProduct_two_mul_sq_smul_one_mulVec {F : ℕ} (lam : ℝ)
    (t : EuclideanSpace ℝ (Fin F)) :
    t.ofLp ⬝ᵥ (((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ)).mulVec t.ofLp) =
      2 * lam ^ 2 * ‖t‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm]

/-- Characteristic function of `mvLaplaceIsoMeasure wTilde lam`:
$\Psi(\boldsymbol{t}) = \frac{\exp(i \langle \tilde{\boldsymbol{w}}, \boldsymbol{t} \rangle)}
{1 + \lambda^2 \|\boldsymbol{t}\|^2}$ (Kotz, Kozubowski, and Podgórski 2001, Ch. 5;
`paper.tex:265`). -/
theorem charFun_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) (t : EuclideanSpace ℝ (Fin F)) :
    charFun (mvLaplaceIsoMeasure wTilde lam) t =
      Complex.exp ((⟪wTilde, t⟫ : ℝ) * Complex.I) /
        (1 + ((lam ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ)) := by
  rw [mvLaplaceIsoMeasure_def, MeasureTheory.charFun_map_add_const,
    ProbabilityTheory.charFun_multivariateAsymmetricLaplaceMeasure 0
      (posSemidef_two_mul_sq_smul_one F lam) t,
    dotProduct_two_mul_sq_smul_one_mulVec]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, sub_zero, one_div]
  have hhalf : (2⁻¹ : ℂ) * ((2 * lam ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) =
      ((lam ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hhalf, inv_mul_eq_div]

/-- Mean of `mvLaplaceIsoMeasure wTilde lam`:
$\mathbb{E}[\boldsymbol{\xi}] = \tilde{\boldsymbol{w}}$ (`\label{eq:xi}`, Eq. (13)). -/
theorem integral_id_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    ∫ ξ, ξ ∂(mvLaplaceIsoMeasure wTilde lam) = wTilde := by
  set μ0 := ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
    ((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ))
  have : IsProbabilityMeasure μ0 :=
    ProbabilityTheory.isProbabilityMeasure_multivariateAsymmetricLaplaceMeasure 0
      (posSemidef_two_mul_sq_smul_one F lam)
  rw [mvLaplaceIsoMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hint_id : Integrable (fun z : EuclideanSpace ℝ (Fin F) ↦ z) μ0 :=
    ProbabilityTheory.integrable_id_multivariateAsymmetricLaplaceMeasure 0 _
  rw [integral_add hint_id (integrable_const wTilde),
    ProbabilityTheory.integral_id_multivariateAsymmetricLaplaceMeasure 0
      (posSemidef_two_mul_sq_smul_one F lam),
    integral_const, probReal_univ, one_smul, zero_add]

/-- Exact covariance matrix of `mvLaplaceIsoMeasure wTilde lam`:
$\mathrm{Cov}(\boldsymbol{\xi}) = 2\lambda^2 \boldsymbol{I}$ (`\label{eq:xi}`, Eq. (13),
`paper.tex:241-244`). -/
theorem covMatrix_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    TauCeti.covMatrix (mvLaplaceIsoMeasure wTilde lam) =
      (2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ) := by
  set μ0 := ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
    ((2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ))
  have : IsProbabilityMeasure μ0 :=
    ProbabilityTheory.isProbabilityMeasure_multivariateAsymmetricLaplaceMeasure 0
      (posSemidef_two_mul_sq_smul_one F lam)
  have hcov0 : TauCeti.covMatrix μ0 = (2 * lam ^ 2) • (1 : Matrix (Fin F) (Fin F) ℝ) := by
    rw [ProbabilityTheory.covMatrix_multivariateAsymmetricLaplaceMeasure 0
      (posSemidef_two_mul_sq_smul_one F lam)]
    ext i j
    simp
  rw [← hcov0]
  ext i j
  rw [mvLaplaceIsoMeasure_def, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply]
  rw [ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  have hadd_i : ((fun z : EuclideanSpace ℝ (Fin F) ↦ z i) ∘ fun z ↦ z + wTilde) =
      (fun z ↦ z i + wTilde i) := rfl
  have hadd_j : ((fun z : EuclideanSpace ℝ (Fin F) ↦ z j) ∘ fun z ↦ z + wTilde) =
      (fun z ↦ z j + wTilde j) := rfl
  have hint_id : Integrable (fun z : EuclideanSpace ℝ (Fin F) ↦ z) μ0 :=
    ProbabilityTheory.integrable_id_multivariateAsymmetricLaplaceMeasure 0 _
  have hint_i : Integrable (fun z : EuclideanSpace ℝ (Fin F) ↦ z i) μ0 := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_id
  have hint_j : Integrable (fun z : EuclideanSpace ℝ (Fin F) ↦ z j) μ0 := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint_id
  change cov[((fun z : EuclideanSpace ℝ (Fin F) ↦ z i) ∘ fun z ↦ z + wTilde),
      ((fun z : EuclideanSpace ℝ (Fin F) ↦ z j) ∘ fun z ↦ z + wTilde); μ0] =
    cov[fun z ↦ z i, fun z ↦ z j; μ0]
  rw [hadd_i, hadd_j,
    ProbabilityTheory.covariance_add_const_left hint_i,
    ProbabilityTheory.covariance_add_const_right hint_j]

/-- The centered isotropic multivariate Laplace law `mvLaplaceIsoMeasure 0 lam` is spherically
symmetric (orthogonally invariant) on `EuclideanSpace ℝ (Fin F)`. -/
theorem isSphericallySymmetric_mvLaplaceIsoMeasure_zero (F : ℕ) (lam : ℝ) :
    ProbabilityTheory.IsSphericallySymmetric
      (mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) lam) := by
  intro U
  have : IsProbabilityMeasure
      ((mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) lam).map U) :=
    (Measure.isProbabilityMeasure_map_iff U.continuous.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  have hchar_map : charFun ((mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) lam).map U) t =
      charFun (mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) lam) (U.symm t) := by
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
      integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [U.inner_map_eq_flip z t]
  rw [hchar_map, charFun_mvLaplaceIsoMeasure, charFun_mvLaplaceIsoMeasure, U.symm.norm_map]
  simp

/-- `mvLaplaceIsoMeasure wTilde lam` satisfies `ProbabilityTheory.IsEllipticalWith` with location
`wTilde`, dispersion factor `lam • 1`, and canonical spherical generator
`multivariateAsymmetricLaplaceMeasure 0 ((2 : ℝ) • 1)`. -/
theorem isEllipticalWith_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    ProbabilityTheory.IsEllipticalWith wTilde
      (lam • (1 : Matrix (Fin F) (Fin F) ℝ))
      (ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
        ((2 : ℝ) • (1 : Matrix (Fin F) (Fin F) ℝ)))
      (mvLaplaceIsoMeasure wTilde lam) := by
  have hQ_eq : ProbabilityTheory.multivariateAsymmetricLaplaceMeasure (0 : EuclideanSpace ℝ (Fin F))
      ((2 : ℝ) • (1 : Matrix (Fin F) (Fin F) ℝ)) =
      mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) 1 := by
    rw [mvLaplaceIsoMeasure_def]
    simp only [one_pow, mul_one, add_zero, Measure.map_id']
  refine ⟨?_, ?_⟩
  · rw [hQ_eq]
    exact isSphericallySymmetric_mvLaplaceIsoMeasure_zero F 1
  · rw [hQ_eq]
    have : IsProbabilityMeasure
        ((mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) 1).map
          (ProbabilityTheory.ellipticalTransform wTilde
            (lam • (1 : Matrix (Fin F) (Fin F) ℝ)))) :=
      (Measure.isProbabilityMeasure_map_iff
        (ProbabilityTheory.measurable_ellipticalTransform _ _).aemeasurable).mpr inferInstance
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_mvLaplaceIsoMeasure]
    have htrans : ProbabilityTheory.ellipticalTransform wTilde
        (lam • (1 : Matrix (Fin F) (Fin F) ℝ)) = fun z ↦ lam • z + wTilde := by
      funext z
      simp [ProbabilityTheory.ellipticalTransform_apply]
    have hcomp : ((mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) 1).map
        (ProbabilityTheory.ellipticalTransform wTilde
          (lam • (1 : Matrix (Fin F) (Fin F) ℝ)))) =
        ((mvLaplaceIsoMeasure (0 : EuclideanSpace ℝ (Fin F)) 1).map (lam • ·)).map
          (· + wTilde) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), htrans]
      rfl
    rw [hcomp, MeasureTheory.charFun_map_add_const, MeasureTheory.charFun_map_smul,
      charFun_mvLaplaceIsoMeasure]
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow,
      one_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_mul_eq_div]

/-- `mvLaplaceIsoMeasure wTilde lam` is elliptically symmetric on `EuclideanSpace ℝ (Fin F)`
(`paper.tex:265`, citing Kotz, Kozubowski, and Podgórski 2001). -/
theorem isEllipticallySymmetric_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ) :
    ProbabilityTheory.IsEllipticallySymmetric (mvLaplaceIsoMeasure wTilde lam) := by
  have hS : ((2 : ℝ) • (1 : Matrix (Fin F) (Fin F) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨wTilde, lam • (1 : Matrix (Fin F) (Fin F) ℝ),
    ProbabilityTheory.multivariateAsymmetricLaplaceMeasure 0
      ((2 : ℝ) • (1 : Matrix (Fin F) (Fin F) ℝ)),
    ProbabilityTheory.isProbabilityMeasure_multivariateAsymmetricLaplaceMeasure 0 hS,
    isEllipticalWith_mvLaplaceIsoMeasure wTilde lam⟩

/-- For any nonzero vector $\boldsymbol{v} \in \mathbb{R}^F$ and positive scale $\lambda > 0$, the
1D linear projection $\boldsymbol{\xi} \mapsto \langle \boldsymbol{v}, \boldsymbol{\xi} \rangle$
under `mvLaplaceIsoMeasure wTilde lam` has the 1D Laplace distribution
`TauCeti.Probability.laplaceMeasure ⟪v, wTilde⟫ (lam * ‖v‖)` (mean $\langle \boldsymbol{v},
\tilde{\boldsymbol{w}} \rangle$, scale $\lambda \|\boldsymbol{v}\|$, variance
$2\lambda^2 \|\boldsymbol{v}\|^2$). -/
theorem map_inner_mvLaplaceIsoMeasure {F : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin F)} (hv : v ≠ 0) :
    (mvLaplaceIsoMeasure wTilde lam).map (fun ξ ↦ ⟪v, ξ⟫) =
      TauCeti.Probability.laplaceMeasure ⟪v, wTilde⟫ (lam * ‖v‖) := by
  have hscale_pos : 0 < lam * ‖v‖ := mul_pos hlam (norm_pos_iff.mpr hv)
  have : IsProbabilityMeasure
      ((mvLaplaceIsoMeasure wTilde lam).map (fun ξ ↦ ⟪v, ξ⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure ⟪v, wTilde⟫ (lam * ‖v‖)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hscale_pos ⟪v, wTilde⟫
  apply Measure.ext_of_charFun
  ext s
  have hchar_proj : charFun ((mvLaplaceIsoMeasure wTilde lam).map (fun ξ ↦ ⟪v, ξ⟫)) s =
      charFun (mvLaplaceIsoMeasure wTilde lam) (s • v) := by
    rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    congr 1
    rw [real_inner_smul_right, real_inner_comm]
    push_cast
    ring
  rw [hchar_proj, charFun_mvLaplaceIsoMeasure,
    TauCeti.Probability.charFun_laplaceMeasure hscale_pos ⟪v, wTilde⟫ s]
  have hnum : ((⟪wTilde, s • v⟫ : ℝ) : ℂ) * Complex.I =
      Complex.I * (⟪v, wTilde⟫ : ℂ) * (s : ℂ) := by
    rw [real_inner_smul_right, real_inner_comm]
    push_cast
    ring
  have hden : (1 : ℂ) + ((lam ^ 2 * ‖s • v‖ ^ 2 : ℝ) : ℂ) =
      1 + ((lam * ‖v‖ : ℝ) : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  rw [hnum, hden]

/-- In dimension $F = 1$ with $\lambda > 0$, the isotropic multivariate Laplace distribution
`mvLaplaceIsoMeasure wTilde lam` (Eq. (13)) coincides identically with the coordinatewise Laplace
distribution `InformationTheory.laplaceEuclideanMeasure wTilde lam` (Eq. (9)). (By contrast, in
dimension $F \ge 2$ they differ; see `Counterexamples.lean`.) -/
theorem mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one
    (wTilde : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : 0 < lam) :
    mvLaplaceIsoMeasure wTilde lam =
      InformationTheory.laplaceEuclideanMeasure wTilde lam := by
  have : IsProbabilityMeasure (InformationTheory.laplaceEuclideanMeasure wTilde lam) :=
    InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure hlam wTilde
  have : ∀ i : Fin 1, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (wTilde i) lam) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hlam (wTilde i)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_mvLaplaceIsoMeasure, InformationTheory.laplaceEuclideanMeasure_def,
    InformationTheory.laplacePiMeasure_def, MeasureTheory.charFun_pi]
  simp only [Fin.prod_univ_one]
  rw [TauCeti.Probability.charFun_laplaceMeasure hlam (wTilde 0) (t 0)]
  have hinner_w : ⟪wTilde, t⟫ = wTilde 0 * t 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hnorm_t : ‖t‖ ^ 2 = (t 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinner_w, hnorm_t]
  push_cast
  ring_nf

/-! ### Proposition 1: Chance-Constrained Robust Explanations (Sharp Repair & Literal Form) -/

/-- The probabilistic counterfactual constraint
$\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge p$ under
$\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$
(`\label{eq:prob_constraint}`, `\label{prob:robust_explain_constraint}`, Eq. (14), (15b)). -/
def IsRobustProbFeasible {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) : Prop :=
  p ≤ (mvLaplaceIsoMeasure wTilde lam).real {ξ | y' * svmScore φ x ξ ≤ 0}

/-- Definitional expansion of `IsRobustProbFeasible`. -/
theorem isRobustProbFeasible_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    IsRobustProbFeasible φ wTilde lam y' p x ↔
      p ≤ (mvLaplaceIsoMeasure wTilde lam).real {ξ | y' * svmScore φ x ξ ≤ 0} := by
  rw [IsRobustProbFeasible]

/-- The **sharp repaired** deterministic robust constraint function
$g(\boldsymbol{x}) := y' \phi(\boldsymbol{x})^\top \tilde{\boldsymbol{w}} -
\lambda \ln(2(1-p)) \|\phi(\boldsymbol{x})\|$
matching the exact 1D Laplace projection scale $\lambda \|\phi(\boldsymbol{x})\|$ of
$\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$ (repairing the spurious
$\sqrt{2}$ in `\label{eq:prob_constraint_ref}`, Eq. (16b) and Eq. (18), `paper.tex:261, 282`;
see `README.md#formalization-notes`). -/
noncomputable def robustConstraintFun {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) : ℝ :=
  y' * ⟪φ x, wTilde⟫ - lam * Real.log (2 * (1 - p)) * ‖φ x‖

/-- Definitional expansion of `robustConstraintFun`. -/
theorem robustConstraintFun_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun φ wTilde lam y' p x =
      y' * ⟪φ x, wTilde⟫ - lam * Real.log (2 * (1 - p)) * ‖φ x‖ := by
  rw [robustConstraintFun]

/-- Simp evaluation of `robustConstraintFun`. -/
@[simp, grind =]
theorem robustConstraintFun_apply {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun φ wTilde lam y' p x =
      y' * ⟪φ x, wTilde⟫ - lam * Real.log (2 * (1 - p)) * ‖φ x‖ := by
  rw [robustConstraintFun]

/-- The **paper's literal** Eq. (16b) / Eq. (18) expression
$g_{\mathrm{lit}}(\boldsymbol{x}) := y' \phi(\boldsymbol{x})^\top \tilde{\boldsymbol{w}} -
\lambda \sqrt{2} \ln(2(1-p)) \|\phi(\boldsymbol{x})\|$ (`paper.tex:261, 282`), retained for
recording its conservative sufficiency and formalizing the counterexamples in
`Counterexamples.lean` (see `README.md#formalization-notes`). -/
noncomputable def paperLiteralRobustConstraintFun {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) : ℝ :=
  y' * ⟪φ x, wTilde⟫ - lam * Real.sqrt 2 * Real.log (2 * (1 - p)) * ‖φ x‖

/-- Definitional expansion of `paperLiteralRobustConstraintFun`. -/
theorem paperLiteralRobustConstraintFun_def {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    paperLiteralRobustConstraintFun φ wTilde lam y' p x =
      y' * ⟪φ x, wTilde⟫ - lam * Real.sqrt 2 * Real.log (2 * (1 - p)) * ‖φ x‖ := by
  rw [paperLiteralRobustConstraintFun]

/-- Simp evaluation of `paperLiteralRobustConstraintFun`. -/
@[simp, grind =]
theorem paperLiteralRobustConstraintFun_apply {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    paperLiteralRobustConstraintFun φ wTilde lam y' p x =
      y' * ⟪φ x, wTilde⟫ - lam * Real.sqrt 2 * Real.log (2 * (1 - p)) * ‖φ x‖ := by
  rw [paperLiteralRobustConstraintFun]

/-- For $\lambda \ge 0$ and $p \in [1/2, 1)$, the sharp repaired constraint function
`robustConstraintFun` is everywhere bounded above by the paper's literal Eq. (16b) expression
`paperLiteralRobustConstraintFun`. -/
theorem robustConstraintFun_le_paperLiteralRobustConstraintFun {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hlam : 0 ≤ lam) (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun φ wTilde lam y' p x ≤
      paperLiteralRobustConstraintFun φ wTilde lam y' p x := by
  rw [robustConstraintFun_apply, paperLiteralRobustConstraintFun_apply]
  have hlog_nonpos : Real.log (2 * (1 - p)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnonneg : 0 ≤ lam * (-Real.log (2 * (1 - p))) * ‖φ x‖ :=
    mul_nonneg (mul_nonneg hlam (neg_nonneg.mpr hlog_nonpos)) (norm_nonneg _)
  nlinarith

/-- The sharp repaired deterministic robust feasible set
$\{\boldsymbol{x} \in \mathbb{R}^L \mid y'\phi(\boldsymbol{x})^\top\tilde{\boldsymbol{w}} -
\lambda\ln(2(1-p))\|\phi(\boldsymbol{x})\| \le 0\}$ (repaired `\label{eq:prob_constraint_ref}`,
Eq. (16b)). -/
def robustDeterministicFeasibleSet {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ) :
    Set (EuclideanSpace ℝ (Fin L)) :=
  {x | robustConstraintFun φ wTilde lam y' p x ≤ 0}

/-- Membership in `robustDeterministicFeasibleSet`. -/
@[simp, grind =]
theorem mem_robustDeterministicFeasibleSet_iff {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' p : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ robustDeterministicFeasibleSet φ wTilde lam y' p ↔
      robustConstraintFun φ wTilde lam y' p x ≤ 0 := by
  rw [robustDeterministicFeasibleSet]
  rfl

/-- For any 1D Laplace distribution `TauCeti.Probability.laplaceMeasure m b` with positive scale
$b > 0$ and confidence level $p \in [1/2, 1)$, the lower-tail probability at $0$ satisfies
$\Pr[Y \le 0] \ge p \iff m - b \ln(2(1-p)) \le 0$. -/
theorem laplaceMeasure_Iic_zero_ge_iff {m b p : ℝ} (hb : 0 < b)
    (hp_low : 1 / 2 ≤ p) (hp_high : p < 1) :
    p ≤ (TauCeti.Probability.laplaceMeasure m b).real (Iic 0) ↔
      m - b * Real.log (2 * (1 - p)) ≤ 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure m b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb m
  have h2p_pos : 0 < 2 * (1 - p) := by linarith
  have h2p_le_one : 2 * (1 - p) ≤ 1 := by linarith
  have hlog_nonpos : Real.log (2 * (1 - p)) ≤ 0 :=
    Real.log_nonpos h2p_pos.le h2p_le_one
  have hcdf := TauCeti.Probability.cdf_laplaceMeasure_eq hb m 0
  rw [cdf_eq_real] at hcdf
  rw [hcdf]
  split_ifs with hm
  · have hdiv_neg : (0 - m) / b < 0 := div_neg_of_neg_of_pos (by linarith) hb
    have hexp_lt : Real.exp ((0 - m) / b) < 1 := Real.exp_lt_one_iff.mpr hdiv_neg
    have hlhs_false : ¬ (p ≤ Real.exp ((0 - m) / b) / 2) := by linarith
    have hrhs_false : ¬ (m - b * Real.log (2 * (1 - p)) ≤ 0) := by
      have : b * Real.log (2 * (1 - p)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hlog_nonpos
      linarith
    exact iff_of_false hlhs_false hrhs_false
  · calc
      p ≤ 1 - Real.exp (-(0 - m) / b) / 2
          ↔ Real.exp (m / b) ≤ 2 * (1 - p) := by
            simp only [zero_sub, neg_neg]
            constructor <;> intro h <;> linarith
      _ ↔ m / b ≤ Real.log (2 * (1 - p)) := (Real.le_log_iff_exp_le h2p_pos).symm
      _ ↔ m - b * Real.log (2 * (1 - p)) ≤ 0 := by
            rw [div_le_iff₀ hb]
            constructor <;> intro h <;> linarith

/-- **Repaired Proposition 1 (Constraint Equivalence, `\label{prop:chanceConst}`, Eq. (15b)
$\leftrightarrow$ repaired Eq. (16b))**: for any binary label $y' \in \{-1, 1\}$, noise scale
$\lambda \ge 0$, confidence level $p \in [1/2, 1)$, and point $\boldsymbol{x} \in \mathbb{R}^L$,
the probabilistic constraint $\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge p$ under
$\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$ is
equivalent to the sharp deterministic inequality
$y' \phi(\boldsymbol{x})^\top \tilde{\boldsymbol{w}} - \lambda \ln(2(1-p))
\|\phi(\boldsymbol{x})\| \le 0$. -/
theorem isRobustProbFeasible_iff_robustConstraintFun_nonpos {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hy' : IsBinaryLabel y') (hlam : 0 ≤ lam)
    (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    (x : EuclideanSpace ℝ (Fin L)) :
    IsRobustProbFeasible φ wTilde lam y' p x ↔
      robustConstraintFun φ wTilde lam y' p x ≤ 0 := by
  rw [isRobustProbFeasible_def, robustConstraintFun_apply]
  by_cases hφ0 : φ x = 0
  · have hset : {ξ : EuclideanSpace ℝ (Fin F) | y' * svmScore φ x ξ ≤ 0} = Set.univ := by
      ext ξ
      simp [svmScore_apply, hφ0]
    rw [hset, probReal_univ, hφ0, inner_zero_left, norm_zero, mul_zero, mul_zero, sub_zero]
    exact iff_of_true hp_high.le le_rfl
  · rcases hlam.eq_or_lt with rfl | hlam_pos
    · have hmeas0 : mvLaplaceIsoMeasure wTilde 0 = Measure.dirac wTilde := by
        apply Measure.ext_of_charFun
        ext t
        rw [charFun_mvLaplaceIsoMeasure, MeasureTheory.charFun_dirac]
        simp
      have hset_eq : {ξ : EuclideanSpace ℝ (Fin F) | y' * svmScore φ x ξ ≤ 0} =
          {ξ : EuclideanSpace ℝ (Fin F) | y' * ⟪φ x, ξ⟫ ≤ 0} := by
        ext ξ
        simp [svmScore_apply]
      have hS_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin F) | y' * ⟪φ x, ξ⟫ ≤ 0} :=
        measurableSet_le (measurable_const.mul (continuous_const.inner continuous_id).measurable)
          measurable_const
      rw [hmeas0, hset_eq, measureReal_def, Measure.dirac_apply' wTilde hS_meas]
      by_cases hcond : y' * ⟪φ x, wTilde⟫ ≤ 0
      · have hmem : wTilde ∈ {ξ : EuclideanSpace ℝ (Fin F) | y' * ⟪φ x, ξ⟫ ≤ 0} := hcond
        rw [Set.indicator_of_mem hmem]
        simp only [zero_mul, sub_zero]
        exact iff_of_true hp_high.le hcond
      · have hnmem : wTilde ∉ {ξ : EuclideanSpace ℝ (Fin F) | y' * ⟪φ x, ξ⟫ ≤ 0} := hcond
        rw [Set.indicator_of_notMem hnmem]
        simp only [ENNReal.toReal_zero, zero_mul, sub_zero]
        exact iff_of_false (by linarith) hcond
    · let v : EuclideanSpace ℝ (Fin F) := y' • φ x
      have hv_ne : v ≠ 0 := smul_ne_zero hy'.ne_zero hφ0
      have hv_norm : ‖v‖ = ‖φ x‖ := by
        rw [norm_smul, Real.norm_eq_abs, hy'.abs_eq_one, one_mul]
      have hv_inner : ∀ ξ : EuclideanSpace ℝ (Fin F), ⟪v, ξ⟫ = y' * svmScore φ x ξ := fun ξ ↦ by
        rw [real_inner_smul_left, svmScore_apply]
      have hpre : {ξ : EuclideanSpace ℝ (Fin F) | y' * svmScore φ x ξ ≤ 0} =
          (fun ξ : EuclideanSpace ℝ (Fin F) ↦ ⟪v, ξ⟫) ⁻¹' Iic 0 := by
        ext ξ
        simp [hv_inner]
      have hinner_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin F) ↦ ⟪v, ξ⟫) :=
        (continuous_const.inner continuous_id).measurable
      rw [hpre, ← map_measureReal_apply hinner_meas measurableSet_Iic,
        map_inner_mvLaplaceIsoMeasure wTilde hlam_pos hv_ne,
        hv_inner wTilde, svmScore_apply, hv_norm]
      have hb_pos : 0 < lam * ‖φ x‖ := mul_pos hlam_pos (norm_pos_iff.mpr hφ0)
      rw [laplaceMeasure_Iic_zero_ge_iff hb_pos hp_low hp_high]
      ring_nf

/-- Conservative sufficiency of the paper's literal Eq. (16b) constraint (`paper.tex:261`): any
point satisfying `paperLiteralRobustConstraintFun φ wTilde lam y' p x ≤ 0` automatically satisfies
the chance constraint `IsRobustProbFeasible φ wTilde lam y' p x` (though the converse fails; see
`Counterexamples.lean`). -/
theorem isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hy' : IsBinaryLabel y') (hlam : 0 ≤ lam)
    (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    {x : EuclideanSpace ℝ (Fin L)}
    (hlit : paperLiteralRobustConstraintFun φ wTilde lam y' p x ≤ 0) :
    IsRobustProbFeasible φ wTilde lam y' p x :=
  (isRobustProbFeasible_iff_robustConstraintFun_nonpos φ wTilde hy' hlam hp_low hp_high x).mpr
    ((robustConstraintFun_le_paperLiteralRobustConstraintFun φ wTilde hlam hp_low hp_high x).trans
      hlit)

/-- An optimal solution to the chance-constrained robust counterfactual explanation problem
(`\label{prob:robust_explain}`, Eq. (15a)–(15b)). -/
def IsRobustCounterfactualExplanation {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ)
    (x' : EuclideanSpace ℝ (Fin L)) (y' p : ℝ)
    (xStar : EuclideanSpace ℝ (Fin L)) : Prop :=
  IsRobustProbFeasible φ wTilde lam y' p xStar ∧
    ∀ x : EuclideanSpace ℝ (Fin L),
      IsRobustProbFeasible φ wTilde lam y' p x → d xStar x' ≤ d x x'

/-- Definitional expansion of `IsRobustCounterfactualExplanation`. -/
theorem isRobustCounterfactualExplanation_def {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ)
    (x' : EuclideanSpace ℝ (Fin L)) (y' p : ℝ)
    (xStar : EuclideanSpace ℝ (Fin L)) :
    IsRobustCounterfactualExplanation d φ wTilde lam x' y' p xStar ↔
      IsRobustProbFeasible φ wTilde lam y' p xStar ∧
        ∀ x : EuclideanSpace ℝ (Fin L),
          IsRobustProbFeasible φ wTilde lam y' p x → d xStar x' ≤ d x x' := by
  rw [IsRobustCounterfactualExplanation]

/-- An optimal solution to the sharp repaired deterministic robust counterfactual explanation
problem (`\label{prob:robust_explain1}`, repaired Eq. (16a)–(16b)). -/
def IsDeterministicRobustExplanation {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ)
    (x' : EuclideanSpace ℝ (Fin L)) (y' p : ℝ)
    (xStar : EuclideanSpace ℝ (Fin L)) : Prop :=
  xStar ∈ robustDeterministicFeasibleSet φ wTilde lam y' p ∧
    ∀ x ∈ robustDeterministicFeasibleSet φ wTilde lam y' p, d xStar x' ≤ d x x'

/-- Definitional expansion of `IsDeterministicRobustExplanation`. -/
theorem isDeterministicRobustExplanation_def {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam : ℝ)
    (x' : EuclideanSpace ℝ (Fin L)) (y' p : ℝ)
    (xStar : EuclideanSpace ℝ (Fin L)) :
    IsDeterministicRobustExplanation d φ wTilde lam x' y' p xStar ↔
      xStar ∈ robustDeterministicFeasibleSet φ wTilde lam y' p ∧
        ∀ x ∈ robustDeterministicFeasibleSet φ wTilde lam y' p, d xStar x' ≤ d x x' := by
  rw [IsDeterministicRobustExplanation]

/-- **Repaired Proposition 1 (Optimization Equivalence, `\label{prop:chanceConst}`, Eq. (15)
$\leftrightarrow$ repaired Eq. (16))**: for $y' \in \{-1, 1\}$, $\lambda \ge 0$, and
$p \in [1/2, 1)$, the chance-constrained robust counterfactual explanation problem (15) and its
sharp repaired deterministic reformulation have identical optimal solutions. -/
theorem isRobustCounterfactualExplanation_iff {L F : ℕ}
    (d : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → ℝ)
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam : ℝ}
    (x' : EuclideanSpace ℝ (Fin L)) {y' p : ℝ}
    (hy' : IsBinaryLabel y') (hlam : 0 ≤ lam)
    (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    (xStar : EuclideanSpace ℝ (Fin L)) :
    IsRobustCounterfactualExplanation d φ wTilde lam x' y' p xStar ↔
      IsDeterministicRobustExplanation d φ wTilde lam x' y' p xStar := by
  simp only [isRobustCounterfactualExplanation_def, isDeterministicRobustExplanation_def,
    mem_robustDeterministicFeasibleSet_iff,
    isRobustProbFeasible_iff_robustConstraintFun_nonpos φ wTilde hy' hlam hp_low hp_high]

/-- At $p = 1/2$, the second term in `robustConstraintFun` vanishes and `robustConstraintFun`
reduces to the non-robust counterfactual expression $y' \phi(\boldsymbol{x})^\top
\tilde{\boldsymbol{w}}$ (`paper.tex:272-273`). -/
theorem robustConstraintFun_half {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' : ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun φ wTilde lam y' (1 / 2) x = y' * svmScore φ x wTilde := by
  rw [robustConstraintFun_apply, svmScore_apply]
  have h1 : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
  rw [h1, Real.log_one]
  ring

/-- At $p = 1/2$, the deterministic robust feasible set coincides with the non-robust
counterfactual feasible set (`paper.tex:272-273`). -/
theorem robustDeterministicFeasibleSet_half {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) (lam y' : ℝ) :
    robustDeterministicFeasibleSet φ wTilde lam y' (1 / 2) =
      counterfactualFeasibleSet φ wTilde y' := by
  ext x
  rw [mem_robustDeterministicFeasibleSet_iff, robustConstraintFun_half,
    mem_counterfactualFeasibleSet_iff]

/-- At the boundary value $p = 1$ (included in `paper.tex:257` despite $\ln(2(1-p))$ being
undefined at $p = 1$), for any positive noise scale $\lambda > 0$, binary label $y' \in \{-1, 1\}$,
and point $\boldsymbol{x}$ with $\phi(\boldsymbol{x}) \ne 0$, the half-space probability
$\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0]$ is strictly less than $1$, so
$\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge 1$ cannot hold. -/
theorem not_isRobustProbFeasible_one_of_ne_zero {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' : ℝ}
    (hy' : IsBinaryLabel y') (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin L)} (hφ0 : φ x ≠ 0) :
    ¬ IsRobustProbFeasible φ wTilde lam y' 1 x := by
  rw [isRobustProbFeasible_def, not_le]
  let v : EuclideanSpace ℝ (Fin F) := y' • φ x
  have hv_ne : v ≠ 0 := smul_ne_zero hy'.ne_zero hφ0
  have hv_inner : ∀ ξ : EuclideanSpace ℝ (Fin F), ⟪v, ξ⟫ = y' * svmScore φ x ξ := fun ξ ↦ by
    rw [real_inner_smul_left, svmScore_apply]
  have hpre : {ξ : EuclideanSpace ℝ (Fin F) | y' * svmScore φ x ξ ≤ 0} =
      (fun ξ : EuclideanSpace ℝ (Fin F) ↦ ⟪v, ξ⟫) ⁻¹' Iic 0 := by
    ext ξ
    simp [hv_inner]
  have hinner_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin F) ↦ ⟪v, ξ⟫) :=
    (continuous_const.inner continuous_id).measurable
  rw [hpre, ← map_measureReal_apply hinner_meas measurableSet_Iic,
    map_inner_mvLaplaceIsoMeasure wTilde hlam hv_ne]
  have hb_pos : 0 < lam * ‖v‖ := mul_pos hlam (norm_pos_iff.mpr hv_ne)
  have : IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure ⟪v, wTilde⟫ (lam * ‖v‖)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb_pos ⟪v, wTilde⟫
  have hcdf := TauCeti.Probability.cdf_laplaceMeasure_eq hb_pos ⟪v, wTilde⟫ 0
  rw [cdf_eq_real] at hcdf
  rw [hcdf]
  split_ifs with hm
  · have hdiv_neg : (0 - ⟪v, wTilde⟫) / (lam * ‖v‖) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hb_pos
    have hexp_lt : Real.exp ((0 - ⟪v, wTilde⟫) / (lam * ‖v‖)) < 1 :=
      Real.exp_lt_one_iff.mpr hdiv_neg
    linarith
  · have hexp_pos : 0 < Real.exp (-(0 - ⟪v, wTilde⟫) / (lam * ‖v‖)) :=
      Real.exp_pos _
    linarith

/-- Monotonicity of `robustConstraintFun` in the Laplace noise scale $\lambda$ for
$p \in [1/2, 1)$: larger $\lambda$ (higher privacy / smaller $\beta$) tightens the robust
constraint. -/
theorem robustConstraintFun_mono_lam {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam₁ lam₂ y' p : ℝ}
    (hlam : lam₁ ≤ lam₂) (hp_low : 1 / 2 ≤ p) (hp_high : p < 1)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun φ wTilde lam₁ y' p x ≤
      robustConstraintFun φ wTilde lam₂ y' p x := by
  rw [robustConstraintFun_apply, robustConstraintFun_apply]
  have hlog_nonpos : Real.log (2 * (1 - p)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hfactor_nonneg : 0 ≤ (-Real.log (2 * (1 - p))) * ‖φ x‖ :=
    mul_nonneg (neg_nonneg.mpr hlog_nonpos) (norm_nonneg _)
  nlinarith

/-- As the Laplace noise scale $\lambda$ increases (higher privacy), the robust feasible set shrinks
(`paper.tex:339-342`). -/
theorem robustDeterministicFeasibleSet_anti_lam {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam₁ lam₂ y' p : ℝ}
    (hlam : lam₁ ≤ lam₂) (hp_low : 1 / 2 ≤ p) (hp_high : p < 1) :
    robustDeterministicFeasibleSet φ wTilde lam₂ y' p ⊆
      robustDeterministicFeasibleSet φ wTilde lam₁ y' p :=
  fun x hx ↦ (robustConstraintFun_mono_lam φ wTilde hlam hp_low hp_high x).trans hx

/-- Monotonicity of `robustConstraintFun` in the confidence parameter $p_1 \le p_2 < 1$ for
$\lambda \ge 0$: increasing $p$ increases `robustConstraintFun`. -/
theorem robustConstraintFun_mono_prob {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p₁ p₂ : ℝ}
    (hlam : 0 ≤ lam) (hp : p₁ ≤ p₂) (hp₂ : p₂ < 1)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun φ wTilde lam y' p₁ x ≤
      robustConstraintFun φ wTilde lam y' p₂ x := by
  rw [robustConstraintFun_apply, robustConstraintFun_apply]
  have hlog : Real.log (2 * (1 - p₂)) ≤ Real.log (2 * (1 - p₁)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hfactor : 0 ≤ lam * ‖φ x‖ := mul_nonneg hlam (norm_nonneg _)
  nlinarith

/-- As the confidence parameter increases ($p_1 \le p_2 < 1$) for $\lambda \ge 0$, the robust
feasible set shrinks (`paper.tex:339-342`). -/
theorem robustDeterministicFeasibleSet_anti_prob {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p₁ p₂ : ℝ}
    (hlam : 0 ≤ lam) (hp : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    robustDeterministicFeasibleSet φ wTilde lam y' p₂ ⊆
      robustDeterministicFeasibleSet φ wTilde lam y' p₁ :=
  fun x hx ↦ (robustConstraintFun_mono_prob φ wTilde hlam hp hp₂ x).trans hx

/-- Every robust feasible point (for $\lambda \ge 0$ and $p \in [1/2, 1)$) is also a non-robust
counterfactual feasible point: `robustDeterministicFeasibleSet ⊆ counterfactualFeasibleSet`. -/
theorem robustDeterministicFeasibleSet_subset_counterfactualFeasibleSet {L F : ℕ}
    (φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin F))
    (wTilde : EuclideanSpace ℝ (Fin F)) {lam y' p : ℝ}
    (hlam : 0 ≤ lam) (hp_low : 1 / 2 ≤ p) (hp_high : p < 1) :
    robustDeterministicFeasibleSet φ wTilde lam y' p ⊆
      counterfactualFeasibleSet φ wTilde y' := by
  rw [← robustDeterministicFeasibleSet_half φ wTilde lam y']
  exact robustDeterministicFeasibleSet_anti_prob φ wTilde hlam hp_low hp_high

/-! ### Linear SVM Second-Order Cone Program (SOCP) Reformulation (Repaired Eq. (17)) -/

/-- **Repaired Linear SVM SOCP Constraint Equivalence (Eq. (17), `paper.tex:274-278`)**: for a
linear SVM ($\phi(\boldsymbol{x}) = \boldsymbol{x}$), positive noise scale $\lambda > 0$, and
confidence level $p \in (1/2, 1)$, the sharp deterministic robust constraint is equivalent to the
second-order cone inequality
$\|\boldsymbol{x}\| \le \frac{y'}{\lambda \ln(2(1-p))} \boldsymbol{x}^\top
\tilde{\boldsymbol{w}}$. -/
theorem linearRobustConstraint_iff_norm_le {L : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin L)) {lam y' p : ℝ}
    (hlam : 0 < lam) (hp_low : 1 / 2 < p) (hp_high : p < 1)
    (x : EuclideanSpace ℝ (Fin L)) :
    robustConstraintFun id wTilde lam y' p x ≤ 0 ↔
      ‖x‖ ≤ (y' / (lam * Real.log (2 * (1 - p)))) * ⟪x, wTilde⟫ := by
  rw [robustConstraintFun_apply, id_eq]
  have h2p_pos : 0 < 2 * (1 - p) := by linarith
  have h2p_lt_one : 2 * (1 - p) < 1 := by linarith
  have hlog_neg : Real.log (2 * (1 - p)) < 0 :=
    Real.log_neg h2p_pos h2p_lt_one
  have hdenom_neg : lam * Real.log (2 * (1 - p)) < 0 :=
    mul_neg_of_pos_of_neg hlam hlog_neg
  have hneg_denom_pos : 0 < -(lam * Real.log (2 * (1 - p))) :=
    neg_pos.mpr hdenom_neg
  calc
    y' * ⟪x, wTilde⟫ - lam * Real.log (2 * (1 - p)) * ‖x‖ ≤ 0
        ↔ ‖x‖ * (-(lam * Real.log (2 * (1 - p)))) ≤ -(y' * ⟪x, wTilde⟫) := by
          constructor <;> intro h <;> linarith
    _ ↔ ‖x‖ ≤ -(y' * ⟪x, wTilde⟫) / (-(lam * Real.log (2 * (1 - p)))) :=
          (le_div_iff₀ hneg_denom_pos).symm
    _ ↔ ‖x‖ ≤ (y' / (lam * Real.log (2 * (1 - p)))) * ⟪x, wTilde⟫ := by
          rw [neg_div_neg_eq, mul_div_right_comm]

/-- **Canonical Second-Order Cone (`ProperCone.secondOrderCone`) Characterization of the Repaired
Linear SVM Robust Constraint (Eq. (17))**: for $\lambda > 0$ and $p \in (1/2, 1)$, $\boldsymbol{x}$
satisfies the linear SVM robust constraint if and only if the pair
$\bigl(\frac{y'}{\lambda\ln(2(1-p))}\langle\boldsymbol{x}, \tilde{\boldsymbol{w}}\rangle,
\boldsymbol{x}\bigr)$ lies in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin L))`. -/
theorem linearRobustConstraint_iff_mem_secondOrderCone {L : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin L)) {lam y' p : ℝ}
    (hlam : 0 < lam) (hp_low : 1 / 2 < p) (hp_high : p < 1)
    (x : EuclideanSpace ℝ (Fin L)) :
    x ∈ robustDeterministicFeasibleSet id wTilde lam y' p ↔
      WithLp.toLp 2
        ((y' / (lam * Real.log (2 * (1 - p)))) * ⟪x, wTilde⟫, x) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin L)) := by
  rw [mem_robustDeterministicFeasibleSet_iff,
    linearRobustConstraint_iff_norm_le wTilde hlam hp_low hp_high x,
    ← SetLike.mem_coe, ProperCone.secondOrderCone_def, mem_ofPred_eq]
  rfl

/-- For a linear SVM ($\phi(\boldsymbol{x}) = \boldsymbol{x}$), any $\lambda \ge 0$, and any
$p \in [1/2, 1)$, the deterministic robust feasible set
`robustDeterministicFeasibleSet id wTilde lam y' p` is convex (`paper.tex:278`). -/
theorem convex_robustDeterministicFeasibleSet_id {L : ℕ}
    (wTilde : EuclideanSpace ℝ (Fin L)) {lam : ℝ} (y' : ℝ) {p : ℝ}
    (hlam : 0 ≤ lam) (hp_low : 1 / 2 ≤ p) (hp_high : p < 1) :
    Convex ℝ (robustDeterministicFeasibleSet id wTilde lam y' p) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  simp only [mem_robustDeterministicFeasibleSet_iff, robustConstraintFun_apply, id_eq] at hx₁ hx₂ ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hlog_nonpos : Real.log (2 * (1 - p)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hcoeff_nonneg : 0 ≤ lam * (-Real.log (2 * (1 - p))) :=
    mul_nonneg hlam (neg_nonneg.mpr hlog_nonpos)
  have htri : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ := by
    calc
      ‖a • x₁ + b • x₂‖ ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
      _ = a * ‖x₁‖ + b * ‖x₂‖ := by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have hmul_tri :
      (lam * (-Real.log (2 * (1 - p)))) * ‖a • x₁ + b • x₂‖ ≤
        (lam * (-Real.log (2 * (1 - p)))) * (a * ‖x₁‖ + b * ‖x₂‖) :=
    mul_le_mul_of_nonneg_left htri hcoeff_nonneg
  nlinarith

end Papers.arxiv_2102_03785
