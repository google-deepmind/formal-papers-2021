module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Mammarella, Victor Mirasierra,
   Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene, "Chance constrained sets approximation: A
   probabilistic scaling approach -- EXTENDED VERSION", arXiv:2101.06052 (v2),
   https://arxiv.org/abs/2101.06052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.Formula
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2101_06052.Defs

import PaperLib.Probability.EmpiricalProcess.HalfspaceShattering
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Statistical Learning-Theory Sample Complexity for Uncertain Linear Inequalities

$(\alpha, k)$-Boolean indicator representations of uncertain linear inequality violations,
Vapnik–Chervonenkis uniform sample complexity for multi-sample feasible sets
$\mathbb{X}_N \subseteq \mathbb{X}_\varepsilon$, stochastic model predictive control
specialization ($n_\theta = n_x + n_u T$), and certified numerical sample-complexity benchmarks,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06052.IsAlphaKBooleanFunction`: $(\alpha, k)$-Boolean indicator functions
  over coordinate-degree-bounded polynomials in $\theta \in \mathbb{R}^{n_\theta}$, expressed via
  De Morgan Boolean formulas (`BooleanCircuit.Formula`).
- `Papers.arxiv_2101_06052.linearRowViolation`,
  `Papers.arxiv_2101_06052.linearViolationIndicator`,
  `Papers.arxiv_2101_06052.linearViolationIndicator_eq_sup'`,
  `Papers.arxiv_2101_06052.violationProb_eq_prob_linearViolationIndicator_eq_one`,
  `Papers.arxiv_2101_06052.isAlphaKBooleanFunction_linearViolationIndicator`: rowwise and joint
  binary violation indicators $h_\ell(\theta, w)$, $h(\theta, w) = \max_\ell h_\ell(\theta, w)$,
  representation $\mathrm{Viol}(\theta) = \mathbb{P}\{h(\theta, w) = 1\}$, and the $(1, n_\ell)$
  Boolean-polynomial property.
- `Papers.arxiv_2101_06052.learningTheoryBound`,
  `Papers.arxiv_2101_06052.learning_theory_bound`,
  `Papers.arxiv_2101_06052.smpc_learning_theory_bound`: explicit statistical learning-theory
  sample bound $N_{\mathrm{LT}}$ ensuring
  $\mathbb{P}^{\otimes N}\{\mathbb{X}_N \subseteq \mathbb{X}_\varepsilon\} \ge 1 - \delta$ and its
  stochastic MPC specialization.
- `Papers.arxiv_2101_06052.learningTheoryBound_smpc_benchmark`,
  `Papers.arxiv_2101_06052.learningTheoryBound_example3_benchmark`: certified two-sided bounds on
  $N_{\mathrm{LT}}(25, 14, 0.05, 10^{-6})$ and $N_{\mathrm{LT}}(3, 4, 0.05, 10^{-6})$.

## Source correspondence

Anchored to `Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`):
Subsection 3.3 (`547-636`, `\eqref{eq:Xi}`, `\eqref{eq:XN}`, ``,
`\eqref{eq:Ntilde}`, ``), Section 5 Example 3 (`825-829`), and
Appendix A.1 (`1072-1102`, ``, Definition 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06052

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### $(\alpha, k)$-Boolean Functions and Linear Violation Indicators -/

private def boolFormulaAny {κ : Type*} : List κ → BooleanCircuit.Formula κ
  | [] => .bot
  | i :: l => .sup (.var i) (boolFormulaAny l)

private lemma eval_boolFormulaAny {κ : Type*} (v : κ → Bool) :
    ∀ l : List κ, (boolFormulaAny l).eval v = l.any v
  | [] => rfl
  | i :: l => by simp [boolFormulaAny, eval_boolFormulaAny v l]

/-- Predicate stating that $h : \mathbb{R}^{n_\theta} \to \mathcal{W} \to \mathbb{R}$ is an
$(\alpha, k)$-Boolean function on $\Theta$: for every fixed $w \in \mathcal{W}$, $h(\cdot, w)$ on
$\Theta$ is the $\{0, 1\}$-valued indicator of a Boolean formula in $k$ polynomial positivity
predicates $p_r(\theta) > 0$ whose degree in each coordinate $\theta_j$ is at most $\alpha$. -/
def IsAlphaKBooleanFunction {𝒲 : Type*} {nθ : ℕ} (Θ : Set (Fin nθ → ℝ)) (α k : ℕ)
    (h : (Fin nθ → ℝ) → 𝒲 → ℝ) : Prop :=
  ∀ w : 𝒲, ∃ (p : Fin k → MvPolynomial (Fin nθ) ℝ) (B : BooleanCircuit.Formula (Fin k)),
    (∀ r : Fin k, ∀ j : Fin nθ, (p r).degreeOf j ≤ α) ∧
    ∀ θ ∈ Θ, h θ w = if B.eval (fun r ↦ decide (0 < MvPolynomial.eval θ (p r))) then 1 else 0

/-- Definitional expansion of `IsAlphaKBooleanFunction`. -/
theorem isAlphaKBooleanFunction_def {𝒲 : Type*} {nθ : ℕ} (Θ : Set (Fin nθ → ℝ)) (α k : ℕ)
    (h : (Fin nθ → ℝ) → 𝒲 → ℝ) :
    IsAlphaKBooleanFunction Θ α k h =
      ∀ w : 𝒲, ∃ (p : Fin k → MvPolynomial (Fin nθ) ℝ) (B : BooleanCircuit.Formula (Fin k)),
        (∀ r : Fin k, ∀ j : Fin nθ, (p r).degreeOf j ≤ α) ∧
        ∀ θ ∈ Θ,
          h θ w = if B.eval (fun r ↦ decide (0 < MvPolynomial.eval θ (p r))) then 1 else 0 := by
  rfl

/-- Equivalence characterization of `IsAlphaKBooleanFunction`. -/
@[simp, grind =] theorem isAlphaKBooleanFunction_iff {𝒲 : Type*} {nθ : ℕ}
    {Θ : Set (Fin nθ → ℝ)} {α k : ℕ} {h : (Fin nθ → ℝ) → 𝒲 → ℝ} :
    IsAlphaKBooleanFunction Θ α k h ↔
      ∀ w : 𝒲, ∃ (p : Fin k → MvPolynomial (Fin nθ) ℝ) (B : BooleanCircuit.Formula (Fin k)),
        (∀ r : Fin k, ∀ j : Fin nθ, (p r).degreeOf j ≤ α) ∧
        ∀ θ ∈ Θ,
          h θ w = if B.eval (fun r ↦ decide (0 < MvPolynomial.eval θ (p r))) then 1 else 0 := by
  rfl

/-- Binary violation indicator $h_\ell(\theta, w) \in \{0, 1\}$ for the $\ell$-th scalar linear
inequality $f_\ell(w)\theta \le g_\ell(w)$, equal to $0$ when satisfied and $1$ otherwise. -/
noncomputable def linearRowViolation {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (ℓ : Fin nℓ)
    (θ : Fin nθ → ℝ) (w : 𝒲) : ℝ :=
  if dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1

/-- Definitional expansion of `linearRowViolation`. -/
theorem linearRowViolation_def {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (ℓ : Fin nℓ)
    (θ : Fin nθ → ℝ) (w : 𝒲) :
    linearRowViolation F g ℓ θ w = if dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1 := by rfl

/-- `linearRowViolation` equals `0` if and only if the $\ell$-th inequality holds. -/
@[simp, grind =] theorem linearRowViolation_eq_zero_iff {𝒲 : Type*} {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {ℓ : Fin nℓ}
    {θ : Fin nθ → ℝ} {w : 𝒲} :
    linearRowViolation F g ℓ θ w = 0 ↔ dotProduct (F w ℓ) θ ≤ g w ℓ := by
  rw [linearRowViolation_def]; split_ifs with h <;> simp [h]

/-- `linearRowViolation` equals `1` if and only if the $\ell$-th inequality is strictly violated. -/
@[simp, grind =] theorem linearRowViolation_eq_one_iff {𝒲 : Type*} {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {ℓ : Fin nℓ}
    {θ : Fin nθ → ℝ} {w : 𝒲} :
    linearRowViolation F g ℓ θ w = 1 ↔ g w ℓ < dotProduct (F w ℓ) θ := by
  rw [linearRowViolation_def]; split_ifs with h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

/-- Joint binary violation indicator $h(\theta, w) \in \{0, 1\}$ for $F(w)\theta \le g(w)$, equal
to $0$ when all $n_\ell$ rows hold and $1$ when at least one row is violated. -/
noncomputable def linearViolationIndicator {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) (w : 𝒲) : ℝ :=
  if ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1

/-- Definitional expansion of `linearViolationIndicator`. -/
theorem linearViolationIndicator_def {𝒲 : Type*} {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) (w : 𝒲) :
    linearViolationIndicator F g θ w =
      if ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ then 0 else 1 := by rfl

/-- `linearViolationIndicator` equals `0` if and only if every row inequality holds. -/
@[simp, grind =] theorem linearViolationIndicator_eq_zero_iff {𝒲 : Type*} {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {θ : Fin nθ → ℝ} {w : 𝒲} :
    linearViolationIndicator F g θ w = 0 ↔ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ := by
  rw [linearViolationIndicator_def]; split_ifs with h <;> simp [h]

/-- `linearViolationIndicator` equals `1` if and only if the joint linear system is violated. -/
@[simp, grind =] theorem linearViolationIndicator_eq_one_iff {𝒲 : Type*} {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {θ : Fin nθ → ℝ} {w : 𝒲} :
    linearViolationIndicator F g θ w = 1 ↔ ¬ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ := by
  rw [linearViolationIndicator_def]; split_ifs with h <;> simp [h]

/-- For `0 < nℓ`, the joint violation indicator equals the rowwise maximum
$h(\theta, w) = \max_{\ell} h_\ell(\theta, w)$. -/
theorem linearViolationIndicator_eq_sup' {𝒲 : Type*} {nθ nℓ : ℕ} (h : 0 < nℓ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) (w : 𝒲) :
    linearViolationIndicator F g θ w =
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun ℓ ↦ linearRowViolation F g ℓ θ w) := by
  rw [linearViolationIndicator_def]
  by_cases hall : ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hall).elim]
    refine le_antisymm ?_
      (Finset.sup'_le _ _ fun ℓ _ ↦ (linearRowViolation_eq_zero_iff.mpr (hall ℓ)).le)
    have h0 := (linearRowViolation_eq_zero_iff.mpr (hall ⟨0, h⟩)).symm
    exact h0 ▸ Finset.le_sup' (fun ℓ ↦ linearRowViolation F g ℓ θ w) (Finset.mem_univ ⟨0, h⟩)
  · rw [ite_eq_right_iff.mpr fun hyes ↦ (hall hyes).elim]
    push Not at hall; obtain ⟨ℓ₀, hℓ₀⟩ := hall
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun ℓ _ ↦ by
      rw [linearRowViolation_def]; split_ifs <;> norm_num)
    have h1 := (linearRowViolation_eq_one_iff.mpr hℓ₀).symm
    exact h1 ▸ Finset.le_sup' (fun ℓ ↦ linearRowViolation F g ℓ θ w) (Finset.mem_univ ℓ₀)

/-- Representation of `violationProb` as the probability that `linearViolationIndicator` equals
`1`. -/
theorem violationProb_eq_prob_linearViolationIndicator_eq_one {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) {nθ nℓ : ℕ} (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (θ : Fin nθ → ℝ) :
    violationProb P F g θ = P.real {w : 𝒲 | linearViolationIndicator F g θ w = 1} := by
  rw [violationProb_def]; congr 1; ext w
  simp only [mem_ofPred_eq, linearViolationIndicator_eq_one_iff]

/-- The joint linear violation indicator $h(\theta, w)$ is a $(1, n_\ell)$-Boolean function on
every subset $\Theta \subseteq \mathbb{R}^{n_\theta}$. -/
theorem isAlphaKBooleanFunction_linearViolationIndicator {𝒲 : Type*} {nθ nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) :
    IsAlphaKBooleanFunction Θ 1 nℓ (linearViolationIndicator F g) := by
  rw [isAlphaKBooleanFunction_iff]; intro w
  let p : Fin nℓ → MvPolynomial (Fin nθ) ℝ := fun r ↦
    (∑ j : Fin nθ, MvPolynomial.C (F w r j) * MvPolynomial.X j) + MvPolynomial.C (-g w r)
  let B : BooleanCircuit.Formula (Fin nℓ) := boolFormulaAny (List.finRange nℓ)
  refine ⟨p, B, fun r j ↦ ?_, fun θ _ ↦ ?_⟩
  · refine (MvPolynomial.degreeOf_add_le j _ _).trans
      (max_le ?_ (by rw [MvPolynomial.degreeOf_C]; omega))
    refine (MvPolynomial.degreeOf_sum_le j Finset.univ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X]; split_ifs <;> omega
  · have heval_p : ∀ r : Fin nℓ, MvPolynomial.eval θ (p r) = dotProduct (F w r) θ - g w r :=
      fun r ↦ by simp [p, dotProduct, sub_eq_add_neg]
    have hB : B.eval (fun r ↦ decide (0 < MvPolynomial.eval θ (p r))) = true ↔
        ∃ r : Fin nℓ, g w r < dotProduct (F w r) θ := by
      simp [B, eval_boolFormulaAny, List.any_eq_true, heval_p, sub_pos]
    rw [linearViolationIndicator_def]
    by_cases hall : ∀ r : Fin nℓ, dotProduct (F w r) θ ≤ g w r
    · have hfalse : B.eval (fun r ↦ decide (0 < MvPolynomial.eval θ (p r))) = false := by
        rw [Bool.eq_false_iff, Ne, hB]; rintro ⟨r, hr⟩; exact not_lt_of_ge (hall r) hr
      simp [hall, hfalse]
    · have hnot_all : ¬ ∀ r : Fin nℓ, dotProduct (F w r) θ ≤ g w r := hall
      push Not at hall; simp [hnot_all, hB.mpr hall]

/-! ### Statistical Learning-Theory Sample Complexity Bound -/

/-- Explicit statistical learning-theory sample complexity bound
$N_{\mathrm{LT}}(n_\theta, n_\ell, \varepsilon, \delta) =
\frac{4.1}{\varepsilon}\bigl(\ln(21.64 / \delta) +
4.39\,n_\theta \log_2(8 e n_\ell / \varepsilon)\bigr)$. -/
noncomputable def learningTheoryBound (nθ nℓ : ℕ) (ε δ : ℝ) : ℝ :=
  (4.1 / ε) * (Real.log (21.64 / δ) + 4.39 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε))

/-- Definitional expansion of `learningTheoryBound`. -/
theorem learningTheoryBound_def (nθ nℓ : ℕ) (ε δ : ℝ) :
    learningTheoryBound nθ nℓ ε δ =
      (4.1 / ε) * (Real.log (21.64 / δ) + 4.39 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε)) := by
  rfl

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set Ω) : 1 - μ.real Sᶜ ≤ μ.real S := by
  have huniv : (1 : ℝ≥0∞) ≤ μ S + μ Sᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self S]; exact measure_union_le S Sᶜ
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S, measure_ne_top μ Sᶜ⟩) huniv
  rw [ENNReal.toReal_add (measure_ne_top μ S) (measure_ne_top μ Sᶜ), ENNReal.toReal_one,
    ← measureReal_def, ← measureReal_def] at hreal
  linarith

private def embedLinearVec {nθ : ℕ} (a : Fin nθ → ℝ) (b c : ℝ) : Fin (nθ + 2) → ℝ :=
  fun k ↦ if h1 : k.val < nθ then a ⟨k.val, h1⟩ else if k.val = nθ then b else c

private lemma dotProduct_embedLinearVec {nθ : ℕ} (a₁ a₂ : Fin nθ → ℝ) (b₁ b₂ c₁ c₂ : ℝ) :
    dotProduct (embedLinearVec a₁ b₁ c₁) (embedLinearVec a₂ b₂ c₂) =
      dotProduct a₁ a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast1 : embedLinearVec a₁ b₁ c₁ (Fin.last (nθ + 1)) = c₁ := by simp [embedLinearVec]
  have hlast2 : embedLinearVec a₂ b₂ c₂ (Fin.last (nθ + 1)) = c₂ := by simp [embedLinearVec]
  have hmid1 : embedLinearVec a₁ b₁ c₁ (Fin.last nθ).castSucc = b₁ := by simp [embedLinearVec]
  have hmid2 : embedLinearVec a₂ b₂ c₂ (Fin.last nθ).castSucc = b₂ := by simp [embedLinearVec]
  have hsum : ∑ j : Fin nθ, embedLinearVec a₁ b₁ c₁ j.castSucc.castSucc *
      embedLinearVec a₂ b₂ c₂ j.castSucc.castSucc = dotProduct a₁ a₂ :=
    Finset.sum_congr rfl fun j _ ↦ by simp [embedLinearVec, j.isLt]
  rw [hlast1, hlast2, hmid1, hmid2, hsum]

private lemma learning_theory_bound_numeric {nθ nℓ N : ℕ} {ε δ : ℝ}
    (hnθ : 1 ≤ nθ) (hnℓ : 1 ≤ nℓ) (hε0 : 0 < ε) (hε1 : ε < 0.14)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : learningTheoryBound nθ nℓ ε δ ≤ N) :
    8 ≤ ε * N ∧ nθ + 2 ≤ 2 * N * nℓ ∧
      2 * (Real.exp 1 * (2 * N * nℓ : ℕ) / ((nθ + 2 : ℕ) : ℝ)) ^ (nθ + 2) *
        (2 : ℝ) ^ (-(ε * N / 2)) ≤ δ := by
  have hm_ge : 4.1 * (Real.log (21.64 / δ) +
      4.39 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε)) ≤ ε * N := by
    have hmul := mul_le_mul_of_nonneg_left hN hε0.le
    rwa [learningTheoryBound_def, ← mul_assoc, mul_div_cancel₀ _ hε0.ne'] at hmul
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hnℓ1 : (1 : ℝ) ≤ nℓ := by exact_mod_cast hnℓ
  have hnθ1 : (1 : ℝ) ≤ nθ := by exact_mod_cast hnθ
  have harg_gt64 : 64 < 8 * Real.exp 1 * nℓ / ε := (lt_div_iff₀ hε0).mpr (by nlinarith)
  have hlogb_gt6 : 6 < Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by
    have h6 : (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    exact h6 ▸ Real.logb_lt_logb one_lt_two (by norm_num) (by linarith)
  have hlog21_gt2' : 2 < Real.log 21.64 := by
    have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_sq : Real.exp 2 < 21.64 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) hexp_sq
    rwa [Real.log_exp] at hlog
  have hlog_invδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog21_split : Real.log (21.64 / δ) = Real.log 21.64 + Real.log (1 / δ) := by
    rw [show (21.64 : ℝ) / δ = 21.64 * (1 / δ) by ring,
      Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
  have hlog21_gt2 : 2 < Real.log (21.64 / δ) := by linarith
  have hεN_ge8 : 8 ≤ ε * N := by
    have : 2 + 4.39 * (1 : ℝ) * 6 ≤
        Real.log (21.64 / δ) + 4.39 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by nlinarith
    linarith
  have hdim_le : nθ + 2 ≤ 2 * N * nℓ := by
    have h2 : 4.1 * (2 + 4.39 * (nθ : ℝ) * 6) ≤ ε * N := by
      have : 2 + 4.39 * (nθ : ℝ) * 6 ≤
          Real.log (21.64 / δ) + 4.39 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by nlinarith
      linarith
    have h4 : ε * N ≤ 2 * (N : ℝ) * nℓ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast (by linarith : (nθ : ℝ) + 2 ≤ 2 * (N : ℝ) * nℓ)
  refine ⟨hεN_ge8, hdim_le, ?_⟩
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hεN_ge8; linarith
  set d : ℕ := nθ + 2
  have hd_pos : (0 : ℝ) < d := by positivity
  have hrpow_pos : 0 < (2 : ℝ) ^ (-(ε * N / 2)) := Real.rpow_pos_of_pos two_pos _
  have hrhs_pos : 0 <
      2 * (Real.exp 1 * ((2 * N * nℓ : ℕ) : ℝ) / (d : ℝ)) ^ d * (2 : ℝ) ^ (-(ε * N / 2)) :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by positivity) d)) hrpow_pos
  rw [← Real.exp_log hrhs_pos, ← Real.exp_log hδ0]
  refine Real.exp_le_exp.mpr ?_
  have hlog_base : Real.log (Real.exp 1 * ((2 * N * nℓ : ℕ) : ℝ) / (d : ℝ)) ≤
      Real.log (32 * Real.exp 1 * nℓ / ε) + ε * N / (16 * d) - 1 := by
    have hprod_eq : Real.exp 1 * ((2 * N * nℓ : ℕ) : ℝ) / (d : ℝ) =
        (2 * Real.exp 1 * nℓ / ε) * (ε * N / d) := by push_cast; field_simp
    rw [hprod_eq, Real.log_mul (by positivity) (by positivity)]
    have h16_pos : (0 : ℝ) < ε * N / (16 * d) := by positivity
    have hlog_sub := Real.log_le_sub_one_of_pos h16_pos
    have hlog16 : Real.log (ε * N / d) ≤ Real.log 16 + ε * N / (16 * d) - 1 := by
      rw [show ε * N / d = 16 * (ε * N / (16 * d)) by field_simp,
        Real.log_mul (by norm_num) h16_pos.ne']
      linarith
    rw [show 32 * Real.exp 1 * nℓ / ε = 16 * (2 * Real.exp 1 * nℓ / ε) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hd_le3 : (d : ℝ) ≤ 3 * nθ := by
    rw [show ((nθ + 2 : ℕ) : ℝ) = (nθ : ℝ) + 2 by push_cast; ring]; linarith
  have hlogb32_le : Real.logb 2 (32 * Real.exp 1 * nℓ / ε) ≤
      (4 / 3 : ℝ) * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [show 32 * Real.exp 1 * nℓ / ε = 4 * (8 * Real.exp 1 * nℓ / ε) by ring,
      Real.logb_mul (by norm_num) (by positivity), h4]
    linarith
  have hd_log32 : (d : ℝ) * Real.log (32 * Real.exp 1 * nℓ / ε) ≤
      2.8 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by
    have hlog_eq : Real.log (32 * Real.exp 1 * nℓ / ε) =
        Real.log 2 * Real.logb 2 (32 * Real.exp 1 * nℓ / ε) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    have hlog2_lt07 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hd_log2 : (d : ℝ) * Real.log 2 ≤ 2.1 * nθ := by nlinarith [Real.log_pos one_lt_two]
    have hlogb_nn : 0 ≤ Real.logb 2 (32 * Real.exp 1 * nℓ / ε) :=
      Real.logb_nonneg one_lt_two ((le_div_iff₀ hε0).mpr (by nlinarith))
    calc
      (d : ℝ) * Real.log (32 * Real.exp 1 * nℓ / ε)
          = ((d : ℝ) * Real.log 2) * Real.logb 2 (32 * Real.exp 1 * nℓ / ε) := by
            rw [hlog_eq]; ring
      _ ≤ (2.1 * nθ) * Real.logb 2 (32 * Real.exp 1 * nℓ / ε) :=
            mul_le_mul_of_nonneg_right hd_log2 hlogb_nn
      _ ≤ (2.1 * nθ) * ((4 / 3 : ℝ) * Real.logb 2 (8 * Real.exp 1 * nℓ / ε)) :=
            mul_le_mul_of_nonneg_left hlogb32_le (by positivity)
      _ = 2.8 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by ring
  have hlog_lhs :
      Real.log (2 * (Real.exp 1 * ((2 * N * nℓ : ℕ) : ℝ) / (d : ℝ)) ^ d *
        (2 : ℝ) ^ (-(ε * N / 2))) ≤
      Real.log 2 + 2.8 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) -
        (Real.log 2 / 2 - 1 / 16) * (ε * N) := by
    have hbase_pos : 0 < Real.exp 1 * ((2 * N * nℓ : ℕ) : ℝ) / (d : ℝ) := by positivity
    rw [Real.log_mul (by positivity) hrpow_pos.ne',
      Real.log_mul (by norm_num) (pow_pos hbase_pos d).ne', Real.log_pow, Real.log_rpow two_pos]
    have hmul_d := mul_le_mul_of_nonneg_left hlog_base hd_pos.le
    have hcancel_d : (d : ℝ) * (ε * N / (16 * d)) = ε * N / 16 := by field_simp
    linarith
  have hc_gt : 0.284 < Real.log 2 / 2 - 1 / 16 := by linarith [Real.log_two_gt_d9]
  have hc_bound :
      Real.log 2 + Real.log (1 / δ) + 2.8 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) ≤
        (Real.log 2 / 2 - 1 / 16) * (ε * N) := by
    have h1 : 4.1 * (Real.log 2 / 2 - 1 / 16) > 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hm_ge (by linarith : 0 ≤ Real.log 2 / 2 - 1 / 16)
    have hlog2_lt2 : Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
    have hterm1 : Real.log 2 + Real.log (1 / δ) ≤
        4.1 * (Real.log 2 / 2 - 1 / 16) * Real.log (21.64 / δ) := by
      have hge1 := mul_le_mul_of_nonneg_right h1.le (by linarith : 0 ≤ Real.log (21.64 / δ))
      linarith
    have hterm2 : 2.8 * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) ≤
        4.1 * 4.39 * (Real.log 2 / 2 - 1 / 16) * nθ * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) := by
      have hcoeff : (2.8 : ℝ) ≤ 4.1 * 4.39 * (Real.log 2 / 2 - 1 / 16) := by linarith
      have hnn : 0 ≤ (nθ : ℝ) * Real.logb 2 (8 * Real.exp 1 * nℓ / ε) :=
        mul_nonneg (Nat.cast_nonneg nθ) (Real.logb_nonneg one_lt_two (by linarith))
      have hle := mul_le_mul_of_nonneg_right hcoeff hnn
      linarith
    linarith
  have hlogδ_eq : Real.log δ = -Real.log (1 / δ) := by simp [Real.log_inv]
  linarith

/-- Statistical learning-theory sample complexity guarantee: for any probability space
$(\mathcal{W}, \mathbb{P})$, entrywise measurable maps $F : \mathcal{W} \to
\mathbb{R}^{n_\ell \times n_\theta}$ and $g : \mathcal{W} \to \mathbb{R}^{n_\ell}$, arbitrary
design set $\Theta \subseteq \mathbb{R}^{n_\theta}$, risk level $\varepsilon \in (0, 0.14)$, and
confidence parameter $\delta \in (0, 1)$, whenever
$N \ge N_{\mathrm{LT}}(n_\theta, n_\ell, \varepsilon, \delta)$, the $N$-sample feasible set
satisfies $\mathbb{P}^{\otimes N}\{w : \mathbb{X}_N(w) \subseteq \mathbb{X}_\varepsilon\}
\ge 1 - \delta$. -/
theorem learning_theory_bound {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] (nθ nℓ : ℕ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    (Θ : Set (Fin nθ → ℝ)) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.14)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ} (hN : learningTheoryBound nθ nℓ ε δ ≤ N) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {w : Fin N → 𝒲 | sampledConstraintSet Θ F g w ⊆ chanceConstrainedSet P Θ F g ε} := by
  classical
  let μN : Measure (Fin N → 𝒲) := Measure.pi fun _ : Fin N ↦ P
  let Good : Set (Fin N → 𝒲) :=
    {w : Fin N → 𝒲 | sampledConstraintSet Θ F g w ⊆ chanceConstrainedSet P Θ F g ε}
  change 1 - δ ≤ μN.real Good
  rcases Nat.eq_zero_or_pos nℓ with rfl | hnℓ
  · have hGood_univ : Good = Set.univ := by
      ext w; simp only [Good, mem_ofPred_eq, mem_univ, iff_true]; intro θ hθ
      rw [mem_sampledConstraintSet_iff] at hθ; rw [mem_chanceConstrainedSet_iff_exists_lt]
      simp only [Fin.exists_fin_zero, ofPred_false, measureReal_empty]; exact ⟨hθ.1, hε0.le⟩
    rw [hGood_univ, probReal_univ]; linarith
  rcases Nat.eq_zero_or_pos nθ with rfl | hnθ
  · by_cases hall : ∀ θ ∈ Θ, θ ∈ chanceConstrainedSet P Θ F g ε
    · have hGood_univ : Good = Set.univ := by
        ext w; simp only [Good, mem_ofPred_eq, mem_univ, iff_true]
        exact fun θ hθ ↦ hall θ (mem_sampledConstraintSet_iff.mp hθ).1
      rw [hGood_univ, probReal_univ]; linarith
    · push Not at hall; obtain ⟨θ₀, hθ₀_mem, hθ₀_not⟩ := hall
      let V₀ : Set 𝒲 := {u : 𝒲 | ∃ ℓ : Fin nℓ, g u ℓ < dotProduct (F u ℓ) θ₀}
      have hV₀_meas : MeasurableSet V₀ := by
        have hV₀_eq : V₀ = ⋃ ℓ : Fin nℓ, {u : 𝒲 | g u ℓ < 0} := by ext u; simp [V₀, dotProduct]
        exact hV₀_eq ▸ MeasurableSet.iUnion fun ℓ ↦ measurableSet_lt (hg ℓ) measurable_const
      have hPV₀ : ε < P.real V₀ := by
        by_contra hle
        exact hθ₀_not (mem_chanceConstrainedSet_iff_exists_lt.mpr ⟨hθ₀_mem, not_lt.mp hle⟩)
      have hGood_compl : Goodᶜ ⊆ Set.pi Set.univ fun _ : Fin N ↦ V₀ᶜ := by
        intro w hw; simp only [Good, mem_compl_iff, mem_ofPred_eq, not_subset] at hw
        obtain ⟨θ, hθ_sat, _⟩ := hw; obtain rfl : θ = θ₀ := Subsingleton.elim θ θ₀
        intro i _; simp only [mem_compl_iff, V₀, mem_ofPred_eq, not_exists, not_lt]
        exact (mem_sampledConstraintSet_iff.mp hθ_sat).2 i
      have hpi_le : μN.real (Set.pi Set.univ fun _ : Fin N ↦ V₀ᶜ) ≤ δ := by
        have hpi_eq : μN.real (Set.pi Set.univ fun _ : Fin N ↦ V₀ᶜ) = (1 - P.real V₀) ^ N := by
          rw [measureReal_def, Measure.pi_pi]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
          rw [← measureReal_def, measureReal_compl₀ hV₀_meas.nullMeasurableSet, probReal_univ]
        have h1V_nn : 0 ≤ 1 - P.real V₀ :=
          sub_nonneg.mpr ((measureReal_mono (Set.subset_univ V₀)).trans_eq probReal_univ)
        have h1V_exp : 1 - P.real V₀ ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
        have hpow_exp : (1 - P.real V₀) ^ N ≤ Real.exp (-(ε * N)) :=
          (pow_le_pow_left₀ h1V_nn h1V_exp N).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
        have hεN_ge : Real.log (1 / δ) ≤ ε * N := by
          have hmul := mul_le_mul_of_nonneg_left hN hε0.le
          rw [learningTheoryBound_def, ← mul_assoc, mul_div_cancel₀ _ hε0.ne'] at hmul
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hmul
          have hlog_le : Real.log (1 / δ) ≤ Real.log (21.64 / δ) :=
            Real.log_le_log (one_div_pos.mpr hδ0) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
          have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
          linarith
        calc
          μN.real (Set.pi Set.univ fun _ : Fin N ↦ V₀ᶜ) = (1 - P.real V₀) ^ N := hpi_eq
          _ ≤ Real.exp (-(ε * N)) := hpow_exp
          _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hεN_ge)
          _ = δ := by simp [Real.exp_log hδ0]
      linarith [(measureReal_mono hGood_compl).trans hpi_le, one_sub_measureReal_compl_le μN Good]
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · have hGood_univ : Good = Set.univ := by
      ext w; simp only [Good, mem_ofPred_eq, mem_univ, iff_true]
      exact fun θ hθ ↦ (notMem_empty θ (mem_sampledConstraintSet_iff.mp hθ).1).elim
    rw [hGood_univ, probReal_univ]; linarith
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense Θ
  let Θ₀ : Set (Fin nθ → ℝ) := Subtype.val '' D₀
  have hΘ₀_count : Θ₀.Countable := hD₀_count.image _
  let V : (Fin nθ → ℝ) → ℕ → Set 𝒲 := fun ϑ K ↦
    {u : 𝒲 | ∃ ℓ : Fin nℓ, g u ℓ + 1 / ((K : ℝ) + 1) < dotProduct (F u ℓ) ϑ}
  let 𝒱 : Set (Set 𝒲) := {S | ∃ ϑ ∈ Θ₀, ∃ K : ℕ, S = V ϑ K}
  have h𝒱_count : 𝒱.Countable := by
    have h𝒱_eq : 𝒱 = Set.range fun p : Θ₀ × ℕ ↦ V p.1.1 p.2 := by ext S; simp [𝒱, eq_comm]
    have : Countable Θ₀ := hΘ₀_count.to_subtype
    exact h𝒱_eq ▸ Set.countable_range _
  have h𝒱_meas : ∀ S ∈ 𝒱, MeasurableSet S := by
    rintro S ⟨ϑ, _, K, rfl⟩
    have hV_eq : V ϑ K = ⋃ ℓ : Fin nℓ,
        {u : 𝒲 | g u ℓ + 1 / ((K : ℝ) + 1) < ∑ j : Fin nθ, F u ℓ j * ϑ j} := by
      ext u; simp [V, dotProduct]
    exact hV_eq ▸ MeasurableSet.iUnion fun ℓ ↦ measurableSet_lt ((hg ℓ).add measurable_const)
      (Finset.measurable_sum Finset.univ fun j _ ↦ (hF ℓ j).mul measurable_const)
  let Bad : Set (Fin N → 𝒲) := {w : Fin N → 𝒲 | ∃ S ∈ 𝒱, ε < P.real S ∧ ∀ i : Fin N, w i ∉ S}
  have hGood_compl : Goodᶜ ⊆ Bad := by
    intro w hw; simp only [Good, mem_compl_iff, mem_ofPred_eq, not_subset] at hw
    obtain ⟨θ, hθ_sat, hθ_not⟩ := hw
    obtain ⟨hθ_mem, hθ_le⟩ := mem_sampledConstraintSet_iff.mp hθ_sat
    have hθ_viol : ε < P.real {u : 𝒲 | ∃ ℓ : Fin nℓ, g u ℓ < dotProduct (F u ℓ) θ} := by
      by_contra hle
      exact hθ_not (mem_chanceConstrainedSet_iff_exists_lt.mpr ⟨hθ_mem, not_lt.mp hle⟩)
    let EK : ℕ → Set 𝒲 := fun K ↦
      {u : 𝒲 | (∀ ℓ : Fin nℓ, ∑ j : Fin nθ, |F u ℓ j| ≤ (K : ℝ)) ∧
        ∃ ℓ : Fin nℓ, g u ℓ + 2 / ((K : ℝ) + 1) < dotProduct (F u ℓ) θ}
    have hEK_mono : Monotone EK := by
      intro K₁ K₂ hK u ⟨hnorm, ℓ, hstrict⟩
      refine ⟨fun ℓ' ↦ (hnorm ℓ').trans (Nat.cast_le.mpr hK), ℓ, ?_⟩
      have hK_le : (K₁ : ℝ) + 1 ≤ (K₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hK 1
      have hdiv_le := div_le_div_of_nonneg_left zero_le_two (by positivity) hK_le
      linarith
    have hEK_union : (⋃ K : ℕ, EK K) = {u : 𝒲 | ∃ ℓ : Fin nℓ, g u ℓ < dotProduct (F u ℓ) θ} := by
      ext u; simp only [mem_iUnion, EK, mem_ofPred_eq]; constructor
      · rintro ⟨K, _, ℓ, hlt⟩
        have hpos : (0 : ℝ) < 2 / ((K : ℝ) + 1) := by positivity
        exact ⟨ℓ, by linarith⟩
      · rintro ⟨ℓ₀, hlt⟩
        let gap : ℝ := dotProduct (F u ℓ₀) θ - g u ℓ₀
        have hgap : 0 < gap := sub_pos.mpr hlt
        let Mu : ℝ := (Finset.univ : Finset (Fin nℓ)).sup'
          ⟨ℓ₀, Finset.mem_univ ℓ₀⟩ fun ℓ ↦ ∑ j : Fin nθ, |F u ℓ j|
        obtain ⟨K, hK⟩ := exists_nat_gt (max Mu (2 / gap))
        have hMuK : Mu ≤ (K : ℝ) := (le_max_left Mu (2 / gap)).trans hK.le
        have hgapK : 2 / gap < (K : ℝ) := (le_max_right Mu (2 / gap)).trans_lt hK
        refine ⟨K, fun ℓ ↦ (Finset.le_sup' (fun ℓ' ↦ ∑ j : Fin nθ, |F u ℓ' j|)
          (Finset.mem_univ ℓ)).trans hMuK, ℓ₀, ?_⟩
        have hdiv_lt : 2 / ((K : ℝ) + 1) < gap := by
          rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hgap).mp hgapK; nlinarith
        dsimp [gap] at hdiv_lt; linarith
    have htend : Tendsto (fun K : ℕ ↦ P.real (EK K)) atTop
        (𝓝 (P.real {u : 𝒲 | ∃ ℓ : Fin nℓ, g u ℓ < dotProduct (F u ℓ) θ})) :=
      hEK_union ▸ (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop hEK_mono)
    obtain ⟨K₀, hK₀⟩ := ((tendsto_order.1 htend).1 ε hθ_viol).exists
    let Mw : ℝ := if hN0 : 0 < N then
      (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ fun i ↦
        (Finset.univ : Finset (Fin nℓ)).sup' ⟨⟨0, hnℓ⟩, Finset.mem_univ _⟩ fun ℓ ↦
          ∑ j : Fin nθ, |F (w i) ℓ j| else 0
    have hMw_bound : ∀ (i : Fin N) (ℓ : Fin nℓ), ∑ j : Fin nθ, |F (w i) ℓ j| ≤ Mw := by
      intro i ℓ; have hN0 : 0 < N := Fin.pos i; dsimp [Mw]; split_ifs
      exact (Finset.le_sup' (fun ℓ' ↦ ∑ j : Fin nθ, |F (w i) ℓ' j|) (Finset.mem_univ ℓ)).trans
        (Finset.le_sup' (fun i' ↦ (Finset.univ : Finset (Fin nℓ)).sup'
          ⟨⟨0, hnℓ⟩, Finset.mem_univ _⟩ fun ℓ' ↦ ∑ j : Fin nθ, |F (w i') ℓ' j|)
          (Finset.mem_univ i))
    let Bmax : ℝ := max (K₀ : ℝ) (max Mw 1)
    have hBmax_pos : 0 < Bmax := by positivity
    let r : ℝ := 1 / (((K₀ : ℝ) + 1) * Bmax)
    have hr_pos : 0 < r := by positivity
    obtain ⟨y, hyD₀, hydist⟩ := Metric.mem_closure_iff.mp (hD₀_dense ⟨θ, hθ_mem⟩) r hr_pos
    let ϑ : Fin nθ → ℝ := y.1
    have hcoord_lt : ∀ j : Fin nθ, |θ j - ϑ j| < r := fun j ↦ by
      have hnorm : ‖(θ - ϑ) j‖ ≤ ‖θ - ϑ‖ := norm_le_pi_norm (θ - ϑ) j
      rw [Real.norm_eq_abs, Pi.sub_apply, ← dist_eq_norm] at hnorm; exact hnorm.trans_lt hydist
    have hdiff_le : ∀ (u : 𝒲) (ℓ : Fin nℓ), (∑ j : Fin nθ, |F u ℓ j|) ≤ Bmax →
        |dotProduct (F u ℓ) θ - dotProduct (F u ℓ) ϑ| ≤ 1 / ((K₀ : ℝ) + 1) := by
      intro u ℓ hsum_le
      rw [show dotProduct (F u ℓ) θ - dotProduct (F u ℓ) ϑ =
        ∑ j : Fin nθ, F u ℓ j * (θ j - ϑ j) by simp only [dotProduct, ← Finset.sum_sub_distrib,
          mul_sub]]
      calc
        |∑ j : Fin nθ, F u ℓ j * (θ j - ϑ j)|
            ≤ ∑ j : Fin nθ, |F u ℓ j| * |θ j - ϑ j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ (∑ j : Fin nθ, |F u ℓ j|) * r :=
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord_lt j).le
                (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ Bmax * r := mul_le_mul_of_nonneg_right hsum_le hr_pos.le
        _ = 1 / ((K₀ : ℝ) + 1) := by dsimp [r]; field_simp
    have h2div : (2 : ℝ) / ((K₀ : ℝ) + 1) = 1 / ((K₀ : ℝ) + 1) + 1 / ((K₀ : ℝ) + 1) := by ring
    refine ⟨V ϑ K₀, ⟨ϑ, ⟨y, hyD₀, rfl⟩, K₀, rfl⟩, ?_, ?_⟩
    · refine hK₀.trans_le (measureReal_mono fun u ⟨hnorm, ℓ, hstrict⟩ ↦ ⟨ℓ, ?_⟩)
      have habs := abs_sub_le_iff.mp (hdiff_le u ℓ ((hnorm ℓ).trans (le_max_left _ _)))
      linarith
    · intro i; simp only [V, mem_ofPred_eq, not_exists, not_lt]; intro ℓ
      have habs := abs_sub_le_iff.mp (hdiff_le (w i) ℓ
        ((hMw_bound i ℓ).trans ((le_max_left Mw 1).trans (le_max_right _ _))))
      linarith [hθ_le i ℓ]
  obtain ⟨hεN_ge8, hdim_le, hnum_le⟩ :=
    learning_theory_bound_numeric hnθ hnℓ hε0 hε1 hδ0 hδ1 hN
  let d : ℕ := nθ + 2
  let M : ℕ := ∑ k ∈ Finset.range (d + 1), (2 * N * nℓ).choose k
  have hM : ∀ z : Fin (2 * N) → 𝒲, (tupleTrace 𝒱 z).card ≤ M := by
    intro z
    let ψ : Fin (2 * N) × Fin nℓ → Fin d → ℝ :=
      fun p ↦ embedLinearVec (F (z p.1) p.2) (-g (z p.1) p.2) (-1)
    have hsub_trace : tupleTrace 𝒱 z ⊆
        (tupleTrace (openHalfspaces d) ψ).image (Finset.image Prod.fst) := by
      intro s hs; obtain ⟨S, ⟨ϑ, _, K, rfl⟩, hS_iff⟩ := mem_tupleTrace_iff.mp hs
      let v : Fin d → ℝ := embedLinearVec ϑ 1 (1 / ((K : ℝ) + 1))
      let H : Set (Fin d → ℝ) := {x | 0 < dotProduct x v}
      let t : Finset (Fin (2 * N) × Fin nℓ) := Finset.univ.filter fun p ↦ ψ p ∈ H
      refine Finset.mem_image.mpr
        ⟨t, filter_mem_tupleTrace (mem_openHalfspaces_iff.mpr ⟨v, rfl⟩) ψ, ?_⟩
      ext k; rw [Finset.mem_image, hS_iff k]
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, H, mem_ofPred_eq,
        ψ, v, dotProduct_embedLinearVec, V, Prod.exists, exists_and_right, exists_eq_right]
      refine exists_congr fun ℓ ↦ ?_
      rw [show F (z k) ℓ ⬝ᵥ ϑ + -g (z k) ℓ * 1 + -1 * (1 / ((K : ℝ) + 1)) =
        F (z k) ℓ ⬝ᵥ ϑ - (g (z k) ℓ + 1 / ((K : ℝ) + 1)) by ring]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    calc
      (tupleTrace 𝒱 z).card
          ≤ (tupleTrace (openHalfspaces d) ψ).card :=
            (Finset.card_le_card hsub_trace).trans Finset.card_image_le
      _ ≤ ∑ k ∈ Finset.range (d + 1), (Fintype.card (Fin (2 * N) × Fin nℓ)).choose k :=
            (hasVCDimLe_openHalfspaces d).card_tupleTrace_le_sum_choose ψ
      _ = M := by simp [M]
  have hsymm : μN.real Bad ≤ 2 * (M : ℝ) * (2 : ℝ) ^ (-(ε * N / 2)) :=
    one_sided_double_sample_symmetrization P 𝒱 h𝒱_count h𝒱_meas N hε0 hεN_ge8 M hM
  have hM_real : (M : ℝ) ≤ (Real.exp 1 * ((2 * N * nℓ : ℕ) : ℝ) / (d : ℝ)) ^ d := by
    rw [show (M : ℝ) = ∑ k ∈ Finset.range (d + 1), ((2 * N * nℓ).choose k : ℝ) by simp [M]]
    exact sum_choose_le_exp_mul_div_pow (by omega : 1 ≤ d) hdim_le
  have hBad_le : μN.real Bad ≤ δ := by
    refine (hsymm.trans ?_).trans hnum_le
    gcongr
  linarith [(measureReal_mono hGood_compl).trans hBad_le, one_sub_measureReal_compl_le μN Good]

/-! ### Stochastic Model Predictive Control Specialization and Numerical Benchmarks -/

/-- Sample-based stochastic model predictive control specialization with decision dimension
$n_\theta = n_x + n_u T$: for any probability space $(\mathcal{W}, \mathbb{P})$, state dimension
$n_x$, input dimension $n_u$, prediction horizon $T$, constraint count $n_\ell$, and measurable
system constraint maps, drawing $N \ge N_{\mathrm{LT}}(n_x + n_u T, n_\ell, \varepsilon, \delta)$
independent uncertainty realizations guarantees $\mathbb{P}^{\otimes N}\{\mathbb{X}_N \subseteq
\mathbb{X}_\varepsilon\} \ge 1 - \delta$. -/
theorem smpc_learning_theory_bound {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] (nx nu T nℓ : ℕ)
    (F : 𝒲 → Fin nℓ → Fin (nx + nu * T) → ℝ) (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (g : 𝒲 → Fin nℓ → ℝ) (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ)
    (Θ : Set (Fin (nx + nu * T) → ℝ)) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.14)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : learningTheoryBound (nx + nu * T) nℓ ε δ ≤ N) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real {w : Fin N → 𝒲 |
      sampledConstraintSet Θ F g w ⊆ chanceConstrainedSet P Θ F g ε} :=
  learning_theory_bound P (nx + nu * T) nℓ F hF g hg Θ hε0 hε1 hδ0 hδ1 hN

private lemma div_log2_bounds {a lo hi : ℝ} (hlo : lo < a) (hhi : a < hi) (hpos : 0 < lo) :
    lo / 0.6931471808 < a / Real.log 2 ∧ a / Real.log 2 < hi / 0.6931471803 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨(div_lt_div_of_pos_right hlo (by norm_num)).trans
    (div_lt_div_of_pos_left (hpos.trans hlo) hlog2_pos Real.log_two_lt_d9),
    (div_lt_div_of_pos_right hhi hlog2_pos).trans
    (div_lt_div_of_pos_left ((hpos.trans hlo).trans hhi) (by norm_num) Real.log_two_gt_d9)⟩

private lemma log_21640000_bounds :
    16.89004 < Real.log 21640000 ∧ Real.log 21640000 < 16.89007 := by
  have hlog2_gt := Real.log_two_gt_d9; have hlog2_lt := Real.log_two_lt_d9
  have hlog5_gt := Real.log_five_gt_d9; have hlog5_lt := Real.log_five_lt_d9
  have hlog10_lt : Real.log 10 < 2.3025851 := by rw [Real.log_ten_eq]; linarith
  have hlog10_gt : 2.302585 < Real.log 10 := by rw [Real.log_ten_eq]; linarith
  have hz541 := Real.abs_log_sub_add_sum_range_le (x := -29 / 512) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hz541; obtain ⟨_, _⟩ := abs_le.mp hz541
  have hlog2164_eq : Real.log 21640000 = 4 * Real.log 10 + 11 * Real.log 2 + Real.log (541 / 512) :=
    by rw [show (21640000 : ℝ) = (10 : ℝ) ^ 4 * (2 : ℝ) ^ 11 * (541 / 512) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  constructor <;> linarith

/-- Numerical benchmark for stochastic model predictive control ($n_x = 5$, $n_u = 2$, $T = 10$,
so $n_\theta = 25$, with $n_\ell = 14$, $\varepsilon = 0.05$, and $\delta = 10^{-6}$):
$114526 < N_{\mathrm{LT}}(25, 14, 0.05, 10^{-6}) \le 114527$, confirming $N = 114530 \ge
N_{\mathrm{LT}}$ and $14 \cdot 114530 = 1603420 > 1.6 \times 10^6$ sampled linear inequalities. -/
theorem learningTheoryBound_smpc_benchmark :
    114526 < learningTheoryBound 25 14 0.05 (10 ^ (-6 : ℤ)) ∧
      learningTheoryBound 25 14 0.05 (10 ^ (-6 : ℤ)) ≤ 114527 ∧ 14 * 114530 = 1603420 := by
  have hlog2_gt := Real.log_two_gt_d9; have hlog2_lt := Real.log_two_lt_d9
  obtain ⟨hlog2164_lo, hlog2164_hi⟩ := log_21640000_bounds
  have hz35 := Real.abs_log_sub_add_sum_range_le (x := -3 / 32) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at hz35; obtain ⟨_, _⟩ := abs_le.mp hz35
  have hlog2240_eq : Real.log 2240 = 11 * Real.log 2 + Real.log (35 / 32) := by
    rw [show (2240 : ℝ) = (2 : ℝ) ^ 11 * (35 / 32) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hbound_eq : learningTheoryBound 25 14 0.05 (10 ^ (-6 : ℤ)) =
      82 * (Real.log 21640000 + 109.75 * ((Real.log 2240 + 1) / Real.log 2)) := by
    rw [learningTheoryBound_def, Real.logb,
      show (21.64 : ℝ) / (10 ^ (-6 : ℤ) : ℝ) = 21640000 by norm_num,
      show 8 * Real.exp 1 * ((14 : ℕ) : ℝ) / 0.05 = 2240 * Real.exp 1 by ring,
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]; norm_num
  obtain ⟨_, _⟩ := div_log2_bounds (a := Real.log 2240 + 1) (lo := 8.71422) (hi := 8.71425)
    (by linarith) (by linarith) (by norm_num)
  rw [hbound_eq]; exact ⟨by linarith, by linarith, by norm_num⟩

/-- Numerical benchmark for three-dimensional sampled-polytope scaling ($n_\theta = 3$,
$n_\ell = 4$, $\varepsilon = 0.05$, and $\delta = 10^{-6}$):
$13010 < N_{\mathrm{LT}}(3, 4, 0.05, 10^{-6}) \le 13011$ and $4 \cdot 13011 = 52044$ sampled
linear inequalities. -/
theorem learningTheoryBound_example3_benchmark :
    13010 < learningTheoryBound 3 4 0.05 (10 ^ (-6 : ℤ)) ∧
      learningTheoryBound 3 4 0.05 (10 ^ (-6 : ℤ)) ≤ 13011 ∧ 4 * 13011 = 52044 := by
  have hlog2_gt := Real.log_two_gt_d9; have hlog2_lt := Real.log_two_lt_d9
  have hlog5_gt := Real.log_five_gt_d9; have hlog5_lt := Real.log_five_lt_d9
  obtain ⟨hlog2164_lo, hlog2164_hi⟩ := log_21640000_bounds
  have hlog640_eq : Real.log 640 = 7 * Real.log 2 + Real.log 5 := by
    rw [show (640 : ℝ) = (2 : ℝ) ^ 7 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hbound_eq : learningTheoryBound 3 4 0.05 (10 ^ (-6 : ℤ)) =
      82 * (Real.log 21640000 + 13.17 * ((Real.log 640 + 1) / Real.log 2)) := by
    rw [learningTheoryBound_def, Real.logb,
      show (21.64 : ℝ) / (10 ^ (-6 : ℤ) : ℝ) = 21640000 by norm_num,
      show 8 * Real.exp 1 * ((4 : ℕ) : ℝ) / 0.05 = 640 * Real.exp 1 by ring,
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]; norm_num
  obtain ⟨_, _⟩ := div_log2_bounds (a := Real.log 640 + 1) (lo := 7.461468) (hi := 7.461469)
    (by linarith) (by linarith) (by norm_num)
  rw [hbound_eq]; exact ⟨by linarith, by linarith, by norm_num⟩

end Papers.arxiv_2101_06052
