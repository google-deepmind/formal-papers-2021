module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Groß, "A Note On The Randomized
   Kaczmarz Method With A Partially Weighted Selection Step", arXiv:2105.14583,
   https://arxiv.org/abs/2105.14583. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14583.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Randomized Weighted and Non-Randomized Greedy Kaczmarz Algorithms

This module formalizes Section 2 and Appendix A of
Jürgen Groß, *A Note On The Randomized Kaczmarz Method With A Partially Weighted Selection Step*
(`arXiv:2105.14583`):

1. **Discrete conditional expectation on `PMF` (`pmfExpectation`, `uniformFinPMF`)**: expectation
   `∑ i, (μ i).toReal * f i` over a finite `PMF`, uniform distribution on `Fin m`, linearity,
   point-mass evaluation, and the discrete maximum upper bound (`pmfExpectation_le_of_forall_le`).
2. **Algorithm 1: Randomized Weighted Kaczmarz (`weightedKaczmarzProb`,
   `alg1IteratePMF`)**: row selection probabilities `p_k(i) = |r_k(i)|^p / ∑_j |r_k(j)|^p`
   (`(E4)`) and multi-step `PMF` evolution.
3. **Algorithm 2: Non-Randomized Greedy Kaczmarz (`IsMaxResidualIndex`,
   `greedyKaczmarzSelect`, `greedyKaczmarzProb`, `alg2Iterate`)**: greedy selection of a row
   maximizing `|r_k(j)|`, its Dirac probability representation `PMF.pure`, and deterministic
   iterate sequence.
4. **Main Proposition (`proposition_alg2_le_alg1`) & Remarks (`greedy_next_error_sq_le_any_prob`,
   `alg2_contraction_of_alg1_contraction`, `weightedKaczmarz_next_error_sq_le_classicalRK`,
   `alg2_next_error_sq_le_classicalRK`, `counterexample_weightedKaczmarz_neg_exp`)**: proves
   every identity in Appendix A, establishes
   `𝔼_{Alg2} ‖x_{k+1} - x‖_2^2 ≤ 𝔼_{Alg1} ‖x_{k+1} - x‖_2^2` as well as dominance over any
   row-selection distribution (`Remark`, Appendix A), proves Algorithm 1 outperforms classical
   randomized Kaczmarz for `0 ≤ p` (with a `2 × 2` counterexample at `p = -1`), and deduces
   Algorithm 2's dominance over both Algorithm 1 and classical randomized Kaczmarz.

## Main declarations

- `pmfExpectation`, `uniformFinPMF`, `pmfExpectation_le_of_forall_le`.
- `weightedKaczmarzProb`, `weightedKaczmarzProb_apply_of_sum_ne_zero`,
  `weightedKaczmarzProb_apply_of_ne`, `alg1IteratePMF`.
- `IsMaxResidualIndex`, `greedyKaczmarzSelect`, `isMaxResidualIndex_greedyKaczmarzSelect`,
  `greedyKaczmarzProb`, `alg2Iterate`.
- `condExp_inner_sq_le_of_isMaxResidualIndex`, `condExp_next_error_sq_eq`,
  `greedy_next_error_sq_le_any_prob`, `proposition_alg2_le_alg1`,
  `alg2_contraction_of_alg1_contraction`, `weightedKaczmarz_next_error_sq_le_classicalRK`,
  `alg2_next_error_sq_le_classicalRK`, `counterexample_weightedKaczmarz_neg_exp`.

## Source correspondence

- `Kaczmarz.tex` (`arXiv:2105.14583`):
  - Section 2, `(E4)` & Algorithm 1:
    `weightedKaczmarzProb`, `weightedKaczmarzProb_apply_of_sum_ne_zero`,
    `weightedKaczmarzProb_apply_of_ne`, `alg1IteratePMF`.
  - Section 2, Algorithm 2: `IsMaxResidualIndex`,
    `greedyKaczmarzSelect`, `isMaxResidualIndex_greedyKaczmarzSelect`, `greedyKaczmarzProb`,
    `alg2Iterate`.
  - Section 2, Proposition: `proposition_alg2_le_alg1`.
  - Section 2, Remark on convergence rate (with Steinerberger's theorem):
    `alg2_contraction_of_alg1_contraction`, `weightedKaczmarz_next_error_sq_le_classicalRK`,
    `alg2_next_error_sq_le_classicalRK`, `counterexample_weightedKaczmarz_neg_exp`.
  - Appendix A, conditional expectation identities & Remark:
    `pmfExpectation`, `pmfExpectation_le_of_forall_le`,
    `condExp_inner_sq_le_of_isMaxResidualIndex`, `condExp_next_error_sq_eq`,
    `greedy_next_error_sq_le_any_prob`.

## Formalization Notes

- Section 2, text following Algorithm 1: the claim that
  Algorithm 1 is at least as efficient as classical randomized Kaczmarz *"irrespective of the choice
  of p"* fails for negative exponents (`p < 0`); `weightedKaczmarz_next_error_sq_le_classicalRK`
  requires `0 ≤ p`, and `counterexample_weightedKaczmarz_neg_exp` gives an explicit `2 × 2`
  counterexample at `p = -1`.
-/

public section

namespace Papers.arxiv_2105_14583

open scoped InnerProductSpace ENNReal

section DiscreteExpectation

/-- Uniform probability mass function on a nonempty finite type `α`. -/
@[expose] noncomputable def uniformFinPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ ((Fintype.card α : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Evaluation of `uniformFinPMF` at any point. -/
@[simp]
theorem uniformFinPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFinPMF α a = ((Fintype.card α : ℝ≥0∞))⁻¹ :=
  rfl

variable {α : Type*} [Fintype α]

/-- Discrete expectation `𝔼_μ[f] = ∑ i, (μ i).toReal * f i` of a real-valued function `f` under a
finite probability mass function `μ : PMF α`. -/
@[expose] noncomputable def pmfExpectation (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ i : α, (μ i).toReal * f i

/-- Definitional formula for `pmfExpectation`. -/
theorem pmfExpectation_def (μ : PMF α) (f : α → ℝ) :
    pmfExpectation μ f = ∑ i : α, (μ i).toReal * f i :=
  rfl

/-- Total probability mass of a finite `PMF` in `ℝ` equals `1`. -/
theorem sum_pmf_toReal_eq_one (μ : PMF α) :
    ∑ i : α, (μ i).toReal = 1 := by
  have hsum : ∑ i : α, μ i = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun i _ ↦ μ.apply_ne_top i), hsum, ENNReal.toReal_one]

/-- Expectation of a constant function equals that constant. -/
@[simp]
theorem pmfExpectation_const (μ : PMF α) (c : ℝ) :
    pmfExpectation μ (fun _ ↦ c) = c := by
  rw [pmfExpectation_def, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Linearity of `pmfExpectation` with respect to subtraction. -/
theorem pmfExpectation_sub (μ : PMF α) (f g : α → ℝ) :
    pmfExpectation μ (fun i ↦ f i - g i) = pmfExpectation μ f - pmfExpectation μ g := by
  simp only [pmfExpectation_def, mul_sub, Finset.sum_sub_distrib]

/-- Expectation under a point-mass distribution `PMF.pure i₀` evaluates `f i₀`. -/
@[simp, grind =]
theorem pmfExpectation_pure (i₀ : α) (f : α → ℝ) :
    pmfExpectation (PMF.pure i₀) f = f i₀ := by
  classical
  rw [pmfExpectation_def, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [PMF.pure_apply, hi]
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- Expectation under `uniformFinPMF α` equals the arithmetic mean `(∑ i, f i) / card α`. -/
theorem pmfExpectation_uniformFinPMF [Nonempty α] (f : α → ℝ) :
    pmfExpectation (uniformFinPMF α) f = (∑ i : α, f i) / (Fintype.card α : ℝ) := by
  simp only [pmfExpectation_def, uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div, ← Finset.sum_div]

/-- Appendix A discrete expectation bound: if `f i ≤ f i_star` for every `i`, then
`𝔼_μ[f] ≤ f i_star`. -/
theorem pmfExpectation_le_of_forall_le (μ : PMF α) {f : α → ℝ} {i_star : α}
    (hmax : ∀ i : α, f i ≤ f i_star) :
    pmfExpectation μ f ≤ f i_star := by
  calc pmfExpectation μ f
      ≤ pmfExpectation μ (fun _ ↦ f i_star) := by
        rw [pmfExpectation_def, pmfExpectation_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hmax i) ENNReal.toReal_nonneg
    _ = f i_star := pmfExpectation_const μ (f i_star)

end DiscreteExpectation

section AlgorithmsOneAndTwo

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Row-selection probability distribution `p_k(i) = |r_k(i)|^p / ∑_{j=1}^m |r_k(j)|^p` for
Algorithm 1 whenever the denominator is nonzero (and when `p < 0`, restricted mathematically to
nonvanishing weights), defaulting to uniform selection on `Fin m` when the denominator vanishes. -/
@[expose] noncomputable def weightedKaczmarzProb [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (p : ℝ) : PMF (Fin m) :=
  let w : Fin m → ℝ := fun i ↦ ‖residualEntry A b x_k i‖ ^ p
  let Z : ℝ := ∑ j : Fin m, w j
  if hZ : Z = 0 then
    uniformFinPMF (Fin m)
  else
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i / Z)) (by
      have hZ_pos : 0 < Z := lt_of_le_of_ne
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Ne.symm hZ)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg
        (Real.rpow_nonneg (norm_nonneg _) p) hZ_pos.le), ← Finset.sum_div,
        div_self hZ, ENNReal.ofReal_one])

/-- Evaluation of `weightedKaczmarzProb` when the normalization denominator is nonzero. -/
theorem weightedKaczmarzProb_apply_of_sum_ne_zero [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (p : ℝ)
    (hZ : ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p ≠ 0) (i : Fin m) :
    (weightedKaczmarzProb A b x_k p i).toReal =
      ‖residualEntry A b x_k i‖ ^ p / ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p := by
  have hZ_pos : 0 < ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p := lt_of_le_of_ne
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Ne.symm hZ)
  simp only [weightedKaczmarzProb, dite_eq_right_of_eq_false (eq_false hZ), PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hZ_pos.le)

/-- When `A` has full column rank, `A x = b`, `x_k ≠ x`, and either `0 ≤ p` or all residuals are
nonzero (`∀ j, residualEntry A b x_k j ≠ 0`), the normalization denominator in
`weightedKaczmarzProb` is strictly positive and equals `|r_k(i)|^p / ∑_j |r_k(j)|^p`. -/
theorem weightedKaczmarzProb_apply_of_ne [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    {x_k : EuclideanSpace 𝕜 (Fin n)} (hne : x_k ≠ x) {p : ℝ}
    (hp : 0 ≤ p ∨ ∀ j : Fin m, residualEntry A b x_k j ≠ 0) (i : Fin m) :
    (weightedKaczmarzProb A b x_k p i).toReal =
      ‖residualEntry A b x_k i‖ ^ p / ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p := by
  have hres_ne : residualVec A b x_k ≠ 0 := by
    intro h0
    have hmul : A.mulVec x_k.ofLp = b := (sub_eq_zero.mp h0).symm
    exact hne (unique_solution_of_isFullColumnRank hrank hmul hx)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hres_ne
  have hj₀_res : residualEntry A b x_k j₀ ≠ 0 := by
    simpa [residualEntry_eq_residualVec] using hj₀
  have hZ_pos : 0 < ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p := by
    refine Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_
    rcases hp with _ | hnz
    · exact ⟨j₀, Finset.mem_univ j₀, Real.rpow_pos_of_pos (norm_pos_iff.mpr hj₀_res) p⟩
    · exact ⟨j₀, Finset.mem_univ j₀, Real.rpow_pos_of_pos (norm_pos_iff.mpr (hnz j₀)) p⟩
  exact weightedKaczmarzProb_apply_of_sum_ne_zero A b x_k p hZ_pos.ne' i

/-- Multi-step `PMF` evolution of Algorithm 1 starting from `x₀`. -/
@[expose] noncomputable def alg1IteratePMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (p : ℝ)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → PMF (EuclideanSpace 𝕜 (Fin n))
  | 0 => PMF.pure x₀
  | k + 1 =>
    (alg1IteratePMF A b p x₀ k).bind fun x_k ↦
      (weightedKaczmarzProb A b x_k p).map (kaczmarzStepStd A b x_k)

/-- Zero-step evaluation of `alg1IteratePMF`. -/
@[simp, grind =]
theorem alg1IteratePMF_zero [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (p : ℝ) (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    alg1IteratePMF A b p x₀ 0 = PMF.pure x₀ :=
  rfl

/-- Successor step of `alg1IteratePMF`. -/
@[simp, grind =]
theorem alg1IteratePMF_succ [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (p : ℝ) (x₀ : EuclideanSpace 𝕜 (Fin n))
    (k : ℕ) :
    alg1IteratePMF A b p x₀ (k + 1) =
      (alg1IteratePMF A b p x₀ k).bind fun x_k ↦
        (weightedKaczmarzProb A b x_k p).map (kaczmarzStepStd A b x_k) :=
  rfl

/-- Predicate stating that row `i_star` achieves the maximum residual magnitude
`‖r_k(j)‖ ≤ ‖r_k(i_star)‖` across all `j ∈ Fin m`. -/
@[expose] def IsMaxResidualIndex (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i_star : Fin m) : Prop :=
  ∀ j : Fin m, ‖residualEntry A b x_k j‖ ≤ ‖residualEntry A b x_k i_star‖

/-- Characterization of `IsMaxResidualIndex`. -/
theorem isMaxResidualIndex_iff (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i_star : Fin m) :
    IsMaxResidualIndex A b x_k i_star ↔
      ∀ j : Fin m, ‖residualEntry A b x_k j‖ ≤ ‖residualEntry A b x_k i_star‖ :=
  Iff.rfl

/-- Canonical greedy row selection `i_star = argmax_j |r_k(j)|` in Algorithm 2. -/
@[expose] noncomputable def greedyKaczmarzSelect [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : Fin m :=
  (Finset.exists_max_image Finset.univ
    (fun j : Fin m ↦ ‖residualEntry A b x_k j‖) Finset.univ_nonempty).choose

/-- `greedyKaczmarzSelect` maximizes the residual magnitude `‖r_k(j)‖` over `Fin m`. -/
theorem isMaxResidualIndex_greedyKaczmarzSelect [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    IsMaxResidualIndex A b x_k (greedyKaczmarzSelect A b x_k) := by
  intro j
  exact (Finset.exists_max_image Finset.univ
    (fun l : Fin m ↦ ‖residualEntry A b x_k l‖) Finset.univ_nonempty).choose_spec.2
    j (Finset.mem_univ j)

/-- Point-mass (probability-one) distribution representing the deterministic row selection of
Algorithm 2. -/
@[expose] noncomputable def greedyKaczmarzProb [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m) :=
  PMF.pure (greedyKaczmarzSelect A b x_k)

/-- Definitional formula for `greedyKaczmarzProb`. -/
theorem greedyKaczmarzProb_def [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    greedyKaczmarzProb A b x_k = PMF.pure (greedyKaczmarzSelect A b x_k) :=
  rfl

/-- Deterministic iterate sequence of Algorithm 2 starting from `x₀`. -/
@[expose] noncomputable def alg2Iterate [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → EuclideanSpace 𝕜 (Fin n)
  | 0 => x₀
  | k + 1 =>
    let x_k := alg2Iterate A b x₀ k
    kaczmarzStepStd A b x_k (greedyKaczmarzSelect A b x_k)

/-- Zero-step evaluation of `alg2Iterate`. -/
@[simp, grind =]
theorem alg2Iterate_zero [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    alg2Iterate A b x₀ 0 = x₀ :=
  rfl

/-- Successor step of `alg2Iterate`. -/
@[simp, grind =]
theorem alg2Iterate_succ [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    alg2Iterate A b x₀ (k + 1) =
      kaczmarzStepStd A b (alg2Iterate A b x₀ k)
        (greedyKaczmarzSelect A b (alg2Iterate A b x₀ k)) :=
  rfl

end AlgorithmsOneAndTwo

section MainProposition

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Appendix A inequality: for any row-selection distribution `μ` and any greedy maximizer
`i_star`, `𝔼_μ[|⟪a, d_k⟫|^2] ≤ |⟪a_{i_star}, d_k⟫|^2`. -/
theorem condExp_inner_sq_le_of_isMaxResidualIndex
    {A : Matrix (Fin m) (Fin n) 𝕜} {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : A.mulVec x.ofLp = b) (x_k : EuclideanSpace 𝕜 (Fin n)) {i_star : Fin m}
    (hmax : IsMaxResidualIndex A b x_k i_star) (μ : PMF (Fin m)) :
    pmfExpectation μ (fun i ↦ ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) ≤
      ‖⟪rowNormal A i_star, x_k - x⟫_𝕜‖ ^ 2 := by
  refine pmfExpectation_le_of_forall_le μ fun i ↦ ?_
  have hle : ‖residualEntry A b x_k i‖ ≤ ‖residualEntry A b x_k i_star‖ := hmax i
  rw [norm_residualEntry_eq_norm_inner_error hx x_k i,
    norm_residualEntry_eq_norm_inner_error hx x_k i_star] at hle
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle

/-- Conditional expectation identity: for any row-selection distribution `μ` and standardized `A`,
`𝔼_μ[‖x_{k+1} - x‖_2^2] = ‖x_k - x‖_2^2 - 𝔼_μ[|⟪a, x_k - x⟫|^2]`. -/
theorem condExp_next_error_sq_eq
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (μ : PMF (Fin m)) :
    pmfExpectation μ (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) =
      ‖x_k - x‖ ^ 2 - pmfExpectation μ (fun i ↦ ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) := by
  have hfun : (fun i : Fin m ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) =
      (fun i : Fin m ↦ ‖x_k - x‖ ^ 2 - ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) := by
    ext i
    exact norm_sq_kaczmarzStepStd_sub_eq hA hx x_k i
  rw [hfun, pmfExpectation_sub, pmfExpectation_const]

/-- For any standardized matrix `A`, solution `x` of `A x = b`, greedy row maximizer `i_star`, and
**arbitrary** row-selection probability distribution `μ`,
`𝔼_*[‖x_{k+1} - x‖_2^2] ≤ 𝔼_μ[‖x_{k+1} - x‖_2^2]`. -/
theorem greedy_next_error_sq_le_any_prob
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) {i_star : Fin m}
    (hmax : IsMaxResidualIndex A b x_k i_star) (μ : PMF (Fin m)) :
    pmfExpectation (PMF.pure i_star) (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation μ (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) := by
  classical
  rw [pmfExpectation_pure, norm_sq_kaczmarzStepStd_sub_eq hA hx x_k i_star,
    condExp_next_error_sq_eq hA hx x_k μ]
  exact sub_le_sub_left (condExp_inner_sq_le_of_isMaxResidualIndex hx x_k hmax μ) _

/-- **Main Proposition**: given `A x = b` with standardized `A`, the one-step conditional expected
squared error of Non-Randomized Greedy Kaczmarz (Algorithm 2) is at most that of Randomized
Weighted Kaczmarz (Algorithm 1):
`𝔼_{Alg2} ‖x_{k+1} - x‖_2^2 ≤ 𝔼_{Alg1} ‖x_{k+1} - x‖_2^2`. -/
theorem proposition_alg2_le_alg1 [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (p : ℝ) :
    pmfExpectation (greedyKaczmarzProb A b x_k)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation (weightedKaczmarzProb A b x_k p)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) :=
  greedy_next_error_sq_le_any_prob hA hx x_k
    (isMaxResidualIndex_greedyKaczmarzSelect A b x_k)
    (weightedKaczmarzProb A b x_k p)

/-- Direct deterministic form of the Proposition for the greedy iterate update. -/
theorem norm_sq_greedy_step_le_alg1 [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (p : ℝ) :
    ‖kaczmarzStepStd A b x_k (greedyKaczmarzSelect A b x_k) - x‖ ^ 2 ≤
      pmfExpectation (weightedKaczmarzProb A b x_k p)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) := by
  classical
  simpa [greedyKaczmarzProb] using proposition_alg2_le_alg1 hA hx x_k p

/-- Combining the Proposition with any one-step expected contraction factor `γ ≥ 0` for Algorithm 1
yields the one-step and `k`-step squared-error contraction bounds for Algorithm 2. -/
theorem alg2_contraction_of_alg1_contraction [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (p γ : ℝ) (hγ : 0 ≤ γ)
    (hstep : ∀ z : EuclideanSpace 𝕜 (Fin n),
      pmfExpectation (weightedKaczmarzProb A b z p)
        (fun i ↦ ‖kaczmarzStepStd A b z i - x‖ ^ 2) ≤ γ * ‖z - x‖ ^ 2)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    ‖alg2Iterate A b x₀ k - x‖ ^ 2 ≤ γ ^ k * ‖x₀ - x‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖alg2Iterate A b x₀ (k + 1) - x‖ ^ 2
        ≤ pmfExpectation (weightedKaczmarzProb A b (alg2Iterate A b x₀ k) p)
            (fun i ↦ ‖kaczmarzStepStd A b (alg2Iterate A b x₀ k) i - x‖ ^ 2) :=
          norm_sq_greedy_step_le_alg1 hA hx (alg2Iterate A b x₀ k) p
      _ ≤ γ * ‖alg2Iterate A b x₀ k - x‖ ^ 2 := hstep (alg2Iterate A b x₀ k)
      _ ≤ γ * (γ ^ k * ‖x₀ - x‖ ^ 2) := mul_le_mul_of_nonneg_left ih hγ
      _ = γ ^ (k + 1) * ‖x₀ - x‖ ^ 2 := by ring

/-- For a standardized matrix `A` with full column rank, consistent system `A x = b`, and any
exponent `p ≥ 0`, the one-step expected squared error of Algorithm 1
(`weightedKaczmarzProb A b x_k p`) is at most that of classical randomized Kaczmarz
(`uniformFinPMF (Fin m)`). -/
theorem weightedKaczmarz_next_error_sq_le_classicalRK [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) {p : ℝ} (hp : 0 ≤ p) :
    pmfExpectation (weightedKaczmarzProb A b x_k p)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation (uniformFinPMF (Fin m))
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) := by
  classical
  rw [condExp_next_error_sq_eq hA hx x_k, condExp_next_error_sq_eq hA hx x_k]
  apply sub_le_sub_left
  by_cases hxk : x_k = x
  · subst hxk
    simp [pmfExpectation_def]
  · have hprob : ∀ i : Fin m,
        (weightedKaczmarzProb A b x_k p i).toReal =
          ‖residualEntry A b x_k i‖ ^ p / ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p :=
      fun i ↦ weightedKaczmarzProb_apply_of_ne hrank hx hxk (Or.inl hp) i
    have hZ_pos : 0 < ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p := by
      have hres_ne : residualVec A b x_k ≠ 0 := by
        intro h0
        have hmul : A.mulVec x_k.ofLp = b := (sub_eq_zero.mp h0).symm
        exact hxk (unique_solution_of_isFullColumnRank hrank hmul hx)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hres_ne
      have hj₀_res : residualEntry A b x_k j₀ ≠ 0 := by
        simpa [residualEntry_eq_residualVec] using hj₀
      refine Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        ⟨j₀, Finset.mem_univ j₀, Real.rpow_pos_of_pos (norm_pos_iff.mpr hj₀_res) p⟩
    let f : Fin m → ℝ := fun i ↦ ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2
    let g : Fin m → ℝ := fun i ↦ ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ p
    have hmono : Monovary f g := by
      intro i j hij
      change g i < g j at hij
      have hle : ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ≤ ‖⟪rowNormal A j, x_k - x⟫_𝕜‖ := by
        by_contra hlt
        rw [not_le] at hlt
        have := Real.rpow_le_rpow (norm_nonneg _) hlt.le hp
        exact hij.not_ge this
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
    have hcheb := Monovary.sum_mul_sum_le_card_mul_sum hmono
    have hgres : ∀ i : Fin m, ‖residualEntry A b x_k i‖ ^ p = g i := fun i ↦ by
      dsimp only [g]
      rw [norm_residualEntry_eq_norm_inner_error hx x_k i]
    have hm_pos : (0 : ℝ) < m := by
      simpa [Fintype.card_fin] using (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := Fin m))
    have hZ_eq : ∑ j : Fin m, g j = ∑ j : Fin m, ‖residualEntry A b x_k j‖ ^ p :=
      Finset.sum_congr rfl fun j _ ↦ (hgres j).symm
    have hleft : pmfExpectation (uniformFinPMF (Fin m)) f = (∑ i : Fin m, f i) / (m : ℝ) := by
      simpa [Fintype.card_fin] using pmfExpectation_uniformFinPMF f
    have hright : pmfExpectation (weightedKaczmarzProb A b x_k p) f =
        (∑ i : Fin m, g i * f i) / ∑ j : Fin m, g j := by
      simp only [pmfExpectation_def, hprob, hgres, hZ_eq, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hleft, hright, div_le_div_iff₀ hm_pos (hZ_eq ▸ hZ_pos)]
    simpa [Fintype.card_fin, mul_comm] using hcheb

/-- Counterexample showing that `weightedKaczmarz_next_error_sq_le_classicalRK` fails for negative
exponents (`p = -1`): on the standardized full-rank system `A = I_2`, `b = 0`, `x = 0`,
`x_k = (2, 1)`, Algorithm 1 with `p = -1` yields expected squared error strictly larger than
classical randomized Kaczmarz (`3 > 5/2`). -/
theorem counterexample_weightedKaczmarz_neg_exp :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := 0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    IsStandardized A ∧
      IsFullColumnRank A ∧
      A.mulVec x.ofLp = b ∧
      pmfExpectation (uniformFinPMF (Fin 2))
          (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) <
        pmfExpectation (weightedKaczmarzProb A b x_k (-1))
          (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hstd : IsStandardized A := by
    intro i
    fin_cases i
    · have h0 : rowNormal A ⟨0, by decide⟩ = EuclideanSpace.single 0 1 := by
        ext j; fin_cases j <;> simp [A]
      rw [h0]; simp
    · have h1 : rowNormal A ⟨1, by decide⟩ = EuclideanSpace.single 1 1 := by
        ext j; fin_cases j <;> simp [A]
      rw [h1]; simp
  have hrank : IsFullColumnRank A := by
    rw [isFullColumnRank_iff]
    exact Matrix.rank_one
  have hx : A.mulVec x.ofLp = b := by simp [A, x, b]
  have hne : x_k ≠ x := by
    intro h0
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [x_k, x] at h00
  have hres0 : residualEntry A b x_k 0 = -2 := by
    simp [residualVec_def, A, b, x_k]
  have hres1 : residualEntry A b x_k 1 = -1 := by
    simp [residualVec_def, A, b, x_k]
  have hnz : ∀ j : Fin 2, residualEntry A b x_k j ≠ 0 := by
    intro j
    fin_cases j
    · change residualEntry A b x_k 0 ≠ 0; rw [hres0]; norm_num
    · change residualEntry A b x_k 1 ≠ 0; rw [hres1]; norm_num
  have hinner0 : ‖⟪rowNormal A 0, x_k - x⟫_ℝ‖ ^ 2 = 4 := by
    rw [← norm_residualEntry_eq_norm_inner_error hx x_k 0, hres0]
    norm_num
  have hinner1 : ‖⟪rowNormal A 1, x_k - x⟫_ℝ‖ ^ 2 = 1 := by
    rw [← norm_residualEntry_eq_norm_inner_error hx x_k 1, hres1]
    norm_num
  have hxk_norm : ‖x_k - x‖ ^ 2 = 5 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [x_k]
  have hstep0 : ‖kaczmarzStepStd A b x_k 0 - x‖ ^ 2 = 1 := by
    rw [norm_sq_kaczmarzStepStd_sub_eq hstd hx x_k 0, hxk_norm, hinner0]
    norm_num
  have hstep1 : ‖kaczmarzStepStd A b x_k 1 - x‖ ^ 2 = 4 := by
    rw [norm_sq_kaczmarzStepStd_sub_eq hstd hx x_k 1, hxk_norm, hinner1]
    norm_num
  have hprob0 : (weightedKaczmarzProb A b x_k (-1) 0).toReal = 1 / 3 := by
    rw [weightedKaczmarzProb_apply_of_ne hrank hx hne (Or.inr hnz) 0, Fin.sum_univ_two,
      hres0, hres1]
    norm_num
  have hprob1 : (weightedKaczmarzProb A b x_k (-1) 1).toReal = 2 / 3 := by
    rw [weightedKaczmarzProb_apply_of_ne hrank hx hne (Or.inr hnz) 1, Fin.sum_univ_two,
      hres0, hres1]
    norm_num
  refine ⟨hstd, hrank, hx, ?_⟩
  rw [pmfExpectation_uniformFinPMF, pmfExpectation_def, Fin.sum_univ_two, Fin.sum_univ_two,
    hstep0, hstep1, hprob0, hprob1]
  norm_num

/-- Unconditional one-step dominance of Algorithm 2 over classical randomized Kaczmarz for any
standardized system `A x = b`. -/
theorem alg2_next_error_sq_le_classicalRK [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    pmfExpectation (greedyKaczmarzProb A b x_k)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation (uniformFinPMF (Fin m))
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) :=
  greedy_next_error_sq_le_any_prob hA hx x_k
    (isMaxResidualIndex_greedyKaczmarzSelect A b x_k)
    (uniformFinPMF (Fin m))

end MainProposition

end Papers.arxiv_2105_14583
