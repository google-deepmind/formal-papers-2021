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

public import Papers.arxiv_2105_14583.Algorithms
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Partially Weighted Randomized Kaczmarz, Residual Bounds, and Convergence

This module formalizes Section 3 and concrete non-vacuity and sharpness
witnesses for Jürgen Groß,
*A Note On The Randomized Kaczmarz Method With A Partially Weighted Selection Step*
(`arXiv:2105.14583`):

1. **Algorithm 3: Partially Weighted Selection Step (`partiallyWeightedStepAux`,
   `partiallyWeightedStepPMF`, `partiallyWeightedSelectPMF`, `alg3IteratePMF`)**: models the
   without-replacement candidate-competitor residual comparison scheme on `U = {1, ..., m}`,
   tracking both the selected row index `i` and the random number `c` of residual evaluations.
2. **Residual-evaluation count bounds (`partiallyWeightedStepPMF_evalCount_bounds`,
   `counterexample_partiallyWeighted_evalCount_one`)**: proves that for `m ≥ 2`, every realization
   in the support of Algorithm 3's selection step evaluates at least `2` and at most `m` residuals
   (`2 ≤ c ∧ c ≤ m`), and provides a `1 × 1` counterexample showing `c = 1` when `m = n = 1`.
3. **Two-residuals variant & classical RK reduction (`twoResidualsSelectPMF`,
   `classicalRKSelectPMF`, `classicalRKSelectPMF_apply_eq_strohmer_vershynin`)**: formalizes the
   two-residual comparison variant and verifies that skipping steps 2.2–2.3 recovers classical
   randomized Kaczmarz (`1 / m = ‖a_i‖_2^2 / ‖A‖_F^2`) for standardized matrices.
4. **Zero probability of consecutive row repetition across Algorithms 1, 2, and 3
   (`alg1_no_repeat_row_of_ne_sol`, `alg2_no_repeat_row_of_ne_sol`,
   `alg3_no_repeat_row_of_ne_sol`, `counterexample_alg1_repeat_row_at_zero`)**: proves Remark
   (Section 3) that once row `i` is selected at step `k`, `r_{k+1}(i) = 0`, so as long as
   `x_{k+1} ≠ x` (`rank A = n`), row `i` cannot be selected at step `k + 1` by Algorithm 1
   (`p > 0`), Algorithm 2, or Algorithm 3, with a `2 × 2` sharpness counterexample at `p = 0`.
5. **Trajectory support, one-step error dominance, and exponential convergence
   (`subset_support_partiallyWeightedSelectPMF`,
   `mem_support_alg3IteratePMF_imp_classicalRKIteratePMF`,
   `mem_support_alg3IteratePMF_iff_exists_trajectory`,
   `score_le_of_mem_support_partiallyWeightedStepAux`,
   `partiallyWeighted_next_error_sq_le_classicalRK`,
   `twoResiduals_next_error_sq_le_classicalRK`,
   `alg3_expected_sq_error_le_pow`, `alg3_tendsto_expected_sq_error_zero`,
   `alg3_tendsto_prob_error_ge_zero`, `counterexample_constant_row_seq_not_convergent`)**:
   formalizes the finite-step support inclusion in classical randomized Kaczmarz, witnesses why
   deterministic sequence inclusion alone is insufficient for convergence, and proves rigorous
   one-step expected squared-error dominance over classical randomized Kaczmarz together with
   geometric `L²` contraction (`γ^k`) and convergence in mean-square and in probability.
6. **Row standardization & concrete non-vacuity witnesses (`standardizeRows`,
   `isStandardized_standardizeRows`, `witnessComplexMatrix`, `witnessComplex_joint_sanity`)**:
   constructs the row-standardization operator from Section 4.1 and verifies all hypotheses jointly
   on a non-degenerate `2 × 2` complex linear system.

## Main declarations

- `uniformFinsetPMF`, `partiallyWeightedStepAux`, `partiallyWeightedStepPMF`,
  `partiallyWeightedSelectPMF`, `alg3IteratePMF`, `classicalRKIteratePMF`.
- `partiallyWeightedStepPMF_evalCount_bounds`, `counterexample_partiallyWeighted_evalCount_one`,
  `twoResidualsSelectPMF`, `classicalRKSelectPMF`,
  `classicalRKSelectPMF_apply_eq_strohmer_vershynin`.
- `alg1_no_repeat_row_of_ne_sol`, `alg2_no_repeat_row_of_ne_sol`,
  `alg3_no_repeat_row_of_ne_sol`, `counterexample_alg1_repeat_row_at_zero`.
- `subset_support_partiallyWeightedSelectPMF`,
  `mem_support_alg3IteratePMF_imp_classicalRKIteratePMF`,
  `mem_support_alg3IteratePMF_iff_exists_trajectory`.
- `score_le_of_mem_support_partiallyWeightedStepAux`,
  `partiallyWeighted_next_error_sq_le_classicalRK`,
  `alg2_next_error_sq_le_partiallyWeighted`,
  `twoResiduals_next_error_sq_le_classicalRK`,
  `exists_classicalRK_contraction_factor`,
  `exists_partiallyWeighted_contraction_factor`,
  `alg3_expected_sq_error_le_pow`, `alg3_tendsto_expected_sq_error_zero`,
  `alg3_tendsto_prob_error_ge_zero`, `counterexample_constant_row_seq_not_convergent`.
- `standardizeRows`, `isStandardized_standardizeRows`, `witnessComplexMatrix`,
  `witnessComplex_joint_sanity`, `witnessComplex_alg3_convergence_sanity`.

## Source correspondence

- `Kaczmarz.tex` (`arXiv:2105.14583`):
  - Section 3, Algorithm 3: `partiallyWeightedStepAux`,
    `partiallyWeightedStepPMF`, `partiallyWeightedSelectPMF`, `alg3IteratePMF`.
  - Section 3, residual evaluation bounds `2 ≤ #residuals ≤ m`:
    `partiallyWeightedStepPMF_evalCount_bounds`, `counterexample_partiallyWeighted_evalCount_one`.
  - Section 3, two-residuals variant & classical RK reduction:
    `twoResidualsSelectPMF`, `classicalRKSelectPMF`,
    `classicalRKSelectPMF_apply_eq_strohmer_vershynin`.
  - Section 3, Remark on consecutive row non-repetition:
    `alg1_no_repeat_row_of_ne_sol`, `alg2_no_repeat_row_of_ne_sol`,
    `alg3_no_repeat_row_of_ne_sol`, `counterexample_alg1_repeat_row_at_zero`.
  - Section 3, trajectory support, error dominance, and convergence:
    `subset_support_partiallyWeightedSelectPMF`,
    `mem_support_alg3IteratePMF_imp_classicalRKIteratePMF`,
    `mem_support_alg3IteratePMF_iff_exists_trajectory`,
    `partiallyWeighted_next_error_sq_le_classicalRK`,
    `twoResiduals_next_error_sq_le_classicalRK`,
    `alg3_expected_sq_error_le_pow`, `alg3_tendsto_expected_sq_error_zero`,
    `alg3_tendsto_prob_error_ge_zero`, `counterexample_constant_row_seq_not_convergent`.
  - Section 4, row standardization and concrete full-rank standardized
    witnesses: `standardizeRows`, `isStandardized_standardizeRows`, `witnessComplexMatrix`,
    `witnessComplex_joint_sanity`, `witnessComplex_alg3_convergence_sanity`.

## Formalization Notes

- Section 3: the claim that Algorithm 3 requires at least `2` residuals per
  iteration fails at the boundary `m = n = 1` (`c = 1`, witnessed by
  `counterexample_partiallyWeighted_evalCount_one`), so `partiallyWeightedStepPMF_evalCount_bounds`
  explicitly assumes `2 ≤ m`.
- Section 3, Remark: consecutive row non-repetition for Algorithm 1 requires
  `0 < p` (failing at `p = 0` where all weights equal `1`, witnessed by
  `counterexample_alg1_repeat_row_at_zero`).
- Section 3, convergence following Algorithm 3: the source paper's deterministic sequence-inclusion
  argument does not suffice on its own because classical randomized Kaczmarz does not converge on
  every individual row sequence (`counterexample_constant_row_seq_not_convergent`). Rigorous
  convergence is proved instead via one-step error dominance over classical randomized Kaczmarz
  (`partiallyWeighted_next_error_sq_le_classicalRK`) and geometric `L²` contraction
  (`alg3_expected_sq_error_le_pow`).
-/

public section

namespace Papers.arxiv_2105_14583

open scoped InnerProductSpace ENNReal

section UniformFinset

/-- Uniform probability mass function on a nonempty finite set `s : Finset α`. -/
@[expose] noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
          (ENNReal.natCast_ne_top _)])
    (fun a ha ↦ by simp [ha])

/-- Support characterization for `uniformFinsetPMF`. -/
theorem mem_support_uniformFinsetPMF_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [uniformFinsetPMF, PMF.mem_support_ofFinset_iff]
  constructor
  · exact fun h ↦ h.1
  · intro ha
    refine ⟨ha, ?_⟩
    simp [ha, ENNReal.natCast_ne_top s.card]

/-- Vanishing characterization for `uniformFinsetPMF`. -/
@[simp]
theorem uniformFinsetPMF_apply_eq_zero_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = 0 ↔ a ∉ s := by
  rw [PMF.apply_eq_zero_iff, mem_support_uniformFinsetPMF_iff]

/-- Evaluation of `uniformFinsetPMF` on elements of `s`. -/
theorem uniformFinsetPMF_apply_of_mem {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    uniformFinsetPMF s hs a = ((s.card : ℝ≥0∞))⁻¹ := by
  simp [uniformFinsetPMF, ha]

end UniformFinset

section PartiallyWeightedAlgorithm

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Recursive candidate-competitor selection step (Steps 2.1–2.3 of Algorithm 3)
given residual magnitudes `s : Fin m → ℝ`, remaining candidate pool `U : Finset (Fin m)`, and
current candidate `i₁ : Fin m`. Returns the joint distribution `(selectedIndex, residualEvals)`. -/
@[expose]
noncomputable def partiallyWeightedStepAux (s : Fin m → ℝ) (U : Finset (Fin m)) (i₁ : Fin m) :
    PMF (Fin m × ℕ) :=
  let U' := U.erase i₁
  if hU' : U'.Nonempty then
    (uniformFinsetPMF U' hU').bind fun i₂ ↦
      if hi₂ : i₂ ∈ U' then
        if s i₁ > s i₂ then
          PMF.pure (i₁, 2)
        else
          (partiallyWeightedStepAux s U' i₂).map fun p ↦ (p.1, p.2 + 1)
      else
        PMF.pure (i₁, 2)
  else
    PMF.pure (i₁, 1)
termination_by (U.erase i₁).card
decreasing_by
  exact Finset.card_erase_lt_of_mem hi₂

/-- Joint distribution `(selectedRow, residualEvalCount)` of Step 2 in Algorithm 3
starting from `U = Finset.univ`. -/
@[expose] noncomputable def partiallyWeightedStepPMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m × ℕ) :=
  let s : Fin m → ℝ := fun j ↦ ‖residualEntry A b x_k j‖
  (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
    partiallyWeightedStepAux s Finset.univ i₁

/-- Definitional formula for `partiallyWeightedStepPMF`. -/
theorem partiallyWeightedStepPMF_def [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    partiallyWeightedStepPMF A b x_k =
      (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
        partiallyWeightedStepAux (fun j ↦ ‖residualEntry A b x_k j‖) Finset.univ i₁ :=
  rfl

/-- Marginal row-selection distribution of Step 2 in Algorithm 3. -/
@[expose] noncomputable def partiallyWeightedSelectPMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m) :=
  (partiallyWeightedStepPMF A b x_k).map Prod.fst

/-- Definitional formula for `partiallyWeightedSelectPMF`. -/
theorem partiallyWeightedSelectPMF_def [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    partiallyWeightedSelectPMF A b x_k = (partiallyWeightedStepPMF A b x_k).map Prod.fst :=
  rfl

/-- Multi-step `PMF` evolution of Algorithm 3 starting from `x₀`. -/
@[expose] noncomputable def alg3IteratePMF [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → PMF (EuclideanSpace 𝕜 (Fin n))
  | 0 => PMF.pure x₀
  | k + 1 =>
    (alg3IteratePMF A b x₀ k).bind fun x_k ↦
      (partiallyWeightedSelectPMF A b x_k).map (kaczmarzStepStd A b x_k)

/-- Zero-step evaluation of `alg3IteratePMF`. -/
@[simp, grind =]
theorem alg3IteratePMF_zero [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    alg3IteratePMF A b x₀ 0 = PMF.pure x₀ :=
  rfl

/-- Successor step of `alg3IteratePMF`. -/
@[simp, grind =]
theorem alg3IteratePMF_succ [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    alg3IteratePMF A b x₀ (k + 1) =
      (alg3IteratePMF A b x₀ k).bind fun x_k ↦
        (partiallyWeightedSelectPMF A b x_k).map (kaczmarzStepStd A b x_k) :=
  rfl

/-- Classical randomized Kaczmarz row selection (skipping Steps 2.2 and 2.3 in Algorithm 3):
uniform distribution on `{1, ..., m}`. -/
@[expose] noncomputable def classicalRKSelectPMF (m : ℕ) [NeZero m] : PMF (Fin m) :=
  uniformFinPMF (Fin m)

/-- Definitional formula for `classicalRKSelectPMF`. -/
theorem classicalRKSelectPMF_def (m : ℕ) [NeZero m] :
    classicalRKSelectPMF m = uniformFinPMF (Fin m) :=
  rfl

/-- Multi-step `PMF` evolution of classical randomized Kaczmarz for standardized `A`. -/
@[expose] noncomputable def classicalRKIteratePMF [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) : ℕ → PMF (EuclideanSpace 𝕜 (Fin n))
  | 0 => PMF.pure x₀
  | k + 1 =>
    (classicalRKIteratePMF A b x₀ k).bind fun x_k ↦
      (classicalRKSelectPMF m).map (kaczmarzStepStd A b x_k)

/-- Zero-step evaluation of `classicalRKIteratePMF`. -/
@[simp, grind =]
theorem classicalRKIteratePMF_zero [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    classicalRKIteratePMF A b x₀ 0 = PMF.pure x₀ :=
  rfl

/-- Successor step of `classicalRKIteratePMF`. -/
@[simp, grind =]
theorem classicalRKIteratePMF_succ [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    classicalRKIteratePMF A b x₀ (k + 1) =
      (classicalRKIteratePMF A b x₀ k).bind fun x_k ↦
        (classicalRKSelectPMF m).map (kaczmarzStepStd A b x_k) :=
  rfl

private lemma mem_support_partiallyWeightedStepAux_cases
    {s : Fin m → ℝ} {U : Finset (Fin m)} {i₁ i : Fin m} {c : ℕ}
    (hmem : (i, c) ∈ (partiallyWeightedStepAux s U i₁).support) :
    ((U.erase i₁ = ∅) ∧ i = i₁ ∧ c = 1) ∨
      (∃ i₂ ∈ U.erase i₁,
        (s i₁ > s i₂ ∧ i = i₁ ∧ c = 2) ∨
        (¬ s i₁ > s i₂ ∧ ∃ c', c = c' + 1 ∧
          (i, c') ∈ (partiallyWeightedStepAux s (U.erase i₁) i₂).support)) := by
  unfold partiallyWeightedStepAux at hmem
  dsimp only at hmem
  split_ifs at hmem with hU'
  · rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨i₂, hi₂_supp, hmem₂⟩ := hmem
    have hi₂ : i₂ ∈ U.erase i₁ := (mem_support_uniformFinsetPMF_iff _ hU' i₂).mp hi₂_supp
    rw [dite_eq_left_of_eq_true (eq_true hi₂)] at hmem₂
    split_ifs at hmem₂ with hgt
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem₂
      exact Or.inr ⟨i₂, hi₂, Or.inl ⟨hgt, hmem₂⟩⟩
    · rw [PMF.mem_support_map_iff] at hmem₂
      obtain ⟨⟨i', c'⟩, hmem', hp_eq⟩ := hmem₂
      rw [Prod.mk.injEq] at hp_eq
      rcases hp_eq with ⟨rfl, rfl⟩
      exact Or.inr ⟨i₂, hi₂, Or.inr ⟨hgt, c', rfl, hmem'⟩⟩
  · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hU', hmem⟩

/-- Structural bounds on the residual evaluation count `c` in `partiallyWeightedStepAux`:
`1 ≤ c ≤ (U.erase i₁).card + 1`, and `2 ≤ c` whenever `(U.erase i₁).Nonempty`. -/
theorem partiallyWeightedStepAux_count_bounds (s : Fin m → ℝ) :
    ∀ (k : ℕ) (U : Finset (Fin m)) (i₁ : Fin m),
      (U.erase i₁).card = k →
      ∀ (i : Fin m) (c : ℕ),
        (i, c) ∈ (partiallyWeightedStepAux s U i₁).support →
        1 ≤ c ∧ c ≤ (U.erase i₁).card + 1 ∧ ((U.erase i₁).Nonempty → 2 ≤ c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U i₁ hk i c hmem
    rcases mem_support_partiallyWeightedStepAux_cases hmem with
      ⟨hempty, _, rfl⟩ | ⟨i₂, hi₂, ⟨_, _, rfl⟩ | ⟨_, c', rfl, hmem'⟩⟩
    · exact ⟨le_rfl, by omega, fun hne ↦ absurd hne (Finset.not_nonempty_iff_eq_empty.mpr hempty)⟩
    · have hpos : 0 < (U.erase i₁).card := Finset.card_pos.mpr ⟨i₂, hi₂⟩
      exact ⟨by omega, by omega, fun _ ↦ le_rfl⟩
    · have hlt : ((U.erase i₁).erase i₂).card < k := hk ▸ Finset.card_erase_lt_of_mem hi₂
      obtain ⟨hc₁, hc₂, _⟩ := ih _ hlt (U.erase i₁) i₂ rfl i c' hmem'
      have herase_card : ((U.erase i₁).erase i₂).card + 1 = (U.erase i₁).card :=
        Finset.card_erase_add_one hi₂
      exact ⟨by omega, by omega, fun _ ↦ by omega⟩

/-- Section 3 residual evaluation count bounds for Algorithm 3: when `2 ≤ m`, every realization
`(i, c)` of Step 2 evaluates at least `2` and at most `m` residuals (`2 ≤ c ∧ c ≤ m`). -/
theorem partiallyWeightedStepPMF_evalCount_bounds [Nonempty (Fin m)] (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) {i : Fin m} {c : ℕ}
    (hmem : (i, c) ∈ (partiallyWeightedStepPMF A b x_k).support) :
    2 ≤ c ∧ c ≤ m := by
  rw [partiallyWeightedStepPMF, PMF.mem_support_bind_iff] at hmem
  obtain ⟨i₁, _, hmem₁⟩ := hmem
  obtain ⟨_, hle, hge2⟩ :=
    partiallyWeightedStepAux_count_bounds (fun j ↦ ‖residualEntry A b x_k j‖)
      (Finset.univ.erase i₁).card Finset.univ i₁ rfl i c hmem₁
  have hcard : (Finset.univ.erase i₁).card = m - 1 := by simp
  have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨hge2 hne, by omega⟩

/-- Counterexample showing `2 ≤ m` is sharp in `partiallyWeightedStepPMF_evalCount_bounds`: at
the standing boundary `m = n = 1` (`A = I_1`, `b = 0`, `x_k = (1)`), Algorithm 3 evaluates only
`1` residual (`(0, 1)` lies in the support). -/
theorem counterexample_partiallyWeighted_evalCount_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let x_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    IsStandardized A ∧
      IsFullColumnRank A ∧
      (0, 1) ∈ (partiallyWeightedStepPMF A b x_k).support := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := 0
  let x_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hstd : IsStandardized A := by
    intro i
    fin_cases i
    have h0 : rowNormal A 0 = EuclideanSpace.single 0 1 := by
      ext j; fin_cases j; simp [A]
    change ‖rowNormal A 0‖ = 1
    rw [h0]; simp
  have hrank : IsFullColumnRank A := by
    rw [isFullColumnRank_iff]
    exact Matrix.rank_one
  refine ⟨hstd, hrank, ?_⟩
  rw [partiallyWeightedStepPMF, PMF.mem_support_bind_iff]
  refine ⟨0, (mem_support_uniformFinsetPMF_iff _ _ _).mpr (Finset.mem_univ 0), ?_⟩
  unfold partiallyWeightedStepAux
  simp

/-- Two-residuals variant from Section 3: samples two distinct rows `i₁ ≠ i₂` uniformly without
replacement and selects the one with larger residual magnitude. -/
@[expose] noncomputable def twoResidualsSelectPMF (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) : PMF (Fin m) :=
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩⟩
  (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
    have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by simp; omega)
    (uniformFinsetPMF (Finset.univ.erase i₁) hne).map fun i₂ ↦
      if ‖residualEntry A b x_k i₁‖ > ‖residualEntry A b x_k i₂‖ then i₁ else i₂

/-- Definitional formula for `twoResidualsSelectPMF`. -/
theorem twoResidualsSelectPMF_def (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    let _ : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩⟩
    twoResidualsSelectPMF hm A b x_k =
      (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind fun i₁ ↦
        have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by simp; omega)
        (uniformFinsetPMF (Finset.univ.erase i₁) hne).map fun i₂ ↦
          if ‖residualEntry A b x_k i₁‖ > ‖residualEntry A b x_k i₂‖ then i₁ else i₂ :=
  rfl

/-- Every index selected by `twoResidualsSelectPMF` belongs to `(classicalRKSelectPMF m).support`.
-/
theorem subset_support_twoResidualsSelectPMF (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    have _ : NeZero m := ⟨by omega⟩
    (twoResidualsSelectPMF hm A b x_k).support ⊆ (classicalRKSelectPMF m).support := by
  intro _ a _
  rw [classicalRKSelectPMF, PMF.mem_support_iff, uniformFinPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Section 3 reduction: for a standardized matrix `A`, skipping Steps 2.2 and 2.3 yields the
classical Strohmer–Vershynin randomized Kaczmarz selection probability
`1 / m = ‖a_i‖_2^2 / ‖A‖_F^2`. -/
theorem classicalRKSelectPMF_apply_eq_strohmer_vershynin [NeZero m]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (i : Fin m) :
    (classicalRKSelectPMF m i).toReal = classicalRKProb A i := by
  rw [classicalRKSelectPMF, uniformFinPMF_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, classicalRKProb_eq_inv_of_isStandardized hA i, one_div]

end PartiallyWeightedAlgorithm

section NoRepeatRowRemark

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

private lemma exists_pos_residual_of_ne_sol
    {A : Matrix (Fin m) (Fin n) 𝕜} (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    {z : EuclideanSpace 𝕜 (Fin n)} (hne : z ≠ x) :
    ∃ j : Fin m, 0 < ‖residualEntry A b z j‖ := by
  have hres_ne : residualVec A b z ≠ 0 := by
    intro h0
    have hmul : A.mulVec z.ofLp = b := (sub_eq_zero.mp h0).symm
    exact hne (unique_solution_of_isFullColumnRank hrank hmul hx)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hres_ne
  refine ⟨j, norm_pos_iff.mpr ?_⟩
  simpa [residualEntry_eq_residualVec] using hj

/-- Remark (Section 3) for Algorithm 1: if row `i` is selected at step `k` (`x_{k+1} ≠ x`,
`rank A = n`, `0 < p`), then `r_{k+1}(i) = 0` and row `i` has probability `0` of being selected
at iteration `k + 1`. -/
theorem alg1_no_repeat_row_of_ne_sol [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m)
    (hne : kaczmarzStepStd A b x_k i ≠ x) {p : ℝ} (hp : 0 < p) :
    weightedKaczmarzProb A b (kaczmarzStepStd A b x_k i) p i = 0 := by
  let x_next := kaczmarzStepStd A b x_k i
  have htoReal : (weightedKaczmarzProb A b x_next p i).toReal = 0 := by
    rw [weightedKaczmarzProb_apply_of_ne hrank hx hne (Or.inl hp.le) i,
      residualEntry_kaczmarzStepStd_self_eq_zero hA b x_k i, norm_zero, Real.zero_rpow hp.ne',
      zero_div]
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
    ((weightedKaczmarzProb A b x_next p).apply_ne_top i)

/-- Sharpness counterexample showing `0 < p` is necessary for `alg1_no_repeat_row_of_ne_sol`:
for `A = I_2`, `b = 0`, `x = 0`, `x_k = (1, 1)` and `p = 0`, stepping along row `0` yields
`x_{k+1} = (0, 1) ≠ x`, yet Algorithm 1 at `p = 0` assigns positive probability `1 / 2 ≠ 0` to
selecting row `0` again. -/
theorem counterexample_alg1_repeat_row_at_zero :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := 0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsStandardized A ∧
      IsFullColumnRank A ∧
      A.mulVec x.ofLp = b ∧
      kaczmarzStepStd A b x_k 0 ≠ x ∧
      weightedKaczmarzProb A b (kaczmarzStepStd A b x_k 0) 0 0 = (2 : ℝ≥0∞)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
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
  have hstep : kaczmarzStepStd A b x_k 0 = WithLp.toLp 2 ![0, 1] := by
    ext j
    fin_cases j
    · simp [kaczmarzStepStd_def, residualVec_def, A, b, x_k]
    · simp [kaczmarzStepStd_def, residualVec_def, A, b, x_k]
  have hne : kaczmarzStepStd A b x_k 0 ≠ x := by
    intro h0
    have h01 := congr_fun (congr_arg WithLp.ofLp h0) 1
    rw [hstep] at h01
    simp [x] at h01
  have htoReal : (weightedKaczmarzProb A b (kaczmarzStepStd A b x_k 0) 0 0).toReal = 1 / 2 := by
    rw [weightedKaczmarzProb_apply_of_ne hrank hx hne (Or.inl le_rfl) 0, Fin.sum_univ_two]
    norm_num
  refine ⟨hstd, hrank, hx, hne, ?_⟩
  have hne_top := (weightedKaczmarzProb A b (kaczmarzStepStd A b x_k 0) 0).apply_ne_top 0
  have hofReal : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_toReal hne_top, htoReal, hofReal]

/-- Remark (Section 3) for Algorithm 2: if row `i` is selected at step `k` (`x_{k+1} ≠ x`,
`rank A = n`), then Algorithm 2 never selects row `i` at iteration `k + 1`. -/
theorem alg2_no_repeat_row_of_ne_sol [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m)
    (hne : kaczmarzStepStd A b x_k i ≠ x) :
    greedyKaczmarzSelect A b (kaczmarzStepStd A b x_k i) ≠ i ∧
      greedyKaczmarzProb A b (kaczmarzStepStd A b x_k i) i = 0 := by
  let x_next := kaczmarzStepStd A b x_k i
  obtain ⟨j, hj_pos⟩ := exists_pos_residual_of_ne_sol hrank hx hne
  have hmax := isMaxResidualIndex_greedyKaczmarzSelect A b x_next j
  have hne_idx : greedyKaczmarzSelect A b x_next ≠ i := by
    intro heq
    rw [heq, residualEntry_kaczmarzStepStd_self_eq_zero hA b x_k i, norm_zero] at hmax
    linarith
  refine ⟨hne_idx, ?_⟩
  simp only [greedyKaczmarzProb_def, PMF.pure_apply, ite_eq_right_iff]
  intro h
  exact (hne_idx h.symm).elim

private lemma not_mem_support_partiallyWeightedStepAux_of_score_zero
    {s : Fin m → ℝ} (hs_nn : ∀ j, 0 ≤ s j) {i₀ : Fin m} (hi₀ : s i₀ = 0) :
    ∀ (k : ℕ) (U : Finset (Fin m)) (i₁ : Fin m),
      (U.erase i₁).card = k → i₁ ∈ U → (∃ j₀ ∈ U, 0 < s j₀) →
      ∀ c : ℕ, (i₀, c) ∉ (partiallyWeightedStepAux s U i₁).support := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U i₁ hk hi₁U ⟨j₀, hj₀U, hj₀_pos⟩ c hmem
    rcases mem_support_partiallyWeightedStepAux_cases hmem with
      ⟨hempty, hi_eq, _⟩ | ⟨i₂, hi₂, ⟨hgt, hi_eq, _⟩ | ⟨hnot, c', _, hmem'⟩⟩
    · subst hi_eq
      by_cases hj₀_eq : j₀ = i₀
      · subst hj₀_eq; linarith
      · exact Finset.notMem_empty j₀ (hempty ▸ Finset.mem_erase.mpr ⟨hj₀_eq, hj₀U⟩)
    · subst hi_eq
      have := hs_nn i₂
      linarith
    · have hlt : ((U.erase i₁).erase i₂).card < k := hk ▸ Finset.card_erase_lt_of_mem hi₂
      have hex' : ∃ j₁ ∈ U.erase i₁, 0 < s j₁ := by
        by_cases hj₀_eq : j₀ = i₁
        · subst hj₀_eq
          exact ⟨i₂, hi₂, by linarith⟩
        · exact ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_eq, hj₀U⟩, hj₀_pos⟩
      exact ih _ hlt (U.erase i₁) i₂ rfl hi₂ hex' c' hmem'

/-- Remark (Section 3) for Algorithm 3: if row `i` is selected at step `k` (`x_{k+1} ≠ x`,
`rank A = n`), then Algorithm 3 assigns probability `0` to selecting row `i` at iteration `k + 1`.
-/
theorem alg3_no_repeat_row_of_ne_sol [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) (i : Fin m)
    (hne : kaczmarzStepStd A b x_k i ≠ x) :
    partiallyWeightedSelectPMF A b (kaczmarzStepStd A b x_k i) i = 0 := by
  let x_next := kaczmarzStepStd A b x_k i
  let s : Fin m → ℝ := fun j ↦ ‖residualEntry A b x_next j‖
  have hs_zero : s i = 0 := by
    dsimp only [s]
    rw [residualEntry_kaczmarzStepStd_self_eq_zero hA b x_k i, norm_zero]
  obtain ⟨j₀, hj₀_pos⟩ := exists_pos_residual_of_ne_sol hrank hx hne
  rw [PMF.apply_eq_zero_iff, partiallyWeightedSelectPMF, PMF.mem_support_map_iff]
  rintro ⟨⟨i', c⟩, hmem, rfl⟩
  rw [partiallyWeightedStepPMF, PMF.mem_support_bind_iff] at hmem
  obtain ⟨i₁, _, hmem₁⟩ := hmem
  exact not_mem_support_partiallyWeightedStepAux_of_score_zero
    (fun _ ↦ norm_nonneg _) hs_zero (Finset.univ.erase i₁).card Finset.univ i₁ rfl
    (Finset.mem_univ i₁) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩ c hmem₁

end NoRepeatRowRemark

section TrajectoryConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Every row selectable with positive probability by Algorithm 3 (`partiallyWeightedSelectPMF`)
belongs to the support of classical randomized Kaczmarz (`classicalRKSelectPMF m`). -/
theorem subset_support_partiallyWeightedSelectPMF [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    (partiallyWeightedSelectPMF A b x_k).support ⊆ (classicalRKSelectPMF m).support := by
  intro i _
  rw [classicalRKSelectPMF, PMF.mem_support_iff, uniformFinPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Section 3 support inclusion: every `k`-step iterate reachable with positive probability under
Algorithm 3 (`alg3IteratePMF`) is also reachable with positive probability under classical
randomized Kaczmarz (`classicalRKIteratePMF`), because the full row set `{1, ..., m}` is available
at each iteration of classical randomized Kaczmarz. -/
theorem mem_support_alg3IteratePMF_imp_classicalRKIteratePMF [NeZero m]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) {z : EuclideanSpace 𝕜 (Fin n)}
    (hz : z ∈ (alg3IteratePMF A b x₀ k).support) :
    z ∈ (classicalRKIteratePMF A b x₀ k).support := by
  induction k generalizing z with
  | zero =>
    simpa [alg3IteratePMF, classicalRKIteratePMF] using hz
  | succ k ih =>
    rw [alg3IteratePMF, PMF.mem_support_bind_iff] at hz
    obtain ⟨x_k, hx_k, hz_map⟩ := hz
    rw [PMF.mem_support_map_iff] at hz_map
    obtain ⟨i_k, _, rfl⟩ := hz_map
    rw [classicalRKIteratePMF, PMF.mem_support_bind_iff]
    refine ⟨x_k, ih hx_k, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨i_k, ?_, rfl⟩
    rw [classicalRKSelectPMF, PMF.mem_support_iff, uniformFinPMF_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Every iterate in the support of Algorithm 3 (`alg3IteratePMF A b x₀ k`) is realized by a
row-selection sequence `ω : ℕ → Fin m` whose steps belong to the support of
`partiallyWeightedSelectPMF`. -/
theorem mem_support_alg3IteratePMF_iff_exists_trajectory [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) (z : EuclideanSpace 𝕜 (Fin n)) :
    z ∈ (alg3IteratePMF A b x₀ k).support ↔
      ∃ ω : ℕ → Fin m,
        (∀ t < k,
          ω t ∈ (partiallyWeightedSelectPMF A b (kaczmarzTrajectory A b x₀ ω t)).support) ∧
        kaczmarzTrajectory A b x₀ ω k = z := by
  induction k generalizing z with
  | zero =>
    simp only [alg3IteratePMF, PMF.mem_support_pure_iff, kaczmarzTrajectory_zero]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ Classical.arbitrary (Fin m), fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  | succ k ih =>
    rw [alg3IteratePMF, PMF.mem_support_bind_iff]
    constructor
    · rintro ⟨x_k, hx_k, hz⟩
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨i_k, hi_k, rfl⟩ := hz
      obtain ⟨ω, hω, rfl⟩ := (ih x_k).mp hx_k
      let ω' : ℕ → Fin m := fun t ↦ if t = k then i_k else ω t
      have hprefix :
          ∀ t ≤ k, kaczmarzTrajectory A b x₀ ω' t = kaczmarzTrajectory A b x₀ ω t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          have ht_lt : t < k := Nat.lt_of_succ_le ht
          simp [kaczmarzTrajectory_succ, iht ht_lt.le, ω', ht_lt.ne]
      refine ⟨ω', ?_, ?_⟩
      · intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht_lt | rfl
        · simpa [ω', ht_lt.ne, hprefix t ht_lt.le] using hω t ht_lt
        · simpa [ω', hprefix t le_rfl] using hi_k
      · simp [kaczmarzTrajectory_succ, hprefix k le_rfl, ω']
    · rintro ⟨ω, hω, rfl⟩
      refine ⟨kaczmarzTrajectory A b x₀ ω k,
        (ih _).mpr ⟨ω, fun t ht ↦ hω t (Nat.lt_succ_of_lt ht), rfl⟩, ?_⟩
      rw [PMF.mem_support_map_iff]
      exact ⟨ω k, hω k (Nat.lt_succ_self k), rfl⟩

end TrajectoryConvergence

section Algorithm3Convergence

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Every index `i` in the support of `partiallyWeightedStepAux s U i₁` satisfies
`s i₁ ≤ s i`. -/
theorem score_le_of_mem_support_partiallyWeightedStepAux (s : Fin m → ℝ) :
    ∀ (k : ℕ) (U : Finset (Fin m)) (i₁ : Fin m),
      (U.erase i₁).card = k →
      ∀ (i : Fin m) (c : ℕ),
        (i, c) ∈ (partiallyWeightedStepAux s U i₁).support →
        s i₁ ≤ s i := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U i₁ hk i c hmem
    rcases mem_support_partiallyWeightedStepAux_cases hmem with
      ⟨_, rfl, _⟩ | ⟨i₂, hi₂, ⟨_, rfl, _⟩ | ⟨hnot, c', _, hmem'⟩⟩
    · exact le_rfl
    · exact le_rfl
    · have hlt : ((U.erase i₁).erase i₂).card < k := hk ▸ Finset.card_erase_lt_of_mem hi₂
      have hle := ih _ hlt (U.erase i₁) i₂ rfl i c' hmem'
      exact (not_lt.mp hnot).trans hle

private lemma pmfExpectation_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (κ : α → PMF β) (f : β → ℝ) :
    pmfExpectation (μ.bind κ) f = ∑ a : α, (μ a).toReal * pmfExpectation (κ a) f := by
  simp only [pmfExpectation_def, PMF.bind_apply]
  have hterm (b : β) : (∑' a : α, μ a * κ a b).toReal * f b =
      ∑ a : α, (μ a).toReal * ((κ a b).toReal * f b) := by
    rw [tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a)
      ((κ a).apply_ne_top b)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]

private lemma pmfExpectation_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpectation (μ.map g) f = pmfExpectation μ (fun a ↦ f (g a)) := by
  rw [PMF.map, pmfExpectation_bind]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, pmfExpectation_pure]

private lemma uniformFinsetPMF_univ_eq [NeZero m] :
    uniformFinsetPMF (Finset.univ : Finset (Fin m)) Finset.univ_nonempty =
      classicalRKSelectPMF m := by
  ext i
  rw [uniformFinsetPMF_apply_of_mem _ _ (Finset.mem_univ i), Finset.card_univ,
    classicalRKSelectPMF_def, uniformFinPMF_apply]

/-- One-step dominance of Algorithm 3 over classical randomized Kaczmarz: for any standardized
matrix `A`, solution `x` of `A x = b`, and iterate `x_k`,
`𝔼_{Alg3} ‖x_{k+1} - x‖_2^2 ≤ 𝔼_{RK} ‖x_{k+1} - x‖_2^2`. -/
theorem partiallyWeighted_next_error_sq_le_classicalRK [NeZero m]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    pmfExpectation (partiallyWeightedSelectPMF A b x_k)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation (classicalRKSelectPMF m)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) := by
  rw [condExp_next_error_sq_eq hA hx x_k, condExp_next_error_sq_eq hA hx x_k]
  apply sub_le_sub_left
  let s : Fin m → ℝ := fun j ↦ ‖residualEntry A b x_k j‖
  let κ : Fin m → PMF (Fin m) := fun i₁ ↦
    (partiallyWeightedStepAux s Finset.univ i₁).map Prod.fst
  have hsel : partiallyWeightedSelectPMF A b x_k =
      (uniformFinsetPMF Finset.univ Finset.univ_nonempty).bind κ := by
    rw [partiallyWeightedSelectPMF_def, partiallyWeightedStepPMF_def, PMF.map, PMF.bind_bind]
    rfl
  have hinner_eq : (fun i : Fin m ↦ ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) = fun i ↦ s i ^ 2 := by
    ext i
    simp only [s, norm_residualEntry_eq_norm_inner_error hx x_k i]
  rw [hinner_eq, hsel, pmfExpectation_bind, uniformFinsetPMF_univ_eq, pmfExpectation_def]
  refine Finset.sum_le_sum fun i₁ _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← pmfExpectation_const (κ i₁) (s i₁ ^ 2), pmfExpectation_def, pmfExpectation_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h0 : κ i₁ i = 0
  · simp [h0]
  · have hi_supp : i ∈ (κ i₁).support := (PMF.mem_support_iff (κ i₁) i).mpr h0
    rw [PMF.mem_support_map_iff] at hi_supp
    obtain ⟨⟨i', c⟩, hmem, rfl⟩ := hi_supp
    have hle : s i₁ ≤ s i' :=
      score_le_of_mem_support_partiallyWeightedStepAux s _ Finset.univ i₁ rfl i' c hmem
    have hsq : s i₁ ^ 2 ≤ s i' ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg

/-- One-step dominance of Algorithm 2 over Algorithm 3:
`𝔼_{Alg2} ‖x_{k+1} - x‖_2^2 ≤ 𝔼_{Alg3} ‖x_{k+1} - x‖_2^2`. -/
theorem alg2_next_error_sq_le_partiallyWeighted [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    pmfExpectation (greedyKaczmarzProb A b x_k)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation (partiallyWeightedSelectPMF A b x_k)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) :=
  greedy_next_error_sq_le_any_prob hA hx x_k
    (isMaxResidualIndex_greedyKaczmarzSelect A b x_k)
    (partiallyWeightedSelectPMF A b x_k)

/-- One-step dominance of the two-residuals variant over classical randomized Kaczmarz:
`𝔼_{twoRes} ‖x_{k+1} - x‖_2^2 ≤ 𝔼_{RK} ‖x_{k+1} - x‖_2^2`. -/
theorem twoResiduals_next_error_sq_le_classicalRK [NeZero m] (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x_k : EuclideanSpace 𝕜 (Fin n)) :
    pmfExpectation (twoResidualsSelectPMF hm A b x_k)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
      pmfExpectation (classicalRKSelectPMF m)
        (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) := by
  rw [condExp_next_error_sq_eq hA hx x_k, condExp_next_error_sq_eq hA hx x_k]
  apply sub_le_sub_left
  let s : Fin m → ℝ := fun j ↦ ‖residualEntry A b x_k j‖
  have hinner_eq : (fun i : Fin m ↦ ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) = fun i ↦ s i ^ 2 := by
    ext i
    simp only [s, norm_residualEntry_eq_norm_inner_error hx x_k i]
  rw [hinner_eq, twoResidualsSelectPMF_def, pmfExpectation_bind, uniformFinsetPMF_univ_eq,
    pmfExpectation_def]
  refine Finset.sum_le_sum fun i₁ _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hne : (Finset.univ.erase i₁).Nonempty := Finset.card_pos.mp (by simp; omega)
  rw [pmfExpectation_map, ← pmfExpectation_const (uniformFinsetPMF (Finset.univ.erase i₁) hne)
    (s i₁ ^ 2), pmfExpectation_def, pmfExpectation_def]
  refine Finset.sum_le_sum fun i₂ _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with hgt
  · exact le_rfl
  · exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (not_lt.mp hgt)

/-- For any standardized full-column-rank matrix `A : Matrix (Fin m) (Fin n) 𝕜`, there exists a
uniform contraction factor `γ ∈ [0, 1)` such that classical randomized Kaczmarz contracts
expected squared error by `γ` at every step. -/
theorem exists_classicalRK_contraction_factor [NeZero m]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ (b : Fin m → 𝕜) (x : EuclideanSpace 𝕜 (Fin n)), A.mulVec x.ofLp = b →
        ∀ x_k : EuclideanSpace 𝕜 (Fin n),
          pmfExpectation (classicalRKSelectPMF m)
              (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
            γ * ‖x_k - x‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, le_rfl, zero_lt_one, fun b x hx x_k ↦ ?_⟩
    have hsub : x_k = x := Subsingleton.elim x_k x
    rw [condExp_next_error_sq_eq hA hx x_k, hsub, sub_self, norm_zero, zero_pow two_ne_zero]
    simp [pmfExpectation_def]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let Φ : EuclideanSpace 𝕜 (Fin n) → ℝ :=
      fun v ↦ ∑ i : Fin m, ‖⟪rowNormal A i, v⟫_𝕜‖ ^ 2
    have hΦ_cont : Continuous Φ := by
      change Continuous fun v ↦
        ∑ i ∈ (Finset.univ : Finset (Fin m)), ‖⟪rowNormal A i, v⟫_𝕜‖ ^ 2
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert a s ha ih =>
        have hstep : (fun v : EuclideanSpace 𝕜 (Fin n) ↦
            ∑ i ∈ insert a s, ‖⟪rowNormal A i, v⟫_𝕜‖ ^ 2) =
            (fun v ↦ ‖⟪rowNormal A a, v⟫_𝕜‖ ^ 2 + ∑ i ∈ s, ‖⟪rowNormal A i, v⟫_𝕜‖ ^ 2) := by
          ext v; exact Finset.sum_insert ha
        rw [hstep]
        exact (((continuous_const.inner continuous_id).norm).pow 2).add ih
    let S : Set (EuclideanSpace 𝕜 (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hn_pos⟩ (1 : 𝕜), ?_⟩
      simp [S]
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hΦ_cont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv₀_norm
      exact zero_ne_one hv₀_norm
    have hmul_ne : A.mulVec v₀.ofLp ≠ 0 := by
      intro h0
      have hmul0 : A.mulVec (0 : EuclideanSpace 𝕜 (Fin n)).ofLp = 0 := by simp
      exact hv₀_ne (injective_mulVec_of_isFullColumnRank hrank (h0.trans hmul0.symm))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hmul_ne
    have hinner_i₀ : ⟪rowNormal A i₀, v₀⟫_𝕜 ≠ 0 := by
      rw [inner_rowNormal_eq_mulVec]
      exact hi₀
    have hσ_pos : 0 < Φ v₀ := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact sq_pos_of_pos (norm_pos_iff.mpr hinner_i₀)
    have hσ_le_m : Φ v₀ ≤ (m : ℝ) := by
      calc Φ v₀
          ≤ ∑ _i : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcs : ‖⟪rowNormal A i, v₀⟫_𝕜‖ ≤ ‖rowNormal A i‖ * ‖v₀‖ :=
              norm_inner_le_norm _ _
            rw [hA i, hv₀_norm, mul_one] at hcs
            simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hcs
        _ = (m : ℝ) := by simp
    have hcoercive : ∀ v : EuclideanSpace 𝕜 (Fin n), Φ v₀ * ‖v‖ ^ 2 ≤ Φ v := by
      intro v
      by_cases hv : v = 0
      · subst hv
        simp [Φ]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let c : ℝ := ‖v‖⁻¹
        let w : EuclideanSpace 𝕜 (Fin n) := (c : 𝕜) • v
        have hw_mem : w ∈ S := by
          simp only [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hnorm_pos), c]
          exact inv_mul_cancel₀ hnorm_pos.ne'
        have hmin_w : Φ v₀ ≤ Φ w := hv₀_min hw_mem
        have hΦ_w : Φ w = c ^ 2 * Φ v := by
          simp only [Φ, w, inner_smul_right, norm_mul, RCLike.norm_ofReal,
            mul_pow, sq_abs, ← Finset.mul_sum]
        rw [hΦ_w] at hmin_w
        have hmul := mul_le_mul_of_nonneg_right hmin_w (sq_nonneg ‖v‖)
        calc Φ v₀ * ‖v‖ ^ 2
            ≤ (c ^ 2 * Φ v) * ‖v‖ ^ 2 := hmul
          _ = Φ v := by
            dsimp [c]
            field_simp [hnorm_pos.ne']
    have hm_pos : (0 : ℝ) < m := by
      simpa [Fintype.card_fin] using (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := Fin m))
    refine ⟨1 - Φ v₀ / (m : ℝ), sub_nonneg.mpr ((div_le_one hm_pos).mpr hσ_le_m),
      sub_lt_self 1 (div_pos hσ_pos hm_pos), fun b x hx x_k ↦ ?_⟩
    rw [condExp_next_error_sq_eq hA hx x_k, classicalRKSelectPMF_def, pmfExpectation_uniformFinPMF,
      Fintype.card_fin]
    have hsub := hcoercive (x_k - x)
    change Φ v₀ * ‖x_k - x‖ ^ 2 ≤ ∑ i : Fin m, ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2 at hsub
    have hdiv : (Φ v₀ * ‖x_k - x‖ ^ 2) / (m : ℝ) ≤
        (∑ i : Fin m, ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) / (m : ℝ) :=
      div_le_div_of_nonneg_right hsub hm_pos.le
    calc ‖x_k - x‖ ^ 2 - (∑ i : Fin m, ‖⟪rowNormal A i, x_k - x⟫_𝕜‖ ^ 2) / (m : ℝ)
        ≤ ‖x_k - x‖ ^ 2 - (Φ v₀ * ‖x_k - x‖ ^ 2) / (m : ℝ) := sub_le_sub_left hdiv _
      _ = (1 - Φ v₀ / (m : ℝ)) * ‖x_k - x‖ ^ 2 := by ring

/-- One-step geometric contraction for Algorithm 3 under the standing assumptions (`A` is
standardized and has full column rank). -/
theorem exists_partiallyWeighted_contraction_factor [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ (b : Fin m → 𝕜) (x : EuclideanSpace 𝕜 (Fin n)), A.mulVec x.ofLp = b →
        ∀ x_k : EuclideanSpace 𝕜 (Fin n),
          pmfExpectation (partiallyWeightedSelectPMF A b x_k)
              (fun i ↦ ‖kaczmarzStepStd A b x_k i - x‖ ^ 2) ≤
            γ * ‖x_k - x‖ ^ 2 := by
  have : NeZero m := ⟨by simpa [Fintype.card_fin] using (Fintype.card_pos (α := Fin m)).ne'⟩
  obtain ⟨γ, hγ0, hγ1, hstep⟩ := exists_classicalRK_contraction_factor hA hrank
  exact ⟨γ, hγ0, hγ1, fun b x hx x_k ↦
    (partiallyWeighted_next_error_sq_le_classicalRK hA hx x_k).trans (hstep b x hx x_k)⟩

private lemma support_finite_bind {α β : Type*} {p : PMF α} (hp : p.support.Finite)
    {K : α → PMF β} (hK : ∀ x, (K x).support.Finite) : (p.bind K).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion fun x _ ↦ hK x

private lemma alg3IteratePMF_support_finite [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    (alg3IteratePMF A b x₀ k).support.Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [alg3IteratePMF_succ]
    refine support_finite_bind ih fun x_k ↦ ?_
    rw [PMF.support_map]
    exact (Set.finite_univ.image _).subset (Set.image_mono (Set.subset_univ _))

private lemma integral_toMeasure_eq_finset_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : PMF α} (hp : p.support.Finite) (f : α → ℝ) :
    ∫ y, f y ∂p.toMeasure = ∑ x ∈ hp.toFinset, (p x).toReal * f x := by
  have hint : MeasureTheory.Integrable f p.toMeasure := by
    rw [← p.restrict_toMeasure_support]
    exact MeasureTheory.IntegrableOn.of_finite hp
  rw [p.integral_eq_tsum f hint]
  refine tsum_eq_sum fun x hx ↦ ?_
  have hx0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)
  simp [hx0]

private lemma integral_bind_of_finite {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {p : PMF α} (hp : p.support.Finite) {K : α → PMF β} (hK : ∀ x, (K x).support.Finite)
    (f : β → ℝ) :
    ∫ y, f y ∂(p.bind K).toMeasure = ∫ x, (∫ y, f y ∂(K x).toMeasure) ∂p.toMeasure := by
  classical
  have hbind : (p.bind K).support.Finite := support_finite_bind hp hK
  rw [integral_toMeasure_eq_finset_sum hbind, integral_toMeasure_eq_finset_sum hp]
  have hy_eq (y : β) : ((p.bind K) y).toReal * f y =
      ∑ x ∈ hp.toFinset, (p x).toReal * ((K x y).toReal * f y) := by
    have htsum : (p.bind K) y = ∑ x ∈ hp.toFinset, p x * K x y := by
      rw [PMF.bind_apply]
      refine tsum_eq_sum fun x hx ↦ ?_
      simp [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm)]
    rw [htsum, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x)
      ((K x).apply_ne_top y)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hy_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [integral_toMeasure_eq_finset_sum (hK x), Finset.mul_sum]
  refine (Finset.sum_subset (fun y hy ↦ hbind.mem_toFinset.mpr
    ((PMF.mem_support_bind_iff p K y).mpr
      ⟨x, hp.mem_toFinset.mp hx, (hK x).mem_toFinset.mp hy⟩)) fun y _ hy ↦ ?_).symm
  simp [((K x).apply_eq_zero_iff y).mpr fun hm ↦ hy ((hK x).mem_toFinset.mpr hm)]

private lemma integral_map_fin_eq_pmfExpectation {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF (Fin m)) (g : Fin m → β) (f : β → ℝ) :
    ∫ y, f y ∂(μ.map g).toMeasure = pmfExpectation μ (fun i ↦ f (g i)) := by
  let _ : MeasurableSpace (Fin m) := ⊤
  have _ : MeasurableSingletonClass (Fin m) := ⟨fun _ ↦ trivial⟩
  have hfin : μ.support.Finite := μ.support.toFinite
  rw [PMF.map, integral_bind_of_finite hfin (fun _ ↦ by simp),
    integral_toMeasure_eq_finset_sum hfin, pmfExpectation_def]
  simp only [Function.comp_apply, PMF.toMeasure_pure, MeasureTheory.integral_dirac]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [((μ.apply_eq_zero_iff i).mpr fun hm ↦ hi (hfin.mem_toFinset.mpr hm))]

/-- **Exponential `L²` convergence of Algorithm 3**: under the standing assumptions (`A` is
standardized and has full column rank), there exists a uniform contraction factor `γ ∈ [0, 1)`
such that for any consistent `A x = b`, initial guess `x₀`, and iteration `k`,
`𝔼[‖x_k - x‖_2^2] ≤ γ^k ‖x₀ - x‖_2^2`. -/
theorem alg3_expected_sq_error_le_pow [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ (b : Fin m → 𝕜) (x : EuclideanSpace 𝕜 (Fin n)), A.mulVec x.ofLp = b →
        ∀ (x₀ : EuclideanSpace 𝕜 (Fin n)) (k : ℕ),
          ∫ z, ‖z - x‖ ^ 2 ∂(alg3IteratePMF A b x₀ k).toMeasure ≤ γ ^ k * ‖x₀ - x‖ ^ 2 := by
  obtain ⟨γ, hγ0, hγ1, hstep⟩ := exists_partiallyWeighted_contraction_factor hA hrank
  refine ⟨γ, hγ0, hγ1, fun b x hx x₀ k ↦ ?_⟩
  induction k with
  | zero =>
    simp [alg3IteratePMF_zero, PMF.toMeasure_pure]
  | succ k ih =>
    have hfin_k := alg3IteratePMF_support_finite A b x₀ k
    have hK_fin : ∀ z : EuclideanSpace 𝕜 (Fin n),
        ((partiallyWeightedSelectPMF A b z).map (kaczmarzStepStd A b z)).support.Finite := by
      intro z
      rw [PMF.support_map]
      exact (Set.finite_univ.image _).subset (Set.image_mono (Set.subset_univ _))
    rw [alg3IteratePMF_succ, integral_bind_of_finite hfin_k hK_fin]
    have hstep_int : ∀ z : EuclideanSpace 𝕜 (Fin n),
        ∫ y, ‖y - x‖ ^ 2 ∂((partiallyWeightedSelectPMF A b z).map
            (kaczmarzStepStd A b z)).toMeasure ≤
          γ * ‖z - x‖ ^ 2 := by
      intro z
      rw [integral_map_fin_eq_pmfExpectation]
      exact hstep b x hx z
    calc ∫ z, (∫ y, ‖y - x‖ ^ 2 ∂((partiallyWeightedSelectPMF A b z).map
            (kaczmarzStepStd A b z)).toMeasure) ∂(alg3IteratePMF A b x₀ k).toMeasure
        ≤ ∫ z, (γ * ‖z - x‖ ^ 2) ∂(alg3IteratePMF A b x₀ k).toMeasure := by
          rw [integral_toMeasure_eq_finset_sum hfin_k, integral_toMeasure_eq_finset_sum hfin_k]
          exact Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (hstep_int z) ENNReal.toReal_nonneg
      _ = γ * ∫ z, ‖z - x‖ ^ 2 ∂(alg3IteratePMF A b x₀ k).toMeasure :=
          MeasureTheory.integral_const_mul γ _
      _ ≤ γ * (γ ^ k * ‖x₀ - x‖ ^ 2) := mul_le_mul_of_nonneg_left ih hγ0
      _ = γ ^ (k + 1) * ‖x₀ - x‖ ^ 2 := by rw [← mul_assoc, ← pow_succ']

/-- **Mean-square convergence of Algorithm 3**: under the standing assumptions (`A` is standardized
and has full column rank, `A x = b`), `𝔼[‖x_k - x‖_2^2] → 0` as `k → ∞`. -/
theorem alg3_tendsto_expected_sq_error_zero [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) :
    Filter.Tendsto
      (fun k ↦ ∫ z, ‖z - x‖ ^ 2 ∂(alg3IteratePMF A b x₀ k).toMeasure)
      Filter.atTop (nhds 0) := by
  obtain ⟨γ, hγ0, hγ1, hbound⟩ := alg3_expected_sq_error_le_pow hA hrank
  have h0 : Filter.Tendsto (fun k : ℕ ↦ γ ^ k * ‖x₀ - x‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (‖x₀ - x‖ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k ↦ ?_)
    (fun k ↦ hbound b x hx x₀ k)
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- **Convergence in probability of Algorithm 3**: under the standing assumptions (`A` is
standardized and has full column rank, `A x = b`), for every `ε > 0`,
`ℙ(‖x_k - x‖_2 ≥ ε) → 0` as `k → ∞`. -/
theorem alg3_tendsto_prob_error_ge_zero [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : IsStandardized A) (hrank : IsFullColumnRank A)
    {b : Fin m → 𝕜} {x : EuclideanSpace 𝕜 (Fin n)} (hx : A.mulVec x.ofLp = b)
    (x₀ : EuclideanSpace 𝕜 (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun k ↦ (alg3IteratePMF A b x₀ k).toMeasure.real {z | ε ≤ ‖z - x‖})
      Filter.atTop (nhds 0) := by
  obtain ⟨γ, hγ0, hγ1, hbound⟩ := alg3_expected_sq_error_le_pow hA hrank
  have h0 : Filter.Tendsto (fun k : ℕ ↦ (γ ^ k * ‖x₀ - x‖ ^ 2) / ε ^ 2) Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (‖x₀ - x‖ ^ 2)
    simpa using hpow.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun k ↦ ?_)
  have hfin := alg3IteratePMF_support_finite A b x₀ k
  have hmeas : MeasurableSet {z : EuclideanSpace 𝕜 (Fin n) | ε ≤ ‖z - x‖} :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hreal_eq : (alg3IteratePMF A b x₀ k).toMeasure.real {z | ε ≤ ‖z - x‖} =
      ∑ z ∈ hfin.toFinset, if ε ≤ ‖z - x‖ then (alg3IteratePMF A b x₀ k z).toReal else 0 := by
    rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply _ hmeas,
      tsum_eq_sum (s := hfin.toFinset)]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      · intro z _
        by_cases hz : z ∈ {z : EuclideanSpace 𝕜 (Fin n) | ε ≤ ‖z - x‖}
        · simp [hz, (alg3IteratePMF A b x₀ k).apply_ne_top z]
        · simp [hz]
    · intro z hz
      have hz0 : alg3IteratePMF A b x₀ k z = 0 :=
        ((alg3IteratePMF A b x₀ k).apply_eq_zero_iff z).mpr fun hm ↦ hz (hfin.mem_toFinset.mpr hm)
      simp [hz0]
  have hmarkov : ε ^ 2 * (alg3IteratePMF A b x₀ k).toMeasure.real {z | ε ≤ ‖z - x‖} ≤
      ∫ z, ‖z - x‖ ^ 2 ∂(alg3IteratePMF A b x₀ k).toMeasure := by
    rw [hreal_eq, Finset.mul_sum, integral_toMeasure_eq_finset_sum hfin]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with hz
    · rw [mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hε.le (norm_nonneg _)).mpr hz)
        ENNReal.toReal_nonneg
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by
    rw [mul_comm]
    exact hmarkov.trans (hbound b x hx x₀ k))

/-- Counterexample witnessing the logical gap in Section 3's deterministic sequence-inclusion
argument: for `A = I_2`, `b = 0`, `x = 0`, and `x₀ = (1, 1)`, the constant row sequence
`ω := fun _ ↦ 0` stays in the support of `classicalRKIteratePMF` for every `k`, yet its
iterates satisfy `‖kaczmarzTrajectory A b x₀ ω k - x‖ = 1` for all `k ≥ 1` and never converge
to `x`. Thus finite-step support inclusion in classical randomized Kaczmarz alone does not
imply convergence. -/
theorem counterexample_constant_row_seq_not_convergent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := 0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ω : ℕ → Fin 2 := fun _ ↦ 0
    IsStandardized A ∧
      IsFullColumnRank A ∧
      A.mulVec x.ofLp = b ∧
      (∀ k : ℕ, kaczmarzTrajectory A b x₀ ω k ∈ (classicalRKIteratePMF A b x₀ k).support) ∧
      (∀ k : ℕ, 1 ≤ k → ‖kaczmarzTrajectory A b x₀ ω k - x‖ = 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let ω : ℕ → Fin 2 := fun _ ↦ 0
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
  have htraj1 : kaczmarzTrajectory A b x₀ ω 1 = WithLp.toLp 2 ![0, 1] := by
    ext j
    fin_cases j
    · simp [kaczmarzTrajectory_succ, kaczmarzStepStd_def, residualVec_def, A, b, x₀, ω]
    · simp [kaczmarzTrajectory_succ, kaczmarzStepStd_def, residualVec_def, A, b, x₀, ω]
  have htraj_ge : ∀ k : ℕ, 1 ≤ k →
      kaczmarzTrajectory A b x₀ ω k = WithLp.toLp 2 ![0, 1] := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa using htraj1
    | succ m ih =>
      have hk1 : 1 ≤ m + 1 := by omega
      rw [Nat.add_assoc, kaczmarzTrajectory_succ, ih hk1]
      ext j
      fin_cases j <;> simp [kaczmarzStepStd_def, residualVec_def, A, b, ω]
  refine ⟨hstd, hrank, hx, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp [kaczmarzTrajectory_zero, classicalRKIteratePMF_zero]
    | succ k ih =>
      rw [kaczmarzTrajectory_succ, classicalRKIteratePMF_succ, PMF.mem_support_bind_iff]
      refine ⟨kaczmarzTrajectory A b x₀ ω k, ih, ?_⟩
      rw [PMF.mem_support_map_iff]
      refine ⟨ω k, ?_, rfl⟩
      rw [classicalRKSelectPMF_def, PMF.mem_support_iff, uniformFinPMF_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  · intro k hk
    rw [htraj_ge k hk, sub_zero, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num

end Algorithm3Convergence

section NonVacuityWitnesses

/-- Row-standardization operator (Section 4.1): normalizes each row `i` of `A` by dividing by its
Euclidean norm `‖rowNormal A i‖`. -/
@[expose] noncomputable def standardizeRows {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ A i j / ((‖rowNormal A i‖ : ℝ) : 𝕜)

/-- Entrywise definitional formula for `standardizeRows`. -/
@[simp]
theorem standardizeRows_apply {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    standardizeRows A i j = A i j / ((‖rowNormal A i‖ : ℝ) : 𝕜) :=
  rfl

/-- Dividing every row by its Euclidean norm produces a standardized matrix whenever all rows are
nonzero. -/
theorem isStandardized_standardizeRows {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : ∀ i : Fin m, rowNormal A i ≠ 0) :
    IsStandardized (standardizeRows A) := by
  intro i
  have hnorm_pos : 0 < ‖rowNormal A i‖ := norm_pos_iff.mpr (hA i)
  have hrow : rowNormal (standardizeRows A) i =
      (((‖rowNormal A i‖ : ℝ) : 𝕜))⁻¹ • rowNormal A i := by
    ext j
    simp [standardizeRows, div_eq_inv_mul]
  rw [hrow, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
    inv_mul_cancel₀ hnorm_pos.ne']

/-- Concrete non-degenerate `2 × 2` complex standardized matrix
`A = [[1, 0], [0, I]]` witnessing all standing assumptions (`m ≥ n`, `rank A = n`,
`IsStandardized A`) over `ℂ`. -/
@[expose] noncomputable def witnessComplexMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (1 : ℂ) else Complex.I) else 0

/-- Exact solution `x = (1, 1) ∈ EuclideanSpace ℂ (Fin 2)` for `witnessComplexMatrix`. -/
@[expose] noncomputable def witnessComplexSol : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))

/-- Right-hand side `b = A x = (1, I)` for `witnessComplexMatrix`. -/
@[expose] noncomputable def witnessComplexRhs : Fin 2 → ℂ :=
  witnessComplexMatrix.mulVec witnessComplexSol.ofLp

/-- Non-trivial initial guess `x₀ = (0, 0) ≠ x` for `witnessComplexMatrix`. -/
@[expose] noncomputable def witnessComplexInit : EuclideanSpace ℂ (Fin 2) := 0

private lemma witnessComplex_isStandardized : IsStandardized witnessComplexMatrix := by
  intro i
  fin_cases i
  · have h0 : rowNormal witnessComplexMatrix ⟨0, by decide⟩ =
        EuclideanSpace.single 0 (1 : ℂ) := by
      ext j; fin_cases j <;> simp [witnessComplexMatrix]
    rw [h0]; simp
  · have h1 : rowNormal witnessComplexMatrix ⟨1, by decide⟩ =
        EuclideanSpace.single 1 (-Complex.I) := by
      ext j; fin_cases j <;> simp [witnessComplexMatrix]
    rw [h1]; simp

private lemma witnessComplex_isFullColumnRank : IsFullColumnRank witnessComplexMatrix := by
  rw [isFullColumnRank_iff]
  refine Matrix.rank_of_det_ne_zero ?_
  rw [Matrix.det_fin_two]
  simp [witnessComplexMatrix]

/-- Joint verification that `witnessComplexMatrix` is standardized, has full column rank `2`,
satisfies `A x = b` with `x₀ ≠ x`, satisfies the Proposition, and obeys Algorithm 3's residual
evaluation count bounds `2 ≤ c ≤ 2`. -/
theorem witnessComplex_joint_sanity :
    IsStandardized witnessComplexMatrix ∧
    IsFullColumnRank witnessComplexMatrix ∧
    witnessComplexMatrix.mulVec witnessComplexSol.ofLp = witnessComplexRhs ∧
    witnessComplexInit ≠ witnessComplexSol ∧
    pmfExpectation (greedyKaczmarzProb witnessComplexMatrix witnessComplexRhs witnessComplexInit)
        (fun i ↦ ‖kaczmarzStepStd witnessComplexMatrix witnessComplexRhs witnessComplexInit i -
          witnessComplexSol‖ ^ 2) ≤
      pmfExpectation
        (weightedKaczmarzProb witnessComplexMatrix witnessComplexRhs witnessComplexInit 2)
        (fun i ↦ ‖kaczmarzStepStd witnessComplexMatrix witnessComplexRhs witnessComplexInit i -
          witnessComplexSol‖ ^ 2) ∧
    (∀ i c,
      (i, c) ∈
        (partiallyWeightedStepPMF witnessComplexMatrix witnessComplexRhs
          witnessComplexInit).support →
        c = 2) := by
  have hne : witnessComplexInit ≠ witnessComplexSol := by
    intro h0
    have h00 : (witnessComplexInit.ofLp) 0 = (witnessComplexSol.ofLp) 0 :=
      congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [witnessComplexInit, witnessComplexSol] at h00
  refine ⟨witnessComplex_isStandardized, witnessComplex_isFullColumnRank, rfl, hne,
    proposition_alg2_le_alg1 witnessComplex_isStandardized rfl witnessComplexInit 2, ?_⟩
  intro i c hc
  obtain ⟨h2, hm⟩ := partiallyWeightedStepPMF_evalCount_bounds (le_refl 2)
    witnessComplexMatrix witnessComplexRhs witnessComplexInit hc
  omega

/-- Joint non-vacuity witness for Algorithm 3 one-step error dominance and asymptotic `L²` /
probability convergence on the complex system `witnessComplexMatrix`. -/
theorem witnessComplex_alg3_convergence_sanity :
    pmfExpectation
        (partiallyWeightedSelectPMF witnessComplexMatrix witnessComplexRhs witnessComplexInit)
        (fun i ↦ ‖kaczmarzStepStd witnessComplexMatrix witnessComplexRhs witnessComplexInit i -
          witnessComplexSol‖ ^ 2) ≤
      pmfExpectation (classicalRKSelectPMF 2)
        (fun i ↦ ‖kaczmarzStepStd witnessComplexMatrix witnessComplexRhs witnessComplexInit i -
          witnessComplexSol‖ ^ 2) ∧
    Filter.Tendsto
      (fun k ↦ ∫ z, ‖z - witnessComplexSol‖ ^ 2 ∂
        (alg3IteratePMF witnessComplexMatrix witnessComplexRhs witnessComplexInit k).toMeasure)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k ↦
        (alg3IteratePMF witnessComplexMatrix witnessComplexRhs witnessComplexInit k).toMeasure.real
          {z | (1 : ℝ) ≤ ‖z - witnessComplexSol‖})
      Filter.atTop (nhds 0) :=
  ⟨partiallyWeighted_next_error_sq_le_classicalRK witnessComplex_isStandardized rfl
      witnessComplexInit,
    alg3_tendsto_expected_sq_error_zero witnessComplex_isStandardized
      witnessComplex_isFullColumnRank rfl witnessComplexInit,
    alg3_tendsto_prob_error_ge_zero witnessComplex_isStandardized
      witnessComplex_isFullColumnRank rfl witnessComplexInit zero_lt_one⟩

end NonVacuityWitnesses

end Papers.arxiv_2105_14583
