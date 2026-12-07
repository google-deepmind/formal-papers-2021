module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10169.SumOfTranslates

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Necessity of Hypotheses in Sum-of-Translates Extremal Problems

Concrete counterexamples establishing the indispensability of singularity, monotonicity, strict
monotonicity, and strict concavity in sum-of-translates equioscillation, minimax/maximin
duality, and non-majorization theorems on $[0, 1]$.

## Main declarations

- **Necessity of singularity**: `Papers.arxiv_2112_10169.nonSingularSqrtKernel`,
  `Papers.arxiv_2112_10169.eightSqrtComplField`,
  `Papers.arxiv_2112_10169.strictAntiOn_sumOfTranslates_nonSingularSqrtKernel`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_nonSingularSqrtKernel_iff`,
  `Papers.arxiv_2112_10169.minimaxVal_nonSingularSqrtKernel_openSimplex`,
  `Papers.arxiv_2112_10169.maximinVal_nonSingularSqrtKernel_openSimplex`,
  `Papers.arxiv_2112_10169.minimaxVal_nonSingularSqrtKernel_openSimplex_ne_neg_four`,
  `Papers.arxiv_2112_10169.maximinVal_nonSingularSqrtKernel_openSimplex_ne_neg_four`,
  `Papers.arxiv_2112_10169.maxIntervalMax_nonSingularSqrtKernel_eq_twelve_iff`,
  `Papers.arxiv_2112_10169.minIntervalMax_nonSingularSqrtKernel_eq_twelve_iff`.
- **Necessity of monotonicity ($n = 1$)**: `Papers.arxiv_2112_10169.quadPerturbTruncLogKernel`,
  `Papers.arxiv_2112_10169.sqrtField`,
  `Papers.arxiv_2112_10169.lt_maxIntervalMax_quadPerturbTruncLogKernel_of_ne_zero`,
  `Papers.arxiv_2112_10169.minimaxVal_quadPerturbTruncLogKernel_openSimplex`,
  `Papers.arxiv_2112_10169.maxIntervalMax_quadPerturbTruncLogKernel_eq_minimaxVal_iff`.
- **Necessity of strict monotonicity and strict concavity**:
  `Papers.arxiv_2112_10169.stepRightField`,
  `Papers.arxiv_2112_10169.not_isStrictlyConcaveKernel_truncLogKernel`,
  `Papers.arxiv_2112_10169.not_isStrictlyMonotoneKernel_truncLogKernel`,
  `Papers.arxiv_2112_10169.intervalMaxVec_truncLogKernel_stepRightField_eq_zero_iff`,
  `Papers.arxiv_2112_10169.isEquioscillationPoint_truncLogKernel_stepRightField_iff`,
  `Papers.arxiv_2112_10169.minIntervalMax_truncLogKernel_stepRightField_eq_zero_iff`,
  `Papers.arxiv_2112_10169.exists_nonEquioscillating_maximin_truncLogKernel_stepRightField`,
  `Papers.arxiv_2112_10169.exists_majorization_truncLogKernel_stepRightField`.
- **Necessity of monotonicity ($n = 2$)**: formalized in
  `Papers.arxiv_2112_10169.MonotonicityExample` (`Papers.arxiv_2112_10169.tentLogKernel`,
  `Papers.arxiv_2112_10169.tentEquiDelta`,
  `Papers.arxiv_2112_10169.exists_equioscillation_continuum_tentLogKernel`,
  `Papers.arxiv_2112_10169.maxIntervalMax_tentLogKernel_eq_minimaxVal_iff`,
  `Papers.arxiv_2112_10169.exists_distinct_maximin_tentLogKernel`,
  `Papers.arxiv_2112_10169.strict_majorization_tentLogKernel_witnesses`,
  `Papers.arxiv_2112_10169.exists_strict_majorization_tentLogKernel`).

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 5 (`\label{sec:necessity}`, lines 1073–1243):
- Example 5.1 (lines 1092–1146): `Papers.arxiv_2112_10169.nonSingularSqrtKernel`,
  `Papers.arxiv_2112_10169.eightSqrtComplField`, and unique extremal/equioscillation attainment at
  $(0, 0) \in \partial S_2$.
- Example 5.2 (lines 1152–1170): `Papers.arxiv_2112_10169.quadPerturbTruncLogKernel`,
  `Papers.arxiv_2112_10169.sqrtField`, and unique degenerate minimax attainment at $(0) \in
  \partial S_1$.
- Example 5.3 (`\label{examp:2}`, lines 1172–1243): `Papers.arxiv_2112_10169.truncLogKernel`,
  `Papers.arxiv_2112_10169.stepRightField`, non-equioscillating maximin node systems, and
  majorization on
  $Y$.
- Example 5.4 (`\label{examp:mon}`, lines 1245–1341): formalized in
  `Papers.arxiv_2112_10169.MonotonicityExample`.

## Formalization Notes

- In `arXiv:2112.10169v3`, Section 5, Example 5.1 (lines 1104 and 1142), the minimax and maximin
  values for $n = 2$, $J(t) = 8\sqrt{1 - t}$, and $K(t) = \sqrt{|t| + 4}$ are stated as
  $M(S) = m(S) = M(\overline{S}) = m(\overline{S}) = -4$. Evaluating the paper's interval maxima
  formulas (lines 1117–1125) at the unique extremal and equioscillation configuration
  $\mathbf{y} = (0, 0) \in \partial S_2$ yields $8 + 2 + 2 = 12$ rather than $-4$
  (`Papers.arxiv_2112_10169.minimaxVal_nonSingularSqrtKernel_openSimplex`,
  `Papers.arxiv_2112_10169.maximinVal_nonSingularSqrtKernel_openSimplex`,
  `Papers.arxiv_2112_10169.minimaxVal_nonSingularSqrtKernel_openSimplex_ne_neg_four`,
  `Papers.arxiv_2112_10169.maximinVal_nonSingularSqrtKernel_openSimplex_ne_neg_four`).
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

private lemma real_sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma infinite_Ioo_zero_one : (Set.Ioo (0 : ℝ) 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 2))
    (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
  · have hdiv := (div_eq_div_iff (by positivity : (k₁ : ℝ) + 2 ≠ 0) (by positivity)).mp heq
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  · have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by positivity, (div_lt_one (zero_lt_one.trans hk)).mpr hk⟩

private lemma isFieldFunction_of_forall_mem_Icc_ne_bot {n : ℕ} {J : ℝ → WithBot ℝ}
    (husc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≠ ⊥) : IsFieldFunction n J := by
  refine isFieldFunction_of_upperSemicontinuousOn husc
    (two_mul_lt_weightedPointCount_iff.mpr (Or.inl ?_))
  have heq : finitenessSet J ∩ Set.Ioo 0 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t; rw [Set.mem_inter_iff, mem_finitenessSet_iff]
    exact ⟨fun h ↦ h.2, fun ht ↦ ⟨⟨Set.Ioo_subset_Icc_self ht, hne t (Set.Ioo_subset_Icc_self ht)⟩,
      ht⟩⟩
  rw [heq, infinite_Ioo_zero_one.encard_eq]; exact ENat.natCast_lt_top n

/-! ### 1. Necessity of Singularity -/

/-- The non-singular strictly concave kernel $K(t) = \sqrt{|t| + 4}$ in $\underline{\mathbb{R}}$. -/
noncomputable def nonSingularSqrtKernel (t : ℝ) : WithBot ℝ := (Real.sqrt (|t| + 4) : WithBot ℝ)

theorem nonSingularSqrtKernel_def (t : ℝ) :
    nonSingularSqrtKernel t = (Real.sqrt (|t| + 4) : WithBot ℝ) := by rfl

@[simp, grind =] theorem nonSingularSqrtKernel_zero :
    nonSingularSqrtKernel 0 = (2 : WithBot ℝ) := by
  rw [nonSingularSqrtKernel_def, abs_zero, zero_add, real_sqrt_four]; rfl

@[simp] theorem nonSingularSqrtKernel_neg (t : ℝ) :
    nonSingularSqrtKernel (-t) = nonSingularSqrtKernel t := by simp [nonSingularSqrtKernel_def]

@[simp] theorem nonSingularSqrtKernel_ne_bot (t : ℝ) : nonSingularSqrtKernel t ≠ ⊥ :=
  WithBot.coe_ne_bot

private lemma strictConcaveOn_sqrt_add_four_pos :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ realVal (nonSingularSqrtKernel t)) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsc := Real.strictConcaveOn_sqrt.2 (show (0 : ℝ) ≤ x + 4 by linarith [hx.1])
    (show (0 : ℝ) ≤ y + 4 by linarith [hy.1]) (fun h ↦ hxy (by linarith)) ha hb hab
  have hcomb : a • (x + 4) + b • (y + 4) = (a • x + b • y) + 4 := by
    simp only [smul_eq_mul]; linear_combination 4 * hab
  have hab_pos : 0 < a • x + b • y := by simp only [smul_eq_mul]; nlinarith [hx.1, hy.1]
  simpa only [nonSingularSqrtKernel_def, realVal_coe, abs_of_pos hx.1, abs_of_pos hy.1,
    abs_of_pos hab_pos, ← hcomb] using hsc

private lemma strictConcaveOn_sqrt_add_four_neg :
    StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) (fun t ↦ realVal (nonSingularSqrtKernel t)) := by
  refine ⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := strictConcaveOn_sqrt_add_four_pos.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ (neg_inj.not.mpr hxy) ha hb hab
  simpa only [smul_eq_mul, mul_neg, ← neg_add, nonSingularSqrtKernel_neg] using h

/-- `nonSingularSqrtKernel` is a kernel function on $[-1, 1]$. -/
theorem isKernelFunction_nonSingularSqrtKernel : IsKernelFunction nonSingularSqrtKernel := by
  have hc : Continuous nonSingularSqrtKernel :=
    WithBot.continuous_coe.comp (Real.continuous_sqrt.comp (continuous_abs.add continuous_const))
  exact ⟨fun t _ ↦ nonSingularSqrtKernel_ne_bot t, fun t _ ↦ nonSingularSqrtKernel_ne_bot t,
    strictConcaveOn_sqrt_add_four_neg.concaveOn, strictConcaveOn_sqrt_add_four_pos.concaveOn,
    hc.continuousWithinAt, hc.continuousWithinAt, hc.continuousWithinAt, hc.continuousWithinAt⟩

/-- `nonSingularSqrtKernel` is a strictly concave kernel function. -/
theorem isStrictlyConcaveKernel_nonSingularSqrtKernel :
    IsStrictlyConcaveKernel nonSingularSqrtKernel :=
  ⟨isKernelFunction_nonSingularSqrtKernel,
    strictConcaveOn_sqrt_add_four_neg, strictConcaveOn_sqrt_add_four_pos⟩

/-- `nonSingularSqrtKernel` is a monotone kernel function. -/
theorem isMonotoneKernel_nonSingularSqrtKernel : IsMonotoneKernel nonSingularSqrtKernel where
  toIsKernelFunction := isKernelFunction_nonSingularSqrtKernel
  antitoneOn_neg x hx y hy hxy := by
    rw [nonSingularSqrtKernel_def, nonSingularSqrtKernel_def, WithBot.coe_le_coe,
      abs_of_neg hx.2, abs_of_neg hy.2]; exact Real.sqrt_le_sqrt (by linarith)
  monotoneOn_pos x hx y hy hxy := by
    rw [nonSingularSqrtKernel_def, nonSingularSqrtKernel_def, WithBot.coe_le_coe,
      abs_of_pos hx.1, abs_of_pos hy.1]; exact Real.sqrt_le_sqrt (by linarith)

/-- `nonSingularSqrtKernel` is a strictly monotone kernel function. -/
theorem isStrictlyMonotoneKernel_nonSingularSqrtKernel :
    IsStrictlyMonotoneKernel nonSingularSqrtKernel :=
  isStrictlyConcaveKernel_nonSingularSqrtKernel.isStrictlyMonotoneKernel
    isMonotoneKernel_nonSingularSqrtKernel

/-- `nonSingularSqrtKernel` is not singular since $K(0) = 2 \ne -\infty$. -/
theorem not_isSingularKernel_nonSingularSqrtKernel :
    ¬ IsSingularKernel nonSingularSqrtKernel := fun h ↦ by
  have h0 := h.zero_eq_bot; rw [nonSingularSqrtKernel_zero] at h0; exact WithBot.coe_ne_bot h0

/-- The concave external field $J(t) = 8 \sqrt{1 - t}$ on $[0, 1]$, extended by $\bot$ outside
$[0, 1]$. -/
noncomputable def eightSqrtComplField (t : ℝ) : WithBot ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (8 * Real.sqrt (1 - t) : WithBot ℝ) else ⊥

theorem eightSqrtComplField_def (t : ℝ) :
    eightSqrtComplField t =
      if t ∈ Set.Icc (0 : ℝ) 1 then (8 * Real.sqrt (1 - t) : WithBot ℝ) else ⊥ := by rfl

/-- On $[0, 1]$, `eightSqrtComplField t` equals $\uparrow(8 \sqrt{1 - t})$. -/
theorem eightSqrtComplField_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    eightSqrtComplField t = ((8 * Real.sqrt (1 - t) : ℝ) : WithBot ℝ) := by
  simp [eightSqrtComplField_def, ht]

@[simp, grind =] theorem eightSqrtComplField_zero : eightSqrtComplField 0 = (8 : WithBot ℝ) := by
  rw [eightSqrtComplField_of_mem_Icc ⟨le_rfl, zero_le_one⟩, sub_zero, Real.sqrt_one, mul_one]; rfl

@[simp, grind =] theorem eightSqrtComplField_one : eightSqrtComplField 1 = 0 := by
  rw [eightSqrtComplField_of_mem_Icc ⟨zero_le_one, le_rfl⟩, sub_self, Real.sqrt_zero, mul_zero]; rfl

/-- `eightSqrtComplField` is upper semicontinuous on $[0, 1]$. -/
theorem upperSemicontinuousOn_eightSqrtComplField :
    UpperSemicontinuousOn eightSqrtComplField (Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ((8 * Real.sqrt (1 - t) : ℝ) : WithBot ℝ))
      (Set.Icc (0 : ℝ) 1) :=
    (WithBot.continuous_coe.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
      ).continuousOn
  exact (hcont.congr fun _ ht ↦ eightSqrtComplField_of_mem_Icc ht).upperSemicontinuousOn

/-- The real value of `eightSqrtComplField` is concave on $[0, 1]$. -/
theorem concaveOn_realVal_eightSqrtComplField :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ realVal (eightSqrtComplField t)) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have h1 : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]; linear_combination hab
  have hc := Real.strictConcaveOn_sqrt.concaveOn.2
    (show (0 : ℝ) ≤ 1 - x by linarith [hx.2]) (show (0 : ℝ) ≤ 1 - y by linarith [hy.2]) ha hb hab
  have hmx := eightSqrtComplField_of_mem_Icc hx; have hmy := eightSqrtComplField_of_mem_Icc hy
  have hmc := eightSqrtComplField_of_mem_Icc hcomb
  change a * realVal (eightSqrtComplField x) + b * realVal (eightSqrtComplField y) ≤
    realVal (eightSqrtComplField (a • x + b • y))
  rw [hmx, hmy, hmc, realVal_coe, realVal_coe, realVal_coe]
  simp only [smul_eq_mul] at hc h1 ⊢; rw [← h1]; linarith [hc]

/-- `eightSqrtComplField` is an admissible $2$-field function. -/
theorem isFieldFunction_eightSqrtComplField : IsFieldFunction 2 eightSqrtComplField :=
  isFieldFunction_of_forall_mem_Icc_ne_bot upperSemicontinuousOn_eightSqrtComplField
    fun _ ht ↦ eightSqrtComplField_of_mem_Icc ht ▸ WithBot.coe_ne_bot

private lemma four_mul_sub_lt_eight_mul_sqrt_compl {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    4 * (t - s) < 8 * (Real.sqrt (1 - s) - Real.sqrt (1 - t)) := by
  set u := Real.sqrt (1 - s); set v := Real.sqrt (1 - t)
  have hv_lt_u : v < u := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hu_le : u ≤ 1 := (Real.sqrt_le_sqrt (by linarith : 1 - s ≤ 1)).trans_eq Real.sqrt_one
  have hv_lt : v < 1 := (Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - t < 1)).trans_eq
    Real.sqrt_one
  have hprod : (u - v) * (u + v) = t - s := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - s by linarith), Real.sq_sqrt (show 0 ≤ 1 - t by linarith)]
  nlinarith

private lemma sqrt_abs_add_four_sub_le {s t c : ℝ} (hst : s ≤ t) :
    Real.sqrt (|t - c| + 4) - Real.sqrt (|s - c| + 4) ≤ (t - s) / 4 := by
  set u := Real.sqrt (|t - c| + 4); set v := Real.sqrt (|s - c| + 4)
  have hu2 : 2 ≤ u := real_sqrt_four ▸ Real.sqrt_le_sqrt (by linarith [abs_nonneg (t - c)])
  have hv2 : 2 ≤ v := real_sqrt_four ▸ Real.sqrt_le_sqrt (by linarith [abs_nonneg (s - c)])
  have hdiff : u ^ 2 - v ^ 2 ≤ t - s := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have habs := abs_sub_abs_le_abs_sub (t - c) (s - c)
    rw [show (t - c) - (s - c) = t - s by ring, abs_of_nonneg (sub_nonneg.mpr hst)] at habs
    linarith
  rcases le_or_gt (u - v) 0 with huv | huv <;> nlinarith

private lemma sumOfTranslates_nonSingularSqrtKernel_of_mem_Icc (y : Fin 2 → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sumOfTranslates nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y t =
      ((8 * Real.sqrt (1 - t) + Real.sqrt (|t - y 0| + 4) +
        Real.sqrt (|t - y 1| + 4) : ℝ) : WithBot ℝ) := by
  rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_two, posMulWithBot_one,
    posMulWithBot_one, eightSqrtComplField_of_mem_Icc ht, nonSingularSqrtKernel_def,
    nonSingularSqrtKernel_def, ← WithBot.coe_add, ← WithBot.coe_add, add_assoc]

/-- For every node vector $\mathbf{y} \in \mathbb{R}^2$, the sum-of-translates function
$F(\mathbf{y}, t) = 8\sqrt{1 - t} + \sqrt{|t - y_0| + 4} + \sqrt{|t - y_1| + 4}$ is strictly
decreasing on $[0, 1]$. -/
theorem strictAntiOn_sumOfTranslates_nonSingularSqrtKernel (y : Fin 2 → ℝ) :
    StrictAntiOn (sumOfTranslates nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y)
      (Set.Icc (0 : ℝ) 1) := fun _ hs _ ht hst ↦ by
  rw [sumOfTranslates_nonSingularSqrtKernel_of_mem_Icc y hs,
    sumOfTranslates_nonSingularSqrtKernel_of_mem_Icc y ht, WithBot.coe_lt_coe]
  linarith [four_mul_sub_lt_eight_mul_sqrt_compl hs.1 hst ht.2,
    sqrt_abs_add_four_sub_le hst.le (c := y 0),
    sqrt_abs_add_four_sub_le hst.le (c := y 1)]

private lemma intervalMax_nonSingularSqrtKernel_eq_eval {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) (j : Fin 3) :
    intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y j =
      sumOfTranslates nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y
        (extNode y j.castSucc) := by
  have hleft_mem : extNode y j.castSucc ∈ nodeInterval y j :=
    mem_nodeInterval_iff.mpr ⟨le_rfl,
      mem_closedSimplex_iff_extNode_mono.mp hy (Fin.castSucc_le_succ j)⟩
  refine le_antisymm (intervalMax_le fun t ht ↦ ?_)
    (le_intervalMax isKernelFunction_nonSingularSqrtKernel isFieldFunction_eightSqrtComplField
      (fun _ ↦ zero_le_one) hy hleft_mem)
  exact (strictAntiOn_sumOfTranslates_nonSingularSqrtKernel y).antitoneOn
    (nodeInterval_subset_Icc hy j hleft_mem) (nodeInterval_subset_Icc hy j ht)
    (mem_nodeInterval_iff.mp ht).1

/-- Explicit formula for $m_0(\mathbf{y})$ on $\overline{S}_2$ with `nonSingularSqrtKernel` and
`eightSqrtComplField`. -/
theorem intervalMax_nonSingularSqrtKernel_zero {y : Fin 2 → ℝ} (hy : y ∈ closedSimplex 2) :
    intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y 0 =
      ((8 + Real.sqrt (4 + y 0) + Real.sqrt (4 + y 1) : ℝ) : WithBot ℝ) := by
  rw [intervalMax_nonSingularSqrtKernel_eq_eval hy 0, Fin.castSucc_zero, extNode_zero,
    sumOfTranslates_nonSingularSqrtKernel_of_mem_Icc y ⟨le_rfl, zero_le_one⟩]
  congr 1; rw [sub_zero, Real.sqrt_one, mul_one, zero_sub, zero_sub, abs_neg, abs_neg,
    abs_of_nonneg ((mem_closedSimplex_iff.mp hy).1 0).1,
    abs_of_nonneg ((mem_closedSimplex_iff.mp hy).1 1).1, add_comm (y 0) 4, add_comm (y 1) 4]

/-- Explicit formula for $m_1(\mathbf{y})$ on $\overline{S}_2$ with `nonSingularSqrtKernel` and
`eightSqrtComplField`. -/
theorem intervalMax_nonSingularSqrtKernel_one {y : Fin 2 → ℝ} (hy : y ∈ closedSimplex 2) :
    intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y 1 =
      ((8 * Real.sqrt (1 - y 0) + 2 + Real.sqrt (4 + y 1 - y 0) : ℝ) : WithBot ℝ) := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hy
  rw [intervalMax_nonSingularSqrtKernel_eq_eval hy 1,
    show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl,
    extNode_castSucc_succ y 0, sumOfTranslates_nonSingularSqrtKernel_of_mem_Icc y (hbnd 0)]
  congr 1; rw [sub_self, abs_zero, zero_add, real_sqrt_four, ← abs_neg (y 0 - y 1), neg_sub,
    abs_of_nonneg (sub_nonneg.mpr (hmono (by decide))), show y 1 - y 0 + 4 = 4 + y 1 - y 0 by ring]

/-- Explicit formula for $m_2(\mathbf{y})$ on $\overline{S}_2$ with `nonSingularSqrtKernel` and
`eightSqrtComplField`. -/
theorem intervalMax_nonSingularSqrtKernel_two {y : Fin 2 → ℝ} (hy : y ∈ closedSimplex 2) :
    intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y 2 =
      ((8 * Real.sqrt (1 - y 1) + Real.sqrt (4 + y 1 - y 0) + 2 : ℝ) : WithBot ℝ) := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hy
  rw [intervalMax_nonSingularSqrtKernel_eq_eval hy 2,
    show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
    extNode_castSucc_succ y 1, sumOfTranslates_nonSingularSqrtKernel_of_mem_Icc y (hbnd 1)]
  congr 1; rw [abs_of_nonneg (sub_nonneg.mpr (hmono (by decide))), sub_self, abs_zero, zero_add,
    real_sqrt_four, show y 1 - y 0 + 4 = 4 + y 1 - y 0 by ring]

private lemma intervalMax_nonSingularSqrtKernel_antitone {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) :
    Antitone (intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y) :=
  fun i j hij ↦ by
  rw [intervalMax_nonSingularSqrtKernel_eq_eval hy i,
    intervalMax_nonSingularSqrtKernel_eq_eval hy j]
  have hmono := mem_closedSimplex_iff_extNode_mono.mp hy
  exact (strictAntiOn_sumOfTranslates_nonSingularSqrtKernel y).antitoneOn
    ⟨extNode_zero y ▸ hmono (Fin.zero_le _), extNode_last y ▸ hmono (Fin.le_last _)⟩
    ⟨extNode_zero y ▸ hmono (Fin.zero_le _), extNode_last y ▸ hmono (Fin.le_last _)⟩
    (hmono (Fin.castSucc_le_castSucc_iff.mpr hij))

/-- For $\mathbf{y} \in \overline{S}_2$, $\overline{m}(\mathbf{y}) = m_0(\mathbf{y})$ under
`nonSingularSqrtKernel` and `eightSqrtComplField`. -/
theorem maxIntervalMax_nonSingularSqrtKernel {y : Fin 2 → ℝ} (hy : y ∈ closedSimplex 2) :
    maxIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y =
      intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y 0 :=
  le_antisymm (maxIntervalMax_def _ _ _ y ▸ Finset.sup'_le _ _ fun j _ ↦
    intervalMax_nonSingularSqrtKernel_antitone hy (Fin.zero_le j))
    (intervalMax_le_maxIntervalMax _ _ _ y 0)

/-- For $\mathbf{y} \in \overline{S}_2$, $\underline{m}(\mathbf{y}) = m_2(\mathbf{y})$ under
`nonSingularSqrtKernel` and `eightSqrtComplField`. -/
theorem minIntervalMax_nonSingularSqrtKernel {y : Fin 2 → ℝ} (hy : y ∈ closedSimplex 2) :
    minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y =
      intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y 2 :=
  le_antisymm (minIntervalMax_le_intervalMax _ _ _ y 2)
    (minIntervalMax_def _ _ _ y ▸ Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      intervalMax_nonSingularSqrtKernel_antitone hy (Fin.le_last j))

/-- The degenerate origin $(0, 0)$ belongs to $\partial S_2$. -/
theorem zero_mem_degenerateSimplex_two : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ degenerateSimplex 2 := by
  rw [mem_degenerateSimplex_iff, mem_closedSimplex_iff, mem_openSimplex_iff]
  exact ⟨⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, monotone_const⟩, fun h ↦ (lt_irrefl (0 : ℝ)) (h.1 0).1⟩

/-- In $\overline{S}_2$, $(0, 0)$ is the unique equioscillation configuration for
`nonSingularSqrtKernel` and `eightSqrtComplField`. -/
theorem isEquioscillationPoint_nonSingularSqrtKernel_iff {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) :
    IsEquioscillationPoint nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y ↔
      y = fun _ ↦ 0 := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hy
  refine ⟨fun heq ↦ ?_, fun hy0 ↦ ?_⟩
  · have h01 := (isEquioscillationPoint_def _ _ _ y).mp heq 0 1
    have h12 := (isEquioscillationPoint_def _ _ _ y).mp heq 1 2
    rw [intervalMax_nonSingularSqrtKernel_eq_eval hy 0,
      intervalMax_nonSingularSqrtKernel_eq_eval hy 1, Fin.castSucc_zero, extNode_zero,
      show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl,
      extNode_castSucc_succ y 0] at h01
    rw [intervalMax_nonSingularSqrtKernel_eq_eval hy 1,
      intervalMax_nonSingularSqrtKernel_eq_eval hy 2,
      show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl, extNode_castSucc_succ y 0,
      show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
      extNode_castSucc_succ y 1] at h12
    have hy0_eq : y 0 = 0 := (eq_or_lt_of_le (hbnd 0).1).elim Eq.symm fun hlt ↦
      absurd h01.symm ((strictAntiOn_sumOfTranslates_nonSingularSqrtKernel y)
        ⟨le_rfl, zero_le_one⟩ (hbnd 0) hlt).ne
    have hy1_eq : y 1 = y 0 :=
      (eq_or_lt_of_le (hmono (by decide : (0 : Fin 2) ≤ 1))).elim Eq.symm fun hlt ↦
        absurd h12.symm ((strictAntiOn_sumOfTranslates_nonSingularSqrtKernel y)
          (hbnd 0) (hbnd 1) hlt).ne
    ext i; fin_cases i <;> simp [hy0_eq, hy1_eq]
  · subst hy0; let z : Fin 2 → ℝ := fun _ ↦ 0
    have h0 : intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) z 0 =
        ((12 : ℝ) : WithBot ℝ) := by
      rw [intervalMax_nonSingularSqrtKernel_zero hy]; simp [real_sqrt_four]; norm_num
    have h1 : intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) z 1 =
        ((12 : ℝ) : WithBot ℝ) := by
      rw [intervalMax_nonSingularSqrtKernel_one hy]; simp [real_sqrt_four]; norm_num
    have h2' : intervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) z 2 =
        ((12 : ℝ) : WithBot ℝ) := by
      rw [intervalMax_nonSingularSqrtKernel_two hy]; simp [real_sqrt_four]; norm_num
    rw [isEquioscillationPoint_def]
    intro i j; fin_cases i <;> fin_cases j <;> simp [z, h0, h1, h2']

private lemma twelve_le_maxIntervalMax_nonSingularSqrtKernel {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) :
    ((12 : ℝ) : WithBot ℝ) ≤
      maxIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y := by
  obtain ⟨hbnd, _⟩ := mem_closedSimplex_iff.mp hy
  rw [maxIntervalMax_nonSingularSqrtKernel hy, intervalMax_nonSingularSqrtKernel_zero hy,
    WithBot.coe_le_coe]
  linarith [real_sqrt_four ▸ Real.sqrt_le_sqrt (by linarith [(hbnd 0).1] : 4 ≤ 4 + y 0),
    real_sqrt_four ▸ Real.sqrt_le_sqrt (by linarith [(hbnd 1).1] : 4 ≤ 4 + y 1)]

private lemma minIntervalMax_nonSingularSqrtKernel_le_twelve {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) :
    minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y ≤
      ((12 : ℝ) : WithBot ℝ) := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hy
  rw [minIntervalMax_nonSingularSqrtKernel hy, intervalMax_nonSingularSqrtKernel_two hy,
    WithBot.coe_le_coe]
  rcases eq_or_lt_of_le (hbnd 1).1 with hy1_zero | hy1_pos
  · have hy0_zero : y 0 = 0 :=
      le_antisymm ((hmono (by decide : (0 : Fin 2) ≤ 1)).trans hy1_zero.symm.le) (hbnd 0).1
    rw [← hy1_zero, hy0_zero]; simp [real_sqrt_four]; norm_num
  · have hsub1 := four_mul_sub_lt_eight_mul_sqrt_compl le_rfl hy1_pos (hbnd 1).2
    have hsub2 := sqrt_abs_add_four_sub_le hy1_pos.le (c := 0)
    simp only [sub_zero, abs_zero, zero_add, real_sqrt_four, abs_of_pos hy1_pos,
      add_comm (y 1) 4] at hsub2
    simp only [sub_zero, Real.sqrt_one] at hsub1
    linarith [Real.sqrt_le_sqrt (by linarith [(hbnd 0).1] : 4 + y 1 - y 0 ≤ 4 + y 1)]

/-- In $\overline{S}_2$, $\overline{m}(\mathbf{y}) = 12$ holds if and only if
$\mathbf{y} = (0, 0)$. -/
theorem maxIntervalMax_nonSingularSqrtKernel_eq_twelve_iff {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) :
    maxIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y =
      ((12 : ℝ) : WithBot ℝ) ↔ y = fun _ ↦ 0 := by
  obtain ⟨hbnd, _⟩ := mem_closedSimplex_iff.mp hy
  refine ⟨fun heq ↦ ?_, fun hy0 ↦ ?_⟩
  · rw [maxIntervalMax_nonSingularSqrtKernel hy, intervalMax_nonSingularSqrtKernel_zero hy] at heq
    have hreal : 8 + Real.sqrt (4 + y 0) + Real.sqrt (4 + y 1) = 12 := WithBot.coe_inj.mp heq
    have hs0 : 2 ≤ Real.sqrt (4 + y 0) :=
      real_sqrt_four ▸ Real.sqrt_le_sqrt (by linarith [(hbnd 0).1])
    have hs1 : 2 ≤ Real.sqrt (4 + y 1) :=
      real_sqrt_four ▸ Real.sqrt_le_sqrt (by linarith [(hbnd 1).1])
    have hsq0 : (Real.sqrt (4 + y 0)) ^ 2 = 4 + y 0 := Real.sq_sqrt (by linarith [(hbnd 0).1])
    have hsq1 : (Real.sqrt (4 + y 1)) ^ 2 = 4 + y 1 := Real.sq_sqrt (by linarith [(hbnd 1).1])
    ext i; fin_cases i <;> simp <;> nlinarith
  · subst hy0
    rw [maxIntervalMax_nonSingularSqrtKernel hy, intervalMax_nonSingularSqrtKernel_zero hy]
    simp [real_sqrt_four]; norm_num

/-- In $\overline{S}_2$, $\underline{m}(\mathbf{y}) = 12$ holds if and only if
$\mathbf{y} = (0, 0)$. -/
theorem minIntervalMax_nonSingularSqrtKernel_eq_twelve_iff {y : Fin 2 → ℝ}
    (hy : y ∈ closedSimplex 2) :
    minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y =
      ((12 : ℝ) : WithBot ℝ) ↔ y = fun _ ↦ 0 := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hy
  refine ⟨fun heq ↦ ?_, fun hy0 ↦ ?_⟩
  · rw [minIntervalMax_nonSingularSqrtKernel hy, intervalMax_nonSingularSqrtKernel_two hy] at heq
    have hreal : 8 * Real.sqrt (1 - y 1) + Real.sqrt (4 + y 1 - y 0) + 2 = 12 :=
      WithBot.coe_inj.mp heq
    rcases eq_or_lt_of_le (hbnd 1).1 with hy1_zero | hy1_pos
    · have hy0_zero : y 0 = 0 := le_antisymm
        ((hmono (by decide : (0 : Fin 2) ≤ 1)).trans hy1_zero.symm.le) (hbnd 0).1
      ext i; fin_cases i <;> simp [hy0_zero, ← hy1_zero]
    · have hsub1 := four_mul_sub_lt_eight_mul_sqrt_compl le_rfl hy1_pos (hbnd 1).2
      have hsub2 := sqrt_abs_add_four_sub_le hy1_pos.le (c := 0)
      simp only [sub_zero, abs_zero, zero_add, real_sqrt_four, abs_of_pos hy1_pos,
        add_comm (y 1) 4] at hsub2
      simp only [sub_zero, Real.sqrt_one] at hsub1
      linarith [Real.sqrt_le_sqrt (by linarith [(hbnd 0).1] : 4 + y 1 - y 0 ≤ 4 + y 1)]
  · subst hy0
    rw [minIntervalMax_nonSingularSqrtKernel hy, intervalMax_nonSingularSqrtKernel_two hy]
    simp [real_sqrt_four]; norm_num

/-- For `nonSingularSqrtKernel` and `eightSqrtComplField`, $M(\overline{S}_2) = 12$. -/
theorem minimaxVal_nonSingularSqrtKernel_closedSimplex :
    minimaxVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (closedSimplex 2) =
      ((12 : ℝ) : WithBot ℝ) := by
  have h0_mem : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ closedSimplex 2 :=
    degenerateSimplex_subset_closedSimplex 2 zero_mem_degenerateSimplex_two
  rw [minimaxVal_def]; refine le_antisymm ?_ (le_csInf ((nonempty_closedSimplex 2).image _) ?_)
  · exact (maxIntervalMax_nonSingularSqrtKernel_eq_twelve_iff h0_mem).mpr rfl ▸
      csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ h0_mem)
  · rintro _ ⟨y, hy, rfl⟩; exact twelve_le_maxIntervalMax_nonSingularSqrtKernel hy

/-- For `nonSingularSqrtKernel` and `eightSqrtComplField`, $M(S_2) = 12$. -/
theorem minimaxVal_nonSingularSqrtKernel_openSimplex :
    minimaxVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) =
      ((12 : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · cases hm : minimaxVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) with
    | bot => exact bot_le
    | coe M =>
      rw [WithBot.coe_le_coe]; by_contra! hgt
      set δ := min (1 / 3 : ℝ) ((M - 12) / 4)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_lt : 2 * δ < 1 := by linarith [min_le_left (1 / 3 : ℝ) ((M - 12) / 4)]
      let y : Fin 2 → ℝ := ![δ, 2 * δ]
      have hy_open : y ∈ openSimplex 2 := by
        rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i
          · change 0 < δ ∧ δ < 1; exact ⟨hδ_pos, by linarith⟩
          · change 0 < 2 * δ ∧ 2 * δ < 1; exact ⟨by linarith, hδ_lt⟩
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | (change δ < 2 * δ; linarith)
      have hy_cl := openSimplex_subset_closedSimplex 2 hy_open
      have hle : minimaxVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) ≤
          maxIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y := by
        rw [minimaxVal_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hy_open)
      rw [hm, maxIntervalMax_nonSingularSqrtKernel hy_cl,
        intervalMax_nonSingularSqrtKernel_zero hy_cl, WithBot.coe_le_coe] at hle
      have hb1 := sqrt_abs_add_four_sub_le hδ_pos.le (c := 0)
      have hb2 := sqrt_abs_add_four_sub_le (show (0 : ℝ) ≤ 2 * δ by positivity) (c := 0)
      simp only [sub_zero, abs_zero, zero_add, real_sqrt_four, abs_of_pos hδ_pos,
        add_comm δ 4] at hb1
      simp only [sub_zero, abs_zero, zero_add, real_sqrt_four,
        abs_of_pos (by positivity : 0 < 2 * δ), add_comm (2 * δ) 4] at hb2
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      linarith [min_le_right (1 / 3 : ℝ) ((M - 12) / 4)]
  · rw [minimaxVal_def]; refine le_csInf ((nonempty_openSimplex 2).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact twelve_le_maxIntervalMax_nonSingularSqrtKernel (openSimplex_subset_closedSimplex 2 hy)

/-- For `nonSingularSqrtKernel` and `eightSqrtComplField`, $m(\overline{S}_2) = 12$. -/
theorem maximinVal_nonSingularSqrtKernel_closedSimplex :
    maximinVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (closedSimplex 2) =
      ((12 : ℝ) : WithBot ℝ) := by
  have h0_mem : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ closedSimplex 2 :=
    degenerateSimplex_subset_closedSimplex 2 zero_mem_degenerateSimplex_two
  have hbdd : BddAbove
      (minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) '' closedSimplex 2) :=
    ⟨((12 : ℝ) : WithBot ℝ),
      by rintro _ ⟨y, hy, rfl⟩; exact minIntervalMax_nonSingularSqrtKernel_le_twelve hy⟩
  rw [maximinVal_def]; refine le_antisymm (csSup_le' ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; exact minIntervalMax_nonSingularSqrtKernel_le_twelve hy
  · exact (minIntervalMax_nonSingularSqrtKernel_eq_twelve_iff h0_mem).mpr rfl ▸
      le_csSup hbdd (Set.mem_image_of_mem _ h0_mem)

/-- For `nonSingularSqrtKernel` and `eightSqrtComplField`, $m(S_2) = 12$. -/
theorem maximinVal_nonSingularSqrtKernel_openSimplex :
    maximinVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) =
      ((12 : ℝ) : WithBot ℝ) := by
  have hbdd : BddAbove
      (minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) '' openSimplex 2) :=
    ⟨((12 : ℝ) : WithBot ℝ), by
      rintro _ ⟨y, hy, rfl⟩
      exact minIntervalMax_nonSingularSqrtKernel_le_twelve (openSimplex_subset_closedSimplex 2 hy)⟩
  refine le_antisymm ?_ ?_
  · rw [maximinVal_def]; refine csSup_le' ?_
    rintro _ ⟨y, hy, rfl⟩
    exact minIntervalMax_nonSingularSqrtKernel_le_twelve (openSimplex_subset_closedSimplex 2 hy)
  · cases hm : maximinVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) with
    | bot =>
      let y : Fin 2 → ℝ := ![(1 / 4 : ℝ), 1 / 2]
      have hy_open : y ∈ openSimplex 2 := by
        rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i <;> simp [y] <;> norm_num
        · fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢; norm_num
      have hy_cl := openSimplex_subset_closedSimplex 2 hy_open
      have hle : minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y ≤
          maximinVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) := by
        rw [maximinVal_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hy_open)
      rw [hm, minIntervalMax_nonSingularSqrtKernel hy_cl,
        intervalMax_nonSingularSqrtKernel_two hy_cl] at hle
      exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
    | coe M =>
      rw [WithBot.coe_le_coe]; by_contra! hlt
      set δ := min (1 / 4 : ℝ) ((12 - M) / 20)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
      let y : Fin 2 → ℝ := ![δ, 2 * δ]
      have hy_open : y ∈ openSimplex 2 := by
        rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i
          · change 0 < δ ∧ δ < 1; exact ⟨hδ_pos, by linarith⟩
          · change 0 < 2 * δ ∧ 2 * δ < 1; exact ⟨by linarith, by linarith⟩
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | (change δ < 2 * δ; linarith)
      have hy_cl := openSimplex_subset_closedSimplex 2 hy_open
      have hle : minIntervalMax nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) y ≤
          maximinVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) := by
        rw [maximinVal_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hy_open)
      rw [hm, minIntervalMax_nonSingularSqrtKernel hy_cl,
        intervalMax_nonSingularSqrtKernel_two hy_cl, WithBot.coe_le_coe] at hle
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      have hsqrt1 : 1 - 2 * δ ≤ Real.sqrt (1 - 2 * δ) := by
        have hu0 : 0 ≤ 1 - 2 * δ := by linarith
        simpa only [Real.sqrt_sq hu0] using Real.sqrt_le_sqrt (by nlinarith : (1 - 2 * δ) ^ 2 ≤ _)
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (4 + 2 * δ - δ) := by
        calc (2 : ℝ) = Real.sqrt 4 := real_sqrt_four.symm
        _ ≤ Real.sqrt (4 + 2 * δ - δ) := Real.sqrt_le_sqrt (by linarith)
      linarith [min_le_right (1 / 4 : ℝ) ((12 - M) / 20)]

/-- Explicit disproof of $M(S_2) = -4$ for `nonSingularSqrtKernel` and `eightSqrtComplField`
($M(S_2) = 12 \ne -4$). -/
theorem minimaxVal_nonSingularSqrtKernel_openSimplex_ne_neg_four :
    minimaxVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) ≠
      ((-4 : ℝ) : WithBot ℝ) := by
  rw [minimaxVal_nonSingularSqrtKernel_openSimplex]; exact WithBot.coe_inj.not.mpr (by norm_num)

/-- Explicit disproof of $m(S_2) = -4$ for `nonSingularSqrtKernel` and `eightSqrtComplField`
($m(S_2) = 12 \ne -4$). -/
theorem maximinVal_nonSingularSqrtKernel_openSimplex_ne_neg_four :
    maximinVal nonSingularSqrtKernel eightSqrtComplField (fun _ ↦ 1) (openSimplex 2) ≠
      ((-4 : ℝ) : WithBot ℝ) := by
  rw [maximinVal_nonSingularSqrtKernel_openSimplex]; exact WithBot.coe_inj.not.mpr (by norm_num)

/-! ### 2. Necessity of Monotonicity ($n = 1$) -/

/-- The singular, strictly concave, non-monotone kernel
$K(t) = L_{1/10}(t) + 1 - 2 t^2$ in $\underline{\mathbb{R}}$. -/
noncomputable def quadPerturbTruncLogKernel (t : ℝ) : WithBot ℝ :=
  truncLogKernel (1 / 10) t + ((1 - 2 * t ^ 2 : ℝ) : WithBot ℝ)

theorem quadPerturbTruncLogKernel_def (t : ℝ) :
    quadPerturbTruncLogKernel t =
      truncLogKernel (1 / 10) t + ((1 - 2 * t ^ 2 : ℝ) : WithBot ℝ) := by rfl

@[simp, grind =] theorem quadPerturbTruncLogKernel_zero : quadPerturbTruncLogKernel 0 = ⊥ := by
  rw [quadPerturbTruncLogKernel_def, truncLogKernel_zero, WithBot.bot_add]

@[simp] theorem quadPerturbTruncLogKernel_neg (t : ℝ) :
    quadPerturbTruncLogKernel (-t) = quadPerturbTruncLogKernel t := by
  simp [quadPerturbTruncLogKernel_def]

private lemma quadPerturbTruncLogKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    quadPerturbTruncLogKernel t =
      ((min 0 (Real.log (|t| / (1 / 10))) + (1 - 2 * t ^ 2) : ℝ) : WithBot ℝ) := by
  rw [quadPerturbTruncLogKernel_def, truncLogKernel_of_ne_zero ht, ← WithBot.coe_add]

private lemma strictConcaveOn_one_sub_two_sq (s : Set ℝ) (hs : Convex ℝ s) :
    StrictConcaveOn ℝ s (fun t : ℝ ↦ 1 - 2 * t ^ 2) := by
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < 2 * a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos zero_lt_two ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : (1 - 2 * (a * x + b * y) ^ 2) - (a * (1 - 2 * x ^ 2) + b * (1 - 2 * y ^ 2)) =
      2 * a * b * (x - y) ^ 2 := by rw [show b = 1 - a by linarith]; ring
  linarith

/-- `quadPerturbTruncLogKernel` is a kernel function on $[-1, 1]$. -/
theorem isKernelFunction_quadPerturbTruncLogKernel :
    IsKernelFunction quadPerturbTruncLogKernel := by
  have hL := isKernelFunction_truncLogKernel (by norm_num : (0 : ℝ) < 1 / 10)
  have hcont : Continuous (fun t : ℝ ↦ ((1 - 2 * t ^ 2 : ℝ) : WithBot ℝ)) :=
    WithBot.continuous_coe.comp (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_,
    hL.tendsto_zero_left.add hcont.continuousWithinAt,
    hL.tendsto_zero_right.add hcont.continuousWithinAt,
    hL.tendsto_neg_one.add hcont.continuousWithinAt,
    hL.tendsto_one.add hcont.continuousWithinAt⟩
  · rw [quadPerturbTruncLogKernel_of_ne_zero ht.2.ne]; exact WithBot.coe_ne_bot
  · rw [quadPerturbTruncLogKernel_of_ne_zero ht.1.ne']; exact WithBot.coe_ne_bot
  · refine (hL.concaveOn_neg.add
      (strictConcaveOn_one_sub_two_sq _ (convex_Ioo (-1) 0)).concaveOn).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply]
    rw [quadPerturbTruncLogKernel_of_ne_zero ht.2.ne, truncLogKernel_of_ne_zero ht.2.ne,
      realVal_coe, realVal_coe]
  · refine (hL.concaveOn_pos.add
      (strictConcaveOn_one_sub_two_sq _ (convex_Ioo 0 1)).concaveOn).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply]
    rw [quadPerturbTruncLogKernel_of_ne_zero ht.1.ne', truncLogKernel_of_ne_zero ht.1.ne',
      realVal_coe, realVal_coe]

/-- `quadPerturbTruncLogKernel` is a strictly concave kernel function. -/
theorem isStrictlyConcaveKernel_quadPerturbTruncLogKernel :
    IsStrictlyConcaveKernel quadPerturbTruncLogKernel := by
  have hL := isKernelFunction_truncLogKernel (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨isKernelFunction_quadPerturbTruncLogKernel, ?_, ?_⟩
  · refine (hL.concaveOn_neg.add_strictConcaveOn
      (strictConcaveOn_one_sub_two_sq _ (convex_Ioo (-1) 0))).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply]
    rw [quadPerturbTruncLogKernel_of_ne_zero ht.2.ne, truncLogKernel_of_ne_zero ht.2.ne,
      realVal_coe, realVal_coe]
  · refine (hL.concaveOn_pos.add_strictConcaveOn
      (strictConcaveOn_one_sub_two_sq _ (convex_Ioo 0 1))).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply]
    rw [quadPerturbTruncLogKernel_of_ne_zero ht.1.ne', truncLogKernel_of_ne_zero ht.1.ne',
      realVal_coe, realVal_coe]

/-- `quadPerturbTruncLogKernel` is singular ($K(0) = \bot$). -/
theorem isSingularKernel_quadPerturbTruncLogKernel :
    IsSingularKernel quadPerturbTruncLogKernel :=
  ⟨isKernelFunction_quadPerturbTruncLogKernel, quadPerturbTruncLogKernel_zero⟩

private lemma quadPerturbTruncLogKernel_of_ge_one_tenth {t : ℝ} (ht : 1 / 10 ≤ |t|) :
    quadPerturbTruncLogKernel t = ((1 - 2 * t ^ 2 : ℝ) : WithBot ℝ) := by
  have hlog : 0 ≤ Real.log (|t| / (1 / 10)) :=
    Real.log_nonneg ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 10)).mpr (by linarith))
  rw [quadPerturbTruncLogKernel_of_ne_zero (abs_pos.mp (by linarith)), min_eq_left hlog, zero_add]

/-- `quadPerturbTruncLogKernel` is not monotone on $(0, 1)$. -/
theorem not_isMonotoneKernel_quadPerturbTruncLogKernel :
    ¬ IsMonotoneKernel quadPerturbTruncLogKernel := fun hM ↦ by
  have hle := hM.monotoneOn_pos (show (1 / 5 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (by norm_num)
  rw [quadPerturbTruncLogKernel_of_ge_one_tenth (by norm_num),
    quadPerturbTruncLogKernel_of_ge_one_tenth (by norm_num), WithBot.coe_le_coe] at hle
  norm_num at hle

/-- `quadPerturbTruncLogKernel` is not strictly monotone. -/
theorem not_isStrictlyMonotoneKernel_quadPerturbTruncLogKernel :
    ¬ IsStrictlyMonotoneKernel quadPerturbTruncLogKernel :=
  fun hSM ↦ not_isMonotoneKernel_quadPerturbTruncLogKernel hSM.isMonotoneKernel

/-- The square-root external field $J(t) = \sqrt{t}$ on $[0, 1]$, extended by $\bot$ outside
$[0, 1]$. -/
noncomputable def sqrtField (t : ℝ) : WithBot ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt t : WithBot ℝ) else ⊥

theorem sqrtField_def (t : ℝ) :
    sqrtField t = if t ∈ Set.Icc (0 : ℝ) 1 then (Real.sqrt t : WithBot ℝ) else ⊥ := by rfl

/-- On $[0, 1]$, `sqrtField t` equals $\uparrow(\sqrt{t})$. -/
theorem sqrtField_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sqrtField t = ((Real.sqrt t : ℝ) : WithBot ℝ) := by simp [sqrtField_def, ht]

@[simp, grind =] theorem sqrtField_zero : sqrtField 0 = 0 := by
  rw [sqrtField_of_mem_Icc ⟨le_rfl, zero_le_one⟩, Real.sqrt_zero]; rfl

@[simp, grind =] theorem sqrtField_one : sqrtField 1 = 1 := by
  rw [sqrtField_of_mem_Icc ⟨zero_le_one, le_rfl⟩, Real.sqrt_one]; rfl

/-- `sqrtField` is upper semicontinuous on $[0, 1]$. -/
theorem upperSemicontinuousOn_sqrtField :
    UpperSemicontinuousOn sqrtField (Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ((Real.sqrt t : ℝ) : WithBot ℝ)) (Set.Icc (0 : ℝ) 1) :=
    (WithBot.continuous_coe.comp Real.continuous_sqrt).continuousOn
  exact (hcont.congr fun _ ht ↦ sqrtField_of_mem_Icc ht).upperSemicontinuousOn

/-- `sqrtField` is an admissible $1$-field function. -/
theorem isFieldFunction_sqrtField : IsFieldFunction 1 sqrtField :=
  isFieldFunction_of_forall_mem_Icc_ne_bot upperSemicontinuousOn_sqrtField
    fun _ ht ↦ sqrtField_of_mem_Icc ht ▸ WithBot.coe_ne_bot

/-- The degenerate node $(0)$ belongs to $\partial S_1$. -/
theorem zero_mem_degenerateSimplex_one : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ degenerateSimplex 1 := by
  rw [mem_degenerateSimplex_iff, mem_closedSimplex_iff, mem_openSimplex_iff]
  exact ⟨⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, monotone_const⟩, fun h ↦ (lt_irrefl (0 : ℝ)) (h.1 0).1⟩

/-- At $\mathbf{y}_0 = (0) \in \partial S_1$, the degenerate interval $I_0(\mathbf{y}_0) = [0, 0]$
has interval maximum $m_0(\mathbf{y}_0) = \bot$. -/
theorem intervalMax_quadPerturbTruncLogKernel_zero_zero :
    intervalMax quadPerturbTruncLogKernel sqrtField (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 0 = ⊥ :=
  isSingularKernel_quadPerturbTruncLogKernel.intervalMax_eq_bot_of_extNode_eq sqrtField
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) (by
      rw [Fin.castSucc_zero, extNode_zero,
        show (0 : Fin 2).succ = (0 : Fin 1).castSucc.succ from rfl, extNode_castSucc_succ])

/-- At $\mathbf{y}_0 = (0) \in \partial S_1$, $m_1(\mathbf{y}_0) = F(\mathbf{y}_0, 1/4) = 11/8$. -/
theorem intervalMax_quadPerturbTruncLogKernel_zero_one :
    intervalMax quadPerturbTruncLogKernel sqrtField (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 1 =
      ((11 / 8 : ℝ) : WithBot ℝ) := by
  have hy0_cl : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ closedSimplex 1 :=
    degenerateSimplex_subset_closedSimplex 1 zero_mem_degenerateSimplex_one
  have hI1 : nodeInterval (fun _ : Fin 1 ↦ (0 : ℝ)) 1 = Set.Icc (0 : ℝ) 1 :=
    nodeInterval_last_of_pos zero_lt_one (fun _ ↦ 0)
  refine le_antisymm (intervalMax_le fun t ht ↦ ?_) ?_
  · rw [hI1] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one,
    posMulWithBot_one,
        sub_zero, quadPerturbTruncLogKernel_zero, WithBot.add_bot]; exact bot_le
    · rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one,
    posMulWithBot_one,
        sub_zero, sqrtField_of_mem_Icc ht, quadPerturbTruncLogKernel_of_ne_zero ht_pos.ne',
        ← WithBot.coe_add, WithBot.coe_le_coe]
      set u := Real.sqrt t
      have ht2 : t ^ 2 = u ^ 4 := by rw [← Real.sq_sqrt ht.1]; ring
      have hmin : min (0 : ℝ) (Real.log (|t| / (1 / 10))) ≤ 0 := min_le_left _ _
      have hid : 11 / 8 - (u + 1 - 2 * u ^ 4) =
          (2 * u - 1) ^ 2 * ((2 * u + 1) ^ 2 + 2) / 8 := by ring
      linarith [show 0 ≤ (2 * u - 1) ^ 2 * ((2 * u + 1) ^ 2 + 2) / 8 by positivity]
  · refine le_trans ?_ (le_intervalMax isKernelFunction_quadPerturbTruncLogKernel
      isFieldFunction_sqrtField (fun _ ↦ zero_le_one) hy0_cl
      (by rw [hI1]; norm_num : (1 / 4 : ℝ) ∈ _))
    rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      sub_zero, sqrtField_of_mem_Icc (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1),
      quadPerturbTruncLogKernel_of_ge_one_tenth (by norm_num : (1 / 10 : ℝ) ≤ |1 / 4|),
      ← WithBot.coe_add, WithBot.coe_le_coe,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

/-- At $\mathbf{y}_0 = (0) \in \partial S_1$, $\overline{m}(\mathbf{y}_0) = 11/8$. -/
theorem maxIntervalMax_quadPerturbTruncLogKernel_zero :
    maxIntervalMax quadPerturbTruncLogKernel sqrtField (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) =
      ((11 / 8 : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_
    (intervalMax_quadPerturbTruncLogKernel_zero_one ▸ intervalMax_le_maxIntervalMax _ _ _ _ 1)
  rw [maxIntervalMax_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
  fin_cases j <;> simp [intervalMax_quadPerturbTruncLogKernel_zero_zero,
    intervalMax_quadPerturbTruncLogKernel_zero_one]

/-- The degenerate point $(0) \in \partial S_1$ does not equioscillate under
`quadPerturbTruncLogKernel` and `sqrtField`. -/
theorem not_isEquioscillationPoint_quadPerturbTruncLogKernel_zero :
    ¬ IsEquioscillationPoint quadPerturbTruncLogKernel sqrtField (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ 0) := fun heq ↦ by
  have h01 := (isEquioscillationPoint_def _ _ _ _).mp heq 0 1
  rw [intervalMax_quadPerturbTruncLogKernel_zero_zero,
    intervalMax_quadPerturbTruncLogKernel_zero_one] at h01
  exact WithBot.coe_ne_bot h01.symm

/-- Every node $\mathbf{y} \in \overline{S}_1 \setminus \{(0)\}$ strictly exceeds $11/8$ in
$\overline{m}(\mathbf{y})$ under `quadPerturbTruncLogKernel` and `sqrtField`. -/
theorem lt_maxIntervalMax_quadPerturbTruncLogKernel_of_ne_zero {y : Fin 1 → ℝ}
    (hy : y ∈ closedSimplex 1) (hne : y ≠ fun _ ↦ 0) :
    ((11 / 8 : ℝ) : WithBot ℝ) <
      maxIntervalMax quadPerturbTruncLogKernel sqrtField (fun _ ↦ 1) y := by
  have hy0_mem : 0 ≤ y 0 ∧ y 0 ≤ 1 := (mem_closedSimplex_iff.mp hy).1 0
  have hy0_pos : 0 < y 0 := lt_of_le_of_ne hy0_mem.1 fun h ↦
    hne (by ext i; fin_cases i; exact h.symm)
  rw [maxIntervalMax_eq_sSup_Icc isKernelFunction_quadPerturbTruncLogKernel
    isFieldFunction_sqrtField (fun _ ↦ zero_le_one) hy]
  have hbdd := bddAbove_sumOfTranslates_subset_Icc isKernelFunction_quadPerturbTruncLogKernel
    isFieldFunction_sqrtField (fun (_ : Fin 1) ↦ zero_le_one) hy Subset.rfl
  have h12 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hhalf : y 0 ≤ 1 / 2
  · have ht : y 0 + 1 / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine lt_of_lt_of_le ?_ (le_csSup hbdd (Set.mem_image_of_mem _ ht))
    rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      add_sub_cancel_left, sqrtField_of_mem_Icc ht,
      quadPerturbTruncLogKernel_of_ge_one_tenth (by norm_num : (1 / 10 : ℝ) ≤ |1 / 4|),
      ← WithBot.coe_add, WithBot.coe_lt_coe]
    linarith [h12 ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith : 1 / 4 < y 0 + 1 / 4)]
  · push Not at hhalf
    have ht : y 0 - 1 / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy0_mem.2]⟩
    refine lt_of_lt_of_le ?_ (le_csSup hbdd (Set.mem_image_of_mem _ ht))
    rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      show y 0 - 1 / 4 - y 0 = -(1 / 4) by ring, quadPerturbTruncLogKernel_neg,
      sqrtField_of_mem_Icc ht,
      quadPerturbTruncLogKernel_of_ge_one_tenth (by norm_num : (1 / 10 : ℝ) ≤ |1 / 4|),
      ← WithBot.coe_add, WithBot.coe_lt_coe]
    linarith [h12 ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith : 1 / 4 < y 0 - 1 / 4)]

/-- For `quadPerturbTruncLogKernel` and `sqrtField`, $M(\overline{S}_1) = 11/8$. -/
theorem minimaxVal_quadPerturbTruncLogKernel_closedSimplex :
    minimaxVal quadPerturbTruncLogKernel sqrtField (fun _ : Fin 1 ↦ 1) (closedSimplex 1) =
      ((11 / 8 : ℝ) : WithBot ℝ) := by
  have hy0_cl : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ closedSimplex 1 :=
    degenerateSimplex_subset_closedSimplex 1 zero_mem_degenerateSimplex_one
  rw [minimaxVal_def]; refine le_antisymm ?_ (le_csInf ((nonempty_closedSimplex 1).image _) ?_)
  · exact maxIntervalMax_quadPerturbTruncLogKernel_zero ▸
      csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hy0_cl)
  · rintro _ ⟨y, hy, rfl⟩
    by_cases h : y = fun _ ↦ 0
    · subst h; exact maxIntervalMax_quadPerturbTruncLogKernel_zero.ge
    · exact (lt_maxIntervalMax_quadPerturbTruncLogKernel_of_ne_zero hy h).le

/-- For `quadPerturbTruncLogKernel` and `sqrtField`, $M(S_1) = 11/8$. -/
theorem minimaxVal_quadPerturbTruncLogKernel_openSimplex :
    minimaxVal quadPerturbTruncLogKernel sqrtField (fun _ : Fin 1 ↦ 1) (openSimplex 1) =
      ((11 / 8 : ℝ) : WithBot ℝ) := by
  rw [minimaxVal_openSimplex_eq_closedSimplex isSingularKernel_quadPerturbTruncLogKernel
    isFieldFunction_sqrtField (fun _ ↦ zero_lt_one),
    minimaxVal_quadPerturbTruncLogKernel_closedSimplex]

/-- In $\overline{S}_1$, $\overline{m}(\mathbf{y}) = M(S_1)$ holds if and only if
$\mathbf{y} = (0) \in \partial S_1$ (and hence for no point in $S_1$). -/
theorem maxIntervalMax_quadPerturbTruncLogKernel_eq_minimaxVal_iff {y : Fin 1 → ℝ}
    (hy : y ∈ closedSimplex 1) :
    maxIntervalMax quadPerturbTruncLogKernel sqrtField (fun _ ↦ 1) y =
      minimaxVal quadPerturbTruncLogKernel sqrtField (fun _ ↦ 1) (openSimplex 1) ↔
      y = fun _ ↦ 0 := by
  rw [minimaxVal_quadPerturbTruncLogKernel_openSimplex]
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ maxIntervalMax_quadPerturbTruncLogKernel_zero⟩
  by_contra hne; exact (lt_maxIntervalMax_quadPerturbTruncLogKernel_of_ne_zero hy hne).ne' heq

/-! ### 3. Necessity of Strict Monotonicity and Strict Concavity -/

private lemma truncLogKernel_eq_zero_of_le {a t : ℝ} (ha : 0 < a) (hat : a ≤ |t|) :
    truncLogKernel a t = 0 := by
  have ht_ne : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le ha hat)
  rw [truncLogKernel_of_ne_zero ht_ne, min_eq_left (Real.log_nonneg ((one_le_div ha).mpr hat))]; rfl

private lemma truncLogKernel_nonpos (a t : ℝ) : truncLogKernel a t ≤ 0 := by
  by_cases ht : t = 0
  · subst ht; rw [truncLogKernel_zero]; exact bot_le
  · rw [truncLogKernel_of_ne_zero ht]; exact WithBot.coe_le_coe.mpr (min_le_left 0 _)

/-- For $a \in (0, 1)$, `truncLogKernel a` is not strictly monotone on $(0, 1]$. -/
theorem not_isStrictlyMonotoneKernel_truncLogKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ IsStrictlyMonotoneKernel (truncLogKernel a) := fun hSM ↦ by
  set u := (2 * a + 1) / 3; set v := (a + 2) / 3
  have hu : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hv : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hlt := hSM.strictMonoOn_pos hu hv (by dsimp [u, v]; linarith)
  rw [truncLogKernel_eq_zero_of_le ha0 (by rw [abs_of_pos hu.1]; dsimp [u]; linarith),
    truncLogKernel_eq_zero_of_le ha0 (by rw [abs_of_pos hv.1]; dsimp [v]; linarith)] at hlt
  exact lt_irrefl 0 hlt

/-- For $a \in (0, 1)$, `truncLogKernel a` is not strictly concave on $(0, 1)$. -/
theorem not_isStrictlyConcaveKernel_truncLogKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ IsStrictlyConcaveKernel (truncLogKernel a) :=
  fun hSC ↦ not_isStrictlyMonotoneKernel_truncLogKernel ha0 ha1
    (hSC.isStrictlyMonotoneKernel (isMonotoneKernel_truncLogKernel ha0))

/-- Characteristic external field of $[b, 1]$ on $[0, 1]$, taking value $1$ on $[b, 1] \cap [0, 1]$,
$0$ on $[0, b) \cap [0, 1]$, and $\bot$ outside $[0, 1]$. -/
noncomputable def stepRightField (b : ℝ) (t : ℝ) : WithBot ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (if b ≤ t then (1 : WithBot ℝ) else 0) else ⊥

theorem stepRightField_def (b t : ℝ) :
    stepRightField b t =
      if t ∈ Set.Icc (0 : ℝ) 1 then (if b ≤ t then (1 : WithBot ℝ) else 0) else ⊥ := by rfl

/-- On $[0, 1]$, `stepRightField b t` equals $1$ if $b \le t$ and $0$ otherwise. -/
theorem stepRightField_of_mem_Icc {b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    stepRightField b t = if b ≤ t then (1 : WithBot ℝ) else 0 := by simp [stepRightField_def, ht]

/-- For every $b \in \mathbb{R}$, `stepRightField b` is upper semicontinuous on $[0, 1]$. -/
theorem upperSemicontinuousOn_stepRightField (b : ℝ) :
    UpperSemicontinuousOn (stepRightField b) (Set.Icc (0 : ℝ) 1) := by
  intro t ht c hc
  rw [stepRightField_of_mem_Icc ht] at hc
  by_cases hbt : b ≤ t
  · simp only [hbt, ↓reduceIte] at hc
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [stepRightField_of_mem_Icc hs]; split_ifs
    · exact hc
    · exact (WithBot.coe_lt_coe.mpr zero_lt_one).trans hc
  · have htb : t < b := not_le.mp hbt
    simp only [hbt, ↓reduceIte] at hc
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htb)] with s hs hsb
    rw [stepRightField_of_mem_Icc hs, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hsb)]
    exact hc

/-- For every $n \in \mathbb{N}$ and $b \in \mathbb{R}$, `stepRightField b` is an admissible
$n$-field function. -/
theorem isFieldFunction_stepRightField (n : ℕ) (b : ℝ) :
    IsFieldFunction n (stepRightField b) :=
  isFieldFunction_of_forall_mem_Icc_ne_bot (upperSemicontinuousOn_stepRightField b) fun t ht ↦ by
    rw [stepRightField_of_mem_Icc ht]; split_ifs <;> exact WithBot.coe_ne_bot

private lemma lt_one_sub_div_exp_of_lt {a : ℝ} (hae : a < Real.exp 1 / (1 + Real.exp 1)) :
    a < 1 - a / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : a * (1 + Real.exp 1) < Real.exp 1 := (lt_div_iff₀ (by positivity)).mp hae
  have hlt : (a / Real.exp 1 + a) * Real.exp 1 < 1 * Real.exp 1 := by
    rw [add_mul, div_mul_cancel₀ a he.ne', one_mul]; linarith [mul_add a 1 (Real.exp 1)]
  linarith [lt_of_mul_lt_mul_right hlt he.le]

private lemma one_sub_div_exp_lt_one {a : ℝ} (ha : 0 < a) : 1 - a / Real.exp 1 < 1 := by
  have hpos : 0 < a / Real.exp 1 := div_pos ha (Real.exp_pos 1); linarith

/-- Exact formula for $m_0(\mathbf{x})$ on $\overline{S}_1$ with `truncLogKernel a` and
`stepRightField b`: $m_0(\mathbf{x}) = L_a(x_0)$. -/
theorem intervalMax_truncLogKernel_stepRightField_zero {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1)) (hab : 1 - a / Real.exp 1 < b)
    {x : Fin 1 → ℝ} (hx : x ∈ closedSimplex 1) :
    intervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x 0 =
      truncLogKernel a (x 0) := by
  have hab' : a < b := (lt_one_sub_div_exp_of_lt hae).trans hab
  have hb0 : 0 < b := ha.trans hab'
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := (mem_closedSimplex_iff.mp hx).1 0
  have hI0 : nodeInterval x 0 = Set.Icc 0 (x 0) := nodeInterval_zero_of_pos zero_lt_one x
  have heval0 : sumOfTranslates (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x 0 =
      truncLogKernel a (x 0) := by
    rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      stepRightField_of_mem_Icc ⟨le_rfl, zero_le_one⟩,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hb0)), zero_add, zero_sub,
      truncLogKernel_neg]
  refine le_antisymm (intervalMax_le fun t ht ↦ ?_)
    (heval0 ▸ le_intervalMax (isKernelFunction_truncLogKernel ha)
      (isFieldFunction_stepRightField 1 b) (fun _ ↦ zero_le_one) hx
      (by rw [hI0]; exact ⟨le_rfl, hx0.1⟩))
  rw [hI0] at ht
  rcases eq_or_lt_of_le ht.2 with rfl | htx
  · rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      sub_self, truncLogKernel_zero, WithBot.add_bot]; exact bot_le
  · rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      stepRightField_of_mem_Icc ⟨ht.1, ht.2.trans hx0.2⟩]
    by_cases hxa : x 0 < a
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht.2.trans_lt (hxa.trans hab')))),
        zero_add, ← truncLogKernel_neg a (x 0)]
      exact (isMonotoneKernel_truncLogKernel ha).antitoneOn_Icc_neg
        ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
        ⟨by linarith [ht.1, hx0.2], by linarith [htx]⟩ (by linarith [ht.1])
    · push Not at hxa
      have hKx0 : truncLogKernel a (x 0) = 0 :=
        truncLogKernel_eq_zero_of_le ha (by rw [abs_of_nonneg hx0.1]; exact hxa)
      rw [hKx0]; split_ifs with hbt
      · have hsub_pos : 0 < x 0 - t := sub_pos.mpr htx
        have hlt_exp : (x 0 - t) / a < Real.exp (-1) := by
          have h1 : (x 0 - t) / a < (a / Real.exp 1) / a :=
            div_lt_div_of_pos_right (by linarith [hx0.2]) ha
          exact h1.trans_eq (by rw [Real.exp_neg]; field_simp [ha.ne'])
        have hlog_lt : Real.log ((x 0 - t) / a) < -1 :=
          (Real.log_lt_log (div_pos hsub_pos ha) hlt_exp).trans_eq (Real.log_exp (-1))
        have habs : |t - x 0| = x 0 - t := by rw [← abs_neg, neg_sub, abs_of_pos hsub_pos]
        rw [truncLogKernel_of_ne_zero (sub_ne_zero.mpr htx.ne), habs]
        change ((1 : ℝ) : WithBot ℝ) + _ ≤ ((0 : ℝ) : WithBot ℝ)
        rw [← WithBot.coe_add, WithBot.coe_le_coe]
        linarith [min_le_right (0 : ℝ) (Real.log ((x 0 - t) / a))]
      · rw [zero_add]; exact truncLogKernel_nonpos a (t - x 0)

/-- Exact formula for $m_1(\mathbf{x})$ on $\overline{S}_1$ with `truncLogKernel a` and
`stepRightField b`: $m_1(\mathbf{x}) = 1 + L_a(1 - x_0)$. -/
theorem intervalMax_truncLogKernel_stepRightField_one {a b : ℝ}
    (ha : 0 < a) (hb1 : b ≤ 1) {x : Fin 1 → ℝ} (hx : x ∈ closedSimplex 1) :
    intervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x 1 =
      1 + truncLogKernel a (1 - x 0) := by
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := (mem_closedSimplex_iff.mp hx).1 0
  have hI1 : nodeInterval x 1 = Set.Icc (x 0) 1 := nodeInterval_last_of_pos zero_lt_one x
  have heval1 : sumOfTranslates (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x 1 =
      1 + truncLogKernel a (1 - x 0) := by
    rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
      stepRightField_of_mem_Icc ⟨zero_le_one, le_rfl⟩, ite_eq_left_iff.mpr fun h ↦ absurd hb1 h]
  refine le_antisymm (intervalMax_le fun t ht ↦ ?_)
    (heval1 ▸ le_intervalMax (isKernelFunction_truncLogKernel ha)
      (isFieldFunction_stepRightField 1 b) (fun _ ↦ zero_le_one) hx
      (by rw [hI1]; exact ⟨hx0.2, le_rfl⟩))
  rw [hI1] at ht
  rw [sumOfTranslates_def, pureSumOfTranslates_def, Fin.sum_univ_one, posMulWithBot_one,
    stepRightField_of_mem_Icc ⟨hx0.1.trans ht.1, ht.2⟩]
  have hJ_le : (if b ≤ t then (1 : WithBot ℝ) else 0) ≤ 1 := by
    split_ifs <;> [exact le_rfl; exact WithBot.coe_le_coe.mpr zero_le_one]
  exact add_le_add hJ_le ((isMonotoneKernel_truncLogKernel ha).monotoneOn_Icc_pos
    ⟨by linarith [ht.1], by linarith [hx0.1, ht.2]⟩
    ⟨by linarith [hx0.2], by linarith [hx0.1]⟩ (by linarith [ht.2]))

private lemma truncLogKernel_eq_zero_iff_of_nonneg {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    truncLogKernel a s = 0 ↔ a ≤ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [truncLogKernel_zero]
    exact ⟨fun h ↦ absurd h WithBot.bot_ne_zero, fun h ↦ absurd h (not_le.mpr ha)⟩
  · rw [truncLogKernel_of_ne_zero hs_pos.ne', abs_of_pos hs_pos]
    change ((min 0 (Real.log (s / a)) : ℝ) : WithBot ℝ) = ((0 : ℝ) : WithBot ℝ) ↔ a ≤ s
    rw [WithBot.coe_inj, min_eq_left_iff, Real.log_nonneg_iff (div_pos hs_pos ha), one_le_div ha]

private lemma one_add_truncLogKernel_eq_zero_iff_of_nonneg {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    1 + truncLogKernel a s = 0 ↔ s = a / Real.exp 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [truncLogKernel_zero, WithBot.add_bot]
    exact ⟨fun h ↦ absurd h WithBot.bot_ne_zero,
      fun h ↦ absurd h.symm (div_pos ha (Real.exp_pos 1)).ne'⟩
  · rw [truncLogKernel_of_ne_zero hs_pos.ne', abs_of_pos hs_pos]
    change ((1 : ℝ) : WithBot ℝ) + _ = ((0 : ℝ) : WithBot ℝ) ↔ _
    rw [← WithBot.coe_add, WithBot.coe_inj]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hlog : Real.log (s / a) = -1 := by
        rcases min_cases (0 : ℝ) (Real.log (s / a)) with ⟨h0, _⟩ | ⟨h1, _⟩ <;> linarith
      have hexp : s / a = Real.exp (-1) := Real.log_injOn_pos (div_pos hs_pos ha)
        (Real.exp_pos (-1)) (hlog.trans (Real.log_exp (-1)).symm)
      rw [Real.exp_neg, div_eq_iff ha.ne'] at hexp; rw [hexp, inv_mul_eq_div]
    · subst h
      rw [show (a / Real.exp 1) / a = Real.exp (-1) by rw [Real.exp_neg]; field_simp [ha.ne'],
        Real.log_exp]
      norm_num

private lemma zero_le_one_add_truncLogKernel_iff_of_nonneg {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    0 ≤ 1 + truncLogKernel a s ↔ a / Real.exp 1 ≤ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [truncLogKernel_zero, WithBot.add_bot]
    exact ⟨fun h ↦ absurd (le_bot_iff.mp h) WithBot.zero_ne_bot,
      fun h ↦ absurd h (not_le.mpr (div_pos ha (Real.exp_pos 1)))⟩
  · rw [truncLogKernel_of_ne_zero hs_pos.ne', abs_of_pos hs_pos]
    change ((0 : ℝ) : WithBot ℝ) ≤ ((1 : ℝ) : WithBot ℝ) + _ ↔ _
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    have hmin_iff : 0 ≤ 1 + min (0 : ℝ) (Real.log (s / a)) ↔ -1 ≤ Real.log (s / a) :=
      ⟨fun h ↦ by linarith [min_le_right (0 : ℝ) (Real.log (s / a))],
        fun h ↦ by linarith [le_min (by norm_num : (-1 : ℝ) ≤ 0) h]⟩
    rw [hmin_iff, Real.le_log_iff_exp_le (div_pos hs_pos ha), Real.exp_neg, le_div_iff₀ ha,
      inv_mul_eq_div]

/-- For $\mathbf{x} \in \overline{S}_1$, $\mathbf{m}(\mathbf{x}) = (0, 0)$ holds if and only if
$x_0 = 1 - a / e$. -/
theorem intervalMaxVec_truncLogKernel_stepRightField_eq_zero_iff {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1)
    {x : Fin 1 → ℝ} (hx : x ∈ closedSimplex 1) :
    intervalMaxVec (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x = ![0, 0] ↔
      x = fun _ ↦ 1 - a / Real.exp 1 := by
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := (mem_closedSimplex_iff.mp hx).1 0
  have ha_lt := lt_one_sub_div_exp_of_lt hae
  refine ⟨fun heq ↦ ?_, fun hx_eq ↦ ?_⟩
  · have h1 := congr_fun heq 1
    rw [intervalMaxVec_apply, intervalMax_truncLogKernel_stepRightField_one ha hb1.le hx] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hs := (one_add_truncLogKernel_eq_zero_iff_of_nonneg ha (sub_nonneg.mpr hx0.2)).mp h1
    ext i; fin_cases i; exact (by linarith : x 0 = 1 - a / Real.exp 1)
  · subst hx_eq; have hx_cl : (fun _ : Fin 1 ↦ 1 - a / Real.exp 1) ∈ closedSimplex 1 := hx
    ext j; fin_cases j
    · simp only [Fin.zero_eta, intervalMaxVec_apply, Matrix.cons_val_zero,
        intervalMax_truncLogKernel_stepRightField_zero ha hae hab hx_cl]
      exact (truncLogKernel_eq_zero_iff_of_nonneg ha (by linarith)).mpr ha_lt.le
    · simp only [Fin.mk_one, intervalMaxVec_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        intervalMax_truncLogKernel_stepRightField_one ha hb1.le hx_cl]
      exact (one_add_truncLogKernel_eq_zero_iff_of_nonneg ha
        (by linarith [div_pos ha (Real.exp_pos 1)])).mpr (by ring)

/-- In $\overline{S}_1$, $\mathbf{x} = (1 - a / e)$ is the unique equioscillation point for
`truncLogKernel a` and `stepRightField b`. -/
theorem isEquioscillationPoint_truncLogKernel_stepRightField_iff {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1)
    {x : Fin 1 → ℝ} (hx : x ∈ closedSimplex 1) :
    IsEquioscillationPoint (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x ↔
      x = fun _ ↦ 1 - a / Real.exp 1 := by
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := (mem_closedSimplex_iff.mp hx).1 0
  have ha_lt := lt_one_sub_div_exp_of_lt hae
  refine ⟨fun heq ↦ ?_, fun hx_eq ↦ ?_⟩
  · have h01 := (isEquioscillationPoint_def _ _ _ x).mp heq 0 1
    rw [intervalMax_truncLogKernel_stepRightField_zero ha hae hab hx,
      intervalMax_truncLogKernel_stepRightField_one ha hb1.le hx] at h01
    have hm1_le : 1 + truncLogKernel a (1 - x 0) ≤ 0 := h01 ▸ truncLogKernel_nonpos a (x 0)
    by_cases hle : x 0 ≤ 1 - a / Real.exp 1
    · have hm1_ge : 0 ≤ 1 + truncLogKernel a (1 - x 0) :=
        (zero_le_one_add_truncLogKernel_iff_of_nonneg ha (sub_nonneg.mpr hx0.2)).mpr (by linarith)
      have hs := (one_add_truncLogKernel_eq_zero_iff_of_nonneg ha (sub_nonneg.mpr hx0.2)).mp
        (le_antisymm hm1_le hm1_ge)
      ext i; fin_cases i; exact (by linarith : x 0 = 1 - a / Real.exp 1)
    · push Not at hle
      have hm0_zero : truncLogKernel a (x 0) = 0 :=
        (truncLogKernel_eq_zero_iff_of_nonneg ha hx0.1).mpr (ha_lt.trans hle).le
      have hs := (one_add_truncLogKernel_eq_zero_iff_of_nonneg ha (sub_nonneg.mpr hx0.2)).mp
        (h01.symm.trans hm0_zero)
      linarith
  · have hvec := (intervalMaxVec_truncLogKernel_stepRightField_eq_zero_iff ha hae hab hb1 hx).mpr
      hx_eq
    rw [isEquioscillationPoint_def]; intro i j
    have hi := congr_fun hvec i; have hj := congr_fun hvec j
    rw [intervalMaxVec_apply] at hi hj; fin_cases i <;> fin_cases j <;> simp_all

/-- For $\mathbf{x} \in \overline{S}_1$, $\underline{m}(\mathbf{x}) = 0$ holds if and only if
$a \le x_0 \le 1 - a / e$. -/
theorem minIntervalMax_truncLogKernel_stepRightField_eq_zero_iff {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1)
    {x : Fin 1 → ℝ} (hx : x ∈ closedSimplex 1) :
    minIntervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x = 0 ↔
      a ≤ x 0 ∧ x 0 ≤ 1 - a / Real.exp 1 := by
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := (mem_closedSimplex_iff.mp hx).1 0
  have hm0 := intervalMax_truncLogKernel_stepRightField_zero ha hae hab hx
  have hm1 := intervalMax_truncLogKernel_stepRightField_one ha hb1.le hx
  have hle0 : minIntervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x ≤ 0 :=
    (minIntervalMax_le_intervalMax _ _ _ x 0).trans (hm0 ▸ truncLogKernel_nonpos a (x 0))
  refine ⟨fun heq ↦ ?_, fun ⟨hax, hxe⟩ ↦ le_antisymm hle0 ?_⟩
  · have h0 : 0 ≤ truncLogKernel a (x 0) :=
      heq ▸ hm0 ▸ minIntervalMax_le_intervalMax _ _ _ x 0
    have h1 : 0 ≤ 1 + truncLogKernel a (1 - x 0) :=
      heq ▸ hm1 ▸ minIntervalMax_le_intervalMax _ _ _ x 1
    exact ⟨(truncLogKernel_eq_zero_iff_of_nonneg ha hx0.1).mp
        (le_antisymm (truncLogKernel_nonpos a (x 0)) h0),
      by linarith [(zero_le_one_add_truncLogKernel_iff_of_nonneg ha
        (sub_nonneg.mpr hx0.2)).mp h1]⟩
  · rw [minIntervalMax_def]; refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    fin_cases j
    · simp only [Fin.zero_eta, hm0]
      exact ((truncLogKernel_eq_zero_iff_of_nonneg ha hx0.1).mpr hax).ge
    · simp only [Fin.mk_one, hm1]
      exact (zero_le_one_add_truncLogKernel_iff_of_nonneg ha (sub_nonneg.mpr hx0.2)).mpr
        (by linarith)

/-- For `truncLogKernel a` and `stepRightField b`, $m(S_1) = 0$. -/
theorem maximinVal_truncLogKernel_stepRightField_openSimplex {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1) :
    maximinVal (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) (openSimplex 1) = 0 := by
  have ha_lt := lt_one_sub_div_exp_of_lt hae
  let w : Fin 1 → ℝ := fun _ ↦ 1 - a / Real.exp 1
  have hw_open : w ∈ openSimplex 1 := by
    rw [mem_openSimplex_iff]
    exact ⟨fun _ ↦ ⟨ha.trans ha_lt, one_sub_div_exp_lt_one ha⟩, Subsingleton.strictMono w⟩
  have hupper : ∀ x ∈ openSimplex 1,
      minIntervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x ≤ 0 := fun x hx ↦
    (minIntervalMax_le_intervalMax _ _ _ x 0).trans
      ((intervalMax_truncLogKernel_stepRightField_zero ha hae hab
        (openSimplex_subset_closedSimplex 1 hx)) ▸ truncLogKernel_nonpos a (x 0))
  rw [maximinVal_def]; refine le_antisymm (csSup_le' ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact hupper x hx
  · have hw0 : minIntervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) w = 0 :=
      (minIntervalMax_truncLogKernel_stepRightField_eq_zero_iff ha hae hab hb1
        (openSimplex_subset_closedSimplex 1 hw_open)).mpr ⟨ha_lt.le, le_rfl⟩
    exact hw0 ▸ le_csSup ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hupper x hx⟩
      (Set.mem_image_of_mem _ hw_open)

/-- For `truncLogKernel a` and `stepRightField b`, $M(S_1) = 0$. -/
theorem minimaxVal_truncLogKernel_stepRightField_openSimplex {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1) :
    minimaxVal (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) (openSimplex 1) = 0 := by
  have ha_lt := lt_one_sub_div_exp_of_lt hae
  let w : Fin 1 → ℝ := fun _ ↦ 1 - a / Real.exp 1
  have hw_open : w ∈ openSimplex 1 := by
    rw [mem_openSimplex_iff]
    exact ⟨fun _ ↦ ⟨ha.trans ha_lt, one_sub_div_exp_lt_one ha⟩, Subsingleton.strictMono w⟩
  have hw_cl := openSimplex_subset_closedSimplex 1 hw_open
  have hw_vec := (intervalMaxVec_truncLogKernel_stepRightField_eq_zero_iff ha hae hab hb1
    hw_cl).mpr rfl
  have hw_max : maxIntervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) w = 0 := by
    refine le_antisymm ?_ (by
      have h0 := congr_fun hw_vec 0; rw [intervalMaxVec_apply, Matrix.cons_val_zero] at h0
      exact h0 ▸ intervalMax_le_maxIntervalMax _ _ _ w 0)
    rw [maxIntervalMax_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hj := congr_fun hw_vec j; rw [intervalMaxVec_apply] at hj; fin_cases j <;> simp_all
  rw [minimaxVal_def]
  refine le_antisymm (hw_max ▸ csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hw_open))
    (le_csInf ((nonempty_openSimplex 1).image _) ?_)
  rintro _ ⟨x, hx_open, rfl⟩
  have hx := openSimplex_subset_closedSimplex 1 hx_open
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := (mem_closedSimplex_iff.mp hx).1 0
  by_cases hxe : x 0 ≤ 1 - a / Real.exp 1
  · refine le_trans ?_ (intervalMax_le_maxIntervalMax _ _ _ x 1)
    rw [intervalMax_truncLogKernel_stepRightField_one ha hb1.le hx]
    exact (zero_le_one_add_truncLogKernel_iff_of_nonneg ha (sub_nonneg.mpr hx0.2)).mpr (by linarith)
  · push Not at hxe
    refine le_trans ?_ (intervalMax_le_maxIntervalMax _ _ _ x 0)
    rw [intervalMax_truncLogKernel_stepRightField_zero ha hae hab hx,
      (truncLogKernel_eq_zero_iff_of_nonneg ha hx0.1).mpr (ha_lt.trans hxe).le]

/-- The regular node $\mathbf{y} = (a) \in Y$ is a non-equioscillating maximin point for
`truncLogKernel a` and `stepRightField b`. -/
theorem exists_nonEquioscillating_maximin_truncLogKernel_stepRightField {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1) :
    (fun _ : Fin 1 ↦ a) ∈ regularitySet (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) ∧
      ¬ IsEquioscillationPoint (truncLogKernel a) (stepRightField b)
          (fun _ : Fin 1 ↦ 1) (fun _ ↦ a) ∧
      minIntervalMax (truncLogKernel a) (stepRightField b) (fun _ : Fin 1 ↦ 1) (fun _ ↦ a) =
        maximinVal (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) (openSimplex 1) := by
  have ha_lt := lt_one_sub_div_exp_of_lt hae
  let y : Fin 1 → ℝ := fun _ ↦ a
  have hy_open : y ∈ openSimplex 1 := by
    rw [mem_openSimplex_iff]
    exact ⟨fun _ ↦ ⟨ha, ha_lt.trans (one_sub_div_exp_lt_one ha)⟩, Subsingleton.strictMono y⟩
  have hy_cl := openSimplex_subset_closedSimplex 1 hy_open
  have hy_min : minIntervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) y = 0 :=
    (minIntervalMax_truncLogKernel_stepRightField_eq_zero_iff ha hae hab hb1 hy_cl).mpr
      ⟨le_rfl, ha_lt.le⟩
  have hy_reg : y ∈ regularitySet (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) :=
    mem_regularitySet_iff.mpr ⟨hy_open, fun j ↦ ne_bot_of_le_ne_bot WithBot.zero_ne_bot
      (hy_min ▸ minIntervalMax_le_intervalMax _ _ _ y j)⟩
  have hy_not_eq :
      ¬ IsEquioscillationPoint (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) y := by
    rw [isEquioscillationPoint_truncLogKernel_stepRightField_iff ha hae hab hb1 hy_cl]
    exact fun heq ↦ ha_lt.ne (congr_fun heq 0)
  exact ⟨hy_reg, hy_not_eq,
    hy_min.trans (maximinVal_truncLogKernel_stepRightField_openSimplex ha hae hab hb1).symm⟩

/-- Majorization occurs on the regularity set $Y$ for `truncLogKernel a` and `stepRightField b`:
there exist distinct $\mathbf{x}, \mathbf{y} \in Y$ with
$m_j(\mathbf{x}) \le m_j(\mathbf{y})$ for all $j \in \mathrm{Fin}\,2$. -/
theorem exists_majorization_truncLogKernel_stepRightField {a b : ℝ}
    (ha : 0 < a) (hae : a < Real.exp 1 / (1 + Real.exp 1))
    (hab : 1 - a / Real.exp 1 < b) (hb1 : b < 1) :
    ∃ x ∈ regularitySet (truncLogKernel a) (stepRightField b) (fun _ ↦ 1),
      ∃ y ∈ regularitySet (truncLogKernel a) (stepRightField b) (fun _ ↦ 1),
        x ≠ y ∧ ∀ j : Fin 2,
          intervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x j ≤
            intervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) y j := by
  have ha_lt := lt_one_sub_div_exp_of_lt hae
  let x : Fin 1 → ℝ := fun _ ↦ 1 - a / Real.exp 1
  let y : Fin 1 → ℝ := fun _ ↦ a
  have hx_open : x ∈ openSimplex 1 := by
    rw [mem_openSimplex_iff]
    exact ⟨fun _ ↦ ⟨ha.trans ha_lt, one_sub_div_exp_lt_one ha⟩, Subsingleton.strictMono x⟩
  have hx_cl := openSimplex_subset_closedSimplex 1 hx_open
  have hx_eq := (isEquioscillationPoint_truncLogKernel_stepRightField_iff ha hae hab hb1
    hx_cl).mpr rfl
  have hx_reg : x ∈ regularitySet (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) :=
    mem_regularitySet_of_isEquioscillationPoint (isSingularKernel_truncLogKernel ha)
      (isFieldFunction_stepRightField 1 b) (fun _ ↦ zero_le_one) hx_cl hx_eq
  obtain ⟨hy_reg, _, hy_min_eq⟩ :=
    exists_nonEquioscillating_maximin_truncLogKernel_stepRightField ha hae hab hb1
  rw [maximinVal_truncLogKernel_stepRightField_openSimplex ha hae hab hb1] at hy_min_eq
  have hx_vec := (intervalMaxVec_truncLogKernel_stepRightField_eq_zero_iff ha hae hab hb1
    hx_cl).mpr rfl
  refine ⟨x, hx_reg, y, hy_reg, fun hxy ↦ ha_lt.ne' (congr_fun hxy 0), fun j ↦ ?_⟩
  have hxj := congr_fun hx_vec j; rw [intervalMaxVec_apply] at hxj
  have hx0 : intervalMax (truncLogKernel a) (stepRightField b) (fun _ ↦ 1) x j = 0 := by
    fin_cases j <;> simp_all
  exact hx0 ▸ hy_min_eq ▸ minIntervalMax_le_intervalMax _ _ _ y j

end Papers.arxiv_2112_10169
