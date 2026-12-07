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
# Necessity of Monotonicity ($n = 2$) in Sum-of-Translates Extremal Problems

Concrete $n = 2$ counterexample (`Papers.arxiv_2112_10169.tentLogKernel` and
`Papers.arxiv_2112_10169.zeroField`) establishing that when monotonicity of a singular, strictly
concave
kernel is dropped, equioscillating node systems need not be unique, minimax and maximin
configurations need not coincide or lie in the open simplex, and strict majorization can occur on
the regularity set $Y$.

See `Papers.arxiv_2112_10169.ConditionExamples` for the counterexamples on singularity, $n = 1$
non-monotonicity, strict monotonicity, and strict concavity.

## Main declarations

- `Papers.arxiv_2112_10169.tentLogKernel`,
  `Papers.arxiv_2112_10169.isKernelFunction_tentLogKernel`,
  `Papers.arxiv_2112_10169.isStrictlyConcaveKernel_tentLogKernel`,
  `Papers.arxiv_2112_10169.isSingularKernel_tentLogKernel`,
  `Papers.arxiv_2112_10169.not_isMonotoneKernel_tentLogKernel`,
  `Papers.arxiv_2112_10169.not_isStrictlyMonotoneKernel_tentLogKernel`.
- `Papers.arxiv_2112_10169.tentEquiDelta`,
  `Papers.arxiv_2112_10169.intervalMax_tentLogKernel_one`.
- `Papers.arxiv_2112_10169.exists_equioscillation_continuum_tentLogKernel`,
  `Papers.arxiv_2112_10169.maxIntervalMax_tentLogKernel_eq_of_isEquioscillationPoint`: continuum
  of
  equioscillating node systems in $Y$, and proof that every equioscillating node system in
  $\overline{S}_2$ has half-width $\delta_0$ and the same $\overline{m}$ value.
- `Papers.arxiv_2112_10169.maxIntervalMax_tentLogKernel_eq_zero_iff`,
  `Papers.arxiv_2112_10169.minimaxVal_tentLogKernel_closedSimplex`,
  `Papers.arxiv_2112_10169.minimaxVal_tentLogKernel_openSimplex`,
  `Papers.arxiv_2112_10169.maxIntervalMax_tentLogKernel_eq_minimaxVal_iff`:
  $\overline{m}(\mathbf{x}) = 0$ iff $x_0 = x_1$ or $x_1 - x_0 = 1/5$, and
  $M(\overline{S}_2) = M(S_2) = \log(25/81)$ is uniquely attained at $(0, 1) \in \partial S_2$.
- `Papers.arxiv_2112_10169.maximinVal_tentLogKernel_closedSimplex`,
  `Papers.arxiv_2112_10169.maximinVal_tentLogKernel_openSimplex`,
  `Papers.arxiv_2112_10169.exists_distinct_maximin_tentLogKernel`:
  $m(\overline{S}_2) = m(S_2) = \log(1 - \frac{20}{9} \delta_0)$, attained at every node system
  in the equioscillation continuum.
- `Papers.arxiv_2112_10169.strict_majorization_tentLogKernel_witnesses`,
  `Papers.arxiv_2112_10169.exists_strict_majorization_tentLogKernel`:
  strict majorization on $Y$ between $\mathbf{y} = (1/5, 7/10)$ and $\mathbf{x} = (3/10, 3/5)$.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 5, Example 5.4 (`\label{examp:mon}`, lines 1245–1341).

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

/-- The singular, strictly concave, non-monotone tent kernel
$K(t) = \min(\log |10 t|, \log(\frac{10}{9}(1 - |t|)))$ for $t \ne 0$ and $|t| < 1$, extended by
$\bot$ at $t = 0$ and $|t| \ge 1$. -/
noncomputable def tentLogKernel (t : ℝ) : WithBot ℝ :=
  if t = 0 ∨ 1 ≤ |t| then ⊥
  else ((min (Real.log (10 * |t|)) (Real.log ((10 / 9 : ℝ) * (1 - |t|))) : ℝ) : WithBot ℝ)

theorem tentLogKernel_def (t : ℝ) :
    tentLogKernel t =
      if t = 0 ∨ 1 ≤ |t| then ⊥
      else ((min (Real.log (10 * |t|)) (Real.log ((10 / 9 : ℝ) * (1 - |t|))) : ℝ) :
        WithBot ℝ) := by rfl

@[simp, grind =] theorem tentLogKernel_zero : tentLogKernel 0 = ⊥ := by simp [tentLogKernel_def]
@[simp] theorem tentLogKernel_one : tentLogKernel 1 = ⊥ := by simp [tentLogKernel_def]
/-- `tentLogKernel` takes the value $\bot$ at $-1$. -/
theorem tentLogKernel_neg_one : tentLogKernel (-1) = ⊥ := by simp [tentLogKernel_def]
@[simp] theorem tentLogKernel_neg (t : ℝ) : tentLogKernel (-t) = tentLogKernel t := by
  simp [tentLogKernel_def, abs_neg]

private lemma tentLogKernel_of_mem_Ioo_abs {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| < 1) :
    tentLogKernel t =
      ((min (Real.log (10 * |t|)) (Real.log ((10 / 9 : ℝ) * (1 - |t|))) : ℝ) : WithBot ℝ) := by
  have hnot : ¬ (t = 0 ∨ 1 ≤ |t|) := by push Not; exact ⟨ht0, ht1⟩
  rw [tentLogKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma tentLogKernel_of_pos_le_one_tenth {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) :
    tentLogKernel t = (Real.log (10 * t) : WithBot ℝ) := by
  rw [tentLogKernel_of_mem_Ioo_abs ht0.ne' (by rw [abs_of_pos ht0]; linarith),
    abs_of_pos ht0, min_eq_left (Real.log_le_log (by linarith) (by linarith))]

private lemma tentLogKernel_of_ge_one_tenth_lt_one {t : ℝ} (ht0 : 1 / 10 ≤ t) (ht1 : t < 1) :
    tentLogKernel t = (Real.log ((10 / 9 : ℝ) * (1 - t)) : WithBot ℝ) := by
  have hpos : 0 < t := by linarith
  rw [tentLogKernel_of_mem_Ioo_abs hpos.ne' (by rw [abs_of_pos hpos]; exact ht1),
    abs_of_pos hpos, min_eq_right (Real.log_le_log (by linarith) (by linarith))]

private lemma tentLogKernel_nonpos (t : ℝ) : tentLogKernel t ≤ 0 := by
  by_cases h0 : t = 0 ∨ 1 ≤ |t|
  · rw [tentLogKernel_def, ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn]; exact bot_le
  · push Not at h0; rw [tentLogKernel_of_mem_Ioo_abs h0.1 h0.2]
    change ((_ : ℝ) : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ); rw [WithBot.coe_le_coe]
    rcases le_or_gt |t| (1 / 10 : ℝ) with hle | hgt
    · exact (min_le_left _ _).trans (Real.log_nonpos (by positivity) (by linarith))
    · exact (min_le_right _ _).trans (Real.log_nonpos (by linarith [h0.2]) (by linarith))

private lemma tentLogKernel_eq_zero_iff {t : ℝ} : tentLogKernel t = 0 ↔ |t| = 1 / 10 := by
  refine ⟨fun heq ↦ ?_, fun habs ↦ ?_⟩
  · by_cases h0 : t = 0 ∨ 1 ≤ |t|
    · rw [tentLogKernel_def, ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn] at heq
      exact absurd heq WithBot.bot_ne_zero
    · push Not at h0; rw [tentLogKernel_of_mem_Ioo_abs h0.1 h0.2] at heq
      change ((_ : ℝ) : WithBot ℝ) = ((0 : ℝ) : WithBot ℝ) at heq; rw [WithBot.coe_inj] at heq
      have hpos1 : 0 < 10 * |t| := by positivity [abs_pos.mpr h0.1]
      have hpos2 : 0 < (10 / 9 : ℝ) * (1 - |t|) := by linarith [h0.2]
      rcases min_cases (Real.log (10 * |t|)) (Real.log ((10 / 9 : ℝ) * (1 - |t|))) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · linarith [(Real.log_eq_zero.mp (hmin.symm.trans heq)).resolve_left hpos1.ne'
          |>.resolve_right (by linarith)]
      · linarith [(Real.log_eq_zero.mp (hmin.symm.trans heq)).resolve_left hpos2.ne'
          |>.resolve_right (by linarith)]
  · rw [tentLogKernel_of_mem_Ioo_abs (fun h ↦ by simp [h] at habs) (by linarith), habs]
    norm_num

private lemma strictConcaveOn_tentLogKernel_pos :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ realVal (tentLogKernel t)) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  set c := a • x + b • y
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hx hy ha.le hb.le hab
  have hval : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      realVal (tentLogKernel t) = min (Real.log (10 * t)) (Real.log ((10 / 9 : ℝ) * (1 - t))) :=
    fun t ht ↦ by
      rw [tentLogKernel_of_mem_Ioo_abs ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2),
        realVal_coe, abs_of_pos ht.1]
  have h1 : a • Real.log (10 * x) + b • Real.log (10 * y) < Real.log (10 * c) := by
    have hx10 : 10 * x ∈ Set.Ioi (0 : ℝ) := mul_pos (by norm_num) hx.1
    have hy10 : 10 * y ∈ Set.Ioi (0 : ℝ) := mul_pos (by norm_num) hy.1
    have hs := strictConcaveOn_log_Ioi.2 hx10 hy10
      (mul_right_injective₀ (by norm_num : (10 : ℝ) ≠ 0) |>.ne hxy) ha hb hab
    have hc10 : a • (10 * x) + b • (10 * y) = 10 * c := by simp only [c, smul_eq_mul]; ring
    simpa only [hc10] using hs
  have h2 : a • Real.log ((10 / 9 : ℝ) * (1 - x)) + b • Real.log ((10 / 9 : ℝ) * (1 - y)) <
      Real.log ((10 / 9 : ℝ) * (1 - c)) := by
    have hx9 : (10 / 9 : ℝ) * (1 - x) ∈ Set.Ioi (0 : ℝ) :=
      mul_pos (by norm_num) (sub_pos.mpr hx.2)
    have hy9 : (10 / 9 : ℝ) * (1 - y) ∈ Set.Ioi (0 : ℝ) :=
      mul_pos (by norm_num) (sub_pos.mpr hy.2)
    have hs := strictConcaveOn_log_Ioi.2 hx9 hy9 (fun h ↦ hxy (by linarith)) ha hb hab
    have hc10 : a • ((10 / 9 : ℝ) * (1 - x)) + b • ((10 / 9 : ℝ) * (1 - y)) =
        (10 / 9 : ℝ) * (1 - c) := by
      simp only [c, smul_eq_mul]; rw [show b = 1 - a by linarith]; ring
    simpa only [hc10] using hs
  change a • realVal (tentLogKernel x) + b • realVal (tentLogKernel y) < realVal (tentLogKernel c)
  rw [hval x hx, hval y hy, hval c hc_mem]
  rcases le_total (Real.log (10 * c)) (Real.log ((10 / 9 : ℝ) * (1 - c))) with hmin | hmin
  · rw [min_eq_left hmin]
    exact (add_le_add (smul_le_smul_of_nonneg_left (min_le_left _ _) ha.le)
      (smul_le_smul_of_nonneg_left (min_le_left _ _) hb.le)).trans_lt h1
  · rw [min_eq_right hmin]
    exact (add_le_add (smul_le_smul_of_nonneg_left (min_le_right _ _) ha.le)
      (smul_le_smul_of_nonneg_left (min_le_right _ _) hb.le)).trans_lt h2

private lemma strictConcaveOn_tentLogKernel_neg :
    StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) (fun t ↦ realVal (tentLogKernel t)) := by
  refine ⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := strictConcaveOn_tentLogKernel_pos.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ (neg_inj.not.mpr hxy) ha hb hab
  simpa only [smul_eq_mul, mul_neg, ← neg_add, tentLogKernel_neg] using h

private lemma tendsto_tentLogKernel_zero_right :
    Tendsto tentLogKernel (𝓝[>] 0) (𝓝 (tentLogKernel 0)) := by
  rw [tentLogKernel_zero, WithBot.tendsto_nhds_bot_iff]; intro m
  have hmul : Tendsto (fun t : ℝ ↦ 10 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        |>.trans_eq (by simp))
      (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using mul_pos (by norm_num) ht)
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (10 * t)) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_nhdsNE_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi 0) ↦ (mem_Ioi.mp ht).ne')).comp hmul
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one), hlog.eventually (eventually_lt_atBot m)]
    with t ht hlt
  rw [tentLogKernel_of_mem_Ioo_abs ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2),
    abs_of_pos ht.1, WithBot.coe_lt_coe]
  exact (min_le_left _ _).trans_lt hlt

private lemma tendsto_tentLogKernel_one :
    Tendsto tentLogKernel (𝓝[<] 1) (𝓝 (tentLogKernel 1)) := by
  rw [tentLogKernel_one, WithBot.tendsto_nhds_bot_iff]; intro m
  have hsub : Tendsto (fun t : ℝ ↦ (10 / 9 : ℝ) * (1 - t)) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun t : ℝ ↦ (10 / 9 : ℝ) * (1 - t)) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1) using
        mul_pos (by norm_num) (sub_pos.mpr ht))
  have hlog : Tendsto (fun t : ℝ ↦ Real.log ((10 / 9 : ℝ) * (1 - t))) (𝓝[<] 1) atBot :=
    (Real.tendsto_log_nhdsNE_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi 0) ↦ (mem_Ioi.mp ht).ne')).comp hsub
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one), hlog.eventually (eventually_lt_atBot m)]
    with t ht hlt
  rw [tentLogKernel_of_mem_Ioo_abs ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2),
    abs_of_pos ht.1, WithBot.coe_lt_coe]
  exact (min_le_right _ _).trans_lt hlt

/-- `tentLogKernel` is a kernel function on $[-1, 1]$. -/
theorem isKernelFunction_tentLogKernel : IsKernelFunction tentLogKernel where
  ne_bot_on_neg t ht := by
    rw [tentLogKernel_of_mem_Ioo_abs ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])]
    exact WithBot.coe_ne_bot
  ne_bot_on_pos t ht := by
    rw [tentLogKernel_of_mem_Ioo_abs ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)]
    exact WithBot.coe_ne_bot
  concaveOn_neg := strictConcaveOn_tentLogKernel_neg.concaveOn
  concaveOn_pos := strictConcaveOn_tentLogKernel_pos.concaveOn
  tendsto_zero_left := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
            exact show 0 < -t from neg_pos.mpr ht)
    have hres : Tendsto (fun t : ℝ ↦ tentLogKernel (-t)) (𝓝[<] 0) (𝓝 (tentLogKernel 0)) :=
      tendsto_tentLogKernel_zero_right.comp hneg
    simpa only [tentLogKernel_neg] using hres
  tendsto_zero_right := tendsto_tentLogKernel_zero_right
  tendsto_neg_one := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-1)) (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : (-1 : ℝ) < t)
            exact show -t < 1 from neg_lt.mp (by simpa using ht))
    exact tentLogKernel_neg 1 ▸ (tendsto_tentLogKernel_one.comp hneg).congr tentLogKernel_neg
  tendsto_one := tendsto_tentLogKernel_one

/-- `tentLogKernel` is a strictly concave kernel function. -/
theorem isStrictlyConcaveKernel_tentLogKernel : IsStrictlyConcaveKernel tentLogKernel :=
  ⟨isKernelFunction_tentLogKernel,
    strictConcaveOn_tentLogKernel_neg, strictConcaveOn_tentLogKernel_pos⟩

/-- `tentLogKernel` is singular ($K(0) = \bot$). -/
theorem isSingularKernel_tentLogKernel : IsSingularKernel tentLogKernel :=
  ⟨isKernelFunction_tentLogKernel, tentLogKernel_zero⟩

/-- `tentLogKernel` is not monotone on $(0, 1)$. -/
theorem not_isMonotoneKernel_tentLogKernel : ¬ IsMonotoneKernel tentLogKernel := fun hM ↦ by
  have hle := hM.monotoneOn_pos (show (1 / 10 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (by norm_num)
  rw [tentLogKernel_of_pos_le_one_tenth (by norm_num) le_rfl,
    tentLogKernel_of_ge_one_tenth_lt_one (by norm_num) (by norm_num),
    WithBot.coe_le_coe] at hle
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < (10 / 9 : ℝ) * (1 - 1 / 2))
    (by norm_num : (10 / 9 : ℝ) * (1 - 1 / 2) < 10 * (1 / 10))]

/-- `tentLogKernel` is not strictly monotone. -/
theorem not_isStrictlyMonotoneKernel_tentLogKernel : ¬ IsStrictlyMonotoneKernel tentLogKernel :=
  fun hSM ↦ not_isMonotoneKernel_tentLogKernel hSM.isMonotoneKernel

private lemma tentLogKernel_add_tentLogKernel_pos {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    tentLogKernel x + tentLogKernel y =
      ((min (Real.log (10 * x)) (Real.log ((10 / 9 : ℝ) * (1 - x))) +
        min (Real.log (10 * y)) (Real.log ((10 / 9 : ℝ) * (1 - y))) : ℝ) : WithBot ℝ) := by
  rw [tentLogKernel_of_mem_Ioo_abs hx0.ne' (by rw [abs_of_pos hx0]; exact hx1),
    tentLogKernel_of_mem_Ioo_abs hy0.ne' (by rw [abs_of_pos hy0]; exact hy1),
    abs_of_pos hx0, abs_of_pos hy0, ← WithBot.coe_add]

private lemma sumOfTranslates_tentLogKernel_of_mem {x : Fin 2 → ℝ} (t : ℝ) :
    sumOfTranslates tentLogKernel zeroField (fun _ ↦ 1) x t =
      tentLogKernel (t - x 0) + tentLogKernel (t - x 1) := by
  rw [sumOfTranslates_zeroField, pureSumOfTranslates_def, Fin.sum_univ_two,
    posMulWithBot_one, posMulWithBot_one]

/-- The equioscillation half-width $\delta_0 = (\sqrt{82} - 1) / 90 \in (0, 1/10)$ satisfying
$(10 \delta_0)^2 = 1 - \frac{20}{9} \delta_0$. -/
noncomputable def tentEquiDelta : ℝ := (Real.sqrt 82 - 1) / 90

theorem tentEquiDelta_def : tentEquiDelta = (Real.sqrt 82 - 1) / 90 := by rfl

private lemma tentEquiDelta_pos : 0 < tentEquiDelta := by
  rw [tentEquiDelta_def]
  have h1 : (1 : ℝ) < Real.sqrt 82 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma tentEquiDelta_lt_one_tenth : tentEquiDelta < 1 / 10 := by
  rw [tentEquiDelta_def]
  have h10 : Real.sqrt 82 < 10 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma tentEquiDelta_sq_eq :
    (10 * tentEquiDelta) ^ 2 = 1 - (20 / 9 : ℝ) * tentEquiDelta := by
  have hsq : (Real.sqrt 82) ^ 2 = 82 := Real.sq_sqrt (by norm_num)
  rw [tentEquiDelta_def]; linear_combination (100 / 8100 : ℝ) * hsq

private lemma nodeInterval_two_zero (x : Fin 2 → ℝ) : nodeInterval x 0 = Set.Icc 0 (x 0) := by
  rw [nodeInterval_def, Fin.castSucc_zero, extNode_zero,
    show (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ from rfl, extNode_castSucc_succ]

private lemma nodeInterval_two_one (x : Fin 2 → ℝ) : nodeInterval x 1 = Set.Icc (x 0) (x 1) := by
  rw [nodeInterval_def, show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl,
    show (1 : Fin 3).succ = (1 : Fin 2).castSucc.succ from rfl,
    extNode_castSucc_succ, extNode_castSucc_succ]

private lemma nodeInterval_two_two (x : Fin 2 → ℝ) : nodeInterval x 2 = Set.Icc (x 1) 1 := by
  rw [nodeInterval_def, show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
    show (2 : Fin 3).succ = Fin.last 3 from rfl, extNode_castSucc_succ, extNode_last]

/-- Exact formula for $m_1(\mathbf{x})$ on $\overline{S}_2$ with `tentLogKernel` and `zeroField`:
$m_1(\mathbf{x}) = 2 K((x_1 - x_0) / 2)$. -/
theorem intervalMax_tentLogKernel_one {x : Fin 2 → ℝ} (hx : x ∈ closedSimplex 2) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
      tentLogKernel ((x 1 - x 0) / 2) + tentLogKernel ((x 1 - x 0) / 2) := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hx
  have hx01 : x 0 ≤ x 1 := hmono (by decide)
  set a := (x 0 + x 1) / 2; set δ := (x 1 - x 0) / 2
  have heval_a : sumOfTranslates tentLogKernel zeroField (fun _ ↦ 1) x a =
      tentLogKernel δ + tentLogKernel δ := by
    rw [sumOfTranslates_tentLogKernel_of_mem, show a - x 0 = δ by dsimp [a, δ]; ring,
      show a - x 1 = -δ by dsimp [a, δ]; ring, tentLogKernel_neg]
  refine le_antisymm (intervalMax_le fun t ht ↦ ?_)
    (heval_a ▸ le_intervalMax isKernelFunction_tentLogKernel (isFieldFunction_zeroField 2)
      (fun _ ↦ zero_le_one) hx
      (by rw [nodeInterval_two_one]; exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩))
  rw [nodeInterval_two_one] at ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [sumOfTranslates_tentLogKernel_of_mem, sub_self, tentLogKernel_zero, WithBot.bot_add]
    exact bot_le
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [sumOfTranslates_tentLogKernel_of_mem, sub_self, tentLogKernel_zero, WithBot.add_bot]
      exact bot_le
    · have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hδ_lt : δ < 1 := by dsimp [δ]; linarith [(hbnd 0).1, (hbnd 1).2]
      have hd0 : 0 < t - x 0 := sub_pos.mpr ht0
      have hd1 : t - x 0 < 1 := by linarith [(hbnd 0).1, (hbnd 1).2]
      have he0 : 0 < x 1 - t := sub_pos.mpr ht1
      have he1 : x 1 - t < 1 := by linarith [(hbnd 0).1, (hbnd 1).2]
      rw [sumOfTranslates_tentLogKernel_of_mem, ← tentLogKernel_neg (t - x 1), neg_sub,
        tentLogKernel_add_tentLogKernel_pos hd0 hd1 he0 he1,
        tentLogKernel_add_tentLogKernel_pos hδ_pos hδ_lt hδ_pos hδ_lt, WithBot.coe_le_coe]
      rcases le_total (Real.log (10 * δ)) (Real.log ((10 / 9 : ℝ) * (1 - δ))) with hmin | hmin
      · rw [min_eq_left hmin]; refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ?_
        rw [← Real.log_mul (by positivity) (by positivity),
          ← Real.log_mul (by positivity) (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        have hsq : 0 ≤ (t - a) ^ 2 := sq_nonneg _
        nlinarith [show (10 * (t - x 0)) * (10 * (x 1 - t)) =
          (10 * δ) * (10 * δ) - 100 * (t - a) ^ 2 by dsimp [a, δ]; ring]
      · rw [min_eq_right hmin]; refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans ?_
        rw [← Real.log_mul (by linarith) (by linarith),
          ← Real.log_mul (by linarith) (by linarith)]
        refine Real.log_le_log (by positivity) ?_
        have hsq : 0 ≤ (t - a) ^ 2 := sq_nonneg _
        nlinarith [show ((10 / 9 : ℝ) * (1 - (t - x 0))) * ((10 / 9 : ℝ) * (1 - (x 1 - t))) =
          ((10 / 9 : ℝ) * (1 - δ)) * ((10 / 9 : ℝ) * (1 - δ)) - (100 / 81) * (t - a) ^ 2 by
          dsimp [a, δ]; ring]

private lemma tentLogKernel_pair_le_of_le_two_fifths {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 2 / 5)
    (hu_lo : δ ≤ u) :
    tentLogKernel (u - δ) + tentLogKernel (u + δ) ≤
      (Real.log (1 - (20 / 9 : ℝ) * δ) : WithBot ℝ) := by
  rcases eq_or_lt_of_le hu_lo with rfl | hdu
  · rw [sub_self, tentLogKernel_zero, WithBot.bot_add]; exact bot_le
  · by_cases hu1 : 1 ≤ u + δ
    · have hbot : tentLogKernel (u + δ) = ⊥ := by
        rw [tentLogKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ?_) h]
        rwa [abs_of_nonneg (by linarith)]
      rw [hbot, WithBot.add_bot]; exact bot_le
    · push Not at hu1; have hd1 : u - δ < 1 := by linarith
      rw [tentLogKernel_add_tentLogKernel_pos (sub_pos.mpr hdu) hd1 (by linarith) hu1,
        WithBot.coe_le_coe]
      by_cases h1 : u ≤ 1 / 10 - δ
      · refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ?_
        rw [← Real.log_mul (by linarith [sub_pos.mpr hdu]) (by linarith [sub_pos.mpr hdu])]
        refine Real.log_le_log (mul_pos (by linarith [sub_pos.mpr hdu])
          (by linarith [sub_pos.mpr hdu])) ?_
        have hsq : 0 ≤ (1 / 10 - δ) ^ 2 - u ^ 2 := by nlinarith
        nlinarith [show (10 * (u - δ)) * (10 * (u + δ)) = 100 * (u ^ 2 - δ ^ 2) by ring]
      · by_cases h2 : u ≤ δ + 1 / 10
        · refine (add_le_add (min_le_left _ _) (min_le_right _ _)).trans ?_
          rw [← Real.log_mul (by linarith [sub_pos.mpr hdu]) (by linarith)]
          refine Real.log_le_log (by positivity) ?_
          have hid : (1 - (20 / 9 : ℝ) * δ) - (10 * (u - δ)) * ((10 / 9 : ℝ) * (1 - (u + δ))) =
              (100 / 9 : ℝ) * ((δ + 1 / 10 - u) * (9 / 10 - δ - u)) := by ring
          have hmul : 0 ≤ (δ + 1 / 10 - u) * (9 / 10 - δ - u) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        · push Not at h2
          refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans ?_
          rw [← Real.log_mul (by linarith) (by linarith)]
          refine Real.log_le_log (by positivity) ?_
          have hid : (1 - (20 / 9 : ℝ) * δ) -
              ((10 / 9 : ℝ) * (1 - (u - δ))) * ((10 / 9 : ℝ) * (1 - (u + δ))) =
              (100 / 81 : ℝ) * ((u - (δ + 1 / 10)) * (19 / 10 - (u + δ))) := by ring
          have hmul : 0 ≤ (u - (δ + 1 / 10)) * (19 / 10 - (u + δ)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith

private lemma tentLogKernel_pair_le_of_ge_two_fifths {δ u : ℝ} (hδ0 : 0 ≤ δ) (hu_lo : δ ≤ u) :
    tentLogKernel (u - δ) + tentLogKernel (u + δ) ≤
      (Real.log ((100 / 9 : ℝ) * (1 / 2 - δ) ^ 2) : WithBot ℝ) := by
  rcases eq_or_lt_of_le hu_lo with rfl | hdu
  · rw [sub_self, tentLogKernel_zero, WithBot.bot_add]; exact bot_le
  · by_cases hu1 : 1 ≤ u + δ
    · have hbot : tentLogKernel (u + δ) = ⊥ := by
        rw [tentLogKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ?_) h]
        rwa [abs_of_nonneg (by linarith)]
      rw [hbot, WithBot.add_bot]; exact bot_le
    · push Not at hu1; have hd1 : u - δ < 1 := by linarith
      have hu_pos : 0 < u + δ := by linarith
      rw [tentLogKernel_add_tentLogKernel_pos (sub_pos.mpr hdu) hd1 hu_pos hu1,
        WithBot.coe_le_coe]
      refine (add_le_add (min_le_left _ _) (min_le_right _ _)).trans ?_
      rw [← Real.log_mul (by linarith [sub_pos.mpr hdu]) (by linarith)]
      refine Real.log_le_log (by positivity) ?_
      have hsq : 0 ≤ (u - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith [show (10 * (u - δ)) * ((10 / 9 : ℝ) * (1 - (u + δ))) =
        (100 / 9 : ℝ) * (1 / 2 - δ) ^ 2 - (100 / 9 : ℝ) * (u - 1 / 2) ^ 2 by ring]

private lemma tentLogKernel_pair_eval_one_tenth_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ4 : δ < 9 / 20) :
    tentLogKernel (1 / 10 : ℝ) + tentLogKernel (2 * δ + 1 / 10) =
      (Real.log (1 - (20 / 9 : ℝ) * δ) : WithBot ℝ) := by
  rw [tentLogKernel_of_pos_le_one_tenth (by norm_num) le_rfl,
    tentLogKernel_of_ge_one_tenth_lt_one (by linarith) (by linarith),
    ← WithBot.coe_add, ← Real.log_mul (by norm_num) (by linarith)]
  congr 2; ring

private lemma intervalMax_tentLogKernel_two_le_of_le_two_fifths {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hδ4 : (x 1 - x 0) / 2 ≤ 2 / 5) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 ≤
      (Real.log (1 - (20 / 9 : ℝ) * ((x 1 - x 0) / 2)) : WithBot ℝ) := by
  have hx01 : x 0 ≤ x 1 := (mem_closedSimplex_iff.mp hx).2 (by decide)
  set a := (x 0 + x 1) / 2; set δ := (x 1 - x 0) / 2
  refine intervalMax_le fun t ht ↦ ?_
  rw [nodeInterval_two_two] at ht
  rw [sumOfTranslates_tentLogKernel_of_mem,
    show t - x 0 = (t - a) + δ by dsimp [a, δ]; ring,
    show t - x 1 = (t - a) - δ by dsimp [a, δ]; ring, add_comm]
  exact tentLogKernel_pair_le_of_le_two_fifths (by dsimp [δ]; linarith) hδ4
    (by dsimp [a, δ]; linarith [ht.1])

private lemma intervalMax_tentLogKernel_zero_le_of_le_two_fifths {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hδ4 : (x 1 - x 0) / 2 ≤ 2 / 5) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 ≤
      (Real.log (1 - (20 / 9 : ℝ) * ((x 1 - x 0) / 2)) : WithBot ℝ) := by
  have hx01 : x 0 ≤ x 1 := (mem_closedSimplex_iff.mp hx).2 (by decide)
  set a := (x 0 + x 1) / 2; set δ := (x 1 - x 0) / 2
  refine intervalMax_le fun t ht ↦ ?_
  rw [nodeInterval_two_zero] at ht
  rw [sumOfTranslates_tentLogKernel_of_mem, ← tentLogKernel_neg (t - x 0),
    ← tentLogKernel_neg (t - x 1), show -(t - x 0) = (a - t) - δ by dsimp [a, δ]; ring,
    show -(t - x 1) = (a - t) + δ by dsimp [a, δ]; ring]
  exact tentLogKernel_pair_le_of_le_two_fifths (by dsimp [δ]; linarith) hδ4
    (by dsimp [a, δ]; linarith [ht.2])

private lemma intervalMax_tentLogKernel_two_eq_of_interior {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hδ4 : (x 1 - x 0) / 2 ≤ 2 / 5) (ht_mem : x 1 + 1 / 10 ≤ 1) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 =
      (Real.log (1 - (20 / 9 : ℝ) * ((x 1 - x 0) / 2)) : WithBot ℝ) := by
  have hx01 : x 0 ≤ x 1 := (mem_closedSimplex_iff.mp hx).2 (by decide)
  set δ := (x 1 - x 0) / 2
  refine le_antisymm (intervalMax_tentLogKernel_two_le_of_le_two_fifths hx hδ4) ?_
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ9 : δ < 9 / 20 := by linarith
  refine (tentLogKernel_pair_eval_one_tenth_add hδ0 hδ9).symm ▸ ?_
  have heq : sumOfTranslates tentLogKernel zeroField (fun _ ↦ 1) x (x 1 + 1 / 10) =
      tentLogKernel (1 / 10) + tentLogKernel (2 * δ + 1 / 10) := by
    rw [sumOfTranslates_tentLogKernel_of_mem, show x 1 + 1 / 10 - x 1 = 1 / 10 by ring,
      show x 1 + 1 / 10 - x 0 = 2 * δ + 1 / 10 by dsimp [δ]; ring, add_comm]
  exact heq ▸ le_intervalMax isKernelFunction_tentLogKernel (isFieldFunction_zeroField 2)
    (fun _ ↦ zero_le_one) hx (by rw [nodeInterval_two_two]; exact ⟨by linarith, ht_mem⟩)

private lemma intervalMax_tentLogKernel_zero_eq_of_interior {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hδ4 : (x 1 - x 0) / 2 ≤ 2 / 5) (ht_mem : 0 ≤ x 0 - 1 / 10) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 =
      (Real.log (1 - (20 / 9 : ℝ) * ((x 1 - x 0) / 2)) : WithBot ℝ) := by
  have hx01 : x 0 ≤ x 1 := (mem_closedSimplex_iff.mp hx).2 (by decide)
  set δ := (x 1 - x 0) / 2
  refine le_antisymm (intervalMax_tentLogKernel_zero_le_of_le_two_fifths hx hδ4) ?_
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ9 : δ < 9 / 20 := by linarith
  refine (tentLogKernel_pair_eval_one_tenth_add hδ0 hδ9).symm ▸ ?_
  have heq : sumOfTranslates tentLogKernel zeroField (fun _ ↦ 1) x (x 0 - 1 / 10) =
      tentLogKernel (1 / 10) + tentLogKernel (2 * δ + 1 / 10) := by
    rw [sumOfTranslates_tentLogKernel_of_mem, ← tentLogKernel_neg (x 0 - 1 / 10 - x 0),
      ← tentLogKernel_neg (x 0 - 1 / 10 - x 1),
      show -(x 0 - 1 / 10 - x 0) = 1 / 10 by ring,
      show -(x 0 - 1 / 10 - x 1) = 2 * δ + 1 / 10 by dsimp [δ]; ring]
  exact heq ▸ le_intervalMax isKernelFunction_tentLogKernel (isFieldFunction_zeroField 2)
    (fun _ ↦ zero_le_one) hx (by rw [nodeInterval_two_zero]; exact ⟨ht_mem, by linarith⟩)

/-- Continuum of equioscillating node systems in $Y$ for `tentLogKernel` (part (a)): for every
$a \in [\delta_0 + 1/10, 1 - \delta_0 - 1/10]$, $\mathbf{x}(a) = (a - \delta_0, a + \delta_0)$
belongs to $Y$ and equioscillates at height $\log(1 - \frac{20}{9} \delta_0) < 0$. -/
theorem exists_equioscillation_continuum_tentLogKernel :
    ∀ a ∈ Set.Icc (tentEquiDelta + 1 / 10) (1 - tentEquiDelta - 1 / 10),
      let x : Fin 2 → ℝ := ![a - tentEquiDelta, a + tentEquiDelta]
      x ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1) ∧
        IsEquioscillationPoint tentLogKernel zeroField (fun _ ↦ 1) x ∧
        maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x =
          (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
  intro a ha; dsimp only; set x : Fin 2 → ℝ := ![a - tentEquiDelta, a + tentEquiDelta]
  have hδ_pos := tentEquiDelta_pos; have hδ_lt := tentEquiDelta_lt_one_tenth
  have hx_open : x ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · change 0 < a - tentEquiDelta ∧ a - tentEquiDelta < 1
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · change 0 < a + tentEquiDelta ∧ a + tentEquiDelta < 1
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (change a - tentEquiDelta < a + tentEquiDelta; linarith)
  have hx_cl := openSimplex_subset_closedSimplex 2 hx_open
  have hdiff : (x 1 - x 0) / 2 = tentEquiDelta := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hm0 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 =
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
    simpa only [hdiff] using intervalMax_tentLogKernel_zero_eq_of_interior hx_cl (by linarith)
      (by simp only [x, Matrix.cons_val_zero]; linarith [ha.1])
  have hm1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
    rw [intervalMax_tentLogKernel_one hx_cl, hdiff,
      tentLogKernel_of_pos_le_one_tenth hδ_pos hδ_lt.le, ← WithBot.coe_add,
      ← Real.log_mul (by linarith) (by linarith),
      show (10 * tentEquiDelta) * (10 * tentEquiDelta) = (10 * tentEquiDelta) ^ 2 by ring,
      tentEquiDelta_sq_eq]
  have hm2 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 =
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
    simpa only [hdiff] using intervalMax_tentLogKernel_two_eq_of_interior hx_cl (by linarith)
      (by simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith [ha.2])
  have heq : IsEquioscillationPoint tentLogKernel zeroField (fun _ ↦ 1) x := by
    rw [isEquioscillationPoint_def]; intro i j; fin_cases i <;> fin_cases j <;> simp [hm0, hm1, hm2]
  exact ⟨mem_regularitySet_of_isEquioscillationPoint isSingularKernel_tentLogKernel
      (isFieldFunction_zeroField 2) (fun _ ↦ zero_le_one) hx_cl heq,
    heq, hm0 ▸ (isEquioscillationPoint_iff_eq_maxIntervalMax.mp heq 0).symm⟩

/-- Every equioscillating node system $\mathbf{x} \in \overline{S}_2$ for `tentLogKernel` and
`zeroField` has half-width $(x_1 - x_0) / 2 = \delta_0$ and the same $\overline{m}$ value
$\log(1 - \frac{20}{9} \delta_0)$ (part (a)). -/
theorem maxIntervalMax_tentLogKernel_eq_of_isEquioscillationPoint {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2)
    (heq : IsEquioscillationPoint tentLogKernel zeroField (fun _ ↦ 1) x) :
    (x 1 - x 0) / 2 = tentEquiDelta ∧
      maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x =
        (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
  have hreg := mem_regularitySet_of_isEquioscillationPoint isSingularKernel_tentLogKernel
    (isFieldFunction_zeroField 2) (fun _ ↦ zero_le_one) hx heq
  obtain ⟨hbnd, hmono⟩ := mem_openSimplex_iff.mp (mem_regularitySet_iff.mp hreg).1
  have hx0_pos : 0 < x 0 := (hbnd 0).1
  have hx1_lt : x 1 < 1 := (hbnd 1).2
  have hx01 : x 0 < x 1 := hmono (by decide)
  have heq' : ∀ i j : Fin 3,
      intervalMax tentLogKernel zeroField (fun _ ↦ 1) x i =
        intervalMax tentLogKernel zeroField (fun _ ↦ 1) x j := by
    rwa [isEquioscillationPoint_def] at heq
  set δ := (x 1 - x 0) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_half : δ < 1 / 2 := by dsimp [δ]; linarith
  have hδ_le_25 : δ ≤ 2 / 5 := by
    by_contra! h45
    have hm1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
        (Real.log ((100 / 81 : ℝ) * (1 - δ) ^ 2) : WithBot ℝ) := by
      rw [intervalMax_tentLogKernel_one hx]
      change tentLogKernel δ + tentLogKernel δ = _
      rw [tentLogKernel_of_ge_one_tenth_lt_one (by linarith) (by linarith),
        ← WithBot.coe_add, ← Real.log_mul (by linarith) (by linarith)]
      congr 2; ring
    set a := (x 0 + x 1) / 2
    have hm2_le : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 ≤
        (Real.log ((100 / 9 : ℝ) * (1 / 2 - δ) ^ 2) : WithBot ℝ) := intervalMax_le fun t ht ↦ by
      rw [nodeInterval_two_two] at ht
      rw [sumOfTranslates_tentLogKernel_of_mem,
        show t - x 0 = (t - a) + δ by dsimp [a, δ]; ring,
        show t - x 1 = (t - a) - δ by dsimp [a, δ]; ring, add_comm]
      exact tentLogKernel_pair_le_of_ge_two_fifths hδ_pos.le (by dsimp [a, δ]; linarith [ht.1])
    have hle : (Real.log ((100 / 81 : ℝ) * (1 - δ) ^ 2) : WithBot ℝ) ≤
        (Real.log ((100 / 9 : ℝ) * (1 / 2 - δ) ^ 2) : WithBot ℝ) :=
      hm1 ▸ (heq' 1 2) ▸ hm2_le
    have h12 : 0 < 1 / 2 - δ := by linarith
    have h21 : 1 / 2 - δ < 1 / 10 := by linarith
    have h1d : (1 / 2 : ℝ) < 1 - δ := by linarith
    exact (WithBot.coe_lt_coe.mpr (Real.log_lt_log (by positivity)
      (by nlinarith))).not_ge hle
  have hm1_end : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
      (Real.log (1 - (20 / 9 : ℝ) * δ) : WithBot ℝ) := by
    rcases le_or_gt 0 (x 0 - 1 / 10) with hx0_ge | hx0_lt
    · exact (heq' 1 0).trans (intervalMax_tentLogKernel_zero_eq_of_interior hx hδ_le_25 hx0_ge)
    · have hx1_le : x 1 + 1 / 10 ≤ 1 := by dsimp [δ] at hδ_le_25; linarith
      exact (heq' 1 2).trans (intervalMax_tentLogKernel_two_eq_of_interior hx hδ_le_25 hx1_le)
  have hδ_le_10 : δ ≤ 1 / 10 := by
    by_contra! h10
    have hm1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
        (Real.log ((100 / 81 : ℝ) * (1 - δ) ^ 2) : WithBot ℝ) := by
      rw [intervalMax_tentLogKernel_one hx]
      change tentLogKernel δ + tentLogKernel δ = _
      rw [tentLogKernel_of_ge_one_tenth_lt_one h10.le (by linarith),
        ← WithBot.coe_add, ← Real.log_mul (by linarith) (by linarith)]
      congr 2; ring
    have hlt : (Real.log (1 - (20 / 9 : ℝ) * δ) : WithBot ℝ) <
        (Real.log ((100 / 81 : ℝ) * (1 - δ) ^ 2) : WithBot ℝ) :=
      WithBot.coe_lt_coe.mpr (Real.log_lt_log (by linarith)
        (by nlinarith [sq_nonneg (10 * δ - 1)]))
    exact hlt.ne (hm1_end.symm.trans hm1)
  have hm1_low : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
      (Real.log ((10 * δ) ^ 2) : WithBot ℝ) := by
    rw [intervalMax_tentLogKernel_one hx]
    change tentLogKernel δ + tentLogKernel δ = _
    rw [tentLogKernel_of_pos_le_one_tenth hδ_pos hδ_le_10,
      ← WithBot.coe_add, ← Real.log_mul (by linarith) (by linarith)]
    congr 2; ring
  have hlog_eq : Real.log ((10 * δ) ^ 2) = Real.log (1 - (20 / 9 : ℝ) * δ) :=
    WithBot.coe_inj.mp (hm1_low.symm.trans hm1_end)
  have hsq : (10 * δ) ^ 2 = 1 - (20 / 9 : ℝ) * δ :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by linarith)) hlog_eq
  have hδ_eq : δ = tentEquiDelta := by
    nlinarith [tentEquiDelta_sq_eq, tentEquiDelta_pos]
  exact ⟨hδ_eq, ((isEquioscillationPoint_iff_eq_maxIntervalMax.mp heq 1).symm).trans
    (hδ_eq ▸ hm1_end)⟩

private lemma maxIntervalMax_tentLogKernel_nonpos (x : Fin 2 → ℝ) :
    maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x ≤ 0 := by
  rw [maxIntervalMax_def]
  refine Finset.sup'_le _ _ fun j _ ↦ intervalMax_le fun t _ ↦ ?_
  rw [sumOfTranslates_tentLogKernel_of_mem]
  have h1 : tentLogKernel (t - x 0) ≤ 0 := tentLogKernel_nonpos _
  have h2 : tentLogKernel (t - x 1) ≤ 0 := tentLogKernel_nonpos _
  exact (add_le_add h1 h2).trans_eq (zero_add 0)

private lemma intervalMax_tentLogKernel_zero_lt_zero {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hpos : 0 < x 1 - x 0) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 < 0 := by
  obtain ⟨hbnd, _⟩ := mem_closedSimplex_iff.mp hx
  set a := (x 0 + x 1) / 2; set δ := (x 1 - x 0) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  rcases le_or_gt δ (2 / 5 : ℝ) with h45 | h45
  · refine (intervalMax_tentLogKernel_zero_le_of_le_two_fifths hx h45).trans_lt ?_
    change ((_ : ℝ) : WithBot ℝ) < ((0 : ℝ) : WithBot ℝ)
    rw [WithBot.coe_lt_coe]
    have hpos1 : 0 < 1 - (20 / 9 : ℝ) * δ := by linarith
    have hlt1 : 1 - (20 / 9 : ℝ) * δ < 1 := by linarith
    exact Real.log_neg hpos1 hlt1
  · rcases eq_or_lt_of_le (hbnd 0).1 with hx0_zero | hx0_pos
    · have h0 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 = ⊥ :=
        isSingularKernel_tentLogKernel.intervalMax_eq_bot_of_extNode_eq zeroField (fun _ ↦ 1) x
          (by rw [Fin.castSucc_zero, extNode_zero,
            show (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ from rfl,
            extNode_castSucc_succ, hx0_zero])
      rw [h0]; exact WithBot.bot_lt_coe 0
    · have hδ_lt_half : δ < 1 / 2 := by dsimp [δ]; linarith [(hbnd 1).2]
      have hmid : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 ≤
          (Real.log ((100 / 9 : ℝ) * (1 / 2 - δ) ^ 2) : WithBot ℝ) := intervalMax_le fun t ht ↦ by
        rw [nodeInterval_two_zero] at ht
        rw [sumOfTranslates_tentLogKernel_of_mem, ← tentLogKernel_neg (t - x 0),
          ← tentLogKernel_neg (t - x 1),
          show -(t - x 0) = (a - t) - δ by dsimp [a, δ]; ring,
          show -(t - x 1) = (a - t) + δ by dsimp [a, δ]; ring]
        exact tentLogKernel_pair_le_of_ge_two_fifths hδ_pos.le (by dsimp [a, δ]; linarith [ht.2])
      refine hmid.trans_lt ?_
      change ((_ : ℝ) : WithBot ℝ) < ((0 : ℝ) : WithBot ℝ)
      rw [WithBot.coe_lt_coe]
      have h12 : 0 < 1 / 2 - δ := by linarith
      have h21 : 1 / 2 - δ < 1 / 10 := by linarith
      exact Real.log_neg (by positivity) (by nlinarith)

private lemma intervalMax_tentLogKernel_two_lt_zero {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hpos : 0 < x 1 - x 0) :
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 < 0 := by
  obtain ⟨hbnd, _⟩ := mem_closedSimplex_iff.mp hx
  set a := (x 0 + x 1) / 2; set δ := (x 1 - x 0) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  rcases le_or_gt δ (2 / 5 : ℝ) with h45 | h45
  · refine (intervalMax_tentLogKernel_two_le_of_le_two_fifths hx h45).trans_lt ?_
    change ((_ : ℝ) : WithBot ℝ) < ((0 : ℝ) : WithBot ℝ)
    rw [WithBot.coe_lt_coe]
    have hpos1 : 0 < 1 - (20 / 9 : ℝ) * δ := by linarith
    have hlt1 : 1 - (20 / 9 : ℝ) * δ < 1 := by linarith
    exact Real.log_neg hpos1 hlt1
  · rcases eq_or_lt_of_le (hbnd 1).2 with hx1_one | hx1_lt
    · have h2 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 = ⊥ :=
        isSingularKernel_tentLogKernel.intervalMax_eq_bot_of_extNode_eq zeroField (fun _ ↦ 1) x
          (by rw [show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
            show (2 : Fin 3).succ = Fin.last 3 from rfl,
            extNode_castSucc_succ, extNode_last, hx1_one])
      rw [h2]; exact WithBot.bot_lt_coe 0
    · have hδ_lt_half : δ < 1 / 2 := by dsimp [δ]; linarith [(hbnd 0).1]
      have hmid : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 ≤
          (Real.log ((100 / 9 : ℝ) * (1 / 2 - δ) ^ 2) : WithBot ℝ) := intervalMax_le fun t ht ↦ by
        rw [nodeInterval_two_two] at ht
        rw [sumOfTranslates_tentLogKernel_of_mem,
          show t - x 0 = (t - a) + δ by dsimp [a, δ]; ring,
          show t - x 1 = (t - a) - δ by dsimp [a, δ]; ring, add_comm]
        exact tentLogKernel_pair_le_of_ge_two_fifths hδ_pos.le (by dsimp [a, δ]; linarith [ht.1])
      refine hmid.trans_lt ?_
      change ((_ : ℝ) : WithBot ℝ) < ((0 : ℝ) : WithBot ℝ)
      rw [WithBot.coe_lt_coe]
      have h12 : 0 < 1 / 2 - δ := by linarith
      have h21 : 1 / 2 - δ < 1 / 10 := by linarith
      exact Real.log_neg (by positivity) (by nlinarith)

/-- For $\mathbf{x} \in \overline{S}_2$, $\overline{m}(\mathbf{x}) \le 0$, with equality if and
only if $x_1 - x_0 = 0$ ($\delta = 0$) or $x_1 - x_0 = 1/5$ ($\delta = 1/10$). -/
theorem maxIntervalMax_tentLogKernel_eq_zero_iff {x : Fin 2 → ℝ} (hx : x ∈ closedSimplex 2) :
    maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x = 0 ↔
      x 1 - x 0 = 0 ∨ x 1 - x 0 = 1 / 5 := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hx
  have hx01 : x 0 ≤ x 1 := hmono (by decide)
  refine ⟨fun heq ↦ ?_, fun hcase ↦ le_antisymm (maxIntervalMax_tentLogKernel_nonpos x) ?_⟩
  · by_contra hnot; push Not at hnot
    have hpos : 0 < x 1 - x 0 := lt_of_le_of_ne (sub_nonneg.mpr hx01) (Ne.symm hnot.1)
    have hlt : maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x < 0 := by
      rw [maxIntervalMax_def, Finset.sup'_lt_iff]; intro j _; fin_cases j
      · exact intervalMax_tentLogKernel_zero_lt_zero hx hpos
      · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 < 0
        rw [intervalMax_tentLogKernel_one hx]
        have hne : tentLogKernel ((x 1 - x 0) / 2) ≠ 0 := by
          intro h
          have habs : |(x 1 - x 0) / 2| = 1 / 10 := tentLogKernel_eq_zero_iff.mp h
          rw [abs_of_pos (by linarith)] at habs
          apply hnot.2; linarith
        have hlt0 : tentLogKernel ((x 1 - x 0) / 2) < 0 :=
          lt_of_le_of_ne (tentLogKernel_nonpos _) hne
        cases hv : tentLogKernel ((x 1 - x 0) / 2) with
        | bot => exact WithBot.bot_lt_coe 0
        | coe r =>
          rw [hv] at hlt0
          have hr : r < 0 := WithBot.coe_lt_coe.mp hlt0
          change ((r : WithBot ℝ) + (r : WithBot ℝ)) < ((0 : ℝ) : WithBot ℝ)
          rw [← WithBot.coe_add, WithBot.coe_lt_coe]; linarith
      · exact intervalMax_tentLogKernel_two_lt_zero hx hpos
    exact hlt.ne heq
  · rcases hcase with h0 | h15
    · have hxeq : x 0 = x 1 := by linarith
      by_cases hx0 : 1 / 10 ≤ x 0
      · have hev : sumOfTranslates tentLogKernel zeroField (fun _ ↦ 1) x (x 0 - 1 / 10) = 0 := by
          rw [sumOfTranslates_tentLogKernel_of_mem, ← hxeq,
            show x 0 - 1 / 10 - x 0 = -(1 / 10) by ring, tentLogKernel_neg,
            tentLogKernel_eq_zero_iff.mpr (by norm_num), zero_add]
        exact hev ▸ (le_intervalMax isKernelFunction_tentLogKernel (isFieldFunction_zeroField 2)
          (fun _ ↦ zero_le_one) hx
          (by rw [nodeInterval_two_zero]; exact ⟨by linarith, by linarith⟩)).trans
          (intervalMax_le_maxIntervalMax _ _ _ x 0)
      · push Not at hx0
        have hev : sumOfTranslates tentLogKernel zeroField (fun _ ↦ 1) x (x 0 + 1 / 10) = 0 := by
          rw [sumOfTranslates_tentLogKernel_of_mem, ← hxeq, add_sub_cancel_left,
            tentLogKernel_eq_zero_iff.mpr (by norm_num), zero_add]
        exact hev ▸ (le_intervalMax isKernelFunction_tentLogKernel (isFieldFunction_zeroField 2)
          (fun _ ↦ zero_le_one) hx
          (by rw [nodeInterval_two_two, ← hxeq]
              exact ⟨by linarith, by linarith [(hbnd 0).2]⟩)).trans
          (intervalMax_le_maxIntervalMax _ _ _ x 2)
    · have h1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 = 0 := by
        rw [intervalMax_tentLogKernel_one hx, show (x 1 - x 0) / 2 = 1 / 10 by linarith,
          tentLogKernel_eq_zero_iff.mpr (by norm_num), zero_add]
      exact h1 ▸ intervalMax_le_maxIntervalMax _ _ _ x 1

private lemma log_twenty_five_div_eighty_one_lt_maxIntervalMax {x : Fin 2 → ℝ}
    (hx : x ∈ closedSimplex 2) (hne : x ≠ ![0, 1]) :
    (Real.log (25 / 81 : ℝ) : WithBot ℝ) <
      maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hx
  have hx01 : x 0 ≤ x 1 := hmono (by decide)
  set δ := (x 1 - x 0) / 2
  have hδ_lt_half : δ < 1 / 2 := by
    by_contra! hge
    have h0 : x 0 = 0 := by dsimp [δ] at hge; linarith [(hbnd 0).1, (hbnd 1).2]
    have h1 : x 1 = 1 := by dsimp [δ] at hge; linarith [(hbnd 0).1, (hbnd 1).2]
    exact hne (by ext i; fin_cases i <;> simp [h0, h1])
  by_cases hδ10 : δ ≤ 1 / 10
  · have hlog_lt : (Real.log (25 / 81 : ℝ) : WithBot ℝ) < (Real.log (7 / 9 : ℝ) : WithBot ℝ) :=
      WithBot.coe_lt_coe.mpr (Real.log_lt_log (by norm_num) (by norm_num))
    have hδ_le_25 : δ ≤ 2 / 5 := by linarith
    have h79_le : (7 / 9 : ℝ) ≤ 1 - (20 / 9 : ℝ) * δ := by linarith
    rcases le_or_gt (1 / 10 : ℝ) (x 0) with hx0 | hx0
    · have hm0 := intervalMax_tentLogKernel_zero_eq_of_interior hx hδ_le_25 (by linarith)
      refine hlog_lt.trans_le ((WithBot.coe_le_coe.mpr ?_).trans
        (hm0.symm ▸ intervalMax_le_maxIntervalMax _ _ _ x 0))
      exact Real.log_le_log (by norm_num) h79_le
    · have hx1_le : x 1 + 1 / 10 ≤ 1 := by
        have hx1_eq : x 1 = x 0 + 2 * δ := by dsimp [δ]; ring
        linarith
      have hm2 := intervalMax_tentLogKernel_two_eq_of_interior hx hδ_le_25 hx1_le
      refine hlog_lt.trans_le ((WithBot.coe_le_coe.mpr ?_).trans
        (hm2.symm ▸ intervalMax_le_maxIntervalMax _ _ _ x 2))
      exact Real.log_le_log (by norm_num) h79_le
  · push Not at hδ10
    have hδ_lt_one : δ < 1 := by linarith
    have h1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
        (Real.log ((100 / 81 : ℝ) * (1 - δ) ^ 2) : WithBot ℝ) := by
      rw [intervalMax_tentLogKernel_one hx,
        tentLogKernel_of_ge_one_tenth_lt_one hδ10.le hδ_lt_one, ← WithBot.coe_add,
        ← Real.log_mul (by linarith) (by linarith)]
      congr 2; ring
    refine (WithBot.coe_lt_coe.mpr (Real.log_lt_log (by norm_num) ?_)).trans_le
      (h1.symm ▸ intervalMax_le_maxIntervalMax _ _ _ x 1)
    have h1d : (1 / 2 : ℝ) < 1 - δ := by linarith
    nlinarith [show (25 / 81 : ℝ) = (100 / 81 : ℝ) * (1 / 2) ^ 2 by norm_num]

private lemma maxIntervalMax_tentLogKernel_zero_one :
    maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) ![0, 1] =
      (Real.log (25 / 81 : ℝ) : WithBot ℝ) := by
  have hcl : (![0, 1] : Fin 2 → ℝ) ∈ closedSimplex 2 := by
    rw [mem_closedSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h0 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) ![0, 1] 0 = ⊥ :=
    isSingularKernel_tentLogKernel.intervalMax_eq_bot_of_extNode_eq zeroField (fun _ ↦ 1) ![0, 1]
      (by rw [Fin.castSucc_zero, extNode_zero,
        show (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ from rfl,
        extNode_castSucc_succ]; simp)
  have h2 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) ![0, 1] 2 = ⊥ :=
    isSingularKernel_tentLogKernel.intervalMax_eq_bot_of_extNode_eq zeroField (fun _ ↦ 1) ![0, 1]
      (by rw [show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
        show (2 : Fin 3).succ = Fin.last 3 from rfl,
        extNode_castSucc_succ, extNode_last]; simp)
  have h1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) ![0, 1] 1 =
      (Real.log (25 / 81 : ℝ) : WithBot ℝ) := by
    rw [intervalMax_tentLogKernel_one hcl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    rw [tentLogKernel_of_ge_one_tenth_lt_one (by norm_num) (by norm_num), ← WithBot.coe_add,
      ← Real.log_mul (by norm_num) (by norm_num)]
    congr 2; norm_num
  refine le_antisymm ?_ (h1 ▸ intervalMax_le_maxIntervalMax _ _ _ ![0, 1] 1)
  rw [maxIntervalMax_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
  fin_cases j <;> simp [h0, h1, h2]

/-- For `tentLogKernel` and `zeroField`, $M(\overline{S}_2) = \log(25/81)$. -/
theorem minimaxVal_tentLogKernel_closedSimplex :
    minimaxVal tentLogKernel zeroField (fun _ ↦ 1) (closedSimplex 2) =
      (Real.log (25 / 81 : ℝ) : WithBot ℝ) := by
  have hcl : (![0, 1] : Fin 2 → ℝ) ∈ closedSimplex 2 := by
    rw [mem_closedSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [minimaxVal_def]; refine le_antisymm ?_ (le_csInf ((nonempty_closedSimplex 2).image _) ?_)
  · exact maxIntervalMax_tentLogKernel_zero_one ▸
      csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hcl)
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x = ![0, 1]
    · subst h; exact maxIntervalMax_tentLogKernel_zero_one.ge
    · exact (log_twenty_five_div_eighty_one_lt_maxIntervalMax hx h).le

/-- For `tentLogKernel` and `zeroField`, $M(S_2) = \log(25/81)$. -/
theorem minimaxVal_tentLogKernel_openSimplex :
    minimaxVal tentLogKernel zeroField (fun _ ↦ 1) (openSimplex 2) =
      (Real.log (25 / 81 : ℝ) : WithBot ℝ) := by
  rw [minimaxVal_openSimplex_eq_closedSimplex isSingularKernel_tentLogKernel
    (isFieldFunction_zeroField 2) (fun _ ↦ zero_lt_one), minimaxVal_tentLogKernel_closedSimplex]

/-- Uniqueness of the minimax node system (part (b)): in $\overline{S}_2$,
$\overline{m}(\mathbf{x}) = M(S_2)$ holds if and only if $\mathbf{x} = (0, 1) \in \partial S_2$
(hence no node system in $S_2$ attains the minimax value). -/
theorem maxIntervalMax_tentLogKernel_eq_minimaxVal_iff {x : Fin 2 → ℝ} (hx : x ∈ closedSimplex 2) :
    maxIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x =
      minimaxVal tentLogKernel zeroField (fun _ ↦ 1) (openSimplex 2) ↔ x = ![0, 1] := by
  rw [minimaxVal_tentLogKernel_openSimplex]
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ maxIntervalMax_tentLogKernel_zero_one⟩
  by_contra hne; exact (log_twenty_five_div_eighty_one_lt_maxIntervalMax hx hne).ne' heq

private lemma minIntervalMax_tentLogKernel_le_equi {x : Fin 2 → ℝ} (hx : x ∈ closedSimplex 2) :
    minIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x ≤
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
  obtain ⟨hbnd, hmono⟩ := mem_closedSimplex_iff.mp hx
  have hx01 : x 0 ≤ x 1 := hmono (by decide)
  set δ := (x 1 - x 0) / 2
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ_pos_equi := tentEquiDelta_pos
  have hδ_lt_equi := tentEquiDelta_lt_one_tenth
  by_cases hd_le : δ ≤ tentEquiDelta
  · refine (minIntervalMax_le_intervalMax _ _ _ x 1).trans ?_
    rw [intervalMax_tentLogKernel_one hx]
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · have hd_zero : (x 1 - x 0) / 2 = 0 := h0.symm
      rw [hd_zero, tentLogKernel_zero, WithBot.add_bot]; exact bot_le
    · rw [tentLogKernel_of_pos_le_one_tenth hpos (hd_le.trans hδ_lt_equi.le),
        ← WithBot.coe_add, ← Real.log_mul (by linarith) (by linarith), WithBot.coe_le_coe]
      refine Real.log_le_log (by positivity) ?_
      rw [← tentEquiDelta_sq_eq]
      have h10 : 10 * δ ≤ 10 * tentEquiDelta := by linarith
      have h0d : 0 ≤ 10 * δ := by linarith
      nlinarith
  · push Not at hd_le
    by_cases h45 : δ ≤ 2 / 5
    · refine (minIntervalMax_le_intervalMax _ _ _ x 0).trans ?_
      refine (intervalMax_tentLogKernel_zero_le_of_le_two_fifths hx h45).trans ?_
      rw [WithBot.coe_le_coe]
      have hpos1 : 0 < 1 - (20 / 9 : ℝ) * δ := by linarith
      have hle1 : 1 - (20 / 9 : ℝ) * δ ≤ 1 - (20 / 9 : ℝ) * tentEquiDelta := by linarith
      exact Real.log_le_log hpos1 hle1
    · push Not at h45
      refine (minIntervalMax_le_intervalMax _ _ _ x 1).trans ?_
      rw [intervalMax_tentLogKernel_one hx]
      have hδ_le_half : δ ≤ 1 / 2 := by dsimp [δ]; linarith [(hbnd 0).1, (hbnd 1).2]
      rcases eq_or_lt_of_le hδ_le_half with hhalf | hlt_half
      · have h25 : tentLogKernel δ + tentLogKernel δ = (Real.log (25 / 81 : ℝ) : WithBot ℝ) := by
          rw [hhalf, tentLogKernel_of_ge_one_tenth_lt_one (by norm_num) (by norm_num),
            ← WithBot.coe_add, ← Real.log_mul (by norm_num) (by norm_num)]
          congr 2; norm_num
        rw [h25, WithBot.coe_le_coe]
        exact Real.log_le_log (by norm_num) (by linarith)
      · have hδ_ge : (1 / 10 : ℝ) ≤ δ := by linarith
        have hδ_lt_one : δ < 1 := by linarith
        rw [tentLogKernel_of_ge_one_tenth_lt_one hδ_ge hδ_lt_one, ← WithBot.coe_add,
          ← Real.log_mul (by linarith) (by linarith), WithBot.coe_le_coe]
        refine Real.log_le_log (by positivity) ?_
        have h1d : 1 - δ < 3 / 5 := by linarith
        have h1d0 : 0 < 1 - δ := by linarith
        nlinarith [show (10 / 9 : ℝ) * (3 / 5) * ((10 / 9 : ℝ) * (3 / 5)) = 4 / 9 by norm_num,
          show (4 / 9 : ℝ) ≤ 1 - (20 / 9 : ℝ) * tentEquiDelta by linarith]

/-- For `tentLogKernel` and `zeroField`, $m(\overline{S}_2) = \log(1 - \frac{20}{9} \delta_0)$. -/
theorem maximinVal_tentLogKernel_closedSimplex :
    maximinVal tentLogKernel zeroField (fun _ ↦ 1) (closedSimplex 2) =
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
  have ha_mem : (1 / 2 : ℝ) ∈ Set.Icc (tentEquiDelta + 1 / 10) (1 - tentEquiDelta - 1 / 10) := by
    have h0 := tentEquiDelta_pos; have h1 := tentEquiDelta_lt_one_tenth; constructor <;> linarith
  obtain ⟨hreg, heq, hmax⟩ := exists_equioscillation_continuum_tentLogKernel (1 / 2) ha_mem
  have hmin_eq : minIntervalMax tentLogKernel zeroField (fun _ ↦ 1)
      ![1 / 2 - tentEquiDelta, 1 / 2 + tentEquiDelta] =
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
    have h0 := (isEquioscillationPoint_iff_eq_minIntervalMax.mp heq 0).symm
    have h0' := (isEquioscillationPoint_iff_eq_maxIntervalMax.mp heq 0).symm
    exact h0.trans (h0'.symm.trans hmax)
  have hbdd : BddAbove (minIntervalMax tentLogKernel zeroField (fun _ ↦ 1) '' closedSimplex 2) :=
    ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact minIntervalMax_tentLogKernel_le_equi hx⟩
  rw [maximinVal_def]; refine le_antisymm (csSup_le' ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact minIntervalMax_tentLogKernel_le_equi hx
  · exact hmin_eq ▸ le_csSup hbdd (Set.mem_image_of_mem _
      (openSimplex_subset_closedSimplex 2 ((mem_regularitySet_iff.mp hreg).1)))

/-- For `tentLogKernel` and `zeroField`, $m(S_2) = \log(1 - \frac{20}{9} \delta_0)$. -/
theorem maximinVal_tentLogKernel_openSimplex :
    maximinVal tentLogKernel zeroField (fun _ ↦ 1) (openSimplex 2) =
      (Real.log (1 - (20 / 9 : ℝ) * tentEquiDelta) : WithBot ℝ) := by
  rw [maximinVal_openSimplex_eq_closedSimplex isSingularKernel_tentLogKernel
    (isFieldFunction_zeroField 2) (fun _ ↦ zero_le_one), maximinVal_tentLogKernel_closedSimplex]

/-- Multiple maximin node systems in $Y$ (part (c)): every
$a \in [\delta_0 + 1/10, 1 - \delta_0 - 1/10]$ yields a regular maximin configuration
$\mathbf{x}(a) = (a - \delta_0, a + \delta_0) \in Y$, producing uncountably many distinct maximin
node systems. -/
theorem exists_distinct_maximin_tentLogKernel :
    ∀ a ∈ Set.Icc (tentEquiDelta + 1 / 10) (1 - tentEquiDelta - 1 / 10),
      let x : Fin 2 → ℝ := ![a - tentEquiDelta, a + tentEquiDelta]
      x ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1) ∧
        minIntervalMax tentLogKernel zeroField (fun _ ↦ 1) x =
          maximinVal tentLogKernel zeroField (fun _ ↦ 1) (openSimplex 2) := by
  intro a ha; dsimp only
  obtain ⟨hreg, heq, hmax⟩ := exists_equioscillation_continuum_tentLogKernel a ha
  refine ⟨hreg, ?_⟩
  rw [maximinVal_tentLogKernel_openSimplex]
  exact ((isEquioscillationPoint_iff_eq_minIntervalMax.mp heq 0).symm).trans
    (((isEquioscillationPoint_iff_eq_maxIntervalMax.mp heq 0)).trans hmax)

/-- Explicit strict-majorization witnesses in $Y$ for `tentLogKernel` (part (d)):
$\mathbf{x} = (3/10, 3/5)$ and $\mathbf{y} = (1/5, 7/10)$ both belong to $Y$ and satisfy
$m_j(\mathbf{y}) < m_j(\mathbf{x})$ for every $j \in \mathrm{Fin}\,3$. -/
theorem strict_majorization_tentLogKernel_witnesses :
    let x : Fin 2 → ℝ := ![3 / 10, 3 / 5]
    let y : Fin 2 → ℝ := ![1 / 5, 7 / 10]
    x ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1) ∧
      y ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1) ∧
      x ≠ y ∧ ∀ j : Fin 3,
        intervalMax tentLogKernel zeroField (fun _ ↦ 1) y j <
          intervalMax tentLogKernel zeroField (fun _ ↦ 1) x j := by
  dsimp only
  let x : Fin 2 → ℝ := ![3 / 10, 3 / 5]
  let y : Fin 2 → ℝ := ![1 / 5, 7 / 10]
  have hx_open : x ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · change 0 < (3 / 10 : ℝ) ∧ (3 / 10 : ℝ) < 1; norm_num
      · change 0 < (3 / 5 : ℝ) ∧ (3 / 5 : ℝ) < 1; norm_num
    · fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · change (3 / 10 : ℝ) < 3 / 5; norm_num
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
  have hy_open : y ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · change 0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) < 1; norm_num
      · change 0 < (7 / 10 : ℝ) ∧ (7 / 10 : ℝ) < 1; norm_num
    · fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢; norm_num
  have hx_cl := openSimplex_subset_closedSimplex 2 hx_open
  have hy_cl := openSimplex_subset_closedSimplex 2 hy_open
  have hxm0 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 =
      (Real.log (2 / 3 : ℝ) : WithBot ℝ) := by
    have h := intervalMax_tentLogKernel_zero_eq_of_interior hx_cl (by simp [x]; norm_num)
      (by simp [x]; norm_num)
    have hval : 1 - (20 / 9 : ℝ) * ((x 1 - x 0) / 2) = 2 / 3 := by simp [x]; norm_num
    rwa [hval] at h
  have hxm1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 =
      (Real.log ((10 / 9 * (17 / 20)) ^ 2 : ℝ) : WithBot ℝ) := by
    rw [intervalMax_tentLogKernel_one hx_cl]
    have hdiff : (x 1 - x 0) / 2 = 3 / 20 := by simp [x]; norm_num
    rw [hdiff, tentLogKernel_of_ge_one_tenth_lt_one (by norm_num) (by norm_num),
      ← WithBot.coe_add, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hxm2 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 =
      (Real.log (2 / 3 : ℝ) : WithBot ℝ) := by
    have h := intervalMax_tentLogKernel_two_eq_of_interior hx_cl (by simp [x]; norm_num)
      (by simp [x]; norm_num)
    have hval : 1 - (20 / 9 : ℝ) * ((x 1 - x 0) / 2) = 2 / 3 := by simp [x]; norm_num
    rwa [hval] at h
  have hym0 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 0 =
      (Real.log (4 / 9 : ℝ) : WithBot ℝ) := by
    have h := intervalMax_tentLogKernel_zero_eq_of_interior hy_cl (by simp [y]; norm_num)
      (by simp [y]; norm_num)
    have hval : 1 - (20 / 9 : ℝ) * ((y 1 - y 0) / 2) = 4 / 9 := by simp [y]; norm_num
    rwa [hval] at h
  have hym1 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 1 =
      (Real.log ((10 / 9 * (3 / 4)) ^ 2 : ℝ) : WithBot ℝ) := by
    rw [intervalMax_tentLogKernel_one hy_cl]
    have hdiff : (y 1 - y 0) / 2 = 1 / 4 := by simp [y]; norm_num
    rw [hdiff, tentLogKernel_of_ge_one_tenth_lt_one (by norm_num) (by norm_num),
      ← WithBot.coe_add, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hym2 : intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 2 =
      (Real.log (4 / 9 : ℝ) : WithBot ℝ) := by
    have h := intervalMax_tentLogKernel_two_eq_of_interior hy_cl (by simp [y]; norm_num)
      (by simp [y]; norm_num)
    have hval : 1 - (20 / 9 : ℝ) * ((y 1 - y 0) / 2) = 4 / 9 := by simp [y]; norm_num
    rwa [hval] at h
  have hx_reg : x ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1) := by
    rw [mem_regularitySet_iff]; refine ⟨hx_open, fun j ↦ ?_⟩
    fin_cases j
    · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0 ≠ ⊥
      rw [hxm0]; exact WithBot.coe_ne_bot
    · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1 ≠ ⊥
      rw [hxm1]; exact WithBot.coe_ne_bot
    · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2 ≠ ⊥
      rw [hxm2]; exact WithBot.coe_ne_bot
  have hy_reg : y ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1) := by
    rw [mem_regularitySet_iff]; refine ⟨hy_open, fun j ↦ ?_⟩
    fin_cases j
    · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 0 ≠ ⊥
      rw [hym0]; exact WithBot.coe_ne_bot
    · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 1 ≠ ⊥
      rw [hym1]; exact WithBot.coe_ne_bot
    · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 2 ≠ ⊥
      rw [hym2]; exact WithBot.coe_ne_bot
  refine ⟨hx_reg, hy_reg, fun hxy ↦ by
    have h0 := congr_fun hxy 0; dsimp [x, y] at h0; norm_num at h0, fun j ↦ ?_⟩
  change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y j <
    intervalMax tentLogKernel zeroField (fun _ ↦ 1) x j
  fin_cases j
  · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 0 <
      intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 0
    rw [hym0, hxm0, WithBot.coe_lt_coe]; exact Real.log_lt_log (by norm_num) (by norm_num)
  · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 1 <
      intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 1
    rw [hym1, hxm1, WithBot.coe_lt_coe]; exact Real.log_lt_log (by norm_num) (by norm_num)
  · change intervalMax tentLogKernel zeroField (fun _ ↦ 1) y 2 <
      intervalMax tentLogKernel zeroField (fun _ ↦ 1) x 2
    rw [hym2, hxm2, WithBot.coe_lt_coe]; exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Strict majorization occurs on the regularity set $Y$ for `tentLogKernel` and `zeroField`
(part (d)): there exist distinct $\mathbf{x}, \mathbf{y} \in Y$ with
$m_j(\mathbf{y}) < m_j(\mathbf{x})$ for all $j \in \mathrm{Fin}\,3$. -/
theorem exists_strict_majorization_tentLogKernel :
    ∃ x ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1),
      ∃ y ∈ regularitySet tentLogKernel zeroField (fun _ ↦ 1),
        x ≠ y ∧ ∀ j : Fin 3,
          intervalMax tentLogKernel zeroField (fun _ ↦ 1) y j <
            intervalMax tentLogKernel zeroField (fun _ ↦ 1) x j :=
  ⟨![3 / 10, 3 / 5], strict_majorization_tentLogKernel_witnesses.1,
    ![1 / 5, 7 / 10], strict_majorization_tentLogKernel_witnesses.2.1,
    strict_majorization_tentLogKernel_witnesses.2.2.1,
    strict_majorization_tentLogKernel_witnesses.2.2.2⟩

end Papers.arxiv_2112_10169
