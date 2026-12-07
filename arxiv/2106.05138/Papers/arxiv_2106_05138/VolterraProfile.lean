module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.PowerVolterra
public import Papers.arxiv_2106_05138.KernelBounds

/-!
# Global Volterra Profile, C¹ Regularity, and Similarity ODE

Formalizes global existence, uniqueness, and regularity of the strictly positive Volterra profile
$y$ on $[0, 1]$ solving $y(z)^{m + 1} = \int_0^z K(z, u) y(u)\,\mathrm{d}u$ from Section 2 of
Okrasińska-Płociniczak and Płociniczak (`arXiv:2106.05138v2`), together with the first-order flux
equation, $C^1$ regularity of $y$ and $G_\alpha y$, and the similarity ODE.

## Main declarations

* `Papers.arxiv_2106_05138.existsUnique_pos_pmeVolterra_Icc`: global existence and
  uniqueness on $[0, 1]$ of a continuous nonnegative solution strictly positive on $(0, 1]$.
* `Papers.arxiv_2106_05138.pmeVolterraProfile`: canonical global Volterra profile $y$,
  with solution predicate `isPowerVolterraSolOn_pmeVolterraProfile`, positivity
  `pmeVolterraProfile_pos`, vanishing `pmeVolterraProfile_zero`, uniform and localized power bounds
  `pmeVolterraProfile_le_unif` and `pmeVolterraProfile_bounds_on_Icc`, uniqueness
  `pmeVolterraProfile_unique`, and inner Volterra representation
  `pmeVolterraProfile_rpow_eq_volterraF`.
* `Papers.arxiv_2106_05138.hasDerivAt_pmeVolterraProfile_rpow`,
  `Papers.arxiv_2106_05138.hasDerivAt_pmeVolterraProfile`,
  `Papers.arxiv_2106_05138.pmeVolterraProfile_flux_eq`,
  `Papers.arxiv_2106_05138.deriv_pmeVolterraProfile_pos`,
  `Papers.arxiv_2106_05138.continuousOn_deriv_pmeVolterraProfile`,
  `Papers.arxiv_2106_05138.hasDerivWithinAt_pmeVolterraProfile_one`,
  `Papers.arxiv_2106_05138.derivWithin_pmeVolterraProfile_one_pos`,
  `Papers.arxiv_2106_05138.exists_deriv_rpow_le_pmeVolterraProfile`: $C^1$ regularity
  of $y^{m + 1}$ and $y$ on $(0, 1)$, left differentiability at $1$, strict positivity of the
  derivative, and power-law bound on $y'$.
* `Papers.arxiv_2106_05138.differentiableAt_gAlphaOp_pmeVolterraProfile`,
  `Papers.arxiv_2106_05138.hasDerivAt_flux_pmeVolterraProfile`: differentiability of
  $G_\alpha y$ on $(0, 1)$ and the second-order similarity ODE
  $(y^m y')' = A G_\alpha y + B(1 - z)(G_\alpha y)'$.

## Source correspondence

* `arXiv:2106.05138v2` (`main3.tex`, Section 2):
  - `\label{eqn:VolterraRobin}`, `\label{eqn:YBounds}`: `existsUnique_pos_pmeVolterra_Icc`,
    `pmeVolterraProfile`, `pmeVolterraProfile_bounds_on_Icc`.
  - `\label{eqn:VolterraEquationF}`: `pmeVolterraProfile_rpow_eq_volterraF`.
  - `\label{eqn:yy'}`: `hasDerivAt_pmeVolterraProfile_rpow`, `hasDerivAt_pmeVolterraProfile`,
    `pmeVolterraProfile_flux_eq`.
  - `\label{eqn:EquationY}`: `differentiableAt_gAlphaOp_pmeVolterraProfile`,
    `hasDerivAt_flux_pmeVolterraProfile`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

/-! ### Global Volterra Solution on `[0, 1]` -/

private lemma mid_mem_Ioo {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (z + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith, by linarith⟩

private lemma pmeKernelLower_le_upperUnif {α a b m A B X : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hX0 : 0 < X) (hX1 : X < 1) :
    pmeKernelLowerPaper α a b m B X ≤ pmeKernelUpperUnif α b m A B := by
  have hlo := fractionalPmeKernel_ge_paper hα1 ha hb0 hb1 hm hA hB.le hX1 le_rfl hX0.le le_rfl
    (α := α) (a := a) (b := b) (m := m) (A := A) (B := B)
  have hhi := fractionalPmeKernel_le_unif hα0 hα1 ha hb0 hm hA hB.le le_rfl hX0.le hX1.le
    (α := α) (a := a) (b := b) (m := m) (A := A) (B := B)
  exact le_of_mul_le_mul_right (hlo.trans hhi) (Real.rpow_pos_of_pos (by linarith) _)

private lemma pmeKernelLower_le_upperPaper {α a b m A B X : ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hX0 : 0 < X) (hX1 : X < 1) :
    pmeKernelLowerPaper α a b m B X ≤ pmeKernelUpperPaper α b m A B X := by
  have hlo := fractionalPmeKernel_ge_paper hα1 ha hb0 hb1 hm hA hB.le hX1 le_rfl hX0.le le_rfl
    (α := α) (a := a) (b := b) (m := m) (A := A) (B := B)
  have hhi := fractionalPmeKernel_le_paper hα1 ha hb0 hb1 hm hA hB.le hX1 le_rfl hX0.le le_rfl
    (α := α) (a := a) (b := b) (m := m) (A := A) (B := B)
  exact le_of_mul_le_mul_right (hlo.trans hhi) (Real.rpow_pos_of_pos (by linarith) _)

private lemma pmeKernel_local_data {α a b m A B X : ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hX0 : 0 < X) (hX1 : X < 1) :
    ContinuousOn (Function.uncurry (fractionalPmeKernel α a b m A B)) (Icc 0 X ×ˢ Icc 0 X) ∧
    0 < pmeKernelLowerPaper α a b m B X ∧
    pmeKernelLowerPaper α a b m B X ≤ pmeKernelUpperPaper α b m A B X ∧
    (∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z,
      pmeKernelLowerPaper α a b m B X * (z - s) ^ (1 - α) ≤ fractionalPmeKernel α a b m A B z s) ∧
    (∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z,
      fractionalPmeKernel α a b m A B z s ≤ pmeKernelUpperPaper α b m A B X * (z - s) ^ (1 - α)) :=
  ⟨(continuousOn_fractionalPmeKernel hα1 ha hb0 hm hA hB.le).mono
      (prod_mono (Icc_subset_Icc_right hX1.le) (Icc_subset_Icc_right hX1.le)),
    pmeKernelLowerPaper_pos hα1 hm hB hX1,
    pmeKernelLower_le_upperPaper hα1 ha hb0 hb1 hm hA hB hX0 hX1,
    fun _ hz _ hs ↦ fractionalPmeKernel_ge_paper hα1 ha hb0 hb1 hm hA hB.le hX1 hs.1 hs.2 hz.2,
    fun _ hz _ hs ↦ fractionalPmeKernel_le_paper hα1 ha hb0 hb1 hm hA hB.le hX1 hs.1 hs.2 hz.2⟩

private lemma existsUnique_pmeVolterra_local {α a b m A B X : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hX0 : 0 < X) (hX1 : X < 1) :
    ∃ y : ℝ → ℝ,
      IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m X y ∧
      (∀ z ∈ Ioc (0 : ℝ) X, 0 < y z) ∧
      (∀ z ∈ Icc (0 : ℝ) X,
        y z ≤ (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m) *
          z ^ ((2 - α) / m)) ∧
      ∀ y' : ℝ → ℝ,
        IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m X y' →
        (∀ z ∈ Ioc (0 : ℝ) X, 0 < y' z) → EqOn y' y (Icc 0 X) := by
  obtain ⟨hK_cont, hKm, _, hK_lo, _⟩ :=
    pmeKernel_local_data hα1 ha hb0 hb1 hm hA hB hX0 hX1
  have hKmp := pmeKernelLower_le_upperUnif hα0 hα1 ha hb0 hb1 hm hA hB hX0 hX1
  have hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z,
      fractionalPmeKernel α a b m A B z s ≤ pmeKernelUpperUnif α b m A B * (z - s) ^ (1 - α) :=
    fun z hz s hs ↦ fractionalPmeKernel_le_unif hα0 hα1 ha hb0 hm hA hB.le hs.1 hs.2
      (hz.2.trans hX1.le)
  obtain ⟨y, hy_sol, hy_pos, hy_bds, hy_uniq⟩ :=
    existsUnique_pos_isPowerVolterraSolOn hX0 hm (sub_nonneg.mpr hα1.le)
      hKm hKmp hK_cont hK_lo hK_hi
  refine ⟨y, hy_sol, hy_pos, fun z hz ↦ ?_, hy_uniq⟩
  simpa only [show (1 - α + 1) / m = (2 - α) / m by ring] using (hy_bds z hz).2

private lemma pme_eqOn_of_pos_local {α a b m A B X : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hX0 : 0 < X) (hX1 : X < 1)
    (hy₁ : IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m X y₁)
    (hy₂ : IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m X y₂)
    (hy₁_pos : ∀ z ∈ Ioc (0 : ℝ) X, 0 < y₁ z)
    (hy₂_pos : ∀ z ∈ Ioc (0 : ℝ) X, 0 < y₂ z) :
    EqOn y₁ y₂ (Icc 0 X) := by
  obtain ⟨hK_cont, hKm, hKmp, hK_lo, hK_hi⟩ :=
    pmeKernel_local_data hα1 ha hb0 hb1 hm hA hB hX0 hX1
  exact hy₁.eqOn_of_pos hy₂ hX0 hm (sub_nonneg.mpr hα1.le) hKm hKmp hK_cont hK_lo hK_hi
    hy₁_pos hy₂_pos

private lemma exists_pmeVolterra_pre {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ y_pre : ℝ → ℝ,
      (∀ X ∈ Ioo (0 : ℝ) 1, IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m X y_pre) ∧
      ContinuousOn y_pre (Ico 0 1) ∧
      (∀ z ∈ Ico (0 : ℝ) 1, 0 ≤ y_pre z) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, 0 < y_pre z) ∧
      ∀ z ∈ Ico (0 : ℝ) 1,
        y_pre z ≤ (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m) := by
  let K := fractionalPmeKernel α a b m A B
  let C_u := (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m)
  have hC_u_nn : 0 ≤ C_u := Real.rpow_nonneg (powerVolterraBetaConst_pos
    (pmeKernelUpperUnif_pos hα1 hm (by linarith)) (sub_nonneg.mpr hα1.le) hm).le _
  let y_loc : ∀ X : ℝ, X ∈ Ioo 0 1 → ℝ → ℝ := fun X hX ↦
    Classical.choose (existsUnique_pmeVolterra_local hα0 hα1 ha hb0 hb1 hm hA hB hX.1 hX.2)
  have hy_loc_spec : ∀ X (hX : X ∈ Ioo 0 1),
      IsPowerVolterraSolOn K m X (y_loc X hX) ∧ (∀ z ∈ Ioc (0 : ℝ) X, 0 < y_loc X hX z) ∧
      (∀ z ∈ Icc (0 : ℝ) X, y_loc X hX z ≤ C_u * z ^ ((2 - α) / m)) ∧
      ∀ y' : ℝ → ℝ, IsPowerVolterraSolOn K m X y' →
        (∀ z ∈ Ioc (0 : ℝ) X, 0 < y' z) → EqOn y' (y_loc X hX) (Icc 0 X) := fun X hX ↦
    Classical.choose_spec (existsUnique_pmeVolterra_local hα0 hα1 ha hb0 hb1 hm hA hB hX.1 hX.2)
  let y_pre : ℝ → ℝ := fun z ↦
    if hz : 0 ≤ z ∧ z < 1 then y_loc ((z + 1) / 2) (mid_mem_Ioo hz.1 hz.2) z else 0
  have hy_pre_eq : ∀ X (hX : X ∈ Ioo 0 1), EqOn y_pre (y_loc X hX) (Icc 0 X) := by
    intro X hX z hz
    have hz_mem : 0 ≤ z ∧ z < 1 := ⟨hz.1, hz.2.trans_lt hX.2⟩
    have hXz := mid_mem_Ioo hz.1 hz_mem.2
    have hM : max X ((z + 1) / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hX.1, max_lt hX.2 hXz.2⟩
    have hM_sol := (hy_loc_spec _ hM).1
    have hM_pos := (hy_loc_spec _ hM).2.1
    have heq1 := (hy_loc_spec X hX).2.2.2 (y_loc _ hM) (hM_sol.mono_right (le_max_left _ _))
      fun w hw ↦ hM_pos w ⟨hw.1, hw.2.trans (le_max_left _ _)⟩
    have heq2 := (hy_loc_spec _ hXz).2.2.2 (y_loc _ hM) (hM_sol.mono_right (le_max_right _ _))
      fun w hw ↦ hM_pos w ⟨hw.1, hw.2.trans (le_max_right _ _)⟩
    dsimp only [y_pre]
    split_ifs
    exact (heq2 ⟨hz.1, by linarith [hz_mem.2]⟩).symm.trans (heq1 hz)
  have hy_pre_sol : ∀ X ∈ Ioo (0 : ℝ) 1, IsPowerVolterraSolOn K m X y_pre := by
    intro X hX
    have hX_sol := (hy_loc_spec X hX).1
    have heq := hy_pre_eq X hX
    refine ⟨hX_sol.continuousOn.congr fun z hz ↦ heq hz,
      fun z hz ↦ (heq hz).symm ▸ hX_sol.nonneg hz, fun z hz ↦ ?_⟩
    rw [heq hz, hX_sol.integral_eq hz]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hz.1] at hs; rw [heq ⟨hs.1, hs.2.trans hz.2⟩]
  refine ⟨y_pre, hy_pre_sol, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hX := mid_mem_Ioo hz.1 hz.2
    have hmem : Icc 0 ((z + 1) / 2) ∈ 𝓝[Ico (0 : ℝ) 1] z := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio ((z + 1) / 2), Iio_mem_nhds (by linarith [hz.2]),
        fun w ⟨hw1, hw2⟩ ↦ ⟨hw2.1, hw1.le⟩⟩
    exact ((hy_pre_sol _ hX).continuousOn z ⟨hz.1, by linarith [hz.2]⟩).mono_of_mem_nhdsWithin hmem
  · exact (hy_pre_sol _ (mid_mem_Ioo hz.1 hz.2)).nonneg ⟨hz.1, by linarith [hz.2]⟩
  · have hX := mid_mem_Ioo hz.1.le hz.2
    rw [hy_pre_eq _ hX ⟨hz.1.le, by linarith [hz.2]⟩]
    exact (hy_loc_spec _ hX).2.1 z ⟨hz.1, by linarith [hz.2]⟩
  · have hX := mid_mem_Ioo hz.1 hz.2
    have hz_X : z ∈ Icc 0 ((z + 1) / 2) := ⟨hz.1, by linarith [hz.2]⟩
    rw [hy_pre_eq _ hX hz_X]
    have hpow : z ^ ((2 - α) / m) ≤ 1 :=
      Real.rpow_le_one hz.1 hz.2.le (div_nonneg (by linarith) hm.le)
    exact ((hy_loc_spec _ hX).2.2.1 z hz_X).trans (mul_le_of_le_one_right hC_u_nn hpow)

private lemma pmeVolterra_tail_integral_pos {α a b m A B : ℝ} {y_pre : ℝ → ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B)
    (hy_cont : ContinuousOn y_pre (Ico 0 1))
    (hy_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ y_pre u)
    (hy_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < y_pre u)
    (hK_int : IntervalIntegrable (fun u ↦ fractionalPmeKernel α a b m A B 1 u * y_pre u)
      volume 0 1) :
    0 < ∫ u in (0 : ℝ)..1, fractionalPmeKernel α a b m A B 1 u * y_pre u := by
  let K := fractionalPmeKernel α a b m A B
  obtain ⟨c_K, hc_K, hK_tail⟩ := exists_pos_lower_fractionalPmeKernel_tail hα1 ha hb0 hm hA hB
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1 / 8, le_rfl, by norm_num⟩
    (hy_cont.mono (fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩) :
      ContinuousOn y_pre (Icc (1 / 8 : ℝ) (1 / 4)))
  have hu₀_pos : 0 < y_pre u₀ := hy_pos u₀ ⟨by linarith [hu₀_mem.1], by linarith [hu₀_mem.2]⟩
  have hint_0_18 := hK_int.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
    uIcc (0 : ℝ) (1 / 8) ⊆ uIcc 0 1)
  have hint_18_14 := hK_int.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
    uIcc (1 / 8 : ℝ) (1 / 4) ⊆ uIcc 0 1)
  have hint_14_1 := hK_int.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
    uIcc (1 / 4 : ℝ) 1 ⊆ uIcc 0 1)
  have hnn_0_18 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 8), K 1 u * y_pre u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦
      mul_nonneg (fractionalPmeKernel_nonneg hα1 hb0 hm hA hB.le)
        (hy_nn u ⟨hu.1, by linarith [hu.2]⟩)
  have hnn_14_1 : 0 ≤ ∫ u in (1 / 4 : ℝ)..1, K 1 u * y_pre u := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      mul_nonneg (fractionalPmeKernel_nonneg hα1 hb0 hm hA hB.le)
        (hy_nn u ⟨by linarith [hu.1], hu.2⟩)
  have hpos_18_14 : 0 < ∫ u in (1 / 8 : ℝ)..(1 / 4), K 1 u * y_pre u := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
      intervalIntegrable_const hint_18_14 fun u hu ↦ mul_le_mul
        (hK_tail 1 ⟨by norm_num, le_rfl⟩ u ⟨by linarith [hu.1], hu.2⟩) (hu₀_min hu)
        hu₀_pos.le (fractionalPmeKernel_nonneg hα1 hb0 hm hA hB.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [show (0 : ℝ) < (1 / 4 - 1 / 8 : ℝ) * (c_K * y_pre u₀) by positivity]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_0_18.trans hint_18_14) hint_14_1,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0_18 hint_18_14]
  linarith

private lemma continuousOn_pmeKernel_slice {α a b m A B z : ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fractionalPmeKernel α a b m A B z) (Icc 0 1) :=
  (continuousOn_fractionalPmeKernel hα1 ha hb0 hm hA hB.le).uncurry_left z hz

private lemma tendsto_pmeVolterra_integral_one {α a b m A B M_K C_u : ℝ} {y_pre : ℝ → ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B)
    (hM_K : 0 ≤ M_K) (hC_u : 0 ≤ C_u)
    (hK_bd : ∀ z ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖fractionalPmeKernel α a b m A B z u‖ ≤ M_K)
    (hy_cont : ContinuousOn y_pre (Ico 0 1))
    (hy_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ y_pre u)
    (hy_bd : ∀ u ∈ Ico (0 : ℝ) 1, y_pre u ≤ C_u) :
    Tendsto (fun z ↦ ∫ u in (0 : ℝ)..z, fractionalPmeKernel α a b m A B z u * y_pre u)
      (𝓝[Icc (0 : ℝ) 1] 1)
      (𝓝 (∫ u in (0 : ℝ)..1, fractionalPmeKernel α a b m A B 1 u * y_pre u)) := by
  have hK_joint : ContinuousOn (Function.uncurry (fractionalPmeKernel α a b m A B))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_fractionalPmeKernel hα1 ha hb0 hm hA hB.le
  let F : ℝ → ℝ → ℝ := fun z u ↦
    (Ioo 0 z).indicator (fun u ↦ fractionalPmeKernel α a b m A B z u * y_pre u) u
  have hF_meas : ∀ z ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (F z) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro z hz
    have hK_z : ContinuousOn (fractionalPmeKernel α a b m A B z) (Ioo 0 1) :=
      (continuousOn_pmeKernel_slice hα1 ha hb0 hm hA hB hz).mono Ioo_subset_Icc_self
    have hmeas01 : AEStronglyMeasurable
        (fun u ↦ fractionalPmeKernel α a b m A B z u * y_pre u) (volume.restrict (Ioo 0 1)) :=
      (hK_z.mul (hy_cont.mono Ioo_subset_Ico_self)).aestronglyMeasurable measurableSet_Ioo
    have hmeas_ind : AEStronglyMeasurable (F z) (volume.restrict (Ioo 0 1)) :=
      hmeas01.indicator measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← uIoc_of_le zero_le_one] at hmeas_ind
  have hF_bd : ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1] 1,
      ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ‖F z u‖ ≤ M_K * C_u := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    by_cases huz : u ∈ Ioo 0 z
    · rw [show F z u = fractionalPmeKernel α a b m A B z u * y_pre u from indicator_of_mem huz _,
        norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hy_nn u ⟨hu.1.le, huz.2.trans_le hz.2⟩)]
      exact mul_le_mul (hK_bd z hz u ⟨hu.1.le, hu.2⟩)
        (hy_bd u ⟨hu.1.le, huz.2.trans_le hz.2⟩) (hy_nn u ⟨hu.1.le, huz.2.trans_le hz.2⟩) hM_K
    · rw [show F z u = 0 from indicator_of_notMem huz _, norm_zero]
      exact mul_nonneg hM_K hC_u
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      Tendsto (fun z ↦ F z u) (𝓝[Icc (0 : ℝ) 1] 1)
        (𝓝 (fractionalPmeKernel α a b m A B 1 u * y_pre u)) := by
    have hne : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    have hK_lim : Tendsto (fun z ↦ fractionalPmeKernel α a b m A B z u * y_pre u)
        (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 (fractionalPmeKernel α a b m A B 1 u * y_pre u)) := by
      have hc : ContinuousWithinAt (fun z ↦ fractionalPmeKernel α a b m A B z u) (Icc 0 1) 1 :=
        (hK_joint (1, u) ⟨⟨zero_le_one, le_rfl⟩, ⟨hu.1.le, hu.2⟩⟩).comp
          (g := Function.uncurry (fractionalPmeKernel α a b m A B))
          (f := fun z : ℝ ↦ (z, u))
          (continuousWithinAt_id.prodMk continuousWithinAt_const)
          fun z hz ↦ ⟨hz, ⟨hu.1.le, hu.2⟩⟩
      exact hc.tendsto.mul tendsto_const_nhds
    refine hK_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_le_of_ne hu.2 hu1))] with z hz_gt
    exact (indicator_of_mem (⟨hu.1, hz_gt⟩ : u ∈ Ioo 0 z)
      (fun u ↦ fractionalPmeKernel α a b m A B z u * y_pre u)).symm
  have h_dct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M_K * C_u) (eventually_nhdsWithin_of_forall hF_meas) hF_bd
    intervalIntegrable_const h_lim
  refine h_dct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hz.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hz.2)]

/-- **Global existence and uniqueness on `[0, 1]`**: for $0 \le \alpha < 1$, $a \ge 0$,
$0 < b \le 1$, $m > 0$, $A \ge 0$, and $B > 0$, there exists a unique continuous nonnegative
solution $y$ on $[0, 1]$ of the Volterra equation
$y(z)^{m + 1} = \int_0^z K(z, u) y(u)\,\mathrm{d}u$ that is strictly positive on $(0, 1]$. -/
theorem existsUnique_pos_pmeVolterra_Icc {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ y : ℝ → ℝ,
      MeasureTheory.IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m 1 y ∧
      (∀ z ∈ Ioc (0 : ℝ) 1, 0 < y z) ∧
      ∀ y' : ℝ → ℝ,
        MeasureTheory.IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m 1 y' →
        (∀ z ∈ Ioc (0 : ℝ) 1, 0 < y' z) → EqOn y' y (Icc 0 1) := by
  let C_u := (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m)
  have hC_u_nn : 0 ≤ C_u := Real.rpow_nonneg (powerVolterraBetaConst_pos
    (pmeKernelUpperUnif_pos hα1 hm (by linarith)) (sub_nonneg.mpr hα1.le) hm).le _
  obtain ⟨y_pre, hy_pre_sol, hy_pre_cont, hy_pre_nn, hy_pre_pos, hy_pre_bd⟩ :=
    exists_pmeVolterra_pre hα0 hα1 ha hb0 hb1 hm hA hB
  have hK_joint : ContinuousOn (Function.uncurry (fractionalPmeKernel α a b m A B))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_fractionalPmeKernel hα1 ha hb0 hm hA hB.le
  obtain ⟨M_K, hM_K_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_joint
  have hM_K_nn : 0 ≤ M_K := (norm_nonneg (fractionalPmeKernel α a b m A B 0 0)).trans
    (hM_K_bd (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have hK_bd : ∀ z ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖fractionalPmeKernel α a b m A B z u‖ ≤ M_K := fun z hz u hu ↦ hM_K_bd (z, u) ⟨hz, hu⟩
  have hK1_int : IntervalIntegrable (fun u ↦ fractionalPmeKernel α a b m A B 1 u * y_pre u)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hK1 : ContinuousOn (fractionalPmeKernel α a b m A B 1) (Ioo 0 1) :=
      (continuousOn_pmeKernel_slice hα1 ha hb0 hm hA hB ⟨zero_le_one, le_rfl⟩).mono
        Ioo_subset_Icc_self
    have hmeas : AEStronglyMeasurable (fun u ↦ fractionalPmeKernel α a b m A B 1 u * y_pre u)
        (volume.restrict (Ioo 0 1)) :=
      (hK1.mul (hy_pre_cont.mono Ioo_subset_Ico_self)).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := M_K * C_u) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hy_pre_nn u ⟨hu.1.le, hu.2⟩)]
    exact mul_le_mul (hK_bd 1 ⟨zero_le_one, le_rfl⟩ u ⟨hu.1.le, hu.2.le⟩)
      (hy_pre_bd u ⟨hu.1.le, hu.2⟩) (hy_pre_nn u ⟨hu.1.le, hu.2⟩) hM_K_nn
  let I₁ : ℝ := ∫ u in (0 : ℝ)..1, fractionalPmeKernel α a b m A B 1 u * y_pre u
  have hI₁_pos : 0 < I₁ :=
    pmeVolterra_tail_integral_pos hα1 ha hb0 hm hA hB hy_pre_cont hy_pre_nn hy_pre_pos hK1_int
  have hlim_I := tendsto_pmeVolterra_integral_one hα1 ha hb0 hm hA hB hM_K_nn hC_u_nn hK_bd
    hy_pre_cont hy_pre_nn hy_pre_bd
  let y : ℝ → ℝ := fun z ↦ if z < 1 then y_pre z else I₁ ^ (1 / (m + 1))
  have hy_eq_rpow : ∀ z ∈ Icc (0 : ℝ) 1,
      y z = (∫ u in (0 : ℝ)..z, fractionalPmeKernel α a b m A B z u * y_pre u) ^ (1 / (m + 1)) := by
    intro z hz
    rcases lt_or_ge z 1 with hz1 | hz1
    · simp only [y, hz1, ↓reduceIte]
      rw [← (hy_pre_sol _ (mid_mem_Ioo hz.1 hz1)).integral_eq ⟨hz.1, by linarith [hz1]⟩,
        ← Real.rpow_mul (hy_pre_nn z ⟨hz.1, hz1⟩),
        mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one]
    · have hz_eq : z = 1 := le_antisymm hz.2 hz1
      subst hz_eq
      simp [y, I₁]
  have hy_cont : ContinuousOn y (Icc 0 1) := by
    intro z hz
    rcases lt_or_ge z 1 with hz1 | hz1
    · have hmem : Ico 0 1 ∈ 𝓝[Icc (0 : ℝ) 1] z := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio 1, Iio_mem_nhds hz1, fun w ⟨hw1, hw2⟩ ↦ ⟨hw2.1, hw1⟩⟩
      exact ((hy_pre_cont z ⟨hz.1, hz1⟩).congr (fun w hw ↦ by simp [y, hw.2])
        (by simp [y, hz1])).mono_of_mem_nhdsWithin hmem
    · have hz_eq : z = 1 := le_antisymm hz.2 hz1
      subst hz_eq
      have hcont_pow : ContinuousAt (fun t : ℝ ↦ t ^ (1 / (m + 1))) I₁ :=
        Real.continuousAt_rpow_const I₁ (1 / (m + 1)) (Or.inl hI₁_pos.ne')
      rw [ContinuousWithinAt, hy_eq_rpow 1 ⟨zero_le_one, le_rfl⟩]
      exact (hcont_pow.tendsto.comp hlim_I).congr'
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hy_eq_rpow w hw).symm)
  have hy_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z := fun z hz ↦ by
    by_cases hz1 : z < 1
    · simp only [y, hz1, ↓reduceIte]; exact hy_pre_nn z ⟨hz.1, hz1⟩
    · simp only [y, hz1, ↓reduceIte]; positivity
  have hy_pos : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < y z := fun z hz ↦ by
    by_cases hz1 : z < 1
    · simp only [y, hz1, ↓reduceIte]; exact hy_pre_pos z ⟨hz.1, hz1⟩
    · simp only [y, hz1, ↓reduceIte]; exact Real.rpow_pos_of_pos hI₁_pos _
  have hy_int_eq : ∀ z ∈ Icc (0 : ℝ) 1,
      y z ^ (m + 1) = ∫ u in (0 : ℝ)..z, fractionalPmeKernel α a b m A B z u * y u := by
    intro z hz
    rcases lt_or_ge z 1 with hz1 | hz1
    · simp only [y, hz1, ↓reduceIte]
      rw [(hy_pre_sol _ (mid_mem_Ioo hz.1 hz1)).integral_eq ⟨hz.1, by linarith [hz1]⟩]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hz.1] at hu
      simp only [hu.2.trans_lt hz1, ↓reduceIte]
    · have hz_eq : z = 1 := le_antisymm hz.2 hz1
      subst hz_eq
      have h1 : y 1 ^ (m + 1) = I₁ := by
        simp only [y, lt_irrefl, ↓reduceIte]
        rw [← Real.rpow_mul hI₁_pos.le, one_div_mul_cancel (by linarith : m + 1 ≠ 0),
          Real.rpow_one]
      rw [h1]
      dsimp only [I₁]
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [y]; simp only [hu.2, ↓reduceIte]
  have hy_sol : IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m 1 y :=
    isPowerVolterraSolOn_iff.mpr ⟨hy_cont, hy_nn, hy_int_eq⟩
  refine ⟨y, hy_sol, hy_pos, fun y' hy' hy'_pos ↦ ?_⟩
  have heq_lt : ∀ z ∈ Ico (0 : ℝ) 1, y' z = y z := fun z hz ↦ by
    have hX := mid_mem_Ioo hz.1 hz.2
    have h1 := pme_eqOn_of_pos_local hα1 ha hb0 hb1 hm hA hB hX.1 hX.2
      (hy'.mono_right hX.2.le) (hy_sol.mono_right hX.2.le)
      (fun w hw ↦ hy'_pos w ⟨hw.1, hw.2.trans hX.2.le⟩)
      (fun w hw ↦ hy_pos w ⟨hw.1, hw.2.trans hX.2.le⟩)
    exact h1 ⟨hz.1, by linarith [hz.2]⟩
  intro z hz
  rcases lt_or_ge z 1 with hz1 | hz1
  · exact heq_lt z ⟨hz.1, hz1⟩
  · have hz_eq : z = 1 := le_antisymm hz.2 hz1
    subst hz_eq
    have hpow_eq : y' 1 ^ (m + 1) = y 1 ^ (m + 1) := by
      rw [hy'.integral_eq ⟨zero_le_one, le_rfl⟩, hy_int_eq 1 ⟨zero_le_one, le_rfl⟩,
        intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [heq_lt u ⟨hu.1.le, hu.2⟩]
    exact Real.rpow_left_injOn (by linarith : m + 1 ≠ 0)
      (hy'.nonneg ⟨zero_le_one, le_rfl⟩) (hy_nn 1 ⟨zero_le_one, le_rfl⟩) hpow_eq

/-- Canonical global strictly positive solution $y$ on $[0, 1]$ of the Volterra equation
$y(z)^{m + 1} = \int_0^z K(z, u) y(u)\,\mathrm{d}u$ for valid parameters $0 \le \alpha < 1$,
$a \ge 0$, $0 < b \le 1$, $m > 0$, $A \ge 0$, and $B > 0$ (and $0$ outside that parameter
regime). -/
noncomputable def pmeVolterraProfile (α a b m A B : ℝ) (z : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ α ∧ α < 1 ∧ 0 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ 0 < m ∧ 0 ≤ A ∧ 0 < B then
    Classical.choose (existsUnique_pos_pmeVolterra_Icc h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2) z
  else 0

private lemma pmeVolterraProfile_eq_choose {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    pmeVolterraProfile α a b m A B =
      Classical.choose (existsUnique_pos_pmeVolterra_Icc hα0 hα1 ha hb0 hb1 hm hA hB) := by
  classical
  ext z
  have h : 0 ≤ α ∧ α < 1 ∧ 0 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ 0 < m ∧ 0 ≤ A ∧ 0 < B :=
    ⟨hα0, hα1, ha, hb0, hb1, hm, hA, hB⟩
  dsimp only [pmeVolterraProfile]
  split_ifs
  rfl

/-- `pmeVolterraProfile` solves the power-law Volterra equation with kernel `fractionalPmeKernel`
on `[0, 1]`. -/
theorem isPowerVolterraSolOn_pmeVolterraProfile {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    MeasureTheory.IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m 1
      (pmeVolterraProfile α a b m A B) := by
  rw [pmeVolterraProfile_eq_choose hα0 hα1 ha hb0 hb1 hm hA hB]
  exact (Classical.choose_spec
    (existsUnique_pos_pmeVolterra_Icc hα0 hα1 ha hb0 hb1 hm hA hB)).1

/-- Strict positivity of `pmeVolterraProfile` on `(0, 1]`. -/
theorem pmeVolterraProfile_pos {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∀ z ∈ Ioc (0 : ℝ) 1, 0 < pmeVolterraProfile α a b m A B z := by
  rw [pmeVolterraProfile_eq_choose hα0 hα1 ha hb0 hb1 hm hA hB]
  exact (Classical.choose_spec
    (existsUnique_pos_pmeVolterra_Icc hα0 hα1 ha hb0 hb1 hm hA hB)).2.1

/-- Vanishing of `pmeVolterraProfile` at the wetting-front endpoint `z = 0`. -/
@[simp] theorem pmeVolterraProfile_zero (α a b m A B : ℝ) :
    pmeVolterraProfile α a b m A B 0 = 0 := by
  classical
  by_cases h : 0 ≤ α ∧ α < 1 ∧ 0 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ 0 < m ∧ 0 ≤ A ∧ 0 < B
  · exact (isPowerVolterraSolOn_pmeVolterraProfile h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).apply_zero zero_le_one
  · simp [pmeVolterraProfile, h]

/-- Uniqueness of `pmeVolterraProfile` among continuous nonnegative solutions on `[0, 1]` that
are strictly positive on `(0, 1]`. -/
theorem pmeVolterraProfile_unique {α a b m A B : ℝ} {y' : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B)
    (hy' : MeasureTheory.IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m 1 y')
    (hy'_pos : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < y' z) :
    EqOn y' (pmeVolterraProfile α a b m A B) (Icc 0 1) := by
  rw [pmeVolterraProfile_eq_choose hα0 hα1 ha hb0 hb1 hm hA hB]
  exact (Classical.choose_spec
    (existsUnique_pos_pmeVolterra_Icc hα0 hα1 ha hb0 hb1 hm hA hB)).2.2 y' hy' hy'_pos

/-- Localized two-sided power-law bounds on `[0, X]` for any $X \in (0, 1)$. -/
theorem pmeVolterraProfile_bounds_on_Icc {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∀ X ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) X,
      (MeasureTheory.powerVolterraBetaConst (pmeKernelLowerPaper α a b m B X) (1 - α) m) ^
          (1 / m) * z ^ ((2 - α) / m) ≤
        pmeVolterraProfile α a b m A B z ∧
      pmeVolterraProfile α a b m A B z ≤
        (MeasureTheory.powerVolterraBetaConst (pmeKernelUpperPaper α b m A B X) (1 - α) m) ^
            (1 / m) * z ^ ((2 - α) / m) := by
  intro X hX z hz
  obtain ⟨hK_cont, hKm, hKmp, hK_lo, hK_hi⟩ :=
    pmeKernel_local_data hα1 ha hb0 hb1 hm hA hB hX.1 hX.2
  have hy := (isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB).mono_right
    hX.2.le
  have hy_pos : ∀ w ∈ Ioc (0 : ℝ) X, 0 < pmeVolterraProfile α a b m A B w := fun w hw ↦
    pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB w ⟨hw.1, hw.2.trans hX.2.le⟩
  have hb := hy.rpow_bounds_of_pos hX.1 hm (sub_nonneg.mpr hα1.le) hKm hKmp hK_cont hK_lo hK_hi
    hy_pos z hz
  simpa only [show (1 - α + 1) / m = (2 - α) / m by ring] using hb

/-- Global uniform power-law upper bound on `[0, 1]` for `pmeVolterraProfile`. -/
theorem pmeVolterraProfile_le_unif {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∀ z ∈ Icc (0 : ℝ) 1,
      pmeVolterraProfile α a b m A B z ≤
        (MeasureTheory.powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^
            (1 / m) * z ^ ((2 - α) / m) := by
  let y := pmeVolterraProfile α a b m A B
  let C_u := (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m)
  have hlt : ∀ z ∈ Ico (0 : ℝ) 1, y z ≤ C_u * z ^ ((2 - α) / m) := by
    intro z hz
    have hX := mid_mem_Ioo hz.1 hz.2
    obtain ⟨hK_cont, hKm, _, hK_lo, _⟩ :=
      pmeKernel_local_data hα1 ha hb0 hb1 hm hA hB hX.1 hX.2
    have hy := (isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB).mono_right
      hX.2.le
    have hKmp := pmeKernelLower_le_upperUnif hα0 hα1 ha hb0 hb1 hm hA hB hX.1 hX.2
    have hK_hi : ∀ w ∈ Icc 0 ((z + 1) / 2), ∀ s ∈ Icc 0 w,
        fractionalPmeKernel α a b m A B w s ≤ pmeKernelUpperUnif α b m A B * (w - s) ^ (1 - α) :=
      fun w hw s hs ↦ fractionalPmeKernel_le_unif hα0 hα1 ha hb0 hm hA hB.le hs.1 hs.2
        (hw.2.trans hX.2.le)
    have hy_pos : ∀ w ∈ Ioc (0 : ℝ) ((z + 1) / 2), 0 < y w := fun w hw ↦
      pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB w ⟨hw.1, hw.2.trans hX.2.le⟩
    have hb := (hy.rpow_bounds_of_pos hX.1 hm (sub_nonneg.mpr hα1.le) hKm hKmp hK_cont
      hK_lo hK_hi hy_pos z ⟨hz.1, by linarith [hz.2]⟩).2
    simpa only [show (1 - α + 1) / m = (2 - α) / m by ring] using hb
  intro z hz
  rcases lt_or_ge z 1 with hz1 | hz1
  · exact hlt z ⟨hz.1, hz1⟩
  · have hz_eq : z = 1 := le_antisymm hz.2 hz1
    subst hz_eq
    let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hseq_nhds : Tendsto seq atTop (𝓝[Icc (0 : ℝ) 1] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall fun n ↦
        ⟨(hseq_mem n).1, (hseq_mem n).2.le⟩⟩
    have hy_cont :=
      (isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB).continuousOn
    have hlhs : Tendsto (fun n : ℕ ↦ y (seq n)) atTop (𝓝 (y 1)) :=
      (hy_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hseq_nhds
    have hp_nn : 0 ≤ (2 - α) / m := div_nonneg (by linarith) hm.le
    have hrhs : Tendsto (fun n : ℕ ↦ C_u * (seq n) ^ ((2 - α) / m)) atTop
        (𝓝 (C_u * (1 : ℝ) ^ ((2 - α) / m))) :=
      tendsto_const_nhds.mul
        ((Real.continuous_rpow_const hp_nn).continuousAt.tendsto.comp hseq_lim)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ hlt (seq n) (hseq_mem n))

/-- Inner Volterra equation representation for `pmeVolterraProfile` on `[0, 1]`. -/
theorem pmeVolterraProfile_rpow_eq_volterraF {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Icc (0 : ℝ) 1) :
    pmeVolterraProfile α a b m A B z ^ (m + 1) =
      ∫ s in (0 : ℝ)..z,
        volterraFKernel m A B z s * gAlphaOp α a b (pmeVolterraProfile α a b m A B) s := by
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  rw [hy.integral_eq hz]
  exact (integral_volterraFKernel_mul_gAlphaOp_eq hα1 ha hb0 hy.continuousOn hz).symm

/-! ### `C¹` Regularity of `y^{m+1}` and `y` -/

private lemma exists_gAlphaOp_extension {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ Gext : ℝ → ℝ, Continuous Gext ∧
      EqOn Gext (gAlphaOp α a b (pmeVolterraProfile α a b m A B)) (Icc 0 1) := by
  let y := pmeVolterraProfile α a b m A B
  let G := gAlphaOp α a b y
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    continuousOn_gAlphaOp hα1 (by linarith) hb0 hy.continuousOn
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨fun s ↦ G (proj s),
    hG_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (proj s).2,
    fun s hs ↦ ?_⟩
  dsimp only [G, y]
  simp [proj, Set.projIcc_of_mem zero_le_one hs]

private lemma hasDerivAt_volterraF_gAlphaOp {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ Φ : ℝ → ℝ,
      EqOn (fun ξ ↦ pmeVolterraProfile α a b m A B ξ ^ (m + 1)) Φ (Icc 0 1) ∧
      ∀ z ∈ Icc (0 : ℝ) 1,
        HasDerivAt Φ
          ((m + 1) * (B * (1 - z) * gAlphaOp α a b (pmeVolterraProfile α a b m A B) z +
            (A + B) * ∫ s in (0 : ℝ)..z, gAlphaOp α a b (pmeVolterraProfile α a b m A B) s)) z := by
  let G := gAlphaOp α a b (pmeVolterraProfile α a b m A B)
  obtain ⟨Gext, hGext_cont, hGext_eq⟩ :=
    exists_gAlphaOp_extension hα0 hα1 ha hb0 hb1 hm hA hB
  let g₁ : ℝ → ℝ := fun s ↦ (m + 1) * (B * (1 - s) - (A + B) * s) * Gext s
  let g₂ : ℝ → ℝ := fun s ↦ (m + 1) * (A + B) * Gext s
  have hg₁_cont : Continuous g₁ := by dsimp only [g₁]; fun_prop
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  let Φ : ℝ → ℝ := fun ξ ↦ (∫ s in (0 : ℝ)..ξ, g₁ s) + ξ * ∫ s in (0 : ℝ)..ξ, g₂ s
  refine ⟨Φ, fun ξ hξ ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [pmeVolterraProfile_rpow_eq_volterraF hα0 hα1 ha hb0 hb1 hm hA hB hξ]
    have hint₁ : IntervalIntegrable g₁ volume 0 ξ := hg₁_cont.intervalIntegrable 0 ξ
    have hint₂ : IntervalIntegrable g₂ volume 0 ξ := hg₂_cont.intervalIntegrable 0 ξ
    dsimp only [Φ]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint₁ (hint₂.const_mul ξ)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hξ.1] at hs
    rw [volterraFKernel_def]
    dsimp only [g₁, g₂]
    rw [hGext_eq ⟨hs.1, hs.2.trans hξ.2⟩]
    ring
  · have hd₁ := (hg₁_cont.integral_hasStrictDerivAt 0 z).hasDerivAt
    have hd₂ := (hg₂_cont.integral_hasStrictDerivAt 0 z).hasDerivAt
    refine (hd₁.add ((hasDerivAt_id z).mul hd₂)).congr_deriv ?_
    have hint_eq : ∫ s in (0 : ℝ)..z, g₂ s = (m + 1) * (A + B) * ∫ s in (0 : ℝ)..z, G s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hz.1] at hs
      dsimp only [g₂]
      rw [hGext_eq ⟨hs.1, hs.2.trans hz.2⟩]
    dsimp only [g₁, g₂, id_eq]
    rw [hGext_eq hz, hint_eq]
    ring

/-- Differentiability of $y^{m + 1}$ on $(0, 1)$. -/
theorem hasDerivAt_pmeVolterraProfile_rpow {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ξ ↦ pmeVolterraProfile α a b m A B ξ ^ (m + 1))
      ((m + 1) * (B * (1 - z) * gAlphaOp α a b (pmeVolterraProfile α a b m A B) z +
        (A + B) * ∫ s in (0 : ℝ)..z, gAlphaOp α a b (pmeVolterraProfile α a b m A B) s)) z := by
  obtain ⟨Φ, hΦ_eq, hΦ_deriv⟩ := hasDerivAt_volterraF_gAlphaOp hα0 hα1 ha hb0 hb1 hm hA hB
  refine (hΦ_deriv z ⟨hz.1.le, hz.2.le⟩).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with ξ hξ
  exact hΦ_eq ⟨hξ.1.le, hξ.2.le⟩

private lemma hasDerivAt_rpow_inv_cancel {m yz : ℝ} (D : ℝ) (hm : 0 < m) (hyz : 0 < yz) :
    HasDerivAt (fun t : ℝ ↦ t ^ (1 / (m + 1))) ((1 / (m + 1)) * yz ^ (-m)) (yz ^ (m + 1)) ∧
      (1 / (m + 1)) * yz ^ (-m) * ((m + 1) * D) = D / yz ^ m := by
  have hm1 : m + 1 ≠ 0 := by linarith
  have hpow_pos : 0 < yz ^ (m + 1) := Real.rpow_pos_of_pos hyz _
  have hrpow_eq : (yz ^ (m + 1)) ^ (1 / (m + 1) - 1) = yz ^ (-m) := by
    rw [← Real.rpow_mul hyz.le]
    congr 1; field_simp [hm1]; ring
  refine ⟨?_, ?_⟩
  · have hd := Real.hasDerivAt_rpow_const (p := 1 / (m + 1)) (Or.inl hpow_pos.ne')
    rwa [hrpow_eq] at hd
  · rw [Real.rpow_neg hyz.le]
    field_simp [hm1, (Real.rpow_pos_of_pos hyz m).ne']

/-- Differentiability of `pmeVolterraProfile` on $(0, 1)$. -/
theorem hasDerivAt_pmeVolterraProfile {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (pmeVolterraProfile α a b m A B)
      ((B * (1 - z) * gAlphaOp α a b (pmeVolterraProfile α a b m A B) z +
        (A + B) * ∫ s in (0 : ℝ)..z, gAlphaOp α a b (pmeVolterraProfile α a b m A B) s) /
          pmeVolterraProfile α a b m A B z ^ m) z := by
  let y := pmeVolterraProfile α a b m A B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hyz : 0 < y z := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB z ⟨hz.1, hz.2.le⟩
  obtain ⟨hd_out, hval⟩ := hasDerivAt_rpow_inv_cancel
    (B * (1 - z) * gAlphaOp α a b y z + (A + B) * ∫ s in (0 : ℝ)..z, gAlphaOp α a b y s) hm hyz
  have hd_in := hasDerivAt_pmeVolterraProfile_rpow hα0 hα1 ha hb0 hb1 hm hA hB hz
  refine ((hd_out.comp z hd_in).congr_deriv hval).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with ξ hξ
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul (hy.nonneg ⟨hξ.1.le, hξ.2.le⟩),
    mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one]

/-- First-order flux identity on $(0, 1)$:
$y(z)^m y'(z) = B(1 - z) G_\alpha y(z) + (A + B) \int_0^z G_\alpha y(s)\,\mathrm{d}s$. -/
theorem pmeVolterraProfile_flux_eq {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Ioo (0 : ℝ) 1) :
    pmeVolterraProfile α a b m A B z ^ m * deriv (pmeVolterraProfile α a b m A B) z =
      B * (1 - z) * gAlphaOp α a b (pmeVolterraProfile α a b m A B) z +
        (A + B) * ∫ s in (0 : ℝ)..z, gAlphaOp α a b (pmeVolterraProfile α a b m A B) s := by
  have hyz := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB z ⟨hz.1, hz.2.le⟩
  rw [(hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB hz).deriv]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz m).ne'

/-- Strict positivity of the derivative $y'(z) > 0$ on $(0, 1)$. -/
theorem deriv_pmeVolterraProfile_pos {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (pmeVolterraProfile α a b m A B) z := by
  let y := pmeVolterraProfile α a b m A B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hyz : 0 < y z := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB z ⟨hz.1, hz.2.le⟩
  have hGz_pos : 0 < gAlphaOp α a b y z :=
    gAlphaOp_pos_of_pos hα1 (by linarith) hb0 hz.1 hz.2.le hy.continuousOn
      (fun w hw ↦ hy.nonneg hw) hyz
  have hG_int_nn : 0 ≤ ∫ s in (0 : ℝ)..z, gAlphaOp α a b y s :=
    intervalIntegral.integral_nonneg hz.1.le fun s hs ↦
      gAlphaOp_nonneg hα1 hb0 ⟨hs.1, hs.2.trans hz.2.le⟩ fun w hw ↦ hy.nonneg hw
  have hnum : 0 < B * (1 - z) * gAlphaOp α a b y z +
      (A + B) * ∫ s in (0 : ℝ)..z, gAlphaOp α a b y s :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos hB (sub_pos.mpr hz.2)) hGz_pos)
      (mul_nonneg (add_nonneg hA hB.le) hG_int_nn)
  rw [(hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB hz).deriv]
  exact div_pos hnum (Real.rpow_pos_of_pos hyz m)

/-- Continuity of the derivative $y'$ on $(0, 1)$, establishing $C^1((0, 1))$ regularity of
`pmeVolterraProfile`. -/
theorem continuousOn_deriv_pmeVolterraProfile {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ContinuousOn (deriv (pmeVolterraProfile α a b m A B)) (Ioo 0 1) := by
  let y := pmeVolterraProfile α a b m A B
  let G := gAlphaOp α a b y
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  obtain ⟨Gext, hGext_cont, hGext_eq⟩ :=
    exists_gAlphaOp_extension hα0 hα1 ha hb0 hb1 hm hA hB
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    continuousOn_gAlphaOp hα1 (by linarith) hb0 hy.continuousOn
  have hprim : Continuous fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..ξ, Gext s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ s ↦ Gext s) (hGext_cont.comp continuous_snd) continuous_id
  have hcont_rhs : ContinuousOn
      (fun ξ ↦ (B * (1 - ξ) * G ξ + (A + B) * ∫ s in (0 : ℝ)..ξ, Gext s) / y ξ ^ m)
      (Ioo 0 1) := by
    refine ContinuousOn.div ?_ ?_ fun ξ hξ ↦ ?_
    · exact ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
        (hG_cont.mono Ioo_subset_Icc_self)).add (continuousOn_const.mul hprim.continuousOn)
    · exact (hy.continuousOn.mono Ioo_subset_Icc_self).rpow_const fun ξ hξ ↦
        Or.inl (pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB ξ ⟨hξ.1, hξ.2.le⟩).ne'
    · exact (Real.rpow_pos_of_pos
        (pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB ξ ⟨hξ.1, hξ.2.le⟩) m).ne'
  refine hcont_rhs.congr fun ξ hξ ↦ ?_
  rw [(hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB hξ).deriv]
  have hI : ∫ s in (0 : ℝ)..ξ, G s = ∫ s in (0 : ℝ)..ξ, Gext s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hξ.1.le] at hs
    exact (hGext_eq ⟨hs.1, hs.2.trans hξ.2.le⟩).symm
  rw [hI]

/-- Left differentiability of `pmeVolterraProfile` at the boundary endpoint $z = 1$. -/
theorem hasDerivWithinAt_pmeVolterraProfile_one {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    HasDerivWithinAt (pmeVolterraProfile α a b m A B)
      (((A + B) * ∫ s in (0 : ℝ)..1, gAlphaOp α a b (pmeVolterraProfile α a b m A B) s) /
        pmeVolterraProfile α a b m A B 1 ^ m) (Iic 1) 1 := by
  let y := pmeVolterraProfile α a b m A B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB 1 ⟨zero_lt_one, le_rfl⟩
  obtain ⟨Φ, hΦ_eq, hΦ_deriv⟩ := hasDerivAt_volterraF_gAlphaOp hα0 hα1 ha hb0 hb1 hm hA hB
  have hIcc_mem : Icc (0 : ℝ) 1 ∈ 𝓝[Iic (1 : ℝ)] 1 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Ioi 0, Ioi_mem_nhds one_pos, fun x ⟨hx0, hx1⟩ ↦ ⟨hx0.le, hx1⟩⟩
  have hd_rpow : HasDerivWithinAt (fun ξ ↦ y ξ ^ (m + 1))
      ((m + 1) * ((A + B) * ∫ s in (0 : ℝ)..1, gAlphaOp α a b y s)) (Iic 1) 1 := by
    have h1 := (hΦ_deriv 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt (s := Iic 1)
    simp only [sub_self, mul_zero, zero_mul, zero_add] at h1
    refine h1.congr_of_eventuallyEq ?_ (hΦ_eq ⟨zero_le_one, le_rfl⟩)
    filter_upwards [hIcc_mem] with ξ hξ
    exact hΦ_eq hξ
  obtain ⟨hd_out, hval⟩ := hasDerivAt_rpow_inv_cancel
    ((A + B) * ∫ s in (0 : ℝ)..1, gAlphaOp α a b y s) hm hy1
  refine ((hd_out.comp_hasDerivWithinAt 1 hd_rpow).congr_deriv hval).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hIcc_mem] with ξ hξ
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (hy.nonneg hξ), mul_one_div_cancel (by linarith : m + 1 ≠ 0),
      Real.rpow_one]
  · dsimp only [Function.comp_def, y]
    rw [← Real.rpow_mul hy1.le, mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one]

/-- Strict positivity of the left boundary derivative $y'_-(1) > 0$ at $z = 1$. -/
theorem derivWithin_pmeVolterraProfile_one_pos {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    0 < ((A + B) * ∫ s in (0 : ℝ)..1, gAlphaOp α a b (pmeVolterraProfile α a b m A B) s) /
        pmeVolterraProfile α a b m A B 1 ^ m := by
  let y := pmeVolterraProfile α a b m A B
  let G := gAlphaOp α a b y
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB 1 ⟨zero_lt_one, le_rfl⟩
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    continuousOn_gAlphaOp hα1 (by linarith) hb0 hy.continuousOn
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1 / 2, le_rfl, by norm_num⟩
    (hG_cont.mono (Icc_subset_Icc_left (by norm_num)) : ContinuousOn G (Icc (1 / 2 : ℝ) 1))
  have hs₀_pos : 0 < G s₀ := gAlphaOp_pos_of_pos hα1 (by linarith) hb0
    (by linarith [hs₀_mem.1]) hs₀_mem.2 hy.continuousOn (fun w hw ↦ hy.nonneg hw)
    (pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB s₀ ⟨by linarith [hs₀_mem.1], hs₀_mem.2⟩)
  have hint_all : IntervalIntegrable G volume 0 1 := hG_cont.intervalIntegrable_of_Icc zero_le_one
  have hint_012 := hint_all.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
    uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1)
  have hint_121 := hint_all.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
    uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1)
  have hnn_012 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2), G s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
      gAlphaOp_nonneg hα1 hb0 ⟨hs.1, by linarith [hs.2]⟩ fun w hw ↦ hy.nonneg hw
  have hpos_121 : (1 - 1 / 2 : ℝ) * G s₀ ≤ ∫ s in (1 / 2 : ℝ)..1, G s := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      intervalIntegrable_const hint_121 fun s hs ↦ hs₀_min hs
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, G s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_012 hint_121]
    linarith [show (0 : ℝ) < (1 - 1 / 2 : ℝ) * G s₀ by positivity]
  exact div_pos (mul_pos (by linarith) hint_pos) (Real.rpow_pos_of_pos hy1 m)

/-- Power-law derivative estimate on $(0, 1)$: there exists $C_d \ge 0$ such that
$|y'(w)| \le C_d \, w^{(2 - \alpha)/m - 1}$ for all $w \in (0, 1)$. -/
theorem exists_deriv_rpow_le_pmeVolterraProfile {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ C_d ≥ 0, ∀ w ∈ Ioo (0 : ℝ) 1,
      |deriv (pmeVolterraProfile α a b m A B) w| ≤ C_d * w ^ ((2 - α) / m - 1) := by
  let y := pmeVolterraProfile α a b m A B
  let G := gAlphaOp α a b y
  let p : ℝ := (2 - α) / m
  have hp : 0 < p := div_pos (by linarith) hm
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    continuousOn_gAlphaOp hα1 (by linarith) hb0 hy.continuousOn
  let C_u : ℝ := (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m)
  have hC_u_nn : 0 ≤ C_u := Real.rpow_nonneg (powerVolterraBetaConst_pos
    (pmeKernelUpperUnif_pos hα1 hm (by linarith)) (sub_nonneg.mpr hα1.le) hm).le _
  let C_G : ℝ := C_u * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α)
  have hG2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hC_G_nn : 0 ≤ C_G :=
    div_nonneg (mul_nonneg hC_u_nn (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 b⁻¹)) _))
      hG2_pos.le
  have hG_le : ∀ s ∈ Icc (0 : ℝ) 1, G s ≤ C_G * s ^ (1 - α + p) := fun s hs ↦
    gAlphaOp_rpow_le hα1 ha hb0 hp.le hC_u_nn hs.1 hs.2 hy.continuousOn
      (pmeVolterraProfile_le_unif hα0 hα1 ha hb0 hb1 hm hA hB)
  have hnum_le : ∀ w ∈ Ioo (0 : ℝ) 1,
      B * (1 - w) * G w + (A + B) * ∫ s in (0 : ℝ)..w, G s ≤
        (A + 2 * B) * C_G * w ^ (1 - α + p) := by
    intro w hw
    have hw_icc : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le⟩
    have h1 : B * (1 - w) * G w ≤ B * (C_G * w ^ (1 - α + p)) := by
      have hGw_nn : 0 ≤ G w := gAlphaOp_nonneg hα1 hb0 hw_icc fun u hu ↦ hy.nonneg hu
      calc B * (1 - w) * G w ≤ B * 1 * G w := by gcongr; linarith [hw.1]
        _ = B * G w := by ring
        _ ≤ B * (C_G * w ^ (1 - α + p)) := mul_le_mul_of_nonneg_left (hG_le w hw_icc) hB.le
    have h2 : (A + B) * ∫ s in (0 : ℝ)..w, G s ≤ (A + B) * (C_G * w ^ (1 - α + p)) := by
      have hint_G : IntervalIntegrable G volume 0 w :=
        (hG_cont.mono (Icc_subset_Icc_right hw.2.le)).intervalIntegrable_of_Icc hw.1.le
      have h1αp : 0 ≤ 1 - α + p := by linarith [hp.le]
      have hint_le : ∫ s in (0 : ℝ)..w, G s ≤ C_G * w ^ (1 - α + p) := by
        have hmono := intervalIntegral.integral_mono_on hw.1.le hint_G
          intervalIntegrable_const fun s hs ↦ (hG_le s ⟨hs.1, hs.2.trans hw.2.le⟩).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 h1αp) hC_G_nn)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        exact hmono.trans (mul_le_of_le_one_left
          (mul_nonneg hC_G_nn (Real.rpow_nonneg hw.1.le _)) hw.2.le)
      exact mul_le_mul_of_nonneg_left hint_le (add_nonneg hA hB.le)
    linarith
  let N₀ : ℝ := (A + 2 * B) * C_G
  have hN₀_nn : 0 ≤ N₀ := mul_nonneg (by linarith) hC_G_nn
  let C_m_half : ℝ := powerVolterraBetaConst (pmeKernelLowerPaper α a b m B (1 / 2)) (1 - α) m
  have hCm_pos : 0 < C_m_half := powerVolterraBetaConst_pos
    (pmeKernelLowerPaper_pos hα1 hm hB (by norm_num)) (sub_nonneg.mpr hα1.le) hm
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1 / 2, le_rfl, by norm_num⟩
    (hy.continuousOn.mono (Icc_subset_Icc_left (by norm_num)) : ContinuousOn y (Icc (1 / 2 : ℝ) 1))
  have hw₀_pos : 0 < y w₀ :=
    pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB w₀ ⟨by linarith [hw₀_mem.1], hw₀_mem.2⟩
  let m_pow : ℝ := min ((1 / 2 : ℝ) ^ (p - 1)) 1
  have hm_pow_pos : 0 < m_pow := lt_min (Real.rpow_pos_of_pos (by norm_num) _) one_pos
  let C_d : ℝ := max (N₀ / C_m_half) (N₀ / (y w₀ ^ m * m_pow))
  refine ⟨C_d, le_trans (div_nonneg hN₀_nn hCm_pos.le) (le_max_left _ _), fun w hw ↦ ?_⟩
  have hd_pos := deriv_pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB hw
  have hflux := pmeVolterraProfile_flux_eq hα0 hα1 ha hb0 hb1 hm hA hB hw
  have hyw_pos : 0 < y w := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB w ⟨hw.1, hw.2.le⟩
  have hderiv_le : |deriv y w| ≤ N₀ * w ^ (1 - α + p) / y w ^ m := by
    rw [abs_of_pos hd_pos, le_div_iff₀ (Real.rpow_pos_of_pos hyw_pos m), mul_comm, hflux]
    exact hnum_le w hw
  rcases le_or_gt w (1 / 2) with hw_half | hw_half
  · have hbd_lo := (pmeVolterraProfile_bounds_on_Icc hα0 hα1 ha hb0 hb1 hm hA hB (1 / 2)
      ⟨by norm_num, by norm_num⟩ w ⟨hw.1.le, hw_half⟩).1
    have hpow_m : C_m_half * w ^ (2 - α) ≤ y w ^ m := by
      have hr := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hCm_pos.le _) (Real.rpow_nonneg hw.1.le _)) hbd_lo hm.le
      change (C_m_half ^ (1 / m) * w ^ ((2 - α) / m)) ^ m ≤ y w ^ m at hr
      rw [Real.mul_rpow (Real.rpow_nonneg hCm_pos.le _) (Real.rpow_nonneg hw.1.le _),
        ← Real.rpow_mul hCm_pos.le, one_div_mul_cancel hm.ne', Real.rpow_one,
        ← Real.rpow_mul hw.1.le, show (2 - α) / m * m = 2 - α by (field_simp [hm.ne'])] at hr
      exact hr
    have hdiv_le : N₀ * w ^ (1 - α + p) / y w ^ m ≤
        N₀ * w ^ (1 - α + p) / (C_m_half * w ^ (2 - α)) :=
      div_le_div_of_nonneg_left (mul_nonneg hN₀_nn (Real.rpow_nonneg hw.1.le _))
        (mul_pos hCm_pos (Real.rpow_pos_of_pos hw.1 _)) hpow_m
    have hquot : N₀ * w ^ (1 - α + p) / (C_m_half * w ^ (2 - α)) =
        (N₀ / C_m_half) * w ^ (p - 1) := by
      rw [show N₀ * w ^ (1 - α + p) / (C_m_half * w ^ (2 - α)) =
          (N₀ / C_m_half) * (w ^ (1 - α + p) / w ^ (2 - α)) by ring,
        ← Real.rpow_sub hw.1, show 1 - α + p - (2 - α) = p - 1 by ring]
    exact hderiv_le.trans (hdiv_le.trans (hquot ▸ mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hw.1.le _)))
  · have hyw_ge : y w₀ ^ m ≤ y w ^ m :=
      Real.rpow_le_rpow hw₀_pos.le (hw₀_min ⟨hw_half.le, hw.2.le⟩) hm.le
    have hwp_le : w ^ (1 - α + p) ≤ 1 := Real.rpow_le_one hw.1.le hw.2.le (by linarith [hp.le])
    have hnum_const : N₀ * w ^ (1 - α + p) ≤ N₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hwp_le hN₀_nn
    have hdiv_le : N₀ * w ^ (1 - α + p) / y w ^ m ≤ N₀ / y w₀ ^ m :=
      div_le_div₀ hN₀_nn hnum_const (Real.rpow_pos_of_pos hw₀_pos m) hyw_ge
    have hm_pow_le : m_pow ≤ w ^ (p - 1) := by
      rcases le_or_gt 0 (p - 1) with hp1 | hp1
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hw_half.le hp1)
      · exact (min_le_right _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2.le hp1.le)
    have hmul_le : N₀ / y w₀ ^ m ≤ (N₀ / (y w₀ ^ m * m_pow)) * w ^ (p - 1) := by
      calc N₀ / y w₀ ^ m = (N₀ / (y w₀ ^ m * m_pow)) * m_pow := by
            field_simp [(Real.rpow_pos_of_pos hw₀_pos m).ne', hm_pow_pos.ne']
        _ ≤ (N₀ / (y w₀ ^ m * m_pow)) * w ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hm_pow_le (by positivity)
    exact hderiv_le.trans (hdiv_le.trans (hmul_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hw.1.le _))))

/-! ### `C¹` Regularity of `G_\alpha y` and Similarity ODE -/

private lemma b_mul_one_sub_le_one_sub_rpow {b t : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    b * (1 - t) ≤ 1 - t ^ b := by
  let g : ℝ → ℝ := fun s ↦ s ^ b - (1 - b * (1 - s))
  have hg_mono : MonotoneOn g (Icc t 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t 1) ?_ ?_ ?_
    · refine ContinuousOn.sub (f := fun s : ℝ ↦ s ^ b) ?_ (by fun_prop)
      exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht0.trans_le hs.1).ne'
    · intro s hs
      rw [interior_Icc] at hs
      have h1 := Real.hasDerivAt_rpow_const (p := b) (Or.inl (ht0.trans hs.1).ne')
      have h2 := (hasDerivAt_const s 1).sub
        (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).const_mul b)
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := ht0.trans hs.1
      have h1 := Real.hasDerivAt_rpow_const (p := b) (Or.inl hs0.ne')
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - b * (1 - s)) b s :=
        ((hasDerivAt_const s 1).sub
          (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).const_mul b)).congr_deriv (by ring)
      have hd : HasDerivAt g (b * s ^ (b - 1) - b) s := (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      have hsb : 1 ≤ s ^ (b - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs.2.le (by linarith)
      nlinarith
  have hgt := hg_mono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  dsimp only [g] at hgt
  simp only [Real.one_rpow, sub_self, mul_zero, sub_zero] at hgt
  linarith

private lemma rpow_le_max_endpoints {c t d r : ℝ} (hc : 0 < c) (hct : c ≤ t) (htd : t ≤ d) :
    t ^ r ≤ max (c ^ r) (d ^ r) := by
  rcases le_total 0 r with hr | hr
  · exact (Real.rpow_le_rpow (hc.le.trans hct) htd hr).trans (le_max_right _ _)
  · have hinv := inv_anti₀ (Real.rpow_pos_of_pos hc _)
      (Real.rpow_le_rpow hc.le hct (neg_nonneg.mpr hr))
    rw [← Real.rpow_neg (hc.le.trans hct), neg_neg, ← Real.rpow_neg hc.le, neg_neg] at hinv
    exact hinv.trans (le_max_left _ _)

private lemma gAlphaOp_eq_unit_interval {α a b z : ℝ} {y : ℝ → ℝ}
    (hb0 : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) :
    gAlphaOp α a b y z =
      (Real.Gamma (1 - α))⁻¹ * (1 - (1 - z) ^ (1 / b)) ^ (1 - α) *
        ∫ τ in Ioo (0 : ℝ) 1,
          τ ^ (-α) * (1 - (1 - (1 - z) ^ (1 / b)) * τ) ^ a *
            y (1 - (1 - (1 - (1 - z) ^ (1 / b)) * τ) ^ (-b) * (1 - z)) := by
  let w : ℝ := (1 - z) ^ (1 / b)
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have hw0 : 0 < w := Real.rpow_pos_of_pos h1z_pos _
  have hw1 : w < 1 := Real.rpow_lt_one h1z_pos.le (by linarith [hz.1]) (one_div_pos.mpr hb0)
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  let φ : ℝ → ℝ := fun τ ↦ 1 - (1 - w) * τ
  have hφ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-(1 - w)) (Ioo 0 1) τ := fun τ _ ↦
    (((hasDerivAt_const τ 1).sub ((hasDerivAt_id τ).const_mul (1 - w))).congr_deriv
      (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo 0 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ h1w.ne' (by dsimp only [φ] at h; linarith)
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo w 1 := by
    ext s
    constructor
    · rintro ⟨τ, hτ, rfl⟩; dsimp only [φ]; exact ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
    · intro hs
      refine ⟨(1 - s) / (1 - w), ⟨div_pos (sub_pos.mpr hs.2) h1w,
        (div_lt_one h1w).mpr (by linarith [hs.1])⟩, ?_⟩
      dsimp only [φ]; rw [mul_div_cancel₀ _ h1w.ne']; ring
  let G : ℝ → ℝ := fun s ↦ (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj G
  rw [hφ_img] at hcov
  have hfactor : ∀ τ ∈ Ioo (0 : ℝ) 1,
      |-(1 - w)| • G (φ τ) =
        (1 - w) ^ (1 - α) * (τ ^ (-α) * (φ τ) ^ a * y (1 - (φ τ) ^ (-b) * (1 - z))) := by
    intro τ hτ
    have h1φ : 1 - φ τ = (1 - w) * τ := by dsimp only [φ]; ring
    have hpow : ((1 - w) * τ) ^ (-α) = (1 - w) ^ (-α) * τ ^ (-α) :=
      Real.mul_rpow h1w.le hτ.1.le
    have h1w_pow : (1 - w) * (1 - w) ^ (-α) = (1 - w) ^ (1 - α) := by
      calc (1 - w) * (1 - w) ^ (-α)
          = (1 - w) ^ (1 : ℝ) * (1 - w) ^ (-α) := by rw [Real.rpow_one]
        _ = (1 - w) ^ (1 - α) := by rw [← Real.rpow_add h1w, ← sub_eq_add_neg]
    dsimp only [G]
    rw [smul_eq_mul, abs_neg, abs_of_pos h1w, h1φ, hpow,
      show (1 - w) * ((1 - w) ^ (-α) * τ ^ (-α) * φ τ ^ a * y (1 - φ τ ^ (-b) * (1 - z))) =
        ((1 - w) * (1 - w) ^ (-α)) * (τ ^ (-α) * φ τ ^ a * y (1 - φ τ ^ (-b) * (1 - z))) by ring,
      h1w_pow]
  rw [gAlphaOp_def, intervalIntegral.integral_of_le hw1.le, integral_Ioc_eq_integral_Ioo]
  change (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo w 1, G s = _
  rw [hcov, setIntegral_congr_fun measurableSet_Ioo hfactor, integral_const_mul]
  dsimp only [w, φ]
  ring

private lemma gAlphaArg_deriv_formula {b z τ : ℝ} (hb0 : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    let w : ℝ → ℝ := fun ξ ↦ (1 - ξ) ^ (1 / b)
    let s : ℝ → ℝ → ℝ := fun ξ τ ↦ 1 - (1 - w ξ) * τ
    let arg : ℝ → ℝ → ℝ := fun ξ τ ↦ 1 - s ξ τ ^ (-b) * (1 - ξ)
    let w' : ℝ := -(1 / b) * (1 - z) ^ (1 / b - 1)
    0 < w z ∧ w z < s z τ ∧ s z τ < 1 ∧
      HasDerivAt w w' z ∧
      HasDerivAt (fun ξ ↦ s ξ τ) (τ * w') z ∧
      HasDerivAt (fun ξ ↦ arg ξ τ) ((1 - τ) * s z τ ^ (-b - 1)) z := by
  intro w s arg w'
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hw_pos : 0 < w z := Real.rpow_pos_of_pos h1z _
  have hw_lt : w z < 1 := Real.rpow_lt_one h1z.le (by linarith [hz.1]) (one_div_pos.mpr hb0)
  have hs_gt : w z < s z τ := by dsimp only [s]; nlinarith [hτ.2, hw_lt]
  have hs_lt : s z τ < 1 := by dsimp only [s]; nlinarith [hτ.1, hw_lt]
  have hs_pos : 0 < s z τ := hw_pos.trans hs_gt
  have hdw : HasDerivAt w w' z := by
    have h1 := Real.hasDerivAt_rpow_const (p := 1 / b) (Or.inl h1z.ne')
    have h2 : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ) (-1) z :=
      ((hasDerivAt_const z 1).sub (hasDerivAt_id z)).congr_deriv (by ring)
    exact (h1.comp z h2).congr_deriv (by dsimp only [w']; ring)
  have hds : HasDerivAt (fun ξ ↦ s ξ τ) (τ * w') z := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ (1 - w ξ) * τ) (-w' * τ) z :=
      ((hasDerivAt_const z 1).sub hdw).mul_const τ |>.congr_deriv (by ring)
    exact ((hasDerivAt_const z 1).sub h1).congr_deriv (by ring)
  have hdarg : HasDerivAt (fun ξ ↦ arg ξ τ) ((1 - τ) * s z τ ^ (-b - 1)) z := by
    have hds_pow0 := (Real.hasDerivAt_rpow_const (p := -b) (Or.inl hs_pos.ne')).comp z hds
    have hds_pow : HasDerivAt (fun ξ ↦ s ξ τ ^ (-b)) (-b * s z τ ^ (-b - 1) * (τ * w')) z :=
      hds_pow0.congr_deriv (by ring)
    have h1ξ : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ) (-1) z :=
      ((hasDerivAt_const z 1).sub (hasDerivAt_id z)).congr_deriv (by ring)
    refine ((hasDerivAt_const z 1).sub (hds_pow.mul h1ξ)).congr_deriv ?_
    have h1z_pow : (1 - z) ^ (1 / b - 1) * (1 - z) = w z := by
      calc (1 - z) ^ (1 / b - 1) * (1 - z)
          = (1 - z) ^ (1 / b - 1) * (1 - z) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (1 - z) ^ (1 / b) := by rw [← Real.rpow_add h1z]; congr 1; ring
    have hs_pow_eq : s z τ ^ (-b - 1) * s z τ = s z τ ^ (-b) := by
      calc s z τ ^ (-b - 1) * s z τ
          = s z τ ^ (-b - 1) * s z τ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s z τ ^ (-b) := by rw [← Real.rpow_add hs_pos]; congr 1; ring
    dsimp only [w', s]
    calc 0 - ((-b * s z τ ^ (-b - 1) * (τ * (-(1 / b) * (1 - z) ^ (1 / b - 1)))) * (1 - z) +
          s z τ ^ (-b) * -1)
        = -(b * (1 / b)) * s z τ ^ (-b - 1) * τ * ((1 - z) ^ (1 / b - 1) * (1 - z)) +
            s z τ ^ (-b - 1) * s z τ := by rw [hs_pow_eq]; ring
      _ = -1 * s z τ ^ (-b - 1) * τ * w z + s z τ ^ (-b - 1) * (1 - (1 - w z) * τ) := by
          rw [mul_one_div_cancel hb0.ne', h1z_pow]
      _ = (1 - τ) * (1 - (1 - w z) * τ) ^ (-b - 1) := by ring
  exact ⟨hw_pos, hs_gt, hs_lt, hdw, hds, hdarg⟩

private lemma gAlphaParam_arg_mem_Ioo {b ξ τ : ℝ} (hb0 : 0 < b)
    (hξ : ξ ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    1 - (1 - (1 - (1 - ξ) ^ (1 / b)) * τ) ^ (-b) * (1 - ξ) ∈ Ioo (0 : ℝ) 1 := by
  let w : ℝ := (1 - ξ) ^ (1 / b)
  let s : ℝ := 1 - (1 - w) * τ
  obtain ⟨hw_pos, hs_gt, _, _, _, _⟩ := gAlphaArg_deriv_formula hb0 hξ hτ
  have hs_pos : 0 < s := hw_pos.trans hs_gt
  have hwb : w ^ b = 1 - ξ := by
    dsimp only [w]
    rw [← Real.rpow_mul (sub_nonneg.mpr hξ.2.le), one_div_mul_cancel hb0.ne', Real.rpow_one]
  have heq : s ^ (-b) * (1 - ξ) = (w / s) ^ b := by
    rw [← hwb, Real.div_rpow hw_pos.le hs_pos.le, Real.rpow_neg hs_pos.le, div_eq_mul_inv,
      mul_comm]
  change 1 - s ^ (-b) * (1 - ξ) ∈ Ioo 0 1
  rw [heq]
  exact ⟨sub_pos.mpr (Real.rpow_lt_one (div_pos hw_pos hs_pos).le
      ((div_lt_one hs_pos).mpr hs_gt) hb0),
    sub_lt_self 1 (Real.rpow_pos_of_pos (div_pos hw_pos hs_pos) b)⟩

private lemma gAlphaParam_arg_continuousOn {b ξ : ℝ} (hb0 : 0 < b) (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    let s : ℝ → ℝ := fun τ ↦ 1 - (1 - (1 - ξ) ^ (1 / b)) * τ
    let arg : ℝ → ℝ := fun τ ↦ 1 - s τ ^ (-b) * (1 - ξ)
    ContinuousOn s (Ioo 0 1) ∧ (∀ τ ∈ Ioo (0 : ℝ) 1, 0 < s τ) ∧ ContinuousOn arg (Ioo 0 1) := by
  intro s arg
  have hs_cont : ContinuousOn s (Ioo 0 1) := by dsimp only [s]; fun_prop
  have hs_pos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < s τ := fun τ hτ ↦ by
    obtain ⟨hw_pos, hs_gt, _, _, _, _⟩ := gAlphaArg_deriv_formula hb0 hξ hτ
    exact hw_pos.trans hs_gt
  exact ⟨hs_cont, hs_pos, continuousOn_const.sub
    ((hs_cont.rpow_const fun τ hτ ↦ Or.inl (hs_pos τ hτ).ne').mul continuousOn_const)⟩

private lemma gAlphaParam_arg_lower {b z₁ ξ τ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hz₁ : 0 < z₁) (hξ₁ : z₁ < ξ) (hξ₂ : ξ < 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    let w : ℝ := (1 - ξ) ^ (1 / b)
    let s : ℝ := 1 - (1 - w) * τ
    let arg : ℝ := 1 - s ^ (-b) * (1 - ξ)
    let w_max : ℝ := (1 - z₁) ^ (1 / b)
    b * (1 - w_max) * (1 - τ) ≤ arg := by
  intro w s arg w_max
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ₂
  have hw_pos : 0 < w := Real.rpow_pos_of_pos h1ξ _
  have hw_lt : w < 1 := Real.rpow_lt_one h1ξ.le (by linarith [hz₁.trans hξ₁]) (one_div_pos.mpr hb0)
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith [hw_pos, hw_lt, hτ.2]
  have hs_le_one : s ≤ 1 := by dsimp only [s]; nlinarith [hτ.1, hw_lt]
  have hw_le_max : w ≤ w_max :=
    Real.rpow_le_rpow h1ξ.le (by linarith) (one_div_pos.mpr hb0).le
  have hw_max_lt : w_max < 1 :=
    Real.rpow_lt_one (by linarith [hz₁.trans hξ₁, hξ₂]) (by linarith) (one_div_pos.mpr hb0)
  have hwb : w ^ b = 1 - ξ := by
    dsimp only [w]
    rw [← Real.rpow_mul h1ξ.le, one_div_mul_cancel hb0.ne', Real.rpow_one]
  have h_eq : arg = 1 - (w / s) ^ b := by
    dsimp only [arg]
    rw [← hwb, Real.div_rpow hw_pos.le hs_pos.le, Real.rpow_neg hs_pos.le, div_eq_mul_inv, mul_comm]
  have h1_ratio : 1 - w / s = (1 - w) * (1 - τ) / s := by
    dsimp only [s]; have hs_ne : 1 - (1 - w) * τ ≠ 0 := hs_pos.ne'; field_simp [hs_ne]; ring
  have h_est : b * ((1 - w) * (1 - τ) / s) ≤ arg := by
    rw [h_eq, ← h1_ratio]
    exact b_mul_one_sub_le_one_sub_rpow hb0 hb1 (div_pos hw_pos hs_pos)
      ((div_le_one hs_pos).mpr (by dsimp only [s]; nlinarith [hτ.2, hw_lt]))
  have hnn : 0 ≤ (1 - w) * (1 - τ) := mul_nonneg (by linarith [hw_lt]) (sub_nonneg.mpr hτ.2.le)
  have h_num : (1 - w_max) * (1 - τ) ≤ (1 - w) * (1 - τ) / s :=
    (mul_le_mul_of_nonneg_right (by linarith [hw_le_max]) (sub_nonneg.mpr hτ.2.le)).trans
      ((le_div_iff₀ hs_pos).mpr (mul_le_of_le_one_right hnn hs_le_one))
  calc b * (1 - w_max) * (1 - τ) = b * ((1 - w_max) * (1 - τ)) := by ring
    _ ≤ b * ((1 - w) * (1 - τ) / s) := mul_le_mul_of_nonneg_left h_num hb0.le
    _ ≤ arg := h_est

private lemma gAlphaParam_deriv_bound {α a b m A B z₁ z₂ C_d M_y ξ τ : ℝ}
    (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1) (hm : 0 < m) (hα1 : α < 1)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 1) (hC_d : 0 ≤ C_d)
    (hξ : ξ ∈ Ioo z₁ z₂) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hderiv_y : ∀ u ∈ Ioo (0 : ℝ) 1,
      |deriv (pmeVolterraProfile α a b m A B) u| ≤ C_d * u ^ ((2 - α) / m - 1))
    (hbd_y : ∀ u ∈ Icc (0 : ℝ) 1, |pmeVolterraProfile α a b m A B u| ≤ M_y) :
    let w : ℝ := (1 - ξ) ^ (1 / b)
    let s : ℝ := 1 - (1 - w) * τ
    let arg : ℝ := 1 - s ^ (-b) * (1 - ξ)
    let w' : ℝ := -(1 / b) * (1 - ξ) ^ (1 / b - 1)
    let w_min : ℝ := (1 - z₂) ^ (1 / b)
    let w_max : ℝ := (1 - z₁) ^ (1 / b)
    let c₀ : ℝ := b * (1 - w_max)
    let p : ℝ := (2 - α) / m
    let M_w' : ℝ := (1 / b) * max ((1 - z₂) ^ (1 / b - 1)) ((1 - z₁) ^ (1 / b - 1))
    let M_sa' : ℝ := a * max (w_min ^ (a - 1)) 1 * M_w'
    let M_arg' : ℝ := max (C_d * w_min ^ (-b - 1)) (C_d * c₀ ^ (p - 1) * w_min ^ (-b - 1))
    ‖τ ^ (-α) * (a * s ^ (a - 1) * (τ * w') * pmeVolterraProfile α a b m A B arg +
        s ^ a * (deriv (pmeVolterraProfile α a b m A B) arg * ((1 - τ) * s ^ (-b - 1))))‖ ≤
      (M_sa' * M_y + M_arg') * τ ^ (-α) := by
  intro w s arg w' w_min w_max c₀ p M_w' M_sa' M_arg'
  have hξ01 : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hz₁.trans hξ.1, hξ.2.trans hz₂⟩
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ01.2
  have hw_min_pos : 0 < w_min := Real.rpow_pos_of_pos (by linarith) _
  have hw_max_lt : w_max < 1 :=
    Real.rpow_lt_one (by linarith [hξ.1.trans (hξ.2.trans hz₂)])
      (by linarith [hz₁]) (one_div_pos.mpr hb0)
  have hc₀_pos : 0 < c₀ := mul_pos hb0 (sub_pos.mpr hw_max_lt)
  have hp : 0 < p := div_pos (by linarith) hm
  have hw_min_le : w_min ≤ w :=
    Real.rpow_le_rpow (by linarith) (by linarith [hξ.2]) (one_div_pos.mpr hb0).le
  have hw_lt : w < 1 := Real.rpow_lt_one h1ξ.le (by linarith [hξ01.1]) (one_div_pos.mpr hb0)
  have hs_ge_min : w_min ≤ s := hw_min_le.trans (by dsimp only [s]; nlinarith [hτ.2, hw_lt])
  have hs_pos : 0 < s := hw_min_pos.trans_le hs_ge_min
  have hs_le_one : s ≤ 1 := by dsimp only [s]; nlinarith [hτ.1, hw_lt]
  have hw'_bd : |w'| ≤ M_w' := by
    dsimp only [w', M_w']
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hb0), abs_of_pos (Real.rpow_pos_of_pos h1ξ _)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_max_endpoints (by linarith) (by linarith [hξ.2]) (by linarith [hξ.1]))
      (one_div_pos.mpr hb0).le
  have harg_m : arg ∈ Ioo (0 : ℝ) 1 := gAlphaParam_arg_mem_Ioo hb0 hξ01 hτ
  have hterm1 : |a * s ^ (a - 1) * (τ * w') * pmeVolterraProfile α a b m A B arg| ≤
      M_sa' * M_y := by
    have hsa1 : s ^ (a - 1) ≤ max (w_min ^ (a - 1)) 1 := by
      simpa only [Real.one_rpow] using rpow_le_max_endpoints hw_min_pos hs_ge_min hs_le_one
    have hy_bd := hbd_y arg ⟨harg_m.1.le, harg_m.2.le⟩
    have hτw' : |τ * w'| ≤ M_w' := by
      rw [abs_mul, abs_of_pos hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2.le).trans hw'_bd
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
    calc a * s ^ (a - 1) * |τ * w'| * |pmeVolterraProfile α a b m A B arg|
        ≤ a * max (w_min ^ (a - 1)) 1 * M_w' * M_y := by gcongr
      _ = M_sa' * M_y := rfl
  have hterm2 : |s ^ a * (deriv (pmeVolterraProfile α a b m A B) arg * ((1 - τ) * s ^ (-b - 1)))| ≤
      M_arg' := by
    have hs_b_le : s ^ (-b - 1) ≤ w_min ^ (-b - 1) := by
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hw_min_pos _)
        (Real.rpow_le_rpow hw_min_pos.le hs_ge_min (by positivity : 0 ≤ b + 1))
      rwa [← Real.rpow_neg hs_pos.le, ← Real.rpow_neg hw_min_pos.le,
        show -(b + 1) = -b - 1 by ring] at hinv
    have harg_lb : c₀ * (1 - τ) ≤ arg :=
      gAlphaParam_arg_lower hb0 hb1 hz₁ hξ.1 (hξ.2.trans hz₂) hτ
    have hw_min_b_nn : 0 ≤ w_min ^ (-b - 1) := Real.rpow_nonneg hw_min_pos.le _
    have h1τ_nn : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2.le
    have hsb_nn : 0 ≤ s ^ (-b - 1) := Real.rpow_nonneg hs_pos.le _
    have hprod_le : |deriv (pmeVolterraProfile α a b m A B) arg| * ((1 - τ) * s ^ (-b - 1)) ≤
        M_arg' := by
      have hderiv_arg := hderiv_y arg harg_m
      rcases le_or_gt 1 p with hp1 | hp1
      · have harg_pow : arg ^ (p - 1) ≤ 1 := Real.rpow_le_one harg_m.1.le harg_m.2.le (by linarith)
        have h1τ : 1 - τ ≤ 1 := by linarith [hτ.1]
        calc |deriv (pmeVolterraProfile α a b m A B) arg| * ((1 - τ) * s ^ (-b - 1))
            ≤ (C_d * arg ^ (p - 1)) * ((1 - τ) * s ^ (-b - 1)) :=
              mul_le_mul_of_nonneg_right hderiv_arg (mul_nonneg h1τ_nn hsb_nn)
          _ ≤ (C_d * 1) * (1 * w_min ^ (-b - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left harg_pow hC_d)
                (mul_le_mul h1τ hs_b_le hsb_nn zero_le_one)
                (mul_nonneg h1τ_nn hsb_nn) (mul_nonneg hC_d zero_le_one)
          _ = C_d * w_min ^ (-b - 1) := by ring
          _ ≤ M_arg' := le_max_left _ _
      · have hpos_c : 0 < c₀ * (1 - τ) := mul_pos hc₀_pos (sub_pos.mpr hτ.2)
        have harg_pow : arg ^ (p - 1) ≤ c₀ ^ (p - 1) * (1 - τ) ^ (p - 1) := by
          have hinv := inv_anti₀ (Real.rpow_pos_of_pos hpos_c _)
            (Real.rpow_le_rpow hpos_c.le harg_lb (by linarith : 0 ≤ -(p - 1)))
          rwa [← Real.rpow_neg harg_m.1.le, neg_neg, ← Real.rpow_neg hpos_c.le, neg_neg,
            Real.mul_rpow hc₀_pos.le h1τ_nn] at hinv
        have h1τ_pow : (1 - τ) ^ (p - 1) * (1 - τ) = (1 - τ) ^ p := by
          calc (1 - τ) ^ (p - 1) * (1 - τ)
              = (1 - τ) ^ (p - 1) * (1 - τ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (1 - τ) ^ p := by rw [← Real.rpow_add (sub_pos.mpr hτ.2)]; congr 1; ring
        have h1τ_le : (1 - τ) ^ p ≤ 1 := Real.rpow_le_one h1τ_nn (by linarith [hτ.1]) hp.le
        have h1τ_pow_nn : 0 ≤ (1 - τ) ^ (p - 1) := Real.rpow_nonneg h1τ_nn _
        calc |deriv (pmeVolterraProfile α a b m A B) arg| * ((1 - τ) * s ^ (-b - 1))
            ≤ (C_d * (c₀ ^ (p - 1) * (1 - τ) ^ (p - 1))) * ((1 - τ) * w_min ^ (-b - 1)) :=
              mul_le_mul (hderiv_arg.trans (mul_le_mul_of_nonneg_left harg_pow hC_d))
                (mul_le_mul_of_nonneg_left hs_b_le h1τ_nn)
                (mul_nonneg h1τ_nn hsb_nn)
                (mul_nonneg hC_d (mul_nonneg (Real.rpow_nonneg hc₀_pos.le _) h1τ_pow_nn))
          _ = C_d * c₀ ^ (p - 1) * w_min ^ (-b - 1) * ((1 - τ) ^ (p - 1) * (1 - τ)) := by ring
          _ ≤ C_d * c₀ ^ (p - 1) * w_min ^ (-b - 1) * 1 := by
              rw [h1τ_pow]
              exact mul_le_mul_of_nonneg_left h1τ_le
                (mul_nonneg (mul_nonneg hC_d (Real.rpow_nonneg hc₀_pos.le _)) hw_min_b_nn)
          _ = C_d * c₀ ^ (p - 1) * w_min ^ (-b - 1) := mul_one _
          _ ≤ M_arg' := le_max_right _ _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos a), abs_mul,
      abs_of_pos (mul_pos (sub_pos.mpr hτ.2) (Real.rpow_pos_of_pos hs_pos _))]
    have hsa_le : s ^ a ≤ 1 := Real.rpow_le_one hs_pos.le hs_le_one ha
    calc s ^ a * (|deriv (pmeVolterraProfile α a b m A B) arg| * ((1 - τ) * s ^ (-b - 1)))
        ≤ 1 * M_arg' := mul_le_mul hsa_le hprod_le
          (mul_nonneg (abs_nonneg _) (mul_nonneg h1τ_nn hsb_nn)) zero_le_one
      _ = M_arg' := one_mul _
  have hτα_nn : 0 ≤ τ ^ (-α) := Real.rpow_nonneg hτ.1.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 (-α))]
  calc τ ^ (-α) * |a * s ^ (a - 1) * (τ * w') * pmeVolterraProfile α a b m A B arg +
        s ^ a * (deriv (pmeVolterraProfile α a b m A B) arg * ((1 - τ) * s ^ (-b - 1)))|
      ≤ τ ^ (-α) * (|a * s ^ (a - 1) * (τ * w') * pmeVolterraProfile α a b m A B arg| +
          |s ^ a * (deriv (pmeVolterraProfile α a b m A B) arg * ((1 - τ) * s ^ (-b - 1)))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hτα_nn
    _ ≤ τ ^ (-α) * (M_sa' * M_y + M_arg') :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hτα_nn
    _ = (M_sa' * M_y + M_arg') * τ ^ (-α) := by ring

/-- Differentiability of $z \mapsto G_\alpha y(z)$ on $(0, 1)$ for `pmeVolterraProfile`. -/
theorem differentiableAt_gAlphaOp_pmeVolterraProfile {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (gAlphaOp α a b (pmeVolterraProfile α a b m A B)) z := by
  let y := pmeVolterraProfile α a b m A B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  obtain ⟨C_d, hC_d_nn, hderiv_le⟩ :=
    exists_deriv_rpow_le_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  obtain ⟨M_y, hM_y_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  let z₁ : ℝ := z / 2
  let z₂ : ℝ := (z + 1) / 2
  have hz₁_pos : 0 < z₁ := by dsimp only [z₁]; linarith [hz.1]
  have hz₂_lt : z₂ < 1 := by dsimp only [z₂]; linarith [hz.2]
  have hz_mem_sub : z ∈ Ioo z₁ z₂ := ⟨by dsimp only [z₁]; linarith [hz.1],
    by dsimp only [z₂]; linarith [hz.2]⟩
  let w : ℝ → ℝ := fun ξ ↦ (1 - ξ) ^ (1 / b)
  let s : ℝ → ℝ → ℝ := fun ξ τ ↦ 1 - (1 - w ξ) * τ
  let arg : ℝ → ℝ → ℝ := fun ξ τ ↦ 1 - s ξ τ ^ (-b) * (1 - ξ)
  let F : ℝ → ℝ → ℝ := fun ξ τ ↦ τ ^ (-α) * s ξ τ ^ a * y (arg ξ τ)
  let w' : ℝ → ℝ := fun ξ ↦ -(1 / b) * (1 - ξ) ^ (1 / b - 1)
  let F' : ℝ → ℝ → ℝ := fun ξ τ ↦
    τ ^ (-α) * (a * s ξ τ ^ (a - 1) * (τ * w' ξ) * y (arg ξ τ) +
      s ξ τ ^ a * (deriv y (arg ξ τ) * ((1 - τ) * s ξ τ ^ (-b - 1))))
  have hsub_oo : Ioo z₁ z₂ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hz₁_pos.le hz₂_lt.le
  have hτ_a : ContinuousOn (fun τ : ℝ ↦ τ ^ (-α)) (Ioo 0 1) :=
    continuousOn_id.rpow_const fun τ hτ ↦ Or.inl hτ.1.ne'
  have hF_meas : ∀ ξ ∈ Ioo z₁ z₂,
      AEStronglyMeasurable (F ξ) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro ξ hξ
    have hξ01 := hsub_oo hξ
    obtain ⟨hs_cont, hs_pos, harg_cont⟩ := gAlphaParam_arg_continuousOn hb0 hξ01
    have hy_comp : ContinuousOn (fun τ ↦ y (arg ξ τ)) (Ioo 0 1) :=
      hy.continuousOn.comp harg_cont fun τ hτ ↦
        ⟨(gAlphaParam_arg_mem_Ioo hb0 hξ01 hτ).1.le, (gAlphaParam_arg_mem_Ioo hb0 hξ01 hτ).2.le⟩
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact (hτ_a.mul (hs_cont.rpow_const fun τ hτ ↦ Or.inl (hs_pos τ hτ).ne')).mul hy_comp
  have hint_rpow_neg_alpha : IntegrableOn (fun τ : ℝ ↦ τ ^ (-α)) (Ioo (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hF_int : Integrable (F z) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hint_rpow_neg_alpha.const_mul M_y).mono' (hF_meas z hz_mem_sub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    obtain ⟨hw_pos, hs_gt, hs_lt, _, _, _⟩ := gAlphaArg_deriv_formula hb0 hz hτ
    have hs_pos : 0 < s z τ := hw_pos.trans hs_gt
    have hsa : s z τ ^ a ≤ 1 := Real.rpow_le_one hs_pos.le hs_lt.le ha
    have harg_m := gAlphaParam_arg_mem_Ioo hb0 hz hτ
    have hy_bd : |y (arg z τ)| ≤ M_y := hM_y_bd (arg z τ) ⟨harg_m.1.le, harg_m.2.le⟩
    have hτα_nn : 0 ≤ τ ^ (-α) := Real.rpow_nonneg hτ.1.le _
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 (-α)),
      abs_of_pos (Real.rpow_pos_of_pos hs_pos a)]
    calc τ ^ (-α) * s z τ ^ a * |y (arg z τ)|
        ≤ τ ^ (-α) * 1 * M_y :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsa hτα_nn) hy_bd (abs_nonneg _)
            (mul_nonneg hτα_nn zero_le_one)
      _ = M_y * τ ^ (-α) := by ring
  have hderiv_y_cont := continuousOn_deriv_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    obtain ⟨hs_cont, hs_pos, harg_cont⟩ := gAlphaParam_arg_continuousOn hb0 hz
    have hy_comp : ContinuousOn (fun τ ↦ y (arg z τ)) (Ioo 0 1) :=
      hy.continuousOn.comp harg_cont fun τ hτ ↦
        ⟨(gAlphaParam_arg_mem_Ioo hb0 hz hτ).1.le, (gAlphaParam_arg_mem_Ioo hb0 hz hτ).2.le⟩
    have hdy_comp : ContinuousOn (fun τ ↦ deriv y (arg z τ)) (Ioo 0 1) :=
      hderiv_y_cont.comp harg_cont fun τ hτ ↦ gAlphaParam_arg_mem_Ioo hb0 hz hτ
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hs1 : ContinuousOn (fun τ ↦ s z τ ^ (a - 1)) (Ioo 0 1) :=
      hs_cont.rpow_const fun τ hτ ↦ Or.inl (hs_pos τ hτ).ne'
    have hsa : ContinuousOn (fun τ ↦ s z τ ^ a) (Ioo 0 1) :=
      hs_cont.rpow_const fun τ hτ ↦ Or.inl (hs_pos τ hτ).ne'
    have hsb : ContinuousOn (fun τ ↦ s z τ ^ (-b - 1)) (Ioo 0 1) :=
      hs_cont.rpow_const fun τ hτ ↦ Or.inl (hs_pos τ hτ).ne'
    have ht1 : ContinuousOn (fun τ ↦ a * s z τ ^ (a - 1) * (τ * w' z) * y (arg z τ)) (Ioo 0 1) :=
      (((continuousOn_const.mul hs1).mul (continuousOn_id.mul continuousOn_const)).mul hy_comp)
    have ht2 : ContinuousOn
        (fun τ ↦ s z τ ^ a * (deriv y (arg z τ) * ((1 - τ) * s z τ ^ (-b - 1)))) (Ioo 0 1) :=
      hsa.mul (hdy_comp.mul ((continuousOn_const.sub continuousOn_id).mul hsb))
    exact hτ_a.mul (ht1.add ht2)
  let w_min : ℝ := (1 - z₂) ^ (1 / b)
  let w_max : ℝ := (1 - z₁) ^ (1 / b)
  let c₀ : ℝ := b * (1 - w_max)
  let p : ℝ := (2 - α) / m
  let M_w' : ℝ := (1 / b) * max ((1 - z₂) ^ (1 / b - 1)) ((1 - z₁) ^ (1 / b - 1))
  let M_sa' : ℝ := a * max (w_min ^ (a - 1)) 1 * M_w'
  let M_arg' : ℝ := max (C_d * w_min ^ (-b - 1)) (C_d * c₀ ^ (p - 1) * w_min ^ (-b - 1))
  let C_3 : ℝ := M_sa' * M_y + M_arg'
  have h_bound : ∀ᵐ τ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ ξ ∈ Ioo z₁ z₂, ‖F' ξ τ‖ ≤ C_3 * τ ^ (-α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ ξ hξ
    exact gAlphaParam_deriv_bound ha hb0 hb1 hm hα1 hz₁_pos hz₂_lt hC_d_nn hξ hτ
      hderiv_le (fun u hu ↦ hM_y_bd u hu)
  have h_diff : ∀ᵐ τ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ ξ ∈ Ioo z₁ z₂, HasDerivAt (fun x ↦ F x τ) (F' ξ τ) ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ ξ hξ
    have hξ01 := hsub_oo hξ
    obtain ⟨hw_pos, hs_gt, _, _, hds, hdarg⟩ := gAlphaArg_deriv_formula hb0 hξ01 hτ
    have hs_pos : 0 < s ξ τ := hw_pos.trans hs_gt
    have harg_m := gAlphaParam_arg_mem_Ioo hb0 hξ01 hτ
    have hd_sa0 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hs_pos.ne')).comp ξ hds
    have hd_sa : HasDerivAt (fun x ↦ s x τ ^ a) (a * s ξ τ ^ (a - 1) * (τ * w' ξ)) ξ :=
      hd_sa0.congr_deriv (by ring)
    have hd_y0 := (hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
      harg_m).differentiableAt.hasDerivAt
    have hd_y1 := hd_y0.comp ξ hdarg
    have hd_y : HasDerivAt (fun x ↦ y (arg x τ))
        (deriv y (arg ξ τ) * ((1 - τ) * s ξ τ ^ (-b - 1))) ξ := hd_y1.congr_deriv rfl
    exact ((hd_sa.const_mul (τ ^ (-α))).mul hd_y).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨_, h_int_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hz_mem_sub)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hz_mem_sub) hF_meas)
    hF_int hF'_meas h_bound (hint_rpow_neg_alpha.const_mul C_3) h_diff
  have hw_diff : DifferentiableAt ℝ (fun ξ ↦ (1 - w ξ) ^ (1 - α)) z := by
    obtain ⟨_, _, _, hdw, _, _⟩ :=
      gAlphaArg_deriv_formula (τ := 1 / 2) hb0 hz ⟨by norm_num, by norm_num⟩
    have hw_lt : w z < 1 :=
      Real.rpow_lt_one (sub_pos.mpr hz.2).le (by linarith [hz.1]) (one_div_pos.mpr hb0)
    exact ((Real.hasDerivAt_rpow_const (p := 1 - α)
      (Or.inl (sub_pos.mpr hw_lt).ne')).comp z ((hasDerivAt_const z 1).sub hdw)).differentiableAt
  have hprod_diff : DifferentiableAt ℝ
      (fun ξ ↦ (Real.Gamma (1 - α))⁻¹ * (1 - w ξ) ^ (1 - α) * ∫ τ in Ioo (0 : ℝ) 1, F ξ τ) z :=
    (hw_diff.const_mul _).mul h_int_deriv.differentiableAt
  refine hprod_diff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with ξ hξ
  exact gAlphaOp_eq_unit_interval hb0 hξ

/-- Second-order similarity ODE on $(0, 1)$:
$(y^m y')' = A G_\alpha y + B(1 - z)(G_\alpha y)'$. -/
theorem hasDerivAt_flux_pmeVolterraProfile {α a b m A B z : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun ξ ↦ pmeVolterraProfile α a b m A B ξ ^ m *
        deriv (pmeVolterraProfile α a b m A B) ξ)
      (A * gAlphaOp α a b (pmeVolterraProfile α a b m A B) z +
        B * (1 - z) * deriv (gAlphaOp α a b (pmeVolterraProfile α a b m A B)) z) z := by
  let y := pmeVolterraProfile α a b m A B
  let G := gAlphaOp α a b y
  obtain ⟨Gext, hGext_cont, hGext_eq⟩ :=
    exists_gAlphaOp_extension hα0 hα1 ha hb0 hb1 hm hA hB
  have hd_G : HasDerivAt G (deriv G z) z :=
    (differentiableAt_gAlphaOp_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB hz).hasDerivAt
  have hd_lin : HasDerivAt (fun ξ ↦ B * (1 - ξ)) (-B) z :=
    (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).const_mul B).congr_deriv (by ring)
  have hd_int : HasDerivAt (fun ξ ↦ (A + B) * ∫ s in (0 : ℝ)..ξ, Gext s) ((A + B) * Gext z) z :=
    (hGext_cont.integral_hasStrictDerivAt 0 z).hasDerivAt.const_mul (A + B)
  have hd_sum : HasDerivAt
      (fun ξ ↦ B * (1 - ξ) * G ξ + (A + B) * ∫ s in (0 : ℝ)..ξ, Gext s)
      (A * G z + B * (1 - z) * deriv G z) z := by
    refine ((hd_lin.mul hd_G).add hd_int).congr_deriv ?_
    rw [hGext_eq ⟨hz.1.le, hz.2.le⟩]
    ring
  refine hd_sum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with ξ hξ
  rw [pmeVolterraProfile_flux_eq hα0 hα1 ha hb0 hb1 hm hA hB hξ]
  have hI : ∫ s in (0 : ℝ)..ξ, G s = ∫ s in (0 : ℝ)..ξ, Gext s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hξ.1.le] at hs
    exact (hGext_eq ⟨hs.1, hs.2.trans hξ.2.le⟩).symm
  rw [hI]

end Papers.arxiv_2106_05138
