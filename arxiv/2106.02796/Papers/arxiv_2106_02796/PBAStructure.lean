module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.PBAReduction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal Bit Analysis: Single-Concave Property and 1D Minimization (Lemma 5)

This module formalizes the concavity structure (Lemma 5, `lem:SINGLE_CONCAVE`, `pbca.tex:322-334`)
and exact one-dimensional root analysis (`pbca.tex:190-202, 267-288`) of Bhadane, Wagner, and
Acharya (2021), *Principal Bit Analysis: Autoencoding with Schur-Concave Loss*
(`arXiv:2106.02796v2`):

1. **Single-concave lemma (Lemma 5, `lem:SINGLE_CONCAVE`)**:
   for `α > 2`, `pbaRateTerm σSq_i α D = log (σSq_i / D - (α - 1))` is strictly concave on
   `(σSq_i / (2 * (α - 1)), σSq_i / (α - 1))`, so any optimal Lagrangian or rate-constrained
   distortion profile has at most one coordinate strictly inside
   `(σSq_i / (2 * (α - 1)), σSq_i / α)`.
2. **One-dimensional stationary roots and global minimizers**:
   `pbaDiscriminant`, `pbaRootMinus`, and `pbaRootPlus`, proving monotonicity on each subinterval
   of `(0, σSq_i / α]`, supercritical optimality of `σSq_i / α` when `σSq_i / (4 * (α - 1)) ≤ μ`,
   and strict domination `pbaReducedTerm ... pbaRootMinus < pbaReducedTerm ... pbaRootPlus` when
   `0 < μ < σSq_i / (4 * (α - 1))`.
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Finset

section SingleConcaveLemma

/-- Derivative formula for `pbaRateTerm σSq_i α` on `(0, σSq_i / (α - 1))`. -/
theorem hasDerivAt_pbaRateTerm {σSq_i α D : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α)
    (hD_pos : 0 < D) (hD_lt : D < σSq_i / (α - 1)) :
    HasDerivAt (pbaRateTerm σSq_i α) (-σSq_i / (D * (σSq_i - (α - 1) * D))) D := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlin_pos : 0 < σSq_i - (α - 1) * D := by
    have hmul : (α - 1) * D < σSq_i := (lt_div_iff₀' hα1).mp hD_lt
    linarith
  have harg_pos : 0 < σSq_i / D - (α - 1) := by
    have h1 : α - 1 < σSq_i / D := (lt_div_iff₀ hD_pos).mpr (by linarith)
    linarith
  have hinner : HasDerivAt (fun x ↦ σSq_i / x - (α - 1)) (-σSq_i / D ^ 2) D := by
    have hdiv := (hasDerivAt_const D σSq_i).div (hasDerivAt_id D) hD_pos.ne'
    simpa [zero_mul, one_mul, sub_zero, zero_sub, mul_one] using hdiv.sub_const (α - 1)
  have hlog := (Real.hasDerivAt_log harg_pos.ne').comp D hinner
  refine hlog.congr_deriv ?_
  have harg_eq : σSq_i / D - (α - 1) = (σSq_i - (α - 1) * D) / D := by
    field_simp [hD_pos.ne']
  rw [harg_eq]
  field_simp [hD_pos.ne', hlin_pos.ne']

/-- `pbaRateTerm σSq_i α` is continuous on `Set.Ioo 0 (σSq_i / (α - 1))`. -/
theorem continuousOn_pbaRateTerm {σSq_i α : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α) :
    ContinuousOn (pbaRateTerm σSq_i α) (Set.Ioo 0 (σSq_i / (α - 1))) := fun _ hD ↦
  (hasDerivAt_pbaRateTerm hσSq hα hD.1 hD.2).continuousAt.continuousWithinAt

/-- `pbaRateTerm σSq_i α` is strictly decreasing on `Set.Ioo 0 (σSq_i / (α - 1))`. -/
theorem strictAntiOn_pbaRateTerm {σSq_i α : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α) :
    StrictAntiOn (pbaRateTerm σSq_i α) (Set.Ioo 0 (σSq_i / (α - 1))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_pbaRateTerm hσSq hα) ?_
  intro D hD
  rw [interior_Ioo] at hD
  have hderiv := hasDerivAt_pbaRateTerm hσSq hα hD.1 hD.2
  rw [hderiv.deriv]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlin_pos : 0 < σSq_i - (α - 1) * D := by
    have hmul : (α - 1) * D < σSq_i := (lt_div_iff₀' hα1).mp hD.2
    linarith
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos hD.1 hlin_pos)

/-- **Strict concavity of `pbaRateTerm`**: for `1 < α` and `0 < σSq_i`, `pbaRateTerm σSq_i α` is
strictly concave on `Set.Ioo (σSq_i / (2 * (α - 1))) (σSq_i / (α - 1))`. -/
theorem strictConcaveOn_pbaRateTerm {σSq_i α : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α) :
    StrictConcaveOn ℝ (Set.Ioo (σSq_i / (2 * (α - 1))) (σSq_i / (α - 1)))
      (pbaRateTerm σSq_i α) := by
  set I := Set.Ioo (σSq_i / (2 * (α - 1))) (σSq_i / (α - 1))
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hsub : I ⊆ Set.Ioo 0 (σSq_i / (α - 1)) := fun D hD ↦
    ⟨lt_trans (div_pos hσSq (by positivity)) hD.1, hD.2⟩
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo _ _)
    ((continuousOn_pbaRateTerm hσSq hα).mono hsub) ?_
  rw [interior_Ioo]
  intro D₁ hD₁ D₂ hD₂ hlt
  have hd₁ := (hasDerivAt_pbaRateTerm hσSq hα (hsub hD₁).1 hD₁.2).deriv
  have hd₂ := (hasDerivAt_pbaRateTerm hσSq hα (hsub hD₂).1 hD₂.2).deriv
  rw [hd₁, hd₂]
  have hlin₁ : 0 < σSq_i - (α - 1) * D₁ := by
    have hmul : (α - 1) * D₁ < σSq_i := (lt_div_iff₀' hα1).mp hD₁.2
    linarith
  have hlin₂ : 0 < σSq_i - (α - 1) * D₂ := by
    have hmul : (α - 1) * D₂ < σSq_i := (lt_div_iff₀' hα1).mp hD₂.2
    linarith
  have hg_lt : D₂ * (σSq_i - (α - 1) * D₂) < D₁ * (σSq_i - (α - 1) * D₁) := by
    have hmid₁ : σSq_i < 2 * (α - 1) * D₁ := by
      have := (div_lt_iff₀' (by positivity : 0 < 2 * (α - 1))).mp hD₁.1
      linarith
    have hid : D₁ * (σSq_i - (α - 1) * D₁) - D₂ * (σSq_i - (α - 1) * D₂) =
        (D₂ - D₁) * ((α - 1) * (D₁ + D₂) - σSq_i) := by ring
    have hsum_gt : σSq_i < (α - 1) * (D₁ + D₂) := by nlinarith
    have hdiff_pos : 0 < (D₂ - D₁) * ((α - 1) * (D₁ + D₂) - σSq_i) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsum_gt)
    linarith
  have hpos₁ : 0 < D₁ * (σSq_i - (α - 1) * D₁) := mul_pos (hsub hD₁).1 hlin₁
  have hpos₂ : 0 < D₂ * (σSq_i - (α - 1) * D₂) := mul_pos (hsub hD₂).1 hlin₂
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hσSq hpos₂ hg_lt

/-- **Symmetric midpoint perturbation for two concave-region coordinates**: for `2 < α`,
positive `σ1, σ2`, and `D1 ∈ (σ1/(2(α-1)), σ1/α)`, `D2 ∈ (σ2/(2(α-1)), σ2/α)`, there exists
`(D1', D2')` staying strictly inside the respective open intervals with `D1' + D2' = D1 + D2` and
strictly smaller rate sum. -/
theorem exists_two_coord_perturbation_lt {σ1 σ2 α D1 D2 : ℝ} (hσ1 : 0 < σ1) (hσ2 : 0 < σ2)
    (hα : 2 < α) (hD1 : D1 ∈ Set.Ioo (σ1 / (2 * (α - 1))) (σ1 / α))
    (hD2 : D2 ∈ Set.Ioo (σ2 / (2 * (α - 1))) (σ2 / α)) :
    ∃ D1' D2' : ℝ,
      D1' ∈ Set.Ioo (σ1 / (2 * (α - 1))) (σ1 / α) ∧
      D2' ∈ Set.Ioo (σ2 / (2 * (α - 1))) (σ2 / α) ∧
      D1' + D2' = D1 + D2 ∧
      pbaRateTerm σ1 α D1' + pbaRateTerm σ2 α D2' <
        pbaRateTerm σ1 α D1 + pbaRateTerm σ2 α D2 := by
  have hα1 : 1 < α := lt_trans one_lt_two hα
  have hgap1 : 0 < min (D1 - σ1 / (2 * (α - 1))) (σ1 / α - D1) :=
    lt_min (sub_pos.mpr hD1.1) (sub_pos.mpr hD1.2)
  have hgap2 : 0 < min (D2 - σ2 / (2 * (α - 1))) (σ2 / α - D2) :=
    lt_min (sub_pos.mpr hD2.1) (sub_pos.mpr hD2.2)
  set ε : ℝ := (1 / 2 : ℝ) *
    min (min (D1 - σ1 / (2 * (α - 1))) (σ1 / α - D1))
        (min (D2 - σ2 / (2 * (α - 1))) (σ2 / α - D2))
  have hε : 0 < ε := mul_pos (by norm_num) (lt_min hgap1 hgap2)
  have hε1_lo : σ1 / (2 * (α - 1)) < D1 - ε := by
    have : ε ≤ (1 / 2 : ℝ) * (D1 - σ1 / (2 * (α - 1))) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [hD1.1]
  have hε1_hi : D1 + ε < σ1 / α := by
    have : ε ≤ (1 / 2 : ℝ) * (σ1 / α - D1) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith [hD1.2]
  have hε2_lo : σ2 / (2 * (α - 1)) < D2 - ε := by
    have : ε ≤ (1 / 2 : ℝ) * (D2 - σ2 / (2 * (α - 1))) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [hD2.1]
  have hε2_hi : D2 + ε < σ2 / α := by
    have : ε ≤ (1 / 2 : ℝ) * (σ2 / α - D2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith [hD2.2]
  have hα_lt : σ1 / α < σ1 / (α - 1) :=
    div_lt_div_of_pos_left hσ1 (sub_pos.mpr hα1) (by linarith)
  have hα_lt2 : σ2 / α < σ2 / (α - 1) :=
    div_lt_div_of_pos_left hσ2 (sub_pos.mpr hα1) (by linarith)
  have h1_plus : D1 + ε ∈ Set.Ioo (σ1 / (2 * (α - 1))) (σ1 / α) :=
    ⟨by linarith [hD1.1], hε1_hi⟩
  have h1_minus : D1 - ε ∈ Set.Ioo (σ1 / (2 * (α - 1))) (σ1 / α) :=
    ⟨hε1_lo, by linarith [hD1.2]⟩
  have h2_plus : D2 + ε ∈ Set.Ioo (σ2 / (2 * (α - 1))) (σ2 / α) :=
    ⟨by linarith [hD2.1], hε2_hi⟩
  have h2_minus : D2 - ε ∈ Set.Ioo (σ2 / (2 * (α - 1))) (σ2 / α) :=
    ⟨hε2_lo, by linarith [hD2.2]⟩
  have hsc1 := strictConcaveOn_pbaRateTerm hσ1 hα1
  have hsc2 := strictConcaveOn_pbaRateTerm hσ2 hα1
  have hmid1 := hsc1.2 ⟨h1_plus.1, h1_plus.2.trans hα_lt⟩
    ⟨h1_minus.1, h1_minus.2.trans hα_lt⟩ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid2 := hsc2.2 ⟨h2_minus.1, h2_minus.2.trans hα_lt2⟩
    ⟨h2_plus.1, h2_plus.2.trans hα_lt2⟩ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hc1 : (1 / 2 : ℝ) • (D1 + ε) + (1 / 2 : ℝ) • (D1 - ε) = D1 := by
    simp only [smul_eq_mul]; ring
  have hc2 : (1 / 2 : ℝ) • (D2 - ε) + (1 / 2 : ℝ) • (D2 + ε) = D2 := by
    simp only [smul_eq_mul]; ring
  rw [hc1] at hmid1
  rw [hc2] at hmid2
  simp only [smul_eq_mul] at hmid1 hmid2
  have havg : (pbaRateTerm σ1 α (D1 + ε) + pbaRateTerm σ2 α (D2 - ε)) +
      (pbaRateTerm σ1 α (D1 - ε) + pbaRateTerm σ2 α (D2 + ε)) <
      2 * (pbaRateTerm σ1 α D1 + pbaRateTerm σ2 α D2) := by linarith
  by_cases hbranch : pbaRateTerm σ1 α (D1 + ε) + pbaRateTerm σ2 α (D2 - ε) <
      pbaRateTerm σ1 α D1 + pbaRateTerm σ2 α D2
  · exact ⟨D1 + ε, D2 - ε, h1_plus, h2_minus, by ring, hbranch⟩
  · exact ⟨D1 - ε, D2 + ε, h1_minus, h2_plus, by ring, by linarith⟩

/-- **At most one concave-region coordinate (Lagrangian version)**:
for any optimal distortion profile `D*` of `pbaReducedObj σSq α μ` (`2 < α`, `0 < μ`), at most one
coordinate satisfies `σSq i / (2 * (α - 1)) < D* i < σSq i / α`. -/
theorem lem_SINGLE_CONCAVE_lagrangian {d : ℕ} {σSq Dstar : Fin d → ℝ}
    (hσ_pos : ∀ i, 0 < σSq i) {α μ : ℝ} (hα : 2 < α) (hμ : 0 < μ)
    (hDstar_mem : ∀ i, Dstar i ∈ Set.Ioc 0 (σSq i / α))
    (hDstar_opt : ∀ D : Fin d → ℝ, (∀ i, D i ∈ Set.Ioc 0 (σSq i / α)) →
      pbaReducedObj σSq α μ Dstar ≤ pbaReducedObj σSq α μ D) :
    ∀ i j : Fin d, i ≠ j →
      σSq i / (2 * (α - 1)) < Dstar i → Dstar i < σSq i / α →
      σSq j / (2 * (α - 1)) < Dstar j → Dstar j < σSq j / α → False := by
  intro i j hij hi_lo hi_hi hj_lo hj_hi
  obtain ⟨Di', Dj', hDi', hDj', hsum_eq, hrate_lt⟩ :=
    exists_two_coord_perturbation_lt (hσ_pos i) (hσ_pos j) hα ⟨hi_lo, hi_hi⟩ ⟨hj_lo, hj_hi⟩
  let D : Fin d → ℝ := fun k ↦ if k = i then Di' else if k = j then Dj' else Dstar k
  have hD_mem : ∀ k, D k ∈ Set.Ioc 0 (σSq k / α) := fun k ↦ by
    dsimp only [D]
    split_ifs with hki hkj
    · subst hki; exact ⟨lt_trans (div_pos (hσ_pos k) (by linarith)) hDi'.1, hDi'.2.le⟩
    · subst hkj; exact ⟨lt_trans (div_pos (hσ_pos k) (by linarith)) hDj'.1, hDj'.2.le⟩
    · exact hDstar_mem k
  have hobj_lt : pbaReducedObj σSq α μ D < pbaReducedObj σSq α μ Dstar := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [pbaReducedObj_def, pbaReducedObj_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem,
      ← Finset.add_sum_erase _ (fun k ↦ pbaReducedTerm (σSq k) α μ (Dstar k)) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k ↦ pbaReducedTerm (σSq k) α μ (Dstar k)) hj_mem]
    have hDi_eq : D i = Di' := by simp [D]
    have hDj_eq : D j = Dj' := by simp [D, hij.symm]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, pbaReducedTerm (σSq k) α μ (D k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, pbaReducedTerm (σSq k) α μ (Dstar k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [D, hki, hkj]
    rw [hDi_eq, hDj_eq, hrest, pbaReducedTerm_def, pbaReducedTerm_def, pbaReducedTerm_def,
      pbaReducedTerm_def]
    nlinarith
  linarith [hDstar_opt D hD_mem]

/-- **At most one concave-region coordinate (rate-constrained version)**:
if `D*` minimizes `∑ D_i` subject to `D_i ∈ (0, σ_i² / α]` and `∑ pbaRateTerm ≤ B` (`2 < α`),
at most one coordinate of `D*` lies strictly in `(σ_i² / (2 * (α - 1)), σ_i² / α)`. -/
theorem lem_SINGLE_CONCAVE_constrained {d : ℕ} {σSq Dstar : Fin d → ℝ}
    (hσ_pos : ∀ i, 0 < σSq i) {α B : ℝ} (hα : 2 < α)
    (hDstar_mem : ∀ i, Dstar i ∈ Set.Ioc 0 (σSq i / α))
    (hDstar_feas : ∑ i : Fin d, pbaRateTerm (σSq i) α (Dstar i) ≤ B)
    (hDstar_opt : ∀ D : Fin d → ℝ, (∀ i, D i ∈ Set.Ioc 0 (σSq i / α)) →
      ∑ i : Fin d, pbaRateTerm (σSq i) α (D i) ≤ B → ∑ i : Fin d, Dstar i ≤ ∑ i : Fin d, D i) :
    ∀ i j : Fin d, i ≠ j →
      σSq i / (2 * (α - 1)) < Dstar i → Dstar i < σSq i / α →
      σSq j / (2 * (α - 1)) < Dstar j → Dstar j < σSq j / α → False := by
  intro i j hij hi_lo hi_hi hj_lo hj_hi
  have hα1 : 1 < α := lt_trans one_lt_two hα
  have hα_lt : σSq i / α < σSq i / (α - 1) :=
    div_lt_div_of_pos_left (hσ_pos i) (sub_pos.mpr hα1) (by linarith)
  obtain ⟨Di', Dj', hDi', hDj', hsum_eq, hrate_lt⟩ :=
    exists_two_coord_perturbation_lt (hσ_pos i) (hσ_pos j) hα ⟨hi_lo, hi_hi⟩ ⟨hj_lo, hj_hi⟩
  let D : Fin d → ℝ := fun k ↦ if k = i then Di' else if k = j then Dj' else Dstar k
  have hD_rate_eq : ∑ k : Fin d, pbaRateTerm (σSq k) α (D k) =
      (∑ k : Fin d, pbaRateTerm (σSq k) α (Dstar k)) +
        ((pbaRateTerm (σSq i) α Di' + pbaRateTerm (σSq j) α Dj') -
          (pbaRateTerm (σSq i) α (Dstar i) + pbaRateTerm (σSq j) α (Dstar j))) := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem,
      ← Finset.add_sum_erase _ (fun k ↦ pbaRateTerm (σSq k) α (Dstar k)) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k ↦ pbaRateTerm (σSq k) α (Dstar k)) hj_mem]
    have hDi_eq : D i = Di' := by simp [D]
    have hDj_eq : D j = Dj' := by simp [D, hij.symm]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, pbaRateTerm (σSq k) α (D k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, pbaRateTerm (σSq k) α (Dstar k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [D, hki, hkj]
    rw [hDi_eq, hDj_eq, hrest]; ring
  set gap := (pbaRateTerm (σSq i) α (Dstar i) + pbaRateTerm (σSq j) α (Dstar j)) -
    (pbaRateTerm (σSq i) α Di' + pbaRateTerm (σSq j) α Dj')
  have hgap_pos : 0 < gap := sub_pos.mpr hrate_lt
  have hDi'_pos : 0 < Di' := lt_trans (div_pos (hσ_pos i) (by linarith)) hDi'.1
  have hcont_i : ContinuousAt (fun x ↦ pbaRateTerm (σSq i) α x) Di' :=
    (hasDerivAt_pbaRateTerm (hσ_pos i) hα1 hDi'_pos (hDi'.2.trans hα_lt)).continuousAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_i (gap / 2) (by linarith)
  set η : ℝ := (1 / 2 : ℝ) * min Di' δ
  have hη_pos : 0 < η := mul_pos (by norm_num) (lt_min hDi'_pos hδ_pos)
  have hη_Di' : η < Di' := by
    have : η ≤ (1 / 2 : ℝ) * Di' := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hη_δ : η < δ := by
    have : η ≤ (1 / 2 : ℝ) * δ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  let D'' : Fin d → ℝ := fun k ↦ if k = i then Di' - η else D k
  have hD''_mem : ∀ k, D'' k ∈ Set.Ioc 0 (σSq k / α) := fun k ↦ by
    dsimp only [D'', D]
    split_ifs with hki hkj
    · subst hki; exact ⟨by linarith, (by linarith [hDi'.2] : Di' - η ≤ σSq k / α)⟩
    · subst hkj; exact ⟨lt_trans (div_pos (hσ_pos k) (by linarith)) hDj'.1, hDj'.2.le⟩
    · exact hDstar_mem k
  have hrate_close : pbaRateTerm (σSq i) α (Di' - η) - pbaRateTerm (σSq i) α Di' < gap / 2 := by
    have hdist : dist (Di' - η) Di' < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    exact (abs_lt.mp (hδ_ball hdist)).2
  have hD''_feas : ∑ k : Fin d, pbaRateTerm (σSq k) α (D'' k) ≤ B := by
    have hdiff : ∑ k : Fin d, pbaRateTerm (σSq k) α (D'' k) =
        (∑ k : Fin d, pbaRateTerm (σSq k) α (D k)) +
          (pbaRateTerm (σSq i) α (Di' - η) - pbaRateTerm (σSq i) α Di') := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun k ↦ pbaRateTerm (σSq k) α (D k)) (Finset.mem_univ i)]
      have h1 : D'' i = Di' - η := by simp [D'']
      have h2 : D i = Di' := by simp [D]
      have hrest : ∑ k ∈ Finset.univ.erase i, pbaRateTerm (σSq k) α (D'' k) =
          ∑ k ∈ Finset.univ.erase i, pbaRateTerm (σSq k) α (D k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [D'', (Finset.mem_erase.mp hk).1]
      rw [h1, h2, hrest]; ring
    linarith
  have hD''_sum : ∑ k : Fin d, D'' k = (∑ k : Fin d, Dstar k) - η := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem,
      ← Finset.add_sum_erase _ Dstar (Finset.mem_univ i),
      ← Finset.add_sum_erase _ Dstar hj_mem]
    have h1 : D'' i = Di' - η := by simp [D'']
    have h2 : D'' j = Dj' := by simp [D'', D, hij.symm]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, D'' k =
        ∑ k ∈ (Finset.univ.erase i).erase j, Dstar k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [D'', D, hki, hkj]
    rw [h1, h2, hrest]
    linarith
  linarith [hDstar_opt D'' hD''_mem hD''_feas]

end SingleConcaveLemma

section SingleVarMinimization

/-- Radical discriminant `c_i = √(1 - 4 * μ * (α - 1) / σ_i²)`. -/
noncomputable def pbaDiscriminant (σSq_i α μ : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * μ * (α - 1) / σSq_i)

/-- Definitional unfolding of `pbaDiscriminant`. -/
theorem pbaDiscriminant_def (σSq_i α μ : ℝ) :
    pbaDiscriminant σSq_i α μ = Real.sqrt (1 - 4 * μ * (α - 1) / σSq_i) := rfl

/-- Convex-region stationary root `D_{i,-} = σ_i² / (2 * (α - 1)) * (1 - c_i)`. -/
noncomputable def pbaRootMinus (σSq_i α μ : ℝ) : ℝ :=
  σSq_i / (2 * (α - 1)) * (1 - pbaDiscriminant σSq_i α μ)

/-- Definitional unfolding of `pbaRootMinus`. -/
theorem pbaRootMinus_def (σSq_i α μ : ℝ) :
    pbaRootMinus σSq_i α μ = σSq_i / (2 * (α - 1)) * (1 - pbaDiscriminant σSq_i α μ) := rfl

/-- Concave-region stationary root `D_{i,+} = σ_i² / (2 * (α - 1)) * (1 + c_i)`. -/
noncomputable def pbaRootPlus (σSq_i α μ : ℝ) : ℝ :=
  σSq_i / (2 * (α - 1)) * (1 + pbaDiscriminant σSq_i α μ)

/-- Definitional unfolding of `pbaRootPlus`. -/
theorem pbaRootPlus_def (σSq_i α μ : ℝ) :
    pbaRootPlus σSq_i α μ = σSq_i / (2 * (α - 1)) * (1 + pbaDiscriminant σSq_i α μ) := rfl

/-- Basic positivity and order bounds on `pbaDiscriminant`, `pbaRootMinus`, and `pbaRootPlus`
when `0 < μ < σSq_i / (4 * (α - 1))` and `2 < α`. -/
theorem pbaRoots_bounds {σSq_i α μ : ℝ} (hσSq : 0 < σSq_i) (hα : 2 < α) (hμ_pos : 0 < μ)
    (hμ_lt : μ < σSq_i / (4 * (α - 1))) :
    0 < pbaDiscriminant σSq_i α μ ∧ pbaDiscriminant σSq_i α μ < 1 ∧
      0 < pbaRootMinus σSq_i α μ ∧
      pbaRootMinus σSq_i α μ < σSq_i / (2 * (α - 1)) ∧
      σSq_i / (2 * (α - 1)) < σSq_i / α ∧
      σSq_i / (2 * (α - 1)) < pbaRootPlus σSq_i α μ ∧
      pbaRootPlus σSq_i α μ < σSq_i / (α - 1) := by
  have hα1 : 0 < α - 1 := by linarith
  have harg_pos : 0 < 1 - 4 * μ * (α - 1) / σSq_i := by
    rw [sub_pos, div_lt_one hσSq]
    have := (lt_div_iff₀ (by positivity : 0 < 4 * (α - 1))).mp hμ_lt
    linarith
  have harg_lt : 1 - 4 * μ * (α - 1) / σSq_i < 1 := by
    rw [sub_lt_self_iff]
    exact div_pos (mul_pos (mul_pos (by norm_num) hμ_pos) hα1) hσSq
  have hc_pos : 0 < pbaDiscriminant σSq_i α μ := Real.sqrt_pos.mpr harg_pos
  have hc_lt : pbaDiscriminant σSq_i α μ < 1 := by
    rw [pbaDiscriminant_def, Real.sqrt_lt' (by norm_num)]
    linarith
  have hm_pos : 0 < pbaRootMinus σSq_i α μ :=
    mul_pos (div_pos hσSq (by positivity)) (sub_pos.mpr hc_lt)
  have hm_lt : pbaRootMinus σSq_i α μ < σSq_i / (2 * (α - 1)) := by
    rw [pbaRootMinus_def]
    calc σSq_i / (2 * (α - 1)) * (1 - pbaDiscriminant σSq_i α μ)
        < σSq_i / (2 * (α - 1)) * 1 :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hσSq (by positivity))
      _ = σSq_i / (2 * (α - 1)) := mul_one _
  have hmid_lt : σSq_i / (2 * (α - 1)) < σSq_i / α :=
    div_lt_div_of_pos_left hσSq (by linarith) (by linarith)
  have hp_gt : σSq_i / (2 * (α - 1)) < pbaRootPlus σSq_i α μ := by
    rw [pbaRootPlus_def]
    calc σSq_i / (2 * (α - 1)) = σSq_i / (2 * (α - 1)) * 1 := (mul_one _).symm
      _ < σSq_i / (2 * (α - 1)) * (1 + pbaDiscriminant σSq_i α μ) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hσSq (by positivity))
  have hp_lt : pbaRootPlus σSq_i α μ < σSq_i / (α - 1) := by
    rw [pbaRootPlus_def]
    calc σSq_i / (2 * (α - 1)) * (1 + pbaDiscriminant σSq_i α μ)
        < σSq_i / (2 * (α - 1)) * 2 :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hσSq (by positivity))
      _ = σSq_i / (α - 1) := by field_simp [hα1.ne']
  exact ⟨hc_pos, hc_lt, hm_pos, hm_lt, hmid_lt, hp_gt, hp_lt⟩

/-- Derivative of `pbaReducedTerm σSq_i α μ` on `(0, σSq_i / (α - 1))`. -/
theorem hasDerivAt_pbaReducedTerm {σSq_i α μ D : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α)
    (hD_pos : 0 < D) (hD_lt : D < σSq_i / (α - 1)) :
    HasDerivAt (pbaReducedTerm σSq_i α μ)
      ((-(α - 1) * D ^ 2 + σSq_i * D - μ * σSq_i) / (D * (σSq_i - (α - 1) * D))) D := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlin_pos : 0 < σSq_i - (α - 1) * D := by
    have hmul : (α - 1) * D < σSq_i := (lt_div_iff₀' hα1).mp hD_lt
    linarith
  have hden : D * (σSq_i - (α - 1) * D) ≠ 0 := (mul_pos hD_pos hlin_pos).ne'
  have hlog := (hasDerivAt_pbaRateTerm hσSq hα hD_pos hD_lt).const_mul μ
  have hsum := (hasDerivAt_id D).add hlog
  refine hsum.congr_deriv ?_
  change 1 + μ * (-σSq_i / (D * (σSq_i - (α - 1) * D))) =
    (-(α - 1) * D ^ 2 + σSq_i * D - μ * σSq_i) / (D * (σSq_i - (α - 1) * D))
  nth_rw 1 [← div_self hden]
  rw [← mul_div_assoc, ← add_div]
  congr 1
  ring

/-- Continuity of `pbaReducedTerm σSq_i α μ` on `Set.Ioo 0 (σSq_i / (α - 1))`. -/
theorem continuousOn_pbaReducedTerm {σSq_i α μ : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α) :
    ContinuousOn (pbaReducedTerm σSq_i α μ) (Set.Ioo 0 (σSq_i / (α - 1))) := fun _ hD ↦
  (hasDerivAt_pbaReducedTerm hσSq hα hD.1 hD.2).continuousAt.continuousWithinAt

private lemma pbaQuadratic_factor {σSq_i α μ D : ℝ} (hσSq : 0 < σSq_i) (hα : 1 < α)
    (hμ_lt : μ < σSq_i / (4 * (α - 1))) :
    -(α - 1) * D ^ 2 + σSq_i * D - μ * σSq_i =
      (α - 1) * (D - pbaRootMinus σSq_i α μ) * (pbaRootPlus σSq_i α μ - D) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have harg_nn : 0 ≤ 1 - 4 * μ * (α - 1) / σSq_i := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4 * (α - 1))).mp hμ_lt
    rw [sub_nonneg, div_le_one hσSq]
    linarith
  have hc2 : pbaDiscriminant σSq_i α μ ^ 2 = 1 - 4 * μ * (α - 1) / σSq_i :=
    Real.sq_sqrt harg_nn
  rw [pbaRootMinus_def, pbaRootPlus_def]
  have hrhs : (α - 1) * (D - σSq_i / (2 * (α - 1)) * (1 - pbaDiscriminant σSq_i α μ)) *
      (σSq_i / (2 * (α - 1)) * (1 + pbaDiscriminant σSq_i α μ) - D) =
      -(α - 1) * D ^ 2 + σSq_i * D - σSq_i ^ 2 / (4 * (α - 1)) *
        (1 - pbaDiscriminant σSq_i α μ ^ 2) := by
    field_simp [hα1.ne']
    ring
  rw [hrhs, hc2]
  field_simp [hα1.ne', hσSq.ne']
  ring

/-- **Supercritical cutoff optimality**: when `σSq_i / (4 * (α - 1)) ≤ μ` (`2 < α`, `0 < σSq_i`),
`pbaReducedTerm σSq_i α μ` is minimized on `Set.Ioc 0 (σSq_i / α)` at the right endpoint
`σSq_i / α`. -/
theorem pbaReducedTerm_ge_right_of_cutoff_le {σSq_i α μ D : ℝ} (hσSq : 0 < σSq_i) (hα : 2 < α)
    (hμ : σSq_i / (4 * (α - 1)) ≤ μ) (hD_pos : 0 < D) (hD_le : D ≤ σSq_i / α) :
    pbaReducedTerm σSq_i α μ (σSq_i / α) ≤ pbaReducedTerm σSq_i α μ D := by
  have hα1 : 1 < α := lt_trans one_lt_two hα
  have hα_pos : 0 < α := by linarith
  have hα_lt : σSq_i / α < σSq_i / (α - 1) :=
    div_lt_div_of_pos_left hσSq (sub_pos.mpr hα1) (by linarith)
  have hsub : Set.Ioc 0 (σSq_i / α) ⊆ Set.Ioo 0 (σSq_i / (α - 1)) := fun x hx ↦
    ⟨hx.1, hx.2.trans_lt hα_lt⟩
  have hcont : ContinuousOn (pbaReducedTerm σSq_i α μ) (Set.Ioc 0 (σSq_i / α)) :=
    (continuousOn_pbaReducedTerm hσSq hα1).mono hsub
  have hanti : AntitoneOn (pbaReducedTerm σSq_i α μ) (Set.Ioc 0 (σSq_i / α)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hcont ?_ ?_
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_pbaReducedTerm hσSq hα1 hx.1
        (hx.2.trans hα_lt)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_pbaReducedTerm hσSq hα1 hx.1 (hx.2.trans hα_lt)).deriv]
      have hden_pos : 0 < x * (σSq_i - (α - 1) * x) := by
        have hmul : (α - 1) * x < σSq_i := (lt_div_iff₀' (sub_pos.mpr hα1)).mp (hx.2.trans hα_lt)
        exact mul_pos hx.1 (by linarith)
      have hquad_nonpos : -(α - 1) * x ^ 2 + σSq_i * x - μ * σSq_i ≤ 0 := by
        have h4 : σSq_i ^ 2 ≤ 4 * (α - 1) * μ * σSq_i := by
          have := (div_le_iff₀ (by positivity : 0 < 4 * (α - 1))).mp hμ
          nlinarith
        nlinarith [sq_nonneg (2 * (α - 1) * x - σSq_i)]
      exact div_nonpos_of_nonpos_of_nonneg hquad_nonpos hden_pos.le
  exact hanti ⟨hD_pos, hD_le⟩ ⟨div_pos hσSq hα_pos, le_rfl⟩ hD_le

/-- Strict gap `pbaReducedTerm ... pbaRootMinus < pbaReducedTerm ... pbaRootPlus` whenever
`0 < μ < σSq_i / (4 * (α - 1))` and `2 < α`. -/
theorem pbaReducedTerm_rootMinus_lt_rootPlus {σSq_i α μ : ℝ} (hσSq : 0 < σSq_i) (hα : 2 < α)
    (hμ_pos : 0 < μ) (hμ_lt : μ < σSq_i / (4 * (α - 1))) :
    pbaReducedTerm σSq_i α μ (pbaRootMinus σSq_i α μ) <
      pbaReducedTerm σSq_i α μ (pbaRootPlus σSq_i α μ) := by
  have hα1 : 1 < α := lt_trans one_lt_two hα
  obtain ⟨_, _, hm_pos, hm_lt, _, hp_gt, hp_lt⟩ := pbaRoots_bounds hσSq hα hμ_pos hμ_lt
  have hsub : Set.Icc (pbaRootMinus σSq_i α μ) (pbaRootPlus σSq_i α μ) ⊆
      Set.Ioo 0 (σSq_i / (α - 1)) := fun x hx ↦
    ⟨lt_of_lt_of_le hm_pos hx.1, lt_of_le_of_lt hx.2 hp_lt⟩
  have hmono : StrictMonoOn (pbaReducedTerm σSq_i α μ)
      (Set.Icc (pbaRootMinus σSq_i α μ) (pbaRootPlus σSq_i α μ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_pbaReducedTerm hσSq hα1).mono hsub) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_oo : x ∈ Set.Ioo 0 (σSq_i / (α - 1)) := hsub ⟨hx.1.le, hx.2.le⟩
    rw [(hasDerivAt_pbaReducedTerm hσSq hα1 hx_oo.1 hx_oo.2).deriv]
    have hden_pos : 0 < x * (σSq_i - (α - 1) * x) := by
      have hmul : (α - 1) * x < σSq_i := (lt_div_iff₀' (sub_pos.mpr hα1)).mp hx_oo.2
      exact mul_pos hx_oo.1 (by linarith)
    rw [pbaQuadratic_factor hσSq hα1 hμ_lt]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hα1) (sub_pos.mpr hx.1)) (sub_pos.mpr hx.2))
      hden_pos
  exact hmono (Set.left_mem_Icc.mpr (hm_lt.trans hp_gt).le)
    (Set.right_mem_Icc.mpr (hm_lt.trans hp_gt).le) (hm_lt.trans hp_gt)

/-- **One-dimensional global minimum characterization (`0 < μ < σSq_i / (4 * (α - 1))`)**:
on `Set.Ioc 0 (σSq_i / α)`, `pbaReducedTerm σSq_i α μ D` is bounded below by
`min (pbaReducedTerm σSq_i α μ (pbaRootMinus σSq_i α μ)) (pbaReducedTerm σSq_i α μ (σSq_i / α))`.
-/
theorem pbaReducedTerm_min_le_of_lt_cutoff {σSq_i α μ D : ℝ} (hσSq : 0 < σSq_i) (hα : 2 < α)
    (hμ_pos : 0 < μ) (hμ_lt : μ < σSq_i / (4 * (α - 1))) (hD_pos : 0 < D)
    (hD_le : D ≤ σSq_i / α) :
    min (pbaReducedTerm σSq_i α μ (pbaRootMinus σSq_i α μ))
        (pbaReducedTerm σSq_i α μ (σSq_i / α)) ≤
      pbaReducedTerm σSq_i α μ D := by
  have hα1 : 1 < α := lt_trans one_lt_two hα
  have hα_pos : 0 < α := by linarith
  have hα_lt : σSq_i / α < σSq_i / (α - 1) :=
    div_lt_div_of_pos_left hσSq (sub_pos.mpr hα1) (by linarith)
  obtain ⟨_, _, hm_pos, hm_lt, hmid_lt, hp_gt, hp_lt⟩ := pbaRoots_bounds hσSq hα hμ_pos hμ_lt
  have hderiv_sign : ∀ x ∈ Set.Ioo 0 (σSq_i / (α - 1)),
      deriv (pbaReducedTerm σSq_i α μ) x =
        ((α - 1) * (x - pbaRootMinus σSq_i α μ) * (pbaRootPlus σSq_i α μ - x)) /
          (x * (σSq_i - (α - 1) * x)) := fun x hx ↦ by
    rw [(hasDerivAt_pbaReducedTerm hσSq hα1 hx.1 hx.2).deriv, pbaQuadratic_factor hσSq hα1 hμ_lt]
  have hden_pos : ∀ x ∈ Set.Ioo 0 (σSq_i / (α - 1)), 0 < x * (σSq_i - (α - 1) * x) :=
    fun x hx ↦ by
      have hmul : (α - 1) * x < σSq_i := (lt_div_iff₀' (sub_pos.mpr hα1)).mp hx.2
      exact mul_pos hx.1 (by linarith)
  rcases le_total D (pbaRootMinus σSq_i α μ) with h1 | h1
  · have hsub1 : Set.Ioc 0 (pbaRootMinus σSq_i α μ) ⊆ Set.Ioo 0 (σSq_i / (α - 1)) := fun x hx ↦
      ⟨hx.1, hx.2.trans_lt (hm_lt.trans (hmid_lt.trans hα_lt))⟩
    have hanti1 : AntitoneOn (pbaReducedTerm σSq_i α μ) (Set.Ioc 0 (pbaRootMinus σSq_i α μ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
        ((continuousOn_pbaReducedTerm hσSq hα1).mono hsub1) ?_ ?_
      · intro x hx
        rw [interior_Ioc] at hx
        have hx0 := hsub1 ⟨hx.1, hx.2.le⟩
        exact (hasDerivAt_pbaReducedTerm hσSq hα1 hx0.1
          hx0.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        have hx0 := hsub1 ⟨hx.1, hx.2.le⟩
        rw [hderiv_sign x hx0]
        have hf1 : (α - 1) * (x - pbaRootMinus σSq_i α μ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα1).le (sub_nonpos.mpr hx.2.le)
        have hf2 : 0 ≤ pbaRootPlus σSq_i α μ - x :=
          sub_nonneg.mpr (hx.2.le.trans (hm_lt.trans hp_gt).le)
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hf1 hf2)
          (hden_pos x hx0).le
    exact (min_le_left _ _).trans (hanti1 ⟨hD_pos, h1⟩ ⟨hm_pos, le_rfl⟩ h1)
  · rcases le_total D (pbaRootPlus σSq_i α μ) with h2 | h2
    · have hsub2 : Set.Icc (pbaRootMinus σSq_i α μ) (pbaRootPlus σSq_i α μ) ⊆
          Set.Ioo 0 (σSq_i / (α - 1)) := fun x hx ↦
        ⟨lt_of_lt_of_le hm_pos hx.1, lt_of_le_of_lt hx.2 hp_lt⟩
      have hmono2 : MonotoneOn (pbaReducedTerm σSq_i α μ)
          (Set.Icc (pbaRootMinus σSq_i α μ) (pbaRootPlus σSq_i α μ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          ((continuousOn_pbaReducedTerm hσSq hα1).mono hsub2) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 := hsub2 ⟨hx.1.le, hx.2.le⟩
          exact (hasDerivAt_pbaReducedTerm hσSq hα1 hx0.1
            hx0.2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 := hsub2 ⟨hx.1.le, hx.2.le⟩
          rw [hderiv_sign x hx0]
          exact div_nonneg
            (mul_nonneg (mul_nonneg (sub_pos.mpr hα1).le (sub_nonneg.mpr hx.1.le))
              (sub_nonneg.mpr hx.2.le))
            (hden_pos x hx0).le
      exact (min_le_left _ _).trans
        (hmono2 ⟨le_rfl, (hm_lt.trans hp_gt).le⟩ ⟨h1, h2⟩ h1)
    · have hsub3 : Set.Icc (pbaRootPlus σSq_i α μ) (σSq_i / α) ⊆
          Set.Ioo 0 (σSq_i / (α - 1)) := fun x hx ↦
        ⟨lt_of_lt_of_le (hm_pos.trans (hm_lt.trans hp_gt)) hx.1, hx.2.trans_lt hα_lt⟩
      have hanti3 : AntitoneOn (pbaReducedTerm σSq_i α μ)
          (Set.Icc (pbaRootPlus σSq_i α μ) (σSq_i / α)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          ((continuousOn_pbaReducedTerm hσSq hα1).mono hsub3) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 := hsub3 ⟨hx.1.le, hx.2.le⟩
          exact (hasDerivAt_pbaReducedTerm hσSq hα1 hx0.1
            hx0.2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 := hsub3 ⟨hx.1.le, hx.2.le⟩
          rw [hderiv_sign x hx0]
          have hm_le_x : pbaRootMinus σSq_i α μ ≤ x :=
            (hm_lt.trans hp_gt).le.trans hx.1.le
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (sub_pos.mpr hα1).le (sub_nonneg.mpr hm_le_x))
              (sub_nonpos.mpr hx.1.le))
            (hden_pos x hx0).le
      exact (min_le_right _ _).trans (hanti3 ⟨h2, hD_le⟩ ⟨h2.trans hD_le, le_rfl⟩ hD_le)

end SingleVarMinimization

end Papers.arxiv_2106_02796
