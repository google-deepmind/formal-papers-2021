module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.RandomizedLP

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constructive $O(1/\sqrt{N})$ Convergence of the Lower-Bound LPs

This module formalizes Part (ii) of `thm:LB_LP` and `thm:LB_LP_robust` from Sections 5.1, 6, and
Appendices E–F (`apx:LP_q`) of Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing
with a Single Point* (`arXiv:2103.05611v2`), constructing grids $\mathbb{A}$ of size $2N + 2$ on
which both the tail-repaired LP value `lpLowerValTail` and the truncation-penalized LP objective
approximate $\mathcal{R}(\mathcal{P}, \mathcal{F}_\alpha(w, I))$ within $O(1/\sqrt{N})$.

## Main results

* `Papers.arxiv_2103_05611.exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt`,
  `Papers.arxiv_2103_05611.exists_grid_maximinRatio_singleton_le_lpLowerValTail_add_div_sqrt`:
  constructive $O(1/\sqrt{N})$ convergence for `lpLowerValTail` (`thm:LB_LP_robust` (ii),
  `thm:LB_LP` (ii)).
* `Papers.arxiv_2103_05611.exists_grid_maximinRatio_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt`
  (and `_singleton` specialization): matching $O(1/\sqrt{N})$ convergence for the
  truncation-penalized `lpLowerVal` objective.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2103_05611

private lemma sum_prefix_eq_sum_filter {N : ℕ} (f : Fin (2 * N + 1) → ℝ) :
    ∑ j : Fin (N + 1), f ⟨j.1, by omega⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * N + 1) ↦ j.1 < N + 1), f j :=
  Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
    (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_prefix_le_sum {N : ℕ} {p : Fin (2 * N + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) :
    ∑ j : Fin (N + 1), p ⟨j.1, by omega⟩ ≤ 1 := by
  rw [sum_prefix_eq_sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ ↦ hp0 j)).trans hp1

private lemma qh_le_condSurvivalH {α w qh u : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hqh0 : 0 < qh) (hqh1 : qh ≤ 1) (hu0 : 0 ≤ u) (huw : u ≤ w) :
    qh ≤ condSurvivalH α u 0 1 w qh := by
  have hanti := condSurvivalH_antitoneOn hα1 hw zero_lt_one hqh1 hu0 hw.le huw
  dsimp only at hanti; rwa [condSurvivalH_right hw zero_lt_one hqh0] at hanti

/-! ### Mean-value bounds and $O(1/\sqrt{N})$ convergence (`thm:LB_LP` (ii),
`thm:LB_LP_robust` (ii)) -/

private lemma mul_condSurvivalH_zero_one_sub_le {α w q x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    y * condSurvivalH α y 0 1 w q - x * condSurvivalH α x 0 1 w q ≤ y - x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · let β : ℝ := gammaAlphaInv α q / w
    have hβ : 0 < β := div_pos (gammaAlphaInv_pos hq0 hq1) hw
    let g : ℝ → ℝ := fun t ↦ t * gammaAlpha α (β * (t - 0))
    have hg_eq : ∀ t, 0 ≤ t → g t = t * condSurvivalH α t 0 1 w q := fun t ht0 ↦ by
      dsimp [g, β]; rw [condSurvivalH_zero_one_eq hq0 ht0, sub_zero]; congr 2; ring
    have hd : ∀ t ∈ Set.Icc x y, HasDerivAt g ((1 - (1 - α) * β * 0 - α * β * t) *
        (if α < 1 then (1 + (1 - α) * (β * (t - 0))) ^ (-(1 / (1 - α)) - 1)
         else Real.exp (-(β * (t - 0))))) t := fun t ht ↦
      hasDerivAt_mul_gammaAlpha_sub hα1 hβ fun hα ↦ by
        have : 0 < 1 / ((1 - α) * β) := one_div_pos.2 (mul_pos (sub_pos.2 hα) hβ)
        linarith [hx0.trans ht.1]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
    have hc0 : 0 ≤ c := hx0.trans hc.1.le
    let fac := if α < 1 then (1 + (1 - α) * (β * (c - 0))) ^ (-(1 / (1 - α)) - 1)
      else Real.exp (-(β * (c - 0)))
    have hfac_nn : 0 ≤ fac := by
      dsimp [fac]; split_ifs with hα
      · exact Real.rpow_nonneg
          (by linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hβ.le hc0)]) _
      · exact (Real.exp_pos _).le
    have hfac_le : fac ≤ 1 := by
      dsimp [fac]; split_ifs with hα
      · exact Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hβ.le hc0)])
          (by linarith [one_div_pos.2 (sub_pos.2 hα)])
      · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ.le (by linarith)))
    have hderiv_le : (1 - (1 - α) * β * 0 - α * β * c) * fac ≤ 1 := by
      have hlin : 1 - (1 - α) * β * 0 - α * β * c ≤ 1 := by
        linarith [mul_nonneg (mul_nonneg hα0 hβ.le) hc0]
      rcases le_or_gt (1 - (1 - α) * β * 0 - α * β * c) 0 with hneg | _
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hfac_nn).trans zero_le_one
      · exact ((mul_le_mul_of_nonneg_right hlin hfac_nn).trans_eq (one_mul _)).trans hfac_le
    rw [← hg_eq y (hx0.trans hxy), ← hg_eq x hx0]
    exact (div_le_one (sub_pos.2 hlt)).1 (hslope ▸ hderiv_le)

private lemma condSurvivalH_sub_left_le {α v a b w q : ℝ} (hα1 : α ≤ 1) (hab : a ≤ b)
    (hbv : b ≤ v) (hvw : v < w) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    condSurvivalH α v b 1 w q - condSurvivalH α v a 1 w q ≤
      (gammaAlphaInv α q / (w - v)) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let κ : ℝ := gammaAlphaInv α q
    let u : ℝ → ℝ := fun t ↦ κ * ((v - t) / (w - t))
    let g : ℝ → ℝ := fun t ↦ gammaAlpha α (u t)
    have hκ : 0 ≤ κ := gammaAlphaInv_nonneg hα1 hq0 hq1
    have hvw_pos : 0 < w - v := sub_pos.2 hvw
    have hg_eq : ∀ t ∈ Set.Icc a b, g t = condSurvivalH α v t 1 w q := fun t ht ↦ by
      rcases eq_or_lt_of_le (ht.2.trans hbv) with rfl | htv
      · dsimp [g, u]; rw [sub_self, zero_div, mul_zero, gammaAlpha_zero, condSurvivalH_self]
      · dsimp [g, u]; rw [condSurvivalH_of_gt htv hq0, one_mul, div_one]
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt g
        ((gammaAlpha α (u t)) ^ (2 - α) * (κ * (w - v) / (w - t) ^ 2)) t := fun t ht ↦ by
      have htw : 0 < w - t := sub_pos.2 ((ht.2.trans hbv).trans_lt hvw)
      have hu0 : 0 ≤ u t := mul_nonneg hκ (div_nonneg (sub_nonneg.2 (ht.2.trans hbv)) htw.le)
      refine ((hasDerivAt_gammaAlpha hα1 hu0).comp t
        (((hasDerivAt_id t).const_sub v |>.div ((hasDerivAt_id t).const_sub w)
          htw.ne').const_mul κ)).congr_deriv ?_
      dsimp only [id_eq]; field_simp [htw.ne']; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
    have hcw : 0 < w - c := sub_pos.2 ((hc.2.le.trans hbv).trans_lt hvw)
    have hu_c : 0 ≤ u c := mul_nonneg hκ (div_nonneg (sub_nonneg.2 (hc.2.le.trans hbv)) hcw.le)
    have hpow_le : (gammaAlpha α (u c)) ^ (2 - α) ≤ 1 :=
      Real.rpow_le_one (gammaAlpha_pos hα1 hu_c).le (gammaAlpha_le_one hα1 hu_c) (by linarith)
    have hfrac_le : (w - v) / (w - c) ^ 2 ≤ 1 / (w - v) := by
      have hvw_le : w - v ≤ w - c := by linarith [hc.2.le.trans hbv]
      calc (w - v) / (w - c) ^ 2 ≤ (w - c) / (w - c) ^ 2 :=
            div_le_div_of_nonneg_right hvw_le (sq_nonneg _)
        _ = 1 / (w - c) := by field_simp [hcw.ne']
        _ ≤ 1 / (w - v) := one_div_le_one_div_of_le hvw_pos hvw_le
    have hderiv_le : (gammaAlpha α (u c)) ^ (2 - α) * (κ * (w - v) / (w - c) ^ 2) ≤
        κ / (w - v) :=
      ((mul_le_mul_of_nonneg_right hpow_le (div_nonneg (mul_nonneg hκ hvw_pos.le)
        (sq_nonneg _))).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hfrac_le hκ).trans_eq (by ring))
    rw [← hg_eq b ⟨hab, le_rfl⟩, ← hg_eq a ⟨le_rfl, hab⟩]
    exact (div_le_iff₀ (sub_pos.2 hlt)).1 (hslope ▸ hderiv_le)

private lemma sqrt_le_nat {N : ℕ} (hN : 0 < N) : Real.sqrt N ≤ N := by
  have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N), Real.sqrt_le_sqrt h1]

private def approxGridTop (α w qh : ℝ) (N : ℕ) : ℝ :=
  if _ : (w : WithTop ℝ) < rUpper α w qh then
    match rUpper α w qh with
    | ⊤ => Real.sqrt N * w
    | (r : ℝ) => min (Real.sqrt N * w) r
  else Real.sqrt N * w

private lemma approxGridTop_gt_w {α w qh : ℝ} (hw : 0 < w) {N : ℕ} (hN : 1 < N) :
    w < approxGridTop α w qh N := by
  have h1 : (1 : ℝ) < Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (Nat.one_lt_cast.2 hN)
  have hbw : w < Real.sqrt N * w := (lt_mul_iff_one_lt_left hw).2 h1
  dsimp [approxGridTop]; split_ifs with hwu
  · cases hru : rUpper α w qh with
    | top => exact hbw
    | coe r => exact lt_min hbw (by rw [hru, WithTop.coe_lt_coe] at hwu; exact hwu)
  · exact hbw

private lemma approxGridTop_le_sqrt_mul {α w qh : ℝ} {N : ℕ} :
    approxGridTop α w qh N ≤ Real.sqrt N * w := by
  dsimp [approxGridTop]; split_ifs
  · cases rUpper α w qh with | top => exact le_rfl | coe r => exact min_le_left _ _
  · exact le_rfl

private lemma approxGridTop_le_rUpper {α w qh : ℝ} (hwu : (w : WithTop ℝ) < rUpper α w qh)
    (N : ℕ) : (approxGridTop α w qh N : WithTop ℝ) ≤ rUpper α w qh := by
  dsimp [approxGridTop]; split_ifs
  · cases rUpper α w qh with
    | top => exact le_top
    | coe r => exact WithTop.coe_le_coe.2 (min_le_right _ _)

private def approxEta (α w ql : ℝ) (N : ℕ) : ℝ :=
  min (1 / Real.sqrt N) ((1 - rLower α w ql / w) / 2)

private lemma approxEta_pos {α w ql : ℝ} (hw : 0 < w) (hql0 : 0 < ql) (hql1 : ql < 1)
    {N : ℕ} (hN : 1 < N) : 0 < approxEta α w ql N :=
  lt_min (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))))
    (by linarith [(div_lt_one hw).2 (rLower_lt_w (α := α) hw hql0 hql1)])

private def approxGrid (α w ql qh : ℝ) (N : ℕ) : Fin (2 * N + 2) → ℝ := fun i ↦
  let rL := rLower α w ql
  let η := approxEta α w ql N
  let bT := approxGridTop α w qh N
  if i.1 ≤ N then rL + ((i.1 : ℝ) / (N : ℝ)) * ((1 - η) * w - rL)
  else w + (((i.1 - (N + 1) : ℕ) : ℝ) / (N : ℝ)) * (bT - w)

private lemma approxGrid_zero (α w ql qh : ℝ) (N : ℕ) :
    approxGrid α w ql qh N 0 = rLower α w ql := by dsimp [approxGrid]; simp

private lemma approxGrid_mid (α w ql qh : ℝ) {N : ℕ} (_hN : 0 < N) :
    approxGrid α w ql qh N ⟨N + 1, by omega⟩ = w := by
  dsimp [approxGrid]; split_ifs with h <;> [omega; simp]

private lemma approxGrid_last (α w ql qh : ℝ) {N : ℕ} (hN : 0 < N) :
    approxGrid α w ql qh N (Fin.last (2 * N + 1)) = approxGridTop α w qh N := by
  dsimp [approxGrid]
  change (if (Fin.last (2 * N + 1)).1 ≤ N then _ else _) = _
  rw [Fin.val_last]; split_ifs with h
  · omega
  · rw [show 2 * N + 1 - (N + 1) = N by omega, div_self (Nat.cast_ne_zero.2 hN.ne'), one_mul]
    ring

private lemma approxGrid_strictMono {α w ql qh : ℝ} (hw : 0 < w)
    (hql0 : 0 < ql) (hql1 : ql < 1) {N : ℕ} (hN : 1 < N) :
    StrictMono (approxGrid α w ql qh N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hrl_lt_mid : rLower α w ql < (1 - approxEta α w ql N) * w := by
    have h1 : (1 - rLower α w ql / w) / 2 * w = (w - rLower α w ql) / 2 := by field_simp [hw.ne']
    have h2 : approxEta α w ql N * w ≤ (w - rLower α w ql) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le).trans_eq h1
    linarith [rLower_lt_w (α := α) hw hql0 hql1]
  have hbT : w < approxGridTop α w qh N := approxGridTop_gt_w hw hN
  intro i j hij; have hij' : i.1 < j.1 := hij
  dsimp [approxGrid]; split_ifs with hi hj hj
  · linarith [mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.2 hij') hN0) (sub_pos.2 hrl_lt_mid)]
  · have hL : rLower α w ql + ((i.1 : ℝ) / N) * ((1 - approxEta α w ql N) * w - rLower α w ql) ≤
        (1 - approxEta α w ql N) * w := by
      linarith [mul_le_mul_of_nonneg_right ((div_le_one hN0).2 (Nat.cast_le.2 hi))
        (sub_pos.2 hrl_lt_mid).le]
    have hj_nn : 0 ≤ ((j.1 - (N + 1) : ℕ) : ℝ) / N * (approxGridTop α w qh N - w) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN0.le) (sub_pos.2 hbT).le
    have : 0 < approxEta α w ql N := approxEta_pos hw hql0 hql1 hN
    linarith [show (1 - approxEta α w ql N) * w < w by nlinarith]
  · omega
  · have hcast : (((i.1 - (N + 1) : ℕ) : ℝ) / N) < (((j.1 - (N + 1) : ℕ) : ℝ) / N) :=
      div_lt_div_of_pos_right (Nat.cast_lt.2 (by omega)) hN0
    linarith [mul_lt_mul_of_pos_right hcast (sub_pos.2 hbT)]

private lemma approxGrid_left_step_le {α w ql qh : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hql0 : 0 < ql) (hql1 : ql < 1) {N : ℕ} (hN : 1 < N) {j : Fin (2 * N + 1)} (hj : j.1 < N) :
    approxGrid α w ql qh N j.succ - approxGrid α w ql qh N j.castSucc ≤ w / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hrl_pos := rLower_pos hα1 hw hql0 hql1.le
  have hη_pos := approxEta_pos (α := α) hw hql0 hql1 hN
  dsimp [approxGrid]
  change (if j.succ.1 ≤ N then _ else _) - (if j.castSucc.1 ≤ N then _ else _) ≤ _
  rw [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
  rw [show (rLower α w ql + (((j.1 + 1 : ℕ) : ℝ) / N) * ((1 - approxEta α w ql N) * w -
        rLower α w ql)) - (rLower α w ql + ((j.1 : ℝ) / N) * ((1 - approxEta α w ql N) * w -
        rLower α w ql)) = ((1 - approxEta α w ql N) * w - rLower α w ql) / N by push_cast; ring]
  exact div_le_div_of_nonneg_right (by nlinarith) hN0.le

private lemma approxGrid_step_le {α w ql qh : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hql0 : 0 < ql) (hql1 : ql < 1) {N : ℕ} (hN : 1 < N) (j : Fin (2 * N + 1)) :
    approxGrid α w ql qh N j.succ - approxGrid α w ql qh N j.castSucc ≤ w / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  rcases Nat.lt_trichotomy j.1 N with hj | hj | hj
  · exact (approxGrid_left_step_le hα1 hw hql0 hql1 hN hj).trans
      (div_le_div_of_nonneg_left hw.le hsqrt_pos (sqrt_le_nat (by omega)))
  · dsimp [approxGrid]
    change (if j.succ.1 ≤ N then _ else _) - (if j.castSucc.1 ≤ N then _ else _) ≤ _
    rw [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
    rw [show j.1 + 1 - (N + 1) = 0 by omega, hj, div_self hN0.ne', one_mul]
    rw [show (w + ((0 : ℕ) : ℝ) / N * (approxGridTop α w qh N - w)) -
        (rLower α w ql + ((1 - approxEta α w ql N) * w - rLower α w ql)) =
        approxEta α w ql N * w by simp; ring]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le).trans_eq (by ring)
  · dsimp [approxGrid]
    change (if j.succ.1 ≤ N then _ else _) - (if j.castSucc.1 ≤ N then _ else _) ≤ _
    rw [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
    rw [show j.1 + 1 - (N + 1) = (j.1 - (N + 1)) + 1 by omega]
    rw [show (w + (((j.1 - (N + 1) + 1 : ℕ) : ℝ) / N) * (approxGridTop α w qh N - w)) -
        (w + (((j.1 - (N + 1) : ℕ) : ℝ) / N) * (approxGridTop α w qh N - w)) =
        (approxGridTop α w qh N - w) / N by push_cast; ring]
    have hnum : approxGridTop α w qh N - w ≤ Real.sqrt N * w := by
      linarith [approxGridTop_le_sqrt_mul (α := α) (w := w) (qh := qh) (N := N)]
    exact (div_le_div_of_nonneg_right hnum hN0.le).trans_eq
      (by field_simp [hN0.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hN0.le])

private lemma inv_N_mul_eta_le {α w ql : ℝ} (hw : 0 < w) (hql0 : 0 < ql) (hql1 : ql < 1)
    {N : ℕ} (hN : 1 < N) :
    1 / ((N : ℝ) * approxEta α w ql N) ≤
      max 1 (2 / (1 - rLower α w ql / w)) / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  let η₀ := (1 - rLower α w ql / w) / 2
  have hdiv : rLower α w ql / w < 1 := (div_lt_one hw).2 (rLower_lt_w hw hql0 hql1)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  have hinv_eq : 1 / η₀ = 2 / (1 - rLower α w ql / w) := by
    dsimp [η₀]; field_simp [sub_ne_zero.2 hdiv.ne']
  dsimp [approxEta]
  rcases le_total (1 / Real.sqrt N) η₀ with hle | hle
  · rw [min_eq_left hle, show (N : ℝ) * (1 / Real.sqrt N) = Real.sqrt N by
      field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hN0.le]]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le
  · rw [min_eq_right hle]
    calc 1 / ((N : ℝ) * η₀) ≤ 1 / (Real.sqrt N * η₀) :=
          one_div_le_one_div_of_le (mul_pos hsqrt_pos hη₀)
            (mul_le_mul_of_nonneg_right (sqrt_le_nat (by omega)) hη₀.le)
      _ = (2 / (1 - rLower α w ql / w)) / Real.sqrt N := by
          rw [← hinv_eq]; field_simp [hη₀.ne', hsqrt_pos.ne']
      _ ≤ max 1 (2 / (1 - rLower α w ql / w)) / Real.sqrt N :=
          div_le_div_of_nonneg_right (le_max_right _ _) hsqrt_pos.le

private lemma lpUpperLeftRhs_sub_lpLowerLeftRhs_le {α w ql : ℝ} (hα1 : α ≤ 1)
    (hw : 0 < w) (hql0 : 0 < ql) (hql1 : ql < 1) {N : ℕ} (hN : 1 < N)
    {pL : Fin (N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ pL j) (hp1 : ∑ j, pL j ≤ 1) (i : Fin (N + 1)) :
    lpUpperLeftRhs α w ql (fun m : Fin (N + 2) ↦ approxGrid α w ql ql N ⟨m.1, by omega⟩) pL i -
      lpLowerLeftRhs α w ql (fun m : Fin (N + 2) ↦ approxGrid α w ql ql N ⟨m.1, by omega⟩) pL i ≤
      (4 + w / rLower α w ql +
        (w * gammaAlphaInv α ql / rLower α w ql) * max 1 (2 / (1 - rLower α w ql / w)) +
        (w / rLower α w ql) ^ 2) / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hrl_pos : 0 < rLower α w ql := rLower_pos hα1 hw hql0 hql1.le
  let aL : Fin (N + 2) → ℝ := fun m ↦ approxGrid α w ql ql N ⟨m.1, by omega⟩
  change lpUpperLeftRhs α w ql aL pL i - lpLowerLeftRhs α w ql aL pL i ≤ _
  have haL_mono : StrictMono aL :=
    fun x y hxy ↦ approxGrid_strictMono (qh := ql) hw hql0 hql1 hN (Fin.mk_lt_mk.2 hxy)
  have haL_0 : aL 0 = rLower α w ql := approxGrid_zero α w ql ql N
  have haL_w : aL (Fin.last (N + 1)) = w := by
    have := approxGrid_mid α w ql ql (by omega : 0 < N); simpa [aL, Fin.last] using this
  have haL_ge : ∀ m : Fin (N + 2), rLower α w ql ≤ aL m :=
    fun m ↦ haL_0 ▸ haL_mono.monotone (Fin.zero_le m)
  have haL_nn : ∀ m : Fin (N + 2), 0 ≤ aL m := fun m ↦ hrl_pos.le.trans (haL_ge m)
  have haL_le_w : ∀ m : Fin (N + 2), aL m ≤ w :=
    fun m ↦ (haL_mono.monotone (Fin.le_last m)).trans_eq haL_w
  have hstep_le : ∀ j : Fin (N + 1), aL j.succ - aL j.castSucc ≤ w / Real.sqrt N :=
    fun j ↦ approxGrid_step_le (qh := ql) hα1 hw hql0 hql1 hN ⟨j.1, by omega⟩
  have hη_pos : 0 < approxEta α w ql N := approxEta_pos hw hql0 hql1 hN
  have hη_half : approxEta α w ql N < 1 / 2 :=
    (min_le_right _ _).trans_lt (by linarith [div_pos hrl_pos hw])
  have h1η_pos : 0 < 1 - approxEta α w ql N := by linarith
  have haL_N : aL ⟨N, by omega⟩ = (1 - approxEta α w ql N) * w := by
    dsimp [aL, approxGrid]; simp only [le_refl, ↓reduceIte, div_self hN0.ne', one_mul]; ring
  have h3_nn : 0 ≤ (w / rLower α w ql + (w * gammaAlphaInv α ql / rLower α w ql) *
      max 1 (2 / (1 - rLower α w ql / w)) + (w / rLower α w ql) ^ 2) / Real.sqrt N := by
    have := gammaAlphaInv_nonneg hα1 hql0 hql1.le; positivity
  rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi_lt
  · rw [lpUpperLeftRhs_def, lpLowerLeftRhs_last_eq α w ql haL_w pL]
    rw [Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Fin.le_last j) h,
      (show aL (Fin.last N).castSucc = (1 - approxEta α w ql N) * w from
        (congrArg aL (Fin.ext rfl)).trans haL_N)]
    let SU := ∑ j : Fin (N + 1), aL j.succ * pL j
    let SL := ∑ j : Fin (N + 1), aL j.castSucc * pL j
    have hSL_nn : 0 ≤ SL := Finset.sum_nonneg fun j _ ↦ mul_nonneg (haL_nn _) (hp0 j)
    have hSL_w : SL ≤ w := (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (haL_le_w _) (hp0 j)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right hw.le hp1))
    have hdiff_S : SU - SL ≤ w / Real.sqrt N := by
      rw [show SU - SL = ∑ j : Fin (N + 1), (aL j.succ - aL j.castSucc) * pL j by
        dsimp [SU, SL]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hstep_le j) (hp0 j)).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right (by positivity) hp1))
    have hdiff_S_nn : 0 ≤ SU - SL := sub_nonneg.2 (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (haL_mono.monotone (Fin.castSucc_le_succ j)) (hp0 j))
    have h1η_ge : 1 / 2 ≤ 1 - approxEta α w ql N := by linarith
    rw [show (1 / ((1 - approxEta α w ql N) * w)) * SU - (1 / w) * SL =
        (1 / ((1 - approxEta α w ql N) * w)) * (SU - SL) +
          (approxEta α w ql N / ((1 - approxEta α w ql N) * w)) * SL by
      field_simp [h1η_pos.ne', hw.ne']; ring]
    have hterm1 : (1 / ((1 - approxEta α w ql N) * w)) * (SU - SL) ≤ 2 / Real.sqrt N :=
      (mul_le_mul (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right h1η_ge hw.le)) hdiff_S hdiff_S_nn
        (by positivity)).trans_eq (by field_simp [hw.ne', hsqrt_pos.ne'])
    have hterm2 : (approxEta α w ql N / ((1 - approxEta α w ql N) * w)) * SL ≤ 2 / Real.sqrt N :=
      (mul_le_mul (div_le_div₀ (by positivity) (min_le_left _ _) (by positivity)
        (mul_le_mul_of_nonneg_right h1η_ge hw.le)) hSL_w hSL_nn
        (by positivity)).trans_eq (by field_simp [hw.ne', hsqrt_pos.ne'])
    exact (by linarith [show (4 : ℝ) / Real.sqrt N = 2 / Real.sqrt N + 2 / Real.sqrt N by ring] :
      _ ≤ 4 / Real.sqrt N).trans ((le_add_of_nonneg_right h3_nn).trans_eq (by ring))
  · have hai_ge : rLower α w ql ≤ aL i.castSucc := haL_ge _
    have hai_pos : 0 < aL i.castSucc := hrl_pos.trans_le hai_ge
    have hai1_ge : rLower α w ql ≤ aL i.succ :=
      hai_ge.trans (haL_mono.monotone (Fin.castSucc_le_succ i))
    have hai1_w : aL i.succ < w := by
      have h1 : aL i.succ ≤ aL ⟨N, by omega⟩ := haL_mono.monotone (Fin.mk_le_mk.2 (by omega))
      rw [haL_N] at h1; exact h1.trans_lt (by nlinarith)
    have hai_lt_w : aL i.castSucc < w := (haL_mono Fin.castSucc_lt_succ).trans hai1_w
    rw [lpUpperLeftRhs_def, lpLowerLeftRhs_def]
    let TU := ∑ j : Fin (N + 1), if j ≤ i then aL j.succ * pL j
      else aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.succ) 1 w ql * pL j
    let TL := ∑ j : Fin (N + 1), if j ≤ i then aL j.castSucc * pL j
      else aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.castSucc) 1 w ql * pL j
    have hTL_nn : 0 ≤ TL := Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg (haL_nn _) (hp0 j)
      · exact mul_nonneg (mul_nonneg (haL_nn _)
          (condSurvivalH_nonneg hα1 hai_lt_w zero_lt_one hql1.le)) (hp0 j)
    have hTL_w : TL ≤ w := (Finset.sum_le_sum fun j _ ↦ by
      split_ifs
      · exact mul_le_mul_of_nonneg_right (haL_le_w _) (hp0 j)
      · exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (haL_nn _)
          (condSurvivalH_le_left hα1 hai_lt_w zero_lt_one hql1.le)).trans (haL_le_w _))
          (hp0 j)).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right hw.le hp1))
    have hTU_ge : TL ≤ TU := Finset.sum_le_sum fun j _ ↦ by
      split_ifs with hji
      · exact mul_le_mul_of_nonneg_right (haL_mono.monotone (Fin.castSucc_le_succ j)) (hp0 j)
      · have hcond := condSurvivalH_mono_left hα1 (haL_mono.monotone (Fin.castSucc_le_succ i))
          hai1_w hql0 hql1.le (haL_mono.monotone (Fin.succ_le_castSucc_iff.2 (lt_of_not_ge hji)))
          (haL_le_w _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcond (haL_nn _)) (hp0 j)
    have hstep_L : aL i.succ - aL i.castSucc ≤ w / N :=
      approxGrid_left_step_le (qh := ql) hα1 hw hql0 hql1 hN (j := ⟨i.1, by omega⟩) hi_lt
    have hdiff_TU : TU - TL ≤ (w / Real.sqrt N) +
        (w * gammaAlphaInv α ql) * (max 1 (2 / (1 - rLower α w ql / w)) / Real.sqrt N) := by
      dsimp [TU, TL]; rw [← Finset.sum_sub_distrib]
      have hκ : 0 ≤ gammaAlphaInv α ql := gammaAlphaInv_nonneg hα1 hql0 hql1.le
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right (by positivity) hp1))
      split_ifs with hji
      · rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hstep_le j,
          show 0 ≤ (w * gammaAlphaInv α ql) *
            (max 1 (2 / (1 - rLower α w ql / w)) / Real.sqrt N) by positivity]) (hp0 j)
      · have hij : i < j := lt_of_not_ge hji
        have haj_N : aL j.castSucc ≤ (1 - approxEta α w ql N) * w := by
          rw [← haL_N]; exact haL_mono.monotone (Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 j.isLt))
        have hw_aj : approxEta α w ql N * w ≤ w - aL j.castSucc := by linarith
        have haj_lt_w : aL j.castSucc < w := haj_N.trans_lt (by nlinarith)
        have hmv := condSurvivalH_sub_left_le hα1 (haL_mono.monotone (Fin.castSucc_le_succ i))
          (haL_mono.monotone (Fin.succ_le_castSucc_iff.2 hij)) haj_lt_w hql0 hql1.le
        have hmv2 := ((hmv.trans (mul_le_mul (div_le_div_of_nonneg_left hκ (mul_pos hη_pos hw)
          hw_aj) hstep_L (sub_nonneg.2 (haL_mono.monotone (Fin.castSucc_le_succ i)))
          (by positivity))).trans_eq (by field_simp [hw.ne', hη_pos.ne', hN0.ne'])).trans
          ((div_eq_mul_one_div _ _).le.trans
            (mul_le_mul_of_nonneg_left (inv_N_mul_eta_le hw hql0 hql1 hN) hκ))
        have hsub_nn := sub_nonneg.2 (condSurvivalH_mono_left hα1
          (haL_mono.monotone (Fin.castSucc_le_succ i)) hai1_w hql0 hql1.le
          (haL_mono.monotone (Fin.succ_le_castSucc_iff.2 hij)) haj_lt_w.le)
        rw [show aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.succ) 1 w ql * pL j -
            aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.castSucc) 1 w ql * pL j =
            (aL j.castSucc * (condSurvivalH α (aL j.castSucc) (aL i.succ) 1 w ql -
              condSurvivalH α (aL j.castSucc) (aL i.castSucc) 1 w ql)) * pL j by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith [div_nonneg hw.le hsqrt_pos.le, mul_le_mul haj_lt_w.le hmv2 hsub_nn hw.le])
          (hp0 j)
    rw [show (1 / aL i.castSucc) * TU - (1 / aL i.succ) * TL = (1 / aL i.castSucc) * (TU - TL) +
        ((aL i.succ - aL i.castSucc) / (aL i.castSucc * aL i.succ)) * TL by
      field_simp [hai_pos.ne', (hai_pos.trans (haL_mono Fin.castSucc_lt_succ)).ne']; ring]
    have hterm1 : (1 / aL i.castSucc) * (TU - TL) ≤ (w / rLower α w ql +
        (w * gammaAlphaInv α ql / rLower α w ql) * max 1 (2 / (1 - rLower α w ql / w))) /
        Real.sqrt N :=
      (mul_le_mul (one_div_le_one_div_of_le hrl_pos hai_ge) hdiff_TU (sub_nonneg.2 hTU_ge)
        (one_div_nonneg.2 hrl_pos.le)).trans_eq (by ring)
    have hterm2 : ((aL i.succ - aL i.castSucc) / (aL i.castSucc * aL i.succ)) * TL ≤
        (w / rLower α w ql) ^ 2 / Real.sqrt N :=
      (mul_le_mul (div_le_div₀ (div_nonneg hw.le hsqrt_pos.le) (hstep_le i)
        (mul_pos hrl_pos hrl_pos) (mul_le_mul hai_ge hai1_ge hrl_pos.le hai_pos.le))
        hTL_w hTL_nn (by positivity)).trans_eq (by ring)
    exact ((add_le_add hterm1 hterm2).trans (le_add_of_nonneg_left (by positivity :
      0 ≤ 4 / Real.sqrt N))).trans_eq (by ring)

private lemma lpUpperRight_sub_lpLowerRight_le {α w ql qh : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    (hwu : (w : WithTop ℝ) < rUpper α w qh) {N : ℕ} (hN : 1 < N) {p : Fin (2 * N + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) (k : Fin N) :
    (1 / (approxGrid α w ql qh N ⟨N + 1 + k.1, by omega⟩ *
        condSurvivalH α (approxGrid α w ql qh N ⟨N + 1 + k.1, by omega⟩) 0 1 w qh)) *
        ∑ j : Fin (2 * N + 1),
          (if j.1 < N + 1 + k.1 then
            approxGrid α w ql qh N j.succ *
              condSurvivalH α (approxGrid α w ql qh N j.succ) 0 1 w qh * p j
           else 0) -
      lpLowerRightRhs α w qh (approxGrid α w ql qh N) p k ≤ (2 / qh) / Real.sqrt N := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  have hql1 : ql < 1 := hqlh.trans_lt hqh1
  let a := approxGrid α w ql qh N
  change (1 / (a ⟨N + 1 + k.1, by omega⟩ *
      condSurvivalH α (a ⟨N + 1 + k.1, by omega⟩) 0 1 w qh)) * _ -
    lpLowerRightRhs α w qh a p k ≤ _
  have ha_mono := approxGrid_strictMono (α := α) (w := w) (ql := ql) (qh := qh) hw hql0 hql1 hN
  have ha0 : 0 < a 0 := by dsimp [a]; rw [approxGrid_zero]; exact rLower_pos hα1 hw hql0 hql1.le
  have haw : a ⟨N + 1, by omega⟩ = w := approxGrid_mid α w ql qh (by omega)
  have ha_last_up : (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh := by
    dsimp [a]; rw [approxGrid_last α w ql qh (by omega)]; exact approxGridTop_le_rUpper hwu N
  let mk : Fin (2 * N + 2) := ⟨N + 1 + k.1, by omega⟩
  let ik : Fin (2 * N + 2) := ⟨N + 1 + k.1 + 1, by omega⟩
  let H : ℝ → ℝ := fun t ↦ t * condSurvivalH α t 0 1 w qh
  have hH_mono : MonotoneOn H (Set.Icc 0 (a ik)) :=
    monotoneOn_mul_condSurvivalH_zero_one hα0 hα1 hw hqh0 hqh1
      ((WithTop.coe_le_coe.2 (ha_mono.monotone (Fin.le_last _))).trans ha_last_up)
  have hw_mk : w ≤ a mk := by
    rw [← haw]; exact ha_mono.monotone (Fin.mk_le_mk.2 (Nat.le_add_right _ _))
  have hmk_ik : a mk ≤ a ik := ha_mono.monotone (Fin.mk_le_mk.2 (Nat.le_succ _))
  have hH_w : H w = w * qh := by dsimp [H]; rw [condSurvivalH_right hw zero_lt_one hqh0]
  have hH_mk_ge : w * qh ≤ H (a mk) :=
    hH_w ▸ hH_mono ⟨hw.le, hw_mk.trans hmk_ik⟩ ⟨(hw.trans_le hw_mk).le, hmk_ik⟩ hw_mk
  have hH_mk_le : H (a mk) ≤ H (a ik) :=
    hH_mono ⟨(hw.trans_le hw_mk).le, hmk_ik⟩ ⟨(hw.trans_le (hw_mk.trans hmk_ik)).le, le_rfl⟩ hmk_ik
  have hH_wq_pos : 0 < w * qh := mul_pos hw hqh0
  have hH_mk_pos : 0 < H (a mk) := hH_wq_pos.trans_le hH_mk_ge
  have hH_ik_pos : 0 < H (a ik) := hH_mk_pos.trans_le hH_mk_le
  let SU := ∑ j : Fin (2 * N + 1), if j.1 < N + 1 + k.1 then H (a j.succ) * p j else 0
  let SL := ∑ j : Fin (2 * N + 1), if j.1 ≤ N + 1 + k.1 then H (a j.castSucc) * p j else 0
  have hSL_le : SL ≤ H (a ik) := (Finset.sum_le_sum fun j _ ↦ by
    split_ifs with hj
    · have haj_le : a j.castSucc ≤ a ik := ha_mono.monotone (Fin.mk_le_mk.2 (by omega))
      have haj_nn : 0 ≤ a j.castSucc := ha0.le.trans (ha_mono.monotone (Fin.zero_le _))
      exact mul_le_mul_of_nonneg_right (hH_mono ⟨haj_nn, haj_le⟩
        ⟨(hw.trans_le (hw_mk.trans hmk_ik)).le, le_rfl⟩ haj_le) (hp0 j)
    · exact mul_nonneg hH_ik_pos.le (hp0 j)).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right hH_ik_pos.le hp1))
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hSU_diff : SU - SL ≤ w / Real.sqrt N := by
    dsimp [SU, SL]; rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_of_le_one_right (div_nonneg hw.le hsqrt_pos.le) hp1))
    have haj_nn : 0 ≤ a j.castSucc := ha0.le.trans (ha_mono.monotone (Fin.zero_le _))
    split_ifs with h1 h2 h2 <;> try omega
    · have hsub := (mul_condSurvivalH_zero_one_sub_le hα0 hα1 hw hqh0 hqh1 haj_nn
        (ha_mono.monotone (Fin.castSucc_le_succ j))).trans
        (approxGrid_step_le (qh := qh) hα1 hw hql0 hql1 hN j)
      rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hsub (hp0 j)
    · have hnn := mul_nonneg (mul_nonneg haj_nn
        (condSurvivalH_nonneg (v := a j.castSucc) hα1 hw zero_lt_one hqh1.le)) (hp0 j)
      have hnn2 := mul_nonneg (div_nonneg hw.le hsqrt_pos.le) (hp0 j)
      linarith
    · rw [sub_self]; exact mul_nonneg (div_nonneg hw.le hsqrt_pos.le) (hp0 j)
  have hH_ik_diff : H (a ik) - H (a mk) ≤ w / Real.sqrt N :=
    (mul_condSurvivalH_zero_one_sub_le hα0 hα1 hw hqh0 hqh1
      (ha0.le.trans (ha_mono.monotone (Fin.zero_le _))) hmk_ik).trans
      (approxGrid_step_le (qh := qh) hα1 hw hql0 hql1 hN ⟨N + 1 + k.1, by omega⟩)
  rw [lpLowerRightRhs_def]
  change (1 / H (a mk)) * SU - (1 / H (a ik)) * SL ≤ (2 / qh) / Real.sqrt N
  rw [show (1 / H (a mk)) * SU - (1 / H (a ik)) * SL =
      (1 / H (a mk)) * (SU - SL) + (SL / H (a ik)) * ((H (a ik) - H (a mk)) / H (a mk)) by
    field_simp [hH_mk_pos.ne', hH_ik_pos.ne']; ring]
  have hterm1 : (1 / H (a mk)) * (SU - SL) ≤ (1 / qh) / Real.sqrt N := by
    rcases le_or_gt (SU - SL) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (one_div_nonneg.2 hH_mk_pos.le) hneg).trans (by positivity)
    · exact (mul_le_mul (one_div_le_one_div_of_le hH_wq_pos hH_mk_ge) hSU_diff hpos.le
        (one_div_nonneg.2 hH_wq_pos.le)).trans_eq (by field_simp [hw.ne', hqh0.ne', hsqrt_pos.ne'])
  have hterm2 : (SL / H (a ik)) * ((H (a ik) - H (a mk)) / H (a mk)) ≤ (1 / qh) / Real.sqrt N :=
    (mul_le_mul ((div_le_one hH_ik_pos).2 hSL_le)
      (((div_le_div_of_nonneg_right hH_ik_diff hH_mk_pos.le).trans
        (div_le_div_of_nonneg_left (div_nonneg hw.le hsqrt_pos.le) hH_wq_pos hH_mk_ge)).trans_eq
        (by field_simp [hw.ne', hqh0.ne', hsqrt_pos.ne']))
      (div_nonneg (sub_nonneg.2 hH_mk_le) hH_mk_pos.le) zero_le_one).trans_eq (one_mul _)
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

private lemma approxGrid_left_eq (α w ql qh : ℝ) {N : ℕ} (m : Fin (N + 2)) :
    approxGrid α w ql qh N ⟨m.1, by omega⟩ = approxGrid α w ql ql N ⟨m.1, by omega⟩ := by
  dsimp [approxGrid]
  rcases (by have := m.isLt; omega : m.1 ≤ N ∨ m.1 = N + 1) with hm | hm <;> simp [hm]

private lemma approxGrid_last_eq_sqrt_of_lt_rUpper {α w ql qh : ℝ} {N : ℕ} (hN : 0 < N)
    (hba : (approxGrid α w ql qh N (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh) :
    approxGrid α w ql qh N (Fin.last (2 * N + 1)) = Real.sqrt N * w := by
  rw [approxGrid_last α w ql qh hN] at hba ⊢
  dsimp [approxGridTop] at hba ⊢
  split_ifs at hba ⊢
  · cases hru : rUpper α w qh with
    | top => rfl
    | coe r =>
      rw [hru, WithTop.coe_lt_coe, min_lt_iff] at hba
      dsimp only
      exact min_eq_left (hba.elim le_of_lt fun h ↦ absurd h (lt_irrefl _))
  · rfl

private lemma lpLowerRightRhs_sub_lpLowerTailRhs_le {α w ql qh : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1) {N : ℕ} (hN : 1 < N)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    (hba_lt : (approxGrid α w ql qh N (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh) :
    lpLowerRightRhs α w qh (approxGrid α w ql qh N) p ⟨N - 1, by omega⟩ -
        lpLowerTailRhs α w qh (approxGrid α w ql qh N) p ≤
      (if α = 0 then 1 / (qh⁻¹ - 1) else 1 / (α * gammaAlphaInv α qh)) / Real.sqrt N := by
  let a := approxGrid α w ql qh N
  let b := a (Fin.last (2 * N + 1))
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  have hql1 : ql < 1 := hqlh.trans_lt hqh1
  have ha_mono := approxGrid_strictMono (α := α) (w := w) (ql := ql) (qh := qh) hw hql0 hql1 hN
  have ha0 : 0 < a 0 := by dsimp [a]; rw [approxGrid_zero]; exact rLower_pos hα1 hw hql0 hql1.le
  have hb_eq : b = Real.sqrt N * w := approxGrid_last_eq_sqrt_of_lt_rUpper (by omega) hba_lt
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hb0 : 0 < b := by rw [hb_eq]; positivity
  let Hb : ℝ := b * condSurvivalH α b 0 1 w qh
  let M : ℝ := rUpperRevBound α w qh
  have hHb_pos : 0 < Hb := mul_pos hb0 (condSurvivalH_pos hα1 hw zero_lt_one hqh0 hqh1.le)
  have hHb_le_M : Hb ≤ M :=
    mul_condSurvivalH_zero_one_le_rUpperRevBound hα0 hα1 hw hqh0 hqh1 hb0.le hba_lt.le
  have hM_pos : 0 < M := hHb_pos.trans_le hHb_le_M
  let S : ℝ :=
    ∑ j : Fin (2 * N + 1), a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j
  have hR_eq : lpLowerRightRhs α w qh a p ⟨N - 1, by omega⟩ = (1 / Hb) * S := by
    rw [lpLowerRightRhs_last_eq (by omega) α w qh a p]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_lt_succ j.isLt) h)
  have hmono := monotoneOn_mul_condSurvivalH_zero_one hα0 hα1 hw hqh0 hqh1 hba_lt.le
  have hS_le : S ≤ Hb := (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (hmono ⟨ha0.le.trans (ha_mono.monotone (Fin.zero_le _)), ha_mono.monotone (Fin.le_last _)⟩
      ⟨hb0.le, le_rfl⟩ (ha_mono.monotone (Fin.le_last _))) (hp0 j)).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_of_le_one_right hHb_pos.le hp1))
  have hdiff_le : lpLowerRightRhs α w qh a p ⟨N - 1, by omega⟩ - lpLowerTailRhs α w qh a p ≤
      1 - Hb / M := by
    rw [hR_eq, lpLowerTailRhs_def]; change (1 / Hb) * S - (1 / M) * S ≤ 1 - Hb / M
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_left hS_le
      (sub_nonneg.2 (one_div_le_one_div_of_le hHb_pos hHb_le_M))).trans_eq
      (by field_simp [hHb_pos.ne', hM_pos.ne'])
  refine hdiff_le.trans ?_
  by_cases hα : α = 0
  · subst hα
    have hd : 0 < qh⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hqh0).2 hqh1)
    have hM_eq : M = w / (qh⁻¹ - 1) := by dsimp [M]; rw [rUpperRevBound_def]; simp
    have hHb_eq : Hb = b / (1 + (qh⁻¹ - 1) * (b / w)) := by
      dsimp [Hb]
      rw [condSurvivalH_zero_one_eq hqh0 hb0.le, gammaAlphaInv_zero_alpha,
        gammaAlpha_zero_alpha (by linarith [mul_nonneg hd.le (div_nonneg hb0.le hw.le)]),
        ← div_eq_mul_inv]
    have h1_sub : 1 - Hb / M = 1 / (1 + (qh⁻¹ - 1) * Real.sqrt N) := by
      rw [hHb_eq, hM_eq, hb_eq, mul_div_cancel_right₀ _ hw.ne']
      have hden : 0 < 1 + (qh⁻¹ - 1) * Real.sqrt N := add_pos zero_lt_one (mul_pos hd hsqrt_pos)
      field_simp [hw.ne', hd.ne', hden.ne']; ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h1_sub]
    exact (one_div_le_one_div_of_le (mul_pos hd hsqrt_pos) (by linarith)).trans_eq
      (by field_simp [hd.ne', hsqrt_pos.ne'])
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hinv_pos : 0 < gammaAlphaInv α qh := gammaAlphaInv_pos hqh0 hqh1
    have hba_lt' : (b : WithTop ℝ) < rUpper α w qh := hba_lt
    rw [hb_eq, rUpper_of_pos hα_pos, WithTop.coe_lt_coe,
      lt_div_iff₀ (mul_pos hα_pos hinv_pos)] at hba_lt'
    have hsqrt_lt : Real.sqrt N < 1 / (α * gammaAlphaInv α qh) := by
      rw [lt_div_iff₀ (mul_pos hα_pos hinv_pos)]
      exact lt_of_mul_lt_mul_right
        (by linarith : Real.sqrt N * (α * gammaAlphaInv α qh) * w < 1 * w) hw.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact (sub_le_self 1 (div_nonneg hHb_pos.le hM_pos.le)).trans
      ((one_le_div hsqrt_pos).2 hsqrt_lt.le)

/-- Constructive $O(1/\sqrt{N})$ convergence guarantee for the tail-repaired lower-bound LP
`lpLowerValTail` under interval uncertainty (`thm:LB_LP_robust` (ii)). -/
theorem exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 < N →
      ∃ a : Fin (2 * N + 2) → ℝ,
        StrictMono a ∧ a 0 = rLower α w ql ∧ a ⟨N + 1, by omega⟩ = w ∧
        ((w : WithTop ℝ) < rUpper α w qh →
          (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh) ∧
        ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
          Real.sqrt N * w ≤ a (Fin.last (2 * N + 1))) ∧
        maximinRatio mechSet (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
          lpLowerValTail α w ql qh a + C / Real.sqrt N := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  have hql1 : ql < 1 := hqlh.trans_lt hqh1
  let CL : ℝ := 4 + w / rLower α w ql +
    (w * gammaAlphaInv α ql / rLower α w ql) * max 1 (2 / (1 - rLower α w ql / w)) +
    (w / rLower α w ql) ^ 2
  let Ctail : ℝ := if α = 0 then 1 / (qh⁻¹ - 1) else 1 / (α * gammaAlphaInv α qh)
  let C : ℝ := max CL (2 / qh + Ctail)
  have hCL_pos : 0 < CL := by
    have := rLower_pos hα1 hw hql0 hql1.le
    have := gammaAlphaInv_nonneg hα1 hql0 hql1.le
    have : 0 < 1 - rLower α w ql / w := sub_pos.2 ((div_lt_one hw).2 (rLower_lt_w hw hql0 hql1))
    positivity
  have hCtail_nn : 0 ≤ Ctail := by
    dsimp [Ctail]; split_ifs with hα
    · have : 0 < qh⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hqh0).2 hqh1)
      positivity
    · have : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
      have := gammaAlphaInv_pos (α := α) hqh0 hqh1
      positivity
  refine ⟨C, lt_of_lt_of_le hCL_pos (le_max_left _ _), fun N hN ↦ ?_⟩
  let a := approxGrid α w ql qh N
  have ha_mono : StrictMono a := approxGrid_strictMono hw hql0 hql1 hN
  have ha0 : a 0 = rLower α w ql := approxGrid_zero α w ql qh N
  have haw : a ⟨N + 1, by omega⟩ = w := approxGrid_mid α w ql qh (by omega)
  have ha_up : (w : WithTop ℝ) < rUpper α w qh →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh := fun hwu ↦ by
    dsimp [a]; rw [approxGrid_last α w ql qh (by omega)]; exact approxGridTop_le_rUpper hwu N
  have ha_lo : (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
      Real.sqrt N * w ≤ a (Fin.last (2 * N + 1)) := fun hba ↦
    (approxGrid_last_eq_sqrt_of_lt_rUpper (by omega) hba).symm.le
  refine ⟨a, ha_mono, ha0, haw, ha_up, ha_lo, ?_⟩
  have hne_mech : mechSet.Nonempty := ⟨Measure.dirac 0, dirac_mem_mechSet le_rfl⟩
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hbdd : BddAbove {c : ℝ | ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      (∀ i : Fin (N + 1),
        c ≤ lpLowerLeftRhs α w ql
          (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
          (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
      (∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k) ∧
      ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
        c ≤ lpLowerTailRhs α w qh a p)} :=
    (lpLowerVal_bddAbove hw ha_mono haw).mono
      (by rintro c ⟨p, hp0, hp1, hL, hR, _⟩; exact ⟨p, hp0, hp1, hL, hR⟩)
  let aL : Fin (N + 2) → ℝ := fun m ↦ a ⟨m.1, by omega⟩
  have haL_mono : StrictMono aL := fun x y hxy ↦ ha_mono (Fin.mk_lt_mk.2 hxy)
  have harlL : rLower α w ql ≤ aL 0 := ha0.symm.le
  have haLw : aL (Fin.last (N + 1)) = w := by simpa [aL, Fin.last] using haw
  rw [maximinRatio_def]
  refine csSup_le (hne_mech.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  let c := worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) - C / Real.sqrt N
  have hleft_ge : ∀ {pL : Fin (N + 1) → ℝ}, (∀ j, 0 ≤ pL j) → (∑ j, pL j ≤ 1) →
      (∀ i : Fin (N + 1), worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
        lpUpperLeftRhs α w ql aL pL i) →
      ∀ i : Fin (N + 1), c ≤ lpLowerLeftRhs α w ql aL pL i := fun hpL0 hpL1 hL i ↦ by
    have hdiff := lpUpperLeftRhs_sub_lpLowerLeftRhs_le hα1 hw hql0 hql1 hN hpL0 hpL1 i
    rw [← show aL = fun m : Fin (N + 2) ↦ approxGrid α w ql ql N ⟨m.1, by omega⟩ from
      funext (approxGrid_left_eq α w ql qh)] at hdiff
    linarith [hL i, div_le_div_of_nonneg_right (le_max_left CL (2 / qh + Ctail)) hsqrt_pos.le]
  by_cases hwu : (w : WithTop ℝ) < rUpper α w qh
  · obtain ⟨p, hp0, hp1, hL, hR⟩ := exists_weights_worstCaseRatio_le_lpUpperBounds hα0 hα1 hw hql0
      hqlh hqh1 ha_mono ha0.symm.le haw (ha_up hwu) hΨ
    have hc_mem : c ≤ lpLowerValTail α w ql qh a := by
      rw [lpLowerValTail_def]
      refine le_csSup hbdd ⟨p, hp0, hp1,
        hleft_ge (fun j ↦ hp0 _) (sum_prefix_le_sum hp0 hp1) hL, fun k ↦ ?_, fun hba_lt ↦ ?_⟩
      · have hright_diff := lpUpperRight_sub_lpLowerRight_le hα0 hα1 hw hql0 hqlh hqh1 hwu hN
          hp0 hp1 k
        have hC_ge : 2 / qh ≤ C := (le_add_of_nonneg_right hCtail_nn).trans (le_max_right _ _)
        linarith [hR k, div_le_div_of_nonneg_right hC_ge hsqrt_pos.le]
      · let k0 : Fin N := ⟨N - 1, by omega⟩
        have hright_diff := lpUpperRight_sub_lpLowerRight_le hα0 hα1 hw hql0 hqlh hqh1 hwu hN
          hp0 hp1 k0
        have htail_diff := lpLowerRightRhs_sub_lpLowerTailRhs_le hα0 hα1 hw hql0 hqlh hqh1 hN
          hp0 hp1 hba_lt
        have hC_ge : 2 / qh + Ctail ≤ C := le_max_right _ _
        linarith [hR k0, div_le_div_of_nonneg_right hC_ge hsqrt_pos.le,
          show (2 / qh + Ctail) / Real.sqrt N =
            (2 / qh) / Real.sqrt N + Ctail / Real.sqrt N by ring]
    linarith
  · obtain ⟨pL, hpL0, hpL1, hL⟩ := exists_weights_worstCaseRatio_le_lpUpperLeftRhs hα0 hα1 hw hql0
      hqlh hqh1 haL_mono harlL haLw hΨ
    let p : Fin (2 * N + 1) → ℝ := fun j ↦ if hj : j.1 < N + 1 then pL ⟨j.1, hj⟩ else 0
    have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by dsimp [p]; split_ifs <;> [exact hpL0 _; exact le_rfl]
    have hp_prefix : (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) = pL := by
      ext j; dsimp [p]; exact dite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
    have hp1 : ∑ j : Fin (2 * N + 1), p j ≤ 1 := by
      have hsub : ∑ j : Fin (2 * N + 1), p j = ∑ j : Fin (N + 1), pL j := by
        rw [← hp_prefix, sum_prefix_eq_sum_filter]
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp [p]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hj
      exact hsub.le.trans hpL1
    have hru_le : rUpper α w qh ≤ (w : WithTop ℝ) := not_lt.1 hwu
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 fun h0 ↦ by
      rw [← h0, rUpper_zero] at hru_le; exact (WithTop.coe_lt_top w).not_ge hru_le
    have hw_div_le : w / gammaAlphaInv α qh ≤ α * w := by
      have hinv_qh := gammaAlphaInv_pos (α := α) hqh0 hqh1
      rw [rUpper_of_pos hα_pos, WithTop.coe_le_coe, div_le_iff₀ (mul_pos hα_pos hinv_qh)] at hru_le
      rw [div_le_iff₀ hinv_qh]; nlinarith
    have hanti := antitoneOn_mul_condSurvivalH hα0 hα1 hw zero_lt_one hqh0 hqh1 hw.le
      (by simpa using hw_div_le)
    have hwa : w < a (Fin.last (2 * N + 1)) := by
      rw [← haw]; exact ha_mono (Fin.mk_lt_mk.2 (by omega))
    have hc_mem : c ≤ lpLowerValTail α w ql qh a := by
      rw [lpLowerValTail_def]
      refine le_csSup hbdd ⟨p, hp0, hp1, fun i ↦ ?_, fun k ↦ ?_,
        fun hba ↦ absurd ((WithTop.coe_lt_coe.2 hwa).trans hba) hwu⟩
      · rw [hp_prefix]; exact hleft_ge hpL0 hpL1 hL i
      · refine (hleft_ge hpL0 hpL1 hL (Fin.last N)).trans ?_
        rw [lpLowerLeftRhs_last_eq α w ql haLw pL, lpLowerRightRhs_def]
        let i1 : Fin (2 * N + 2) := ⟨N + 1 + k.1 + 1, by omega⟩
        have hw_lt_i1 : w < a i1 := by rw [← haw]; exact ha_mono (Fin.mk_lt_mk.2 (by omega))
        have hi1_pos : 0 < a i1 * condSurvivalH α (a i1) 0 1 w qh :=
          mul_pos (hw.trans hw_lt_i1) (condSurvivalH_pos hα1 hw zero_lt_one hqh0 hqh1.le)
        have hH_le_wq : a i1 * condSurvivalH α (a i1) 0 1 w qh ≤ w * qh := by
          have h1 := hanti le_rfl hw_lt_i1.le hw_lt_i1.le
          dsimp only at h1; rwa [condSurvivalH_right hw zero_lt_one hqh0] at h1
        have haL_nn : ∀ j : Fin (N + 1), 0 ≤ aL j.castSucc := fun j ↦
          (rLower_pos hα1 hw hql0 hql1.le).le.trans
            (harlL.trans (haL_mono.monotone (Fin.zero_le _)))
        let f : Fin (2 * N + 1) → ℝ :=
          fun j ↦ a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j
        have hsumR_ge : qh * ∑ j : Fin (N + 1), aL j.castSucc * pL j ≤
            ∑ j : Fin (2 * N + 1), (if j.1 ≤ N + 1 + k.1 then f j else 0) := by
          calc qh * ∑ j : Fin (N + 1), aL j.castSucc * pL j
              ≤ ∑ j : Fin (N + 1), f ⟨j.1, by omega⟩ := by
                rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
                have hsurv_ge := qh_le_condSurvivalH hα1 hw hqh0 hqh1.le (haL_nn j)
                  (by rw [← haLw]; exact haL_mono.monotone (Fin.le_last _))
                calc qh * (aL j.castSucc * pL j) = aL j.castSucc * qh * pL j := by ring
                  _ ≤ f ⟨j.1, by omega⟩ := by
                    dsimp [f]; rw [congrFun hp_prefix j]
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsurv_ge (haL_nn j))
                      (hpL0 j)
            _ ≤ ∑ j : Fin (2 * N + 1), (if j.1 ≤ N + 1 + k.1 then f j else 0) := by
                rw [sum_prefix_eq_sum_filter, ← Finset.sum_filter]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
                  fun j _ _ ↦ mul_nonneg (mul_nonneg (((rLower_pos hα1 hw hql0 hql1.le).le.trans_eq
                    ha0.symm).trans (ha_mono.monotone (Fin.zero_le _)))
                    (condSurvivalH_nonneg hα1 hw zero_lt_one hqh1.le)) (hp0 j)
        rw [show (1 / w) * ∑ j : Fin (N + 1), aL j.castSucc * pL j =
            (1 / (w * qh)) * (qh * ∑ j : Fin (N + 1), aL j.castSucc * pL j) by
          field_simp [hw.ne', hqh0.ne']]
        exact mul_le_mul (one_div_le_one_div_of_le hi1_pos hH_le_wq) hsumR_ge
          (mul_nonneg hqh0.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (haL_nn j) (hpL0 j)))
          (one_div_nonneg.2 hi1_pos.le)
    linarith

/-- Singleton-$q$ specialization of `exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt`
(`thm:LB_LP` (ii)). -/
theorem exists_grid_maximinRatio_singleton_le_lpLowerValTail_add_div_sqrt {α w q : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 < N →
      ∃ a : Fin (2 * N + 2) → ℝ,
        StrictMono a ∧ a 0 = rLower α w q ∧ a ⟨N + 1, by omega⟩ = w ∧
        ((w : WithTop ℝ) < rUpper α w q →
          (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w q) ∧
        ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w q →
          Real.sqrt N * w ≤ a (Fin.last (2 * N + 1))) ∧
        maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤
          lpLowerValTail α w q q a + C / Real.sqrt N := by
  simpa [Set.Icc_self] using
    exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt hα0 hα1 hw hq0 le_rfl hq1

/-- Matching $O(1/\sqrt{N})$ upper bound for the truncation-penalized `lpLowerVal` objective
(`thm:LB_LP_robust` (ii)). -/
theorem exists_grid_maximinRatio_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt {α w ql qh : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 < N →
      ∃ a : Fin (2 * N + 2) → ℝ,
        StrictMono a ∧ a 0 = rLower α w ql ∧ a ⟨N + 1, by omega⟩ = w ∧
        ((w : WithTop ℝ) < rUpper α w qh →
          (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh) ∧
        ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
          Real.sqrt N * w ≤ a (Fin.last (2 * N + 1))) ∧
        maximinRatio mechSet (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
          (lpLowerVal α w ql qh a -
            (if (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh then
              1 / (qh * (1 + (qh⁻¹ - 1) * (a (Fin.last (2 * N + 1)) / w))) else 0)) +
            C / Real.sqrt N := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  obtain ⟨C, hC, hgrid⟩ := exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt
    hα0 hα1 hw hql0 hqlh hqh1
  refine ⟨C + 1 / (1 - qh), by have : 0 < 1 - qh := sub_pos.2 hqh1; positivity, fun N hN ↦ ?_⟩
  obtain ⟨a, ha_mono, ha0, haw, ha_up, ha_lo, hmax⟩ := hgrid N hN
  refine ⟨a, ha_mono, ha0, haw, ha_up, ha_lo, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have htail := lpLowerValTail_le_lpLowerVal (α := α) (ql := ql) (qh := qh) hw ha_mono haw
  have hpen : (if (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh then
      1 / (qh * (1 + (qh⁻¹ - 1) * (a (Fin.last (2 * N + 1)) / w))) else 0) ≤
      (1 / (1 - qh)) / Real.sqrt N := by
    split_ifs with hba
    · have h1m : 0 < 1 - qh := sub_pos.2 hqh1
      have hinv_pos : 0 < qh⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hqh0).2 hqh1)
      have hbw : Real.sqrt N ≤ a (Fin.last (2 * N + 1)) / w := (le_div_iff₀ hw).2 (ha_lo hba)
      have hden : qh * ((qh⁻¹ - 1) * Real.sqrt N) ≤
          qh * (1 + (qh⁻¹ - 1) * (a (Fin.last (2 * N + 1)) / w)) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left hbw hinv_pos.le)) hqh0.le
      exact (one_div_le_one_div_of_le (mul_pos hqh0 (mul_pos hinv_pos hsqrt_pos)) hden).trans_eq
        (by field_simp [hqh0.ne', h1m.ne', hsqrt_pos.ne'])
    · have : 0 < 1 - qh := sub_pos.2 hqh1; positivity
  linarith [show (C + 1 / (1 - qh)) / Real.sqrt N = C / Real.sqrt N + (1 / (1 - qh)) / Real.sqrt N
    by ring]

/-- Singleton-$q$ specialization of
`exists_grid_maximinRatio_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt` (`thm:LB_LP` (ii)). -/
theorem exists_grid_maximinRatio_singleton_le_lpLowerVal_sub_trunc_add_div_sqrt {α w q : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 < N →
      ∃ a : Fin (2 * N + 2) → ℝ,
        StrictMono a ∧ a 0 = rLower α w q ∧ a ⟨N + 1, by omega⟩ = w ∧
        ((w : WithTop ℝ) < rUpper α w q →
          (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w q) ∧
        ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w q →
          Real.sqrt N * w ≤ a (Fin.last (2 * N + 1))) ∧
        maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤
          (lpLowerVal α w q q a -
            (if (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w q then
              1 / (q * (1 + (q⁻¹ - 1) * (a (Fin.last (2 * N + 1)) / w))) else 0)) +
            C / Real.sqrt N := by
  simpa [Set.Icc_self] using
    exists_grid_maximinRatio_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt hα0 hα1 hw hq0 le_rfl hq1

end Papers.arxiv_2103_05611
