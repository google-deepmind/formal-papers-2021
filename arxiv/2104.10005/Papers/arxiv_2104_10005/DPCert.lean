module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic
public import Papers.arxiv_2104_10005.DPTableEval
public import Papers.arxiv_2104_10005.DPCheck1
public import Papers.arxiv_2104_10005.DPCheck2
public import Papers.arxiv_2104_10005.DPCheck3
public import Papers.arxiv_2104_10005.DPCheck4
public import Papers.arxiv_2104_10005.DPBaseRow

import Mathlib.Tactic

/-!
# Certified Dynamic-Programming Table Lower Bounds and Stash Inequalities

This module assembles the certified row-`40` Prawitz base bound and the kernel-checked
post-fixed-point inequalities (`DPCheck1`–`DPCheck4`) into the universal dynamic-programming tail
bound `dpBound_le_cubeProb_gt` (`D α β ≤ Pr[X > β]` whenever `w₀ ≤ α`), together with the eight
pointwise `stash_*` bounds and the three three-class sum bounds `threeClasses_A1`–`threeClasses_A3`
for `arXiv:2104.10005v4` under standard Lean axioms.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 3.4 (DP lower bound `D(α, β)`): `tableRowAntitone`,
    `tableColAntitone`, `dpNat_le_cubeProb_gt`, `dpBound_le_cubeProb_gt`.
  - Section 4.1.4 & Appendix (`DPAssumptions` stash and three-class bounds): `stash_035_035`,
    `stash_03_1`, `stash_03_sqrt051`, `stash_04_1`, `stash_05_05`, `stash_034_142`,
    `stash_043_142`, `stash_051_101`, `threeClasses_A1`, `threeClasses_A2`, `threeClasses_A3`.
-/

public section

namespace Papers.arxiv_2104_10005

open CommunicationComplexity (boolSign)

/-! ### Table Antitonicity and Combined Post-Fixed-Point Step -/

private theorem dpCheck_all (ia k : ℕ) (hia1 : 41 ≤ ia) (hia2 : ia ≤ 199) (hk : k < 445) :
    dpNat ia k ≤ dpNat (ia - 1) k ∧
    (k + 1 < 445 → dpNat ia (k + 1) ≤ dpNat ia k) ∧
    ∃ ia' : ℕ, ∃ km : ℤ, ∃ kp : ℕ,
      40 ≤ ia' ∧ ia' ≤ 200 ∧
      (ia' = 200 ∨ 40000 * ia * ia ≤ ia' * ia' * (40000 - ia * ia)) ∧
      40000 * (k + ia) * (k + ia) ≤ kp * kp * (40000 - ia * ia) ∧
      (if k ≤ ia - 1 then km = -1
       else 0 ≤ km ∧
         40000 * (k - (ia - 1)) * (k - (ia - 1)) ≤
           km.toNat * km.toNat * (40000 - (ia - 1) * (ia - 1)) ∧
         40000 * (k - ia) * (k - ia) ≤ km.toNat * km.toNat * (40000 - ia * ia)) ∧
      2 * dpNat ia k ≤ evalT ia' km + evalT ia' kp := by
  by_cases h80 : ia ≤ 80
  · exact dpCheck_41_80 ia k hia1 h80 hk
  · by_cases h120 : ia ≤ 120
    · exact dpCheck_81_120 ia k (by omega) h120 hk
    · by_cases h160 : ia ≤ 160
      · exact dpCheck_121_160 ia k (by omega) h160 hk
      · exact dpCheck_161_199 ia k (by omega) hia2 hk

/-- Certified row antitonicity of the DP table on `41 ≤ ia ≤ 199` and `k < 445`. -/
theorem tableRowAntitone : TableRowAntitone := fun ia k h1 h2 hk ↦
  (dpCheck_all ia k h1 h2 hk).1

/-- Certified column antitonicity of the DP table on `40 ≤ ia ≤ 199` and `k + 1 < 445`. -/
theorem tableColAntitone : TableColAntitone := fun ia k h1 h2 hk ↦ by
  by_cases h40 : ia = 40
  · subst h40; exact dpNat_40_antitone k
  · exact (dpCheck_all ia k (by omega) h2 (by omega)).2.1 hk

/-! ### Rescaling, Algebraic, and Threshold Helpers -/

private theorem div_sqrt_le_of_nat_sq {xNum q aIdx : ℕ} (ha : aIdx ≤ 199)
    (hsq : 40000 * xNum * xNum ≤ q * q * (40000 - aIdx * aIdx)) :
    ((xNum : ℝ) / 200) / Real.sqrt (1 - ((aIdx : ℝ) / 200) ^ 2) ≤ (q : ℝ) / 200 := by
  have ha_le : (aIdx : ℝ) ≤ 199 := by exact_mod_cast ha
  have ha_sq : aIdx * aIdx ≤ 40000 := by nlinarith
  have hs_pos_in : 0 < 1 - ((aIdx : ℝ) / 200) ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - ((aIdx : ℝ) / 200) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_pos_in
  have hs_sq : s ^ 2 = 1 - ((aIdx : ℝ) / 200) ^ 2 := Real.sq_sqrt hs_pos_in.le
  have hcast : (40000 : ℝ) * (xNum : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (40000 - (aIdx : ℝ) ^ 2) := by
    have h1 : ((40000 * xNum * xNum : ℕ) : ℝ) ≤
        ((q * q * (40000 - aIdx * aIdx) : ℕ) : ℝ) := by exact_mod_cast hsq
    have hl : (40000 : ℝ) * (xNum : ℝ) ^ 2 = ((40000 * xNum * xNum : ℕ) : ℝ) := by
      push_cast; ring
    have hr : (q : ℝ) ^ 2 * (40000 - (aIdx : ℝ) ^ 2) =
        ((q * q * (40000 - aIdx * aIdx) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub ha_sq]; ring
    linarith
  have h4 : (q : ℝ) ^ 2 * (40000 - (aIdx : ℝ) ^ 2) = 40000 * ((q : ℝ) * s) ^ 2 := by
    rw [mul_pow, hs_sq]; ring
  have hsq_le : (xNum : ℝ) ^ 2 ≤ ((q : ℝ) * s) ^ 2 := by linarith
  have hx_le : (xNum : ℝ) ≤ (q : ℝ) * s :=
    (sq_le_sq₀ (Nat.cast_nonneg xNum) (mul_nonneg (Nat.cast_nonneg q) hs_pos.le)).mp hsq_le
  rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 200)]
  linarith

private theorem sum_sq_dropWeights_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    ∑ i : Fin (n - 1), (dropWeights 1 a i) ^ 2 = 1 - a ⟨0, by omega⟩ ^ 2 := by
  rw [sum_sq_dropWeights 1 hn a, ha.sum_sq, Fin.sum_univ_one, takeWeights_apply]
  rfl

private theorem isNormalizedWeights_rescaled_dropWeights_one {n : ℕ}
    {a : Fin n → ℝ} (ha : IsNormalizedWeights a) {σ : ℝ} (hσ : 0 < σ)
    (hσsq : ∑ i : Fin (n - 1), (dropWeights 1 a i) ^ 2 = σ ^ 2) :
    IsNormalizedWeights (fun i : Fin (n - 1) ↦ dropWeights 1 a i / σ) := by
  rw [isNormalizedWeights_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    refine div_le_div_of_nonneg_right ?_ hσ.le
    simpa [dropWeights_apply] using
      ha.antitone (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij 1))
  · intro i
    rw [dropWeights_apply]
    exact div_pos (ha.pos _) hσ
  · have hsum :
        ∑ i : Fin (n - 1), (dropWeights 1 a i / σ) ^ 2 =
          (∑ i : Fin (n - 1), (dropWeights 1 a i) ^ 2) / σ ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ _
    rw [hsum, hσsq, div_self (ne_of_gt (sq_pos_of_pos hσ))]

private theorem cubeProb_gt_rescaled_dropWeights_one {n : ℕ} {a : Fin n → ℝ}
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cubeProb {v : Fin (n - 1) → Bool |
      t / σ < cubeRademacherSum (fun i ↦ dropWeights 1 a i / σ) v} =
      cubeProb {v : Fin (n - 1) → Bool | t < cubeRademacherSum (dropWeights 1 a) v} := by
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, cubeRademacherSum_apply]
  have hdiv : (∑ i : Fin (n - 1), dropWeights 1 a i / σ * boolSign (v i)) =
      (∑ i : Fin (n - 1), dropWeights 1 a i * boolSign (v i)) / σ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiv]
  exact div_lt_div_iff_of_pos_right hσ

private theorem cubeProb_gt_antitone_thresh {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    cubeProb {ω : ι → Bool | t₂ < cubeRademacherSum a ω} ≤
      cubeProb {ω : ι → Bool | t₁ < cubeRademacherSum a ω} := by
  refine cubeProb_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

private theorem half_le_cubeProb_gt_of_neg {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {t : ℝ} (ht : t < 0) :
    (1 / 2 : ℝ) ≤ cubeProb {ω : ι → Bool | t < cubeRademacherSum a ω} := by
  refine le_trans (half_le_cubeProb_nonneg a) (cubeProb_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-! ### Universal DP Lower Bound by Strong Induction on Dimension -/

private theorem dpNat_le_cubeProb_gt_aux :
    ∀ (m : ℕ) (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ ia k : ℕ, 40 ≤ ia → w ⟨0, by omega⟩ ≤ (ia : ℝ) / 200 →
        (dpNat ia k : ℝ) / 65536 ≤
          cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω} := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm w hw ia k h40 hw0
    set w₀ : ℝ := w ⟨0, by omega⟩
    set c : ℕ := Nat.ceil (200 * w₀)
    set j : ℕ := max 40 c
    have hj_def : j = max 40 c := rfl
    have hw0_pos : 0 < w₀ := hw.pos ⟨0, by omega⟩
    have hw0_le_one : w₀ ≤ 1 := hw.le_one ⟨0, by omega⟩
    have hc_le_200 : c ≤ 200 := Nat.ceil_le.mpr (by push_cast; linarith)
    have hc_le_ia : c ≤ ia := Nat.ceil_le.mpr (by linarith)
    have hj_ge_40 : 40 ≤ j := le_max_left _ _
    have hj_le_200 : j ≤ 200 := max_le (by omega) hc_le_200
    have hj_le_ia : j ≤ ia := max_le h40 hc_le_ia
    have hw0_le_j : w₀ ≤ (j : ℝ) / 200 := by
      have h1 : 200 * w₀ ≤ (c : ℝ) := Nat.le_ceil _
      have h2 : (c : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hrow_mono : (dpNat ia k : ℝ) / 65536 ≤ (dpNat j k : ℝ) / 65536 :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (dpNat_antitone_row tableRowAntitone hj_ge_40 hj_le_ia))
        (by positivity)
    refine le_trans hrow_mono ?_
    by_cases hj40 : j = 40
    · rw [hj40]
      have hj40R : (j : ℝ) = 40 := by exact_mod_cast hj40
      have hw0_40 : w ⟨0, hw.one_le_length⟩ ≤ 40 / 200 := by
        change w₀ ≤ (40 : ℝ) / 200
        linarith
      exact dpNat_40_le_cubeProb_gt hw hw0_40 k
    · by_cases hj200 : j = 200
      · rw [hj200]
        have hc200 : c = 200 := by rw [hj_def] at hj200; omega
        have hw0_gt_199 : (199 : ℝ) / 200 < w₀ := by
          have h199 : (199 : ℝ) < 200 * w₀ := by
            by_contra hle
            push Not at hle
            have hle' : 200 * w₀ ≤ ((199 : ℕ) : ℝ) := by simpa using hle
            have hc' : c ≤ 199 := Nat.ceil_le.mpr hle'
            omega
          linarith
        by_cases hk200 : 200 ≤ k
        · have hzero : dpNat 200 k = 0 := dpNat_200_eq_zero hk200
          rw [hzero, Nat.cast_zero, zero_div]
          exact cubeProb_nonneg _
        · have hk199 : k ≤ 199 := by omega
          have hdp200 : dpNat 200 k ≤ 16384 := by
            rw [dpNat_200_eq_199 hk199]
            exact le_trans (dpNat_antitone_col tableColAntitone (Nat.zero_le k)) dpNat_199_0_le
          have hdpR : (dpNat 200 k : ℝ) / 65536 ≤ 1 / 4 := by
            have : (dpNat 200 k : ℝ) ≤ 16384 := by exact_mod_cast hdp200
            linarith
          have hk_lt_w0 : (k : ℝ) / 200 - w₀ < 0 := by
            have hk_le : (k : ℝ) ≤ 199 := by exact_mod_cast hk199
            linarith
          have hneg : (1 / 2 : ℝ) ≤
              cubeProb {v | (k : ℝ) / 200 - w₀ < cubeRademacherSum (dropWeights 1 w) v} :=
            half_le_cubeProb_gt_of_neg _ hk_lt_w0
          have hpos : 0 ≤
              cubeProb {v | (k : ℝ) / 200 + w₀ < cubeRademacherSum (dropWeights 1 w) v} :=
            cubeProb_nonneg _
          have helim := cubeProb_gt_elim_one hm w ((k : ℝ) / 200)
          change _ ≤ cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω}
          have helim' : cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω} =
              (1 / 2 : ℝ) *
                (cubeProb {v | (k : ℝ) / 200 - w₀ < cubeRademacherSum (dropWeights 1 w) v} +
                 cubeProb {v | (k : ℝ) / 200 + w₀ < cubeRademacherSum (dropWeights 1 w) v}) :=
            helim
          linarith
      · have hj_lo : 41 ≤ j := by omega
        have hj_hi : j ≤ 199 := by omega
        by_cases hk445 : 445 ≤ k
        · rw [dpNat_eq_zero_of_ge_445 hk445, Nat.cast_zero, zero_div]
          exact cubeProb_nonneg _
        · have hk_lt : k < 445 := by omega
          have hw0_gt_lo : ((j - 1 : ℕ) : ℝ) / 200 < w₀ := by
            have hlt : ((j - 1 : ℕ) : ℝ) < 200 * w₀ := by
              by_contra hle
              push Not at hle
              have hc' : c ≤ j - 1 := Nat.ceil_le.mpr hle
              rw [hj_def] at hj_lo hc'
              omega
            linarith
          have hw0_lt_one : w₀ < 1 := by
            have hjR : (j : ℝ) ≤ 199 := by exact_mod_cast hj_hi
            linarith
          have hm2 : 2 ≤ m := by
            by_contra hm_lt
            have hm1 : m = 1 := by omega
            subst hm1
            have hsq := hw.sum_sq
            rw [Fin.sum_univ_one] at hsq
            have hw0_eq : w 0 = w₀ := rfl
            rw [hw0_eq] at hsq
            nlinarith
          have hσsq_val : ∑ i : Fin (m - 1), (dropWeights 1 w i) ^ 2 = 1 - w₀ ^ 2 :=
            sum_sq_dropWeights_one hm hw
          have h1w_pos : 0 < 1 - w₀ ^ 2 := by nlinarith
          set σ : ℝ := Real.sqrt (1 - w₀ ^ 2)
          have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1w_pos
          have hσ_sq : σ ^ 2 = 1 - w₀ ^ 2 := Real.sq_sqrt h1w_pos.le
          have hσsq' : ∑ i : Fin (m - 1), (dropWeights 1 w i) ^ 2 = σ ^ 2 := by
            rw [hσsq_val, hσ_sq]
          let w' : Fin (m - 1) → ℝ := fun i ↦ dropWeights 1 w i / σ
          have hw' : IsNormalizedWeights w' :=
            isNormalizedWeights_rescaled_dropWeights_one hw hσ_pos hσsq'
          have hw'0_le : w' ⟨0, by omega⟩ ≤ w₀ / σ := by
            change dropWeights 1 w ⟨0, by omega⟩ / σ ≤ w₀ / σ
            rw [dropWeights_apply]
            refine div_le_div_of_nonneg_right ?_ hσ_pos.le
            exact hw.antitone (Fin.mk_le_mk.mpr (by omega))
          obtain ⟨_, _, ia', km, kp, hia'_40, _, hia'_sq, hkp_sq, hkm_cond, hdp_step⟩ :=
            dpCheck_all j k hj_lo hj_hi hk_lt
          have hia'_bound : w' ⟨0, by omega⟩ ≤ (ia' : ℝ) / 200 := by
            rcases hia'_sq with h200 | hsq
            · rw [h200]; norm_num; exact hw'.le_one ⟨0, by omega⟩
            · have h1 := div_sqrt_le_of_nat_sq hj_hi hsq
              have hjR_lt : (j : ℝ) / 200 < 1 := by
                have : (j : ℝ) ≤ 199 := by exact_mod_cast hj_hi
                linarith
              have h2 : w₀ / σ ≤ ((j : ℝ) / 200) / Real.sqrt (1 - ((j : ℝ) / 200) ^ 2) := by
                have hsj_pos : 0 < Real.sqrt (1 - ((j : ℝ) / 200) ^ 2) :=
                  Real.sqrt_pos.mpr (by nlinarith)
                have hs_le : Real.sqrt (1 - ((j : ℝ) / 200) ^ 2) ≤ σ :=
                  Real.sqrt_le_sqrt (by nlinarith)
                exact le_trans
                  (div_le_div_of_nonneg_right hw0_le_j hσ_pos.le)
                  (div_le_div_of_nonneg_left (by positivity) hsj_pos hs_le)
              exact le_trans hw'0_le (le_trans h2 h1)
          have hplus : (evalT ia' kp : ℝ) / 65536 ≤
              cubeProb {v | (k : ℝ) / 200 + w₀ < cubeRademacherSum (dropWeights 1 w) v} := by
            rw [evalT_natCast]
            have hih := ih (m - 1) (by omega) (by omega) w' hw' ia' kp hia'_40 hia'_bound
            have hkp_real := div_sqrt_le_of_nat_sq hj_hi hkp_sq
            have hthresh : ((k : ℝ) / 200 + w₀) / σ ≤ (kp : ℝ) / 200 := by
              have hsj_pos : 0 < Real.sqrt (1 - ((j : ℝ) / 200) ^ 2) := by
                have : (j : ℝ) ≤ 199 := by exact_mod_cast hj_hi
                exact Real.sqrt_pos.mpr (by nlinarith)
              have hs_le : Real.sqrt (1 - ((j : ℝ) / 200) ^ 2) ≤ σ :=
                Real.sqrt_le_sqrt (by nlinarith)
              have hnum : (k : ℝ) / 200 + w₀ ≤ (((k + j : ℕ) : ℝ) / 200) := by
                push_cast; linarith
              have hdiv1 : ((k : ℝ) / 200 + w₀) / σ ≤
                  (((k + j : ℕ) : ℝ) / 200) / Real.sqrt (1 - ((j : ℝ) / 200) ^ 2) :=
                le_trans (div_le_div_of_nonneg_right hnum hσ_pos.le)
                  (div_le_div_of_nonneg_left (by positivity) hsj_pos hs_le)
              exact le_trans hdiv1 hkp_real
            refine le_trans hih ?_
            rw [← cubeProb_gt_rescaled_dropWeights_one hσ_pos ((k : ℝ) / 200 + w₀)]
            exact cubeProb_gt_antitone_thresh w' hthresh
          have hminus : (evalT ia' km : ℝ) / 65536 ≤
              cubeProb {v | (k : ℝ) / 200 - w₀ < cubeRademacherSum (dropWeights 1 w) v} := by
            by_cases hkj : k ≤ j - 1
            · simp only [hkj, ↓reduceIte] at hkm_cond
              rw [hkm_cond, evalT_of_neg (by omega),
                show ((32768 : ℕ) : ℝ) / 65536 = 1 / 2 by norm_num]
              have hk_lt_w0 : (k : ℝ) / 200 - w₀ < 0 := by
                have hkR : (k : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hkj
                linarith
              exact half_le_cubeProb_gt_of_neg _ hk_lt_w0
            · have hjk : j ≤ k := by omega
              simp only [hkj, ↓reduceIte] at hkm_cond
              rcases hkm_cond with ⟨hkm_nn, hkm_lo_sq, hkm_hi_sq⟩
              rw [evalT_of_nonneg hkm_nn]
              have hih := ih (m - 1) (by omega) (by omega) w' hw' ia' km.toNat hia'_40 hia'_bound
              have hlo_bound := div_sqrt_le_of_nat_sq (by omega : j - 1 ≤ 199) hkm_lo_sq
              have hhi_bound := div_sqrt_le_of_nat_sq hj_hi hkm_hi_sq
              have hcast_lo : (((k - (j - 1) : ℕ) : ℝ) / 200) =
                  (k : ℝ) / 200 - ((j - 1 : ℕ) : ℝ) / 200 := by
                rw [Nat.cast_sub (by omega)]; ring
              have hcast_hi : (((k - j : ℕ) : ℝ) / 200) =
                  (k : ℝ) / 200 - (j : ℝ) / 200 := by
                rw [Nat.cast_sub hjk]; ring
              rw [hcast_lo] at hlo_bound
              rw [hcast_hi] at hhi_bound
              have hconc := sub_div_sqrt_le_of_endpoints
                (a_lo := ((j - 1 : ℕ) : ℝ) / 200) (w := w₀) (a_hi := (j : ℝ) / 200)
                (t := (km.toNat : ℝ) / 200) (x := (k : ℝ) / 200)
                (by positivity) hw0_gt_lo.le hw0_le_j
                (by have hjR : (j : ℝ) ≤ 199 := Nat.cast_le.mpr hj_hi; linarith)
                (by positivity) hlo_bound hhi_bound
              refine le_trans hih ?_
              rw [← cubeProb_gt_rescaled_dropWeights_one hσ_pos ((k : ℝ) / 200 - w₀)]
              exact cubeProb_gt_antitone_thresh w' hconc
          have hstepR : (dpNat j k : ℝ) / 65536 ≤
              (1 / 2 : ℝ) * ((evalT ia' km : ℝ) / 65536 + (evalT ia' kp : ℝ) / 65536) := by
            have hcast : (2 : ℝ) * (dpNat j k : ℝ) ≤ (evalT ia' km : ℝ) + (evalT ia' kp : ℝ) := by
              exact_mod_cast hdp_step
            linarith
          have helim := cubeProb_gt_elim_one hm w ((k : ℝ) / 200)
          have helim' : cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω} =
              (1 / 2 : ℝ) *
                (cubeProb {v | (k : ℝ) / 200 - w₀ < cubeRademacherSum (dropWeights 1 w) v} +
                 cubeProb {v | (k : ℝ) / 200 + w₀ < cubeRademacherSum (dropWeights 1 w) v}) :=
            helim
          linarith

/-- Soundness of the discrete DP certificate table `dpNat ia k` against strict upper tails of
normalized Rademacher sums with `w₀ ≤ ia / 200` and `40 ≤ ia`. -/
theorem dpNat_le_cubeProb_gt {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ) (hw : IsNormalizedWeights w)
    {ia k : ℕ} (h40 : 40 ≤ ia) (hw0 : w ⟨0, by omega⟩ ≤ (ia : ℝ) / 200) :
    (dpNat ia k : ℝ) / 65536 ≤
      cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω} :=
  dpNat_le_cubeProb_gt_aux m hm w hw ia k h40 hw0

/-- Soundness of `dpBound α β` for all normalized Rademacher sums with leading weight at most `α`.
-/
theorem dpBound_le_cubeProb_gt :
    ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        dpBound α β ≤ cubeProb {ω : Fin m → Bool | β < cubeRademacherSum w ω} := by
  intro m hm w hw α β hα
  by_cases hβ : β < 0
  · rw [dpBound_of_neg hβ]
    exact half_le_cubeProb_gt_of_neg w hβ
  · have hβ0 : 0 ≤ β := not_lt.mp hβ
    rw [dpBound_of_nonneg hβ0]
    set ia : ℕ := max 40 (Nat.ceil (200 * α))
    set k : ℕ := Nat.ceil (200 * β)
    have h40 : 40 ≤ ia := le_max_left _ _
    have hw0 : w ⟨0, by omega⟩ ≤ (ia : ℝ) / 200 := by
      have h1 : 200 * α ≤ (Nat.ceil (200 * α) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (200 * α) : ℝ) ≤ (ia : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hk : β ≤ (k : ℝ) / 200 := by
      have h1 : 200 * β ≤ (k : ℝ) := Nat.le_ceil _
      linarith
    exact le_trans (dpNat_le_cubeProb_gt hm w hw h40 hw0) (cubeProb_gt_antitone_thresh w hk)

/-! ### Pointwise Stash Bounds and Three-Class Sum Bounds -/

private theorem dpBound_nonneg (α β : ℝ) : 0 ≤ dpBound α β := by
  by_cases h : β < 0
  · rw [dpBound_of_neg h]; norm_num
  · rw [dpBound_of_nonneg (not_lt.mp h)]; positivity

private theorem dpBound_ge_of_nat {α β lhs : ℝ} {ia k m : ℕ} (h40 : 40 ≤ ia)
    (hα : 200 * α ≤ (ia : ℝ)) (hβ : 200 * β ≤ (k : ℝ))
    (hm : m ≤ dpNat ia k) (hlhs : lhs ≤ (m : ℝ) / 65536) :
    lhs ≤ dpBound α β := by
  have h1 := dpBound_ge_of_ceil tableRowAntitone tableColAntitone h40 hα hβ
  have h2 : (m : ℝ) / 65536 ≤ (dpNat ia k : ℝ) / 65536 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
  linarith

private theorem dpBound_gt_of_nat_le {α β lhs : ℝ} {ia k m : ℕ} (h40 : 40 ≤ ia)
    (hα : 200 * α ≤ (ia : ℝ)) (hβ : 200 * β ≤ (k : ℝ))
    (hm : m ≤ dpNat ia k) (hlhs : lhs < (m : ℝ) / 65536) :
    lhs < dpBound α β :=
  lt_of_lt_of_le hlhs (dpBound_ge_of_nat h40 hα hβ hm le_rfl)

/-- Stash bound `1 / 4 < dpBound 0.35 0.35`. -/
theorem stash_035_035 : (1 / 4 : ℝ) < dpBound (35 / 100) (35 / 100) :=
  dpBound_gt_of_nat_le (ia := 70) (k := 70) (m := 16564)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Stash bound `3 / 32 < dpBound 0.3 1`. -/
theorem stash_03_1 : (3 / 32 : ℝ) < dpBound (3 / 10) 1 :=
  dpBound_gt_of_nat_le (ia := 60) (k := 200) (m := 6433)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Stash bound `3 / 16 < dpBound (0.3 / √0.51) (0.3 / √0.51)`. -/
theorem stash_03_sqrt051 :
    (3 / 16 : ℝ) < dpBound ((3 / 10) / Real.sqrt (51 / 100)) ((3 / 10) / Real.sqrt (51 / 100)) := by
  have hle : 200 * ((3 / 10) / Real.sqrt (51 / 100)) ≤ ((85 : ℕ) : ℝ) := by
    rw [show (200 : ℝ) * ((3 / 10) / Real.sqrt (51 / 100)) = 60 / Real.sqrt (51 / 100) by ring]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    rw [← sq_le_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact dpBound_gt_of_nat_le (ia := 85) (k := 85) (m := 14326)
    (by omega) hle hle (by decide +kernel) (by norm_num)

/-- Stash bound `1 / 12 < dpBound 0.4 1`. -/
theorem stash_04_1 : (1 / 12 : ℝ) < dpBound (4 / 10) 1 :=
  dpBound_gt_of_nat_le (ia := 80) (k := 200) (m := 5875)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Stash bound `1 / 6 < dpBound 0.5 0.5`. -/
theorem stash_05_05 : (1 / 6 : ℝ) < dpBound (1 / 2) (1 / 2) :=
  dpBound_gt_of_nat_le (ia := 100) (k := 100) (m := 12279)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Stash bound `0.04 < dpBound 0.34 1.42`. -/
theorem stash_034_142 : (4 / 100 : ℝ) < dpBound (34 / 100) (142 / 100) :=
  dpBound_gt_of_nat_le (ia := 68) (k := 284) (m := 2622)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Stash bound `0.03 < dpBound 0.43 1.42`. -/
theorem stash_043_142 : (3 / 100 : ℝ) < dpBound (43 / 100) (142 / 100) :=
  dpBound_gt_of_nat_le (ia := 86) (k := 284) (m := 2269)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Stash bound `1 / 16 ≤ dpBound 0.51 1.01`. -/
theorem stash_051_101 : (1 / 16 : ℝ) ≤ dpBound (51 / 100) (101 / 100) :=
  dpBound_ge_of_nat (ia := 102) (k := 202) (m := 4096)
    (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- Three-class sum bound for subfamily `𝒜₁`. -/
theorem threeClasses_A1 :
    (3 / 4 : ℝ) ≤
      dpBound (216 / 1000) (32 / 1000) + dpBound (216 / 1000) (828 / 1000) +
      dpBound (216 / 1000) (828 / 1000) + dpBound (216 / 1000) (858 / 1000) +
      dpBound (216 / 1000) (1634 / 1000) + dpBound (216 / 1000) (1654 / 1000) +
      dpBound (216 / 1000) (1654 / 1000) + dpBound (216 / 1000) (2452 / 1000) := by
  have h1 : (25928 : ℝ) / 65536 ≤ dpBound (216 / 1000) (32 / 1000) :=
    dpBound_ge_of_nat (ia := 44) (k := 7) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h2 : (8766 : ℝ) / 65536 ≤ dpBound (216 / 1000) (828 / 1000) :=
    dpBound_ge_of_nat (ia := 44) (k := 166) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h4 : (8315 : ℝ) / 65536 ≤ dpBound (216 / 1000) (858 / 1000) :=
    dpBound_ge_of_nat (ia := 44) (k := 172) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h5 : (1532 : ℝ) / 65536 ≤ dpBound (216 / 1000) (1634 / 1000) :=
    dpBound_ge_of_nat (ia := 44) (k := 327) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h6 : (1436 : ℝ) / 65536 ≤ dpBound (216 / 1000) (1654 / 1000) :=
    dpBound_ge_of_nat (ia := 44) (k := 331) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h8 := dpBound_nonneg (216 / 1000) (2452 / 1000)
  linarith

private theorem dpBound_41_858 : (7168 : ℝ) / 65536 ≤ dpBound (41 / 100) (858 / 1000) :=
  dpBound_ge_of_nat (ia := 82) (k := 172) (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) le_rfl

private theorem dpBound_41_1634 : (1024 : ℝ) / 65536 ≤ dpBound (41 / 100) (1634 / 1000) :=
  dpBound_ge_of_nat (ia := 82) (k := 327) (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) le_rfl

private theorem dpBound_41_1654 : (1024 : ℝ) / 65536 ≤ dpBound (41 / 100) (1654 / 1000) :=
  dpBound_ge_of_nat (ia := 82) (k := 331) (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) le_rfl

/-- Three-class sum bound for subfamily `𝒜₂`. -/
theorem threeClasses_A2 :
    (3 / 4 : ℝ) ≤
      793 / 2048 + dpBound (41 / 100) (828 / 1000) +
      dpBound (41 / 100) (828 / 1000) + dpBound (41 / 100) (858 / 1000) +
      dpBound (41 / 100) (1634 / 1000) + dpBound (41 / 100) (1654 / 1000) +
      dpBound (41 / 100) (1654 / 1000) + dpBound (41 / 100) (2452 / 1000) := by
  have h2 : (7168 : ℝ) / 65536 ≤ dpBound (41 / 100) (828 / 1000) :=
    dpBound_ge_of_nat (ia := 82) (k := 166) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h4 := dpBound_41_858
  have h5 := dpBound_41_1634
  have h6 := dpBound_41_1654
  have h8 := dpBound_nonneg (41 / 100) (2452 / 1000)
  linarith

/-- Three-class sum bound for subfamily `𝒜₃`. -/
theorem threeClasses_A3 :
    (3 / 4 : ℝ) ≤
      dpBound (41 / 100) (32 / 1000) + 37 / 256 + 37 / 256 +
      dpBound (41 / 100) (858 / 1000) + dpBound (41 / 100) (1634 / 1000) +
      dpBound (41 / 100) (1654 / 1000) + dpBound (41 / 100) (1654 / 1000) +
      dpBound (41 / 100) (2452 / 1000) := by
  have h1 : (22528 : ℝ) / 65536 ≤ dpBound (41 / 100) (32 / 1000) :=
    dpBound_ge_of_nat (ia := 82) (k := 7) (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) le_rfl
  have h4 := dpBound_41_858
  have h5 := dpBound_41_1634
  have h6 := dpBound_41_1654
  have h8 := dpBound_nonneg (41 / 100) (2452 / 1000)
  linarith

end Papers.arxiv_2104_10005
