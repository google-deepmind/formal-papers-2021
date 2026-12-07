module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad T. Shahab, Daniel E. Miller, "Model
   Reference Adaptive Control with Linear-like Closed-loop Behavior", arXiv:2109.10611 (v2),
   https://arxiv.org/abs/2109.10611. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10611.CausalRollout
public import Papers.arxiv_2109_10611.ExogConvolution
import Papers.arxiv_2109_10611.BetterModel
import Papers.arxiv_2109_10611.CrudeModel
import Papers.arxiv_2109_10611.EstimatorControl
import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.GoodRunBound
import Papers.arxiv_2109_10611.GoodRunHelpers
import Papers.arxiv_2109_10611.Perturbation
import Papers.arxiv_2109_10611.Setup
import Papers.arxiv_2109_10611.SpectralBounds

/-!
# Section IV: Interval Gluing, Causal Truncation, Exponential Bound, and Remark 3

This module completes the gluing of $S_{\mathrm{good}}$ and $S_{\mathrm{bad}}$ intervals from
Section IV of Shahab and Miller (`arXiv:2109.10611v2`), removes the causal pre-initial assumption
on $y^*$ via trajectory rollout truncation, and establishes the exponential decay plus
exogenous convolution bound Eq. (34) and Remark 3 ($\boldsymbol{\ell}_\infty$
bounded-gain inequality).

## Main declarations

- `Papers.arxiv_2109_10611.closedLoopRollout_traj_eq_of_eq_le`: causal agreement between a
  closed-loop trajectory `(y, u, θHat)` and a truncated rollout on $(-\infty, T]$ without assuming
  $y^*(s) = 0$ for $s < t_0 + d$.
- `Papers.arxiv_2109_10611.pretruncation_exp_conv_bound`: global pre-truncation bound on
  $\|\phi(t)\|$ across all $t \ge t_0$ obtained by gluing the last bad point
  $k_{\mathrm{bad}} \le t$ (via Eq. (38) and `crude_regressorVec_short_bound`) with the
  trailing good run $[k_{\mathrm{bad}} + 1, t + 1)$ (`exists_goodRun_threshold_and_bound`).
- `Papers.arxiv_2109_10611.theorem1_exp_conv_bound`: exponential decay plus exogenous
  convolution bound Eq. (34) for all $t \ge t_0$.
- `Papers.arxiv_2109_10611.linfty_bound_of_exp_conv` and
  `Papers.arxiv_2109_10611.remark3_linfty_bound`: Remark 3 $\boldsymbol{\ell}_\infty$ gain
  bound $\|\phi(t)\| \le \frac{c}{1 - \lambda}(\lambda^{t-t_0}\|x_0\| + \|w\|_\infty +
  \|r\|_\infty)$.

## Source correspondence

- Section IV, Proof of Theorem 1 (Eq. (34), lines 1400–1422, 1590–1643, 1838–1846):
  `Papers.arxiv_2109_10611.closedLoopRollout_traj_eq_of_eq_le`,
  `Papers.arxiv_2109_10611.pretruncation_exp_conv_bound`,
  `Papers.arxiv_2109_10611.theorem1_exp_conv_bound`.
- Remark 3 (lines 1434–1454): `Papers.arxiv_2109_10611.linfty_bound_of_exp_conv`,
  `Papers.arxiv_2109_10611.remark3_linfty_bound`.

## Formalization notes

- `theorem1_exp_conv_bound` and `remark3_linfty_bound` make explicit the paper's implicit
  order bounds ($1 \le n$, $1 \le d$, $1 \le n'$, $n' \le n$, where $n' \le n$ is stated in
  Section II) and causal zero pre-initial reference input ($r(s) = 0$ for $s < t_0$), while
  establishing a uniform constant $c > 0$ across all valid deadzone thresholds
  $\delta \in (0, \infty]$ without requiring $y^*(s) = 0$ for $s < t_0 + d$.
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

/-! ### Part 1: Trajectory-Only Causal Truncation Agreement -/

/-- Causal agreement between `(y, u, θHat)` and `closedLoopRollout` on $(-\infty, T]$ when
`(r', w')` agrees with `(r, w)` on $(-\infty, T]$, without requiring $y^*(s) = 0$ for
$s < t_0 + d$. -/
theorem closedLoopRollout_traj_eq_of_eq_le {n m d n' : ℕ} (hd : 1 ≤ d)
    (θ : PlantParams n m) (ref : RefModelParams n' d)
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    {t₀ T : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w r' w' : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat)
    (hT : t₀ ≤ T) (hr_eq : ∀ s ≤ T, r' s = r s) (hw_eq : ∀ s ≤ T, w' s = w s) :
    let ro := closedLoopRollout hd θ ref S δ t₀ θ₀ y u r' w'
    SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ ro.1 (closedLoopYStar ref r' t₀) ro.2.1 r' w' ro.2.2 ∧
      (∀ s ≤ T, ro.1 s = y s) ∧
      (∀ s ≤ T, ro.2.1 s = u s) ∧
      (∀ s ∈ Finset.Icc t₀ T, ro.2.2 s = θHat s) ∧
      initConditionVec n m d ro.1 ro.2.1 t₀ = initConditionVec n m d y u t₀ := by
  have hcl0 :
      SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y (closedLoopYStar ref r t₀) u r w θHat :=
    ⟨hcl.plant, fun _ hs ↦ satisfiesRefModel_closedLoopYStar ref r t₀ hs,
      hcl.estimator, hcl.control⟩
  have hro := closedLoopRollout_eq_of_eq_le hd θ ref S δ hcl0
    (fun _ hs ↦ closedLoopYStar_of_lt ref r hs) hT hr_eq hw_eq
  exact ⟨hro.1, hro.2.1, hro.2.2.1, hro.2.2.2.1, hro.2.2.2.2.2⟩

/-! ### Part 2: Pre-Truncation Gluing Across $S_{\mathrm{good}}$ and $S_{\mathrm{bad}}$ -/

/-- Global pre-truncation exponential and exogenous-convolution bound on $\|\phi(t)\|$ across all
$t \ge t_0$, obtained by gluing the last bad point $k_{\mathrm{bad}} \le t$ (Eq. (38) and
`crude_regressorVec_short_bound`) with the trailing good run $[k_{\mathrm{bad}} + 1, t + 1)$
(`exists_goodRun_threshold_and_bound`). -/
theorem pretruncation_exp_conv_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ C_pre : ℝ, 1 ≤ C_pre ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        (∀ s < t₀, r s = 0) →
        (∀ s < t₀ + d, yStar s = 0) →
        ∀ t : ℤ, t₀ ≤ t →
          ‖regressorVec n m d y u t‖ ≤
            C_pre * lam ^ (t - t₀).toNat * ‖x₀‖ +
              C_pre * exogConvSum r w t₀ (t + d + max 3 (d + 1)) lam := by
  classical
  have hS_ne : S.Nonempty := by
    obtain ⟨θ_ex, hθ_ex⟩ := hSab.2.1
    exact ⟨predictorParam θ_ex ref,
      (isAdmissiblePredictorSet_iff hd _ S).mp hS |>.2.2.1 ⟨θ_ex, hθ_ex, rfl⟩⟩
  have hlam0_ge := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1.1
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam0_ge hlam.1
  have hlam_le1 : lam ≤ 1 := hlam.2.le
  obtain ⟨v, C_good, hv0, hv1, hCgood1, hgood⟩ :=
    exists_goodRun_threshold_and_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  obtain ⟨C_env, hCenv1, hexog⟩ :=
    exists_uniform_exog_conv_bounds hn hd hn' hSab ref hrefL hlam
  obtain ⟨c₁, hc1, hcrude⟩ := exists_crudeModel_norm_bound hd hSab ref hS
  let D : ℕ := max 3 (d + 1)
  let C_short : ℝ := (c₁ / lam) ^ (2 * d + 3) *
    (1 + 2 * (2 * d + 3 : ℝ) * C_env * (1 / lam) ^ (3 * d + 2 + D))
  let C_bad : ℝ := (1 / Real.sqrt v) * C_env
  let C_pre : ℝ :=
    max C_good (max (C_bad * (1 / lam) ^ D)
      (C_good * (C_short * C_bad * (1 / lam) ^ D + C_short) + C_good))
  have hCgood_le : C_good ≤ C_pre := le_max_left _ _
  have hCpre_ge1 : 1 ≤ C_pre := hCgood1.trans hCgood_le
  have hCshort_nn : 0 ≤ C_short := by positivity
  have hCbad_nn : 0 ≤ C_bad := by positivity
  have hCenv_pos : 0 < C_env := lt_of_lt_of_le zero_lt_one hCenv1
  refine ⟨C_pre, hCpre_ge1, ?_⟩
  intro t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl hr0 hyStar0 t ht
  rcases (isAdmissiblePredictorSet_iff hd (predictorParamSet S_ab ref) S).mp hS with
    ⟨hS_comp, hS_conv, _, hS_β0⟩
  have hθHat_mem : ∀ s : ℤ, t₀ ≤ s → θHat s ∈ S := fun s hs ↦
    thetaHat_mem_of_satisfiesEstimator hS_ne hS_comp.isClosed hS_conv hθ₀ hcl.estimator hs
  have hconv_nn : 0 ≤ exogConvSum r w t₀ (t + d + D) lam := exogConvSum_nonneg _ _ _ _ hlam_pos.le
  have hinit_nn : 0 ≤ C_pre * lam ^ (t - t₀).toNat * ‖x₀‖ := by positivity
  let badSet : Finset ℤ :=
    (Finset.Icc t₀ t).filter (fun j ↦ ¬isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j)
  by_cases hbad_empty : badSet = ∅
  · have hgood_all : ∀ j ∈ Finset.Ico t₀ (t + 1),
        isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j := by
      intro j hj
      have hj_ico := Finset.mem_Ico.mp hj
      have hj_icc : j ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨hj_ico.1, by omega⟩
      by_contra hnot
      have hj_bad : j ∈ badSet := Finset.mem_filter.mpr ⟨hj_icc, hnot⟩
      rw [hbad_empty] at hj_bad
      exact Finset.notMem_empty j hj_bad
    have hrun := hgood t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl
      hr0 hyStar0 t₀ (t + 1) le_rfl (by omega) hgood_all t (Finset.mem_Icc.mpr ⟨ht, by omega⟩)
    have hφ0 : ‖regressorVec n m d y u t₀‖ ≤ ‖x₀‖ := by
      have h0 := norm_regressorVec_le_norm_initConditionVec (n := n) (m := m) (d := d) y u t₀
        (k := 0) hd
      simpa [hx₀] using h0
    have hterm1 : C_good * lam ^ (t - t₀).toNat * ‖regressorVec n m d y u t₀‖ ≤
        C_pre * lam ^ (t - t₀).toNat * ‖x₀‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCgood_le (pow_nonneg hlam_pos.le _)) hφ0
        (norm_nonneg _) (by positivity)
    have hterm2 : C_good * exogConvSum r w t₀ (t + d + D) lam ≤
        C_pre * exogConvSum r w t₀ (t + d + D) lam :=
      mul_le_mul_of_nonneg_right hCgood_le hconv_nn
    exact hrun.trans (add_le_add hterm1 hterm2)
  · have hbad_ne : badSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
    let k_bad : ℤ := badSet.max' hbad_ne
    have hk_mem : k_bad ∈ badSet := Finset.max'_mem badSet hbad_ne
    have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
    have hk_notgood : ¬isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v k_bad :=
      (Finset.mem_filter.mp hk_mem).2
    have hk_ge : t₀ ≤ k_bad := hk_icc.1
    have hk_le : k_bad ≤ t := hk_icc.2
    obtain ⟨_, hwy_c, hfw_c, _⟩ := hexog θ hθ r w yStar t₀ hr0 hyStar0 hcl.refModel
    have hφ_kbad : ‖regressorVec n m d y u k_bad‖ ≤
        C_bad * exogConvSum r w t₀ (k_bad + d) lam := by
      have h1 := norm_regressorVec_le_of_not_isGoodPoint ref θ y u w hv0 k_bad hk_notgood
      have h2 := hfw_c k_bad (by omega)
      calc
        ‖regressorVec n m d y u k_bad‖
          ≤ (1 / Real.sqrt v) * |filteredDisturbance θ ref w k_bad| := h1
        _ ≤ (1 / Real.sqrt v) * (C_env * exogConvSum r w t₀ (k_bad + d) lam) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C_bad * exogConvSum r w t₀ (k_bad + d) lam := by dsimp [C_bad]; ring
    by_cases hk_eq : k_bad = t
    · have hmono : exogConvSum r w t₀ (t + d) lam ≤
          (1 / lam) ^ D * exogConvSum r w t₀ (t + d + D) lam := by
        have h1 := exogConvSum_mono_right r w t₀ (t₁ := t + d) (t₂ := t + d + D) (by omega)
          hlam_pos
        have hexp : (t + (d : ℤ) + (D : ℤ) - (t + (d : ℤ))).toNat = D := by omega
        rwa [hexp] at h1
      have hC_le : C_bad * (1 / lam) ^ D ≤ C_pre :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hφ_t : ‖regressorVec n m d y u t‖ ≤ C_pre * exogConvSum r w t₀ (t + d + D) lam := by
        calc
          ‖regressorVec n m d y u t‖
            ≤ C_bad * exogConvSum r w t₀ (t + d) lam := by simpa [hk_eq] using hφ_kbad
          _ ≤ C_bad * ((1 / lam) ^ D * exogConvSum r w t₀ (t + d + D) lam) :=
              mul_le_mul_of_nonneg_left hmono hCbad_nn
          _ = (C_bad * (1 / lam) ^ D) * exogConvSum r w t₀ (t + d + D) lam := by ring
          _ ≤ C_pre * exogConvSum r w t₀ (t + d + D) lam :=
              mul_le_mul_of_nonneg_right hC_le hconv_nn
      linarith
    · have hk_lt : k_bad < t := lt_of_le_of_ne hk_le hk_eq
      have hcb_all := hcrude t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl
      have hφ_step : ∀ s ≥ t₀,
          ‖regressorVec n m d y u (s + 1)‖ ≤
            c₁ * ‖regressorVec n m d y u s‖ +
              c₁ * (|weightedOutput ref yStar (s + d + 1)| + |w (s + 1)|) := by
        intro s hs
        have hcb := hcb_all s hs
        exact crude_regressorVec_step hd θ ref c₁
          (hS_β0 (θHat (s + 1)) (hθHat_mem (s + 1) (by omega)))
          (hcl.plant (s + 1) (by omega))
          (hcl.refModel (s + d + 1) (by omega))
          (hcl.control (s + 1) (by omega))
          hcb.1 hcb.2.2.1 hcb.2.2.2.1
      have hshort := crude_regressorVec_short_bound ref hc1 hlam_pos hlam_le1 hCenv1
        hwy_c hφ_step k_bad 1 hk_ge (by omega)
      change ‖regressorVec n m d y u (k_bad + 1)‖ ≤
          C_short * lam ^ 1 * ‖regressorVec n m d y u k_bad‖ +
            C_short * exogConvSum r w t₀ (k_bad + 1 + d + D) lam at hshort
      rw [pow_one] at hshort
      have hmono_1 : exogConvSum r w t₀ (k_bad + d) lam ≤
          (1 / lam) ^ (1 + D) * exogConvSum r w t₀ (k_bad + 1 + d + D) lam := by
        have h1 := exogConvSum_mono_right r w t₀ (t₁ := k_bad + d)
          (t₂ := k_bad + 1 + d + D) (by omega) hlam_pos
        have hexp : (k_bad + 1 + (d : ℤ) + (D : ℤ) - (k_bad + (d : ℤ))).toNat = 1 + D := by omega
        rwa [hexp] at h1
      have hcancel_lam : lam * (1 / lam) ^ (1 + D) = (1 / lam) ^ D := by
        rw [one_div, pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
      have hφ_next : ‖regressorVec n m d y u (k_bad + 1)‖ ≤
          (C_short * C_bad * (1 / lam) ^ D + C_short) *
            exogConvSum r w t₀ (k_bad + 1 + d + D) lam := by
        have hconv_next_nn : 0 ≤ exogConvSum r w t₀ (k_bad + 1 + d + D) lam :=
          exogConvSum_nonneg _ _ _ _ hlam_pos.le
        calc
          ‖regressorVec n m d y u (k_bad + 1)‖
            ≤ C_short * lam * ‖regressorVec n m d y u k_bad‖ +
                C_short * exogConvSum r w t₀ (k_bad + 1 + d + D) lam := hshort
          _ ≤ C_short * lam * (C_bad * exogConvSum r w t₀ (k_bad + d) lam) +
                C_short * exogConvSum r w t₀ (k_bad + 1 + d + D) lam := by
              refine add_le_add (mul_le_mul_of_nonneg_left hφ_kbad (by positivity)) le_rfl
          _ ≤ C_short * lam * (C_bad * ((1 / lam) ^ (1 + D) *
                exogConvSum r w t₀ (k_bad + 1 + d + D) lam)) +
                C_short * exogConvSum r w t₀ (k_bad + 1 + d + D) lam := by
              refine add_le_add (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmono_1 hCbad_nn) (by positivity)) le_rfl
          _ = (C_short * C_bad * (lam * (1 / lam) ^ (1 + D)) + C_short) *
                exogConvSum r w t₀ (k_bad + 1 + d + D) lam := by ring
          _ = (C_short * C_bad * (1 / lam) ^ D + C_short) *
                exogConvSum r w t₀ (k_bad + 1 + d + D) lam := by rw [hcancel_lam]
      have hgood_tail : ∀ j ∈ Finset.Ico (k_bad + 1) (t + 1),
          isGoodPoint (n := n) (m := m) (d := d) ref θ y u w v j := by
        intro j hj
        have hj_ico := Finset.mem_Ico.mp hj
        have hj_icc : j ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        by_contra hnot
        have hj_bad : j ∈ badSet := Finset.mem_filter.mpr ⟨hj_icc, hnot⟩
        have hle_max := Finset.le_max' badSet j hj_bad
        change j ≤ k_bad at hle_max
        omega
      have hrun_tail := hgood t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl
        hr0 hyStar0 (k_bad + 1) (t + 1) (by omega) (by omega) hgood_tail t
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      let K_tail : ℕ := (t - (k_bad + 1)).toNat
      have hmono_tail : exogConvSum r w t₀ (k_bad + 1 + d + D) lam ≤
          (1 / lam) ^ K_tail * exogConvSum r w t₀ (t + d + D) lam := by
        have h1 := exogConvSum_mono_right r w t₀ (t₁ := k_bad + 1 + d + D)
          (t₂ := t + d + D) (by omega) hlam_pos
        have hexp : (t + (d : ℤ) + (D : ℤ) - (k_bad + 1 + (d : ℤ) + (D : ℤ))).toNat = K_tail := by
          dsimp [K_tail]
          omega
        rwa [hexp] at h1
      have hcancel_tail : lam ^ K_tail * (1 / lam) ^ K_tail = 1 := by
        rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero K_tail hlam_pos.ne')]
      have hC_tail_le : C_good * (C_short * C_bad * (1 / lam) ^ D + C_short) + C_good ≤ C_pre :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hφ_t : ‖regressorVec n m d y u t‖ ≤ C_pre * exogConvSum r w t₀ (t + d + D) lam := by
        calc
          ‖regressorVec n m d y u t‖
            ≤ C_good * lam ^ K_tail * ‖regressorVec n m d y u (k_bad + 1)‖ +
                C_good * exogConvSum r w t₀ (t + d + D) lam := hrun_tail
          _ ≤ C_good * lam ^ K_tail * ((C_short * C_bad * (1 / lam) ^ D + C_short) *
                exogConvSum r w t₀ (k_bad + 1 + d + D) lam) +
                C_good * exogConvSum r w t₀ (t + d + D) lam := by
              refine add_le_add (mul_le_mul_of_nonneg_left hφ_next (by positivity)) le_rfl
          _ ≤ C_good * lam ^ K_tail * ((C_short * C_bad * (1 / lam) ^ D + C_short) *
                ((1 / lam) ^ K_tail * exogConvSum r w t₀ (t + d + D) lam)) +
                C_good * exogConvSum r w t₀ (t + d + D) lam := by
              refine add_le_add (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmono_tail (by positivity)) (by positivity)) le_rfl
          _ = (C_good * (C_short * C_bad * (1 / lam) ^ D + C_short) *
                (lam ^ K_tail * (1 / lam) ^ K_tail) + C_good) *
                exogConvSum r w t₀ (t + d + D) lam := by ring
          _ = (C_good * (C_short * C_bad * (1 / lam) ^ D + C_short) + C_good) *
                exogConvSum r w t₀ (t + d + D) lam := by rw [hcancel_tail, mul_one]
          _ ≤ C_pre * exogConvSum r w t₀ (t + d + D) lam :=
              mul_le_mul_of_nonneg_right hC_tail_le hconv_nn
      linarith

/-! ### Part 3: Theorem 1 Exponential Convolution Bound and Remark 3 -/

private lemma exogConvSum_trunc_le (r w : ℤ → ℝ) (t₀ t : ℤ) (d D : ℕ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    exogConvSum (fun s ↦ if s ≤ t then r s else 0) (fun s ↦ if s ≤ t then w s else 0)
        t₀ (t + d + D) lam ≤
      exogConvSum r w t₀ t lam := by
  let r' : ℤ → ℝ := fun s ↦ if s ≤ t then r s else 0
  let w' : ℤ → ℝ := fun s ↦ if s ≤ t then w s else 0
  change ∑ j ∈ Finset.Icc t₀ (t + d + D), lam ^ (t + d + D - j).toNat * (|r' j| + |w' j|) ≤
    ∑ j ∈ Finset.Icc t₀ t, lam ^ (t - j).toNat * (|r j| + |w j|)
  have hsub : Finset.Icc t₀ t ⊆ Finset.Icc t₀ (t + d + D) := Finset.Icc_subset_Icc_right (by omega)
  have htrunc :
      ∑ j ∈ Finset.Icc t₀ (t + d + D), lam ^ (t + d + D - j).toNat * (|r' j| + |w' j|) =
        ∑ j ∈ Finset.Icc t₀ t, lam ^ (t + d + D - j).toNat * (|r j| + |w j|) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ t := (Finset.mem_Icc.mp hj).2
      simp [r', w', hj_le]
    · intro j hj hnot
      have hj_icc := Finset.mem_Icc.mp hj
      have hj_gt : ¬(j ≤ t) := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hj_icc.1, hle⟩)
      simp [r', w', hj_gt]
  rw [htrunc]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  have hpow : lam ^ (t + d + D - j).toNat ≤ lam ^ (t - j).toNat :=
    pow_le_pow_of_le_one hlam0 hlam1 (by omega)
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- **Theorem 1, Part 1**: for every $\lambda \in (\underline{\lambda}, 1)$,
there exists $c > 0$ (uniform over $\delta \in (0, \infty]$, $t_0 \in \mathbb{Z}$,
$\theta \in \mathcal{S}_{ab}$, $\theta_0 \in \mathcal{S}$, $r, w \in \boldsymbol{\ell}_\infty$,
and $x_0$) such that along every closed-loop trajectory with causal reference input ($r(s) = 0$
for $s < t_0$),
$$\|\phi(t)\| \le c \lambda^{t - t_0} \|x_0\| +
\sum_{j = t_0}^{t} c \lambda^{t - j} (|r(j)| + |w(j)|), \qquad t \ge t_0.$$ -/
theorem theorem1_exp_conv_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        (∀ s < t₀, r s = 0) →
        ∀ t : ℤ, t₀ ≤ t →
          ‖regressorVec n m d y u t‖ ≤
            c * lam ^ (t - t₀).toNat * ‖x₀‖ +
              ∑ j ∈ Finset.Icc t₀ t, c * lam ^ (t - j).toNat * (|r j| + |w j|) := by
  have hlam0_ge := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1.1
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam0_ge hlam.1
  obtain ⟨C_pre, hCpre1, hpre⟩ :=
    pretruncation_exp_conv_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  have hCpre_pos : 0 < C_pre := lt_of_lt_of_le zero_lt_one hCpre1
  refine ⟨C_pre, hCpre_pos, ?_⟩
  intro t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr_bdd hw_bdd hδ hx₀ hcl hr0 t ht
  let r' : ℤ → ℝ := fun s ↦ if s ≤ t then r s else 0
  let w' : ℤ → ℝ := fun s ↦ if s ≤ t then w s else 0
  have hr'_bdd : IsBoundedSeq r' :=
    isBoundedSeq_of_forall_le (linftyNorm r) fun s ↦ by
      dsimp [r']
      split_ifs
      · exact abs_le_linftyNorm hr_bdd s
      · simpa using linftyNorm_nonneg r
  have hw'_bdd : IsBoundedSeq w' :=
    isBoundedSeq_of_forall_le (linftyNorm w) fun s ↦ by
      dsimp [w']
      split_ifs
      · exact abs_le_linftyNorm hw_bdd s
      · simpa using linftyNorm_nonneg w
  have hr'0 : ∀ s < t₀, r' s = 0 := fun s hs ↦ by
    dsimp [r']
    split_ifs
    · exact hr0 s hs
    · rfl
  have hr_eq : ∀ s ≤ t, r' s = r s := fun s hs ↦ by simp [r', hs]
  have hw_eq : ∀ s ≤ t, w' s = w s := fun s hs ↦ by simp [w', hs]
  obtain ⟨hcl_ro, hy_ro, hu_ro, _, hinit_ro⟩ :=
    closedLoopRollout_traj_eq_of_eq_le hd θ ref S δ hcl ht hr_eq hw_eq
  set ro := closedLoopRollout hd θ ref S δ t₀ θ₀ y u r' w'
  set yStar' := closedLoopYStar ref r' t₀
  have hyStar'0 : ∀ s < t₀ + d, yStar' s = 0 := fun s hs ↦ closedLoopYStar_of_lt ref r' hs
  have hφ_eq : regressorVec n m d ro.1 ro.2.1 t = regressorVec n m d y u t := by
    ext idx
    simp only [regressorVec_apply]
    split_ifs
    · exact hy_ro _ (by omega)
    · exact hu_ro _ (by omega)
  have hbound := hpre t₀ x₀ θ₀ θ r' w' δ ro.1 yStar' ro.2.1 ro.2.2 hθ₀ hθ hr'_bdd hw'_bdd
    hδ (hinit_ro.trans hx₀) hcl_ro hr'0 hyStar'0 t ht
  rw [hφ_eq] at hbound
  have hconv_le := exogConvSum_trunc_le r w t₀ t d (max 3 (d + 1)) hlam_pos.le hlam.2.le
  have hsum_eq :
      C_pre * exogConvSum r w t₀ t lam =
        ∑ j ∈ Finset.Icc t₀ t, C_pre * lam ^ (t - j).toNat * (|r j| + |w j|) := by
    change C_pre * ∑ j ∈ Finset.Icc t₀ t, lam ^ (t - j).toNat * (|r j| + |w j|) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    ‖regressorVec n m d y u t‖
      ≤ C_pre * lam ^ (t - t₀).toNat * ‖x₀‖ +
          C_pre * exogConvSum r' w' t₀ (t + d + max 3 (d + 1)) lam := hbound
    _ ≤ C_pre * lam ^ (t - t₀).toNat * ‖x₀‖ + C_pre * exogConvSum r w t₀ t lam :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hconv_le hCpre_pos.le)
    _ = C_pre * lam ^ (t - t₀).toNat * ‖x₀‖ +
          ∑ j ∈ Finset.Icc t₀ t, C_pre * lam ^ (t - j).toNat * (|r j| + |w j|) := by
        rw [hsum_eq]

private lemma sum_Icc_pow_le_inv_one_sub {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {t₀ t : ℤ} (ht : t₀ ≤ t) :
    ∑ j ∈ Finset.Icc t₀ t, lam ^ (t - j).toNat ≤ 1 / (1 - lam) := by
  let N : ℕ := (t - t₀).toNat + 1
  have hinj : Set.InjOn (fun j : ℤ ↦ (t - j).toNat) (Finset.Icc t₀ t : Set ℤ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_Icc.mp hj₁
    have h2 := Finset.mem_Icc.mp hj₂
    dsimp only at heq
    omega
  have hsub : (Finset.Icc t₀ t).image (fun j : ℤ ↦ (t - j).toNat) ⊆ Finset.range N := by
    rw [Finset.image_subset_iff]
    intro j hj
    have hj_icc := Finset.mem_Icc.mp hj
    rw [Finset.mem_range]
    dsimp [N]
    omega
  have himg : ∑ k ∈ (Finset.Icc t₀ t).image (fun j : ℤ ↦ (t - j).toNat), lam ^ k =
      ∑ j ∈ Finset.Icc t₀ t, lam ^ (t - j).toNat :=
    Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq
  have hgeom : ∑ k ∈ Finset.range N, lam ^ k ≤ 1 / (1 - lam) := by
    rw [geom_sum_eq hlam1.ne N]
    have hpos : 0 < 1 - lam := sub_pos.mpr hlam1
    have hrew : (lam ^ N - 1) / (lam - 1) = (1 - lam ^ N) / (1 - lam) := by
      have h1 : 1 - lam ≠ 0 := hpos.ne'
      have h2 : lam - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlam0 N]) hpos.le
  rw [← himg]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hlam0 _).trans hgeom

/-- **Remark 3 transfer lemma**: any sequence satisfying the exponential convolution bound of
Eq. (34) satisfies the $\boldsymbol{\ell}_\infty$ bounded-gain inequality
$\|\phi(t)\| \le \frac{c}{1-\lambda}(\lambda^{t-t_0}\|x_0\| + \|w\|_\infty + \|r\|_\infty)$. -/
theorem linfty_bound_of_exp_conv {c lam : ℝ} (hc : 0 ≤ c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {r w : ℤ → ℝ} (hr_bdd : IsBoundedSeq r) (hw_bdd : IsBoundedSeq w) {t₀ t : ℤ}
    {x₀_norm val : ℝ} (ht : t₀ ≤ t)
    (hbound : val ≤ c * lam ^ (t - t₀).toNat * x₀_norm +
      ∑ j ∈ Finset.Icc t₀ t, c * lam ^ (t - j).toNat * (|r j| + |w j|))
    (hx₀_nn : 0 ≤ x₀_norm) :
    val ≤ (c / (1 - lam)) * (lam ^ (t - t₀).toNat * x₀_norm + linftyNorm w + linftyNorm r) := by
  have h1sub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1sub_le1 : 1 - lam ≤ 1 := by linarith
  have h1_le_inv : 1 ≤ 1 / (1 - lam) := one_le_one_div h1sub_pos h1sub_le1
  have hfirst : c * lam ^ (t - t₀).toNat * x₀_norm ≤
      (c / (1 - lam)) * (lam ^ (t - t₀).toNat * x₀_norm) := by
    have hcle : c ≤ c / (1 - lam) := le_div_self hc h1sub_pos h1sub_le1
    calc
      c * lam ^ (t - t₀).toNat * x₀_norm = c * (lam ^ (t - t₀).toNat * x₀_norm) := by ring
      _ ≤ (c / (1 - lam)) * (lam ^ (t - t₀).toNat * x₀_norm) :=
          mul_le_mul_of_nonneg_right hcle (mul_nonneg (pow_nonneg hlam0 _) hx₀_nn)
  have hsum : ∑ j ∈ Finset.Icc t₀ t, c * lam ^ (t - j).toNat * (|r j| + |w j|) ≤
      (c / (1 - lam)) * (linftyNorm w + linftyNorm r) := by
    have hpw :
        ∑ j ∈ Finset.Icc t₀ t, c * lam ^ (t - j).toNat * (|r j| + |w j|) ≤
        ∑ j ∈ Finset.Icc t₀ t,
          (c * (linftyNorm w + linftyNorm r)) * lam ^ (t - j).toNat := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hrw : |r j| + |w j| ≤ linftyNorm w + linftyNorm r := by
        linarith [abs_le_linftyNorm hr_bdd j, abs_le_linftyNorm hw_bdd j]
      calc
        c * lam ^ (t - j).toNat * (|r j| + |w j|)
          ≤ c * lam ^ (t - j).toNat * (linftyNorm w + linftyNorm r) :=
            mul_le_mul_of_nonneg_left hrw (mul_nonneg hc (pow_nonneg hlam0 _))
        _ = (c * (linftyNorm w + linftyNorm r)) * lam ^ (t - j).toNat := by ring
    have hcoeff_nn : 0 ≤ c * (linftyNorm w + linftyNorm r) :=
      mul_nonneg hc (add_nonneg (linftyNorm_nonneg w) (linftyNorm_nonneg r))
    calc
      ∑ j ∈ Finset.Icc t₀ t, c * lam ^ (t - j).toNat * (|r j| + |w j|)
        ≤ ∑ j ∈ Finset.Icc t₀ t, (c * (linftyNorm w + linftyNorm r)) * lam ^ (t - j).toNat := hpw
      _ = (c * (linftyNorm w + linftyNorm r)) * ∑ j ∈ Finset.Icc t₀ t, lam ^ (t - j).toNat := by
          rw [← Finset.mul_sum]
      _ ≤ (c * (linftyNorm w + linftyNorm r)) * (1 / (1 - lam)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le_inv_one_sub hlam0 hlam1 ht) hcoeff_nn
      _ = (c / (1 - lam)) * (linftyNorm w + linftyNorm r) := by ring
  linarith

/-- **Remark 3 ($\boldsymbol{\ell}_\infty$ Gain Bound)**: for every
$\lambda \in (\underline{\lambda}, 1)$, there exists $c > 0$ such that along every closed-loop
trajectory with causal reference input ($r(s) = 0$ for $s < t_0$),
$$\|\phi(t)\| \le \frac{c}{1 - \lambda}\left(\lambda^{t - t_0} \|x_0\| + \|w\|_\infty +
\|r\|_\infty\right), \qquad t \ge t_0.$$ -/
theorem remark3_linfty_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) (hrefL : HasRootsInOpenUnitDisk (refPolyL ref))
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (spectralRadiusBound S_ab ref) 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        (∀ s < t₀, r s = 0) →
        ∀ t : ℤ, t₀ ≤ t →
          ‖regressorVec n m d y u t‖ ≤
            (c / (1 - lam)) * (lam ^ (t - t₀).toNat * ‖x₀‖ + linftyNorm w + linftyNorm r) := by
  have hlam0_ge := (spectralRadiusBound_mem_Ico hn hd hn' hSab hrefL).1.1
  obtain ⟨c, hc, hbd⟩ := theorem1_exp_conv_bound hn hd hn' hn'n hSab ref hrefL hS hlam
  refine ⟨c, hc, fun t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr hw hδ hx₀ hcl hr0 t ht ↦ ?_⟩
  exact linfty_bound_of_exp_conv hc.le (hlam0_ge.trans hlam.1.le) hlam.2 hr hw ht
    (hbd t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hr hw hδ hx₀ hcl hr0 t ht) (norm_nonneg x₀)

end Papers.arxiv_2109_10611
