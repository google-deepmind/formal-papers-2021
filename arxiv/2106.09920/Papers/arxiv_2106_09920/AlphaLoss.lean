module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Richard Nock, Lalitha
   Sankar, "Being Properly Improper", arXiv:2106.09920 (v2), https://arxiv.org/abs/2106.09920.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09920.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Extended Alpha-Loss Properties and Twist-Properness

This module establishes the analytical regularity, pointwise Bayes risk, Bayes tilted estimates,
canonical link derivative, and twist-properness of the extended `α`-loss family on
`α ∈ [-∞, +∞]` (`EReal`) for Sypherd, Nock, and Sankar, *Being Properly Improper*
(`arXiv:2106.09920v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_09920.isWellBehaved_alphaLoss`: standing continuity and finiteness of
  `alphaLoss α` on `[0, 1]` for every `α ≠ 0`.
* `Papers.arxiv_2106_09920.bayesTiltedEstimate_alphaLoss_one`,
  `Papers.arxiv_2106_09920.isStrictlyProper_alphaLoss_one`,
  `Papers.arxiv_2106_09920.bayesRisk_alphaLoss_one`,
  `Papers.arxiv_2106_09920.surrogateLoss_alphaLoss_one`: strict properness, binary-entropy
  Bayes risk, and logistic surrogate loss for log-loss (`α = 1`).
* `Papers.arxiv_2106_09920.isStandardMonotone_alphaLoss_of_pos`,
  `Papers.arxiv_2106_09920.isMonotone_alphaLoss`,
  `Papers.arxiv_2106_09920.isDifferentiableOnOpen_alphaLoss`,
  `Papers.arxiv_2106_09920.alphaLoss_mds`: monotonicity **(M)**, interior differentiability
  **(D)**, and symmetry **(S)** for nonzero finite `α`.
* `Papers.arxiv_2106_09920.bayesTiltedEstimate_alphaLoss_zero`,
  `Papers.arxiv_2106_09920.bayesTiltedEstimate_alphaLoss_top_half`,
  `Papers.arxiv_2106_09920.bayesTiltedEstimate_alphaLoss_bot_half`,
  `Papers.arxiv_2106_09920.bayesTiltedEstimate_alphaLoss_coe`,
  `Papers.arxiv_2106_09920.tendsto_alphaTiltedProb_atTop`,
  `Papers.arxiv_2106_09920.tendsto_alphaTiltedProb_atBot`: complete evaluation of the Bayes
  tilted estimate `t_{ℓ^α}(η_t)` across finite, boundary, and infinite `α`, together with
  `neg_one_notMem_bayesTiltedEstimate_alphaLoss` documenting the `[0, 1]` boundary values at
  `α = ±∞`.
* `Papers.arxiv_2106_09920.bayesRisk_alphaLoss_of_one_lt`,
  `Papers.arxiv_2106_09920.hasDerivAt_bayesRisk_alphaLoss`: closed-form Bayes risk and canonical
  link derivative for `α > 1`.
* `Papers.arxiv_2106_09920.alphaTiltedProb_div_logit`,
  `Papers.arxiv_2106_09920.mem_bayesTiltedEstimate_alphaLoss_div_logit`,
  `Papers.arxiv_2106_09920.isTwistProper_alphaLoss`,
  `Papers.arxiv_2106_09920.one_le_div_logit_of_isBayesBlunting`,
  `Papers.arxiv_2106_09920.one_lt_div_logit_of_isInteriorStrictlyBayesBlunting`: explicit
  untwisting hyperparameter `α* = ι(η_c) / ι(η_t)`, twist-properness of `α`-loss, and the `α* ≥ 1`
  regime under Bayes blunting twists.

## Source correspondence

* Section 3 (`main.tex:304`): `bayesRisk_alphaLoss_one`, `surrogateLoss_alphaLoss_one`.
* Section 4, Definition 7 (`main.tex:437–453`): `isWellBehaved_alphaLoss`,
  `bayesTiltedEstimate_alphaLoss_one`, `isStrictlyProper_alphaLoss_one`.
* Section 4, Lemma 8 and Appendix A.4 (`main.tex:461–469, 1195–1248`):
  * Part (a): `isStandardMonotone_alphaLoss_of_pos`, `isMonotone_alphaLoss`,
    `isDifferentiableOnOpen_alphaLoss`, `isSymmetric_alphaLoss_coe`, `alphaLoss_mds`.
  * Part (b): `bayesTiltedEstimate_alphaLoss_zero`, `bayesTiltedEstimate_alphaLoss_top_half`,
    `bayesTiltedEstimate_alphaLoss_bot_half`, `bayesTiltedEstimate_alphaLoss_coe`,
    `bayesTiltedEstimate_alphaLoss_pos_zero`, `bayesTiltedEstimate_alphaLoss_pos_one`,
    `bayesTiltedEstimate_alphaLoss_neg_zero`, `bayesTiltedEstimate_alphaLoss_neg_one`,
    `bayesTiltedEstimate_alphaLoss_top_of_gt_half`,
    `bayesTiltedEstimate_alphaLoss_top_of_lt_half`,
    `bayesTiltedEstimate_alphaLoss_bot_of_gt_half`,
    `bayesTiltedEstimate_alphaLoss_bot_of_lt_half`,
    `tendsto_alphaTiltedProb_atTop`, `tendsto_alphaTiltedProb_atBot`,
    `neg_one_notMem_bayesTiltedEstimate_alphaLoss`.
  * Part (c): `alphaTiltedProb_div_logit`, `bayesTiltedEstimate_alphaLoss_div_logit`,
    `mem_bayesTiltedEstimate_alphaLoss_div_logit`, `isTwistProper_alphaLoss`.
  * Part (d): `one_le_div_logit_of_isBayesBlunting`,
    `one_lt_div_logit_of_isInteriorStrictlyBayesBlunting`.
* Appendix A.6 (`main.tex:1660–1667`): `bayesRisk_alphaLoss_of_one_lt`,
  `hasDerivAt_bayesRisk_alphaLoss`, `hasDerivWithinAt_bayesRisk_alphaLoss_Icc`,
  `hasDerivWithinAt_bayesRisk_alphaLoss_zero`, `hasDerivWithinAt_bayesRisk_alphaLoss_one`.
-/

public section

namespace Papers.arxiv_2106_09920

open Set Filter
open scoped Topology

/-! ### Internal helpers for symmetric CPE losses and unique minimizers -/

private lemma mapsTo_one_sub_Icc : MapsTo (fun u : ℝ ↦ 1 - u) (Icc 0 1) (Icc 0 1) := by
  rintro u ⟨hu0, hu1⟩
  exact ⟨by linarith, by linarith⟩

private lemma mapsTo_one_sub_Ioo : MapsTo (fun u : ℝ ↦ 1 - u) (Ioo 0 1) (Ioo 0 1) := by
  rintro u ⟨hu0, hu1⟩
  exact ⟨by linarith, by linarith⟩

private lemma isWellBehaved_of_lossPos_symm {ℓ : CPELoss}
    (hsymm : ∀ u : ℝ, ℓ.lossNeg u = ℓ.lossPos (1 - u))
    (hcont : ContinuousOn ℓ.lossPos (Icc 0 1))
    (hbot : ∀ u ∈ Icc (0 : ℝ) 1, ℓ.lossPos u ≠ ⊥)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, ℓ.lossPos u ≠ ⊤) :
    ℓ.IsWellBehaved := by
  rw [CPELoss.isWellBehaved_iff]
  have hneg_eq : ℓ.lossNeg = fun u ↦ ℓ.lossPos (1 - u) := funext hsymm
  refine ⟨hcont, ?_, ?_, ?_⟩
  · rw [hneg_eq]
    exact hcont.comp (continuous_const.sub continuous_id).continuousOn mapsTo_one_sub_Icc
  · intro u hu
    exact ⟨hbot u hu, hsymm u ▸ hbot (1 - u) (mapsTo_one_sub_Icc hu)⟩
  · intro u hu
    exact ⟨htop u hu, hsymm u ▸ htop (1 - u) (mapsTo_one_sub_Ioo hu)⟩

private lemma bayesRiskEReal_eq_of_strict_min {ℓ : CPELoss} {v u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → ℓ.pointwiseRisk u₀ v < ℓ.pointwiseRisk u v) :
    ℓ.bayesRiskEReal v = ℓ.pointwiseRisk u₀ v := by
  rw [CPELoss.bayesRiskEReal_def]
  refine le_antisymm (iInf₂_le u₀ hu₀) (le_iInf₂ fun u hu ↦ ?_)
  rcases eq_or_ne u u₀ with rfl | hne
  · exact le_rfl
  · exact (hmin u hu hne).le

private lemma bayesTiltedEstimate_eq_singleton_of_strict_min {ℓ : CPELoss} {v u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → ℓ.pointwiseRisk u₀ v < ℓ.pointwiseRisk u v) :
    ℓ.bayesTiltedEstimate v = {u₀} := by
  have hbayes := bayesRiskEReal_eq_of_strict_min hu₀ hmin
  ext u
  rw [CPELoss.mem_bayesTiltedEstimate_iff, mem_singleton_iff, hbayes]
  refine ⟨fun ⟨hu, heq⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact (hmin u hu hne).ne' heq
  · rintro rfl
    exact ⟨hu₀, rfl⟩

private lemma bayesTiltedEstimate_eq_Icc_of_const {ℓ : CPELoss} {v : ℝ} {c : EReal}
    (hconst : ∀ u ∈ Icc (0 : ℝ) 1, ℓ.pointwiseRisk u v = c) :
    ℓ.bayesTiltedEstimate v = Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbayes : ℓ.bayesRiskEReal v = c := by
    rw [CPELoss.bayesRiskEReal_def]
    refine le_antisymm ?_ (le_iInf₂ fun u hu ↦ (hconst u hu).ge)
    exact (iInf₂_le 0 h0).trans_eq (hconst 0 h0)
  ext u
  rw [CPELoss.mem_bayesTiltedEstimate_iff, hbayes]
  exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hconst u hu⟩⟩

private lemma alphaLoss_coe_lossPos_eq_of_one_lt {α u : ℝ} (hα : 1 < α) (hu : 0 ≤ u) :
    (alphaLoss (α : EReal)).lossPos u =
      (((α / (α - 1)) * (1 - u ^ ((α - 1) / α)) : ℝ) : EReal) := by
  have hα0 : 0 < α := by linarith
  rcases hu.eq_or_lt with rfl | hpos
  · rw [alphaLoss_coe_lossPos_of_nonpos_of_one_lt hα le_rfl]
    have hexp : (α - 1) / α ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα.ne') hα0.ne'
    rw [Real.zero_rpow hexp, sub_zero, mul_one]
  · exact alphaLoss_coe_lossPos_of_pos hα0 hα.ne' hpos

private lemma continuousWithinAt_Icc_zero_of_tendsto_nhdsGT {f : ℝ → EReal}
    (h0 : f 0 = ⊤) (hlim : Tendsto f (𝓝[>] 0) (𝓝 ⊤)) :
    ContinuousWithinAt f (Icc 0 1) 0 := by
  rw [ContinuousWithinAt, h0]
  have hle : 𝓝[Icc (0 : ℝ) 1] 0 ≤ 𝓝[>] 0 ⊔ pure 0 := by
    intro s hs
    rw [mem_sup] at hs
    rw [mem_nhdsWithin]
    obtain ⟨t, ht_open, h0t, hts⟩ := mem_nhdsWithin.mp hs.1
    refine ⟨t, ht_open, h0t, fun v ⟨hvt, hv0, _⟩ ↦ ?_⟩
    rcases hv0.eq_or_lt with rfl | hv_pos
    · exact hs.2
    · exact hts ⟨hvt, hv_pos⟩
  exact (hlim.sup (h0 ▸ tendsto_pure_nhds f 0)).mono_left hle

/-! ### Section 1: Standing regularity and log-loss (`α = 1`) benchmarks -/

private lemma continuousOn_alphaLossPos_pos {α : ℝ} (hα : 0 < α) :
    ContinuousOn (alphaLoss (α : EReal)).lossPos (Icc 0 1) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · intro u hu
    rcases hu.1.eq_or_lt with rfl | hupos
    · have hexp : (α - 1) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
      have hc : 0 < α / (1 - α) := div_pos hα (by linarith)
      have hlim_real :
          Tendsto (fun v : ℝ ↦ (α / (α - 1)) * (1 - v ^ ((α - 1) / α))) (𝓝[>] 0) atTop := by
        have h1 : Tendsto (fun v : ℝ ↦ v ^ ((α - 1) / α)) (𝓝[>] 0) atTop :=
          tendsto_rpow_neg_nhdsGT_zero hexp
        have h2 : Tendsto (fun v : ℝ ↦ (α / (1 - α)) * v ^ ((α - 1) / α) + α / (α - 1))
            (𝓝[>] 0) atTop :=
          (h1.const_mul_atTop hc).atTop_add tendsto_const_nhds
        refine h2.congr fun v ↦ ?_
        have hsub1 : α - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
        have hsub2 : 1 - α ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp
        ring
      have hlim_ereal :
          Tendsto (alphaLoss (α : EReal)).lossPos (𝓝[>] 0) (𝓝 ⊤) := by
        refine (EReal.tendsto_coe_nhds_top_iff.mpr hlim_real).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
        exact (alphaLoss_coe_lossPos_of_pos hα hlt.ne hv).symm
      exact continuousWithinAt_Icc_zero_of_tendsto_nhdsGT
        (alphaLoss_coe_lossPos_of_nonpos_of_lt_one hα hlt le_rfl) hlim_ereal
    · have hcont : ContinuousAt
          (fun v : ℝ ↦ (((α / (α - 1)) * (1 - v ^ ((α - 1) / α)) : ℝ) : EReal)) u := by
        refine continuous_coe_real_ereal.continuousAt.comp ?_
        exact continuousAt_const.mul (continuousAt_const.sub
          (Real.continuousAt_rpow_const u ((α - 1) / α) (Or.inl hupos.ne')))
      refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
        (alphaLoss_coe_lossPos_of_pos hα hlt.ne hupos)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hupos)] with v (hv : 0 < v)
      exact alphaLoss_coe_lossPos_of_pos hα hlt.ne hv
  · intro u hu
    rw [EReal.coe_one]
    rcases hu.1.eq_or_lt with rfl | hupos
    · have hlim_real : Tendsto (fun v : ℝ ↦ -Real.log v) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hlim_ereal : Tendsto (alphaLoss 1).lossPos (𝓝[>] 0) (𝓝 ⊤) := by
        refine (EReal.tendsto_coe_nhds_top_iff.mpr hlim_real).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
        exact (alphaLoss_one_lossPos_of_pos hv).symm
      exact continuousWithinAt_Icc_zero_of_tendsto_nhdsGT
        (alphaLoss_one_lossPos_of_nonpos le_rfl) hlim_ereal
    · have hcont : ContinuousAt (fun v : ℝ ↦ ((-Real.log v : ℝ) : EReal)) u :=
        continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log hupos.ne').neg
      refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
        (alphaLoss_one_lossPos_of_pos hupos)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hupos)] with v (hv : 0 < v)
      exact alphaLoss_one_lossPos_of_pos hv
  · have hexp_pos : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα.le
    have hcont : Continuous
        (fun v : ℝ ↦ (((α / (α - 1)) * (1 - v ^ ((α - 1) / α)) : ℝ) : EReal)) := by
      refine continuous_coe_real_ereal.comp ?_
      exact continuous_const.mul (continuous_const.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos))
    exact hcont.continuousOn.congr fun v hv ↦ alphaLoss_coe_lossPos_eq_of_one_lt hgt hv.1

private lemma isWellBehaved_alphaLoss_pos {α : ℝ} (hα : 0 < α) :
    (alphaLoss (α : EReal)).IsWellBehaved := by
  refine isWellBehaved_of_lossPos_symm (fun _ ↦ by simp) (continuousOn_alphaLossPos_pos hα) ?_ ?_
  · intro u hu
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · rcases hu.1.eq_or_lt with rfl | hupos
      · rw [alphaLoss_coe_lossPos_of_nonpos_of_lt_one hα hlt le_rfl]
        exact top_ne_bot
      · rw [alphaLoss_coe_lossPos_of_pos hα hlt.ne hupos]
        exact EReal.coe_ne_bot _
    · rw [EReal.coe_one]
      rcases hu.1.eq_or_lt with rfl | hupos
      · rw [alphaLoss_one_lossPos_of_nonpos le_rfl]
        exact top_ne_bot
      · rw [alphaLoss_one_lossPos_of_pos hupos]
        exact EReal.coe_ne_bot _
    · rw [alphaLoss_coe_lossPos_eq_of_one_lt hgt hu.1]
      exact EReal.coe_ne_bot _
  · intro u hu
    rcases eq_or_ne α 1 with rfl | hne
    · rw [EReal.coe_one, alphaLoss_one_lossPos_of_pos hu.1]
      exact EReal.coe_ne_top _
    · rw [alphaLoss_coe_lossPos_of_pos hα hne hu.1]
      exact EReal.coe_ne_top _

/-- Every extended `α`-loss with `α ≠ 0` satisfies the standing CPE regularity conditions
(continuity into `EReal` on `[0, 1]`, no `-∞` values on `[0, 1]`, and finiteness on `(0, 1)`). -/
theorem isWellBehaved_alphaLoss {α : EReal} (hα : α ≠ 0) :
    (alphaLoss α).IsWellBehaved := by
  rcases eq_or_ne α ⊥ with rfl | hbot
  · have h_eq : alphaLoss ⊥ = CPELoss.ofReal id (fun u ↦ 1 - u) := by
      ext u <;> simp
    rw [h_eq]
    exact CPELoss.isWellBehaved_ofReal continuousOn_id (continuousOn_const.sub continuousOn_id)
  rcases eq_or_ne α ⊤ with rfl | htop
  · have h_eq : alphaLoss ⊤ = CPELoss.ofReal (fun u ↦ 1 - u) id := by
      ext u <;> simp
    rw [h_eq]
    exact CPELoss.isWellBehaved_ofReal (continuousOn_const.sub continuousOn_id) continuousOn_id
  lift α to ℝ using ⟨htop, hbot⟩
  have hα_real : α ≠ 0 := by
    intro h0
    exact hα (by simp [h0])
  rcases lt_or_gt_of_ne hα_real with hneg | hpos
  · have hwb := isWellBehaved_alphaLoss_pos (neg_pos.mpr hneg)
    rw [CPELoss.isWellBehaved_iff] at hwb ⊢
    have hpos_eq : (alphaLoss (α : EReal)).lossPos = (alphaLoss ((-α : ℝ) : EReal)).lossNeg :=
      funext (alphaLoss_coe_neg hneg)
    have hneg_eq : (alphaLoss (α : EReal)).lossNeg = (alphaLoss ((-α : ℝ) : EReal)).lossPos := by
      ext u
      rw [alphaLoss_lossNeg, ← alphaLoss_lossPos, alphaLoss_coe_neg hneg, alphaLoss_lossNeg,
        sub_sub_cancel, ← alphaLoss_lossPos]
    rw [hpos_eq, hneg_eq]
    exact ⟨hwb.2.1, hwb.1, fun u hu ↦ ⟨(hwb.2.2.1 u hu).2, (hwb.2.2.1 u hu).1⟩,
      fun u hu ↦ ⟨(hwb.2.2.2 u hu).2, (hwb.2.2.2 u hu).1⟩⟩
  · exact isWellBehaved_alphaLoss_pos hpos

private lemma lossPos_alphaLoss_one_eq_zero {α : ℝ} (hα : 0 < α) :
    (alphaLoss (α : EReal)).lossPos 1 = 0 := by
  rcases eq_or_ne α 1 with rfl | hne
  · rw [EReal.coe_one, alphaLoss_one_lossPos_of_pos zero_lt_one, Real.log_one, neg_zero,
      EReal.coe_zero]
  · rw [alphaLoss_coe_lossPos_of_pos hα hne zero_lt_one, Real.one_rpow, sub_self, mul_zero,
      EReal.coe_zero]

private lemma lossPos_alphaLoss_pos_of_lt_one {α u : ℝ}
    (hα : 0 < α) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 < (alphaLoss (α : EReal)).lossPos u := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rcases hu0.eq_or_lt with rfl | hupos
    · rw [alphaLoss_coe_lossPos_of_nonpos_of_lt_one hα hlt le_rfl]
      exact EReal.zero_lt_top
    · rw [alphaLoss_coe_lossPos_of_pos hα hlt.ne hupos, EReal.coe_pos]
      have hexp : (α - 1) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
      have hrpow : 1 < u ^ ((α - 1) / α) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hupos hu1 hexp
      have hc : α / (α - 1) < 0 := div_neg_of_pos_of_neg hα (by linarith)
      exact mul_pos_of_neg_of_neg hc (by linarith)
  · rw [EReal.coe_one]
    rcases hu0.eq_or_lt with rfl | hupos
    · rw [alphaLoss_one_lossPos_of_nonpos le_rfl]
      exact EReal.zero_lt_top
    · rw [alphaLoss_one_lossPos_of_pos hupos, EReal.coe_pos, neg_pos]
      exact Real.log_neg hupos hu1
  · rcases hu0.eq_or_lt with rfl | hupos
    · rw [alphaLoss_coe_lossPos_of_nonpos_of_one_lt hgt le_rfl, EReal.coe_pos]
      exact div_pos hα (by linarith)
    · rw [alphaLoss_coe_lossPos_of_pos hα hgt.ne' hupos, EReal.coe_pos]
      have hexp : 0 < (α - 1) / α := div_pos (by linarith) hα
      have hrpow : u ^ ((α - 1) / α) < 1 := Real.rpow_lt_one hupos.le hu1 hexp
      have hc : 0 < α / (α - 1) := div_pos hα (by linarith)
      exact mul_pos hc (by linarith)

private lemma pointwiseRisk_alphaLoss_one_self {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (alphaLoss 1).pointwiseRisk v v = (Real.binEntropy v : EReal) := by
  rcases hv.1.eq_or_lt with rfl | hv0
  · rw [CPELoss.pointwiseRisk_zero_right, alphaLoss_lossNeg, sub_zero, ← alphaLoss_lossPos,
      ← EReal.coe_one, lossPos_alphaLoss_one_eq_zero zero_lt_one, Real.binEntropy_zero,
      EReal.coe_zero]
  rcases hv.2.eq_or_lt with rfl | hv1
  · rw [CPELoss.pointwiseRisk_one_right, ← EReal.coe_one, lossPos_alphaLoss_one_eq_zero zero_lt_one,
      Real.binEntropy_one, EReal.coe_zero]
  have hv1' : 0 < 1 - v := sub_pos.mpr hv1
  rw [CPELoss.pointwiseRisk_def, alphaLoss_one_lossPos_of_pos hv0, alphaLoss_lossNeg,
    ← alphaLoss_lossPos, alphaLoss_one_lossPos_of_pos hv1', ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  congr 1
  ring

private lemma strict_min_alphaLoss_one {v u : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hne : u ≠ v) :
    (alphaLoss 1).pointwiseRisk v v < (alphaLoss 1).pointwiseRisk u v := by
  rcases hv.1.eq_or_lt with rfl | hv0
  · rw [pointwiseRisk_alphaLoss_one_self hv, Real.binEntropy_zero, EReal.coe_zero,
      CPELoss.pointwiseRisk_zero_right, alphaLoss_lossNeg, ← alphaLoss_lossPos, ← EReal.coe_one]
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hne.symm
    exact lossPos_alphaLoss_pos_of_lt_one zero_lt_one (by linarith [hu.2]) (by linarith)
  rcases hv.2.eq_or_lt with rfl | hv1
  · rw [pointwiseRisk_alphaLoss_one_self hv, Real.binEntropy_one, EReal.coe_zero,
      CPELoss.pointwiseRisk_one_right, ← EReal.coe_one]
    have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hne
    exact lossPos_alphaLoss_pos_of_lt_one zero_lt_one hu.1 hu_lt
  rw [pointwiseRisk_alphaLoss_one_self hv]
  have hv1' : 0 < 1 - v := sub_pos.mpr hv1
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [CPELoss.pointwiseRisk_def, alphaLoss_one_lossPos_of_nonpos le_rfl, alphaLoss_lossNeg,
      sub_zero, ← alphaLoss_lossPos, ← EReal.coe_one, lossPos_alphaLoss_one_eq_zero zero_lt_one,
      mul_zero, add_zero, EReal.coe_mul_top_of_pos hv0]
    exact EReal.coe_lt_top _
  rcases hu.2.eq_or_lt with rfl | hu1
  · rw [CPELoss.pointwiseRisk_def, ← EReal.coe_one, lossPos_alphaLoss_one_eq_zero zero_lt_one,
      mul_zero, zero_add, EReal.coe_one, alphaLoss_lossNeg, sub_self, ← alphaLoss_lossPos,
      alphaLoss_one_lossPos_of_nonpos le_rfl, EReal.coe_mul_top_of_pos hv1']
    exact EReal.coe_lt_top _
  have hu1' : 0 < 1 - u := sub_pos.mpr hu1
  rw [CPELoss.pointwiseRisk_def, alphaLoss_one_lossPos_of_pos hu0, alphaLoss_lossNeg,
    ← alphaLoss_lossPos, alphaLoss_one_lossPos_of_pos hu1', ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_lt_coe_iff, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]
  have hdiv_ne : u / v ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hv0.ne').mp h)
  have hkl1 : Real.log (u / v) < u / v - 1 := Real.log_lt_sub_one_of_pos (div_pos hu0 hv0) hdiv_ne
  have hkl2 : Real.log ((1 - u) / (1 - v)) ≤ (1 - u) / (1 - v) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu1' hv1')
  have hlog1 : Real.log (u / v) = Real.log u - Real.log v := Real.log_div hu0.ne' hv0.ne'
  have hlog2 : Real.log ((1 - u) / (1 - v)) = Real.log (1 - u) - Real.log (1 - v) :=
    Real.log_div hu1'.ne' hv1'.ne'
  have hm1 : v * (Real.log u - Real.log v) < u - v := by
    have := mul_lt_mul_of_pos_left (hlog1 ▸ hkl1) hv0
    have hsimp : v * (u / v - 1) = u - v := by
      field_simp
    linarith
  have hm2 : (1 - v) * (Real.log (1 - u) - Real.log (1 - v)) ≤ v - u := by
    have := mul_le_mul_of_nonneg_left (hlog2 ▸ hkl2) hv1'.le
    have hsimp : (1 - v) * ((1 - u) / (1 - v) - 1) = v - u := by
      field_simp
      ring
    linarith
  linarith

/-- For log-loss (`α = 1`), the Bayes tilted estimate at any ground-truth probability
`v ∈ [0, 1]` is the singleton `{v}`. -/
theorem bayesTiltedEstimate_alphaLoss_one {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (alphaLoss 1).bayesTiltedEstimate v = {v} :=
  bayesTiltedEstimate_eq_singleton_of_strict_min hv fun _ hu hne ↦
    strict_min_alphaLoss_one hv hu hne

/-- Log-loss (`alphaLoss 1`) is strictly proper on `[0, 1]`. -/
theorem isStrictlyProper_alphaLoss_one : (alphaLoss 1).IsStrictlyProper := by
  rw [CPELoss.isStrictlyProper_iff]
  exact fun _ hv ↦ bayesTiltedEstimate_alphaLoss_one hv

/-- Log-loss (`alphaLoss 1`) is proper on `[0, 1]`. -/
theorem isProper_alphaLoss_one : (alphaLoss 1).IsProper :=
  isStrictlyProper_alphaLoss_one.isProper

/-- Extended-real pointwise Bayes risk of log-loss (`α = 1`) equals Shannon binary entropy on
`[0, 1]`. -/
theorem bayesRiskEReal_alphaLoss_one {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (alphaLoss 1).bayesRiskEReal v = (Real.binEntropy v : EReal) := by
  rw [bayesRiskEReal_eq_of_strict_min hv fun _ hu hne ↦ strict_min_alphaLoss_one hv hu hne,
    pointwiseRisk_alphaLoss_one_self hv]

/-- Pointwise Bayes risk of log-loss (`α = 1`) equals Shannon binary entropy `Real.binEntropy v`
for all `v ∈ [0, 1]`. -/
theorem bayesRisk_alphaLoss_one {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (alphaLoss 1).bayesRisk v = Real.binEntropy v := by
  rw [CPELoss.bayesRisk_def, bayesRiskEReal_alphaLoss_one hv, EReal.toReal_coe]

/-- Convex-conjugate surrogate loss of log-loss (`α = 1`) equals the logistic loss
`log(1 + exp(-z))` for every margin `z ∈ ℝ`. -/
theorem surrogateLoss_alphaLoss_one (z : ℝ) :
    (alphaLoss 1).surrogateLoss z = Real.log (1 + Real.exp (-z)) := by
  rw [CPELoss.surrogateLoss_def]
  set D : ℝ := 1 + Real.exp (-z)
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hD_pos : 0 < D := by linarith
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨Real.sigmoid (-z), ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩, ?_⟩
    have hv_mem : Real.sigmoid (-z) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    dsimp only
    rw [bayesRisk_alphaLoss_one hv_mem, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hsig : Real.sigmoid (-z) = Real.exp (-z) / D := by
      rw [Real.sigmoid_def, neg_neg]
      have h1 : 1 + Real.exp z ≠ 0 := by positivity
      field_simp [D]
      rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    have h1sub : 1 - Real.sigmoid (-z) = 1 / D := by
      rw [hsig]
      field_simp [D]
      ring
    have hlog1 : Real.log (Real.sigmoid (-z)) = -z - Real.log D := by
      rw [hsig, Real.log_div hexp_pos.ne' hD_pos.ne', Real.log_exp]
    have hlog2 : Real.log (1 - Real.sigmoid (-z)) = -Real.log D := by
      rw [h1sub, one_div, Real.log_inv]
    rw [hlog1, hlog2]
    ring
  · rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [bayesRisk_alphaLoss_one hv]
    rcases hv.1.eq_or_lt with rfl | hv0
    · simp only [mul_zero, Real.binEntropy_zero, add_zero]
      exact Real.log_nonneg (by linarith)
    rcases hv.2.eq_or_lt with rfl | hv1
    · simp only [mul_one, Real.binEntropy_one, add_zero]
      rw [← Real.log_exp (-z)]
      exact Real.log_le_log hexp_pos (by linarith)
    have hv1' : 0 < 1 - v := sub_pos.mpr hv1
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    set p : ℝ := Real.exp (-z) / D
    have hp0 : 0 < p := div_pos hexp_pos hD_pos
    have hp1 : 1 - p = 1 / D := by
      dsimp [p, D]
      field_simp
      ring
    have hp1_pos : 0 < 1 - p := hp1 ▸ div_pos one_pos hD_pos
    have hkl1 : Real.log (p / v) ≤ p / v - 1 := Real.log_le_sub_one_of_pos (div_pos hp0 hv0)
    have hkl2 : Real.log ((1 - p) / (1 - v)) ≤ (1 - p) / (1 - v) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hp1_pos hv1')
    have hlogp : Real.log p = -z - Real.log D := by
      rw [Real.log_div hexp_pos.ne' hD_pos.ne', Real.log_exp]
    have hlog1p : Real.log (1 - p) = -Real.log D := by
      rw [hp1, one_div, Real.log_inv]
    have hm1 : v * (-z - Real.log D - Real.log v) ≤ p - v := by
      have hsub : -z - Real.log D - Real.log v = Real.log (p / v) := by
        rw [Real.log_div hp0.ne' hv0.ne', hlogp]
      have := mul_le_mul_of_nonneg_left (hsub ▸ hkl1) hv0.le
      have hsimp : v * (p / v - 1) = p - v := by field_simp
      linarith
    have hm2 : (1 - v) * (-Real.log D - Real.log (1 - v)) ≤ (1 - p) - (1 - v) := by
      have hsub : -Real.log D - Real.log (1 - v) = Real.log ((1 - p) / (1 - v)) := by
        rw [Real.log_div hp1_pos.ne' hv1'.ne', hlog1p]
      have := mul_le_mul_of_nonneg_left (hsub ▸ hkl2) hv1'.le
      have hsimp : (1 - v) * ((1 - p) / (1 - v) - 1) = (1 - p) - (1 - v) := by
        field_simp
      linarith
    linarith

/-! ### Section 2: Monotonicity, differentiability, and symmetry for finite nonzero `α` -/

private lemma antitoneOn_alphaLossPos_of_pos {α : ℝ} (hα : 0 < α) :
    AntitoneOn (alphaLoss (α : EReal)).lossPos (Icc 0 1) := by
  intro x hx y hy hxy
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rcases hx.1.eq_or_lt with rfl | hx0
    · rw [alphaLoss_coe_lossPos_of_nonpos_of_lt_one hα hlt le_rfl]
      exact le_top
    · have hy0 : 0 < y := hx0.trans_le hxy
      rw [alphaLoss_coe_lossPos_of_pos hα hlt.ne hx0,
        alphaLoss_coe_lossPos_of_pos hα hlt.ne hy0, EReal.coe_le_coe_iff]
      have hexp : (α - 1) / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le
      have hrpow : y ^ ((α - 1) / α) ≤ x ^ ((α - 1) / α) :=
        Real.rpow_le_rpow_of_nonpos hx0 hxy hexp
      have hc : α / (α - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
      exact mul_le_mul_of_nonpos_left (by linarith) hc
  · rw [EReal.coe_one]
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [alphaLoss_one_lossPos_of_nonpos le_rfl]
      exact le_top
    · have hy0 : 0 < y := hx0.trans_le hxy
      rw [alphaLoss_one_lossPos_of_pos hx0, alphaLoss_one_lossPos_of_pos hy0,
        EReal.coe_le_coe_iff, neg_le_neg_iff]
      exact Real.log_le_log hx0 hxy
  · rw [alphaLoss_coe_lossPos_eq_of_one_lt hgt hx.1,
      alphaLoss_coe_lossPos_eq_of_one_lt hgt hy.1, EReal.coe_le_coe_iff]
    have hexp : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα.le
    have hrpow : x ^ ((α - 1) / α) ≤ y ^ ((α - 1) / α) := Real.rpow_le_rpow hx.1 hxy hexp
    have hc : 0 ≤ α / (α - 1) := div_nonneg hα.le (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hc

/-- For every finite `α > 0`, `alphaLoss α` satisfies the standard monotonicity orientation
(`ℓ₁^α` non-increasing and `ℓ₋₁^α` non-decreasing on `[0, 1]`). -/
theorem isStandardMonotone_alphaLoss_of_pos {α : ℝ} (hα : 0 < α) :
    (alphaLoss (α : EReal)).IsStandardMonotone := by
  rw [CPELoss.isStandardMonotone_iff]
  have hant := antitoneOn_alphaLossPos_of_pos hα
  refine ⟨hant, fun x hx y hy hxy ↦ ?_⟩
  rw [alphaLoss_lossNeg, alphaLoss_lossNeg, ← alphaLoss_lossPos, ← alphaLoss_lossPos]
  exact hant (mapsTo_one_sub_Icc hy) (mapsTo_one_sub_Icc hx) (by linarith)

/-- For every nonzero finite `α ∈ ℝ \ {0}`, `alphaLoss α` satisfies monotonicity **(M)** on
`[0, 1]`. -/
theorem isMonotone_alphaLoss {α : ℝ} (hα : α ≠ 0) :
    (alphaLoss (α : EReal)).IsMonotone := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hstd := isStandardMonotone_alphaLoss_of_pos (neg_pos.mpr hneg)
    rw [CPELoss.isStandardMonotone_iff] at hstd
    rw [CPELoss.isMonotone_iff]
    have hpos_eq : (alphaLoss (α : EReal)).lossPos = (alphaLoss ((-α : ℝ) : EReal)).lossNeg :=
      funext (alphaLoss_coe_neg hneg)
    have hneg_eq : (alphaLoss (α : EReal)).lossNeg = (alphaLoss ((-α : ℝ) : EReal)).lossPos := by
      ext u
      rw [alphaLoss_lossNeg, ← alphaLoss_lossPos, alphaLoss_coe_neg hneg, alphaLoss_lossNeg,
        sub_sub_cancel, ← alphaLoss_lossPos]
    rw [hpos_eq, hneg_eq]
    exact ⟨Or.inr hstd.2, Or.inl hstd.1⟩
  · exact (isStandardMonotone_alphaLoss_of_pos hpos).isMonotone

private lemma differentiableOn_toReal_alphaLossPos_of_pos {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℝ (fun u ↦ ((alphaLoss (α : EReal)).lossPos u).toReal) (Ioo 0 1) := by
  rcases eq_or_ne α 1 with rfl | hne
  · rw [EReal.coe_one]
    have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ -Real.log u) (Ioo 0 1) :=
      fun u hu ↦ (Real.differentiableAt_log hu.1.ne').neg.differentiableWithinAt
    refine hdiff.congr fun u hu ↦ ?_
    rw [alphaLoss_one_lossPos_of_pos hu.1, EReal.toReal_coe]
  · have hdiff : DifferentiableOn ℝ
        (fun u : ℝ ↦ (α / (α - 1)) * (1 - u ^ ((α - 1) / α))) (Ioo 0 1) := by
      intro u hu
      exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub
        (Real.differentiableAt_rpow_const_of_ne _ hu.1.ne'))).differentiableWithinAt
    refine hdiff.congr fun u hu ↦ ?_
    rw [alphaLoss_coe_lossPos_of_pos hα hne hu.1, EReal.toReal_coe]

private lemma differentiableOn_toReal_alphaLossNeg_of_pos {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℝ (fun u ↦ ((alphaLoss (α : EReal)).lossNeg u).toReal) (Ioo 0 1) := by
  have hd := differentiableOn_toReal_alphaLossPos_of_pos hα
  have hcomp : DifferentiableOn ℝ
      ((fun u ↦ ((alphaLoss (α : EReal)).lossPos u).toReal) ∘ fun u : ℝ ↦ 1 - u) (Ioo 0 1) :=
    hd.comp (fun u _ ↦ ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id
      |>.differentiableWithinAt)) mapsTo_one_sub_Ioo
  exact hcomp.congr fun u _ ↦ by simp [Function.comp_apply]

/-- For every nonzero finite `α ∈ ℝ \ {0}`, `alphaLoss α` satisfies interior differentiability
**(D)** on `(0, 1)`. -/
theorem isDifferentiableOnOpen_alphaLoss {α : ℝ} (hα : α ≠ 0) :
    (alphaLoss (α : EReal)).IsDifferentiableOnOpen := by
  have hα_ereal : (α : EReal) ≠ 0 := by
    intro h0
    exact hα (by exact_mod_cast h0)
  have hwb := isWellBehaved_alphaLoss hα_ereal
  rw [CPELoss.isWellBehaved_iff] at hwb
  rw [CPELoss.isDifferentiableOnOpen_iff]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hcc : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    exact ⟨(hwb.2.2.1 u hcc).1, (hwb.2.2.2 u hu).1, (hwb.2.2.1 u hcc).2, (hwb.2.2.2 u hu).2⟩
  · rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hd := differentiableOn_toReal_alphaLossPos_of_pos (neg_pos.mpr hneg)
      have hd_neg := differentiableOn_toReal_alphaLossNeg_of_pos (neg_pos.mpr hneg)
      refine ⟨hd_neg.congr fun u _ ↦ by rw [alphaLoss_coe_neg hneg],
        hd.congr fun u _ ↦ ?_⟩
      rw [alphaLoss_lossNeg, ← alphaLoss_lossPos, alphaLoss_coe_neg hneg, alphaLoss_lossNeg,
        sub_sub_cancel, ← alphaLoss_lossPos]
    · exact ⟨differentiableOn_toReal_alphaLossPos_of_pos hpos,
        differentiableOn_toReal_alphaLossNeg_of_pos hpos⟩

/-- Every finite `α`-loss satisfies symmetry **(S)** on `[0, 1]`. -/
theorem isSymmetric_alphaLoss_coe (α : ℝ) :
    (alphaLoss (α : EReal)).IsSymmetric :=
  isSymmetric_alphaLoss (α : EReal)

/-- Combined monotonicity **(M)**, interior differentiability **(D)**, and symmetry **(S)** for
all finite nonzero `α ∈ ℝ \ {0}`. -/
theorem alphaLoss_mds {α : ℝ} (hα : α ≠ 0) :
    (alphaLoss (α : EReal)).IsMonotone ∧
      (alphaLoss (α : EReal)).IsDifferentiableOnOpen ∧
      (alphaLoss (α : EReal)).IsSymmetric :=
  ⟨isMonotone_alphaLoss hα, isDifferentiableOnOpen_alphaLoss hα, isSymmetric_alphaLoss_coe α⟩

/-! ### Section 3: Evaluation of Bayes tilted estimates `t_{ℓ^α}(η_t)` and asymptotic limits -/

/-- At `α = 0`, the partial losses equal `+∞` identically and the Bayes tilted estimate is the
entire interval `[0, 1]`. -/
theorem bayesTiltedEstimate_alphaLoss_zero (ηt : ℝ) :
    (alphaLoss 0).bayesTiltedEstimate ηt = Icc 0 1 := by
  refine bayesTiltedEstimate_eq_Icc_of_const
    (c := (ηt : EReal) * ⊤ + ((1 - ηt : ℝ) : EReal) * ⊤) fun u _ ↦ ?_
  simp [CPELoss.pointwiseRisk_def]

/-- At `α = +∞` (`⊤`) and `η_t = 1 / 2`, the pointwise risk is constant (`1 / 2`) on `[0, 1]`,
so `t_{ℓ^∞}(1 / 2) = [0, 1]`. -/
theorem bayesTiltedEstimate_alphaLoss_top_half :
    (alphaLoss ⊤).bayesTiltedEstimate (1 / 2) = Icc 0 1 := by
  refine bayesTiltedEstimate_eq_Icc_of_const (c := ((1 / 2 : ℝ) : EReal)) fun u _ ↦ ?_
  rw [CPELoss.pointwiseRisk_def, alphaLoss_top_lossPos, alphaLoss_top_lossNeg,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

/-- At `α = -∞` (`⊥`) and `η_t = 1 / 2`, the pointwise risk is constant (`1 / 2`) on `[0, 1]`,
so `t_{ℓ^{-∞}}(1 / 2) = [0, 1]`. -/
theorem bayesTiltedEstimate_alphaLoss_bot_half :
    (alphaLoss ⊥).bayesTiltedEstimate (1 / 2) = Icc 0 1 := by
  refine bayesTiltedEstimate_eq_Icc_of_const (c := ((1 / 2 : ℝ) : EReal)) fun u _ ↦ ?_
  rw [CPELoss.pointwiseRisk_def, alphaLoss_bot_lossPos, alphaLoss_bot_lossNeg,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

/-- Polarity symmetry of the extended `α`-loss for `α < 0`: the conditional risk under parameter
`α < 0` at posterior `η_t` equals the conditional risk under `-α > 0` at `1 - η_t`. -/
theorem pointwiseRisk_alphaLoss_neg {α : ℝ} (hα : α < 0) (u ηt : ℝ) :
    (alphaLoss (α : EReal)).pointwiseRisk u ηt =
      (alphaLoss ((-α : ℝ) : EReal)).pointwiseRisk u (1 - ηt) := by
  have hneg_loss :
      (alphaLoss (α : EReal)).lossNeg u = (alphaLoss ((-α : ℝ) : EReal)).lossPos u := by
    rw [alphaLoss_lossNeg, ← alphaLoss_lossPos, alphaLoss_coe_neg hα, alphaLoss_lossNeg,
      sub_sub_cancel, ← alphaLoss_lossPos]
  rw [CPELoss.pointwiseRisk_def, CPELoss.pointwiseRisk_def, alphaLoss_coe_neg hα, hneg_loss,
    sub_sub_cancel, add_comm]

/-- For `α < 0`, the Bayes tilted estimate at `η_t` coincides with the Bayes tilted estimate of
`-α > 0` at `1 - η_t`. -/
theorem bayesTiltedEstimate_alphaLoss_neg {α : ℝ} (hα : α < 0) (ηt : ℝ) :
    (alphaLoss (α : EReal)).bayesTiltedEstimate ηt =
      (alphaLoss ((-α : ℝ) : EReal)).bayesTiltedEstimate (1 - ηt) := by
  have hbayes : (alphaLoss (α : EReal)).bayesRiskEReal ηt =
      (alphaLoss ((-α : ℝ) : EReal)).bayesRiskEReal (1 - ηt) := by
    simp only [CPELoss.bayesRiskEReal_def, pointwiseRisk_alphaLoss_neg hα]
  ext u
  simp only [CPELoss.mem_bayesTiltedEstimate_iff, pointwiseRisk_alphaLoss_neg hα, hbayes]

private noncomputable def alphaRiskReal (α ηt u : ℝ) : ℝ :=
  ηt * ((α / (α - 1)) * (1 - u ^ ((α - 1) / α))) +
    (1 - ηt) * ((α / (α - 1)) * (1 - (1 - u) ^ ((α - 1) / α)))

private lemma pointwiseRisk_eq_alphaRiskReal_of_mem_Ioo {α ηt u : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (alphaLoss (α : EReal)).pointwiseRisk u ηt = (alphaRiskReal α ηt u : EReal) := by
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [CPELoss.pointwiseRisk_def, alphaLoss_coe_lossPos_of_pos hα hα1 hu.1, alphaLoss_lossNeg,
    ← alphaLoss_lossPos, alphaLoss_coe_lossPos_of_pos hα hα1 hu1, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, alphaRiskReal]

private lemma pointwiseRisk_eq_alphaRiskReal_of_one_lt {α ηt u : ℝ}
    (hα : 1 < α) (hu : u ∈ Icc (0 : ℝ) 1) :
    (alphaLoss (α : EReal)).pointwiseRisk u ηt = (alphaRiskReal α ηt u : EReal) := by
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  rw [CPELoss.pointwiseRisk_def, alphaLoss_coe_lossPos_eq_of_one_lt hα hu.1, alphaLoss_lossNeg,
    ← alphaLoss_lossPos, alphaLoss_coe_lossPos_eq_of_one_lt hα hu1, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, alphaRiskReal]

private lemma hasDerivAt_alphaRiskReal {α ηt u : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (alphaRiskReal α ηt)
      (-ηt * u ^ (-α⁻¹) + (1 - ηt) * (1 - u) ^ (-α⁻¹)) u := by
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hexp_sub : (α - 1) / α - 1 = -α⁻¹ := by
    field_simp
    ring
  have hd_u : HasDerivAt (fun v : ℝ ↦ v ^ ((α - 1) / α))
      (1 * ((α - 1) / α) * u ^ ((α - 1) / α - 1)) u :=
    (hasDerivAt_id u).rpow_const (Or.inl hu.1.ne')
  have hd_1u : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ ((α - 1) / α))
      ((0 - 1) * ((α - 1) / α) * (1 - u) ^ ((α - 1) / α - 1)) u :=
    ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).rpow_const (Or.inl hu1.ne')
  have hd1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub hd_u).const_mul (α / (α - 1)) |>.const_mul ηt
  have hd2 := ((hasDerivAt_const u (1 : ℝ)).fun_sub hd_1u).const_mul (α / (α - 1))
    |>.const_mul (1 - ηt)
  refine (hd1.fun_add hd2).congr_deriv ?_
  rw [hexp_sub]
  field_simp
  ring

private lemma alphaRiskReal_deriv_eq {α ηt u : ℝ}
    (hα : 0 < α) (hηt : ηt ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    -ηt * u ^ (-α⁻¹) + (1 - ηt) * (1 - u) ^ (-α⁻¹) =
      (ηt ^ α + (1 - ηt) ^ α) ^ α⁻¹ *
        (((1 - alphaTiltedProb α ηt) / (1 - u)) ^ α⁻¹ -
          (alphaTiltedProb α ηt / u) ^ α⁻¹) := by
  set S : ℝ := ηt ^ α + (1 - ηt) ^ α
  have hη0 : 0 < ηt := hηt.1
  have hη1 : 0 < 1 - ηt := sub_pos.mpr hηt.2
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hS : 0 < S := add_pos (Real.rpow_pos_of_pos hη0 α) (Real.rpow_pos_of_pos hη1 α)
  have hSinv : 0 < S ^ α⁻¹ := Real.rpow_pos_of_pos hS α⁻¹
  have h1sub_tilt : 1 - alphaTiltedProb α ηt = (1 - ηt) ^ α / S := by
    rw [alphaTiltedProb_def]
    dsimp [S]
    field_simp
    ring
  have htilt_pow : (alphaTiltedProb α ηt) ^ α⁻¹ = ηt / S ^ α⁻¹ := by
    rw [alphaTiltedProb_def]
    dsimp [S] at hS ⊢
    rw [Real.div_rpow (Real.rpow_nonneg hη0.le α) hS.le, ← Real.rpow_mul hη0.le,
      mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have h1tilt_pow : (1 - alphaTiltedProb α ηt) ^ α⁻¹ = (1 - ηt) / S ^ α⁻¹ := by
    rw [h1sub_tilt, Real.div_rpow (Real.rpow_nonneg hη1.le α) hS.le, ← Real.rpow_mul hη1.le,
      mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have h_u : (alphaTiltedProb α ηt / u) ^ α⁻¹ = (ηt / S ^ α⁻¹) * u ^ (-α⁻¹) := by
    rw [Real.div_rpow (alphaTiltedProb_mem_Ioo hηt α).1.le hu0.le, htilt_pow,
      Real.rpow_neg hu0.le, div_eq_mul_inv]
  have h_1u : ((1 - alphaTiltedProb α ηt) / (1 - u)) ^ α⁻¹ =
      ((1 - ηt) / S ^ α⁻¹) * (1 - u) ^ (-α⁻¹) := by
    have h1pos : 0 < 1 - alphaTiltedProb α ηt := sub_pos.mpr (alphaTiltedProb_mem_Ioo hηt α).2
    rw [Real.div_rpow h1pos.le hu1.le, h1tilt_pow, Real.rpow_neg hu1.le, div_eq_mul_inv]
  rw [h_u, h_1u]
  field_simp
  ring

private lemma strict_min_alphaRiskReal_Ioo {α ηt u : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hηt : ηt ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hne : u ≠ alphaTiltedProb α ηt) :
    alphaRiskReal α ηt (alphaTiltedProb α ηt) < alphaRiskReal α ηt u := by
  set u₀ := alphaTiltedProb α ηt
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := alphaTiltedProb_mem_Ioo hηt α
  have hcont_Ioo : ContinuousOn (alphaRiskReal α ηt) (Ioo 0 1) :=
    fun v hv ↦ (hasDerivAt_alphaRiskReal hα hα1 hv).continuousAt.continuousWithinAt
  have hS : 0 < (ηt ^ α + (1 - ηt) ^ α) ^ α⁻¹ :=
    Real.rpow_pos_of_pos
      (add_pos (Real.rpow_pos_of_pos hηt.1 α) (Real.rpow_pos_of_pos (sub_pos.mpr hηt.2) α)) α⁻¹
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc u u₀ ⊆ Ioo (0 : ℝ) 1 := fun v hv ↦ ⟨hu.1.trans_le hv.1, hv.2.trans_lt hu₀.2⟩
    have hanti : StrictAntiOn (alphaRiskReal α ηt) (Icc u u₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc u u₀) (hcont_Ioo.mono hsub) ?_
      rw [interior_Icc]
      intro v hv
      have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv.2.trans hu₀.2⟩
      rw [(hasDerivAt_alphaRiskReal hα hα1 hv_Ioo).deriv, alphaRiskReal_deriv_eq hα hηt hv_Ioo]
      have h1 : ((1 - u₀) / (1 - v)) ^ α⁻¹ < 1 :=
        Real.rpow_lt_one (div_nonneg (sub_pos.mpr hu₀.2).le (sub_pos.mpr hv_Ioo.2).le)
          ((div_lt_one (sub_pos.mpr hv_Ioo.2)).mpr (by linarith [hv.2])) (inv_pos.mpr hα)
      have h2 : 1 < (u₀ / v) ^ α⁻¹ :=
        Real.one_lt_rpow ((one_lt_div hv_Ioo.1).mpr hv.2) (inv_pos.mpr hα)
      exact mul_neg_of_pos_of_neg hS (by linarith)
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hsub : Icc u₀ u ⊆ Ioo (0 : ℝ) 1 := fun v hv ↦ ⟨hu₀.1.trans_le hv.1, hv.2.trans_lt hu.2⟩
    have hmono : StrictMonoOn (alphaRiskReal α ηt) (Icc u₀ u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u₀ u) (hcont_Ioo.mono hsub) ?_
      rw [interior_Icc]
      intro v hv
      have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans hv.1, hv.2.trans hu.2⟩
      rw [(hasDerivAt_alphaRiskReal hα hα1 hv_Ioo).deriv, alphaRiskReal_deriv_eq hα hηt hv_Ioo]
      have h1 : 1 < ((1 - u₀) / (1 - v)) ^ α⁻¹ :=
        Real.one_lt_rpow ((one_lt_div (sub_pos.mpr hv_Ioo.2)).mpr (by linarith [hv.1]))
          (inv_pos.mpr hα)
      have h2 : (u₀ / v) ^ α⁻¹ < 1 :=
        Real.rpow_lt_one (div_nonneg hu₀.1.le hv_Ioo.1.le)
          ((div_lt_one hv_Ioo.1).mpr hv.1) (inv_pos.mpr hα)
      exact mul_pos hS (by linarith)
    exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

private lemma strict_min_alphaLoss_pos {α ηt u : ℝ}
    (hα : 0 < α) (hηt : ηt ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hne : u ≠ alphaTiltedProb α ηt) :
    (alphaLoss (α : EReal)).pointwiseRisk (alphaTiltedProb α ηt) ηt <
      (alphaLoss (α : EReal)).pointwiseRisk u ηt := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hu₀ : alphaTiltedProb α ηt ∈ Ioo (0 : ℝ) 1 := alphaTiltedProb_mem_Ioo hηt α
    rw [pointwiseRisk_eq_alphaRiskReal_of_mem_Ioo hα hlt.ne hu₀]
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [CPELoss.pointwiseRisk_def, alphaLoss_coe_lossPos_of_nonpos_of_lt_one hα hlt le_rfl,
        alphaLoss_lossNeg, sub_zero, ← alphaLoss_lossPos, lossPos_alphaLoss_one_eq_zero hα,
        mul_zero, add_zero, EReal.coe_mul_top_of_pos hηt.1]
      exact EReal.coe_lt_top _
    rcases hu.2.eq_or_lt with rfl | hu1
    · rw [CPELoss.pointwiseRisk_def, lossPos_alphaLoss_one_eq_zero hα, mul_zero, zero_add,
        alphaLoss_lossNeg, sub_self, ← alphaLoss_lossPos,
        alphaLoss_coe_lossPos_of_nonpos_of_lt_one hα hlt le_rfl,
        EReal.coe_mul_top_of_pos (sub_pos.mpr hηt.2)]
      exact EReal.coe_lt_top _
    rw [pointwiseRisk_eq_alphaRiskReal_of_mem_Ioo hα hlt.ne ⟨hu0, hu1⟩, EReal.coe_lt_coe_iff]
    exact strict_min_alphaRiskReal_Ioo hα hlt.ne hηt ⟨hu0, hu1⟩ hne
  · rw [alphaTiltedProb_one] at hne
    rw [EReal.coe_one, alphaTiltedProb_one]
    exact strict_min_alphaLoss_one (Ioo_subset_Icc_self hηt) hu hne
  · have hu₀ : alphaTiltedProb α ηt ∈ Ioo (0 : ℝ) 1 := alphaTiltedProb_mem_Ioo hηt α
    rw [pointwiseRisk_eq_alphaRiskReal_of_one_lt hgt (Ioo_subset_Icc_self hu₀),
      pointwiseRisk_eq_alphaRiskReal_of_one_lt hgt hu, EReal.coe_lt_coe_iff]
    have hexp_pos : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα.le
    have hcont : Continuous (alphaRiskReal α ηt) := by
      unfold alphaRiskReal
      refine (continuous_const.mul (continuous_const.mul (continuous_const.sub
        (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos)))).add ?_
      exact continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hexp_pos)))
    have hS : 0 < (ηt ^ α + (1 - ηt) ^ α) ^ α⁻¹ :=
      Real.rpow_pos_of_pos
        (add_pos (Real.rpow_pos_of_pos hηt.1 α) (Real.rpow_pos_of_pos (sub_pos.mpr hηt.2) α)) α⁻¹
    rcases lt_or_gt_of_ne hne with hlt | hgt_u
    · have hanti : StrictAntiOn (alphaRiskReal α ηt) (Icc 0 (alphaTiltedProb α ηt)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 _) hcont.continuousOn ?_
        rw [interior_Icc]
        intro v hv
        have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu₀.2⟩
        rw [(hasDerivAt_alphaRiskReal hα hgt.ne' hv_Ioo).deriv,
          alphaRiskReal_deriv_eq hα hηt hv_Ioo]
        have h1 : ((1 - alphaTiltedProb α ηt) / (1 - v)) ^ α⁻¹ < 1 :=
          Real.rpow_lt_one (div_nonneg (sub_pos.mpr hu₀.2).le (sub_pos.mpr hv_Ioo.2).le)
            ((div_lt_one (sub_pos.mpr hv_Ioo.2)).mpr (by linarith [hv.2])) (inv_pos.mpr hα)
        have h2 : 1 < (alphaTiltedProb α ηt / v) ^ α⁻¹ :=
          Real.one_lt_rpow ((one_lt_div hv_Ioo.1).mpr hv.2) (inv_pos.mpr hα)
        exact mul_neg_of_pos_of_neg hS (by linarith)
      exact hanti ⟨hu.1, hlt.le⟩ ⟨hu₀.1.le, le_rfl⟩ hlt
    · have hmono : StrictMonoOn (alphaRiskReal α ηt) (Icc (alphaTiltedProb α ηt) 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ 1) hcont.continuousOn ?_
        rw [interior_Icc]
        intro v hv
        have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans hv.1, hv.2⟩
        rw [(hasDerivAt_alphaRiskReal hα hgt.ne' hv_Ioo).deriv,
          alphaRiskReal_deriv_eq hα hηt hv_Ioo]
        have h1 : 1 < ((1 - alphaTiltedProb α ηt) / (1 - v)) ^ α⁻¹ :=
          Real.one_lt_rpow ((one_lt_div (sub_pos.mpr hv_Ioo.2)).mpr (by linarith [hv.1]))
            (inv_pos.mpr hα)
        have h2 : (alphaTiltedProb α ηt / v) ^ α⁻¹ < 1 :=
          Real.rpow_lt_one (div_nonneg hu₀.1.le hv_Ioo.1.le)
            ((div_lt_one hv_Ioo.1).mpr hv.1) (inv_pos.mpr hα)
        exact mul_pos hS (by linarith)
      exact hmono ⟨le_rfl, hu₀.2.le⟩ ⟨hgt_u.le, hu.2⟩ hgt_u

/-- For every nonzero finite `α ∈ ℝ \ {0}` and interior posterior `η_t ∈ (0, 1)`, the Bayes tilted
estimate `t_{ℓ^α}(η_t)` is the singleton `{η_t^α / (η_t^α + (1 - η_t)^α)}`. -/
theorem bayesTiltedEstimate_alphaLoss_coe {α ηt : ℝ} (hα : α ≠ 0) (hηt : ηt ∈ Ioo (0 : ℝ) 1) :
    (alphaLoss (α : EReal)).bayesTiltedEstimate ηt = {alphaTiltedProb α ηt} := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hpos' : 0 < -α := neg_pos.mpr hneg
    have hηt' : 1 - ηt ∈ Ioo (0 : ℝ) 1 := mapsTo_one_sub_Ioo hηt
    rw [bayesTiltedEstimate_alphaLoss_neg hneg]
    have h := bayesTiltedEstimate_eq_singleton_of_strict_min
      (Ioo_subset_Icc_self (alphaTiltedProb_mem_Ioo hηt' (-α))) fun u hu hne ↦
        strict_min_alphaLoss_pos hpos' hηt' hu hne
    rw [h, alphaTiltedProb_neg_alpha hηt α]
  · exact bayesTiltedEstimate_eq_singleton_of_strict_min
      (Ioo_subset_Icc_self (alphaTiltedProb_mem_Ioo hηt α)) fun u hu hne ↦
        strict_min_alphaLoss_pos hpos hηt hu hne

/-- For finite `α > 0`, the Bayes tilted estimate at `η_t = 0` is `{0}`. -/
theorem bayesTiltedEstimate_alphaLoss_pos_zero {α : ℝ} (hα : 0 < α) :
    (alphaLoss (α : EReal)).bayesTiltedEstimate 0 = {0} := by
  refine bayesTiltedEstimate_eq_singleton_of_strict_min ⟨le_rfl, zero_le_one⟩ fun u hu hne ↦ ?_
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hne.symm
  rw [CPELoss.pointwiseRisk_zero_right, CPELoss.pointwiseRisk_zero_right, alphaLoss_lossNeg,
    alphaLoss_lossNeg, sub_zero, ← alphaLoss_lossPos, ← alphaLoss_lossPos,
    lossPos_alphaLoss_one_eq_zero hα]
  exact lossPos_alphaLoss_pos_of_lt_one hα (by linarith [hu.2]) (by linarith)

/-- For finite `α > 0`, the Bayes tilted estimate at `η_t = 1` is `{1}`. -/
theorem bayesTiltedEstimate_alphaLoss_pos_one {α : ℝ} (hα : 0 < α) :
    (alphaLoss (α : EReal)).bayesTiltedEstimate 1 = {1} := by
  refine bayesTiltedEstimate_eq_singleton_of_strict_min ⟨zero_le_one, le_rfl⟩ fun u hu hne ↦ ?_
  have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hne
  rw [CPELoss.pointwiseRisk_one_right, CPELoss.pointwiseRisk_one_right,
    lossPos_alphaLoss_one_eq_zero hα]
  exact lossPos_alphaLoss_pos_of_lt_one hα hu.1 hu_lt

/-- For finite `α < 0`, the Bayes tilted estimate at `η_t = 0` is `{1}`. -/
theorem bayesTiltedEstimate_alphaLoss_neg_zero {α : ℝ} (hα : α < 0) :
    (alphaLoss (α : EReal)).bayesTiltedEstimate 0 = {1} := by
  rw [bayesTiltedEstimate_alphaLoss_neg hα, sub_zero]
  exact bayesTiltedEstimate_alphaLoss_pos_one (neg_pos.mpr hα)

/-- For finite `α < 0`, the Bayes tilted estimate at `η_t = 1` is `{0}`. -/
theorem bayesTiltedEstimate_alphaLoss_neg_one {α : ℝ} (hα : α < 0) :
    (alphaLoss (α : EReal)).bayesTiltedEstimate 1 = {0} := by
  rw [bayesTiltedEstimate_alphaLoss_neg hα, sub_self]
  exact bayesTiltedEstimate_alphaLoss_pos_zero (neg_pos.mpr hα)

/-- At `α = +∞` (`⊤`), when `η_t ∈ (1 / 2, 1]`, the Bayes tilted estimate is `{1}`. -/
theorem bayesTiltedEstimate_alphaLoss_top_of_gt_half {ηt : ℝ} (hηt : ηt ∈ Ioc (1 / 2 : ℝ) 1) :
    (alphaLoss ⊤).bayesTiltedEstimate ηt = {1} := by
  refine bayesTiltedEstimate_eq_singleton_of_strict_min ⟨zero_le_one, le_rfl⟩ fun u hu hne ↦ ?_
  have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hne
  rw [CPELoss.pointwiseRisk_def, CPELoss.pointwiseRisk_def, alphaLoss_top_lossPos,
    alphaLoss_top_lossPos, alphaLoss_top_lossNeg, alphaLoss_top_lossNeg, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  nlinarith [hηt.1]

/-- At `α = +∞` (`⊤`), when `η_t ∈ [0, 1 / 2)`, the Bayes tilted estimate is `{0}`. -/
theorem bayesTiltedEstimate_alphaLoss_top_of_lt_half {ηt : ℝ} (hηt : ηt ∈ Ico (0 : ℝ) (1 / 2)) :
    (alphaLoss ⊤).bayesTiltedEstimate ηt = {0} := by
  refine bayesTiltedEstimate_eq_singleton_of_strict_min ⟨le_rfl, zero_le_one⟩ fun u hu hne ↦ ?_
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hne.symm
  rw [CPELoss.pointwiseRisk_def, CPELoss.pointwiseRisk_def, alphaLoss_top_lossPos,
    alphaLoss_top_lossPos, alphaLoss_top_lossNeg, alphaLoss_top_lossNeg, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  nlinarith [hηt.2]

/-- At `α = -∞` (`⊥`), when `η_t ∈ (1 / 2, 1]`, the Bayes tilted estimate is `{0}`. -/
theorem bayesTiltedEstimate_alphaLoss_bot_of_gt_half {ηt : ℝ} (hηt : ηt ∈ Ioc (1 / 2 : ℝ) 1) :
    (alphaLoss ⊥).bayesTiltedEstimate ηt = {0} := by
  refine bayesTiltedEstimate_eq_singleton_of_strict_min ⟨le_rfl, zero_le_one⟩ fun u hu hne ↦ ?_
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hne.symm
  rw [CPELoss.pointwiseRisk_def, CPELoss.pointwiseRisk_def, alphaLoss_bot_lossPos,
    alphaLoss_bot_lossPos, alphaLoss_bot_lossNeg, alphaLoss_bot_lossNeg, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  nlinarith [hηt.1]

/-- At `α = -∞` (`⊥`), when `η_t ∈ [0, 1 / 2)`, the Bayes tilted estimate is `{1}`. -/
theorem bayesTiltedEstimate_alphaLoss_bot_of_lt_half {ηt : ℝ} (hηt : ηt ∈ Ico (0 : ℝ) (1 / 2)) :
    (alphaLoss ⊥).bayesTiltedEstimate ηt = {1} := by
  refine bayesTiltedEstimate_eq_singleton_of_strict_min ⟨zero_le_one, le_rfl⟩ fun u hu hne ↦ ?_
  have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hne
  rw [CPELoss.pointwiseRisk_def, CPELoss.pointwiseRisk_def, alphaLoss_bot_lossPos,
    alphaLoss_bot_lossPos, alphaLoss_bot_lossNeg, alphaLoss_bot_lossNeg, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  nlinarith [hηt.2]

/-- As `α → +∞`, the `α`-tilted probability `alphaTiltedProb α η_t` for `η_t ∈ (0, 1) \ {1 / 2}`
converges to `1` if `η_t > 1 / 2` and to `0` if `η_t < 1 / 2`. -/
theorem tendsto_alphaTiltedProb_atTop {ηt : ℝ} (hηt : ηt ∈ Ioo (0 : ℝ) 1) (hne : ηt ≠ 1 / 2) :
    Tendsto (fun α : ℝ ↦ alphaTiltedProb α ηt) atTop (𝓝 (if 1 / 2 < ηt then 1 else 0)) := by
  have heq : (fun α : ℝ ↦ alphaTiltedProb α ηt) = fun α : ℝ ↦ Real.sigmoid (α * logit ηt) :=
    funext (alphaTiltedProb_eq_sigmoid_mul_logit hηt)
  rw [heq]
  split_ifs with hgt
  · have hpos : 0 < logit ηt := logit_pos_of_gt_half hgt hηt.2
    exact Real.tendsto_sigmoid_atTop.comp (tendsto_id.atTop_mul_const hpos)
  · have hlt : ηt < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) hne
    have hneg : logit ηt < 0 := logit_neg_of_lt_half hηt.1 hlt
    exact Real.tendsto_sigmoid_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)

/-- As `α → -∞`, the `α`-tilted probability `alphaTiltedProb α η_t` for `η_t ∈ (0, 1) \ {1 / 2}`
converges to `0` if `η_t > 1 / 2` and to `1` if `η_t < 1 / 2`. -/
theorem tendsto_alphaTiltedProb_atBot {ηt : ℝ} (hηt : ηt ∈ Ioo (0 : ℝ) 1) (hne : ηt ≠ 1 / 2) :
    Tendsto (fun α : ℝ ↦ alphaTiltedProb α ηt) atBot (𝓝 (if 1 / 2 < ηt then 0 else 1)) := by
  have heq : (fun α : ℝ ↦ alphaTiltedProb α ηt) = fun α : ℝ ↦ Real.sigmoid (α * logit ηt) :=
    funext (alphaTiltedProb_eq_sigmoid_mul_logit hηt)
  rw [heq]
  split_ifs with hgt
  · have hpos : 0 < logit ηt := logit_pos_of_gt_half hgt hηt.2
    exact Real.tendsto_sigmoid_atBot.comp (tendsto_id.atBot_mul_const hpos)
  · have hlt : ηt < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) hne
    have hneg : logit ηt < 0 := logit_neg_of_lt_half hηt.1 hlt
    exact Real.tendsto_sigmoid_atTop.comp (tendsto_id.atBot_mul_const_of_neg hneg)

/-- Because Bayes tilted estimates minimize over `[0, 1]`, `-1` never belongs to
`t_{ℓ^α}(η_t)` for any `α` and `η_t` (documenting that the extreme values at `α = ±∞` are
`0` and `1`, rather than `±1`). -/
theorem neg_one_notMem_bayesTiltedEstimate_alphaLoss (α : EReal) (ηt : ℝ) :
    (-1 : ℝ) ∉ (alphaLoss α).bayesTiltedEstimate ηt := by
  intro hmem
  have h0 := ((alphaLoss α).bayesTiltedEstimate_subset_Icc ηt hmem).1
  norm_num at h0

/-- Concrete evaluation `(alphaLoss ⊤).bayesTiltedEstimate (1 / 4) = {0}` confirming that the
`α = +∞` minimizer below `1 / 2` is `0` rather than `-1`. -/
theorem bayesTiltedEstimate_alphaLoss_top_quarter :
    (alphaLoss ⊤).bayesTiltedEstimate (1 / 4) = {0} :=
  bayesTiltedEstimate_alphaLoss_top_of_lt_half ⟨by norm_num, by norm_num⟩

/-- Concrete refutation `(alphaLoss ⊤).bayesTiltedEstimate (1 / 4) ≠ {-1}`. -/
theorem bayesTiltedEstimate_alphaLoss_top_quarter_ne_neg_one :
    (alphaLoss ⊤).bayesTiltedEstimate (1 / 4) ≠ {-1} := by
  intro h
  have hmem : (-1 : ℝ) ∈ (alphaLoss ⊤).bayesTiltedEstimate (1 / 4) := by
    rw [h]
    exact mem_singleton (-1 : ℝ)
  exact neg_one_notMem_bayesTiltedEstimate_alphaLoss ⊤ (1 / 4) hmem

/-! ### Section 4: Closed-form Bayes risk and canonical link derivative for `α > 1` -/

/-- Closed-form pointwise Bayes risk of `α`-loss for `α > 1` on `[0, 1]`:
`L̲^α(v) = αᶜ (1 - (v^α + (1 - v)^α)^{1 / α})`. -/
theorem bayesRisk_alphaLoss_of_one_lt {α v : ℝ} (hα : 1 < α) (hv : v ∈ Icc (0 : ℝ) 1) :
    (alphaLoss (α : EReal)).bayesRisk v =
      holderConj α * (1 - (v ^ α + (1 - v) ^ α) ^ α⁻¹) := by
  have hα0 : 0 < α := by linarith
  rcases hv.1.eq_or_lt with rfl | hv0
  · have hmin : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 0 →
        (alphaLoss (α : EReal)).pointwiseRisk 0 0 < (alphaLoss (α : EReal)).pointwiseRisk u 0 := by
      intro u hu hne
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hne.symm
      rw [CPELoss.pointwiseRisk_zero_right, CPELoss.pointwiseRisk_zero_right, alphaLoss_lossNeg,
        alphaLoss_lossNeg, sub_zero, ← alphaLoss_lossPos, ← alphaLoss_lossPos,
        lossPos_alphaLoss_one_eq_zero hα0]
      exact lossPos_alphaLoss_pos_of_lt_one hα0 (by linarith [hu.2]) (by linarith)
    rw [CPELoss.bayesRisk_def, bayesRiskEReal_eq_of_strict_min ⟨le_rfl, zero_le_one⟩ hmin,
      CPELoss.pointwiseRisk_zero_right, alphaLoss_lossNeg, sub_zero, ← alphaLoss_lossPos,
      lossPos_alphaLoss_one_eq_zero hα0, EReal.toReal_zero, Real.zero_rpow hα0.ne',
      Real.one_rpow, zero_add, Real.one_rpow, sub_self, mul_zero]
  rcases hv.2.eq_or_lt with rfl | hv1
  · have hmin : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 →
        (alphaLoss (α : EReal)).pointwiseRisk 1 1 < (alphaLoss (α : EReal)).pointwiseRisk u 1 := by
      intro u hu hne
      have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hne
      rw [CPELoss.pointwiseRisk_one_right, CPELoss.pointwiseRisk_one_right,
        lossPos_alphaLoss_one_eq_zero hα0]
      exact lossPos_alphaLoss_pos_of_lt_one hα0 hu.1 hu_lt
    rw [CPELoss.bayesRisk_def, bayesRiskEReal_eq_of_strict_min ⟨zero_le_one, le_rfl⟩ hmin,
      CPELoss.pointwiseRisk_one_right, lossPos_alphaLoss_one_eq_zero hα0, EReal.toReal_zero,
      Real.one_rpow, sub_self, Real.zero_rpow hα0.ne', add_zero, Real.one_rpow, sub_self, mul_zero]
  have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hv1⟩
  have hu₀ : alphaTiltedProb α v ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (alphaTiltedProb_mem_Ioo hv_Ioo α)
  rw [CPELoss.bayesRisk_def, bayesRiskEReal_eq_of_strict_min hu₀ fun u hu hne ↦
      strict_min_alphaLoss_pos hα0 hv_Ioo hu hne,
    pointwiseRisk_eq_alphaRiskReal_of_one_lt hα hu₀, EReal.toReal_coe]
  unfold alphaRiskReal
  set S : ℝ := v ^ α + (1 - v) ^ α
  have hv1' : 0 < 1 - v := sub_pos.mpr hv1
  have hS : 0 < S := add_pos (Real.rpow_pos_of_pos hv0 α) (Real.rpow_pos_of_pos hv1' α)
  have h1sub : 1 - alphaTiltedProb α v = (1 - v) ^ α / S := by
    rw [alphaTiltedProb_def]
    dsimp [S]
    field_simp
    ring
  have hterm1 : v * (alphaTiltedProb α v) ^ ((α - 1) / α) = v ^ α / S ^ ((α - 1) / α) := by
    rw [alphaTiltedProb_def]
    dsimp [S] at hS ⊢
    rw [Real.div_rpow (Real.rpow_nonneg hv0.le α) hS.le, ← Real.rpow_mul hv0.le,
      mul_div_cancel₀ _ hα0.ne', mul_div_assoc', ← Real.rpow_one_add' hv0.le]
    · congr 2
      ring
    · linarith
  have hterm2 : (1 - v) * (1 - alphaTiltedProb α v) ^ ((α - 1) / α) =
      (1 - v) ^ α / S ^ ((α - 1) / α) := by
    rw [h1sub, Real.div_rpow (Real.rpow_nonneg hv1'.le α) hS.le, ← Real.rpow_mul hv1'.le,
      mul_div_cancel₀ _ hα0.ne', mul_div_assoc', ← Real.rpow_one_add' hv1'.le]
    · congr 2
      ring
    · linarith
  have hsum : v * (alphaTiltedProb α v) ^ ((α - 1) / α) +
      (1 - v) * (1 - alphaTiltedProb α v) ^ ((α - 1) / α) = S ^ α⁻¹ := by
    rw [hterm1, hterm2, ← add_div]
    have hS1 : S / S ^ ((α - 1) / α) = S ^ (1 - (α - 1) / α) := by
      rw [Real.rpow_sub hS, Real.rpow_one]
    have hexp : 1 - (α - 1) / α = α⁻¹ := by
      field_simp
      ring
    dsimp [S] at hS1 ⊢
    rw [hS1, hexp]
  rw [holderConj_def]
  calc
    v * (α / (α - 1) * (1 - alphaTiltedProb α v ^ ((α - 1) / α))) +
        (1 - v) * (α / (α - 1) * (1 - (1 - alphaTiltedProb α v) ^ ((α - 1) / α)))
      = (α / (α - 1)) * (1 - (v * alphaTiltedProb α v ^ ((α - 1) / α) +
          (1 - v) * (1 - alphaTiltedProb α v) ^ ((α - 1) / α))) := by ring
    _ = α / (α - 1) * (1 - S ^ α⁻¹) := by rw [hsum]

private lemma hasDerivAt_bayesRiskFormula_of_one_lt {α v : ℝ}
    (hα : 1 < α) (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun w : ℝ ↦ holderConj α * (1 - (w ^ α + (1 - w) ^ α) ^ α⁻¹))
      (-holderConj α *
        ((alphaTiltedProb α v) ^ (holderConj α)⁻¹ -
          (1 - alphaTiltedProb α v) ^ (holderConj α)⁻¹)) v := by
  have hα0 : 0 < α := by linarith
  set S : ℝ := v ^ α + (1 - v) ^ α
  have hS : 0 < S := by
    by_cases hle : v ≤ 1 / 2
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hv.1 α)
        (Real.rpow_pos_of_pos (by linarith) α)
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) α)
        (Real.rpow_nonneg (sub_nonneg.mpr hv.2) α)
  have hd_w : HasDerivAt (fun w : ℝ ↦ w ^ α) (1 * α * v ^ (α - 1)) v :=
    (hasDerivAt_id v).rpow_const (Or.inr hα.le)
  have hd_1w : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ α) ((0 - 1) * α * (1 - v) ^ (α - 1)) v :=
    ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)).rpow_const (Or.inr hα.le)
  have hd_S := hd_w.fun_add hd_1w
  have hd_pow := hd_S.rpow_const (p := α⁻¹) (Or.inl hS.ne')
  have hd_tot := ((hasDerivAt_const v (1 : ℝ)).fun_sub hd_pow).const_mul (holderConj α)
  refine hd_tot.congr_deriv ?_
  have hconj_inv : (holderConj α)⁻¹ = (α - 1) / α := by
    rw [holderConj_def, inv_div]
  have hexp_neg : α⁻¹ - 1 = -((α - 1) / α) := by
    field_simp
    ring
  have hS_ne : v ^ α + (1 - v) ^ α ≠ 0 := hS.ne'
  have h1sub_tilt : 1 - alphaTiltedProb α v = (1 - v) ^ α / S := by
    rw [alphaTiltedProb_def]
    dsimp [S]
    field_simp [hS_ne]
    ring
  have ht1 : (alphaTiltedProb α v) ^ (holderConj α)⁻¹ = v ^ (α - 1) * S ^ (α⁻¹ - 1) := by
    rw [hconj_inv, alphaTiltedProb_def]
    dsimp [S] at hS ⊢
    rw [Real.div_rpow (Real.rpow_nonneg hv.1 α) hS.le,
      ← Real.rpow_mul hv.1, mul_div_cancel₀ _ hα0.ne', hexp_neg, Real.rpow_neg hS.le,
      div_eq_mul_inv]
  have ht2 : (1 - alphaTiltedProb α v) ^ (holderConj α)⁻¹ =
      (1 - v) ^ (α - 1) * S ^ (α⁻¹ - 1) := by
    have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
    rw [hconj_inv, h1sub_tilt, Real.div_rpow (Real.rpow_nonneg hv1 α) hS.le,
      ← Real.rpow_mul hv1, mul_div_cancel₀ _ hα0.ne', hexp_neg, Real.rpow_neg hS.le,
      div_eq_mul_inv]
  rw [ht1, ht2]
  dsimp [S]
  field_simp [hα0.ne']
  ring

/-- Canonical link derivative of the `α`-loss Bayes risk on `(0, 1)` for `α > 1`:
`(L̲^α)'(v) = -αᶜ (t_{ℓ^α}(v)^{1 / αᶜ} - (1 - t_{ℓ^α}(v))^{1 / αᶜ})`. -/
theorem hasDerivAt_bayesRisk_alphaLoss {α v : ℝ} (hα : 1 < α) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (alphaLoss (α : EReal)).bayesRisk
      (-holderConj α *
        ((alphaTiltedProb α v) ^ (holderConj α)⁻¹ -
          (1 - alphaTiltedProb α v) ^ (holderConj α)⁻¹)) v := by
  refine (hasDerivAt_bayesRiskFormula_of_one_lt hα (Ioo_subset_Icc_self hv)).congr_of_eventuallyEq
    ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
  exact bayesRisk_alphaLoss_of_one_lt hα (Ioo_subset_Icc_self hw)

/-- Derivative within `[0, 1]` of the `α`-loss Bayes risk at every `v ∈ [0, 1]` for `α > 1`. -/
theorem hasDerivWithinAt_bayesRisk_alphaLoss_Icc {α v : ℝ}
    (hα : 1 < α) (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (alphaLoss (α : EReal)).bayesRisk
      (-holderConj α *
        ((alphaTiltedProb α v) ^ (holderConj α)⁻¹ -
          (1 - alphaTiltedProb α v) ^ (holderConj α)⁻¹)) (Icc 0 1) v := by
  exact (hasDerivAt_bayesRiskFormula_of_one_lt hα hv).hasDerivWithinAt.congr
    (fun _ hw ↦ bayesRisk_alphaLoss_of_one_lt hα hw) (bayesRisk_alphaLoss_of_one_lt hα hv)

/-- Right-endpoint derivative within `[0, 1]` of `(alphaLoss α).bayesRisk` at `v = 0` for `α > 1`
equals `holderConj α`. -/
theorem hasDerivWithinAt_bayesRisk_alphaLoss_zero {α : ℝ} (hα : 1 < α) :
    HasDerivWithinAt (alphaLoss (α : EReal)).bayesRisk (holderConj α) (Icc 0 1) 0 := by
  have hα0 : 0 < α := by linarith
  have hconj_ne : (holderConj α)⁻¹ ≠ 0 := by
    rw [holderConj_def, inv_div]
    exact div_ne_zero (by linarith) hα0.ne'
  have htilt0 : alphaTiltedProb α 0 = 0 := by
    rw [alphaTiltedProb_def, Real.zero_rpow hα0.ne', sub_zero, Real.one_rpow, zero_add, div_one]
  convert hasDerivWithinAt_bayesRisk_alphaLoss_Icc hα ⟨le_rfl, zero_le_one⟩ using 1
  rw [htilt0, Real.zero_rpow hconj_ne, sub_zero, Real.one_rpow]
  ring

/-- Left-endpoint derivative within `[0, 1]` of `(alphaLoss α).bayesRisk` at `v = 1` for `α > 1`
equals `-holderConj α`. -/
theorem hasDerivWithinAt_bayesRisk_alphaLoss_one {α : ℝ} (hα : 1 < α) :
    HasDerivWithinAt (alphaLoss (α : EReal)).bayesRisk (-holderConj α) (Icc 0 1) 1 := by
  have hα0 : 0 < α := by linarith
  have hconj_ne : (holderConj α)⁻¹ ≠ 0 := by
    rw [holderConj_def, inv_div]
    exact div_ne_zero (by linarith) hα0.ne'
  have htilt1 : alphaTiltedProb α 1 = 1 := by
    rw [alphaTiltedProb_def, Real.one_rpow, sub_self, Real.zero_rpow hα0.ne', add_zero, div_one]
  convert hasDerivWithinAt_bayesRisk_alphaLoss_Icc hα ⟨zero_le_one, le_rfl⟩ using 1
  rw [htilt1, Real.one_rpow, sub_self, Real.zero_rpow hconj_ne]
  ring

/-! ### Section 5: Explicit untwisting hyperparameter, twist-properness, and Bayes blunting -/

/-- For interior posteriors `η_c, η_t ∈ (0, 1)` with `η_t ≠ 1 / 2`, the `α`-tilted probability at
`α* = ι(η_c) / ι(η_t)` recovers the clean posterior `η_c`. -/
theorem alphaTiltedProb_div_logit {ηc ηt : ℝ}
    (hηc : ηc ∈ Ioo (0 : ℝ) 1) (hηt : ηt ∈ Ioo (0 : ℝ) 1) (hηt_ne : ηt ≠ 1 / 2) :
    alphaTiltedProb (logit ηc / logit ηt) ηt = ηc := by
  have hlogit_ne : logit ηt ≠ 0 := (logit_eq_zero_iff hηt).not.mpr hηt_ne
  rw [alphaTiltedProb_eq_sigmoid_mul_logit hηt, div_mul_cancel₀ _ hlogit_ne, sigmoid_logit hηc]

/-- When `η_c, η_t ∈ (0, 1) \ {1 / 2}`, the Bayes tilted estimate of `alphaLoss (ι(η_c) / ι(η_t))`
at `η_t` is the singleton `{η_c}`. -/
theorem bayesTiltedEstimate_alphaLoss_div_logit {ηc ηt : ℝ}
    (hηc : ηc ∈ Ioo (0 : ℝ) 1) (hηt : ηt ∈ Ioo (0 : ℝ) 1)
    (hηc_ne : ηc ≠ 1 / 2) (hηt_ne : ηt ≠ 1 / 2) :
    (alphaLoss ((logit ηc / logit ηt : ℝ) : EReal)).bayesTiltedEstimate ηt = {ηc} := by
  have hc0 : logit ηc ≠ 0 := (logit_eq_zero_iff hηc).not.mpr hηc_ne
  have ht0 : logit ηt ≠ 0 := (logit_eq_zero_iff hηt).not.mpr hηt_ne
  rw [bayesTiltedEstimate_alphaLoss_coe (div_ne_zero hc0 ht0) hηt,
    alphaTiltedProb_div_logit hηc hηt hηt_ne]

/-- For every interior clean posterior `η_c ∈ (0, 1)` and informative twisted posterior
`η_t ∈ (0, 1) \ {1 / 2}`, `η_c` belongs to the Bayes tilted estimate of `alphaLoss α*` at `η_t`
with `α* = ι(η_c) / ι(η_t)`. -/
theorem mem_bayesTiltedEstimate_alphaLoss_div_logit {ηc ηt : ℝ}
    (hηc : ηc ∈ Ioo (0 : ℝ) 1) (hηt : ηt ∈ Ioo (0 : ℝ) 1) (hηt_ne : ηt ≠ 1 / 2) :
    ηc ∈ (alphaLoss ((logit ηc / logit ηt : ℝ) : EReal)).bayesTiltedEstimate ηt := by
  rcases eq_or_ne ηc (1 / 2) with rfl | hηc_ne
  · rw [logit_half, zero_div, EReal.coe_zero, bayesTiltedEstimate_alphaLoss_zero]
    exact Ioo_subset_Icc_self hηc
  · rw [bayesTiltedEstimate_alphaLoss_div_logit hηc hηt hηc_ne hηt_ne]
    exact mem_singleton ηc

/-- The extended `α`-loss family on `[-∞, +∞]` is twist-proper across all clean and twisted
posteriors `η_c, η_t ∈ [0, 1]`, realized on `(0, 1)` (`η_t ≠ 1 / 2`) by `α* = ι(η_c) / ι(η_t)`
and on the boundary/midpoint cases by `{0, 1, -1, +∞, -∞}`. -/
theorem isTwistProper_alphaLoss : IsTwistProper alphaLoss := by
  rw [isTwistProper_iff]
  intro ηc hηc ηt hηt
  by_cases hηt_half : ηt = 1 / 2
  · refine ⟨⊤, ?_⟩
    rw [hηt_half, bayesTiltedEstimate_alphaLoss_top_half]
    exact hηc
  rcases hηt.1.eq_or_lt with rfl | hηt0
  · rcases hηc.1.eq_or_lt with rfl | hηc0
    · exact ⟨1, by rw [bayesTiltedEstimate_alphaLoss_one ⟨le_rfl, zero_le_one⟩]; simp⟩
    rcases hηc.2.eq_or_lt with rfl | hηc1
    · refine ⟨((-1 : ℝ) : EReal), ?_⟩
      rw [bayesTiltedEstimate_alphaLoss_neg_zero (by norm_num)]
      exact mem_singleton 1
    · exact ⟨0, by rw [bayesTiltedEstimate_alphaLoss_zero]; exact hηc⟩
  rcases hηt.2.eq_or_lt with rfl | hηt1
  · rcases hηc.1.eq_or_lt with rfl | hηc0
    · refine ⟨((-1 : ℝ) : EReal), ?_⟩
      rw [bayesTiltedEstimate_alphaLoss_neg_one (by norm_num)]
      exact mem_singleton 0
    rcases hηc.2.eq_or_lt with rfl | hηc1
    · exact ⟨1, by rw [bayesTiltedEstimate_alphaLoss_one ⟨zero_le_one, le_rfl⟩]; simp⟩
    · exact ⟨0, by rw [bayesTiltedEstimate_alphaLoss_zero]; exact hηc⟩
  have hηt_Ioo : ηt ∈ Ioo (0 : ℝ) 1 := ⟨hηt0, hηt1⟩
  rcases hηc.1.eq_or_lt with rfl | hηc0
  · rcases lt_or_gt_of_ne hηt_half with hlt | hgt
    · refine ⟨⊤, ?_⟩
      rw [bayesTiltedEstimate_alphaLoss_top_of_lt_half ⟨hηt0.le, hlt⟩]
      exact mem_singleton 0
    · refine ⟨⊥, ?_⟩
      rw [bayesTiltedEstimate_alphaLoss_bot_of_gt_half ⟨hgt, hηt1.le⟩]
      exact mem_singleton 0
  rcases hηc.2.eq_or_lt with rfl | hηc1
  · rcases lt_or_gt_of_ne hηt_half with hlt | hgt
    · refine ⟨⊥, ?_⟩
      rw [bayesTiltedEstimate_alphaLoss_bot_of_lt_half ⟨hηt0.le, hlt⟩]
      exact mem_singleton 1
    · refine ⟨⊤, ?_⟩
      rw [bayesTiltedEstimate_alphaLoss_top_of_gt_half ⟨hgt, hηt1.le⟩]
      exact mem_singleton 1
  exact ⟨((logit ηc / logit ηt : ℝ) : EReal),
    mem_bayesTiltedEstimate_alphaLoss_div_logit ⟨hηc0, hηc1⟩ hηt_Ioo hηt_half⟩

/-- Under any pointwise Bayes blunting twist with `η_c, η_t ∈ (0, 1)` and `η_t ≠ 1 / 2`, the
untwisting parameter `α* = ι(η_c) / ι(η_t)` satisfies `α* ≥ 1`. -/
theorem one_le_div_logit_of_isBayesBlunting {ηc ηt : ℝ}
    (hηc : ηc ∈ Ioo (0 : ℝ) 1) (hηt : ηt ∈ Ioo (0 : ℝ) 1)
    (hηt_ne : ηt ≠ 1 / 2) (hblunt : IsBayesBlunting ηc ηt) :
    1 ≤ logit ηc / logit ηt := by
  rw [isBayesBlunting_iff] at hblunt
  rcases hblunt with ⟨hcle, htle⟩ | ⟨htge, hcge⟩
  · have htlt : ηt < 1 / 2 := lt_of_le_of_ne htle hηt_ne
    have hneg : logit ηt < 0 := logit_neg_of_lt_half hηt.1 htlt
    have hmono : logit ηc ≤ logit ηt := strictMonoOn_logit.monotoneOn hηc hηt hcle
    rw [le_div_iff_of_neg hneg, one_mul]
    exact hmono
  · have htgt : 1 / 2 < ηt := lt_of_le_of_ne htge hηt_ne.symm
    have hpos : 0 < logit ηt := logit_pos_of_gt_half htgt hηt.2
    have hmono : logit ηt ≤ logit ηc := strictMonoOn_logit.monotoneOn hηt hηc hcge
    exact (one_le_div hpos).mpr hmono

/-- Under any interior strictly Bayes blunting twist with `η_c, η_t ∈ (0, 1)`, the untwisting
parameter `α* = ι(η_c) / ι(η_t)` satisfies `α* > 1`. -/
theorem one_lt_div_logit_of_isInteriorStrictlyBayesBlunting {ηc ηt : ℝ}
    (hηc : ηc ∈ Ioo (0 : ℝ) 1) (hηt : ηt ∈ Ioo (0 : ℝ) 1)
    (hblunt : IsInteriorStrictlyBayesBlunting ηc ηt) :
    1 < logit ηc / logit ηt := by
  rw [isInteriorStrictlyBayesBlunting_iff] at hblunt
  rcases hblunt with ⟨hclt, htlt⟩ | ⟨htgt, hcgt⟩
  · have hneg : logit ηt < 0 := logit_neg_of_lt_half hηt.1 htlt
    have hlt : logit ηc < logit ηt := strictMonoOn_logit hηc hηt hclt
    rw [lt_div_iff_of_neg hneg, one_mul]
    exact hlt
  · have hpos : 0 < logit ηt := logit_pos_of_gt_half htgt hηt.2
    have hlt : logit ηt < logit ηc := strictMonoOn_logit hηt hηc hcgt
    exact (one_lt_div hpos).mpr hlt

end Papers.arxiv_2106_09920
