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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2106_09920.Defs
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Convex Duality, Bayes Tilted Estimates, and Symmetric Label Noise for CPE Losses

This module proves the general properties of class-probability estimation (CPE) losses,
their Bayes risk and convex-conjugate surrogate losses, their set-valued Bayes tilted estimates,
and symmetric label noise twists from Sypherd, Nock, and Sankar, *Being Properly Improper*
(`arXiv:2106.09920v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_09920.CPELoss.bayesRiskEReal_ne_bot`,
  `Papers.arxiv_2106_09920.CPELoss.bayesRiskEReal_ne_top`,
  `Papers.arxiv_2106_09920.CPELoss.coe_bayesRisk`,
  `Papers.arxiv_2106_09920.CPELoss.bayesRiskEReal_eq_iInf_Ioo`,
  `Papers.arxiv_2106_09920.CPELoss.bayesTiltedEstimate_nonempty`: finiteness, dense interior
  representation, and attainment of the pointwise Bayes risk for well-behaved CPE losses.
* `Papers.arxiv_2106_09920.CPELoss.concaveOn_bayesRisk`,
  `Papers.arxiv_2106_09920.CPELoss.continuousOn_bayesRisk`,
  `Papers.arxiv_2106_09920.CPELoss.abs_bayesRisk_sub_le`,
  `Papers.arxiv_2106_09920.CPELoss.convexOn_surrogateLoss`,
  `Papers.arxiv_2106_09920.CPELoss.continuous_surrogateLoss`,
  `Papers.arxiv_2106_09920.CPELoss.antitone_surrogateLoss`,
  `Papers.arxiv_2106_09920.CPELoss.coe_surrogateLoss_eq_fenchelConjugate`: concavity and
  continuity of the Bayes risk, convexity, continuity, and antitonicity of the surrogate loss,
  and equivalence with the Legendre-Fenchel conjugate on `EReal`.
* `Papers.arxiv_2106_09920.CPELoss.existsUnique_mem_bayesTiltedEstimate_ofReal`,
  `Papers.arxiv_2106_09920.CPELoss.ncard_bayesTiltedEstimate_ofReal_eq_one`,
  `Papers.arxiv_2106_09920.CPELoss.ncard_bayesTiltedEstimate_eq_one`: singleton Bayes tilted
  estimates under strict convexity of the partial losses.
* `Papers.arxiv_2106_09920.SetLe`,
  `Papers.arxiv_2106_09920.CPELoss.bayesTiltedEstimate_inter_subset`,
  `Papers.arxiv_2106_09920.CPELoss.bayesTiltedEstimate_setLe`,
  `Papers.arxiv_2106_09920.CPELoss.bayesTiltedEstimate_one_sub`,
  `Papers.arxiv_2106_09920.CPELoss.bayesTiltedEstimate_one_sub_pointwise`,
  `Papers.arxiv_2106_09920.CPELoss.zero_mem_bayesTiltedEstimate_zero`,
  `Papers.arxiv_2106_09920.CPELoss.one_mem_bayesTiltedEstimate_one`,
  `Papers.arxiv_2106_09920.CPELoss.hasDerivAt_bayesRisk_ofReal`,
  `Papers.arxiv_2106_09920.CPELoss.deriv_tilt_mul_deriv_sub_nonpos`,
  `Papers.arxiv_2106_09920.CPELoss.deriv_lossPos_le_deriv_lossNeg_iff`,
  `Papers.arxiv_2106_09920.counterexample_proptilt_caseD`,
  `Papers.arxiv_2106_09920.exists_strictMono_nonSingleton_bayesTiltedEstimate`: set-valued
  monotonicity, symmetry, extreme-value properness, envelope differentiation, second-order
  monotonicity characterization, smooth stationary-point counterexample, and non-singleton
  strictly monotone example for Bayes tilted estimates.
* `Papers.arxiv_2106_09920.slnPosterior_mem_Icc`,
  `Papers.arxiv_2106_09920.isBayesBlunting_slnPosterior`,
  `Papers.arxiv_2106_09920.isStrictlyBayesBlunting_slnPosterior`,
  `Papers.arxiv_2106_09920.isInteriorStrictlyBayesBlunting_slnPosterior`: Bayes blunting
  properties of symmetric label noise.

## Source correspondence

* Section 3 (Lemma 1, `main.tex:309–311`, and Appendix A.1, `main.tex:957–985`):
  `concaveOn_bayesRisk`, `continuousOn_bayesRisk`, `abs_bayesRisk_sub_le`,
  `convexOn_surrogateLoss`, `continuous_surrogateLoss`, `antitone_surrogateLoss`,
  `coe_surrogateLoss_eq_fenchelConjugate`.
* Section 4: `existsUnique_mem_bayesTiltedEstimate_ofReal`,
  `ncard_bayesTiltedEstimate_ofReal_eq_one`, `ncard_bayesTiltedEstimate_eq_one`.
* Section 4: `slnPosterior_mem_Icc`, `isBayesBlunting_slnPosterior`,
  `isStrictlyBayesBlunting_slnPosterior`, `isInteriorStrictlyBayesBlunting_slnPosterior`.
* Appendix A.2 (Lemma 12, `main.tex:994–1000`, and closing remark, `main.tex:1061–1062`):
  `SetLe`, `bayesTiltedEstimate_inter_subset`, `bayesTiltedEstimate_setLe`,
  `bayesTiltedEstimate_one_sub`, `bayesTiltedEstimate_one_sub_pointwise`,
  `zero_mem_bayesTiltedEstimate_zero`, `one_mem_bayesTiltedEstimate_one`,
  `hasDerivAt_bayesRisk_ofReal`, `deriv_tilt_mul_deriv_sub_nonpos`,
  `deriv_lossPos_le_deriv_lossNeg_iff`, `counterexample_proptilt_caseD`,
  `exists_strictMono_nonSingleton_bayesTiltedEstimate`.
-/

public section

namespace Papers.arxiv_2106_09920

open Filter Set Topology
open scoped Pointwise

/-- Set-valued ordering `A ≤ B` on subsets of `ℝ`, requiring every element of `A` to be bounded
above by at least one element of `B`. -/
def SetLe (A B : Set ℝ) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, a ≤ b

/-- Unfolding characterization of the set-valued order `SetLe`. -/
@[simp]
lemma setLe_iff (A B : Set ℝ) :
    SetLe A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := by rfl

namespace CPELoss

/-! ### Well-behaved CPE loss finiteness, interior representation, and attainment -/

private lemma coe_mul_ne_bot_of_nonneg {r : ℝ} (hr : 0 ≤ r) {x : EReal} (hx : x ≠ ⊥) :
    (r : EReal) * x ≠ ⊥ := by
  induction x with
  | bot => exact (hx rfl).elim
  | coe y => exact mod_cast EReal.coe_ne_bot (r * y)
  | top =>
    rcases eq_or_lt_of_le hr with rfl | hpos
    · simp
    · simp [EReal.coe_mul_top_of_pos hpos]

/-- For a well-behaved CPE loss and ground truth `v ∈ [0, 1]`, the conditional risk `L(u, v)`
never takes the value `-∞` on `u ∈ [0, 1]`. -/
lemma pointwiseRisk_ne_bot {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ℓ.pointwiseRisk u v ≠ ⊥ := by
  obtain ⟨_, _, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  have hp : (v : EReal) * ℓ.lossPos u ≠ ⊥ :=
    coe_mul_ne_bot_of_nonneg hv.1 (hnb u hu).1
  have hn : ((1 - v : ℝ) : EReal) * ℓ.lossNeg u ≠ ⊥ :=
    coe_mul_ne_bot_of_nonneg (sub_nonneg.mpr hv.2) (hnb u hu).2
  rw [pointwiseRisk_def]
  intro hbot
  rcases EReal.add_eq_bot_iff.mp hbot with h | h
  · exact hp h
  · exact hn h

/-- On the open unit interval `u ∈ (0, 1)`, the conditional risk of a well-behaved CPE loss is
a finite real affine combination of `(ℓ.lossPos u).toReal` and `(ℓ.lossNeg u).toReal`. -/
lemma pointwiseRisk_eq_coe_of_mem_Ioo {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    ℓ.pointwiseRisk u v =
      ((v * (ℓ.lossPos u).toReal + (1 - v) * (ℓ.lossNeg u).toReal : ℝ) : EReal) := by
  obtain ⟨_, _, hnb, hnt⟩ := (isWellBehaved_iff ℓ).mp hℓ
  have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hp : ℓ.lossPos u = ((ℓ.lossPos u).toReal : EReal) :=
    (EReal.coe_toReal (hnt u hu).1 (hnb u hu_cc).1).symm
  have hn : ℓ.lossNeg u = ((ℓ.lossNeg u).toReal : EReal) :=
    (EReal.coe_toReal (hnt u hu).2 (hnb u hu_cc).2).symm
  rw [pointwiseRisk_def, hp, hn]
  simp [EReal.coe_add, EReal.coe_mul]

/-- For a well-behaved CPE loss and fixed `v ∈ [0, 1]`, the map `u ↦ L(u, v)` is continuous on
`[0, 1]`. -/
lemma continuousOn_pointwiseRisk_left {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ ℓ.pointwiseRisk u v) (Icc 0 1) := by
  obtain ⟨hc1, hc2, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  intro u hu
  rw [ContinuousWithinAt]
  have h1 : Tendsto (fun w ↦ (v : EReal) * ℓ.lossPos w) (𝓝[Icc 0 1] u)
      (𝓝 ((v : EReal) * ℓ.lossPos u)) :=
    EReal.Tendsto.const_mul (hc1 u hu) (.inl (EReal.coe_ne_bot v)) (.inl (EReal.coe_ne_top v))
  have h2 : Tendsto (fun w ↦ ((1 - v : ℝ) : EReal) * ℓ.lossNeg w) (𝓝[Icc 0 1] u)
      (𝓝 (((1 - v : ℝ) : EReal) * ℓ.lossNeg u)) :=
    EReal.Tendsto.const_mul (hc2 u hu)
      (.inl (EReal.coe_ne_bot (1 - v))) (.inl (EReal.coe_ne_top (1 - v)))
  have hp : (v : EReal) * ℓ.lossPos u ≠ ⊥ :=
    coe_mul_ne_bot_of_nonneg hv.1 (hnb u hu).1
  have hn : ((1 - v : ℝ) : EReal) * ℓ.lossNeg u ≠ ⊥ :=
    coe_mul_ne_bot_of_nonneg (sub_nonneg.mpr hv.2) (hnb u hu).2
  have hadd := (EReal.continuousAt_add (p := ((v : EReal) * ℓ.lossPos u,
    ((1 - v : ℝ) : EReal) * ℓ.lossNeg u)) (.inr hn) (.inl hp)).tendsto.comp (h1.prodMk_nhds h2)
  simpa only [Function.comp_def, pointwiseRisk_def] using hadd

/-- For every well-behaved CPE loss and ground truth `v ∈ [0, 1]`, the Bayes tilted estimate
`t_ℓ(v)` is nonempty. -/
theorem bayesTiltedEstimate_nonempty {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    (ℓ.bayesTiltedEstimate v).Nonempty := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuousOn_pointwiseRisk_left hℓ hv)
  refine ⟨u₀, ?_⟩
  rw [mem_bayesTiltedEstimate_iff]
  refine ⟨hu₀, le_antisymm ?_ ?_⟩
  · rw [bayesRiskEReal_def]
    exact le_iInf₂ fun u hu ↦ hmin hu
  · rw [bayesRiskEReal_def]
    exact iInf₂_le u₀ hu₀

/-- For a well-behaved CPE loss and `v ∈ [0, 1]`, the extended-real Bayes risk is not `-∞`. -/
theorem bayesRiskEReal_ne_bot {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ℓ.bayesRiskEReal v ≠ ⊥ := by
  obtain ⟨u₀, hu₀⟩ := bayesTiltedEstimate_nonempty hℓ hv
  rw [mem_bayesTiltedEstimate_iff] at hu₀
  rw [← hu₀.2]
  exact pointwiseRisk_ne_bot hℓ hu₀.1 hv

/-- For a well-behaved CPE loss and `v ∈ [0, 1]`, the extended-real Bayes risk is not `+∞`. -/
theorem bayesRiskEReal_ne_top {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (_hv : v ∈ Icc (0 : ℝ) 1) :
    ℓ.bayesRiskEReal v ≠ ⊤ := by
  have hhalf_oo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_cc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hhalf_oo
  have hle : ℓ.bayesRiskEReal v ≤ ℓ.pointwiseRisk (1 / 2) v := by
    rw [bayesRiskEReal_def]
    exact iInf₂_le (1 / 2) hhalf_cc
  rw [pointwiseRisk_eq_coe_of_mem_Ioo hℓ hhalf_oo v] at hle
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Coercing `ℓ.bayesRisk v` back to `EReal` recovers `ℓ.bayesRiskEReal v` for `v ∈ [0, 1]`. -/
theorem coe_bayesRisk {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    (ℓ.bayesRisk v : EReal) = ℓ.bayesRiskEReal v := by
  rw [bayesRisk_def]
  exact EReal.coe_toReal (bayesRiskEReal_ne_top hℓ hv) (bayesRiskEReal_ne_bot hℓ hv)

/-- For a well-behaved CPE loss and `v ∈ [0, 1]`, the Bayes risk infimum over `[0, 1]` coincides
with the infimum over the dense interior `(0, 1)`. -/
theorem bayesRiskEReal_eq_iInf_Ioo {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ℓ.bayesRiskEReal v = ⨅ u ∈ Ioo (0 : ℝ) 1, ℓ.pointwiseRisk u v := by
  rw [bayesRiskEReal_def]
  refine le_antisymm (biInf_mono Ioo_subset_Icc_self) ?_
  refine le_iInf₂ fun u hu ↦ ?_
  have hcl : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo (zero_ne_one' ℝ)]
  have hnebot : (𝓝[Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hcont : Tendsto (fun w ↦ ℓ.pointwiseRisk w v) (𝓝[Ioo (0 : ℝ) 1] u)
      (𝓝 (ℓ.pointwiseRisk u v)) :=
    (continuousOn_pointwiseRisk_left hℓ hv u hu).mono_left
      (nhdsWithin_mono u Ioo_subset_Icc_self)
  refine ge_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact iInf₂_le w hw

/-! ### Concavity and continuity of Bayes risk and duality of the surrogate loss -/

private lemma le_bayesRisk_iff_forall_Ioo {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    c ≤ ℓ.bayesRisk v ↔
      ∀ u ∈ Ioo (0 : ℝ) 1,
        c ≤ v * (ℓ.lossPos u).toReal + (1 - v) * (ℓ.lossNeg u).toReal := by
  rw [← EReal.coe_le_coe_iff, coe_bayesRisk hℓ hv, bayesRiskEReal_eq_iInf_Ioo hℓ hv, le_iInf₂_iff]
  refine forall₂_congr fun u hu ↦ ?_
  rw [pointwiseRisk_eq_coe_of_mem_Ioo hℓ hu v, EReal.coe_le_coe_iff]

/-- For a well-behaved CPE loss, the pointwise Bayes risk `L̲` is concave on `[0, 1]`. -/
theorem concaveOn_bayesRisk {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) :
    ConcaveOn ℝ (Icc 0 1) ℓ.bayesRisk := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  rw [le_bayesRisk_iff_forall_Ioo hℓ hxy]
  intro u hu
  have h1 : ℓ.bayesRisk x ≤ x * (ℓ.lossPos u).toReal + (1 - x) * (ℓ.lossNeg u).toReal :=
    (le_bayesRisk_iff_forall_Ioo hℓ hx (ℓ.bayesRisk x)).mp le_rfl u hu
  have h2 : ℓ.bayesRisk y ≤ y * (ℓ.lossPos u).toReal + (1 - y) * (ℓ.lossNeg u).toReal :=
    (le_bayesRisk_iff_forall_Ioo hℓ hy (ℓ.bayesRisk y)).mp le_rfl u hu
  simp only [smul_eq_mul]
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  have hcomb : a * (x * (ℓ.lossPos u).toReal + (1 - x) * (ℓ.lossNeg u).toReal) +
      b * (y * (ℓ.lossPos u).toReal + (1 - y) * (ℓ.lossNeg u).toReal) =
        (a * x + b * y) * (ℓ.lossPos u).toReal +
          (1 - (a * x + b * y)) * (ℓ.lossNeg u).toReal := by
    calc a * (x * (ℓ.lossPos u).toReal + (1 - x) * (ℓ.lossNeg u).toReal) +
          b * (y * (ℓ.lossPos u).toReal + (1 - y) * (ℓ.lossNeg u).toReal)
      _ = (a * x + b * y) * (ℓ.lossPos u).toReal +
            ((a + b) - (a * x + b * y)) * (ℓ.lossNeg u).toReal := by ring
      _ = (a * x + b * y) * (ℓ.lossPos u).toReal +
            (1 - (a * x + b * y)) * (ℓ.lossNeg u).toReal := by rw [hab]
  linarith

/-- For a well-behaved CPE loss, the pointwise Bayes risk `L̲` is continuous on `[0, 1]`. -/
theorem continuousOn_bayesRisk {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) :
    ContinuousOn ℓ.bayesRisk (Icc 0 1) := by
  have hconc := concaveOn_bayesRisk hℓ
  intro v₀ hv₀
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    have hline_cont : Continuous (fun v : ℝ ↦ (1 - v) * ℓ.bayesRisk 0 + v * ℓ.bayesRisk 1) := by
      fun_prop
    have hline : Tendsto (fun v : ℝ ↦ (1 - v) * ℓ.bayesRisk 0 + v * ℓ.bayesRisk 1)
        (𝓝[Icc 0 1] v₀) (𝓝 ((1 - v₀) * ℓ.bayesRisk 0 + v₀ * ℓ.bayesRisk 1)) :=
      hline_cont.continuousWithinAt
    rcases eq_or_lt_of_le hv₀.1 with rfl | hv₀_pos
    · have ha' : a < (1 - 0) * ℓ.bayesRisk 0 + 0 * ℓ.bayesRisk 1 := by simpa using ha
      filter_upwards [hline.eventually (lt_mem_nhds ha'), self_mem_nhdsWithin] with v hv_lt hv_mem
      have hsec : (1 - v) * ℓ.bayesRisk 0 + v * ℓ.bayesRisk 1 ≤ ℓ.bayesRisk v := by
        have := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          (sub_nonneg.mpr hv_mem.2) hv_mem.1 (by ring)
        simpa [smul_eq_mul] using this
      exact hv_lt.trans_le hsec
    · rcases eq_or_lt_of_le hv₀.2 with rfl | hv₀_lt
      · have ha' : a < (1 - 1) * ℓ.bayesRisk 0 + 1 * ℓ.bayesRisk 1 := by simpa using ha
        filter_upwards [hline.eventually (lt_mem_nhds ha'), self_mem_nhdsWithin] with v hv_lt hv_mem
        have hsec : (1 - v) * ℓ.bayesRisk 0 + v * ℓ.bayesRisk 1 ≤ ℓ.bayesRisk v := by
          have := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
            (sub_nonneg.mpr hv_mem.2) hv_mem.1 (by ring)
          simpa [smul_eq_mul] using this
        exact hv_lt.trans_le hsec
      · have hint : v₀ ∈ interior (Icc (0 : ℝ) 1) := by
          rw [interior_Icc]
          exact ⟨hv₀_pos, hv₀_lt⟩
        have hnhds : interior (Icc (0 : ℝ) 1) ∈ 𝓝 v₀ := by
          rw [interior_Icc]
          exact Ioo_mem_nhds hv₀_pos hv₀_lt
        have hcont_at : ContinuousAt ℓ.bayesRisk v₀ :=
          (hconc.continuousOn_interior v₀ hint).continuousAt hnhds
        exact hcont_at.continuousWithinAt.eventually (lt_mem_nhds ha)
  · intro b hb
    have hnot : ¬ b ≤ ℓ.bayesRisk v₀ := not_le.mpr hb
    rw [le_bayesRisk_iff_forall_Ioo hℓ hv₀ b] at hnot
    push Not at hnot
    obtain ⟨u, hu, hub⟩ := hnot
    have haff :
        Continuous (fun v : ℝ ↦ v * (ℓ.lossPos u).toReal + (1 - v) * (ℓ.lossNeg u).toReal) := by
      fun_prop
    filter_upwards [haff.continuousWithinAt.eventually (gt_mem_nhds hub),
      self_mem_nhdsWithin] with v hv_lt hv_mem
    have hle : ℓ.bayesRisk v ≤ v * (ℓ.lossPos u).toReal + (1 - v) * (ℓ.lossNeg u).toReal :=
      (le_bayesRisk_iff_forall_Ioo hℓ hv_mem (ℓ.bayesRisk v)).mp le_rfl u hu
    exact hle.trans_lt hv_lt

private lemma lossPos_ne_top_of_mem_bayesTiltedEstimate {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved)
    {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hv0 : 0 < v) (hu : u ∈ ℓ.bayesTiltedEstimate v) :
    ℓ.lossPos u ≠ ⊤ := by
  obtain ⟨hu_cc, hu_eq⟩ := (mem_bayesTiltedEstimate_iff ℓ v u).mp hu
  obtain ⟨_, _, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  intro htop
  have hnt := bayesRiskEReal_ne_top hℓ hv
  rw [← hu_eq, pointwiseRisk_def, htop, EReal.coe_mul_top_of_pos hv0] at hnt
  have hn : ((1 - v : ℝ) : EReal) * ℓ.lossNeg u ≠ ⊥ :=
    coe_mul_ne_bot_of_nonneg (sub_nonneg.mpr hv.2) (hnb u hu_cc).2
  exact hnt (EReal.top_add_of_ne_bot hn)

private lemma lossNeg_ne_top_of_mem_bayesTiltedEstimate {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved)
    {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hv1 : v < 1) (hu : u ∈ ℓ.bayesTiltedEstimate v) :
    ℓ.lossNeg u ≠ ⊤ := by
  obtain ⟨hu_cc, hu_eq⟩ := (mem_bayesTiltedEstimate_iff ℓ v u).mp hu
  obtain ⟨_, _, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  intro htop
  have hnt := bayesRiskEReal_ne_top hℓ hv
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  rw [← hu_eq, pointwiseRisk_def, htop, EReal.coe_mul_top_of_pos h1v] at hnt
  have hp : (v : EReal) * ℓ.lossPos u ≠ ⊥ :=
    coe_mul_ne_bot_of_nonneg hv.1 (hnb u hu_cc).1
  rw [add_comm] at hnt
  exact hnt (EReal.top_add_of_ne_bot hp)

private lemma bayesRisk_eq_of_mem_bayesTiltedEstimate {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved)
    {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hu : u ∈ ℓ.bayesTiltedEstimate v)
    (hp : ℓ.lossPos u ≠ ⊤) (hn : ℓ.lossNeg u ≠ ⊤) :
    ℓ.bayesRisk v = v * (ℓ.lossPos u).toReal + (1 - v) * (ℓ.lossNeg u).toReal := by
  have hcoe := coe_bayesRisk hℓ hv
  obtain ⟨hu_cc, hu_eq⟩ := (mem_bayesTiltedEstimate_iff ℓ v u).mp hu
  obtain ⟨_, _, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  have hpeq : ℓ.lossPos u = ((ℓ.lossPos u).toReal : EReal) :=
    (EReal.coe_toReal hp (hnb u hu_cc).1).symm
  have hneq : ℓ.lossNeg u = ((ℓ.lossNeg u).toReal : EReal) :=
    (EReal.coe_toReal hn (hnb u hu_cc).2).symm
  rw [← hu_eq, pointwiseRisk_def, hpeq, hneq] at hcoe
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hcoe
  exact hcoe

/-- Local Lipschitz bound on the Bayes risk difference between interior probabilities
`a, u ∈ (0, 1)` in terms of tilted estimates `a_star ∈ t_ℓ(a)` and `u_star ∈ t_ℓ(u)`. -/
theorem abs_bayesRisk_sub_le {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) {a u a_star u_star : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (ha_star : a_star ∈ ℓ.bayesTiltedEstimate a)
    (hu_star : u_star ∈ ℓ.bayesTiltedEstimate u) :
    |ℓ.bayesRisk a - ℓ.bayesRisk u| ≤
      max |(ℓ.lossPos a_star).toReal - (ℓ.lossNeg a_star).toReal|
        |(ℓ.lossPos u_star).toReal - (ℓ.lossNeg u_star).toReal| * |a - u| := by
  have ha_cc : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
  have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have ha_star_cc : a_star ∈ Icc (0 : ℝ) 1 := bayesTiltedEstimate_subset_Icc ℓ a ha_star
  have hu_star_cc : u_star ∈ Icc (0 : ℝ) 1 := bayesTiltedEstimate_subset_Icc ℓ u hu_star
  obtain ⟨_, _, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  have hpa : ℓ.lossPos a_star ≠ ⊤ :=
    lossPos_ne_top_of_mem_bayesTiltedEstimate hℓ ha_cc ha.1 ha_star
  have hna : ℓ.lossNeg a_star ≠ ⊤ :=
    lossNeg_ne_top_of_mem_bayesTiltedEstimate hℓ ha_cc ha.2 ha_star
  have hpu : ℓ.lossPos u_star ≠ ⊤ :=
    lossPos_ne_top_of_mem_bayesTiltedEstimate hℓ hu_cc hu.1 hu_star
  have hnu : ℓ.lossNeg u_star ≠ ⊤ :=
    lossNeg_ne_top_of_mem_bayesTiltedEstimate hℓ hu_cc hu.2 hu_star
  have hLa := bayesRisk_eq_of_mem_bayesTiltedEstimate hℓ ha_cc ha_star hpa hna
  have hLu := bayesRisk_eq_of_mem_bayesTiltedEstimate hℓ hu_cc hu_star hpu hnu
  have hub_u : ℓ.bayesRisk u ≤
      u * (ℓ.lossPos a_star).toReal + (1 - u) * (ℓ.lossNeg a_star).toReal := by
    have hle : ℓ.bayesRiskEReal u ≤ ℓ.pointwiseRisk a_star u := by
      rw [bayesRiskEReal_def]
      exact iInf₂_le a_star ha_star_cc
    rw [← coe_bayesRisk hℓ hu_cc, pointwiseRisk_def,
      ← EReal.coe_toReal hpa (hnb a_star ha_star_cc).1,
      ← EReal.coe_toReal hna (hnb a_star ha_star_cc).2] at hle
    simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hle
  have hub_a : ℓ.bayesRisk a ≤
      a * (ℓ.lossPos u_star).toReal + (1 - a) * (ℓ.lossNeg u_star).toReal := by
    have hle : ℓ.bayesRiskEReal a ≤ ℓ.pointwiseRisk u_star a := by
      rw [bayesRiskEReal_def]
      exact iInf₂_le u_star hu_star_cc
    rw [← coe_bayesRisk hℓ ha_cc, pointwiseRisk_def,
      ← EReal.coe_toReal hpu (hnb u_star hu_star_cc).1,
      ← EReal.coe_toReal hnu (hnb u_star hu_star_cc).2] at hle
    simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hle
  set Za := |(ℓ.lossPos a_star).toReal - (ℓ.lossNeg a_star).toReal|
  set Zu := |(ℓ.lossPos u_star).toReal - (ℓ.lossNeg u_star).toReal|
  set Z := max Za Zu
  rw [abs_le]
  constructor
  · have hdiff : (a - u) * ((ℓ.lossPos a_star).toReal - (ℓ.lossNeg a_star).toReal) ≤
        ℓ.bayesRisk a - ℓ.bayesRisk u := by linarith
    have habs : -(Za * |a - u|) ≤
        (a - u) * ((ℓ.lossPos a_star).toReal - (ℓ.lossNeg a_star).toReal) := by
      have := neg_abs_le ((a - u) * ((ℓ.lossPos a_star).toReal - (ℓ.lossNeg a_star).toReal))
      simpa [abs_mul, mul_comm, Za] using this
    have hZ : Za * |a - u| ≤ Z * |a - u| :=
      mul_le_mul_of_nonneg_right (le_max_left Za Zu) (abs_nonneg _)
    linarith
  · have hdiff : ℓ.bayesRisk a - ℓ.bayesRisk u ≤
        (a - u) * ((ℓ.lossPos u_star).toReal - (ℓ.lossNeg u_star).toReal) := by linarith
    have habs : (a - u) * ((ℓ.lossPos u_star).toReal - (ℓ.lossNeg u_star).toReal) ≤
        Zu * |a - u| := by
      have := le_abs_self ((a - u) * ((ℓ.lossPos u_star).toReal - (ℓ.lossNeg u_star).toReal))
      simpa [abs_mul, mul_comm, Zu] using this
    have hZ : Zu * |a - u| ≤ Z * |a - u| :=
      mul_le_mul_of_nonneg_right (le_max_right Za Zu) (abs_nonneg _)
    linarith

private lemma isCompact_surrogateLoss_image {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) (z : ℝ) :
    IsCompact ((fun v : ℝ ↦ -z * v + ℓ.bayesRisk v) '' Icc 0 1) := by
  refine isCompact_Icc.image_of_continuousOn ?_
  exact (continuousOn_const.mul continuousOn_id).add (continuousOn_bayesRisk hℓ)

private lemma le_surrogateLoss {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) (z : ℝ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    -z * v + ℓ.bayesRisk v ≤ ℓ.surrogateLoss z := by
  rw [surrogateLoss_def]
  exact le_csSup (isCompact_surrogateLoss_image hℓ z).bddAbove ⟨v, hv, rfl⟩

private lemma surrogateLoss_le_iff {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) (z c : ℝ) :
    ℓ.surrogateLoss z ≤ c ↔ ∀ v ∈ Icc (0 : ℝ) 1, -z * v + ℓ.bayesRisk v ≤ c := by
  rw [surrogateLoss_def]
  have hne : ((fun v : ℝ ↦ -z * v + ℓ.bayesRisk v) '' Icc 0 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  rw [csSup_le_iff (isCompact_surrogateLoss_image hℓ z).bddAbove hne]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma exists_eq_surrogateLoss {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) (z : ℝ) :
    ∃ v ∈ Icc (0 : ℝ) 1, -z * v + ℓ.bayesRisk v = ℓ.surrogateLoss z := by
  have hc := isCompact_surrogateLoss_image hℓ z
  have hne : ((fun v : ℝ ↦ -z * v + ℓ.bayesRisk v) '' Icc 0 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  have hmem := hc.sSup_mem hne
  rw [← surrogateLoss_def] at hmem
  rcases hmem with ⟨v, hv, hveq⟩
  exact ⟨v, hv, hveq⟩

/-- For a well-behaved CPE loss, the convex-conjugate surrogate loss `F` is convex on `ℝ`. -/
theorem convexOn_surrogateLoss {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) :
    ConvexOn ℝ univ ℓ.surrogateLoss := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [surrogateLoss_le_iff hℓ]
  intro v hv
  have h1 := le_surrogateLoss hℓ z₁ hv
  have h2 := le_surrogateLoss hℓ z₂ hv
  have hcomb : -(a * z₁ + b * z₂) * v + ℓ.bayesRisk v =
      a * (-z₁ * v + ℓ.bayesRisk v) + b * (-z₂ * v + ℓ.bayesRisk v) := by
    calc -(a * z₁ + b * z₂) * v + ℓ.bayesRisk v
      _ = -(a * z₁ + b * z₂) * v + (a + b) * ℓ.bayesRisk v := by rw [hab, one_mul]
      _ = a * (-z₁ * v + ℓ.bayesRisk v) + b * (-z₂ * v + ℓ.bayesRisk v) := by ring
  nlinarith

/-- For a well-behaved CPE loss, the surrogate loss `F` is non-increasing (`Antitone`) on `ℝ`. -/
theorem antitone_surrogateLoss {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) :
    Antitone ℓ.surrogateLoss := by
  intro z₁ z₂ hz
  rw [surrogateLoss_le_iff hℓ]
  intro v hv
  have hle : -z₂ * v + ℓ.bayesRisk v ≤ -z₁ * v + ℓ.bayesRisk v := by
    nlinarith [hv.1]
  exact hle.trans (le_surrogateLoss hℓ z₁ hv)

/-- For a well-behaved CPE loss, the surrogate loss `F` is `1`-Lipschitz in absolute value. -/
theorem abs_surrogateLoss_sub_le {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) (z₁ z₂ : ℝ) :
    |ℓ.surrogateLoss z₁ - ℓ.surrogateLoss z₂| ≤ |z₁ - z₂| := by
  have hbound : ∀ a b : ℝ, ℓ.surrogateLoss a ≤ ℓ.surrogateLoss b + |a - b| := by
    intro a b
    rw [surrogateLoss_le_iff hℓ]
    intro v hv
    have hb := le_surrogateLoss hℓ b hv
    have hv_le : (b - a) * v ≤ |a - b| := by
      calc (b - a) * v
        _ ≤ |b - a| * |v| := le_trans (le_abs_self _) (by rw [abs_mul])
        _ = |a - b| * v := by rw [abs_sub_comm, abs_of_nonneg hv.1]
        _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _)
        _ = |a - b| := mul_one _
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hbound z₁ z₂], ?_⟩
  simpa [abs_sub_comm] using sub_le_iff_le_add'.mpr (hbound z₂ z₁)

/-- For a well-behaved CPE loss, the surrogate loss `F` is continuous on `ℝ`. -/
theorem continuous_surrogateLoss {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) :
    Continuous ℓ.surrogateLoss := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε, hε, fun w hzw ↦ ?_⟩
  rw [Real.dist_eq] at hzw ⊢
  exact (abs_surrogateLoss_sub_le hℓ w z).trans_lt hzw

/-- Bridge identifying `(ℓ.surrogateLoss z : EReal)` with the Legendre-Fenchel conjugate
`TauCeti.fenchelConjugate` of the indicator-extended negative Bayes risk at `-z`. -/
theorem coe_surrogateLoss_eq_fenchelConjugate {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved) (z : ℝ) :
    (ℓ.surrogateLoss z : EReal) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun v ↦ if v ∈ Icc (0 : ℝ) 1 then (-ℓ.bayesRisk v : EReal) else ⊤) (-z) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_eq_surrogateLoss hℓ z
    refine le_trans ?_ (le_iSup (fun v : ℝ ↦
      ((LinearMap.mul ℝ ℝ v (-z) : EReal) -
        if v ∈ Icc (0 : ℝ) 1 then (-ℓ.bayesRisk v : EReal) else ⊤)) v₀)
    simp only [LinearMap.mul_apply', hv₀, ↓reduceIte]
    rw [← hv₀_eq]
    have hmul : v₀ * -z = -z * v₀ := by ring
    rw [hmul, ← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add]
  · refine iSup_le fun v ↦ ?_
    by_cases hv : v ∈ Icc (0 : ℝ) 1
    · simp only [LinearMap.mul_apply', hv, ↓reduceIte]
      have hmul : v * -z = -z * v := by ring
      rw [hmul, ← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add, EReal.coe_le_coe_iff]
      exact le_surrogateLoss hℓ z hv
    · simp [hv]

/-! ### Singleton Bayes tilted estimates under strict convexity -/

private lemma strictConvexOn_pointwiseRisk_ofReal {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : StrictConvexOn ℝ (Icc 0 1) ℓ₁) (h₂ : StrictConvexOn ℝ (Icc 0 1) ℓ₂)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    StrictConvexOn ℝ (Icc 0 1) (fun u ↦ v * ℓ₁ u + (1 - v) * ℓ₂ u) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hc1 := h₁.2 hx hy hxy ha hb hab
  have hc2 := h₂.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hc1 hc2 ⊢
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · linarith
  · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
    · linarith
    · have h1v : 0 < 1 - v := sub_pos.mpr hv_lt
      nlinarith

/-- For continuous strictly convex real-valued partial losses on `[0, 1]`, the Bayes tilted
estimate `t_ℓ(v)` has a unique element for every `v ∈ [0, 1]`. -/
theorem existsUnique_mem_bayesTiltedEstimate_ofReal {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁c : ContinuousOn ℓ₁ (Icc 0 1)) (h₂c : ContinuousOn ℓ₂ (Icc 0 1))
    (h₁s : StrictConvexOn ℝ (Icc 0 1) ℓ₁) (h₂s : StrictConvexOn ℝ (Icc 0 1) ℓ₂)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃! u, u ∈ (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate v := by
  have hwb := isWellBehaved_ofReal h₁c h₂c
  obtain ⟨u₀, hu₀⟩ := bayesTiltedEstimate_nonempty hwb hv
  refine ⟨u₀, hu₀, fun u (hu : u ∈ (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate v) ↦ ?_⟩
  by_contra hne
  have hsc := strictConvexOn_pointwiseRisk_ofReal h₁s h₂s hv
  rw [mem_bayesTiltedEstimate_iff, pointwiseRisk_ofReal] at hu hu₀
  have heq_ereal : ((v * ℓ₁ u + (1 - v) * ℓ₂ u : ℝ) : EReal) =
      ((v * ℓ₁ u₀ + (1 - v) * ℓ₂ u₀ : ℝ) : EReal) :=
    hu.2.trans hu₀.2.symm
  have heq : v * ℓ₁ u + (1 - v) * ℓ₂ u = v * ℓ₁ u₀ + (1 - v) * ℓ₂ u₀ :=
    EReal.coe_eq_coe_iff.mp heq_ereal
  set m := (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * u₀
  have hm_mem : m ∈ Icc (0 : ℝ) 1 := by
    have := (convex_Icc (0 : ℝ) 1) hu.1 hu₀.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul, m] using this
  have hstrict : v * ℓ₁ m + (1 - v) * ℓ₂ m <
      (1 / 2 : ℝ) * (v * ℓ₁ u + (1 - v) * ℓ₂ u) +
        (1 / 2 : ℝ) * (v * ℓ₁ u₀ + (1 - v) * ℓ₂ u₀) := by
    have := hsc.2 hu.1 hu₀.1 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa [smul_eq_mul, m] using this
  have hlt : v * ℓ₁ m + (1 - v) * ℓ₂ m < v * ℓ₁ u₀ + (1 - v) * ℓ₂ u₀ := by
    linarith
  have hmin : (ofReal ℓ₁ ℓ₂).bayesRiskEReal v ≤ (ofReal ℓ₁ ℓ₂).pointwiseRisk m v := by
    rw [bayesRiskEReal_def]
    exact iInf₂_le m hm_mem
  rw [← hu₀.2, pointwiseRisk_ofReal, EReal.coe_le_coe_iff] at hmin
  linarith

/-- For continuous strictly convex real-valued partial losses on `[0, 1]`, the Bayes tilted
estimate `t_ℓ(v)` has cardinality `1` for every `v ∈ [0, 1]`. -/
theorem ncard_bayesTiltedEstimate_ofReal_eq_one {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁c : ContinuousOn ℓ₁ (Icc 0 1)) (h₂c : ContinuousOn ℓ₂ (Icc 0 1))
    (h₁s : StrictConvexOn ℝ (Icc 0 1) ℓ₁) (h₂s : StrictConvexOn ℝ (Icc 0 1) ℓ₂)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ((ofReal ℓ₁ ℓ₂).bayesTiltedEstimate v).ncard = 1 := by
  obtain ⟨u₀, hu₀, huniq⟩ :=
    existsUnique_mem_bayesTiltedEstimate_ofReal h₁c h₂c h₁s h₂s hv
  have hset : (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate v = {u₀} := by
    ext u
    simp only [mem_singleton_iff]
    exact ⟨fun hu ↦ huniq u hu, fun h ↦ h ▸ hu₀⟩
  rw [hset, Set.ncard_singleton]

/-- If the real-valued partial losses satisfy monotonicity, differentiability on `[0, 1]`,
symmetry, and strict convexity on `[0, 1]`, then `|t_ℓ(v)| = 1` for every `v ∈ [0, 1]`. -/
theorem ncard_bayesTiltedEstimate_eq_one {ℓ₁ ℓ₂ : ℝ → ℝ}
    (_hM : (ofReal ℓ₁ ℓ₂).IsMonotone)
    (hD₁ : DifferentiableOn ℝ ℓ₁ (Icc 0 1)) (hD₂ : DifferentiableOn ℝ ℓ₂ (Icc 0 1))
    (_hS : (ofReal ℓ₁ ℓ₂).IsSymmetric)
    (h₁s : StrictConvexOn ℝ (Icc 0 1) ℓ₁) (h₂s : StrictConvexOn ℝ (Icc 0 1) ℓ₂)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ((ofReal ℓ₁ ℓ₂).bayesTiltedEstimate v).ncard = 1 :=
  ncard_bayesTiltedEstimate_ofReal_eq_one hD₁.continuousOn hD₂.continuousOn h₁s h₂s hv

/-! ### Properties of set-valued Bayes tilted estimates: Cases (M), (S), (E), and (D) -/

/-- Convex-combination persistence of common tilted estimates: for a well-behaved CPE loss and
`u₁ < u₃` in `[0, 1]`, any minimizer common to `t_ℓ(u₁)` and `t_ℓ(u₃)` belongs to `t_ℓ(u₂)`
for every `u₂ ∈ (u₁, u₃)`. -/
theorem bayesTiltedEstimate_inter_subset {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved)
    {u₁ u₂ u₃ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₃ : u₃ ∈ Icc (0 : ℝ) 1)
    (h13 : u₁ < u₃) (hu₂ : u₂ ∈ Ioo u₁ u₃) :
    ℓ.bayesTiltedEstimate u₁ ∩ ℓ.bayesTiltedEstimate u₃ ⊆ ℓ.bayesTiltedEstimate u₂ := by
  intro v_star ⟨hv1, hv3⟩
  have hv_cc : v_star ∈ Icc (0 : ℝ) 1 := bayesTiltedEstimate_subset_Icc ℓ u₁ hv1
  have hu₂_cc : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hu₁.1.trans hu₂.1.le, hu₂.2.le.trans hu₃.2⟩
  obtain ⟨_, _, hnb, _⟩ := (isWellBehaved_iff ℓ).mp hℓ
  have hp : ℓ.lossPos v_star ≠ ⊤ :=
    lossPos_ne_top_of_mem_bayesTiltedEstimate hℓ hu₃ (hu₁.1.trans_lt h13) hv3
  have hn : ℓ.lossNeg v_star ≠ ⊤ :=
    lossNeg_ne_top_of_mem_bayesTiltedEstimate hℓ hu₁ (h13.trans_le hu₃.2) hv1
  have hL1 := bayesRisk_eq_of_mem_bayesTiltedEstimate hℓ hu₁ hv1 hp hn
  have hL3 := bayesRisk_eq_of_mem_bayesTiltedEstimate hℓ hu₃ hv3 hp hn
  set δ := (u₂ - u₁) / (u₃ - u₁)
  have hden : 0 < u₃ - u₁ := sub_pos.mpr h13
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hu₂.1.le) hden.le
  have hδ1 : 0 ≤ 1 - δ := by
    have : δ ≤ 1 := (div_le_one hden).mpr (by linarith [hu₂.2])
    linarith
  have hcomb_u : (1 - δ) * u₁ + δ * u₃ = u₂ := by
    simp only [δ]
    field_simp
    ring
  have hconc := (concaveOn_bayesRisk hℓ).2 hu₁ hu₃ hδ1 hδ0 (by ring)
  simp only [smul_eq_mul, hcomb_u] at hconc
  have hval : u₂ * (ℓ.lossPos v_star).toReal + (1 - u₂) * (ℓ.lossNeg v_star).toReal ≤
      ℓ.bayesRisk u₂ := by
    have hlin : u₂ * (ℓ.lossPos v_star).toReal + (1 - u₂) * (ℓ.lossNeg v_star).toReal =
        (1 - δ) * ℓ.bayesRisk u₁ + δ * ℓ.bayesRisk u₃ := by
      rw [hL1, hL3, ← hcomb_u]
      ring
    linarith
  rw [mem_bayesTiltedEstimate_iff]
  refine ⟨hv_cc, le_antisymm ?_ ?_⟩
  · rw [← coe_bayesRisk hℓ hu₂_cc, pointwiseRisk_def,
      ← EReal.coe_toReal hp (hnb v_star hv_cc).1,
      ← EReal.coe_toReal hn (hnb v_star hv_cc).2]
    simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hval
  · rw [bayesRiskEReal_def]
    exact iInf₂_le v_star hv_cc

/-- Set-valued monotonicity of Bayes tilted estimates: for a well-behaved CPE loss with
non-increasing `ℓ₁` and non-decreasing `ℓ₋₁` on `[0, 1]`, `u₁ < u₃` in `[0, 1]` implies
`SetLe (t_ℓ(u₁)) (t_ℓ(u₃))`. -/
theorem bayesTiltedEstimate_setLe {ℓ : CPELoss} (hℓ : ℓ.IsWellBehaved)
    (hM : ℓ.IsStandardMonotone) {u₁ u₃ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hu₃ : u₃ ∈ Icc (0 : ℝ) 1) (h13 : u₁ < u₃) :
    SetLe (ℓ.bayesTiltedEstimate u₁) (ℓ.bayesTiltedEstimate u₃) := by
  intro v₀ hv₀
  obtain ⟨v_star, hv_star⟩ := bayesTiltedEstimate_nonempty hℓ hu₃
  rcases le_or_gt v₀ v_star with hle | hgt
  · exact ⟨v_star, hv_star, hle⟩
  · refine ⟨v₀, ?_, le_rfl⟩
    have hp_star : ℓ.lossPos v_star ≠ ⊤ :=
      lossPos_ne_top_of_mem_bayesTiltedEstimate hℓ hu₃ (hu₁.1.trans_lt h13) hv_star
    have hn₀ : ℓ.lossNeg v₀ ≠ ⊤ :=
      lossNeg_ne_top_of_mem_bayesTiltedEstimate hℓ hu₁ (h13.trans_le hu₃.2) hv₀
    obtain ⟨hv₀_cc, hv₀_eq⟩ := (mem_bayesTiltedEstimate_iff ℓ u₁ v₀).mp hv₀
    obtain ⟨hv_star_cc, hv_star_eq⟩ := (mem_bayesTiltedEstimate_iff ℓ u₃ v_star).mp hv_star
    obtain ⟨hanti_pos, hmono_neg⟩ := (isStandardMonotone_iff ℓ).mp hM
    obtain ⟨_, _, hnb, hnt⟩ := (isWellBehaved_iff ℓ).mp hℓ
    have hv₀_pos : 0 < v₀ := hv_star_cc.1.trans_lt hgt
    have hv_star_lt : v_star < 1 := hgt.trans_le hv₀_cc.2
    have hp₀ : ℓ.lossPos v₀ ≠ ⊤ := by
      set w := min (v₀ / 2) (1 / 2)
      have hw_oo : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hv₀_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have hw_le : w ≤ v₀ := (min_le_left _ _).trans (by linarith)
      have hanti := hanti_pos (Ioo_subset_Icc_self hw_oo) hv₀_cc hw_le
      exact ne_top_of_le_ne_top (hnt w hw_oo).1 hanti
    have hn_star : ℓ.lossNeg v_star ≠ ⊤ := by
      set w := max ((v_star + 1) / 2) (1 / 2)
      have hw_oo : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt (by linarith) (by norm_num)⟩
      have hw_ge : v_star ≤ w := (by linarith : v_star ≤ (v_star + 1) / 2).trans (le_max_left _ _)
      have hmono := hmono_neg hv_star_cc (Ioo_subset_Icc_self hw_oo) hw_ge
      exact ne_top_of_le_ne_top (hnt w hw_oo).2 hmono
    have hp_ord : (ℓ.lossPos v₀).toReal ≤ (ℓ.lossPos v_star).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hp₀ (hnb v₀ hv₀_cc).1,
        EReal.coe_toReal hp_star (hnb v_star hv_star_cc).1]
      exact hanti_pos hv_star_cc hv₀_cc hgt.le
    have hn_ord : (ℓ.lossNeg v_star).toReal ≤ (ℓ.lossNeg v₀).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hn_star (hnb v_star hv_star_cc).2,
        EReal.coe_toReal hn₀ (hnb v₀ hv₀_cc).2]
      exact hmono_neg hv_star_cc hv₀_cc hgt.le
    have hu1_min : u₁ * (ℓ.lossPos v₀).toReal + (1 - u₁) * (ℓ.lossNeg v₀).toReal ≤
        u₁ * (ℓ.lossPos v_star).toReal + (1 - u₁) * (ℓ.lossNeg v_star).toReal := by
      have hle : ℓ.pointwiseRisk v₀ u₁ ≤ ℓ.pointwiseRisk v_star u₁ := by
        rw [hv₀_eq, bayesRiskEReal_def]
        exact iInf₂_le v_star hv_star_cc
      rw [pointwiseRisk_def, pointwiseRisk_def,
        ← EReal.coe_toReal hp₀ (hnb v₀ hv₀_cc).1,
        ← EReal.coe_toReal hn₀ (hnb v₀ hv₀_cc).2,
        ← EReal.coe_toReal hp_star (hnb v_star hv_star_cc).1,
        ← EReal.coe_toReal hn_star (hnb v_star hv_star_cc).2] at hle
      simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hle
    have hu3_le : u₃ * (ℓ.lossPos v₀).toReal + (1 - u₃) * (ℓ.lossNeg v₀).toReal ≤
        u₃ * (ℓ.lossPos v_star).toReal + (1 - u₃) * (ℓ.lossNeg v_star).toReal := by
      have hΔ : (ℓ.lossPos v₀).toReal - (ℓ.lossNeg v₀).toReal -
          ((ℓ.lossPos v_star).toReal - (ℓ.lossNeg v_star).toReal) ≤ 0 := by linarith
      have hmul : (u₃ - u₁) * ((ℓ.lossPos v₀).toReal - (ℓ.lossNeg v₀).toReal -
          ((ℓ.lossPos v_star).toReal - (ℓ.lossNeg v_star).toReal)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h13.le) hΔ
      linarith
    rw [mem_bayesTiltedEstimate_iff]
    refine ⟨hv₀_cc, le_antisymm ?_ ?_⟩
    · rw [← hv_star_eq, pointwiseRisk_def, pointwiseRisk_def,
        ← EReal.coe_toReal hp₀ (hnb v₀ hv₀_cc).1,
        ← EReal.coe_toReal hn₀ (hnb v₀ hv₀_cc).2,
        ← EReal.coe_toReal hp_star (hnb v_star hv_star_cc).1,
        ← EReal.coe_toReal hn_star (hnb v_star hv_star_cc).2]
      simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hu3_le
    · rw [bayesRiskEReal_def]
      exact iInf₂_le v₀ hv₀_cc

private lemma pointwiseRisk_one_sub {ℓ : CPELoss} (hS : ℓ.IsSymmetric) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    ℓ.pointwiseRisk (1 - x) (1 - u) = ℓ.pointwiseRisk x u := by
  rw [isSymmetric_iff] at hS
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hp : ℓ.lossPos (1 - x) = ℓ.lossNeg x := by
    simpa [sub_sub_cancel] using hS (1 - x) hx'
  have hn : ℓ.lossNeg (1 - x) = ℓ.lossPos x := (hS x hx).symm
  rw [pointwiseRisk_def, pointwiseRisk_def, hp, hn, sub_sub_cancel, add_comm]

private lemma bayesRiskEReal_one_sub {ℓ : CPELoss} (hS : ℓ.IsSymmetric) (u : ℝ) :
    ℓ.bayesRiskEReal (1 - u) = ℓ.bayesRiskEReal u := by
  rw [bayesRiskEReal_def, bayesRiskEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x hx ↦ ?_
    have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
    rw [← pointwiseRisk_one_sub hS hx u]
    exact iInf₂_le (1 - x) hx'
  · refine le_iInf₂ fun y hy ↦ ?_
    have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
    have h := pointwiseRisk_one_sub hS hy' u
    simp only [sub_sub_cancel] at h
    rw [h]
    exact iInf₂_le (1 - y) hy'

/-- Set-valued symmetry of Bayes tilted estimates: under symmetry `ℓ₁(x) = ℓ₋₁(1 - x)` on `[0, 1]`,
`t_ℓ(1 - u) = (fun x ↦ 1 - x) '' t_ℓ(u)` for every `u ∈ [0, 1]`. -/
theorem bayesTiltedEstimate_one_sub {ℓ : CPELoss} (hS : ℓ.IsSymmetric) {u : ℝ}
    (_hu : u ∈ Icc (0 : ℝ) 1) :
    ℓ.bayesTiltedEstimate (1 - u) = (fun x ↦ 1 - x) '' ℓ.bayesTiltedEstimate u := by
  ext y
  simp only [mem_bayesTiltedEstimate_iff, mem_image]
  constructor
  · rintro ⟨hy, hmin⟩
    refine ⟨1 - y, ⟨⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩, ?_⟩, sub_sub_cancel 1 y⟩
    have hp := pointwiseRisk_one_sub hS ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩ u
    simp only [sub_sub_cancel] at hp
    rw [← hp, hmin, bayesRiskEReal_one_sub hS u]
  · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
    refine ⟨⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩, ?_⟩
    rw [pointwiseRisk_one_sub hS hx u, hmin, bayesRiskEReal_one_sub hS u]

/-- Minkowski-difference form of set-valued symmetry: under symmetry `ℓ.IsSymmetric`,
`t_ℓ(1 - u) = {1} - t_ℓ(u)` for every `u ∈ [0, 1]`. -/
theorem bayesTiltedEstimate_one_sub_pointwise {ℓ : CPELoss} (hS : ℓ.IsSymmetric) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ℓ.bayesTiltedEstimate (1 - u) = ({1} : Set ℝ) - ℓ.bayesTiltedEstimate u := by
  rw [bayesTiltedEstimate_one_sub hS hu]
  ext y
  simp

/-- Under extreme-value normalization `ℓ.HasExtremeZeroes`, `0` belongs to `t_ℓ(0)`. -/
theorem zero_mem_bayesTiltedEstimate_zero {ℓ : CPELoss} (hE : ℓ.HasExtremeZeroes) :
    (0 : ℝ) ∈ ℓ.bayesTiltedEstimate 0 := by
  rw [hasExtremeZeroes_iff] at hE
  rw [mem_bayesTiltedEstimate_iff]
  refine ⟨left_mem_Icc.mpr zero_le_one, le_antisymm ?_ ?_⟩
  · rw [pointwiseRisk_zero_right, hE.2.1, bayesRiskEReal_def]
    refine le_iInf₂ fun u hu ↦ ?_
    rw [pointwiseRisk_zero_right]
    exact hE.2.2.2 u hu
  · rw [bayesRiskEReal_def]
    exact iInf₂_le 0 (left_mem_Icc.mpr zero_le_one)

/-- Under extreme-value normalization `ℓ.HasExtremeZeroes`, `1` belongs to `t_ℓ(1)`. -/
theorem one_mem_bayesTiltedEstimate_one {ℓ : CPELoss} (hE : ℓ.HasExtremeZeroes) :
    (1 : ℝ) ∈ ℓ.bayesTiltedEstimate 1 := by
  rw [hasExtremeZeroes_iff] at hE
  rw [mem_bayesTiltedEstimate_iff]
  refine ⟨right_mem_Icc.mpr zero_le_one, le_antisymm ?_ ?_⟩
  · rw [pointwiseRisk_one_right, hE.1, bayesRiskEReal_def]
    refine le_iInf₂ fun u hu ↦ ?_
    rw [pointwiseRisk_one_right]
    exact hE.2.2.1 u hu
  · rw [bayesRiskEReal_def]
    exact iInf₂_le 1 (right_mem_Icc.mpr zero_le_one)

/-- First-order stationarity of an interior Bayes tilted estimate `tu ∈ (0, 1)` for differentiable
real-valued partial losses `ℓ₁, ℓ₂`. -/
theorem firstOrder_optimality_ofReal {ℓ₁ ℓ₂ : ℝ → ℝ} {u tu : ℝ}
    (h₁ : DifferentiableAt ℝ ℓ₁ tu) (h₂ : DifferentiableAt ℝ ℓ₂ tu)
    (htu_mem : tu ∈ (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate u) (htu_oo : tu ∈ Ioo (0 : ℝ) 1) :
    u * deriv ℓ₁ tu + (1 - u) * deriv ℓ₂ tu = 0 := by
  rw [mem_bayesTiltedEstimate_iff] at htu_mem
  have hloc : IsLocalMin (fun v ↦ u * ℓ₁ v + (1 - u) * ℓ₂ v) tu := by
    filter_upwards [Icc_mem_nhds htu_oo.1 htu_oo.2] with v hv
    have hle : (ofReal ℓ₁ ℓ₂).pointwiseRisk tu u ≤ (ofReal ℓ₁ ℓ₂).pointwiseRisk v u := by
      rw [htu_mem.2, bayesRiskEReal_def]
      exact iInf₂_le v hv
    simpa only [pointwiseRisk_ofReal, EReal.coe_le_coe_iff] using hle
  have hd : HasDerivAt (fun v ↦ u * ℓ₁ v + (1 - u) * ℓ₂ v)
      (u * deriv ℓ₁ tu + (1 - u) * deriv ℓ₂ tu) tu :=
    (h₁.hasDerivAt.const_mul u).add (h₂.hasDerivAt.const_mul (1 - u))
  exact hloc.hasDerivAt_eq_zero hd

/-- Envelope derivative identity for the Bayes risk along a differentiable tilted-estimate
selector `t`: `(L̲)'(u) = ℓ₁(t(u)) - ℓ₂(t(u))` on `(0, 1)`. -/
theorem hasDerivAt_bayesRisk_ofReal {ℓ₁ ℓ₂ t : ℝ → ℝ}
    (h₁ : Differentiable ℝ ℓ₁) (h₂ : Differentiable ℝ ℓ₂)
    (ht_mem : ∀ w ∈ Ioo (0 : ℝ) 1, t w ∈ (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate w)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (htu : t u ∈ Ioo (0 : ℝ) 1)
    (ht_diff : DifferentiableAt ℝ t u) :
    HasDerivAt (ofReal ℓ₁ ℓ₂).bayesRisk (ℓ₁ (t u) - ℓ₂ (t u)) u := by
  have heq : (ofReal ℓ₁ ℓ₂).bayesRisk =ᶠ[𝓝 u] fun w ↦ w * ℓ₁ (t w) + (1 - w) * ℓ₂ (t w) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    have htw := ht_mem w hw
    rw [mem_bayesTiltedEstimate_iff, pointwiseRisk_ofReal] at htw
    rw [bayesRisk_def, ← htw.2, EReal.toReal_coe]
  have hd1 : HasDerivAt (fun w ↦ w * ℓ₁ (t w))
      (1 * ℓ₁ (t u) + u * (deriv ℓ₁ (t u) * deriv t u)) u :=
    (hasDerivAt_id u).mul ((h₁ (t u)).hasDerivAt.comp u ht_diff.hasDerivAt)
  have hd2 : HasDerivAt (fun w ↦ (1 - w) * ℓ₂ (t w))
      ((0 - 1) * ℓ₂ (t u) + (1 - u) * (deriv ℓ₂ (t u) * deriv t u)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
      ((h₂ (t u)).hasDerivAt.comp u ht_diff.hasDerivAt)
  have hsum := hd1.add hd2
  have hfoc := firstOrder_optimality_ofReal (h₁ (t u)) (h₂ (t u)) (ht_mem u hu) htu
  have hval : (1 * ℓ₁ (t u) + u * (deriv ℓ₁ (t u) * deriv t u)) +
      ((0 - 1) * ℓ₂ (t u) + (1 - u) * (deriv ℓ₂ (t u) * deriv t u)) =
        ℓ₁ (t u) - ℓ₂ (t u) := by
    calc (1 * ℓ₁ (t u) + u * (deriv ℓ₁ (t u) * deriv t u)) +
        ((0 - 1) * ℓ₂ (t u) + (1 - u) * (deriv ℓ₂ (t u) * deriv t u))
      _ = (ℓ₁ (t u) - ℓ₂ (t u)) +
            deriv t u * (u * deriv ℓ₁ (t u) + (1 - u) * deriv ℓ₂ (t u)) := by ring
      _ = ℓ₁ (t u) - ℓ₂ (t u) := by rw [hfoc, mul_zero, add_zero]
  exact (hsum.congr_deriv hval).congr_of_eventuallyEq heq

/-- Unconditional second-order concavity sign inequality along a differentiable interior tilted
estimate selector: `t'(u) (ℓ₁'(t(u)) - ℓ₂'(t(u))) ≤ 0` for all `u ∈ (0, 1)`. -/
theorem deriv_tilt_mul_deriv_sub_nonpos {ℓ₁ ℓ₂ t : ℝ → ℝ}
    (h₁ : Differentiable ℝ ℓ₁) (h₂ : Differentiable ℝ ℓ₂)
    (ht_mem : ∀ w ∈ Ioo (0 : ℝ) 1, t w ∈ (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate w)
    (ht_oo : ∀ w ∈ Ioo (0 : ℝ) 1, t w ∈ Ioo (0 : ℝ) 1)
    (ht_diff : ∀ w ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ t w)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv t u * (deriv ℓ₁ (t u) - deriv ℓ₂ (t u)) ≤ 0 := by
  have hwb := isWellBehaved_ofReal h₁.continuous.continuousOn h₂.continuous.continuousOn
  have hconc_oo : ConcaveOn ℝ (Ioo 0 1) (ofReal ℓ₁ ℓ₂).bayesRisk :=
    (concaveOn_bayesRisk hwb).subset Ioo_subset_Icc_self (convex_Ioo 0 1)
  have hderiv_eq : ∀ w ∈ Ioo (0 : ℝ) 1,
      deriv (ofReal ℓ₁ ℓ₂).bayesRisk w = ℓ₁ (t w) - ℓ₂ (t w) := fun w hw ↦
    (hasDerivAt_bayesRisk_ofReal h₁ h₂ ht_mem hw (ht_oo w hw) (ht_diff w hw)).deriv
  have hanti : AntitoneOn (deriv (ofReal ℓ₁ ℓ₂).bayesRisk) (Ioo 0 1) :=
    hconc_oo.antitoneOn_deriv fun w hw ↦
      (hasDerivAt_bayesRisk_ofReal h₁ h₂ ht_mem hw (ht_oo w hw)
        (ht_diff w hw)).differentiableAt
  have hg_deriv : HasDerivAt (fun w ↦ ℓ₁ (t w) - ℓ₂ (t w))
      (deriv t u * (deriv ℓ₁ (t u) - deriv ℓ₂ (t u))) u := by
    have h1 : HasDerivAt (fun w ↦ ℓ₁ (t w)) (deriv ℓ₁ (t u) * deriv t u) u :=
      (h₁ (t u)).hasDerivAt.comp u (ht_diff u hu).hasDerivAt
    have h2 : HasDerivAt (fun w ↦ ℓ₂ (t w)) (deriv ℓ₂ (t u) * deriv t u) u :=
      (h₂ (t u)).hasDerivAt.comp u (ht_diff u hu).hasDerivAt
    exact (h1.sub h2).congr_deriv (by ring)
  have hslope : Tendsto (slope (fun w ↦ ℓ₁ (t w) - ℓ₂ (t w)) u) (𝓝[>] u)
      (𝓝 (deriv t u * (deriv ℓ₁ (t u) - deriv ℓ₂ (t u)))) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono u fun _ hw ↦ ne_of_gt hw)
  refine le_of_tendsto hslope ?_
  have hmem : Ioo u 1 ∈ 𝓝[>] u :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hu.2))
  filter_upwards [hmem] with w hw
  have hw_oo : w ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hw.1, hw.2⟩
  have hle : ℓ₁ (t w) - ℓ₂ (t w) ≤ ℓ₁ (t u) - ℓ₂ (t u) := by
    rw [← hderiv_eq w hw_oo, ← hderiv_eq u hu]
    exact hanti hu hw_oo hw.1.le
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hw.1.le)

/-- Repaired monotonicity biconditional for differentiable interior Bayes tilted estimates: under
`C^2` partial losses and strict second-order optimality `u ℓ₁''(t(u)) + (1 - u) ℓ₂''(t(u)) > 0`,
`ℓ₁'(t(u)) ≤ ℓ₂'(t(u)) ↔ 0 ≤ t'(u)`. -/
theorem deriv_lossPos_le_deriv_lossNeg_iff {ℓ₁ ℓ₂ t : ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 ℓ₁) (h₂ : ContDiff ℝ 2 ℓ₂)
    (ht_mem : ∀ w ∈ Ioo (0 : ℝ) 1, t w ∈ (ofReal ℓ₁ ℓ₂).bayesTiltedEstimate w)
    (ht_oo : ∀ w ∈ Ioo (0 : ℝ) 1, t w ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (ht_diff : DifferentiableAt ℝ t u)
    (hcurv : 0 < u * deriv (deriv ℓ₁) (t u) + (1 - u) * deriv (deriv ℓ₂) (t u)) :
    deriv ℓ₁ (t u) ≤ deriv ℓ₂ (t u) ↔ 0 ≤ deriv t u := by
  have h2_eq : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
  rw [h2_eq, contDiff_succ_iff_deriv] at h₁ h₂
  have hd₁ : Differentiable ℝ (deriv ℓ₁) := h₁.2.2.differentiable one_ne_zero
  have hd₂ : Differentiable ℝ (deriv ℓ₂) := h₂.2.2.differentiable one_ne_zero
  have hzero : (fun w ↦ w * deriv ℓ₁ (t w) + (1 - w) * deriv ℓ₂ (t w)) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    exact firstOrder_optimality_ofReal (h₁.1 (t w)) (h₂.1 (t w)) (ht_mem w hw) (ht_oo w hw)
  have hd_zero : HasDerivAt (fun w ↦ w * deriv ℓ₁ (t w) + (1 - w) * deriv ℓ₂ (t w)) 0 u :=
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hzero
  have hd_lhs1 : HasDerivAt (fun w ↦ w * deriv ℓ₁ (t w))
      (1 * deriv ℓ₁ (t u) + u * (deriv (deriv ℓ₁) (t u) * deriv t u)) u :=
    (hasDerivAt_id u).mul ((hd₁ (t u)).hasDerivAt.comp u ht_diff.hasDerivAt)
  have hd_lhs2 : HasDerivAt (fun w ↦ (1 - w) * deriv ℓ₂ (t w))
      ((0 - 1) * deriv ℓ₂ (t u) + (1 - u) * (deriv (deriv ℓ₂) (t u) * deriv t u)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
      ((hd₂ (t u)).hasDerivAt.comp u ht_diff.hasDerivAt)
  have heq0 := (hd_lhs1.add hd_lhs2).unique hd_zero
  have hrel : deriv ℓ₂ (t u) - deriv ℓ₁ (t u) =
      (u * deriv (deriv ℓ₁) (t u) + (1 - u) * deriv (deriv ℓ₂) (t u)) * deriv t u := by
    linarith
  rw [← sub_nonneg, hrel, mul_nonneg_iff_of_pos_left hcurv]

end CPELoss

/-! ### Counterexample to degenerate Case (D) biconditional and non-singleton strict-monotone -/

private noncomputable def fourThirdsAbs (x : ℝ) : ℝ :=
  |x| ^ ((4 : ℝ) / 3)

private noncomputable def fourThirdsAbsDeriv (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

private lemma hasDerivAt_fourThirdsAbs (x : ℝ) :
    HasDerivAt fourThirdsAbs (fourThirdsAbsDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have heq : fourThirdsAbs =ᶠ[𝓝 x] fun y ↦ (-y) ^ ((4 : ℝ) / 3) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [fourThirdsAbs, abs_of_neg hy]
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ ((4 : ℝ) / 3))
        ((4 : ℝ) / 3 * (-x) ^ ((4 : ℝ) / 3 - 1)) (-x) := by
      simpa [mul_comm] using
        Real.hasDerivAt_rpow_const (x := -x) (p := (4 : ℝ) / 3) (.inl hpos.ne')
    have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ ((4 : ℝ) / 3))
        (((4 : ℝ) / 3 * (-x) ^ ((4 : ℝ) / 3 - 1)) * (-1)) x :=
      hd1.comp x (hasDerivAt_id x).neg
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    have hnot : ¬ 0 ≤ x := not_le.mpr hx
    simp only [fourThirdsAbsDeriv, hnot, ↓reduceIte]
    have hexp : (4 : ℝ) / 3 - 1 = 1 / 3 := by norm_num
    rw [hexp]
    ring
  · have h0 : fourThirdsAbsDeriv 0 = 0 := by simp [fourThirdsAbsDeriv]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Tendsto (fun h : ℝ ↦ |h| ^ ((1 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ ((1 : ℝ) / 3)) 0 :=
        (Real.continuousAt_rpow_const |0| ((1 : ℝ) / 3)
          (.inr (by norm_num))).comp (continuous_abs.continuousAt (x := 0))
      simpa [ContinuousAt] using hc
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < |h| := abs_pos.mpr hh
    simp only [fourThirdsAbs, zero_add, abs_zero,
      Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv]
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg_one |h|,
      ← Real.rpow_add hpos]
    norm_num
  · have heq : fourThirdsAbs =ᶠ[𝓝 x] fun y ↦ y ^ ((4 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [fourThirdsAbs, abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ ((4 : ℝ) / 3))
        ((4 : ℝ) / 3 * x ^ ((4 : ℝ) / 3 - 1)) x := by
      simpa [mul_comm] using
        Real.hasDerivAt_rpow_const (x := x) (p := (4 : ℝ) / 3) (.inl hx.ne')
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [fourThirdsAbsDeriv, hx.le, ↓reduceIte]
    have hexp : (4 : ℝ) / 3 - 1 = 1 / 3 := by norm_num
    rw [hexp]

private lemma strictMono_fourThirdsAbsDeriv : StrictMono fourThirdsAbsDeriv := by
  have hrpow := Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num : (0 : ℝ) < 1 / 3)
  intro a b hab
  simp only [fourThirdsAbsDeriv]
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab.le
    simp only [ha, hb, ↓reduceIte]
    have hlt := hrpow ha hb hab
    linarith
  · push Not at ha
    have hna : 0 < -a := neg_pos.mpr ha
    have hpa : 0 < (-a) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hna _
    by_cases hb : 0 ≤ b
    · have hpb : 0 ≤ b ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hb _
      have hna_le : ¬ 0 ≤ a := not_le.mpr ha
      simp only [hna_le, hb, ↓reduceIte]
      linarith
    · push Not at hb
      have hna_le : ¬ 0 ≤ a := not_le.mpr ha
      have hnb_le : ¬ 0 ≤ b := not_le.mpr hb
      simp only [hna_le, hnb_le, ↓reduceIte]
      have hlt := hrpow (neg_nonneg.mpr hb.le) hna.le (neg_lt_neg hab)
      linarith

private lemma fourThirdsAbsDeriv_cube (c : ℝ) :
    fourThirdsAbsDeriv (c ^ 3) = (4 / 3 : ℝ) * c := by
  simp only [fourThirdsAbsDeriv]
  rcases le_or_gt 0 c with hc | hc
  · have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
    simp only [hc3, ↓reduceIte]
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc]
    norm_num
  · have hc3 : c ^ 3 < 0 := Odd.pow_neg (by decide) hc
    have hnc3 : ¬ 0 ≤ c ^ 3 := not_le.mpr hc3
    have hnc : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hneg_pow : -(c ^ 3) = (-c) ^ 3 := by ring
    simp only [hnc3, ↓reduceIte, hneg_pow]
    rw [← Real.rpow_natCast (-c) 3, ← Real.rpow_mul hnc]
    norm_num

/-- Genuine `C^1` (non-`C^2`) symmetric strictly convex monotone counterexample showing that when
`t'(1 / 2) = 0` and the partial losses' second derivative diverges at `1 / 2`, `t'(1 / 2) = 0 ≥ 0`
can hold simultaneously with `ℓ₁'(t(1 / 2)) > ℓ₂'(t(1 / 2))`. -/
theorem counterexample_proptilt_caseD :
    ∃ (ℓ₁ ℓ₂ t : ℝ → ℝ),
      (CPELoss.ofReal ℓ₁ ℓ₂).IsWellBehaved ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).IsMonotone ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).IsDifferentiableOnOpen ∧
      Differentiable ℝ ℓ₁ ∧
      Differentiable ℝ ℓ₂ ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).IsSymmetric ∧
      StrictConvexOn ℝ (Icc 0 1) ℓ₁ ∧
      StrictConvexOn ℝ (Icc 0 1) ℓ₂ ∧
      Differentiable ℝ t ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate u = {t u}) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, t u ∈ Ioo (0 : ℝ) 1) ∧
      deriv t (1 / 2) = 0 ∧
      deriv ℓ₂ (t (1 / 2)) < deriv ℓ₁ (t (1 / 2)) ∧
      ¬ (deriv ℓ₁ (t (1 / 2)) ≤ deriv ℓ₂ (t (1 / 2)) ↔ 0 ≤ deriv t (1 / 2)) := by
  let r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
  let k : ℝ := (4 / 3 : ℝ) * r
  let ℓ₁ : ℝ → ℝ := fun v ↦ fourThirdsAbs (v - 1 / 2) + k * (v - 1 / 2) + 1
  let ℓ₂ : ℝ → ℝ := fun v ↦ ℓ₁ (1 - v)
  let t : ℝ → ℝ := fun u ↦ 1 / 2 + (1 - 2 * u) ^ 3 / 2
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hk_pos : 0 < k := mul_pos (by norm_num) hr_pos
  have hr_cube : r ^ 3 = 1 / 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hsymm_abs : ∀ w : ℝ, fourThirdsAbs (-w) = fourThirdsAbs w := fun w ↦ by
    simp [fourThirdsAbs]
  have hℓ₂_eq : ∀ v : ℝ, ℓ₂ v = fourThirdsAbs (v - 1 / 2) - k * (v - 1 / 2) + 1 := by
    intro v
    have hsub : (1 : ℝ) - v - 1 / 2 = -(v - 1 / 2) := by ring
    dsimp [ℓ₂, ℓ₁]
    rw [hsub, hsymm_abs]
    ring
  have hd₁ : ∀ v : ℝ, HasDerivAt ℓ₁ (fourThirdsAbsDeriv (v - 1 / 2) + k) v := by
    intro v
    have hsh : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 v :=
      (hasDerivAt_id v).sub_const (1 / 2 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ fourThirdsAbs (y - 1 / 2))
        (fourThirdsAbsDeriv (v - 1 / 2) * 1) v :=
      (hasDerivAt_fourThirdsAbs (v - 1 / 2)).comp_of_eq v hsh rfl
    have h2 : HasDerivAt (fun y : ℝ ↦ k * (y - 1 / 2)) (k * 1) v := hsh.const_mul k
    exact ((h1.add h2).add_const (1 : ℝ)).congr_deriv (by ring)
  have hd₂ : ∀ v : ℝ, HasDerivAt ℓ₂ (fourThirdsAbsDeriv (v - 1 / 2) - k) v := by
    intro v
    have hsh : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 v :=
      (hasDerivAt_id v).sub_const (1 / 2 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ fourThirdsAbs (y - 1 / 2))
        (fourThirdsAbsDeriv (v - 1 / 2) * 1) v :=
      (hasDerivAt_fourThirdsAbs (v - 1 / 2)).comp_of_eq v hsh rfl
    have h2 : HasDerivAt (fun y : ℝ ↦ k * (y - 1 / 2)) (k * 1) v := hsh.const_mul k
    have hcongr : ℓ₂ = fun y ↦ fourThirdsAbs (y - 1 / 2) - k * (y - 1 / 2) + 1 :=
      funext hℓ₂_eq
    rw [hcongr]
    exact ((h1.sub h2).add_const (1 : ℝ)).congr_deriv (by ring)
  have hdiff₁ : Differentiable ℝ ℓ₁ := fun v ↦ (hd₁ v).differentiableAt
  have hdiff₂ : Differentiable ℝ ℓ₂ := fun v ↦ (hd₂ v).differentiableAt
  have hsm₁ : StrictMono (deriv ℓ₁) := by
    intro a b hab
    rw [(hd₁ a).deriv, (hd₁ b).deriv]
    have := strictMono_fourThirdsAbsDeriv (sub_lt_sub_right hab (1 / 2))
    linarith
  have hsm₂ : StrictMono (deriv ℓ₂) := by
    intro a b hab
    rw [(hd₂ a).deriv, (hd₂ b).deriv]
    have := strictMono_fourThirdsAbsDeriv (sub_lt_sub_right hab (1 / 2))
    linarith
  have hsc₁ : StrictConvexOn ℝ (Icc 0 1) ℓ₁ :=
    (hsm₁.strictMonoOn _).strictConvexOn_of_deriv (convex_Icc 0 1) hdiff₁.continuous.continuousOn
  have hsc₂ : StrictConvexOn ℝ (Icc 0 1) ℓ₂ :=
    (hsm₂.strictMonoOn _).strictConvexOn_of_deriv (convex_Icc 0 1) hdiff₂.continuous.continuousOn
  have hmono₁ : MonotoneOn ℓ₁ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff₁.continuous.continuousOn
      hdiff₁.differentiableOn fun v hv ↦ ?_
    rw [interior_Icc] at hv
    rw [(hd₁ v).deriv]
    have hge : -(1 / 2 : ℝ) ≤ v - 1 / 2 := by linarith [hv.1]
    have hmin_d : fourThirdsAbsDeriv (-(1 / 2 : ℝ)) = -k := by
      have : -(1 / 2 : ℝ) = (-r) ^ 3 := by
        calc -(1 / 2 : ℝ) = -(r ^ 3) := by rw [hr_cube]
          _ = (-r) ^ 3 := by ring
      rw [this, fourThirdsAbsDeriv_cube]
      dsimp [k]
      ring
    have hle_d : -k ≤ fourThirdsAbsDeriv (v - 1 / 2) := by
      rw [← hmin_d]
      exact strictMono_fourThirdsAbsDeriv.monotone hge
    linarith
  have hanti₂ : AntitoneOn ℓ₂ (Icc 0 1) := by
    intro a ha b hb hab
    dsimp [ℓ₂]
    exact hmono₁ ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
      ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩ (by linarith)
  have hwb : (CPELoss.ofReal ℓ₁ ℓ₂).IsWellBehaved :=
    CPELoss.isWellBehaved_ofReal hdiff₁.continuous.continuousOn hdiff₂.continuous.continuousOn
  have hM : (CPELoss.ofReal ℓ₁ ℓ₂).IsMonotone := by
    rw [CPELoss.isMonotone_iff]
    refine ⟨Or.inr ?_, Or.inl ?_⟩
    · intro a ha b hb hab
      simpa using EReal.coe_le_coe_iff.mpr (hmono₁ ha hb hab)
    · intro a ha b hb hab
      simpa using EReal.coe_le_coe_iff.mpr (hanti₂ ha hb hab)
  have hD_open : (CPELoss.ofReal ℓ₁ ℓ₂).IsDifferentiableOnOpen := by
    rw [CPELoss.isDifferentiableOnOpen_iff]
    refine ⟨fun _ _ ↦ by simp, ?_, ?_⟩
    · simpa [CPELoss.ofReal_lossPos] using hdiff₁.differentiableOn
    · simpa [CPELoss.ofReal_lossNeg] using hdiff₂.differentiableOn
  have hS : (CPELoss.ofReal ℓ₁ ℓ₂).IsSymmetric := by
    rw [CPELoss.isSymmetric_iff]
    intro u _
    simp [ℓ₂, sub_sub_cancel]
  have ht_deriv : ∀ u : ℝ, HasDerivAt t (-3 * (1 - 2 * u) ^ 2) u := by
    intro u
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 - 2 * w) (-2) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))).congr_deriv
        (by norm_num)
    have hpow : HasDerivAt (fun w : ℝ ↦ (1 - 2 * w) ^ 3)
        (3 * (1 - 2 * u) ^ (3 - 1) * (-2)) u := hlin.pow 3
    have hdiv := hpow.div_const (2 : ℝ)
    exact ((hasDerivAt_const u (1 / 2 : ℝ)).add hdiv).congr_deriv (by ring)
  have ht_diff : Differentiable ℝ t := fun u ↦ (ht_deriv u).differentiableAt
  have ht_oo : ∀ u ∈ Ioo (0 : ℝ) 1, t u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h1 : -1 < 1 - 2 * u := by linarith [hu.2]
    have h2 : 1 - 2 * u < 1 := by linarith [hu.1]
    have habs : |1 - 2 * u| < 1 := abs_lt.mpr ⟨h1, h2⟩
    have hpow : |1 - 2 * u| ^ 3 < 1 := by
      simpa using pow_lt_pow_left₀ habs (abs_nonneg _) (by decide : 3 ≠ 0)
    rw [← abs_pow, abs_lt] at hpow
    dsimp [t]
    exact ⟨by linarith [hpow.1], by linarith [hpow.2]⟩
  have ht_cc : ∀ u ∈ Icc (0 : ℝ) 1, t u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have h1 : -1 ≤ 1 - 2 * u := by linarith [hu.2]
    have h2 : 1 - 2 * u ≤ 1 := by linarith [hu.1]
    have habs : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
    have hpow : |1 - 2 * u| ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) habs 3
    rw [← abs_pow, abs_le] at hpow
    dsimp [t]
    exact ⟨by linarith [hpow.1], by linarith [hpow.2]⟩
  have ht_bte : ∀ u ∈ Icc (0 : ℝ) 1,
      (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate u = {t u} := by
    intro u hu
    obtain ⟨u₀, hu₀, huniq⟩ := CPELoss.existsUnique_mem_bayesTiltedEstimate_ofReal
      hdiff₁.continuous.continuousOn hdiff₂.continuous.continuousOn hsc₁ hsc₂ hu
    suffices htu_mem : t u ∈ (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate u by
      ext v
      simp only [mem_singleton_iff]
      exact ⟨fun hv ↦ (huniq v hv).trans (huniq (t u) htu_mem).symm, fun h ↦ h ▸ htu_mem⟩
    rw [CPELoss.mem_bayesTiltedEstimate_iff]
    refine ⟨ht_cc u hu, le_antisymm ?_ ?_⟩
    · rw [CPELoss.bayesRiskEReal_def]
      refine le_iInf₂ fun v hv ↦ ?_
      rw [CPELoss.pointwiseRisk_ofReal, CPELoss.pointwiseRisk_ofReal, EReal.coe_le_coe_iff]
      set Φ : ℝ → ℝ := fun y ↦ u * ℓ₁ y + (1 - u) * ℓ₂ y
      have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ
          (fourThirdsAbsDeriv (y - 1 / 2) + (2 * u - 1) * k) y := fun y ↦
        (((hd₁ y).const_mul u).add ((hd₂ y).const_mul (1 - u))).congr_deriv (by ring)
      have hΦ_diff : Differentiable ℝ Φ := fun y ↦ (hΦ_deriv y).differentiableAt
      have hΦ_zero : fourThirdsAbsDeriv (t u - 1 / 2) + (2 * u - 1) * k = 0 := by
        have htcube : t u - 1 / 2 = ((1 - 2 * u) * r) ^ 3 := by
          dsimp [t]
          calc 1 / 2 + (1 - 2 * u) ^ 3 / 2 - 1 / 2
            _ = (1 - 2 * u) ^ 3 * (1 / 2) := by ring
            _ = (1 - 2 * u) ^ 3 * r ^ 3 := by rw [hr_cube]
            _ = ((1 - 2 * u) * r) ^ 3 := by ring
        rw [htcube, fourThirdsAbsDeriv_cube]
        dsimp [k]
        ring
      rcases lt_trichotomy v (t u) with hlt | rfl | hgt
      · have hanti_left : AntitoneOn Φ (Iic (t u)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Iic (t u)) hΦ_diff.continuous.continuousOn
            hΦ_diff.differentiableOn fun y hy ↦ ?_
          rw [interior_Iic] at hy
          rw [(hΦ_deriv y).deriv, ← hΦ_zero]
          have := strictMono_fourThirdsAbsDeriv (sub_lt_sub_right hy (1 / 2))
          linarith
        exact hanti_left (hlt.le : v ∈ Iic (t u)) (le_rfl : t u ∈ Iic (t u)) hlt.le
      · exact le_rfl
      · have hmono_right : MonotoneOn Φ (Ici (t u)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici (t u)) hΦ_diff.continuous.continuousOn
            hΦ_diff.differentiableOn fun y hy ↦ ?_
          rw [interior_Ici] at hy
          rw [(hΦ_deriv y).deriv, ← hΦ_zero]
          have := strictMono_fourThirdsAbsDeriv (sub_lt_sub_right hy (1 / 2))
          linarith
        exact hmono_right (le_rfl : t u ∈ Ici (t u)) (hgt.le : v ∈ Ici (t u)) hgt.le
    · rw [CPELoss.bayesRiskEReal_def]
      exact iInf₂_le (t u) (ht_cc u hu)
  have ht_half : t (1 / 2) = 1 / 2 := by norm_num [t]
  have hdt_half : deriv t (1 / 2) = 0 := by
    rw [(ht_deriv (1 / 2)).deriv]
    norm_num
  have hd1_half : deriv ℓ₁ (t (1 / 2)) = k := by
    rw [ht_half, (hd₁ (1 / 2)).deriv]
    simp [fourThirdsAbsDeriv]
  have hd2_half : deriv ℓ₂ (t (1 / 2)) = -k := by
    rw [ht_half, (hd₂ (1 / 2)).deriv]
    simp [fourThirdsAbsDeriv]
  have hlt_deriv : deriv ℓ₂ (t (1 / 2)) < deriv ℓ₁ (t (1 / 2)) := by
    rw [hd1_half, hd2_half]
    linarith
  have hnot_iff : ¬ (deriv ℓ₁ (t (1 / 2)) ≤ deriv ℓ₂ (t (1 / 2)) ↔ 0 ≤ deriv t (1 / 2)) := by
    intro hiff
    have h0 : 0 ≤ deriv t (1 / 2) := by rw [hdt_half]
    exact not_le_of_gt hlt_deriv (hiff.mpr h0)
  exact ⟨ℓ₁, ℓ₂, t, hwb, hM, hD_open, hdiff₁, hdiff₂, hS, hsc₁, hsc₂, ht_diff, ht_bte, ht_oo,
    hdt_half, hlt_deriv, hnot_iff⟩

/-- Strict monotonicity of the partial losses does not force singleton Bayes tilted estimates:
for `ℓ₁(u) = 1 - u` (strictly decreasing) and `ℓ₂(u) = u` (strictly increasing), `t_ℓ(1 / 2)`
equals the entire unit interval `[0, 1]`. -/
theorem exists_strictMono_nonSingleton_bayesTiltedEstimate :
    ∃ ℓ₁ ℓ₂ : ℝ → ℝ,
      StrictAntiOn ℓ₁ (Icc 0 1) ∧
      StrictMonoOn ℓ₂ (Icc 0 1) ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).IsWellBehaved ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).IsSymmetric ∧
      (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate (1 / 2) = Icc 0 1 ∧
      ((CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate (1 / 2)).Nontrivial ∧
      1 < ((CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate (1 / 2)).encard := by
  let ℓ₁ : ℝ → ℝ := fun u ↦ 1 - u
  let ℓ₂ : ℝ → ℝ := fun u ↦ u
  have hpr : ∀ u : ℝ, (CPELoss.ofReal ℓ₁ ℓ₂).pointwiseRisk u (1 / 2) =
      ((1 / 2 : ℝ) : EReal) := by
    intro u
    rw [CPELoss.pointwiseRisk_ofReal]
    congr 1
    dsimp [ℓ₁, ℓ₂]
    ring
  have hbr : (CPELoss.ofReal ℓ₁ ℓ₂).bayesRiskEReal (1 / 2) = ((1 / 2 : ℝ) : EReal) := by
    rw [CPELoss.bayesRiskEReal_def]
    refine le_antisymm ?_ (le_iInf₂ fun u _ ↦ by rw [hpr u])
    have h0 := iInf₂_le (f := fun u (_ : u ∈ Icc (0 : ℝ) 1) ↦
      (CPELoss.ofReal ℓ₁ ℓ₂).pointwiseRisk u (1 / 2)) 0 (left_mem_Icc.mpr zero_le_one)
    rwa [hpr 0] at h0
  have hset : (CPELoss.ofReal ℓ₁ ℓ₂).bayesTiltedEstimate (1 / 2) = Icc 0 1 := by
    ext u
    rw [CPELoss.mem_bayesTiltedEstimate_iff, hpr u, hbr]
    simp
  refine ⟨ℓ₁, ℓ₂, ?_, ?_, ?_, ?_, hset, ?_, ?_⟩
  · intro a _ b _ hab
    dsimp [ℓ₁]
    linarith
  · intro a _ b _ hab
    exact hab
  · exact CPELoss.isWellBehaved_ofReal (continuousOn_const.sub continuousOn_id) continuousOn_id
  · rw [CPELoss.isSymmetric_iff]
    intro u _
    simp [ℓ₁, ℓ₂]
  · rw [hset]
    exact ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
  · rw [hset, Set.one_lt_encard_iff]
    exact ⟨0, 1, left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩

/-! ### Symmetric label noise (SLN) and Bayes blunting twists -/

/-- Under flip probability `p ∈ [0, 1]` and clean posterior `ηc ∈ [0, 1]`, the symmetric label
noise posterior `slnPosterior p ηc` lies in `[0, 1]`. -/
theorem slnPosterior_mem_Icc {p ηc : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hη : ηc ∈ Icc (0 : ℝ) 1) :
    slnPosterior p ηc ∈ Icc 0 1 := by
  rw [slnPosterior_def]
  exact ⟨by nlinarith [hp.1, hp.2, hη.1, hη.2], by nlinarith [hp.1, hp.2, hη.1, hη.2]⟩

/-- Symmetric label noise is Bayes blunting whenever the flip probability satisfies
`p ∈ [0, 1 / 2]`. -/
theorem isBayesBlunting_slnPosterior {p ηc : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2))
    (_hη : ηc ∈ Icc (0 : ℝ) 1) :
    IsBayesBlunting ηc (slnPosterior p ηc) := by
  rw [isBayesBlunting_iff, slnPosterior_def]
  rcases le_total ηc (1 / 2) with hle | hge
  · exact Or.inl ⟨by nlinarith [hp.1, hp.2], by nlinarith [hp.1, hp.2]⟩
  · exact Or.inr ⟨by nlinarith [hp.1, hp.2], by nlinarith [hp.1, hp.2]⟩

/-- Symmetric label noise is strictly Bayes blunting whenever `0 < p ≤ 1 / 2` and `ηc ≠ 1 / 2`. -/
theorem isStrictlyBayesBlunting_slnPosterior {p ηc : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hη : ηc ≠ 1 / 2) :
    IsStrictlyBayesBlunting ηc (slnPosterior p ηc) := by
  rw [isStrictlyBayesBlunting_iff, slnPosterior_def]
  rcases lt_or_gt_of_ne hη with hlt | hgt
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- Symmetric label noise is interior strictly Bayes blunting whenever `0 < p < 1 / 2` and
`ηc ≠ 1 / 2`. -/
theorem isInteriorStrictlyBayesBlunting_slnPosterior {p ηc : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hη : ηc ≠ 1 / 2) :
    IsInteriorStrictlyBayesBlunting ηc (slnPosterior p ηc) := by
  rw [isInteriorStrictlyBayesBlunting_iff, slnPosterior_def]
  rcases lt_or_gt_of_ne hη with hlt | hgt
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_2106_09920
