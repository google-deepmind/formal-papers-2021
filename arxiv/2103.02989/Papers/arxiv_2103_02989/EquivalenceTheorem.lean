module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Pázman, Markus Hainy, Werner G.
   Müller, "A convex approach to optimum design of experiments with correlated observations",
   arXiv:2103.02989, https://arxiv.org/abs/2103.02989. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02989.Concavity
public import Papers.arxiv_2103_02989.SensitivityExchange

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The Virtual-Noise Equivalence Theorem, Suboptimality Bounds, and Exact-Design Calibration

This module formalizes concave right-hand directional derivatives in `EReal`, the resolvent
directional derivative of `M(ξ)` on the restricted design polytope `Ξ`, the equivalence theorem on
`Ξ` with its top-`n` sensitivity test and exact-design efficiency bound, and counterexamples on
genuine covariance and design carriers documenting the two statement discrepancies in Theorem 2 of
Pázman, Hainy, and Müller (`arXiv:2103.02989v3`, Sections 2.5, 3, and Appendices A.2, A.5):

1. **Concave directional derivatives and optimality in `EReal` (Appendix A.5, Lemma A3)**: defines
   `concaveSlope` and `rightDirDerivEReal`; proves `antitoneOn_concaveSlope`, unconditional `EReal`
   convergence (`tendsto_concaveSlope_nhdsGT_rightDirDerivEReal`), finite-limit agreement
   (`rightDirDerivEReal_eq_coe_of_tendsto`), maximization (`isMaxOn_iff_rightDirDerivEReal_nonpos`),
   and `δ`-suboptimality (`sSup_sub_le_of_rightDirDerivEReal_le`, `sSup_sub_le_of_dirDeriv_le`).
2. **Directional derivative of `L(ξ)` and `M(ξ)` on `Ξ` (Appendix A.5, Lemma A4)**: defines
   `dirDerivInfoMatrix`; proves `one_sub_sub_mul_auxZMatrix_inv_mul_diagonal_of_isUnit`,
   `hasDerivAt_auxLMatrix_segment_of_isUnit`, `continuousOn_dirDerivInfoMatrix`, right-hand slope
   convergence `tendsto_infoMatrix_slope_nhdsGT`, and two-sided interior differentiability
   `hasDerivAt_infoMatrix_segment_of_mem_posDesignSet`.
3. **Equivalence theorem, Remark 1, and exact-design upper bound (Sections 2.5, 3 & Appendix A.2)**:
   defines `equivGMatrix`, `equivSensitivity`, and `scaledMeanSensitivity`; proves
   `trace_mul_dirDerivInfoMatrix`, `tendsto_comp_infoMatrix_slope_nhdsGT`,
   `rightDirDerivEReal_comp_infoMatrix`, optimality equivalences across `Ξ`, `n`-sets, and injective
   `n`-tuples, automatic nonsingularity under singular vanishing (`isUnit_infoMatrix_of_isMaxOn`),
   the sharp `(κ / n) * δ` and `κ ≤ n` `- δ` suboptimality bounds, the antitone top-`n` tests, and
   `comp_exactInfoMatrix_le_of_isMaxOn`.
4. **Discrepancy counterexamples**: constructs correlated positive-definite models proving
   `exists_isMaxOn_not_unrestricted_tuple_equiv1` and
   `exists_not_unscaled_suboptimality_bound_of_gt_natCast`.

## Main declarations

- `Papers.«arxiv-2103.02989».concaveSlope`, `Papers.«arxiv-2103.02989».sub_le_concaveSlope`,
  `Papers.«arxiv-2103.02989».antitoneOn_concaveSlope`,
  `Papers.«arxiv-2103.02989».rightDirDerivEReal`,
  `Papers.«arxiv-2103.02989».tendsto_concaveSlope_nhdsGT_rightDirDerivEReal`,
  `Papers.«arxiv-2103.02989».rightDirDerivEReal_eq_coe_of_tendsto`,
  `Papers.«arxiv-2103.02989».isMaxOn_iff_rightDirDerivEReal_nonpos`,
  `Papers.«arxiv-2103.02989».sSup_sub_le_of_rightDirDerivEReal_le`,
  `Papers.«arxiv-2103.02989».isMaxOn_iff_dirDeriv_nonpos`,
  `Papers.«arxiv-2103.02989».sSup_sub_le_of_dirDeriv_le`.
- `Papers.«arxiv-2103.02989».dirDerivInfoMatrix`,
  `Papers.«arxiv-2103.02989».one_sub_sub_mul_auxZMatrix_inv_mul_diagonal_of_isUnit`,
  `Papers.«arxiv-2103.02989».hasDerivAt_auxLMatrix_segment_of_isUnit`,
  `Papers.«arxiv-2103.02989».hasDerivAt_auxLMatrix_segment`,
  `Papers.«arxiv-2103.02989».continuousOn_dirDerivInfoMatrix`,
  `Papers.«arxiv-2103.02989».tendsto_infoMatrix_slope_nhdsGT`,
  `Papers.«arxiv-2103.02989».hasDerivAt_infoMatrix_segment_of_mem_posDesignSet`.
- `Papers.«arxiv-2103.02989».equivGMatrix`, `Papers.«arxiv-2103.02989».equivSensitivity`,
  `Papers.«arxiv-2103.02989».trace_mul_dirDerivInfoMatrix`,
  `Papers.«arxiv-2103.02989».tendsto_comp_infoMatrix_slope_nhdsGT`,
  `Papers.«arxiv-2103.02989».rightDirDerivEReal_comp_infoMatrix`,
  `Papers.«arxiv-2103.02989».isMaxOn_comp_infoMatrix_iff_forall_mem_designPolytope`,
  `Papers.«arxiv-2103.02989».isMaxOn_comp_infoMatrix_iff_forall_finset_card`,
  `Papers.«arxiv-2103.02989».isMaxOn_comp_infoMatrix_iff_forall_injective`,
  `Papers.«arxiv-2103.02989».isUnit_infoMatrix_of_isMaxOn`,
  `Papers.«arxiv-2103.02989».isMaxOn_comp_infoMatrix_iff_isUnit_and_forall_injective`,
  `Papers.«arxiv-2103.02989».sSup_comp_infoMatrix_sub_smul_le_of_forall_injective`,
  `Papers.«arxiv-2103.02989».sSup_comp_infoMatrix_sub_le_of_le_natCast`.
- `Papers.«arxiv-2103.02989».scaledMeanSensitivity`,
  `Papers.«arxiv-2103.02989».exists_antitone_equiv_equivSensitivity`,
  `Papers.«arxiv-2103.02989».forall_injective_equivSensitivity_le_iff_top_sum_le`,
  `Papers.«arxiv-2103.02989».forall_injective_equivSensitivity_le_add_iff_top_sum_le`,
  `Papers.«arxiv-2103.02989».comp_exactInfoMatrix_le_of_isMaxOn`,
  `Papers.«arxiv-2103.02989».comp_exactInfoMatrix_le_sSup_designPolytope`,
  `Papers.«arxiv-2103.02989».exists_isMaxOn_not_unrestricted_tuple_equiv1`,
  `Papers.«arxiv-2103.02989».exists_not_unscaled_suboptimality_bound_of_gt_natCast`.

## Source correspondence

- Appendix A.5, Lemma A3 (`\label{A6}`, lines 1085–1165) & Lemma A4 (`\label{eq:dL_dalpha}`,
  `\label{eq:lim_M_alpha0}`, lines 1182–1330): Sections 1–2.
- Section 2.5, Theorem 2 (`\label{equivt1}`, `\label{equiv1}`, `\label{equiv1_delta}`,
  `\label{equiv1_phi}`, lines 469–508), Remark 1 (lines 510–533), Section 3 (line 556), and
  Appendix A.2 (`\label{A1}`, `\label{eq:pi}`, `\label{A5}`, lines 885–944): Section 3.

## Formalization notes

1. **Distinctness of `n`-tuples (`phm.tex`, lines 489–505, `arXiv:2103.02989v3`)**: Equations
   `\label{equiv1}` and `\label{equiv1_delta}` omit pairwise distinctness of `(z_1, ..., z_n)`.
   Allowing repetitions reaches `max_{x ∈ X} h(x, ξ̄)`, corresponding to a Dirac mass outside `Ξ`
   for `n ≥ 2`; Remark 1 (lines 521–532) and Appendix A.2 (lines 933–939) require
   `Function.Injective z` (`T.card = n`). See `exists_isMaxOn_not_unrestricted_tuple_equiv1`.
2. **Prefactor `κ / n` in the `δ`-bound (`phm.tex`, lines 498–505 and 941–943)**: Equation
   `\label{equiv1_delta}` gives `∑_x (μ(x) - ξ̄(x)) h(x, ξ̄) ≤ δ`, so `\label{eq:pi}` yields
   `π(ξ̄, μ) ≤ (κ / n) δ` and `sup_{ξ ∈ Ξ} Φ(M(ξ)) - (κ / n) δ ≤ Φ(M(ξ̄))`. For `κ > n` (possible
   when `λ_min(C) > n`, e.g. line 700), `- δ` can fail; see
   `exists_not_unscaled_suboptimality_bound_of_gt_natCast`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02989

open Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Concave Directional Derivatives and Optimality in `EReal` -/

section ConcaveDirectionalDerivative

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Difference quotient `(φ ((1 - α) • ξ_bar + α • μ) - φ ξ_bar) / α` of a real-valued functional
`φ : E → ℝ` from `ξ_bar` toward `μ` at step size `α : ℝ`. -/
def concaveSlope (φ : E → ℝ) (ξ_bar μ : E) (α : ℝ) : ℝ :=
  (φ ((1 - α) • ξ_bar + α • μ) - φ ξ_bar) / α

theorem concaveSlope_def (φ : E → ℝ) (ξ_bar μ : E) (α : ℝ) :
    concaveSlope φ ξ_bar μ α = (φ ((1 - α) • ξ_bar + α • μ) - φ ξ_bar) / α := by rfl

@[simp, grind =]
theorem concaveSlope_self (φ : E → ℝ) (ξ_bar : E) (α : ℝ) :
    concaveSlope φ ξ_bar ξ_bar α = 0 := by
  have hseg : (1 - α) • ξ_bar + α • ξ_bar = ξ_bar := by module
  simp [concaveSlope_def, hseg]

@[simp, grind =]
theorem concaveSlope_zero (φ : E → ℝ) (ξ_bar μ : E) :
    concaveSlope φ ξ_bar μ 0 = 0 := by
  simp [concaveSlope_def]

@[simp, grind =]
theorem concaveSlope_one (φ : E → ℝ) (ξ_bar μ : E) :
    concaveSlope φ ξ_bar μ 1 = φ μ - φ ξ_bar := by
  simp [concaveSlope_def]

/-- For a concave function `φ` on `S`, `ξ_bar, μ ∈ S`, and `α ∈ Ioo 0 1`, the secant difference
`φ μ - φ ξ_bar` is bounded above by `concaveSlope φ ξ_bar μ α`. -/
theorem sub_le_concaveSlope {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ) {ξ_bar μ : E}
    (hξ : ξ_bar ∈ S) (hμ : μ ∈ S) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    φ μ - φ ξ_bar ≤ concaveSlope φ ξ_bar μ α := by
  have hconc := hφ.2 hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  simp only [smul_eq_mul] at hconc
  rw [concaveSlope_def, le_div_iff₀ hα.1]
  linarith

/-- For a concave function `φ` on `S` and any `ξ_bar, μ ∈ S`, the difference quotient
`concaveSlope φ ξ_bar μ` is nonincreasing (`AntitoneOn`) on `Ioo 0 1`. -/
theorem antitoneOn_concaveSlope {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ) {ξ_bar μ : E}
    (hξ : ξ_bar ∈ S) (hμ : μ ∈ S) :
    AntitoneOn (concaveSlope φ ξ_bar μ) (Ioo (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ h12
  let t : ℝ := α₁ / α₂
  have ht_pos : 0 < t := div_pos hα₁.1 hα₂.1
  have ht_le_one : t ≤ 1 := (div_le_one hα₂.1).mpr h12
  have ht_mul : t * α₂ = α₁ := div_mul_cancel₀ α₁ hα₂.1.ne'
  let ξ₂ : E := (1 - α₂) • ξ_bar + α₂ • μ
  have hξ₂ : ξ₂ ∈ S := hφ.1 hξ hμ (sub_nonneg.mpr hα₂.2.le) hα₂.1.le (sub_add_cancel 1 α₂)
  have hcomb : (1 - t) • ξ_bar + t • ξ₂ = (1 - α₁) • ξ_bar + α₁ • μ := by
    dsimp [ξ₂]
    calc (1 - t) • ξ_bar + t • ((1 - α₂) • ξ_bar + α₂ • μ)
        = ((1 - t) + t * (1 - α₂)) • ξ_bar + (t * α₂) • μ := by
            rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      _ = (1 - α₁) • ξ_bar + α₁ • μ := by
            rw [ht_mul]
            congr 1
            have hcoef : (1 - t) + t * (1 - α₂) = 1 - t * α₂ := by ring
            rw [hcoef, ht_mul]
  have hconc := hφ.2 hξ hξ₂ (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have hdiff : t * (φ ξ₂ - φ ξ_bar) ≤ φ ((1 - α₁) • ξ_bar + α₁ • μ) - φ ξ_bar := by linarith
  rw [concaveSlope_def, concaveSlope_def, div_le_div_iff₀ hα₂.1 hα₁.1]
  have hmul := mul_le_mul_of_nonneg_right hdiff hα₂.1.le
  have htsimp : t * (φ ξ₂ - φ ξ_bar) * α₂ = (φ ξ₂ - φ ξ_bar) * α₁ := by
    calc t * (φ ξ₂ - φ ξ_bar) * α₂ = (φ ξ₂ - φ ξ_bar) * (t * α₂) := by ring
      _ = (φ ξ₂ - φ ξ_bar) * α₁ := by rw [ht_mul]
  rwa [htsimp] at hmul

/-- Extended-real right-hand directional derivative
`π(ξ_bar, μ) = ⨆ α ∈ Ioo 0 1, (concaveSlope φ ξ_bar μ α : EReal)` of `φ` at `ξ_bar` toward `μ`. -/
def rightDirDerivEReal (φ : E → ℝ) (ξ_bar μ : E) : EReal :=
  ⨆ α ∈ Ioo (0 : ℝ) 1, ((concaveSlope φ ξ_bar μ α : ℝ) : EReal)

theorem rightDirDerivEReal_def (φ : E → ℝ) (ξ_bar μ : E) :
    rightDirDerivEReal φ ξ_bar μ =
      ⨆ α ∈ Ioo (0 : ℝ) 1, ((concaveSlope φ ξ_bar μ α : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem rightDirDerivEReal_self (φ : E → ℝ) (ξ_bar : E) :
    rightDirDerivEReal φ ξ_bar ξ_bar = 0 := by
  have hne : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [rightDirDerivEReal_def]
  simp only [concaveSlope_self, EReal.coe_zero]
  exact biSup_const hne

/-- Every step-size slope on `Ioo 0 1` is bounded above in `EReal` by `rightDirDerivEReal`. -/
theorem concaveSlope_le_rightDirDerivEReal (φ : E → ℝ) (ξ_bar μ : E) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ((concaveSlope φ ξ_bar μ α : ℝ) : EReal) ≤ rightDirDerivEReal φ ξ_bar μ := by
  rw [rightDirDerivEReal_def]
  exact le_biSup (fun β : ℝ ↦ ((concaveSlope φ ξ_bar μ β : ℝ) : EReal)) hα

/-- For a concave function `φ` on `S` and `ξ_bar, μ ∈ S`, `φ μ - φ ξ_bar` is bounded above in
`EReal` by `rightDirDerivEReal φ ξ_bar μ`. -/
theorem sub_le_rightDirDerivEReal {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ) {ξ_bar μ : E}
    (hξ : ξ_bar ∈ S) (hμ : μ ∈ S) :
    ((φ μ - φ ξ_bar : ℝ) : EReal) ≤ rightDirDerivEReal φ ξ_bar μ := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (EReal.coe_le_coe_iff.mpr (sub_le_concaveSlope hφ hξ hμ hhalf)).trans
    (concaveSlope_le_rightDirDerivEReal φ ξ_bar μ hhalf)

/-- `rightDirDerivEReal φ ξ_bar μ` is never `⊥` (`-∞`). -/
theorem rightDirDerivEReal_ne_bot (φ : E → ℝ) (ξ_bar μ : E) :
    rightDirDerivEReal φ ξ_bar μ ≠ ⊥ := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le
    (concaveSlope_le_rightDirDerivEReal φ ξ_bar μ hhalf))

/-- **Existence of right-hand directional derivatives in `EReal`**: for every concave function `φ`
on `S` and `ξ_bar, μ ∈ S`, `concaveSlope φ ξ_bar μ α` converges in `EReal` as `α → 0⁺` to
`rightDirDerivEReal φ ξ_bar μ`. -/
theorem tendsto_concaveSlope_nhdsGT_rightDirDerivEReal {S : Set E} {φ : E → ℝ}
    (hφ : ConcaveOn ℝ S φ) {ξ_bar μ : E} (hξ : ξ_bar ∈ S) (hμ : μ ∈ S) :
    Tendsto (fun α : ℝ ↦ ((concaveSlope φ ξ_bar μ α : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (rightDirDerivEReal φ ξ_bar μ)) := by
  have hne : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hanti : AntitoneOn (fun α : ℝ ↦ ((concaveSlope φ ξ_bar μ α : ℝ) : EReal)) (Ioo (0 : ℝ) 1) :=
    fun _ h₁ _ h₂ hle ↦ EReal.coe_le_coe_iff.mpr (antitoneOn_concaveSlope hφ hξ hμ h₁ h₂ hle)
  have htend := hanti.tendsto_nhdsWithin_Ioo_right hne (OrderTop.bddAbove _)
  rwa [sSup_image, ← rightDirDerivEReal_def] at htend

/-- If `concaveSlope φ ξ_bar μ` converges in `ℝ` to `r` as `α → 0⁺` for a concave function `φ` on
`S` and `ξ_bar, μ ∈ S`, then `rightDirDerivEReal φ ξ_bar μ = (r : EReal)`. -/
theorem rightDirDerivEReal_eq_coe_of_tendsto {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar μ : E} (hξ : ξ_bar ∈ S) (hμ : μ ∈ S) {r : ℝ}
    (htend : Tendsto (concaveSlope φ ξ_bar μ) (𝓝[>] 0) (𝓝 r)) :
    rightDirDerivEReal φ ξ_bar μ = (r : EReal) :=
  tendsto_nhds_unique (tendsto_concaveSlope_nhdsGT_rightDirDerivEReal hφ hξ hμ)
    (EReal.tendsto_coe.mpr htend)

/-- **Concave optimality characterization in `EReal`**: for a concave function `φ` on `S` and
`ξ_bar ∈ S`, `ξ_bar` maximizes `φ` on `S` if and only if `rightDirDerivEReal φ ξ_bar μ ≤ 0` for all
`μ ∈ S`. -/
theorem isMaxOn_iff_rightDirDerivEReal_nonpos {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) :
    IsMaxOn φ S ξ_bar ↔ ∀ μ ∈ S, rightDirDerivEReal φ ξ_bar μ ≤ 0 := by
  refine ⟨fun hmax μ hμ ↦ ?_, fun hle μ hμ ↦ ?_⟩
  · rw [rightDirDerivEReal_def]
    refine iSup₂_le fun α hα ↦ ?_
    have hcomb : (1 - α) • ξ_bar + α • μ ∈ S :=
      hφ.1 hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
    have hslope : concaveSlope φ ξ_bar μ α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax hcomb)) hα.1.le
    exact EReal.coe_nonpos.mpr hslope
  · have hsub : ((φ μ - φ ξ_bar : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) :=
      (sub_le_rightDirDerivEReal hφ hξ hμ).trans (hle μ hμ)
    exact sub_nonpos.mp (EReal.coe_le_coe_iff.mp hsub)

/-- Pointwise `δ`-suboptimality bound from `rightDirDerivEReal`: if `φ` is concave on `S`,
`ξ_bar ∈ S`, and `rightDirDerivEReal φ ξ_bar μ ≤ δ` for all `μ ∈ S`, then `φ μ - δ ≤ φ ξ_bar` for
all `μ ∈ S`. -/
theorem sub_le_of_rightDirDerivEReal_le {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) {δ : ℝ}
    (hδ : ∀ μ ∈ S, rightDirDerivEReal φ ξ_bar μ ≤ (δ : EReal)) :
    ∀ μ ∈ S, φ μ - δ ≤ φ ξ_bar := by
  intro μ hμ
  have hle : φ μ - φ ξ_bar ≤ δ :=
    EReal.coe_le_coe_iff.mp ((sub_le_rightDirDerivEReal hφ hξ hμ).trans (hδ μ hμ))
  linarith

/-- Uniform upper-boundedness of `φ '' S` whenever `rightDirDerivEReal φ ξ_bar μ ≤ δ` across `S`. -/
theorem bddAbove_image_of_rightDirDerivEReal_le {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) {δ : ℝ}
    (hδ : ∀ μ ∈ S, rightDirDerivEReal φ ξ_bar μ ≤ (δ : EReal)) :
    BddAbove (φ '' S) := by
  refine ⟨φ ξ_bar + δ, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  linarith [sub_le_of_rightDirDerivEReal_le hφ hξ hδ μ hμ]

/-- Supremum `δ`-suboptimality bound from `rightDirDerivEReal`: if `φ` is concave on `S`,
`ξ_bar ∈ S`, and `rightDirDerivEReal φ ξ_bar μ ≤ δ` for all `μ ∈ S`, then
`sSup (φ '' S) - δ ≤ φ ξ_bar`. -/
theorem sSup_sub_le_of_rightDirDerivEReal_le {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) {δ : ℝ}
    (hδ : ∀ μ ∈ S, rightDirDerivEReal φ ξ_bar μ ≤ (δ : EReal)) :
    sSup (φ '' S) - δ ≤ φ ξ_bar := by
  have hsup : sSup (φ '' S) ≤ φ ξ_bar + δ := by
    refine csSup_le ⟨φ ξ_bar, mem_image_of_mem φ hξ⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    linarith [sub_le_of_rightDirDerivEReal_le hφ hξ hδ μ hμ]
  linarith

/-- Finite real-limit optimality characterization: when `φ` is concave on `S`, `ξ_bar ∈ S`, and
`concaveSlope φ ξ_bar μ` converges to `π μ : ℝ` as `α → 0⁺` for every `μ ∈ S`, `IsMaxOn φ S ξ_bar`
holds if and only if `∀ μ ∈ S, π μ ≤ 0`. -/
theorem isMaxOn_iff_dirDeriv_nonpos {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) {π : E → ℝ}
    (hπ : ∀ μ ∈ S, Tendsto (concaveSlope φ ξ_bar μ) (𝓝[>] 0) (𝓝 (π μ))) :
    IsMaxOn φ S ξ_bar ↔ ∀ μ ∈ S, π μ ≤ 0 := by
  rw [isMaxOn_iff_rightDirDerivEReal_nonpos hφ hξ]
  refine forall₂_congr fun μ hμ ↦ ?_
  rw [rightDirDerivEReal_eq_coe_of_tendsto hφ hξ hμ (hπ μ hμ), EReal.coe_nonpos]

/-- Finite real-limit pointwise `δ`-suboptimality bound for a concave function `φ` on `S`. -/
theorem sub_le_of_dirDeriv_le {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) {π : E → ℝ}
    (hπ : ∀ μ ∈ S, Tendsto (concaveSlope φ ξ_bar μ) (𝓝[>] 0) (𝓝 (π μ))) {δ : ℝ}
    (hδ : ∀ μ ∈ S, π μ ≤ δ) :
    ∀ μ ∈ S, φ μ - δ ≤ φ ξ_bar := by
  refine sub_le_of_rightDirDerivEReal_le hφ hξ fun μ hμ ↦ ?_
  rw [rightDirDerivEReal_eq_coe_of_tendsto hφ hξ hμ (hπ μ hμ)]
  exact EReal.coe_le_coe_iff.mpr (hδ μ hμ)

/-- Finite real-limit supremum `δ`-suboptimality bound: `sSup (φ '' S) - δ ≤ φ ξ_bar`. -/
theorem sSup_sub_le_of_dirDeriv_le {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {ξ_bar : E} (hξ : ξ_bar ∈ S) {π : E → ℝ}
    (hπ : ∀ μ ∈ S, Tendsto (concaveSlope φ ξ_bar μ) (𝓝[>] 0) (𝓝 (π μ))) {δ : ℝ}
    (hδ : ∀ μ ∈ S, π μ ≤ δ) :
    sSup (φ '' S) - δ ≤ φ ξ_bar := by
  refine sSup_sub_le_of_rightDirDerivEReal_le hφ hξ fun μ hμ ↦ ?_
  rw [rightDirDerivEReal_eq_coe_of_tendsto hφ hξ hμ (hπ μ hμ)]
  exact EReal.coe_le_coe_iff.mpr (hδ μ hμ)

end ConcaveDirectionalDerivative

/-! ### 2. Directional Derivative of `L(ξ)` and `M(ξ)` on `Ξ` -/

section DirDerivInfoMatrix

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- Directional derivative matrix
`(κ / n) • (Fᵀ * T(ξ_bar)ᵀ * diagonal (μ - ξ_bar) * T(ξ_bar) * F)` of `auxLMatrix` and `infoMatrix`
at `ξ_bar` toward `μ`. -/
def dirDerivInfoMatrix (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ_bar μ : X → ℝ) : Matrix P P ℝ :=
  (κ / (n : ℝ)) •
    (Fᵀ * (auxTMatrix C κ n ξ_bar)ᵀ * Matrix.diagonal (μ - ξ_bar) *
      auxTMatrix C κ n ξ_bar * F)

theorem dirDerivInfoMatrix_def (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ_bar μ : X → ℝ) :
    dirDerivInfoMatrix C F κ n ξ_bar μ =
      (κ / (n : ℝ)) •
        (Fᵀ * (auxTMatrix C κ n ξ_bar)ᵀ * Matrix.diagonal (μ - ξ_bar) *
          auxTMatrix C κ n ξ_bar * F) := by rfl

@[simp, grind =]
theorem dirDerivInfoMatrix_self (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ_bar : X → ℝ) :
    dirDerivInfoMatrix C F κ n ξ_bar ξ_bar = 0 := by
  simp [dirDerivInfoMatrix_def]

/-- `dirDerivInfoMatrix C F κ n ξ_bar μ` is symmetric (`IsHermitian`) for all arguments. -/
theorem isHermitian_dirDerivInfoMatrix (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ_bar μ : X → ℝ) :
    (dirDerivInfoMatrix C F κ n ξ_bar μ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, dirDerivInfoMatrix_def, Matrix.transpose_smul]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- General resolvent push-through identity
`1 - (C - κ • 1) * Z(ξ)⁻¹ * diagonal ξ = (κ / n) • T(ξ)`, requiring only symmetry of `C` and
invertibility of `auxZMatrix C κ n ξ`. -/
theorem one_sub_sub_mul_auxZMatrix_inv_mul_diagonal_of_isUnit {C : Matrix X X ℝ}
    (hC : C.IsHermitian) {κ : ℝ} {n : ℕ} {ξ : X → ℝ} (hZ : IsUnit (auxZMatrix C κ n ξ)) :
    (1 : Matrix X X ℝ) -
        (C - κ • (1 : Matrix X X ℝ)) * (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ =
      (κ / (n : ℝ)) • auxTMatrix C κ n ξ := by
  let A := C - κ • (1 : Matrix X X ℝ)
  let D := Matrix.diagonal ξ
  let Z := auxZMatrix C κ n ξ
  let c := κ / (n : ℝ)
  have hZ_det : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hZt_det : IsUnit Zᵀ.det := by rwa [Matrix.det_transpose]
  have hDA : D * A = Z - c • (1 : Matrix X X ℝ) := by simp [Z, A, D, c, auxZMatrix_def]
  have hZinvDA : Z⁻¹ * (D * A) = 1 - c • Z⁻¹ := by
    rw [hDA, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hZ_det, Matrix.mul_smul, Matrix.mul_one]
  have hmul : (1 - A * Z⁻¹ * D) * Zᵀ = c • (1 : Matrix X X ℝ) := by
    rw [transpose_auxZMatrix hC]
    change (1 - A * Z⁻¹ * D) * (A * D + c • 1) = c • 1
    calc (1 - A * Z⁻¹ * D) * (A * D + c • 1)
        = (A * D + c • 1) - A * (Z⁻¹ * (D * A)) * D - c • (A * Z⁻¹ * D) := by
            rw [Matrix.sub_mul 1 (A * Z⁻¹ * D), Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc, sub_add_eq_sub_sub]
      _ = (A * D + c • 1) - A * (1 - c • Z⁻¹) * D - c • (A * Z⁻¹ * D) := by rw [hZinvDA]
      _ = (A * D + c • 1) - (A * D - c • (A * Z⁻¹ * D)) - c • (A * Z⁻¹ * D) := by
            rw [Matrix.mul_sub A 1 (c • Z⁻¹), Matrix.mul_one,
              Matrix.sub_mul A (A * (c • Z⁻¹)) D, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc A Z⁻¹ D]
      _ = c • 1 := by abel
  rw [auxTMatrix_eq_transpose_auxZMatrix_inv hC]
  calc (1 : Matrix X X ℝ) - A * Z⁻¹ * D
      = ((1 - A * Z⁻¹ * D) * Zᵀ) * (Zᵀ)⁻¹ := by
          rw [Matrix.mul_assoc _ Zᵀ, Matrix.mul_nonsing_inv _ hZt_det, Matrix.mul_one]
    _ = c • (Zᵀ)⁻¹ := by rw [hmul, Matrix.smul_mul, Matrix.one_mul]

private lemma continuous_auxZMatrix_local (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) :
    Continuous (auxZMatrix C κ n) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [auxZMatrix_apply_same]; fun_prop
  · simp only [auxZMatrix_apply_of_ne C κ n _ hij]; fun_prop

private lemma continuousOn_auxZMatrix_inv {C : Matrix X X ℝ} (hC : C.PosDef) {κ : ℝ}
    (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun ξ ↦ (auxZMatrix C κ n ξ)⁻¹) (designPolytope X n) := by
  intro ξ hξ
  have hdet : IsUnit (auxZMatrix C κ n ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_auxZMatrix_of_posDef hC hκ hn (mem_designPolytope_iff.mp hξ).2)
  have hinv : ContinuousAt (fun M : Matrix X X ℝ ↦ M⁻¹) (auxZMatrix C κ n ξ) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet.ne_zero)
  exact (hinv.comp (continuous_auxZMatrix_local C κ n).continuousAt).continuousWithinAt

/-- Continuity of `ξ_bar ↦ dirDerivInfoMatrix C F κ n ξ_bar μ` across the entire polytope
`designPolytope X n` under `C.PosDef`, `0 < κ`, and `1 ≤ n`. -/
theorem continuousOn_dirDerivInfoMatrix {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (μ : X → ℝ) :
    ContinuousOn (fun ξ_bar ↦ dirDerivInfoMatrix C F κ n ξ_bar μ) (designPolytope X n) := by
  have hZinv : ContinuousOn (fun ξ ↦ (auxZMatrix C κ n ξ)⁻¹) (designPolytope X n) :=
    continuousOn_auxZMatrix_inv hC hκ hn
  have htr : Continuous (fun M : Matrix X X ℝ ↦ Mᵀ) :=
    continuous_matrix fun i j ↦ by simp only [Matrix.transpose_apply]; fun_prop
  have hT : ContinuousOn (auxTMatrix C κ n) (designPolytope X n) :=
    (htr.comp_continuousOn hZinv).congr fun ξ _ ↦ by
      simp only [Function.comp_apply, ← transpose_auxTMatrix hC.isHermitian,
        Matrix.transpose_transpose]
  have hTt : ContinuousOn (fun ξ ↦ (auxTMatrix C κ n ξ)ᵀ) (designPolytope X n) :=
    hZinv.congr fun ξ _ ↦ transpose_auxTMatrix hC.isHermitian κ n ξ
  have hdiag : Continuous (fun ξ_bar : X → ℝ ↦ Matrix.diagonal (μ - ξ_bar)) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.sub_apply]; fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  have hsand : Continuous (fun M : Matrix X X ℝ ↦ (κ / (n : ℝ)) • (Fᵀ * M * F)) := by
    refine continuous_matrix fun p q ↦ ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    fun_prop
  exact (hsand.comp_continuousOn ((hTt.mul hdiag.continuousOn).mul hT)).congr fun ξ_bar _ ↦ by
    simp only [Function.comp_apply, Pi.mul_apply, dirDerivInfoMatrix_def, Matrix.mul_assoc]

/-- Continuity of `ξ_bar ↦ dirDerivInfoMatrix C F κ n ξ_bar μ` on `designPolytope X n` when
`0 < κ < minEigenvalue C hC` and `1 ≤ n`. -/
theorem continuousOn_dirDerivInfoMatrix_of_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) (μ : X → ℝ) :
    ContinuousOn (fun ξ_bar ↦ dirDerivInfoMatrix C F κ n ξ_bar μ) (designPolytope X n) :=
  continuousOn_dirDerivInfoMatrix (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ) F hκ₀ hn μ

end DirDerivInfoMatrix

section SegmentAlgebraHelpers

private lemma diagonal_segment_eq {X : Type*} [DecidableEq X] (ξ_bar μ : X → ℝ) (α : ℝ) :
    Matrix.diagonal ((1 - α) • ξ_bar + α • μ) =
      Matrix.diagonal ξ_bar + α • Matrix.diagonal (μ - ξ_bar) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

private lemma auxZMatrix_segment_eq {X : Type*} [Fintype X] [DecidableEq X] (C : Matrix X X ℝ)
    (κ : ℝ) (n : ℕ) (ξ_bar μ : X → ℝ) (α : ℝ) :
    auxZMatrix C κ n ((1 - α) • ξ_bar + α • μ) =
      auxZMatrix C κ n ξ_bar +
        α • (Matrix.diagonal (μ - ξ_bar) * (C - κ • (1 : Matrix X X ℝ))) := by
  rw [auxZMatrix_def, auxZMatrix_def, diagonal_segment_eq, Matrix.add_mul, Matrix.smul_mul]
  abel

end SegmentAlgebraHelpers

section DirDerivInfoMatrixHelpers

variable {X P : Type*} [Fintype X] [DecidableEq X]

private lemma hasDerivAt_matrix_inv {A : ℝ → Matrix X X ℝ} {A' : Matrix X X ℝ} {α : ℝ}
    (hA : HasDerivAt A A' α) (hunit : IsUnit (A α)) :
    HasDerivAt (fun β : ℝ ↦ (A β)⁻¹) (-(A α)⁻¹ * A' * (A α)⁻¹) α := by
  let u : (Matrix X X ℝ)ˣ := hunit.unit
  have hu : (u : Matrix X X ℝ) = A α := IsUnit.unit_spec hunit
  have hu_inv : ((u⁻¹ : (Matrix X X ℝ)ˣ) : Matrix X X ℝ) = (A α)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hu]
    exact u.mul_inv
  have hinv_fderiv : HasFDerivAt (fun M : Matrix X X ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix X X ℝ) (A α)⁻¹ (A α)⁻¹) (A α) := by
    have hfun : (fun M : Matrix X X ℝ ↦ M⁻¹) = Ring.inverse :=
      funext fun M ↦ Matrix.nonsing_inv_eq_ringInverse (A := M)
    rw [hfun, ← hu_inv, ← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  exact (hinv_fderiv.comp_hasDerivAt α hA).congr_deriv (by
    change -((A α)⁻¹ * A' * (A α)⁻¹) = -(A α)⁻¹ * A' * (A α)⁻¹
    simp only [Matrix.neg_mul])

private lemma auxZMatrix_eq_diagonal_mul_auxHMatrix (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    {ξ : X → ℝ} (hξ : ∀ x : X, ξ x ≠ 0) :
    auxZMatrix C κ n ξ = Matrix.diagonal ξ * auxHMatrix C κ n ξ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [auxZMatrix_apply_same, Matrix.diagonal_mul, auxHMatrix_apply_same]
    calc ξ x * (C x x - κ) + κ / (n : ℝ)
        = ξ x * (C x x - κ) + (κ / (n : ℝ)) * (ξ x * (ξ x)⁻¹) := by
            rw [mul_inv_cancel₀ (hξ x), mul_one]
      _ = ξ x * (C x x - κ + κ / (n : ℝ) * (ξ x)⁻¹) := by ring
  · rw [auxZMatrix_apply_of_ne C κ n ξ hxy, Matrix.diagonal_mul,
      auxHMatrix_apply_of_ne C κ n ξ hxy]

private lemma auxLMatrix_eq_infoMatrix_of_forall_ne_zero_of_isUnit_auxHMatrix
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {ξ : X → ℝ}
    (hξ : ∀ x : X, ξ x ≠ 0) (hH : IsUnit (auxHMatrix C κ n ξ)) :
    auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ := by
  have hH_det : IsUnit (auxHMatrix C κ n ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hD_det : IsUnit (Matrix.diagonal ξ).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ hξ x
  have hZ_det : IsUnit (auxZMatrix C κ n ξ).det := by
    rw [auxZMatrix_eq_diagonal_mul_auxHMatrix C κ n hξ, Matrix.det_mul]
    exact hD_det.mul hH_det
  have hmul : auxZMatrix C κ n ξ * (auxHMatrix C κ n ξ)⁻¹ = Matrix.diagonal ξ := by
    rw [auxZMatrix_eq_diagonal_mul_auxHMatrix C κ n hξ, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hH_det, Matrix.mul_one]
  have hker : (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ = (auxHMatrix C κ n ξ)⁻¹ := by
    rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZ_det, Matrix.one_mul]
  rw [auxLMatrix_def, Matrix.mul_assoc Fᵀ, hker, infoMatrix_eq_auxHMatrix_inv C F κ n hξ]

end DirDerivInfoMatrixHelpers

section DirDerivInfoMatrixCalculus

variable {X P : Type*} [Fintype X] [DecidableEq X] [Finite P]

/-- **Segment derivative of `L(ξ)` at `α = 0` under `IsUnit (auxZMatrix C κ n ξ_bar)`**: for any
symmetric `C` and direction `μ : X → ℝ`, `α ↦ auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ)` has
derivative `dirDerivInfoMatrix C F κ n ξ_bar μ` at `0`. -/
theorem hasDerivAt_auxLMatrix_segment_of_isUnit {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {ξ_bar : X → ℝ} (hZ : IsUnit (auxZMatrix C κ n ξ_bar))
    (μ : X → ℝ) :
    HasDerivAt (fun α : ℝ ↦ auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ))
      (dirDerivInfoMatrix C F κ n ξ_bar μ) 0 := by
  cases nonempty_fintype P
  let Δ := Matrix.diagonal (μ - ξ_bar)
  let A := C - κ • (1 : Matrix X X ℝ)
  have hZ0_eq : auxZMatrix C κ n ((1 - (0 : ℝ)) • ξ_bar + (0 : ℝ) • μ) = auxZMatrix C κ n ξ_bar :=
    by simp
  have hZ_deriv : HasDerivAt (fun α : ℝ ↦ auxZMatrix C κ n ((1 - α) • ξ_bar + α • μ))
      (Δ * A) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (Δ * A)).const_add (auxZMatrix C κ n ξ_bar)
    rw [one_smul] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (auxZMatrix_segment_eq C κ n ξ_bar μ))
  have hZinv_deriv := hasDerivAt_matrix_inv hZ_deriv (hZ0_eq.symm ▸ hZ)
  rw [hZ0_eq] at hZinv_deriv
  have hD_deriv : HasDerivAt (fun α : ℝ ↦ Matrix.diagonal ((1 - α) • ξ_bar + α • μ)) Δ 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add (Matrix.diagonal ξ_bar)
    rw [one_smul] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (diagonal_segment_eq ξ_bar μ))
  have hK_deriv := hZinv_deriv.mul hD_deriv
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hK_deriv
  have hK_simp :
      (-(auxZMatrix C κ n ξ_bar)⁻¹ * (Δ * A) * (auxZMatrix C κ n ξ_bar)⁻¹) *
          Matrix.diagonal ξ_bar +
        (auxZMatrix C κ n ξ_bar)⁻¹ * Δ =
      (κ / (n : ℝ)) • ((auxTMatrix C κ n ξ_bar)ᵀ * Δ * auxTMatrix C κ n ξ_bar) := by
    let Zinv := (auxZMatrix C κ n ξ_bar)⁻¹
    calc (-Zinv * (Δ * A) * Zinv) * Matrix.diagonal ξ_bar + Zinv * Δ
        = Zinv * Δ * 1 - Zinv * Δ * (A * Zinv * Matrix.diagonal ξ_bar) := by
            rw [Matrix.mul_one]; simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_neg_add]
      _ = Zinv * Δ * (1 - A * Zinv * Matrix.diagonal ξ_bar) := (Matrix.mul_sub _ _ _).symm
      _ = Zinv * Δ * ((κ / (n : ℝ)) • auxTMatrix C κ n ξ_bar) := by
            rw [one_sub_sub_mul_auxZMatrix_inv_mul_diagonal_of_isUnit hC hZ]
      _ = (κ / (n : ℝ)) • ((auxTMatrix C κ n ξ_bar)ᵀ * Δ * auxTMatrix C κ n ξ_bar) := by
            dsimp [Zinv]; rw [Matrix.mul_smul, ← transpose_auxTMatrix hC]
  let sandLin : Matrix X X ℝ →ₗ[ℝ] Matrix P P ℝ :=
    { toFun := fun M ↦ Fᵀ * M * F
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hsand_cont : Continuous sandLin := by
    change Continuous (fun M : Matrix X X ℝ ↦ Fᵀ * M * F)
    refine continuous_matrix fun p q ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  let sandCLM : Matrix X X ℝ →L[ℝ] Matrix P P ℝ := ⟨sandLin, hsand_cont⟩
  have hcomp := sandCLM.hasFDerivAt.comp_hasDerivAt 0 (hK_deriv.congr_deriv hK_simp)
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun α ↦ by simp [sandCLM, sandLin, auxLMatrix_def, Matrix.mul_assoc]
  · change Fᵀ * ((κ / (n : ℝ)) • ((auxTMatrix C κ n ξ_bar)ᵀ * Δ * auxTMatrix C κ n ξ_bar)) * F =
      dirDerivInfoMatrix C F κ n ξ_bar μ
    rw [dirDerivInfoMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Δ, Matrix.mul_assoc]

/-- **Segment derivative of `L(ξ)` on `Ξ` under `C.PosDef`**: for `C.PosDef`, `0 < κ`, `1 ≤ n`,
`ξ_bar ∈ designPolytope X n`, and any `μ : X → ℝ`, the segment map
`α ↦ auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ)` has derivative
`dirDerivInfoMatrix C F κ n ξ_bar μ` at `0`. -/
theorem hasDerivAt_auxLMatrix_segment {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {ξ_bar : X → ℝ} (hξ : ξ_bar ∈ designPolytope X n)
    (μ : X → ℝ) :
    HasDerivAt (fun α : ℝ ↦ auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ))
      (dirDerivInfoMatrix C F κ n ξ_bar μ) 0 :=
  hasDerivAt_auxLMatrix_segment_of_isUnit hC.isHermitian F κ n
    (isUnit_auxZMatrix_of_posDef hC hκ hn (mem_designPolytope_iff.mp hξ).2) μ

/-- Segment derivative of `L(ξ)` on `Ξ` when `0 < κ < minEigenvalue C hC` and `1 ≤ n`. -/
theorem hasDerivAt_auxLMatrix_segment_of_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (μ : X → ℝ) :
    HasDerivAt (fun α : ℝ ↦ auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ))
      (dirDerivInfoMatrix C F κ n ξ_bar μ) 0 :=
  hasDerivAt_auxLMatrix_segment (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ) F hκ₀ hn hξ μ

/-- **Right-hand directional derivative of `M(ξ)` across `Ξ`**: for `C.PosDef`, `0 < κ`, `1 ≤ n`,
and `ξ_bar, μ ∈ designPolytope X n`, `α⁻¹ • (M((1 - α) • ξ_bar + α • μ) - M(ξ_bar))` converges as
`α → 0⁺` to `dirDerivInfoMatrix C F κ n ξ_bar μ`. -/
theorem tendsto_infoMatrix_slope_nhdsGT {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {ξ_bar μ : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hμ : μ ∈ designPolytope X n) :
    Tendsto (fun α : ℝ ↦
      α⁻¹ • (infoMatrix C F κ n ((1 - α) • ξ_bar + α • μ) - infoMatrix C F κ n ξ_bar))
      (𝓝[>] 0) (𝓝 (dirDerivInfoMatrix C F κ n ξ_bar μ)) := by
  cases nonempty_fintype P
  refine (hasDerivAt_auxLMatrix_segment hC F hκ hn hξ μ).tendsto_slope_zero_right.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  have hcomb : (1 - α) • ξ_bar + α • μ ∈ designPolytope X n :=
    convex_designPolytope X n hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  simp only [zero_add, sub_zero, one_smul, zero_smul, add_zero]
  rw [auxLMatrix_eq_infoMatrix_of_posDef hC F hκ hn (mem_designPolytope_iff.mp hcomb).2,
    auxLMatrix_eq_infoMatrix_of_posDef hC F hκ hn (mem_designPolytope_iff.mp hξ).2]

/-- Right-hand directional derivative of `M(ξ)` on `Ξ` when `0 < κ < minEigenvalue C hC` and
`1 ≤ n`. -/
theorem tendsto_infoMatrix_slope_nhdsGT_of_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {ξ_bar μ : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hμ : μ ∈ designPolytope X n) :
    Tendsto (fun α : ℝ ↦
      α⁻¹ • (infoMatrix C F κ n ((1 - α) • ξ_bar + α • μ) - infoMatrix C F κ n ξ_bar))
      (𝓝[>] 0) (𝓝 (dirDerivInfoMatrix C F κ n ξ_bar μ)) :=
  tendsto_infoMatrix_slope_nhdsGT (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ) F hκ₀ hn hξ hμ

/-- **Two-sided segment derivative of `M(ξ)` on `Ξ_+`**: when `C.PosDef`, `0 < κ`, `1 ≤ n`, and
`ξ_bar ∈ posDesignSet X n`, for every direction `μ : X → ℝ` the map
`α ↦ infoMatrix C F κ n ((1 - α) • ξ_bar + α • μ)` has two-sided derivative
`dirDerivInfoMatrix C F κ n ξ_bar μ` at `0`. -/
theorem hasDerivAt_infoMatrix_segment_of_mem_posDesignSet {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ posDesignSet X n) (μ : X → ℝ) :
    HasDerivAt (fun α : ℝ ↦ infoMatrix C F κ n ((1 - α) • ξ_bar + α • μ))
      (dirDerivInfoMatrix C F κ n ξ_bar μ) 0 := by
  cases nonempty_fintype P
  obtain ⟨hξ_mem, hξ_pos⟩ := mem_posDesignSet_iff.mp hξ
  let seg : ℝ → X → ℝ := fun α ↦ (1 - α) • ξ_bar + α • μ
  have hseg0 : seg 0 = ξ_bar := by simp [seg]
  have hseg_cont : ∀ x : X, Continuous (fun α : ℝ ↦ seg α x) := fun x ↦ by
    simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hev_ne : ∀ᶠ α : ℝ in 𝓝 0, ∀ x : X, seg α x ≠ 0 :=
    eventually_all.mpr fun x ↦
      (hseg_cont x).continuousAt.eventually_ne (by rw [hseg0]; exact (hξ_pos x).ne')
  have hH_mat_cont : ContinuousAt (fun α : ℝ ↦ auxHMatrix C κ n (seg α)) 0 := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [auxHMatrix_apply_same]
      exact continuousAt_const.add (continuousAt_const.mul
        ((hseg_cont i).continuousAt.inv₀ (by rw [hseg0]; exact (hξ_pos i).ne')))
    · simp only [auxHMatrix_apply_of_ne C κ n _ hij]; exact continuousAt_const
  have hH_cont : ContinuousAt (fun α : ℝ ↦ (auxHMatrix C κ n (seg α)).det) 0 :=
    (continuous_id.matrix_det).continuousAt.comp hH_mat_cont
  have hH0_unit : IsUnit (auxHMatrix C κ n ξ_bar) := by
    rw [auxHMatrix_eq_add_virtualNoiseDiag C κ n (fun x ↦ (hξ_pos x).ne')]
    exact (posDef_add_virtualNoiseDiag hC hκ.le hξ).isUnit
  have hH0_det : (auxHMatrix C κ n (seg 0)).det ≠ 0 := by
    rw [hseg0]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hH0_unit)
  have hev_H : ∀ᶠ α : ℝ in 𝓝 0, IsUnit (auxHMatrix C κ n (seg α)) := by
    filter_upwards [hH_cont.eventually_ne hH0_det] with α hα
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hα)
  refine (hasDerivAt_auxLMatrix_segment hC F hκ hn hξ_mem μ).congr_of_eventuallyEq ?_
  filter_upwards [hev_ne, hev_H] with α hne hH
  exact (auxLMatrix_eq_infoMatrix_of_forall_ne_zero_of_isUnit_auxHMatrix C F κ n hne hH).symm

/-- Two-sided segment derivative of `M(ξ)` on `Ξ_+` when `0 < κ < minEigenvalue C hC` and
`1 ≤ n`. -/
theorem hasDerivAt_infoMatrix_segment_of_mem_posDesignSet_of_lt_minEigenvalue [Nonempty X]
    {C : Matrix X X ℝ} (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ posDesignSet X n) (μ : X → ℝ) :
    HasDerivAt (fun α : ℝ ↦ infoMatrix C F κ n ((1 - α) • ξ_bar + α • μ))
      (dirDerivInfoMatrix C F κ n ξ_bar μ) 0 :=
  hasDerivAt_infoMatrix_segment_of_mem_posDesignSet
    (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ) F hκ₀ hn hξ μ

end DirDerivInfoMatrixCalculus

/-! ### 3. Equivalence Theorem, Top-`n` Sensitivity Reduction, and Exact-Design Upper Bound -/

section EquivalenceHelpers

private lemma posDef_of_posSemidef_of_isUnit {P : Type*} [Fintype P] [DecidableEq P]
    {M : Matrix P P ℝ} (hM : M.PosSemidef) (hunit : IsUnit M) : M.PosDef := by
  have hdet_ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
  rw [hM.isHermitian.det_eq_prod_eigenvalues] at hdet_ne
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet_ne
  have heig_ne : ∀ i : P, hM.isHermitian.eigenvalues i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  exact hM.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i ↦
    lt_of_le_of_ne (hM.eigenvalues_nonneg i) (heig_ne i).symm

private lemma sum_exactDesignMeasure_mul {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ)
    (T : Finset X) (w : X → ℝ) :
    ∑ x : X, exactDesignMeasure n T x * w x = (n : ℝ)⁻¹ * ∑ x ∈ T, w x := by
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ T)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [exactDesignMeasure_of_mem n hx]
  · intro x _ hx
    rw [exactDesignMeasure_of_notMem n hx, zero_mul]

private lemma forall_mem_designPolytope_sum_le_iff_finset {X : Type*} [Fintype X]
    {n : ℕ} (hn : 1 ≤ n) (w : X → ℝ) (c : ℝ) :
    (∀ μ ∈ designPolytope X n, ∑ x : X, μ x * w x ≤ c) ↔
      (∀ T : Finset X, T.card = n → (n : ℝ)⁻¹ * ∑ x ∈ T, w x ≤ c) := by
  classical
  refine ⟨fun h T hT ↦ ?_, fun h μ hμ ↦ ?_⟩
  · rw [← sum_exactDesignMeasure_mul]
    exact h _ ((exactDesignMeasure_mem_designPolytope_iff hn T).mpr hT)
  · let K : Set (X → ℝ) := {ν | ∑ x : X, ν x * w x ≤ c}
    have hK : Convex ℝ K := by
      intro ν₁ h₁ ν₂ h₂ a b ha hb hab
      change ∑ x : X, (a * ν₁ x + b * ν₂ x) * w x ≤ c
      have hlin : ∑ x : X, (a * ν₁ x + b * ν₂ x) * w x =
          a * (∑ x : X, ν₁ x * w x) + b * (∑ x : X, ν₂ x * w x) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      calc a * (∑ x : X, ν₁ x * w x) + b * (∑ x : X, ν₂ x * w x)
          ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
              (mul_le_mul_of_nonneg_left h₂ hb)
        _ = c := by rw [← add_mul, hab, one_mul]
    have hmem : ∀ T : Finset X, T.card = n → exactDesignMeasure n T ∈ K := fun T hT ↦ by
      change ∑ x : X, exactDesignMeasure n T x * w x ≤ c
      rw [sum_exactDesignMeasure_mul]
      exact h T hT
    exact designPolytope_subset_of_convex_of_exactDesignMeasure_mem hn hK hmem hμ

private lemma forall_finset_card_sum_le_iff_injective {X : Type*} (n : ℕ) (w : X → ℝ) (c : ℝ) :
    (∀ T : Finset X, T.card = n → (n : ℝ)⁻¹ * ∑ x ∈ T, w x ≤ c) ↔
      (∀ z : Fin n → X, Function.Injective z → (n : ℝ)⁻¹ * ∑ i : Fin n, w (z i) ≤ c) := by
  classical
  refine ⟨fun h z hz ↦ ?_, fun h T hT ↦ ?_⟩
  · let T : Finset X := Finset.univ.image z
    have hcard : T.card = n := by
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_image fun _ _ _ _ hzv ↦ hz hzv]
    exact h T hcard
  · let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
    let z : Fin n → X := fun i ↦ (e i).1
    have hsum : ∑ i : Fin n, w (z i) = ∑ x ∈ T, w x :=
      (e.sum_comp fun x : T ↦ w x.1).trans (Finset.sum_coe_sort T w)
    rw [← hsum]
    exact h z (Subtype.val_injective.comp e.injective)

private lemma sum_injective_le_top_sum_of_antitone {n N : ℕ} (hcard : n ≤ N) {f : Fin N → ℝ}
    (hf : Antitone f) {k : Fin n → Fin N} (hk : Function.Injective k) :
    ∑ i : Fin n, f (k i) ≤ ∑ i : Fin n, f (Fin.castLE hcard i) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort k
  have hk_strict : StrictMono (k ∘ σ) :=
    (Tuple.monotone_sort k).strictMono_of_injective (hk.comp σ.injective)
  have hge_nat : ∀ (m : ℕ) (hm : m < n), m ≤ (k (σ ⟨m, hm⟩)).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hlt : (k (σ ⟨m, hm'⟩)).val < (k (σ ⟨m + 1, hm⟩)).val :=
        Fin.lt_def.mp (hk_strict (by simp [Fin.lt_def]))
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hm') hlt)
  rw [← Equiv.sum_comp σ fun i ↦ f (k i)]
  refine Finset.sum_le_sum fun i _ ↦ hf ?_
  rw [Fin.le_def, Fin.val_castLE]
  exact hge_nat i.val i.isLt

end EquivalenceHelpers

section EquivalenceTheorem

variable {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

/-- Regressor-weighted criterion gradient matrix
`G(ξ) = F * matrixGrad Φ (infoMatrix C F κ n ξ) * Fᵀ` on `X × X`. -/
def equivGMatrix (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ : X → ℝ) : Matrix X X ℝ :=
  F * matrixGrad Φ (infoMatrix C F κ n ξ) * Fᵀ

theorem equivGMatrix_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ)
    (n : ℕ) (ξ : X → ℝ) :
    equivGMatrix Φ C F κ n ξ = F * matrixGrad Φ (infoMatrix C F κ n ξ) * Fᵀ := by rfl

/-- Pointwise virtual-noise directional sensitivity kernel
`h(x, ξ) = (T(ξ) * G(ξ) * T(ξ)ᵀ) x x` at design candidate `x : X` and measure `ξ : X → ℝ`. -/
def equivSensitivity (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ : X → ℝ) (x : X) : ℝ :=
  (auxTMatrix C κ n ξ * equivGMatrix Φ C F κ n ξ * (auxTMatrix C κ n ξ)ᵀ) x x

theorem equivSensitivity_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ)
    (n : ℕ) (ξ : X → ℝ) (x : X) :
    equivSensitivity Φ C F κ n ξ x =
      (auxTMatrix C κ n ξ * equivGMatrix Φ C F κ n ξ * (auxTMatrix C κ n ξ)ᵀ) x x := by rfl

/-- Double-sum expansion of `equivSensitivity` matching `{T(ξ)}_{x,.} G(ξ) {T(ξ)ᵀ}_{.,x}`. -/
theorem equivSensitivity_eq_sum (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (ξ : X → ℝ) (x : X) :
    equivSensitivity Φ C F κ n ξ x =
      ∑ y : X, ∑ z : X,
        auxTMatrix C κ n ξ x y * equivGMatrix Φ C F κ n ξ y z * auxTMatrix C κ n ξ x z := by
  rw [equivSensitivity_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Trace pairing between `matrixGrad Φ (M(ξ_bar))` and `dirDerivInfoMatrix C F κ n ξ_bar μ`:
`tr(∇Φ(M(ξ_bar)) * dirDerivInfoMatrix) = (κ / n) * ∑ x, (μ x - ξ_bar x) * h(x, ξ_bar)`. -/
theorem trace_mul_dirDerivInfoMatrix (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (ξ_bar μ : X → ℝ) :
    (matrixGrad Φ (infoMatrix C F κ n ξ_bar) * dirDerivInfoMatrix C F κ n ξ_bar μ).trace =
      (κ / (n : ℝ)) * ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x := by
  let gradM := matrixGrad Φ (infoMatrix C F κ n ξ_bar)
  let T := auxTMatrix C κ n ξ_bar
  let Δ := Matrix.diagonal (μ - ξ_bar)
  have hmul : gradM * (Fᵀ * Tᵀ * Δ * T * F) = (gradM * Fᵀ * Tᵀ) * (Δ * T * F) := by
    simp only [Matrix.mul_assoc]
  have hcyc : ((gradM * Fᵀ * Tᵀ) * (Δ * T * F)).trace =
      (Δ * (T * equivGMatrix Φ C F κ n ξ_bar * Tᵀ)).trace := by
    rw [Matrix.trace_mul_comm (gradM * Fᵀ * Tᵀ) (Δ * T * F), equivGMatrix_def]
    simp only [gradM, Matrix.mul_assoc]
  rw [dirDerivInfoMatrix_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hmul, hcyc]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Δ, Matrix.diagonal_mul, Pi.sub_apply,
    equivSensitivity_def, T]

/-- Segment derivative of `α ↦ Φ (auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ))` at `0` when
`C.PosDef`, `0 < κ`, `1 ≤ n`, `ξ_bar ∈ designPolytope X n`, and `Φ` is differentiable at
`infoMatrix C F κ n ξ_bar`. -/
theorem hasDerivAt_comp_auxLMatrix_segment {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ} {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (μ : X → ℝ)
    (hΦ : DifferentiableAt ℝ Φ (infoMatrix C F κ n ξ_bar)) :
    HasDerivAt (fun α : ℝ ↦ Φ (auxLMatrix C F κ n ((1 - α) • ξ_bar + α • μ)))
      ((κ / (n : ℝ)) * ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x) 0 := by
  have hL0 : auxLMatrix C F κ n ((1 - (0 : ℝ)) • ξ_bar + (0 : ℝ) • μ) = infoMatrix C F κ n ξ_bar :=
    by simpa using auxLMatrix_eq_infoMatrix_of_posDef hC F hκ hn (mem_designPolytope_iff.mp hξ).2
  have hcomp := (hasFDerivAt_trace_matrixGrad_mul hΦ).comp_hasDerivAt_of_eq 0
    (hasDerivAt_auxLMatrix_segment hC F hκ hn hξ μ) hL0.symm
  exact hcomp.congr_deriv (trace_mul_dirDerivInfoMatrix Φ C F κ n ξ_bar μ)

/-- **Right-hand directional derivative of `ξ ↦ Φ(M(ξ))` on `Ξ`**: when `C.PosDef`, `0 < κ`,
`1 ≤ n`, `ξ_bar, μ ∈ designPolytope X n`, and `Φ` is differentiable at `infoMatrix C F κ n ξ_bar`,
`concaveSlope (Φ ∘ M) ξ_bar μ` converges as `α → 0⁺` to
`(κ / n) * ∑ x, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x`. -/
theorem tendsto_comp_infoMatrix_slope_nhdsGT {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ} {ξ_bar μ : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hμ : μ ∈ designPolytope X n)
    (hΦ : DifferentiableAt ℝ Φ (infoMatrix C F κ n ξ_bar)) :
    Tendsto (concaveSlope (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) ξ_bar μ) (𝓝[>] 0)
      (𝓝 ((κ / (n : ℝ)) * ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x)) := by
  have hd := (hasDerivAt_comp_auxLMatrix_segment hC F hκ hn hξ μ hΦ).tendsto_slope_zero_right
  refine hd.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  have hcomb : (1 - α) • ξ_bar + α • μ ∈ designPolytope X n :=
    convex_designPolytope X n hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  simp only [concaveSlope_def, zero_add, sub_zero, one_smul, zero_smul, add_zero, smul_eq_mul,
    div_eq_inv_mul]
  rw [auxLMatrix_eq_infoMatrix_of_posDef hC F hκ hn (mem_designPolytope_iff.mp hcomb).2,
    auxLMatrix_eq_infoMatrix_of_posDef hC F hκ hn (mem_designPolytope_iff.mp hξ).2]

/-- Extended-real directional derivative identity `π(ξ_bar, μ) = (κ / n) * ∑ x, (μ x - ξ_bar x) h`
for `ξ ↦ Φ(M(ξ))` when `0 < κ < minEigenvalue C hC`, `1 ≤ n`, and `Φ` is concave and nonnegative on
`{M | M.PosSemidef}` and differentiable at `infoMatrix C F κ n ξ_bar`. -/
theorem rightDirDerivEReal_comp_infoMatrix [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n)
    {Φ : Matrix P P ℝ → ℝ} (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M) {ξ_bar μ : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hμ : μ ∈ designPolytope X n)
    (hΦ_diff : DifferentiableAt ℝ Φ (infoMatrix C F κ n ξ_bar)) :
    rightDirDerivEReal (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) ξ_bar μ =
      (((κ / (n : ℝ)) * ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x : ℝ) :
        EReal) :=
  rightDirDerivEReal_eq_coe_of_tendsto
    (concaveOn_comp_infoMatrix_of_nonneg hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg) hξ hμ
    (tendsto_comp_infoMatrix_slope_nhdsGT (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ)
      F hκ₀ hn hξ hμ hΦ_diff)

/-- **Polytope-wide Equivalence Characterization**: under `0 < κ < minEigenvalue C hC`, `1 ≤ n`,
concavity and nonnegativity of `Φ` on `{M | M.PosSemidef}`, differentiability of `Φ` on
`{M | M.PosDef}`, `ξ_bar ∈ designPolytope X n`, and `IsUnit (infoMatrix C F κ n ξ_bar)`, `ξ_bar`
maximizes `Φ ∘ infoMatrix` on `designPolytope X n` if and only if
`∑ x, μ x * h(x, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar)` for every `μ ∈ designPolytope X n`. -/
theorem isMaxOn_comp_infoMatrix_iff_forall_mem_designPolytope [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M)
    {ξ_bar : X → ℝ} (hξ : ξ_bar ∈ designPolytope X n)
    (hM : IsUnit (infoMatrix C F κ n ξ_bar)) :
    IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar ↔
      ∀ μ ∈ designPolytope X n,
        ∑ x : X, μ x * equivSensitivity Φ C F κ n ξ_bar x ≤
          ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hM_pd : (infoMatrix C F κ n ξ_bar).PosDef :=
    posDef_of_posSemidef_of_isUnit (posSemidef_infoMatrix hC_pd F hκ₀.le hξ) hM
  have hc_pos : 0 < κ / (n : ℝ) := div_pos hκ₀ (Nat.cast_pos.mpr hn)
  rw [isMaxOn_iff_dirDeriv_nonpos
    (concaveOn_comp_infoMatrix_of_nonneg hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg) hξ
    (fun μ hμ ↦ tendsto_comp_infoMatrix_slope_nhdsGT hC_pd F hκ₀ hn hξ hμ (hΦ_diff hM_pd))]
  refine forall₂_congr fun μ _ ↦ ?_
  have hsub : ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x =
      (∑ x : X, μ x * equivSensitivity Φ C F κ n ξ_bar x) -
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [mul_nonpos_iff, hsub]
  exact ⟨fun h ↦ sub_nonpos.mp (h.resolve_right (not_and_of_not_left _ hc_pos.not_ge)).2,
    fun h ↦ Or.inl ⟨hc_pos.le, sub_nonpos.mpr h⟩⟩

/-- **Equivalence Theorem (`n`-point subset form)**: under `0 < κ < minEigenvalue C hC`, `1 ≤ n`,
concavity and nonnegativity of `Φ` on `{M | M.PosSemidef}`, differentiability of `Φ` on
`{M | M.PosDef}`, `ξ_bar ∈ designPolytope X n`, and `IsUnit (infoMatrix C F κ n ξ_bar)`, `ξ_bar`
maximizes `Φ ∘ infoMatrix` on `designPolytope X n` if and only if for every `n`-element subset
`T : Finset X` (`T.card = n`), `(n : ℝ)⁻¹ * ∑ x ∈ T, h(x, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar)`. -/
theorem isMaxOn_comp_infoMatrix_iff_forall_finset_card [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar)) :
    IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar ↔
      ∀ T : Finset X, T.card = n →
        (n : ℝ)⁻¹ * ∑ x ∈ T, equivSensitivity Φ C F κ n ξ_bar x ≤
          ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by
  rw [isMaxOn_comp_infoMatrix_iff_forall_mem_designPolytope hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
    hΦ_diff hξ hM, forall_mem_designPolytope_sum_le_iff_finset hn]

/-- **Equivalence Theorem (injective `n`-tuple form)**: under `0 < κ < minEigenvalue C hC`,
`1 ≤ n`, concavity and nonnegativity of `Φ` on `{M | M.PosSemidef}`, differentiability of `Φ` on
`{M | M.PosDef}`, `ξ_bar ∈ designPolytope X n`, and `IsUnit (infoMatrix C F κ n ξ_bar)`, `ξ_bar`
maximizes `Φ ∘ infoMatrix` on `designPolytope X n` if and only if for every injective `n`-tuple
`z : Fin n → X`, `(n : ℝ)⁻¹ * ∑ i, h(z i, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar)`. -/
theorem isMaxOn_comp_infoMatrix_iff_forall_injective [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar)) :
    IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar ↔
      ∀ z : Fin n → X, Function.Injective z →
        (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
          ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by
  rw [isMaxOn_comp_infoMatrix_iff_forall_finset_card hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg hΦ_diff hξ
    hM, forall_finset_card_sum_le_iff_injective]

/-- Automatic nonsingularity at maximizers: if `Φ` vanishes on singular positive-semidefinite
matrices and is strictly positive at some design in `designPolytope X n`, then any maximizer
`ξ_bar ∈ designPolytope X n` has nonsingular `infoMatrix C F κ n ξ_bar`. -/
theorem isUnit_infoMatrix_of_isMaxOn {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {Φ : Matrix P P ℝ → ℝ}
    (hΦ_sing : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → ¬ IsUnit M → Φ M = 0)
    (hpos : ∃ ξ₀ ∈ designPolytope X n, 0 < Φ (infoMatrix C F κ n ξ₀)) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n)
    (hmax : IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar) :
    IsUnit (infoMatrix C F κ n ξ_bar) := by
  by_contra hnot
  obtain ⟨ξ₀, hξ₀, hΦ₀⟩ := hpos
  have hzero : Φ (infoMatrix C F κ n ξ_bar) = 0 := hΦ_sing (posSemidef_infoMatrix hC F hκ hξ) hnot
  have hle : Φ (infoMatrix C F κ n ξ₀) ≤ Φ (infoMatrix C F κ n ξ_bar) := hmax hξ₀
  linarith

/-- Equivalence theorem incorporating the singular-matrix vanishing hypothesis: when `Φ` vanishes on
singular positive-semidefinite matrices and `∃ ξ₀ ∈ designPolytope X n, 0 < Φ(M(ξ₀))`, a design
`ξ_bar ∈ designPolytope X n` maximizes `Φ ∘ infoMatrix` if and only if `M(ξ_bar)` is nonsingular and
the injective `n`-tuple sensitivity inequality holds. -/
theorem isMaxOn_comp_infoMatrix_iff_isUnit_and_forall_injective [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_sing : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → ¬ IsUnit M → Φ M = 0)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M)
    (hpos : ∃ ξ₀ ∈ designPolytope X n, 0 < Φ (infoMatrix C F κ n ξ₀))
    {ξ_bar : X → ℝ} (hξ : ξ_bar ∈ designPolytope X n) :
    IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar ↔
      IsUnit (infoMatrix C F κ n ξ_bar) ∧
        ∀ z : Fin n → X, Function.Injective z →
          (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
            ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by
  refine ⟨fun hmax ↦ ?_, fun ⟨hM, hinj⟩ ↦ ?_⟩
  · have hM := isUnit_infoMatrix_of_isMaxOn (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ)
      hκ₀.le hΦ_sing hpos hξ hmax
    exact ⟨hM, (isMaxOn_comp_infoMatrix_iff_forall_injective hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
      hΦ_diff hξ hM).mp hmax⟩
  · exact (isMaxOn_comp_infoMatrix_iff_forall_injective hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
      hΦ_diff hξ hM).mpr hinj

/-- **Pointwise quantitative `(κ / n) * δ` suboptimality bound**: if every injective `n`-tuple `z`
satisfies `(n : ℝ)⁻¹ * ∑ i, h(z i, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar) + δ`, then
`Φ(M(ξ)) - (κ / n) * δ ≤ Φ(M(ξ_bar))` for all `ξ ∈ designPolytope X n`. -/
theorem comp_infoMatrix_sub_smul_le_of_forall_injective [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar)) {δ : ℝ}
    (hδ : ∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x + δ) :
    ∀ ξ ∈ designPolytope X n,
      Φ (infoMatrix C F κ n ξ) - (κ / (n : ℝ)) * δ ≤ Φ (infoMatrix C F κ n ξ_bar) := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  have hM_pd : (infoMatrix C F κ n ξ_bar).PosDef :=
    posDef_of_posSemidef_of_isUnit (posSemidef_infoMatrix hC_pd F hκ₀.le hξ) hM
  have hc_pos : 0 < κ / (n : ℝ) := div_pos hκ₀ (Nat.cast_pos.mpr hn)
  have hpoly := (forall_mem_designPolytope_sum_le_iff_finset hn _ _).mpr
    ((forall_finset_card_sum_le_iff_injective n _ _).mpr hδ)
  refine sub_le_of_dirDeriv_le
    (concaveOn_comp_infoMatrix_of_nonneg hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg) hξ
    (fun μ hμ ↦ tendsto_comp_infoMatrix_slope_nhdsGT hC_pd F hκ₀ hn hξ hμ (hΦ_diff hM_pd)) ?_
  intro μ hμ
  have hdiff : ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x ≤ δ := by
    have hsub : ∑ x : X, (μ x - ξ_bar x) * equivSensitivity Φ C F κ n ξ_bar x =
        (∑ x : X, μ x * equivSensitivity Φ C F κ n ξ_bar x) -
          ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    linarith [hpoly μ hμ]
  exact mul_le_mul_of_nonneg_left hdiff hc_pos.le

/-- Upper-boundedness of `(Φ ∘ infoMatrix) '' designPolytope X n` deduced directly from the
injective `n`-tuple `δ`-sensitivity bound (without requiring continuity of `Φ`). -/
theorem bddAbove_comp_infoMatrix_of_forall_injective [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar)) {δ : ℝ}
    (hδ : ∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x + δ) :
    BddAbove ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n) :=
  ⟨Φ (infoMatrix C F κ n ξ_bar) + (κ / (n : ℝ)) * δ, by
    rintro _ ⟨ξ, hξ_mem, rfl⟩
    linarith [comp_infoMatrix_sub_smul_le_of_forall_injective hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
      hΦ_diff hξ hM hδ ξ hξ_mem]⟩

/-- **Sharp supremum `(κ / n) * δ` suboptimality bound**: if every injective `n`-tuple `z`
satisfies `(n : ℝ)⁻¹ * ∑ i, h(z i, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar) + δ`, then
`sSup ((Φ ∘ infoMatrix) '' designPolytope X n) - (κ / n) * δ ≤ Φ(M(ξ_bar))`. -/
theorem sSup_comp_infoMatrix_sub_smul_le_of_forall_injective [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar)) {δ : ℝ}
    (hδ : ∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x + δ) :
    sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n) - (κ / (n : ℝ)) * δ ≤
      Φ (infoMatrix C F κ n ξ_bar) := by
  have hsup : sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n) ≤
      Φ (infoMatrix C F κ n ξ_bar) + (κ / (n : ℝ)) * δ :=
    csSup_le ⟨Φ (infoMatrix C F κ n ξ_bar), mem_image_of_mem _ hξ⟩ (by
      rintro _ ⟨ξ, hξ_mem, rfl⟩
      linarith [comp_infoMatrix_sub_smul_le_of_forall_injective hC F hκ₀ hκ hn hΦ_conc hΦ_nonneg
        hΦ_diff hξ hM hδ ξ hξ_mem])
  linarith

/-- Unscaled `- δ` suboptimality bound valid whenever `0 ≤ δ` and `κ ≤ n`. -/
theorem sSup_comp_infoMatrix_sub_le_of_le_natCast [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) (hκn : κ ≤ (n : ℝ)) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    (hΦ_diff : ∀ ⦃M : Matrix P P ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) {ξ_bar : X → ℝ}
    (hξ : ξ_bar ∈ designPolytope X n) (hM : IsUnit (infoMatrix C F κ n ξ_bar))
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x + δ) :
    sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n) - δ ≤
      Φ (infoMatrix C F κ n ξ_bar) := by
  have hsmul := sSup_comp_infoMatrix_sub_smul_le_of_forall_injective hC F hκ₀ hκ hn hΦ_conc
    hΦ_nonneg hΦ_diff hξ hM hδ
  have hmul : (κ / (n : ℝ)) * δ ≤ δ := by
    simpa using mul_le_mul_of_nonneg_right ((div_le_one (Nat.cast_pos.mpr hn)).mpr hκn) hδ₀
  linarith

/-- Sample-size-scaled mean sensitivity `d(ξ_bar) = n * ∑ x, ξ_bar x * h(x, ξ_bar)`. -/
def scaledMeanSensitivity (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ)
    (n : ℕ) (ξ_bar : X → ℝ) : ℝ :=
  (n : ℝ) * ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x

theorem scaledMeanSensitivity_def (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ) (F : Matrix X P ℝ)
    (κ : ℝ) (n : ℕ) (ξ_bar : X → ℝ) :
    scaledMeanSensitivity Φ C F κ n ξ_bar =
      (n : ℝ) * ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x := by rfl

/-- Existence of a nonincreasing (`Antitone`) enumeration `e : Fin (Fintype.card X) ≃ X` of the
finite design grid ordering `equivSensitivity Φ C F κ n ξ_bar` from largest to smallest. -/
theorem exists_antitone_equiv_equivSensitivity (Φ : Matrix P P ℝ → ℝ) (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (ξ_bar : X → ℝ) :
    ∃ e : Fin (Fintype.card X) ≃ X,
      Antitone (fun i ↦ equivSensitivity Φ C F κ n ξ_bar (e i)) := by
  let e₀ : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let g : Fin (Fintype.card X) → ℝ := fun i ↦ equivSensitivity Φ C F κ n ξ_bar (e₀ i)
  exact ⟨(Tuple.sortDesc g).trans e₀, Tuple.antitone_sortDesc g⟩

/-- **Top-`n` `δ`-suboptimality test**: for any antitone enumeration `e : Fin (Fintype.card X) ≃ X`
of `equivSensitivity Φ C F κ n ξ_bar` and `1 ≤ n ≤ Fintype.card X`, the injective `n`-tuple
`δ`-bound holds if and only if the sum of the `n` largest sensitivities is at most
`scaledMeanSensitivity Φ C F κ n ξ_bar + n * δ`. -/
theorem forall_injective_equivSensitivity_le_add_iff_top_sum_le (Φ : Matrix P P ℝ → ℝ)
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : n ≤ Fintype.card X) (ξ_bar : X → ℝ) (δ : ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Antitone (fun i ↦ equivSensitivity Φ C F κ n ξ_bar (e i))) :
    (∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x + δ) ↔
      ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (e (Fin.castLE hcard i)) ≤
        scaledMeanSensitivity Φ C F κ n ξ_bar + (n : ℝ) * δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [scaledMeanSensitivity_def]
  refine ⟨fun hinj ↦ ?_, fun htop z hz ↦ ?_⟩
  · have htop_inj : Function.Injective (fun i : Fin n ↦ e (Fin.castLE hcard i)) :=
      e.injective.comp (Fin.castLE_injective hcard)
    have hmul := mul_le_mul_of_nonneg_left (hinj _ htop_inj) hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_add] at hmul
  · have hk : Function.Injective (fun i : Fin n ↦ e.symm (z i)) := e.symm.injective.comp hz
    have hsum_le : ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (e (Fin.castLE hcard i)) := by
      simpa only [Equiv.apply_symm_apply] using sum_injective_le_top_sum_of_antitone hcard he hk
    rw [inv_mul_le_iff₀ hn_pos, mul_add]
    exact hsum_le.trans htop

/-- **Top-`n` sensitivity test**: for any antitone enumeration `e : Fin (Fintype.card X) ≃ X` of
`equivSensitivity Φ C F κ n ξ_bar` and `1 ≤ n ≤ Fintype.card X`, the injective `n`-tuple optimality
inequality holds if and only if the sum of the `n` largest sensitivities is bounded above by
`scaledMeanSensitivity Φ C F κ n ξ_bar`. -/
theorem forall_injective_equivSensitivity_le_iff_top_sum_le (Φ : Matrix P P ℝ → ℝ)
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : n ≤ Fintype.card X) (ξ_bar : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Antitone (fun i ↦ equivSensitivity Φ C F κ n ξ_bar (e i))) :
    (∀ z : Fin n → X, Function.Injective z →
      (n : ℝ)⁻¹ * ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (z i) ≤
        ∑ x : X, ξ_bar x * equivSensitivity Φ C F κ n ξ_bar x) ↔
      ∑ i : Fin n, equivSensitivity Φ C F κ n ξ_bar (e (Fin.castLE hcard i)) ≤
        scaledMeanSensitivity Φ C F κ n ξ_bar := by
  simpa using forall_injective_equivSensitivity_le_add_iff_top_sum_le Φ C F κ hn hcard ξ_bar 0 e he

end EquivalenceTheorem

section ExactDesignUpperBound

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- **Exact-Design Performance Upper Bound**: if `ξ_bar` maximizes `Φ ∘ infoMatrix C F κ n` on
`designPolytope X n` and `1 ≤ n`, then for every exact `n`-point design `T : Finset X`
(`T.card = n`), `Φ (exactInfoMatrix C F T) ≤ Φ (infoMatrix C F κ n ξ_bar)`. -/
theorem comp_exactInfoMatrix_le_of_isMaxOn {C : Matrix X X ℝ} {F : Matrix X P ℝ} {κ : ℝ}
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ} {ξ_bar : X → ℝ}
    (hmax : IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ_bar)
    {T : Finset X} (hT : T.card = n) :
    Φ (exactInfoMatrix C F T) ≤ Φ (infoMatrix C F κ n ξ_bar) := by
  rw [← infoMatrix_exactDesignMeasure hn C F κ T]
  exact hmax ((exactDesignMeasure_mem_designPolytope_iff hn T).mpr hT)

/-- Supremum form of the exact-design efficiency upper bound: for `1 ≤ n` and any exact `n`-point
design `T : Finset X` (`T.card = n`), `Φ (exactInfoMatrix C F T)` is bounded above by
`sSup ((Φ ∘ infoMatrix C F κ n) '' designPolytope X n)` whenever the image is bounded above. -/
theorem comp_exactInfoMatrix_le_sSup_designPolytope {C : Matrix X X ℝ} {F : Matrix X P ℝ} {κ : ℝ}
    {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hbdd : BddAbove ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n))
    {T : Finset X} (hT : T.card = n) :
    Φ (exactInfoMatrix C F T) ≤
      sSup ((fun ξ ↦ Φ (infoMatrix C F κ n ξ)) '' designPolytope X n) := by
  rw [← infoMatrix_exactDesignMeasure hn C F κ T]
  exact le_csSup hbdd (mem_image_of_mem _ ((exactDesignMeasure_mem_designPolytope_iff hn T).mpr hT))

end ExactDesignUpperBound

/-! ### 4. Discrepancy Counterexamples on Genuine Covariance and Design Carriers -/

section DiscrepancyCounterexamples

private lemma posDef_diagAddOnes_sub_smul {N : ℕ} {d μ : ℝ} (hμ : μ < d) :
    ((Matrix.of fun i j : Fin N ↦ if i = j then d + 1 else 1) -
      μ • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ_psd : J.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext; simp [J], fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ (J *ᵥ x) = (∑ i : Fin N, x i) ^ 2 := by
      simp only [J, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul,
        ← Finset.sum_mul, sq]
    rw [hsq]
    exact sq_nonneg _
  have hdecomp : (Matrix.of fun i j : Fin N ↦ if i = j then d + 1 else 1) -
      μ • (1 : Matrix (Fin N) (Fin N) ℝ) =
      (d - μ) • (1 : Matrix (Fin N) (Fin N) ℝ) + J := by
    ext i j
    by_cases hij : i = j
    · simp [J, hij]; ring
    · simp [J, hij]
  rw [hdecomp]
  exact (Matrix.PosDef.one.smul (sub_pos.mpr hμ)).add_posSemidef hJ_psd

private def finOneMaxCriterion (M : Matrix (Fin 1) (Fin 1) ℝ) : ℝ := max (M 0 0) 0

private lemma finOneMaxCriterion_of_posSemidef {M : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : M.PosSemidef) : finOneMaxCriterion M = M 0 0 :=
  max_eq_left (by
    simpa [dotProduct, Matrix.mulVec] using hM.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ)))

private lemma concaveOn_finOneMaxCriterion :
    ConcaveOn ℝ {M : Matrix (Fin 1) (Fin 1) ℝ | M.PosSemidef} finOneMaxCriterion := by
  refine ⟨fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb),
    fun A hA B hB a b ha hb _ ↦ ?_⟩
  rw [finOneMaxCriterion_of_posSemidef ((hA.smul ha).add (hB.smul hb)),
    finOneMaxCriterion_of_posSemidef hA, finOneMaxCriterion_of_posSemidef hB]
  simp [smul_eq_mul]

private lemma finOneMaxCriterion_nonneg (M : Matrix (Fin 1) (Fin 1) ℝ) :
    0 ≤ finOneMaxCriterion M := le_max_right _ _

private lemma finOneMaxCriterion_of_not_isUnit {M : Matrix (Fin 1) (Fin 1) ℝ} (hnot : ¬ IsUnit M) :
    finOneMaxCriterion M = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero, not_not] at hnot
  simp [finOneMaxCriterion, hnot]

private lemma hasFDerivAt_finOneMaxCriterion {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    HasFDerivAt finOneMaxCriterion
      ((⟨Matrix.traceLinearMap (Fin 1) ℝ ℝ, continuous_id.matrix_trace⟩ :
          Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 1) (Fin 1) ℝ) 1)) M := by
  have hpos : 0 < M 0 0 := by
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simpa [dotProduct, Matrix.mulVec] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne
  have htr_cont : Continuous (fun N : Matrix (Fin 1) (Fin 1) ℝ ↦ N 0 0) := by
    simpa [Matrix.trace] using
      (continuous_id : Continuous (id : Matrix (Fin 1) (Fin 1) ℝ → _)).matrix_trace
  let L := (⟨Matrix.traceLinearMap (Fin 1) ℝ ℝ, continuous_id.matrix_trace⟩ :
      Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ).comp
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 1) (Fin 1) ℝ) 1)
  refine L.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [htr_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with N hN
  change max (N 0 0) 0 = (1 * N).trace
  simp [max_eq_left (le_of_lt hN), Matrix.trace]

private lemma differentiableAt_finOneMaxCriterion :
    ∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosDef → DifferentiableAt ℝ finOneMaxCriterion M :=
  fun _ hM ↦ (hasFDerivAt_finOneMaxCriterion hM).differentiableAt

private lemma equivSensitivity_finOneMaxCriterion {X : Type*} [Fintype X] [DecidableEq X]
    {C : Matrix X X ℝ} {F : Matrix X (Fin 1) ℝ} {κ : ℝ} {n : ℕ} {ξ : X → ℝ}
    (hM : (infoMatrix C F κ n ξ).PosDef) (x : X) :
    equivSensitivity finOneMaxCriterion C F κ n ξ x =
      ((auxTMatrix C κ n ξ * F) x 0) ^ 2 := by
  have hgrad : matrixGrad finOneMaxCriterion (infoMatrix C F κ n ξ) = 1 :=
    matrixGrad_eq_of_hasFDerivAt_trace (hasFDerivAt_finOneMaxCriterion hM) fun _ ↦ rfl
  have hprod : auxTMatrix C κ n ξ * equivGMatrix finOneMaxCriterion C F κ n ξ *
      (auxTMatrix C κ n ξ)ᵀ =
      (auxTMatrix C κ n ξ * F) * (auxTMatrix C κ n ξ * F)ᵀ := by
    rw [equivGMatrix_def, hgrad, Matrix.mul_one, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [equivSensitivity_def, hprod, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, sq]

/-- **Counterexample to unrestricted `n`-tuples in the equivalence theorem**: on `X = Fin 3`,
`P = Fin 1`, and `n = 2`, there exist a correlated positive-definite covariance matrix `C`,
regressor matrix `F`, `0 < κ < minEigenvalue C hC.isHermitian`, criterion `Φ` satisfying every
equivalence-theorem hypothesis, and a `Φ`-optimal design `ξ_bar ∈ designPolytope (Fin 3) 2` with
nonsingular `M(ξ_bar)` such that `z = (2, 2)` strictly violates
`(1 / 2) ∑ i, h(z i, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar)`. -/
theorem exists_isMaxOn_not_unrestricted_tuple_equiv1 :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.PosDef) (F : Matrix (Fin 3) (Fin 1) ℝ)
      (κ : ℝ) (Φ : Matrix (Fin 1) (Fin 1) ℝ → ℝ) (ξ_bar : Fin 3 → ℝ),
      C 0 1 ≠ 0 ∧ 0 < κ ∧ κ < minEigenvalue C hC.isHermitian ∧
      ConcaveOn ℝ {M : Matrix (Fin 1) (Fin 1) ℝ | M.PosSemidef} Φ ∧
      (∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosSemidef → 0 ≤ Φ M) ∧
      (∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosSemidef → ¬ IsUnit M → Φ M = 0) ∧
      (∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) ∧
      ξ_bar ∈ designPolytope (Fin 3) 2 ∧ IsUnit (infoMatrix C F κ 2 ξ_bar) ∧
      0 < Φ (infoMatrix C F κ 2 ξ_bar) ∧
      IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ 2 ξ)) (designPolytope (Fin 3) 2) ξ_bar ∧
      ∃ z : Fin 2 → Fin 3,
        ∑ x : Fin 3, ξ_bar x * equivSensitivity Φ C F κ 2 ξ_bar x <
          (2 : ℝ)⁻¹ * ∑ i : Fin 2, equivSensitivity Φ C F κ 2 ξ_bar (z i) := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) + 1 else 1
  let F : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i.val + 1 : ℝ)
  let ξ_bar : Fin 3 → ℝ := exactDesignMeasure 2 {1, 2}
  have hC : C.PosDef := by
    simpa [C] using posDef_diagAddOnes_sub_smul (N := 3) (d := 2) (μ := 0) (by norm_num)
  have hκ_lt : (1 : ℝ) < minEigenvalue C hC.isHermitian :=
    (posDef_sub_smul_one_iff_lt_minEigenvalue hC.isHermitian).mp
      (posDef_diagAddOnes_sub_smul (N := 3) (d := 2) (μ := 1) (by norm_num))
  have hξ : ξ_bar ∈ designPolytope (Fin 3) 2 :=
    (exactDesignMeasure_mem_designPolytope_iff (by decide) {1, 2}).mpr (by decide)
  have hM_pd : (infoMatrix C F 1 2 ξ_bar).PosDef := by
    refine posDef_infoMatrix_of_injective_on_support hC (by norm_num) hξ ?_
    intro u v huv; ext p; fin_cases p
    simpa [exactDesignMatrix_apply, Matrix.mulVec, dotProduct, F] using
      congrFun huv ⟨1, by simp [ξ_bar]⟩
  have hT_eq : auxTMatrix C 1 2 ξ_bar = Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 2 else -(1 / 2))
      else if i = j then 3 / 4 else if j = 0 then 0 else -(1 / 4) := by
    rw [auxTMatrix_def]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, ξ_bar, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hh0 : equivSensitivity finOneMaxCriterion C F 1 2 ξ_bar 0 = 1 / 4 := by
    rw [equivSensitivity_finOneMaxCriterion hM_pd 0, hT_eq]
    simp [F, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hh1 : equivSensitivity finOneMaxCriterion C F 1 2 ξ_bar 1 = 9 / 16 := by
    rw [equivSensitivity_finOneMaxCriterion hM_pd 1, hT_eq]
    simp [F, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hh2 : equivSensitivity finOneMaxCriterion C F 1 2 ξ_bar 2 = 49 / 16 := by
    rw [equivSensitivity_finOneMaxCriterion hM_pd 2, hT_eq]
    simp [F, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hmax : IsMaxOn (fun ξ ↦ finOneMaxCriterion (infoMatrix C F 1 2 ξ))
      (designPolytope (Fin 3) 2) ξ_bar := by
    rw [isMaxOn_comp_infoMatrix_iff_forall_finset_card hC.isHermitian F zero_lt_one hκ_lt
      (by decide) concaveOn_finOneMaxCriterion (fun M _ ↦ finOneMaxCriterion_nonneg M)
      differentiableAt_finOneMaxCriterion hξ hM_pd.isUnit]
    intro T hT
    have hcases : T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} := by decide +revert
    rcases hcases with rfl | rfl | rfl
    · simp [ξ_bar, Fin.sum_univ_three, hh0, hh1, hh2]; norm_num
    · simp [ξ_bar, Fin.sum_univ_three, hh0, hh1, hh2]; norm_num
    · simp [ξ_bar, Fin.sum_univ_three, hh1, hh2]; norm_num
  have hΦ_pos : 0 < finOneMaxCriterion (infoMatrix C F 1 2 ξ_bar) := by
    rw [finOneMaxCriterion_of_posSemidef hM_pd.posSemidef]
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simpa [dotProduct, Matrix.mulVec] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pd).2 hne
  refine ⟨C, hC, F, 1, finOneMaxCriterion, ξ_bar, by simp [C], zero_lt_one, hκ_lt,
    concaveOn_finOneMaxCriterion, fun M _ ↦ finOneMaxCriterion_nonneg M,
    fun _ _ hnot ↦ finOneMaxCriterion_of_not_isUnit hnot, differentiableAt_finOneMaxCriterion,
    hξ, hM_pd.isUnit, hΦ_pos, hmax, ⟨fun _ ↦ 2, ?_⟩⟩
  simp [ξ_bar, Fin.sum_univ_three, hh1, hh2]; norm_num

/-- **Counterexample to the unscaled `- δ` suboptimality bound when `κ > n`**: on `X = Fin 2`,
`P = Fin 1`, and `n = 1`, there exist a correlated positive-definite covariance matrix `C`
(`minEigenvalue C = 4`), regressor matrix `F`, `κ = 3 ∈ (1, minEigenvalue C)`, criterion `Φ`
satisfying all equivalence-theorem hypotheses, design `ξ_bar ∈ designPolytope (Fin 2) 1`, and
`δ = 2 / 5 > 0` satisfying `(1 : ℕ)⁻¹ * ∑ i, h(z i, ξ_bar) ≤ ∑ x, ξ_bar x * h(x, ξ_bar) + δ` for
every `z : Fin 1 → Fin 2`, while `Φ(M(ξ_bar)) < sSup ((Φ ∘ M) '' designPolytope (Fin 2) 1) - δ`. -/
theorem exists_not_unscaled_suboptimality_bound_of_gt_natCast :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.PosDef) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (κ : ℝ) (Φ : Matrix (Fin 1) (Fin 1) ℝ → ℝ) (ξ_bar : Fin 2 → ℝ) (δ : ℝ),
      C 0 1 ≠ 0 ∧ 0 < κ ∧ κ < minEigenvalue C hC.isHermitian ∧ ((1 : ℕ) : ℝ) < κ ∧
      ConcaveOn ℝ {M : Matrix (Fin 1) (Fin 1) ℝ | M.PosSemidef} Φ ∧
      (∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosSemidef → 0 ≤ Φ M) ∧
      (∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosSemidef → ¬ IsUnit M → Φ M = 0) ∧
      (∀ ⦃M : Matrix (Fin 1) (Fin 1) ℝ⦄, M.PosDef → DifferentiableAt ℝ Φ M) ∧
      ξ_bar ∈ designPolytope (Fin 2) 1 ∧ IsUnit (infoMatrix C F κ 1 ξ_bar) ∧
      0 < Φ (infoMatrix C F κ 1 ξ_bar) ∧ 0 < δ ∧
      (∀ z : Fin 1 → Fin 2,
        ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, equivSensitivity Φ C F κ 1 ξ_bar (z i) ≤
          ∑ x : Fin 2, ξ_bar x * equivSensitivity Φ C F κ 1 ξ_bar x + δ) ∧
      BddAbove ((fun ξ ↦ Φ (infoMatrix C F κ 1 ξ)) '' designPolytope (Fin 2) 1) ∧
      Φ (infoMatrix C F κ 1 ξ_bar) <
        sSup ((fun ξ ↦ Φ (infoMatrix C F κ 1 ξ)) '' designPolytope (Fin 2) 1) - δ := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (4 : ℝ) + 1 else 1
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (i.val + 1 : ℝ)
  let ξ_bar : Fin 2 → ℝ := exactDesignMeasure 1 {0}
  have hC : C.PosDef := by
    simpa [C] using posDef_diagAddOnes_sub_smul (N := 2) (d := 4) (μ := 0) (by norm_num)
  have hκ_lt : (3 : ℝ) < minEigenvalue C hC.isHermitian :=
    (posDef_sub_smul_one_iff_lt_minEigenvalue hC.isHermitian).mp
      (posDef_diagAddOnes_sub_smul (N := 2) (d := 4) (μ := 3) (by norm_num))
  have hξ : ξ_bar ∈ designPolytope (Fin 2) 1 :=
    (exactDesignMeasure_mem_designPolytope_iff le_rfl {0}).mpr (Finset.card_singleton 0)
  have hcov_singleton : ∀ a : Fin 2, (exactCovMatrix C {a})⁻¹ = Matrix.of (fun _ _ ↦ (1 / 5 : ℝ)) :=
    fun a ↦ Matrix.inv_eq_right_inv (by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hi with rfl; rcases Finset.mem_singleton.mp hj with rfl
      simp [C, Matrix.mul_apply]; norm_num)
  have hM0_val : infoMatrix C F 3 1 ξ_bar 0 0 = 1 / 5 := by
    rw [infoMatrix_exactDesignMeasure le_rfl C F 3 {0}, exactInfoMatrix_def, hcov_singleton 0]
    simp [F, Matrix.mul_apply]
  have hM1_val : exactInfoMatrix C F ({1} : Finset (Fin 2)) 0 0 = 4 / 5 := by
    rw [exactInfoMatrix_def, hcov_singleton 1]; simp [F, Matrix.mul_apply]; norm_num
  have hM_pd : (infoMatrix C F 3 1 ξ_bar).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_infoMatrix hC.isHermitian F 3 1 ξ_bar, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, hM0_val]
    nlinarith [sq_pos_of_ne_zero hx0]
  have hT_eq : auxTMatrix C 3 1 ξ_bar = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 / 5 else 0) else (if j = 0 then -(1 / 15) else 1 / 3) := by
    rw [auxTMatrix_def]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, ξ_bar, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hh0 : equivSensitivity finOneMaxCriterion C F 3 1 ξ_bar 0 = 1 / 25 := by
    rw [equivSensitivity_finOneMaxCriterion hM_pd 0, hT_eq]; simp [F, Matrix.mul_apply]; norm_num
  have hh1 : equivSensitivity finOneMaxCriterion C F 3 1 ξ_bar 1 = 9 / 25 := by
    rw [equivSensitivity_finOneMaxCriterion hM_pd 1, hT_eq]; simp [F, Matrix.mul_apply]; norm_num
  have hδ_all : ∀ z : Fin 1 → Fin 2,
      ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, equivSensitivity finOneMaxCriterion C F 3 1 ξ_bar (z i) ≤
        ∑ x : Fin 2, ξ_bar x * equivSensitivity finOneMaxCriterion C F 3 1 ξ_bar x + 2 / 5 := by
    intro z
    have hz : z 0 = 0 ∨ z 0 = 1 := by generalize z 0 = w; fin_cases w <;> simp
    rcases hz with h0 | h1
    · simp [h0, ξ_bar, hh0]; norm_num
    · simp [h1, ξ_bar, hh0, hh1]; norm_num
  have hbdd := bddAbove_comp_infoMatrix_of_forall_injective hC.isHermitian F (by norm_num) hκ_lt
    le_rfl concaveOn_finOneMaxCriterion (fun M _ ↦ finOneMaxCriterion_nonneg M)
    differentiableAt_finOneMaxCriterion hξ hM_pd.isUnit (fun z _ ↦ hδ_all z)
  have hsup_ge : 4 / 5 ≤
      sSup ((fun ξ ↦ finOneMaxCriterion (infoMatrix C F 3 1 ξ)) '' designPolytope (Fin 2) 1) := by
    have hle := comp_exactInfoMatrix_le_sSup_designPolytope (C := C) (F := F) (κ := 3) le_rfl hbdd
      (Finset.card_singleton (1 : Fin 2))
    rw [finOneMaxCriterion_of_posSemidef (posSemidef_exactInfoMatrix hC F {1}), hM1_val] at hle
    exact hle
  have hΦ_bar : finOneMaxCriterion (infoMatrix C F 3 1 ξ_bar) = 1 / 5 := by
    rw [finOneMaxCriterion_of_posSemidef hM_pd.posSemidef, hM0_val]
  refine ⟨C, hC, F, 3, finOneMaxCriterion, ξ_bar, 2 / 5, by simp [C], by norm_num, hκ_lt,
    by norm_num, concaveOn_finOneMaxCriterion, fun M _ ↦ finOneMaxCriterion_nonneg M,
    fun _ _ hnot ↦ finOneMaxCriterion_of_not_isUnit hnot, differentiableAt_finOneMaxCriterion,
    hξ, hM_pd.isUnit, by linarith, by norm_num, hδ_all, hbdd, by linarith⟩

end DiscrepancyCounterexamples

end Papers.arxiv_2103_02989
