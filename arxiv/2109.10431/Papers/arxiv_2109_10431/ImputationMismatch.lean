module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haewon Jeong, Hao Wang, Flavio P. Calmon,
   "Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing
   Values", arXiv:2109.10431 (v2), https://arxiv.org/abs/2109.10431. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10431.Framework
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mismatched Imputation Methods and Discrimination Risk (Theorem 2)

This module formalizes Section 3.2 (``, `\eqref{eq:thm2}`) and
Appendix A.3 (`\eqref{eq::Ls_equiv_perf}`–`\eqref{eq::ineq_shift}`) of Jeong, Wang, and Calmon
(`arXiv:2109.10431v2`), analyzing how mismatch between training-time and testing-time imputation
maps can amplify group discrimination risk:

- **Bounded $[0, K]$ total-variation integral inequality**
  (`abs_integral_sub_integral_le_mul_probTvDist_of_nonneg`): for probability measures $P, Q$ and a
  measurable function $g : \alpha \to \mathbb{R}$ taking values in $[0, K]$, shifting by $K / 2$
  yields $|\int g\,\mathrm{d}P - \int g\,\mathrm{d}Q| \le K \cdot d_{\mathrm{TV}}(P, Q)$
  (`\eqref{eq::TV_vari}`).
- **Imputed group-conditional laws and missingness rates** (`imputedGroupLaw`,
  `groupMissingProb`), together with measurability of `observeFeature` and valid imputations.
- **Group risk decompositions** (`groupRisk_observeFeature_decomp`,
  `groupRisk_observeFeature_eq_of_indep`): decomposes $L_s(h \circ f_{\mathrm{imp}})$ into its
  missing ($M = 1$) and observed ($M = 0$) components, and simplifies the observed component to
  $(1 - p_s) L_s(h)$ under group-wise independence of $((X_{\mathrm{obs}}, X_{\mathrm{ms}}), Y)$
  and $M$ (`\eqref{eq::Ls_equiv_perf}`–`\eqref{eq::Ls_eq_exp}`).
- **Theorem 2** (`thm2_disc_dif_imp`): upper-bounds test-time discrimination risk by train-time
  discrimination risk plus $K \sum_{s \in \{0, 1\}} p_s \, d_{\mathrm{TV}}(P_s^{\mathrm{train}},
  P_s^{\mathrm{test}})$ (`\eqref{eq:thm2}`).
- **Tightness of Theorem 2** (`thm2_tightness_witness_eq`, `thm2_tightness`): constructs the
  explicit Appendix A.3 distribution on $\mathrm{Fin}\,2 \times (\mathbb{R} \times \mathbb{R})
  \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with features supported in $[0, 1]^2$, group-wise
  MCAR, 0-1 loss ($K = 1$), and $p_0 = p_1 = 1$, proving that both sides of `\eqref{eq:thm2}` equal
  $1$.

## Main declarations

- `Papers.arxiv_2109_10431.abs_integral_sub_integral_le_mul_probTvDist_of_nonneg`: $[0, K]$
  variational bound for `ProbabilityTheory.probTvDist`.
- `Papers.arxiv_2109_10431.imputedGroupLaw`, `Papers.arxiv_2109_10431.groupMissingProb`:
  conditional pushforward law $P_s$ of $(f_{\mathrm{imp}}(\tilde{X}), Y) \mid M = 1, S = s$ and
  group missingness probability $p_s = \Pr(M = 1 \mid S = s)$.
- `Papers.arxiv_2109_10431.groupRisk_observeFeature_decomp`,
  `Papers.arxiv_2109_10431.groupRisk_observeFeature_eq_of_indep`: general and group-MCAR risk
  decompositions.
- `Papers.arxiv_2109_10431.thm2_disc_dif_imp`: Theorem 2 (``).
- `Papers.arxiv_2109_10431.thm2_tightness`: tightness of Theorem 2 (Appendix A.3).

## Source correspondence

Corresponds to `main.tex` (Section 3.2, lines 490–515) and
`Proofs.tex` (Appendix A.3, lines 91–128), proved under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10431

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section BoundedTVExpectation

/-- Variational total-variation bound for $[0, K]$-valued measurable functions: for probability
measures $P, Q$ and measurable $g : \alpha \to \mathbb{R}$ satisfying $0 \le g(x) \le K$, centering
by $K / 2$ reduces the oscillation bound to $[-K/2, K/2]$ and yields
$|\int g\,\mathrm{d}P - \int g\,\mathrm{d}Q| \le K \cdot d_{\mathrm{TV}}(P, Q)$. -/
theorem abs_integral_sub_integral_le_mul_probTvDist_of_nonneg
    {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {K : ℝ} (hK : 0 ≤ K)
    (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ K) :
    |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ K * ProbabilityTheory.probTvDist P Q := by
  let f : α → ℝ := fun x ↦ g x - K / 2
  have hf_meas : Measurable f := hg.sub measurable_const
  have hf_bdd : ∀ x, |f x| ≤ K / 2 := fun x ↦ by
    dsimp only [f]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(hg_bdd x).1]
    · linarith [(hg_bdd x).2]
  have hint_P : Integrable g P :=
    Integrable.of_bound hg.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bdd x).1]
        exact (hg_bdd x).2)
  have hint_Q : Integrable g Q :=
    Integrable.of_bound hg.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bdd x).1]
        exact (hg_bdd x).2)
  have hshift_P : ∫ x, f x ∂P = (∫ x, g x ∂P) - K / 2 := by
    simp [f, integral_sub hint_P (integrable_const _)]
  have hshift_Q : ∫ x, f x ∂Q = (∫ x, g x ∂Q) - K / 2 := by
    simp [f, integral_sub hint_Q (integrable_const _)]
  have hdiff : ∫ x, g x ∂P - ∫ x, g x ∂Q = ∫ x, f x ∂P - ∫ x, f x ∂Q := by
    linarith
  have htv :=
    ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist P Q hf_meas
      (div_nonneg hK zero_le_two)
      (Filter.Eventually.of_forall hf_bdd)
      (Filter.Eventually.of_forall hf_bdd)
  calc |∫ x, g x ∂P - ∫ x, g x ∂Q|
    _ = |∫ x, f x ∂P - ∫ x, f x ∂Q| := by rw [hdiff]
    _ ≤ 2 * (K / 2) * ProbabilityTheory.probTvDist P Q := htv
    _ = K * ProbabilityTheory.probTvDist P Q := by ring

end BoundedTVExpectation

section ImputedGroupDistribution

/-- Conditional distribution $P_s$ of $(f_{\mathrm{imp}}(\tilde{X}), Y)$ given $M = 1$ and $S = s$
under $\mu$, defined as the pushforward of $\mu[\mid M^{-1}\{1\} \cap S^{-1}\{s\}]$. -/
noncomputable def imputedGroupLaw {Ω 𝒳_tilde 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Ω) (X_tilde : Ω → 𝒳_tilde) (Y : Ω → 𝒴)
    (S M : Ω → Fin 2) (f_imp : 𝒳_tilde → 𝒳) (s : Fin 2) : Measure (𝒳 × 𝒴) :=
  (μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]).map (fun ω ↦ (f_imp (X_tilde ω), Y ω))

/-- Definitional equality for `imputedGroupLaw`. -/
lemma imputedGroupLaw_def {Ω 𝒳_tilde 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Ω) (X_tilde : Ω → 𝒳_tilde) (Y : Ω → 𝒴)
    (S M : Ω → Fin 2) (f_imp : 𝒳_tilde → 𝒳) (s : Fin 2) :
    imputedGroupLaw μ X_tilde Y S M f_imp s =
      (μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]).map (fun ω ↦ (f_imp (X_tilde ω), Y ω)) := by
  rfl

/-- Group-conditional missingness probability $p_s = \Pr(M = 1 \mid S = s)$. -/
noncomputable def groupMissingProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) : ℝ :=
  (μ[|S ⁻¹' {s}]).real (M ⁻¹' {1})

/-- Definitional equality for `groupMissingProb`. -/
lemma groupMissingProb_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) :
    groupMissingProb μ S M s = (μ[|S ⁻¹' {s}]).real (M ⁻¹' {1}) := by
  rfl

/-- Group missingness probability is always nonnegative. -/
lemma groupMissingProb_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) :
    0 ≤ groupMissingProb μ S M s := by
  rw [groupMissingProb_def]
  exact measureReal_nonneg

/-- Group missingness probability never exceeds `1`. -/
lemma groupMissingProb_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) :
    groupMissingProb μ S M s ≤ 1 := by
  rw [groupMissingProb_def]
  rcases eq_or_ne (μ (S ⁻¹' {s})) 0 with h0 | h0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    simp
  · rcases eq_or_ne (μ (S ⁻¹' {s})) ∞ with htop | htop
    · rw [cond_eq_zero.mpr (Or.inl htop)]
      simp
    · have : IsProbabilityMeasure (μ[|S ⁻¹' {s}]) := cond_isProbabilityMeasure_of_finite h0 htop
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- Measurability of `observeFeature X_obs X_ms M` with respect to the canonical measurable space on
`Option 𝒳_ms`. -/
theorem measurable_observeFeature {Ω 𝒳_obs 𝒳_ms : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {M : Ω → Fin 2}
    (hX_obs : Measurable X_obs) (hX_ms : Measurable X_ms) (hM : Measurable M) :
    Measurable (observeFeature X_obs X_ms M) := by
  rw [observeFeature_def]
  exact hX_obs.prodMk
    (Measurable.ite (hM (measurableSet_singleton 0))
      (Option.measurable_some.comp hX_ms) measurable_const)

/-- A valid imputation map $f_{\mathrm{imp}} : \mathcal{X}_{\mathrm{obs}} \times
\mathrm{Option}\,\mathcal{X}_{\mathrm{ms}} \to \mathcal{X}_{\mathrm{obs}} \times
\mathcal{X}_{\mathrm{ms}}$ is measurable if and only if its missing-branch imputation rule
$x_{\mathrm{obs}} \mapsto (f_{\mathrm{imp}}(x_{\mathrm{obs}}, \mathrm{none})).2$ is measurable. -/
theorem IsValidImputation.measurable_iff {𝒳_obs 𝒳_ms : Type*}
    [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms]
    {f_imp : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms} (hf : IsValidImputation f_imp) :
    Measurable f_imp ↔ Measurable (fun x_obs ↦ (f_imp (x_obs, none)).2) := by
  constructor
  · intro hf_meas
    exact measurable_snd.comp (hf_meas.comp (measurable_id.prodMk measurable_const))
  · intro hnone
    let e₁ : (Option 𝒳_ms) × 𝒳_obs ≃ᵐ (𝒳_ms ⊕ PUnit) × 𝒳_obs :=
      Option.measurableEquivSum.prodCongr (MeasurableEquiv.refl 𝒳_obs)
    let e₂ : (𝒳_ms ⊕ PUnit) × 𝒳_obs ≃ᵐ (𝒳_ms × 𝒳_obs) ⊕ (PUnit × 𝒳_obs) :=
      MeasurableEquiv.sumProdDistrib 𝒳_ms PUnit 𝒳_obs
    let branch : (𝒳_ms × 𝒳_obs) ⊕ (PUnit × 𝒳_obs) → 𝒳_obs × 𝒳_ms :=
      Sum.elim (fun q ↦ (q.2, q.1)) (fun q ↦ (q.2, (f_imp (q.2, none)).2))
    have hbranch : Measurable branch :=
      (measurable_snd.prodMk measurable_fst).sumElim
        (measurable_snd.prodMk (hnone.comp measurable_snd))
    have heq : f_imp = branch ∘ e₂ ∘ e₁ ∘ Prod.swap := by
      ext ⟨x_obs, opt⟩
      · cases opt with
        | some x_ms =>
          simp [branch, e₁, e₂, MeasurableEquiv.sumProdDistrib, Equiv.sumProdDistrib,
            MeasurableEquiv.prodCongr, hf.1]
        | none =>
          simp [branch, e₁, e₂, MeasurableEquiv.sumProdDistrib, Equiv.sumProdDistrib,
            MeasurableEquiv.prodCongr, hf.2]
      · cases opt with
        | some x_ms =>
          simp [branch, e₁, e₂, MeasurableEquiv.sumProdDistrib, Equiv.sumProdDistrib,
            MeasurableEquiv.prodCongr, hf.1]
        | none =>
          simp [branch, e₁, e₂, MeasurableEquiv.sumProdDistrib, Equiv.sumProdDistrib,
            MeasurableEquiv.prodCongr]
    rw [heq]
    exact hbranch.comp (e₂.measurable.comp (e₁.measurable.comp measurable_swap))

end ImputedGroupDistribution

section GroupRiskDecomposition

/-- Law-of-total-probability decomposition of group-conditional risk under a valid imputation
(`IsValidImputation f_imp`): separates $L_s(h \circ f_{\mathrm{imp}})$ into the pushforward integral
over $P_s$ on missing entries ($M = 1$) and the complete-feature conditional expectation on observed
entries ($M = 0$), where $f_{\mathrm{imp}}(\tilde{X}) = (X_{\mathrm{obs}}, X_{\mathrm{ms}})$. -/
theorem groupRisk_observeFeature_decomp {Ω 𝒳_obs 𝒳_ms 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms] [MeasurableSpace 𝒴]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {Y : Ω → 𝒴} {S M : Ω → Fin 2}
    (hX_obs : Measurable X_obs) (hX_ms : Measurable X_ms) (hY : Measurable Y)
    (hS : Measurable S) (hM : Measurable M)
    {f_imp : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms}
    (hf_valid : IsValidImputation f_imp) (hf_meas : Measurable f_imp)
    {ℓ : 𝒴 → 𝒴 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {K : ℝ} (hℓ_bdd : ∀ y₁ y₂, |ℓ y₁ y₂| ≤ K)
    {h : 𝒳_obs × 𝒳_ms → 𝒴} (hh : Measurable h) (s : Fin 2) :
    groupRisk μ (f_imp ∘ observeFeature X_obs X_ms M) Y S ℓ h s =
      groupMissingProb μ S M s *
        ∫ z, ℓ (h z.1) z.2 ∂(imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_imp s) +
      (μ[|S ⁻¹' {s}]).real (M ⁻¹' {0}) *
        ∫ ω, ℓ (h (X_obs ω, X_ms ω)) (Y ω) ∂(μ[|M ⁻¹' {0} ∩ S ⁻¹' {s}]) := by
  set X_tilde := observeFeature X_obs X_ms M
  set ν := μ[|S ⁻¹' {s}]
  have hX_tilde : Measurable X_tilde := measurable_observeFeature hX_obs hX_ms hM
  have hpair_meas : Measurable (fun ω ↦ (f_imp (X_tilde ω), Y ω)) :=
    (hf_meas.comp hX_tilde).prodMk hY
  have hloss_pair : Measurable (fun z : (𝒳_obs × 𝒳_ms) × 𝒴 ↦ ℓ (h z.1) z.2) :=
    hℓ_meas.comp ((hh.comp measurable_fst).prodMk measurable_snd)
  let F : Ω → ℝ := fun ω ↦ ℓ (h (f_imp (X_tilde ω))) (Y ω)
  have hF_meas : Measurable F := hloss_pair.comp hpair_meas
  have hν_decomp : ν (M ⁻¹' {0}) • ν[|M ⁻¹' {0}] + ν (M ⁻¹' {1}) • ν[|M ⁻¹' {1}] = ν := by
    simpa only [Fin.sum_univ_two] using sum_meas_smul_cond_fiber hM ν
  have hF_int_ν : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact hℓ_bdd _ _)
  have hle0 : ν (M ⁻¹' {0}) • ν[|M ⁻¹' {0}] ≤ ν :=
    (Measure.le_add_right le_rfl).trans_eq hν_decomp
  have hle1 : ν (M ⁻¹' {1}) • ν[|M ⁻¹' {1}] ≤ ν :=
    (Measure.le_add_left le_rfl).trans_eq hν_decomp
  have hint_split :
      ∫ ω, F ω ∂ν =
        ν.real (M ⁻¹' {1}) * ∫ ω, F ω ∂(ν[|M ⁻¹' {1}]) +
          ν.real (M ⁻¹' {0}) * ∫ ω, F ω ∂(ν[|M ⁻¹' {0}]) := by
    conv_lhs => rw [← hν_decomp]
    rw [integral_add_measure (hF_int_ν.mono_measure hle0) (hF_int_ν.mono_measure hle1),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, add_comm]
  have hcond1 : ν[|M ⁻¹' {1}] = μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}] := by
    rw [cond_cond_eq_cond_inter (hS (measurableSet_singleton s))
      (hM (measurableSet_singleton 1)) μ, Set.inter_comm]
  have hcond0 : ν[|M ⁻¹' {0}] = μ[|M ⁻¹' {0} ∩ S ⁻¹' {s}] := by
    rw [cond_cond_eq_cond_inter (hS (measurableSet_singleton s))
      (hM (measurableSet_singleton 0)) μ, Set.inter_comm]
  have hmap1 :
      ∫ z, ℓ (h z.1) z.2 ∂(imputedGroupLaw μ X_tilde Y S M f_imp s) =
        ∫ ω, F ω ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) := by
    rw [imputedGroupLaw_def]
    exact integral_map hpair_meas.aemeasurable hloss_pair.aestronglyMeasurable
  have hae0 :
      ∀ᵐ ω ∂(μ[|M ⁻¹' {0} ∩ S ⁻¹' {s}]), F ω = ℓ (h (X_obs ω, X_ms ω)) (Y ω) := by
    filter_upwards [ae_cond_mem
      ((hM (measurableSet_singleton 0)).inter (hS (measurableSet_singleton s)))] with ω hω
    have hM0 : M ω = 0 := hω.1
    simp [F, X_tilde, observeFeature_of_zero hM0, hf_valid.1]
  rw [groupRisk_def]
  change ∫ ω, F ω ∂ν = _
  rw [hint_split, hcond1, hcond0, ← hmap1, integral_congr_ae hae0, groupMissingProb_def]

/-- Group-wise independence of $((X_{\mathrm{obs}}, X_{\mathrm{ms}}), Y)$ and $M$ implies
`IsGroupMCAR` for $X = (X_{\mathrm{obs}}, X_{\mathrm{ms}})$. -/
theorem isGroupMCAR_of_groupIndep_pair {Ω 𝒳_obs 𝒳_ms 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms] [MeasurableSpace 𝒴]
    {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {Y : Ω → 𝒴} {S M : Ω → Fin 2} {μ : Measure Ω}
    (hIndep : ∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0 →
      IndepFun (fun ω ↦ ((X_obs ω, X_ms ω), Y ω)) M (μ[|S ⁻¹' {s}])) :
    IsGroupMCAR (fun ω ↦ (X_obs ω, X_ms ω)) S M μ := by
  intro s hs
  rw [isMCAR_def]
  exact (hIndep s hs).comp measurable_fst measurable_id

/-- Under group-wise independence of $((X_{\mathrm{obs}}, X_{\mathrm{ms}}), Y)$ and $M$ within
group $s$, the observed-entry term simplifies to $(1 - p_s) L_s(h)$, expressing
$L_s(h \circ f_{\mathrm{imp}})$ as $p_s \int \ell(h(x), y)\,\mathrm{d}P_s(x, y) +
(1 - p_s) L_s(h)$. -/
theorem groupRisk_observeFeature_eq_of_indep {Ω 𝒳_obs 𝒳_ms 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms] [MeasurableSpace 𝒴]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {Y : Ω → 𝒴} {S M : Ω → Fin 2}
    (hX_obs : Measurable X_obs) (hX_ms : Measurable X_ms) (hY : Measurable Y)
    (hS : Measurable S) (hM : Measurable M)
    {f_imp : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms}
    (hf_valid : IsValidImputation f_imp) (hf_meas : Measurable f_imp)
    {ℓ : 𝒴 → 𝒴 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {K : ℝ} (hℓ_bdd : ∀ y₁ y₂, |ℓ y₁ y₂| ≤ K)
    {h : 𝒳_obs × 𝒳_ms → 𝒴} (hh : Measurable h) (s : Fin 2)
    (hIndep : μ (S ⁻¹' {s}) ≠ 0 →
      IndepFun (fun ω ↦ ((X_obs ω, X_ms ω), Y ω)) M (μ[|S ⁻¹' {s}])) :
    groupRisk μ (f_imp ∘ observeFeature X_obs X_ms M) Y S ℓ h s =
      groupMissingProb μ S M s *
        ∫ z, ℓ (h z.1) z.2 ∂(imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_imp s) +
      (1 - groupMissingProb μ S M s) *
        groupRisk μ (fun ω ↦ (X_obs ω, X_ms ω)) Y S ℓ h s := by
  rw [groupRisk_observeFeature_decomp μ hX_obs hX_ms hY hS hM hf_valid hf_meas hℓ_meas hℓ_bdd hh s]
  congr 1
  set ν := μ[|S ⁻¹' {s}]
  rcases eq_or_ne (μ (S ⁻¹' {s})) 0 with hs0 | hs_pos
  · have hν0 : ν = 0 := cond_eq_zero_of_meas_eq_zero hs0
    simp [ν, hν0, groupMissingProb_def, groupRisk_def]
  · have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hs_pos
    have hdisj : Disjoint (M ⁻¹' ({0} : Set (Fin 2))) (M ⁻¹' {1}) := by
      rw [Set.disjoint_left]
      intro ω h0 h1
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.symm.trans h1) (by decide)
    have huniv : M ⁻¹' ({0} : Set (Fin 2)) ∪ M ⁻¹' {1} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases Fin.exists_fin_two.mp ⟨M ω, rfl⟩ with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1
    have hprob_sum : ν.real (M ⁻¹' {0}) + ν.real (M ⁻¹' {1}) = 1 := by
      rw [← measureReal_union hdisj (hM (measurableSet_singleton 1)), huniv, probReal_univ]
    have hp0_eq : ν.real (M ⁻¹' {0}) = 1 - groupMissingProb μ S M s := by
      rw [groupMissingProb_def]
      linarith
    rcases eq_or_ne (ν (M ⁻¹' {0})) 0 with hm0 | hm_pos
    · have hm0_real : ν.real (M ⁻¹' {0}) = 0 := by simp [Measure.real_def, hm0]
      rw [hm0_real, zero_mul, ← hp0_eq, hm0_real, zero_mul]
    · have hcond0 : μ[|M ⁻¹' {0} ∩ S ⁻¹' {s}] = ν[|M ⁻¹' {0}] := by
        rw [Set.inter_comm, ← cond_cond_eq_cond_inter (hS (measurableSet_singleton s))
          (hM (measurableSet_singleton 0)) μ]
      let Z : Ω → (𝒳_obs × 𝒳_ms) × 𝒴 := fun ω ↦ ((X_obs ω, X_ms ω), Y ω)
      let φ : (𝒳_obs × 𝒳_ms) × 𝒴 → ℝ := fun z ↦ ℓ (h z.1) z.2
      let ψ : Fin 2 → ℝ := ({0} : Set (Fin 2)).indicator (fun _ ↦ 1)
      have hZ_meas : Measurable Z := (hX_obs.prodMk hX_ms).prodMk hY
      have hφ_meas : Measurable φ :=
        hℓ_meas.comp ((hh.comp measurable_fst).prodMk measurable_snd)
      have hψ_meas : Measurable ψ := measurable_const.indicator (measurableSet_singleton 0)
      have hindep_mul :=
        (hIndep hs_pos).integral_fun_comp_mul_comp hZ_meas.aemeasurable hM.aemeasurable
          hφ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable
      have hψ_int : ∫ ω, ψ (M ω) ∂ν = ν.real (M ⁻¹' {0}) := by
        have hind_eq : (fun ω ↦ ψ (M ω)) = (M ⁻¹' {0}).indicator (1 : Ω → ℝ) := by
          ext ω
          by_cases hω : M ω = 0 <;> simp [ψ, hω]
        rw [hind_eq, integral_indicator_one (hM (measurableSet_singleton 0))]
      have hset_int :
          ∫ ω in M ⁻¹' {0}, φ (Z ω) ∂ν = (∫ ω, φ (Z ω) ∂ν) * ν.real (M ⁻¹' {0}) := by
        rw [← integral_indicator (hM (measurableSet_singleton 0))]
        have hmul_eq :
            (M ⁻¹' {0}).indicator (fun ω ↦ φ (Z ω)) = fun ω ↦ φ (Z ω) * ψ (M ω) := by
          ext ω
          by_cases hω : M ω = 0 <;> simp [ψ, hω]
        rw [hmul_eq, hindep_mul, hψ_int]
      have hinv_cancel : ν.real (M ⁻¹' {0}) * (ν (M ⁻¹' {0}))⁻¹.toReal = 1 := by
        rw [Measure.real_def, ← ENNReal.toReal_mul,
          ENNReal.mul_inv_cancel hm_pos (measure_ne_top ν _), ENNReal.toReal_one]
      rw [hcond0, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc,
        hinv_cancel, one_mul]
      change ∫ ω in M ⁻¹' {0}, φ (Z ω) ∂ν = _
      rw [hset_int, hp0_eq, mul_comm, groupRisk_def]

end GroupRiskDecomposition

section Theorem2

/-- Single-group imputation-mismatch bound: for any group $s \in \{0, 1\}$, the gap between
training-time and testing-time group risks is bounded by
$K \, p_s \, d_{\mathrm{TV}}(P_s^{\mathrm{train}}, P_s^{\mathrm{test}})$. -/
theorem abs_groupRisk_sub_le_mul_probTvDist {Ω 𝒳_obs 𝒳_ms 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms] [MeasurableSpace 𝒴]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {Y : Ω → 𝒴} {S M : Ω → Fin 2}
    (hX_obs : Measurable X_obs) (hX_ms : Measurable X_ms) (hY : Measurable Y)
    (hS : Measurable S) (hM : Measurable M)
    {f_train f_test : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms}
    (hf_train : IsValidImputation f_train) (hf_test : IsValidImputation f_test)
    (hf_train_meas : Measurable f_train) (hf_test_meas : Measurable f_test)
    {ℓ : 𝒴 → 𝒴 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {K : ℝ} (hK : 0 ≤ K) (hℓ_bdd : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂ ∧ ℓ y₁ y₂ ≤ K)
    {h : 𝒳_obs × 𝒳_ms → 𝒴} (hh : Measurable h) (s : Fin 2) :
    |groupRisk μ (f_train ∘ observeFeature X_obs X_ms M) Y S ℓ h s -
        groupRisk μ (f_test ∘ observeFeature X_obs X_ms M) Y S ℓ h s| ≤
      K * (groupMissingProb μ S M s *
        ProbabilityTheory.probTvDist
          (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_train s)
          (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_test s)) := by
  have hℓ_abs : ∀ y₁ y₂, |ℓ y₁ y₂| ≤ K := fun y₁ y₂ ↦ by
    rw [abs_of_nonneg (hℓ_bdd y₁ y₂).1]
    exact (hℓ_bdd y₁ y₂).2
  rw [groupRisk_observeFeature_decomp μ hX_obs hX_ms hY hS hM hf_train hf_train_meas
        hℓ_meas hℓ_abs hh s,
      groupRisk_observeFeature_decomp μ hX_obs hX_ms hY hS hM hf_test hf_test_meas
        hℓ_meas hℓ_abs hh s]
  set X_tilde := observeFeature X_obs X_ms M
  set P_train := imputedGroupLaw μ X_tilde Y S M f_train s
  set P_test := imputedGroupLaw μ X_tilde Y S M f_test s
  have hcancel :
      groupMissingProb μ S M s * (∫ z, ℓ (h z.1) z.2 ∂P_train) +
          (μ[|S ⁻¹' {s}]).real (M ⁻¹' {0}) *
            (∫ ω, ℓ (h (X_obs ω, X_ms ω)) (Y ω) ∂(μ[|M ⁻¹' {0} ∩ S ⁻¹' {s}])) -
        (groupMissingProb μ S M s * (∫ z, ℓ (h z.1) z.2 ∂P_test) +
          (μ[|S ⁻¹' {s}]).real (M ⁻¹' {0}) *
            (∫ ω, ℓ (h (X_obs ω, X_ms ω)) (Y ω) ∂(μ[|M ⁻¹' {0} ∩ S ⁻¹' {s}]))) =
      groupMissingProb μ S M s *
        ((∫ z, ℓ (h z.1) z.2 ∂P_train) - ∫ z, ℓ (h z.1) z.2 ∂P_test) := by
    ring
  rw [hcancel, abs_mul, abs_of_nonneg (groupMissingProb_nonneg μ S M s)]
  rcases eq_or_ne (μ (M ⁻¹' {1} ∩ S ⁻¹' {s})) 0 with hzero | hpos
  · have hp0 : groupMissingProb μ S M s = 0 := by
      simp only [groupMissingProb_def, Measure.real_def,
        cond_apply (hS (measurableSet_singleton s)), Set.inter_comm (S ⁻¹' {s}), hzero,
        mul_zero, ENNReal.toReal_zero]
    simp [hp0]
  · have hX_tilde : Measurable X_tilde := measurable_observeFeature hX_obs hX_ms hM
    have hcond_prob : IsProbabilityMeasure (μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) :=
      cond_isProbabilityMeasure hpos
    have hP_train_prob : IsProbabilityMeasure P_train := by
      rw [show P_train = (μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]).map (fun ω ↦ (f_train (X_tilde ω), Y ω))
        from imputedGroupLaw_def _ _ _ _ _ _ _]
      exact (Measure.isProbabilityMeasure_map_iff
        ((hf_train_meas.comp hX_tilde).prodMk hY).aemeasurable).mpr hcond_prob
    have hP_test_prob : IsProbabilityMeasure P_test := by
      rw [show P_test = (μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]).map (fun ω ↦ (f_test (X_tilde ω), Y ω))
        from imputedGroupLaw_def _ _ _ _ _ _ _]
      exact (Measure.isProbabilityMeasure_map_iff
        ((hf_test_meas.comp hX_tilde).prodMk hY).aemeasurable).mpr hcond_prob
    have hg_meas : Measurable (fun z : (𝒳_obs × 𝒳_ms) × 𝒴 ↦ ℓ (h z.1) z.2) :=
      hℓ_meas.comp ((hh.comp measurable_fst).prodMk measurable_snd)
    have htv :=
      abs_integral_sub_integral_le_mul_probTvDist_of_nonneg P_train P_test hg_meas hK
        (fun z ↦ hℓ_bdd (h z.1) z.2)
    calc groupMissingProb μ S M s *
          |(∫ z, ℓ (h z.1) z.2 ∂P_train) - ∫ z, ℓ (h z.1) z.2 ∂P_test|
      _ ≤ groupMissingProb μ S M s * (K * ProbabilityTheory.probTvDist P_train P_test) :=
        mul_le_mul_of_nonneg_left htv (groupMissingProb_nonneg μ S M s)
      _ = K * (groupMissingProb μ S M s * ProbabilityTheory.probTvDist P_train P_test) := by
        ring

/-- For any predictive model $h$, $[0, K]$-bounded loss $\ell$, and valid training and testing
imputation methods $f_{\mathrm{imp}}^{\mathrm{train}}, f_{\mathrm{imp}}^{\mathrm{test}}$, the
test-time discrimination risk is bounded above by the training-time discrimination risk plus
$K \sum_{s \in \{0, 1\}} p_s \, d_{\mathrm{TV}}(P_s^{\mathrm{train}}, P_s^{\mathrm{test}})$.
Because valid imputations coincide with $(X_{\mathrm{obs}}, X_{\mathrm{ms}})$ whenever $M = 0$,
the observed-entry terms cancel identically even without assuming group-wise MCAR. -/
theorem thm2_disc_dif_imp {Ω 𝒳_obs 𝒳_ms 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳_obs] [MeasurableSpace 𝒳_ms] [MeasurableSpace 𝒴]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X_obs : Ω → 𝒳_obs} {X_ms : Ω → 𝒳_ms} {Y : Ω → 𝒴} {S M : Ω → Fin 2}
    (hX_obs : Measurable X_obs) (hX_ms : Measurable X_ms) (hY : Measurable Y)
    (hS : Measurable S) (hM : Measurable M)
    {f_train f_test : 𝒳_obs × Option 𝒳_ms → 𝒳_obs × 𝒳_ms}
    (hf_train : IsValidImputation f_train) (hf_test : IsValidImputation f_test)
    (hf_train_meas : Measurable f_train) (hf_test_meas : Measurable f_test)
    {ℓ : 𝒴 → 𝒴 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {K : ℝ} (hK : 0 ≤ K) (hℓ_bdd : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂ ∧ ℓ y₁ y₂ ≤ K)
    {h : 𝒳_obs × 𝒳_ms → 𝒴} (hh : Measurable h) :
    discRisk μ (f_test ∘ observeFeature X_obs X_ms M) Y S ℓ h ≤
      discRisk μ (f_train ∘ observeFeature X_obs X_ms M) Y S ℓ h +
        K * (groupMissingProb μ S M 0 *
            ProbabilityTheory.probTvDist
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_train 0)
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_test 0) +
          groupMissingProb μ S M 1 *
            ProbabilityTheory.probTvDist
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_train 1)
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_test 1)) := by
  have hb0 :=
    abs_groupRisk_sub_le_mul_probTvDist μ hX_obs hX_ms hY hS hM hf_train hf_test
      hf_train_meas hf_test_meas hℓ_meas hK hℓ_bdd hh 0
  have hb1 :=
    abs_groupRisk_sub_le_mul_probTvDist μ hX_obs hX_ms hY hS hM hf_train hf_test
      hf_train_meas hf_test_meas hℓ_meas hK hℓ_bdd hh 1
  rw [discRisk_def, discRisk_def]
  set a0 := groupRisk μ (f_train ∘ observeFeature X_obs X_ms M) Y S ℓ h 0
  set a1 := groupRisk μ (f_train ∘ observeFeature X_obs X_ms M) Y S ℓ h 1
  set b0 := groupRisk μ (f_test ∘ observeFeature X_obs X_ms M) Y S ℓ h 0
  set b1 := groupRisk μ (f_test ∘ observeFeature X_obs X_ms M) Y S ℓ h 1
  have h1 : |b0 - b1| = |a0 - a1 - (a0 - b0) + (a1 - b1)| := by ring_nf
  have h2 := abs_add_le (a0 - a1 - (a0 - b0)) (a1 - b1)
  have h3 := abs_sub (a0 - a1) (a0 - b0)
  linarith

end Theorem2

section Theorem2Tightness

/-- Group-$0$ atom $(S=0, X_{\mathrm{obs}}=0, X_{\mathrm{ms}}=0, Y=0, M=1)$ for the tightness
construction. -/
def tightnessAtom0 : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 :=
  (0, (0, 0), 0, 1)

/-- Group-$1$ atom $(S=1, X_{\mathrm{obs}}=1, X_{\mathrm{ms}}=0, Y=0, M=1)$ for the tightness
construction. -/
def tightnessAtom1 : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 :=
  (1, (1, 0), 0, 1)

/-- Balanced two-atom probability measure on $\mathrm{Fin}\,2 \times (\mathbb{R} \times \mathbb{R})
\times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ realizing $P_{\tilde{X}, Y \mid M=1, S=0} =
\delta_{(0, *), 0}$, $P_{\tilde{X}, Y \mid M=1, S=1} = \delta_{(1, *), 0}$, and $p_0 = p_1 = 1$. -/
noncomputable def tightnessMeasure : Measure (Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac tightnessAtom0 +
    (1 / 2 : ℝ≥0∞) • Measure.dirac tightnessAtom1

/-- Second-coordinate threshold classifier $h(x_1, x_2) = \mathbf{1}[x_2 \ge 1/2]$. -/
noncomputable def tightnessClassifier (x : ℝ × ℝ) : Fin 2 := by
  classical
  exact if (1 / 2 : ℝ) ≤ x.2 then 1 else 0

/-- Valid training-time imputation $f_{\mathrm{imp}}^{\mathrm{train}}(x_{\mathrm{obs}}, *) =
(x_{\mathrm{obs}}, 0)$. -/
def tightnessTrainImp (x : ℝ × Option ℝ) : ℝ × ℝ :=
  (x.1, match x.2 with | some v => v | none => 0)

/-- Valid testing-time imputation $f_{\mathrm{imp}}^{\mathrm{test}}(x_{\mathrm{obs}}, *) =
(x_{\mathrm{obs}}, \mathbf{1}[x_{\mathrm{obs}} \le 1/2])$. -/
noncomputable def tightnessTestImp (x : ℝ × Option ℝ) : ℝ × ℝ := by
  classical
  exact (x.1, match x.2 with | some v => v | none => if x.1 ≤ (1 / 2 : ℝ) then 1 else 0)

/-- `tightnessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTightnessMeasure : IsProbabilityMeasure tightnessMeasure := by
  constructor
  simp only [tightnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]

private lemma cond_tightnessMeasure_group0 :
    tightnessMeasure[|(fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {0}] =
      Measure.dirac tightnessAtom0 := by
  have hmem0 : tightnessAtom0 ∈ (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {0} := rfl
  have hmem1 : tightnessAtom1 ∉ (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {0} := by
    simp [tightnessAtom1]
  have hm :
      MeasurableSet ((fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {(0 : Fin 2)}) :=
    measurable_fst (measurableSet_singleton 0)
  ext E hE
  rw [cond_apply hm]
  simp only [tightnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, Set.mem_inter_iff, hmem0, hmem1, false_and, Set.indicator_of_mem,
    Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, smul_eq_mul, mul_one, mul_zero,
    add_zero]
  by_cases hE0 : tightnessAtom0 ∈ E
  · have hmemE0 :
        tightnessAtom0 ∈ (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {0} ∩ E :=
      ⟨hmem0, hE0⟩
    rw [Set.indicator_of_mem hmemE0, Set.indicator_of_mem hE0, Pi.one_apply, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · simp [hE0]

private lemma cond_tightnessMeasure_group1 :
    tightnessMeasure[|(fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {1}] =
      Measure.dirac tightnessAtom1 := by
  have hmem0 : tightnessAtom0 ∉ (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {1} := by
    simp [tightnessAtom0]
  have hmem1 : tightnessAtom1 ∈ (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {1} := rfl
  have hm :
      MeasurableSet ((fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {(1 : Fin 2)}) :=
    measurable_fst (measurableSet_singleton 1)
  ext E hE
  rw [cond_apply hm]
  simp only [tightnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, Set.mem_inter_iff, hmem0, hmem1, false_and, Set.indicator_of_mem,
    Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, smul_eq_mul, mul_one, mul_zero,
    zero_add]
  by_cases hE1 : tightnessAtom1 ∈ E
  · have hmemE1 :
        tightnessAtom1 ∈ (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {1} ∩ E :=
      ⟨hmem1, hE1⟩
    rw [Set.indicator_of_mem hmemE1, Set.indicator_of_mem hE1, Pi.one_apply, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · simp [hE1]

private lemma cond_tightnessMeasure_missing_group0 :
    tightnessMeasure[|(fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.2.2.2) ⁻¹' {1} ∩
        (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {0}] =
      Measure.dirac tightnessAtom0 := by
  have hmS : Measurable (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) := measurable_fst
  have hmM : Measurable (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  rw [Set.inter_comm, ← cond_cond_eq_cond_inter (hmS (measurableSet_singleton 0))
    (hmM (measurableSet_singleton 1)) tightnessMeasure, cond_tightnessMeasure_group0]
  ext E hE
  rw [cond_apply (hmM (measurableSet_singleton 1))]
  have hmem0 : tightnessAtom0 ∈
      (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.2.2.2) ⁻¹' {(1 : Fin 2)} := rfl
  by_cases hE0 : tightnessAtom0 ∈ E
  · simp [hmem0, hE0]
  · simp [hmem0, hE0]

private lemma cond_tightnessMeasure_missing_group1 :
    tightnessMeasure[|(fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.2.2.2) ⁻¹' {1} ∩
        (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {1}] =
      Measure.dirac tightnessAtom1 := by
  have hmS : Measurable (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.1) := measurable_fst
  have hmM : Measurable (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  rw [Set.inter_comm, ← cond_cond_eq_cond_inter (hmS (measurableSet_singleton 1))
    (hmM (measurableSet_singleton 1)) tightnessMeasure, cond_tightnessMeasure_group1]
  ext E hE
  rw [cond_apply (hmM (measurableSet_singleton 1))]
  have hmem1 : tightnessAtom1 ∈
      (fun ω : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 ↦ ω.2.2.2) ⁻¹' {(1 : Fin 2)} := rfl
  by_cases hE1 : tightnessAtom1 ∈ E
  · simp [hmem1, hE1]
  · simp [hmem1, hE1]

private lemma indepFun_dirac {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSpace β] (ω₀ : Ω) (f : Ω → α) (g : Ω → β) :
    IndepFun f g (Measure.dirac ω₀) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  by_cases hA : ω₀ ∈ f ⁻¹' A <;> by_cases hB : ω₀ ∈ g ⁻¹' B <;>
    simp [Measure.dirac_apply, hA, hB]

/-- Valid-imputation witness proof for `tightnessTrainImp`. -/
lemma isValidImputation_tightnessTrainImp : IsValidImputation tightnessTrainImp :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Valid-imputation witness proof for `tightnessTestImp`. -/
lemma isValidImputation_tightnessTestImp : IsValidImputation tightnessTestImp :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Measurability of `tightnessTrainImp`. -/
lemma measurable_tightnessTrainImp : Measurable tightnessTrainImp := by
  rw [isValidImputation_tightnessTrainImp.measurable_iff]
  exact measurable_const

/-- Measurability of `tightnessTestImp`. -/
lemma measurable_tightnessTestImp : Measurable tightnessTestImp := by
  classical
  rw [isValidImputation_tightnessTestImp.measurable_iff]
  have hite : Measurable (fun x_obs : ℝ ↦ if x_obs ∈ Set.Iic (1 / 2 : ℝ) then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  simpa only [tightnessTestImp, Set.mem_Iic] using hite

/-- Measurability of `tightnessClassifier`. -/
lemma measurable_tightnessClassifier : Measurable tightnessClassifier := by
  classical
  have hite : Measurable (fun x : ℝ × ℝ ↦ if x.2 ∈ Set.Ici (1 / 2 : ℝ) then (1 : Fin 2) else 0) :=
    Measurable.ite (measurableSet_Ici.preimage measurable_snd) measurable_const measurable_const
  have heq : tightnessClassifier =
      fun x : ℝ × ℝ ↦ if x.2 ∈ Set.Ici (1 / 2 : ℝ) then (1 : Fin 2) else 0 := by
    ext x
    simp [tightnessClassifier, Set.mem_Ici]
  rwa [heq]

/-- Explicit evaluation of all quantities on `tightnessMeasure`: both groups have probability
$1/2$, group-wise MCAR holds, features lie in $[0, 1]^2$, $p_0 = p_1 = 1$,
$\mathsf{Disc}(h \circ f_{\mathrm{imp}}^{\mathrm{train}}) = 0$, and both the test-time
discrimination risk and the mismatch upper bound equal $1$. -/
theorem thm2_tightness_witness_eq :
    let S : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 → Fin 2 := fun ω ↦ ω.1
    let X_obs : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 → ℝ := fun ω ↦ ω.2.1.1
    let X_ms : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 → ℝ := fun ω ↦ ω.2.1.2
    let Y : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 → Fin 2 := fun ω ↦ ω.2.2.1
    let M : Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2 → Fin 2 := fun ω ↦ ω.2.2.2
    let X_tilde := observeFeature X_obs X_ms M
    (∀ s : Fin 2, tightnessMeasure (S ⁻¹' {s}) ≠ 0) ∧
    (∀ᵐ ω ∂tightnessMeasure, (X_obs ω, X_ms ω) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    IsGroupMCAR (fun ω ↦ (X_obs ω, X_ms ω)) S M tightnessMeasure ∧
    groupMissingProb tightnessMeasure S M 0 = 1 ∧
    groupMissingProb tightnessMeasure S M 1 = 1 ∧
    discRisk tightnessMeasure (tightnessTrainImp ∘ X_tilde) Y S zeroOneLoss
        tightnessClassifier = 0 ∧
    discRisk tightnessMeasure (tightnessTestImp ∘ X_tilde) Y S zeroOneLoss
        tightnessClassifier = 1 ∧
    discRisk tightnessMeasure (tightnessTrainImp ∘ X_tilde) Y S zeroOneLoss
        tightnessClassifier +
      (1 : ℝ) * (groupMissingProb tightnessMeasure S M 0 *
          ProbabilityTheory.probTvDist
            (imputedGroupLaw tightnessMeasure X_tilde Y S M tightnessTrainImp 0)
            (imputedGroupLaw tightnessMeasure X_tilde Y S M tightnessTestImp 0) +
        groupMissingProb tightnessMeasure S M 1 *
          ProbabilityTheory.probTvDist
            (imputedGroupLaw tightnessMeasure X_tilde Y S M tightnessTrainImp 1)
            (imputedGroupLaw tightnessMeasure X_tilde Y S M tightnessTestImp 1)) = 1 := by
  classical
  dsimp only
  have hp0 :
      groupMissingProb tightnessMeasure
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) 0 = 1 := by
    rw [groupMissingProb_def, cond_tightnessMeasure_group0]
    simp [Measure.real_def, tightnessAtom0]
  have hp1 :
      groupMissingProb tightnessMeasure
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) 1 = 1 := by
    rw [groupMissingProb_def, cond_tightnessMeasure_group1]
    simp [Measure.real_def, tightnessAtom1]
  have hdisc_train :
      discRisk tightnessMeasure
        (tightnessTrainImp ∘ observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2) (fun ω ↦ ω.2.2.2))
        (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.1) zeroOneLoss tightnessClassifier = 0 := by
    rw [discRisk_def, groupRisk_def, groupRisk_def,
      cond_tightnessMeasure_group0, cond_tightnessMeasure_group1,
      integral_dirac, integral_dirac]
    norm_num [tightnessAtom0, tightnessAtom1, observeFeature_def, tightnessTrainImp,
      tightnessClassifier]
  have hdisc_test :
      discRisk tightnessMeasure
        (tightnessTestImp ∘ observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2) (fun ω ↦ ω.2.2.2))
        (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.1) zeroOneLoss tightnessClassifier = 1 := by
    rw [discRisk_def, groupRisk_def, groupRisk_def,
      cond_tightnessMeasure_group0, cond_tightnessMeasure_group1,
      integral_dirac, integral_dirac]
    norm_num [tightnessAtom0, tightnessAtom1, observeFeature_def, tightnessTestImp,
      tightnessClassifier]
  have htv0 :
      ProbabilityTheory.probTvDist
        (imputedGroupLaw tightnessMeasure
          (observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2) (fun ω ↦ ω.2.2.2))
          (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) tightnessTrainImp 0)
        (imputedGroupLaw tightnessMeasure
          (observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2) (fun ω ↦ ω.2.2.2))
          (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) tightnessTestImp 0) = 1 := by
    rw [imputedGroupLaw_def, imputedGroupLaw_def, cond_tightnessMeasure_missing_group0,
      Measure.map_dirac, Measure.map_dirac, ProbabilityTheory.probTvDist_dirac_left]
    simp [Measure.real_def, tightnessAtom0, tightnessTrainImp, tightnessTestImp]
  have htv1 :
      ProbabilityTheory.probTvDist
        (imputedGroupLaw tightnessMeasure
          (observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2) (fun ω ↦ ω.2.2.2))
          (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) tightnessTrainImp 1)
        (imputedGroupLaw tightnessMeasure
          (observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2) (fun ω ↦ ω.2.2.2))
          (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) tightnessTestImp 1) = 0 := by
    rw [imputedGroupLaw_def, imputedGroupLaw_def, cond_tightnessMeasure_missing_group1,
      Measure.map_dirac, Measure.map_dirac]
    have heq :
        (tightnessTrainImp (observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2)
            (fun ω ↦ ω.2.2.2) tightnessAtom1), tightnessAtom1.2.2.1) =
          (tightnessTestImp (observeFeature (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.2.1.2)
            (fun ω ↦ ω.2.2.2) tightnessAtom1), tightnessAtom1.2.2.1) := by
      ext <;> norm_num [tightnessAtom1, observeFeature_def, tightnessTrainImp, tightnessTestImp]
    rw [heq, ProbabilityTheory.probTvDist_self]
  refine ⟨?_, ?_, ?_, hp0, hp1, hdisc_train, hdisc_test, ?_⟩
  · intro s
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
      simp [tightnessMeasure, tightnessAtom0, tightnessAtom1]
  · rw [ae_iff]
    simp only [tightnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply, smul_eq_mul, add_eq_zero, mul_eq_zero]
    constructor <;> right <;>
      norm_num [Set.indicator_of_notMem, tightnessAtom0, tightnessAtom1]
  · intro s _
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · rw [isMCAR_def, cond_tightnessMeasure_group0]
      exact indepFun_dirac tightnessAtom0 _ _
    · rw [isMCAR_def, cond_tightnessMeasure_group1]
      exact indepFun_dirac tightnessAtom1 _ _
  · rw [hdisc_train, hp0, hp1, htv0, htv1]
    norm_num

/-- Tightness of the imputation-mismatch upper bound: there exist a probability space
$(\Omega, \mu)$, group/missingness/label random variables $(S, X_{\mathrm{obs}}, X_{\mathrm{ms}},
Y, M)$ with features in $[0, 1]^2$ satisfying group-wise MCAR, a measurable classifier $h$, valid
measurable training and testing imputations $f_{\mathrm{train}}, f_{\mathrm{test}}$, and a
$[0, K]$-bounded measurable loss ($K = 1$, $\ell = \ell_{0\text{-}1}$) satisfying every hypothesis
of `thm2_disc_dif_imp` such that both sides of the upper bound equal $1$. -/
theorem thm2_tightness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X_obs X_ms : Ω → ℝ) (Y S M : Ω → Fin 2)
      (f_train f_test : ℝ × Option ℝ → ℝ × ℝ)
      (h : ℝ × ℝ → Fin 2),
      IsProbabilityMeasure μ ∧
      Measurable X_obs ∧ Measurable X_ms ∧ Measurable Y ∧ Measurable S ∧ Measurable M ∧
      (∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0) ∧
      (∀ᵐ ω ∂μ, (X_obs ω, X_ms ω) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      IsGroupMCAR (fun ω ↦ (X_obs ω, X_ms ω)) S M μ ∧
      IsValidImputation f_train ∧ IsValidImputation f_test ∧
      Measurable f_train ∧ Measurable f_test ∧ Measurable h ∧
      Measurable (Function.uncurry (zeroOneLoss (𝒴 := Fin 2))) ∧
      (∀ y₁ y₂ : Fin 2, 0 ≤ zeroOneLoss y₁ y₂ ∧ zeroOneLoss y₁ y₂ ≤ 1) ∧
      discRisk μ (f_test ∘ observeFeature X_obs X_ms M) Y S zeroOneLoss h = 1 ∧
      discRisk μ (f_train ∘ observeFeature X_obs X_ms M) Y S zeroOneLoss h +
        (1 : ℝ) * (groupMissingProb μ S M 0 *
            ProbabilityTheory.probTvDist
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_train 0)
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_test 0) +
          groupMissingProb μ S M 1 *
            ProbabilityTheory.probTvDist
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_train 1)
              (imputedGroupLaw μ (observeFeature X_obs X_ms M) Y S M f_test 1)) = 1 := by
  obtain ⟨hS_pos, hsupp, hmcar, _, _, _, hdisc_test, hrhs⟩ := thm2_tightness_witness_eq
  refine ⟨Fin 2 × (ℝ × ℝ) × Fin 2 × Fin 2, inferInstance, tightnessMeasure,
    (fun ω ↦ ω.2.1.1), (fun ω ↦ ω.2.1.2), (fun ω ↦ ω.2.2.1), (fun ω ↦ ω.1), (fun ω ↦ ω.2.2.2),
    tightnessTrainImp, tightnessTestImp, tightnessClassifier, inferInstance,
    measurable_fst.comp (measurable_fst.comp measurable_snd),
    measurable_snd.comp (measurable_fst.comp measurable_snd),
    measurable_fst.comp (measurable_snd.comp measurable_snd),
    measurable_fst,
    measurable_snd.comp (measurable_snd.comp measurable_snd),
    hS_pos, hsupp, hmcar,
    isValidImputation_tightnessTrainImp, isValidImputation_tightnessTestImp,
    measurable_tightnessTrainImp, measurable_tightnessTestImp, measurable_tightnessClassifier,
    measurable_of_finite _,
    fun y₁ y₂ ↦ ⟨zeroOneLoss_nonneg y₁ y₂, zeroOneLoss_le_one y₁ y₂⟩,
    hdisc_test, hrhs⟩

end Theorem2Tightness

end Papers.arxiv_2109_10431
