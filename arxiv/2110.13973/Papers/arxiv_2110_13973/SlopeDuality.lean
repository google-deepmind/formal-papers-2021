module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.RateDistortionTheory

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Rate-Distortion Lagrangian Slope Duality and Converse

Formalization of the Lagrangian slope correspondence between the rate-distortion curve
$\mathcal{R}(D)$ and the dual intercept $\mathcal{F}(\beta)$, including unconditional weak duality
in `ℝ≥0∞` and `ℝ`, Csiszár's interior strong `max` duality under strict feasibility ($D > D_{\min}$)
on arbitrary measurable spaces, finite-alphabet `sSup` strong duality for all feasible thresholds,
and the unconditional converse recovering $(D_\beta, \mathcal{R}(D_\beta))$ from any dual minimizer
for `arXiv:2110.13973v1` (*The Value of Information When Deciding What to Learn*, Dilip Arumugam
and Benjamin Van Roy), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.lemma_rd_slope_weak_duality_ennreal`,
  `Papers.arxiv_2110_13973.lemma_rd_slope_weak_duality`.
- `Papers.arxiv_2110_13973.lemma_rd_slope_max_of_strict_feasible`,
  `Papers.arxiv_2110_13973.lemma_rd_slope_sup_fintype`.
- `Papers.arxiv_2110_13973.lemma_rd_slope_converse`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.3 (`Lemma 1`, lines 191–200) & Appendix C (`Lemma 1`, lines 457–490):
  `lemma_rd_slope_weak_duality_ennreal`, `lemma_rd_slope_weak_duality`,
  `lemma_rd_slope_max_of_strict_feasible`, `lemma_rd_slope_sup_fintype`,
  `lemma_rd_slope_converse`.

## Formalization Notes

In Section 2.3 and Appendix C (`Lemma 1` of `arXiv:2110.13973v1`), the forward
identity $\mathcal{R}(D) = \max_{\beta \ge 0} (\mathcal{F}(\beta) - \beta D)$ omits Csiszár's
interior strict-feasibility condition $D > D_{\min}$ (Csiszár 1974, Lemma 1.2): at the boundary
threshold $D = D_{\min}$ the supremum need not be attained by any finite $\beta \ge 0$, and on
infinite target spaces even `sSup` can be strictly smaller than $\mathcal{R}(D_{\min})$. Here we
prove Csiszár's interior `max` identity on arbitrary measurable spaces in
`lemma_rd_slope_max_of_strict_feasible`, the finite-alphabet `sSup` identity for all feasible $D$
in `lemma_rd_slope_sup_fintype`, and the unconditional converse in `lemma_rd_slope_converse`.
Genuine-carrier boundary counterexamples are established in
`Papers/arxiv_2110_13973/SlopeCounterexamples.lean`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

section Lemma1SlopeDuality

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- Extended-nonnegative weak Lagrangian duality for rate-distortion: for any nonnegative
distortion function $d \ge 0$, threshold $D \in \mathbb{R}$, and parameter $\beta \in \mathbb{R}$,
$\mathcal{F}(\beta) \le \mathcal{R}(D) + \mathrm{ofReal}(\beta) \mathrm{ofReal}(D)$ in `ℝ≥0∞`. -/
theorem lemma_rd_slope_weak_duality_ennreal (P_E : Measure Θ) {d : Θ × Ξ → ℝ}
    (hd_nn : ∀ z, 0 ≤ d z) (D β : ℝ) :
    rdDualObjective P_E d β ≤
      measureRateDistortion P_E d D + ENNReal.ofReal β * ENNReal.ofReal D := by
  by_cases htop : measureRateDistortion P_E d D = ⊤; · simp [htop]
  rw [measureRateDistortion_def, ENNReal.iInf_add]
  refine le_iInf fun ρ ↦ ?_
  by_cases hρ : ρ ∈ rdConstrainedSet P_E d D
  · simp only [iInf_pos hρ]
    obtain ⟨hj, hint, hdist⟩ := mem_rdConstrainedSet_iff.mp hρ
    calc rdDualObjective P_E d β
        ≤ InformationTheory.mutualInfo ρ + ENNReal.ofReal β * expectedDistortionENNReal ρ d := by
          rw [rdDualObjective_def]; exact biInf_le _ hj
      _ = InformationTheory.mutualInfo ρ +
            ENNReal.ofReal β * ENNReal.ofReal (expectedDistortionMeasure ρ d) := by
          rw [expectedDistortionENNReal_eq_ofReal hint (Filter.Eventually.of_forall hd_nn)]
      _ ≤ InformationTheory.mutualInfo ρ + ENNReal.ofReal β * ENNReal.ofReal D :=
          add_le_add_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hdist) _) _
  · simp [hρ]

/-- Real-valued weak Lagrangian duality for rate-distortion: for any measure `P_E`, nonnegative
distortion function $d \ge 0$, threshold $D$ with $\mathcal{R}(D) < \infty$, and $\beta \ge 0$,
$\mathcal{F}(\beta) - \beta D \le \mathcal{R}(D)$. -/
theorem lemma_rd_slope_weak_duality (P_E : Measure Θ) {d : Θ × Ξ → ℝ}
    (hd_nn : ∀ z, 0 ≤ d z) {D : ℝ} (hfin : measureRateDistortion P_E d D ≠ ⊤)
    {β : ℝ} (hβ : 0 ≤ β) :
    rdDualObjectiveReal P_E d β - β * D ≤ measureRateDistortionReal P_E d D := by
  have hD_nn : 0 ≤ D := by
    by_contra! hD_neg; apply hfin; rw [measureRateDistortion_def]
    refine iInf₂_eq_top.mpr fun ρ hρ ↦ False.elim ?_
    obtain ⟨hj, _, hle⟩ := mem_rdConstrainedSet_iff.mp hρ
    have _ : IsProbabilityMeasure ρ := (mem_rdJointSet_iff.mp hj).1
    have h0 : 0 ≤ expectedDistortionMeasure ρ d := by
      rw [expectedDistortionMeasure_def]; exact integral_nonneg hd_nn
    linarith
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
    (lemma_rd_slope_weak_duality_ennreal P_E hd_nn D β)
  rw [ENNReal.toReal_add hfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ, ENNReal.toReal_ofReal hD_nn,
    ← rdDualObjectiveReal_def, ← measureRateDistortionReal_def] at htr
  linarith

private lemma klDiv_cond_restrict_le {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set Ω} (hS : MeasurableSet S)
    {p q : ℝ≥0} (hp : (p : ℝ) = (μ S).toReal) (hq : (q : ℝ) = (μ Sᶜ).toReal) (hp0 : p ≠ 0) :
    (p : ℝ≥0∞) * InformationTheory.klDiv (p⁻¹ • μ.restrict S) ν ≤
      InformationTheory.klDiv μ ν + ENNReal.ofReal (-(q : ℝ) * Real.log q + (q : ℝ)) := by
  by_cases htop : InformationTheory.klDiv μ ν = ⊤; · simp [htop]
  have hac : μ ≪ ν := (InformationTheory.klDiv_ne_top_iff.mp htop).1
  have hpq_sum : (p : ℝ) + (q : ℝ) = 1 := by
    rw [hp, hq, ← ENNReal.toReal_add (measure_ne_top μ S) (measure_ne_top μ Sᶜ),
      measure_add_measure_compl hS, measure_univ, ENNReal.toReal_one]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hμSc : μ Sᶜ = 0 := by
      have h0 : (μ Sᶜ).toReal = 0 := hq.symm.trans NNReal.coe_zero
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ Sᶜ)
    have hp1 : p = 1 := Subtype.ext (by simpa using hpq_sum)
    have hrest : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμSc)
    simp [hp1, hrest]
  · have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp0)
    have hq_pos : 0 < (q : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0)
    have hp_le1 : (p : ℝ) ≤ 1 := by linarith
    have hq_le1 : (q : ℝ) ≤ 1 := by linarith
    have hlogp_nn : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le1)
    have hlogq_nn : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1)
    let μ₁ : Measure Ω := p⁻¹ • μ.restrict S
    have hac_S : μ.restrict S ≪ ν := Measure.restrict_le_self.absolutelyContinuous.trans hac
    have hac₁ : μ₁ ≪ ν := by
      rw [show μ₁ = ((p⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.restrict S from Measure.coe_nnreal_smul _ _]
      exact hac_S.smul_left _
    have hrn₁ : μ₁.rnDeriv ν =ᵐ[ν] fun x ↦ ((p⁻¹ : ℝ≥0) : ℝ≥0∞) * S.indicator (μ.rnDeriv ν) x := by
      have hsm : μ₁ = ((p⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.restrict S := Measure.coe_nnreal_smul _ _
      filter_upwards [hsm ▸ Measure.rnDeriv_smul_left_of_ne_top (μ.restrict S) ν
        (r := ((p⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top,
        Measure.rnDeriv_restrict μ ν hS] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hae : ∀ᵐ x ∂ν, (p : ℝ≥0∞) * ENNReal.ofReal (klFun (μ₁.rnDeriv ν x).toReal) ≤
        ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) +
          (S.indicator (fun y ↦ μ.rnDeriv ν y * ENNReal.ofReal (-Real.log p)) x +
            Sᶜ.indicator (fun y ↦ μ.rnDeriv ν y * ENNReal.ofReal (-Real.log q)) x) := by
      filter_upwards [hrn₁, Measure.rnDeriv_lt_top μ ν] with x hx hr_lt
      let r := (μ.rnDeriv ν x).toReal
      have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
      have hr_of : μ.rnDeriv ν x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hr_lt.ne).symm
      rw [hx]
      by_cases hmem : x ∈ S
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), add_zero, ENNReal.toReal_mul,
          ENNReal.coe_toReal, NNReal.coe_inv, inv_mul_eq_div, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul hp_pos.le]
        change ENNReal.ofReal ((p : ℝ) * klFun (r / p)) ≤
          ENNReal.ofReal (klFun r) + μ.rnDeriv ν x * ENNReal.ofReal (-Real.log p)
        rw [hr_of, ← ENNReal.ofReal_mul hr_nn,
          ← ENNReal.ofReal_add (klFun_nonneg hr_nn) (mul_nonneg hr_nn hlogp_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have hr0' : r = 0 := hr0.symm
          simp only [hr0', zero_div, klFun_zero, mul_one, zero_mul, add_zero]
          exact hp_le1
        · have hrp_pos : 0 < r / p := div_pos hr_pos hp_pos
          have hr_ne : r ≠ 0 := hr_pos.ne'
          rw [klFun_apply, klFun_apply, Real.log_div hr_ne hp_pos.ne']
          have halg : (p : ℝ) * (r / p * (Real.log r - Real.log p) + 1 - r / p) =
              (r * Real.log r + 1 - r) + r * (-Real.log p) - (q : ℝ) := by
            field_simp [hp_pos.ne']; linarith
          linarith
      · rw [Set.indicator_of_notMem hmem, mul_zero, ENNReal.toReal_zero, klFun_zero,
          ENNReal.ofReal_one, mul_one, Set.indicator_of_notMem hmem, zero_add,
          Set.indicator_of_mem (Set.mem_compl hmem)]
        change (p : ℝ≥0∞) ≤ ENNReal.ofReal (klFun r) + μ.rnDeriv ν x * ENNReal.ofReal (-Real.log q)
        rw [← ENNReal.ofReal_coe_nnreal, hr_of, ← ENNReal.ofReal_mul hr_nn,
          ← ENNReal.ofReal_add (klFun_nonneg hr_nn) (mul_nonneg hr_nn hlogq_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have hr0' : r = 0 := hr0.symm
          simp only [hr0', klFun_zero, zero_mul, add_zero]
          exact hp_le1
        · have hrq_pos : 0 < r / q := div_pos hr_pos hq_pos
          have hr_ne : r ≠ 0 := hr_pos.ne'
          have hkl_rq : 0 ≤ (q : ℝ) * klFun (r / q) :=
            mul_nonneg hq_pos.le (klFun_nonneg hrq_pos.le)
          rw [klFun_apply, Real.log_div hr_ne hq_pos.ne'] at hkl_rq
          rw [klFun_apply]
          have halg : (q : ℝ) * (r / q * (Real.log r - Real.log q) + 1 - r / q) =
              (r * Real.log r + 1 - r) + r * (-Real.log q) - (p : ℝ) := by
            field_simp [hq_pos.ne']; linarith
          linarith
    have hint_S : ∫⁻ x, S.indicator (fun y ↦ μ.rnDeriv ν y * ENNReal.ofReal (-Real.log p)) x ∂ν =
        ENNReal.ofReal (-(p : ℝ) * Real.log p) := by
      rw [lintegral_indicator hS, lintegral_mul_const _ (Measure.measurable_rnDeriv _ _),
        ← withDensity_apply _ hS, Measure.withDensity_rnDeriv_eq μ ν hac,
        ← ENNReal.ofReal_toReal (measure_ne_top μ S), ← hp, ← ENNReal.ofReal_mul hp_pos.le]
      congr 1; ring
    have hint_Sc : ∫⁻ x, Sᶜ.indicator (fun y ↦ μ.rnDeriv ν y * ENNReal.ofReal (-Real.log q)) x ∂ν =
        ENNReal.ofReal (-(q : ℝ) * Real.log q) := by
      rw [lintegral_indicator hS.compl, lintegral_mul_const _ (Measure.measurable_rnDeriv _ _),
        ← withDensity_apply _ hS.compl, Measure.withDensity_rnDeriv_eq μ ν hac,
        ← ENNReal.ofReal_toReal (measure_ne_top μ Sᶜ), ← hq, ← ENNReal.ofReal_mul hq_pos.le]
      congr 1; ring
    have hplog : -(p : ℝ) * Real.log p ≤ (q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hp_pos) hp_pos.le
      rw [sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne'] at hmul; linarith
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac₁,
      InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, ← lintegral_const_mul _ (by fun_prop)]
    calc ∫⁻ x, (p : ℝ≥0∞) * ENNReal.ofReal (klFun (μ₁.rnDeriv ν x).toReal) ∂ν
        ≤ ∫⁻ x, (ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) +
            (S.indicator (fun y ↦ μ.rnDeriv ν y * ENNReal.ofReal (-Real.log p)) x +
              Sᶜ.indicator (fun y ↦ μ.rnDeriv ν y * ENNReal.ofReal (-Real.log q)) x)) ∂ν :=
          lintegral_mono_ae hae
      _ = (∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν) +
            (ENNReal.ofReal (-(p : ℝ) * Real.log p) + ENNReal.ofReal (-(q : ℝ) * Real.log q)) := by
          rw [lintegral_add_left (by fun_prop),
            lintegral_add_left (Measurable.indicator (by fun_prop) hS), hint_S, hint_Sc]
      _ ≤ (∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν) +
            ENNReal.ofReal (-(q : ℝ) * Real.log q + (q : ℝ)) := by
          refine add_le_add_right ?_ _
          rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)


private lemma rnDeriv_mono_of_le {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ ν : Measure Ω}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [SigmaFinite ν] (hle : μ₁ ≤ μ₂) :
    μ₁.rnDeriv ν ≤ᵐ[ν] μ₂.rnDeriv ν := by
  have hac : μ₁ ≪ μ₂ := hle.absolutelyContinuous
  filter_upwards [(Measure.rnDeriv_mul_rnDeriv (κ := ν) hac).symm,
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (Measure.rnDeriv_le_one_of_le hle)] with x hmul hle1
  rw [hmul, Pi.mul_apply]
  by_cases h0 : μ₂.rnDeriv ν x = 0
  · simp [h0]
  · exact mul_le_of_le_one_left zero_le (hle1 h0)

private lemma klDiv_smul_fitLaw_fst_le {P_E ν_E : Measure Θ} {ρ₀ : Measure (Θ × Ξ)}
    [IsProbabilityMeasure P_E] [IsProbabilityMeasure ν_E] [IsProbabilityMeasure ρ₀]
    (hfst₀ : ρ₀.fst = P_E) (hmi₀ : InformationTheory.mutualInfo ρ₀ ≠ ⊤)
    {q : ℝ≥0} (hq0 : q ≠ 0) (hq1 : q ≤ 1) (hν_le : (q : ℝ≥0∞) • ν_E ≤ P_E) :
    (q : ℝ≥0∞) * InformationTheory.klDiv (ρ₀.fitLaw Prod.fst ν_E) (P_E.prod ρ₀.snd) ≤
      ∫⁻ z, ((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) *
        ENNReal.ofReal (klFun (ρ₀.rnDeriv (P_E.prod ρ₀.snd) z).toReal) ∂(P_E.prod ρ₀.snd) +
      ENNReal.ofReal (-(q : ℝ) * Real.log q + (q : ℝ)) := by
  let π₀ : Measure (Θ × Ξ) := P_E.prod ρ₀.snd
  let τ : Measure (Θ × Ξ) := ρ₀.fitLaw Prod.fst ν_E
  have hν_ac : ν_E ≪ P_E := (Measure.absolutelyContinuous_smul (by simp [hq0])).trans
    hν_le.absolutelyContinuous
  have hν_ac_map : ν_E ≪ ρ₀.map Prod.fst := by change ν_E ≪ ρ₀.fst; rwa [hfst₀]
  have _ : IsFiniteMeasure τ := Measure.isFiniteMeasure_fitLaw (π := ρ₀) (μ := ν_E) measurable_fst
  have hτ_fst : τ.fst = ν_E := Measure.map_fitLaw_of_absolutelyContinuous measurable_fst hν_ac_map
  have _ : IsProbabilityMeasure τ := ⟨by
    rw [← preimage_univ (f := @Prod.fst Θ Ξ), ← Measure.map_apply measurable_fst MeasurableSet.univ]
    change τ.fst univ = 1; rw [hτ_fst, measure_univ]⟩
  have hρ₀_ac : ρ₀ ≪ π₀ := by
    rw [InformationTheory.mutualInfo_def, hfst₀] at hmi₀
    exact (InformationTheory.klDiv_ne_top_iff.mp hmi₀).1
  have hτ_ac : τ ≪ π₀ := Measure.fitLaw_absolutelyContinuous.trans hρ₀_ac
  have hq_pos : 0 < (q : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0)
  have hq_le1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hrn_τ : τ.rnDeriv π₀ =ᵐ[π₀] fun z ↦ ν_E.rnDeriv P_E z.1 * ρ₀.rnDeriv π₀ z := by
    have hrn_fit := Measure.rnDeriv_fitLaw (π := ρ₀) (μ := ν_E) measurable_fst
    have hmap_eq : ρ₀.map Prod.fst = P_E := hfst₀
    rw [hmap_eq] at hrn_fit
    filter_upwards [(Measure.rnDeriv_mul_rnDeriv (κ := π₀)
      (Measure.fitLaw_absolutelyContinuous (π := ρ₀) (f := Prod.fst) (μ := ν_E))).symm,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae π₀ hrn_fit] with z hch hfit
    rw [hch, Pi.mul_apply]
    by_cases hr0 : ρ₀.rnDeriv π₀ z = 0
    · simp [hr0]
    · rw [hfit hr0]
  have hw_le1 : ∀ᵐ z ∂π₀, (q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1 ≤ 1 := by
    have hrn_le : ∀ᵐ e ∂P_E, (q : ℝ≥0∞) * ν_E.rnDeriv P_E e ≤ 1 := by
      filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν_E P_E (r := (q : ℝ≥0∞))
        ENNReal.coe_ne_top, Measure.rnDeriv_le_one_of_le hν_le] with e hsm hl
      rw [hsm, Pi.smul_apply, smul_eq_mul] at hl
      exact hl
    have hπ_fst : π₀.map Prod.fst = P_E := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hrn_map : ∀ᵐ e ∂(π₀.map Prod.fst), (q : ℝ≥0∞) * ν_E.rnDeriv P_E e ≤ 1 := by
      rwa [hπ_fst]
    exact ae_of_ae_map measurable_fst.aemeasurable hrn_map
  have h_ae : ∀ᵐ z ∂π₀, (q : ℝ≥0∞) * ENNReal.ofReal (klFun (τ.rnDeriv π₀ z).toReal) ≤
      ((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) *
        ENNReal.ofReal (klFun (ρ₀.rnDeriv π₀ z).toReal) +
      (((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ρ₀.rnDeriv π₀ z * ENNReal.ofReal (-Real.log q) +
        (q : ℝ≥0∞)) := by
    filter_upwards [hrn_τ, hw_le1, Measure.rnDeriv_lt_top ρ₀ π₀] with z hτz hwz hr_lt
    let v_e := ν_E.rnDeriv P_E z.1
    let r := (ρ₀.rnDeriv π₀ z).toReal
    have hv_lt : v_e < ⊤ := by
      by_contra! htop_v
      have hv_top : v_e = ⊤ := top_le_iff.mp htop_v
      have hmul_top : (q : ℝ≥0∞) * v_e = ⊤ := by
        rw [hv_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hq0)]
      exact ENNReal.one_ne_top (top_le_iff.mp (hmul_top ▸ hwz))
    let w := (q : ℝ) * v_e.toReal
    have hw_nn : 0 ≤ w := by positivity
    have hw_le1_r : w ≤ 1 := by
      have h1 : ENNReal.ofReal w = (q : ℝ≥0∞) * v_e := by
        rw [ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hv_lt.ne]
      exact ENNReal.ofReal_le_one.mp (h1 ▸ hwz)
    have hτ_tr : (τ.rnDeriv π₀ z).toReal = (w / q) * r := by
      rw [hτz, ENNReal.toReal_mul]
      change v_e.toReal * r = ((q : ℝ) * v_e.toReal / (q : ℝ)) * r
      rw [mul_div_cancel_left₀ _ hq_pos.ne']
    have hlhs : (q : ℝ≥0∞) * ENNReal.ofReal (klFun (τ.rnDeriv π₀ z).toReal) =
        ENNReal.ofReal ((q : ℝ) * klFun ((w / q) * r)) := by
      rw [hτ_tr, ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_coe_nnreal]
    have hlog_q_nn : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1)
    have hrhs : ((q : ℝ≥0∞) * v_e) * ENNReal.ofReal (klFun r) +
        (((q : ℝ≥0∞) * v_e) * ρ₀.rnDeriv π₀ z * ENNReal.ofReal (-Real.log q) + (q : ℝ≥0∞)) =
        ENNReal.ofReal (w * klFun r + (w * r * (-Real.log q) + (q : ℝ))) := by
      have hw_of : (q : ℝ≥0∞) * v_e = ENNReal.ofReal w := by
        rw [ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hv_lt.ne]
      have hr_of : ρ₀.rnDeriv π₀ z = ENNReal.ofReal r := (ENNReal.ofReal_toReal hr_lt.ne).symm
      rw [hw_of, hr_of, ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul hw_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hw_nn ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hw_nn ENNReal.toReal_nonneg) hlog_q_nn)
          hq_pos.le,
        ← ENNReal.ofReal_add (mul_nonneg hw_nn (klFun_nonneg ENNReal.toReal_nonneg))
          (by positivity)]
    change (q : ℝ≥0∞) * ENNReal.ofReal (klFun (τ.rnDeriv π₀ z).toReal) ≤
      ((q : ℝ≥0∞) * v_e) * ENNReal.ofReal (klFun r) +
        (((q : ℝ≥0∞) * v_e) * ρ₀.rnDeriv π₀ z * ENNReal.ofReal (-Real.log q) + (q : ℝ≥0∞))
    rw [hlhs, hrhs]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
    · simp [← hw0, klFun_zero]
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · have hr0' : r = 0 := hr0.symm
      simp only [hr0', mul_zero, klFun_zero, zero_mul]
      linarith
    have hwq_pos : 0 < w / q := div_pos hw_pos hq_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    rw [klFun_apply, klFun_apply, Real.log_mul hwq_pos.ne' hr_ne,
      Real.log_div hw_pos.ne' hq_pos.ne']
    have halg : (q : ℝ) * (w / q * r * (Real.log w - Real.log q + Real.log r) + 1 - w / q * r) =
        w * (r * Real.log r + 1 - r) + (w * r * (-Real.log q) + (q : ℝ)) +
          w * r * Real.log w - w := by
      field_simp [hq_pos.ne']
      ring
    have hlog_w : Real.log w ≤ 0 := Real.log_nonpos hw_pos.le hw_le1_r
    have hwr_nn : 0 ≤ w * r := mul_nonneg hw_pos.le hr_pos.le
    have hwr_log : w * r * Real.log w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwr_nn hlog_w
    linarith
  have h_int_wr : ∫⁻ z, (((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ρ₀.rnDeriv π₀ z *
      ENNReal.ofReal (-Real.log q) + (q : ℝ≥0∞)) ∂π₀ =
      ENNReal.ofReal (-(q : ℝ) * Real.log q + (q : ℝ)) := by
    have hm1 : Measurable (fun z : Θ × Ξ ↦ (q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) :=
      measurable_const.mul ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
    have h_wr : ∫⁻ z, ((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ρ₀.rnDeriv π₀ z ∂π₀ = q := by
      have hwd := Measure.withDensity_rnDeriv_eq ρ₀ π₀ hρ₀_ac
      have hl := lintegral_withDensity_eq_lintegral_mul₀ (μ := π₀)
        (Measure.measurable_rnDeriv ρ₀ π₀).aemeasurable hm1.aemeasurable
      rw [hwd] at hl
      calc ∫⁻ z, ((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ρ₀.rnDeriv π₀ z ∂π₀
          = ∫⁻ z, (q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1 ∂ρ₀ := by
            rw [hl]; exact lintegral_congr fun z ↦ mul_comm _ _
        _ = (q : ℝ≥0∞) * ∫⁻ e, ν_E.rnDeriv P_E e ∂P_E := by
            rw [lintegral_const_mul _ (by fun_prop), ← hfst₀]
            congr 1
            exact (lintegral_map (Measure.measurable_rnDeriv _ _) measurable_fst).symm
        _ = q := by rw [Measure.lintegral_rnDeriv hν_ac, measure_univ, mul_one]
    rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ (by fun_prop), h_wr,
      lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul hq_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg hq_pos.le
        (neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1))) hq_pos.le]
    congr 1; ring
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hτ_ac,
    ← lintegral_const_mul _ (by fun_prop)]
  calc ∫⁻ z, (q : ℝ≥0∞) * ENNReal.ofReal (klFun (τ.rnDeriv π₀ z).toReal) ∂π₀
      ≤ ∫⁻ z, (((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) *
          ENNReal.ofReal (klFun (ρ₀.rnDeriv π₀ z).toReal) +
        (((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ρ₀.rnDeriv π₀ z *
          ENNReal.ofReal (-Real.log q) + (q : ℝ≥0∞))) ∂π₀ := lintegral_mono_ae h_ae
    _ = (∫⁻ z, ((q : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) *
          ENNReal.ofReal (klFun (ρ₀.rnDeriv π₀ z).toReal) ∂π₀) +
        ENNReal.ofReal (-(q : ℝ) * Real.log q + (q : ℝ)) := by
      rw [lintegral_add_left (by fun_prop), h_int_wr]

private lemma rd_zero_slope_bound {P_E : Measure Θ} [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {D : ℝ}
    {ρ₀ : Measure (Θ × Ξ)} (hρ₀_mem : ρ₀ ∈ rdJointSet P_E)
    (hρ₀_mi : InformationTheory.mutualInfo ρ₀ ≠ ⊤) (hρ₀_int : Integrable d ρ₀)
    (hflat : ∀ u : ℝ, D ≤ u → measureRateDistortionReal P_E d u = measureRateDistortionReal P_E d D)
    {ρ : Measure (Θ × Ξ)} (hρ_mem : ρ ∈ rdJointSet P_E)
    (hρ_mi : InformationTheory.mutualInfo ρ ≠ ⊤) :
    measureRateDistortionReal P_E d D ≤ (InformationTheory.mutualInfo ρ).toReal := by
  have _ : IsProbabilityMeasure ρ₀ := (mem_rdJointSet_iff.mp hρ₀_mem).1
  have _ : IsProbabilityMeasure ρ := (mem_rdJointSet_iff.mp hρ_mem).1
  have hfst₀ : ρ₀.fst = P_E := (mem_rdJointSet_iff.mp hρ₀_mem).2
  have hfst : ρ.fst = P_E := (mem_rdJointSet_iff.mp hρ_mem).2
  let π₀ : Measure (Θ × Ξ) := P_E.prod ρ₀.snd
  have hρ₀_ac : ρ₀ ≪ π₀ := by
    rw [InformationTheory.mutualInfo_def, hfst₀] at hρ₀_mi
    exact (InformationTheory.klDiv_ne_top_iff.mp hρ₀_mi).1
  let F : Θ × Ξ → ℝ := fun z ↦ klFun (ρ₀.rnDeriv π₀ z).toReal
  have hF_nn (z : Θ × Ξ) : 0 ≤ F z := klFun_nonneg ENNReal.toReal_nonneg
  have hF_int : Integrable F π₀ := by
    rw [InformationTheory.mutualInfo_def, hfst₀] at hρ₀_mi
    exact (integrable_klFun_rnDeriv_iff hρ₀_ac).mpr (InformationTheory.klDiv_ne_top_iff.mp hρ₀_mi).2
  let B : ℕ → Set (Θ × Ξ) := fun n ↦ {z | (n : ℝ) < d z}
  have hB_meas (n : ℕ) : MeasurableSet (B n) := measurableSet_lt measurable_const hd_meas
  have hB_anti : Antitone B := fun m n hmn z (hz : (n : ℝ) < d z) ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hmn) hz
  have hB_inter : (⋂ n : ℕ, B n) = ∅ := by
    ext z; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, Set.mem_ofPred_eq,
      not_lt, B]
    exact exists_nat_ge (d z)
  have htend_B : Tendsto (fun n ↦ (ρ (B n)).toReal) atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top ρ _⟩
    rw [hB_inter, measure_empty] at ht
    exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht).congr fun _ ↦ rfl
  let wseq : ℕ → Θ → ℝ≥0∞ := fun n ↦ (ρ.restrict (B n)).fst.rnDeriv P_E
  have hw_le1 (n : ℕ) : ∀ᵐ e ∂P_E, wseq n e ≤ 1 := by
    have hle : (ρ.restrict (B n)).fst ≤ P_E := by
      rw [← hfst]; exact Measure.map_mono Measure.restrict_le_self measurable_fst
    exact Measure.rnDeriv_le_one_of_le hle
  have hw_anti : ∀ n : ℕ, ∀ᵐ e ∂P_E, wseq (n + 1) e ≤ wseq n e := fun n ↦ by
    have hle : (ρ.restrict (B (n + 1))).fst ≤ (ρ.restrict (B n)).fst :=
      Measure.map_mono (Measure.restrict_mono (hB_anti (Nat.le_succ n)) le_rfl) measurable_fst
    exact rnDeriv_mono_of_le hle
  have hw_int_B (n : ℕ) : ∫ e, (wseq n e).toReal ∂P_E = (ρ (B n)).toReal := by
    have hac : (ρ.restrict (B n)).fst ≪ P_E := by
      rw [← hfst]; exact (Measure.map_mono Measure.restrict_le_self measurable_fst)
        |>.absolutelyContinuous
    rw [Measure.integral_toReal_rnDeriv hac, Measure.real_def, Measure.fst_apply MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  have hw_ae_zero : ∀ᵐ e ∂P_E, Tendsto (fun n ↦ (wseq n e).toReal) atTop (nhds 0) := by
    let w_inf : Θ → ℝ := fun e ↦ ⨅ n : ℕ, (wseq n e).toReal
    have h_anti_ae : ∀ᵐ e ∂P_E, Antitone (fun n ↦ (wseq n e).toReal) := by
      filter_upwards [ae_all_iff.mpr hw_anti, ae_all_iff.mpr hw_le1] with e h1 h2
      exact antitone_nat_of_succ_le (f := fun n ↦ (wseq n e).toReal) fun k ↦
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (h2 k)) (h1 k)
    have h_bdd (e : Θ) : BddBelow (range fun n ↦ (wseq n e).toReal) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have h_tend_inf : ∀ᵐ e ∂P_E, Tendsto (fun n ↦ (wseq n e).toReal) atTop (nhds (w_inf e)) := by
      filter_upwards [h_anti_ae] with e hanti
      exact tendsto_atTop_ciInf hanti (h_bdd e)
    have h_dom : Tendsto (fun n ↦ ∫ e, (wseq n e).toReal ∂P_E) atTop (nhds (∫ e, w_inf e ∂P_E)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ by
          filter_upwards [hw_le1 n] with e he
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using he))
        h_tend_inf
    simp_rw [hw_int_B] at h_dom
    have h_int0 : ∫ e, w_inf e ∂P_E = 0 := tendsto_nhds_unique h_dom htend_B
    have h_inf_nn : ∀ e, 0 ≤ w_inf e := fun e ↦ le_ciInf fun _ ↦ ENNReal.toReal_nonneg
    have h_inf_meas : Measurable w_inf :=
      Measurable.iInf fun _ ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have h_inf_int : Integrable w_inf P_E := by
      refine (integrable_const (1 : ℝ)).mono' h_inf_meas.aestronglyMeasurable ?_
      filter_upwards [hw_le1 0] with e he
      rw [Real.norm_eq_abs, abs_of_nonneg (h_inf_nn e)]
      exact (ciInf_le (h_bdd e) 0).trans
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using he))
    have hw_zero_ae : w_inf =ᵐ[P_E] 0 :=
      (integral_eq_zero_iff_of_nonneg h_inf_nn h_inf_int).mp h_int0
    filter_upwards [h_tend_inf, hw_zero_ae] with e ht hz
    rwa [hz] at ht
  have hπ_fst : π₀.map Prod.fst = P_E := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have htend_F : Tendsto (fun n ↦ ∫ z, (wseq n z.1).toReal * F z ∂π₀) atTop (nhds 0) := by
    have hw_ae_π₀ : ∀ᵐ z ∂π₀, Tendsto (fun n ↦ (wseq n z.1).toReal * F z) atTop (nhds 0) := by
      have hw_map : ∀ᵐ e ∂(π₀.map Prod.fst),
          Tendsto (fun n ↦ (wseq n e).toReal) atTop (nhds 0) := by rwa [hπ_fst]
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hw_map] with z hz
      simpa using hz.mul_const (F z)
    have hw_le1_π₀ (n : ℕ) : ∀ᵐ z ∂π₀, ‖(wseq n z.1).toReal * F z‖ ≤ F z := by
      have h1 : ∀ᵐ e ∂(π₀.map Prod.fst), wseq n e ≤ 1 := by rw [hπ_fst]; exact hw_le1 n
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hF_nn z))]
      exact mul_le_of_le_one_left (hF_nn z)
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hz))
    simpa using tendsto_integral_of_dominated_convergence F
      (fun n ↦ (((Measure.measurable_rnDeriv _ _).comp measurable_fst).ennreal_toReal.mul
        (by fun_prop)).aestronglyMeasurable)
      hF_int hw_le1_π₀ hw_ae_π₀
  have htend_qlog : Tendsto (fun n ↦ 2 * (-(ρ (B n)).toReal * Real.log (ρ (B n)).toReal +
      (ρ (B n)).toReal)) atTop (nhds 0) := by
    have h_nml : Tendsto Real.negMulLog (nhds 0) (nhds 0) := by
      simpa [Real.negMulLog_zero] using (Real.continuous_negMulLog.continuousAt (x := 0)).tendsto
    have h1 : Tendsto (fun n ↦ Real.negMulLog (ρ (B n)).toReal) atTop (nhds 0) :=
      (h_nml.comp htend_B).congr fun _ ↦ rfl
    have h2 : Tendsto (fun n ↦ Real.negMulLog (ρ (B n)).toReal + (ρ (B n)).toReal)
        atTop (nhds 0) := by simpa using h1.add htend_B
    simpa [Real.negMulLog_def] using h2.const_mul 2
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_B) (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htend_F) (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp htend_qlog) (ε / 2) (half_pos hε)
  let N := max N₁ (max N₂ N₃)
  have hq_lt_half : (ρ (B N)).toReal < 1 / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN₁ N (le_max_left _ _)
  have hF_lt : ∫ z, (wseq N z.1).toReal * F z ∂π₀ < ε / 2 := by
    have hnn_int : 0 ≤ ∫ z, (wseq N z.1).toReal * F z ∂π₀ :=
      integral_nonneg fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hF_nn z)
    simpa [Real.dist_eq, abs_of_nonneg hnn_int] using
      hN₂ N ((le_max_left _ _).trans (le_max_right _ _))
  have hqlog_lt : 2 * (-(ρ (B N)).toReal * Real.log (ρ (B N)).toReal +
      (ρ (B N)).toReal) < ε / 2 := by
    have hq_le1 : (ρ (B N)).toReal ≤ 1 := hq_lt_half.le.trans (by norm_num)
    have hnn_ql : 0 ≤ 2 * (-(ρ (B N)).toReal * Real.log (ρ (B N)).toReal +
        (ρ (B N)).toReal) := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (ρ (B N)).toReal) with h0 | hpos
      · simp [← h0]
      · have := Real.log_nonpos hpos.le hq_le1
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le this]
    have h3 := hN₃ N ((le_max_right _ _).trans (le_max_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn_ql] at h3
  let S : Set (Θ × Ξ) := (B N)ᶜ
  have hS_meas : MeasurableSet S := (hB_meas N).compl
  have hSC : Sᶜ = B N := compl_compl (B N)
  let q_r : ℝ := (ρ Sᶜ).toReal
  have hq_eq : q_r = (ρ (B N)).toReal := by dsimp [q_r]; rw [hSC]
  have hq_nn : 0 ≤ q_r := ENNReal.toReal_nonneg
  have hq_le_half : q_r ≤ 1 / 2 := hq_eq ▸ hq_lt_half.le
  have hp_sum : (ρ S).toReal + q_r = 1 := by
    dsimp [q_r]
    rw [← ENNReal.toReal_add (measure_ne_top ρ S) (measure_ne_top ρ Sᶜ),
      measure_add_measure_compl hS_meas, measure_univ, ENNReal.toReal_one]
  have hp_pos : 0 < (ρ S).toReal := by linarith
  have hρS_ne0 : ρ S ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
  let p_nn : ℝ≥0 := ⟨(ρ S).toReal, hp_pos.le⟩
  let q_nn : ℝ≥0 := ⟨q_r, hq_nn⟩
  have hpq : p_nn + q_nn = 1 := Subtype.ext hp_sum
  have hp_ne : p_nn ≠ 0 := fun h ↦ hp_pos.ne' (congrArg NNReal.toReal h)
  let ρ₁ : Measure (Θ × Ξ) := p_nn⁻¹ • ρ.restrict S
  have hp1_mul : p_nn • ρ₁ = ρ.restrict S := by rw [smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
  have _ : IsProbabilityMeasure ρ₁ := ⟨by
    have h1 : (p_nn : ℝ≥0∞) * ρ₁ univ = ρ S := by
      rw [← Measure.coe_nnreal_smul_apply, hp1_mul, Measure.restrict_apply_univ]
    have hp_coe : (p_nn : ℝ≥0∞) = ρ S := by
      rw [ENNReal.coe_nnreal_eq, show (p_nn : ℝ) = (ρ S).toReal from rfl,
        ENNReal.ofReal_toReal (measure_ne_top ρ S)]
    rw [hp_coe] at h1
    exact (ENNReal.mul_eq_left hρS_ne0 (measure_ne_top ρ S)).mp h1⟩
  let ν_E : Measure Θ := if ρ Sᶜ = 0 then P_E else q_nn⁻¹ • (ρ.restrict Sᶜ).fst
  have _ : IsProbabilityMeasure ν_E := by
    dsimp [ν_E]; split_ifs with h0
    · infer_instance
    · refine ⟨?_⟩
      have hq_ne : q_nn ≠ 0 := fun h ↦ h0 ((ENNReal.toReal_eq_zero_iff _).mp
        (congrArg NNReal.toReal h) |>.resolve_right (measure_ne_top ρ Sᶜ))
      have hq_coe : (q_nn : ℝ≥0∞) = ρ Sᶜ := by
        rw [ENNReal.coe_nnreal_eq, show (q_nn : ℝ) = (ρ Sᶜ).toReal from rfl,
          ENNReal.ofReal_toReal (measure_ne_top ρ Sᶜ)]
      rw [Measure.coe_nnreal_smul_apply, Measure.fst_apply MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, ENNReal.coe_inv hq_ne, hq_coe,
        ENNReal.inv_mul_cancel h0 (measure_ne_top ρ Sᶜ)]
  have hq_ν : q_nn • ν_E = (ρ.restrict Sᶜ).fst := by
    dsimp [ν_E]; split_ifs with h0
    · have hq0 : q_nn = 0 := Subtype.ext (by simp [q_nn, q_r, h0])
      simp [hq0, Measure.restrict_eq_zero.mpr h0, Measure.fst]
    · have hq_ne : q_nn ≠ 0 := fun h ↦ h0 ((ENNReal.toReal_eq_zero_iff _).mp
        (congrArg NNReal.toReal h) |>.resolve_right (measure_ne_top ρ Sᶜ))
      rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
  have hν_ac : ν_E ≪ ρ₀.map Prod.fst := by
    change ν_E ≪ ρ₀.fst; rw [hfst₀]; dsimp [ν_E]; split_ifs with h0
    · exact Measure.AbsolutelyContinuous.rfl
    · exact ((Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq hfst)
        |>.absolutelyContinuous.smul_left _
  let τ : Measure (Θ × Ξ) := ρ₀.fitLaw Prod.fst ν_E
  have _ : IsFiniteMeasure τ := Measure.isFiniteMeasure_fitLaw (π := ρ₀) (μ := ν_E) measurable_fst
  have hτ_fst : τ.fst = ν_E := Measure.map_fitLaw_of_absolutelyContinuous measurable_fst hν_ac
  have _ : IsProbabilityMeasure τ := ⟨by
    rw [← preimage_univ (f := @Prod.fst Θ Ξ), ← Measure.map_apply measurable_fst MeasurableSet.univ]
    change τ.fst univ = 1; rw [hτ_fst, measure_univ]⟩
  let σ : Measure (Θ × Ξ) := p_nn • ρ₁ + q_nn • τ
  have _ : IsProbabilityMeasure σ := ⟨by simp [σ, ← ENNReal.coe_add, hpq]⟩
  have hσ_eq : σ = ρ.restrict S + q_nn • τ := by dsimp [σ]; rw [hp1_mul]
  have hσ_fst : σ.fst = P_E := by
    rw [hσ_eq, Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst, ← Measure.fst, hτ_fst, hq_ν,
      Measure.fst, Measure.fst, ← Measure.map_add _ _ measurable_fst,
      Measure.restrict_add_restrict_compl hS_meas, ← Measure.fst, hfst]
  have hν_le : (q_nn : ℝ≥0∞) • ν_E ≤ P_E := by
    rw [Measure.coe_nnreal_smul, hq_ν, ← hfst]
    exact Measure.map_mono Measure.restrict_le_self measurable_fst
  have hqτ_le_ρ₀ : q_nn • τ ≤ ρ₀ := by
    have hfit : τ = ρ₀.withDensity (fun z ↦ ν_E.rnDeriv P_E z.1) := by
      dsimp [τ]; rw [Measure.fitLaw_def]
      change ρ₀.withDensity (fun z ↦ ν_E.rnDeriv ρ₀.fst z.1) = _; rw [hfst₀]
    have hrn_ρ₀ : ∀ᵐ z ∂ρ₀, (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E z.1 ≤ 1 := by
      have hrn_le : ∀ᵐ e ∂P_E, (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E e ≤ 1 := by
        filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν_E P_E (r := (q_nn : ℝ≥0∞))
          ENNReal.coe_ne_top, Measure.rnDeriv_le_one_of_le hν_le] with e hsm hl
        rw [hsm, Pi.smul_apply, smul_eq_mul] at hl
        exact hl
      have hrn_map : ∀ᵐ e ∂(ρ₀.map Prod.fst), (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E e ≤ 1 := by
        change ∀ᵐ e ∂ρ₀.fst, _; rwa [hfst₀]
      exact ae_of_ae_map measurable_fst.aemeasurable hrn_map
    refine Measure.le_iff.mpr fun C hC ↦ ?_
    rw [Measure.coe_nnreal_smul_apply, hfit, withDensity_apply _ hC,
      ← lintegral_const_mul _ (by fun_prop)]
    calc ∫⁻ z in C, (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E z.1 ∂ρ₀
        ≤ ∫⁻ _ in C, (1 : ℝ≥0∞) ∂ρ₀ := lintegral_mono_ae (ae_restrict_of_ae hrn_ρ₀)
      _ = ρ₀ C := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hS_int : Integrable d (ρ.restrict S) := by
    refine Integrable.mono' (integrable_const (N : ℝ)) hd_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hd_nn z)]; exact not_lt.mp hz
  have hσ_int : Integrable d σ :=
    by rw [hσ_eq]; exact hS_int.add_measure (hρ₀_int.mono_measure hqτ_le_ρ₀)
  let Q₂ : Measure Ξ := p_nn • ρ.snd + q_nn • ρ₀.snd
  have _ : IsProbabilityMeasure Q₂ := ⟨by simp [Q₂, ← ENNReal.coe_add, hpq]⟩
  have hkl_σ : InformationTheory.mutualInfo σ ≤
      (p_nn : ℝ≥0∞) * InformationTheory.klDiv ρ₁ (P_E.prod ρ.snd) +
        (q_nn : ℝ≥0∞) * InformationTheory.klDiv τ π₀ := by
    calc InformationTheory.mutualInfo σ
        ≤ InformationTheory.klDiv σ (σ.fst.prod Q₂) :=
          InformationTheory.mutualInfo_le_klDiv_fst_prod σ Q₂
      _ = InformationTheory.klDiv (p_nn • ρ₁ + q_nn • τ)
            (p_nn • (P_E.prod ρ.snd) + q_nn • π₀) := by
          rw [hσ_fst, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
      _ ≤ (p_nn : ℝ≥0∞) * InformationTheory.klDiv ρ₁ (P_E.prod ρ.snd) +
            (q_nn : ℝ≥0∞) * InformationTheory.klDiv τ π₀ :=
          InformationTheory.klDiv_smul_add_smul_le_add hpq
  have hkl1 : (p_nn : ℝ≥0∞) * InformationTheory.klDiv ρ₁ (P_E.prod ρ.snd) ≤
      InformationTheory.mutualInfo ρ + ENNReal.ofReal (-q_r * Real.log q_r + q_r) := by
    rw [mutualInfo_eq_klDiv_of_mem_rdJointSet hρ_mem]
    exact klDiv_cond_restrict_le ρ (P_E.prod ρ.snd) hS_meas (p := p_nn) (q := q_nn)
      rfl rfl hp_ne
  have hkl2 : (q_nn : ℝ≥0∞) * InformationTheory.klDiv τ π₀ ≤
      ENNReal.ofReal ((∫ z, (wseq N z.1).toReal * F z ∂π₀) +
        (-(q_r) * Real.log q_r + q_r)) := by
    rcases eq_or_ne q_nn 0 with hq0 | hq0
    · simp [hq0]
    · have hq_le1 : q_nn ≤ 1 := by exact_mod_cast (hq_le_half.trans (by norm_num))
      have hfit_le := klDiv_smul_fitLaw_fst_le hfst₀ hρ₀_mi hq0 hq_le1 hν_le
      have hw_eq_ae : ∀ᵐ z ∂π₀, (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E z.1 = wseq N z.1 := by
        have h1 : (q_nn : ℝ≥0∞) • ν_E = (ρ.restrict (B N)).fst := by
          rw [Measure.coe_nnreal_smul, hq_ν, hSC]
        have hrn_e : ∀ᵐ e ∂P_E, (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E e = wseq N e := by
          filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν_E P_E (r := (q_nn : ℝ≥0∞))
            ENNReal.coe_ne_top] with e hsm
          rw [← smul_eq_mul, ← Pi.smul_apply, ← hsm, h1]
        have hrn_map : ∀ᵐ e ∂(π₀.map Prod.fst),
            (q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E e = wseq N e := by rwa [hπ_fst]
        exact ae_of_ae_map measurable_fst.aemeasurable hrn_map
      have hint_wF : Integrable (fun z ↦ (wseq N z.1).toReal * F z) π₀ := by
        have h1 : ∀ᵐ e ∂(π₀.map Prod.fst), wseq N e ≤ 1 := by rw [hπ_fst]; exact hw_le1 N
        exact hF_int.mono'
          (((Measure.measurable_rnDeriv _ _).comp measurable_fst).ennreal_toReal.mul
            (by fun_prop)).aestronglyMeasurable
          (by
            filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with z hz
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hF_nn z))]
            exact mul_le_of_le_one_left (hF_nn z)
              (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hz)))
      have hl_eq : ∫⁻ z, ((q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ENNReal.ofReal (F z) ∂π₀ =
          ENNReal.ofReal (∫ z, (wseq N z.1).toReal * F z ∂π₀) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_wF
          (Filter.Eventually.of_forall fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hF_nn z))]
        have h1 : ∀ᵐ e ∂(π₀.map Prod.fst), wseq N e ≤ 1 := by rw [hπ_fst]; exact hw_le1 N
        refine lintegral_congr_ae ?_
        filter_upwards [hw_eq_ae, ae_of_ae_map measurable_fst.aemeasurable h1] with z hzeq hzle
        have hnt : wseq N z.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hzle
        rw [hzeq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt]
      have hq_pos : 0 < q_r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0)
      have hq_le1_r : q_r ≤ 1 := hq_le_half.trans (by norm_num)
      have hnn1 : 0 ≤ ∫ z, (wseq N z.1).toReal * F z ∂π₀ :=
        integral_nonneg fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hF_nn z)
      have hnn2 : 0 ≤ -q_r * Real.log q_r + q_r := by
        have := Real.log_nonpos hq_pos.le hq_le1_r
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hq_pos.le this]
      calc (q_nn : ℝ≥0∞) * InformationTheory.klDiv τ π₀
          ≤ ∫⁻ z, ((q_nn : ℝ≥0∞) * ν_E.rnDeriv P_E z.1) * ENNReal.ofReal (F z) ∂π₀ +
              ENNReal.ofReal (-q_r * Real.log q_r + q_r) := hfit_le
        _ = ENNReal.ofReal ((∫ z, (wseq N z.1).toReal * F z ∂π₀) +
              (-q_r * Real.log q_r + q_r)) := by
            rw [hl_eq, ENNReal.ofReal_add hnn1 hnn2]
  have hnn1_tot : 0 ≤ ∫ z, (wseq N z.1).toReal * F z ∂π₀ :=
    integral_nonneg fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hF_nn z)
  have hnn2_tot : 0 ≤ -q_r * Real.log q_r + q_r := by
    rcases eq_or_lt_of_le hq_nn with h0 | hpos
    · simp [← h0]
    · have := Real.log_nonpos hpos.le (hq_le_half.trans (by norm_num))
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le this]
  have hnn_rhs : 0 ≤ (-q_r * Real.log q_r + q_r) +
      ((∫ z, (wseq N z.1).toReal * F z ∂π₀) + (-q_r * Real.log q_r + q_r)) := by linarith
  have hkl_tot : InformationTheory.mutualInfo σ ≤
      InformationTheory.mutualInfo ρ + ENNReal.ofReal
        ((-q_r * Real.log q_r + q_r) +
          ((∫ z, (wseq N z.1).toReal * F z ∂π₀) + (-q_r * Real.log q_r + q_r))) := by
    calc InformationTheory.mutualInfo σ
        ≤ (InformationTheory.mutualInfo ρ + ENNReal.ofReal (-q_r * Real.log q_r + q_r)) +
            ENNReal.ofReal ((∫ z, (wseq N z.1).toReal * F z ∂π₀) +
              (-q_r * Real.log q_r + q_r)) := hkl_σ.trans (add_le_add hkl1 hkl2)
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add hnn2_tot (add_nonneg hnn1_tot hnn2_tot)]
  have hrhs_fin : InformationTheory.mutualInfo ρ + ENNReal.ofReal
      ((-q_r * Real.log q_r + q_r) +
        ((∫ z, (wseq N z.1).toReal * F z ∂π₀) + (-q_r * Real.log q_r + q_r))) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hρ_mi, ENNReal.ofReal_ne_top⟩
  have hσ_mi_fin : InformationTheory.mutualInfo σ ≠ ⊤ := ne_top_of_le_ne_top hrhs_fin hkl_tot
  let D' := max D (expectedDistortionMeasure σ d)
  have hRD_le_σ : measureRateDistortionReal P_E d D ≤ (InformationTheory.mutualInfo σ).toReal := by
    rw [← hflat D' (le_max_left _ _), measureRateDistortionReal_def]
    refine ENNReal.toReal_mono hσ_mi_fin ?_
    rw [measureRateDistortion_def]
    exact biInf_le _ (mem_rdConstrainedSet_iff.mpr
      ⟨mem_rdJointSet_iff.mpr ⟨inferInstance, hσ_fst⟩, hσ_int, le_max_right _ _⟩)
  have htr_tot := ENNReal.toReal_mono hrhs_fin hkl_tot
  rw [ENNReal.toReal_add hρ_mi ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn_rhs] at htr_tot
  rw [← hq_eq] at hqlog_lt
  linarith

/-- Csiszár's interior strong Lagrangian slope duality: on arbitrary measurable spaces, if `P_E` is
a probability measure, $d \ge 0$ is measurable, and $D$ is strictly feasible ($\exists \rho_0 \in
\Lambda$ with $\mathbb{I}(\rho_0) < \infty$, $d \in L^1(\rho_0)$, and $\mathbb{E}_{\rho_0}[d] <
D$), then $\mathcal{R}(D) = \max_{\beta \ge 0} (\mathcal{F}(\beta) - \beta D)$ is attained by a
slope $\beta_D \ge 0$ supporting $\mathcal{R}$ globally on its finite domain. -/
theorem lemma_rd_slope_max_of_strict_feasible {P_E : Measure Θ} [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {D : ℝ}
    (hstrict : ∃ ρ₀ ∈ rdJointSet P_E, InformationTheory.mutualInfo ρ₀ ≠ ⊤ ∧
      Integrable d ρ₀ ∧ expectedDistortionMeasure ρ₀ d < D) :
    IsGreatest {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualObjectiveReal P_E d β - β * D}
        (measureRateDistortionReal P_E d D) ∧
      ∃ β_D : ℝ, 0 ≤ β_D ∧
        (∀ D' : ℝ, measureRateDistortion P_E d D' ≠ ⊤ →
          measureRateDistortionReal P_E d D + β_D * D ≤
            measureRateDistortionReal P_E d D' + β_D * D') ∧
        rdDualObjectiveReal P_E d β_D = measureRateDistortionReal P_E d D + β_D * D := by
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_mi, hρ₀_int, hD₀_lt⟩ := hstrict
  let D₀ := expectedDistortionMeasure ρ₀ d
  let U : Set ℝ := {u : ℝ | measureRateDistortion P_E d u ≠ ⊤}
  let R : ℝ → ℝ := measureRateDistortionReal P_E d
  have hD₀_U : D₀ ∈ U := by
    refine ne_top_of_le_ne_top hρ₀_mi ?_
    rw [measureRateDistortion_def]
    exact biInf_le _ (mem_rdConstrainedSet_iff.mpr ⟨hρ₀_mem, hρ₀_int, le_rfl⟩)
  have hU_up {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hle : u₁ ≤ u₂) : u₂ ∈ U :=
    ne_top_of_le_ne_top hu₁ (measureRateDistortion_anti P_E d hle)
  have hD_U : D ∈ U := hU_up hD₀_U hD₀_lt.le
  have hconv := convexOn_measureRateDistortionReal P_E d
  let S_sec : Set ℝ := {s : ℝ | ∃ D₂ : ℝ, D < D₂ ∧ s = (R D₂ - R D) / (D₂ - D)}
  have hS_ne : S_sec.Nonempty := ⟨(R (D + 1) - R D) / ((D + 1) - D), D + 1, by linarith, rfl⟩
  have hS_bdd : BddBelow S_sec := by
    refine ⟨(R D - R D₀) / (D - D₀), ?_⟩
    rintro _ ⟨D₂, hD₂, rfl⟩
    exact hconv.slope_mono_adjacent hD₀_U (hU_up hD_U hD₂.le) hD₀_lt hD₂
  let S_right : ℝ := sInf S_sec
  have hS_nonpos : S_right ≤ 0 := by
    refine (csInf_le hS_bdd ⟨D + 1, by linarith, rfl⟩).trans ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (measureRateDistortionReal_anti hD_U (by linarith))) (by linarith)
  let β_D : ℝ := -S_right
  have hβ_nn : 0 ≤ β_D := neg_nonneg.mpr hS_nonpos
  have hsupp : ∀ D' : ℝ, D' ∈ U → R D + β_D * D ≤ R D' + β_D * D' := by
    intro D' hD'
    rcases lt_trichotomy D' D with hlt | rfl | hgt
    · have hle_inf : (R D - R D') / (D - D') ≤ S_right :=
        le_csInf hS_ne fun _ ⟨D₂, hD₂, hrfl⟩ ↦ hrfl ▸
          hconv.slope_mono_adjacent hD' (hU_up hD_U hD₂.le) hlt hD₂
      have hmul := mul_le_mul_of_nonneg_right hle_inf (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
      dsimp [β_D]; nlinarith
    · exact le_rfl
    · have hle_sec : S_right ≤ (R D' - R D) / (D' - D) := csInf_le hS_bdd ⟨D', hgt, rfl⟩
      have hmul := mul_le_mul_of_nonneg_right hle_sec (sub_pos.mpr hgt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
      dsimp [β_D]; nlinarith
  have hD_pos : 0 < D := by
    have _ : IsProbabilityMeasure ρ₀ := (mem_rdJointSet_iff.mp hρ₀_mem).1
    have h0 : 0 ≤ D₀ := by
      dsimp [D₀]; rw [expectedDistortionMeasure_def]; exact integral_nonneg hd_nn
    exact h0.trans_lt hD₀_lt
  have hdual_ge : ENNReal.ofReal (R D + β_D * D) ≤ rdDualObjective P_E d β_D := by
    rw [rdDualObjective_def]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    by_cases hmi : InformationTheory.mutualInfo ρ = ⊤; · simp [hmi]
    rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
    · have hβ0' : β_D = 0 := hβ0.symm
      rw [hβ0', zero_mul, add_zero, ENNReal.ofReal_zero, zero_mul, add_zero]
      have hflat : ∀ u : ℝ, D ≤ u → R u = R D := fun u hu ↦ by
        have h1 := measureRateDistortionReal_anti hD_U hu
        have h2 := hsupp u (hU_up hD_U hu)
        rw [hβ0', zero_mul, zero_mul, add_zero, add_zero] at h2
        linarith
      rw [← ENNReal.ofReal_toReal hmi]
      exact ENNReal.ofReal_le_ofReal
        (rd_zero_slope_bound hd_meas hd_nn hρ₀_mem hρ₀_mi hρ₀_int hflat hρ hmi)
    · by_cases hdist_top : expectedDistortionENNReal ρ d = ⊤
      · have hne0 : ENNReal.ofReal β_D ≠ 0 := (ENNReal.ofReal_pos.mpr hβ_pos).ne'
        simp [hdist_top, ENNReal.mul_top hne0]
      have hint : Integrable d ρ := by
        rw [expectedDistortionENNReal_def] at hdist_top
        exact (lintegral_ofReal_ne_top_iff_integrable hd_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall hd_nn)).mp hdist_top
      let D' := expectedDistortionMeasure ρ d
      have hρ_feas : ρ ∈ rdConstrainedSet P_E d D' :=
        mem_rdConstrainedSet_iff.mpr ⟨hρ, hint, le_rfl⟩
      have hD'_U : D' ∈ U := ne_top_of_le_ne_top hmi
        (by rw [measureRateDistortion_def]; exact biInf_le _ hρ_feas)
      have hR_le : R D' ≤ (InformationTheory.mutualInfo ρ).toReal := by
        dsimp [R]; rw [measureRateDistortionReal_def]
        exact ENNReal.toReal_mono hmi (by rw [measureRateDistortion_def]; exact biInf_le _ hρ_feas)
      have _ : IsProbabilityMeasure ρ := (mem_rdJointSet_iff.mp hρ).1
      have hD'_nn : 0 ≤ D' := by
        dsimp [D']; rw [expectedDistortionMeasure_def]; exact integral_nonneg hd_nn
      rw [expectedDistortionENNReal_eq_ofReal hint (Filter.Eventually.of_forall hd_nn),
        ← ENNReal.ofReal_toReal hmi, ← ENNReal.ofReal_mul hβ_nn,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hβ_nn hD'_nn)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hsupp D' hD'_U])
  have hdual_fin : rdDualObjective P_E d β_D ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨hD_U, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
      (lemma_rd_slope_weak_duality_ennreal P_E hd_nn D β_D)
  have hdual_eq : rdDualObjectiveReal P_E d β_D = R D + β_D * D := by
    have h1 := lemma_rd_slope_weak_duality P_E hd_nn hD_U hβ_nn
    have h2 := ENNReal.toReal_mono hdual_fin hdual_ge
    rw [ENNReal.toReal_ofReal (add_nonneg (measureRateDistortionReal_nonneg P_E d D)
      (mul_nonneg hβ_nn hD_pos.le)), ← rdDualObjectiveReal_def] at h2
    linarith
  refine ⟨⟨⟨β_D, hβ_nn, by linarith⟩, ?_⟩, β_D, hβ_nn, hsupp, hdual_eq⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact lemma_rd_slope_weak_duality P_E hd_nn hD_U hβ

/-- Finite-alphabet supremum strong duality: on finite measurable singleton alphabets, for any
feasible threshold $D$ and nonnegative distortion $d \ge 0$,
$\mathcal{R}(D) = \sup_{\beta \ge 0} (\mathcal{F}(\beta) - \beta D)$. -/
theorem lemma_rd_slope_sup_fintype [Fintype Θ] [MeasurableSingletonClass Θ] [Fintype Ξ]
    [MeasurableSingletonClass Ξ] (p : PMF Θ) {d : Θ → Ξ → ℝ} (hd : ∀ e x, 0 ≤ d e x) {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    measureRateDistortionReal p.toMeasure (fun z ↦ d z.1 z.2) D =
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧
        v = rdDualObjectiveReal p.toMeasure (fun z ↦ d z.1 z.2) β - β * D} := by
  obtain ⟨W₀, _⟩ := id hfeas
  obtain ⟨e₀, _⟩ := p.support_nonempty; obtain ⟨x₀, _⟩ := (W₀ e₀).support_nonempty
  have : Nonempty Ξ := ⟨x₀⟩
  rw [measureRateDistortionReal_toMeasure_eq_rateDistortion p d hfeas,
    rateDistortion_eq_iSup_dual hfeas]
  congr 1; ext v
  exact exists_congr fun β ↦ and_congr_right fun hβ ↦ by
    rw [rdDualObjectiveReal_toMeasure_eq_rdDualInf p hd hβ]

/-- Unconditional converse of rate-distortion slope duality: on arbitrary measurable spaces, if
$\rho_\star \in \Lambda$ has $\mathbb{I}(\rho_\star) < \infty$, $d \in L^1(\rho_\star)$, and
attains $\mathcal{F}(\beta)$ for $\beta \ge 0$, then setting $D_\beta := \mathbb{E}_{\rho_\star}[d]$
gives $\mathcal{R}(D_\beta) = \mathbb{I}(\rho_\star)$, $\mathcal{F}(\beta) = \mathcal{R}(D_\beta) +
\beta D_\beta$, and $\beta$ attains $\max_{\beta' \ge 0} (\mathcal{F}(\beta') - \beta' D_\beta) =
\mathcal{R}(D_\beta)$. -/
theorem lemma_rd_slope_converse {P_E : Measure Θ} {d : Θ × Ξ → ℝ} (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) {ρ_star : Measure (Θ × Ξ)} (hρ_mem : ρ_star ∈ rdJointSet P_E)
    (hρ_mi : InformationTheory.mutualInfo ρ_star ≠ ⊤) (hρ_int : Integrable d ρ_star)
    (hρ_min : InformationTheory.mutualInfo ρ_star +
      ENNReal.ofReal β * expectedDistortionENNReal ρ_star d = rdDualObjective P_E d β) :
    let D_β := expectedDistortionMeasure ρ_star d
    measureRateDistortionReal P_E d D_β = (InformationTheory.mutualInfo ρ_star).toReal ∧
      rdDualObjectiveReal P_E d β = measureRateDistortionReal P_E d D_β + β * D_β ∧
      IsGreatest {v : ℝ | ∃ β' : ℝ, 0 ≤ β' ∧ v = rdDualObjectiveReal P_E d β' - β' * D_β}
        (measureRateDistortionReal P_E d D_β) := by
  intro D_β
  have _ : IsProbabilityMeasure ρ_star := (mem_rdJointSet_iff.mp hρ_mem).1
  have hD_nn : 0 ≤ D_β := by
    dsimp [D_β]; rw [expectedDistortionMeasure_def]; exact integral_nonneg hd_nn
  have hfeas : ρ_star ∈ rdConstrainedSet P_E d D_β :=
    mem_rdConstrainedSet_iff.mpr ⟨hρ_mem, hρ_int, le_rfl⟩
  have hRD_le : measureRateDistortion P_E d D_β ≤ InformationTheory.mutualInfo ρ_star := by
    rw [measureRateDistortion_def]; exact biInf_le _ hfeas
  have hRD_fin : measureRateDistortion P_E d D_β ≠ ⊤ := ne_top_of_le_ne_top hρ_mi hRD_le
  have hF_eq : rdDualObjectiveReal P_E d β =
      (InformationTheory.mutualInfo ρ_star).toReal + β * D_β := by
    have hlhs : InformationTheory.mutualInfo ρ_star +
        ENNReal.ofReal β * expectedDistortionENNReal ρ_star d =
        ENNReal.ofReal ((InformationTheory.mutualInfo ρ_star).toReal + β * D_β) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hβ hD_nn),
        ENNReal.ofReal_toReal hρ_mi, ENNReal.ofReal_mul hβ,
        expectedDistortionENNReal_eq_ofReal hρ_int (Filter.Eventually.of_forall hd_nn)]
    rw [rdDualObjectiveReal_def, ← hρ_min, hlhs,
      ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hβ hD_nn))]
  have hweak := lemma_rd_slope_weak_duality P_E hd_nn hRD_fin hβ
  have hRD_tr_le : measureRateDistortionReal P_E d D_β ≤
      (InformationTheory.mutualInfo ρ_star).toReal := by
    rw [measureRateDistortionReal_def]; exact ENNReal.toReal_mono hρ_mi hRD_le
  have hRD_eq : measureRateDistortionReal P_E d D_β =
      (InformationTheory.mutualInfo ρ_star).toReal := by linarith
  refine ⟨hRD_eq, by linarith, ⟨β, hβ, by linarith⟩, ?_⟩
  rintro _ ⟨β', hβ', rfl⟩
  exact lemma_rd_slope_weak_duality P_E hd_nn hRD_fin hβ'

end Lemma1SlopeDuality

end Papers.arxiv_2110_13973

end

end
