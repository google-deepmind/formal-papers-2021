module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03783.Defs
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonMetric

import PaperLib.InformationTheory.KullbackLeibler.AlphaJensenShannon
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Pointwise Latent Test Error Bounds (`arXiv:2106.03783v2`)

This module formalizes Proposition 3 (`prop:uebound`) of Federici, Tomioka, and Forré,
*"An Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`), including
a Case-1 counterexample to the literal global-$\alpha$ statement and sharp pointwise and
zero-latent-covariate-shift repairs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_03783.pointwiseSelectionMinWeight`,
  `Papers.arxiv_2106_03783.jensenShannonDiv_le_half_klDiv`,
  `Papers.arxiv_2106_03783.two_mul_jensenShannonDiv_le_add_klDiv`,
  `Papers.arxiv_2106_03783.two_mul_selectionMinWeight_mul_jensenShannonDiv_le_mutualInfoRV`:
  local weight $\alpha_z := \min\{p(t = 0 \mid z), p(t = 1 \mid z)\}$ and core inequalities for
  Proposition 3.
* `Papers.arxiv_2106_03783.prop_uebound_literal_counterexample`,
  `Papers.arxiv_2106_03783.prop_uebound_literal_counterexample_enc`,
  `Papers.arxiv_2106_03783.prop_uebound_ae`, `Papers.arxiv_2106_03783.prop_uebound_ae_real`,
  `Papers.arxiv_2106_03783.prop_uebound_pointwise`,
  `Papers.arxiv_2106_03783.prop_uebound_pointwise_real`,
  `Papers.arxiv_2106_03783.prop_uebound_of_indepFun`,
  `Papers.arxiv_2106_03783.prop_uebound_of_indepFun_real`: refutation of global-$\alpha$
  Proposition 3 and sharp pointwise repairs (+ recovery under $Z \perp_P T$).

## Source correspondence

* Section 2.1 (`sections/neurips/framework.tex:85-100`) & Appendix B.3
  (`sections/neurips/appendix.tex:100-138`): Proposition 3 (`prop:uebound`).

## Formalization notes

* Case-1 discrepancy in Proposition 3 (`framework.tex:88-94`, `appendix.tex:105`): refuted by
  `prop_uebound_literal_counterexample` and `prop_uebound_literal_counterexample_enc`;
  repaired by `prop_uebound_pointwise`, `prop_uebound_ae`, and `prop_uebound_of_indepFun`.
  See `DivergenceInequalities.lean` for Appendix B.4 notes and `## Formalization Notes` in
  `README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Pointwise Proposition 3 (`prop:uebound`) -/

section PointwiseUEBound

section CoreInequalities

/-- **Pointwise minimum selection weight** at latent value `z`:
$\alpha_z := \min\{p(t = 0 \mid z), p(t = 1 \mid z)\} \in [0, 1/2]$. -/
def pointwiseSelectionMinWeight {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (Z : Ω → ζ) (T : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P] (z : ζ) : ℝ≥0∞ :=
  min (condDistrib T Z P z {false}) (condDistrib T Z P z {true})

/-- Definitional unfolding of `pointwiseSelectionMinWeight`. -/
theorem pointwiseSelectionMinWeight_def {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (Z : Ω → ζ) (T : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P] (z : ζ) :
    pointwiseSelectionMinWeight Z T P z =
      min (condDistrib T Z P z {false}) (condDistrib T Z P z {true}) := by rfl

/-- `pointwiseSelectionMinWeight` is always at most `2⁻¹`. -/
theorem pointwiseSelectionMinWeight_le_half {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (Z : Ω → ζ) (T : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P] (z : ζ) :
    pointwiseSelectionMinWeight Z T P z ≤ (2⁻¹ : ℝ≥0∞) := by
  have h2 : 2 * pointwiseSelectionMinWeight Z T P z ≤ 1 := by
    rw [two_mul, ← measure_preimage_false_add_true (P := condDistrib T Z P z) measurable_id,
      pointwiseSelectionMinWeight_def]
    exact add_le_add (min_le_left _ _) (min_le_right _ _)
  calc pointwiseSelectionMinWeight Z T P z
      = 2⁻¹ * (2 * pointwiseSelectionMinWeight Z T P z) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2⁻¹ * 1 := by gcongr
    _ = 2⁻¹ := mul_one _

/-- `pointwiseSelectionMinWeight` is always finite. -/
theorem pointwiseSelectionMinWeight_ne_top {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (Z : Ω → ζ) (T : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P] (z : ζ) :
    pointwiseSelectionMinWeight Z T P z ≠ ∞ :=
  ne_top_of_le_ne_top (by norm_num) (pointwiseSelectionMinWeight_le_half Z T P z)

/-- `0 < pointwiseSelectionMinWeight Z T P z` iff both conditional selection masses at `z` are
strictly positive. -/
theorem pointwiseSelectionMinWeight_pos_iff {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (Z : Ω → ζ) (T : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P] (z : ζ) :
    0 < pointwiseSelectionMinWeight Z T P z ↔
      0 < condDistrib T Z P z {false} ∧ 0 < condDistrib T Z P z {true} := by
  rw [pointwiseSelectionMinWeight_def, lt_min_iff]

/-- Equation (`eq:theq_3`) from Appendix B.3:
$D_{\mathrm{JS}}(\mu, \nu) \le \frac{1}{2} \mathrm{KL}(\mu \Vert \nu)$. -/
theorem jensenShannonDiv_le_half_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≤ (2⁻¹ : ℝ≥0∞) * klDiv μ ν := by
  rw [← alphaJensenShannonDiv_half]
  refine (alphaJensenShannonDiv_le_mul_klDiv (by norm_num) (by norm_num)).trans_eq ?_
  rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-- Key binary-mixture inequality (`eq:theq_1` core): for any probability measures `P₀`, `P₁`, `M`
on `β`, $2\,D_{\mathrm{JS}}(P_0, P_1) \le \mathrm{KL}(P_0 \Vert M) + \mathrm{KL}(P_1 \Vert M)$. -/
theorem two_mul_jensenShannonDiv_le_add_klDiv {β : Type*} [MeasurableSpace β]
    (P₀ P₁ M : Measure β)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [IsProbabilityMeasure M] :
    2 * jensenShannonDiv P₀ P₁ ≤ klDiv P₀ M + klDiv P₁ M := by
  let κ : Kernel Bool β :=
    Kernel.piecewise (measurableSet_singleton true) (Kernel.const Bool P₁) (Kernel.const Bool P₀)
  have hκf : κ false = P₀ := by simp [κ, Kernel.piecewise_apply]
  have hκt : κ true = P₁ := by simp [κ, Kernel.piecewise_apply]
  let ρ : Measure (Bool × β) := uniformBoolMeasure ⊗ₘ κ
  have hρ_fst : ρ.fst = uniformBoolMeasure := Measure.fst_compProd uniformBoolMeasure κ
  have hρ_snd : ρ.snd = (2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁ := by
    ext s hs
    rw [Measure.snd_compProd, Measure.bind_apply hs κ.aemeasurable, uniformBoolMeasure_def,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, hκf, hκt, add_apply, smul_apply, smul_apply]
  have hkl_prod (ν : Measure β) [IsFiniteMeasure ν] : klDiv ρ (ρ.fst.prod ν) =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P₀ ν + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P₁ ν := by
    rw [hρ_fst, show ρ = uniformBoolMeasure ⊗ₘ κ from rfl, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right]
    simp_rw [Kernel.const_apply]
    rw [uniformBoolMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, hκf, hκt,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  have hgold := klDiv_fst_prod_eq_mutualInfo_add ρ M
  rw [hkl_prod M, mutualInfo_def, hkl_prod ρ.snd, hρ_snd, ← jensenShannonDiv_def] at hgold
  have hhalf : jensenShannonDiv P₀ P₁ ≤
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P₀ M + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P₁ M :=
    le_self_add.trans_eq hgold.symm
  have h2 : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc 2 * jensenShannonDiv P₀ P₁
      ≤ 2 * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P₀ M + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P₁ M) := by
        gcongr
    _ = klDiv P₀ M + klDiv P₁ M := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, h2, one_mul, one_mul]

private lemma map_pair_bool_eq_compProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {Y : Ω → β} {T : Ω → Bool} {Q : Measure Ω} [IsFiniteMeasure Q]
    (hY : Measurable Y) (hT : Measurable T) :
    let κ : Kernel Bool β := Kernel.piecewise (measurableSet_singleton true)
      (Kernel.const Bool ((trainMeasure T Q).map Y))
      (Kernel.const Bool ((testMeasure T Q).map Y))
    Q.map (fun ω ↦ (T ω, Y ω)) = (Q.map T) ⊗ₘ κ := by
  classical
  intro κ
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.compProd_apply (hs.prod ht), Measure.map_apply (hT.prodMk hY) (hs.prod ht)]
  have hfun : (fun a : Bool ↦ κ a (Prod.mk a ⁻¹' (s ×ˢ t))) = s.indicator fun a ↦ κ a t := by
    ext a; by_cases ha : a ∈ s <;> simp [ha, Set.indicator]
  rw [hfun, lintegral_map ((Kernel.measurable_coe κ ht).indicator hs) hT]
  have hsplit : (fun ω ↦ s.indicator (fun a ↦ κ a t) (T ω)) = fun ω ↦
      (T ⁻¹' {false} ∩ T ⁻¹' s).indicator (fun _ ↦ (testMeasure T Q).map Y t) ω +
      (T ⁻¹' {true} ∩ T ⁻¹' s).indicator (fun _ ↦ (trainMeasure T Q).map Y t) ω := by
    ext ω; cases hTω : T ω <;> simp [Set.indicator, hTω, κ, Kernel.piecewise_apply]
  have hterm (b : Bool) (μb : Measure Ω) (hμb : μb = ProbabilityTheory.cond Q (T ⁻¹' {b})) :
      ∫⁻ ω, (T ⁻¹' {b} ∩ T ⁻¹' s).indicator (fun _ ↦ μb.map Y t) ω ∂Q =
        Q (T ⁻¹' {b} ∩ T ⁻¹' s ∩ Y ⁻¹' t) := by
    rw [lintegral_indicator_const ((hT (measurableSet_singleton b)).inter (hT hs))]
    by_cases hq0 : Q (T ⁻¹' {b}) = 0
    · rw [measure_mono_null Set.inter_subset_left hq0, mul_zero,
        measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_left) hq0]
    · rw [Measure.map_apply hY ht, hμb, cond_apply (hT (measurableSet_singleton b))]
      by_cases hb : b ∈ s
      · have hinter : T ⁻¹' {b} ∩ T ⁻¹' s = T ⁻¹' {b} :=
          Set.inter_eq_left.mpr fun ω hω ↦ by
            have hTb : T ω = b := hω
            change T ω ∈ s; rwa [hTb]
        rw [hinter, mul_assoc, mul_comm (Q (T ⁻¹' {b} ∩ Y ⁻¹' t)), ← mul_assoc,
          ENNReal.inv_mul_cancel hq0 (measure_ne_top Q _), one_mul]
      · have hempty : T ⁻¹' {b} ∩ T ⁻¹' s = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨h1, h2⟩ ↦ by
            have hTb : T ω = b := h1
            have hmem : T ω ∈ s := h2
            rw [hTb] at hmem; exact hb hmem
        rw [hempty, measure_empty, mul_zero, Set.empty_inter, measure_empty]
  have hdisj : Disjoint (T ⁻¹' {false} ∩ T ⁻¹' s ∩ Y ⁻¹' t)
      (T ⁻¹' {true} ∩ T ⁻¹' s ∩ Y ⁻¹' t) :=
    Set.disjoint_iff.2 fun _ ⟨⟨⟨h1, _⟩, _⟩, ⟨⟨h2, _⟩, _⟩⟩ ↦ Bool.false_ne_true (h1.symm.trans h2)
  rw [hsplit, lintegral_add_left (measurable_const.indicator
      ((hT (measurableSet_singleton false)).inter (hT hs))),
    hterm false _ (testMeasure_def T Q), hterm true _ (trainMeasure_def T Q),
    ← measure_union hdisj (((hT (measurableSet_singleton true)).inter (hT hs)).inter (hY ht)),
    show T ⁻¹' {false} ∩ T ⁻¹' s ∩ Y ⁻¹' t ∪ T ⁻¹' {true} ∩ T ⁻¹' s ∩ Y ⁻¹' t =
      (fun ω ↦ (T ω, Y ω)) ⁻¹' (s ×ˢ t) from by ext ω; cases hTω : T ω <;> simp [hTω]]

private lemma cond_bool_congr_ae {Ω : Type*} [MeasurableSpace Ω] {T T' : Ω → Bool}
    {P : Measure Ω} (b : Bool) (h : T =ᵐ[P] T') :
    ProbabilityTheory.cond P (T ⁻¹' {b}) = ProbabilityTheory.cond P (T' ⁻¹' {b}) := by
  have hs : T ⁻¹' {b} =ᵐ[P] T' ⁻¹' {b} := h.mono fun ω hω ↦ by simp [hω]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hs,
    Measure.restrict_congr_set hs]

private lemma condDistrib_congr_measure {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Y : Ω → β} {Z : Ω → ζ} {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ = ν) : condDistrib Y Z μ = condDistrib Y Z ν := by subst h; rfl

/-- **Core weighted JSD–MI bound** (`eq:theq_1` at the measure level): for any probability measure
`Q` on `Ω`, random variable `Y : Ω → β`, and binary selection `T : Ω → Bool`,
$2\,\alpha(T; Q)\,D_{\mathrm{JS}}\bigl((Q^{t=0})_Y, (Q^{t=1})_Y\bigr) \le I_Q(Y; T)$. -/
theorem two_mul_selectionMinWeight_mul_jensenShannonDiv_le_mutualInfoRV
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {Y : Ω → β} {T : Ω → Bool} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hY : AEMeasurable Y Q) (hT : AEMeasurable T Q) :
    2 * selectionMinWeight T Q *
        jensenShannonDiv ((testMeasure T Q).map Y) ((trainMeasure T Q).map Y) ≤
      mutualInfoRV Y T Q := by
  let Y' := hY.mk Y; let T' := hT.mk T
  have hY'm : Measurable Y' := hY.measurable_mk; have hT'm : Measurable T' := hT.measurable_mk
  have hYae : Y =ᵐ[Q] Y' := hY.ae_eq_mk; have hTae : T =ᵐ[Q] T' := hT.ae_eq_mk
  have hsel : selectionMinWeight T Q = selectionMinWeight T' Q := by
    have hpre (b : Bool) : Q (T ⁻¹' {b}) = Q (T' ⁻¹' {b}) :=
      measure_congr (hTae.mono fun ω (hω : T ω = T' ω) ↦ by simp [hω])
    rw [selectionMinWeight_def, selectionMinWeight_def, hpre false, hpre true]
  have hte : (testMeasure T Q).map Y = (testMeasure T' Q).map Y' := by
    rw [testMeasure_def, testMeasure_def, cond_bool_congr_ae false hTae]
    exact Measure.map_congr (cond_absolutelyContinuous.ae_le hYae)
  have htr : (trainMeasure T Q).map Y = (trainMeasure T' Q).map Y' := by
    rw [trainMeasure_def, trainMeasure_def, cond_bool_congr_ae true hTae]
    exact Measure.map_congr (cond_absolutelyContinuous.ae_le hYae)
  have hmi : mutualInfoRV Y T Q = mutualInfoRV Y' T' Q := by
    rw [mutualInfoRV_def, mutualInfoRV_def]
    exact congrArg mutualInfo (Measure.map_congr (hYae.mp (hTae.mono fun _ h1 h2 ↦ Prod.ext h2 h1)))
  rw [hsel, hte, htr, hmi]
  by_cases hf : Q (T' ⁻¹' {false}) = 0
  · rw [selectionMinWeight_def, hf, min_eq_left zero_le, mul_zero, zero_mul]; exact zero_le
  by_cases ht : Q (T' ⁻¹' {true}) = 0
  · rw [selectionMinWeight_def, ht, min_eq_right zero_le, mul_zero, zero_mul]; exact zero_le
  have _ : IsProbabilityMeasure (testMeasure T' Q) := isProbabilityMeasure_testMeasure hf
  have _ : IsProbabilityMeasure (trainMeasure T' Q) := isProbabilityMeasure_trainMeasure ht
  let P₀ := (testMeasure T' Q).map Y'; let P₁ := (trainMeasure T' Q).map Y'; let M := Q.map Y'
  let κ : Kernel Bool β := Kernel.piecewise (measurableSet_singleton true)
    (Kernel.const Bool P₁) (Kernel.const Bool P₀)
  have hκf : κ false = P₀ := by simp [κ, Kernel.piecewise_apply]
  have hκt : κ true = P₁ := by simp [κ, Kernel.piecewise_apply]
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun b ↦ by cases b <;> [rw [hκf]; rw [hκt]] <;> infer_instance⟩
  have hmi_eq : mutualInfoRV Y' T' Q =
      Q (T' ⁻¹' {false}) * klDiv P₀ M + Q (T' ⁻¹' {true}) * klDiv P₁ M := by
    rw [mutualInfoRV_comm hY'm.aemeasurable hT'm.aemeasurable, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk hT'm hY'm, Measure.snd_map_prodMk hT'm hY'm,
      map_pair_bool_eq_compProd hY'm hT'm, ← Measure.compProd_const, TauCeti.klDiv_compProd_right,
      lintegral_map (Kernel.measurable_klDiv κ (Kernel.const Bool M)) hT'm]
    simp_rw [Kernel.const_apply]
    rw [show (fun ω ↦ klDiv (κ (T' ω)) M) = fun ω ↦
          (T' ⁻¹' {false}).indicator (fun _ ↦ klDiv P₀ M) ω +
          (T' ⁻¹' {true}).indicator (fun _ ↦ klDiv P₁ M) ω from by
        ext ω; cases h : T' ω <;> simp [Set.indicator, h, hκf, hκt],
      lintegral_add_left (measurable_const.indicator (hT'm (measurableSet_singleton false))),
      lintegral_indicator_const (hT'm (measurableSet_singleton false)),
      lintegral_indicator_const (hT'm (measurableSet_singleton true)),
      mul_comm (klDiv P₀ M), mul_comm (klDiv P₁ M)]
  rw [hmi_eq]
  have hcore := two_mul_jensenShannonDiv_le_add_klDiv P₀ P₁ M
  calc 2 * selectionMinWeight T' Q * jensenShannonDiv P₀ P₁
      = selectionMinWeight T' Q * (2 * jensenShannonDiv P₀ P₁) := by ring
    _ ≤ selectionMinWeight T' Q * (klDiv P₀ M + klDiv P₁ M) := by gcongr
    _ = selectionMinWeight T' Q * klDiv P₀ M + selectionMinWeight T' Q * klDiv P₁ M := by ring
    _ ≤ Q (T' ⁻¹' {false}) * klDiv P₀ M + Q (T' ⁻¹' {true}) * klDiv P₁ M := by
        rw [selectionMinWeight_def]; gcongr <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma prop_uebound_abstract {β : Type*} [MeasurableSpace β]
    {P₀ P₁ Qy : Measure β} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Qy] {αz Iz : ℝ≥0∞} (hα_pos : 0 < αz) (hα_top : αz ≠ ∞)
    (hI : 2 * αz * jensenShannonDiv P₀ P₁ ≤ Iz) :
    jensenShannonDiv P₀ Qy ≤
      (((2 * αz)⁻¹ * Iz) ^ (2⁻¹ : ℝ) + ((2⁻¹ : ℝ≥0∞) * klDiv P₁ Qy) ^ (2⁻¹ : ℝ)) ^ 2 := by
  by_cases htop : Iz = ∞ ∨ klDiv P₁ Qy = ∞
  · rcases htop with rfl | hkl
    · rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) hα_top)),
        ENNReal.top_rpow_of_pos (by norm_num), top_add,
        ENNReal.top_pow (by norm_num)]
      exact le_top
    · rw [hkl, ENNReal.mul_top (by norm_num), ENNReal.top_rpow_of_pos (by norm_num),
        add_top, ENNReal.top_pow (by norm_num)]
      exact le_top
  · push Not at htop
    have h2α_pos : (0 : ℝ≥0∞) < 2 * αz := ENNReal.mul_pos (by norm_num) hα_pos.ne'
    have h2α_top : 2 * αz ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hα_top
    have hjs01 : jensenShannonDiv P₀ P₁ ≤ (2 * αz)⁻¹ * Iz := by
      calc jensenShannonDiv P₀ P₁
          = (2 * αz)⁻¹ * (2 * αz * jensenShannonDiv P₀ P₁) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h2α_pos.ne' h2α_top, one_mul]
        _ ≤ (2 * αz)⁻¹ * Iz := by gcongr
    have htop1 : (2 * αz)⁻¹ * Iz ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h2α_pos.ne') htop.1
    have htop2 : (2⁻¹ : ℝ≥0∞) * klDiv P₁ Qy ≠ ∞ := ENNReal.mul_ne_top (by norm_num) htop.2
    have htri : jensenShannonDist P₀ Qy ≤
        Real.sqrt (((2 * αz)⁻¹ * Iz).toReal) +
          Real.sqrt (((2⁻¹ : ℝ≥0∞) * klDiv P₁ Qy).toReal) :=
      (jensenShannonDist_triangle P₀ P₁ Qy).trans (add_le_add
        (by rw [jensenShannonDist_def]; exact Real.sqrt_le_sqrt (ENNReal.toReal_mono htop1 hjs01))
        (by rw [jensenShannonDist_def]
            exact Real.sqrt_le_sqrt
              (ENNReal.toReal_mono htop2 (jensenShannonDiv_le_half_klDiv P₁ Qy))))
    have hsq : (jensenShannonDiv P₀ Qy).toReal ≤
        (Real.sqrt (((2 * αz)⁻¹ * Iz).toReal) +
          Real.sqrt (((2⁻¹ : ℝ≥0∞) * klDiv P₁ Qy).toReal)) ^ 2 := by
      rw [← jensenShannonDist_sq]; exact pow_le_pow_left₀ (jensenShannonDist_nonneg P₀ Qy) htri 2
    have hof_rpow (x : ℝ≥0∞) (hx : x ≠ ∞) :
        ENNReal.ofReal (Real.sqrt x.toReal) = x ^ (2⁻¹ : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ENNReal.ofReal_toReal hx]
    rw [← ENNReal.ofReal_toReal jensenShannonDiv_ne_top]
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [ENNReal.ofReal_pow (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      hof_rpow _ htop1, hof_rpow _ htop2]

private lemma toReal_jsd_le_of_ennreal_bound {J α I K : ℝ≥0∞}
    (hα : 0 < α) (hI : I ≠ ∞) (hK : K ≠ ∞)
    (h : J ≤ (((2 * α)⁻¹ * I) ^ (2⁻¹ : ℝ) + ((2⁻¹ : ℝ≥0∞) * K) ^ (2⁻¹ : ℝ)) ^ 2) :
    J.toReal ≤ (Real.sqrt ((1 / (2 * α.toReal)) * I.toReal) +
      Real.sqrt ((1 / 2 : ℝ) * K.toReal)) ^ 2 := by
  have h2α_pos : (0 : ℝ≥0∞) < 2 * α := ENNReal.mul_pos (by norm_num) hα.ne'
  have htop1 : (2 * α)⁻¹ * I ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h2α_pos.ne') hI
  have htop2 : (2⁻¹ : ℝ≥0∞) * K ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hK
  have hr := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop1,
     ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop2⟩)) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_add
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop1)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop2),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hr
  simpa only [← one_div, ← Real.sqrt_eq_rpow] using hr

end CoreInequalities

section CounterexampleAndRepairs

/-- Concrete probability measure on `Bool × Bool` with marginals $P(T = 0) = P(T = 1) = 1/2$
($\alpha = 1/2$) and asymmetric conditional weights at $z = \mathrm{false}$
($P\{(false, false)\} = 1/8$, $P\{(false, true)\} = 3/8$, $P\{(true, false)\} = 3/8$,
$P\{(true, true)\} = 1/8$), refuting the literal global-$\alpha$ statement of Proposition 3. -/
def prop3CounterexampleMeasure : Measure (Bool × Bool) :=
  (8⁻¹ : ℝ≥0) • Measure.dirac (false, false) +
    ((3 / 8 : ℝ≥0) • Measure.dirac (false, true) +
      ((3 / 8 : ℝ≥0) • Measure.dirac (true, false) +
        (8⁻¹ : ℝ≥0) • Measure.dirac (true, true)))

/-- Definitional unfolding of `prop3CounterexampleMeasure`. -/
theorem prop3CounterexampleMeasure_def :
    prop3CounterexampleMeasure =
      (8⁻¹ : ℝ≥0) • Measure.dirac (false, false) +
        ((3 / 8 : ℝ≥0) • Measure.dirac (false, true) +
          ((3 / 8 : ℝ≥0) • Measure.dirac (true, false) +
            (8⁻¹ : ℝ≥0) • Measure.dirac (true, true))) := by rfl

/-- `prop3CounterexampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureProp3CounterexampleMeasure :
    IsProbabilityMeasure prop3CounterexampleMeasure := by
  refine ⟨?_⟩
  rw [prop3CounterexampleMeasure_def]
  simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
    ← ENNReal.coe_add]
  exact mod_cast (show (8⁻¹ + (3 / 8 + (3 / 8 + 8⁻¹)) : ℝ≥0) = 1 by ext; norm_num)

private lemma prop3CounterexampleMeasure_apply (s : Set (Bool × Bool)) :
    prop3CounterexampleMeasure s =
      ((8⁻¹ : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (false, false) +
        (((3 / 8 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (false, true) +
          (((3 / 8 : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (true, false) +
            ((8⁻¹ : ℝ≥0) : ℝ≥0∞) * s.indicator 1 (true, true))) := by
  rw [prop3CounterexampleMeasure_def]
  simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ (Set.Finite.measurableSet (Set.toFinite s)),
    ENNReal.smul_def, smul_eq_mul]

private lemma condDistrib_apply_singleton_of_ne_zero {Ω ζ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hZ : Measurable Z) (hY : Measurable Y) {z : ζ} (hz : (P.map Z) {z} ≠ 0) :
    condDistrib Y Z P z = (ProbabilityTheory.cond P (Z ⁻¹' {z})).map Y := by
  ext s hs
  rw [condDistrib_apply_of_ne_zero hZ hY z hz s, Measure.map_apply hZ (measurableSet_singleton z),
    Measure.map_apply (hZ.prodMk hY) ((measurableSet_singleton z).prod hs),
    Measure.map_apply hY hs, cond_apply (hZ (measurableSet_singleton z))]
  congr 2

/-- **Counterexample to the literal global-`α` statement of Proposition 3** (`prop:uebound`,
`framework.tex:88-94`, `appendix.tex:105`): using `prop3CounterexampleMeasure` on `Bool × Bool`,
at `z = false`, `P(Z = false) > 0`, `P_train(Z = false) > 0`, `P_test(Z = false) > 0`,
`selectionMinWeight T P = 1/2`, the train KL error vanishes, the test JSD is `log 2`, and
$I(Y; T \mid Z = \mathrm{false}) = 2 \log 2 - \frac{3}{4} \log 3 < \log 2$. -/
theorem prop_uebound_literal_counterexample :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (Z Y T : Bool × Bool → Bool) (qYZ : Kernel Bool Bool) (_hq : IsMarkovKernel qYZ) (z : Bool),
      Measurable Z ∧ Measurable Y ∧ Measurable T ∧
      0 < (P.map Z) {z} ∧ 0 < ((trainMeasure T P).map Z) {z} ∧
      0 < ((testMeasure T P).map Z) {z} ∧
      selectionMinWeight T P = (2⁻¹ : ℝ≥0∞) ∧
      klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z) = 0 ∧
      jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z) =
        ENNReal.ofReal (Real.log 2) ∧
      sampleCondMutualInfo Y T Z P z =
        ENNReal.ofReal (2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3) ∧
      (Real.sqrt ((1 / (2 * (selectionMinWeight T P).toReal)) *
          (sampleCondMutualInfo Y T Z P z).toReal) +
        Real.sqrt ((1 / 2 : ℝ) *
          (klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)).toReal)) ^ 2 <
        (jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z)).toReal := by
  let P := prop3CounterexampleMeasure
  let Z : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let T : Bool × Bool → Bool := Prod.snd
  let qYZ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)
  refine ⟨P, inferInstance, Z, Y, T, qYZ, inferInstance, false,
    measurable_fst, measurable_snd, measurable_snd, ?_⟩
  have h8_38 : ((8⁻¹ : ℝ≥0) : ℝ≥0∞) + ((3 / 8 : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, show (8⁻¹ + 3 / 8 : ℝ≥0) = 2⁻¹ by ext; norm_num,
      ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have h2_38 : (2 : ℝ≥0∞) * ((3 / 8 : ℝ≥0) : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; congr 1; ext; norm_num
  have h2_8 : (2 : ℝ≥0∞) * ((8⁻¹ : ℝ≥0) : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; congr 1; ext; norm_num
  have hP_T_false : P (T ⁻¹' {false}) = (2⁻¹ : ℝ≥0∞) := by
    simpa [P, prop3CounterexampleMeasure_apply, T] using h8_38
  have hP_T_true : P (T ⁻¹' {true}) = (2⁻¹ : ℝ≥0∞) := by
    simpa [P, prop3CounterexampleMeasure_apply, T, add_comm] using h8_38
  have hsel : selectionMinWeight T P = (2⁻¹ : ℝ≥0∞) := by
    rw [selectionMinWeight_def, hP_T_false, hP_T_true, min_self]
  have hPZ_false : (P.map Z) {false} = (2⁻¹ : ℝ≥0∞) := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton false)]
    simpa [P, prop3CounterexampleMeasure_apply, Z] using h8_38
  have hPtrZ_false : ((trainMeasure T P).map Z) {false} = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton false), trainMeasure_def,
      cond_apply (measurable_snd (measurableSet_singleton true)), hP_T_true]
    simpa [P, prop3CounterexampleMeasure_apply, T, Z] using h2_38
  have hPteZ_false : ((testMeasure T P).map Z) {false} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton false), testMeasure_def,
      cond_apply (measurable_snd (measurableSet_singleton false)), hP_T_false]
    simpa [P, prop3CounterexampleMeasure_apply, T, Z] using h2_8
  have hcd_tr : condDistrib Y Z (trainMeasure T P) false = Measure.dirac true := by
    rw [condDistrib_apply_singleton_of_ne_zero measurable_fst measurable_snd
      (by rw [hPtrZ_false]; norm_num)]
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
      cond_apply (measurable_fst (measurableSet_singleton false)),
      ← Measure.map_apply measurable_fst (measurableSet_singleton false), hPtrZ_false,
      trainMeasure_def, cond_apply (measurable_snd (measurableSet_singleton true)), hP_T_true]
    cases y
    · have h0 : P (T ⁻¹' {true} ∩ (Z ⁻¹' {false} ∩ Y ⁻¹' {false})) = 0 := by
        simp [P, prop3CounterexampleMeasure_apply, T, Y, Z]
      rw [h0, mul_zero, mul_zero]; simp
    · have h1 : P (T ⁻¹' {true} ∩ (Z ⁻¹' {false} ∩ Y ⁻¹' {true})) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
        simp [P, prop3CounterexampleMeasure_apply, T, Y, Z]
      rw [h1, _root_.inv_inv, h2_38, Measure.dirac_apply' _ (measurableSet_singleton true)]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.coe_ne_top
  have hcd_te : condDistrib Y Z (testMeasure T P) false = Measure.dirac false := by
    rw [condDistrib_apply_singleton_of_ne_zero measurable_fst measurable_snd
      (by rw [hPteZ_false]; norm_num)]
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
      cond_apply (measurable_fst (measurableSet_singleton false)),
      ← Measure.map_apply measurable_fst (measurableSet_singleton false), hPteZ_false,
      testMeasure_def, cond_apply (measurable_snd (measurableSet_singleton false)), hP_T_false]
    cases y
    · have h1 : P (T ⁻¹' {false} ∩ (Z ⁻¹' {false} ∩ Y ⁻¹' {false})) = ((8⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        simp [P, prop3CounterexampleMeasure_apply, T, Y, Z]
      rw [h1, _root_.inv_inv, h2_8, Measure.dirac_apply' _ (measurableSet_singleton false)]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.coe_ne_top
    · have h0 : P (T ⁻¹' {false} ∩ (Z ⁻¹' {false} ∩ Y ⁻¹' {true})) = 0 := by
        simp [P, prop3CounterexampleMeasure_apply, T, Y, Z]
      rw [h0, mul_zero, mul_zero]; simp
  have hkl_tr : klDiv (condDistrib Y Z (trainMeasure T P) false) (qYZ false) = 0 := by
    rw [hcd_tr, Kernel.const_apply, klDiv_self]
  have hjs_te : jensenShannonDiv (condDistrib Y Z (testMeasure T P) false) (qYZ false) =
      ENNReal.ofReal (Real.log 2) := by
    rw [hcd_te, Kernel.const_apply, jensenShannonDiv_dirac_of_ne Bool.false_ne_true]
  let ρ₀ : Measure (Bool × Bool) :=
    (4⁻¹ : ℝ≥0) • Measure.dirac (false, false) + (3 / 4 : ℝ≥0) • Measure.dirac (true, true)
  have hcd_pair : condDistrib (fun ω ↦ (Y ω, T ω)) Z P false = ρ₀ := by
    rw [condDistrib_apply_singleton_of_ne_zero measurable_fst (measurable_snd.prodMk measurable_snd)
      (by rw [hPZ_false]; norm_num)]
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply (measurable_snd.prodMk measurable_snd) (measurableSet_singleton _),
      cond_apply (measurable_fst (measurableSet_singleton false)),
      ← Measure.map_apply measurable_fst (measurableSet_singleton false), hPZ_false]
    cases a <;> cases b
    · simp [P, prop3CounterexampleMeasure_apply, ρ₀, add_apply, smul_apply, ENNReal.smul_def]
      simpa using h2_8
    · simp [P, prop3CounterexampleMeasure_apply, ρ₀, add_apply, smul_apply]
    · simp [P, prop3CounterexampleMeasure_apply, ρ₀, add_apply, smul_apply]
    · simp [P, prop3CounterexampleMeasure_apply, ρ₀, add_apply, smul_apply, ENNReal.smul_def]
      simpa using h2_38
  have hρ₀_prob : IsProbabilityMeasure ρ₀ := by
    refine ⟨?_⟩
    simp only [ρ₀, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    exact mod_cast (show (4⁻¹ + 3 / 4 : ℝ≥0) = 1 by ext; norm_num)
  have hρ₀_marg : ρ₀.fst =
      (4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true ∧
      ρ₀.snd = (4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true := by
    constructor <;> refine Measure.ext_of_singleton fun b ↦ by
      try rw [Measure.fst_apply (measurableSet_singleton b)]
      try rw [Measure.snd_apply (measurableSet_singleton b)]
      cases b <;> simp [ρ₀, add_apply, smul_apply]
  have hprod_ne0 (p : Bool × Bool) : (ρ₀.fst.prod ρ₀.snd) {p} ≠ 0 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hρ₀_marg.1, hρ₀_marg.2]
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> simp [add_apply, smul_apply]
  have hcmi : sampleCondMutualInfo Y T Z P false =
      ENNReal.ofReal (2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3) := by
    rw [sampleCondMutualInfo_def, mutualInfo_def, hcd_pair,
      TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne0, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hρ_sing (a b : Bool) : ρ₀.real {(a, b)} =
        if a = b then (if a then (3 / 4 : ℝ) else (1 / 4 : ℝ)) else 0 := by
      rw [measureReal_def]
      cases a <;> cases b <;> simp [ρ₀, add_apply, smul_apply, ENNReal.smul_def]
    have hprod_sing (a b : Bool) : (ρ₀.fst.prod ρ₀.snd).real {(a, b)} =
        (if a then (3 / 4 : ℝ) else (1 / 4 : ℝ)) *
          (if b then (3 / 4 : ℝ) else (1 / 4 : ℝ)) := by
      rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
        ENNReal.toReal_mul, hρ₀_marg.1, hρ₀_marg.2]
      cases a <;> cases b <;> simp [add_apply, smul_apply, ENNReal.smul_def]
    simp only [hρ_sing, hprod_sing]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; ring
  refine ⟨by rw [hPZ_false]; norm_num, by rw [hPtrZ_false]; norm_num,
    by rw [hPteZ_false]; norm_num, hsel, hkl_tr, hjs_te, hcmi, ?_⟩
  rw [hsel, hkl_tr, hjs_te, hcmi]
  have hcmi_nn : 0 ≤ 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    have hlog := Real.log_le_log (by norm_num) (show (27 : ℝ) ≤ 256 by norm_num)
    rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog; linarith
  rw [ENNReal.toReal_zero, mul_zero, Real.sqrt_zero, add_zero, ENNReal.toReal_ofReal hcmi_nn,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    show (2⁻¹ : ℝ≥0∞).toReal = (2⁻¹ : ℝ) by norm_num,
    show (1 / (2 * (2⁻¹ : ℝ))) = 1 by norm_num, one_mul, Real.sq_sqrt hcmi_nn]
  have hlog := Real.log_lt_log (by norm_num) (show (16 : ℝ) < 27 by norm_num)
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
    Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog; linarith

/-- Encoder-extended formulation of `prop_uebound_literal_counterexample`: instantiating the
deterministic encoder $q(z \mid x) = \delta_x(z)$ on `(Bool × Bool) × Bool` via `encMeasure`. -/
theorem prop_uebound_literal_counterexample_enc :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_hP : IsProbabilityMeasure P)
      (X : Ω → Bool) (hX : Measurable X) (Y T : Ω → Bool)
      (qZX : Kernel Bool Bool) (_hqZX : IsMarkovKernel qZX)
      (qYZ : Kernel Bool Bool) (_hqYZ : IsMarkovKernel qYZ) (z : Bool),
      let Pe := encMeasure P X hX qZX
      let Z : Ω × Bool → Bool := Prod.snd
      let Y' : Ω × Bool → Bool := Y ∘ Prod.fst
      let T' : Ω × Bool → Bool := T ∘ Prod.fst
      Measurable Y ∧ Measurable T ∧
      0 < (Pe.map Z) {z} ∧ 0 < ((trainMeasure T' Pe).map Z) {z} ∧
      0 < ((testMeasure T' Pe).map Z) {z} ∧
      (Real.sqrt ((1 / (2 * (selectionMinWeight T' Pe).toReal)) *
          (sampleCondMutualInfo Y' T' Z Pe z).toReal) +
        Real.sqrt ((1 / 2 : ℝ) *
          (klDiv (condDistrib Y' Z (trainMeasure T' Pe) z) (qYZ z)).toReal)) ^ 2 <
        (jensenShannonDiv (condDistrib Y' Z (testMeasure T' Pe) z) (qYZ z)).toReal := by
  obtain ⟨P, hP, Z0, Y0, T0, qYZ, hqYZ, z, hZ0, hY0, hT0, hzP, hztr, hzte,
    _, _, _, _, hstrict⟩ := prop_uebound_literal_counterexample
  let qZX : Kernel Bool Bool := Kernel.deterministic id measurable_id
  refine ⟨Bool × Bool, inferInstance, P, hP, Z0, hZ0, Y0, T0, qZX, inferInstance, qYZ, hqYZ, z,
    hY0, hT0, ?_⟩
  let Pe := encMeasure P Z0 hZ0 qZX
  let Z : (Bool × Bool) × Bool → Bool := Prod.snd
  let Y' : (Bool × Bool) × Bool → Bool := Y0 ∘ Prod.fst
  let T' : (Bool × Bool) × Bool → Bool := T0 ∘ Prod.fst
  have hcomp : Pe = P.map (fun ω ↦ (ω, Z0 ω)) := by
    have hcomap : qZX.comap Z0 hZ0 = Kernel.deterministic Z0 hZ0 := by
      ext ω s hs
      rw [Kernel.comap_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]; rfl
    rw [show Pe = encMeasure P Z0 hZ0 qZX from rfl, encMeasure_def, hcomap,
      Measure.compProd_deterministic hZ0]
  have hZ_ae : Z =ᵐ[Pe] (Z0 ∘ Prod.fst) := by
    have hm : Measurable (fun ω ↦ (ω, Z0 ω)) := measurable_id.prodMk hZ0
    rw [hcomp, Filter.EventuallyEq, ae_iff,
      show {p | ¬Z p = (Z0 ∘ Prod.fst) p} = {p | Prod.snd p = (Z0 ∘ Prod.fst) p}ᶜ from rfl,
      Measure.map_apply hm (measurableSet_eq_fun measurable_snd (hZ0.comp measurable_fst)).compl,
      show (fun ω ↦ (ω, Z0 ω)) ⁻¹' {p | Prod.snd p = (Z0 ∘ Prod.fst) p}ᶜ = ∅ from by ext; simp,
      measure_empty]
  have hPe_tr : trainMeasure T' Pe = encMeasure (trainMeasure T0 P) Z0 hZ0 qZX := by
    rw [trainMeasure_def, show T' ⁻¹' {true} = Prod.fst ⁻¹' (T0 ⁻¹' {true}) from rfl,
      cond_encMeasure P Z0 hZ0 qZX (hT0 (measurableSet_singleton true)), trainMeasure_def]
  have hPe_te : testMeasure T' Pe = encMeasure (testMeasure T0 P) Z0 hZ0 qZX := by
    rw [testMeasure_def, show T' ⁻¹' {false} = Prod.fst ⁻¹' (T0 ⁻¹' {false}) from rfl,
      cond_encMeasure P Z0 hZ0 qZX (hT0 (measurableSet_singleton false)), testMeasure_def]
  have hZ_ae_tr : Z =ᵐ[trainMeasure T' Pe] (Z0 ∘ Prod.fst) := by
    rw [trainMeasure_def]; exact cond_absolutelyContinuous.ae_le hZ_ae
  have hZ_ae_te : Z =ᵐ[testMeasure T' Pe] (Z0 ∘ Prod.fst) := by
    rw [testMeasure_def]; exact cond_absolutelyContinuous.ae_le hZ_ae
  have hmap_Z {μ₁ : Measure ((Bool × Bool) × Bool)} {μ₀ : Measure (Bool × Bool)}
      (hfst : μ₁.fst = μ₀) (hZμ : Z =ᵐ[μ₁] (Z0 ∘ Prod.fst)) : μ₁.map Z = μ₀.map Z0 := by
    rw [Measure.map_congr hZμ, ← Measure.map_map hZ0 measurable_fst]
    change μ₁.fst.map Z0 = μ₀.map Z0; rw [hfst]
  have hPe_Z : Pe.map Z = P.map Z0 := hmap_Z (fst_encMeasure _ _ _ _) hZ_ae
  have hmap_tr_Z : (trainMeasure T' Pe).map Z = (trainMeasure T0 P).map Z0 :=
    hmap_Z (by rw [hPe_tr, fst_encMeasure]) hZ_ae_tr
  have hmap_te_Z : (testMeasure T' Pe).map Z = (testMeasure T0 P).map Z0 :=
    hmap_Z (by rw [hPe_te, fst_encMeasure]) hZ_ae_te
  have hcd_eq {μ₁ : Measure ((Bool × Bool) × Bool)} {μ₀ : Measure (Bool × Bool)}
      [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₀]
      {β : Type} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
      {f : Bool × Bool → β} (hf : Measurable f) (hfst : μ₁.fst = μ₀)
      (hZμ : Z =ᵐ[μ₁] (Z0 ∘ Prod.fst)) (hmapZ : μ₁.map Z = μ₀.map Z0)
      (hz0 : (μ₀.map Z0) {z} ≠ 0) :
      condDistrib (f ∘ Prod.fst) Z μ₁ z = condDistrib f Z0 μ₀ z := by
    ext s hs
    have hmap_fst : μ₁.map (fun p ↦ (Z p, (f ∘ Prod.fst) p)) =
        μ₀.map (fun ω ↦ (Z0 ω, f ω)) := by
      have hmap_eq : μ₁.map (fun p ↦ (Z p, (f ∘ Prod.fst) p)) =
          μ₁.map (fun p ↦ ((Z0 ∘ Prod.fst) p, (f ∘ Prod.fst) p)) :=
        Measure.map_congr (hZμ.mono fun p hp ↦ Prod.ext hp rfl)
      rw [hmap_eq,
        show (fun p : (Bool × Bool) × Bool ↦ ((Z0 ∘ Prod.fst) p, (f ∘ Prod.fst) p)) =
          (fun ω ↦ (Z0 ω, f ω)) ∘ Prod.fst from rfl,
        ← Measure.map_map (hZ0.prodMk hf) measurable_fst]
      change μ₁.fst.map _ = μ₀.map _; rw [hfst]
    rw [condDistrib_apply_of_ne_zero measurable_snd (hf.comp measurable_fst) z (by rwa [hmapZ]),
      condDistrib_apply_of_ne_zero hZ0 hf z hz0, hmapZ, hmap_fst]
  have hcd_tr := hcd_eq hY0 (by rw [hPe_tr, fst_encMeasure]) hZ_ae_tr hmap_tr_Z hztr.ne'
  have hcd_te := hcd_eq hY0 (by rw [hPe_te, fst_encMeasure]) hZ_ae_te hmap_te_Z hzte.ne'
  have hcd_yt := hcd_eq (hY0.prodMk hT0) (fst_encMeasure _ _ _ _) hZ_ae hPe_Z hzP.ne'
  have hsel' : selectionMinWeight T' Pe = selectionMinWeight T0 P := by
    have hm (b : Bool) : Pe (T' ⁻¹' {b}) = P (T0 ⁻¹' {b}) := by
      rw [show T' ⁻¹' {b} = Prod.fst ⁻¹' (T0 ⁻¹' {b}) from rfl,
        ← Measure.map_apply measurable_fst (hT0 (measurableSet_singleton b))]
      change Pe.fst (T0 ⁻¹' {b}) = P (T0 ⁻¹' {b}); rw [fst_encMeasure]
    rw [selectionMinWeight_def, selectionMinWeight_def, hm false, hm true]
  refine ⟨by rwa [hPe_Z], by rwa [hmap_tr_Z], by rwa [hmap_te_Z], ?_⟩
  rw [hsel', sampleCondMutualInfo_def,
    show (fun ω ↦ (Y' ω, T' ω)) = (fun a ↦ (Y0 a, T0 a)) ∘ Prod.fst from rfl,
    hcd_yt, ← sampleCondMutualInfo_def, hcd_tr, hcd_te]
  exact hstrict

private lemma pointwiseSelectionMinWeight_pos_of_pos {Ω ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    {Z : Ω → ζ} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hT : Measurable T) {z : ζ}
    (hz_tr : 0 < ((trainMeasure T P).map Z) {z})
    (hz_te : 0 < ((testMeasure T P).map Z) {z}) :
    0 < pointwiseSelectionMinWeight Z T P z ∧ (P.map Z) {z} ≠ 0 ∧
      P (T ⁻¹' {true}) ≠ 0 ∧ P (T ⁻¹' {false}) ≠ 0 := by
  have haux (b : Bool) (hz : 0 < ((ProbabilityTheory.cond P (T ⁻¹' {b})).map Z) {z}) :
      P (T ⁻¹' {b}) ≠ 0 ∧ P (Z ⁻¹' {z} ∩ T ⁻¹' {b}) ≠ 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h0, smul_zero,
        Measure.map_zero] at hz; simp at hz
    · rw [Measure.map_apply hZ (measurableSet_singleton z),
        cond_apply (hT (measurableSet_singleton b)), Set.inter_comm, h0, mul_zero] at hz
      exact lt_irrefl 0 hz
  obtain ⟨hP_tr_ne0, hPZ_tr_ne0⟩ := haux true (by rwa [← trainMeasure_def])
  obtain ⟨hP_te_ne0, hPZ_te_ne0⟩ := haux false (by rwa [← testMeasure_def])
  have hPZ_ne0 : (P.map Z) {z} ≠ 0 := by
    rw [Measure.map_apply hZ (measurableSet_singleton z)]
    exact fun h0 ↦ hPZ_tr_ne0 (measure_mono_null Set.inter_subset_left h0)
  have hα_pos : 0 < pointwiseSelectionMinWeight Z T P z := by
    rw [pointwiseSelectionMinWeight_pos_iff, condDistrib_apply_singleton_of_ne_zero hZ hT hPZ_ne0,
      Measure.map_apply hT (measurableSet_singleton false),
      Measure.map_apply hT (measurableSet_singleton true),
      cond_apply (hZ (measurableSet_singleton z)), cond_apply (hZ (measurableSet_singleton z))]
    exact ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hPZ_te_ne0,
      ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hPZ_tr_ne0⟩
  exact ⟨hα_pos, hPZ_ne0, hP_tr_ne0, hP_te_ne0⟩

/-- **Pointwise Proposition 3 at an atom `z`** (`ℝ≥0∞` form, valid for all `klDiv` and
`sampleCondMutualInfo` values including `∞`): whenever `z` has strictly positive probability under
both train and test marginals, $D_{\mathrm{JS}}(p_{Y|Z=z}^{t=0} \Vert q_{Y|Z=z})$ is bounded by
$\bigl(\sqrt{\tfrac{1}{2\alpha_z} I(Y; T \mid Z = z)} +
\sqrt{\tfrac{1}{2}\mathrm{KL}(p_{Y|Z=z}^{t=1} \Vert q_{Y|Z=z})}\bigr)^2$. -/
theorem prop_uebound_pointwise {Ω ζ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hY : Measurable Y) (hT : Measurable T)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] {z : ζ}
    (hz_tr : 0 < ((trainMeasure T P).map Z) {z})
    (hz_te : 0 < ((testMeasure T P).map Z) {z}) :
    jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z) ≤
      (((2 * pointwiseSelectionMinWeight Z T P z)⁻¹ * sampleCondMutualInfo Y T Z P z) ^
          (2⁻¹ : ℝ) +
        ((2⁻¹ : ℝ≥0∞) * klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)) ^
          (2⁻¹ : ℝ)) ^ 2 := by
  obtain ⟨hα_pos, hPZ_ne0, hP_tr_ne0, hP_te_ne0⟩ :=
    pointwiseSelectionMinWeight_pos_of_pos hZ hT hz_tr hz_te
  let Q : Measure Ω := ProbabilityTheory.cond P (Z ⁻¹' {z})
  have hQ_prob : IsProbabilityMeasure Q :=
    cond_isProbabilityMeasure (by rwa [← Measure.map_apply hZ (measurableSet_singleton z)])
  have hQ_tr : (trainMeasure T Q).map Y = condDistrib Y Z (trainMeasure T P) z := by
    rw [condDistrib_apply_singleton_of_ne_zero hZ hY hz_tr.ne']
    have _ : IsProbabilityMeasure (trainMeasure T P) := isProbabilityMeasure_trainMeasure hP_tr_ne0
    rw [trainMeasure_def, trainMeasure_def,
      cond_cond_eq_cond_inter (hZ (measurableSet_singleton z)) (hT (measurableSet_singleton true)),
      cond_cond_eq_cond_inter (hT (measurableSet_singleton true)) (hZ (measurableSet_singleton z)),
      Set.inter_comm]
  have hQ_te : (testMeasure T Q).map Y = condDistrib Y Z (testMeasure T P) z := by
    rw [condDistrib_apply_singleton_of_ne_zero hZ hY hz_te.ne']
    have _ : IsProbabilityMeasure (testMeasure T P) := isProbabilityMeasure_testMeasure hP_te_ne0
    rw [testMeasure_def, testMeasure_def,
      cond_cond_eq_cond_inter (hZ (measurableSet_singleton z)) (hT (measurableSet_singleton false)),
      cond_cond_eq_cond_inter (hT (measurableSet_singleton false)) (hZ (measurableSet_singleton z)),
      Set.inter_comm]
  have hQ_sel : selectionMinWeight T Q = pointwiseSelectionMinWeight Z T P z := by
    rw [selectionMinWeight_def, pointwiseSelectionMinWeight_def,
      condDistrib_apply_singleton_of_ne_zero hZ hT hPZ_ne0,
      Measure.map_apply hT (measurableSet_singleton false),
      Measure.map_apply hT (measurableSet_singleton true)]
  have hQ_mi : mutualInfoRV Y T Q = sampleCondMutualInfo Y T Z P z := by
    rw [mutualInfoRV_def, sampleCondMutualInfo_def,
      condDistrib_apply_singleton_of_ne_zero hZ (hY.prodMk hT) hPZ_ne0]
  have _ : IsProbabilityMeasure ((trainMeasure T Q).map Y) := by rw [hQ_tr]; infer_instance
  have _ : IsProbabilityMeasure ((testMeasure T Q).map Y) := by rw [hQ_te]; infer_instance
  have hcore := two_mul_selectionMinWeight_mul_jensenShannonDiv_le_mutualInfoRV
    hY.aemeasurable hT.aemeasurable (Q := Q)
  rw [hQ_sel, hQ_te, hQ_tr, hQ_mi] at hcore
  exact prop_uebound_abstract hα_pos (pointwiseSelectionMinWeight_ne_top Z T P z) hcore

/-- **Real-valued square-root Proposition 3 at an atom `z`**: explicit square-root-sum-squared
form whenever $I(Y; T \mid Z = z)$ and $\mathrm{KL}(p_{Y|Z=z}^{t=1} \Vert q_{Y|Z=z})$ are finite.
-/
theorem prop_uebound_pointwise_real {Ω ζ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hY : Measurable Y) (hT : Measurable T)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] {z : ζ}
    (hz_tr : 0 < ((trainMeasure T P).map Z) {z})
    (hz_te : 0 < ((testMeasure T P).map Z) {z})
    (hcmi : sampleCondMutualInfo Y T Z P z ≠ ∞)
    (hkl : klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z) ≠ ∞) :
    (jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z)).toReal ≤
      (Real.sqrt ((1 / (2 * (pointwiseSelectionMinWeight Z T P z).toReal)) *
          (sampleCondMutualInfo Y T Z P z).toReal) +
        Real.sqrt ((1 / 2 : ℝ) *
          (klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)).toReal)) ^ 2 :=
  toReal_jsd_le_of_ennreal_bound
    (pointwiseSelectionMinWeight_pos_of_pos hZ hT hz_tr hz_te).1 hcmi hkl
    (prop_uebound_pointwise hZ hY hT qYZ hz_tr hz_te)

private lemma condDistrib_cond_bool_ae {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hY : Measurable Y) (hT : Measurable T) (b : Bool)
    (hb : P (T ⁻¹' {b}) ≠ 0) :
    let κYT := condDistrib (fun ω ↦ (Y ω, T ω)) Z P
    ∀ᵐ z ∂(P.map Z), 0 < κYT z (Prod.snd ⁻¹' {b}) →
      condDistrib Y Z (ProbabilityTheory.cond P (T ⁻¹' {b})) z =
        (ProbabilityTheory.cond (κYT z) (Prod.snd ⁻¹' {b})).map Prod.fst := by
  intro κYT
  let μb := ProbabilityTheory.cond P (T ⁻¹' {b})
  have _ : IsProbabilityMeasure μb := cond_isProbabilityMeasure hb
  let κb : Kernel ζ β :=
    { toFun := fun z ↦ (ProbabilityTheory.cond (κYT z) (Prod.snd ⁻¹' {b})).map Prod.fst
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
        rw [show (fun z ↦ ((ProbabilityTheory.cond (κYT z) (Prod.snd ⁻¹' {b})).map Prod.fst) B) =
            fun z ↦ (κYT z (Prod.snd ⁻¹' {b}))⁻¹ * κYT z (Prod.fst ⁻¹' B ∩ Prod.snd ⁻¹' {b})
            from funext fun z ↦ by
              rw [Measure.map_apply measurable_fst hB,
                cond_apply (measurable_snd (measurableSet_singleton b)), Set.inter_comm]]
        exact (Kernel.measurable_coe κYT (measurable_snd (measurableSet_singleton b))).inv.mul
          (Kernel.measurable_coe κYT ((measurable_fst hB).inter
            (measurable_snd (measurableSet_singleton b)))) }
  have _ : IsFiniteKernel κb := ⟨⟨1, ENNReal.one_lt_top, fun z ↦ by
    change ((ProbabilityTheory.cond (κYT z) (Prod.snd ⁻¹' {b})).map Prod.fst) Set.univ ≤ 1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact prob_le_one⟩⟩
  let w : ζ → ℝ≥0∞ := fun z ↦ (P (T ⁻¹' {b}))⁻¹ * κYT z (Prod.snd ⁻¹' {b})
  have hw_meas : Measurable w :=
    measurable_const.mul (Kernel.measurable_coe κYT (measurable_snd (measurableSet_singleton b)))
  have hset_int {A : Set ζ} {C : Set β} (hA : MeasurableSet A) (hC : MeasurableSet C) :
      P (T ⁻¹' {b} ∩ Z ⁻¹' A ∩ Y ⁻¹' C) = ∫⁻ z in A, κYT z (C ×ˢ {b}) ∂(P.map Z) := by
    have hset : P (T ⁻¹' {b} ∩ Z ⁻¹' A ∩ Y ⁻¹' C) =
        (P.map fun ω ↦ (Z ω, (Y ω, T ω))) (A ×ˢ (C ×ˢ {b})) := by
      rw [Measure.map_apply (hZ.prodMk (hY.prodMk hT))
        (hA.prod (hC.prod (measurableSet_singleton b)))]
      congr 1; ext ω; simp [and_assoc, and_comm, and_left_comm]
    rw [hset, ← compProd_map_condDistrib hZ.aemeasurable (hY.prodMk hT).aemeasurable,
      Measure.compProd_apply (hA.prod (hC.prod (measurableSet_singleton b))),
      show (fun z ↦ κYT z (Prod.mk z ⁻¹' (A ×ˢ (C ×ˢ {b})))) =
        A.indicator fun z ↦ κYT z (C ×ˢ {b}) from funext fun z ↦ by
          by_cases hz : z ∈ A <;> simp [hz, Set.indicator],
      lintegral_indicator hA]
  have hmap_Z : μb.map Z = (P.map Z).withDensity w := by
    ext A hA
    rw [Measure.map_apply hZ hA, withDensity_apply _ hA,
      cond_apply (hT (measurableSet_singleton b))]
    have hcomp := hset_int hA MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ,
      show (Set.univ : Set β) ×ˢ {b} = Prod.snd ⁻¹' {b} from by ext ⟨_, _⟩; simp] at hcomp
    rw [hcomp]
    exact (lintegral_const_mul _
      (Kernel.measurable_coe κYT (measurable_snd (measurableSet_singleton b)))).symm
  have hcomp_eq : μb.map (fun ω ↦ (Z ω, Y ω)) = (μb.map Z) ⊗ₘ κb := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.compProd_apply (hA.prod hB), Measure.map_apply (hZ.prodMk hY) (hA.prod hB),
      cond_apply (hT (measurableSet_singleton b)),
      show (fun z ↦ κb z (Prod.mk z ⁻¹' (A ×ˢ B))) = A.indicator fun z ↦ κb z B from
        funext fun z ↦ by by_cases hz : z ∈ A <;> simp [hz, Set.indicator],
      lintegral_indicator hA, hmap_Z,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hw_meas (Kernel.measurable_coe κb hB) hA,
      show T ⁻¹' {b} ∩ (fun ω ↦ (Z ω, Y ω)) ⁻¹' (A ×ˢ B) = T ⁻¹' {b} ∩ Z ⁻¹' A ∩ Y ⁻¹' B
        from by ext ω; simp [Set.inter_assoc],
      hset_int hA hB,
      ← lintegral_const_mul _ (Kernel.measurable_coe κYT (hB.prod (measurableSet_singleton b)))]
    refine setLIntegral_congr_fun hA fun z _ ↦ ?_
    change (P (T ⁻¹' {b}))⁻¹ * κYT z (B ×ˢ {b}) =
      w z * ((ProbabilityTheory.cond (κYT z) (Prod.snd ⁻¹' {b})).map Prod.fst B)
    rw [Measure.map_apply measurable_fst hB,
      cond_apply (measurable_snd (measurableSet_singleton b)),
      show Prod.snd ⁻¹' {b} ∩ Prod.fst ⁻¹' B = B ×ˢ {b} from by ext ⟨_, _⟩; simp [and_comm]]
    dsimp only [w]
    by_cases hd : κYT z (Prod.snd ⁻¹' {b}) = 0
    · have hle : κYT z (B ×ˢ {b}) ≤ κYT z (Prod.snd ⁻¹' {b}) :=
        measure_mono fun ⟨y, t⟩ h ↦ by simp_all
      rw [hd, mul_zero, zero_mul, le_antisymm (hle.trans_eq hd) zero_le, mul_zero]
    · rw [mul_assoc ((P (T ⁻¹' {b}))⁻¹), ← mul_assoc (κYT z (Prod.snd ⁻¹' {b})),
        ENNReal.mul_inv_cancel hd (measure_ne_top _ _), one_mul]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hY.aemeasurable hcomp_eq
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  rw [hmap_Z, withDensity_apply _ hS_meas] at hS_null
  filter_upwards [(setLIntegral_eq_zero_iff' hS_meas hw_meas.aemeasurable).1 hS_null]
    with z hz hz_pos
  by_contra hne
  rcases mul_eq_zero.1 (hz (hS_sub hne)) with hinv | h0
  · exact ENNReal.inv_ne_zero.mpr (measure_ne_top P _) hinv
  · exact hz_pos.ne' h0

/-- **Repaired pointwise Proposition 3 (`P.map Z`-almost everywhere, `ℝ≥0∞` form)**:
at `P.map Z`-almost every `z` with `0 < pointwiseSelectionMinWeight Z T P z`,
$D_{\mathrm{JS}}(p_{Y|Z=z}^{t=0} \Vert q_{Y|Z=z})$ is bounded by
$\bigl(\sqrt{\tfrac{1}{2\alpha_z} I(Y; T \mid Z = z)} +
\sqrt{\tfrac{1}{2}\mathrm{KL}(p_{Y|Z=z}^{t=1} \Vert q_{Y|Z=z})}\bigr)^2$. -/
theorem prop_uebound_ae {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    ∀ᵐ z ∂(P.map Z), 0 < pointwiseSelectionMinWeight Z T P z →
      jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z) ≤
        (((2 * pointwiseSelectionMinWeight Z T P z)⁻¹ * sampleCondMutualInfo Y T Z P z) ^
            (2⁻¹ : ℝ) +
          ((2⁻¹ : ℝ≥0∞) * klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)) ^
            (2⁻¹ : ℝ)) ^ 2 := by
  let Z' := hZ.mk Z; let Y' := hY.mk Y; let T' := hT.mk T
  have hZm : Measurable Z' := hZ.measurable_mk; have hYm : Measurable Y' := hY.measurable_mk
  have hTm : Measurable T' := hT.measurable_mk
  have hZae : Z =ᵐ[P] Z' := hZ.ae_eq_mk; have hYae : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have hTae : T =ᵐ[P] T' := hT.ae_eq_mk
  have hac_tr : trainMeasure T' P ≪ P := by rw [trainMeasure_def]; exact cond_absolutelyContinuous
  have hac_te : testMeasure T' P ≪ P := by rw [testMeasure_def]; exact cond_absolutelyContinuous
  have hcd_tr : condDistrib Y Z (trainMeasure T P) = condDistrib Y' Z' (trainMeasure T' P) :=
    (condDistrib_congr_measure (by
      rw [trainMeasure_def, trainMeasure_def]; exact cond_bool_congr_ae true hTae)).trans
      (condDistrib_congr (hac_tr.ae_le hYae) (hac_tr.ae_le hZae))
  have hcd_te : condDistrib Y Z (testMeasure T P) = condDistrib Y' Z' (testMeasure T' P) :=
    (condDistrib_congr_measure (by
      rw [testMeasure_def, testMeasure_def]; exact cond_bool_congr_ae false hTae)).trans
      (condDistrib_congr (hac_te.ae_le hYae) (hac_te.ae_le hZae))
  have hsel_eq : pointwiseSelectionMinWeight Z T P = pointwiseSelectionMinWeight Z' T' P := by
    ext z; rw [pointwiseSelectionMinWeight_def, pointwiseSelectionMinWeight_def,
      condDistrib_congr hTae hZae]
  have hYTae : (fun ω ↦ (Y ω, T ω)) =ᵐ[P] fun ω ↦ (Y' ω, T' ω) :=
    hYae.mp (hTae.mono fun _ h1 h2 ↦ Prod.ext h2 h1)
  have hcmi_eq : sampleCondMutualInfo Y T Z P = sampleCondMutualInfo Y' T' Z' P := by
    ext z; rw [sampleCondMutualInfo_def, sampleCondMutualInfo_def,
      condDistrib_congr hYTae hZae]
  rw [Measure.map_congr hZae, hsel_eq, hcd_te, hcd_tr, hcmi_eq]
  let κYT := condDistrib (fun ω ↦ (Y' ω, T' ω)) Z' P
  have hcd_snd : condDistrib T' Z' P =ᵐ[P.map Z'] κYT.map Prod.snd :=
    condDistrib_comp hZm.aemeasurable (hYm.prodMk hTm).aemeasurable measurable_snd
  have hae_zero_of_null (b : Bool) (hb0 : P (T' ⁻¹' {b}) = 0) :
      ∀ᵐ z ∂(P.map Z'), condDistrib T' Z' P z {b} = 0 := by
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ (measurableSet_singleton b))).1 ?_
    have hset : ((P.map Z') ⊗ₘ condDistrib T' Z' P) (Set.univ ×ˢ {b}) = 0 := by
      rw [compProd_map_condDistrib (μ := P) hZm.aemeasurable hTm.aemeasurable,
        Measure.map_apply (hZm.prodMk hTm) (MeasurableSet.univ.prod (measurableSet_singleton b)),
        show (fun ω ↦ (Z' ω, T' ω)) ⁻¹' (Set.univ ×ˢ {b}) = T' ⁻¹' {b} from by ext ω; simp,
        hb0]
    rw [Measure.compProd_apply (MeasurableSet.univ.prod (measurableSet_singleton b))] at hset
    simpa using hset
  by_cases hte0 : P (T' ⁻¹' {false}) = 0
  · filter_upwards [hae_zero_of_null false hte0] with z hz0 hpos
    rw [pointwiseSelectionMinWeight_def, hz0, min_eq_left zero_le] at hpos
    exact absurd hpos (lt_irrefl 0)
  by_cases htr0 : P (T' ⁻¹' {true}) = 0
  · filter_upwards [hae_zero_of_null true htr0] with z hz0 hpos
    rw [pointwiseSelectionMinWeight_def, hz0, min_eq_right zero_le] at hpos
    exact absurd hpos (lt_irrefl 0)
  filter_upwards [hcd_snd, condDistrib_cond_bool_ae hZm hYm hTm false hte0,
    condDistrib_cond_bool_ae hZm hYm hTm true htr0] with z hzsnd hzte hztr hpos
  have hw (b : Bool) : condDistrib T' Z' P z {b} = κYT z (Prod.snd ⁻¹' {b}) := by
    rw [hzsnd, Kernel.map_apply _ measurable_snd,
      Measure.map_apply measurable_snd (measurableSet_singleton b)]
  have hte_eq : condDistrib Y' Z' (testMeasure T' P) z =
      (testMeasure Prod.snd (κYT z)).map Prod.fst := by
    rw [condDistrib_congr_measure (testMeasure_def T' P), testMeasure_def]
    exact hzte (by
      rw [← hw false]; exact ((pointwiseSelectionMinWeight_pos_iff Z' T' P z).1 hpos).1)
  have htr_eq : condDistrib Y' Z' (trainMeasure T' P) z =
      (trainMeasure Prod.snd (κYT z)).map Prod.fst := by
    rw [condDistrib_congr_measure (trainMeasure_def T' P), trainMeasure_def]
    exact hztr (by rw [← hw true]; exact ((pointwiseSelectionMinWeight_pos_iff Z' T' P z).1 hpos).2)
  have hsel_z : pointwiseSelectionMinWeight Z' T' P z = selectionMinWeight Prod.snd (κYT z) := by
    rw [pointwiseSelectionMinWeight_def, selectionMinWeight_def, hw false, hw true]
  have hcore := two_mul_selectionMinWeight_mul_jensenShannonDiv_le_mutualInfoRV
    measurable_fst.aemeasurable measurable_snd.aemeasurable (Q := κYT z)
  have hmi_z : mutualInfoRV (Prod.fst : β × Bool → β) Prod.snd (κYT z) =
      sampleCondMutualInfo Y' T' Z' P z := by
    rw [mutualInfoRV_def, show (fun p : β × Bool ↦ (p.1, p.2)) = id from rfl, Measure.map_id,
      sampleCondMutualInfo_def]
  rw [← hsel_z, ← hte_eq, ← htr_eq, hmi_z] at hcore
  exact prop_uebound_abstract hpos (pointwiseSelectionMinWeight_ne_top Z' T' P z) hcore

/-- **Real-valued square-root repaired Proposition 3 (`P.map Z`-almost everywhere)**: at
`P.map Z`-almost every `z` where `0 < pointwiseSelectionMinWeight Z T P z` and both conditional
mutual information and train KL divergence are finite, the explicit square-root bound holds. -/
theorem prop_uebound_ae_real {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    ∀ᵐ z ∂(P.map Z), 0 < pointwiseSelectionMinWeight Z T P z →
      sampleCondMutualInfo Y T Z P z ≠ ∞ →
      klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z) ≠ ∞ →
      (jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z)).toReal ≤
        (Real.sqrt ((1 / (2 * (pointwiseSelectionMinWeight Z T P z).toReal)) *
            (sampleCondMutualInfo Y T Z P z).toReal) +
          Real.sqrt ((1 / 2 : ℝ) *
            (klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)).toReal)) ^ 2 := by
  filter_upwards [prop_uebound_ae hZ hY hT qYZ] with z hz hpos hcmi hkl
  exact toReal_jsd_le_of_ennreal_bound hpos hcmi hkl (hz hpos)

private lemma pointwiseSelectionMinWeight_ae_eq_of_indepFun
    {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    {Z : Ω → ζ} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hT : AEMeasurable T P) (hind : Z ⟂ᵢ[P] T) :
    ∀ᵐ z ∂(P.map Z), pointwiseSelectionMinWeight Z T P z = selectionMinWeight T P := by
  have hjoint : P.map (fun ω ↦ (Z ω, T ω)) = (P.map Z) ⊗ₘ Kernel.const ζ (P.map T) := by
    rw [Measure.compProd_const, ← indepFun_iff_map_prod_eq_prod_map_map hZ hT]
    exact hind
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ hT hjoint] with z hz
  rw [pointwiseSelectionMinWeight_def, selectionMinWeight_def, hz, Kernel.const_apply,
    Measure.map_apply_of_aemeasurable hT (measurableSet_singleton false),
    Measure.map_apply_of_aemeasurable hT (measurableSet_singleton true)]

/-- **Exact recovery of the paper's global-$\alpha$ Proposition 3 under zero latent covariate
shift** ($Z \perp_P T$, `ℝ≥0∞` form): when `Z` and `T` are independent under `P` and
`0 < selectionMinWeight T P`, the bound holds `P.map Z`-almost everywhere with the global weight
`selectionMinWeight T P`. -/
theorem prop_uebound_of_indepFun {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P)
    (hind : Z ⟂ᵢ[P] T) (hα : 0 < selectionMinWeight T P)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    ∀ᵐ z ∂(P.map Z),
      jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z) ≤
        (((2 * selectionMinWeight T P)⁻¹ * sampleCondMutualInfo Y T Z P z) ^ (2⁻¹ : ℝ) +
          ((2⁻¹ : ℝ≥0∞) * klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)) ^
            (2⁻¹ : ℝ)) ^ 2 := by
  filter_upwards [prop_uebound_ae hZ hY hT qYZ,
    pointwiseSelectionMinWeight_ae_eq_of_indepFun hZ hT hind] with z hz hwt
  rw [← hwt]; exact hz (hwt.symm ▸ hα)

/-- **Real-valued global-$\alpha$ Proposition 3 under zero latent covariate shift** ($Z \perp_P T$):
explicit square-root-sum-squared bound `P.map Z`-almost everywhere whenever the conditional mutual
information and train KL divergence are finite. -/
theorem prop_uebound_of_indepFun_real {Ω ζ β : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {Z : Ω → ζ} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P)
    (hind : Z ⟂ᵢ[P] T) (hα : 0 < selectionMinWeight T P)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    ∀ᵐ z ∂(P.map Z),
      sampleCondMutualInfo Y T Z P z ≠ ∞ →
      klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z) ≠ ∞ →
      (jensenShannonDiv (condDistrib Y Z (testMeasure T P) z) (qYZ z)).toReal ≤
        (Real.sqrt ((1 / (2 * (selectionMinWeight T P).toReal)) *
            (sampleCondMutualInfo Y T Z P z).toReal) +
          Real.sqrt ((1 / 2 : ℝ) *
            (klDiv (condDistrib Y Z (trainMeasure T P) z) (qYZ z)).toReal)) ^ 2 := by
  filter_upwards [prop_uebound_ae_real hZ hY hT qYZ,
    pointwiseSelectionMinWeight_ae_eq_of_indepFun hZ hT hind] with z hz hwt hcmi hkl
  rw [← hwt]; exact hz (hwt.symm ▸ hα) hcmi hkl

end CounterexampleAndRepairs

end PointwiseUEBound

end Papers.arxiv_2106_03783
