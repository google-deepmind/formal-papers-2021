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

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2106_09920.Defs
public import Papers.arxiv_2106_09920.AlphaLoss
public import Papers.arxiv_2106_09920.PopulationBlunting
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Global Population Bounds for Fixed `α`-Loss

Constructive bounds (`Section 4` `main.tex:583–605`, `Appendix A.5` `main.tex:1416–1645`,
standard Lean axioms). Source notes: `counterexample_remark_excessLogitEdge_lt_one`
(`main.tex:1497`), `counterexample_binEntropy_est_bound` (`main.tex:1632–1640`) vs. sharp
`binEntropy_est_bound`.
-/

public section
namespace Papers.arxiv_2106_09920
open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Logistic convexity bound and pointwise tilted log bounds -/

private lemma one_add_exp_eq_exp_mul (u : ℝ) :
    1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) := by
  rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
private lemma one_add_exp_neg_inv_eq (B : ℝ) :
    (1 + Real.exp (-B))⁻¹ = Real.exp B / (1 + Real.exp B) := by
  have := Real.exp_pos B; rw [Real.exp_neg]; field_simp; ring
private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have h1 (t : ℝ) : HasDerivAt (fun s ↦ Real.log (1 + Real.exp s)) (Real.sigmoid t) t := by
    rw [Real.sigmoid_def, one_add_exp_neg_inv_eq]; exact (((Real.hasDerivAt_exp t).const_add
      1).log (by positivity)).congr_deriv (by ring)
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr fun t ↦ (h1 t).continuousAt).continuousOn
    (fun t _ ↦ (h1 t).differentiableAt.differentiableWithinAt) fun a _ b _ hab ↦ ?_
  rw [show deriv (fun s ↦ Real.log (1 + Real.exp s)) = Real.sigmoid from
      funext fun t ↦ (h1 t).deriv, Real.sigmoid_def, Real.sigmoid_def]
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg hab)])

/-- Convexity upper bound for the logistic log-partition function on `[-B, B]`. -/
theorem log_one_add_exp_mul_le {B z : ℝ} (hB : 0 < B) (hz : |z| ≤ B) (α : ℝ) : Real.log (1 +
    Real.exp (α * z)) ≤ Real.log (1 + Real.exp (α * B)) - ((B - z) / 2) * α := by
  obtain ⟨_, _⟩ := abs_le.mp hz; set a := (B + z) / (2 * B); set b := (B - z) / (2 * B)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hc := convexOn_log_one_add_exp.2 (mem_univ (α * B)) (mem_univ (-(α * B)))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)) hab
  dsimp only at hc
  rw [show a • (α * B) + b • (-(α * B)) = α * z by simp only [smul_eq_mul, a, b]; field_simp; ring,
    smul_eq_mul, smul_eq_mul, show Real.log (1 + Real.exp (-(α * B))) = -(α * B) +
      Real.log (1 + Real.exp (α * B)) by rw [one_add_exp_eq_exp_mul (-(α * B)), neg_neg,
        Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]] at hc
  linarith [show (a + b) * Real.log (1 + Real.exp (α * B)) - (b * B) * α = Real.log (1 +
    Real.exp (α * B)) - ((B - z) / 2) * α by rw [hab, one_mul]; dsimp [b]; field_simp]

private lemma mem_Ioo_of_clipped_bounds {B v : ℝ} (hlo : (1 + Real.exp B)⁻¹ ≤ v)
    (hhi : v ≤ Real.exp B / (1 + Real.exp B)) : v ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by positivity) hlo,
    lt_of_le_of_lt hhi ((div_lt_one (by positivity)).mpr (by linarith))⟩
private lemma abs_logit_le_of_clipped_bounds {B v : ℝ} (hlo : (1 + Real.exp B)⁻¹ ≤ v)
    (hhi : v ≤ Real.exp B / (1 + Real.exp B)) : |logit v| ≤ B := by
  have hv := mem_Ioo_of_clipped_bounds hlo hhi; have hm := strictMonoOn_logit.monotoneOn
  exact abs_le.mpr ⟨(by simpa [logit_sigmoid] using hm ⟨Real.sigmoid_pos (-B),
      Real.sigmoid_lt_one (-B)⟩ hv (by simpa [Real.sigmoid_def] using hlo)),
    (by simpa [logit_sigmoid] using hm hv ⟨Real.sigmoid_pos B, Real.sigmoid_lt_one B⟩
          (by rwa [Real.sigmoid_def, one_add_exp_neg_inv_eq]))⟩
private lemma neg_log_alphaTiltedProb_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    -Real.log (alphaTiltedProb α v) = Real.log (1 + Real.exp (-(α * logit v))) := by
  rw [alphaTiltedProb_eq_sigmoid_mul_logit hv, Real.sigmoid_def, Real.log_inv, neg_neg]
private lemma neg_log_one_sub_alphaTiltedProb_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    -Real.log (1 - alphaTiltedProb α v) = Real.log (1 + Real.exp (α * logit v)) := by
  rw [← alphaTiltedProb_one_sub hv α, neg_log_alphaTiltedProb_eq
    ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩, logit_one_sub hv, mul_neg, neg_neg]

/-- Upper bound on `-log (alphaTiltedProb α v)` for `v` in the clipped logit interval `[-B, B]`. -/
theorem neg_log_alphaTiltedProb_le {B v : ℝ} (hB : 0 < B) (hlo : (1 + Real.exp B)⁻¹ ≤ v)
    (hhi : v ≤ Real.exp B / (1 + Real.exp B)) (α : ℝ) : -Real.log (alphaTiltedProb α v) ≤
      Real.log (1 + Real.exp (α * B)) - α * (B + logit v) / 2 := by
  rw [neg_log_alphaTiltedProb_eq (mem_Ioo_of_clipped_bounds hlo hhi), ← mul_neg]
  exact (log_one_add_exp_mul_le hB
    (abs_neg (logit v) ▸ abs_logit_le_of_clipped_bounds hlo hhi) α).trans_eq (by ring)

/-- Upper bound on `-log (1 - alphaTiltedProb α v)` for `v` in the clipped logit interval. -/
theorem neg_log_one_sub_alphaTiltedProb_le {B v : ℝ} (hB : 0 < B) (hlo : (1 + Real.exp B)⁻¹ ≤ v)
    (hhi : v ≤ Real.exp B / (1 + Real.exp B)) (α : ℝ) : -Real.log (1 - alphaTiltedProb α v) ≤
      Real.log (1 + Real.exp (α * B)) - α * (B - logit v) / 2 := by
  rw [neg_log_one_sub_alphaTiltedProb_eq (mem_Ioo_of_clipped_bounds hlo hhi)]
  exact (log_one_add_exp_mul_le hB (abs_logit_le_of_clipped_bounds hlo hhi) α).trans_eq (by ring)

private lemma log_one_add_exp_eq_max_add (z : ℝ) :
    Real.log (1 + Real.exp z) = max 0 z + Real.log (1 + Real.exp (-|z|)) := by
  rw [show 1 + Real.exp z = Real.exp (max 0 z) * (1 + Real.exp (-|z|)) by rcases le_total 0 z
      with h | h <;> [rw [max_eq_right h, abs_of_nonneg h, ← one_add_exp_eq_exp_mul];
        rw [max_eq_left h, abs_of_nonpos h, neg_neg, Real.exp_zero, one_mul]],
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
private lemma log_one_add_exp_le_max_add_exp (C z : ℝ) (hz : C ≤ |z|) :
    Real.log (1 + Real.exp z) ≤ max 0 z + Real.exp (-C) := by
  rw [log_one_add_exp_eq_max_add]; linarith [Real.log_le_sub_one_of_pos
    (by positivity : 0 < 1 + Real.exp (-|z|)), Real.exp_le_exp.mpr (neg_le_neg hz)]
private lemma log_one_add_exp_le_abs_add_log_two (u : ℝ) :
    Real.log (1 + Real.exp u) ≤ |u| + Real.log 2 := by
  rw [log_one_add_exp_eq_max_add]; exact add_le_add (max_le (abs_nonneg u) (le_abs_self u))
    (Real.log_le_log (by positivity)
      (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))]))

/-! ### Section 2: Clipped support, conditional measures, joint distribution, and logit-edge -/

/-- Support of points whose twisted posterior lies in the clipped logit interval `[-B, B]`. -/
def clippedSet {X : Type*} (ηt : X → ℝ) (B : ℝ) : Set X :=
  {x | (1 + Real.exp B)⁻¹ ≤ ηt x ∧ ηt x ≤ (1 + Real.exp (-B))⁻¹}
lemma clippedSet_def {X : Type*} (ηt : X → ℝ) (B : ℝ) :
    clippedSet ηt B = {x | (1 + Real.exp B)⁻¹ ≤ ηt x ∧ ηt x ≤ (1 + Real.exp (-B))⁻¹} := by rfl
@[simp] lemma mem_clippedSet_iff {X : Type*} (ηt : X → ℝ) (B : ℝ) (x : X) :
    x ∈ clippedSet ηt B ↔ (1 + Real.exp B)⁻¹ ≤ ηt x ∧ ηt x ≤ (1 + Real.exp (-B))⁻¹ := by rfl
lemma measurableSet_clippedSet {X : Type*} [MeasurableSpace X] {ηt : X → ℝ}
    (ht : Measurable ηt) (B : ℝ) : MeasurableSet (clippedSet ηt B) :=
  (measurableSet_Ici.preimage ht).inter (measurableSet_Iic.preimage ht)
lemma abs_logit_le_of_mem_clippedSet {X : Type*} {ηt : X → ℝ} {B : ℝ} {x : X}
    (hx : x ∈ clippedSet ηt B) : |logit (ηt x)| ≤ B :=
  abs_logit_le_of_clipped_bounds hx.1 (one_add_exp_neg_inv_eq B ▸ hx.2)
lemma mem_Ioo_of_mem_clippedSet {X : Type*} {ηt : X → ℝ} {B : ℝ} {x : X}
    (hx : x ∈ clippedSet ηt B) : ηt x ∈ Ioo (0 : ℝ) 1 :=
  mem_Ioo_of_clipped_bounds hx.1 (one_add_exp_neg_inv_eq B ▸ hx.2)

/-- Weight `p(B)` of the clipped support under `M`. -/
noncomputable def clippedWeight {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt : X → ℝ) (B : ℝ) : ℝ := M.real (clippedSet ηt B)
lemma clippedWeight_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt : X → ℝ) (B : ℝ) :
    clippedWeight M ηt B = M.real (clippedSet ηt B) := by rfl
lemma clippedWeight_nonneg {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt : X → ℝ)
    (B : ℝ) : 0 ≤ clippedWeight M ηt B := ENNReal.toReal_nonneg
lemma clippedWeight_le_one {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] (ηt : X → ℝ) (B : ℝ) : clippedWeight M ηt B ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ
lemma one_sub_clippedWeight {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηt : X → ℝ} (ht : Measurable ηt) (B : ℝ) :
    1 - clippedWeight M ηt B = M.real (clippedSet ηt B)ᶜ := by
  rw [clippedWeight_def, measureReal_compl (measurableSet_clippedSet ht B), probReal_univ]

/-- Marginal distribution `M(B)` conditioned on the clipped support. -/
noncomputable def clippedMeasure {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt : X → ℝ) (B : ℝ) : Measure X := ProbabilityTheory.cond M (clippedSet ηt B)
lemma clippedMeasure_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt : X → ℝ) (B : ℝ) :
    clippedMeasure M ηt B = ProbabilityTheory.cond M (clippedSet ηt B) := by rfl

/-- Conditional distribution `M(B̄)` on the complement of the clipped support. -/
noncomputable def complClippedMeasure {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt : X → ℝ) (B : ℝ) : Measure X := ProbabilityTheory.cond M (clippedSet ηt B)ᶜ
lemma complClippedMeasure_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt : X → ℝ)
    (B : ℝ) : complClippedMeasure M ηt B = ProbabilityTheory.cond M (clippedSet ηt B)ᶜ := by rfl
private lemma cond_eq_inv_smul_restrict {X : Type*} [MeasurableSpace X] (M : Measure X)
    {s : Set X} (hs : MeasurableSet s) : ProbabilityTheory.cond M s = (M s)⁻¹ • M.restrict s := by
  ext t ht; rw [ProbabilityTheory.cond_apply hs, smul_apply, Measure.restrict_apply ht,
    smul_eq_mul, inter_comm]

/-- Joint distribution on `X × Bool` induced by marginal `M` and clean posterior `η_c`. -/
noncomputable def jointMeasure {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηc : X → ℝ) : Measure (X × Bool) :=
  (M.withDensity fun x ↦ ENNReal.ofReal (ηc x)).prod (Measure.dirac true) +
    (M.withDensity fun x ↦ ENNReal.ofReal (1 - ηc x)).prod (Measure.dirac false)
lemma jointMeasure_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηc : X → ℝ) :
    jointMeasure M ηc = (M.withDensity fun x ↦ ENNReal.ofReal (ηc x)).prod (Measure.dirac true) +
      (M.withDensity fun x ↦ ENNReal.ofReal (1 - ηc x)).prod (Measure.dirac false) := by rfl

/-- `jointMeasure M ηc` is a probability measure when `M` is and `η_c(x) ∈ [0, 1]` `M`-a.e. -/
theorem isProbabilityMeasure_jointMeasure {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηc : X → ℝ} (hc_meas : Measurable ηc)
    (hc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (jointMeasure M ηc) := by
  refine ⟨?_⟩
  have hm1 : Measurable fun x ↦ ENNReal.ofReal (ηc x) := ENNReal.measurable_ofReal.comp hc_meas
  have hsum : (fun x ↦ ENNReal.ofReal (ηc x) + ENNReal.ofReal (1 - ηc x)) =ᵐ[M] fun _ ↦ 1 :=
    hc.mono fun _ h ↦ by simp [← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2)]
  rw [jointMeasure_def, add_apply, ← univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp [withDensity_apply _ .univ, ← lintegral_add_left hm1, lintegral_congr_ae hsum]

private lemma integrable_mul_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} (hwm : Measurable w) (hw : ∀ᵐ x ∂μ, w x ∈ Icc (0 : ℝ) 1) (hf : Integrable f μ) :
    Integrable (fun x ↦ w x * f x) μ := hf.bdd_mul (c := 1) hwm.aestronglyMeasurable
  (hw.mono fun _ h ↦ by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
private lemma integral_withDensity_prod_dirac {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsFiniteMeasure M] {w : X → ℝ} (hwm : Measurable w) (hw : ∀ᵐ x ∂M, w x ∈ Icc (0 : ℝ) 1)
    {g : X × Bool → ℝ} (b : Bool) (hg : Integrable (fun x ↦ g (x, b)) M) :
    Integrable g ((M.withDensity fun x ↦ ENNReal.ofReal (w x)).prod (Measure.dirac b)) ∧
      ∫ z, g z ∂((M.withDensity fun x ↦ ENNReal.ofReal (w x)).prod (Measure.dirac b)) =
        ∫ x, w x * g (x, b) ∂M := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (w x) := ENNReal.measurable_ofReal.comp hwm
  rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right b).integrable_map_iff,
    (measurableEmbedding_prod_mk_right b).integral_map,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ ↦ by simp)]
  exact ⟨hg.mono_measure <| (withDensity_mono <| hw.mono fun _ h ↦ by
      simpa using ENNReal.ofReal_le_one.mpr h.2).trans_eq withDensity_one,
    integral_congr_ae (hw.mono fun _ h ↦ by simp [ENNReal.toReal_ofReal h.1])⟩

/-- Disintegration of expectation against `jointMeasure M ηc`. -/
theorem integral_jointMeasure {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsFiniteMeasure M] {ηc : X → ℝ} (hc_meas : Measurable ηc)
    (hc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) {g : X × Bool → ℝ}
    (hg1 : Integrable (fun x ↦ g (x, true)) M) (hg2 : Integrable (fun x ↦ g (x, false)) M) :
    ∫ z, g z ∂jointMeasure M ηc = ∫ x, ηc x * g (x, true) + (1 - ηc x) * g (x, false) ∂M := by
  have hc1 : ∀ᵐ x ∂M, 1 - ηc x ∈ Icc (0 : ℝ) 1 :=
    hc.mono fun _ hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hsub : Measurable fun x ↦ 1 - ηc x := measurable_const.sub hc_meas
  obtain ⟨hi1, he1⟩ := integral_withDensity_prod_dirac M hc_meas hc true hg1
  obtain ⟨hi2, he2⟩ := integral_withDensity_prod_dirac M hsub hc1 false hg2
  rw [jointMeasure_def, integral_add_measure hi1 hi2, he1, he2,
    ← integral_add (integrable_mul_Icc hc_meas hc hg1) (integrable_mul_Icc hsub hc1 hg2)]

private lemma integral_jointMeasure_labelSign {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsFiniteMeasure M] {ηc f : X → ℝ} (hc_meas : Measurable ηc)
    (hc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) (hf : Integrable f M) :
    ∫ z, labelSign z.2 * f z.1 ∂jointMeasure M ηc = ∫ x, (2 * ηc x - 1) * f x ∂M := by
  rw [integral_jointMeasure M hc_meas hc (by simpa using hf) (by simpa using hf.neg)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp; ring)

/-- Clipped logit-edge `η(B) = (1 / B) * E_{(X, Y) ~ D(B)}[Y * logit(η_t(X))]`. -/
noncomputable def logitEdge {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt ηc : X → ℝ) (B : ℝ) : ℝ :=
  (1 / B) * ∫ z, labelSign z.2 * logit (ηt z.1) ∂jointMeasure (clippedMeasure M ηt B) ηc
lemma logitEdge_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt ηc : X → ℝ) (B : ℝ) :
    logitEdge M ηt ηc B = (1 / B) *
      ∫ z, labelSign z.2 * logit (ηt z.1) ∂jointMeasure (clippedMeasure M ηt B) ηc := by rfl

private lemma measurable_logit_comp {X : Type*} [MeasurableSpace X] {ηt : X → ℝ}
    (ht_meas : Measurable ηt) : Measurable (fun x ↦ logit (ηt x)) := by
  simp_rw [logit_def]; exact Real.measurable_log.comp (ht_meas.div (measurable_const.sub ht_meas))
private lemma integrable_logit_clippedMeasure {X : Type*} [MeasurableSpace X] (M : Measure X)
    {ηt : X → ℝ} (ht_meas : Measurable ηt) (B : ℝ) :
    Integrable (fun x ↦ logit (ηt x)) (clippedMeasure M ηt B) := by
  rw [clippedMeasure_def]; refine Integrable.of_bound (measurable_logit_comp
    ht_meas).aestronglyMeasurable (max B 0) ((ProbabilityTheory.ae_cond_mem
      (measurableSet_clippedSet ht_meas B)).mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs]; exact (abs_logit_le_of_mem_clippedSet hx).trans (le_max_left B 0)

/-- The clipped logit-edge satisfies `|η(B)| ≤ 1` for any `B > 0`. -/
theorem abs_logitEdge_le_one {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsFiniteMeasure M] {ηt ηc : X → ℝ} (ht_meas : Measurable ηt) (hc_meas : Measurable ηc)
    (hc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) {B : ℝ} (hB : 0 < B) :
    |logitEdge M ηt ηc B| ≤ 1 := by
  rw [logitEdge_def, abs_mul, abs_of_pos (one_div_pos.mpr hB)]
  by_cases hM : M (clippedSet ηt B) = 0
  · simp [jointMeasure_def, clippedMeasure_def,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hM]
  · set μ := ProbabilityTheory.cond M (clippedSet ηt B)
    have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hM
    have hcc := ProbabilityTheory.cond_absolutelyContinuous (s := clippedSet ηt B) hc
    rw [show clippedMeasure M ηt B = μ from rfl, integral_jointMeasure_labelSign μ hc_meas hcc
        (integrable_logit_clippedMeasure M ht_meas B), ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const ?_).trans_eq
      (by rw [probReal_univ, mul_one])) (one_div_pos.mpr hB).le).trans_eq
      (one_div_mul_cancel hB.ne')
    filter_upwards [hcc, ProbabilityTheory.ae_cond_mem (measurableSet_clippedSet ht_meas B)]
      with x hxc hxclip
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith [hxc.1], by linarith [hxc.2]⟩)
      (abs_logit_le_of_mem_clippedSet hxclip) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

/-- Optimal global hyperparameter `α* = logit ((1 + η(B)) / 2) / B`. -/
noncomputable def optAlpha (ηB B : ℝ) : ℝ := logit ((1 + ηB) / 2) / B
lemma optAlpha_def (ηB B : ℝ) : optAlpha ηB B = logit ((1 + ηB) / 2) / B := by rfl

/-- Tail excess logit-edge `η(B̄)` on the unclipped complement. -/
noncomputable def excessLogitEdge {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt ηc : X → ℝ) (B αStar : ℝ) : ℝ :=
  (1 / B) * ∫ z, max 0 (-Real.sign αStar * labelSign z.2 * logit (ηt z.1))
    ∂jointMeasure (complClippedMeasure M ηt B) ηc
lemma excessLogitEdge_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt ηc : X → ℝ)
    (B αStar : ℝ) : excessLogitEdge M ηt ηc B αStar = (1 / B) * ∫ z, max 0 (-Real.sign αStar *
      labelSign z.2 * logit (ηt z.1)) ∂jointMeasure (complClippedMeasure M ηt B) ηc := by rfl

/-- Linearized surrogate upper bound `L(α) = log(1 + exp(α B)) - α (B + B η(B)) / 2`. -/
noncomputable def surrogateUpperBound (ηB B α : ℝ) : ℝ :=
  Real.log (1 + Real.exp (α * B)) - α * (B + B * ηB) / 2
lemma surrogateUpperBound_def (ηB B α : ℝ) :
    surrogateUpperBound ηB B α = Real.log (1 + Real.exp (α * B)) - α * (B + B * ηB) / 2 := by rfl

/-! ### Section 3: Global population cross-entropy and KL-divergence bounds -/

private lemma optAlpha_mul_eq_log {ηB B : ℝ} (hB : B ≠ 0) (hηB : |ηB| < 1) :
    optAlpha ηB B * B = Real.log ((1 + ηB) / (1 - ηB)) := by
  obtain ⟨_, _⟩ := abs_lt.mp hηB; rw [optAlpha_def, div_mul_cancel₀ _ hB, logit_def]
  congr 1; rw [div_eq_div_iff (by linarith) (by linarith)]; ring
private lemma abs_log_one_add_div_one_sub {η : ℝ} (hη : |η| < 1) :
    |Real.log ((1 + η) / (1 - η))| = Real.log ((1 + |η|) / (1 - |η|)) := by
  have hge : 1 ≤ (1 + |η|) / (1 - |η|) :=
    (one_le_div (by linarith [abs_lt.mp hη])).mpr (by linarith [abs_nonneg η])
  rcases le_total 0 η with h | h
  · rw [abs_of_nonneg h] at hge ⊢; rw [abs_of_nonneg (Real.log_nonneg hge)]
  · rw [show (1 + η) / (1 - η) = ((1 + |η|) / (1 - |η|))⁻¹ by
        (rw [abs_of_nonpos h, inv_div]; ring),
      Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hge)]
private lemma mul_abs_optAlpha_eq_log {ηB B : ℝ} (hB : 0 < B) (hηB : |ηB| < 1) :
    B * |optAlpha ηB B| = Real.log ((1 + |ηB|) / (1 - |ηB|)) := by nth_rw 1 [← abs_of_pos hB]; rw
  [← abs_mul, mul_comm B, optAlpha_mul_eq_log hB.ne' hηB, abs_log_one_add_div_one_sub hηB]
private lemma surrogateUpperBound_optAlpha {ηB B : ℝ} (hB : B ≠ 0) (hηB : |ηB| < 1) :
    surrogateUpperBound ηB B (optAlpha ηB B) = Real.binEntropy ((1 + ηB) / 2) := by
  obtain ⟨_, _⟩ := abs_lt.mp hηB; set q : ℝ := (1 + ηB) / 2
  have hq : 0 < q ∧ 0 < 1 - q := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hBa : optAlpha ηB B * B = Real.log (q / (1 - q)) := by
    rw [optAlpha_mul_eq_log hB hηB]; congr 1; rw [div_eq_div_iff (by linarith) hq.2.ne']; ring
  rw [surrogateUpperBound_def, show optAlpha ηB B * (B + B * ηB) / 2 = q * Real.log (q / (1 - q))
      by (rw [← hBa]; dsimp [q]; ring), show 1 + Real.exp (optAlpha ηB B * B) = (1 - q)⁻¹ by
      (rw [hBa, Real.exp_log (div_pos hq.1 hq.2), one_add_div hq.2.ne', sub_add_cancel, one_div]),
    Real.log_inv, Real.log_div hq.1.ne' hq.2.ne',
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring
private lemma setIntegral_le_real_mul_of_ae {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {s : Set X} (hs : MeasurableSet s) (hs_pos : 0 < M s)
    {f g : X → ℝ} (hf : IntegrableOn f s M) (hg : Integrable g (ProbabilityTheory.cond M s))
    (hle : ∀ᵐ x ∂ProbabilityTheory.cond M s, f x ≤ g x) {c : ℝ}
    (heq : ∫ x, g x ∂ProbabilityTheory.cond M s = c) : ∫ x in s, f x ∂M ≤ M.real s * c := by
  rw [show ∫ x in s, f x ∂M = M.real s * ∫ x, f x ∂ProbabilityTheory.cond M s by
      (rw [cond_eq_inv_smul_restrict M hs, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        Measure.real_def, mul_inv_cancel_left₀
          (ENNReal.toReal_pos hs_pos.ne' (measure_ne_top M s)).ne']), ← heq]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae ((cond_eq_inv_smul_restrict M hs).symm ▸
    hf.smul_measure (ENNReal.inv_ne_top.mpr hs_pos.ne')) hg hle) ENNReal.toReal_nonneg
private lemma norm_pointwiseCE_le_abs_logit {c t α : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : ‖pointwiseCE c t α‖ ≤ |α| * |logit t| + Real.log 2 := by
  have h1 := log_one_add_exp_le_abs_add_log_two (-(α * logit t))
  have h2 := log_one_add_exp_le_abs_add_log_two (α * logit t)
  simp only [abs_neg, abs_mul] at h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (pointwiseCE_nonneg hc (Ioo_subset_Icc_self ht) α),
    pointwiseCE_def, neg_log_alphaTiltedProb_eq ht, neg_log_one_sub_alphaTiltedProb_eq ht]
  linarith [mul_le_mul_of_nonneg_left h1 hc.1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc.2)]
private lemma pointwiseCE_le_tail {c t α : ℝ} (B : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hB : B ≤ |logit t|) : pointwiseCE c t α ≤
      |α| * (c * max 0 (-Real.sign α * logit t) + (1 - c) * max 0 (Real.sign α * logit t)) +
        Real.exp (-(B * |α|)) := by
  have hbd (s : ℝ) (hs : |s| = 1) : Real.log (1 + Real.exp (s * α * (-logit t))) ≤
      |α| * max 0 (-Real.sign α * s * logit t) + Real.exp (-(B * |α|)) := by
    have hl := log_one_add_exp_le_max_add_exp (B * |α|) (s * α * (-logit t)) (by
      rw [abs_mul, abs_mul, hs, one_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left hB (abs_nonneg _))
    have heq : s * α * (-logit t) = |α| * (-Real.sign α * s * logit t) := by
      rcases lt_trichotomy α 0 with h | rfl | h <;>
        [rw [Real.sign_of_neg h, abs_of_neg h]; simp; rw [Real.sign_of_pos h, abs_of_pos h]] <;>
        ring
    nth_rw 2 [heq] at hl
    rwa [← mul_zero |α|, ← mul_max_of_nonneg _ _ (abs_nonneg α)] at hl
  have h1 : Real.log (1 + Real.exp (-(α * logit t))) ≤ |α| * max 0 (-Real.sign α * logit t) +
      Real.exp (-(B * |α|)) := by simpa using hbd 1 abs_one
  have h2 : Real.log (1 + Real.exp (α * logit t)) ≤ |α| * max 0 (Real.sign α * logit t) +
      Real.exp (-(B * |α|)) := by simpa using hbd (-1) (by norm_num)
  rw [pointwiseCE_def, neg_log_alphaTiltedProb_eq ht, neg_log_one_sub_alphaTiltedProb_eq ht]
  linarith [mul_le_mul_of_nonneg_left h1 hc.1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc.2)]

/-- Global constructive cross-entropy upper bound at `α* = logit ((1 + η(B)) / 2) / B`
generalizing to the unclipped case `p(B) ≤ 1`. -/
theorem popCrossEntropy_optAlpha_le {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηt ηc : X → ℝ} (hc_meas : Measurable ηc)
    (ht_meas : Measurable ηt) {B : ℝ} (hB : 0 < B) (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1)
    (hclip_pos : 0 < M (clippedSet ηt B)) (hηB : |logitEdge M ηt ηc B| < 1)
    (hηt_compl : ∀ᵐ x ∂M.restrict (clippedSet ηt B)ᶜ, ηt x ∈ Ioo (0 : ℝ) 1)
    (hint_compl : Integrable (fun x ↦ |logit (ηt x)|) (M.restrict (clippedSet ηt B)ᶜ)) :
    let p := clippedWeight M ηt B; let ηB := logitEdge M ηt ηc B
    let αStar := optAlpha ηB B; let ηBar := excessLogitEdge M ηt ηc B αStar
    popCrossEntropy M ηt ηc (fun _ ↦ αStar) ≤ p * Real.binEntropy ((1 + ηB) / 2) +
      (1 - p) * (ηBar * Real.log ((1 + |ηB|) / (1 - |ηB|)) + (1 - |ηB|) / (1 + |ηB|)) := by
  intro p ηB αStar ηBar; set S := clippedSet ηt B; have hS := measurableSet_clippedSet ht_meas B
  let ce : X → ℝ := fun x ↦ pointwiseCE (ηc x) (ηt x) αStar
  have hce_m : Measurable ce := measurable_pointwiseCE hc_meas ht_meas measurable_const
  have hint_S : IntegrableOn ce S M := Integrable.of_bound hce_m.aestronglyMeasurable
      (|αStar| * B + Real.log 2) <| by
    filter_upwards [ae_restrict_of_ae hηc, ae_restrict_mem hS] with x hxc hxS
    linarith [norm_pointwiseCE_le_abs_logit (α := αStar) hxc (mem_Ioo_of_mem_clippedSet hxS),
      mul_le_mul_of_nonneg_left (abs_logit_le_of_mem_clippedSet hxS) (abs_nonneg αStar)]
  have hint_Sc : IntegrableOn ce Sᶜ M := ((hint_compl.const_mul |αStar|).add
      (integrable_const (Real.log 2))).mono' hce_m.aestronglyMeasurable <| by
    filter_upwards [ae_restrict_of_ae hηc, hηt_compl] with x hxc hxt
    rw [Pi.add_apply]; exact norm_pointwiseCE_le_abs_logit hxc hxt
  have hclip_le : ∫ x in S, ce x ∂M ≤ p * Real.binEntropy ((1 + ηB) / 2) := by
    set μ := ProbabilityTheory.cond M S; have hcc := ProbabilityTheory.cond_absolutelyContinuous
      (s := S) hηc; have hint_log := integrable_logit_clippedMeasure M ht_meas B
    have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hclip_pos.ne'
    have hterm : Integrable (fun x ↦ (2 * ηc x - 1) * logit (ηt x)) μ :=
      hint_log.bdd_mul (c := 1) ((hc_meas.const_mul 2).sub_const 1).aestronglyMeasurable
        (Eventually.mono hcc fun _ h ↦ by
          rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
    have hpw : ∀ᵐ x ∂μ, ce x ≤ Real.log (1 + Real.exp (αStar * B)) - αStar * B / 2 -
        (αStar / 2) * ((2 * ηc x - 1) * logit (ηt x)) := by
      filter_upwards [hcc, ProbabilityTheory.ae_cond_mem hS] with x hxc hxS
      have hhi := one_add_exp_neg_inv_eq B ▸ hxS.2; dsimp only [ce]; rw [pointwiseCE_def]
      linarith [mul_le_mul_of_nonneg_left (neg_log_alphaTiltedProb_le hB hxS.1 hhi αStar) hxc.1,
        mul_le_mul_of_nonneg_left (neg_log_one_sub_alphaTiltedProb_le hB hxS.1 hhi αStar)
          (sub_nonneg.mpr hxc.2)]
    rw [show p = clippedWeight M ηt B from rfl, clippedWeight_def]
    refine setIntegral_le_real_mul_of_ae M hS hclip_pos hint_S
      ((integrable_const _).sub (hterm.const_mul _)) hpw ?_
    rw [Pi.sub_def, integral_sub (integrable_const _) (hterm.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, ← integral_jointMeasure_labelSign μ hc_meas
        hcc hint_log, show ∫ z, labelSign z.2 * logit (ηt z.1) ∂jointMeasure μ ηc = B * ηB by
        (dsimp only [ηB]; rw [logitEdge_def, show clippedMeasure M ηt B = μ from rfl, ← mul_assoc,
          mul_one_div_cancel hB.ne', one_mul]), ← surrogateUpperBound_optAlpha hB.ne' hηB,
      surrogateUpperBound_def]; ring
  have hcompl_le : ∫ x in Sᶜ, ce x ∂M ≤
      (1 - p) * (ηBar * Real.log ((1 + |ηB|) / (1 - |ηB|)) + (1 - |ηB|) / (1 + |ηB|)) := by
    by_cases hSc : M Sᶜ = 0
    · rw [show p = clippedWeight M ηt B from rfl, one_sub_clippedWeight M ht_meas B]
      rw [Measure.real_def, hSc, Measure.restrict_eq_zero.mpr hSc]; simp
    · set μ := ProbabilityTheory.cond M Sᶜ
      have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hSc
      have hcc := ProbabilityTheory.cond_absolutelyContinuous (s := Sᶜ) hηc
      have hxtc : ∀ᵐ x ∂μ, ηt x ∈ Ioo (0 : ℝ) 1 := by
        dsimp only [μ]; rw [cond_eq_inv_smul_restrict M hS.compl, ae_iff, smul_apply, smul_eq_mul,
          ae_iff.mp hηt_compl, mul_zero]
      let gT : X × Bool → ℝ := fun z ↦ max 0 (-Real.sign αStar * labelSign z.2 * logit (ηt z.1))
      have hgT (b : Bool) : Integrable (fun x ↦ gT (x, b)) μ :=
        ((cond_eq_inv_smul_restrict M hS.compl).symm ▸ hint_compl.smul_measure
          (ENNReal.inv_ne_top.mpr hSc)).mono (by dsimp only [gT]; exact (measurable_const.max
            ((measurable_logit_comp ht_meas).const_mul _)).aestronglyMeasurable)
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
            (le_max_left _ _), abs_abs]; exact max_le (abs_nonneg _) ((le_abs_self _).trans <| by
              rcases Real.sign_apply_eq αStar with hs | hs | hs <;> simp [hs, abs_mul]))
      have hcint : Integrable (fun x ↦ ηc x * gT (x, true) + (1 - ηc x) * gT (x, false)) μ :=
        (integrable_mul_Icc hc_meas hcc (hgT true)).add (integrable_mul_Icc
          (measurable_const.sub hc_meas) (Eventually.mono hcc fun _ hx ↦
            ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩) (hgT false))
      have hpw : ∀ᵐ x ∂μ, ce x ≤ |αStar| * (ηc x * gT (x, true) + (1 - ηc x) * gT (x, false))
          + Real.exp (-(B * |αStar|)) := by
        filter_upwards [hcc, ProbabilityTheory.ae_cond_mem hS.compl, hxtc] with x hxc hxS hxt
        refine (pointwiseCE_le_tail B hxc hxt ?_).trans_eq (by simp [gT])
        by_contra! hlt; obtain ⟨h1, h2⟩ := abs_le.mp hlt.le
        exact hxS ⟨by simpa [sigmoid_logit hxt, Real.sigmoid_def] using Real.sigmoid_le h1,
          by simpa [sigmoid_logit hxt, Real.sigmoid_def] using Real.sigmoid_le h2⟩
      rw [show p = clippedWeight M ηt B from rfl, one_sub_clippedWeight M ht_meas B]
      refine setIntegral_le_real_mul_of_ae M hS.compl (pos_iff_ne_zero.mpr hSc) hint_Sc
        ((hcint.const_mul _).add (integrable_const _)) hpw ?_
      have htail : |αStar| * ∫ z, gT z ∂jointMeasure μ ηc =
          ηBar * Real.log ((1 + |ηB|) / (1 - |ηB|)) := by
        rw [← mul_abs_optAlpha_eq_log hB hηB]; dsimp only [ηBar, gT, αStar, ηB]
        rw [excessLogitEdge_def, show complClippedMeasure M ηt B = μ from rfl]
        simp only [neg_mul]; field_simp [hB.ne']
      rw [Pi.add_def, integral_add (hcint.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, ← integral_jointMeasure μ hc_meas hcc (hgT true)
          (hgT false), htail, mul_abs_optAlpha_eq_log hB hηB, Real.exp_neg, Real.exp_log (div_pos
            (by linarith [abs_nonneg ηB]) (by linarith [show |ηB| < 1 from hηB])), inv_div]
  rw [popCrossEntropy_def, ← integral_add_compl hS
    (integrableOn_univ.mp (by rw [← union_compl_self S]; exact hint_S.union hint_Sc))]
  exact add_le_add hclip_le hcompl_le

/-- Global constructive KL-divergence upper bound when the clipped support has full weight `1`. -/
theorem popKLDiv_optAlpha_le_binEntropy_sub {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηt ηc : X → ℝ} (hc_meas : Measurable ηc)
    (ht_meas : Measurable ηt) {B : ℝ} (hB : 0 < B) (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1)
    (hclip : ∀ᵐ x ∂M, x ∈ clippedSet ηt B) (hηB : |logitEdge M ηt ηc B| < 1) :
    popKLDiv M ηt ηc (fun _ ↦ optAlpha (logitEdge M ηt ηc B) B) ≤
      Real.binEntropy ((1 + logitEdge M ηt ηc B) / 2) - popBinEntropy M ηc := by
  have hSc : M (clippedSet ηt B)ᶜ = 0 := ae_iff.mp hclip; have hS_eq : M (clippedSet ηt B) = 1 :=
    by simpa [hSc] using measure_add_measure_compl (measurableSet_clippedSet ht_meas B) (μ := M)
  have hce := popCrossEntropy_optAlpha_le M hc_meas ht_meas hB hηc (hS_eq ▸ one_pos)
    hηB (by simp [Measure.restrict_eq_zero.mpr hSc])
    (Measure.restrict_eq_zero.mpr hSc ▸ integrable_zero_measure)
  simp [clippedWeight_def, Measure.real_def, hS_eq] at hce; rw [popKLDiv_def]; linarith

/-! ### Section 4: Flatness derivative, example, estimation bound, polarity, and source notes -/

/-- First derivative of the linearized surrogate upper bound `L(α)`. -/
theorem hasDerivAt_surrogateUpperBound (ηB B α : ℝ) :
    HasDerivAt (surrogateUpperBound ηB B)
      (B * (Real.exp (α * B) / (1 + Real.exp (α * B)) - (1 + ηB) / 2)) α := by
  rw [show surrogateUpperBound ηB B = fun a ↦ Real.log (1 + Real.exp (a * B)) -
      a * (B + B * ηB) / 2 from funext (surrogateUpperBound_def ηB B)]
  have hm : HasDerivAt (fun a ↦ a * B) B α := by simpa using (hasDerivAt_id α).mul_const B
  exact ((hm.exp.const_add 1).log (by positivity) |>.sub
    (by simpa using ((hasDerivAt_id α).mul_const (B + B * ηB)).div_const 2)).congr_deriv (by ring)

/-- Second derivative of `L(α)` at `α*`: `L''(α*) = B^2 * (1 - η(B)^2) / 4`. -/
theorem secondDeriv_surrogateUpperBound_at_optAlpha {ηB B : ℝ} (hB : B ≠ 0) (hηB : |ηB| < 1) :
    deriv^[2] (surrogateUpperBound ηB B) (optAlpha ηB B) = B ^ 2 * (1 - ηB ^ 2) / 4 := by
  obtain ⟨_, _⟩ := abs_lt.mp hηB
  let f' : ℝ → ℝ := fun a ↦ B * (Real.exp (a * B) / (1 + Real.exp (a * B)) - (1 + ηB) / 2)
  have hm : HasDerivAt (fun a ↦ a * B) B (optAlpha ηB B) := by
    simpa using (hasDerivAt_id (optAlpha ηB B)).mul_const B
  have hdf' : HasDerivAt f' (B ^ 2 * Real.exp (optAlpha ηB B * B) /
      (1 + Real.exp (optAlpha ηB B * B)) ^ 2) (optAlpha ηB B) :=
    (((hm.exp.div (hm.exp.const_add 1) (by positivity)).sub_const
      ((1 + ηB) / 2)).const_mul B).congr_deriv (by ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, show deriv (surrogateUpperBound ηB B)
      = f' from funext fun a ↦ (hasDerivAt_surrogateUpperBound ηB B a).deriv, hdf'.deriv,
    optAlpha_mul_eq_log hB hηB, Real.exp_log (div_pos (by linarith) (by linarith))]
  field_simp; ring

private noncomputable def halfBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
private lemma isProbabilityMeasure_halfBoolMeasure : IsProbabilityMeasure halfBoolMeasure :=
  ⟨by simp [halfBoolMeasure, ENNReal.inv_two_add_inv_two]⟩
private lemma integral_halfBoolMeasure (f : Bool → ℝ) :
    ∫ x, f x ∂halfBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [halfBoolMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]; simp [integral_smul_measure]
private lemma inv_one_add_exp_one_le : (1 + Real.exp 1)⁻¹ ≤ (1 + Real.exp (-1))⁻¹ :=
  inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 1)])
private lemma three_tenths_lt_log_one_add_exp_one_sub {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    (0.3 : ℝ) < Real.log (1 + Real.exp 1) - q := by
  have h1 : (Real.exp 1.3) ^ 10 = (Real.exp 1) ^ 13 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1.3) ^ 10 < (1 + Real.exp 1) ^ 10 := by
    linarith [h1, pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by norm_num : 13 ≠ 0),
      pow_lt_pow_left₀ (add_lt_add_left Real.exp_one_gt_d9 1) (by norm_num) (by decide : 10 ≠ 0),
      show (2.7182818286 : ℝ) ^ 13 < (1 + 2.7182818283 : ℝ) ^ 10 by norm_num]
  linarith [Real.log_lt_log (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow),
    Real.log_exp (1.3 : ℝ), hq.2]

/-- Concrete `±1`-logit example on `Bool` comparing `α* = log (p / (1 - p))` with `α = 1`. -/
theorem example_pm_one_logits {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let M : Measure Bool := (1 / 2 : ℝ≥0∞) • .dirac true + (1 / 2 : ℝ≥0∞) • .dirac false
    let ηt : Bool → ℝ := fun x ↦ if x then Real.sigmoid 1 else Real.sigmoid (-1)
    let ηc : Bool → ℝ := fun x ↦ if x then p else 1 - p
    IsProbabilityMeasure M ∧ (∀ x, |logit (ηt x)| = 1) ∧ clippedWeight M ηt 1 = 1 ∧
    logitEdge M ηt ηc 1 = 2 * p - 1 ∧ optAlpha (logitEdge M ηt ηc 1) 1 = Real.log (p / (1 - p)) ∧
    popCrossEntropy M ηt ηc (fun _ ↦ optAlpha (logitEdge M ηt ηc 1) 1) ≤ Real.binEntropy p ∧
    popCrossEntropy M ηt ηc (fun _ ↦ 1) = Real.log (1 + Real.exp 1) - p ∧
    ∀ q ∈ Icc (0 : ℝ) 1,
      (0.3 : ℝ) < popCrossEntropy M ηt (fun x ↦ if x then q else 1 - q) (fun _ ↦ 1) := by
  intro M ηt ηc; have hM : M = halfBoolMeasure := rfl; simp only [hM]
  have hprob := isProbabilityMeasure_halfBoolMeasure
  have hclip : clippedSet ηt 1 = Set.univ := by
    ext x; cases x <;> simp [mem_clippedSet_iff, ηt, Real.sigmoid_def, inv_one_add_exp_one_le]
  have hηc : ∀ x, ηc x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    cases x <;> simp [ηc] <;> constructor <;> linarith [hp.1, hp.2]
  have hηB : logitEdge halfBoolMeasure ηt ηc 1 = 2 * p - 1 := by
    rw [logitEdge_def, clippedMeasure_def, hclip, ProbabilityTheory.cond_univ,
      integral_jointMeasure_labelSign halfBoolMeasure Measurable.of_discrete
        (Eventually.of_forall hηc) Integrable.of_finite (f := fun x ↦ logit (ηt x)),
      integral_halfBoolMeasure]; simp [ηt, ηc]; ring
  have hce_one (q : ℝ) : popCrossEntropy halfBoolMeasure ηt (fun x ↦ if x then q else 1 - q)
      (fun _ ↦ 1) = Real.log (1 + Real.exp 1) - q := by
    rw [popCrossEntropy_def, integral_halfBoolMeasure]; simp only [ηt, ite_true,
      Bool.false_eq_true, ite_false, Real.sigmoid_neg,
      pointwiseCE_one_sub ⟨Real.sigmoid_pos 1, Real.sigmoid_lt_one 1⟩ 1, pointwiseCE_one]
    rw [← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg, Real.log_inv,
      Real.log_inv, one_add_exp_eq_exp_mul (-1), neg_neg,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
  refine ⟨hprob, fun x ↦ by cases x <;> simp [ηt], by rw [clippedWeight_def, hclip, probReal_univ],
    hηB, by rw [hηB, optAlpha_def, div_one, logit_def, show (1 + (2 * p - 1)) / 2 = p by ring], ?_,
    hce_one p, fun q hq ↦ by rw [hce_one q]; exact three_tenths_lt_log_one_add_exp_one_sub hq⟩
  have hce := popKLDiv_optAlpha_le_binEntropy_sub halfBoolMeasure Measurable.of_discrete
    Measurable.of_discrete one_pos (Eventually.of_forall hηc) (by rw [hclip]; simp)
    (by rw [hηB, abs_lt]; constructor <;> linarith [hp.1, hp.2])
  nth_rw 2 [hηB] at hce; rw [popKLDiv_def, show (1 + (2 * p - 1)) / 2 = p by ring] at hce
  linarith

/-- Sharp sensitivity bound for `H_b((1 + η) / 2)` when `η` is replaced by `η̂ ∈ (-1, 1)`. -/
theorem binEntropy_est_bound {η ηHat : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1)
    (hηHat : ηHat ∈ Ioo (-1 : ℝ) 1) : Real.binEntropy ((1 + η) / 2) ≤
      Real.binEntropy ((1 + ηHat) / 2) + |η - ηHat| * |ηHat| / (1 - |ηHat|) := by
  set p := (1 + η) / 2; set q := (1 + ηHat) / 2
  have hp : p ∈ Icc (0 : ℝ) 1 := by dsimp [p]; constructor <;> linarith [hη.1, hη.2]
  have hq : q ∈ Ioo (0 : ℝ) 1 := by dsimp [q]; constructor <;> linarith [hηHat.1, hηHat.2]
  have hd := Real.hasDerivAt_binEntropy hq.1.ne' hq.2.ne
  have htan : Real.binEntropy p - Real.binEntropy q ≤
      (p - q) * Real.log ((1 - ηHat) / (1 + ηHat)) := by
    rw [show (1 - ηHat) / (1 + ηHat) = (1 - q) / q by
        (dsimp [q]; field_simp [show (1 + ηHat : ℝ) ≠ 0 by linarith [hηHat.1]]; ring),
      Real.log_div (sub_pos.mpr hq.2).ne' hq.1.ne']
    have hc := Real.strictConcave_binEntropy.concaveOn
    rcases lt_trichotomy p q with hlt | h | hgt
    · have hs := hc.le_slope_of_hasDerivAt hp (Ioo_subset_Icc_self hq) hlt hd
      rw [slope_def_field] at hs; linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hs]
    · rw [h]; simp
    · have hs := hc.slope_le_of_hasDerivAt (Ioo_subset_Icc_self hq) hp hgt hd
      rw [slope_def_field] at hs; linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hs]
  have habs : |Real.log ((1 - ηHat) / (1 + ηHat))| ≤ 2 * |ηHat| / (1 - |ηHat|) := by
    have h1 : 0 < 1 - |ηHat| := by linarith [abs_lt.mpr hηHat]
    rw [← inv_div, Real.log_inv, abs_neg, abs_log_one_add_div_one_sub (abs_lt.mpr hηHat), show
      (1 + |ηHat|) / (1 - |ηHat|) = 1 + 2 * |ηHat| / (1 - |ηHat|) by (field_simp [h1.ne']; ring)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * |ηHat| / (1 - |ηHat|))]
  have hprod : (p - q) * Real.log ((1 - ηHat) / (1 + ηHat)) ≤
      |η - ηHat| * |ηHat| / (1 - |ηHat|) := (le_abs_self _).trans <| by
    rw [abs_mul, show p - q = (η - ηHat) / 2 by dsimp [p, q]; ring, abs_div, abs_two]
    exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by ring)
  linarith

/-- Counterexample refuting the factor-`2` bound at `η = 99 / 200`, `η̂ = 1 / 2` in `(-1, 1)`. -/
theorem counterexample_binEntropy_est_bound :
    (99 / 200 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧
      Real.binEntropy ((1 + 1 / 2) / 2) + |(99 / 200 : ℝ) - 1 / 2| * |(1 / 2 : ℝ)| /
        (2 * (1 - |(1 / 2 : ℝ)|)) < Real.binEntropy ((1 + 99 / 200) / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.binEntropy _
    (by norm_num : (299 / 400 : ℝ) < 3 / 4) Real.binEntropy_continuous.continuousOn
    fun z hz ↦ Real.hasDerivAt_binEntropy (by linarith [hz.1]) (by linarith [hz.2])
  obtain ⟨hξ0, h1ξ⟩ : 0 < ξ ∧ 0 < 1 - ξ := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have h1 := Real.log_lt_log (div_pos h1ξ hξ0)
    ((div_lt_div_iff₀ hξ0 (by norm_num)).mpr (by linarith [hξ.1]) : (1 - ξ) / ξ < 101 / 299)
  rw [show Real.log (101 / 299 : ℝ) = -Real.log (299 / 101) by rw [← Real.log_inv, inv_div],
    Real.log_div h1ξ.ne' hξ0.ne', hslope, show (3 / 4 : ℝ) - 299 / 400 = 1 / 400 by norm_num,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 400)] at h1
  norm_num at *; linarith [Real.log_exp 1, Real.log_lt_log (Real.exp_pos 1)
    (Real.exp_one_lt_d9.trans (by norm_num : _ < (299 / 101 : ℝ)))]

/-- Polarity characterization of the global hyperparameter: `α* ≤ 0 ↔ η(B) ≤ 0`. -/
theorem optAlpha_nonpos_iff_logitEdge_nonpos {B ηB : ℝ} (hB : 0 < B)
    (hηB : ηB ∈ Ioo (-1 : ℝ) 1) : optAlpha ηB B ≤ 0 ↔ ηB ≤ 0 := by
  rw [optAlpha_def, div_le_iff₀ hB, zero_mul]; conv_lhs => rw [← logit_half]
  rw [strictMonoOn_logit.le_iff_le ⟨by linarith [hηB.1], by linarith [hηB.2]⟩
    ⟨by norm_num, by norm_num⟩]; constructor <;> intro h <;> linarith

private lemma cond_halfBoolMeasure_singleton (b : Bool) :
    ProbabilityTheory.cond halfBoolMeasure {b} = Measure.dirac b := by
  rw [cond_eq_inv_smul_restrict halfBoolMeasure (measurableSet_singleton b),
    show halfBoolMeasure {b} = 1 / 2 by cases b <;> simp [halfBoolMeasure]]
  ext s _; have hc : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  cases b <;> [by_cases hbs : false ∈ s; by_cases hbs : true ∈ s] <;>
    simp [halfBoolMeasure, hbs, hc, one_div]
private lemma integral_joint_dirac (b : Bool) {ηc : Bool → ℝ} (hηc : ∀ x, ηc x ∈ Icc (0 : ℝ) 1)
    (g : Bool × Bool → ℝ) : ∫ z, g z ∂jointMeasure (Measure.dirac b) ηc =
      ηc b * g (b, true) + (1 - ηc b) * g (b, false) := by
  rw [integral_jointMeasure (Measure.dirac b) Measurable.of_discrete (Eventually.of_forall hηc)
    Integrable.of_finite Integrable.of_finite, integral_dirac]

/-- Counterexample showing `|excessLogitEdge| < 1` when `α* > 0` on `Bool` (`B = 1`). -/
theorem counterexample_remark_excessLogitEdge_lt_one :
    let M : Measure Bool := (1 / 2 : ℝ≥0∞) • .dirac true + (1 / 2 : ℝ≥0∞) • .dirac false
    let ηt : Bool → ℝ := fun x ↦ if x then Real.sigmoid 1 else Real.sigmoid 2
    let ηc : Bool → ℝ := fun x ↦ if x then 3 / 4 else 1
    let αStar := optAlpha (logitEdge M ηt ηc 1) 1
    IsProbabilityMeasure M ∧ (∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) ∧ 0 < M (clippedSet ηt 1) ∧
    |logitEdge M ηt ηc 1| < 1 ∧ (∀ᵐ x ∂M.restrict (clippedSet ηt 1)ᶜ, ηt x ∈ Ioo (0 : ℝ) 1) ∧
    Integrable (fun x ↦ |logit (ηt x)|) (M.restrict (clippedSet ηt 1)ᶜ) ∧ 0 < αStar ∧
    excessLogitEdge M ηt ηc 1 αStar = 0 ∧ |excessLogitEdge M ηt ηc 1 αStar| < 1 := by
  intro M ηt ηc αStar; have hM : M = halfBoolMeasure := rfl; simp only [hM]
  have hprob := isProbabilityMeasure_halfBoolMeasure
  have hclip_eq : clippedSet ηt 1 = {true} := by
    have h2 : ¬ (1 + Real.exp (-2))⁻¹ ≤ (1 + Real.exp (-1))⁻¹ := not_le.mpr <| inv_strictAnti₀
      (by positivity) (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)])
    ext x; cases x <;> simp [mem_clippedSet_iff, ηt, Real.sigmoid_def, inv_one_add_exp_one_le, h2]
  have hcompl_eq : (clippedSet ηt 1)ᶜ = {false} := by rw [hclip_eq]; ext x; cases x <;> simp
  have hηc : ∀ x, ηc x ∈ Icc (0 : ℝ) 1 := fun x ↦ by cases x <;> simp [ηc]; norm_num
  have hηB : logitEdge halfBoolMeasure ηt ηc 1 = 1 / 2 := by
    rw [logitEdge_def, one_div_one, one_mul, clippedMeasure_def, hclip_eq,
      cond_halfBoolMeasure_singleton true, integral_joint_dirac true hηc]; simp [ηt, ηc]; norm_num
  have hα : 0 < αStar := by
    dsimp [αStar]; rw [hM, hηB, optAlpha_def, div_one]
    exact logit_pos_of_gt_half (by norm_num) (by norm_num)
  have hηBar : excessLogitEdge halfBoolMeasure ηt ηc 1 αStar = 0 := by
    rw [excessLogitEdge_def, one_div_one, one_mul, complClippedMeasure_def, hcompl_eq,
      cond_halfBoolMeasure_singleton false, integral_joint_dirac false hηc]
    simp [ηt, ηc, Real.sign_of_pos hα]
  refine ⟨hprob, Eventually.of_forall hηc,
    by rw [hclip_eq]; simp [halfBoolMeasure], by rw [hηB]; norm_num,
    Eventually.of_forall fun x ↦ by cases x <;> exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    Integrable.of_finite, hα, hηBar, by rw [hηBar, abs_zero]; norm_num⟩

end Papers.arxiv_2106_09920
