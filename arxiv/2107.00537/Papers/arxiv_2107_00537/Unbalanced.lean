module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2107_00537.Lebesgue
public import Papers.arxiv_2107_00537.Setting

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2107_00537.LebesgueEquiv

/-!
# Working with Unbalanced Datasets: Two-Axis Importance-Weighted Re-balancing

This module formalizes, under standard Lean axioms, the measure-theoretic $y$-axis and $x$-axis
re-balancing identities for evaluating contextual uplift models on unbalanced and observational
datasets from Christophe Renaudin and Matthieu Martin, *About evaluation metrics for contextual
uplift modeling* (`arXiv:2107.00537v3`, Sections 6.1–6.3 and Appendix B; discrete logged-bandit
estimators and iso-uplift tie interpolation from Sections 6.4–6.5 are formalized in
`Papers.arxiv_2107_00537.UnbalancedDiscrete`).

## Main declarations

- **Signed outcome and joint feature-treatment measures**:
  `signedOutcome`, `balancedTreatMeasure`, `underlyingJointMeasure`, `observedJointMeasure`,
  `markovKernel_real_false`, `ae_overlap_bool_iff`.
- **$y$-axis importance-weighted re-balancing for $\mathrm{V_N}$ and $\mathrm{V_N^{\mathcal{X}}}$**:
  `integrable_signedOutcome_div_observed`, `normUpliftCurve_eq_underlyingJointMeasure`,
  `normUpliftCurve_eq_observedJointMeasure`, `normUpliftCurve_eq_observedJointMeasure_real`,
  `normUpliftCurveX_eq_underlyingJointMeasure`, `normUpliftCurveX_eq_observedJointMeasure`.
- **$x$-axis and two-axis re-balancing for $\mathrm{AUNUC^{\mathcal{X}}}$ and $\mathrm{AUNUC}$**:
  `measurable_normUpliftCurveX`, `norm_normUpliftCurveX_le`, `integrable_normUpliftCurveX`,
  `aunucX_eq_underlyingJointMeasure`, `aunucX_eq_observedJointMeasure`,
  `aunuc_tailRank_eq_underlyingJointMeasure`, `aunuc_tailRank_eq_observedJointMeasure`,
  `aunuc_tailRank_eq_double_observedJointMeasure`, `exists_nonRCT_unbalanced_observed_rebalancing`.

## Source correspondence

- `section_unbalanced_dataset.tex` (Section 6.1, lines 14–35):
  signed outcome $\widehat{\tau}(x, t)$, balanced RCT measure $\mathcal{S}_u$, underlying joint
  measure $\mathbb{Q}_u = \mathbb{P} \otimes \mathcal{S}_u$, observed joint measure
  $\mathbb{Q}_o = \mathbb{P} \otimes_{\mathrm{comp}} \mathcal{S}_o$, and pointwise/a.e. overlap.
- Section 6.2 & Appendix B.1 (`section_unbalanced_dataset.tex` lines 36–47, 65–70,
  `\label{form:vnx}` & `appendix_unbalanced_dataset.tex` lines 6–25): $y$-axis re-balancing for
  $\mathrm{V_N}(r)$ and $\mathrm{V_N^{\mathcal{X}}}(x)$.
- Section 6.3 & Appendix B.2 (`section_unbalanced_dataset.tex` lines 72–79, `\label{form:aunucs}`
  & `appendix_unbalanced_dataset.tex` lines 26–35): $x$-axis re-balancing for
  $\mathrm{AUNUC^{\mathcal{X}}}(x)$ and two-axis re-balanced $\mathrm{AUNUC}(R(x))$.

## Formalization notes

- Section 6.3 (`section_unbalanced_dataset.tex` line 60) cites Appendix A for both
  $\mathrm{V_N}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$ and $\mathrm{AUNUC}(R(x)) =
  \mathrm{AUNUC^{\mathcal{X}}}(x)$; as proved in `Papers.arxiv_2107_00537.LebesgueEquiv`,
  $\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$ (`aunuc_tailRank_eq_aunucX`) holds
  unconditionally even when score atoms break the pointwise $\mathrm{V_N}$ identity, so all
  re-balanced $\mathrm{AUNUC}(R(x))$ theorems here hold without atomlessness assumptions.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2107_00537

@[expose] public section

/-! ### 1. Signed Outcome and Observed vs. Underlying Joint Distributions -/

section Distributions

/-- **Signed outcome** $\widehat{\tau}(x, t) = y^{(1)}(x)\,t - y^{(0)}(x)\,(1 - t)$ on
$\mathcal{X} \times \mathrm{Bool}$, equal to $y_1(x)$ on `(x, true)` and $-y_0(x)$ on
`(x, false)`. -/
def signedOutcome {X : Type*} (y₀ y₁ : X → ℝ) (p : X × Bool) : ℝ :=
  if p.2 then y₁ p.1 else -y₀ p.1
theorem signedOutcome_def {X : Type*} (y₀ y₁ : X → ℝ) (p : X × Bool) :
    signedOutcome y₀ y₁ p = if p.2 then y₁ p.1 else -y₀ p.1 := rfl
@[simp, grind =] theorem signedOutcome_true {X : Type*} (y₀ y₁ : X → ℝ) (x : X) :
    signedOutcome y₀ y₁ (x, true) = y₁ x := rfl
@[simp, grind =] theorem signedOutcome_false {X : Type*} (y₀ y₁ : X → ℝ) (x : X) :
    signedOutcome y₀ y₁ (x, false) = -y₀ x := rfl

/-- Linear indicator representation $\widehat{\tau}(x, t) = y_1(x)\,t - y_0(x)\,(1 - t)$. -/
theorem signedOutcome_eq_indicator_linear {X : Type*} (y₀ y₁ : X → ℝ) (x : X) (t : Bool) :
    signedOutcome y₀ y₁ (x, t) =
      y₁ x * (if t then 1 else 0) - y₀ x * (1 - if t then 1 else 0) := by cases t <;> simp

/-- Summing `signedOutcome` over `true` and `false` recovers $\tau(x) = y_1(x) - y_0(x)$. -/
theorem signedOutcome_sum_bool {X : Type*} (y₀ y₁ : X → ℝ) (x : X) :
    signedOutcome y₀ y₁ (x, true) + signedOutcome y₀ y₁ (x, false) = y₁ x - y₀ x := by
  simp [sub_eq_add_neg]

/-- `Fintype` sum of `signedOutcome` over `Bool` equals $y_1(x) - y_0(x)$. -/
theorem signedOutcome_fintype_sum {X : Type*} (y₀ y₁ : X → ℝ) (x : X) :
    ∑ b : Bool, signedOutcome y₀ y₁ (x, b) = y₁ x - y₀ x := by
  rw [Fintype.sum_bool, signedOutcome_sum_bool]

/-- **Observable logged-bandit identity**: if $y_{\mathrm{obs}} = y_t(x)$, then
$\widehat{\tau}(x, t)$ equals $+y_{\mathrm{obs}}$ if $t = \mathrm{true}$ and $-y_{\mathrm{obs}}$ if
$t = \mathrm{false}$. -/
theorem signedOutcome_eq_of_realized {X : Type*} (y₀ y₁ : X → ℝ) (x : X) (t : Bool) {yObs : ℝ}
    (hy : yObs = if t then y₁ x else y₀ x) :
    signedOutcome y₀ y₁ (x, t) = if t then yObs else -yObs := by subst hy; cases t <;> rfl

/-- **Balanced RCT treatment sampling measure** $\mathcal{S}_u = \frac{1}{2}\,\mathrm{count}$ on
$\mathrm{Bool}$, assigning probability $1/2$ to each arm. -/
noncomputable def balancedTreatMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
theorem balancedTreatMeasure_def : balancedTreatMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := rfl
@[simp, grind =] theorem balancedTreatMeasure_singleton (b : Bool) :
    balancedTreatMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [balancedTreatMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- `balancedTreatMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBalancedTreatMeasure :
    IsProbabilityMeasure balancedTreatMeasure := by
  constructor
  rw [balancedTreatMeasure_def, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Real-valued singleton mass of `balancedTreatMeasure` equals $1 / 2$ on each arm. -/
@[simp, grind =] theorem balancedTreatMeasure_real_singleton (b : Bool) :
    balancedTreatMeasure.real {b} = 1 / 2 := by
  rw [measureReal_def, balancedTreatMeasure_singleton, ENNReal.toReal_inv]; norm_num

/-- Bochner integral with respect to `balancedTreatMeasure` equals $\frac{1}{2}(f(1) + f(0))$. -/
theorem integral_balancedTreatMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂balancedTreatMeasure = (1 / 2 : ℝ) * (f true + f false) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [smul_eq_mul]; ring

/-- **Underlying (target) joint measure** $\mathbb{Q}_u = \mu \otimes \mathcal{S}_u$ on
$\mathcal{X} \times \mathrm{Bool}$. -/
noncomputable def underlyingJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure (X × Bool) :=
  μ.prod balancedTreatMeasure

theorem underlyingJointMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    underlyingJointMeasure μ = μ.prod balancedTreatMeasure := rfl

/-- `underlyingJointMeasure μ` is s-finite whenever `μ` is s-finite. -/
instance instSFiniteUnderlyingJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] : SFinite (underlyingJointMeasure μ) :=
  inferInstanceAs (SFinite (μ.prod balancedTreatMeasure))

/-- `underlyingJointMeasure μ` is a finite measure whenever `μ` is a finite measure. -/
instance instIsFiniteMeasureUnderlyingJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : IsFiniteMeasure (underlyingJointMeasure μ) :=
  inferInstanceAs (IsFiniteMeasure (μ.prod balancedTreatMeasure))

/-- `underlyingJointMeasure μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureUnderlyingJointMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (underlyingJointMeasure μ) :=
  inferInstanceAs (IsProbabilityMeasure (μ.prod balancedTreatMeasure))

/-- **Observed joint measure** $\mathbb{Q}_o = \mu \otimes_{\mathrm{comp}} \kappa$ on
$\mathcal{X} \times \mathrm{Bool}$ generated by feature law $\mu$ and treatment kernel $\kappa$. -/
noncomputable def observedJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ : Kernel X Bool) : Measure (X × Bool) := μ.compProd κ

theorem observedJointMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ : Kernel X Bool) : observedJointMeasure μ κ = μ.compProd κ := rfl

/-- `observedJointMeasure μ κ` is s-finite for any `μ` and kernel `κ`. -/
instance instSFiniteObservedJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ : Kernel X Bool) : SFinite (observedJointMeasure μ κ) :=
  inferInstanceAs (SFinite (μ.compProd κ))

/-- `observedJointMeasure μ κ` is finite when `μ` is finite and `κ` is a finite kernel. -/
instance instIsFiniteMeasureObservedJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ : Kernel X Bool) [IsFiniteMeasure μ] [IsFiniteKernel κ] :
    IsFiniteMeasure (observedJointMeasure μ κ) :=
  inferInstanceAs (IsFiniteMeasure (μ.compProd κ))

/-- `observedJointMeasure μ κ` is a probability measure when `μ` is a probability measure and `κ`
is a Markov kernel. -/
instance instIsProbabilityMeasureObservedJointMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Bool) [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    IsProbabilityMeasure (observedJointMeasure μ κ) :=
  inferInstanceAs (IsProbabilityMeasure (μ.compProd κ))

/-- For the constant balanced kernel `Kernel.const X balancedTreatMeasure`, `observedJointMeasure`
coincides with `underlyingJointMeasure`. -/
theorem observedJointMeasure_const_balanced {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] :
    observedJointMeasure μ (Kernel.const X balancedTreatMeasure) = underlyingJointMeasure μ := by
  rw [observedJointMeasure_def, underlyingJointMeasure_def, Measure.compProd_const]

@[simp, grind =] theorem fst_observedJointMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (κ : Kernel X Bool) [IsMarkovKernel κ] :
    (observedJointMeasure μ κ).fst = μ := by
  rw [observedJointMeasure_def, Measure.fst_compProd]

/-- For any binary Markov kernel $\kappa$, the control probability equals one minus the treatment
probability at every feature point $x$. -/
theorem markovKernel_real_false {X : Type*} [MeasurableSpace X] (κ : Kernel X Bool)
    [IsMarkovKernel κ] (x : X) :
    (κ x).real {false} = 1 - (κ x).real {true} := by
  have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true)]

/-- Equivalence between $(\kappa(x)).\mathrm{real}\,\{\mathrm{true}\} \in (0, 1)$ a.e. and
$\forall b \in \mathrm{Bool},\,(\kappa(x)).\mathrm{real}\,\{b\} \neq 0$ a.e. -/
theorem ae_overlap_bool_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) (κ : Kernel X Bool)
    [IsMarkovKernel κ] :
    (∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1) ↔
      ∀ᵐ x ∂μ, ∀ b : Bool, (κ x).real {b} ≠ 0 := by
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  have h0 : 0 ≤ (κ x).real {true} := measureReal_nonneg
  have h1 : (κ x).real {true} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [Bool.forall_bool, markovKernel_real_false κ x, Set.mem_Ioo]
  exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨by linarith, hp.ne'⟩,
    fun ⟨hne0, hne1⟩ ↦ ⟨lt_of_le_of_ne h0 hne1.symm, lt_of_le_of_ne h1 fun h ↦ hne0 (by linarith)⟩⟩

end Distributions

/-! ### 2. $y$-Axis Re-balancing for $\mathrm{V_N}$ and $\mathrm{V_N^{\mathcal{X}}}$ -/

section YAxisRebalancing

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_kernel_real_eval (κ : Kernel X Bool) :
    Measurable fun p : X × Bool ↦ (κ p.1).real {p.2} := by
  have hm_t : Measurable fun p : X × Bool ↦ (κ p.1).real {true} :=
    ((κ.measurable_coe (measurableSet_singleton true)).ennreal_toReal).comp measurable_fst
  have hm_f : Measurable fun p : X × Bool ↦ (κ p.1).real {false} :=
    ((κ.measurable_coe (measurableSet_singleton false)).ennreal_toReal).comp measurable_fst
  have heq : (fun p : X × Bool ↦ (κ p.1).real {p.2}) =
      ({p : X × Bool | p.2 = true}.indicator fun p ↦ (κ p.1).real {true}) +
        ({p : X × Bool | p.2 = false}.indicator fun p ↦ (κ p.1).real {false}) := by
    ext ⟨x, b⟩; cases b <;> simp
  rw [heq]
  exact (hm_t.indicator (measurable_snd (measurableSet_singleton true))).add
    (hm_f.indicator (measurable_snd (measurableSet_singleton false)))

private theorem aestronglyMeasurable_signedOutcome_of_fst {μ : Measure X} {ν : Measure (X × Bool)}
    (hqp : QuasiMeasurePreserving Prod.fst ν μ) {y₀ y₁ : X → ℝ}
    (hy₀ : AEStronglyMeasurable y₀ μ) (hy₁ : AEStronglyMeasurable y₁ μ) :
    AEStronglyMeasurable (signedOutcome y₀ y₁) ν := by
  have heq : signedOutcome y₀ y₁ =
      ({p : X × Bool | p.2 = true}.indicator fun p ↦ y₁ p.1) +
        ({p : X × Bool | p.2 = false}.indicator fun p ↦ -y₀ p.1) := by
    ext ⟨x, b⟩; cases b <;> simp [signedOutcome_def]
  rw [heq]
  exact ((hy₁.comp_quasiMeasurePreserving hqp).indicator
      (measurable_snd (measurableSet_singleton true))).add
    ((hy₀.neg.comp_quasiMeasurePreserving hqp).indicator
      (measurable_snd (measurableSet_singleton false)))

/-- **Integrability of the importance-weighted signed outcome without uniform propensity clipping**:
under mere a.e. overlap $(\kappa(x)).\mathrm{real}\,\{\mathrm{true}\} \in (0, 1)$, the conditional
$L^1$ norm cancels $s_o(b \mid x)$ to $|y_1(x)| + |y_0(x)|$, yielding Bochner integrability under
`observedJointMeasure μ κ` whenever $y_0, y_1 \in L^1(\mu)$. -/
theorem integrable_signedOutcome_div_observed {μ : Measure X} {κ : Kernel X Bool}
    [IsMarkovKernel κ] {y₀ y₁ : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ)
    (hoverlap : ∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p ↦ signedOutcome y₀ y₁ p / (κ p.1).real {p.2})
      (observedJointMeasure μ κ) := by
  rw [observedJointMeasure_def]
  by_cases hμ : SFinite μ
  · have hqp : QuasiMeasurePreserving Prod.fst (μ.compProd κ) μ :=
      ⟨measurable_fst.aemeasurable, (Measure.fst_compProd μ κ).absolutelyContinuous⟩
    have hf_meas : AEStronglyMeasurable
        (fun p : X × Bool ↦ signedOutcome y₀ y₁ p / (κ p.1).real {p.2}) (μ.compProd κ) := by
      simp_rw [div_eq_mul_inv]
      exact (aestronglyMeasurable_signedOutcome_of_fst hqp hy₀.aestronglyMeasurable
        hy₁.aestronglyMeasurable).mul (measurable_kernel_real_eval κ).inv.aestronglyMeasurable
    rw [Measure.integrable_compProd_iff hf_meas]
    refine ⟨Eventually.of_forall fun x ↦ ?_, (hy₁.norm.add hy₀.norm).congr ?_⟩
    · have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
      exact Integrable.of_finite
    · filter_upwards [hoverlap] with x hx
      have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
      have ht_pos : 0 < (κ x).real {true} := hx.1
      have hf_pos : 0 < (κ x).real {false} := by
        rw [markovKernel_real_false κ x]; linarith [hx.2]
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [signedOutcome_true, signedOutcome_false, norm_div, norm_neg,
        Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hf_pos.le, smul_eq_mul, Pi.add_apply]
      rw [mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ hf_pos.ne']
  · rw [Measure.compProd_of_not_sfinite μ κ hμ]
    exact integrable_zero_measure

private theorem integrable_signedOutcome_underlying {μ : Measure X} {y₀ y₁ : X → ℝ}
    (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) :
    Integrable (fun p ↦ 2 * signedOutcome y₀ y₁ p) (underlyingJointMeasure μ) := by
  rw [underlyingJointMeasure_def]
  have h1 := (hy₁.comp_fst balancedTreatMeasure).indicator
    (measurable_snd (measurableSet_singleton true))
  have h0 := (hy₀.neg.comp_fst balancedTreatMeasure).indicator
    (measurable_snd (measurableSet_singleton false))
  have heq : (fun p ↦ 2 * signedOutcome y₀ y₁ p) =
      fun p ↦ 2 * (({q : X × Bool | q.2 = true}.indicator (fun q ↦ y₁ q.1) p) +
        ({q : X × Bool | q.2 = false}.indicator (fun q ↦ -y₀ q.1) p)) := by
    ext ⟨x, b⟩; cases b <;> simp [signedOutcome_def]
  rw [heq]; exact (h1.add h0).const_mul 2

private theorem setIndicator_integral_eq_underlyingJointMeasure (μ : Measure X) [SFinite μ]
    {y₀ y₁ : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) {S : Set X}
    (hS : MeasurableSet S) :
    ∫ x, S.indicator (fun z ↦ y₁ z - y₀ z) x ∂μ =
      ∫ p, {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ 2 * signedOutcome y₀ y₁ q) p
        ∂(underlyingJointMeasure μ) := by
  have hg : Integrable
      ({q : X × Bool | q.1 ∈ S}.indicator fun q ↦ 2 * signedOutcome y₀ y₁ q)
      (μ.prod balancedTreatMeasure) := by
    rw [← underlyingJointMeasure_def]
    exact (integrable_signedOutcome_underlying hy₀ hy₁).indicator (measurable_fst hS)
  rw [underlyingJointMeasure_def, integral_prod _ hg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ S
  · have hrow : (fun b : Bool ↦
        {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ 2 * signedOutcome y₀ y₁ q) (x, b)) =
        fun b ↦ 2 * signedOutcome y₀ y₁ (x, b) := by
      ext b
      exact Set.indicator_of_mem (show (x, b) ∈ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [Set.indicator_of_mem hx, hrow, integral_balancedTreatMeasure]
    simp [sub_eq_add_neg]; ring
  · have hrow : (fun b : Bool ↦
        {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ 2 * signedOutcome y₀ y₁ q) (x, b)) =
        fun _ ↦ (0 : ℝ) := by
      ext b
      exact Set.indicator_of_notMem (show (x, b) ∉ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [Set.indicator_of_notMem hx, hrow, integral_zero]

private theorem setIndicator_integral_eq_observedJointMeasure (μ : Measure X) [SFinite μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {y₀ y₁ : X → ℝ} (hy₀ : Integrable y₀ μ)
    (hy₁ : Integrable y₁ μ) (hoverlap : ∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1)
    {S : Set X} (hS : MeasurableSet S) :
    ∫ x, S.indicator (fun z ↦ y₁ z - y₀ z) x ∂μ =
      ∫ p, {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) p ∂(observedJointMeasure μ κ) := by
  have hg : Integrable
      ({q : X × Bool | q.1 ∈ S}.indicator fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2})
      (μ.compProd κ) := by
    rw [← observedJointMeasure_def]
    exact (integrable_signedOutcome_div_observed hy₀ hy₁ hoverlap).indicator (measurable_fst hS)
  rw [observedJointMeasure_def, Measure.integral_compProd hg]
  refine integral_congr_ae ?_
  filter_upwards [hoverlap] with x hx_ov
  have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  have ht_ne : (κ x).real {true} ≠ 0 := hx_ov.1.ne'
  have hf_ne : (κ x).real {false} ≠ 0 := by
    rw [markovKernel_real_false κ x]; linarith [hx_ov.2]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have htrue : {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) (x, true) =
        y₁ x / (κ x).real {true} :=
      Set.indicator_of_mem (show (x, true) ∈ {q : X × Bool | q.1 ∈ S} from hx) _
    have hfalse : {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) (x, false) =
        -y₀ x / (κ x).real {false} :=
      Set.indicator_of_mem (show (x, false) ∈ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [htrue, hfalse, smul_eq_mul, smul_eq_mul, mul_div_cancel₀ _ ht_ne, mul_div_cancel₀ _ hf_ne]
    ring
  · have hrow : (fun b : Bool ↦ {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) (x, b)) = fun _ ↦ (0 : ℝ) := by
      ext b
      exact Set.indicator_of_notMem (show (x, b) ∉ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [Set.indicator_of_notMem hx, hrow, integral_zero]

private theorem measurableSet_ereal_le_uHat {uHat : X → ℝ} (hu : Measurable uHat) (z : EReal) :
    MeasurableSet {x' : X | z ≤ (uHat x' : EReal)} := by
  induction z using EReal.rec with
  | bot =>
    have huniv : {x' : X | (⊥ : EReal) ≤ (uHat x' : EReal)} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Set.mem_ofPred_eq.mpr bot_le
    rw [huniv]; exact MeasurableSet.univ
  | top =>
    have hemp : {x' : X | (⊤ : EReal) ≤ (uHat x' : EReal)} = ∅ := by ext x'; simp
    rw [hemp]; exact MeasurableSet.empty
  | coe w =>
    simp_rw [EReal.coe_le_coe_iff]; exact hu measurableSet_Ici

/-- **Underlying-measure representation of $\mathrm{V_N}(r)$**: for integrable $y_0, y_1$ and
measurable $\widehat{u}$, $\mathrm{V_N}(r)$ equals the integral of
$2\,\widehat{\tau}(x, t)\,\mathbf{1}_{[\widehat{u}(x) \ge \xi(r)]}$ against
`underlyingJointMeasure μ`. -/
theorem normUpliftCurve_eq_underlyingJointMeasure (μ : Measure X) [SFinite μ] {y₀ y₁ uHat : X → ℝ}
    (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) (hu : Measurable uHat) (r : ℝ) :
    normUpliftCurve μ (fun x ↦ y₁ x - y₀ x) uHat r =
      ∫ p, {q : X × Bool | upliftThresholdEReal μ uHat r ≤ (uHat q.1 : EReal)}.indicator
        (fun q ↦ 2 * signedOutcome y₀ y₁ q) p ∂(underlyingJointMeasure μ) := by
  rw [normUpliftCurve_def]
  exact setIndicator_integral_eq_underlyingJointMeasure μ hy₀ hy₁
    (measurableSet_ereal_le_uHat hu (upliftThresholdEReal μ uHat r))

/-- **$y$-axis re-balanced representation of $\mathrm{V_N}(r)$ over the observed joint measure**:
under a.e. overlap $(\kappa(x)).\mathrm{real}\,\{\mathrm{true}\} \in (0, 1)$, $\mathrm{V_N}(r)$
equals the importance-weighted integral of
$\widehat{\tau}(x, t)\,\mathbf{1}_{[\widehat{u}(x) \ge \xi(r)]} / s_o(t \mid x)$ against
`observedJointMeasure μ κ`. -/
theorem normUpliftCurve_eq_observedJointMeasure (μ : Measure X) [SFinite μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ)
    (hu : Measurable uHat) (hoverlap : ∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1) (r : ℝ) :
    normUpliftCurve μ (fun x ↦ y₁ x - y₀ x) uHat r =
      ∫ p, {q : X × Bool | upliftThresholdEReal μ uHat r ≤ (uHat q.1 : EReal)}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) p ∂(observedJointMeasure μ κ) := by
  rw [normUpliftCurve_def]
  exact setIndicator_integral_eq_observedJointMeasure μ κ hy₀ hy₁ hoverlap
    (measurableSet_ereal_le_uHat hu (upliftThresholdEReal μ uHat r))

/-- Real-threshold specialization of `normUpliftCurve_eq_underlyingJointMeasure` on $r \in (0, 1)$.
-/
theorem normUpliftCurve_eq_underlyingJointMeasure_real (μ : Measure X) [IsProbabilityMeasure μ]
    {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) (hu : Measurable uHat)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    normUpliftCurve μ (fun x ↦ y₁ x - y₀ x) uHat r =
      ∫ p, {q : X × Bool | upliftThreshold μ uHat r ≤ uHat q.1}.indicator
        (fun q ↦ 2 * signedOutcome y₀ y₁ q) p ∂(underlyingJointMeasure μ) := by
  rw [normUpliftCurve_eq_underlyingJointMeasure μ hy₀ hy₁ hu r,
    upliftThresholdEReal_eq_coe μ hu hr]
  simp_rw [EReal.coe_le_coe_iff]

/-- Real-threshold specialization of `normUpliftCurve_eq_observedJointMeasure` on $r \in (0, 1)$.
-/
theorem normUpliftCurve_eq_observedJointMeasure_real (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ)
    (hy₁ : Integrable y₁ μ) (hu : Measurable uHat)
    (hoverlap : ∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    normUpliftCurve μ (fun x ↦ y₁ x - y₀ x) uHat r =
      ∫ p, {q : X × Bool | upliftThreshold μ uHat r ≤ uHat q.1}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) p ∂(observedJointMeasure μ κ) := by
  rw [normUpliftCurve_eq_observedJointMeasure μ κ hy₀ hy₁ hu hoverlap r,
    upliftThresholdEReal_eq_coe μ hu hr]
  simp_rw [EReal.coe_le_coe_iff]

/-- **Underlying-measure representation of $\mathrm{V_N^{\mathcal{X}}}(x)$** against
`underlyingJointMeasure μ`. -/
theorem normUpliftCurveX_eq_underlyingJointMeasure (μ : Measure X) [SFinite μ] {y₀ y₁ uHat : X → ℝ}
    (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) (hu : Measurable uHat) (x : X) :
    normUpliftCurveX μ (fun z ↦ y₁ z - y₀ z) uHat x =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦ 2 * signedOutcome y₀ y₁ q) p ∂(underlyingJointMeasure μ) := by
  rw [normUpliftCurveX_def]
  exact setIndicator_integral_eq_underlyingJointMeasure μ hy₀ hy₁ (hu measurableSet_Ici)

/-- **$y$-axis re-balanced representation of $\mathrm{V_N^{\mathcal{X}}}(x)$ over the observed joint
measure**: under a.e. overlap $(\kappa(z)).\mathrm{real}\,\{\mathrm{true}\} \in (0, 1)$,
$\mathrm{V_N^{\mathcal{X}}}(x)$ equals the importance-weighted integral against
`observedJointMeasure μ κ`. -/
theorem normUpliftCurveX_eq_observedJointMeasure (μ : Measure X) [SFinite μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ)
    (hu : Measurable uHat) (hoverlap : ∀ᵐ z ∂μ, (κ z).real {true} ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    normUpliftCurveX μ (fun z ↦ y₁ z - y₀ z) uHat x =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦ signedOutcome y₀ y₁ q / (κ q.1).real {q.2}) p ∂(observedJointMeasure μ κ) := by
  rw [normUpliftCurveX_def]
  exact setIndicator_integral_eq_observedJointMeasure μ κ hy₀ hy₁ hoverlap (hu measurableSet_Ici)

end YAxisRebalancing

/-! ### 3. $x$-Axis Re-balancing for $\mathrm{AUNUC^{\mathcal{X}}}$ and Two-Axis $\mathrm{AUNUC}$ -/

section XAxisRebalancing

variable {X : Type*} [MeasurableSpace X]

/-- Borel measurability of `normUpliftCurveX μ τ uHat` for a.e.-strongly-measurable $\tau$ and
measurable $\widehat{u}$ on an s-finite measure space. -/
theorem measurable_normUpliftCurveX (μ : Measure X) [SFinite μ] {τ uHat : X → ℝ}
    (hτ : AEStronglyMeasurable τ μ) (hu : Measurable uHat) :
    Measurable (normUpliftCurveX μ τ uHat) := by
  let τMk : X → ℝ := hτ.mk τ
  have hF : StronglyMeasurable fun p : X × X ↦
      {q : X × X | uHat q.1 ≤ uHat q.2}.indicator (fun q ↦ τMk q.2) p :=
    (hτ.stronglyMeasurable_mk.comp_measurable measurable_snd).indicator
      (measurableSet_le (hu.comp measurable_fst) (hu.comp measurable_snd))
  have hmeas : Measurable fun x : X ↦
      ∫ x', {q : X × X | uHat q.1 ≤ uHat q.2}.indicator (fun q ↦ τMk q.2) (x, x') ∂μ :=
    hF.integral_prod_right'.measurable
  have heq : normUpliftCurveX μ τ uHat = fun x : X ↦
      ∫ x', {q : X × X | uHat q.1 ≤ uHat q.2}.indicator (fun q ↦ τMk q.2) (x, x') ∂μ := by
    ext x; rw [normUpliftCurveX_def]
    refine integral_congr_ae (hτ.ae_eq_mk.mono fun x' hx' ↦ ?_)
    dsimp only
    by_cases hle : uHat x ≤ uHat x'
    · have hm : (x, x') ∈ {q : X × X | uHat q.1 ≤ uHat q.2} := hle
      rw [Set.indicator_of_mem hle, Set.indicator_of_mem hm, hx']
    · have hnm : (x, x') ∉ {q : X × X | uHat q.1 ≤ uHat q.2} := hle
      rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hnm]
  rwa [heq]

/-- Uniform pointwise norm bound
$\|\mathrm{V_N^{\mathcal{X}}}(x)\| \le \int \|\tau\|\,\mathrm{d}\mu$ across all $x \in \mathcal{X}$.
-/
theorem norm_normUpliftCurveX_le (μ : Measure X) {τ uHat : X → ℝ} (hτ : Integrable τ μ)
    (hu : Measurable uHat) (x : X) :
    ‖normUpliftCurveX μ τ uHat x‖ ≤ ∫ x', ‖τ x'‖ ∂μ := by
  rw [normUpliftCurveX_def]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono ((hτ.indicator (hu measurableSet_Ici)).norm) hτ.norm
      fun x' ↦ norm_indicator_le_norm_self τ x')

/-- **Integrability of $\mathrm{V_N^{\mathcal{X}}}$**: on any finite measure space, if
$\tau \in L^1(\mu)$ and $\widehat{u}$ is measurable, then `normUpliftCurveX μ τ uHat` is
$\mu$-integrable. -/
theorem integrable_normUpliftCurveX (μ : Measure X) [IsFiniteMeasure μ] {τ uHat : X → ℝ}
    (hτ : Integrable τ μ) (hu : Measurable uHat) :
    Integrable (normUpliftCurveX μ τ uHat) μ :=
  (integrable_const (∫ x', ‖τ x'‖ ∂μ)).mono'
    (measurable_normUpliftCurveX μ hτ.aestronglyMeasurable hu).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_normUpliftCurveX_le μ hτ hu x)

private theorem integrable_div_two_observed {μ : Measure X} {κ : Kernel X Bool} [IsMarkovKernel κ]
    {f : X → ℝ} (hf : Integrable f μ)
    (hoverlap : ∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : X × Bool ↦ f p.1 / (2 * (κ p.1).real {p.2}))
      (observedJointMeasure μ κ) := by
  rw [observedJointMeasure_def]
  by_cases hμ : SFinite μ
  · have hqp : QuasiMeasurePreserving Prod.fst (μ.compProd κ) μ :=
      ⟨measurable_fst.aemeasurable, (Measure.fst_compProd μ κ).absolutelyContinuous⟩
    have hg_meas : AEStronglyMeasurable
        (fun p : X × Bool ↦ f p.1 / (2 * (κ p.1).real {p.2})) (μ.compProd κ) := by
      simp_rw [div_eq_mul_inv]
      exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqp).mul
        (measurable_const.mul (measurable_kernel_real_eval κ)).inv.aestronglyMeasurable
    rw [Measure.integrable_compProd_iff hg_meas]
    refine ⟨Eventually.of_forall fun x ↦ ?_, hf.norm.congr ?_⟩
    · have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
      exact Integrable.of_finite
    · filter_upwards [hoverlap] with x hx
      have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
      have ht_pos : 0 < (κ x).real {true} := hx.1
      have hf_pos : 0 < (κ x).real {false} := by
        rw [markovKernel_real_false κ x]; linarith [hx.2]
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [norm_div, norm_mul, Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
        Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hf_pos.le, smul_eq_mul]
      field_simp [ht_pos.ne', hf_pos.ne']; ring
  · rw [Measure.compProd_of_not_sfinite μ κ hμ]
    exact integrable_zero_measure

private theorem setIndicator_fst_integral_eq_underlyingJointMeasure (μ : Measure X) [SFinite μ]
    {f : X → ℝ} (hf : Integrable f μ) {S : Set X} (hS : MeasurableSet S) :
    ∫ x, S.indicator f x ∂μ =
      ∫ p, {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ f q.1) p ∂(underlyingJointMeasure μ) := by
  have hg : Integrable ({q : X × Bool | q.1 ∈ S}.indicator fun q ↦ f q.1)
      (μ.prod balancedTreatMeasure) :=
    (hf.comp_fst balancedTreatMeasure).indicator (measurable_fst hS)
  rw [underlyingJointMeasure_def, integral_prod _ hg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ S
  · have hrow : (fun b : Bool ↦ {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ f q.1) (x, b)) =
        fun _ ↦ f x := by
      ext b; exact Set.indicator_of_mem (show (x, b) ∈ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [Set.indicator_of_mem hx, hrow, integral_balancedTreatMeasure]; ring
  · have hrow : (fun b : Bool ↦ {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ f q.1) (x, b)) =
        fun _ ↦ (0 : ℝ) := by
      ext b; exact Set.indicator_of_notMem (show (x, b) ∉ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [Set.indicator_of_notMem hx, hrow, integral_zero]

private theorem setIndicator_fst_integral_eq_observedJointMeasure (μ : Measure X) [SFinite μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {f : X → ℝ} (hf : Integrable f μ)
    (hoverlap : ∀ᵐ x ∂μ, (κ x).real {true} ∈ Set.Ioo (0 : ℝ) 1) {S : Set X}
    (hS : MeasurableSet S) :
    ∫ x, S.indicator f x ∂μ =
      ∫ p, {q : X × Bool | q.1 ∈ S}.indicator (fun q ↦ f q.1 / (2 * (κ q.1).real {q.2})) p
        ∂(observedJointMeasure μ κ) := by
  have hg : Integrable
      ({q : X × Bool | q.1 ∈ S}.indicator fun q ↦ f q.1 / (2 * (κ q.1).real {q.2}))
      (μ.compProd κ) := by
    rw [← observedJointMeasure_def]
    exact (integrable_div_two_observed hf hoverlap).indicator (measurable_fst hS)
  rw [observedJointMeasure_def, Measure.integral_compProd hg]
  refine integral_congr_ae ?_
  filter_upwards [hoverlap] with x hx_ov
  have _ : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  have ht_ne : (κ x).real {true} ≠ 0 := hx_ov.1.ne'
  have hf_ne : (κ x).real {false} ≠ 0 := by
    rw [markovKernel_real_false κ x]; linarith [hx_ov.2]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have htrue : {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ f q.1 / (2 * (κ q.1).real {q.2})) (x, true) =
        f x / (2 * (κ x).real {true}) :=
      Set.indicator_of_mem (show (x, true) ∈ {q : X × Bool | q.1 ∈ S} from hx) _
    have hfalse : {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ f q.1 / (2 * (κ q.1).real {q.2})) (x, false) =
        f x / (2 * (κ x).real {false}) :=
      Set.indicator_of_mem (show (x, false) ∈ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [htrue, hfalse, smul_eq_mul, smul_eq_mul]; field_simp [ht_ne, hf_ne]; ring
  · have hrow : (fun b : Bool ↦ {q : X × Bool | q.1 ∈ S}.indicator
        (fun q ↦ f q.1 / (2 * (κ q.1).real {q.2})) (x, b)) = fun _ ↦ (0 : ℝ) := by
      ext b; exact Set.indicator_of_notMem (show (x, b) ∉ {q : X × Bool | q.1 ∈ S} from hx) _
    rw [Set.indicator_of_notMem hx, hrow, integral_zero]

/-- **Underlying-measure representation of $\mathrm{AUNUC^{\mathcal{X}}}(x)$** against
`underlyingJointMeasure μ`. -/
theorem aunucX_eq_underlyingJointMeasure (μ : Measure X) [IsFiniteMeasure μ] {y₀ y₁ uHat : X → ℝ}
    (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) (hu : Measurable uHat) (x : X) :
    aunucX μ (fun z ↦ y₁ z - y₀ z) uHat x =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦ normUpliftCurveX μ (fun z ↦ y₁ z - y₀ z) uHat q.1) p
          ∂(underlyingJointMeasure μ) := by
  have hτ : Integrable (fun z ↦ y₁ z - y₀ z) μ := hy₁.sub hy₀
  rw [aunucX_def]
  exact setIndicator_fst_integral_eq_underlyingJointMeasure μ
    (integrable_normUpliftCurveX μ hτ hu) (hu measurableSet_Ici)

/-- **$x$-axis re-balanced representation of $\mathrm{AUNUC^{\mathcal{X}}}(x)$ over the observed
joint measure**: under a.e. overlap $(\kappa(z)).\mathrm{real}\,\{\mathrm{true}\} \in (0, 1)$,
$\mathrm{AUNUC^{\mathcal{X}}}(x)$ equals the integral of
$\mathrm{V_N^{\mathcal{X}}}(x')\,\mathbf{1}_{[\widehat{u}(x') \ge \widehat{u}(x)]} /
(2\,s_o(t \mid x'))$ against `observedJointMeasure μ κ`. -/
theorem aunucX_eq_observedJointMeasure (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ)
    (hu : Measurable uHat) (hoverlap : ∀ᵐ z ∂μ, (κ z).real {true} ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    aunucX μ (fun z ↦ y₁ z - y₀ z) uHat x =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦ normUpliftCurveX μ (fun z ↦ y₁ z - y₀ z) uHat q.1 /
          (2 * (κ q.1).real {q.2})) p ∂(observedJointMeasure μ κ) := by
  have hτ : Integrable (fun z ↦ y₁ z - y₀ z) μ := hy₁.sub hy₀
  rw [aunucX_def]
  exact setIndicator_fst_integral_eq_observedJointMeasure μ κ
    (integrable_normUpliftCurveX μ hτ hu) hoverlap (hu measurableSet_Ici)

/-- Underlying-measure representation of $\mathrm{AUNUC}(R(x))$ on arbitrary probability spaces. -/
theorem aunuc_tailRank_eq_underlyingJointMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ) (hy₁ : Integrable y₁ μ) (hu : Measurable uHat)
    (x : X) :
    aunuc μ (fun z ↦ y₁ z - y₀ z) uHat (tailRank μ uHat x) =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦ normUpliftCurveX μ (fun z ↦ y₁ z - y₀ z) uHat q.1) p
          ∂(underlyingJointMeasure μ) := by
  have hτ : Integrable (fun z ↦ y₁ z - y₀ z) μ := hy₁.sub hy₀
  rw [aunuc_tailRank_eq_aunucX μ hτ hu x, aunucX_eq_underlyingJointMeasure μ hy₀ hy₁ hu x]

/-- **Two-axis re-balanced $\mathrm{AUNUC}$ theorem (`aunuc_tailRank_eq_observedJointMeasure`)**:
for every probability space $(X, \mu)$ (including distributions with atoms and ties), Markov
treatment kernel $\kappa$ with a.e. overlap, integrable potential outcomes $y_0, y_1$, and
measurable uplift model $\widehat{u}$, evaluating $\mathrm{AUNUC}$ at the upper-tail rank $R(x)$
equals the importance-weighted integral over `observedJointMeasure μ κ`. -/
theorem aunuc_tailRank_eq_observedJointMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ)
    (hy₁ : Integrable y₁ μ) (hu : Measurable uHat)
    (hoverlap : ∀ᵐ z ∂μ, (κ z).real {true} ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    aunuc μ (fun z ↦ y₁ z - y₀ z) uHat (tailRank μ uHat x) =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦ normUpliftCurveX μ (fun z ↦ y₁ z - y₀ z) uHat q.1 /
          (2 * (κ q.1).real {q.2})) p ∂(observedJointMeasure μ κ) := by
  have hτ : Integrable (fun z ↦ y₁ z - y₀ z) μ := hy₁.sub hy₀
  rw [aunuc_tailRank_eq_aunucX μ hτ hu x, aunucX_eq_observedJointMeasure μ κ hy₀ hy₁ hu hoverlap x]

/-- **Fully observable double-integral representation of $\mathrm{AUNUC}(R(x))$** purely in terms
of `signedOutcome`, `uHat`, `κ`, and `observedJointMeasure μ κ`. -/
theorem aunuc_tailRank_eq_double_observedJointMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Bool) [IsMarkovKernel κ] {y₀ y₁ uHat : X → ℝ} (hy₀ : Integrable y₀ μ)
    (hy₁ : Integrable y₁ μ) (hu : Measurable uHat)
    (hoverlap : ∀ᵐ z ∂μ, (κ z).real {true} ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    aunuc μ (fun z ↦ y₁ z - y₀ z) uHat (tailRank μ uHat x) =
      ∫ p, {q : X × Bool | uHat x ≤ uHat q.1}.indicator
        (fun q ↦
          (∫ p', {q' : X × Bool | uHat q.1 ≤ uHat q'.1}.indicator
            (fun q' ↦ signedOutcome y₀ y₁ q' / (κ q'.1).real {q'.2}) p'
              ∂(observedJointMeasure μ κ)) /
          (2 * (κ q.1).real {q.2})) p ∂(observedJointMeasure μ κ) := by
  rw [aunuc_tailRank_eq_observedJointMeasure μ κ hy₀ hy₁ hu hoverlap x]
  congr 1; ext p; congr 1; ext q
  rw [normUpliftCurveX_eq_observedJointMeasure μ κ hy₀ hy₁ hu hoverlap q.1]

/-- **Non-vacuity witness on a genuinely contextual, non-RCT, unbalanced observational model**:
there exists a binary feature distribution $\mu$, a Markov treatment kernel $\kappa$ with distinct
interior propensities $1 / 4$ and $3 / 4$ (`¬ IsRCTPolicy κ`), potential outcomes $y_0, y_1$, and
uplift model $\widehat{u}$ satisfying all hypotheses of `aunuc_tailRank_eq_observedJointMeasure`
with nonzero re-balanced values $\mathrm{V_N^{\mathcal{X}}}(\mathrm{true}) = 1$ and
$\mathrm{AUNUC}(R(\mathrm{true})) = 1 / 2$. -/
theorem exists_nonRCT_unbalanced_observed_rebalancing :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (y₀ y₁ uHat : Bool → ℝ),
      ¬ IsRCTPolicy κ ∧
      (∀ᵐ z ∂balancedTreatMeasure, (κ z).real {true} ∈ Set.Ioo (0 : ℝ) 1) ∧
      Integrable y₀ balancedTreatMeasure ∧ Integrable y₁ balancedTreatMeasure ∧ Measurable uHat ∧
      normUpliftCurveX balancedTreatMeasure (fun z ↦ y₁ z - y₀ z) uHat true = 1 ∧
      (∫ p, {q : Bool × Bool | uHat true ≤ uHat q.1}.indicator
        (fun q ↦ normUpliftCurveX balancedTreatMeasure (fun z ↦ y₁ z - y₀ z) uHat q.1 /
          (2 * (κ q.1).real {q.2})) p ∂(observedJointMeasure balancedTreatMeasure κ)) = 1 / 2 := by
  let ν₀ : Measure Bool :=
    ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false
  let ν₁ : Measure Bool :=
    ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
  have h14 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hν₀ : IsProbabilityMeasure ν₀ := ⟨by
    simp only [ν₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact h14⟩
  have hν₁ : IsProbabilityMeasure ν₁ := ⟨by
    simp only [ν₁, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, add_comm]
    exact h14⟩
  let κ : Kernel Bool Bool := Kernel.boolKernel ν₀ ν₁
  have hκ_f : (κ false).real {true} = 1 / 4 := by simp [κ, ν₀, measureReal_def]
  have hκ_t : (κ true).real {true} = 3 / 4 := by simp [κ, ν₁, measureReal_def]; norm_num
  have hnot_rct : ¬ IsRCTPolicy κ := by
    rw [isRCTPolicy_bool_iff]; rintro ⟨α, -, hα⟩
    have ht := hα true; have hf := hα false; linarith [hκ_t, hκ_f]
  have hov : ∀ᵐ z ∂balancedTreatMeasure, (κ z).real {true} ∈ Set.Ioo (0 : ℝ) 1 :=
    Eventually.of_forall fun z ↦ by cases z <;> simp [hκ_t, hκ_f] <;> norm_num
  let y₀ : Bool → ℝ := fun _ ↦ 0
  let y₁ : Bool → ℝ := fun z ↦ if z then 2 else 0
  let uHat : Bool → ℝ := fun z ↦ if z then 1 else 0
  have hvnx_t : normUpliftCurveX balancedTreatMeasure (fun z ↦ y₁ z - y₀ z) uHat true = 1 := by
    rw [normUpliftCurveX_def, integral_balancedTreatMeasure]; simp [y₀, y₁, uHat]
  have haunuc : aunuc balancedTreatMeasure (fun z ↦ y₁ z - y₀ z) uHat
      (tailRank balancedTreatMeasure uHat true) = 1 / 2 := by
    rw [aunuc_tailRank_eq_aunucX balancedTreatMeasure Integrable.of_finite .of_discrete,
      aunucX_def, integral_balancedTreatMeasure]
    have hmem : true ∈ {z : Bool | uHat true ≤ uHat z} := Set.mem_ofPred_eq.mpr le_rfl
    have hnmem : false ∉ {z : Bool | uHat true ≤ uHat z} := by simp [uHat]
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem, hvnx_t]; ring
  refine ⟨κ, inferInstance, y₀, y₁, uHat, hnot_rct, hov, Integrable.of_finite,
    Integrable.of_finite, .of_discrete, hvnx_t, ?_⟩
  rw [← aunuc_tailRank_eq_observedJointMeasure balancedTreatMeasure κ Integrable.of_finite
    Integrable.of_finite .of_discrete hov true, haunuc]

end XAxisRebalancing

end

end Papers.arxiv_2107_00537
