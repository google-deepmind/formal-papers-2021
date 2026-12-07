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

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Probability.ConditionalProbability

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Core Definitions and Distribution-Shift Decomposition (`arXiv:2106.03783v2`)

This module formalizes the foundational information-theoretic definitions from Sections 1–3 and
Appendix A of Federici, Tomioka, and Forré, *"An Information-theoretic Approach to Distribution
Shifts"* (`arXiv:2106.03783v2`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability
and divergence carriers.

## Main declarations

* `Papers.arxiv_2106_03783.condKlDiv`, `Papers.arxiv_2106_03783.condKlDivRV`: conditional
  Kullback–Leibler divergence $\mathrm{KL}(p_{Y|X} \Vert q_{Y|X})$ weighted by the marginal law
  of the first argument, together with its composition-product identification.
* `Papers.arxiv_2106_03783.trainMeasure`, `Papers.arxiv_2106_03783.testMeasure`,
  `Papers.arxiv_2106_03783.selectionMinWeight`,
  `Papers.arxiv_2106_03783.selectionMaxWeight`,
  `Papers.arxiv_2106_03783.trainError`, `Papers.arxiv_2106_03783.testError`: binary selection
  split $T \in \{\mathrm{false}, \mathrm{true}\}$ (representing $t=0$ test and $t=1$ train),
  weights $\alpha := \min\{p(t=0), p(t=1)\}$ and $1 - \alpha$, and KL predictive errors.
* `Papers.arxiv_2106_03783.encMeasure`, `Papers.arxiv_2106_03783.inducedModel`,
  `Papers.arxiv_2106_03783.encLatentKlDiv`,
  `Papers.arxiv_2106_03783.generalLoss`, `Papers.arxiv_2106_03783.ibReg`,
  `Papers.arxiv_2106_03783.indepReg`, `Papers.arxiv_2106_03783.suffReg`,
  `Papers.arxiv_2106_03783.sepReg`: stochastic encoder extension $p \otimes_m q(z \mid x)$,
  induced predictor $q(y \mid x) = \mathbb{E}_{z \sim q(z|x)}[q(y \mid z)]$, general objective,
  and the four regularization criteria (Information Bottleneck, Independence, Sufficiency,
  Separation).
* `Papers.arxiv_2106_03783.distributionShift_eq_condKlDiv`,
  `Papers.arxiv_2106_03783.distributionShift_eq_covariate_add_concept`,
  `Papers.arxiv_2106_03783.distributionShift_eq_zero_of_indep_noise`: Section 1.2
  characterization $I(XY; T) = \mathrm{KL}(p(x,y \mid t) \Vert p(x,y)) = I(X; T) + I(Y; T \mid X)$
  and vanishing under IID selection $T = f(\epsilon)$.

## Source correspondence

* Section 1.1 & Appendix A.1 (`sections/neurips/framework.tex:1-14`,
  `sections/neurips/appendix.tex:2-36`): `condKlDiv`, `condKlDivRV`, `trainMeasure`, `testMeasure`,
  `trainError`, `testError`.
* Section 1.2 (`sections/neurips/framework.tex:17-34`): `distributionShift_eq_condKlDiv`,
  `distributionShift_eq_covariate_add_concept`, `distributionShift_eq_zero_of_indep_noise`.
* Section 2 & 2.3 (`sections/neurips/framework.tex:70-73, 117-120`): `encMeasure`,
  `inducedModel`, `encLatentKlDiv`, `generalLoss`.
* Section 3 (`sections/neurips/criteria.tex:12-62`): `ibReg`, `indepReg`, `suffReg`, `sepReg`.

## Formalization notes

None in this module (the statement discrepancies in Proposition 3, Appendices B.4 and B.8, and
Table 1 are documented and addressed in `PointwiseJSD.lean`, `DivergenceInequalities.lean`,
`CriteriaAndPriorShift.lean`, `CMNISTCriteriaAndErrata.lean`, and under `## Formalization Notes`
in `README.md`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Conditional Kullback–Leibler divergence -/

section ConditionalKL

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **Conditional Kullback–Leibler divergence** of kernel `κ` against kernel `η` weighted by
marginal measure `μ` on the conditioning space:
$\mathrm{KL}(\kappa \Vert \eta; \mu) = \int \mathrm{KL}(\kappa(x) \Vert \eta(x)) \, d\mu(x)$. -/
def condKlDiv (μ : Measure α) (κ η : Kernel α β) : ℝ≥0∞ :=
  ∫⁻ x, klDiv (κ x) (η x) ∂μ

/-- Definitional unfolding of `condKlDiv`. -/
theorem condKlDiv_def (μ : Measure α) (κ η : Kernel α β) :
    condKlDiv μ κ η = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rfl

/-- Conditional KL divergence under the zero marginal vanishes. -/
@[simp, grind =]
theorem condKlDiv_zero_measure (κ η : Kernel α β) :
    condKlDiv (0 : Measure α) κ η = 0 := by
  simp [condKlDiv_def]

/-- Conditional KL divergence of any `IsFiniteKernel` against itself vanishes. -/
@[simp, grind =]
theorem condKlDiv_self (μ : Measure α) (κ : Kernel α β) [IsFiniteKernel κ] :
    condKlDiv μ κ κ = 0 := by
  simp [condKlDiv_def]

/-- Composition-product identification: when `(α, β)` satisfies
`MeasurableSpace.CountableOrCountablyGenerated`, `condKlDiv μ κ η` equals `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`.
-/
theorem condKlDiv_eq_klDiv_compProd
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    condKlDiv μ κ η = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  rw [condKlDiv_def, TauCeti.klDiv_compProd_right]

/-- Conditional KL divergence of two Markov kernels vanishes iff they agree `μ`-a.e. -/
theorem condKlDiv_eq_zero_iff
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} {κ η : Kernel α β}
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    condKlDiv μ κ η = 0 ↔ ∀ᵐ x ∂μ, κ x = η x := by
  rw [condKlDiv_def, lintegral_eq_zero_iff (Kernel.measurable_klDiv κ η)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]

/-- **Random-variable conditional KL divergence** $\mathrm{KL}(p_{Y|X} \Vert q_{Y|X})$ of a
random variable `Y : Ω → β` given `X : Ω → α` under `P` against a model kernel `q : Kernel α β`.
The expectation is weighted by the first-argument marginal `P.map X`. -/
def condKlDivRV [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (q : Kernel α β) : ℝ≥0∞ :=
  condKlDiv (P.map X) (condDistrib Y X P) q

/-- Definitional unfolding of `condKlDivRV`. -/
theorem condKlDivRV_def [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (q : Kernel α β) :
    condKlDivRV X Y P q = condKlDiv (P.map X) (condDistrib Y X P) q := by
  rfl

/-- Composition-product identification for `condKlDivRV`:
$\mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) = \mathrm{KL}(P_{(X,Y)} \Vert P_X \otimes_m q)$. -/
theorem condKlDivRV_eq_klDiv_compProd
    [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (q : Kernel α β) [IsFiniteKernel q] :
    condKlDivRV X Y P q =
      klDiv (P.map fun ω ↦ (X ω, Y ω)) ((P.map X) ⊗ₘ q) := by
  rw [condKlDivRV_def, condKlDiv_eq_klDiv_compProd,
    compProd_map_condDistrib (μ := P) hX hY]

/-- Conditional KL divergence against the true conditional distribution `condDistrib Y X P`
vanishes. -/
@[simp, grind =]
theorem condKlDivRV_condDistrib [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    condKlDivRV X Y P (condDistrib Y X P) = 0 := by
  simp [condKlDivRV_def]

/-- `condKlDivRV` under the zero measure vanishes. -/
@[simp, grind =]
theorem condKlDivRV_zero_measure [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (q : Kernel α β) :
    condKlDivRV X Y (0 : Measure Ω) q = 0 := by
  simp [condKlDivRV_def]

/-- A model kernel achieves zero `condKlDivRV` iff it agrees `P.map X`-a.e. with
`condDistrib Y X P`. -/
theorem condKlDivRV_eq_zero_iff
    [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    {q : Kernel α β} [IsMarkovKernel q] :
    condKlDivRV X Y P q = 0 ↔ ∀ᵐ x ∂(P.map X), condDistrib Y X P x = q x := by
  rw [condKlDivRV_def, condKlDiv_eq_zero_iff]

end ConditionalKL

/-! ### Binary selection split, train/test errors, and weights -/

section SelectionSplit

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **Training distribution** $p(\cdot \mid t = 1)$, modeled via `ProbabilityTheory.cond` on the
event `T ⁻¹' {true}`. -/
def trainMeasure (T : Ω → Bool) (P : Measure Ω) : Measure Ω :=
  ProbabilityTheory.cond P (T ⁻¹' {true})

/-- Definitional unfolding of `trainMeasure`. -/
theorem trainMeasure_def (T : Ω → Bool) (P : Measure Ω) :
    trainMeasure T P = ProbabilityTheory.cond P (T ⁻¹' {true}) := by
  rfl

/-- **Test (out-of-distribution) distribution** $p(\cdot \mid t = 0)$, modeled via
`ProbabilityTheory.cond` on the event `T ⁻¹' {false}`. -/
def testMeasure (T : Ω → Bool) (P : Measure Ω) : Measure Ω :=
  ProbabilityTheory.cond P (T ⁻¹' {false})

/-- Definitional unfolding of `testMeasure`. -/
theorem testMeasure_def (T : Ω → Bool) (P : Measure Ω) :
    testMeasure T P = ProbabilityTheory.cond P (T ⁻¹' {false}) := by
  rfl

/-- `trainMeasure T P` is always a finite measure. -/
instance instIsFiniteMeasureTrainMeasure (T : Ω → Bool) (P : Measure Ω) :
    IsFiniteMeasure (trainMeasure T P) := by
  rw [trainMeasure_def]
  infer_instance

/-- `testMeasure T P` is always a finite measure. -/
instance instIsFiniteMeasureTestMeasure (T : Ω → Bool) (P : Measure Ω) :
    IsFiniteMeasure (testMeasure T P) := by
  rw [testMeasure_def]
  infer_instance

/-- `trainMeasure` is a probability measure whenever the selection event `T ⁻¹' {true}` has
strictly positive probability under finite `P`. -/
theorem isProbabilityMeasure_trainMeasure {T : Ω → Bool} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : P (T ⁻¹' {true}) ≠ 0) :
    IsProbabilityMeasure (trainMeasure T P) := by
  rw [trainMeasure_def]
  exact cond_isProbabilityMeasure hT

/-- `testMeasure` is a probability measure whenever the non-selection event `T ⁻¹' {false}` has
strictly positive probability under finite `P`. -/
theorem isProbabilityMeasure_testMeasure {T : Ω → Bool} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : P (T ⁻¹' {false}) ≠ 0) :
    IsProbabilityMeasure (testMeasure T P) := by
  rw [testMeasure_def]
  exact cond_isProbabilityMeasure hT

/-- **Train error** $\mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|X})$ of a predictive kernel `q` on the
selected distribution `trainMeasure T P`. -/
def trainError [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (q : Kernel α β) : ℝ≥0∞ :=
  condKlDivRV X Y (trainMeasure T P) q

/-- Definitional unfolding of `trainError`. -/
theorem trainError_def [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (q : Kernel α β) :
    trainError X Y T P q = condKlDivRV X Y (trainMeasure T P) q := by
  rfl

/-- **Test error** $\mathrm{KL}(p^{t=0}_{Y|X} \Vert q_{Y|X})$ of a predictive kernel `q` on the
unselected distribution `testMeasure T P`. -/
def testError [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (q : Kernel α β) : ℝ≥0∞ :=
  condKlDivRV X Y (testMeasure T P) q

/-- Definitional unfolding of `testError`. -/
theorem testError_def [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (q : Kernel α β) :
    testError X Y T P q = condKlDivRV X Y (testMeasure T P) q := by
  rfl

/-- Minimum selection class probability $\alpha := \min\{p(t = 0), p(t = 1)\} \in [0, 1/2]$. -/
def selectionMinWeight (T : Ω → Bool) (P : Measure Ω) : ℝ≥0∞ :=
  min (P (T ⁻¹' {false})) (P (T ⁻¹' {true}))

/-- Definitional unfolding of `selectionMinWeight`. -/
theorem selectionMinWeight_def (T : Ω → Bool) (P : Measure Ω) :
    selectionMinWeight T P = min (P (T ⁻¹' {false})) (P (T ⁻¹' {true})) := by
  rfl

/-- Complementary maximum selection class probability $1 - \alpha = \max\{p(t = 0), p(t = 1)\}$. -/
def selectionMaxWeight (T : Ω → Bool) (P : Measure Ω) : ℝ≥0∞ :=
  1 - selectionMinWeight T P

/-- Definitional unfolding of `selectionMaxWeight`. -/
theorem selectionMaxWeight_def (T : Ω → Bool) (P : Measure Ω) :
    selectionMaxWeight T P = 1 - selectionMinWeight T P := by
  rfl

/-- For a probability measure `P` and measurable `T : Ω → Bool`, the probabilities of `false` and
`true` sum to `1`. -/
theorem measure_preimage_false_add_true {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) :
    P (T ⁻¹' {false}) + P (T ⁻¹' {true}) = 1 := by
  have hdisj : Disjoint (T ⁻¹' {false}) (T ⁻¹' {true}) :=
    Set.disjoint_iff.2 fun ω hω ↦ by simp_all
  have hunion : T ⁻¹' {false} ∪ T ⁻¹' {true} = Set.univ := by
    ext ω
    cases T ω <;> simp
  have htru : MeasurableSet (T ⁻¹' {true}) := hT (measurableSet_singleton true)
  rw [← measure_union hdisj htru, hunion, measure_univ]

/-- Under a probability measure, `selectionMaxWeight T P = max (P (T ⁻¹' {false}))
(P (T ⁻¹' {true}))`. -/
theorem selectionMaxWeight_eq_max {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) :
    selectionMaxWeight T P = max (P (T ⁻¹' {false})) (P (T ⁻¹' {true})) := by
  rw [selectionMaxWeight_def, selectionMinWeight_def, ← measure_preimage_false_add_true (P := P) hT]
  set a := P (T ⁻¹' {false})
  set b := P (T ⁻¹' {true})
  have ha : a ≠ ∞ := measure_ne_top P _
  have hb : b ≠ ∞ := measure_ne_top P _
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, ENNReal.add_sub_cancel_left ha]
  · rw [min_eq_right hba, max_eq_left hba, ENNReal.add_sub_cancel_right hb]

/-- Under a probability measure, `selectionMinWeight T P ≤ 2⁻¹`. -/
theorem selectionMinWeight_le_half {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) :
    selectionMinWeight T P ≤ (2⁻¹ : ℝ≥0∞) := by
  have hsum := measure_preimage_false_add_true (P := P) hT
  have h2 : 2 * selectionMinWeight T P ≤ 1 := by
    rw [two_mul, ← hsum, selectionMinWeight_def]
    exact add_le_add (min_le_left _ _) (min_le_right _ _)
  calc selectionMinWeight T P
      = 2⁻¹ * (2 * selectionMinWeight T P) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2⁻¹ * 1 := by gcongr
    _ = 2⁻¹ := mul_one _

/-- Under a probability measure, `2⁻¹ ≤ selectionMaxWeight T P`. -/
theorem half_le_selectionMaxWeight {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) :
    (2⁻¹ : ℝ≥0∞) ≤ selectionMaxWeight T P := by
  rw [selectionMaxWeight_def]
  have h := selectionMinWeight_le_half (P := P) hT
  have htwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h1 : (1 : ℝ≥0∞) - (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
    rw [← htwo, two_mul, ENNReal.add_sub_cancel_right (by norm_num)]
  calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := h1.symm
    _ ≤ 1 - selectionMinWeight T P := tsub_le_tsub_left h 1

/-- Under a probability measure, `0 < selectionMaxWeight T P` unconditionally. -/
theorem selectionMaxWeight_pos {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) :
    0 < selectionMaxWeight T P :=
  lt_of_lt_of_le (by norm_num) (half_le_selectionMaxWeight hT)

/-- Under a probability measure, `selectionMaxWeight T P ≠ 0` unconditionally. -/
theorem selectionMaxWeight_ne_zero {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) :
    selectionMaxWeight T P ≠ 0 :=
  (selectionMaxWeight_pos hT).ne'

/-- `selectionMaxWeight T P ≤ 1`. -/
theorem selectionMaxWeight_le_one (T : Ω → Bool) (P : Measure Ω) :
    selectionMaxWeight T P ≤ 1 := by
  rw [selectionMaxWeight_def]
  exact tsub_le_self

end SelectionSplit

/-! ### Encoder joint space, induced predictor, and regularization criteria -/

section EncoderAndCriteria

variable {Ω α β ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ε] [MeasurableSpace ζ]

/-- **Encoder-extended joint probability measure** on `Ω × ζ`: pairs each sample `ω : Ω` with
a latent code `z : ζ` drawn conditionally from `qZX (X ω)` (so `Z ⟂ (Y, E, T) | X`). -/
def encMeasure (P : Measure Ω) (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) : Measure (Ω × ζ) :=
  P ⊗ₘ (qZX.comap X hX)

/-- Definitional unfolding of `encMeasure`. -/
theorem encMeasure_def (P : Measure Ω) (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) :
    encMeasure P X hX qZX = P ⊗ₘ (qZX.comap X hX) := by
  rfl

/-- `encMeasure` is a probability measure whenever `P` is a probability measure and `qZX` is a
Markov kernel. -/
instance instIsProbabilityMeasureEncMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (hX : Measurable X) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    IsProbabilityMeasure (encMeasure P X hX qZX) := by
  rw [encMeasure_def]
  infer_instance

/-- `encMeasure` is a finite measure whenever `P` is finite and `qZX` is a Markov kernel. -/
instance instIsFiniteMeasureEncMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α) (hX : Measurable X) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    IsFiniteMeasure (encMeasure P X hX qZX) := by
  rw [encMeasure_def]
  infer_instance

/-- Projecting `encMeasure P X hX qZX` onto `Ω` recovers `P`. -/
@[simp]
theorem fst_encMeasure (P : Measure Ω) [SFinite P] (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    (encMeasure P X hX qZX).fst = P := by
  rw [encMeasure_def, Measure.fst_compProd]

/-- Mapping `(Prod.map X id)` on `encMeasure P X hX qZX` gives `(P.map X) ⊗ₘ qZX`. -/
theorem map_prodMap_encMeasure (P : Measure Ω) [SFinite P] (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) [IsSFiniteKernel qZX] :
    (encMeasure P X hX qZX).map (Prod.map X id) = P.map X ⊗ₘ qZX := by
  rw [encMeasure_def]
  exact Measure.map_prodMap_compProd_comap P qZX hX

/-- The marginal law of `(X ∘ Prod.fst, Prod.snd)` under `encMeasure` equals `(P.map X) ⊗ₘ qZX`.
-/
theorem map_features_latent_encMeasure (P : Measure Ω) [SFinite P] (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) [IsSFiniteKernel qZX] :
    (encMeasure P X hX qZX).map (fun p ↦ (X p.1, p.2)) = P.map X ⊗ₘ qZX :=
  map_prodMap_encMeasure P X hX qZX

/-- Restricting `encMeasure` to `s ×ˢ Set.univ` equals `encMeasure` on the restricted measure
`P.restrict s`. -/
theorem restrict_prod_univ_encMeasure (P : Measure Ω) [SFinite P] (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) {s : Set Ω} (hs : MeasurableSet s) :
    (encMeasure P X hX qZX).restrict (s ×ˢ Set.univ) =
      encMeasure (P.restrict s) X hX qZX := by
  rw [encMeasure_def, encMeasure_def]
  exact (Measure.compProd_restrict_left P (qZX.comap X hX) hs).symm

/-- Conditioning `encMeasure` on an event `s` on `Ω` commutes with `encMeasure`. -/
theorem cond_encMeasure (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (hX : Measurable X)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] {s : Set Ω} (hs : MeasurableSet s) :
    ProbabilityTheory.cond (encMeasure P X hX qZX) (Prod.fst ⁻¹' s) =
      encMeasure (ProbabilityTheory.cond P s) X hX qZX := by
  have hpre : Prod.fst ⁻¹' s = (s ×ˢ (Set.univ : Set ζ)) := by ext ⟨ω, z⟩; simp
  have hm : (encMeasure P X hX qZX) (s ×ˢ Set.univ) = P s := by
    rw [← hpre, ← Measure.map_apply measurable_fst hs]
    change (encMeasure P X hX qZX).fst s = P s
    rw [fst_encMeasure]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hpre,
    restrict_prod_univ_encMeasure P X hX qZX hs, hm, encMeasure_def, encMeasure_def]
  ext t ht
  simp only [smul_apply, smul_eq_mul, Measure.compProd_apply ht, lintegral_smul_measure]

/-- **Induced marginal predictive kernel**
$q(y \mid x) = \mathbb{E}_{z \sim q(z \mid x)}[q(y \mid z)]$,
implemented as Markov kernel composition `qYZ ∘ₖ qZX`. -/
def inducedModel (qZX : Kernel α ζ) (qYZ : Kernel ζ β) : Kernel α β :=
  qYZ ∘ₖ qZX

/-- Definitional unfolding of `inducedModel`. -/
theorem inducedModel_def (qZX : Kernel α ζ) (qYZ : Kernel ζ β) :
    inducedModel qZX qYZ = qYZ ∘ₖ qZX := by
  rfl

/-- `inducedModel qZX qYZ` is a Markov kernel whenever `qZX` and `qYZ` are Markov kernels. -/
instance instIsMarkovKernelInducedModel (qZX : Kernel α ζ) (qYZ : Kernel ζ β)
    [IsMarkovKernel qZX] [IsMarkovKernel qYZ] :
    IsMarkovKernel (inducedModel qZX qYZ) := by
  rw [inducedModel_def]
  infer_instance

/-- Under a deterministic encoder `qZX = Kernel.deterministic g hg`, `inducedModel` evaluates
pointwise as `qYZ (g x)`. -/
@[simp]
theorem inducedModel_deterministic (g : α → ζ) (hg : Measurable g) (qYZ : Kernel ζ β)
    (x : α) :
    inducedModel (Kernel.deterministic g hg) qYZ x = qYZ (g x) := by
  rw [inducedModel_def, Kernel.comp_apply, Kernel.deterministic_apply]
  ext s hs
  rw [Measure.bind_apply hs qYZ.aemeasurable, lintegral_dirac' _ (qYZ.measurable_coe hs)]

/-- **Variational encoder–classifier conditional KL divergence**
$\mathrm{KL}(p_{Y|X} \Vert q_{Y|Z}) :=
\mathbb{E}_{x,y \sim p(x,y)} \mathbb{E}_{z \sim q(z|x)}[\log \frac{p(y|x)}{q(y|z)}]$
from eq. (22) and Appendix B.5, realized via `condKlDiv` of the `(X, Z) ↦ Y` conditional law
against `qYZ ∘ Prod.snd`. -/
def encLatentKlDiv [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (qYZ : Kernel ζ β) : ℝ≥0∞ :=
  let Pe := encMeasure P X hX qZX
  condKlDiv (Pe.map fun p ↦ (X p.1, p.2))
    (condDistrib (Y ∘ Prod.fst) (fun p ↦ (X p.1, p.2)) Pe)
    (qYZ.comap Prod.snd measurable_snd)

/-- Definitional unfolding of `encLatentKlDiv`. -/
theorem encLatentKlDiv_def [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (qYZ : Kernel ζ β) :
    encLatentKlDiv X hX Y P qZX qYZ =
      let Pe := encMeasure P X hX qZX
      condKlDiv (Pe.map fun p ↦ (X p.1, p.2))
        (condDistrib (Y ∘ Prod.fst) (fun p ↦ (X p.1, p.2)) Pe)
        (qYZ.comap Prod.snd measurable_snd) := by
  rfl

/-- **General loss function** $\mathcal{L}(q_{Z|X}, q_{Y|Z}; \lambda) =
\mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|Z}) + \lambda \, \mathcal{R}(q_{Z|X})$ from Section 2.3,
for non-negative trade-off parameter $\lambda \in \mathbb{R}_{\ge 0}$. -/
def generalLoss [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (qYZ : Kernel ζ β)
    (lam : ℝ≥0) (reg : Kernel α ζ → ℝ≥0∞) : ℝ≥0∞ :=
  encLatentKlDiv X hX Y (trainMeasure T P) qZX qYZ + (lam : ℝ≥0∞) * reg qZX

/-- Definitional unfolding of `generalLoss`. -/
theorem generalLoss_def [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (qYZ : Kernel ζ β)
    (lam : ℝ≥0) (reg : Kernel α ζ → ℝ≥0∞) :
    generalLoss X hX Y T P qZX qYZ lam reg =
      encLatentKlDiv X hX Y (trainMeasure T P) qZX qYZ + (lam : ℝ≥0∞) * reg qZX := by
  rfl

/-- **Information Bottleneck regularizer** (Section 3.1): $\mathcal{R}_{\mathrm{IB}}(q_{Z|X}) =
I_{t=1}(X; Z)$. -/
def ibReg (X : Ω → α) (hX : Measurable X) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) : ℝ≥0∞ :=
  mutualInfoRV (X ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)

/-- Definitional unfolding of `ibReg`. -/
theorem ibReg_def (X : Ω → α) (hX : Measurable X) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) :
    ibReg X hX T P qZX =
      mutualInfoRV (X ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX) := by
  rfl

/-- **Independence / statistical parity regularizer** (Section 3.2):
$\mathcal{R}_{\mathrm{ind}}(q_{Z|X}) = I_{t=1}(E; Z)$. -/
def indepReg (X : Ω → α) (hX : Measurable X) (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) : ℝ≥0∞ :=
  mutualInfoRV (E ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)

/-- Definitional unfolding of `indepReg`. -/
theorem indepReg_def (X : Ω → α) (hX : Measurable X) (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) :
    indepReg X hX E T P qZX =
      mutualInfoRV (E ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX) := by
  rfl

/-- **Sufficiency regularizer** (Section 3.3):
$\mathcal{R}_{\mathrm{suff}}(q_{Z|X}) = I_{t=1}(Y; E \mid Z)$. -/
def suffReg [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] : ℝ≥0∞ :=
  condMutualInfoRV (Y ∘ Prod.fst) (E ∘ Prod.fst) Prod.snd
    (encMeasure (trainMeasure T P) X hX qZX)

/-- Definitional unfolding of `suffReg`. -/
theorem suffReg_def [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    suffReg X hX Y E T P qZX =
      condMutualInfoRV (Y ∘ Prod.fst) (E ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) := by
  rfl

/-- **Separation / equalized odds regularizer** (Section 3.4):
$\mathcal{R}_{\mathrm{sep}}(q_{Z|X}) = I_{t=1}(E; Z \mid Y)$. -/
def sepReg [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] : ℝ≥0∞ :=
  condMutualInfoRV (E ∘ Prod.fst) Prod.snd (Y ∘ Prod.fst)
    (encMeasure (trainMeasure T P) X hX qZX)

/-- Definitional unfolding of `sepReg`. -/
theorem sepReg_def [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    sepReg X hX Y E T P qZX =
      condMutualInfoRV (E ∘ Prod.fst) Prod.snd (Y ∘ Prod.fst)
        (encMeasure (trainMeasure T P) X hX qZX) := by
  rfl

end EncoderAndCriteria

/-! ### Section 1.2: Distribution shift characterization and decomposition -/

section DistributionShift

variable {Ω α β ε : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace ε]

/-- **Distribution shift as conditional KL divergence** (Section 1.2):
$I((X, Y); T) = \mathrm{KL}(p(X, Y \mid T) \Vert p(X, Y))$. -/
theorem distributionShift_eq_condKlDiv
    [MeasurableSpace.CountableOrCountablyGenerated Bool (α × β)]
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P) :
    mutualInfoRV (fun ω ↦ (X ω, Y ω)) T P =
      condKlDiv (P.map T) (condDistrib (fun ω ↦ (X ω, Y ω)) T P)
        (Kernel.const Bool (P.map fun ω ↦ (X ω, Y ω))) := by
  have hswap : mutualInfoRV (fun ω ↦ (X ω, Y ω)) T P =
      mutualInfoRV T (fun ω ↦ (X ω, Y ω)) P :=
    mutualInfoRV_comm (hX.prodMk hY) hT
  rw [hswap, mutualInfoRV_def, mutualInfo_def]
  have hdis : P.map (fun ω ↦ (T ω, (X ω, Y ω))) =
      (P.map T) ⊗ₘ condDistrib (fun ω ↦ (X ω, Y ω)) T P :=
    (compProd_map_condDistrib (μ := P) hT (hX.prodMk hY)).symm
  have hfst : (P.map fun ω ↦ (T ω, (X ω, Y ω))).fst = P.map T :=
    Measure.fst_map_prodMk₀ hT (hX.prodMk hY)
  have hsnd : (P.map fun ω ↦ (T ω, (X ω, Y ω))).snd = P.map fun ω ↦ (X ω, Y ω) :=
    Measure.snd_map_prodMk₀ hT (hX.prodMk hY)
  rw [hfst, hsnd, condKlDiv_eq_klDiv_compProd, Measure.compProd_const]
  congr 1

omit [StandardBorelSpace α] [Nonempty α] in
/-- **Distribution shift decomposition** (Section 1.2):
$I((X, Y); T) = I(X; T) + I(Y; T \mid X)$, separating distribution shift into covariate shift
$I(X; T)$ and concept shift $I(Y; T \mid X)$. -/
theorem distributionShift_eq_covariate_add_concept
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P) :
    mutualInfoRV (fun ω ↦ (X ω, Y ω)) T P =
      mutualInfoRV X T P + condMutualInfoRV Y T X P := by
  have heq : mutualInfoRV (fun ω ↦ (X ω, Y ω)) T P =
      mutualInfoRV (fun ω ↦ (Y ω, X ω)) T P := by
    refine le_antisymm ?_ ?_
    · simpa [Function.comp_def] using mutualInfoRV_comp_le (hY.prodMk hX) hT
        (f := Prod.swap) measurable_swap (g := id) measurable_id
    · simpa [Function.comp_def] using mutualInfoRV_comp_le (hX.prodMk hY) hT
        (f := Prod.swap) measurable_swap (g := id) measurable_id
  rw [heq, mutualInfoRV_comm (hY.prodMk hX) hT, mutualInfoRV_prod_right_eq_add hT hY hX,
    mutualInfoRV_comm hT hX, condMutualInfoRV_comm hT hY hX]

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
/-- **Zero distribution shift under IID selection** (Section 1.2): whenever `T = f ∘ ε` for
independent noise `ε ⟂ᵢ[P] (X, Y)`, the distribution shift $I((X, Y); T)$ vanishes. -/
theorem distributionShift_eq_zero_of_indep_noise
    {X : Ω → α} {Y : Ω → β} {N : Ω → ε} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hN : AEMeasurable N P)
    {f : ε → Bool} (hf : Measurable f)
    (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, Y ω)) :
    mutualInfoRV (fun ω ↦ (X ω, Y ω)) (fun ω ↦ f (N ω)) P = 0 := by
  have hind' : (fun ω ↦ (X ω, Y ω)) ⟂ᵢ[P] fun ω ↦ f (N ω) :=
    (hind.symm).comp measurable_id hf
  exact (mutualInfoRV_eq_zero_iff_indepFun (hX.prodMk hY)
    (hf.comp_aemeasurable hN)).2 hind'

end DistributionShift

end Papers.arxiv_2106_03783
