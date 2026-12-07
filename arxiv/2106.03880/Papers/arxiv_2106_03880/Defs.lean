module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias C. Caro, Elies Gil-Fuster,
   Johannes Jakob Meyer, Jens Eisert, Ryan Sweke, "Encoding-dependent generalization bounds for
   parametrized quantum circuits", arXiv:2106.03880 (v3), https://arxiv.org/abs/2106.03880, DOI:
   https://doi.org/10.22331/q-2021-11-17-582. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Definitions for Encoding-Dependent Generalization Bounds of Parametrized Quantum Circuits

Core domains, statistical risk functionals, symmetric frequency spectra, generalized trigonometric
polynomial (GTP) classes, and data-reuploading parametrized quantum circuit (PQC) architectures
developed under standard Lean axioms.

## Main declarations

- `inputCube`, `InputDomain`, `sampleInputs`, `trueRisk`, `empiricalRisk`, `generalizationGap`,
  `lossClass`, `IsBoundedLipschitzLoss`, `IsBoundedHolderLoss`.
- `freqDot`, `IsSymmetricSpectrum`, `IsHalfSpectrum`, `lexPosFreqs`, `coordMaxFreq`,
  `freqL1Bound`.
- `complexGtp`, `complexGtpReal`, `IsConjSymmetricCoeff`, `realGtp`, `gtpCoeffL2Norm`,
  `gtpCoeffL1Norm`, `gtpCoeffLpNorm`, `cubeSupNorm`, `toBoundedContinuousSet`.
- `supBoundedGtpClass`, `strengthenedGtpClass`, `l2BoundedGtpClass`, `lpBoundedGtpClass`,
  `sineNeuronClass`, `trigMonomialClass`.
- `EncodingGate`, `eigenvalueDiffs`, `EncodingStrategy`, `QuantumCircuitArchitecture`,
  `IsIntegerSpectrum`, `IsPauliTensorHamiltonian`, `IsKappaLocalHamiltonian`.

## Source correspondence

- `draft.tex` Section 2 (``, Eqs. ``,
  ``) and Section 5 (``):
  `inputCube`, `InputDomain`, `sampleInputs`, `trueRisk`, `empiricalRisk`, `generalizationGap`,
  `lossClass`, `IsBoundedLipschitzLoss`, `IsBoundedHolderLoss`.
- `draft.tex` Section 3 (``, Eq. ``)
  and Section 5 (``, Eqs. ``,
  ``, ``,
  ``, ``):
  `freqDot`, `IsSymmetricSpectrum`, `IsHalfSpectrum`, `lexPosFreqs`, `coordMaxFreq`,
  `freqL1Bound`, `complexGtp`, `complexGtpReal`, `realGtp`, `gtpCoeffL2Norm`, `gtpCoeffL1Norm`,
  `gtpCoeffLpNorm`, `supBoundedGtpClass`, `strengthenedGtpClass`, `l2BoundedGtpClass`,
  `lpBoundedGtpClass`, `sineNeuronClass`, `trigMonomialClass`.
- `draft.tex` Section 3 (``, ``,
  ``) and Section 6 (``):
  `EncodingGate`, `eigenvalueDiffs`, `EncodingStrategy`, `QuantumCircuitArchitecture`,
  `IsIntegerSpectrum`, `IsPauliTensorHamiltonian`, `IsKappaLocalHamiltonian`.
-/

public section

namespace Papers.arxiv_2106_03880

open MeasureTheory
open scoped ENNReal NNReal Pointwise Matrix MatrixGroups Matrix.Norms.L2Operator
  BoundedContinuousFunction InnerProductSpace

/-! ### Input Cube, Risks, Generalization Gap, and Loss Predicates -/

/-- The half-open angle cube $[0, 2\pi)^d \subseteq \mathbb{R}^d$. -/
noncomputable def inputCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ico 0 (2 * Real.pi))
/-- Definitional expansion of `inputCube`. -/
theorem inputCube_def (d : ℕ) :
    inputCube d = Set.pi Set.univ (fun _ ↦ Set.Ico 0 (2 * Real.pi)) := by rfl
/-- Coordinatewise characterization of membership in $[0, 2\pi)^d$. -/
@[simp] theorem mem_inputCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ inputCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i < 2 * Real.pi := by simp [inputCube_def]
/-- The zero vector lies in $[0, 2\pi)^d$ for every dimension $d$. -/
theorem zero_mem_inputCube (d : ℕ) : (0 : Fin d → ℝ) ∈ inputCube d := by
  rw [mem_inputCube_iff]; exact fun _ ↦ ⟨le_rfl, by positivity⟩
/-- The cube $[0, 2\pi)^d$ is nonempty for every dimension $d$. -/
theorem inputCube_nonempty (d : ℕ) : (inputCube d).Nonempty := ⟨0, zero_mem_inputCube d⟩
/-- Every coordinate of a point in $[0, 2\pi)^d$ has absolute value at most $2\pi$. -/
theorem abs_coord_le_two_pi_of_mem_inputCube {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ inputCube d) (i : Fin d) : |x i| ≤ 2 * Real.pi := by
  obtain ⟨h0, hlt⟩ := mem_inputCube_iff.mp hx i; exact (abs_of_nonneg h0).trans_le hlt.le

/-- The data input domain $[0, 2\pi)^d$ as a subtype of `Fin d → ℝ`. -/
noncomputable abbrev InputDomain (d : ℕ) : Type := ↥(inputCube d)
/-- The input domain $[0, 2\pi)^d$ is nonempty in every dimension $d$. -/
instance instNonemptyInputDomain (d : ℕ) : Nonempty (InputDomain d) := ⟨⟨0, zero_mem_inputCube d⟩⟩
/-- Every coordinate of `x : InputDomain d` is nonnegative. -/
theorem InputDomain.coord_nonneg {d : ℕ} (x : InputDomain d) (i : Fin d) :
    0 ≤ (x : Fin d → ℝ) i := (mem_inputCube_iff.mp x.2 i).1
/-- Every coordinate of `x : InputDomain d` is strictly less than $2\pi$. -/
theorem InputDomain.coord_lt_two_pi {d : ℕ} (x : InputDomain d) (i : Fin d) :
    (x : Fin d → ℝ) i < 2 * Real.pi := (mem_inputCube_iff.mp x.2 i).2
/-- Every coordinate of `x : InputDomain d` has absolute value at most $2\pi$. -/
theorem InputDomain.abs_coord_le_two_pi {d : ℕ} (x : InputDomain d) (i : Fin d) :
    |(x : Fin d → ℝ) i| ≤ 2 * Real.pi := abs_coord_le_two_pi_of_mem_inputCube x.2 i

/-- Projection $S|_x = (x_1, \dots, x_m)$ extracting unlabeled inputs from $S$. -/
def sampleInputs {𝒳 𝒴 : Type*} {m : ℕ} (S : Fin m → 𝒳 × 𝒴) : Fin m → 𝒳 := fun i ↦ (S i).1
/-- Definitional expansion of `sampleInputs`. -/
theorem sampleInputs_def {𝒳 𝒴 : Type*} {m : ℕ} (S : Fin m → 𝒳 × 𝒴) :
    sampleInputs S = fun i ↦ (S i).1 := by rfl
/-- Coordinate evaluation of `sampleInputs`. -/
@[simp] theorem sampleInputs_apply {𝒳 𝒴 : Type*} {m : ℕ} (S : Fin m → 𝒳 × 𝒴) (i : Fin m) :
    sampleInputs S i = (S i).1 := by rfl

/-- Expected risk $R(h) = \int_{\mathcal{X} \times \mathcal{Y}} \ell(y, h(x)) \,\mathrm{d}P$. -/
noncomputable def trueRisk {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) : ℝ := ∫ z, ℓ z.2 (h z.1) ∂P
/-- Unapplied definitional expansion of `trueRisk`. -/
theorem trueRisk_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : 𝒴 → 𝒴 → ℝ) : trueRisk P ℓ = fun h ↦ ∫ z, ℓ z.2 (h z.1) ∂P := by rfl
/-- Evaluation of `trueRisk`. -/
@[simp] theorem trueRisk_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure (𝒳 × 𝒴)) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    trueRisk P ℓ h = ∫ z, ℓ z.2 (h z.1) ∂P := by rfl

/-- Empirical risk $\hat{R}_S(h) = \frac{1}{m} \sum_{i=1}^m \ell(y_i, h(x_i))$ over sample $S$. -/
noncomputable def empiricalRisk {𝒳 𝒴 : Type*} {m : ℕ}
    (S : Fin m → 𝒳 × 𝒴) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (fun z ↦ ℓ z.2 (h z.1))
/-- Expression of `empiricalRisk` in terms of `ProbabilityTheory.empiricalExpectation`. -/
theorem empiricalRisk_def {𝒳 𝒴 : Type*} {m : ℕ}
    (S : Fin m → 𝒳 × 𝒴) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    empiricalRisk S ℓ h = ProbabilityTheory.empiricalExpectation S (fun z ↦ ℓ z.2 (h z.1)) := by rfl
/-- Explicit finite-average expansion of `empiricalRisk`. -/
@[simp] theorem empiricalRisk_apply {𝒳 𝒴 : Type*} {m : ℕ}
    (S : Fin m → 𝒳 × 𝒴) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    empiricalRisk S ℓ h = (m : ℝ)⁻¹ * ∑ i : Fin m, ℓ (S i).2 (h (S i).1) := by
  simp [empiricalRisk_def, ProbabilityTheory.empiricalExpectation_def]

/-- Generalization gap $R(h) - \hat{R}_S(h)$ with respect to distribution $P$ and sample $S$. -/
noncomputable def generalizationGap {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {m : ℕ} (P : Measure (𝒳 × 𝒴)) (S : Fin m → 𝒳 × 𝒴) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) : ℝ :=
  trueRisk P ℓ h - empiricalRisk S ℓ h
/-- Expression of `generalizationGap` as `trueRisk P ℓ h - empiricalRisk S ℓ h`. -/
theorem generalizationGap_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {m : ℕ} (P : Measure (𝒳 × 𝒴)) (S : Fin m → 𝒳 × 𝒴) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    generalizationGap P S ℓ h = trueRisk P ℓ h - empiricalRisk S ℓ h := by rfl
/-- Explicit integral-minus-sample-mean expansion of `generalizationGap`. -/
@[simp] theorem generalizationGap_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {m : ℕ} (P : Measure (𝒳 × 𝒴)) (S : Fin m → 𝒳 × 𝒴) (ℓ : 𝒴 → 𝒴 → ℝ) (h : 𝒳 → 𝒴) :
    generalizationGap P S ℓ h =
      (∫ z, ℓ z.2 (h z.1) ∂P) - (m : ℝ)⁻¹ * ∑ i : Fin m, ℓ (S i).2 (h (S i).1) := by
  simp [generalizationGap_def]

/-- Loss-composed function class $\{(x, y) \mapsto \ell(y, f(x)) \mid f \in \mathcal{F}\}$. -/
def lossClass {𝒳 𝒴 : Type*} (ℓ : 𝒴 → ℝ → ℝ) (ℱ : Set (𝒳 → ℝ)) : Set (𝒳 × 𝒴 → ℝ) :=
  (fun f (z : 𝒳 × 𝒴) ↦ ℓ z.2 (f z.1)) '' ℱ
/-- Definitional expansion of `lossClass`. -/
theorem lossClass_def {𝒳 𝒴 : Type*} (ℓ : 𝒴 → ℝ → ℝ) (ℱ : Set (𝒳 → ℝ)) :
    lossClass ℓ ℱ = (fun f (z : 𝒳 × 𝒴) ↦ ℓ z.2 (f z.1)) '' ℱ := by rfl
/-- Membership characterization for `lossClass`. -/
@[simp] theorem mem_lossClass_iff {𝒳 𝒴 : Type*} {ℓ : 𝒴 → ℝ → ℝ} {ℱ : Set (𝒳 → ℝ)}
    {g : 𝒳 × 𝒴 → ℝ} : g ∈ lossClass ℓ ℱ ↔ ∃ f ∈ ℱ, (fun z : 𝒳 × 𝒴 ↦ ℓ z.2 (f z.1)) = g := by rfl
/-- Post-composing a member $f \in \mathcal{F}$ with $\ell$ yields a member of `lossClass ℓ ℱ`. -/
theorem lossFunction_mem_lossClass {𝒳 𝒴 : Type*} (ℓ : 𝒴 → ℝ → ℝ) {ℱ : Set (𝒳 → ℝ)}
    {f : 𝒳 → ℝ} (hf : f ∈ ℱ) : (fun z : 𝒳 × 𝒴 ↦ ℓ z.2 (f z.1)) ∈ lossClass ℓ ℱ :=
  mem_lossClass_iff.mpr ⟨f, hf, rfl⟩

/-- Predicate stating that $\ell$ is measurable, $[0, c]$-valued, and $L$-Lipschitz in its second
argument uniformly over its first argument. -/
def IsBoundedLipschitzLoss (ℓ : ℝ → ℝ → ℝ) (c L : ℝ) : Prop :=
  Measurable (Function.uncurry ℓ) ∧ (∀ y z : ℝ, ℓ y z ∈ Set.Icc 0 c) ∧
    ∀ y z₁ z₂ : ℝ, |ℓ y z₁ - ℓ y z₂| ≤ L * |z₁ - z₂|
/-- Definitional expansion of `IsBoundedLipschitzLoss`. -/
theorem isBoundedLipschitzLoss_def (ℓ : ℝ → ℝ → ℝ) (c L : ℝ) :
    IsBoundedLipschitzLoss ℓ c L = (Measurable (Function.uncurry ℓ) ∧
      (∀ y z : ℝ, ℓ y z ∈ Set.Icc 0 c) ∧ ∀ y z₁ z₂ : ℝ, |ℓ y z₁ - ℓ y z₂| ≤ L * |z₁ - z₂|) := by rfl
/-- Simp characterization of `IsBoundedLipschitzLoss`. -/
@[simp] theorem isBoundedLipschitzLoss_iff {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} :
    IsBoundedLipschitzLoss ℓ c L ↔ Measurable (Function.uncurry ℓ) ∧
      (∀ y z : ℝ, 0 ≤ ℓ y z ∧ ℓ y z ≤ c) ∧ ∀ y z₁ z₂ : ℝ, |ℓ y z₁ - ℓ y z₂| ≤ L * |z₁ - z₂| := by
  simp [isBoundedLipschitzLoss_def]
/-- Joint measurability of a bounded Lipschitz loss. -/
theorem IsBoundedLipschitzLoss.measurable {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) : Measurable (Function.uncurry ℓ) :=
  (isBoundedLipschitzLoss_iff.mp hℓ).1
/-- Nonnegativity of a bounded Lipschitz loss. -/
theorem IsBoundedLipschitzLoss.nonneg {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (y z : ℝ) : 0 ≤ ℓ y z :=
  ((isBoundedLipschitzLoss_iff.mp hℓ).2.1 y z).1
/-- Upper bound $c$ on a bounded Lipschitz loss. -/
theorem IsBoundedLipschitzLoss.le_bound {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (y z : ℝ) : ℓ y z ≤ c :=
  ((isBoundedLipschitzLoss_iff.mp hℓ).2.1 y z).2
/-- Second-argument Lipschitz estimate for a bounded Lipschitz loss. -/
theorem IsBoundedLipschitzLoss.abs_sub_le {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (y z₁ z₂ : ℝ) : |ℓ y z₁ - ℓ y z₂| ≤ L * |z₁ - z₂| :=
  (isBoundedLipschitzLoss_iff.mp hℓ).2.2 y z₁ z₂

/-- Predicate stating that $\ell$ is measurable, $[0, c]$-valued, and $\alpha$-Hölder continuous
with constant $A$ in its second argument uniformly over its first argument. -/
def IsBoundedHolderLoss (ℓ : ℝ → ℝ → ℝ) (c A α : ℝ) : Prop :=
  Measurable (Function.uncurry ℓ) ∧ (∀ y z : ℝ, ℓ y z ∈ Set.Icc 0 c) ∧
    ∀ y z₁ z₂ : ℝ, |ℓ y z₁ - ℓ y z₂| ≤ A * |z₁ - z₂| ^ α
/-- Definitional expansion of `IsBoundedHolderLoss`. -/
theorem isBoundedHolderLoss_def (ℓ : ℝ → ℝ → ℝ) (c A α : ℝ) :
    IsBoundedHolderLoss ℓ c A α = (Measurable (Function.uncurry ℓ) ∧
      (∀ y z : ℝ, ℓ y z ∈ Set.Icc 0 c) ∧
      ∀ y z₁ z₂ : ℝ, |ℓ y z₁ - ℓ y z₂| ≤ A * |z₁ - z₂| ^ α) := by rfl
/-- Simp characterization of `IsBoundedHolderLoss`. -/
@[simp] theorem isBoundedHolderLoss_iff {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} :
    IsBoundedHolderLoss ℓ c A α ↔ Measurable (Function.uncurry ℓ) ∧
      (∀ y z : ℝ, 0 ≤ ℓ y z ∧ ℓ y z ≤ c) ∧
      ∀ y z₁ z₂ : ℝ, |ℓ y z₁ - ℓ y z₂| ≤ A * |z₁ - z₂| ^ α := by simp [isBoundedHolderLoss_def]
/-- Joint measurability of a bounded Hölder loss. -/
theorem IsBoundedHolderLoss.measurable {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ}
    (hℓ : IsBoundedHolderLoss ℓ c A α) : Measurable (Function.uncurry ℓ) :=
  (isBoundedHolderLoss_iff.mp hℓ).1
/-- Nonnegativity of a bounded Hölder loss. -/
theorem IsBoundedHolderLoss.nonneg {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ}
    (hℓ : IsBoundedHolderLoss ℓ c A α) (y z : ℝ) : 0 ≤ ℓ y z :=
  ((isBoundedHolderLoss_iff.mp hℓ).2.1 y z).1
/-- Upper bound $c$ on a bounded Hölder loss. -/
theorem IsBoundedHolderLoss.le_bound {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ}
    (hℓ : IsBoundedHolderLoss ℓ c A α) (y z : ℝ) : ℓ y z ≤ c :=
  ((isBoundedHolderLoss_iff.mp hℓ).2.1 y z).2
/-- Second-argument Hölder estimate for a bounded Hölder loss. -/
theorem IsBoundedHolderLoss.abs_sub_le {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ}
    (hℓ : IsBoundedHolderLoss ℓ c A α) (y z₁ z₂ : ℝ) : |ℓ y z₁ - ℓ y z₂| ≤ A * |z₁ - z₂| ^ α :=
  (isBoundedHolderLoss_iff.mp hℓ).2.2 y z₁ z₂

/-! ### Frequency Pairing, Symmetric Spectra, and Half-Spectra -/

/-- Standard Euclidean pairing $\omega \cdot x = \sum_{i=1}^d \omega_i x_i$ on `Fin d → ℝ`. -/
def freqDot {d : ℕ} (ω x : Fin d → ℝ) : ℝ := ∑ i : Fin d, ω i * x i
/-- Definitional expansion of `freqDot`. -/
theorem freqDot_def {d : ℕ} (ω x : Fin d → ℝ) : freqDot ω x = ∑ i : Fin d, ω i * x i := by rfl
/-- Pairing with the zero frequency vector vanishes. -/
@[simp] theorem freqDot_zero_left {d : ℕ} (x : Fin d → ℝ) :
    freqDot (0 : Fin d → ℝ) x = 0 := by simp [freqDot_def]
/-- Pairing at the zero input vector vanishes. -/
@[simp] theorem freqDot_zero_right {d : ℕ} (ω : Fin d → ℝ) :
    freqDot ω (0 : Fin d → ℝ) = 0 := by simp [freqDot_def]
/-- Negating the left argument negates `freqDot`. -/
@[simp] theorem freqDot_neg_left {d : ℕ} (ω x : Fin d → ℝ) :
    freqDot (-ω) x = -freqDot ω x := by simp [freqDot_def, Finset.sum_neg_distrib]
/-- Negating the right argument negates `freqDot`. -/
@[simp] theorem freqDot_neg_right {d : ℕ} (ω x : Fin d → ℝ) :
    freqDot ω (-x) = -freqDot ω x := by simp [freqDot_def, Finset.sum_neg_distrib]
/-- Left additivity of `freqDot`. -/
@[simp] theorem freqDot_add_left {d : ℕ} (ω₁ ω₂ x : Fin d → ℝ) :
    freqDot (ω₁ + ω₂) x = freqDot ω₁ x + freqDot ω₂ x := by
  simp [freqDot_def, add_mul, Finset.sum_add_distrib]
/-- Right additivity of `freqDot`. -/
@[simp] theorem freqDot_add_right {d : ℕ} (ω x₁ x₂ : Fin d → ℝ) :
    freqDot ω (x₁ + x₂) = freqDot ω x₁ + freqDot ω x₂ := by
  simp [freqDot_def, mul_add, Finset.sum_add_distrib]
/-- Left scalar multiplication homogeneity of `freqDot`. -/
@[simp] theorem freqDot_smul_left {d : ℕ} (c : ℝ) (ω x : Fin d → ℝ) :
    freqDot (c • ω) x = c * freqDot ω x := by simp [freqDot_def, mul_assoc, Finset.mul_sum]
/-- Pairing a single-coordinate vector $\delta e^{(i)}$ with $x$ extracts $\delta x_i$. -/
@[simp] theorem freqDot_single_left {d : ℕ} (i : Fin d) (δ : ℝ) (x : Fin d → ℝ) :
    freqDot (Pi.single i δ) x = δ * x i := by simp [freqDot_def, Pi.single_apply]
/-- Symmetry of `freqDot`. -/
theorem freqDot_comm {d : ℕ} (ω x : Fin d → ℝ) :
    freqDot ω x = freqDot x ω := by simp [freqDot_def, mul_comm]
/-- Triangle inequality bound $|\omega \cdot x| \le \sum_i |\omega_i| |x_i|$. -/
theorem abs_freqDot_le {d : ℕ} (ω x : Fin d → ℝ) : |freqDot ω x| ≤ ∑ i : Fin d, |ω i| * |x i| := by
  rw [freqDot_def]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])

/-- A finite frequency spectrum $\Omega \subseteq \mathbb{R}^d$ is symmetric if it contains $0$
and is closed under negation $\omega \mapsto -\omega$. -/
def IsSymmetricSpectrum {d : ℕ} (Ω : Finset (Fin d → ℝ)) : Prop :=
  (0 : Fin d → ℝ) ∈ Ω ∧ ∀ ω ∈ Ω, -ω ∈ Ω
/-- Definitional expansion of `IsSymmetricSpectrum`. -/
theorem isSymmetricSpectrum_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) :
    IsSymmetricSpectrum Ω = ((0 : Fin d → ℝ) ∈ Ω ∧ ∀ ω ∈ Ω, -ω ∈ Ω) := by rfl
/-- Characterization of `IsSymmetricSpectrum`. -/
@[simp] theorem isSymmetricSpectrum_iff {d : ℕ} {Ω : Finset (Fin d → ℝ)} :
    IsSymmetricSpectrum Ω ↔ (0 : Fin d → ℝ) ∈ Ω ∧ ∀ ω ∈ Ω, -ω ∈ Ω := by rfl
/-- Every symmetric spectrum contains the zero frequency vector. -/
theorem IsSymmetricSpectrum.zero_mem {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hΩ : IsSymmetricSpectrum Ω) : (0 : Fin d → ℝ) ∈ Ω := (isSymmetricSpectrum_iff.mp hΩ).1
/-- Every symmetric spectrum is closed under negation. -/
theorem IsSymmetricSpectrum.neg_mem {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hΩ : IsSymmetricSpectrum Ω) {ω : Fin d → ℝ} (hω : ω ∈ Ω) : -ω ∈ Ω :=
  (isSymmetricSpectrum_iff.mp hΩ).2 ω hω
/-- Every symmetric spectrum is nonempty. -/
theorem IsSymmetricSpectrum.nonempty {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hΩ : IsSymmetricSpectrum Ω) : Ω.Nonempty := ⟨0, hΩ.zero_mem⟩
/-- Every symmetric spectrum has positive cardinality $|\Omega| \ge 1$. -/
theorem IsSymmetricSpectrum.card_pos {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hΩ : IsSymmetricSpectrum Ω) : 0 < Ω.card := Finset.card_pos.mpr hΩ.nonempty
/-- The trivial singleton spectrum $\{0\}$ is symmetric. -/
theorem IsSymmetricSpectrum.zero_finset (d : ℕ) :
    IsSymmetricSpectrum (0 : Finset (Fin d → ℝ)) := by
  rw [isSymmetricSpectrum_iff]; refine ⟨Finset.mem_zero.mpr rfl, fun ω hω ↦ ?_⟩
  rw [Finset.mem_zero.mp hω, neg_zero]; exact Finset.mem_zero.mpr rfl
/-- Minkowski sumsets preserve `IsSymmetricSpectrum`. -/
theorem IsSymmetricSpectrum.add {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Ω₁ Ω₂ : Finset (Fin d → ℝ)} (h₁ : IsSymmetricSpectrum Ω₁) (h₂ : IsSymmetricSpectrum Ω₂) :
    IsSymmetricSpectrum (Ω₁ + Ω₂) := by
  rw [isSymmetricSpectrum_iff]
  refine ⟨by simpa using Finset.add_mem_add h₁.zero_mem h₂.zero_mem, fun ω hω ↦ ?_⟩
  obtain ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩ := Finset.mem_add.mp hω
  rw [neg_add]; exact Finset.add_mem_add (h₁.neg_mem hω₁) (h₂.neg_mem hω₂)

/-- Predicate stating that $\Omega_+ \subseteq \Omega$ is a positive half-spectrum partitioning
$\Omega \setminus \{0\} = \Omega_+ \sqcup (-\Omega_+)$ with $0 \in \Omega$. -/
def IsHalfSpectrum {d : ℕ} (Ω Ωpos : Finset (Fin d → ℝ)) : Prop :=
  (0 : Fin d → ℝ) ∈ Ω ∧ (0 : Fin d → ℝ) ∉ Ωpos ∧ Ωpos ⊆ Ω ∧
    (∀ ω ∈ Ωpos, -ω ∉ Ωpos) ∧ ∀ ω : Fin d → ℝ, ω ≠ 0 → (ω ∈ Ω ↔ ω ∈ Ωpos ∨ -ω ∈ Ωpos)
/-- Definitional expansion of `IsHalfSpectrum`. -/
theorem isHalfSpectrum_def {d : ℕ} (Ω Ωpos : Finset (Fin d → ℝ)) :
    IsHalfSpectrum Ω Ωpos =
      ((0 : Fin d → ℝ) ∈ Ω ∧ (0 : Fin d → ℝ) ∉ Ωpos ∧ Ωpos ⊆ Ω ∧
        (∀ ω ∈ Ωpos, -ω ∉ Ωpos) ∧
        ∀ ω : Fin d → ℝ, ω ≠ 0 → (ω ∈ Ω ↔ ω ∈ Ωpos ∨ -ω ∈ Ωpos)) := by rfl
/-- Characterization of `IsHalfSpectrum`. -/
@[simp] theorem isHalfSpectrum_iff {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)} :
    IsHalfSpectrum Ω Ωpos ↔
      (0 : Fin d → ℝ) ∈ Ω ∧ (0 : Fin d → ℝ) ∉ Ωpos ∧ Ωpos ⊆ Ω ∧
        (∀ ω ∈ Ωpos, -ω ∉ Ωpos) ∧
        ∀ ω : Fin d → ℝ, ω ≠ 0 → (ω ∈ Ω ↔ ω ∈ Ωpos ∨ -ω ∈ Ωpos) := by rfl
/-- Disjointness $\Omega_+ \cap (-\Omega_+) = \emptyset$ for a half-spectrum. -/
theorem IsHalfSpectrum.disjoint_image_neg {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Ω Ωpos : Finset (Fin d → ℝ)} (h : IsHalfSpectrum Ω Ωpos) :
    Disjoint Ωpos (Ωpos.image (-·)) := by
  obtain ⟨_, _, _, hanti, _⟩ := isHalfSpectrum_iff.mp h
  rw [Finset.disjoint_right]
  intro ω hneg hpos
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hneg
  exact hanti ν hν hpos
/-- Partition identity $\Omega \setminus \{0\} = \Omega_+ \cup (-\Omega_+)$ for a half-spectrum. -/
theorem IsHalfSpectrum.erase_zero_eq {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Ω Ωpos : Finset (Fin d → ℝ)} (h : IsHalfSpectrum Ω Ωpos) :
    Ω.erase 0 = Ωpos ∪ Ωpos.image (-·) := by
  obtain ⟨_, h0not, _, _, hpart⟩ := isHalfSpectrum_iff.mp h
  ext ω
  rw [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
  by_cases hω0 : ω = 0
  · subst hω0
    constructor
    · rintro ⟨hne, _⟩; exact False.elim (hne rfl)
    · rintro (hpos | ⟨ν, hν, hEq⟩)
      · exact False.elim (h0not hpos)
      · exact False.elim (h0not (neg_eq_zero.mp hEq ▸ hν))
  · constructor
    · rintro ⟨_, hω⟩
      rcases (hpart ω hω0).mp hω with hpos | hneg
      · exact Or.inl hpos
      · exact Or.inr ⟨-ω, hneg, neg_neg ω⟩
    · rintro (hpos | ⟨ν, hν, rfl⟩)
      · exact ⟨hω0, (hpart ω hω0).mpr (Or.inl hpos)⟩
      · exact ⟨hω0, (hpart (-ν) hω0).mpr (Or.inr (by simpa using hν))⟩
/-- Any spectrum admitting a half-spectrum is symmetric. -/
theorem IsHalfSpectrum.isSymmetricSpectrum {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (h : IsHalfSpectrum Ω Ωpos) : IsSymmetricSpectrum Ω := by
  obtain ⟨h0, _, _, _, hpart⟩ := isHalfSpectrum_iff.mp h
  rw [isSymmetricSpectrum_iff]
  refine ⟨h0, fun ω hω ↦ ?_⟩
  by_cases hω0 : ω = 0
  · simpa [hω0] using h0
  · rw [hpart (-ω) (neg_ne_zero.mpr hω0), neg_neg]
    exact ((hpart ω hω0).mp hω).symm
/-- Cardinality relation $|\Omega| = 2 |\Omega_+| + 1$ for any half-spectrum. -/
theorem IsHalfSpectrum.card_eq {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (h : IsHalfSpectrum Ω Ωpos) : Ω.card = 2 * Ωpos.card + 1 := by
  classical
  obtain ⟨h0, _, _, _, _⟩ := isHalfSpectrum_iff.mp h
  have hc : (Ω.erase 0).card + 1 = Ω.card := Finset.card_erase_add_one h0
  rw [← hc, h.erase_zero_eq, Finset.card_union_of_disjoint h.disjoint_image_neg,
    Finset.card_image_of_injective _ neg_injective, two_mul]

/-- Canonical lexicographically positive half-spectrum $\{\omega \in \Omega \mid \text{first
nonzero entry of } \omega \text{ is positive}\}$. -/
noncomputable def lexPosFreqs {d : ℕ} (Ω : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  have := Classical.propDecidable
  {ω ∈ Ω | ∃ i : Fin d, 0 < ω i ∧ ∀ j : Fin d, j < i → ω j = 0}
/-- Definitional expansion of `lexPosFreqs`. -/
theorem lexPosFreqs_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) :
    lexPosFreqs Ω =
      (have := Classical.propDecidable
      {ω ∈ Ω | ∃ i : Fin d, 0 < ω i ∧ ∀ j : Fin d, j < i → ω j = 0}) := by rfl
/-- Membership characterization for `lexPosFreqs`. -/
@[simp] theorem mem_lexPosFreqs_iff {d : ℕ} {Ω : Finset (Fin d → ℝ)} {ω : Fin d → ℝ} :
    ω ∈ lexPosFreqs Ω ↔ ω ∈ Ω ∧ ∃ i : Fin d, 0 < ω i ∧ ∀ j : Fin d, j < i → ω j = 0 := by
  rw [lexPosFreqs_def]
  dsimp only
  exact @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _
/-- For every symmetric spectrum $\Omega$, `lexPosFreqs Ω` forms a valid half-spectrum. -/
theorem IsSymmetricSpectrum.isHalfSpectrum_lexPosFreqs {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hΩ : IsSymmetricSpectrum Ω) : IsHalfSpectrum Ω (lexPosFreqs Ω) := by
  classical
  rw [isHalfSpectrum_iff]
  refine ⟨hΩ.zero_mem, ?_, fun ω hω ↦ (mem_lexPosFreqs_iff.mp hω).1, ?_, ?_⟩
  · intro h0
    obtain ⟨_, i, hi, _⟩ := mem_lexPosFreqs_iff.mp h0
    exact lt_irrefl (0 : ℝ) hi
  · intro ω hω hneg
    obtain ⟨_, i₁, hi₁, hj₁⟩ := mem_lexPosFreqs_iff.mp hω
    obtain ⟨_, i₂, hi₂, hj₂⟩ := mem_lexPosFreqs_iff.mp hneg
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := hj₂ i₁ hlt; linarith [Pi.neg_apply ω i₁]
    · linarith [Pi.neg_apply ω i₁]
    · have := hj₁ i₂ hgt; linarith [Pi.neg_apply ω i₂]
  · intro ω hne
    constructor
    · intro hω
      have hne_coord : ∃ i : Fin d, ω i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let S : Finset (Fin d) := Finset.univ.filter (fun i ↦ ω i ≠ 0)
      have hSne : S.Nonempty :=
        let ⟨i, hi⟩ := hne_coord
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ : Fin d := S.min' hSne
      have hi₀_ne : ω i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hi₀_min : ∀ j : Fin d, j < i₀ → ω j = 0 := fun j hj ↦ by
        by_contra hj_ne
        exact not_le_of_gt hj
          (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
      · refine Or.inr (mem_lexPosFreqs_iff.mpr ⟨hΩ.neg_mem hω, i₀, by simp [hneg], ?_⟩)
        intro j hj; simp [hi₀_min j hj]
      · exact Or.inl (mem_lexPosFreqs_iff.mpr ⟨hω, i₀, hpos, hi₀_min⟩)
    · rintro (hpos | hneg)
      · exact (mem_lexPosFreqs_iff.mp hpos).1
      · simpa using hΩ.neg_mem (mem_lexPosFreqs_iff.mp hneg).1

/-- Coordinatewise maximum frequency $K_i = \max_{\omega \in \Omega_+} |\omega_i|$ ($0$ if
$\Omega_+$ is empty). -/
noncomputable def coordMaxFreq {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (i : Fin d) : ℝ :=
  if h : Ωpos.Nonempty then Ωpos.sup' h (fun ω ↦ |ω i|) else 0
/-- Definitional expansion of `coordMaxFreq`. -/
theorem coordMaxFreq_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (i : Fin d) :
    coordMaxFreq Ωpos i = if h : Ωpos.Nonempty then Ωpos.sup' h (fun ω ↦ |ω i|) else 0 := by rfl
/-- On an empty half-spectrum, `coordMaxFreq` equals `0`. -/
@[simp] theorem coordMaxFreq_empty {d : ℕ} (i : Fin d) :
    coordMaxFreq (∅ : Finset (Fin d → ℝ)) i = 0 := by simp [coordMaxFreq_def]
/-- On a nonempty half-spectrum, `coordMaxFreq` equals `Finset.sup'`. -/
theorem coordMaxFreq_of_nonempty {d : ℕ} {Ωpos : Finset (Fin d → ℝ)}
    (h : Ωpos.Nonempty) (i : Fin d) :
    coordMaxFreq Ωpos i = Ωpos.sup' h (fun ω ↦ |ω i|) := by simp [coordMaxFreq_def, h]
/-- Nonnegativity $0 \le K_i$ of `coordMaxFreq`. -/
theorem coordMaxFreq_nonneg {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (i : Fin d) :
    0 ≤ coordMaxFreq Ωpos i := by
  rw [coordMaxFreq_def]
  split_ifs with h
  · obtain ⟨ω, hω⟩ := h
    exact (abs_nonneg (ω i)).trans (Finset.le_sup' (fun ν : Fin d → ℝ ↦ |ν i|) hω)
  · exact le_rfl
/-- Every frequency $\omega \in \Omega_+$ satisfies $|\omega_i| \le K_i$. -/
theorem abs_le_coordMaxFreq {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {ω : Fin d → ℝ}
    (hω : ω ∈ Ωpos) (i : Fin d) : |ω i| ≤ coordMaxFreq Ωpos i := by
  rw [coordMaxFreq_of_nonempty ⟨ω, hω⟩]
  exact Finset.le_sup' (fun ν : Fin d → ℝ ↦ |ν i|) hω

/-- Total coordinate frequency bound $K = \sum_{i=1}^d K_i$. -/
noncomputable def freqL1Bound {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin d, coordMaxFreq Ωpos i
/-- Definitional expansion of `freqL1Bound`. -/
theorem freqL1Bound_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) :
    freqL1Bound Ωpos = ∑ i : Fin d, coordMaxFreq Ωpos i := by rfl
/-- On an empty half-spectrum, `freqL1Bound` equals `0`. -/
@[simp] theorem freqL1Bound_empty {d : ℕ} :
    freqL1Bound (∅ : Finset (Fin d → ℝ)) = 0 := by simp [freqL1Bound_def]
/-- Nonnegativity $0 \le K$ of `freqL1Bound`. -/
theorem freqL1Bound_nonneg {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) : 0 ≤ freqL1Bound Ωpos := by
  rw [freqL1Bound_def]
  exact Finset.sum_nonneg fun i _ ↦ coordMaxFreq_nonneg Ωpos i
/-- Every frequency $\omega \in \Omega_+$ has $\ell^1$-norm $\sum_i |\omega_i| \le K$. -/
theorem sum_abs_le_freqL1Bound {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {ω : Fin d → ℝ}
    (hω : ω ∈ Ωpos) : ∑ i : Fin d, |ω i| ≤ freqL1Bound Ωpos := by
  rw [freqL1Bound_def]
  exact Finset.sum_le_sum fun i _ ↦ abs_le_coordMaxFreq hω i

/-! ### Generalized Trigonometric Polynomials (GTPs), Norms, and Function Classes -/

/-- Complex generalized trigonometric polynomial $\sum_{\omega \in \Omega} c_\omega e^{-i \omega
\cdot x}$. -/
noncomputable def complexGtp {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ ω ∈ Ω, c ω * Complex.exp (-Complex.I * (freqDot ω x : ℂ))
/-- Unapplied definitional expansion of `complexGtp`. -/
theorem complexGtp_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ) :
    complexGtp Ω c =
      fun x ↦ ∑ ω ∈ Ω, c ω * Complex.exp (-Complex.I * (freqDot ω x : ℂ)) := by rfl
/-- Pointwise evaluation of `complexGtp`. -/
@[simp] theorem complexGtp_apply {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    complexGtp Ω c x = ∑ ω ∈ Ω, c ω * Complex.exp (-Complex.I * (freqDot ω x : ℂ)) := by rfl

/-- Real part of `complexGtp`, coinciding with `complexGtp` whenever coefficients are conjugate
symmetric on a symmetric spectrum. -/
noncomputable def complexGtpReal {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℝ :=
  (complexGtp Ω c x).re
/-- Unapplied definitional expansion of `complexGtpReal`. -/
theorem complexGtpReal_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ) :
    complexGtpReal Ω c = fun x ↦ (complexGtp Ω c x).re := by rfl
/-- Pointwise evaluation of `complexGtpReal`. -/
@[simp] theorem complexGtpReal_apply {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    complexGtpReal Ω c x =
      (∑ ω ∈ Ω, c ω * Complex.exp (-Complex.I * (freqDot ω x : ℂ))).re := by rfl

/-- Conjugate-symmetry condition $c_{-\omega} = \overline{c_\omega}$ ensuring real-valuedness of a
complex GTP. -/
def IsConjSymmetricCoeff {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ ω ∈ Ω, c (-ω) = starRingEnd ℂ (c ω)
/-- Definitional expansion of `IsConjSymmetricCoeff`. -/
theorem isConjSymmetricCoeff_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℂ) :
    IsConjSymmetricCoeff Ω c = ∀ ω ∈ Ω, c (-ω) = starRingEnd ℂ (c ω) := by rfl
/-- Characterization of `IsConjSymmetricCoeff`. -/
@[simp] theorem isConjSymmetricCoeff_iff {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    {c : (Fin d → ℝ) → ℂ} :
    IsConjSymmetricCoeff Ω c ↔ ∀ ω ∈ Ω, c (-ω) = starRingEnd ℂ (c ω) := by rfl

/-- Under `IsSymmetricSpectrum Ω` and `IsConjSymmetricCoeff Ω c`, `complexGtp Ω c x` has zero
imaginary part. -/
theorem complexGtp_im_eq_zero {d : ℕ} {Ω : Finset (Fin d → ℝ)} {c : (Fin d → ℝ) → ℂ}
    (hΩ : IsSymmetricSpectrum Ω) (hc : IsConjSymmetricCoeff Ω c) (x : Fin d → ℝ) :
    (complexGtp Ω c x).im = 0 := by
  have hc' := isConjSymmetricCoeff_iff.mp hc
  refine Complex.conj_eq_iff_im.mp ?_
  rw [complexGtp_apply, map_sum]
  symm
  refine Finset.sum_nbij (-·) (fun ω hω ↦ hΩ.neg_mem hω) neg_injective.injOn
    (fun ω hω ↦ ⟨-ω, hΩ.neg_mem hω, neg_neg ω⟩) fun ω hω ↦ ?_
  rw [map_mul, hc' ω hω, Complex.conj_conj, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_ofReal]

/-- Under `IsSymmetricSpectrum Ω` and `IsConjSymmetricCoeff Ω c`, `(complexGtpReal Ω c x : ℂ)`
equals `complexGtp Ω c x`. -/
theorem ofReal_complexGtpReal {d : ℕ} {Ω : Finset (Fin d → ℝ)} {c : (Fin d → ℝ) → ℂ}
    (hΩ : IsSymmetricSpectrum Ω) (hc : IsConjSymmetricCoeff Ω c) (x : Fin d → ℝ) :
    (complexGtpReal Ω c x : ℂ) = complexGtp Ω c x := by
  apply Complex.ext
  · rw [Complex.ofReal_re, complexGtpReal_apply, complexGtp_apply]
  · rw [Complex.ofReal_im, complexGtp_im_eq_zero hΩ hc x]

/-- Real cosine-sine generalized trigonometric polynomial
$\frac{a_0}{2} + \sum_{\omega \in \Omega_+} (a_\omega \cos(\omega \cdot x) + b_\omega \sin(\omega
\cdot x))$. -/
noncomputable def realGtp {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  a₀ / 2 + ∑ ω ∈ Ωpos, (a ω * Real.cos (freqDot ω x) + b ω * Real.sin (freqDot ω x))
/-- Unapplied definitional expansion of `realGtp`. -/
theorem realGtp_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) :
    realGtp Ωpos a₀ a b = fun x ↦
      a₀ / 2 + ∑ ω ∈ Ωpos, (a ω * Real.cos (freqDot ω x) + b ω * Real.sin (freqDot ω x)) := by rfl
/-- Pointwise evaluation of `realGtp`. -/
@[simp] theorem realGtp_apply {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    realGtp Ωpos a₀ a b x =
      a₀ / 2 + ∑ ω ∈ Ωpos, (a ω * Real.cos (freqDot ω x) + b ω * Real.sin (freqDot ω x)) := by rfl

/-- Rewriting a conjugate-symmetric complex GTP over a half-spectrum as a real cosine-sine GTP with
$a_0 = 2 \mathrm{Re}(c_0)$, $a_\omega = 2 \mathrm{Re}(c_\omega)$, and
$b_\omega = 2 \mathrm{Im}(c_\omega)$. -/
theorem complexGtpReal_eq_realGtp {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {c : (Fin d → ℝ) → ℂ} (hc : IsConjSymmetricCoeff Ω c)
    (x : Fin d → ℝ) :
    complexGtpReal Ω c x =
      realGtp Ωpos (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im) x := by
  classical
  have hc' := isConjSymmetricCoeff_iff.mp hc
  obtain ⟨h0, _, hsub, _, _⟩ := isHalfSpectrum_iff.mp hHalf
  rw [complexGtpReal_apply, ← Finset.add_sum_erase _ _ h0, hHalf.erase_zero_eq,
    Finset.sum_union hHalf.disjoint_image_neg, Finset.sum_image neg_injective.injOn,
    ← Finset.sum_add_distrib, Complex.add_re, Complex.re_sum, realGtp_apply]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [hc' ω (hsub hω)]
    have hexp : Complex.exp (-Complex.I * (freqDot ω x : ℂ)) =
        (Real.cos (freqDot ω x) : ℂ) - Complex.I * (Real.sin (freqDot ω x) : ℂ) := by
      have := Complex.exp_mul_I (-(freqDot ω x : ℂ))
      rw [neg_mul, Complex.cos_neg, Complex.sin_neg] at this
      simpa [mul_comm, Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg] using this
    have hexp_neg : Complex.exp (-Complex.I * (freqDot (-ω) x : ℂ)) =
        (Real.cos (freqDot ω x) : ℂ) + Complex.I * (Real.sin (freqDot ω x) : ℂ) := by
      have := Complex.exp_mul_I (freqDot ω x : ℂ)
      simpa [freqDot_neg_left, mul_comm, Complex.ofReal_cos, Complex.ofReal_sin] using this
    rw [hexp, hexp_neg]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.add_im, Complex.mul_im]
    ring

/-- Every real cosine-sine GTP over a half-spectrum $\Omega_+$ arises from a conjugate-symmetric
complex coefficient vector on $\Omega$. -/
theorem exists_conjSymmetricCoeff_eq_realGtp {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) :
    ∃ c : (Fin d → ℝ) → ℂ, IsConjSymmetricCoeff Ω c ∧
      (2 * (c 0).re = a₀) ∧ (∀ ω ∈ Ωpos, 2 * (c ω).re = a ω ∧ 2 * (c ω).im = b ω) ∧
      ∀ x : Fin d → ℝ, complexGtpReal Ω c x = realGtp Ωpos a₀ a b x := by
  classical
  obtain ⟨_, h0not, _, hanti, hpart⟩ := isHalfSpectrum_iff.mp hHalf
  let c : (Fin d → ℝ) → ℂ := fun ω ↦
    if ω = 0 then (a₀ / 2 : ℂ)
    else if ω ∈ Ωpos then ((a ω : ℂ) + Complex.I * (b ω : ℂ)) / 2
    else if -ω ∈ Ωpos then ((a (-ω) : ℂ) - Complex.I * (b (-ω) : ℂ)) / 2
    else 0
  have hc : IsConjSymmetricCoeff Ω c := isConjSymmetricCoeff_iff.mpr fun ω hω ↦ by
    by_cases hω0 : ω = 0
    · subst hω0; simp [c, map_ofNat]
    · have hneg0 : -ω ≠ 0 := neg_ne_zero.mpr hω0
      rcases (hpart ω hω0).mp hω with hpos | hneg
      · have hneg_not : -ω ∉ Ωpos := hanti ω hpos
        simp [c, hω0, hneg0, hpos, hneg_not, Complex.conj_ofReal, map_ofNat]
        ring
      · have hpos_not : ω ∉ Ωpos := fun hw ↦ hanti ω hw hneg
        simp [c, hω0, hneg0, hpos_not, hneg, Complex.conj_ofReal, map_ofNat]
  have hc0 : 2 * (c 0).re = a₀ := by simp [c]; ring
  have hcpos : ∀ ω ∈ Ωpos, 2 * (c ω).re = a ω ∧ 2 * (c ω).im = b ω := fun ω hω ↦ by
    have hω0 : ω ≠ 0 := fun hEq ↦ h0not (hEq ▸ hω)
    simp [c, hω0, hω]; constructor <;> ring
  refine ⟨c, hc, hc0, hcpos, fun x ↦ ?_⟩
  rw [complexGtpReal_eq_realGtp hHalf hc x, hc0, realGtp_apply, realGtp_apply]
  exact congrArg (a₀ / 2 + ·) (Finset.sum_congr rfl fun ω hω ↦ by
    rw [(hcpos ω hω).1, (hcpos ω hω).2])

/-- Euclidean $\ell^2$-norm $\sqrt{a_0^2 + \sum_{\omega \in \Omega_+} (a_\omega^2 + b_\omega^2)}$
of the real Fourier coefficient vector. -/
noncomputable def gtpCoeffL2Norm {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) : ℝ :=
  √(a₀ ^ 2 + ∑ ω ∈ Ωpos, (a ω ^ 2 + b ω ^ 2))
/-- Unapplied definitional expansion of `gtpCoeffL2Norm`. -/
theorem gtpCoeffL2Norm_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) :
    gtpCoeffL2Norm Ωpos = fun a₀ a b ↦ √(a₀ ^ 2 + ∑ ω ∈ Ωpos, (a ω ^ 2 + b ω ^ 2)) := by rfl
/-- Evaluation of `gtpCoeffL2Norm`. -/
@[simp] theorem gtpCoeffL2Norm_apply {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) :
    gtpCoeffL2Norm Ωpos a₀ a b = √(a₀ ^ 2 + ∑ ω ∈ Ωpos, (a ω ^ 2 + b ω ^ 2)) := by rfl
/-- Nonnegativity of `gtpCoeffL2Norm`. -/
theorem gtpCoeffL2Norm_nonneg {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) : 0 ≤ gtpCoeffL2Norm Ωpos a₀ a b := by
  rw [gtpCoeffL2Norm_apply]; exact Real.sqrt_nonneg _

/-- $\ell^1$-norm $|a_0| + \sum_{\omega \in \Omega_+} (|a_\omega| + |b_\omega|)$ of the real
Fourier coefficient vector. -/
def gtpCoeffL1Norm {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) : ℝ :=
  |a₀| + ∑ ω ∈ Ωpos, (|a ω| + |b ω|)
/-- Unapplied definitional expansion of `gtpCoeffL1Norm`. -/
theorem gtpCoeffL1Norm_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) :
    gtpCoeffL1Norm Ωpos = fun a₀ a b ↦ |a₀| + ∑ ω ∈ Ωpos, (|a ω| + |b ω|) := by rfl
/-- Evaluation of `gtpCoeffL1Norm`. -/
@[simp] theorem gtpCoeffL1Norm_apply {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) :
    gtpCoeffL1Norm Ωpos a₀ a b = |a₀| + ∑ ω ∈ Ωpos, (|a ω| + |b ω|) := by rfl
/-- Nonnegativity of `gtpCoeffL1Norm`. -/
theorem gtpCoeffL1Norm_nonneg {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) : 0 ≤ gtpCoeffL1Norm Ωpos a₀ a b := by
  rw [gtpCoeffL1Norm_apply]
  exact add_nonneg (abs_nonneg a₀)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- General $\ell^p$-norm ($p \in [0, \infty]$) of the real Fourier coefficient vector
$(a_0, (a_\omega)_{\omega \in \Omega_+}, (b_\omega)_{\omega \in \Omega_+})$. -/
noncomputable def gtpCoeffLpNorm {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) (p : ℝ≥0∞) : ℝ :=
  if p = 0 then 0
  else if p = ⊤ then
    if h : Ωpos.Nonempty then max |a₀| (Ωpos.sup' h (fun ω ↦ max |a ω| |b ω|)) else |a₀|
  else
    (|a₀| ^ p.toReal + ∑ ω ∈ Ωpos, (|a ω| ^ p.toReal + |b ω| ^ p.toReal)) ^ (1 / p.toReal)
/-- Definitional expansion of `gtpCoeffLpNorm`. -/
theorem gtpCoeffLpNorm_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) (p : ℝ≥0∞) :
    gtpCoeffLpNorm Ωpos a₀ a b p =
      if p = 0 then 0
      else if p = ⊤ then
        if h : Ωpos.Nonempty then max |a₀| (Ωpos.sup' h (fun ω ↦ max |a ω| |b ω|)) else |a₀|
      else
        (|a₀| ^ p.toReal + ∑ ω ∈ Ωpos, (|a ω| ^ p.toReal + |b ω| ^ p.toReal)) ^
          (1 / p.toReal) := by rfl
/-- At $p = 0$, `gtpCoeffLpNorm` equals `0`. -/
@[simp] theorem gtpCoeffLpNorm_zero {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) : gtpCoeffLpNorm Ωpos a₀ a b 0 = 0 := by simp [gtpCoeffLpNorm_def]
/-- At $p = 1$, `gtpCoeffLpNorm` agrees with `gtpCoeffL1Norm`. -/
@[simp] theorem gtpCoeffLpNorm_one {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) :
    gtpCoeffLpNorm Ωpos a₀ a b 1 = gtpCoeffL1Norm Ωpos a₀ a b := by
  simp [gtpCoeffLpNorm_def]
/-- At $p = 2$, `gtpCoeffLpNorm` agrees with `gtpCoeffL2Norm`. -/
@[simp] theorem gtpCoeffLpNorm_two {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) :
    gtpCoeffLpNorm Ωpos a₀ a b 2 = gtpCoeffL2Norm Ωpos a₀ a b := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  simp only [gtpCoeffLpNorm_def, h2, h2t, ↓reduceIte, gtpCoeffL2Norm_apply, Real.sqrt_eq_rpow]
  norm_num [sq_abs]
/-- At $p = \infty$, `gtpCoeffLpNorm` computes the maximum modulus of the coefficients. -/
@[simp] theorem gtpCoeffLpNorm_top {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) :
    gtpCoeffLpNorm Ωpos a₀ a b ⊤ =
      if h : Ωpos.Nonempty then max |a₀| (Ωpos.sup' h (fun ω ↦ max |a ω| |b ω|)) else |a₀| := by
  simp [gtpCoeffLpNorm_def]
/-- Finite nonzero $p$-norm expansion of `gtpCoeffLpNorm`. -/
theorem gtpCoeffLpNorm_of_ne {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    gtpCoeffLpNorm Ωpos a₀ a b p =
      (|a₀| ^ p.toReal + ∑ ω ∈ Ωpos, (|a ω| ^ p.toReal + |b ω| ^ p.toReal)) ^ (1 / p.toReal) := by
  simp [gtpCoeffLpNorm_def, hp0, hpt]
/-- Nonnegativity of `gtpCoeffLpNorm` for all $p \in [0, \infty]$. -/
theorem gtpCoeffLpNorm_nonneg {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) (p : ℝ≥0∞) : 0 ≤ gtpCoeffLpNorm Ωpos a₀ a b p := by
  rw [gtpCoeffLpNorm_def]
  split_ifs
  · exact le_rfl
  · exact (abs_nonneg a₀).trans (le_max_left _ _)
  · exact abs_nonneg a₀
  · refine Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ?_) _
    exact Finset.sum_nonneg fun _ _ ↦
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Supremum norm $\sup_{x \in [0, 2\pi)^d} |f(x)|$ on the angle cube $[0, 2\pi)^d$. -/
noncomputable def cubeSupNorm {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' inputCube d)
/-- Unapplied definitional expansion of `cubeSupNorm`. -/
theorem cubeSupNorm_def {d : ℕ} :
    cubeSupNorm (d := d) = fun f ↦ sSup ((fun x ↦ |f x|) '' inputCube d) := by rfl
/-- Evaluation of `cubeSupNorm`. -/
@[simp] theorem cubeSupNorm_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    cubeSupNorm f = sSup ((fun x ↦ |f x|) '' inputCube d) := by rfl
/-- Nonnegativity of `cubeSupNorm` for every function $f : \mathbb{R}^d \to \mathbb{R}$. -/
theorem cubeSupNorm_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) : 0 ≤ cubeSupNorm f := by
  rw [cubeSupNorm_apply]
  by_cases hbdd : BddAbove ((fun x ↦ |f x|) '' inputCube d)
  · exact (abs_nonneg (f 0)).trans (le_csSup hbdd ⟨0, zero_mem_inputCube d, rfl⟩)
  · simp [Real.sSup_of_not_bddAbove hbdd]
/-- For a bounded function on $[0, 2\pi)^d$, `cubeSupNorm f ≤ B` is equivalent to the pointwise
bound $|f(x)| \le B$ on $[0, 2\pi)^d$. -/
theorem cubeSupNorm_le_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : BddAbove ((fun x ↦ |f x|) '' inputCube d)) {B : ℝ} :
    cubeSupNorm f ≤ B ↔ ∀ x ∈ inputCube d, |f x| ≤ B := by
  rw [cubeSupNorm_apply, csSup_le_iff hf ⟨|f 0|, 0, zero_mem_inputCube d, rfl⟩]
  exact ⟨fun h x hx ↦ h |f x| ⟨x, hx, rfl⟩, fun h y ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- Preimage of a function class $\mathcal{F} \subseteq \mathbb{R}^{[0, 2\pi)^d}$ inside the
Banach space `InputDomain d →ᵇ ℝ` equipped with the supremum metric $\|\cdot\|_\infty$. -/
def toBoundedContinuousSet {d : ℕ} (ℱ : Set (InputDomain d → ℝ)) :
    Set (InputDomain d →ᵇ ℝ) :=
  {g : InputDomain d →ᵇ ℝ | (g : InputDomain d → ℝ) ∈ ℱ}
/-- Definitional expansion of `toBoundedContinuousSet`. -/
theorem toBoundedContinuousSet_def {d : ℕ} (ℱ : Set (InputDomain d → ℝ)) :
    toBoundedContinuousSet ℱ = {g : InputDomain d →ᵇ ℝ | (g : InputDomain d → ℝ) ∈ ℱ} := by rfl
/-- Membership characterization for `toBoundedContinuousSet`. -/
@[simp] theorem mem_toBoundedContinuousSet_iff {d : ℕ} {ℱ : Set (InputDomain d → ℝ)}
    {g : InputDomain d →ᵇ ℝ} :
    g ∈ toBoundedContinuousSet ℱ ↔ (g : InputDomain d → ℝ) ∈ ℱ := by rfl

/-- Real cosine-sine GTP packaged as a bounded continuous function on `InputDomain d`. -/
noncomputable def realGtpBoundedContinuous {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) : InputDomain d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : InputDomain d ↦ realGtp Ωpos a₀ a b x.1)
    (by
      have hdot : ∀ ω : Fin d → ℝ, Continuous (fun x : InputDomain d ↦ freqDot ω x.1) :=
        fun ω ↦ by
          have hEq : (fun x : InputDomain d ↦ freqDot ω x.1) =
              ∑ i : Fin d, fun x : InputDomain d ↦ ω i * x.1 i := by
            ext x; simp [freqDot_def]
          rw [hEq]
          exact Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuous_zero
            fun i _ ↦ continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
      have hEq : (fun x : InputDomain d ↦ realGtp Ωpos a₀ a b x.1) =
          (fun _ ↦ a₀ / 2) + ∑ ω ∈ Ωpos, fun x : InputDomain d ↦
            a ω * Real.cos (freqDot ω x.1) + b ω * Real.sin (freqDot ω x.1) := by
        ext x; simp [realGtp_apply]
      rw [hEq]
      exact continuous_const.add (Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        continuous_zero fun ω _ ↦
          (continuous_const.mul (Real.continuous_cos.comp (hdot ω))).add
            (continuous_const.mul (Real.continuous_sin.comp (hdot ω)))))
    (gtpCoeffL1Norm Ωpos a₀ a b)
    (fun x ↦ by
      rw [Real.norm_eq_abs, realGtp_apply, gtpCoeffL1Norm_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg a₀]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
/-- Underlying function of `realGtpBoundedContinuous`. -/
@[simp] theorem coe_realGtpBoundedContinuous {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) :
    (realGtpBoundedContinuous Ωpos a₀ a b : InputDomain d → ℝ) =
      fun x ↦ realGtp Ωpos a₀ a b x.1 := by
  exact BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _

/-- Supremum-bounded generalized trigonometric polynomial class $\mathcal{F}_\Omega^B$ on
$[0, 2\pi)^d$. -/
def supBoundedGtpClass {d : ℕ} (Ω : Finset (Fin d → ℝ)) (B : ℝ) :
    Set (InputDomain d → ℝ) :=
  {f | (∀ x : InputDomain d, |f x| ≤ B) ∧
    ∃ c : (Fin d → ℝ) → ℂ, IsConjSymmetricCoeff Ω c ∧
      ∀ x : InputDomain d, f x = complexGtpReal Ω c x.1}
/-- Definitional expansion of `supBoundedGtpClass`. -/
theorem supBoundedGtpClass_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) (B : ℝ) :
    supBoundedGtpClass Ω B =
      {f | (∀ x : InputDomain d, |f x| ≤ B) ∧
        ∃ c : (Fin d → ℝ) → ℂ, IsConjSymmetricCoeff Ω c ∧
          ∀ x : InputDomain d, f x = complexGtpReal Ω c x.1} := by rfl
/-- Membership characterization for `supBoundedGtpClass`. -/
@[simp] theorem mem_supBoundedGtpClass_iff {d : ℕ} {Ω : Finset (Fin d → ℝ)} {B : ℝ}
    {f : InputDomain d → ℝ} :
    f ∈ supBoundedGtpClass Ω B ↔
      (∀ x : InputDomain d, |f x| ≤ B) ∧
        ∃ c : (Fin d → ℝ) → ℂ, IsConjSymmetricCoeff Ω c ∧
          ∀ x : InputDomain d, f x = complexGtpReal Ω c x.1 := by rfl
/-- Real cosine-sine characterization of `supBoundedGtpClass` over any half-spectrum $\Omega_+$. -/
theorem mem_supBoundedGtpClass_iff_realGtp {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {B : ℝ} {f : InputDomain d → ℝ} :
    f ∈ supBoundedGtpClass Ω B ↔
      (∀ x : InputDomain d, |f x| ≤ B) ∧
        ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ),
          ∀ x : InputDomain d, f x = realGtp Ωpos a₀ a b x.1 := by
  rw [mem_supBoundedGtpClass_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, hf⟩
    exact ⟨2 * (c 0).re, fun ω ↦ 2 * (c ω).re, fun ω ↦ 2 * (c ω).im,
      fun x ↦ (hf x).trans (complexGtpReal_eq_realGtp hHalf hc x.1)⟩
  · rintro ⟨a₀, a, b, hf⟩
    obtain ⟨c, hc, _, _, hEq⟩ := exists_conjSymmetricCoeff_eq_realGtp hHalf a₀ a b
    exact ⟨c, hc, fun x ↦ (hf x).trans (hEq x.1).symm⟩

/-- Strengthened GTP class $\tilde{\mathcal{F}}_\Omega^B$ requiring both $\|f\|_\infty \le B$ and
$\max_{\omega \in \Omega} |c_\omega| \le B$. -/
def strengthenedGtpClass {d : ℕ} (Ω : Finset (Fin d → ℝ)) (B : ℝ) : Set (InputDomain d → ℝ) :=
  {f | (∀ x : InputDomain d, |f x| ≤ B) ∧ ∃ c : (Fin d → ℝ) → ℂ, IsConjSymmetricCoeff Ω c ∧
    (∀ ω ∈ Ω, ‖c ω‖ ≤ B) ∧ ∀ x : InputDomain d, f x = complexGtpReal Ω c x.1}
/-- Definitional expansion of `strengthenedGtpClass`. -/
theorem strengthenedGtpClass_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) (B : ℝ) :
    strengthenedGtpClass Ω B = {f | (∀ x : InputDomain d, |f x| ≤ B) ∧ ∃ c : (Fin d → ℝ) → ℂ,
      IsConjSymmetricCoeff Ω c ∧ (∀ ω ∈ Ω, ‖c ω‖ ≤ B) ∧
      ∀ x : InputDomain d, f x = complexGtpReal Ω c x.1} := by rfl
/-- Membership characterization for `strengthenedGtpClass`. -/
@[simp] theorem mem_strengthenedGtpClass_iff {d : ℕ} {Ω : Finset (Fin d → ℝ)} {B : ℝ}
    {f : InputDomain d → ℝ} :
    f ∈ strengthenedGtpClass Ω B ↔ (∀ x : InputDomain d, |f x| ≤ B) ∧ ∃ c : (Fin d → ℝ) → ℂ,
      IsConjSymmetricCoeff Ω c ∧ (∀ ω ∈ Ω, ‖c ω‖ ≤ B) ∧
      ∀ x : InputDomain d, f x = complexGtpReal Ω c x.1 := by rfl
/-- Inclusion $\tilde{\mathcal{F}}_\Omega^B \subseteq \mathcal{F}_\Omega^B$. -/
theorem strengthenedGtpClass_subset_supBoundedGtpClass {d : ℕ} (Ω : Finset (Fin d → ℝ))
    (B : ℝ) : strengthenedGtpClass Ω B ⊆ supBoundedGtpClass Ω B := by
  intro f hf; obtain ⟨hbdd, c, hc, _, hfEq⟩ := mem_strengthenedGtpClass_iff.mp hf
  exact mem_supBoundedGtpClass_iff.mpr ⟨hbdd, c, hc, hfEq⟩

/-- Coefficient $\ell^2$-bounded GTP class $\mathcal{H}_\Omega^{\tilde{B}}$. -/
def l2BoundedGtpClass {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) : Set (InputDomain d → ℝ) :=
  {f | ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ), gtpCoeffL2Norm Ωpos a₀ a b ≤ Btilde ∧
    ∀ x : InputDomain d, f x = realGtp Ωpos a₀ a b x.1}
/-- Definitional expansion of `l2BoundedGtpClass`. -/
theorem l2BoundedGtpClass_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) :
    l2BoundedGtpClass Ωpos Btilde = {f | ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ),
      gtpCoeffL2Norm Ωpos a₀ a b ≤ Btilde ∧
      ∀ x : InputDomain d, f x = realGtp Ωpos a₀ a b x.1} := by rfl
/-- Membership characterization for `l2BoundedGtpClass`. -/
@[simp] theorem mem_l2BoundedGtpClass_iff {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {Btilde : ℝ}
    {f : InputDomain d → ℝ} :
    f ∈ l2BoundedGtpClass Ωpos Btilde ↔ ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ),
      √(a₀ ^ 2 + ∑ ω ∈ Ωpos, (a ω ^ 2 + b ω ^ 2)) ≤ Btilde ∧ ∀ x : InputDomain d,
        f x = a₀ / 2 +
          ∑ ω ∈ Ωpos, (a ω * Real.cos (freqDot ω x.1) + b ω * Real.sin (freqDot ω x.1)) := by
  simp [l2BoundedGtpClass_def]

/-- Coefficient $\ell^p$-bounded GTP class $\mathcal{H}_\Omega^{\tilde{B}, p}$. -/
def lpBoundedGtpClass {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) (p : ℝ≥0∞) :
    Set (InputDomain d → ℝ) :=
  {f | ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ), gtpCoeffLpNorm Ωpos a₀ a b p ≤ Btilde ∧
    ∀ x : InputDomain d, f x = realGtp Ωpos a₀ a b x.1}
/-- Definitional expansion of `lpBoundedGtpClass`. -/
theorem lpBoundedGtpClass_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) (p : ℝ≥0∞) :
    lpBoundedGtpClass Ωpos Btilde p = {f | ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ),
      gtpCoeffLpNorm Ωpos a₀ a b p ≤ Btilde ∧
      ∀ x : InputDomain d, f x = realGtp Ωpos a₀ a b x.1} := by rfl
/-- Membership characterization for `lpBoundedGtpClass`. -/
@[simp] theorem mem_lpBoundedGtpClass_iff {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {Btilde : ℝ}
    {p : ℝ≥0∞} {f : InputDomain d → ℝ} :
    f ∈ lpBoundedGtpClass Ωpos Btilde p ↔ ∃ (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ),
      gtpCoeffLpNorm Ωpos a₀ a b p ≤ Btilde ∧ ∀ x : InputDomain d,
        f x = a₀ / 2 +
          ∑ ω ∈ Ωpos, (a ω * Real.cos (freqDot ω x.1) + b ω * Real.sin (freqDot ω x.1)) := by
  simp [lpBoundedGtpClass_def]
/-- At $p = 2$, `lpBoundedGtpClass` coincides with `l2BoundedGtpClass`. -/
@[simp] theorem lpBoundedGtpClass_two {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) :
    lpBoundedGtpClass Ωpos Btilde 2 = l2BoundedGtpClass Ωpos Btilde := by ext f; simp

/-- Single-hidden-layer sinusoidal neural network class $\mathcal{G}_\Omega^{\tilde{B}}$ containing
`l2BoundedGtpClass Ωpos Btilde`. -/
def sineNeuronClass {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) : Set (InputDomain d → ℝ) :=
  {f | ∃ (d₀ : ℝ) (dCoeff : (Fin d → ℝ) → ℝ) (α : (Fin d → ℝ) → Fin d → ℝ)
      (γ : (Fin d → ℝ) → ℝ), √(d₀ ^ 2 + ∑ ω ∈ Ωpos, dCoeff ω ^ 2) ≤ Btilde ∧
    (∀ ω ∈ Ωpos, ∀ i : Fin d, |α ω i| ≤ coordMaxFreq Ωpos i) ∧
    (∀ ω ∈ Ωpos, -Real.pi ≤ γ ω ∧ γ ω < Real.pi) ∧
    ∀ x : InputDomain d, f x = d₀ / 2 + ∑ ω ∈ Ωpos, dCoeff ω * Real.sin (freqDot (α ω) x.1 + γ ω)}
/-- Definitional expansion of `sineNeuronClass`. -/
theorem sineNeuronClass_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) :
    sineNeuronClass Ωpos Btilde =
      {f | ∃ (d₀ : ℝ) (dCoeff : (Fin d → ℝ) → ℝ) (α : (Fin d → ℝ) → Fin d → ℝ)
          (γ : (Fin d → ℝ) → ℝ), √(d₀ ^ 2 + ∑ ω ∈ Ωpos, dCoeff ω ^ 2) ≤ Btilde ∧
        (∀ ω ∈ Ωpos, ∀ i : Fin d, |α ω i| ≤ coordMaxFreq Ωpos i) ∧
        (∀ ω ∈ Ωpos, -Real.pi ≤ γ ω ∧ γ ω < Real.pi) ∧ ∀ x : InputDomain d,
          f x = d₀ / 2 + ∑ ω ∈ Ωpos, dCoeff ω * Real.sin (freqDot (α ω) x.1 + γ ω)} := by rfl
/-- Membership characterization for `sineNeuronClass`. -/
@[simp] theorem mem_sineNeuronClass_iff {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {Btilde : ℝ}
    {f : InputDomain d → ℝ} :
    f ∈ sineNeuronClass Ωpos Btilde ↔
      ∃ (d₀ : ℝ) (dCoeff : (Fin d → ℝ) → ℝ) (α : (Fin d → ℝ) → Fin d → ℝ)
          (γ : (Fin d → ℝ) → ℝ), √(d₀ ^ 2 + ∑ ω ∈ Ωpos, dCoeff ω ^ 2) ≤ Btilde ∧
        (∀ ω ∈ Ωpos, ∀ i : Fin d, |α ω i| ≤ coordMaxFreq Ωpos i) ∧
        (∀ ω ∈ Ωpos, -Real.pi ≤ γ ω ∧ γ ω < Real.pi) ∧ ∀ x : InputDomain d,
          f x = d₀ / 2 + ∑ ω ∈ Ωpos, dCoeff ω * Real.sin (freqDot (α ω) x.1 + γ ω) := by rfl

/-- Finite class $\mathcal{M}_\Omega$ of generalized trigonometric monomials $\{0\} \cup
\{\cos(\omega \cdot x) \mid \omega \in \Omega_+\} \cup \{\sin(\omega \cdot x) \mid \omega \in
\Omega_+\}$. -/
noncomputable def trigMonomialClass {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) :
    Set (InputDomain d → ℝ) :=
  {(0 : InputDomain d → ℝ)} ∪
    ((fun ω (x : InputDomain d) ↦ Real.cos (freqDot ω x.1)) '' (Ωpos : Set (Fin d → ℝ))) ∪
    ((fun ω (x : InputDomain d) ↦ Real.sin (freqDot ω x.1)) '' (Ωpos : Set (Fin d → ℝ)))
/-- Definitional expansion of `trigMonomialClass`. -/
theorem trigMonomialClass_def {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) :
    trigMonomialClass Ωpos = {(0 : InputDomain d → ℝ)} ∪
      ((fun ω (x : InputDomain d) ↦ Real.cos (freqDot ω x.1)) '' (Ωpos : Set (Fin d → ℝ))) ∪
      ((fun ω (x : InputDomain d) ↦ Real.sin (freqDot ω x.1)) '' (Ωpos : Set (Fin d → ℝ))) := by
  rfl
/-- Membership characterization for `trigMonomialClass`. -/
@[simp] theorem mem_trigMonomialClass_iff {d : ℕ} {Ωpos : Finset (Fin d → ℝ)}
    {h : InputDomain d → ℝ} :
    h ∈ trigMonomialClass Ωpos ↔
      (h = 0 ∨ ∃ ω ∈ Ωpos, (fun x : InputDomain d ↦ Real.cos (freqDot ω x.1)) = h) ∨
        ∃ ω ∈ Ωpos, (fun x : InputDomain d ↦ Real.sin (freqDot ω x.1)) = h := by
  simp [trigMonomialClass_def]
/-- The zero function belongs to `trigMonomialClass Ωpos`. -/
theorem zero_mem_trigMonomialClass {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) :
    (0 : InputDomain d → ℝ) ∈ trigMonomialClass Ωpos := by simp
/-- Every cosine mode $\cos(\omega \cdot x)$ ($\omega \in \Omega_+$) lies in `trigMonomialClass`. -/
theorem cos_mem_trigMonomialClass {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {ω : Fin d → ℝ}
    (hω : ω ∈ Ωpos) :
    (fun x : InputDomain d ↦ Real.cos (freqDot ω x.1)) ∈ trigMonomialClass Ωpos :=
  mem_trigMonomialClass_iff.mpr (Or.inl (Or.inr ⟨ω, hω, rfl⟩))
/-- Every sine mode $\sin(\omega \cdot x)$ ($\omega \in \Omega_+$) lies in `trigMonomialClass`. -/
theorem sin_mem_trigMonomialClass {d : ℕ} {Ωpos : Finset (Fin d → ℝ)} {ω : Fin d → ℝ}
    (hω : ω ∈ Ωpos) :
    (fun x : InputDomain d ↦ Real.sin (freqDot ω x.1)) ∈ trigMonomialClass Ωpos :=
  mem_trigMonomialClass_iff.mpr (Or.inr ⟨ω, hω, rfl⟩)

/-! ### Parametrized Quantum Circuits and Data-Encoding Strategies -/

/-- A single Hamiltonian-evolution data-encoding gate $S(x) = \exp(-i x^{(\mathrm{coord})} H)$. -/
structure EncodingGate (ι : Type*) (d : ℕ) where
  /-- Index of the classical input coordinate $x^{(i)}$ encoded by this gate. -/
  coord : Fin d
  /-- Generator Hamiltonian matrix $H$. -/
  ham : Matrix ι ι ℂ
  /-- Proof that the generator Hamiltonian $H$ is Hermitian. -/
  isHermitian : ham.IsHermitian

/-- Unitary matrix $S(x) = \exp(-i x^{(\mathrm{coord})} H)$ implemented by an `EncodingGate`. -/
noncomputable def EncodingGate.unitaryMat {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (x g.coord : ℂ)) • g.ham)
/-- Unapplied definitional expansion of `EncodingGate.unitaryMat`. -/
theorem EncodingGate.unitaryMat_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) :
    g.unitaryMat = fun x ↦ NormedSpace.exp ((-Complex.I * (x g.coord : ℂ)) • g.ham) := by rfl
/-- Evaluation of `EncodingGate.unitaryMat`. -/
@[simp] theorem EncodingGate.unitaryMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) :
    g.unitaryMat x = NormedSpace.exp ((-Complex.I * (x g.coord : ℂ)) • g.ham) := by rfl

/-- Unitary channel $\mathcal{S}(x)[\rho] = S(x) \rho S(x)^\dagger$ of an `EncodingGate`. -/
noncomputable def EncodingGate.channel {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  g.unitaryMat x * ρ * (g.unitaryMat x)ᴴ
/-- Unapplied definitional expansion of `EncodingGate.channel`. -/
theorem EncodingGate.channel_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) :
    g.channel x = fun ρ ↦ g.unitaryMat x * ρ * (g.unitaryMat x)ᴴ := by rfl
/-- Evaluation of `EncodingGate.channel`. -/
@[simp] theorem EncodingGate.channel_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) (ρ : Matrix ι ι ℂ) :
    g.channel x ρ = NormedSpace.exp ((-Complex.I * (x g.coord : ℂ)) • g.ham) * ρ *
      (NormedSpace.exp ((-Complex.I * (x g.coord : ℂ)) • g.ham))ᴴ := by
  simp [EncodingGate.channel_def]

/-- Eigenvalue differences $\Delta(H) = \{\lambda_a - \lambda_b \mid a, b \in \iota\}$. -/
noncomputable def eigenvalueDiffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Finset ℝ :=
  have := Classical.decEq ℝ
  (Finset.univ ×ˢ Finset.univ).image (fun p : ι × ι ↦ hH.eigenvalues p.1 - hH.eigenvalues p.2)
/-- Definitional expansion of `eigenvalueDiffs`. -/
theorem eigenvalueDiffs_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    eigenvalueDiffs hH = (have := Classical.decEq ℝ; (Finset.univ ×ˢ Finset.univ).image
      (fun p : ι × ι ↦ hH.eigenvalues p.1 - hH.eigenvalues p.2)) := by rfl
/-- Membership characterization for `eigenvalueDiffs`. -/
@[simp] theorem mem_eigenvalueDiffs_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {δ : ℝ} :
    δ ∈ eigenvalueDiffs hH ↔ ∃ a b : ι, hH.eigenvalues a - hH.eigenvalues b = δ := by
  rw [eigenvalueDiffs_def]; have := Classical.decEq ℝ; simp [Prod.exists]
/-- Zero is an eigenvalue difference of any Hermitian matrix on a nonempty index type. -/
theorem zero_mem_eigenvalueDiffs {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (0 : ℝ) ∈ eigenvalueDiffs hH :=
  let ⟨a⟩ := ‹Nonempty ι›; mem_eigenvalueDiffs_iff.mpr ⟨a, a, sub_self _⟩
/-- `eigenvalueDiffs` is closed under negation. -/
theorem neg_mem_eigenvalueDiffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {hH : H.IsHermitian} {δ : ℝ} (hδ : δ ∈ eigenvalueDiffs hH) :
    -δ ∈ eigenvalueDiffs hH := by
  obtain ⟨a, b, rfl⟩ := mem_eigenvalueDiffs_iff.mp hδ
  exact mem_eigenvalueDiffs_iff.mpr ⟨b, a, by ring⟩

/-- Single-gate frequency set $\Omega(H) = \{\delta e^{(\mathrm{coord})} \mid \delta \in
\Delta(H)\}$. -/
noncomputable def EncodingGate.freqs {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) : Finset (Fin d → ℝ) :=
  have := Classical.decEq (Fin d → ℝ)
  (eigenvalueDiffs g.isHermitian).image (fun δ ↦ (Pi.single g.coord δ : Fin d → ℝ))
/-- Definitional expansion of `EncodingGate.freqs`. -/
theorem EncodingGate.freqs_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) :
    g.freqs = (have := Classical.decEq (Fin d → ℝ); (eigenvalueDiffs g.isHermitian).image
      (fun δ ↦ (Pi.single g.coord δ : Fin d → ℝ))) := by rfl
/-- Membership characterization for `EncodingGate.freqs`. -/
@[simp] theorem EncodingGate.mem_freqs_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {g : EncodingGate ι d} {ω : Fin d → ℝ} :
    ω ∈ g.freqs ↔ ∃ δ ∈ eigenvalueDiffs g.isHermitian, (Pi.single g.coord δ : Fin d → ℝ) = ω := by
  rw [EncodingGate.freqs_def]; dsimp only
  exact @Finset.mem_image _ _ (Classical.decEq (Fin d → ℝ)) _ _ _
/-- On a nonempty basis, every `EncodingGate` generates a symmetric frequency set. -/
theorem EncodingGate.isSymmetricSpectrum_freqs {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {d : ℕ} (g : EncodingGate ι d) : IsSymmetricSpectrum g.freqs := by
  rw [isSymmetricSpectrum_iff]
  refine ⟨g.mem_freqs_iff.mpr ⟨0, zero_mem_eigenvalueDiffs g.isHermitian, Pi.single_zero g.coord⟩,
    fun ω hω ↦ ?_⟩
  obtain ⟨δ, hδ, rfl⟩ := g.mem_freqs_iff.mp hω
  refine g.mem_freqs_iff.mpr ⟨-δ, neg_mem_eigenvalueDiffs hδ, ?_⟩
  ext j; simp only [Pi.neg_apply, Pi.single_apply]; split_ifs <;> simp

/-- Data-encoding strategy $\mathcal{D} = (\mathcal{D}^{(1)}, \dots, \mathcal{D}^{(d)})$ assigning
a finite list of Hermitian generator Hamiltonians to each input coordinate. -/
structure EncodingStrategy (ι : Type*) (d : ℕ) where
  /-- List of Hermitian encoding Hamiltonians $\mathcal{D}^{(i)}$ for input coordinate $i$. -/
  gates : Fin d → List {H : Matrix ι ι ℂ // H.IsHermitian}

/-- Number of encoding gates $N^{(i)} = |\mathcal{D}^{(i)}|$ assigned to coordinate $i$. -/
def EncodingStrategy.coordGateCount {ι : Type*} {d : ℕ}
    (𝒟 : EncodingStrategy ι d) (i : Fin d) : ℕ := (𝒟.gates i).length
/-- Unapplied definitional expansion of `EncodingStrategy.coordGateCount`. -/
theorem EncodingStrategy.coordGateCount_def {ι : Type*} {d : ℕ} (𝒟 : EncodingStrategy ι d) :
    𝒟.coordGateCount = fun i ↦ (𝒟.gates i).length := by rfl
/-- Evaluation of `EncodingStrategy.coordGateCount`. -/
@[simp] theorem EncodingStrategy.coordGateCount_apply {ι : Type*} {d : ℕ}
    (𝒟 : EncodingStrategy ι d) (i : Fin d) : 𝒟.coordGateCount i = (𝒟.gates i).length := by rfl

/-- Total number of encoding gates $N = \sum_{i=1}^d N^{(i)}$ in an `EncodingStrategy`. -/
def EncodingStrategy.totalGateCount {ι : Type*} {d : ℕ} (𝒟 : EncodingStrategy ι d) : ℕ :=
  ∑ i : Fin d, 𝒟.coordGateCount i
/-- Definitional expansion of `EncodingStrategy.totalGateCount`. -/
theorem EncodingStrategy.totalGateCount_def {ι : Type*} {d : ℕ} (𝒟 : EncodingStrategy ι d) :
    𝒟.totalGateCount = ∑ i : Fin d, 𝒟.coordGateCount i := by rfl
/-- Simp expansion of `EncodingStrategy.totalGateCount`. -/
@[simp] theorem EncodingStrategy.totalGateCount_apply {ι : Type*} {d : ℕ}
    (𝒟 : EncodingStrategy ι d) : 𝒟.totalGateCount = ∑ i : Fin d, (𝒟.gates i).length := by
  simp [EncodingStrategy.totalGateCount_def]

/-- Scalar Minkowski sumset $\sum_{H \in \mathcal{D}^{(i)}} \Delta(H) \subseteq \mathbb{R}$ of
eigenvalue differences along coordinate $i$. -/
noncomputable def EncodingStrategy.coordDiffs {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (𝒟 : EncodingStrategy ι d) (i : Fin d) : Finset ℝ :=
  have := Classical.decEq ℝ; ((𝒟.gates i).map (fun H ↦ eigenvalueDiffs H.2)).sum
/-- Definitional expansion of `EncodingStrategy.coordDiffs`. -/
theorem EncodingStrategy.coordDiffs_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (𝒟 : EncodingStrategy ι d) (i : Fin d) :
    𝒟.coordDiffs i =
      (have := Classical.decEq ℝ; ((𝒟.gates i).map (fun H ↦ eigenvalueDiffs H.2)).sum) := by rfl

/-- Vector Minkowski sumset $\Omega^{(i)} = \sum_{H \in \mathcal{D}^{(i)}} \Omega(H) \subseteq
\mathbb{R}^d$ of frequencies along coordinate $i$. -/
noncomputable def EncodingStrategy.coordFreqs {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (𝒟 : EncodingStrategy ι d) (i : Fin d) : Finset (Fin d → ℝ) :=
  have := Classical.decEq (Fin d → ℝ)
  ((𝒟.gates i).map (fun H ↦
    (eigenvalueDiffs H.2).image (fun δ ↦ (Pi.single i δ : Fin d → ℝ)))).sum
/-- Definitional expansion of `EncodingStrategy.coordFreqs`. -/
theorem EncodingStrategy.coordFreqs_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (𝒟 : EncodingStrategy ι d) (i : Fin d) :
    𝒟.coordFreqs i = (have := Classical.decEq (Fin d → ℝ); ((𝒟.gates i).map (fun H ↦
      (eigenvalueDiffs H.2).image (fun δ ↦ (Pi.single i δ : Fin d → ℝ)))).sum) := by rfl
/-- `coordFreqs` is the image of the scalar sumset `coordDiffs` under `δ ↦ Pi.single i δ`. -/
theorem EncodingStrategy.coordFreqs_eq_image_coordDiffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} [inst : DecidableEq (Fin d → ℝ)] (𝒟 : EncodingStrategy ι d) (i : Fin d) :
    𝒟.coordFreqs i = (𝒟.coordDiffs i).image (fun δ ↦ (Pi.single i δ : Fin d → ℝ)) := by
  have hinst : Classical.decEq (Fin d → ℝ) = inst := Subsingleton.elim _ _
  rw [EncodingStrategy.coordFreqs_def, EncodingStrategy.coordDiffs_def]; dsimp only; rw [hinst]
  induction 𝒟.gates i with
  | nil => simp [← Finset.singleton_zero]
  | cons H tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ext ω
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨δ₁, hδ₁, rfl⟩, _, ⟨δ₂, hδ₂, rfl⟩, rfl⟩
      refine ⟨δ₁ + δ₂, ⟨δ₁, hδ₁, δ₂, hδ₂, rfl⟩, ?_⟩
      ext j; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    · rintro ⟨_, ⟨δ₁, hδ₁, δ₂, hδ₂, rfl⟩, rfl⟩
      refine ⟨Pi.single i δ₁, ⟨δ₁, hδ₁, rfl⟩, Pi.single i δ₂, ⟨δ₂, hδ₂, rfl⟩, ?_⟩
      ext j; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
/-- Membership characterization for `EncodingStrategy.coordFreqs`. -/
@[simp] theorem EncodingStrategy.mem_coordFreqs_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {𝒟 : EncodingStrategy ι d} {i : Fin d} {ω : Fin d → ℝ} :
    ω ∈ 𝒟.coordFreqs i ↔ ∃ δ ∈ 𝒟.coordDiffs i, (Pi.single i δ : Fin d → ℝ) = ω := by
  classical
  rw [𝒟.coordFreqs_eq_image_coordDiffs i, Finset.mem_image]
/-- Cardinality equality $|\Omega^{(i)}| = |\Delta^{(i)}|$ between vector and scalar coordinate
frequency sets. -/
theorem EncodingStrategy.card_coordFreqs_eq_card_coordDiffs {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (𝒟 : EncodingStrategy ι d) (i : Fin d) :
    (𝒟.coordFreqs i).card = (𝒟.coordDiffs i).card := by
  classical
  rw [𝒟.coordFreqs_eq_image_coordDiffs i]
  exact Finset.card_image_of_injective _ fun a b h ↦ by simpa using congrFun h i

/-- Full accessible frequency spectrum $\Omega(\mathcal{D}) = \sum_{i=1}^d \Omega^{(i)}$ of an
`EncodingStrategy`. -/
noncomputable def EncodingStrategy.accessibleFreqs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (𝒟 : EncodingStrategy ι d) : Finset (Fin d → ℝ) :=
  have := Classical.decEq (Fin d → ℝ)
  ∑ i : Fin d, 𝒟.coordFreqs i
/-- Definitional expansion of `EncodingStrategy.accessibleFreqs`. -/
theorem EncodingStrategy.accessibleFreqs_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (𝒟 : EncodingStrategy ι d) :
    𝒟.accessibleFreqs =
      (have := Classical.decEq (Fin d → ℝ)
      ∑ i : Fin d, 𝒟.coordFreqs i) := by rfl
/-- On a nonempty Hilbert-space basis, each coordinate spectrum $\Omega^{(i)}$ is symmetric. -/
theorem EncodingStrategy.isSymmetricSpectrum_coordFreqs {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {d : ℕ} (𝒟 : EncodingStrategy ι d) (i : Fin d) :
    IsSymmetricSpectrum (𝒟.coordFreqs i) := by
  classical
  have hdec : Classical.decEq (Fin d → ℝ) = (inferInstance : DecidableEq (Fin d → ℝ)) :=
    Subsingleton.elim _ _
  rw [EncodingStrategy.coordFreqs_def]; dsimp only; rw [hdec]
  induction 𝒟.gates i with
  | nil => exact IsSymmetricSpectrum.zero_finset d
  | cons H tl ih =>
    rw [List.map_cons, List.sum_cons]
    have hgate : IsSymmetricSpectrum
        ((eigenvalueDiffs H.2).image (fun δ ↦ (Pi.single i δ : Fin d → ℝ))) := by
      have hEq : (EncodingGate.mk i H.1 H.2).freqs =
          (eigenvalueDiffs H.2).image (fun δ ↦ (Pi.single i δ : Fin d → ℝ)) := by
        ext ω; simp [EncodingGate.mem_freqs_iff]
      exact hEq ▸ EncodingGate.isSymmetricSpectrum_freqs ⟨i, H.1, H.2⟩
    exact hgate.add ih
/-- On a nonempty Hilbert-space basis, the full accessible frequency spectrum $\Omega(\mathcal{D})$
is symmetric. -/
theorem EncodingStrategy.isSymmetricSpectrum_accessibleFreqs {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {d : ℕ} (𝒟 : EncodingStrategy ι d) :
    IsSymmetricSpectrum 𝒟.accessibleFreqs := by
  classical
  have hdec : Classical.decEq (Fin d → ℝ) = (inferInstance : DecidableEq (Fin d → ℝ)) :=
    Subsingleton.elim _ _
  rw [EncodingStrategy.accessibleFreqs_def]; dsimp only; rw [hdec]
  exact Finset.sum_induction (fun i : Fin d ↦ 𝒟.coordFreqs i) IsSymmetricSpectrum
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) (IsSymmetricSpectrum.zero_finset d)
    (fun i _ ↦ 𝒟.isSymmetricSpectrum_coordFreqs i)

/-- Free-form parametrized quantum circuit architecture with $L$ data-encoding gates interleaved
with $L + 1$ trainable unitary layers $W_L(\theta) S_{L-1}(x) \cdots S_0(x) W_0(\theta)$ and a
normalized initial quantum state. -/
structure QuantumCircuitArchitecture (Θ ι : Type*) [Fintype ι] [DecidableEq ι] (d L : ℕ) where
  /-- Sequence of $L$ data-encoding gates applied through the circuit. -/
  encodingGates : Fin L → EncodingGate ι d
  /-- Sequence of $L + 1$ trainable unitary layers interleaved with the encoding gates. -/
  trainableUnitaries : Fin (L + 1) → Θ → Matrix.unitaryGroup ι ℂ
  /-- Initial quantum register vector $|0\rangle$. -/
  initialState : EuclideanSpace ℂ ι
  /-- Unit-norm condition $\||0\rangle\| = 1$. -/
  isNormalized_initialState : ‖initialState‖ = 1

/-- Prefix architecture of the first $L$ encoding layers of an $(L + 1)$-gate circuit. -/
def QuantumCircuitArchitecture.initPrefix {Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d L : ℕ}
    (C : QuantumCircuitArchitecture Θ ι d (L + 1)) :
    QuantumCircuitArchitecture Θ ι d L where
  encodingGates r := C.encodingGates r.castSucc
  trainableUnitaries k := C.trainableUnitaries k.castSucc
  initialState := C.initialState
  isNormalized_initialState := C.isNormalized_initialState

/-- Associated `EncodingStrategy` grouping the circuit's encoding Hamiltonians by coordinate in
circuit order. -/
def QuantumCircuitArchitecture.strategy {Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d L : ℕ}
    (C : QuantumCircuitArchitecture Θ ι d L) : EncodingStrategy ι d where
  gates i :=
    ((List.finRange L).filter (fun r ↦ (C.encodingGates r).coord == i)).map
      (fun r ↦ ⟨(C.encodingGates r).ham, (C.encodingGates r).isHermitian⟩)
/-- Definitional expansion of `QuantumCircuitArchitecture.strategy`. -/
theorem QuantumCircuitArchitecture.strategy_def {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) :
    C.strategy =
      ⟨fun i ↦ ((List.finRange L).filter (fun r ↦ (C.encodingGates r).coord == i)).map
        (fun r ↦ ⟨(C.encodingGates r).ham, (C.encodingGates r).isHermitian⟩)⟩ := by rfl
/-- Coordinate gate list of `QuantumCircuitArchitecture.strategy`. -/
@[simp] theorem QuantumCircuitArchitecture.strategy_gates {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (i : Fin d) :
    C.strategy.gates i =
      ((List.finRange L).filter (fun r ↦ (C.encodingGates r).coord == i)).map
        (fun r ↦ ⟨(C.encodingGates r).ham, (C.encodingGates r).isHermitian⟩) := by rfl

private lemma sum_filter_length_eq {α : Type*} {d : ℕ} (l : List α) (f : α → Fin d) :
    (∑ i : Fin d, (l.filter (fun r ↦ f r == i)).length) = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hstep : ∀ i : Fin d,
        ((a :: tl).filter (fun r ↦ f r == i)).length =
          (if i = f a then 1 else 0) + (tl.filter (fun r ↦ f r == i)).length := fun i ↦ by
      by_cases h : f a = i
      · subst h; simp [Nat.add_comm]
      · simp [beq_false_of_ne h, Ne.symm h]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (f a)]
    simp [ih, Nat.add_comm]

private lemma sum_filter_map_sum_eq {α M : Type*} [AddCommMonoid M] {d : ℕ}
    (l : List α) (f : α → Fin d) (v : α → M) :
    (∑ i : Fin d, ((l.filter (fun r ↦ f r == i)).map v).sum) = (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hstep : ∀ i : Fin d,
        (((a :: tl).filter (fun r ↦ f r == i)).map v).sum =
          (if i = f a then v a else 0) + ((tl.filter (fun r ↦ f r == i)).map v).sum := fun i ↦ by
      by_cases h : f a = i
      · subst h; simp
      · simp [beq_false_of_ne h, Ne.symm h]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (f a)]
    simp [ih]

/-- The total gate count of `C.strategy` equals the number $L$ of encoding gates in `C`. -/
theorem QuantumCircuitArchitecture.totalGateCount_strategy {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) :
    C.strategy.totalGateCount = L := by
  simp only [EncodingStrategy.totalGateCount_apply, strategy_gates, List.length_map]
  exact (sum_filter_length_eq (List.finRange L) (fun r ↦ (C.encodingGates r).coord)).trans
    List.length_finRange
/-- The accessible frequency spectrum of `C.strategy` equals the Minkowski sum of the $L$ gate
frequency sets. -/
theorem QuantumCircuitArchitecture.accessibleFreqs_strategy {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} [inst : DecidableEq (Fin d → ℝ)]
    (C : QuantumCircuitArchitecture Θ ι d L) :
    C.strategy.accessibleFreqs = ∑ r : Fin L, (C.encodingGates r).freqs := by
  have hinst : Classical.decEq (Fin d → ℝ) = inst := Subsingleton.elim _ _
  rw [EncodingStrategy.accessibleFreqs_def]
  dsimp only
  rw [hinst]
  have h1 :
      (∑ i : Fin d, C.strategy.coordFreqs i) =
        ∑ i : Fin d,
          (((List.finRange L).filter (fun r ↦ (C.encodingGates r).coord == i)).map
            (fun r ↦ (C.encodingGates r).freqs)).sum := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EncodingStrategy.coordFreqs_def, strategy_gates]
    dsimp only
    rw [hinst, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
    have hcoord : (C.encodingGates r).coord = i := eq_of_beq (List.mem_filter.mp hr).2
    rw [Function.comp_apply, EncodingGate.freqs_def]
    dsimp only
    rw [hinst, hcoord]
  rw [h1, sum_filter_map_sum_eq, ← Fin.sum_univ_def]

/-- Interleaved PQC unitary $U_\theta(x) = W_L(\theta) S_{L-1}(x) W_{L-1}(\theta) \cdots S_0(x)
W_0(\theta)$. -/
noncomputable def QuantumCircuitArchitecture.circuitUnitary {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (θ : Θ)
    (x : Fin d → ℝ) : Matrix ι ι ℂ :=
  Fin.foldl L
    (fun acc (r : Fin L) ↦
      (C.trainableUnitaries r.succ θ : Matrix ι ι ℂ) * (C.encodingGates r).unitaryMat x * acc)
    (C.trainableUnitaries 0 θ : Matrix ι ι ℂ)
/-- Definitional expansion of `QuantumCircuitArchitecture.circuitUnitary`. -/
theorem QuantumCircuitArchitecture.circuitUnitary_def {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (θ : Θ) (x : Fin d → ℝ) :
    C.circuitUnitary θ x =
      Fin.foldl L
        (fun acc (r : Fin L) ↦
          (C.trainableUnitaries r.succ θ : Matrix ι ι ℂ) *
            (C.encodingGates r).unitaryMat x * acc)
        (C.trainableUnitaries 0 θ : Matrix ι ι ℂ) := by rfl
/-- Base case $L = 0$: `circuitUnitary` reduces to the single trainable unitary $W_0(\theta)$. -/
@[simp] theorem QuantumCircuitArchitecture.circuitUnitary_zero {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (C : QuantumCircuitArchitecture Θ ι d 0) (θ : Θ) (x : Fin d → ℝ) :
    C.circuitUnitary θ x = (C.trainableUnitaries 0 θ : Matrix ι ι ℂ) := by
  simp [circuitUnitary_def]
/-- Step recursion for an $(L + 1)$-gate circuit unitary in terms of `initPrefix`. -/
theorem QuantumCircuitArchitecture.circuitUnitary_succ {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d (L + 1)) (θ : Θ) (x : Fin d → ℝ) :
    C.circuitUnitary θ x =
      (C.trainableUnitaries (Fin.last (L + 1)) θ : Matrix ι ι ℂ) *
        (C.encodingGates (Fin.last L)).unitaryMat x *
        C.initPrefix.circuitUnitary θ x := by
  rw [circuitUnitary_def, initPrefix, circuitUnitary_def, Fin.foldl_succ_last]; rfl

/-- Real expectation value prediction $f_\theta(x) = \mathrm{Re}\,\langle 0 | U_\theta(x)^\dagger
M U_\theta(x) | 0 \rangle$ of a PQC model at $x \in [0, 2\pi)^d$. -/
noncomputable def QuantumCircuitArchitecture.pqcEval {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (M : Matrix ι ι ℂ) (θ : Θ)
    (x : InputDomain d) : ℝ :=
  QuantumInformation.expectationValue (Matrix.toEuclideanLin M)
    (Matrix.toEuclideanLin (C.circuitUnitary θ x.1) C.initialState)
/-- Expression of `pqcEval` via `QuantumInformation.expectationValue`. -/
theorem QuantumCircuitArchitecture.pqcEval_def {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (M : Matrix ι ι ℂ) (θ : Θ) :
    C.pqcEval M θ = fun x ↦
      QuantumInformation.expectationValue (Matrix.toEuclideanLin M)
        (Matrix.toEuclideanLin (C.circuitUnitary θ x.1) C.initialState) := by rfl
/-- Explicit inner-product expansion of `pqcEval`. -/
@[simp] theorem QuantumCircuitArchitecture.pqcEval_apply {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (M : Matrix ι ι ℂ)
    (θ : Θ) (x : InputDomain d) :
    C.pqcEval M θ x =
      (⟪Matrix.toEuclideanLin (C.circuitUnitary θ x.1) C.initialState,
        Matrix.toEuclideanLin M
          (Matrix.toEuclideanLin (C.circuitUnitary θ x.1) C.initialState)⟫_ℂ).re := by rfl

/-- Hypothesis class $\mathcal{F}_{\Theta, \mathcal{D}, M} = \{x \mapsto f_\theta(x) \mid \theta
\in \Theta_{\mathrm{set}}\}$ realized by a PQC architecture and observable $M$. -/
noncomputable def QuantumCircuitArchitecture.pqcFunctionClass {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (Θset : Set Θ)
    (M : Matrix ι ι ℂ) : Set (InputDomain d → ℝ) :=
  (fun θ ↦ C.pqcEval M θ) '' Θset
/-- Definitional expansion of `QuantumCircuitArchitecture.pqcFunctionClass`. -/
theorem QuantumCircuitArchitecture.pqcFunctionClass_def {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (Θset : Set Θ) (M : Matrix ι ι ℂ) :
    C.pqcFunctionClass Θset M = (fun θ ↦ C.pqcEval M θ) '' Θset := by rfl
/-- Membership characterization for `QuantumCircuitArchitecture.pqcFunctionClass`. -/
@[simp] theorem QuantumCircuitArchitecture.mem_pqcFunctionClass_iff {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} {C : QuantumCircuitArchitecture Θ ι d L} {Θset : Set Θ}
    {M : Matrix ι ι ℂ} {f : InputDomain d → ℝ} :
    f ∈ C.pqcFunctionClass Θset M ↔ ∃ θ ∈ Θset, C.pqcEval M θ = f := by rfl

/-- Predicate $\Omega \subseteq \mathbb{Z}^d$ stating that every frequency vector in $\Omega$ has
integer coordinates. -/
def IsIntegerSpectrum {d : ℕ} (Ω : Finset (Fin d → ℝ)) : Prop :=
  ∀ ω ∈ Ω, ∀ i : Fin d, ∃ k : ℤ, ω i = (k : ℝ)
/-- Definitional expansion of `IsIntegerSpectrum`. -/
theorem isIntegerSpectrum_def {d : ℕ} (Ω : Finset (Fin d → ℝ)) :
    IsIntegerSpectrum Ω = ∀ ω ∈ Ω, ∀ i : Fin d, ∃ k : ℤ, ω i = (k : ℝ) := by rfl
/-- Characterization of `IsIntegerSpectrum`. -/
@[simp] theorem isIntegerSpectrum_iff {d : ℕ} {Ω : Finset (Fin d → ℝ)} :
    IsIntegerSpectrum Ω ↔ ∀ ω ∈ Ω, ∀ i : Fin d, ∃ k : ℤ, ω i = (k : ℝ) := by rfl

/-- Predicate stating that an $n$-qubit Hamiltonian $H$ is a tensor product
$\bigotimes_{k=1}^n P^{(k)}$ of single-qubit Pauli operators $P^{(k)} \in \{I, X, Y, Z\}$. -/
def IsPauliTensorHamiltonian {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ x z : Fin n → Bool, H = QuantumInformation.pauliNMat 0 x z
/-- Definitional expansion of `IsPauliTensorHamiltonian`. -/
theorem isPauliTensorHamiltonian_def {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsPauliTensorHamiltonian H =
      ∃ x z : Fin n → Bool, H = QuantumInformation.pauliNMat 0 x z := by rfl
/-- Characterization of `IsPauliTensorHamiltonian`. -/
@[simp] theorem isPauliTensorHamiltonian_iff {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsPauliTensorHamiltonian H ↔
      ∃ x z : Fin n → Bool, H = QuantumInformation.pauliNMat 0 x z := by rfl
/-- Every Pauli tensor product Hamiltonian is Hermitian. -/
theorem IsPauliTensorHamiltonian.isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : IsPauliTensorHamiltonian H) :
    H.IsHermitian := by
  obtain ⟨x, z, rfl⟩ := isPauliTensorHamiltonian_iff.mp hH
  change (QuantumInformation.pauliNMat 0 x z)ᴴ = QuantumInformation.pauliNMat 0 x z
  simp

/-- Predicate stating that an $n$-qubit Hamiltonian $H$ acts nontrivially as a Hermitian operator
$H_0$ on a subset $S$ of at most $\kappa$ qubits and as the identity on all remaining qubits. -/
def IsKappaLocalHamiltonian {n : ℕ} (κ : ℕ)
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ (S : Finset (Fin n)) (H₀ : Matrix (S → Bool) (S → Bool) ℂ),
    S.card ≤ κ ∧ H₀.IsHermitian ∧
    ∀ a b : Fin n → Bool,
      H a b = if ∀ j ∉ S, a j = b j then H₀ (fun j ↦ a j.1) (fun j ↦ b j.1) else 0
/-- Definitional expansion of `IsKappaLocalHamiltonian`. -/
theorem isKappaLocalHamiltonian_def {n : ℕ} (κ : ℕ)
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsKappaLocalHamiltonian κ H =
      ∃ (S : Finset (Fin n)) (H₀ : Matrix (S → Bool) (S → Bool) ℂ),
        S.card ≤ κ ∧ H₀.IsHermitian ∧
        ∀ a b : Fin n → Bool,
          H a b = if ∀ j ∉ S, a j = b j then H₀ (fun j ↦ a j.1) (fun j ↦ b j.1) else 0 := by rfl
/-- Characterization of `IsKappaLocalHamiltonian`. -/
@[simp] theorem isKappaLocalHamiltonian_iff {n : ℕ} {κ : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsKappaLocalHamiltonian κ H ↔
      ∃ (S : Finset (Fin n)) (H₀ : Matrix (S → Bool) (S → Bool) ℂ),
        S.card ≤ κ ∧ H₀.IsHermitian ∧
        ∀ a b : Fin n → Bool,
          H a b = if ∀ j ∉ S, a j = b j then H₀ (fun j ↦ a j.1) (fun j ↦ b j.1) else 0 := by rfl
/-- Every $\kappa$-local $n$-qubit Hamiltonian is Hermitian. -/
theorem IsKappaLocalHamiltonian.isHermitian {n : ℕ} {κ : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : IsKappaLocalHamiltonian κ H) :
    H.IsHermitian := by
  obtain ⟨S, H₀, _, hH₀, hEq⟩ := isKappaLocalHamiltonian_iff.mp hH
  ext a b
  rw [Matrix.conjTranspose_apply, hEq b a, hEq a b]
  have hcond : (∀ j ∉ S, b j = a j) ↔ (∀ j ∉ S, a j = b j) :=
    forall₂_congr fun _ _ ↦ eq_comm
  split_ifs with h₁ h₂ h₂
  · simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun hH₀.eq (fun j ↦ a j.1)) (fun j ↦ b j.1)
  · exact absurd (hcond.mp h₁) h₂
  · exact absurd (hcond.mpr h₂) h₁
  · simp

end Papers.arxiv_2106_03880
