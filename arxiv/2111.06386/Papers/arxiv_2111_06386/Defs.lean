module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Core Definitions for Keyless Authentication over AWGN Channels

Formalizes the information-theoretic functions (reusing `InformationTheory.binaryKLDiv` and
`Real.binEntropy`), Gaussian channel models, stochastic and deterministic block codes, operational
metrics (rate, average power, arithmetic error probability, targeted and untargeted maximum false
authentication probabilities, and authenticated capacity), overlay codes, and the two code
modifications from Graves, Beemer, Kliewer, Kosut, and Yu, *"Keyless Authentication for AWGN
Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.binaryMutualInfo`, `Papers.arxiv_2111_06386.stdNormalCDF`.
- `Papers.arxiv_2111_06386.iidGaussian`, `Papers.arxiv_2111_06386.heteroGaussian`.
- `Papers.arxiv_2111_06386.StochasticCode`, `Papers.arxiv_2111_06386.DeterministicCode`,
  `Papers.arxiv_2111_06386.codeRate`, `Papers.arxiv_2111_06386.codePower`,
  `Papers.arxiv_2111_06386.codeErrorProb`, `Papers.arxiv_2111_06386.targetedFalseAuthProb`,
  `Papers.arxiv_2111_06386.falseAuthProb`, `Papers.arxiv_2111_06386.IsAchievableAuthRate`,
  `Papers.arxiv_2111_06386.authenticatedCapacity`.
- `Papers.arxiv_2111_06386.IsOverlayCode`, `Papers.arxiv_2111_06386.IsUniformOverlayCode`.
- `Papers.arxiv_2111_06386.addNoiseCode`, `Papers.arxiv_2111_06386.decimateCode`.

## Source correspondence

In `main.tex`:
- Section `sec:notation` (lines 287–305): `binaryMutualInfo` (via `InformationTheory.binaryKLDiv`
  and `Real.binEntropy`), `stdNormalCDF`, `iidGaussian`, `heteroGaussian`.
- Section `sec:opparam` (`def:rate`, `def:power`, `def:prerr`, `def:tfa`, `def:pa`, `def:cap`):
  `StochasticCode`, `DeterministicCode`, `codeRate`, `codePower`, `codeErrorProb`,
  `targetedFalseAuthProb`, `falseAuthProb`, `IsAchievableAuthRate`, `authenticatedCapacity`.
- Section `sec:results` (`def:overlay`, `code:addnoise`) and Appendix `app:gen` (`code:decimate`):
  `IsOverlayCode`, `IsUniformOverlayCode`, `addNoiseCode`, `decimateCode`.

## Formalization Notes

- In `def:overlay` (`main.tex`, line 601), uniform overlay codes are
  written with endpoint $1 - |\tilde{\mathcal{K}}|^{-1} = L/(L+1)$ rather than $(L-1)/(L+1)$,
  which would give $L + 1$ elements in $\mathcal{K}$; `uniformOverlayLevels` defines the
  $L$-element grid $\{0, (L+1)^{-1}, \dots, (L-1)(L+1)^{-1}\}$.
- In `code:decimate` (`main.tex`, line 1258), the definition of
  $\theta$ prints $\omega_{\mathcal{K}}$ and $r_{\mathcal{J}}$ for the input code's power
  $\omega_{\mathcal{H}}$ and rate $r_{\mathcal{H}}$ (as confirmed in the proof at line 2285).
See `Papers/arxiv_2111_06386/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### Scalar information measures and standard normal CDF -/

/-- Binary mutual information functional $\mathbb{I}_2(a \| b) = b \mathbb{D}_2(a \| b) +
(1 - b) \mathbb{D}_2(b \frac{1-a}{1-b} \| b)$ using `InformationTheory.binaryKLDiv`. -/
def binaryMutualInfo (a b : ℝ) : ℝ :=
  b * InformationTheory.binaryKLDiv a b +
    (1 - b) * InformationTheory.binaryKLDiv (b * (1 - a) / (1 - b)) b

theorem binaryMutualInfo_def (a b : ℝ) :
    binaryMutualInfo a b =
      b * InformationTheory.binaryKLDiv a b +
        (1 - b) * InformationTheory.binaryKLDiv (b * (1 - a) / (1 - b)) b := by
  unfold binaryMutualInfo; rfl

/-- Standard normal cumulative distribution function $\Phi(x)$. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

theorem stdNormalCDF_def (x : ℝ) : stdNormalCDF x = cdf (gaussianReal 0 1) x := by
  unfold stdNormalCDF; rfl

section
open TauCeti.Probability

@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  unfold stdNormalCDF
  exact cdf_gaussianReal_self 0 one_ne_zero

theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  unfold stdNormalCDF
  exact cdf_gaussianReal_zero_one_neg x

end

/-! ### Independent Gaussian vectors -/

/-- Product distribution of `n` independent centered Gaussian random variables with common
variance `ρ` (clamped at `0` via `Real.toNNReal`). -/
def iidGaussian (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 ρ.toNNReal

theorem iidGaussian_def (n : ℕ) (ρ : ℝ) :
    iidGaussian n ρ = Measure.pi fun _ : Fin n ↦ gaussianReal 0 ρ.toNNReal := by
  unfold iidGaussian; rfl

scoped instance instIsProbabilityMeasureIidGaussian (n : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (iidGaussian n ρ) := by
  unfold iidGaussian
  infer_instance

/-- Product distribution of `n` independent centered Gaussian random variables with coordinate
variances `ρ i`. -/
def heteroGaussian {n : ℕ} (ρ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ gaussianReal 0 (ρ i).toNNReal

theorem heteroGaussian_def {n : ℕ} (ρ : Fin n → ℝ) :
    heteroGaussian ρ = Measure.pi fun i : Fin n ↦ gaussianReal 0 (ρ i).toNNReal := by
  unfold heteroGaussian; rfl

scoped instance instIsProbabilityMeasureHeteroGaussian {n : ℕ} (ρ : Fin n → ℝ) :
    IsProbabilityMeasure (heteroGaussian ρ) := by
  unfold heteroGaussian
  infer_instance

theorem heteroGaussian_const (n : ℕ) (ρ : ℝ) :
    heteroGaussian (fun _ : Fin n ↦ ρ) = iidGaussian n ρ := by
  unfold heteroGaussian iidGaussian; rfl

/-! ### Stochastic and deterministic channel codes and operational parameters -/

/-- A (possibly stochastic) block code of block length `n` over message set `M`, where decoder
output `Sum.inr ()` denotes the unauthentic symbol `!`. -/
structure StochasticCode (M : Type*) [MeasurableSpace M] (n : ℕ) where
  /-- Stochastic encoder mapping each message `m` to a probability distribution on `ℝⁿ`. -/
  encoder : M → Measure (Fin n → ℝ)
  /-- Each codeword distribution is a probability measure. -/
  isProbabilityMeasure_encoder : ∀ m, IsProbabilityMeasure (encoder m)
  /-- Measurable decoder returning `Sum.inl m` or `Sum.inr ()` (`!`). -/
  decoder : (Fin n → ℝ) → M ⊕ Unit
  /-- Borel measurability of the decoder. -/
  measurable_decoder : Measurable decoder

scoped instance instIsProbabilityMeasureStochasticCodeEncoder {M : Type*} [MeasurableSpace M]
    {n : ℕ} (H : StochasticCode M n) (m : M) : IsProbabilityMeasure (H.encoder m) :=
  H.isProbabilityMeasure_encoder m

/-- A deterministic block code of block length `n` over message set `M`. -/
structure DeterministicCode (M : Type*) [MeasurableSpace M] (n : ℕ) where
  /-- Deterministic encoder mapping each message `m` to a codeword in `ℝⁿ`. -/
  encoder : M → (Fin n → ℝ)
  /-- Measurable deterministic decoder returning a message in `M`. -/
  decoder : (Fin n → ℝ) → M
  /-- Borel measurability of the decoder. -/
  measurable_decoder : Measurable decoder

/-- View a deterministic code as a stochastic code with Dirac codeword distributions and
authenticating decoder `Sum.inl ∘ H.decoder`. -/
def DeterministicCode.toStochasticCode {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) : StochasticCode M n where
  encoder m := Measure.dirac (H.encoder m)
  isProbabilityMeasure_encoder _ := inferInstance
  decoder y := Sum.inl (H.decoder y)
  measurable_decoder := measurable_inl.comp H.measurable_decoder

@[simp]
theorem DeterministicCode.toStochasticCode_encoder {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (m : M) :
    H.toStochasticCode.encoder m = Measure.dirac (H.encoder m) := by
  show H.toStochasticCode.encoder m = _; unfold DeterministicCode.toStochasticCode; rfl

@[simp]
theorem DeterministicCode.toStochasticCode_decoder {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (y : Fin n → ℝ) :
    H.toStochasticCode.decoder y = Sum.inl (H.decoder y) := by
  show H.toStochasticCode.decoder y = _; unfold DeterministicCode.toStochasticCode; rfl

/-- Code rate $r_{\mathcal{H}} = \frac{1}{n} \log |\mathcal{M}|$ in nats per channel use. -/
def codeRate {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (_H : StochasticCode M n) : ℝ :=
  Real.log (Fintype.card M : ℝ) / (n : ℝ)

theorem codeRate_def {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) :
    codeRate H = Real.log (Fintype.card M : ℝ) / (n : ℝ) := by
  show codeRate H = _; unfold codeRate; rfl

/-- Average per-symbol second-moment power of codeword `m` under stochastic code `H`. -/
def codewordPower {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (m : M) : ℝ :=
  (∑ i : Fin n, ∫ y : Fin n → ℝ, (y i) ^ 2 ∂(H.encoder m)) / (n : ℝ)

theorem codewordPower_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (m : M) :
    codewordPower H m = (∑ i : Fin n, ∫ y : Fin n → ℝ, (y i) ^ 2 ∂(H.encoder m)) / (n : ℝ) := by
  show codewordPower H m = _; unfold codewordPower; rfl

@[simp]
theorem codewordPower_deterministic {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (m : M) :
    codewordPower H.toStochasticCode m = (∑ i : Fin n, (H.encoder m i) ^ 2) / (n : ℝ) := by
  rw [codewordPower_def H.toStochasticCode m, H.toStochasticCode_encoder]
  simp

/-- Maximum average power constraint $\omega_{\mathcal{H}} = \max_{m \in \mathcal{M}}
\frac{1}{n} \sum_{i=1}^n \mathbb{E}[X_i^2(m)]$. -/
def codePower {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) : ℝ := by
  classical
  exact if _hM : Nonempty M then
    Finset.univ.sup' Finset.univ_nonempty (fun m ↦ codewordPower H m)
  else 0

theorem codePower_of_nonempty {M : Type*} [MeasurableSpace M] [Fintype M] [hM : Nonempty M] {n : ℕ}
    (H : StochasticCode M n) :
    codePower H = Finset.univ.sup' Finset.univ_nonempty (fun m ↦ codewordPower H m) := by
  classical
  show codePower H = _
  unfold codePower
  exact dite_eq_left_of_eq_true (eq_true hM)

theorem codewordPower_le_codePower {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) (m : M) :
    codewordPower H m ≤ codePower H := by
  have hM : Nonempty M := ⟨m⟩
  rw [codePower_of_nonempty]
  exact Finset.le_sup' (fun m' ↦ codewordPower H m') (Finset.mem_univ m)

/-- Arithmetic average decoding error probability $\varepsilon_{\mathcal{H}}(\rho_{\mathrm{Dec}})$
under additive white Gaussian noise of variance `ρDec` and zero adversarial injection. -/
def codeErrorProb {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) (ρDec : ℝ) : ℝ :=
  (∑ m : M, ((H.encoder m) ∗ iidGaussian n ρDec).real
    {y : Fin n → ℝ | H.decoder y ≠ Sum.inl m}) / (Fintype.card M : ℝ)

theorem codeErrorProb_def {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : StochasticCode M n) (ρDec : ℝ) :
    codeErrorProb H ρDec =
      (∑ m : M, ((H.encoder m) ∗ iidGaussian n ρDec).real
        {y : Fin n → ℝ | H.decoder y ≠ Sum.inl m}) / (Fintype.card M : ℝ) := by
  show codeErrorProb H ρDec = _; unfold codeErrorProb; rfl

/-- Joint product distribution of `(X(a), G_Adv, G_Dec)` for transmitted message `a`. -/
def channelNoiseJoint {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) (a : M) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (H.encoder a).prod ((iidGaussian n ρAdv).prod (iidGaussian n ρDec))

theorem channelNoiseJoint_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) (a : M) :
    channelNoiseJoint H ρDec ρAdv a =
      (H.encoder a).prod ((iidGaussian n ρAdv).prod (iidGaussian n ρDec)) := by
  show channelNoiseJoint H ρDec ρAdv a = _; unfold channelNoiseJoint; rfl

scoped instance instIsProbabilityMeasureChannelNoiseJoint {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) (a : M) :
    IsProbabilityMeasure (channelNoiseJoint H ρDec ρAdv a) := by
  unfold channelNoiseJoint
  infer_instance

/-- Probability that adversary strategy `Z` causes decoder `H.decoder` to output `Sum.inl b` when
message `a` was transmitted. -/
def adversarySuccessProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a b : M) : ℝ :=
  (channelNoiseJoint H ρDec ρAdv a).real
    {p | H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) = Sum.inl b}

theorem adversarySuccessProb_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a b : M) :
    adversarySuccessProb H ρDec ρAdv Z a b =
      (channelNoiseJoint H ρDec ρAdv a).real
        {p | H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) = Sum.inl b} := by
  show adversarySuccessProb H ρDec ρAdv Z a b = _; unfold adversarySuccessProb; rfl

/-- Probability that adversary strategy `Z` causes decoder `H.decoder` to output a message in
`M \ {a}` (neither `Sum.inl a` nor `Sum.inr ()`) when message `a` was transmitted. -/
def adversaryFalseAuthEventProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a : M) : ℝ :=
  (channelNoiseJoint H ρDec ρAdv a).real
    {p | H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∉
      ({Sum.inl a, Sum.inr ()} : Set (M ⊕ Unit))}

theorem adversaryFalseAuthEventProb_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ)
    (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a : M) :
    adversaryFalseAuthEventProb H ρDec ρAdv Z a =
      (channelNoiseJoint H ρDec ρAdv a).real
        {p | H.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∉
          ({Sum.inl a, Sum.inr ()} : Set (M ⊕ Unit))} := by
  show adversaryFalseAuthEventProb H ρDec ρAdv Z a = _; unfold adversaryFalseAuthEventProb; rfl

/-- Maximum probability of targeted false authentication
$\alpha^*_{\mathcal{H}}(\rho_{\mathrm{Dec}}, \rho_{\mathrm{Adv}})$. -/
def targetedFalseAuthProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a b : M),
    Measurable Z ∧ a ≠ b ∧ q = adversarySuccessProb H ρDec ρAdv Z a b}

theorem targetedFalseAuthProb_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    targetedFalseAuthProb H ρDec ρAdv =
      sSup {q : ℝ | ∃ (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a b : M),
        Measurable Z ∧ a ≠ b ∧ q = adversarySuccessProb H ρDec ρAdv Z a b} := by
  show targetedFalseAuthProb H ρDec ρAdv = _; unfold targetedFalseAuthProb; rfl

/-- Maximum probability of false authentication
$\alpha_{\mathcal{H}}(\rho_{\mathrm{Dec}}, \rho_{\mathrm{Adv}})$. -/
def falseAuthProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a : M),
    Measurable Z ∧ q = adversaryFalseAuthEventProb H ρDec ρAdv Z a}

theorem falseAuthProb_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : StochasticCode M n) (ρDec ρAdv : ℝ) :
    falseAuthProb H ρDec ρAdv =
      sSup {q : ℝ | ∃ (Z : (Fin n → ℝ) × M → (Fin n → ℝ)) (a : M),
        Measurable Z ∧ q = adversaryFalseAuthEventProb H ρDec ρAdv Z a} := by
  show falseAuthProb H ρDec ρAdv = _; unfold falseAuthProb; rfl

/-- Achievability of authenticated rate `r` under power constraint `ρ`, decoder noise `ρDec`,
and adversary noise `ρAdv`. -/
def IsAchievableAuthRate (ρ ρDec ρAdv r : ℝ) : Prop :=
  ∃ (M : ℕ → Type) (_ : ∀ n, MeasurableSpace (M n)) (_ : ∀ n, MeasurableSingletonClass (M n))
    (_ : ∀ n, Fintype (M n)) (_ : ∀ n, DecidableEq (M n))
    (_ : ∀ n, Nonempty (M n)) (H : ∀ n, StochasticCode (M n) n),
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ codePower (H n)) ∧
    (∀ᶠ n in Filter.atTop,
      ∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) ((H n).encoder m)) ∧
    Filter.limsup (fun n ↦ codePower (H n)) Filter.atTop ≤ ρ ∧
    r ≤ Filter.liminf (fun n ↦ codeRate (H n)) Filter.atTop ∧
    Filter.limsup (fun n ↦ codeErrorProb (H n) ρDec) Filter.atTop = 0 ∧
    Filter.limsup (fun n ↦ falseAuthProb (H n) ρDec ρAdv) Filter.atTop = 0

theorem isAchievableAuthRate_def (ρ ρDec ρAdv r : ℝ) :
    IsAchievableAuthRate ρ ρDec ρAdv r =
      ∃ (M : ℕ → Type) (_ : ∀ n, MeasurableSpace (M n)) (_ : ∀ n, MeasurableSingletonClass (M n))
        (_ : ∀ n, Fintype (M n)) (_ : ∀ n, DecidableEq (M n))
        (_ : ∀ n, Nonempty (M n)) (H : ∀ n, StochasticCode (M n) n),
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ codePower (H n)) ∧
        (∀ᶠ n in Filter.atTop,
          ∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) ((H n).encoder m)) ∧
        Filter.limsup (fun n ↦ codePower (H n)) Filter.atTop ≤ ρ ∧
        r ≤ Filter.liminf (fun n ↦ codeRate (H n)) Filter.atTop ∧
        Filter.limsup (fun n ↦ codeErrorProb (H n) ρDec) Filter.atTop = 0 ∧
        Filter.limsup (fun n ↦ falseAuthProb (H n) ρDec ρAdv) Filter.atTop = 0 := by
  unfold IsAchievableAuthRate; rfl

/-- Authenticated channel capacity $c(\rho, \rho_{\mathrm{Dec}}, \rho_{\mathrm{Adv}})$. -/
def authenticatedCapacity (ρ ρDec ρAdv : ℝ) : ℝ :=
  sSup {r : ℝ | IsAchievableAuthRate ρ ρDec ρAdv r}

theorem authenticatedCapacity_def (ρ ρDec ρAdv : ℝ) :
    authenticatedCapacity ρ ρDec ρAdv = sSup {r : ℝ | IsAchievableAuthRate ρ ρDec ρAdv r} := by
  unfold authenticatedCapacity; rfl

/-! ### Overlay codes -/

/-- Extended resource level set $\tilde{\mathcal{K}} = \mathcal{K} \cup \{1\}$. -/
def overlayExtendedLevels (K : Finset ℝ) : Finset ℝ :=
  insert 1 K

theorem overlayExtendedLevels_def (K : Finset ℝ) :
    overlayExtendedLevels K = insert 1 K := by
  unfold overlayExtendedLevels; rfl

/-- Coordinate block size $\ell = \lfloor n / |\tilde{\mathcal{K}}| \rfloor$ per level. -/
def overlayBlockSize (K : Finset ℝ) (n : ℕ) : ℕ :=
  n / (overlayExtendedLevels K).card

theorem overlayBlockSize_def (K : Finset ℝ) (n : ℕ) :
    overlayBlockSize K n = n / (overlayExtendedLevels K).card := by
  unfold overlayBlockSize; rfl

/-- Predicate stating that `f : M → Fin n → ℝ` is an `(r, K, γ)`-overlay code of block length
`n`. -/
structure IsOverlayCode {M : Type*} [Fintype M] {n : ℕ}
    (r : ℝ) (K : Finset ℝ) (γ : ℝ) (f : M → Fin n → ℝ) : Prop where
  /-- Every level in `K` lies in `[0, 1)`. -/
  subset_Ico : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1
  /-- Target rate `r` is positive. -/
  pos_rate : 0 < r
  /-- Overlap parameter `γ` satisfies `1 / 2 < γ`. -/
  half_lt_gamma : (1 / 2 : ℝ) < γ
  /-- Overlap parameter `γ` satisfies `γ < 1`. -/
  gamma_lt_one : γ < 1
  /-- Every coordinate of every codeword takes a value in `K ∪ {1}`. -/
  range_subset : ∀ m i, f m i ∈ overlayExtendedLevels K
  /-- Code rate is at least `r`. -/
  rate_ge : r ≤ Real.log (Fintype.card M : ℝ) / (n : ℝ)
  /-- Each level `k ∈ K` appears exactly `ℓ = ⌊n / |K ∪ {1}|⌋` times in every codeword. -/
  level_count : ∀ m (k : ℝ), k ∈ K →
    (Finset.univ.filter fun i : Fin n ↦ f m i = k).card = overlayBlockSize K n
  /-- For every pair of distinct messages `m ≠ m'`, some level `k ∈ K` has overlap at most `γ ℓ`
  and zero overlap with strictly smaller levels `j < k` in `K`. -/
  pairwise_overlap : ∀ m m', m ≠ m' → ∃ k ∈ K,
    ((Finset.univ.filter fun i : Fin n ↦ f m i = k ∧ f m' i = k).card : ℝ) ≤
      γ * (overlayBlockSize K n : ℝ) ∧
    ∀ j ∈ K, j < k → (Finset.univ.filter fun i : Fin n ↦ f m i = k ∧ f m' i = j).card = 0

/-- Uniform level set $\{0, (L+1)^{-1}, \dots, (L-1)(L+1)^{-1}\}$ of size `L` in `[0, 1)`. -/
def uniformOverlayLevels (L : ℕ) : Finset ℝ :=
  (Finset.range L).image fun j : ℕ ↦ (j : ℝ) / ((L + 1 : ℕ) : ℝ)

theorem uniformOverlayLevels_def (L : ℕ) :
    uniformOverlayLevels L =
      (Finset.range L).image fun j : ℕ ↦ (j : ℝ) / ((L + 1 : ℕ) : ℝ) := by
  unfold uniformOverlayLevels; rfl

/-- Uniform overlay code with `L` levels in `[0, 1)` (so `|\tilde{K}| = L + 1`). -/
def IsUniformOverlayCode {M : Type*} [Fintype M] {n : ℕ}
    (r : ℝ) (L : ℕ) (γ : ℝ) (f : M → Fin n → ℝ) : Prop :=
  IsOverlayCode r (uniformOverlayLevels L) γ f

theorem isUniformOverlayCode_def {M : Type*} [Fintype M] {n : ℕ}
    (r : ℝ) (L : ℕ) (γ : ℝ) (f : M → Fin n → ℝ) :
    IsUniformOverlayCode r L γ f = IsOverlayCode r (uniformOverlayLevels L) γ f := by
  unfold IsUniformOverlayCode; rfl

/-! ### Code Modifications 1 and 2 -/

/-- Modified stochastic encoder $\mathbf{X}'(m) = \mathbf{x}(m) + \mathbf{t}(m) +
\mathbf{f}(m) \cdot \mathbf{G}_{\Delta}$ from Code Modification 1. -/
def addNoiseEncoder {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDelta : ℝ) (f t : M → Fin n → ℝ) (m : M) :
    Measure (Fin n → ℝ) :=
  (heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).map fun g i ↦ H.encoder m i + t m i + g i

theorem addNoiseEncoder_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDelta : ℝ) (f t : M → Fin n → ℝ) (m : M) :
    addNoiseEncoder H ρDelta f t m =
      (heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).map
        fun g i ↦ H.encoder m i + t m i + g i := by
  show addNoiseEncoder H ρDelta f t m = _; unfold addNoiseEncoder; rfl

scoped instance instIsProbabilityMeasureAddNoiseEncoder {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDelta : ℝ) (f t : M → Fin n → ℝ) (m : M) :
    IsProbabilityMeasure (addNoiseEncoder H ρDelta f t m) := by
  unfold addNoiseEncoder
  refine isProbabilityMeasure_iff.mpr ?_
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Statistical detector acceptance predicate checking whether the normalized residual energy on
each level set $\mathcal{I}_k(\hat m(\mathbf{y}))$ is at most $\ell(1 + \delta)$. -/
def addNoiseDetector {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ k ∈ K,
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k),
      (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (k ^ 2 * ρDelta + ρDec)) ≤
    (overlayBlockSize K n : ℝ) * (1 + δ)

theorem addNoiseDetector_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) :
    addNoiseDetector H ρDec ρDelta δ K f t y =
      (∀ k ∈ K,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k),
          (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (k ^ 2 * ρDelta + ρDec)) ≤
        (overlayBlockSize K n : ℝ) * (1 + δ)) := by
  show addNoiseDetector H ρDec ρDelta δ K f t y = _; unfold addNoiseDetector; rfl

/-- Modified decoder $\hat m'(\mathbf{y})$ from Code Modification 1. -/
def addNoiseDecoder {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) : M ⊕ Unit := by
  classical
  exact if addNoiseDetector H ρDec ρDelta δ K f t y then Sum.inl (H.decoder y) else Sum.inr ()

theorem addNoiseDecoder_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) :
    addNoiseDecoder H ρDec ρDelta δ K f t y =
      let _ := Classical.propDecidable
      if addNoiseDetector H ρDec ρDelta δ K f t y then Sum.inl (H.decoder y) else Sum.inr () := by
  classical
  unfold addNoiseDecoder; rfl

theorem addNoiseDecoder_of_pos {M : Type*} [MeasurableSpace M] {n : ℕ}
    {H : DeterministicCode M n} {ρDec ρDelta δ : ℝ} {K : Finset ℝ}
    {f t : M → Fin n → ℝ} {y : Fin n → ℝ}
    (h : addNoiseDetector H ρDec ρDelta δ K f t y) :
    addNoiseDecoder H ρDec ρDelta δ K f t y = Sum.inl (H.decoder y) := by
  classical
  unfold addNoiseDecoder
  split_ifs
  rfl

theorem addNoiseDecoder_of_neg {M : Type*} [MeasurableSpace M] {n : ℕ}
    {H : DeterministicCode M n} {ρDec ρDelta δ : ℝ} {K : Finset ℝ}
    {f t : M → Fin n → ℝ} {y : Fin n → ℝ}
    (h : ¬ addNoiseDetector H ρDec ρDelta δ K f t y) :
    addNoiseDecoder H ρDec ρDelta δ K f t y = Sum.inr () := by
  classical
  unfold addNoiseDecoder
  split_ifs
  rfl

theorem measurable_addNoiseDecoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Finite M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    Measurable (addNoiseDecoder H ρDec ρDelta δ K f t) := by
  classical
  unfold addNoiseDecoder addNoiseDetector
  have hmeas_dec : Measurable H.decoder := H.measurable_decoder
  refine Measurable.ite ?_ (measurable_inl.comp hmeas_dec) measurable_const
  have hset :
      {y : Fin n → ℝ |
        ∀ k ∈ K,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k),
            (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (k ^ 2 * ρDelta + ρDec) ≤
          (overlayBlockSize K n : ℝ) * (1 + δ)} =
      ⋂ k : K, {y : Fin n → ℝ |
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k.1),
          (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (k.1 ^ 2 * ρDelta + ρDec) ≤
        (overlayBlockSize K n : ℝ) * (1 + δ)} := by
    ext y; simp
  rw [hset]
  refine MeasurableSet.iInter fun k ↦ ?_
  refine measurableSet_le ?_ measurable_const
  simp only [Finset.sum_filter]
  refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact hmeas_dec (Set.toFinite {m : M | f m i = k.1}).measurableSet
  · have h1 : Measurable fun y : Fin n → ℝ ↦ y i := measurable_pi_apply i
    have h2 : Measurable fun y : Fin n → ℝ ↦ t (H.decoder y) i :=
      (measurable_of_finite (f := fun m : M ↦ t m i)).comp hmeas_dec
    have h3 : Measurable fun y : Fin n → ℝ ↦ H.encoder (H.decoder y) i :=
      (measurable_of_finite (f := fun m : M ↦ H.encoder m i)).comp hmeas_dec
    exact ((h1.sub h2).sub h3).pow_const 2 |>.div_const _

/-- Modified code $\mathcal{J} = (\mathbf{X}', \hat m')$ produced by Code Modification 1. -/
def addNoiseCode {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Finite M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) : StochasticCode M n where
  encoder := addNoiseEncoder H ρDelta f t
  isProbabilityMeasure_encoder _ := inferInstance
  decoder := addNoiseDecoder H ρDec ρDelta δ K f t
  measurable_decoder := measurable_addNoiseDecoder H ρDec ρDelta δ K f t

@[simp]
theorem addNoiseCode_encoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Finite M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    (addNoiseCode H ρDec ρDelta δ K f t).encoder = addNoiseEncoder H ρDelta f t := by
  show (addNoiseCode H ρDec ρDelta δ K f t).encoder = _; unfold addNoiseCode; rfl

@[simp]
theorem addNoiseCode_decoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Finite M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    (addNoiseCode H ρDec ρDelta δ K f t).decoder = addNoiseDecoder H ρDec ρDelta δ K f t := by
  show (addNoiseCode H ρDec ρDelta δ K f t).decoder = _; unfold addNoiseCode; rfl

/-- Joint Gaussian distribution over the random shift vectors $\mathbf{T}(m)_i \sim
\mathcal{N}(0, (1 - f_i^2(m)) \rho_\Delta)$ in Code Modification 1. -/
def addNoiseShiftMeasure (M : Type*) [Fintype M] (n : ℕ) (ρDelta : ℝ)
    (f : M → Fin n → ℝ) : Measure (M → Fin n → ℝ) :=
  Measure.pi fun m : M ↦ Measure.pi fun i : Fin n ↦
    gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal

theorem addNoiseShiftMeasure_def (M : Type*) [Fintype M] (n : ℕ) (ρDelta : ℝ)
    (f : M → Fin n → ℝ) :
    addNoiseShiftMeasure M n ρDelta f =
      Measure.pi fun m : M ↦ Measure.pi fun i : Fin n ↦
        gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal := by
  unfold addNoiseShiftMeasure; rfl

scoped instance instIsProbabilityMeasureAddNoiseShiftMeasure (M : Type*) [Fintype M] (n : ℕ)
    (ρDelta : ℝ) (f : M → Fin n → ℝ) :
    IsProbabilityMeasure (addNoiseShiftMeasure M n ρDelta f) := by
  unfold addNoiseShiftMeasure
  infer_instance

/-- Next higher level $d_k = \min\{d \in \tilde{\mathcal{K}} \mid d > k\}$ (defaulting to `1`
when no strictly larger element exists). -/
def overlayNextLevel (K : Finset ℝ) (k : ℝ) : ℝ := by
  classical
  let S := (overlayExtendedLevels K).filter fun d ↦ k < d
  exact if hS : S.Nonempty then S.min' hS else 1

theorem overlayNextLevel_eq_min' (K : Finset ℝ) (k : ℝ)
    (hS : ((overlayExtendedLevels K).filter fun d ↦ k < d).Nonempty) :
    overlayNextLevel K k = ((overlayExtendedLevels K).filter fun d ↦ k < d).min' hS := by
  classical
  unfold overlayNextLevel
  dsimp only
  split_ifs
  congr 1

theorem overlayNextLevel_eq_one (K : Finset ℝ) (k : ℝ)
    (hS : ¬ ((overlayExtendedLevels K).filter fun d ↦ k < d).Nonempty) :
    overlayNextLevel K k = 1 := by
  classical
  unfold overlayNextLevel
  dsimp only
  split_ifs
  rfl

/-- Residual conditional variance $\tau^\star(a) = \frac{a^2 \rho_\Delta \rho_{\mathrm{Adv}}}{a^2
\rho_\Delta + \rho_{\mathrm{Adv}}} + \rho_{\mathrm{Dec}}$ at the decoder after optimal MMSE
adversary estimation. -/
def residualAdvVar (ρDec ρDelta ρAdv a : ℝ) : ℝ :=
  a ^ 2 * ρDelta * ρAdv / (a ^ 2 * ρDelta + ρAdv) + ρDec

theorem residualAdvVar_def (ρDec ρDelta ρAdv a : ℝ) :
    residualAdvVar ρDec ρDelta ρAdv a =
      a ^ 2 * ρDelta * ρAdv / (a ^ 2 * ρDelta + ρAdv) + ρDec := by
  unfold residualAdvVar; rfl

/-- Exponent parameter $\lambda$ governing targeted and untargeted false authentication decay. -/
def targetedAuthExponentParam (ρDec ρDelta ρAdv δ : ℝ) (K : Finset ℝ) (γ : ℝ) : ℝ := by
  classical
  let terms := K.image fun k ↦
    1 - (1 + δ) * (k ^ 2 * ρDelta + ρDec) /
      (γ * residualAdvVar ρDec ρDelta ρAdv k +
        (1 - γ) * residualAdvVar ρDec ρDelta ρAdv (overlayNextLevel K k))
  exact if hT : terms.Nonempty then max 0 (terms.min' hT) else 0

theorem targetedAuthExponentParam_eq_max_min' (ρDec ρDelta ρAdv δ : ℝ) (K : Finset ℝ) (γ : ℝ)
    (hK : K.Nonempty) :
    targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ =
      max 0 ((K.image fun k ↦
        1 - (1 + δ) * (k ^ 2 * ρDelta + ρDec) /
          (γ * residualAdvVar ρDec ρDelta ρAdv k +
            (1 - γ) * residualAdvVar ρDec ρDelta ρAdv (overlayNextLevel K k))).min'
        (Finset.Nonempty.image hK fun k ↦
          1 - (1 + δ) * (k ^ 2 * ρDelta + ρDec) /
            (γ * residualAdvVar ρDec ρDelta ρAdv k +
              (1 - γ) * residualAdvVar ρDec ρDelta ρAdv (overlayNextLevel K k)))) := by
  classical
  unfold targetedAuthExponentParam
  dsimp only
  have hT := Finset.Nonempty.image hK fun k ↦
    1 - (1 + δ) * (k ^ 2 * ρDelta + ρDec) /
      (γ * residualAdvVar ρDec ρDelta ρAdv k +
        (1 - γ) * residualAdvVar ρDec ρDelta ρAdv (overlayNextLevel K k))
  split_ifs
  congr 1

theorem targetedAuthExponentParam_eq_zero_of_empty (ρDec ρDelta ρAdv δ : ℝ) (γ : ℝ) :
    targetedAuthExponentParam ρDec ρDelta ρAdv δ ∅ γ = 0 := by
  classical
  unfold targetedAuthExponentParam
  simp

/-- Truncation radius $\theta$ used in the proof of Code Modification 2. -/
def decimationGridBound (ωH rH ρDec ρDelta δ lam : ℝ) (n : ℕ) : ℝ :=
  max 1 (Real.sqrt (3 * (n : ℝ) *
    (ωH + (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH))))

theorem decimationGridBound_def (ωH rH ρDec ρDelta δ lam : ℝ) (n : ℕ) :
    decimationGridBound ωH rH ρDec ρDelta δ lam n =
      max 1 (Real.sqrt (3 * (n : ℝ) *
        (ωH + (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH)))) := by
  unfold decimationGridBound; rfl

/-- Target decimated rate $r^\ddagger$ in Code Modification 2. -/
def decimatedTargetRate (rH γ lam θ : ℝ) (K : Finset ℝ) (n : ℕ) : ℝ :=
  (1 - ((n : ℝ))⁻¹) * rH -
    (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
    (2 + Real.log (2 * θ)) / (n : ℝ)

theorem decimatedTargetRate_def (rH γ lam θ : ℝ) (K : Finset ℝ) (n : ℕ) :
    decimatedTargetRate rH γ lam θ K n =
      (1 - ((n : ℝ))⁻¹) * rH -
        (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
        (2 + Real.log (2 * θ)) / (n : ℝ) := by
  unfold decimatedTargetRate; rfl

/-- Target decimated message set size $\lfloor \exp(n r^\ddagger) \rfloor$. -/
def decimatedSize (rDagger : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (Real.exp ((n : ℝ) * rDagger))

theorem decimatedSize_def (rDagger : ℝ) (n : ℕ) :
    decimatedSize rDagger n = Nat.floor (Real.exp ((n : ℝ) * rDagger)) := by
  unfold decimatedSize; rfl

/-- Modified code $\mathcal{J} = (\mathbf{X}^\ddagger, \hat m^\ddagger)$ restricted to a
decimated subset $\mathcal{M}^\ddagger \subseteq \mathcal{M}$ in Code Modification 2. -/
def decimateCode {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (MDagger : Finset M) : StochasticCode MDagger n where
  encoder m := addNoiseEncoder H ρDelta f t m.1
  isProbabilityMeasure_encoder _ := inferInstance
  decoder y :=
    match addNoiseDecoder H ρDec ρDelta δ K f t y with
    | Sum.inr () => Sum.inr ()
    | Sum.inl m => if hm : m ∈ MDagger then Sum.inl ⟨m, hm⟩ else Sum.inr ()
  measurable_decoder := by
    have hdec := measurable_addNoiseDecoder H ρDec ρDelta δ K f t
    have hg : Measurable (fun z : M ⊕ Unit ↦
        match z with
        | Sum.inr () => (Sum.inr () : MDagger ⊕ Unit)
        | Sum.inl m => if hm : m ∈ MDagger then Sum.inl ⟨m, hm⟩ else Sum.inr ()) := by
      refine Measurable.sumElim ?_ measurable_const
      refine Measurable.dite (β := MDagger ⊕ Unit) (s := (MDagger : Set M))
        ((measurable_inl (α := MDagger) (β := Unit)).comp measurable_id)
        measurable_const MDagger.measurableSet
    exact hg.comp hdec

@[simp]
theorem decimateCode_encoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (MDagger : Finset M) (m : MDagger) :
    (decimateCode H ρDec ρDelta δ K f t MDagger).encoder m = addNoiseEncoder H ρDelta f t m.1 := by
  show (decimateCode H ρDec ρDelta δ K f t MDagger).encoder m = _; unfold decimateCode; rfl

@[simp]
theorem decimateCode_decoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (MDagger : Finset M) (y : Fin n → ℝ) :
    (decimateCode H ρDec ρDelta δ K f t MDagger).decoder y =
      match addNoiseDecoder H ρDec ρDelta δ K f t y with
      | Sum.inr () => Sum.inr ()
      | Sum.inl m => if hm : m ∈ MDagger then Sum.inl ⟨m, hm⟩ else Sum.inr () := by
  show (decimateCode H ρDec ρDelta δ K f t MDagger).decoder y = _; unfold decimateCode; rfl

end Papers.arxiv_2111_06386

end
