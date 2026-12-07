module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, Ueli Maurer, João Ribeiro,
   "Effects of Quantization on the Multiple-Round Secret-Key Capacity", arXiv:2105.01350 (v3),
   https://arxiv.org/abs/2105.01350. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Satellite BPSK+AWGN Source Model and One-Bit Uniform Quantizer

This module formalizes the satellite secret-key (SK) agreement BPSK+AWGN source model,
one-bit uniform quantizer, Gaussian-to-BSC crossover probabilities `ε` and `γ`, single-letter
joint quantized distribution, and bit-scaled entropy and conditional mutual information for
Günlü, Maurer, and Ribeiro (`arXiv:2105.01350v3`, Section II and Section III), proved under
standard Lean axioms.

## Main declarations

- `bpskSymbol`, `quantizeBit`, `quantize`, `quantizeVec`: BPSK modulation (`±w`) and one-bit
  uniform quantizer (`w · sgn(x)` on `x ≠ 0`).
- `satelliteCondMeasure`, `satelliteSingleMeasure`, `satelliteBlockMeasure`: Single-letter and
  `n`-letter i.i.d. BPSK+AWGN source measures on `(R, X, Y, Z)` with variances `(Q, Q, 1)`,
  together with `satelliteSingleMeasure_eq_map_add`.
- `aliceCrossover`, `eveCrossover`, `bscProb`, `satelliteSingleMeasure_real_quantized`: Exact
  Gaussian-to-BSC crossover probabilities `ε`, `γ` (Eqs. (6)–(7)) and exact single-letter
  joint probability mass of `(X_q, Y_q, Z_q)`.
- `shannonEntropyBits`, `condEntropyBits`, `condMutualInfoBits`: Base-2 (`log_2`) discrete
  Shannon entropy, conditional entropy, and conditional mutual information.

## Source correspondence

- `arXiv:2105.01350v3`, Section II (Fig. 1 ``), Section III
  (``, Eqs. (6)–(7)).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### 1. BPSK Satellite Source and One-Bit Uniform Quantizer -/

/-- BPSK antipodal symbol associated to a bit `r : Bool`: `+w` for `true` and `-w` for `false`. -/
def bpskSymbol (w : ℝ) (r : Bool) : ℝ :=
  if r then w else -w

lemma bpskSymbol_def (w : ℝ) (r : Bool) : bpskSymbol w r = if r then w else -w := by rfl

@[simp] lemma bpskSymbol_true (w : ℝ) : bpskSymbol w true = w := by rfl

@[simp] lemma bpskSymbol_false (w : ℝ) : bpskSymbol w false = -w := by rfl

/-- One-bit uniform quantizer bit: `true` for nonnegative observations, `false` for negative. -/
noncomputable def quantizeBit (x : ℝ) : Bool :=
  decide (0 ≤ x)

lemma quantizeBit_def (x : ℝ) : quantizeBit x = decide (0 ≤ x) := by rfl

@[simp] lemma quantizeBit_eq_true_iff (x : ℝ) : quantizeBit x = true ↔ 0 ≤ x := by
  simp [quantizeBit]

@[simp] lemma quantizeBit_eq_false_iff (x : ℝ) : quantizeBit x = false ↔ x < 0 := by
  simp [quantizeBit]

/-- Measurability of `quantizeBit`. -/
theorem measurable_quantizeBit : Measurable quantizeBit := by
  have h : quantizeBit = fun x : ℝ ↦ if x ∈ Set.Ici (0 : ℝ) then true else false := by
    ext x; simp [quantizeBit]
  rw [h]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Real-valued one-bit uniform quantizer taking values in `{-w, +w}`. -/
noncomputable def quantize (w x : ℝ) : ℝ :=
  bpskSymbol w (quantizeBit x)

lemma quantize_def (w x : ℝ) : quantize w x = bpskSymbol w (quantizeBit x) := by rfl

/-- For every nonzero real observation `x`, `quantize w x = w * Real.sign x`. -/
theorem quantize_eq_mul_sign {w x : ℝ} (hx : x ≠ 0) : quantize w x = w * Real.sign x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hq : quantizeBit x = false := (quantizeBit_eq_false_iff x).mpr hlt
    rw [quantize_def, hq, bpskSymbol_false, Real.sign_of_neg hlt]
    ring
  · have hq : quantizeBit x = true := (quantizeBit_eq_true_iff x).mpr (le_of_lt hgt)
    rw [quantize_def, hq, bpskSymbol_true, Real.sign_of_pos hgt]
    ring

/-- Coordinatewise one-bit uniform quantizer on `n`-dimensional real vectors. -/
noncomputable def quantizeVec {n : ℕ} (v : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ quantizeBit (v i)

lemma quantizeVec_def {n : ℕ} (v : Fin n → ℝ) :
    quantizeVec v = fun i ↦ quantizeBit (v i) := by rfl

@[simp] lemma quantizeVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    quantizeVec v i = quantizeBit (v i) := by rfl

/-- Measurability of `quantizeVec`. -/
theorem measurable_quantizeVec {n : ℕ} : Measurable (quantizeVec (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_quantizeBit.comp (measurable_pi_apply i)

/-! ### 2. Single-Letter and Block Satellite AWGN Measures -/

/-- Conditional distribution of `(X, Y, Z)` given the satellite bit `r : Bool`: three independent
Gaussian measurements with mean `bpskSymbol w r` and variances `(Q, Q, 1)`. -/
noncomputable def satelliteCondMeasure (w Q : ℝ) (r : Bool) : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal (bpskSymbol w r) Q.toNNReal).prod
    ((gaussianReal (bpskSymbol w r) Q.toNNReal).prod
      (gaussianReal (bpskSymbol w r) 1))

lemma satelliteCondMeasure_def (w Q : ℝ) (r : Bool) :
    satelliteCondMeasure w Q r =
      (gaussianReal (bpskSymbol w r) Q.toNNReal).prod
        ((gaussianReal (bpskSymbol w r) Q.toNNReal).prod
          (gaussianReal (bpskSymbol w r) 1)) := by rfl

/-- `satelliteCondMeasure w Q r` is a probability measure. -/
instance instIsProbabilityMeasureSatelliteCondMeasure (w Q : ℝ) (r : Bool) :
    IsProbabilityMeasure (satelliteCondMeasure w Q r) := by
  unfold satelliteCondMeasure; infer_instance

/-- Single-letter joint distribution of `(R, X, Y, Z)` in the satellite BPSK+AWGN model, with
uniform `R ∈ {false, true}` (`-w, +w`) and conditionally independent AWGN channels of variances
`(Q, Q, 1)`. -/
noncomputable def satelliteSingleMeasure (w Q : ℝ) : Measure (Bool × ℝ × ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • ((Measure.dirac true).prod (satelliteCondMeasure w Q true)) +
  (2⁻¹ : ℝ≥0∞) • ((Measure.dirac false).prod (satelliteCondMeasure w Q false))

lemma satelliteSingleMeasure_def (w Q : ℝ) :
    satelliteSingleMeasure w Q =
      (2⁻¹ : ℝ≥0∞) • ((Measure.dirac true).prod (satelliteCondMeasure w Q true)) +
      (2⁻¹ : ℝ≥0∞) • ((Measure.dirac false).prod (satelliteCondMeasure w Q false)) := by rfl

/-- `satelliteSingleMeasure w Q` is a probability measure. -/
instance instIsProbabilityMeasureSatelliteSingleMeasure (w Q : ℝ) :
    IsProbabilityMeasure (satelliteSingleMeasure w Q) := by
  refine ⟨?_⟩
  rw [satelliteSingleMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma prod_smul_left_nnreal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0) (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (c • μ).prod ν = (c : ℝ≥0∞) • (μ.prod ν) := by
  ext s hs
  rw [smul_apply, Measure.prod_apply hs, Measure.prod_apply hs, smul_eq_mul]
  have hsmul : c • μ = (c : ℝ≥0∞) • μ := rfl
  rw [hsmul, lintegral_smul_measure, smul_eq_mul]

/-- Equivalence of `satelliteSingleMeasure w Q` with the additive-noise pushforward
`(r, nA, nB, nE) ↦ (r, bpskSymbol w r + nA, bpskSymbol w r + nB, bpskSymbol w r + nE)`
of independent uniform `R` and zero-mean Gaussian noises `(N_A, N_B, N_E)`. -/
theorem satelliteSingleMeasure_eq_map_add (w Q : ℝ) :
    satelliteSingleMeasure w Q =
      (uniformBoolMeasure.prod
        ((gaussianReal 0 Q.toNNReal).prod
          ((gaussianReal 0 Q.toNNReal).prod (gaussianReal 0 1)))).map
        (fun p : Bool × ℝ × ℝ × ℝ ↦
          (p.1, bpskSymbol w p.1 + p.2.1, bpskSymbol w p.1 + p.2.2.1,
            bpskSymbol w p.1 + p.2.2.2)) := by
  have hmeas : Measurable (fun p : Bool × ℝ × ℝ × ℝ ↦
      (p.1, bpskSymbol w p.1 + p.2.1, bpskSymbol w p.1 + p.2.2.1,
        bpskSymbol w p.1 + p.2.2.2)) := by
    refine measurable_fst.prodMk ?_
    have hbpsk : Measurable (fun p : Bool × ℝ × ℝ × ℝ ↦ bpskSymbol w p.1) :=
      (measurable_of_countable (bpskSymbol w)).comp measurable_fst
    exact (hbpsk.add (measurable_fst.comp measurable_snd)).prodMk
      ((hbpsk.add (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (hbpsk.add (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hadd : ∀ (r : Bool),
      ((Measure.dirac r).prod
        ((gaussianReal 0 Q.toNNReal).prod
          ((gaussianReal 0 Q.toNNReal).prod (gaussianReal 0 1)))).map
        (fun p : Bool × ℝ × ℝ × ℝ ↦
          (p.1, bpskSymbol w p.1 + p.2.1, bpskSymbol w p.1 + p.2.2.1,
            bpskSymbol w p.1 + p.2.2.2)) =
      (Measure.dirac r).prod (satelliteCondMeasure w Q r) := by
    intro r
    have hprod_map : ∀ (μ₁ : Measure ℝ) (μ₂ : Measure ℝ) (μ₃ : Measure ℝ)
        [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] (c : ℝ),
        (μ₁.prod (μ₂.prod μ₃)).map
          (Prod.map (fun x : ℝ ↦ c + x) (Prod.map (fun x : ℝ ↦ c + x) (fun x : ℝ ↦ c + x))) =
        (μ₁.map (fun x ↦ c + x)).prod
          ((μ₂.map (fun x ↦ c + x)).prod (μ₃.map (fun x ↦ c + x))) := by
      intro μ₁ μ₂ μ₃ _ _ _ c
      have hm : Measurable (fun x : ℝ ↦ c + x) := measurable_const_add c
      have hm2 : Measurable (Prod.map (fun x : ℝ ↦ c + x) (fun x : ℝ ↦ c + x)) := hm.prodMap hm
      rw [← Measure.map_prod_map μ₁ (μ₂.prod μ₃) hm hm2, ← Measure.map_prod_map μ₂ μ₃ hm hm]
    have h1 : (gaussianReal 0 Q.toNNReal).map (fun x ↦ bpskSymbol w r + x) =
        gaussianReal (bpskSymbol w r) Q.toNNReal := by
      simpa using (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := Q.toNNReal) (bpskSymbol w r))
    have h2 : (gaussianReal 0 1).map (fun x ↦ bpskSymbol w r + x) =
        gaussianReal (bpskSymbol w r) 1 := by
      simpa using (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (bpskSymbol w r))
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.prod_apply hs]
    simp only [lintegral_dirac]
    have hpre_eq : Prod.mk r ⁻¹' ((fun p : Bool × ℝ × ℝ × ℝ ↦
        (p.1, bpskSymbol w p.1 + p.2.1, bpskSymbol w p.1 + p.2.2.1,
          bpskSymbol w p.1 + p.2.2.2)) ⁻¹' s) =
        (Prod.map (fun x : ℝ ↦ bpskSymbol w r + x)
          (Prod.map (fun x : ℝ ↦ bpskSymbol w r + x) (fun x : ℝ ↦ bpskSymbol w r + x))) ⁻¹'
          (Prod.mk r ⁻¹' s) := rfl
    rw [hpre_eq]
    have hmeas3 : Measurable (Prod.map (fun x : ℝ ↦ bpskSymbol w r + x)
        (Prod.map (fun x : ℝ ↦ bpskSymbol w r + x) (fun x : ℝ ↦ bpskSymbol w r + x))) :=
      (measurable_const_add _).prodMap ((measurable_const_add _).prodMap (measurable_const_add _))
    rw [← Measure.map_apply hmeas3 (measurable_prodMk_left hs), hprod_map, h1, h2,
      satelliteCondMeasure_def]
  rw [uniformBoolMeasure_def, Measure.add_prod, prod_smul_left_nnreal, prod_smul_left_nnreal,
    Measure.map_add _ _ hmeas, Measure.map_smul, Measure.map_smul]
  · have hcast : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by simp
    rw [hcast, hadd false, hadd true, add_comm, satelliteSingleMeasure_def]
  · exact hmeas.aemeasurable
  · exact hmeas.aemeasurable

/-- `n`-letter i.i.d. satellite BPSK+AWGN source measure on `Fin n → Bool × ℝ × ℝ × ℝ`. -/
noncomputable def satelliteBlockMeasure (n : ℕ) (w Q : ℝ) :
    Measure (Fin n → Bool × ℝ × ℝ × ℝ) :=
  Measure.pi fun _ : Fin n ↦ satelliteSingleMeasure w Q

lemma satelliteBlockMeasure_def (n : ℕ) (w Q : ℝ) :
    satelliteBlockMeasure n w Q = Measure.pi fun _ : Fin n ↦ satelliteSingleMeasure w Q := by rfl

/-- `satelliteBlockMeasure n w Q` is a probability measure. -/
instance instIsProbabilityMeasureSatelliteBlockMeasure (n : ℕ) (w Q : ℝ) :
    IsProbabilityMeasure (satelliteBlockMeasure n w Q) := by
  unfold satelliteBlockMeasure; infer_instance

/-! ### 3. Single-Letter and Block Projections -/

/-- Single-letter satellite bit `R`. -/
def singleR (ω : Bool × ℝ × ℝ × ℝ) : Bool := ω.1

/-- Single-letter Alice Gaussian observation `X`. -/
def singleX (ω : Bool × ℝ × ℝ × ℝ) : ℝ := ω.2.1

/-- Single-letter Bob Gaussian observation `Y`. -/
def singleY (ω : Bool × ℝ × ℝ × ℝ) : ℝ := ω.2.2.1

/-- Single-letter Eve Gaussian observation `Z`. -/
def singleZ (ω : Bool × ℝ × ℝ × ℝ) : ℝ := ω.2.2.2

/-- Single-letter quantized Alice observation `X_q` (encoded in `Bool`). -/
noncomputable def singleXq (ω : Bool × ℝ × ℝ × ℝ) : Bool := quantizeBit ω.2.1

/-- Single-letter quantized Bob observation `Y_q` (encoded in `Bool`). -/
noncomputable def singleYq (ω : Bool × ℝ × ℝ × ℝ) : Bool := quantizeBit ω.2.2.1

/-- Single-letter quantized Eve observation `Z_q` (encoded in `Bool`). -/
noncomputable def singleZq (ω : Bool × ℝ × ℝ × ℝ) : Bool := quantizeBit ω.2.2.2

@[simp] lemma singleR_apply (ω : Bool × ℝ × ℝ × ℝ) : singleR ω = ω.1 := by rfl
@[simp] lemma singleX_apply (ω : Bool × ℝ × ℝ × ℝ) : singleX ω = ω.2.1 := by rfl
@[simp] lemma singleY_apply (ω : Bool × ℝ × ℝ × ℝ) : singleY ω = ω.2.2.1 := by rfl
@[simp] lemma singleZ_apply (ω : Bool × ℝ × ℝ × ℝ) : singleZ ω = ω.2.2.2 := by rfl
@[simp] lemma singleXq_apply (ω : Bool × ℝ × ℝ × ℝ) : singleXq ω = quantizeBit ω.2.1 := by rfl
@[simp] lemma singleYq_apply (ω : Bool × ℝ × ℝ × ℝ) : singleYq ω = quantizeBit ω.2.2.1 := by rfl
@[simp] lemma singleZq_apply (ω : Bool × ℝ × ℝ × ℝ) : singleZq ω = quantizeBit ω.2.2.2 := by rfl

lemma measurable_singleR : Measurable singleR := measurable_fst
lemma measurable_singleX : Measurable singleX := measurable_fst.comp measurable_snd
lemma measurable_singleY : Measurable singleY :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
lemma measurable_singleZ : Measurable singleZ :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)
lemma measurable_singleXq : Measurable singleXq := measurable_quantizeBit.comp measurable_singleX
lemma measurable_singleYq : Measurable singleYq := measurable_quantizeBit.comp measurable_singleY
lemma measurable_singleZq : Measurable singleZq := measurable_quantizeBit.comp measurable_singleZ

/-- Block satellite bits `R^n`. -/
def sourceR {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → Bool := fun i ↦ singleR (ω i)

/-- Block Alice Gaussian observations `X^n`. -/
def sourceX {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → ℝ := fun i ↦ singleX (ω i)

/-- Block Bob Gaussian observations `Y^n`. -/
def sourceY {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → ℝ := fun i ↦ singleY (ω i)

/-- Block Eve Gaussian observations `Z^n`. -/
def sourceZ {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → ℝ := fun i ↦ singleZ (ω i)

/-- Block quantized Alice observations `X_q^n`. -/
noncomputable def sourceXq {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → Bool :=
  fun i ↦ singleXq (ω i)

/-- Block quantized Bob observations `Y_q^n`. -/
noncomputable def sourceYq {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → Bool :=
  fun i ↦ singleYq (ω i)

/-- Block quantized Eve observations `Z_q^n`. -/
noncomputable def sourceZq {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) : Fin n → Bool :=
  fun i ↦ singleZq (ω i)

@[simp] lemma sourceR_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceR ω i = singleR (ω i) := by rfl
@[simp] lemma sourceX_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceX ω i = singleX (ω i) := by rfl
@[simp] lemma sourceY_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceY ω i = singleY (ω i) := by rfl
@[simp] lemma sourceZ_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceZ ω i = singleZ (ω i) := by rfl
@[simp] lemma sourceXq_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceXq ω i = singleXq (ω i) := by rfl
@[simp] lemma sourceYq_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceYq ω i = singleYq (ω i) := by rfl
@[simp] lemma sourceZq_apply {n : ℕ} (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) :
    sourceZq ω i = singleZq (ω i) := by rfl

lemma sourceZq_eq_quantizeVec_comp {n : ℕ} :
    (sourceZq (n := n)) = quantizeVec ∘ sourceZ := by rfl

lemma measurable_sourceR {n : ℕ} : Measurable (sourceR (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleR.comp (measurable_pi_apply i)
lemma measurable_sourceX {n : ℕ} : Measurable (sourceX (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleX.comp (measurable_pi_apply i)
lemma measurable_sourceY {n : ℕ} : Measurable (sourceY (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleY.comp (measurable_pi_apply i)
lemma measurable_sourceZ {n : ℕ} : Measurable (sourceZ (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleZ.comp (measurable_pi_apply i)
lemma measurable_sourceXq {n : ℕ} : Measurable (sourceXq (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleXq.comp (measurable_pi_apply i)
lemma measurable_sourceYq {n : ℕ} : Measurable (sourceYq (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleYq.comp (measurable_pi_apply i)
lemma measurable_sourceZq {n : ℕ} : Measurable (sourceZq (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_singleZq.comp (measurable_pi_apply i)

/-! ### 4. Gaussian-to-BSC Crossover Probabilities (Eqs. (6)–(7)) -/

/-- Crossover probability `ε = (1 - erf(w / √(2Q))) / 2` of Alice's and Bob's quantized BSC
channels. -/
noncomputable def aliceCrossover (w Q : ℝ) : ℝ :=
  (1 - TauCeti.Real.erf (w / Real.sqrt (2 * Q))) / 2

lemma aliceCrossover_def (w Q : ℝ) :
    aliceCrossover w Q = (1 - TauCeti.Real.erf (w / Real.sqrt (2 * Q))) / 2 := by rfl

/-- Crossover probability `γ = (1 - erf(w / √2)) / 2` of Eve's quantized BSC channel. -/
noncomputable def eveCrossover (w : ℝ) : ℝ :=
  (1 - TauCeti.Real.erf (w / Real.sqrt 2)) / 2

lemma eveCrossover_def (w : ℝ) :
    eveCrossover w = (1 - TauCeti.Real.erf (w / Real.sqrt 2)) / 2 := by rfl

lemma eveCrossover_eq_aliceCrossover_one (w : ℝ) :
    eveCrossover w = aliceCrossover w 1 := by
  simp [eveCrossover, aliceCrossover]

/-- Binary symmetric channel transition probability for crossover parameter `p`. -/
def bscProb (p : ℝ) (r b : Bool) : ℝ :=
  if r = b then 1 - p else p

lemma bscProb_def (p : ℝ) (r b : Bool) : bscProb p r b = if r = b then 1 - p else p := by rfl

@[simp] lemma bscProb_self (p : ℝ) (r : Bool) : bscProb p r r = 1 - p := by simp [bscProb]

lemma bscProb_ne (p : ℝ) {r b : Bool} (h : r ≠ b) : bscProb p r b = p := by simp [bscProb, h]

/-- Strict positivity of `aliceCrossover w Q` for all `w, Q : ℝ`. -/
theorem aliceCrossover_pos (w Q : ℝ) : 0 < aliceCrossover w Q := by
  rw [aliceCrossover_def]
  have hlt := TauCeti.Real.erf_lt_one (w / Real.sqrt (2 * Q))
  linarith

/-- Strict upper bound `aliceCrossover w Q < 1` for all `w, Q : ℝ`. -/
theorem aliceCrossover_lt_one (w Q : ℝ) : aliceCrossover w Q < 1 := by
  rw [aliceCrossover_def]
  have hgt := TauCeti.Real.neg_one_lt_erf (w / Real.sqrt (2 * Q))
  linarith

/-- For `w > 0` and `Q > 0`, `aliceCrossover w Q < 1 / 2`. -/
theorem aliceCrossover_lt_half {w Q : ℝ} (hw : 0 < w) (hQ : 0 < Q) :
    aliceCrossover w Q < 1 / 2 := by
  rw [aliceCrossover_def]
  have hpos : 0 < TauCeti.Real.erf (w / Real.sqrt (2 * Q)) :=
    TauCeti.Real.erf_pos (div_pos hw (Real.sqrt_pos.mpr (by linarith)))
  linarith

/-- Strict positivity of `eveCrossover w` for all `w : ℝ`. -/
theorem eveCrossover_pos (w : ℝ) : 0 < eveCrossover w := by
  rw [eveCrossover_eq_aliceCrossover_one]; exact aliceCrossover_pos w 1

/-- Strict upper bound `eveCrossover w < 1` for all `w : ℝ`. -/
theorem eveCrossover_lt_one (w : ℝ) : eveCrossover w < 1 := by
  rw [eveCrossover_eq_aliceCrossover_one]; exact aliceCrossover_lt_one w 1

/-- For `w > 0`, `eveCrossover w < 1 / 2`. -/
theorem eveCrossover_lt_half {w : ℝ} (hw : 0 < w) : eveCrossover w < 1 / 2 := by
  rw [eveCrossover_eq_aliceCrossover_one]; exact aliceCrossover_lt_half hw zero_lt_one

private lemma gaussianReal_real_Iio_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Iio 0) =
      (1 - TauCeti.Real.erf (m / Real.sqrt (2 * (v : ℝ)))) / 2 := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hIio : (gaussianReal m v).real (Set.Iio 0) = (gaussianReal m v).real (Set.Iic 0) := by
    have hdiff : Set.Iic (0 : ℝ) = {0} ∪ Set.Iio 0 := by
      ext x; simp [le_iff_lt_or_eq, or_comm]
    rw [Measure.real, Measure.real, hdiff,
      measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Iio,
      measure_singleton 0, zero_add]
  rw [hIio]
  have hcdf : (gaussianReal m v).real (Set.Iic 0) = cdf (gaussianReal m v) 0 := by
    rw [cdf_eq_real]
  rw [hcdf, TauCeti.Probability.cdf_gaussianReal_eq m hv 0]
  have hneg : (0 - m) / Real.sqrt (2 * (v : ℝ)) = -(m / Real.sqrt (2 * (v : ℝ))) := by ring
  rw [hneg, TauCeti.Real.erf_neg]
  ring

private lemma gaussianReal_real_Ici_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Ici 0) =
      (1 + TauCeti.Real.erf (m / Real.sqrt (2 * (v : ℝ)))) / 2 := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hIci : (gaussianReal m v).real (Set.Ici 0) = (gaussianReal m v).real (Set.Ioi 0) := by
    have hdiff : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x; simp [le_iff_lt_or_eq, eq_comm, or_comm]
    rw [Measure.real, Measure.real, hdiff,
      measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
      measure_singleton 0, zero_add]
  rw [hIci, TauCeti.Probability.measureReal_Ioi_gaussianReal m hv 0, TauCeti.Real.erfc_def]
  have hneg : (0 - m) / Real.sqrt (2 * (v : ℝ)) = -(m / Real.sqrt (2 * (v : ℝ))) := by ring
  rw [hneg, TauCeti.Real.erf_neg]
  ring

/-- Quantizing a single Gaussian measurement `N(bpskSymbol w r, v)` with `v > 0` yields a BSC
with crossover probability `(1 - erf(w / √(2v))) / 2`. -/
theorem gaussianReal_real_quantizeBit (w : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r b : Bool) :
    (gaussianReal (bpskSymbol w r) v).real {x | quantizeBit x = b} =
      bscProb ((1 - TauCeti.Real.erf (w / Real.sqrt (2 * (v : ℝ)))) / 2) r b := by
  have hneg : (-w) / Real.sqrt (2 * (v : ℝ)) = -(w / Real.sqrt (2 * (v : ℝ))) := by ring
  cases r <;> cases b
  · have hs : {x : ℝ | quantizeBit x = false} = Set.Iio 0 := by ext x; simp
    rw [hs, bpskSymbol_false, gaussianReal_real_Iio_zero (-w) hv, hneg, TauCeti.Real.erf_neg,
      bscProb_self]
    ring
  · have hs : {x : ℝ | quantizeBit x = true} = Set.Ici 0 := by ext x; simp
    rw [hs, bpskSymbol_false, gaussianReal_real_Ici_zero (-w) hv, hneg, TauCeti.Real.erf_neg,
      bscProb_ne _ (by decide)]
    ring
  · have hs : {x : ℝ | quantizeBit x = false} = Set.Iio 0 := by ext x; simp
    rw [hs, bpskSymbol_true, gaussianReal_real_Iio_zero w hv, bscProb_ne _ (by decide)]
  · have hs : {x : ℝ | quantizeBit x = true} = Set.Ici 0 := by ext x; simp
    rw [hs, bpskSymbol_true, gaussianReal_real_Ici_zero w hv, bscProb_self]
    ring

/-- Exact single-letter joint probability mass of `(X_q, Y_q, Z_q)` under `satelliteSingleMeasure`,
matching the three independent BSCs with crossover probabilities `(ε, ε, γ)` driven by uniform
`R`. -/
theorem satelliteSingleMeasure_real_quantized {w Q : ℝ} (hQ : 0 < Q) (x y z : Bool) :
    (satelliteSingleMeasure w Q).real
        {ω | singleXq ω = x ∧ singleYq ω = y ∧ singleZq ω = z} =
      (1 / 2 : ℝ) *
        (bscProb (aliceCrossover w Q) true x *
          bscProb (aliceCrossover w Q) true y *
          bscProb (eveCrossover w) true z +
         bscProb (aliceCrossover w Q) false x *
          bscProb (aliceCrossover w Q) false y *
          bscProb (eveCrossover w) false z) := by
  have hQv : Q.toNNReal ≠ 0 := by
    intro h
    have h' : (Q.toNNReal : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal Q (le_of_lt hQ)] at h'
    linarith
  have hQcoe : (Q.toNNReal : ℝ) = Q := Real.coe_toNNReal Q (le_of_lt hQ)
  set Ax : Set ℝ := {t | quantizeBit t = x}
  set Ay : Set ℝ := {t | quantizeBit t = y}
  set Az : Set ℝ := {t | quantizeBit t = z}
  have hS : {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = x ∧ singleYq ω = y ∧ singleZq ω = z} =
      Set.univ ×ˢ (Ax ×ˢ (Ay ×ˢ Az)) := by
    ext ⟨r, u, v, t⟩; simp [Ax, Ay, Az]
  have hcond : ∀ r : Bool,
      (satelliteCondMeasure w Q r).real (Ax ×ˢ (Ay ×ˢ Az)) =
        bscProb (aliceCrossover w Q) r x *
          bscProb (aliceCrossover w Q) r y *
          bscProb (eveCrossover w) r z := by
    intro r
    rw [satelliteCondMeasure_def, Measure.real, Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have h1 := gaussianReal_real_quantizeBit w hQv r x
    have h2 := gaussianReal_real_quantizeBit w hQv r y
    have h3 := gaussianReal_real_quantizeBit w (one_ne_zero : (1 : ℝ≥0) ≠ 0) r z
    rw [hQcoe] at h1 h2
    simp only [Measure.real, Ax, Ay, Az] at h1 h2 h3 ⊢
    rw [h1, h2, h3, ← aliceCrossover_def]
    rw [show (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 by norm_num, ← eveCrossover_def]
    ring
  rw [hS, Measure.real, satelliteSingleMeasure_def, add_apply,
    smul_apply, smul_apply, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, one_mul, one_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have h2inv : ((2⁻¹ : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [h2inv, ← Measure.real, ← Measure.real, hcond true, hcond false]
  ring

/-! ### 5. Bit-Scaled Discrete Entropies and Conditional Mutual Information -/

/-- Shannon entropy of a finite-valued random variable `U` measured in bits (`log_2`). -/
noncomputable def shannonEntropyBits {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

lemma shannonEntropyBits_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    shannonEntropyBits U P = shannonEntropyRVReal U P / Real.log 2 := by rfl

/-- Conditional Shannon entropy `H(U | V)` measured in bits (`log_2`). -/
noncomputable def condEntropyBits {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

lemma condEntropyBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBits U V P = condEntropyRVReal U V P / Real.log 2 := by rfl

/-- Conditional mutual information `I(U; V | W)` measured in bits (`log_2`). -/
noncomputable def condMutualInfoBits {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log 2

lemma condMutualInfoBits_def {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoBits U V W P = condMutualInfoRVReal U V W P / Real.log 2 := by rfl

/-- Nonnegativity of `I(U; V | W)` in bits. -/
theorem condMutualInfoBits_nonneg {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : 0 ≤ condMutualInfoBits U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (Real.log_nonneg (by norm_num))

/-- Single-letter `I(X_q; Y_q | Z_q)` in bits is bounded above by `1` for all `w, Q : ℝ`. -/
theorem condMutualInfoBits_single_le_one (w Q : ℝ) :
    condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [condMutualInfoBits_def, div_le_one hlog,
    condMutualInfoRVReal_eq_cond_sub measurable_singleXq.aemeasurable
      measurable_singleYq.aemeasurable measurable_singleZq.aemeasurable]
  have h1 : condEntropyRVReal singleXq singleZq (satelliteSingleMeasure w Q) ≤
      shannonEntropyRVReal singleXq (satelliteSingleMeasure w Q) :=
    condEntropyRVReal_le_shannonEntropyRVReal measurable_singleXq.aemeasurable
      measurable_singleZq.aemeasurable
  have h2 : shannonEntropyRVReal singleXq (satelliteSingleMeasure w Q) ≤
      Real.log (Fintype.card Bool) := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_le_log_card _
  have h3 : 0 ≤ condEntropyRVReal singleXq (fun ω ↦ (singleYq ω, singleZq ω))
      (satelliteSingleMeasure w Q) :=
    condEntropyRVReal_nonneg _ _ _
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [hcard] at h2
  linarith

end

end Papers.arxiv_2105_01350
