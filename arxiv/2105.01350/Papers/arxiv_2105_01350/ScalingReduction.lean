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

public import Papers.arxiv_2105_01350.SatelliteModel

/-!
# General-Variance Scaling Reduction and `{-w, +w}` Quantizer Fidelity

This module formalizes two Section II modeling bridges from Günlü, Maurer, and Ribeiro
(`arXiv:2105.01350v3`, Section II, lines 276 and 354–356), proved under standard Lean axioms:

1. **General-variance WLOG normalization**: For arbitrary satellite-to-Alice/Bob noise variance
   `σ² ≥ 0` and satellite-to-Eve noise variance `σ_E² > 0`, scaling all three observations
   `(X, Y, Z)` by `1 / σ_E` maps the general AWGN satellite model to the unit-Eve-variance model
   with amplitude `w / σ_E` and channel quality ratio `Q = σ² / σ_E²`, leaving `quantizeBit` and
   `I(X_q; Y_q | Z_q)` invariant.
2. **Real-valued `{-w, +w}` quantizer equivalence**: For `w ≠ 0` and `Q > 0`, the real-valued
   quantizer `quantize w` agrees almost surely with `w · Real.sign` on `(X, Y, Z)` and is a
   bijection from `Bool` onto `{x : ℝ // x = w ∨ x = -w}`, preserving conditional mutual
   information.

## Main declarations

- `satelliteGeneralCondMeasure`, `satelliteGeneralSingleMeasure`,
  `satelliteGeneralSingleMeasure_one`: General-variance `(σ², σ², σ_E²)` BPSK+AWGN source.
- `quantizeBit_div_pos`, `satelliteGeneralSingleMeasure_map_div_eq`,
  `condMutualInfoBits_general_eq`: Exact scaling invariance reducing `(w, σ², σ_E²)` to
  `(w / √σ_E², σ² / σ_E², 1)`.
- `bpskSymbol_injective`, `quantize_singleX_eq_mul_sign_ae`, `quantize_singleY_eq_mul_sign_ae`,
  `quantize_singleZ_eq_mul_sign_ae`: Almost-sure agreement with `w · sgn` and injectivity on
  `{-w, +w}`.
- `BPSKAlphabet`, `bpskVal`, `bpskValEquiv`, `condMutualInfoBits_bpskVal_eq`: Invariance of
  `I(X_q; Y_q | Z_q)` under encoding `{-w, +w}` as `Bool`.

## Source correspondence

- `arXiv:2105.01350v3`, Section II (lines 276, 354–356).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### 1. General-Variance Satellite AWGN Model and Scaling Reduction (Section II, line 354) -/

/-- Conditional distribution of `(X, Y, Z)` given the satellite bit `r : Bool` for general noise
variances `(σSq, σSq, σESq)`. -/
noncomputable def satelliteGeneralCondMeasure (w σSq σESq : ℝ) (r : Bool) :
    Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal (bpskSymbol w r) σSq.toNNReal).prod
    ((gaussianReal (bpskSymbol w r) σSq.toNNReal).prod
      (gaussianReal (bpskSymbol w r) σESq.toNNReal))

lemma satelliteGeneralCondMeasure_def (w σSq σESq : ℝ) (r : Bool) :
    satelliteGeneralCondMeasure w σSq σESq r =
      (gaussianReal (bpskSymbol w r) σSq.toNNReal).prod
        ((gaussianReal (bpskSymbol w r) σSq.toNNReal).prod
          (gaussianReal (bpskSymbol w r) σESq.toNNReal)) := by rfl

/-- `satelliteGeneralCondMeasure w σSq σESq r` is a probability measure. -/
instance instIsProbabilityMeasureSatelliteGeneralCondMeasure (w σSq σESq : ℝ) (r : Bool) :
    IsProbabilityMeasure (satelliteGeneralCondMeasure w σSq σESq r) := by
  unfold satelliteGeneralCondMeasure; infer_instance

/-- Single-letter joint distribution of `(R, X, Y, Z)` with general AWGN variances
`(σSq, σSq, σESq)`. -/
noncomputable def satelliteGeneralSingleMeasure (w σSq σESq : ℝ) :
    Measure (Bool × ℝ × ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • ((Measure.dirac true).prod (satelliteGeneralCondMeasure w σSq σESq true)) +
  (2⁻¹ : ℝ≥0∞) • ((Measure.dirac false).prod (satelliteGeneralCondMeasure w σSq σESq false))

lemma satelliteGeneralSingleMeasure_def (w σSq σESq : ℝ) :
    satelliteGeneralSingleMeasure w σSq σESq =
      (2⁻¹ : ℝ≥0∞) • ((Measure.dirac true).prod (satelliteGeneralCondMeasure w σSq σESq true)) +
      (2⁻¹ : ℝ≥0∞) • ((Measure.dirac false).prod (satelliteGeneralCondMeasure w σSq σESq false)) :=
  by rfl

/-- `satelliteGeneralSingleMeasure w σSq σESq` is a probability measure. -/
instance instIsProbabilityMeasureSatelliteGeneralSingleMeasure (w σSq σESq : ℝ) :
    IsProbabilityMeasure (satelliteGeneralSingleMeasure w σSq σESq) := by
  refine ⟨?_⟩
  rw [satelliteGeneralSingleMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- At unit Eve variance `σ_E² = 1`, `satelliteGeneralSingleMeasure` agrees with
`satelliteSingleMeasure`. -/
@[simp]
theorem satelliteGeneralSingleMeasure_one (w Q : ℝ) :
    satelliteGeneralSingleMeasure w Q 1 = satelliteSingleMeasure w Q := by
  have h1 : (1 : ℝ).toNNReal = (1 : ℝ≥0) := by ext; simp
  simp only [satelliteGeneralSingleMeasure_def, satelliteSingleMeasure_def,
    satelliteGeneralCondMeasure_def, satelliteCondMeasure_def, h1]

/-- Positive rescaling preserves the one-bit uniform quantizer output. -/
@[simp]
theorem quantizeBit_div_pos {x c : ℝ} (hc : 0 < c) : quantizeBit (x / c) = quantizeBit x := by
  rw [quantizeBit_def, quantizeBit_def]
  exact decide_eq_decide.mpr (div_nonneg_iff.trans
    ⟨fun h ↦ h.elim And.left fun ⟨_, h'⟩ ↦ False.elim (not_le_of_gt hc h'),
      fun hx ↦ Or.inl ⟨hx, hc.le⟩⟩)

private lemma gaussianReal_map_div_sqrt (m v σESq : ℝ) (hv : 0 ≤ v) (hσE : 0 < σESq) :
    (gaussianReal m v.toNNReal).map (fun x ↦ x / Real.sqrt σESq) =
      gaussianReal (m / Real.sqrt σESq) (v / σESq).toNNReal := by
  have hfn : (fun x : ℝ ↦ x / Real.sqrt σESq) = fun x : ℝ ↦ x * (Real.sqrt σESq)⁻¹ := by
    funext x; rw [div_eq_mul_inv]
  rw [hfn, gaussianReal_map_mul_const]
  congr 1
  · rw [div_eq_mul_inv, mul_comm]
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv,
      Real.coe_toNNReal _ (div_nonneg hv hσE.le), inv_pow, Real.sq_sqrt hσE.le]
    ring

/-- Scaling Alice's, Bob's, and Eve's observations by `1 / √σ_E²` reduces the general-variance
satellite model `(w, σ², σ_E²)` to the unit-Eve-variance model `(w / √σ_E², σ² / σ_E², 1)`. -/
theorem satelliteGeneralSingleMeasure_map_div_eq {w σSq σESq : ℝ} (hσ : 0 ≤ σSq)
    (hσE : 0 < σESq) :
    (satelliteGeneralSingleMeasure w σSq σESq).map
        (fun p : Bool × ℝ × ℝ × ℝ ↦
          (p.1, p.2.1 / Real.sqrt σESq, p.2.2.1 / Real.sqrt σESq, p.2.2.2 / Real.sqrt σESq)) =
      satelliteSingleMeasure (w / Real.sqrt σESq) (σSq / σESq) := by
  set s := Real.sqrt σESq
  let f : ℝ → ℝ := fun x ↦ x / s
  have hf : Measurable f := measurable_id.div_const s
  have hmap3 : Measurable (Prod.map f (Prod.map f f)) := hf.prodMap (hf.prodMap hf)
  have hmap4 : Measurable (Prod.map (id : Bool → Bool) (Prod.map f (Prod.map f f))) :=
    measurable_id.prodMap hmap3
  have hcond : ∀ r : Bool,
      (satelliteGeneralCondMeasure w σSq σESq r).map (Prod.map f (Prod.map f f)) =
        satelliteCondMeasure (w / s) (σSq / σESq) r := by
    intro r
    rw [satelliteGeneralCondMeasure_def, satelliteCondMeasure_def,
      ← Measure.map_prod_map _ _ hf (hf.prodMap hf), ← Measure.map_prod_map _ _ hf hf,
      gaussianReal_map_div_sqrt _ _ _ hσ hσE, gaussianReal_map_div_sqrt _ _ _ hσE.le hσE]
    have hbpsk : bpskSymbol w r / s = bpskSymbol (w / s) r := by
      cases r <;> simp [bpskSymbol_def, neg_div]
    have hdiv : (σESq / σESq).toNNReal = 1 := by
      ext; simp [div_self hσE.ne']
    rw [hbpsk, hdiv]
  have hbranch : ∀ r : Bool,
      ((Measure.dirac r).prod (satelliteGeneralCondMeasure w σSq σESq r)).map
          (Prod.map (id : Bool → Bool) (Prod.map f (Prod.map f f))) =
        (Measure.dirac r).prod (satelliteCondMeasure (w / s) (σSq / σESq) r) := by
    intro r
    rw [← Measure.map_prod_map _ _ measurable_id hmap3, Measure.map_id, hcond r]
  have hfn : (fun p : Bool × ℝ × ℝ × ℝ ↦ (p.1, p.2.1 / s, p.2.2.1 / s, p.2.2.2 / s)) =
      Prod.map (id : Bool → Bool) (Prod.map f (Prod.map f f)) := rfl
  rw [hfn, satelliteGeneralSingleMeasure_def, Measure.map_add _ _ hmap4,
    Measure.map_smul, Measure.map_smul, hbranch true, hbranch false, satelliteSingleMeasure_def]
  · exact hmap4.aemeasurable
  · exact hmap4.aemeasurable

/-- Single-letter quantized conditional mutual information `I(X_q; Y_q | Z_q)` under general noise
variances `(σ², σ², σ_E²)` equals that of the normalized unit-Eve-variance model with amplitude
`w / √σ_E²` and channel quality ratio `Q = σ² / σ_E²`. -/
theorem condMutualInfoBits_general_eq {w σSq σESq : ℝ} (hσ : 0 ≤ σSq) (hσE : 0 < σESq) :
    condMutualInfoBits singleXq singleYq singleZq (satelliteGeneralSingleMeasure w σSq σESq) =
      condMutualInfoBits singleXq singleYq singleZq
        (satelliteSingleMeasure (w / Real.sqrt σESq) (σSq / σESq)) := by
  set s := Real.sqrt σESq
  have hs : 0 < s := Real.sqrt_pos.mpr hσE
  let scale : Bool × ℝ × ℝ × ℝ → Bool × ℝ × ℝ × ℝ :=
    fun p ↦ (p.1, p.2.1 / s, p.2.2.1 / s, p.2.2.2 / s)
  have hscale : Measurable scale :=
    measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).div_const s).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_snd)).div_const s).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_snd)).div_const s)))
  have hpush : (satelliteGeneralSingleMeasure w σSq σESq).map scale =
      satelliteSingleMeasure (w / s) (σSq / σESq) :=
    satelliteGeneralSingleMeasure_map_div_eq hσ hσE
  have hent {α : Type} [Fintype α] [MeasurableSpace α]
      (g : Bool × ℝ × ℝ × ℝ → α) (hg : Measurable g) (hcomp : g ∘ scale = g) :
      shannonEntropyRVReal g (satelliteSingleMeasure (w / s) (σSq / σESq)) =
        shannonEntropyRVReal g (satelliteGeneralSingleMeasure w σSq σESq) := by
    rw [← hpush, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      Measure.map_map hg hscale, hcomp]
  have h1 := hent (fun ω ↦ (singleXq ω, singleZq ω))
    (measurable_singleXq.prodMk measurable_singleZq) (by funext p; simp [scale, hs])
  have h2 := hent (fun ω ↦ (singleYq ω, singleZq ω))
    (measurable_singleYq.prodMk measurable_singleZq) (by funext p; simp [scale, hs])
  have h3 := hent (fun ω ↦ ((singleXq ω, singleYq ω), singleZq ω))
    ((measurable_singleXq.prodMk measurable_singleYq).prodMk measurable_singleZq)
    (by funext p; simp [scale, hs])
  have h4 := hent singleZq measurable_singleZq (by funext p; simp [scale, hs])
  rw [condMutualInfoBits_def, condMutualInfoBits_def,
    condMutualInfoRVReal_eq_joint measurable_singleXq.aemeasurable measurable_singleYq.aemeasurable
      measurable_singleZq.aemeasurable,
    condMutualInfoRVReal_eq_joint measurable_singleXq.aemeasurable measurable_singleYq.aemeasurable
      measurable_singleZq.aemeasurable,
    h1, h2, h3, h4]

/-! ### 2. Real-Valued `{-w, +w}` One-Bit Quantizer Fidelity (Section II, line 356) -/

/-- For every `w ≠ 0`, `bpskSymbol w : Bool → ℝ` is injective onto `{-w, +w}`. -/
theorem bpskSymbol_injective {w : ℝ} (hw : w ≠ 0) : Function.Injective (bpskSymbol w) := by
  intro a b hab
  cases a <;> cases b <;> simp only [bpskSymbol_true, bpskSymbol_false] at hab ⊢
  · exfalso; exact hw (by linarith)
  · exfalso; exact hw (by linarith)

private lemma satelliteSingleMeasure_coord_zero {w Q : ℝ} (hQ : 0 < Q) :
    satelliteSingleMeasure w Q {ω | singleX ω = 0} = 0 ∧
      satelliteSingleMeasure w Q {ω | singleY ω = 0} = 0 ∧
      satelliteSingleMeasure w Q {ω | singleZ ω = 0} = 0 := by
  have hQv : Q.toNNReal ≠ 0 := by
    intro h
    have h' : (Q.toNNReal : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal Q hQ.le] at h'
    linarith
  have h0_Q : ∀ r : Bool, gaussianReal (bpskSymbol w r) Q.toNNReal {0} = 0 := fun r ↦ by
    have : NullSingletonClass (gaussianReal (bpskSymbol w r) Q.toNNReal) :=
      nullSingletonClass_gaussianReal hQv
    exact measure_singleton 0
  have h0_1 : ∀ r : Bool, gaussianReal (bpskSymbol w r) 1 {0} = 0 := fun r ↦ by
    have : NullSingletonClass (gaussianReal (bpskSymbol w r) 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have hX : {ω : Bool × ℝ × ℝ × ℝ | singleX ω = 0} =
      Set.univ ×ˢ ({0} ×ˢ (Set.univ ×ˢ Set.univ)) := by ext ⟨_, _, _, _⟩; simp
  have hY : {ω : Bool × ℝ × ℝ × ℝ | singleY ω = 0} =
      Set.univ ×ˢ (Set.univ ×ˢ ({0} ×ˢ Set.univ)) := by ext ⟨_, _, _, _⟩; simp
  have hZ : {ω : Bool × ℝ × ℝ × ℝ | singleZ ω = 0} =
      Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {0})) := by ext ⟨_, _, _, _⟩; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hX, satelliteSingleMeasure_def, add_apply, smul_apply, smul_apply,
      satelliteCondMeasure_def, satelliteCondMeasure_def]
    simp only [Measure.prod_prod, h0_Q true, h0_Q false, zero_mul, mul_zero, smul_zero, add_zero]
  · rw [hY, satelliteSingleMeasure_def, add_apply, smul_apply, smul_apply,
      satelliteCondMeasure_def, satelliteCondMeasure_def]
    simp only [Measure.prod_prod, h0_Q true, h0_Q false, zero_mul, mul_zero, smul_zero, add_zero]
  · rw [hZ, satelliteSingleMeasure_def, add_apply, smul_apply, smul_apply,
      satelliteCondMeasure_def, satelliteCondMeasure_def]
    simp only [Measure.prod_prod, h0_1 true, h0_1 false, mul_zero, smul_zero, add_zero]

/-- Almost surely under `satelliteSingleMeasure w Q` (`Q > 0`), Alice's quantized symbol equals
`w * Real.sign (singleX ω)`. -/
theorem quantize_singleX_eq_mul_sign_ae {w Q : ℝ} (hQ : 0 < Q) :
    ∀ᵐ ω ∂(satelliteSingleMeasure w Q), quantize w (singleX ω) = w * Real.sign (singleX ω) := by
  rw [ae_iff]
  refine measure_mono_null (fun ω h ↦ ?_) (satelliteSingleMeasure_coord_zero (w := w) hQ).1
  by_contra hne
  exact h (quantize_eq_mul_sign hne)

/-- Almost surely under `satelliteSingleMeasure w Q` (`Q > 0`), Bob's quantized symbol equals
`w * Real.sign (singleY ω)`. -/
theorem quantize_singleY_eq_mul_sign_ae {w Q : ℝ} (hQ : 0 < Q) :
    ∀ᵐ ω ∂(satelliteSingleMeasure w Q), quantize w (singleY ω) = w * Real.sign (singleY ω) := by
  rw [ae_iff]
  refine measure_mono_null (fun ω h ↦ ?_) (satelliteSingleMeasure_coord_zero (w := w) hQ).2.1
  by_contra hne
  exact h (quantize_eq_mul_sign hne)

/-- Almost surely under `satelliteSingleMeasure w Q` (`Q > 0`), Eve's quantized symbol equals
`w * Real.sign (singleZ ω)`. -/
theorem quantize_singleZ_eq_mul_sign_ae {w Q : ℝ} (hQ : 0 < Q) :
    ∀ᵐ ω ∂(satelliteSingleMeasure w Q), quantize w (singleZ ω) = w * Real.sign (singleZ ω) := by
  rw [ae_iff]
  refine measure_mono_null (fun ω h ↦ ?_) (satelliteSingleMeasure_coord_zero (w := w) hQ).2.2
  by_contra hne
  exact h (quantize_eq_mul_sign hne)

/-- The two-point BPSK alphabet `{-w, +w}` as a subtype of `ℝ`. -/
abbrev BPSKAlphabet (w : ℝ) : Type := {x : ℝ // x = w ∨ x = -w}

/-- Map a bit `b : Bool` to its antipodal value in `BPSKAlphabet w = {-w, +w}`. -/
def bpskVal (w : ℝ) (b : Bool) : BPSKAlphabet w :=
  ⟨bpskSymbol w b, by cases b <;> simp [bpskSymbol_def]⟩

/-- For `w ≠ 0`, `bpskVal w` is an equivalence `Bool ≃ BPSKAlphabet w`. -/
noncomputable def bpskValEquiv {w : ℝ} (hw : w ≠ 0) : Bool ≃ BPSKAlphabet w where
  toFun := bpskVal w
  invFun x := decide (x.1 = w)
  left_inv b := by
    cases b
    · simp only [bpskVal, bpskSymbol_false, decide_eq_false_iff_not]
      intro h; exact hw (by linarith)
    · simp [bpskVal]
  right_inv x := by
    ext
    rcases x.2 with hx | hx
    · simp [bpskVal, hx]
    · have hne : -w ≠ w := by intro h; exact hw (by linarith)
      simp [bpskVal, hx, hne]

/-- For every `w ≠ 0`, computing `I(X_q; Y_q | Z_q)` on the `{-w, +w}`-valued observations
`bpskVal w ∘ singleXq`, `bpskVal w ∘ singleYq`, `bpskVal w ∘ singleZq` yields the exact same
value as on the `Bool`-encoded observations `(singleXq, singleYq, singleZq)`. -/
theorem condMutualInfoBits_bpskVal_eq {w Q : ℝ} (hw : w ≠ 0) [Fintype (BPSKAlphabet w)] :
    condMutualInfoBits (bpskVal w ∘ singleXq) (bpskVal w ∘ singleYq) (bpskVal w ∘ singleZq)
        (satelliteSingleMeasure w Q) =
      condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  have hmeas_val : Measurable (bpskVal w) := measurable_of_countable _
  have hmeas_inv : Measurable (bpskValEquiv hw).symm := by
    change Measurable (fun x : BPSKAlphabet w ↦ decide (x.1 = w))
    have hfun : (fun x : BPSKAlphabet w ↦ decide (x.1 = w)) =
        fun x ↦ if x.1 ∈ ({w} : Set ℝ) then true else false := by
      ext x; simp
    rw [hfun]
    exact Measurable.ite (measurable_subtype_coe (measurableSet_singleton w))
      measurable_const measurable_const
  let e : Bool ≃ᵐ BPSKAlphabet w := ⟨bpskValEquiv hw, hmeas_val, hmeas_inv⟩
  have he_apply : ∀ b : Bool, e b = bpskVal w b := fun _ ↦ rfl
  have hX : AEMeasurable (bpskVal w ∘ singleXq) (satelliteSingleMeasure w Q) :=
    (hmeas_val.comp measurable_singleXq).aemeasurable
  have hY : AEMeasurable (bpskVal w ∘ singleYq) (satelliteSingleMeasure w Q) :=
    (hmeas_val.comp measurable_singleYq).aemeasurable
  have hZ : AEMeasurable (bpskVal w ∘ singleZq) (satelliteSingleMeasure w Q) :=
    (hmeas_val.comp measurable_singleZq).aemeasurable
  rw [condMutualInfoBits_def, condMutualInfoBits_def,
    condMutualInfoRVReal_eq_joint hX hY hZ,
    condMutualInfoRVReal_eq_joint measurable_singleXq.aemeasurable measurable_singleYq.aemeasurable
      measurable_singleZq.aemeasurable]
  have hXZ : shannonEntropyRVReal (fun ω ↦ (bpskVal w (singleXq ω), bpskVal w (singleZq ω)))
        (satelliteSingleMeasure w Q) =
      shannonEntropyRVReal (fun ω ↦ (singleXq ω, singleZq ω)) (satelliteSingleMeasure w Q) := by
    have hcomp : (fun ω ↦ (bpskVal w (singleXq ω), bpskVal w (singleZq ω))) =
        ⇑(e.prodCongr e) ∘ fun ω ↦ (singleXq ω, singleZq ω) := rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv (e.prodCongr e)
      (measurable_singleXq.prodMk measurable_singleZq).aemeasurable
  have hYZ : shannonEntropyRVReal (fun ω ↦ (bpskVal w (singleYq ω), bpskVal w (singleZq ω)))
        (satelliteSingleMeasure w Q) =
      shannonEntropyRVReal (fun ω ↦ (singleYq ω, singleZq ω)) (satelliteSingleMeasure w Q) := by
    have hcomp : (fun ω ↦ (bpskVal w (singleYq ω), bpskVal w (singleZq ω))) =
        ⇑(e.prodCongr e) ∘ fun ω ↦ (singleYq ω, singleZq ω) := rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv (e.prodCongr e)
      (measurable_singleYq.prodMk measurable_singleZq).aemeasurable
  have hXYZ : shannonEntropyRVReal
        (fun ω ↦ ((bpskVal w (singleXq ω), bpskVal w (singleYq ω)), bpskVal w (singleZq ω)))
        (satelliteSingleMeasure w Q) =
      shannonEntropyRVReal (fun ω ↦ ((singleXq ω, singleYq ω), singleZq ω))
        (satelliteSingleMeasure w Q) := by
    have hcomp :
        (fun ω ↦ ((bpskVal w (singleXq ω), bpskVal w (singleYq ω)), bpskVal w (singleZq ω))) =
          ⇑((e.prodCongr e).prodCongr e) ∘ fun ω ↦ ((singleXq ω, singleYq ω), singleZq ω) := rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv ((e.prodCongr e).prodCongr e)
      ((measurable_singleXq.prodMk measurable_singleYq).prodMk measurable_singleZq).aemeasurable
  have hZ' : shannonEntropyRVReal (bpskVal w ∘ singleZq) (satelliteSingleMeasure w Q) =
      shannonEntropyRVReal singleZq (satelliteSingleMeasure w Q) := by
    have hcomp : bpskVal w ∘ singleZq = ⇑e ∘ singleZq := by funext ω; simp [he_apply]
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv e measurable_singleZq.aemeasurable
  dsimp only [Function.comp_def] at hZ' ⊢
  rw [hXZ, hYZ, hXYZ, hZ']

end

end Papers.arxiv_2105_01350
