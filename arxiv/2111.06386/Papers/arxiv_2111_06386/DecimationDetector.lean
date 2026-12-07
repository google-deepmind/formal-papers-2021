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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.OverlayCodes

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2111_06386.AddNoiseConcentration
import Papers.arxiv_2111_06386.AddNoiseModification
import Papers.arxiv_2111_06386.AddNoiseTargeted
import Papers.arxiv_2111_06386.GaussianLemmas
import Papers.arxiv_2111_06386.GaussianPosterior
import TauCeti.MeasureTheory.Measure.Real

/-!
# Repaired Full-Level Detector and Decimated Code Construction (`code:decimate`)

Formalizes the repaired Code Modification 1/2 detector checking both `k ∈ K` and `k = 1`
(`I₁`), the decimated stochastic code `decimateCodeFull`, the Code Modification 1 power upper
bound `addNoisePowerBound`, the repaired truncation radius `decimationGridBoundRepaired`,
the Code Modification 1 shift-measure concentration for the full detector, and deterministic
coordinate/power bounds used in Code Modification 2 (`thm:2ndcode`).

## Main declarations

- `Papers.arxiv_2111_06386.addNoisePowerBound`,
  `Papers.arxiv_2111_06386.decimationGridBoundRepaired`: explicit Code Modification 1 power
  bound and repaired truncation radius `θ` using `addNoisePowerBound`.
- `Papers.arxiv_2111_06386.addNoiseDetectorFull`, `addNoiseDecoderFull`, `addNoiseCodeFull`,
  `decimateCodeFull`: repaired Code Modification 1/2 detector checking both `k ∈ K` and the
  unit-level set `I₁(m̂(y))`, together with the resulting decimated stochastic code.
- `Papers.arxiv_2111_06386.addNoiseDecoderFull_eq_inl_coord_bound`,
  `Papers.arxiv_2111_06386.encoder_add_shift_abs_le`,
  `Papers.arxiv_2111_06386.decimateCodeFull_power_le`: coordinate acceptance radius,
  deterministic codeword+shift bound, and decimated code power bound.
- `Papers.arxiv_2111_06386.addNoiseCodeFull_errorProb_le`,
  `Papers.arxiv_2111_06386.addNoiseShiftMeasure_good_set_ge`: Code Modification 1 error
  and high-probability shift-measure guarantees for the repaired full-level detector.

## Source correspondence

In `main.tex`:
- Section `sec:results`, Code Modification `code:addnoise` (lines 738–743):
  `addNoiseDetectorFull`, `addNoiseDecoderFull`, `addNoiseCodeFull`.
- Appendix `app:gen`, Code Modification `code:decimate` (lines 1233–1269): `decimateCodeFull`,
  `decimationGridBoundRepaired`.
- Appendix `app:2ndcode`, Proof of `thm:2ndcode` (lines 2313–2401): `decimateCodeFull_power_le`,
  `addNoiseDecoderFull_eq_inl_coord_bound`, `encoder_add_shift_abs_le`,
  `addNoiseShiftMeasure_good_set_ge`.

## Formalization Notes

In `main.tex`:
1. `code:addnoise` (line 738) checks only `k ∈ K` and omits `k = 1` (`I₁`), invalidating
   `eq:2ndcode:pac` (line 2371) on coordinates where `f_i(c) = 1`; `addNoiseDetectorFull` repairs
   this by also checking `I₁(m̂(y))`.
2. `code:decimate` (line 1258) prints `ω_K` and `r_J` for the input code parameters and line 2386
   bounds `x_i(c) + t_i(c)` by `√(n ω_H)`, ignoring `t_i(c)`; `decimationGridBoundRepaired` uses
   the `thm:1stcode` power upper bound `addNoisePowerBound`.
See `Papers/arxiv_2111_06386/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Repaired detector checking `K ∪ {1}` and `ω_bar`-based truncation radius -/

/-- Code Modification 1 power upper bound `ω_H + Δω` from `thm:1stcode`. -/
def addNoisePowerBound (ωH rH ρDelta : ℝ) (K : Finset ℝ) (n : ℕ) : ℝ :=
  ωH + 2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1)) +
    ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
      (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)))

theorem addNoisePowerBound_def (ωH rH ρDelta : ℝ) (K : Finset ℝ) (n : ℕ) :
    addNoisePowerBound ωH rH ρDelta K n =
      ωH + 2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1)) +
        ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
          (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ))) := by
  unfold addNoisePowerBound; rfl

/-- Repaired truncation radius `θ` replacing `ω_H` with the Code Modification 1 power bound
`addNoisePowerBound ωH rH ρDelta K n`. -/
def decimationGridBoundRepaired (ωH rH ρDec ρDelta δ : ℝ) (K : Finset ℝ) (lam : ℝ)
    (n : ℕ) : ℝ :=
  decimationGridBound (addNoisePowerBound ωH rH ρDelta K n) rH ρDec ρDelta δ lam n

theorem decimationGridBoundRepaired_def (ωH rH ρDec ρDelta δ : ℝ) (K : Finset ℝ) (lam : ℝ)
    (n : ℕ) :
    decimationGridBoundRepaired ωH rH ρDec ρDelta δ K lam n =
      decimationGridBound (addNoisePowerBound ωH rH ρDelta K n) rH ρDec ρDelta δ lam n := by
  unfold decimationGridBoundRepaired; rfl

/-- Full statistical detector checking all level sets `I_k(m̂(y))` for `k ∈ K` (`≤ ℓ(1 + δ)`)
and the unit-level set `I₁(m̂(y))` (`≤ |I₁(m̂(y))| (1 + δ)`). -/
def addNoiseDetectorFull {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) : Prop :=
  addNoiseDetector H ρDec ρDelta δ K f t y ∧
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1),
    (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (ρDelta + ρDec)) ≤
    ((Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1)).card : ℝ) * (1 + δ)

theorem addNoiseDetectorFull_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) :
    addNoiseDetectorFull H ρDec ρDelta δ K f t y =
      (addNoiseDetector H ρDec ρDelta δ K f t y ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1),
        (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (ρDelta + ρDec)) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1)).card : ℝ) *
          (1 + δ)) := by
  show addNoiseDetectorFull H ρDec ρDelta δ K f t y = _
  unfold addNoiseDetectorFull; rfl

/-- Modified decoder `m̂'` using the full detector `addNoiseDetectorFull`. -/
def addNoiseDecoderFull {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) : M ⊕ Unit := by
  classical
  exact if addNoiseDetectorFull H ρDec ρDelta δ K f t y then Sum.inl (H.decoder y) else Sum.inr ()

theorem addNoiseDecoderFull_def {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (y : Fin n → ℝ) :
    addNoiseDecoderFull H ρDec ρDelta δ K f t y =
      let _ := Classical.propDecidable
      if addNoiseDetectorFull H ρDec ρDelta δ K f t y
      then Sum.inl (H.decoder y) else Sum.inr () := by
  classical
  unfold addNoiseDecoderFull
  rfl

theorem measurable_addNoiseDecoderFull {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Finite M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    Measurable (addNoiseDecoderFull H ρDec ρDelta δ K f t) := by
  classical
  have heq_fn : addNoiseDecoderFull H ρDec ρDelta δ K f t = fun y ↦
      let _ := Classical.propDecidable
      if addNoiseDetectorFull H ρDec ρDelta δ K f t y
      then Sum.inl (H.decoder y) else Sum.inr () :=
    funext fun y ↦ addNoiseDecoderFull_def H ρDec ρDelta δ K f t y
  rw [heq_fn]
  have hmeas_dec : Measurable H.decoder := H.measurable_decoder
  refine Measurable.ite ?_ (measurable_inl.comp hmeas_dec) measurable_const
  have hset1 : MeasurableSet
      {y : Fin n → ℝ |
        ∀ k ∈ K,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k),
            (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (k ^ 2 * ρDelta + ρDec) ≤
          (overlayBlockSize K n : ℝ) * (1 + δ)} := by
    have hset :
        {y : Fin n → ℝ |
          ∀ k ∈ K,
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k),
              (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 /
                (k ^ 2 * ρDelta + ρDec) ≤
            (overlayBlockSize K n : ℝ) * (1 + δ)} =
        ⋂ k : K, {y : Fin n → ℝ |
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k.1),
            (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 /
              (k.1 ^ 2 * ρDelta + ρDec) ≤
          (overlayBlockSize K n : ℝ) * (1 + δ)} := by
      ext y; simp
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ measurableSet_le ?_ measurable_const
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    refine Measurable.ite (hmeas_dec (Set.toFinite {m : M | f m i = k.1}).measurableSet) ?_
      measurable_const
    have h1 : Measurable fun y : Fin n → ℝ ↦ y i := measurable_pi_apply i
    have h2 : Measurable fun y : Fin n → ℝ ↦ t (H.decoder y) i :=
      (measurable_of_finite (f := fun m : M ↦ t m i)).comp hmeas_dec
    have h3 : Measurable fun y : Fin n → ℝ ↦ H.encoder (H.decoder y) i :=
      (measurable_of_finite (f := fun m : M ↦ H.encoder m i)).comp hmeas_dec
    exact ((h1.sub h2).sub h3).pow_const 2 |>.div_const _
  have hset2 : MeasurableSet
      {y : Fin n → ℝ |
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1),
          (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (ρDelta + ρDec) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1)).card : ℝ) * (1 + δ)} := by
    refine measurableSet_le ?_ ?_
    · simp only [Finset.sum_filter]
      refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
      refine Measurable.ite (hmeas_dec (Set.toFinite {m : M | f m i = 1}).measurableSet) ?_
        measurable_const
      have h1 : Measurable fun y : Fin n → ℝ ↦ y i := measurable_pi_apply i
      have h2 : Measurable fun y : Fin n → ℝ ↦ t (H.decoder y) i :=
        (measurable_of_finite (f := fun m : M ↦ t m i)).comp hmeas_dec
      have h3 : Measurable fun y : Fin n → ℝ ↦ H.encoder (H.decoder y) i :=
        (measurable_of_finite (f := fun m : M ↦ H.encoder m i)).comp hmeas_dec
      exact ((h1.sub h2).sub h3).pow_const 2 |>.div_const _
    · exact ((measurable_of_finite (f := fun m : M ↦
        ((Finset.univ.filter fun i : Fin n ↦ f m i = 1).card : ℝ) * (1 + δ))).comp hmeas_dec)
  have hset_eq : {y : Fin n → ℝ | addNoiseDetectorFull H ρDec ρDelta δ K f t y} =
      {y : Fin n → ℝ |
        ∀ k ∈ K,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = k),
            (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (k ^ 2 * ρDelta + ρDec) ≤
          (overlayBlockSize K n : ℝ) * (1 + δ)} ∩
      {y : Fin n → ℝ |
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1),
          (y i - t (H.decoder y) i - H.encoder (H.decoder y) i) ^ 2 / (ρDelta + ρDec) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ f (H.decoder y) i = 1)).card : ℝ) * (1 + δ)} := by
    ext y; simp only [mem_ofPred_eq, mem_inter_iff, addNoiseDetectorFull_def, addNoiseDetector_def]
  rw [hset_eq]
  exact hset1.inter hset2

/-- Code Modification 1 stochastic code equipped with the full detector `addNoiseDetectorFull`. -/
def addNoiseCodeFull {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Finite M]
    {n : ℕ} (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) : StochasticCode M n where
  encoder := addNoiseEncoder H ρDelta f t
  isProbabilityMeasure_encoder _ := inferInstance
  decoder := addNoiseDecoderFull H ρDec ρDelta δ K f t
  measurable_decoder := measurable_addNoiseDecoderFull H ρDec ρDelta δ K f t

@[simp]
theorem addNoiseCodeFull_encoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Finite M] {n : ℕ} (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    (addNoiseCodeFull H ρDec ρDelta δ K f t).encoder = addNoiseEncoder H ρDelta f t := by
  show (addNoiseCodeFull H ρDec ρDelta δ K f t).encoder = _
  unfold addNoiseCodeFull; rfl

@[simp]
theorem addNoiseCodeFull_decoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Finite M] {n : ℕ} (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    (addNoiseCodeFull H ρDec ρDelta δ K f t).decoder =
      addNoiseDecoderFull H ρDec ρDelta δ K f t := by
  show (addNoiseCodeFull H ρDec ρDelta δ K f t).decoder = _
  unfold addNoiseCodeFull; rfl

/-- Code Modification 2 decimated stochastic code restricted to `MDagger : Finset M` using
`addNoiseDecoderFull`. -/
def decimateCodeFull {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (MDagger : Finset M) : StochasticCode MDagger n where
  encoder m := addNoiseEncoder H ρDelta f t m.1
  isProbabilityMeasure_encoder _ := inferInstance
  decoder y :=
    match addNoiseDecoderFull H ρDec ρDelta δ K f t y with
    | Sum.inr () => Sum.inr ()
    | Sum.inl m => if hm : m ∈ MDagger then Sum.inl ⟨m, hm⟩ else Sum.inr ()
  measurable_decoder := by
    have hdec := measurable_addNoiseDecoderFull H ρDec ρDelta δ K f t
    have hg : Measurable (fun z : M ⊕ Unit ↦
        match z with
        | Sum.inr () => (Sum.inr () : MDagger ⊕ Unit)
        | Sum.inl m => if hm : m ∈ MDagger then Sum.inl ⟨m, hm⟩ else Sum.inr ()) := by
      refine Measurable.sumElim ?_ measurable_const
      exact Measurable.dite (β := MDagger ⊕ Unit) (s := (MDagger : Set M))
        ((measurable_inl (α := MDagger) (β := Unit)).comp measurable_id)
        measurable_const MDagger.measurableSet
    exact hg.comp hdec

@[simp]
theorem decimateCodeFull_encoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ)
    (K : Finset ℝ) (f t : M → Fin n → ℝ) (MDagger : Finset M) (m : MDagger) :
    (decimateCodeFull H ρDec ρDelta δ K f t MDagger).encoder m =
      addNoiseEncoder H ρDelta f t m.1 := by
  show (decimateCodeFull H ρDec ρDelta δ K f t MDagger).encoder m = _
  unfold decimateCodeFull; rfl

@[simp]
theorem decimateCodeFull_decoder {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ)
    (K : Finset ℝ) (f t : M → Fin n → ℝ) (MDagger : Finset M) (y : Fin n → ℝ) :
    (decimateCodeFull H ρDec ρDelta δ K f t MDagger).decoder y =
      match addNoiseDecoderFull H ρDec ρDelta δ K f t y with
      | Sum.inr () => Sum.inr ()
      | Sum.inl m => if hm : m ∈ MDagger then Sum.inl ⟨m, hm⟩ else Sum.inr () := by
  show (decimateCodeFull H ρDec ρDelta δ K f t MDagger).decoder y = _
  unfold decimateCodeFull; rfl

/-! ### 2. Helper bounds for `addNoiseDecoderFull` and `decimateCodeFull` -/

/-- Borel measurability of singleton `{Sum.inl m}` in `M ⊕ Unit`. -/
theorem measurableSet_singleton_inl_full {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (m : M) :
    MeasurableSet ({Sum.inl m} : Set (M ⊕ Unit)) := by
  classical
  have h : ({Sum.inl m} : Set (M ⊕ Unit)) =
      Sum.elim (fun a : M ↦ if a = m then (1 : ℝ) else 0) (fun _ : Unit ↦ 0) ⁻¹' {1} := by
    ext x; cases x with
    | inl a => simp [eq_comm]
    | inr u => simp
  rw [h]
  exact (measurableSet_singleton (1 : ℝ)).preimage
    ((Measurable.ite (measurableSet_singleton m) measurable_const measurable_const).sumElim
      measurable_const)

/-- Acceptance by `addNoiseDecoderFull` implies acceptance by `addNoiseDecoder`. -/
theorem addNoiseDecoderFull_eq_inl_imp_addNoiseDecoder {M : Type*} [MeasurableSpace M]
    {n : ℕ} {H : DeterministicCode M n} {ρDec ρDelta δ : ℝ} {K : Finset ℝ}
    {f t : M → Fin n → ℝ} {y : Fin n → ℝ} {c : M}
    (hy : addNoiseDecoderFull H ρDec ρDelta δ K f t y = Sum.inl c) :
    addNoiseDecoder H ρDec ρDelta δ K f t y = Sum.inl c := by
  classical
  rw [addNoiseDecoderFull_def] at hy
  split_ifs at hy with hdet
  cases Sum.inl.inj hy
  simp [addNoiseDecoder_def, hdet.1]

/-- Coordinatewise acceptance radius bound for `addNoiseDecoderFull`. -/
theorem addNoiseDecoderFull_eq_inl_coord_bound {M : Type*} [MeasurableSpace M]
    [Fintype M] {n : ℕ} {H : DeterministicCode M n} {ρDec ρDelta δ r γ : ℝ} {K : Finset ℝ}
    {f t : M → Fin n → ℝ} (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hδ0 : 0 < δ)
    (hf : IsOverlayCode r K γ f) {y : Fin n → ℝ} {c : M}
    (hy : addNoiseDecoderFull H ρDec ρDelta δ K f t y = Sum.inl c) (i : Fin n) :
    |y i - t c i - H.encoder c i| ≤
      Real.sqrt ((n : ℝ) * (1 + δ) * (ρDelta + ρDec)) := by
  classical
  rw [addNoiseDecoderFull_def] at hy
  split_ifs at hy with hdet
  rcases hdet with ⟨hdetK, hdet1⟩
  have hdec : H.decoder y = c := Sum.inl.inj hy
  rw [addNoiseDetector_def] at hdetK
  rw [hdec] at hdetK hdet1
  have hmem := hf.range_subset c i
  rw [overlayExtendedLevels_def, Finset.mem_insert] at hmem
  have h1δ : 0 ≤ 1 + δ := by linarith
  have hsq : (y i - t c i - H.encoder c i) ^ 2 ≤ (n : ℝ) * (1 + δ) * (ρDelta + ρDec) := by
    rcases hmem with hf1 | hfK
    · let I1 := Finset.univ.filter fun j : Fin n ↦ f c j = 1
      have hi1 : i ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf1⟩
      have hterm_le : (y i - t c i - H.encoder c i) ^ 2 / (ρDelta + ρDec) ≤
          (I1.card : ℝ) * (1 + δ) :=
        (Finset.single_le_sum (fun j _ ↦ by positivity) hi1).trans hdet1
      have hI1_le : (I1.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ I1).trans_eq (Fintype.card_fin n)
      have hdiv_le :
          (y i - t c i - H.encoder c i) ^ 2 / (ρDelta + ρDec) ≤ (n : ℝ) * (1 + δ) :=
        hterm_le.trans (mul_le_mul_of_nonneg_right hI1_le h1δ)
      exact (div_le_iff₀ (by positivity)).mp hdiv_le
    · let k := f c i
      let Ik := Finset.univ.filter fun j : Fin n ↦ f c j = k
      have hik : i ∈ Ik := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hk_ico := hf.subset_Ico k hfK
      have hden_pos : 0 < k ^ 2 * ρDelta + ρDec := by positivity
      have hterm_le : (y i - t c i - H.encoder c i) ^ 2 / (k ^ 2 * ρDelta + ρDec) ≤
          (overlayBlockSize K n : ℝ) * (1 + δ) := by
        exact (Finset.single_le_sum (fun j _ ↦ by positivity) hik).trans (hdetK k hfK)
      have hℓ_le : (overlayBlockSize K n : ℝ) ≤ (n : ℝ) := by
        rw [overlayBlockSize_def]; exact_mod_cast Nat.div_le_self n _
      have hdiv_le :
          (y i - t c i - H.encoder c i) ^ 2 / (k ^ 2 * ρDelta + ρDec) ≤ (n : ℝ) * (1 + δ) :=
        hterm_le.trans (mul_le_mul_of_nonneg_right hℓ_le h1δ)
      have hmul := (div_le_iff₀ hden_pos).mp hdiv_le
      have hk_sq : k ^ 2 ≤ 1 := by nlinarith [hk_ico.1, hk_ico.2]
      have hvar_le : k ^ 2 * ρDelta + ρDec ≤ ρDelta + ρDec := by nlinarith
      exact hmul.trans (mul_le_mul_of_nonneg_left hvar_le (by positivity))
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Deterministic per-coordinate bound `|x_i(c) + t_i(c)| ≤ √(n * ω_L)`. -/
theorem encoder_add_shift_abs_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] {n : ℕ} (hn : 1 ≤ n)
    (H : DeterministicCode M n) {ρDec ρDelta δ : ℝ} (hρDelta : 0 ≤ ρDelta) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (c : M) (i : Fin n) :
    |H.encoder c i + t c i| ≤
      Real.sqrt ((n : ℝ) * codePower (addNoiseCode H ρDec ρDelta δ K f t)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcw := codewordPower_addNoiseCode H (ρDec := ρDec) (δ := δ) hρDelta K f t c
  have hsum_eq :
      ∑ j : Fin n, ((H.encoder c j + t c j) ^ 2 + (f c j) ^ 2 * ρDelta) =
        (n : ℝ) * codewordPower (addNoiseCode H ρDec ρDelta δ K f t) c := by
    rw [hcw, mul_div_cancel₀ _ hn_pos.ne']
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq : (H.encoder c i + t c i) ^ 2 ≤
      (n : ℝ) * codePower (addNoiseCode H ρDec ρDelta δ K f t) := by
    have h1 : (H.encoder c i + t c i) ^ 2 ≤
        (H.encoder c i + t c i) ^ 2 + (f c i) ^ 2 * ρDelta :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hρDelta)
    have h2 : (H.encoder c i + t c i) ^ 2 + (f c i) ^ 2 * ρDelta ≤
        ∑ j : Fin n, ((H.encoder c j + t c j) ^ 2 + (f c j) ^ 2 * ρDelta) :=
      Finset.single_le_sum
        (f := fun j ↦ (H.encoder c j + t c j) ^ 2 + (f c j) ^ 2 * ρDelta)
        (fun j _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hρDelta))
        (Finset.mem_univ i)
    have h3 : (n : ℝ) * codewordPower (addNoiseCode H ρDec ρDelta δ K f t) c ≤
        (n : ℝ) * codePower (addNoiseCode H ρDec ρDelta δ K f t) :=
      mul_le_mul_of_nonneg_left (codewordPower_le_codePower _ c) hn_pos.le
    linarith [hsum_eq]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Power bound for `decimateCodeFull` in terms of `addNoiseCode`. -/
theorem decimateCodeFull_power_le {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta δ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    {MDagger : Finset M} (hMD : MDagger.Nonempty) :
    codePower (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ≤
      codePower (addNoiseCode H ρDec ρDelta δ K f t) := by
  have _ : Nonempty MDagger := ⟨⟨hMD.choose, hMD.choose_spec⟩⟩
  rw [codePower_of_nonempty]
  refine Finset.sup'_le _ _ fun m _ ↦ ?_
  have hcw_eq :
      codewordPower (decimateCodeFull H ρDec ρDelta δ K f t MDagger) m =
        codewordPower (addNoiseCode H ρDec ρDelta δ K f t) m.1 := by
    rw [codewordPower_def, codewordPower_def, decimateCodeFull_encoder, addNoiseCode_encoder]
  rw [hcw_eq]
  exact codewordPower_le_codePower _ m.1

/-- Rate formula for `decimateCodeFull`. -/
theorem decimateCodeFull_rate {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta δ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ) (MDagger : Finset M) :
    codeRate (decimateCodeFull H ρDec ρDelta δ K f t MDagger) =
      Real.log (MDagger.card : ℝ) / (n : ℝ) := by
  rw [codeRate_def (decimateCodeFull H ρDec ρDelta δ K f t MDagger), Fintype.card_coe]

/-- Per-shift-realization error bound for `addNoiseCodeFull`. -/
theorem addNoiseCodeFull_errorProb_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] {n : ℕ}
    (H : DeterministicCode M n) {ρDec ρDelta δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    {t : M → Fin n → ℝ} (ht1 : ∀ m i, f m i = 1 → t m i = 0) :
    codeErrorProb (addNoiseCodeFull H ρDec ρDelta δ K f t) ρDec ≤
      (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real
        {y | H.decoder y ≠ m}) / (Fintype.card M : ℝ) +
      ((overlayExtendedLevels K).card : ℝ) *
        Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * δ ^ 2) := by
  classical
  by_cases hM0 : Fintype.card M = 0
  · have hzero : codeErrorProb (addNoiseCodeFull H ρDec ρDelta δ K f t) ρDec = 0 := by
      simp [codeErrorProb_def, hM0]
    have hsum : (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real
        {y | H.decoder y ≠ m}) / (Fintype.card M : ℝ) = 0 := by
      simp [hM0]
    rw [hzero, hsum, zero_add]; positivity
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hf.subset_Ico 1 h1).2
  have hKt_card : ((overlayExtendedLevels K).card : ℝ) = (K.card : ℝ) + 1 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK]; push_cast; ring
  set ℓ := overlayBlockSize K n
  let S_err (m : M) : Set (Fin n → ℝ) := {y | H.decoder y ≠ m}
  rw [codeErrorProb_def]
  have hm_err (m : M) :
      ((addNoiseCodeFull H ρDec ρDelta δ K f t).encoder m ∗ iidGaussian n ρDec).real
        {y | (addNoiseCodeFull H ρDec ρDelta δ K f t).decoder y ≠ Sum.inl m} ≤
      ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m) +
        ((overlayExtendedLevels K).card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) := by
    let νm := (addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec
    let Ek (k : ℝ) : Set (Fin n → ℝ) :=
      {y | (ℓ : ℝ) * (1 + δ) <
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f m i = k),
          (y i - t m i - H.encoder m i) ^ 2 / (k ^ 2 * ρDelta + ρDec)}
    let I1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f m i = 1
    let E1 : Set (Fin n → ℝ) :=
      {y | (I1.card : ℝ) * (1 + δ) <
        ∑ i ∈ I1, (y i - t m i - H.encoder m i) ^ 2 / (ρDelta + ρDec)}
    have hsub_u :
        {y | (addNoiseCodeFull H ρDec ρDelta δ K f t).decoder y ≠ Sum.inl m} ⊆
          S_err m ∪ (E1 ∪ ⋃ k ∈ K, Ek k) := by
      intro y hy
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, S_err, Ek, E1] at hy ⊢
      by_cases hdec : H.decoder y = m
      · right
        rw [addNoiseCodeFull_decoder, addNoiseDecoderFull_def] at hy
        split_ifs at hy with hdet
        · exact (hy (congrArg Sum.inl hdec)).elim
        · rw [addNoiseDetectorFull_def, not_and] at hdet
          by_cases hK_ok : addNoiseDetector H ρDec ρDelta δ K f t y
          · left; have h1_bad := hdet hK_ok; push Not at h1_bad; rw [hdec] at h1_bad; exact h1_bad
          · right; rw [addNoiseDetector_def] at hK_ok; push Not at hK_ok
            rcases hK_ok with ⟨k, hkK, hk_gt⟩; rw [hdec] at hk_gt; exact ⟨k, hkK, hk_gt⟩
      · exact Or.inl hdec
    have hνm_eq : νm = (heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta + ρDec).map
        (fun g i ↦ H.encoder m i + t m i + g i) := by
      dsimp only [νm]
      rw [addNoiseEncoder_def, addNoiseEncoder_conv_iidGaussian, ← heteroGaussian_const,
        show (fun (p : (Fin n → ℝ) × (Fin n → ℝ)) i ↦
          H.encoder m i + t m i + p.1 i + p.2 i) =
          (fun p i ↦ p.1 i + p.2 i + (H.encoder m i + t m i)) by ext p i; ring,
        heteroGaussian_prod_add_shift_map
          (fun i ↦ mul_nonneg (sq_nonneg _) hρDelta.le) (fun _ ↦ hρDec.le)
          (fun i ↦ H.encoder m i + t m i),
        show (fun (g : Fin n → ℝ) (i : Fin n) ↦ g i + (H.encoder m i + t m i)) =
          (fun g i ↦ H.encoder m i + t m i + g i) by ext g i; ring]
    have hbk (k : ℝ) (hkK : k ∈ K) :
        νm.real (Ek k) ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) := by
      let Ik : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f m i = k
      have hIk_card : Ik.card = ℓ := hf.level_count m k hkK
      have hden_pos : 0 < k ^ 2 * ρDelta + ρDec := by positivity
      rcases Nat.eq_zero_or_pos ℓ with hℓ0 | _
      · have hIk0 : Finset.univ.filter (fun i : Fin n ↦ f m i = k) = ∅ :=
          Finset.card_eq_zero.mp (hIk_card.trans hℓ0)
        have hemp : Ek k = ∅ := by
          ext y; simp only [Ek, hℓ0, Nat.cast_zero, zero_mul, hIk0, Finset.sum_empty,
            lt_self_iff_false, mem_ofPred_eq, mem_empty_iff_false]
        rw [hemp, measureReal_empty]; exact Real.exp_nonneg _
      · let eIk : Fin ℓ ≃ Ik := (Ik.equivFin.trans (Equiv.cast (congrArg Fin hIk_card))).symm
        let varTot : Fin n → ℝ := fun i ↦ (f m i) ^ 2 * ρDelta + ρDec
        rw [hνm_eq, map_measureReal_apply (by fun_prop)
          (measurableSet_lt measurable_const (by fun_prop) : MeasurableSet (Ek k))]
        have hpre_eq : ((fun g i ↦ H.encoder m i + t m i + g i) ⁻¹' Ek k) =
            {g : Fin n → ℝ | (ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec) <
              ∑ i ∈ Ik, (g i) ^ 2} := by
          ext g; simp only [mem_preimage, Ek, Ik, mem_ofPred_eq]
          rw [← Finset.sum_div, lt_div_iff₀ hden_pos]
          simp only [show ∀ i, H.encoder m i + t m i + g i - t m i - H.encoder m i = g i from
            fun _ ↦ by ring]
        rw [hpre_eq,
          show {g : Fin n → ℝ | (ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec) <
              ∑ i ∈ Ik, (g i) ^ 2} =
            {g : Fin n → ℝ | (fun s c : ℝ ↦ c < s) (∑ i ∈ Ik, (g i) ^ 2)
              ((ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec))} from rfl,
          heteroGaussian_subFinset_sum_sq_zero_measureReal Ik hIk_card varTot _
            (fun s c ↦ c < s) (measurableSet_lt measurable_snd measurable_fst)]
        have hvar_sub : (fun j : Fin ℓ ↦ varTot (eIk j)) =
            fun _ : Fin ℓ ↦ k ^ 2 * ρDelta + ρDec := by
          ext j; dsimp only [varTot]; rw [(Finset.mem_filter.mp (eIk j).2).2]
        rw [hvar_sub, heteroGaussian_const]
        have hchi := chiSq_upper_tail ℓ hden_pos hδ0.le
        split_ifs at hchi with hle
        · refine hchi.trans_eq ?_; congr 1; ring
        · exact absurd hδ1.le hle
    have hb1 : νm.real E1 ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) := by
      have hden_pos : 0 < ρDelta + ρDec := by positivity
      have hI1_ge_ℓ : ℓ ≤ I1.card := by
        have hdisj1 :
            Disjoint I1 (K.biUnion fun k ↦ Finset.univ.filter fun i : Fin n ↦ f m i = k) := by
          rw [Finset.disjoint_left]; intro i hi1 hiK
          rcases Finset.mem_biUnion.mp hiK with ⟨k, hkK, hik⟩
          exact h1_notK ((Finset.mem_filter.mp hi1).2 ▸ (Finset.mem_filter.mp hik).2 ▸ hkK)
        have hdisjK : (K : Set ℝ).PairwiseDisjoint
            (fun k ↦ Finset.univ.filter fun i : Fin n ↦ f m i = k) := by
          intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hbi : Finset.univ =
            I1 ∪ K.biUnion (fun k ↦ Finset.univ.filter fun i : Fin n ↦ f m i = k) := by
          ext i; simp only [I1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            true_and, Finset.mem_biUnion, true_iff]
          have hm_ext := hf.range_subset m i
          rw [overlayExtendedLevels_def, Finset.mem_insert] at hm_ext
          rcases hm_ext with h1 | hkK
          · exact Or.inl h1
          · exact Or.inr ⟨f m i, hkK, rfl⟩
        have hcard_eq : n = I1.card + K.card * ℓ := by
          have hcard := congrArg Finset.card hbi
          rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj1,
            Finset.card_biUnion hdisjK] at hcard
          have hsum_k : ∑ k ∈ K, (Finset.univ.filter fun i : Fin n ↦ f m i = k).card =
              K.card * ℓ := by
            rw [Finset.sum_congr rfl fun k hk ↦ hf.level_count m k hk, Finset.sum_const,
              nsmul_eq_mul]; rfl
          omega
        have hmul_le : (K.card + 1) * ℓ ≤ n := by
          dsimp only [ℓ]; rw [overlayBlockSize_def, overlayExtendedLevels_def,
            Finset.card_insert_of_notMem h1_notK]
          exact Nat.mul_div_le n (K.card + 1)
        rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
      rcases Nat.eq_zero_or_pos I1.card with hI1_0 | _
      · have hI1_empty : I1 = ∅ := Finset.card_eq_zero.mp hI1_0
        have hemp : E1 = ∅ := by
          ext y; simp [E1, hI1_empty]
        rw [hemp, measureReal_empty]; exact Real.exp_nonneg _
      · let m₁ := I1.card
        let eI1 : Fin m₁ ≃ I1 :=
          (I1.equivFin.trans (Equiv.cast (congrArg Fin (rfl : I1.card = m₁)))).symm
        let varTot : Fin n → ℝ := fun i ↦ (f m i) ^ 2 * ρDelta + ρDec
        rw [hνm_eq, map_measureReal_apply (by fun_prop)
          (measurableSet_lt measurable_const (by fun_prop) : MeasurableSet E1)]
        have hpre_eq : ((fun g i ↦ H.encoder m i + t m i + g i) ⁻¹' E1) =
            {g : Fin n → ℝ |
              (m₁ : ℝ) * (1 + δ) * (ρDelta + ρDec) < ∑ i ∈ I1, (g i) ^ 2} := by
          ext g; simp only [mem_preimage, E1, mem_ofPred_eq]
          rw [← Finset.sum_div, lt_div_iff₀ hden_pos]
          refine iff_of_eq (congrArg ((m₁ : ℝ) * (1 + δ) * (ρDelta + ρDec) < ·)
            (Finset.sum_congr rfl fun i hi ↦ ?_))
          have hf1 : f m i = 1 := (Finset.mem_filter.mp hi).2
          rw [ht1 m i hf1]; ring
        rw [hpre_eq,
          show {g : Fin n → ℝ |
              (m₁ : ℝ) * (1 + δ) * (ρDelta + ρDec) < ∑ i ∈ I1, (g i) ^ 2} =
            {g : Fin n → ℝ | (fun s c : ℝ ↦ c < s) (∑ i ∈ I1, (g i) ^ 2)
              ((m₁ : ℝ) * (1 + δ) * (ρDelta + ρDec))} from rfl,
          heteroGaussian_subFinset_sum_sq_zero_measureReal I1 rfl varTot _
            (fun s c ↦ c < s) (measurableSet_lt measurable_snd measurable_fst)]
        have hvar_sub :
            (fun j : Fin m₁ ↦ varTot (eI1 j)) = fun _ : Fin m₁ ↦ ρDelta + ρDec := by
          ext j; dsimp only [varTot]; rw [(Finset.mem_filter.mp (eI1 j).2).2, one_pow, one_mul]
        rw [hvar_sub, heteroGaussian_const]
        have hchi := chiSq_upper_tail m₁ hden_pos hδ0.le
        split_ifs at hchi with hle
        · refine hchi.trans (Real.exp_le_exp.mpr ?_)
          have hm1_ge : (ℓ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hI1_ge_ℓ
          nlinarith [sq_nonneg δ]
        · exact absurd hδ1.le hle
    have hsum_k := (Finset.sum_le_sum fun k hk ↦ hbk k hk).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have hunion_le : νm.real (E1 ∪ ⋃ k ∈ K, Ek k) ≤
        ((overlayExtendedLevels K).card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) := by
      refine (measureReal_union_le E1 _).trans
        ((add_le_add hb1 ((measureReal_biUnion_finset_le K Ek).trans hsum_k)).trans_eq ?_)
      rw [hKt_card]; ring
    rw [addNoiseCodeFull_encoder]
    exact (measureReal_mono hsub_u (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hunion_le))
  have hsum_m := Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ hm_err m
  simp_rw [Finset.sum_add_distrib] at hsum_m
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card M : ℝ)] at hsum_m
  rw [div_le_iff₀ hM_pos, add_mul, div_mul_cancel₀ _ hM_pos.ne']
  exact hsum_m

/-- High-probability `addNoiseShiftMeasure` lower bound for good shifts `t` satisfying `t_i(m) = 0`
on `I₁`, the `addNoisePowerBound`, and the `addNoiseCodeFull` error bound. -/
theorem addNoiseShiftMeasure_good_set_ge {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [Nonempty M] {n : ℕ}
    (hn : 1 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f) :
    let rH := codeRate H.toStochasticCode
    let ωH := codePower H.toStochasticCode
    let ℓ := overlayBlockSize K n
    1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
      (addNoiseShiftMeasure M n ρDelta f).real
        {t : M → Fin n → ℝ |
          (∀ m i, f m i = 1 → t m i = 0) ∧
          codePower (addNoiseCode H ρDec ρDelta δ K f t) ≤ addNoisePowerBound ωH rH ρDelta K n ∧
          codeErrorProb (addNoiseCodeFull H ρDec ρDelta δ K f t) ρDec ≤
            codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
              Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) +
              ((overlayExtendedLevels K).card : ℝ) *
                Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2)} := by
  classical
  intro rH ωH ℓ
  let μT := addNoiseShiftMeasure M n ρDelta f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_bounds : ∀ m i, 0 ≤ f m i ∧ f m i ≤ 1 := fun m i ↦ by
    have hm := hf.range_subset m i
    rw [overlayExtendedLevels_def, Finset.mem_insert] at hm
    rcases hm with h1 | hK
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hf.subset_Ico _ hK).1, (hf.subset_Ico _ hK).2.le⟩
  have hexp_rH : (Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * rH) = 1 := by
    have hrH_eq : (n : ℝ) * rH = Real.log (Fintype.card M : ℝ) := by
      dsimp only [rH]; rw [codeRate_def, mul_div_cancel₀ _ hn_pos.ne']
    rw [neg_mul, Real.exp_neg, hrH_eq, Real.exp_log hM_pos, mul_inv_cancel₀ hM_pos.ne']
  let Bquad : ℝ := ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
    (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)))
  let Bcross : ℝ := 2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1))
  let Berr : ℝ := codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
    Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH))
  let NullSet1 : Set (M → Fin n → ℝ) := {t | ∃ m i, f m i = 1 ∧ t m i ≠ 0}
  let GoodQuad : Set (M → Fin n → ℝ) :=
    {t | ∀ m : M, (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad}
  let GoodCross : Set (M → Fin n → ℝ) :=
    {t | ∀ m : M, (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross}
  let S_err (m : M) : Set (Fin n → ℝ) := {y | H.decoder y ≠ m}
  have hS_err (m : M) : MeasurableSet (S_err m) :=
    (measurableSet_singleton m).compl.preimage H.measurable_decoder
  let GoodErr : Set (M → Fin n → ℝ) :=
    {t | (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m)) /
      (Fintype.card M : ℝ) ≤ Berr}
  have hGood_sub :
      (GoodQuad ∩ GoodCross ∩ GoodErr) \ NullSet1 ⊆
        {t : M → Fin n → ℝ |
          (∀ m i, f m i = 1 → t m i = 0) ∧
          codePower (addNoiseCode H ρDec ρDelta δ K f t) ≤ addNoisePowerBound ωH rH ρDelta K n ∧
          codeErrorProb (addNoiseCodeFull H ρDec ρDelta δ K f t) ρDec ≤
            Berr + ((overlayExtendedLevels K).card : ℝ) *
              Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2)} := by
    rintro t ⟨⟨⟨ht_quad, ht_cross⟩, ht_err⟩, ht_nnull⟩
    have ht1 : ∀ m i, f m i = 1 → t m i = 0 := fun m i hfm ↦ by
      by_contra htne; exact ht_nnull ⟨m, i, hfm, htne⟩
    refine ⟨ht1, ?_, ?_⟩
    · rw [addNoisePowerBound_def]
      exact (addNoiseCode_power_le H hρDelta.le K f t ht_quad ht_cross).trans_eq (by
        dsimp only [Bcross, Bquad, ωH, rH])
    · exact (addNoiseCodeFull_errorProb_le H hρDec hρDelta hδ0 hδ1 hf ht1).trans
        (add_le_add ht_err le_rfl)
  have hNullSet1 : μT.real NullSet1 = 0 := by
    have hsub_u : NullSet1 ⊆
        ⋃ p : M × Fin n, if f p.1 p.2 = 1 then {t | t p.1 p.2 ≠ 0} else ∅ := by
      intro t ⟨m, i, hf1, ht0⟩; exact mem_iUnion.mpr ⟨(m, i), by simp [hf1, ht0]⟩
    refine le_antisymm ((measureReal_mono hsub_u (measure_ne_top _ _)).trans ?_) measureReal_nonneg
    refine (measureReal_iUnion_fintype_le _).trans_eq (Finset.sum_eq_zero fun ⟨m, i⟩ _ ↦ ?_)
    split_ifs with hf1
    · have hmap := addNoiseShiftMeasure_eval_coord ρDelta f m i
      rw [hf1, one_pow, sub_self, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var] at hmap
      have hreal : μT.real {t : M → Fin n → ℝ | t m i ≠ 0} =
          (μT.map (fun t : M → Fin n → ℝ ↦ t m i)).real {x : ℝ | x ≠ 0} :=
        (map_measureReal_apply (by fun_prop)
          (show MeasurableSet {x : ℝ | x ≠ 0} from (measurableSet_singleton 0).compl)).symm
      rw [hreal, hmap, Measure.dirac_real_apply,
        Set.indicator_of_notMem (by simp only [mem_ofPred_eq, ne_eq, not_not])]
    · rw [measureReal_empty]
  have hGoodQuad_meas : MeasurableSet GoodQuad := by
    have heq : GoodQuad = ⋂ m : M,
        {t : M → Fin n → ℝ |
          (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad} := by
      ext t; simp only [GoodQuad, mem_ofPred_eq, mem_iInter]
    rw [heq]; refine MeasurableSet.iInter fun m ↦ measurableSet_le ?_ measurable_const
    have hm_meas : Measurable fun t : M → Fin n → ℝ ↦ t m := measurable_pi_apply m
    fun_prop
  have hGoodCross_meas : MeasurableSet GoodCross := by
    have heq : GoodCross = ⋂ m : M,
        {t : M → Fin n → ℝ | (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross} := by
      ext t; simp only [GoodCross, mem_ofPred_eq, mem_iInter]
    rw [heq]; refine MeasurableSet.iInter fun m ↦ measurableSet_le ?_ measurable_const
    have hm_meas : Measurable fun t : M → Fin n → ℝ ↦ t m := measurable_pi_apply m
    fun_prop
  have hGoodErr_meas : MeasurableSet GoodErr := by
    refine measurableSet_le ((Finset.measurable_sum Finset.univ fun m _ ↦ ?_).div_const _)
      measurable_const
    have heq :
        (fun t : M → Fin n → ℝ ↦
          ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m)) =
        fun t ↦ ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
          (S_err m).indicator (fun _ ↦ (1 : ℝ))
            (fun i ↦ H.encoder m i + t m i + p.1 i + p.2 i)
          ∂((heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).prod (iidGaussian n ρDec)) := by
      ext t
      rw [addNoiseEncoder_def, addNoiseEncoder_conv_iidGaussian]
      rw [map_measureReal_apply (by fun_prop) (hS_err m),
        ← integral_indicator_one ((hS_err m).preimage (by fun_prop))]
      rfl
    rw [heq]
    exact ((measurable_const.indicator (hS_err m)).comp
      (by fun_prop : Measurable fun u : (M → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        fun i ↦ H.encoder m i + u.1 m i + u.2.1 i + u.2.2 i)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hNull_meas : MeasurableSet NullSet1 := by
    have heq :
        NullSet1 = ⋃ p : M × Fin n, if f p.1 p.2 = 1 then {t | t p.1 p.2 ≠ 0} else ∅ := by
      ext t; simp only [NullSet1, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨m, i, hf1, ht0⟩; exact ⟨(m, i), by simp [hf1, ht0]⟩
      · rintro ⟨⟨m, i⟩, h⟩; split_ifs at h with hf1
        · exact ⟨m, i, hf1, h⟩
        · exact absurd h (Set.notMem_empty t)
    rw [heq]
    refine MeasurableSet.iUnion fun p ↦ ?_
    split_ifs
    · exact (measurableSet_singleton (0 : ℝ)).compl.preimage
        ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
    · exact MeasurableSet.empty
  let Good := (GoodQuad ∩ GoodCross ∩ GoodErr) \ NullSet1
  have hGood_meas : MeasurableSet Good :=
    ((hGoodQuad_meas.inter hGoodCross_meas).inter hGoodErr_meas).diff hNull_meas
  have hcompl_bound : μT.real Goodᶜ ≤ (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by
    have hcompl_eq : Goodᶜ = ((GoodQuadᶜ ∪ GoodCrossᶜ) ∪ GoodErrᶜ) ∪ NullSet1 := by
      ext t; simp only [Good, mem_compl_iff, Set.mem_sdiff, mem_inter_iff, mem_union]; tauto
    rw [hcompl_eq]
    calc
      μT.real (((GoodQuadᶜ ∪ GoodCrossᶜ) ∪ GoodErrᶜ) ∪ NullSet1)
        ≤ μT.real ((GoodQuadᶜ ∪ GoodCrossᶜ) ∪ GoodErrᶜ) + μT.real NullSet1 :=
          measureReal_union_le _ _
      _ = μT.real ((GoodQuadᶜ ∪ GoodCrossᶜ) ∪ GoodErrᶜ) := by rw [hNullSet1, add_zero]
      _ ≤ μT.real (GoodQuadᶜ ∪ GoodCrossᶜ) + μT.real GoodErrᶜ := measureReal_union_le _ _
      _ ≤ (μT.real GoodQuadᶜ + μT.real GoodCrossᶜ) + μT.real GoodErrᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (Real.exp (-(n : ℝ)) + Real.sqrt (2 / Real.pi) * Real.exp (-(n : ℝ))) +
            Real.exp (-(n : ℝ)) := add_le_add
          (add_le_add (addNoiseModification_badQuad_le hn hρDelta hf hexp_rH)
            (addNoiseModification_badCross_le hn H hρDelta hf_bounds hexp_rH))
          (addNoiseModification_badErr_le hn H hρDec hρDelta hf_bounds hexp_rH)
      _ = (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by ring
  have huniv : μT.real Good + μT.real Goodᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hGood_meas.compl, union_compl_self, probReal_univ]
  have hgood_ge : 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤ μT.real Good := by
    linarith
  exact hgood_ge.trans (measureReal_mono hGood_sub (measure_ne_top _ _))

end Papers.arxiv_2111_06386

end
