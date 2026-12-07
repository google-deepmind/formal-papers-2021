module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2106_07188.UnivariateLZ
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.MeasureTheory.Function.LorentzMultiplierDuality
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Anisotropic Lorentz–Zygmund Spaces on the Torus

This file formalizes iterated decreasing rearrangements, the anisotropic Lorentz–Zygmund space
$L^{*}_{\bar{p},\bar{\alpha},\bar{\tau}}(\mathbb{T}^m)$, and the coordinatewise zero-mean
subspace $\mathring{L}^{*}_{\bar{p},\bar{\alpha},\bar{\tau}}(\mathbb{T}^m)$ on
`UnitAddTorus (Fin m)` equipped with its Haar probability measure `volume`, under standard Lean
axioms.

## Main declarations

* Iterated rearrangement and anisotropic Lorentz–Zygmund space: `iteratedRearrangement`,
  `eIteratedLZProfileNorm`, `eAnisotropicLZNorm`, `anisotropicLZNorm`, `MemAnisotropicLZ`,
  `eAnisotropicLorentzNorm`, `MemAnisotropicLorentz`, `measurable_iteratedRearrangement_prod`,
  `iteratedRearrangement_congr_ae`, `iteratedRearrangement_antitone`,
  `iteratedRearrangement_add_le`, `iteratedRearrangement_finset_sum_le`,
  `iteratedRearrangement_prod`, `eAnisotropicLZNorm_prod`, `eAnisotropicLZNorm_one`,
  `eAnisotropicLZNorm_same_eq_eLpNorm`, `lintegral_mul_le_iteratedRearrangement`,
  `lintegral_enorm_mul_le_eAnisotropicLZNorm_mul`, `eAnisotropicLZNorm_const_one_lt_top`,
  `MemAnisotropicLZ.integrable`.
* Fourier uniqueness and coordinatewise zero mean: `ae_eq_zero_of_forall_mFourierCoeff_eq_zero`,
  `HasCoordZeroMean`, `MemZeroMeanAnisotropicLZ`, `hasCoordZeroMean_iff_mFourierCoeff_eq_zero`.

## Source correspondence

Corresponds to the anisotropic Lorentz–Zygmund definitions and properties in the Introduction of
G. Akishev, `arXiv:2106.07188v2` (lines 88–185 of `main.tex`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_07188

section SnocHelpers

private noncomputable def snocMeasurableEquiv (X : Type*) [MeasurableSpace X] (m : ℕ) :
    X × (Fin m → X) ≃ᵐ (Fin (m + 1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm

private lemma snocMeasurableEquiv_apply (X : Type*) [MeasurableSpace X] (m : ℕ)
    (p : X × (Fin m → X)) : snocMeasurableEquiv X m p = Fin.snoc p.2 p.1 :=
  Fin.insertNth_last' p.1 p.2

private lemma volume_preserving_snoc (X : Type*) [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (m : ℕ) :
    MeasurePreserving (snocMeasurableEquiv X m) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm

private lemma measurable_snoc {X : Type*} [MeasurableSpace X] {m : ℕ} :
    Measurable (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) := by
  rw [show (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) =
      (snocMeasurableEquiv X m) ∘ Prod.swap by ext ⟨_, _⟩ i; simp [snocMeasurableEquiv_apply]]
  exact (snocMeasurableEquiv X m).measurable.comp measurable_swap

private lemma measurable_init {X : Type*} [MeasurableSpace X] {m : ℕ} :
    Measurable (Fin.init : (Fin (m + 1) → X) → (Fin m → X)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)

private lemma lintegral_snoc_eq {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {m : ℕ} {f : (Fin (m + 1) → X) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x : Fin (m + 1) → X, f x =
      ∫⁻ xLast : X, ∫⁻ xInit : Fin m → X, f (Fin.snoc xInit xLast) := by
  have hmp := volume_preserving_snoc X m
  rw [← hmp.lintegral_comp_emb (snocMeasurableEquiv X m).measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod (fun a ↦ f (snocMeasurableEquiv X m a))
      (hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)]
  exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by rw [snocMeasurableEquiv_apply]

private lemma ae_snoc_of_ae {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {m : ℕ} {P : (Fin (m + 1) → X) → Prop} (hP : ∀ᵐ x : Fin (m + 1) → X, P x) :
    ∀ᵐ xLast : X, ∀ᵐ xInit : Fin m → X, P (Fin.snoc xInit xLast) :=
  Measure.ae_ae_of_ae_prod (p := fun q : X × (Fin m → X) ↦ P (Fin.snoc q.2 q.1))
    (((volume_preserving_snoc X m).quasiMeasurePreserving.ae hP).mono fun p hp ↦ by
      rwa [← snocMeasurableEquiv_apply])

private lemma setLIntegral_pi_Ioc_snoc {m : ℕ} {g : (Fin (m + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ t in Set.univ.pi fun _ : Fin (m + 1) ↦ Ioc (0 : ℝ) 1, g t =
      ∫⁻ tLast in Ioc (0 : ℝ) 1,
        ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1, g (Fin.snoc tInit tLast) := by
  have hmp := volume_preserving_snoc ℝ m
  have hpre : (snocMeasurableEquiv ℝ m) ⁻¹' (Set.univ.pi fun _ : Fin (m + 1) ↦ Ioc (0 : ℝ) 1) =
      Ioc (0 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1) := by
    ext ⟨_, _⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, snocMeasurableEquiv_apply]
    exact ⟨fun h ↦ ⟨by simpa using h (Fin.last m) (mem_univ _),
        fun i _ ↦ by simpa using h i.castSucc (mem_univ _)⟩,
      fun ⟨h1, h2⟩ j _ ↦ Fin.lastCases (by simpa using h1)
        (fun i ↦ by simpa using h2 i (mem_univ i)) j⟩
  rw [← hmp.setLIntegral_comp_preimage_emb (snocMeasurableEquiv ℝ m).measurableEmbedding g
      (Set.univ.pi fun _ : Fin (m + 1) ↦ Ioc (0 : ℝ) 1), hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod (fun a ↦ g (snocMeasurableEquiv ℝ m a))
      (hg.comp (snocMeasurableEquiv ℝ m).measurable).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
    setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ ?_
  rw [snocMeasurableEquiv_apply]

private lemma volume_fin0_univ : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 :=
  Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))

end SnocHelpers

section AnisotropicLZ

/-- Iterated decreasing rearrangement on `UnitAddTorus (Fin m)`: coordinate `0` is rearranged
innermost and coordinate `m - 1` outermost. -/
@[expose] def iteratedRearrangement :
    ∀ {m : ℕ}, (UnitAddTorus (Fin m) → ℝ≥0∞) → (Fin m → ℝ) → ℝ≥0∞
  | 0, f, _ => f Fin.elim0
  | m + 1, f, t => (volume : Measure UnitAddCircle).decreasingRearrangement
      (fun xLast ↦ iteratedRearrangement (fun xInit ↦ f (Fin.snoc xInit xLast)) (Fin.init t))
      (t (Fin.last m))

@[simp] theorem iteratedRearrangement_zero_dim (f : UnitAddTorus (Fin 0) → ℝ≥0∞)
    (t : Fin 0 → ℝ) : iteratedRearrangement f t = f Fin.elim0 := rfl

theorem iteratedRearrangement_succ {m : ℕ} (f : UnitAddTorus (Fin (m + 1)) → ℝ≥0∞)
    (t : Fin (m + 1) → ℝ) : iteratedRearrangement f t =
    (volume : Measure UnitAddCircle).decreasingRearrangement
      (fun xLast ↦ iteratedRearrangement (fun xInit ↦ f (Fin.snoc xInit xLast)) (Fin.init t))
      (t (Fin.last m)) := rfl

/-- Iterated Lorentz–Zygmund profile functional on `(0, 1]^m` for `g : (Fin m → ℝ) → ℝ≥0∞`. -/
@[expose] def eIteratedLZProfileNorm :
    ∀ {m : ℕ}, (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ((Fin m → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, _, g => g Fin.elim0
  | m + 1, p, α, τ, g => eLZProfileNorm1D (p (Fin.last m)) (α (Fin.last m)) (τ (Fin.last m))
      fun tLast ↦ eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
        fun tInit ↦ g (Fin.snoc tInit tLast)

@[simp] theorem eIteratedLZProfileNorm_zero_dim (p α τ : Fin 0 → ℝ) (g : (Fin 0 → ℝ) → ℝ≥0∞) :
    eIteratedLZProfileNorm p α τ g = g Fin.elim0 := rfl

theorem eIteratedLZProfileNorm_succ {m : ℕ} (p α τ : Fin (m + 1) → ℝ)
    (g : (Fin (m + 1) → ℝ) → ℝ≥0∞) : eIteratedLZProfileNorm p α τ g =
    eLZProfileNorm1D (p (Fin.last m)) (α (Fin.last m)) (τ (Fin.last m)) fun tLast ↦
      eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
        fun tInit ↦ g (Fin.snoc tInit tLast) := rfl

/-- Anisotropic Lorentz–Zygmund extended functional `‖f‖*_{p̄, ᾱ, τ̄}` on
`UnitAddTorus (Fin m)`. -/
@[expose] def eAnisotropicLZNorm {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) : ℝ≥0∞ := eIteratedLZProfileNorm p α τ (iteratedRearrangement (‖f ·‖ₑ))
theorem eAnisotropicLZNorm_def {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (p α τ : Fin m → ℝ) :
    eAnisotropicLZNorm f p α τ =
      eIteratedLZProfileNorm p α τ (iteratedRearrangement (‖f ·‖ₑ)) := rfl

/-- Real-valued anisotropic Lorentz–Zygmund functional on `UnitAddTorus (Fin m)`. -/
@[expose] def anisotropicLZNorm {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (p α τ : Fin m → ℝ) : ℝ :=
  (eAnisotropicLZNorm f p α τ).toReal
theorem anisotropicLZNorm_def {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (p α τ : Fin m → ℝ) :
    anisotropicLZNorm f p α τ = (eAnisotropicLZNorm f p α τ).toReal := rfl

/-- Membership in the anisotropic Lorentz–Zygmund space `L*_{p̄, ᾱ, τ̄}(𝕋^m)`. -/
@[expose] def MemAnisotropicLZ {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (p α τ : Fin m → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ eAnisotropicLZNorm f p α τ < ∞
@[simp, grind =] theorem memAnisotropicLZ_iff {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) :
    MemAnisotropicLZ f p α τ ↔ AEStronglyMeasurable f volume ∧ eAnisotropicLZNorm f p α τ < ∞ :=
  Iff.rfl

/-- Anisotropic Lorentz extended functional `‖f‖*_{p̄, τ̄}` (`ᾱ = 0`). -/
abbrev eAnisotropicLorentzNorm {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (p τ : Fin m → ℝ) : ℝ≥0∞ :=
  eAnisotropicLZNorm f p 0 τ

/-- Membership in the anisotropic Lorentz space `L*_{p̄, τ̄}(𝕋^m)` (`ᾱ = 0`). -/
abbrev MemAnisotropicLorentz {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) (p τ : Fin m → ℝ) : Prop :=
  MemAnisotropicLZ f p 0 τ

theorem measurable_iteratedRearrangement_prod :
    ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {F : Ω × UnitAddTorus (Fin m) → ℝ≥0∞},
      Measurable F →
      Measurable fun p : Ω × (Fin m → ℝ) ↦ iteratedRearrangement (fun x ↦ F (p.1, x)) p.2
  | 0, _, _, F, hF => by
      simp only [iteratedRearrangement_zero_dim]
      exact hF.comp (measurable_fst.prodMk measurable_const)
  | m + 1, Ω, _, F, hF => by
      have hF' : Measurable (fun q : (Ω × UnitAddCircle) × UnitAddTorus (Fin m) ↦
          F (q.1.1, Fin.snoc q.2 q.1.2)) := hF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snoc (X := UnitAddCircle)).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
      have hG : Measurable fun q : (Ω × (Fin m → ℝ)) × UnitAddCircle ↦
          iteratedRearrangement (fun xInit ↦ F (q.1.1, Fin.snoc xInit q.2)) q.1.2 :=
        (measurable_iteratedRearrangement_prod (m := m) (Ω := Ω × UnitAddCircle) hF').comp
          (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst))
      exact (PaperLib.MeasureTheory.Measurable.decreasingRearrangement_prod_right
        (ν := (volume : Measure UnitAddCircle)) hG).comp
        ((measurable_fst.prodMk (measurable_init.comp measurable_snd)).prodMk
          ((measurable_pi_apply (Fin.last m)).comp measurable_snd))

theorem measurable_iteratedRearrangement {m : ℕ} {f : UnitAddTorus (Fin m) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (iteratedRearrangement f) :=
  (measurable_iteratedRearrangement_prod (Ω := Unit) (hf.comp measurable_snd)).comp
    ((measurable_const : Measurable fun _ : Fin m → ℝ ↦ ()).prodMk measurable_id)

theorem measurable_eIteratedLZProfileNorm_prod :
    ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p α τ : Fin m → ℝ)
      {G : Ω × (Fin m → ℝ) → ℝ≥0∞}, Measurable G →
      Measurable fun ω : Ω ↦ eIteratedLZProfileNorm p α τ fun t ↦ G (ω, t)
  | 0, Ω, _, _, _, _, G, hG => by
      simp only [eIteratedLZProfileNorm_zero_dim]
      exact hG.comp ((measurable_id : Measurable (fun ω : Ω ↦ ω)).prodMk measurable_const)
  | m + 1, Ω, _, p, α, τ, G, hG => by
      have hG' : Measurable (fun q : (Ω × ℝ) × (Fin m → ℝ) ↦ G (q.1.1, Fin.snoc q.2 q.1.2)) :=
        hG.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snoc (X := ℝ)).comp
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
      have hIH := measurable_eIteratedLZProfileNorm_prod (m := m) (Ω := Ω × ℝ)
        (Fin.init p) (Fin.init α) (Fin.init τ) hG'
      have hw : Measurable fun q : Ω × ℝ ↦
          ENNReal.ofReal (lzWeight1D (p (Fin.last m)) (α (Fin.last m)) (τ (Fin.last m)) q.2) :=
        (ENNReal.measurable_ofReal.comp (measurable_lzWeight1D _ _ _)).comp measurable_snd
      exact (((hIH.pow_const _).mul hw).lintegral_prod_right').pow_const _

theorem iteratedRearrangement_mono_ae :
    ∀ {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℝ≥0∞},
      f₁ ≤ᵐ[volume] f₂ → ∀ t : Fin m → ℝ, iteratedRearrangement f₁ t ≤ iteratedRearrangement f₂ t
  | 0, f₁, f₂, h, _ => by
      by_contra hlt; have hle := ae_iff.1 h
      have huniv : ({y : UnitAddTorus (Fin 0) | ¬ f₁ y ≤ f₂ y} : Set _) = Set.univ := by
        ext y; simp only [mem_ofPred_eq, mem_univ, iff_true, Subsingleton.elim y Fin.elim0]
        exact hlt
      rw [huniv, measure_univ] at hle; exact one_ne_zero hle
  | m + 1, f₁, f₂, h, t => by
      have hslice : ∀ᵐ xLast : UnitAddCircle,
          iteratedRearrangement (fun xInit ↦ f₁ (Fin.snoc xInit xLast)) (Fin.init t) ≤
            iteratedRearrangement (fun xInit ↦ f₂ (Fin.snoc xInit xLast)) (Fin.init t) := by
        filter_upwards [ae_snoc_of_ae h] with xLast hxLast
        exact iteratedRearrangement_mono_ae hxLast (Fin.init t)
      exact (volume : Measure UnitAddCircle).decreasingRearrangement_mono_ae hslice (t (Fin.last m))

theorem iteratedRearrangement_mono {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℝ≥0∞}
    (h : f₁ ≤ f₂) (t : Fin m → ℝ) : iteratedRearrangement f₁ t ≤ iteratedRearrangement f₂ t :=
  iteratedRearrangement_mono_ae (ae_of_all _ h) t

theorem iteratedRearrangement_congr_ae {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℝ≥0∞}
    (h : f₁ =ᵐ[volume] f₂) (t : Fin m → ℝ) :
    iteratedRearrangement f₁ t = iteratedRearrangement f₂ t :=
  (iteratedRearrangement_mono_ae h.le t).antisymm (iteratedRearrangement_mono_ae h.symm.le t)

theorem measurable_iteratedRearrangement_of_aemeasurable {m : ℕ}
    {f : UnitAddTorus (Fin m) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    Measurable (iteratedRearrangement f) := by
  rw [show iteratedRearrangement f = iteratedRearrangement (hf.mk f) from
    funext (iteratedRearrangement_congr_ae hf.ae_eq_mk)]
  exact measurable_iteratedRearrangement hf.measurable_mk

theorem eIteratedLZProfileNorm_mono :
    ∀ {m : ℕ} {p α τ : Fin m → ℝ} (g₁ g₂ : (Fin m → ℝ) → ℝ≥0∞), (∀ j, 0 ≤ τ j) →
      (∀ t ∈ Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1, g₁ t ≤ g₂ t) →
      eIteratedLZProfileNorm p α τ g₁ ≤ eIteratedLZProfileNorm p α τ g₂
  | 0, _, _, _, _, _, _, hg => hg Fin.elim0 (fun j _ ↦ Fin.elim0 j)
  | m + 1, p, α, τ, g₁, g₂, hτ, hg =>
      eLZProfileNorm1D_mono (hτ (Fin.last m)) fun tLast htLast ↦
        eIteratedLZProfileNorm_mono (p := Fin.init p) (α := Fin.init α) (τ := Fin.init τ)
          (fun tInit ↦ g₁ (Fin.snoc tInit tLast)) (fun tInit ↦ g₂ (Fin.snoc tInit tLast))
          (fun j ↦ hτ j.castSucc) fun tInit htInit ↦ hg (Fin.snoc tInit tLast) fun j _ ↦
            Fin.lastCases (by simpa using htLast) (fun i ↦ by simpa using htInit i (mem_univ i)) j

theorem eAnisotropicLZNorm_congr_ae {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℂ}
    (h : f₁ =ᵐ[volume] f₂) (p α τ : Fin m → ℝ) :
    eAnisotropicLZNorm f₁ p α τ = eAnisotropicLZNorm f₂ p α τ := by
  unfold eAnisotropicLZNorm; congr 1; ext t
  exact iteratedRearrangement_congr_ae (h.mono fun _ hx ↦ congr_arg eNorm hx) t

theorem eAnisotropicLZNorm_mono_ae {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℂ}
    (h : ∀ᵐ x, ‖f₁ x‖ₑ ≤ ‖f₂ x‖ₑ) {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    eAnisotropicLZNorm f₁ p α τ ≤ eAnisotropicLZNorm f₂ p α τ :=
  eIteratedLZProfileNorm_mono _ _ hτ fun t _ ↦ iteratedRearrangement_mono_ae h t

theorem iteratedRearrangement_antitone :
    ∀ {m : ℕ} (f : UnitAddTorus (Fin m) → ℝ≥0∞) {t₁ t₂ : Fin m → ℝ},
      (∀ j, t₁ j ≤ t₂ j) → iteratedRearrangement f t₂ ≤ iteratedRearrangement f t₁
  | 0, _, _, _, _ => le_rfl
  | m + 1, _, _, _, ht => ((volume : Measure UnitAddCircle).decreasingRearrangement_mono
      (fun _ ↦ iteratedRearrangement_antitone _ fun j ↦ ht j.castSucc) _).trans
      ((volume : Measure UnitAddCircle).antitone_decreasingRearrangement _ (ht (Fin.last m)))

theorem iteratedRearrangement_eq_zero_of_one_le :
    ∀ {m : ℕ} (f : UnitAddTorus (Fin m) → ℝ≥0∞) {t : Fin m → ℝ},
      (∃ j, 1 ≤ t j) → iteratedRearrangement f t = 0
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | m + 1, f, t, ⟨j, hj⟩ => by
      refine Fin.lastCases (fun hlast ↦
        decreasingRearrangement_eq_zero_of_one_le volume _ hlast) (fun i hi ↦ ?_) j hj
      rw [iteratedRearrangement_succ, show (fun xLast : UnitAddCircle ↦
            iteratedRearrangement (fun xInit ↦ f (Fin.snoc xInit xLast)) (Fin.init t)) =
            fun _ ↦ 0 by ext xLast; exact iteratedRearrangement_eq_zero_of_one_le _ ⟨i, hi⟩]
      exact le_antisymm ((volume : Measure UnitAddCircle).decreasingRearrangement_le_iff.2
        (by simp)) zero_le

theorem iteratedRearrangement_const_mul :
    ∀ {m : ℕ} (f : UnitAddTorus (Fin m) → ℝ≥0∞) (a : ℝ≥0∞) (t : Fin m → ℝ),
      iteratedRearrangement (fun x ↦ a * f x) t = a * iteratedRearrangement f t
  | 0, _, _, _ => rfl
  | m + 1, f, a, t => by
      simp only [iteratedRearrangement_succ]
      rw [show (fun xLast : UnitAddCircle ↦
            iteratedRearrangement (fun xInit ↦ a * f (Fin.snoc xInit xLast)) (Fin.init t)) =
          fun xLast ↦ a * iteratedRearrangement (fun xInit ↦ f (Fin.snoc xInit xLast))
            (Fin.init t) by ext xLast; exact iteratedRearrangement_const_mul _ a (Fin.init t),
        (volume : Measure UnitAddCircle).decreasingRearrangement_const_mul]

@[simp] theorem iteratedRearrangement_zero {m : ℕ} (t : Fin m → ℝ) :
    iteratedRearrangement (0 : UnitAddTorus (Fin m) → ℝ≥0∞) t = 0 := by
  simpa [Pi.zero_def] using iteratedRearrangement_const_mul (0 : UnitAddTorus (Fin m) → ℝ≥0∞) 0 t

@[simp] theorem eIteratedLZProfileNorm_zero :
    ∀ {m : ℕ} (p α τ : Fin m → ℝ), (∀ j, 0 < τ j) → eIteratedLZProfileNorm p α τ (fun _ ↦ 0) = 0
  | 0, _, _, _, _ => rfl
  | m + 1, p, α, τ, hτ => by
      rw [eIteratedLZProfileNorm_succ]
      simp_rw [eIteratedLZProfileNorm_zero (Fin.init p) (Fin.init α) (Fin.init τ)
        fun j ↦ hτ j.castSucc]
      exact eLZProfileNorm1D_zero _ _ (hτ (Fin.last m))

theorem eIteratedLZProfileNorm_const_mul :
    ∀ {m : ℕ} (p α τ : Fin m → ℝ), (∀ j, 0 < τ j) → (a : ℝ≥0∞) →
      {g : (Fin m → ℝ) → ℝ≥0∞} → Measurable g →
      eIteratedLZProfileNorm p α τ (fun t ↦ a * g t) = a * eIteratedLZProfileNorm p α τ g
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, p, α, τ, hτ, a, g, hg => by
      rw [eIteratedLZProfileNorm_succ, eIteratedLZProfileNorm_succ,
        show (fun tLast ↦ eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
            (fun tInit ↦ a * g (Fin.snoc tInit tLast))) =
          fun tLast ↦ a * eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
            (fun tInit ↦ g (Fin.snoc tInit tLast)) by
          ext tLast; exact eIteratedLZProfileNorm_const_mul (Fin.init p) (Fin.init α) (Fin.init τ)
            (fun j ↦ hτ j.castSucc) a
            (hg.comp ((measurable_snoc (X := ℝ)).comp (measurable_id.prodMk measurable_const)))]
      exact eLZProfileNorm1D_const_mul (hτ (Fin.last m)) a
        (measurable_eIteratedLZProfileNorm_prod (Fin.init p) (Fin.init α) (Fin.init τ)
          (hg.comp ((measurable_snoc (X := ℝ)).comp (measurable_snd.prodMk measurable_fst))))

theorem eIteratedLZProfileNorm_const_mul_ne_top :
    ∀ {m : ℕ} (p α τ : Fin m → ℝ), (∀ j, 0 < τ j) → {a : ℝ≥0∞} → a ≠ ∞ →
      (g : (Fin m → ℝ) → ℝ≥0∞) →
      eIteratedLZProfileNorm p α τ (fun t ↦ a * g t) = a * eIteratedLZProfileNorm p α τ g
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, p, α, τ, hτ, a, ha, g => by
      rw [eIteratedLZProfileNorm_succ, eIteratedLZProfileNorm_succ]
      simp_rw [eIteratedLZProfileNorm_const_mul_ne_top (Fin.init p) (Fin.init α) (Fin.init τ)
        (fun j ↦ hτ j.castSucc) ha]
      exact eLZProfileNorm1D_const_mul_ne_top (hτ (Fin.last m)) ha _

theorem eAnisotropicLZNorm_const_smul {m : ℕ} (c : ℂ) (f : UnitAddTorus (Fin m) → ℂ)
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    eAnisotropicLZNorm (c • f) p α τ = ‖c‖ₑ * eAnisotropicLZNorm f p α τ := by
  unfold eAnisotropicLZNorm
  rw [show iteratedRearrangement (‖(c • f) ·‖ₑ) = fun t ↦ ‖c‖ₑ * iteratedRearrangement (‖f ·‖ₑ) t by
    ext t; simpa [eNorm_smul] using iteratedRearrangement_const_mul (‖f ·‖ₑ) ‖c‖ₑ t]
  exact eIteratedLZProfileNorm_const_mul_ne_top p α τ hτ eNorm_lt_top.ne _

@[simp] theorem eAnisotropicLZNorm_zero {m : ℕ} (p α : Fin m → ℝ) {τ : Fin m → ℝ}
    (hτ : ∀ j, 0 < τ j) : eAnisotropicLZNorm (0 : UnitAddTorus (Fin m) → ℂ) p α τ = 0 := by
  simpa using eAnisotropicLZNorm_const_smul 0 (0 : UnitAddTorus (Fin m) → ℂ) hτ

theorem iteratedRearrangement_add_le :
    ∀ {m : ℕ} (f g : UnitAddTorus (Fin m) → ℝ≥0∞) {t₁ t₂ : Fin m → ℝ},
      (∀ j, 0 ≤ t₁ j) → (∀ j, 0 ≤ t₂ j) →
      iteratedRearrangement (f + g) (t₁ + t₂) ≤
        iteratedRearrangement f t₁ + iteratedRearrangement g t₂
  | 0, _, _, _, _, _, _ => le_rfl
  | m + 1, f, g, _, _, ht₁, ht₂ => ((volume : Measure UnitAddCircle).decreasingRearrangement_mono
      (fun xLast ↦ iteratedRearrangement_add_le (fun xInit ↦ f (Fin.snoc xInit xLast))
        (fun xInit ↦ g (Fin.snoc xInit xLast)) (fun j ↦ ht₁ j.castSucc)
        (fun j ↦ ht₂ j.castSucc)) _).trans
      ((volume : Measure UnitAddCircle).decreasingRearrangement_add_le
        _ _ (ht₁ (Fin.last m)) (ht₂ (Fin.last m)))

theorem iteratedRearrangement_finset_sum_le {m : ℕ} {ι : Type*} :
    ∀ (S : Finset ι) (F : ι → UnitAddTorus (Fin m) → ℝ≥0∞) (t : Fin m → ℝ), (∀ j, 0 ≤ t j) →
      iteratedRearrangement (fun x ↦ ∑ i ∈ S, F i x) t ≤
        ∑ i ∈ S, iteratedRearrangement (F i) (fun j ↦ t j / (S.card : ℝ)) := by
  classical
  intro S; induction S using Finset.induction_on with
  | empty => intro F t _; simp [show (fun _ : UnitAddTorus (Fin m) ↦ (0 : ℝ≥0∞)) = 0 from rfl]
  | insert a T haT ih =>
      intro F t ht; by_cases hT : T = ∅
      · subst hT; simp
      · have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.nonempty_iff_ne_empty.2 hT).card_pos
        have hSpos : (0 : ℝ) < (insert a T).card := by
          rw [Finset.card_insert_of_notMem haT]; positivity
        let t₁ : Fin m → ℝ := fun j ↦ t j / ((insert a T).card : ℝ)
        let t₂ : Fin m → ℝ := fun j ↦ (T.card : ℝ) * (t j / ((insert a T).card : ℝ))
        have h1 : iteratedRearrangement (fun x ↦ ∑ i ∈ insert a T, F i x) t ≤
            iteratedRearrangement (F a) t₁ + iteratedRearrangement (fun x ↦ ∑ i ∈ T, F i x) t₂ := by
          rw [show (fun x ↦ ∑ i ∈ insert a T, F i x) = F a + fun x ↦ ∑ i ∈ T, F i x by
              ext x; exact Finset.sum_insert haT,
            show t = t₁ + t₂ by
              ext j; dsimp [t₁, t₂]
              rw [Finset.card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]; field_simp; ring]
          exact iteratedRearrangement_add_le _ _ (fun j ↦ div_nonneg (ht j) hSpos.le)
            (fun j ↦ mul_nonneg hTpos.le (div_nonneg (ht j) hSpos.le))
        refine h1.trans ((add_le_add_right (ih F t₂ fun j ↦
          mul_nonneg hTpos.le (div_nonneg (ht j) hSpos.le)) _).trans_eq ?_)
        rw [Finset.sum_insert haT]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; ext j; dsimp [t₂]; rw [mul_div_cancel_left₀ _ hTpos.ne']

theorem eIteratedLZProfileNorm_comp_div_const_le :
    ∀ {m : ℕ} (p α τ c : Fin m → ℝ), (∀ j, 0 < τ j) → (∀ j, 1 ≤ c j) →
      (g : (Fin m → ℝ) → ℝ≥0∞) →
      eIteratedLZProfileNorm p α τ (fun t ↦ g (fun j ↦ t j / c j)) ≤
        (∏ j : Fin m,
          ENNReal.ofReal (c j ^ (1 / p j) * (1 + |Real.logb 2 (c j)|) ^ max (-α j) 0)) *
          eIteratedLZProfileNorm p α τ g
  | 0, _, _, _, c, _, _, g => by
      rw [show (fun t : Fin 0 → ℝ ↦ g (fun j ↦ t j / c j)) = g by
        ext t; congr 1; funext j; exact Fin.elim0 j]; simp
  | m + 1, p, α, τ, c, hτ, hc, g => by
      rw [eIteratedLZProfileNorm_succ, eIteratedLZProfileNorm_succ, Fin.prod_univ_castSucc]
      set Cinit : ℝ≥0∞ := ∏ j : Fin m, ENNReal.ofReal (c j.castSucc ^ (1 / p j.castSucc) *
        (1 + |Real.logb 2 (c j.castSucc)|) ^ max (-α j.castSucc) 0)
      have hinner (tLast : ℝ) : eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
              (fun tInit ↦ g (fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) tInit tLast j / c j)) ≤
            Cinit * eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
              (fun tInit ↦ g (Fin.snoc tInit (tLast / c (Fin.last m)))) := by
        rw [show (fun tInit : Fin m → ℝ ↦
              g (fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) tInit tLast j / c j)) =
            fun tInit ↦ g (Fin.snoc (fun j : Fin m ↦ tInit j / Fin.init c j)
              (tLast / c (Fin.last m))) by
          ext tInit; congr 1; ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init]) j]
        exact eIteratedLZProfileNorm_comp_div_const_le (Fin.init p) (Fin.init α) (Fin.init τ)
          (Fin.init c) (fun j ↦ hτ j.castSucc) (fun j ↦ hc j.castSucc)
          (fun tInit ↦ g (Fin.snoc tInit (tLast / c (Fin.last m))))
      have h1 := (eLZProfileNorm1D_mono (p := p (Fin.last m)) (α := α (Fin.last m))
        (hτ (Fin.last m)).le fun tLast _ ↦ hinner tLast).trans_eq
        (eLZProfileNorm1D_const_mul_ne_top (hτ (Fin.last m))
          (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) _)
      have h3 := eLZProfileNorm1D_comp_div_const_le (p (Fin.last m)) (α (Fin.last m))
        (hτ (Fin.last m)) (hc (Fin.last m))
        (fun tLast ↦ eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
          (fun tInit ↦ g (Fin.snoc tInit tLast)))
      exact (h1.trans (mul_le_mul_right h3 Cinit)).trans_eq (by rw [← mul_assoc])

theorem eIteratedLZProfileNorm_add_le :
    ∀ {m : ℕ} (p α τ : Fin m → ℝ), (∀ j, 0 < τ j) →
      {g₁ g₂ : (Fin m → ℝ) → ℝ≥0∞} → Measurable g₁ → Measurable g₂ →
      eIteratedLZProfileNorm p α τ (g₁ + g₂) ≤
        (∏ j : Fin m, ENNReal.ofReal (2 ^ max (1 / τ j - 1) 0)) *
          (eIteratedLZProfileNorm p α τ g₁ + eIteratedLZProfileNorm p α τ g₂)
  | 0, _, _, _, _, _, _, _, _ => by simp
  | m + 1, p, α, τ, hτ, g₁, g₂, hg₁, hg₂ => by
      rw [eIteratedLZProfileNorm_succ, eIteratedLZProfileNorm_succ, eIteratedLZProfileNorm_succ,
        Fin.prod_univ_castSucc]
      set Cinit : ℝ≥0∞ := ∏ j : Fin m, ENNReal.ofReal (2 ^ max (1 / τ j.castSucc - 1) 0)
      have hinner (tLast : ℝ) : eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
              (fun tInit ↦ (g₁ + g₂) (Fin.snoc tInit tLast)) ≤
            Cinit * (eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
                (fun tInit ↦ g₁ (Fin.snoc tInit tLast)) +
              eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
                (fun tInit ↦ g₂ (Fin.snoc tInit tLast))) :=
        eIteratedLZProfileNorm_add_le (Fin.init p) (Fin.init α) (Fin.init τ) (fun j ↦ hτ j.castSucc)
          (hg₁.comp ((measurable_snoc (X := ℝ)).comp (measurable_id.prodMk measurable_const)))
          (hg₂.comp ((measurable_snoc (X := ℝ)).comp (measurable_id.prodMk measurable_const)))
      have hm₁ := measurable_eIteratedLZProfileNorm_prod (Fin.init p) (Fin.init α) (Fin.init τ)
        (hg₁.comp ((measurable_snoc (X := ℝ)).comp (measurable_snd.prodMk measurable_fst)))
      have hm₂ := measurable_eIteratedLZProfileNorm_prod (Fin.init p) (Fin.init α) (Fin.init τ)
        (hg₂.comp ((measurable_snoc (X := ℝ)).comp (measurable_snd.prodMk measurable_fst)))
      have h1 := (eLZProfileNorm1D_mono (p := p (Fin.last m)) (α := α (Fin.last m))
        (hτ (Fin.last m)).le fun tLast _ ↦ hinner tLast).trans_eq
        (eLZProfileNorm1D_const_mul_ne_top (hτ (Fin.last m))
          (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) _)
      have h2 := eLZProfileNorm1D_add_le (p := p (Fin.last m)) (α := α (Fin.last m))
        (hτ (Fin.last m)) hm₁ hm₂
      exact (h1.trans (mul_le_mul_right h2 Cinit)).trans_eq (by rw [← mul_assoc]; rfl)

theorem eAnisotropicLZNorm_add_le {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℂ}
    (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    eAnisotropicLZNorm (f₁ + f₂) p α τ ≤
      (∏ j : Fin m, ENNReal.ofReal (2 ^ (1 / p j + max (-α j) 0 + max (1 / τ j - 1) 0))) *
        (eAnisotropicLZNorm f₁ p α τ + eAnisotropicLZNorm f₂ p α τ) := by
  set r₁ := iteratedRearrangement (‖f₁ ·‖ₑ); set r₂ := iteratedRearrangement (‖f₂ ·‖ₑ)
  have hdiv : Measurable (fun t : Fin m → ℝ ↦ fun j ↦ t j / 2) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).div_const 2
  have hshift : ∀ t ∈ Set.univ.pi (fun _ : Fin m ↦ Ioc (0 : ℝ) 1),
      iteratedRearrangement (‖(f₁ + f₂) ·‖ₑ) t ≤ r₁ (fun j ↦ t j / 2) + r₂ (fun j ↦ t j / 2) :=
    fun t ht ↦ by
      have ht_nn : ∀ j, 0 ≤ t j / 2 := fun j ↦ by linarith [(ht j (mem_univ j)).1]
      have h1 := iteratedRearrangement_add_le (‖f₁ ·‖ₑ) (‖f₂ ·‖ₑ) ht_nn ht_nn
      rw [show (fun j ↦ t j / 2) + (fun j ↦ t j / 2) = t by ext j; simp] at h1
      exact (iteratedRearrangement_mono (fun x ↦ eNorm_add_le (f₁ x) (f₂ x)) t).trans h1
  have h1 := (eIteratedLZProfileNorm_mono _ _ (fun j ↦ (hτ j).le) hshift).trans
    (eIteratedLZProfileNorm_add_le p α τ hτ
      ((measurable_iteratedRearrangement_of_aemeasurable hf₁.eNorm).comp hdiv)
      ((measurable_iteratedRearrangement_of_aemeasurable hf₂.eNorm).comp hdiv))
  have hd₁ := eIteratedLZProfileNorm_comp_div_const_le p α τ (fun _ ↦ 2) hτ (fun _ ↦ one_le_two) r₁
  have hd₂ := eIteratedLZProfileNorm_comp_div_const_le p α τ (fun _ ↦ 2) hτ (fun _ ↦ one_le_two) r₂
  have hlog2 : 1 + |Real.logb 2 2| = 2 := by
    rw [Real.logb_self_eq_one one_lt_two, abs_one]; norm_num
  simp_rw [hlog2, ← Real.rpow_add two_pos] at hd₁ hd₂
  set C₁ := ∏ j : Fin m, ENNReal.ofReal (2 ^ max (1 / τ j - 1) 0)
  set C₂ := ∏ j : Fin m, ENNReal.ofReal (2 ^ (1 / p j + max (-α j) 0))
  refine (h1.trans (mul_le_mul_right (add_le_add hd₁ hd₂) C₁)).trans_eq ?_
  rw [← mul_add, ← mul_assoc]; congr 1; dsimp [C₁, C₂]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_comm (max (1 / τ j - 1) 0)]

theorem MemAnisotropicLZ.zero {m : ℕ} {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    MemAnisotropicLZ (0 : UnitAddTorus (Fin m) → ℂ) p α τ :=
  ⟨aestronglyMeasurable_zero, by simp [eAnisotropicLZNorm_zero p α hτ]⟩
theorem MemAnisotropicLZ.congr_ae {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} (hf₁ : MemAnisotropicLZ f₁ p α τ) (h : f₁ =ᵐ[volume] f₂) :
    MemAnisotropicLZ f₂ p α τ :=
  ⟨hf₁.1.congr h, (eAnisotropicLZNorm_congr_ae h p α τ).symm ▸ hf₁.2⟩
theorem MemAnisotropicLZ.const_smul {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) (hf : MemAnisotropicLZ f p α τ) (c : ℂ) :
    MemAnisotropicLZ (c • f) p α τ :=
  ⟨hf.1.const_smul c, (eAnisotropicLZNorm_const_smul c f hτ).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩
theorem MemAnisotropicLZ.neg {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} (hf : MemAnisotropicLZ f p α τ) : MemAnisotropicLZ (-f) p α τ :=
  ⟨hf.1.neg, by simpa [eAnisotropicLZNorm] using hf.2⟩
theorem MemAnisotropicLZ.add {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    (hf₁ : MemAnisotropicLZ f₁ p α τ) (hf₂ : MemAnisotropicLZ f₂ p α τ) :
    MemAnisotropicLZ (f₁ + f₂) p α τ :=
  ⟨hf₁.1.add hf₂.1, (eAnisotropicLZNorm_add_le hf₁.1 hf₂.1 hτ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
      (ENNReal.add_lt_top.2 ⟨hf₁.2, hf₂.2⟩))⟩
theorem MemAnisotropicLZ.sub {m : ℕ} {f₁ f₂ : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    (hf₁ : MemAnisotropicLZ f₁ p α τ) (hf₂ : MemAnisotropicLZ f₂ p α τ) :
    MemAnisotropicLZ (f₁ - f₂) p α τ := sub_eq_add_neg f₁ f₂ ▸ hf₁.add hτ hf₂.neg

theorem iteratedRearrangement_prod :
    ∀ {m : ℕ} (φ : ∀ _ : Fin m, UnitAddCircle → ℝ≥0∞) (t : Fin m → ℝ),
      iteratedRearrangement (fun x ↦ ∏ j, φ j (x j)) t =
        ∏ j, (volume : Measure UnitAddCircle).decreasingRearrangement (φ j) (t j)
  | 0, _, _ => by simp
  | m + 1, φ, t => by
      rw [iteratedRearrangement_succ, Fin.prod_univ_castSucc]
      simp_rw [show ∀ xLast : UnitAddCircle,
          iteratedRearrangement (fun xInit ↦ ∏ j, φ j (Fin.snoc (α := fun _ ↦ UnitAddCircle)
              xInit xLast j)) (Fin.init t) =
            (∏ j : Fin m, (volume : Measure UnitAddCircle).decreasingRearrangement
              (φ j.castSucc) (t j.castSucc)) * φ (Fin.last m) xLast from fun xLast ↦ by
        rw [show (fun xInit : UnitAddTorus (Fin m) ↦
              ∏ j, φ j (Fin.snoc (α := fun _ ↦ UnitAddCircle) xInit xLast j)) =
            fun xInit ↦ φ (Fin.last m) xLast * ∏ j : Fin m, φ j.castSucc (xInit j) by
          ext xInit; rw [Fin.prod_univ_castSucc, mul_comm]; simp [Fin.snoc_castSucc, Fin.snoc_last],
          iteratedRearrangement_const_mul,
          iteratedRearrangement_prod (fun j ↦ φ j.castSucc) (Fin.init t), mul_comm]; rfl]
      exact (volume : Measure UnitAddCircle).decreasingRearrangement_const_mul _ _ _

theorem eIteratedLZProfileNorm_prod :
    ∀ {m : ℕ} (p α τ : Fin m → ℝ), (∀ j, 0 < τ j) →
      (ψ : ∀ _ : Fin m, ℝ → ℝ≥0∞) → (∀ j, Measurable (ψ j)) →
      eIteratedLZProfileNorm p α τ (fun t ↦ ∏ j, ψ j (t j)) =
        ∏ j, eLZProfileNorm1D (p j) (α j) (τ j) (ψ j)
  | 0, _, _, _, _, _, _ => by simp
  | m + 1, p, α, τ, hτ, ψ, hψ => by
      rw [eIteratedLZProfileNorm_succ, Fin.prod_univ_castSucc]
      simp_rw [show ∀ tLast : ℝ,
          eIteratedLZProfileNorm (Fin.init p) (Fin.init α) (Fin.init τ)
              (fun tInit ↦ ∏ j, ψ j (Fin.snoc (α := fun _ ↦ ℝ) tInit tLast j)) =
            (∏ j : Fin m, eLZProfileNorm1D (p j.castSucc) (α j.castSucc) (τ j.castSucc)
              (ψ j.castSucc)) * ψ (Fin.last m) tLast from fun tLast ↦ by
        rw [show (fun tInit : Fin m → ℝ ↦
              ∏ j, ψ j (Fin.snoc (α := fun _ ↦ ℝ) tInit tLast j)) =
            fun tInit ↦ ψ (Fin.last m) tLast * ∏ j : Fin m, ψ j.castSucc (tInit j) by
          ext tInit; rw [Fin.prod_univ_castSucc, mul_comm]; simp [Fin.snoc_castSucc, Fin.snoc_last],
          eIteratedLZProfileNorm_const_mul (Fin.init p) (Fin.init α) (Fin.init τ)
            (fun j ↦ hτ j.castSucc) _
            (Finset.measurable_prod _ fun j _ ↦ (hψ j.castSucc).comp (measurable_pi_apply j)),
          eIteratedLZProfileNorm_prod (Fin.init p) (Fin.init α) (Fin.init τ)
            (fun j ↦ hτ j.castSucc) (fun j ↦ ψ j.castSucc) (fun j ↦ hψ j.castSucc), mul_comm]; rfl]
      exact eLZProfileNorm1D_const_mul (hτ (Fin.last m)) _ (hψ (Fin.last m))

theorem eAnisotropicLZNorm_prod {m : ℕ} (g : ∀ _ : Fin m, UnitAddCircle → ℂ)
    {p α τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    eAnisotropicLZNorm (fun x ↦ ∏ j, g j (x j)) p α τ =
      ∏ j, eLZNorm1D (g j) (p j) (α j) (τ j) := by
  unfold eAnisotropicLZNorm
  rw [show (‖(fun x : UnitAddTorus (Fin m) ↦ ∏ j, g j (x j)) ·‖ₑ) = fun x ↦ ∏ j, ‖g j (x j)‖ₑ by
      ext x; simp [eNorm_eq_nnNorm, nnNorm_prod],
    show iteratedRearrangement (fun x ↦ ∏ j, ‖g j (x j)‖ₑ) =
      fun t ↦ ∏ j, (volume : Measure UnitAddCircle).decreasingRearrangement (‖g j ·‖ₑ) (t j) by
      ext t; exact iteratedRearrangement_prod (fun j x ↦ ‖g j x‖ₑ) t]
  exact eIteratedLZProfileNorm_prod p α τ hτ
    (fun j ↦ (volume : Measure UnitAddCircle).decreasingRearrangement (‖g j ·‖ₑ))
    (fun j ↦ Measure.measurable_decreasingRearrangement _ _)

theorem eAnisotropicLZNorm_one (f : UnitAddTorus (Fin 1) → ℂ) (p α τ : Fin 1 → ℝ) :
    eAnisotropicLZNorm f p α τ = eLZNorm1D (fun u ↦ f (fun _ ↦ u)) (p 0) (α 0) (τ 0) := by
  rw [eAnisotropicLZNorm_def, eLZNorm1D_def, eIteratedLZProfileNorm_succ]; congr 1

private lemma lintegral_iteratedRearrangement_rpow_eq :
    ∀ {m : ℕ} {f : UnitAddTorus (Fin m) → ℝ≥0∞}, AEMeasurable f volume → {q : ℝ} → 0 < q →
      ∫⁻ t in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1, iteratedRearrangement f t ^ q =
        ∫⁻ x : UnitAddTorus (Fin m), f x ^ q
  | 0, f, _, q, _ => by
      have hpi : (Set.univ.pi fun _ : Fin 0 ↦ Ioc (0 : ℝ) 1) = Set.univ := by ext t; simp
      rw [hpi, Measure.restrict_univ, lintegral_unique, lintegral_unique, volume_fin0_univ,
        measure_univ, mul_one, mul_one]
      simp [Subsingleton.elim (α := UnitAddTorus (Fin 0)) _ Fin.elim0]
  | m + 1, f, hf, q, hq => by
      set f₀ := hf.mk f; have hf₀ : Measurable f₀ := hf.measurable_mk
      have hlhs : ∫⁻ x : UnitAddTorus (Fin (m + 1)), f x ^ q =
          ∫⁻ x : UnitAddTorus (Fin (m + 1)), f₀ x ^ q :=
        lintegral_congr_ae (hf.ae_eq_mk.mono fun _ hx ↦ by dsimp; rw [hx])
      rw [show iteratedRearrangement f = iteratedRearrangement f₀ from
            funext (iteratedRearrangement_congr_ae hf.ae_eq_mk), hlhs,
          setLIntegral_pi_Ioc_snoc ((measurable_iteratedRearrangement hf₀).pow_const q)]
      have hrearr_m : Measurable fun p : UnitAddCircle × (Fin m → ℝ) ↦
          iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit p.1)) p.2 :=
        measurable_iteratedRearrangement_prod
          (hf₀.comp ((measurable_snoc (X := UnitAddCircle)).comp
            (measurable_snd.prodMk measurable_fst)))
      have h1D (tInit : Fin m → ℝ) :
          ∫⁻ tLast in Ioc (0 : ℝ) 1, iteratedRearrangement f₀ (Fin.snoc tInit tLast) ^ q =
            ∫⁻ xLast : UnitAddCircle,
              iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit xLast)) tInit ^ q := by
        simp_rw [show ∀ tLast : ℝ, iteratedRearrangement f₀ (Fin.snoc tInit tLast) =
            (volume : Measure UnitAddCircle).decreasingRearrangement
              (fun xLast ↦ iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit xLast)) tInit)
              tLast from fun tLast ↦ by
            rw [iteratedRearrangement_succ, Fin.init_snoc, Fin.snoc_last]]
        rw [setLIntegral_Ioc_eq_Ioi_of_vanish _ fun tLast ht ↦ by
            rw [decreasingRearrangement_eq_zero_of_one_le volume _ ht, ENNReal.zero_rpow_of_pos hq]]
        exact (volume : Measure UnitAddCircle).lintegral_rpow_decreasingRearrangement
          (hrearr_m.comp (measurable_id.prodMk (measurable_const (a := tInit)))).aemeasurable hq
      rw [lintegral_lintegral_swap (((measurable_iteratedRearrangement hf₀).comp
          ((measurable_snoc (X := ℝ)).comp measurable_swap)).pow_const q).aemeasurable,
        setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun tInit _ ↦
          h1D tInit,
        lintegral_lintegral_swap ((hrearr_m.comp measurable_swap).pow_const q).aemeasurable,
        lintegral_congr (f := fun xLast ↦
          ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
            iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit xLast)) tInit ^ q)
          (g := fun xLast ↦ ∫⁻ xInit : UnitAddTorus (Fin m), f₀ (Fin.snoc xInit xLast) ^ q)
          fun xLast ↦ lintegral_iteratedRearrangement_rpow_eq
            (hf₀.comp ((measurable_snoc (X := UnitAddCircle)).comp
              (measurable_id.prodMk measurable_const))).aemeasurable hq]
      exact (lintegral_snoc_eq (hf₀.pow_const q).aemeasurable).symm

private lemma eIteratedLZProfileNorm_same_eq_lintegral :
    ∀ {m : ℕ} {q : ℝ}, 0 < q → {g : (Fin m → ℝ) → ℝ≥0∞} → Measurable g →
      eIteratedLZProfileNorm (fun _ ↦ q) 0 (fun _ ↦ q) g =
        (∫⁻ t in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1, g t ^ q) ^ (1 / q)
  | 0, q, hq, g, _ => by
      have hpi : (Set.univ.pi fun _ : Fin 0 ↦ Ioc (0 : ℝ) 1) = Set.univ := by ext t; simp
      rw [eIteratedLZProfileNorm_zero_dim, hpi, Measure.restrict_univ, lintegral_unique,
        volume_fin0_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
        ENNReal.rpow_one]
      simp [fun x : Fin 0 → ℝ ↦ Subsingleton.elim x Fin.elim0]
  | m + 1, q, hq, g, hg => by
      rw [eIteratedLZProfileNorm_succ, setLIntegral_pi_Ioc_snoc (hg.pow_const q),
        show Fin.init (fun _ : Fin (m + 1) ↦ q) = fun _ : Fin m ↦ q from rfl,
        show Fin.init (0 : Fin (m + 1) → ℝ) = 0 from rfl,
        show (fun tLast ↦ eIteratedLZProfileNorm (fun _ ↦ q) 0 (fun _ ↦ q)
            (fun tInit ↦ g (Fin.snoc tInit tLast))) = fun tLast ↦
          (∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
            g (Fin.snoc tInit tLast) ^ q) ^ (1 / q) from funext fun tLast ↦
          eIteratedLZProfileNorm_same_eq_lintegral hq
            (hg.comp ((measurable_snoc (X := ℝ)).comp
              (measurable_id.prodMk (measurable_const (a := tLast)))))]
      rw [eLZProfileNorm1D_def]; congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun tLast _ ↦ ?_
      have hw : lzWeight1D q 0 q tLast = 1 := by
        rw [lzWeight1D_def, zero_mul, Real.rpow_zero, one_mul, div_self hq.ne', sub_self,
          Real.rpow_zero]
      rw [show (0 : Fin (m + 1) → ℝ) (Fin.last m) = 0 from rfl, hw, ENNReal.ofReal_one, mul_one,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Specialization of `eAnisotropicLZNorm` at `ᾱ = 0` and `p_j = τ_j = q` to `eLpNorm`. -/
theorem eAnisotropicLZNorm_same_eq_eLpNorm {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (hf : AEStronglyMeasurable f volume) {q : ℝ} (hq : 0 < q) :
    eAnisotropicLZNorm f (fun _ ↦ q) 0 (fun _ ↦ q) =
      MeasureTheory.eLpNorm f (ENNReal.ofReal q) volume := by
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq.le]
  unfold eAnisotropicLZNorm
  rw [eIteratedLZProfileNorm_same_eq_lintegral hq
      (measurable_iteratedRearrangement_of_aemeasurable hf.eNorm),
    lintegral_iteratedRearrangement_rpow_eq hf.eNorm hq]

/-- **Iterated Hardy–Littlewood rearrangement inequality** on `UnitAddTorus (Fin m)`. -/
theorem lintegral_mul_le_iteratedRearrangement :
    ∀ {m : ℕ} {f g : UnitAddTorus (Fin m) → ℝ≥0∞},
      AEMeasurable f volume → AEMeasurable g volume →
      ∫⁻ x : UnitAddTorus (Fin m), f x * g x ≤
        ∫⁻ t in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
          iteratedRearrangement f t * iteratedRearrangement g t
  | 0, f, g, _, _ => by
      have hpi : (Set.univ.pi fun _ : Fin 0 ↦ Ioc (0 : ℝ) 1) = Set.univ := by ext t; simp
      rw [hpi, Measure.restrict_univ, lintegral_unique, lintegral_unique, volume_fin0_univ,
        measure_univ, mul_one, mul_one]
      simp [Subsingleton.elim (α := UnitAddTorus (Fin 0)) _ Fin.elim0]
  | m + 1, f, g, hf, hg => by
      set f₀ := hf.mk f; set g₀ := hg.mk g
      have hf₀ : Measurable f₀ := hf.measurable_mk; have hg₀ : Measurable g₀ := hg.measurable_mk
      have hlhs : ∫⁻ x : UnitAddTorus (Fin (m + 1)), f x * g x =
          ∫⁻ x : UnitAddTorus (Fin (m + 1)), f₀ x * g₀ x :=
        lintegral_congr_ae (hf.ae_eq_mk.mp (hg.ae_eq_mk.mono fun _ hg₀_eq hf₀_eq ↦ by
          dsimp; rw [hf₀_eq, hg₀_eq]))
      rw [hlhs, show iteratedRearrangement f = iteratedRearrangement f₀ from
          funext (iteratedRearrangement_congr_ae hf.ae_eq_mk),
        show iteratedRearrangement g = iteratedRearrangement g₀ from
          funext (iteratedRearrangement_congr_ae hg.ae_eq_mk)]
      have hf₀_r : Measurable fun p : UnitAddCircle × (Fin m → ℝ) ↦
          iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit p.1)) p.2 :=
        measurable_iteratedRearrangement_prod (hf₀.comp ((measurable_snoc (X := UnitAddCircle)).comp
          (measurable_snd.prodMk measurable_fst)))
      have hg₀_r : Measurable fun p : UnitAddCircle × (Fin m → ℝ) ↦
          iteratedRearrangement (fun xInit ↦ g₀ (Fin.snoc xInit p.1)) p.2 :=
        measurable_iteratedRearrangement_prod (hg₀.comp ((measurable_snoc (X := UnitAddCircle)).comp
          (measurable_snd.prodMk measurable_fst)))
      have h1D (tInit : Fin m → ℝ) :
          ∫⁻ xLast : UnitAddCircle,
              iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit xLast)) tInit *
                iteratedRearrangement (fun xInit ↦ g₀ (Fin.snoc xInit xLast)) tInit ≤
            ∫⁻ tLast in Ioc (0 : ℝ) 1,
              iteratedRearrangement f₀ (Fin.snoc tInit tLast) *
                iteratedRearrangement g₀ (Fin.snoc tInit tLast) := by
        have hhl := MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul
          (μ := (volume : Measure UnitAddCircle))
          (hf₀_r.comp (measurable_id.prodMk (measurable_const (a := tInit)))).aemeasurable
          (hg₀_r.comp (measurable_id.prodMk (measurable_const (a := tInit)))).aemeasurable
        rw [← setLIntegral_Ioc_eq_Ioi_of_vanish _ fun tLast ht ↦ by
            rw [decreasingRearrangement_eq_zero_of_one_le volume _ ht, zero_mul]] at hhl
        exact hhl.trans_eq (setLIntegral_congr_fun measurableSet_Ioc fun tLast _ ↦ by
          rw [iteratedRearrangement_succ, iteratedRearrangement_succ, Fin.init_snoc, Fin.snoc_last]
          rfl)
      calc ∫⁻ x : UnitAddTorus (Fin (m + 1)), f₀ x * g₀ x
          = ∫⁻ xLast : UnitAddCircle, ∫⁻ xInit : UnitAddTorus (Fin m),
              f₀ (Fin.snoc xInit xLast) * g₀ (Fin.snoc xInit xLast) :=
            lintegral_snoc_eq (hf₀.mul hg₀).aemeasurable
        _ ≤ ∫⁻ xLast : UnitAddCircle,
              ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
                iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit xLast)) tInit *
                  iteratedRearrangement (fun xInit ↦ g₀ (Fin.snoc xInit xLast)) tInit :=
            lintegral_mono fun xLast ↦ lintegral_mul_le_iteratedRearrangement
              (hf₀.comp ((measurable_snoc (X := UnitAddCircle)).comp
                (measurable_id.prodMk measurable_const))).aemeasurable
              (hg₀.comp ((measurable_snoc (X := UnitAddCircle)).comp
                (measurable_id.prodMk measurable_const))).aemeasurable
        _ = ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
              ∫⁻ xLast : UnitAddCircle,
                iteratedRearrangement (fun xInit ↦ f₀ (Fin.snoc xInit xLast)) tInit *
                  iteratedRearrangement (fun xInit ↦ g₀ (Fin.snoc xInit xLast)) tInit := by
            rw [lintegral_lintegral_swap]; exact (hf₀_r.mul hg₀_r).aemeasurable
        _ ≤ ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
              ∫⁻ tLast in Ioc (0 : ℝ) 1,
                iteratedRearrangement f₀ (Fin.snoc tInit tLast) *
                  iteratedRearrangement g₀ (Fin.snoc tInit tLast) :=
            setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
              fun tInit _ ↦ h1D tInit
        _ = ∫⁻ tLast in Ioc (0 : ℝ) 1,
              ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
                iteratedRearrangement f₀ (Fin.snoc tInit tLast) *
                  iteratedRearrangement g₀ (Fin.snoc tInit tLast) := by
            rw [lintegral_lintegral_swap]
            exact (((measurable_iteratedRearrangement hf₀).mul
              (measurable_iteratedRearrangement hg₀)).comp
                (measurable_snoc (X := ℝ))).aemeasurable
        _ = _ := (setLIntegral_pi_Ioc_snoc
              ((measurable_iteratedRearrangement hf₀).mul
                (measurable_iteratedRearrangement hg₀))).symm

private lemma lintegral_pi_Ioc_mul_le_eIteratedLZProfileNorm :
    ∀ {m : ℕ} {q τ : Fin m → ℝ}, (∀ j, 1 < q j) → (∀ j, 1 < τ j) → (β : Fin m → ℝ) →
      {g₁ g₂ : (Fin m → ℝ) → ℝ≥0∞} → Measurable g₁ → Measurable g₂ →
      let q' := fun j ↦ q j / (q j - 1); let τ' := fun j ↦ τ j / (τ j - 1)
      ∫⁻ t in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1, g₁ t * g₂ t ≤
        eIteratedLZProfileNorm q β τ g₁ * eIteratedLZProfileNorm q' (-β) τ' g₂
  | 0, _, _, _, _, _, _, _, _, _ => by
      have hpi : (Set.univ.pi fun _ : Fin 0 ↦ Ioc (0 : ℝ) 1) = Set.univ := by ext t; simp
      rw [hpi, Measure.restrict_univ, lintegral_unique, volume_fin0_univ, mul_one]
      simp [fun x : Fin 0 → ℝ ↦ Subsingleton.elim x Fin.elim0]
  | m + 1, q, τ, hq, hτ, β, g₁, g₂, hg₁, hg₂ => by
      dsimp only
      let q' : Fin (m + 1) → ℝ := fun j ↦ q j / (q j - 1)
      let τ' : Fin (m + 1) → ℝ := fun j ↦ τ j / (τ j - 1)
      rw [show (∫⁻ t in Set.univ.pi fun _ : Fin (m + 1) ↦ Ioc (0 : ℝ) 1, g₁ t * g₂ t) =
          ∫⁻ tLast in Ioc (0 : ℝ) 1,
            ∫⁻ tInit in Set.univ.pi fun _ : Fin m ↦ Ioc (0 : ℝ) 1,
              g₁ (Fin.snoc tInit tLast) * g₂ (Fin.snoc tInit tLast) from
        setLIntegral_pi_Ioc_snoc (hg₁.mul hg₂),
        eIteratedLZProfileNorm_succ, eIteratedLZProfileNorm_succ]
      have hm₁ := measurable_eIteratedLZProfileNorm_prod (Fin.init q) (Fin.init β) (Fin.init τ)
        (hg₁.comp ((measurable_snoc (X := ℝ)).comp (measurable_snd.prodMk measurable_fst)))
      have hm₂ := measurable_eIteratedLZProfileNorm_prod (Fin.init q') (Fin.init (-β)) (Fin.init τ')
        (hg₂.comp ((measurable_snoc (X := ℝ)).comp (measurable_snd.prodMk measurable_fst)))
      exact (setLIntegral_mono' measurableSet_Ioc fun tLast _ ↦
        lintegral_pi_Ioc_mul_le_eIteratedLZProfileNorm
          (fun j ↦ hq j.castSucc) (fun j ↦ hτ j.castSucc) (Fin.init β)
          (hg₁.comp ((measurable_snoc (X := ℝ)).comp (measurable_id.prodMk measurable_const)))
          (hg₂.comp ((measurable_snoc (X := ℝ)).comp
            (measurable_id.prodMk measurable_const)))).trans
        (lintegral_Ioc_mul_le_eLZProfileNorm1D (hq (Fin.last m)) (hτ (Fin.last m))
          (β (Fin.last m)) hm₁ hm₂)

/-- **Iterated Hardy–Littlewood–Hölder duality** for the anisotropic Lorentz–Zygmund space. -/
theorem lintegral_enorm_mul_le_eAnisotropicLZNorm_mul {m : ℕ}
    {f g : UnitAddTorus (Fin m) → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {q τ : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    (hτ : ∀ j, 1 < τ j) (β : Fin m → ℝ) :
    let q' := fun j ↦ q j / (q j - 1); let τ' := fun j ↦ τ j / (τ j - 1)
    ∫⁻ x : UnitAddTorus (Fin m), ‖f x‖ₑ * ‖g x‖ₑ ≤
      eAnisotropicLZNorm f q β τ * eAnisotropicLZNorm g q' (-β) τ' :=
  (lintegral_mul_le_iteratedRearrangement hf.eNorm hg.eNorm).trans
    (lintegral_pi_Ioc_mul_le_eIteratedLZProfileNorm hq hτ β
      (measurable_iteratedRearrangement_of_aemeasurable hf.eNorm)
      (measurable_iteratedRearrangement_of_aemeasurable hg.eNorm))

theorem eAnisotropicLZNorm_const_one_lt_top {m : ℕ} {p τ : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) (hτ : ∀ j, 0 < τ j) (α : Fin m → ℝ) :
    eAnisotropicLZNorm (fun _ ↦ (1 : ℂ)) p α τ < ∞ := by
  rw [show (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ)) = fun _ ↦ ∏ _ : Fin m, (1 : ℂ) by ext; simp,
    eAnisotropicLZNorm_prod (fun _ _ ↦ (1 : ℂ)) hτ]
  exact ENNReal.prod_lt_top fun j _ ↦ eLZNorm1D_const_one_lt_top (hp j) (hτ j) (α j)

/-- **$L^1$ embedding** of `L*_{p̄, ᾱ, τ̄}(𝕋^m)`. -/
theorem MemAnisotropicLZ.integrable {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    {p α τ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hτ : ∀ j, 1 < τ j)
    (hf : MemAnisotropicLZ f p α τ) : Integrable f volume := by
  refine ⟨hf.1, ?_⟩
  have hduality := lintegral_enorm_mul_le_eAnisotropicLZNorm_mul hf.1
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ))
      volume) hp hτ α
  have hconst_lt : eAnisotropicLZNorm (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ))
      (fun j ↦ p j / (p j - 1)) (-α) (fun j ↦ τ j / (τ j - 1)) < ∞ :=
    eAnisotropicLZNorm_const_one_lt_top
      (fun j ↦ div_pos (zero_lt_one.trans (hp j)) (sub_pos.2 (hp j)))
      (fun j ↦ div_pos (zero_lt_one.trans (hτ j)) (sub_pos.2 (hτ j))) (-α)
  change ∫⁻ x : UnitAddTorus (Fin m), ‖f x‖ₑ < ∞
  rw [show (∫⁻ x : UnitAddTorus (Fin m), ‖f x‖ₑ) =
    ∫⁻ x : UnitAddTorus (Fin m), ‖f x‖ₑ * ‖(1 : ℂ)‖ₑ by simp]
  exact hduality.trans_lt (ENNReal.mul_lt_top hf.2 hconst_lt)

end AnisotropicLZ

section FourierUniquenessAndZeroMean

/-- Uniqueness of Fourier coefficients for integrable functions on `UnitAddTorus (Fin m)`. -/
theorem ae_eq_zero_of_forall_mFourierCoeff_eq_zero {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : UnitAddTorus (Fin m) → E} (hf : Integrable f volume)
    (h : ∀ k : Fin m → ℤ, UnitAddTorus.mFourierCoeff f k = 0) : f =ᵐ[volume] 0 := by
  have hint_cont : ∀ φ : C(UnitAddTorus (Fin m), ℂ), Integrable (fun x ↦ φ x • f x) volume :=
    fun φ ↦ hf.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
  have hint_zero : ∀ φ : C(UnitAddTorus (Fin m), ℂ), ∫ x, φ x • f x = 0 := fun φ ↦ by
    let L : C(UnitAddTorus (Fin m), ℂ) →ₗ[ℂ] E :=
      { toFun := fun ψ ↦ ∫ x, ψ x • f x
        map_add' := fun ψ₁ ψ₂ ↦ by
          simp only [ContinuousMap.add_apply, add_smul]
          exact integral_add (hint_cont ψ₁) (hint_cont ψ₂)
        map_smul' := fun c ψ ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact MeasureTheory.integral_smul c _ }
    let Lc := L.mkContinuous (∫ x, ‖f x‖) fun ψ ↦ by
      refine (norm_integral_le_of_norm_le (hf.norm.const_mul ‖ψ‖) (ae_of_all _ fun x ↦ ?_)).trans_eq
        (by rw [integral_const_mul, mul_comm])
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg _)
    have hspan : Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin m))) ≤
        LinearMap.ker (Lc : _ →ₗ[ℂ] E) :=
      Submodule.span_le.2 <| range_subset_iff.2 fun k ↦ LinearMap.mem_ker.2 <| by
        change ∫ x, UnitAddTorus.mFourier k x • f x = 0
        simpa [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using h (-k)
    have htop := Submodule.topologicalClosure_minimal _ hspan Lc.isClosed_ker
    rw [UnitAddTorus.span_mFourier_closure_eq_top, top_le_iff] at htop
    exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
  exact hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ by
    simpa [Complex.coe_smul] using hint_zero
      ⟨fun x ↦ (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩

theorem ae_eq_of_forall_mFourierCoeff_eq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : UnitAddTorus (Fin m) → E} (hf : Integrable f volume) (hg : Integrable g volume)
    (h : ∀ k : Fin m → ℤ, UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k) :
    f =ᵐ[volume] g := by
  have hsub : f - g =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_mFourierCoeff_eq_zero (hf.sub hg) fun k ↦ by
      have hk := h k
      simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.sub_apply,
        smul_sub] at hk ⊢
      have hm (h₀ : UnitAddTorus (Fin m) → E) (hh₀ : Integrable h₀ volume) :
          Integrable (fun x ↦ UnitAddTorus.mFourier (-k) x • h₀ x) volume :=
        hh₀.bdd_smul ‖UnitAddTorus.mFourier (-k)‖
          (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
          (ae_of_all _ (UnitAddTorus.mFourier (-k)).norm_coe_le_norm)
      rw [integral_sub (hm f hf) (hm g hg), hk, sub_self]
  filter_upwards [hsub] with x hx; simpa [sub_eq_zero] using hx

/-- Predicate asserting that `f : UnitAddTorus (Fin m) → ℂ` has zero mean in every coordinate
almost everywhere. -/
@[expose] def HasCoordZeroMean {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) : Prop :=
  ∀ j : Fin m, ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin m))),
    ∫ u : UnitAddCircle, f (Function.update x j u) = 0
theorem hasCoordZeroMean_def {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ) : HasCoordZeroMean f ↔
    ∀ j : Fin m, ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin m))),
      ∫ u : UnitAddCircle, f (Function.update x j u) = 0 := Iff.rfl

/-- Membership in the coordinatewise zero-mean anisotropic Lorentz–Zygmund subspace
`L̊*_{p̄, ᾱ, τ̄}(𝕋^m)`. -/
@[expose] def MemZeroMeanAnisotropicLZ {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) : Prop := MemAnisotropicLZ f p α τ ∧ HasCoordZeroMean f
@[simp, grind =] theorem memZeroMeanAnisotropicLZ_iff {m : ℕ} (f : UnitAddTorus (Fin m) → ℂ)
    (p α τ : Fin m → ℝ) :
    MemZeroMeanAnisotropicLZ f p α τ ↔ MemAnisotropicLZ f p α τ ∧ HasCoordZeroMean f := Iff.rfl

theorem HasCoordZeroMean.of_forall {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    (h : ∀ j : Fin m, ∀ x : UnitAddTorus (Fin m),
      ∫ u : UnitAddCircle, f (Function.update x j u) = 0) :
    HasCoordZeroMean f := fun j ↦ ae_of_all _ (h j)

private lemma coord_integral_congr_ae {n : ℕ} (j : Fin (n + 1))
    {f g : UnitAddTorus (Fin (n + 1)) → ℂ} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (n + 1)))),
      ∫ u : UnitAddCircle, f (Function.update x j u) =
        ∫ u : UnitAddCircle, g (Function.update x j u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j
  have hslice : ∀ᵐ y : UnitAddTorus (Fin n), ∀ᵐ u : UnitAddCircle,
      f (j.insertNth u y) = g (j.insertNth u y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (he.symm.quasiMeasurePreserving.ae hfg))
  filter_upwards [(measurePreserving_snd.comp he).quasiMeasurePreserving.ae hslice] with x hx
  refine integral_congr_ae ?_; filter_upwards [hx] with u hu
  rw [show (Prod.snd ∘ ⇑e) x = j.removeNth x from rfl] at hu
  simpa [Fin.insertNth_removeNth] using hu

theorem HasCoordZeroMean.congr_ae {m : ℕ} {f g : UnitAddTorus (Fin m) → ℂ}
    (hf : HasCoordZeroMean f) (hfg : f =ᵐ[volume] g) : HasCoordZeroMean g := by
  cases m with
  | zero => intro j; exact Fin.elim0 j
  | succ n =>
      intro j; filter_upwards [hf j, coord_integral_congr_ae j hfg] with x hfx heq; rw [← heq, hfx]

/-- Exact Fourier characterization of coordinatewise zero mean on `UnitAddTorus (Fin m)`. -/
theorem hasCoordZeroMean_iff_mFourierCoeff_eq_zero {m : ℕ} {f : UnitAddTorus (Fin m) → ℂ}
    (hf : Integrable f volume) :
    HasCoordZeroMean f ↔
      ∀ k : Fin m → ℤ, (∃ j : Fin m, k j = 0) → UnitAddTorus.mFourierCoeff f k = 0 := by
  cases m with
  | zero =>
      simp only [HasCoordZeroMean, IsEmpty.forall_iff, true_iff]
      rintro k ⟨j, _⟩; exact Fin.elim0 j
  | succ n =>
      constructor
      · rintro hfzm k ⟨j, hkj⟩
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j
        have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j
        have hf_k : Integrable (fun x ↦ UnitAddTorus.mFourier (-k) x • f x) volume :=
          hf.bdd_smul ‖UnitAddTorus.mFourier (-k)‖
            (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
            (ae_of_all _ (UnitAddTorus.mFourier (-k)).norm_coe_le_norm)
        have hcomp : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦
            UnitAddTorus.mFourier (-k) (e.symm p) • f (e.symm p)) (volume.prod volume) :=
          (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hf_k
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          ← he.symm.integral_comp' (fun x ↦ UnitAddTorus.mFourier (-k) x • f x),
          Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hcomp]
        have hslice_zero : ∀ᵐ y : UnitAddTorus (Fin n),
            ∫ u : UnitAddCircle, f (j.insertNth u y) = 0 := by
          let N : Set (UnitAddTorus (Fin n)) :=
            {y : UnitAddTorus (Fin n) | ∫ u : UnitAddCircle, f (j.insertNth u y) ≠ 0}
          have hpre : e.symm ⁻¹' {x : UnitAddTorus (Fin (n + 1)) |
                ∫ u : UnitAddCircle, f (Function.update x j u) ≠ 0} =
              (Set.univ : Set UnitAddCircle) ×ˢ N := by
            ext ⟨u₀, y⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, true_and, N]
            rw [show (fun u : UnitAddCircle ↦ f (Function.update (e.symm (u₀, y)) j u)) =
                fun u : UnitAddCircle ↦ f (j.insertNth u y) by
              ext u; change f (Function.update (j.insertNth u₀ y) j u) = f (j.insertNth u y)
              rw [Fin.update_insertNth]]
          have hzero : (volume.prod volume) ((Set.univ : Set UnitAddCircle) ×ˢ N) = 0 := by
            rw [← hpre, ← Measure.volume_eq_prod,
              he.symm.measure_preimage_emb e.symm.measurableEmbedding]
            exact ae_iff.1 (hfzm j)
          rw [Measure.prod_prod, measure_univ, one_mul] at hzero; exact ae_iff.2 hzero
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hslice_zero] with y hy
        have hconst (u : UnitAddCircle) : UnitAddTorus.mFourier (-k) (e.symm (u, y)) =
            ∏ i : Fin n, fourier (-k (j.succAbove i)) (y i) := by
          change ∏ r : Fin (n + 1), fourier (-k r)
            (j.insertNth (α := fun _ ↦ UnitAddCircle) u y r) = _
          rw [j.prod_univ_succAbove]
          simp [hkj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        change ∫ u : UnitAddCircle, UnitAddTorus.mFourier (-k) (e.symm (u, y)) •
          f (j.insertNth u y) = 0
        simp_rw [hconst, smul_eq_mul, integral_const_mul, hy, mul_zero]
      · intro hcoeff j
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j
        have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) j
        have hf_prod : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦ f (e.symm p))
            (volume.prod volume) :=
          (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hf
        let M : UnitAddTorus (Fin n) → ℂ := fun y ↦ ∫ u : UnitAddCircle, f (j.insertNth u y)
        have hM_coeff : ∀ l : Fin n → ℤ, UnitAddTorus.mFourierCoeff M l = 0 := fun l ↦ by
          have hint : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦
              UnitAddTorus.mFourier (-l) p.2 • f (e.symm p)) (volume.prod volume) :=
            hf_prod.bdd_smul ‖UnitAddTorus.mFourier (-l)‖
              ((UnitAddTorus.mFourier (-l)).continuous.aestronglyMeasurable.comp_measurable
                measurable_snd)
              (ae_of_all _ fun p ↦ (UnitAddTorus.mFourier (-l)).norm_coe_le_norm p.2)
          calc UnitAddTorus.mFourierCoeff M l
              = ∫ y : UnitAddTorus (Fin n), UnitAddTorus.mFourier (-l) y • M y :=
                TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume M l
            _ = ∫ y : UnitAddTorus (Fin n),
                  ∫ u : UnitAddCircle, UnitAddTorus.mFourier (-l) y • f (j.insertNth u y) :=
                integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [M]; simp only [integral_const_mul])
            _ = ∫ p : UnitAddCircle × UnitAddTorus (Fin n),
                  UnitAddTorus.mFourier (-l) p.2 • f (e.symm p) :=
                (MeasureTheory.integral_prod_symm _ hint).symm
            _ = UnitAddTorus.mFourierCoeff f (j.insertNth (α := fun _ ↦ ℤ) 0 l) := by
                rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
                  ← he.symm.integral_comp' (fun x ↦
                    UnitAddTorus.mFourier (-(j.insertNth (α := fun _ ↦ ℤ) 0 l)) x • f x),
                  Measure.volume_eq_prod]
                refine integral_congr_ae (ae_of_all _ fun ⟨u, y⟩ ↦ ?_)
                have hmf : UnitAddTorus.mFourier (-(j.insertNth (α := fun _ ↦ ℤ) 0 l))
                    (e.symm (u, y)) = UnitAddTorus.mFourier (-l) y := by
                  change ∏ r : Fin (n + 1), fourier (-(j.insertNth (α := fun _ ↦ ℤ) 0 l r))
                      (j.insertNth (α := fun _ ↦ UnitAddCircle) u y r) =
                    ∏ i : Fin n, fourier (-l i) (y i)
                  rw [j.prod_univ_succAbove]
                  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                change UnitAddTorus.mFourier (-l) y • f (e.symm (u, y)) =
                  UnitAddTorus.mFourier (-(j.insertNth (α := fun _ ↦ ℤ) 0 l)) (e.symm (u, y)) •
                    f (e.symm (u, y))
                rw [hmf]
            _ = 0 := hcoeff (j.insertNth (α := fun _ ↦ ℤ) 0 l) ⟨j, Fin.insertNth_apply_same _ _ _⟩
        filter_upwards [(measurePreserving_snd.comp he).quasiMeasurePreserving.ae
          (ae_eq_zero_of_forall_mFourierCoeff_eq_zero hf_prod.integral_prod_right hM_coeff)]
          with x hx
        rw [show (fun u : UnitAddCircle ↦ f (Function.update x j u)) =
            fun u : UnitAddCircle ↦ f (j.insertNth u (j.removeNth x)) by
          ext u; rw [Fin.insertNth_removeNth]]
        exact hx

theorem hasCoordZeroMean_mFourier_iff {m : ℕ} (k : Fin m → ℤ) :
    HasCoordZeroMean (fun x : UnitAddTorus (Fin m) ↦ UnitAddTorus.mFourier k x) ↔
      ∀ j : Fin m, k j ≠ 0 := by
  have hint : Integrable (fun x : UnitAddTorus (Fin m) ↦ UnitAddTorus.mFourier k x) volume :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hasCoordZeroMean_iff_mFourierCoeff_eq_zero hint]
  have hsingle (n : Fin m → ℤ) :
      (Pi.single k (1 : ℂ) : (Fin m → ℤ) → ℂ) n = if n = k then 1 else 0 :=
    Pi.single_apply k (1 : ℂ) n
  simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, hsingle]
  exact ⟨fun h j hkj ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using h k ⟨j, hkj⟩),
    fun hk n ⟨j, hnj⟩ ↦ ite_eq_right_iff.2 fun h ↦ absurd (h ▸ hnj) (hk j)⟩

theorem memZeroMeanAnisotropicLZ_mFourier {m : ℕ} (k : Fin m → ℤ) (hk : ∀ j, k j ≠ 0)
    {p τ : Fin m → ℝ} (hp : ∀ j, 0 < p j) (hτ : ∀ j, 0 < τ j) (α : Fin m → ℝ) :
    MemZeroMeanAnisotropicLZ (fun x : UnitAddTorus (Fin m) ↦ UnitAddTorus.mFourier k x)
      p α τ := by
  refine ⟨⟨(UnitAddTorus.mFourier k).continuous.aestronglyMeasurable, ?_⟩,
    (hasCoordZeroMean_mFourier_iff k).2 hk⟩
  have hle : eAnisotropicLZNorm (fun x : UnitAddTorus (Fin m) ↦ UnitAddTorus.mFourier k x)
      p α τ ≤ eAnisotropicLZNorm (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ)) p α τ := by
    refine eAnisotropicLZNorm_mono_ae (ae_of_all _ fun x ↦ ?_) fun j ↦ (hτ j).le
    have hnorm : ‖UnitAddTorus.mFourier k x‖ = 1 := by simp [UnitAddTorus.mFourier, norm_prod]
    rw [eNorm_eq_nnNorm, eNorm_one]; exact_mod_cast hnorm.le
  exact hle.trans_lt (eAnisotropicLZNorm_const_one_lt_top hp hτ α)

end FourierUniquenessAndZeroMean

end Papers.arxiv_2106_07188
