module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2105_02986.RandomPhaseRate

import Mathlib.Probability.Independence.Integration

/-!
# Canonical Uniform-Phase Product Space and Random-RIS Joint Witness

This module constructs the canonical uniform phase-shift probability measure
`uniformPhaseMeasure` on $[0, 2\pi] \subseteq \mathbb{R}$, extends `RisSystemSpace` to the
product probability space `RandomPhaseRisSpace` equipped with i.i.d.
$\theta_n \sim \mathrm{Unif}[0, 2\pi]$ phase coordinates `randTheta` independent of all channel,
pilot-noise, symbol, and receiver-noise variables, and establishes a multi-AP, multi-user,
multi-RIS, multi-element joint non-vacuity witness for `RandomPhaseRate.lean` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».uniformPhaseMeasure`,
  `Papers.«arxiv-2105.02986».isProbabilityMeasure_uniformPhaseMeasure`,
  `Papers.«arxiv-2105.02986».RandomPhaseRisSpace`,
  `Papers.«arxiv-2105.02986».randomPhaseRisMeasure`,
  `Papers.«arxiv-2105.02986».isProbabilityMeasure_randomPhaseRisMeasure`,
  `Papers.«arxiv-2105.02986».randTheta`, `Papers.«arxiv-2105.02986».randTheta_apply`,
  `Papers.«arxiv-2105.02986».isUniform_randTheta`,
  `Papers.«arxiv-2105.02986».iIndepFun_randTheta`:
  canonical product probability space carrying i.i.d. $\mathrm{Unif}[0, 2\pi]$ RIS phase shifts
  alongside all five stochastic families of `RisSystemSpace`.
* `Papers.«arxiv-2105.02986».intendedDomain_random_uniform_phase_ris_witness`:
  multi-AP ($M = 2$), multi-user ($K = 2$), multi-RIS ($S = 2$), multi-element ($N = 2$) joint
  non-vacuity witness under i.i.d. $\mathrm{Unif}[0, 2\pi]$ RIS phase shifts, verifying feasible
  AP power budgets, strictly positive cross-AP RIS correlation, strictly positive achievable rates
  matching `closedFormRateCascaded`, the Shannon mutual-information lower bound, and strictly
  positive `sumRate` and `minUserRate`.

## Source correspondence

* Section III & Section IV (`ICC_B_arxiv.tex`, lines 97–168,
  Section III, Theorem 1, Eq. (12)): canonical stochastic realization of the
  $\theta_n \sim \mathrm{Unif}[0, 2\pi]$ RIS phase-shift configuration and joint theorem witness.

## Formalization notes

See `README.md#formalization-notes` for why shared user-to-RIS Rayleigh fading links preserve a
strictly positive `crossApRatePenalty` even under i.i.d. $\mathrm{Unif}[0, 2\pi]$ random RIS
phase shifts, as witnessed directly by `intendedDomain_random_uniform_phase_ris_witness`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Canonical i.i.d. `Unif[0, 2π]` RIS phase probability space -/

/-- Canonical uniform probability measure on $[0, 2\pi] \subseteq \mathbb{R}$, modeling each
random RIS phase shift $\theta_n \sim \mathrm{Unif}[0, 2\pi]$. -/
noncomputable def uniformPhaseMeasure : Measure ℝ :=
  (volume : Measure ℝ)[|Set.Icc 0 (2 * Real.pi)]

instance isProbabilityMeasure_uniformPhaseMeasure : IsProbabilityMeasure uniformPhaseMeasure := by
  unfold uniformPhaseMeasure
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp only [Real.volume_Icc, sub_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  · simp [Real.volume_Icc, ENNReal.mul_ne_top]

/-- Canonical product sample space `(Fin N → ℝ) × RisSystemSpace M K S N τc` carrying
i.i.d. uniform phase shifts $\theta_n \sim \mathrm{Unif}[0, 2\pi]$ alongside all five stochastic
families of `RisSystemSpace`. -/
abbrev RandomPhaseRisSpace (M K S N τc : ℕ) : Type :=
  (Fin N → ℝ) × RisSystemSpace M K S N τc

/-- Canonical product probability measure `randomPhaseRisMeasure β₂ βd` on
`RandomPhaseRisSpace M K S N τc`, giving i.i.d. $\mathrm{Unif}[0, 2\pi]$ RIS phases independent
of `risSystemMeasure β₂ βd`. -/
noncomputable def randomPhaseRisMeasure {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) : Measure (RandomPhaseRisSpace M K S N τc) :=
  (Measure.pi fun _ : Fin N ↦ uniformPhaseMeasure).prod (risSystemMeasure β₂ βd)

instance isProbabilityMeasure_randomPhaseRisMeasure {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) :
    IsProbabilityMeasure
      (randomPhaseRisMeasure (M := M) (K := K) (S := S) (N := N) (τc := τc) β₂ βd) := by
  unfold randomPhaseRisMeasure
  infer_instance

/-- Random RIS phase-shift coordinate $\boldsymbol{\theta}(\omega) \in \mathbb{R}^N$ on
`RandomPhaseRisSpace`. -/
@[expose] def randTheta {M K S N τc : ℕ} (ω : RandomPhaseRisSpace M K S N τc) : Fin N → ℝ := ω.1

@[simp, grind =] theorem randTheta_apply {M K S N τc : ℕ}
    (ω : RandomPhaseRisSpace M K S N τc) : randTheta ω = ω.1 := rfl

/-- Each phase coordinate `ω ↦ randTheta ω n` is uniformly distributed on $[0, 2\pi]$ under
`randomPhaseRisMeasure β₂ βd`. -/
theorem isUniform_randTheta {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) (n : Fin N) :
    MeasureTheory.pdf.IsUniform
      (fun ω : RandomPhaseRisSpace M K S N τc ↦ randTheta ω n)
      (Set.Icc 0 (2 * Real.pi)) (randomPhaseRisMeasure β₂ βd) := by
  change HasLaw (Function.eval n ∘ Prod.fst) uniformPhaseMeasure (randomPhaseRisMeasure β₂ βd)
  unfold randomPhaseRisMeasure
  exact ((measurePreserving_eval (fun _ : Fin N ↦ uniformPhaseMeasure) n).comp
    measurePreserving_fst).hasLaw

/-- The random RIS phase shifts `ω ↦ randTheta ω n` are mutually independent across elements
$n \in \mathrm{Fin}\;N$ under `randomPhaseRisMeasure β₂ βd`. -/
theorem iIndepFun_randTheta {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    iIndepFun (fun (n : Fin N) (ω : RandomPhaseRisSpace M K S N τc) ↦ randTheta ω n)
      (randomPhaseRisMeasure β₂ βd) := by
  refine (iIndepFun_iff_hasLaw_pi_pi (fun n ↦ isUniform_randTheta β₂ βd n)).mpr ?_
  unfold randomPhaseRisMeasure
  exact measurePreserving_fst.hasLaw

/-! ### Independence pullbacks on `RandomPhaseRisSpace` -/

section RandomPhaseIndep

private lemma indepFun_prod_left {α β γ₁ γ₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X₂ : β → γ₁} {Y₂ : β → γ₂} (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (hXY : X₂ ⟂ᵢ[μ₂] Y₂) :
    (fun p : α × β ↦ (p.1, X₂ p.2)) ⟂ᵢ[μ₁.prod μ₂] (fun p : α × β ↦ Y₂ p.2) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hXY ⊢
  intro s t hs ht
  have hs_meas : MeasurableSet ((fun p : α × β ↦ (p.1, X₂ p.2)) ⁻¹' s) :=
    (measurable_fst.prodMk (hX₂.comp measurable_snd)) hs
  have ht_meas : MeasurableSet ((fun p : α × β ↦ Y₂ p.2) ⁻¹' t) :=
    (hY₂.comp measurable_snd) ht
  rw [Measure.prod_apply (hs_meas.inter ht_meas), Measure.prod_apply hs_meas]
  have hslice : ∀ a : α, μ₂ (Prod.mk a ⁻¹'
      ((fun p : α × β ↦ (p.1, X₂ p.2)) ⁻¹' s ∩ (fun p : α × β ↦ Y₂ p.2) ⁻¹' t)) =
      μ₂ (Prod.mk a ⁻¹' ((fun p : α × β ↦ (p.1, X₂ p.2)) ⁻¹' s)) * μ₂ (Y₂ ⁻¹' t) := by
    intro a
    change μ₂ (X₂ ⁻¹' (Prod.mk a ⁻¹' s) ∩ Y₂ ⁻¹' t) =
      μ₂ (X₂ ⁻¹' (Prod.mk a ⁻¹' s)) * μ₂ (Y₂ ⁻¹' t)
    exact hXY (Prod.mk a ⁻¹' s) t (measurable_const.prodMk measurable_id hs) ht
  simp_rw [hslice]
  rw [lintegral_mul_const' _ _ (measure_ne_top μ₂ _)]
  congr 1
  exact ((measurePreserving_snd (μ := μ₁) (ν := μ₂)).measure_preimage
    (hY₂ ht).nullMeasurableSet).symm

private lemma indepFun_randTheta_sys {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) :
    (randTheta (M := M) (K := K) (S := S) (N := N) (τc := τc)) ⟂ᵢ[randomPhaseRisMeasure β₂ βd]
      (fun ω ↦ ((fun p : Fin S × Fin K ↦ sysH2 p.1 p.2 ω.2,
        fun p : Fin M × Fin K ↦ sysHd p.1 p.2 ω.2), fun m ↦ sysW m ω.2)) := by
  have hfst_snd : (Prod.fst : RandomPhaseRisSpace M K S N τc → Fin N → ℝ)
      ⟂ᵢ[randomPhaseRisMeasure β₂ βd] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw).mpr HasLaw.id
  exact hfst_snd.comp measurable_id
    (by fun_prop : Measurable fun y : RisSystemSpace M K S N τc ↦ ((y.1.1.1, y.1.1.2), y.1.2))

private lemma indepFun_randThetaHW_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) :
    (fun ω : RandomPhaseRisSpace M K S N τc ↦
        (randTheta ω, ((fun p : Fin S × Fin K ↦ sysH2 p.1 p.2 ω.2,
          fun p : Fin M × Fin K ↦ sysHd p.1 p.2 ω.2), fun m ↦ sysW m ω.2)))
      ⟂ᵢ[randomPhaseRisMeasure β₂ βd] (fun ω k' ↦ sysS k' ω.2) := by
  unfold randomPhaseRisMeasure
  refine indepFun_prod_left ?_ ?_ (indepFun_sysHW_sysS β₂ βd)
  · simp only [show (fun y : RisSystemSpace M K S N τc ↦ ((fun p ↦ sysH2 p.1 p.2 y,
      fun p ↦ sysHd p.1 p.2 y), fun m ↦ sysW m y)) =
      fun y ↦ ((y.1.1.1, y.1.1.2), y.1.2) from rfl]; fun_prop
  · simp only [show (fun y : RisSystemSpace M K S N τc ↦ fun k' ↦ sysS k' y) =
      fun y ↦ y.2.1 from rfl]; fun_prop

private lemma indepFun_randThetaHWS_sysN {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    (fun ω : RandomPhaseRisSpace M K S N τc ↦
        ((randTheta ω, ((fun p : Fin S × Fin K ↦ sysH2 p.1 p.2 ω.2,
          fun p : Fin M × Fin K ↦ sysHd p.1 p.2 ω.2), fun m ↦ sysW m ω.2)),
          fun k' ↦ sysS k' ω.2))
      ⟂ᵢ[randomPhaseRisMeasure β₂ βd] (fun ω ↦ sysN k ω.2) := by
  unfold randomPhaseRisMeasure
  have h := indepFun_prod_left (μ₁ := Measure.pi fun _ : Fin N ↦ uniformPhaseMeasure)
    (μ₂ := risSystemMeasure β₂ βd)
    (X₂ := fun y : RisSystemSpace M K S N τc ↦
      (((fun p : Fin S × Fin K ↦ sysH2 p.1 p.2 y,
        fun p : Fin M × Fin K ↦ sysHd p.1 p.2 y), fun m ↦ sysW m y),
        fun k' ↦ sysS k' y))
    (Y₂ := fun y : RisSystemSpace M K S N τc ↦ sysN k y) ?_ ?_ (indepFun_sysHWS_sysN β₂ βd k)
  · exact h.comp
      (by fun_prop : Measurable fun q : (Fin N → ℝ) × (((Fin S × Fin K → Fin N → ℂ) ×
        (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ)) × (Fin K → ℂ) ↦ ((q.1, q.2.1), q.2.2))
      measurable_id
  · simp only [show (fun y : RisSystemSpace M K S N τc ↦
      (((fun p : Fin S × Fin K ↦ sysH2 p.1 p.2 y,
        fun p : Fin M × Fin K ↦ sysHd p.1 p.2 y), fun m ↦ sysW m y), fun k' ↦ sysS k' y)) =
      fun y ↦ (y.1, y.2.1) from rfl]; fun_prop
  · simp only [show (fun y : RisSystemSpace M K S N τc ↦ sysN k y) =
      fun y ↦ y.2.2 k from funext (sysN_apply k)]; fun_prop

private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {Q : Measure Ω'} {g : Ω → Ω'} (hg : MeasurePreserving g P Q)
    {f : ∀ i, Ω' → β i} (hf : iIndepFun f Q) (hf_meas : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (g ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i) =
      g ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by ext; simp
  have hmeas : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf_meas i (hsets i hi)
  rw [hpre, hg.measure_preimage hmeas.nullMeasurableSet, hf S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hg.measure_preimage (hf_meas i (hsets i hi)).nullMeasurableSet).symm

private lemma indepFun_comp_mp {Ω Ω' β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {Q : Measure Ω'} {g : Ω → Ω'} (hg : MeasurePreserving g P Q)
    {f₁ : Ω' → β} {f₂ : Ω' → γ} (hf : f₁ ⟂ᵢ[Q] f₂)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (fun ω ↦ f₁ (g ω)) ⟂ᵢ[P] (fun ω ↦ f₂ (g ω)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro s t hs ht
  change P (g ⁻¹' (f₁ ⁻¹' s ∩ f₂ ⁻¹' t)) = P (g ⁻¹' (f₁ ⁻¹' s)) * P (g ⁻¹' (f₂ ⁻¹' t))
  rw [hg.measure_preimage ((hf₁ hs).inter (hf₂ ht)).nullMeasurableSet,
    hg.measure_preimage (hf₁ hs).nullMeasurableSet,
    hg.measure_preimage (hf₂ ht).nullMeasurableSet, hf s t hs ht]

end RandomPhaseIndep

/-! ### Multi-AP, multi-user, multi-RIS uniform-phase joint non-vacuity witness -/

/-- Uniform-phase witness AP-to-RIS LoS rows (`h₁ m s = [1, 1]` for $M = 2, S = 2, N = 2$). -/
def randWitH1 : Fin 2 → Fin 2 → Matrix Unit (Fin 2) ℂ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ 1

/-- Uniform-phase witness user-to-RIS large-scale fading $\beta_{2,k}^s = 1$. -/
def randWitBeta2 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Uniform-phase witness direct-link large-scale fading $\beta_{d,k}^m = 1$. -/
def randWitBetad : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Uniform-phase witness feasible downlink power-control coefficients $\eta_{m,k} = 1/16$. -/
noncomputable def randWitEta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 16

/-- Uniform-phase witness unit RIS reflection amplitudes $\alpha_n = 1$. -/
def randWitAlpha : Fin 2 → ℝ := fun _ ↦ 1

/-- Uniform-phase witness orthonormal pilots $\boldsymbol{\phi}_0 = e_0, \boldsymbol{\phi}_1 =
e_1 \in \mathbb{C}^2$. -/
def randWitPhi : Fin 2 → Fin 2 → ℂ := fun k t ↦ if k = t then 1 else 0

private lemma randWitPhi_norm (k : Fin 2) : star (randWitPhi k) ⬝ᵥ randWitPhi k = 1 := by
  fin_cases k <;> simp [randWitPhi, dotProduct]

private lemma randWitPhi_orth :
    Pairwise fun k k' : Fin 2 ↦ star (randWitPhi k) ⬝ᵥ randWitPhi k' = 0 := by
  intro k k' hne; fin_cases k <;> fin_cases k' <;> simp_all [randWitPhi, dotProduct]

private lemma randWit_var_one (m k : Fin 2) :
    totalChannelVar (fun s ↦ randWitBeta2 s k) (randWitH1 m) 1 (randWitBetad m k) = 5 := by
  rw [totalChannelVar_apply, Fin.sum_univ_two]
  simp [randWitH1, randWitBeta2, randWitBetad, Matrix.mul_apply]; norm_num

private lemma randWit_cov_one (m m' k : Fin 2) (hmm' : m ≠ m') :
    totalChannelCov randWitBeta2 randWitH1 1 randWitBetad m m' k = 4 := by
  rw [totalChannelCov_apply, Fin.sum_univ_two]
  simp [hmm', randWitH1, randWitBeta2, Matrix.mul_apply]; norm_num

/-- **Intended-domain random uniform-phase witness**: on `RandomPhaseRisSpace 2 2 2 2 2`
($M = 2$ APs, $K = 2$ users, $S = 2$ RISs, $N = 2$ elements, $\tau_c = 2$, $\tau = 200$) with
i.i.d. $\theta_n \sim \mathrm{Unif}[0, 2\pi]$ RIS phase shifts (`randTheta`), unit amplitudes
$\alpha_n = 1$, and power control $\eta_{m,k} = 1/16$, all hypotheses of `RandomPhaseRate.lean`
hold **jointly**, certifying:
1. each $\theta_n$ is `pdf.IsUniform (Set.Icc 0 (2 * Real.pi))` and mutually independent;
2. every AP satisfies the average transmit power constraint $\mathbb{E}[\|x_m\|^2] \le 1$;
3. the shared-RIS cross-AP penalty `crossApRatePenalty` is strictly positive; and
4. every user achieves `0 < achievableRate = closedFormRateCascaded ≤ I(s_k; r_k) / log 2`, with
   strictly positive `sumRate` and `minUserRate`. -/
theorem intendedDomain_random_uniform_phase_ris_witness :
    let P : Measure (RandomPhaseRisSpace 2 2 2 2 2) :=
      randomPhaseRisMeasure randWitBeta2 randWitBetad
    let h₂ : Fin 2 → Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → Fin 2 → ℂ :=
      fun s k ω ↦ sysH2 s k ω.2
    let hd : Fin 2 → Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun m k ω ↦ sysHd m k ω.2
    let w : Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → Fin 2 → ℂ := fun m ω ↦ sysW m ω.2
    let s : Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun k ω ↦ sysS k ω.2
    let n : Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun k ω ↦ sysN k ω.2
    let g : Fin 2 → Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun m k ω ↦
      totalChannelRV randWitH1 (risPhaseShiftMatrix randWitAlpha (randTheta ω)) h₂ hd m k ω
    let gHat : Fin 2 → Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ :=
      fun m k ω ↦ systemChannelEstimate randWitBeta2 randWitH1
        (risPhaseShiftMatrix randWitAlpha (randTheta ω)) randWitBetad 1 randWitPhi h₂ hd w m k ω
    let R : Fin 2 → ℝ := fun k ↦ achievableRate P 1 randWitEta g gHat s n k
    (∀ i : Fin 2, pdf.IsUniform (fun ω ↦ randTheta (M := 2) (K := 2) (S := 2) (N := 2) (τc := 2)
        ω i) (Set.Icc 0 (2 * Real.pi)) P) ∧
      iIndepFun (fun (i : Fin 2) (ω : RandomPhaseRisSpace 2 2 2 2 2) ↦ randTheta ω i) P ∧
      (∀ m : Fin 2, ∫ ω, ‖downlinkTransmitSignal 1 randWitEta gHat s m ω‖ ^ 2 ∂P ≤ 1) ∧
      (∀ k : Fin 2,
        0 < crossApRatePenalty 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k ∧
        0 < R k ∧
        R k = closedFormRateCascaded 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k ∧
        closedFormRateCascaded 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k ≤
          (mutualInfoRV (s k) (downlinkReceivedSignal 1 randWitEta g gHat s n k) P).toReal /
            Real.log 2) ∧
      0 < sumRate 2 200 R ∧
      0 < minUserRate (K := 2) Finset.univ_nonempty R := by
  let P : Measure (RandomPhaseRisSpace 2 2 2 2 2) :=
    randomPhaseRisMeasure randWitBeta2 randWitBetad
  let h₂ : Fin 2 → Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → Fin 2 → ℂ :=
    fun s k ω ↦ sysH2 s k ω.2
  let hd : Fin 2 → Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun m k ω ↦ sysHd m k ω.2
  let w : Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → Fin 2 → ℂ := fun m ω ↦ sysW m ω.2
  let s : Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun k ω ↦ sysS k ω.2
  let n : Fin 2 → RandomPhaseRisSpace 2 2 2 2 2 → ℂ := fun k ω ↦ sysN k ω.2
  have mp_snd : MeasurePreserving
      (Prod.snd : RandomPhaseRisSpace 2 2 2 2 2 → RisSystemSpace 2 2 2 2 2)
      P (risSystemMeasure randWitBeta2 randWitBetad) := measurePreserving_snd
  have hh₂_law : ∀ s' k',
      HasLaw (h₂ s' k') (properComplexGaussianMeasure 0 ((randWitBeta2 s' k' : ℂ) • 1)) P :=
    fun s' k' ↦ (hasLaw_sysH2 randWitBeta2 randWitBetad s' k').fun_comp mp_snd.hasLaw
  have hhd_law : ∀ m' k', HasLaw (hd m' k') (complexGaussian1D 0 (randWitBetad m' k')) P :=
    fun m' k' ↦ (hasLaw_sysHd randWitBeta2 randWitBetad m' k').fun_comp mp_snd.hasLaw
  have hw_law : ∀ m', HasLaw (w m') (properComplexGaussianMeasure 0 1) P :=
    fun m' ↦ (hasLaw_sysW randWitBeta2 randWitBetad m').fun_comp mp_snd.hasLaw
  have hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P :=
    fun k' ↦ (hasLaw_sysS randWitBeta2 randWitBetad k').fun_comp mp_snd.hasLaw
  have hn_law : ∀ k', HasLaw (n k') (complexGaussian1D 0 1) P :=
    fun k' ↦ (hasLaw_sysN randWitBeta2 randWitBetad k').fun_comp mp_snd.hasLaw
  have hh₂_indep : iIndepFun (fun p : Fin 2 × Fin 2 ↦ h₂ p.1 p.2) P :=
    iIndepFun_comp_mp mp_snd (iIndepFun_sysH2 randWitBeta2 randWitBetad) fun p ↦ by
      rw [show sysH2 (M := 2) (K := 2) (S := 2) (N := 2) (τc := 2) p.1 p.2 =
        fun ω ↦ ω.1.1.1 (p.1, p.2) from funext (sysH2_apply p.1 p.2)]
      fun_prop
  have hhd_indep : iIndepFun (fun p : Fin 2 × Fin 2 ↦ hd p.1 p.2) P :=
    iIndepFun_comp_mp mp_snd (iIndepFun_sysHd randWitBeta2 randWitBetad) fun p ↦ by
      rw [show sysHd (M := 2) (K := 2) (S := 2) (N := 2) (τc := 2) p.1 p.2 =
        fun ω ↦ ω.1.1.2 (p.1, p.2) from funext (sysHd_apply p.1 p.2)]
      fun_prop
  have hw_indep : iIndepFun w P :=
    iIndepFun_comp_mp mp_snd (iIndepFun_sysW randWitBeta2 randWitBetad) fun m ↦ by
      rw [show sysW (M := 2) (K := 2) (S := 2) (N := 2) (τc := 2) m =
        fun ω ↦ ω.1.2 m from funext (sysW_apply m)]
      fun_prop
  have hs_indep : iIndepFun s P :=
    iIndepFun_comp_mp mp_snd (iIndepFun_sysS randWitBeta2 randWitBetad) fun k' ↦ by
      rw [show sysS (M := 2) (K := 2) (S := 2) (N := 2) (τc := 2) k' =
        fun ω ↦ ω.2.1 k' from funext (sysS_apply k')]
      fun_prop
  have hh₂_hd : (fun ω (p : Fin 2 × Fin 2) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin 2 × Fin 2) ↦ hd p.1 p.2 ω) := by
    refine indepFun_comp_mp mp_snd (indepFun_sysH2_sysHd randWitBeta2 randWitBetad) ?_ ?_
    · simp only [sysH2_apply]; fun_prop
    · simp only [sysHd_apply]; fun_prop
  have hh_w : (fun ω ↦ (fun p : Fin 2 × Fin 2 ↦ h₂ p.1 p.2 ω,
      fun p : Fin 2 × Fin 2 ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω) := by
    refine indepFun_comp_mp mp_snd (indepFun_sysH_sysW randWitBeta2 randWitBetad) ?_ ?_
    · simp only [sysH2_apply, sysHd_apply]; fun_prop
    · simp only [sysW_apply]; fun_prop
  have hθ_meas : AEMeasurable
      (randTheta (M := 2) (K := 2) (S := 2) (N := 2) (τc := 2)) P :=
    (measurable_fst :
      Measurable (Prod.fst : RandomPhaseRisSpace 2 2 2 2 2 → Fin 2 → ℝ)).aemeasurable
  have hs_mem : ∀ k', MemLp (s k') 2 P :=
    fun k' ↦ (hs_law k').memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0 :=
    fun k' ↦ by rw [(hs_law k').integral_eq, integral_id_complexGaussian1D]
  have hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1 := fun k' ↦ by
    simpa [Function.comp_def] using
      ((hs_law k').integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
        (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
      (integral_norm_sq_complexGaussian1D zero_le_one)
  have hpow : ∀ m : Fin 2, ∫ ω, ‖downlinkTransmitSignal 1 randWitEta
      (fun m' k' ω' ↦ systemChannelEstimate randWitBeta2 randWitH1
        (risPhaseShiftMatrix randWitAlpha (randTheta ω')) randWitBetad
        1 randWitPhi h₂ hd w m' k' ω')
      s m ω‖ ^ 2 ∂P ≤ 1 := by
    intro m
    refine (integral_norm_sq_downlinkTransmitSignal_randomPhase_le_iff
      (β₂ := randWitBeta2) (fun _ _ ↦ by norm_num [randWitBeta2]) randWitH1
      (α := randWitAlpha) (fun _ ↦ rfl) hθ_meas (fun _ _ ↦ by norm_num [randWitBetad])
      zero_le_one zero_lt_one randWitPhi_norm randWitPhi_orth m
      (fun _ ↦ by norm_num [randWitEta]) hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep
      hh₂_hd hh_w (indepFun_randTheta_sys randWitBeta2 randWitBetad) hs_mem hs_mean hs_var
      hs_indep (indepFun_randThetaHW_sysS randWitBeta2 randWitBetad)).mpr ?_
    simp_rw [randWit_var_one, mmseEstimateVar_apply, randWitEta]; norm_num
  have huser : ∀ k : Fin 2,
      0 < crossApRatePenalty 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k ∧
      0 < achievableRate P 1 randWitEta
        (fun m j ω ↦
          totalChannelRV randWitH1 (risPhaseShiftMatrix randWitAlpha (randTheta ω)) h₂ hd m j ω)
        (fun m j ω ↦ systemChannelEstimate randWitBeta2 randWitH1
          (risPhaseShiftMatrix randWitAlpha (randTheta ω)) randWitBetad 1 randWitPhi h₂ hd w m j ω)
        s n k ∧
      achievableRate P 1 randWitEta
        (fun m j ω ↦
          totalChannelRV randWitH1 (risPhaseShiftMatrix randWitAlpha (randTheta ω)) h₂ hd m j ω)
        (fun m j ω ↦ systemChannelEstimate randWitBeta2 randWitH1
          (risPhaseShiftMatrix randWitAlpha (randTheta ω)) randWitBetad 1 randWitPhi h₂ hd w m j ω)
        s n k = closedFormRateCascaded 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k ∧
      closedFormRateCascaded 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k ≤
        (mutualInfoRV (s k) (downlinkReceivedSignal 1 randWitEta
          (fun m j ω ↦
            totalChannelRV randWitH1 (risPhaseShiftMatrix randWitAlpha (randTheta ω)) h₂ hd m j ω)
          (fun m j ω ↦ systemChannelEstimate randWitBeta2 randWitH1
            (risPhaseShiftMatrix randWitAlpha (randTheta ω))
            randWitBetad 1 randWitPhi h₂ hd w m j ω)
          s n k) P).toReal / Real.log 2 := by
    intro k
    have hrate := achievableRate_randomPhase_eq_closedFormRateCascaded
      (β₂ := randWitBeta2) (fun _ _ ↦ by norm_num [randWitBeta2]) randWitH1
      (α := randWitAlpha) (fun _ ↦ rfl) hθ_meas (fun _ _ ↦ by norm_num [randWitBetad])
      zero_le_one zero_le_one randWitPhi_norm randWitPhi_orth (η := randWitEta)
      (fun _ _ ↦ by norm_num [randWitEta]) k hh₂_law hhd_law hw_law hh₂_indep hhd_indep
      hw_indep hh₂_hd hh_w (indepFun_randTheta_sys randWitBeta2 randWitBetad) hs_mem hs_mean
      hs_var hs_indep (hn_law k) (indepFun_randThetaHW_sysS randWitBeta2 randWitBetad)
      (indepFun_randThetaHWS_sysN randWitBeta2 randWitBetad k)
    have hmi := closedFormRateCascaded_le_mutualInfoRV_div_log_two_randomPhase
      (β₂ := randWitBeta2) (fun _ _ ↦ by norm_num [randWitBeta2]) randWitH1
      (α := randWitAlpha) (fun _ ↦ rfl) hθ_meas (fun _ _ ↦ by norm_num [randWitBetad])
      zero_le_one zero_le_one randWitPhi_norm randWitPhi_orth (η := randWitEta)
      (fun _ _ ↦ by norm_num [randWitEta]) k hh₂_law hhd_law hw_law hh₂_indep hhd_indep
      hw_indep hh₂_hd hh_w (indepFun_randTheta_sys randWitBeta2 randWitBetad) hs_law hs_indep
      (hn_law k) (indepFun_randThetaHW_sysS randWitBeta2 randWitBetad)
      (indepFun_randThetaHWS_sysN randWitBeta2 randWitBetad k)
    have hpen_pos :
        0 < crossApRatePenalty 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k := by
      have hw : ∀ m k', mmseWeight 2 1
          (totalChannelVar (fun s' ↦ randWitBeta2 s' k') (randWitH1 m) 1 (randWitBetad m k')) =
          5 * Real.sqrt 2 / 11 := by
        intro m k'; rw [randWit_var_one m k', mmseWeight_apply]; norm_num; ring
      have hs : ∀ m k', Real.sqrt (randWitEta m k') = 1 / 4 := fun m k' ↦ by
        rw [randWitEta, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hcov : ∀ m m' k' : Fin 2, m ≠ m' →
          totalChannelCov randWitBeta2 randWitH1 1 randWitBetad m m' k' = 4 := randWit_cov_one
      simp only [crossApRatePenalty_apply, hw, hs, Fin.sum_univ_two, Finset.mem_univ,
        Finset.sum_erase_eq_sub]
      rw [hcov 0 1 k zero_ne_one, hcov 0 1 0 zero_ne_one, hcov 0 1 1 zero_ne_one,
        hcov 1 0 k one_ne_zero, hcov 1 0 0 one_ne_zero, hcov 1 0 1 one_ne_zero]
      norm_num
    have hcf_pos :
        0 < closedFormRateCascaded 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k := by
      rw [closedFormRateCascaded_apply]
      have hnum_pos : 0 < 1 * (∑ m : Fin 2, Real.sqrt (randWitEta m k) *
          mmseEstimateVar 2 1
            (totalChannelVar (fun s' ↦ randWitBeta2 s' k)
              (randWitH1 m) 1 (randWitBetad m k))) ^ 2 := by
        have hgam : ∀ m, mmseEstimateVar 2 1
            (totalChannelVar (fun s' ↦ randWitBeta2 s' k) (randWitH1 m) 1 (randWitBetad m k)) =
            50 / 11 := by
          intro m; rw [randWit_var_one m k, mmseEstimateVar_apply]; norm_num
        have heta : ∀ m, Real.sqrt (randWitEta m k) = 1 / 4 := fun m ↦ by
          rw [randWitEta, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simp_rw [hgam, heta, Fin.sum_univ_two]; norm_num
      have hden_pos : 0 < 1 * (∑ k' : Fin 2, ∑ m : Fin 2, randWitEta m k' *
            mmseEstimateVar 2 1
              (totalChannelVar (fun s' ↦ randWitBeta2 s' k') (randWitH1 m) 1 (randWitBetad m k')) *
            totalChannelVar (fun s' ↦ randWitBeta2 s' k) (randWitH1 m) 1 (randWitBetad m k)) +
          crossApRatePenalty 2 1 1 randWitEta randWitBeta2 randWitH1 1 randWitBetad k + 1 := by
        have hsum_nn : 0 ≤ ∑ k' : Fin 2, ∑ m : Fin 2, randWitEta m k' *
            mmseEstimateVar 2 1
              (totalChannelVar (fun s' ↦ randWitBeta2 s' k') (randWitH1 m) 1 (randWitBetad m k')) *
            totalChannelVar (fun s' ↦ randWitBeta2 s' k) (randWitH1 m) 1 (randWitBetad m k) :=
          Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m _ ↦ by
            rw [randWit_var_one m k', randWit_var_one m k, mmseEstimateVar_apply]
            norm_num [randWitEta]
        linarith
      exact Real.logb_pos one_lt_two (lt_add_of_pos_right 1 (div_pos hnum_pos hden_pos))
    exact ⟨hpen_pos, hrate.symm ▸ hcf_pos, hrate, hmi⟩
  refine ⟨isUniform_randTheta randWitBeta2 randWitBetad,
    iIndepFun_randTheta randWitBeta2 randWitBetad, hpow, huser, ?_, ?_⟩
  · rw [sumRate_apply]
    exact mul_pos (by norm_num) (Finset.sum_pos (fun k _ ↦ (huser k).2.1) Finset.univ_nonempty)
  · rw [minUserRate_apply]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ (huser k).2.1

end Papers.arxiv_2105_02986
