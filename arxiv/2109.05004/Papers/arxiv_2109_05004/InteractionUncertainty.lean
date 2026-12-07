module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moini,
   "Kinetic interaction Morawetz and concentration estimates",
   arXiv:2109.05004 (v1), https://arxiv.org/abs/2109.05004.
   Original paper copyright (c) 2021 Nima Moini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2109_05004.Mesoscopic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Interaction Relative Angular Norm and Interaction Uncertainty

Formalization of Section 3 of `main.tex` (`arXiv:2109.05004v1`) on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_05004.twoParticleVirial`,
  `Papers.arxiv_2109_05004.twoParticleVirial_def`,
  `Papers.arxiv_2109_05004.twoParticleRelEnergy`,
  `Papers.arxiv_2109_05004.twoParticleRelEnergy_def`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleMass_eq`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleRelEnergy_eq`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleVirial_eq`:
  two-particle virial and relative kinetic energy observables, conservation of squared total mass
  and two-particle relative energy, and linear growth of the two-particle virial along mesoscopic
  evolutions.
* `Papers.arxiv_2109_05004.interactionUncertainty`,
  `Papers.arxiv_2109_05004.interactionUncertainty_def`,
  `Papers.arxiv_2109_05004.interactionRelAngularNorm`,
  `Papers.arxiv_2109_05004.interactionRelAngularNorm_def`,
  `Papers.arxiv_2109_05004.twoParticleInitialLocalizationBound`,
  `Papers.arxiv_2109_05004.twoParticleInitialLocalizationBound_def`:
  two-particle interaction uncertainty `U_I(t)`, interaction relative angular norm `‖f‖_{IG}`,
  and the initial two-particle quadratic localization bound.
* `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionUncertainty_sub_twoParticleVirial_le`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionUncertainty_sub_twoParticleVirial_lt`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionRelAngularNorm_le`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionRelAngularNorm_lt`,
  `IsMesoscopicSolution.interactionUncertainty_sub_twoParticleVirial_le_norm`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionRelAngularNorm_nonneg`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleRelEnergy_pos_of_continuous`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_interactionUncertainty_atTop`,
  `IsMesoscopicSolution.tendsto_interactionUncertainty_atTop_of_continuous`:
  uniform a priori upper bound on the interaction relative angular norm (with strict inequality
  for nontrivial initial mass in dimension `n ≥ 1`), non-negativity of `‖f‖_{IG}`, and divergence
  `U_I(t) → +∞` as `t → +∞`.

## Source correspondence

* `main.tex` (`arXiv:2109.05004v1`):
  - Section 3, Lemma 3.1:
    `Papers.arxiv_2109_05004.twoParticleVirial`,
    `Papers.arxiv_2109_05004.twoParticleRelEnergy`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleVirial_eq`.
  - Section 3, Definition 3.1:
    `Papers.arxiv_2109_05004.interactionUncertainty`.
  - Section 3, Definition 3.2:
    `Papers.arxiv_2109_05004.interactionRelAngularNorm`.
  - Section 3, Theorem 3.1:
    `Papers.arxiv_2109_05004.twoParticleInitialLocalizationBound`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionRelAngularNorm_le`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.interactionRelAngularNorm_lt`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_interactionUncertainty_atTop`.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2109_05004

private abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Phase (n : ℕ) := RVec n × RVec n
private abbrev Phase2 (n : ℕ) := Phase n × Phase n
private abbrev KOp (n : ℕ) := (RVec n → RVec n → ℝ → ℝ) → RVec n → RVec n → ℝ → ℝ

/-! ### Two-particle observables and definitions -/

section Definitions

/-- Two-particle virial `∬ f(x, ξ, t) f(x₀, ξ₀, t) ⟪x - x₀, ξ - ξ₀⟫ dx dξ dx₀ dξ₀`, with
`q.1 = (x₀, ξ₀)` and `q.2 = (x, ξ)`. -/
@[expose] noncomputable def twoParticleVirial {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)

/-- Unfolding identity for `twoParticleVirial`. -/
theorem twoParticleVirial_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    twoParticleVirial f t =
      ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) := rfl

/-- Two-particle relative kinetic energy `∬ f(x, ξ, t) f(x₀, ξ₀, t) ‖ξ - ξ₀‖² dx dξ dx₀ dξ₀`. -/
@[expose] noncomputable def twoParticleRelEnergy {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2

/-- Unfolding identity for `twoParticleRelEnergy`. -/
theorem twoParticleRelEnergy_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    twoParticleRelEnergy f t =
      ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 := rfl

/-- Interaction uncertainty `U_I(t) = ∬ f(x, ξ, t) f(x₀, ξ₀, t) ‖x - x₀‖ ‖ξ - ξ₀‖ dx dξ dx₀ dξ₀`. -/
@[expose] noncomputable def interactionUncertainty {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * (‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖)

/-- Unfolding identity for `interactionUncertainty`. -/
theorem interactionUncertainty_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    interactionUncertainty f t =
      ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * (‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖) := rfl

/-- Interaction relative angular norm
`‖f‖_{IG} = sup_{t ≥ 0} (U_I(t) - twoParticleVirial f t)`. -/
@[expose] noncomputable def interactionRelAngularNorm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = interactionUncertainty f t - twoParticleVirial f t}

/-- Unfolding identity for `interactionRelAngularNorm`. -/
theorem interactionRelAngularNorm_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    interactionRelAngularNorm f =
      sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = interactionUncertainty f t - twoParticleVirial f t} :=
  rfl

/-- Initial two-particle quadratic localization bound
`∬ f(x, ξ, 0) f(x₀, ξ₀, 0) (‖x - x₀‖² + ‖ξ - ξ₀‖² - ⟪x - x₀, ξ - ξ₀⟫) dx dξ dx₀ dξ₀`. -/
@[expose] noncomputable def twoParticleInitialLocalizationBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
    f q.2.1 q.2.2 0 * f q.1.1 q.1.2 0 *
      (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 - inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2))

/-- Unfolding identity for `twoParticleInitialLocalizationBound`. -/
theorem twoParticleInitialLocalizationBound_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    twoParticleInitialLocalizationBound f =
      ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 0 * f q.1.1 q.1.2 0 *
          (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 - inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)) :=
  rfl

end Definitions

/-! ### Tensor-product integration and characteristic shift helpers -/

section Helpers

private lemma integrable_prod_swap {n : ℕ} {g₁ g₂ : Phase n → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable (fun q : Phase2 n ↦ g₂ q.2 * g₁ q.1) volume := by
  rw [Measure.volume_eq_prod]
  exact (hg₁.mul_prod hg₂).congr
    (Filter.Eventually.of_forall fun q ↦ mul_comm (g₁ q.1) (g₂ q.2))

private lemma integral_prod_swap {n : ℕ} (g₁ g₂ : Phase n → ℝ) :
    (∫ q : Phase2 n, g₂ q.2 * g₁ q.1) = (∫ p : Phase n, g₂ p) * (∫ p : Phase n, g₁ p) := by
  rw [Measure.volume_eq_prod]
  have h_eq : (∫ q : Phase n × Phase n, g₂ q.2 * g₁ q.1 ∂volume.prod volume) =
      ∫ q : Phase n × Phase n, g₁ q.1 * g₂ q.2 ∂volume.prod volume :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ mul_comm (g₂ q.2) (g₁ q.1))
  rw [h_eq, integral_prod_mul, mul_comm]

private def charShiftHomeomorph₁ {n : ℕ} (t : ℝ) : Phase n ≃ₜ Phase n where
  toFun p := (p.1 + t • p.2, p.2)
  invFun p := (p.1 + (-t) • p.2, p.2)
  left_inv p := by ext <;> simp [add_assoc]
  right_inv p := by ext <;> simp [add_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_charShift₁ {n : ℕ} (t : ℝ) :
    MeasurePreserving (charShiftHomeomorph₁ t) (volume : Measure (Phase n)) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
    (ν := (volume : Measure (RVec n)))).comp
    (((MeasurePreserving.id volume).skew_product (g := fun ξ x ↦ x + t • ξ) (by fun_prop)
      (Filter.Eventually.of_forall fun ξ ↦
        (measurePreserving_add_right volume (t • ξ)).map_eq)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
        (ν := (volume : Measure (RVec n)))))

private lemma integrable_comp_charShift₁_iff {n : ℕ} (t : ℝ) {g : Phase n → ℝ} :
    Integrable (fun p : Phase n ↦ g (p.1 + t • p.2, p.2)) volume ↔ Integrable g volume :=
  (measurePreserving_charShift₁ t).integrable_comp_emb (charShiftHomeomorph₁ t).measurableEmbedding

private lemma integral_comp_charShift₁ {n : ℕ} (t : ℝ) (g : Phase n → ℝ) :
    (∫ p : Phase n, g (p.1 + t • p.2, p.2)) = ∫ p : Phase n, g p :=
  (measurePreserving_charShift₁ t).integral_comp (charShiftHomeomorph₁ t).measurableEmbedding g

private def charShiftHomeomorph₂ {n : ℕ} (t : ℝ) : Phase2 n ≃ₜ Phase2 n where
  toFun q := (charShiftHomeomorph₁ t q.1, charShiftHomeomorph₁ t q.2)
  invFun q := (charShiftHomeomorph₁ (-t) q.1, charShiftHomeomorph₁ (-t) q.2)
  left_inv q := by ext <;> simp [charShiftHomeomorph₁, add_assoc]
  right_inv q := by ext <;> simp [charShiftHomeomorph₁, add_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma charShiftHomeomorph₂_apply {n : ℕ} (t : ℝ) (q : Phase2 n) :
    charShiftHomeomorph₂ t q = ((q.1.1 + t • q.1.2, q.1.2), (q.2.1 + t • q.2.2, q.2.2)) :=
  rfl

private lemma measurePreserving_charShift₂ {n : ℕ} (t : ℝ) :
    MeasurePreserving (charShiftHomeomorph₂ t) (volume : Measure (Phase2 n)) volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_charShift₁ t).prod (measurePreserving_charShift₁ t)

private lemma integrable_comp_charShift₂_iff {n : ℕ} (t : ℝ) {g : Phase2 n → ℝ} :
    Integrable (fun q : Phase2 n ↦ g (charShiftHomeomorph₂ t q)) volume ↔ Integrable g volume :=
  (measurePreserving_charShift₂ t).integrable_comp_emb (charShiftHomeomorph₂ t).measurableEmbedding

private lemma integral_comp_charShift₂ {n : ℕ} (t : ℝ) (g : Phase2 n → ℝ) :
    (∫ q : Phase2 n, g (charShiftHomeomorph₂ t q)) = ∫ q : Phase2 n, g q :=
  (measurePreserving_charShift₂ t).integral_comp (charShiftHomeomorph₂ t).measurableEmbedding g

private lemma char_intervalIntegrable₁ {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) {G : Phase n → ℝ}
    (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T, |I f (p.1 + s • p.2) p.2 s| ≤ G p) (p : Phase n) :
    IntervalIntegrable (fun s ↦ I f (p.1 + s • p.2) p.2 s) volume 0 T := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ G p) intervalIntegrable_const
    (hsol.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  change ∀ᵐ s ∂volume.restrict (Set.uIoc 0 T), ‖I f (p.1 + s • p.2) p.2 s‖ ≤ G p
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
  exact Filter.Eventually.of_forall fun s hs ↦ by
    rw [Real.norm_eq_abs]; exact hG_bound p s (Set.Ioc_subset_Icc_self hs)

private lemma char_integral_eq₁ {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) {G : Phase n → ℝ}
    (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| ≤ G p) (p : Phase n) :
    f (p.1 + t • p.2) p.2 t = f p.1 p.2 0 + ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s :=
  hsol.2.2.1.integral_eq p.1 p.2 ht (char_intervalIntegrable₁ hsol ht hG_bound p)

private lemma integrable_char_timeIntegral₁ {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t)
    {G : Phase n → ℝ} (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| ≤ G p)
    {w : Phase n → ℝ} (hw_meas : Measurable w) (hw_dom : Integrable (fun p ↦ G p * |w p|) volume) :
    Integrable (fun p ↦ (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * w p) volume := by
  refine (hw_dom.const_mul t).mono' (((by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact hsol.2.2.2.1.stronglyMeasurable.integral_prod_right' :
      StronglyMeasurable fun p : Phase n ↦ ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s)).mul
      hw_meas.stronglyMeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := G p) fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs; rw [Real.norm_eq_abs]
      exact hG_bound p s (Set.Ioc_subset_Icc_self hs)
  rw [sub_zero, abs_of_nonneg ht] at h_norm; rw [norm_mul, Real.norm_eq_abs (w p)]
  exact (mul_le_mul_of_nonneg_right h_norm (abs_nonneg _)).trans_eq (by ring)

private lemma integral_charInteraction_weight₁_eq_zero {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t)
    {w D : Phase n → ℝ} (hw_meas : Measurable w) (hD_int : Integrable D volume)
    (hw_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| * |w p| ≤ D p)
    (hw_zero : ∀ x (s : ℝ), 0 ≤ s → (∫ ξ, I f x ξ s * w (x + (-s) • ξ, ξ)) = 0) :
    (∫ p, (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * w p) = 0 := by
  rw [show (fun p : Phase n ↦ (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * w p) =
      fun p ↦ ∫ s in Set.Ioc (0 : ℝ) t, I f (p.1 + s • p.2) p.2 s * w p from
    funext fun p ↦ by rw [intervalIntegral.integral_of_le ht, ← integral_mul_const]]
  have h_joint_int : Integrable (fun q : Phase n × ℝ ↦ I f (q.1.1 + q.2 • q.1.2) q.1.2 q.2 * w q.1)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) t))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (hD_int.mul_prod (integrable_const (1 : ℝ))).mono'
      (hsol.2.2.2.1.mul (hw_meas.comp measurable_fst)).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun q hs ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    exact hw_bound q.1 q.2 (Set.Ioc_subset_Icc_self hs)
  rw [integral_integral_swap h_joint_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  rw [show (fun p : Phase n ↦ I f (p.1 + s • p.2) p.2 s * w p) =
      fun p : Phase n ↦ I f (p.1 + s • p.2) p.2 s * w ((p.1 + s • p.2) + (-s) • p.2, p.2) from
      funext fun p ↦ by simp [neg_smul, add_assoc],
    integral_comp_charShift₁ s (fun p ↦ I f p.1 p.2 s * w (p.1 + (-s) • p.2, p.2)),
    Measure.volume_eq_prod, integral_prod _ (by
      refine (integrable_comp_charShift₁_iff s).mp ?_
      rw [show (fun p : Phase n ↦
          I f (p.1 + s • p.2) p.2 s * w ((p.1 + s • p.2) + (-s) • p.2, p.2)) =
          fun p ↦ I f (p.1 + s • p.2) p.2 s * w p from
          funext fun p ↦ by simp [neg_smul, add_assoc]]
      refine hD_int.mono' ((hsol.2.2.2.1.comp (measurable_id.prodMk measurable_const)).mul
        hw_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hw_bound p s (Set.Ioc_subset_Icc_self hs))]
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ hw_zero x s hs.1.le)

private lemma integrable_timeSlice_space_coord {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : Integrable (fun p : Phase n ↦ f p.1 p.2 t * p.1 i) volume := by
  have hf := hsol.integrable_timeSlice ht
  have hf_sp := hsol.integrable_timeSlice_space_sq hloc ht
  refine (hf.add hf_sp).mono' (hf.aestronglyMeasurable.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hf_nn := hsol.1 p.1 p.2 t ht
  have h_coord : |p.1 i| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 i
  have h_norm : ‖p.1‖ ≤ 1 + ‖p.1‖ ^ 2 := by nlinarith [sq_nonneg (‖p.1‖ - 1)]
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (h_coord.trans h_norm) hf_nn).trans_eq (by ring)

private noncomputable def singleSpatialMoment {n : ℕ} (f : RVec n → RVec n → ℝ → ℝ) (t : ℝ)
    (i : Fin n) : ℝ := ∫ p : Phase n, f p.1 p.2 t * p.1 i

private lemma singleSpatialMoment_eq {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) :
    singleSpatialMoment f t i = singleSpatialMoment f 0 i + t * totalMomentum f 0 i := by
  obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  obtain ⟨G₂, hG₂, hG₂_sp, hG₂_bound⟩ := hloc.2 t ht
  rw [singleSpatialMoment, ← integral_comp_charShift₁ (n := n) t]
  have h_split : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * (p.1 + t • p.2) i) =
      fun p ↦ f (p.1 + t • p.2) p.2 t * p.1 i + t * (f (p.1 + t • p.2) p.2 t * p.2 i) :=
    funext fun p ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h_char_eq : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * p.1 i) =
      fun p ↦ f p.1 p.2 0 * p.1 i + (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * p.1 i :=
    funext fun p ↦ by rw [char_integral_eq₁ hsol ht hG₁_bound p, add_mul]
  have hG₂_coord : Integrable (fun p : Phase n ↦ G₂ p * |p.1 i|) volume := by
    refine (hG₂.add hG₂_sp).mono' (hG₂.aestronglyMeasurable.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        continuous_fst).norm.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    have hG₂_nn : 0 ≤ G₂ p := (abs_nonneg _).trans (hG₂_bound p 0 ⟨le_rfl, ht⟩)
    have h_coord : |p.1 i| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 i
    have h_norm : ‖p.1‖ ≤ 1 + ‖p.1‖ ^ 2 := by nlinarith [sq_nonneg (‖p.1‖ - 1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG₂_nn (abs_nonneg _))]
    dsimp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (h_coord.trans h_norm) hG₂_nn).trans_eq (by ring)
  have h_err_int : Integrable (fun p : Phase n ↦
      (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * p.1 i) volume :=
    integrable_char_timeIntegral₁ hsol ht hG₂_bound
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst).measurable hG₂_coord
  have h_sp0 := integrable_timeSlice_space_coord hsol hloc le_rfl i
  have h_err_zero :
      (∫ p : Phase n, (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * p.1 i) = 0 := by
    refine integral_charInteraction_weight₁_eq_zero hsol ht
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst).measurable hG₂_coord
      (fun p s hs ↦ mul_le_mul_of_nonneg_right (hG₂_bound p s hs) (abs_nonneg _))
      (fun x s hs_s ↦ ?_)
    rw [show (fun ξ : RVec n ↦ I f x ξ s * (x + (-s) • ξ) i) =
        fun ξ ↦ x i * I f x ξ s - s * (I f x ξ s * ξ i) from funext fun ξ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, neg_smul, smul_eq_mul, PiLp.neg_apply]; ring]
    have hI := hsol.2.1
    rw [integral_sub ((hI.integrable_mass x hs_s).const_mul (x i))
        ((hI.integrable_momentum x hs_s i).const_mul s),
      integral_const_mul, integral_const_mul, hI.integral_mass_eq_zero x hs_s,
      hI.integral_momentum_eq_zero x hs_s i]; ring
  rw [h_split, integral_add (by rw [h_char_eq]; exact h_sp0.add h_err_int)
      (((integrable_comp_charShift₁_iff (n := n) t).mpr
        (hsol.integrable_timeSlice_momentum ht i)).const_mul t),
    integral_const_mul, integral_comp_charShift₁ (n := n) t (fun p ↦ f p.1 p.2 t * p.2 i),
    ← totalMomentum_def, hsol.totalMomentum_eq ht i, h_char_eq, integral_add h_sp0 h_err_int,
    h_err_zero, add_zero, singleSpatialMoment]

private lemma quadDiff_pointwise_bounds {n : ℕ} (x ξ : RVec n) :
    (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖ξ‖ ^ 2) ≤ ‖x‖ ^ 2 + ‖ξ‖ ^ 2 - inner ℝ x ξ ∧
      ‖x‖ ^ 2 + ‖ξ‖ ^ 2 - inner ℝ x ξ ≤ 2 * (‖x‖ ^ 2 + ‖ξ‖ ^ 2) ∧
      ‖x‖ * ‖ξ‖ - inner ℝ x ξ ≤ (2 / 3 : ℝ) * (‖x‖ ^ 2 + ‖ξ‖ ^ 2 - inner ℝ x ξ) := by
  have h_abs := abs_real_inner_le_norm x ξ
  have h_pos := le_of_abs_le h_abs
  have h_neg := neg_le_of_abs_le h_abs
  have h_sq := sq_nonneg (‖x‖ - ‖ξ‖)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma twoParticle_diff_sq_bound {n : ℕ} (q : Phase2 n) :
    ‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 ≤
      2 * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2 + ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) := by
  have hx := pow_le_pow_left₀ (norm_nonneg (q.2.1 - q.1.1)) (norm_sub_le q.2.1 q.1.1) 2
  have hξ := pow_le_pow_left₀ (norm_nonneg (q.2.2 - q.1.2)) (norm_sub_le q.2.2 q.1.2) 2
  nlinarith [sq_nonneg (‖q.2.1‖ - ‖q.1.1‖), sq_nonneg (‖q.2.2‖ - ‖q.1.2‖)]

end Helpers

/-! ### Two-particle integrability and Lemma 3.1 -/

section VirialEvolution

/-- Two-particle phase-space integrability of `q ↦ f q.2.1 q.2.2 t * f q.1.1 q.1.2 t` for
`t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_twoParticle_timeSlice {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) volume :=
  integrable_prod_swap (hsol.integrable_timeSlice ht) (hsol.integrable_timeSlice ht)

/-- Conservation of two-particle total mass `∬ f(x, ξ, t) f(x₀, ξ₀, t) = M(0)²` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleMass_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) = totalMass f 0 ^ 2 := by
  rw [integral_prod_swap (fun p ↦ f p.1 p.2 t) (fun p ↦ f p.1 p.2 t),
    ← totalMass_def, hsol.totalMass_eq ht, sq]

/-- Two-particle phase-space integrability of the relative kinetic energy integrand for `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_twoParticleRelEnergy {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) volume := by
  have h1 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_energy ht)
  have h2 := integrable_prod_swap (hsol.integrable_timeSlice_energy ht)
    (hsol.integrable_timeSlice ht)
  have h3 : Integrable (fun q : Phase2 n ↦
      ∑ i : Fin n, (f q.2.1 q.2.2 t * q.2.2 i) * (f q.1.1 q.1.2 t * q.1.2 i)) volume := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (integrable_prod_swap (hsol.integrable_timeSlice_momentum ht i)
        (hsol.integrable_timeSlice_momentum ht i)).add ih
  refine ((h1.add h2).sub (h3.const_mul 2)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [norm_sub_sq_real, PiLp.inner_apply, Finset.mul_sum]
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm (q.1.2.ofLp _)]
  rw [mul_add, mul_sub, sub_add_eq_add_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Tensor-product formula for `twoParticleRelEnergy f t` at `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleRelEnergy_formula {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleRelEnergy f t =
      2 * totalMass f t * totalEnergy f t - 2 * ∑ i : Fin n, totalMomentum f t i ^ 2 := by
  rw [twoParticleRelEnergy_def]
  have h1 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_energy ht)
  have h2 := integrable_prod_swap (hsol.integrable_timeSlice_energy ht)
    (hsol.integrable_timeSlice ht)
  have h_sum_int : ∀ s : Finset (Fin n),
      Integrable (fun q : Phase2 n ↦
        ∑ i ∈ s, (f q.2.1 q.2.2 t * q.2.2 i) * (f q.1.1 q.1.2 t * q.1.2 i)) volume ∧
      (∫ q : Phase2 n,
        ∑ i ∈ s, (f q.2.1 q.2.2 t * q.2.2 i) * (f q.1.1 q.1.2 t * q.1.2 i)) =
        ∑ i ∈ s, totalMomentum f t i ^ 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi_int := integrable_prod_swap (hsol.integrable_timeSlice_momentum ht i)
        (hsol.integrable_timeSlice_momentum ht i)
      refine ⟨hi_int.add ih.1, ?_⟩
      rw [integral_add hi_int ih.1, ih.2,
        integral_prod_swap (fun p ↦ f p.1 p.2 t * p.2 i) (fun p ↦ f p.1 p.2 t * p.2 i),
        ← totalMomentum_def, sq]
  let e₁ : Phase2 n → ℝ := fun q ↦ (f q.2.1 q.2.2 t * ‖q.2.2‖ ^ 2) * f q.1.1 q.1.2 t
  let e₂ : Phase2 n → ℝ := fun q ↦ f q.2.1 q.2.2 t * (f q.1.1 q.1.2 t * ‖q.1.2‖ ^ 2)
  let e₃ : Phase2 n → ℝ :=
    fun q ↦ 2 * ∑ i : Fin n, (f q.2.1 q.2.2 t * q.2.2 i) * (f q.1.1 q.1.2 t * q.1.2 i)
  have h_exp : (fun q : Phase2 n ↦ f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) =
      fun q ↦ (e₁ q + e₂ q) - e₃ q :=
    funext fun q ↦ by
      rw [norm_sub_sq_real, PiLp.inner_apply, Finset.mul_sum]
      simp only [e₁, e₂, e₃, RCLike.inner_apply, conj_trivial]
      simp_rw [mul_comm (q.1.2.ofLp _)]
      have h_mul : ∑ x : Fin n, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
          (2 * (q.2.2.ofLp x * q.1.2.ofLp x)) =
          2 * ∑ i : Fin n, (f q.2.1 q.2.2 t * q.2.2.ofLp i) * (f q.1.1 q.1.2 t * q.1.2.ofLp i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [mul_add, mul_sub, Finset.mul_sum, h_mul]; ring
  have h12_int : Integrable (fun q ↦ e₁ q + e₂ q) volume := h1.add h2
  rw [h_exp, integral_sub h12_int ((h_sum_int Finset.univ).1.const_mul 2), integral_add h1 h2]
  dsimp only [e₁, e₂, e₃]
  rw [integral_const_mul, (h_sum_int Finset.univ).2,
    integral_prod_swap (fun p ↦ f p.1 p.2 t) (fun p ↦ f p.1 p.2 t * ‖p.2‖ ^ 2),
    integral_prod_swap (fun p ↦ f p.1 p.2 t * ‖p.2‖ ^ 2) (fun p ↦ f p.1 p.2 t),
    ← totalMass_def, ← totalEnergy_def]; ring

/-- Conservation of two-particle relative kinetic energy for `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleRelEnergy_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleRelEnergy f t = twoParticleRelEnergy f 0 := by
  rw [hsol.twoParticleRelEnergy_formula ht, hsol.twoParticleRelEnergy_formula le_rfl,
    hsol.totalMass_eq ht, hsol.totalEnergy_eq ht]
  simp_rw [hsol.totalMomentum_eq ht]

/-- Two-particle phase-space integrability of the virial integrand for `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_twoParticleVirial {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)) volume := by
  have h1 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_angularMomentum hloc ht)
  have h2 := integrable_prod_swap (hsol.integrable_timeSlice_angularMomentum hloc ht)
    (hsol.integrable_timeSlice ht)
  have h3 : Integrable (fun q : Phase2 n ↦
      ∑ i : Fin n, (f q.2.1 q.2.2 t * q.2.1 i) * (f q.1.1 q.1.2 t * q.1.2 i)) volume := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (integrable_prod_swap (hsol.integrable_timeSlice_momentum ht i)
        (integrable_timeSlice_space_coord hsol hloc ht i)).add ih
  have h4 : Integrable (fun q : Phase2 n ↦
      ∑ i : Fin n, (f q.2.1 q.2.2 t * q.2.2 i) * (f q.1.1 q.1.2 t * q.1.1 i)) volume := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (integrable_prod_swap (integrable_timeSlice_space_coord hsol hloc ht i)
        (hsol.integrable_timeSlice_momentum ht i)).add ih
  refine (((h1.add h2).sub h3).sub h4).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  have h_inn : inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) =
      inner ℝ q.2.1 q.2.2 + inner ℝ q.1.1 q.1.2 -
        (∑ i : Fin n, q.2.1 i * q.1.2 i) - (∑ i : Fin n, q.2.2 i * q.1.1 i) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      PiLp.inner_apply q.2.1 q.1.2, PiLp.inner_apply q.1.1 q.2.2]
    simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [mul_comm (q.1.2.ofLp _)]; ring
  rw [h_inn, mul_sub, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma twoParticleVirial_formula {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {s : ℝ} (hs : 0 ≤ s) :
    twoParticleVirial f s =
      2 * totalMass f s * singleAngularMomentum f s -
        2 * ∑ i : Fin n, singleSpatialMoment f s i * totalMomentum f s i := by
  rw [twoParticleVirial_def]
  have h1 := integrable_prod_swap (hsol.integrable_timeSlice hs)
    (hsol.integrable_timeSlice_angularMomentum hloc hs)
  have h2 := integrable_prod_swap (hsol.integrable_timeSlice_angularMomentum hloc hs)
    (hsol.integrable_timeSlice hs)
  have h_sum3 : ∀ u : Finset (Fin n),
      Integrable (fun q : Phase2 n ↦
        ∑ i ∈ u, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i)) volume ∧
      (∫ q : Phase2 n,
        ∑ i ∈ u, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i)) =
        ∑ i ∈ u, singleSpatialMoment f s i * totalMomentum f s i := by
    intro u; induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi_int := integrable_prod_swap (hsol.integrable_timeSlice_momentum hs i)
        (integrable_timeSlice_space_coord hsol hloc hs i)
      refine ⟨hi_int.add ih.1, ?_⟩
      rw [integral_add hi_int ih.1, ih.2,
        integral_prod_swap (fun p ↦ f p.1 p.2 s * p.2 i) (fun p ↦ f p.1 p.2 s * p.1 i),
        ← singleSpatialMoment, ← totalMomentum_def]
  have h_sum4 : ∀ u : Finset (Fin n),
      Integrable (fun q : Phase2 n ↦
        ∑ i ∈ u, (f q.2.1 q.2.2 s * q.2.2 i) * (f q.1.1 q.1.2 s * q.1.1 i)) volume ∧
      (∫ q : Phase2 n,
        ∑ i ∈ u, (f q.2.1 q.2.2 s * q.2.2 i) * (f q.1.1 q.1.2 s * q.1.1 i)) =
        ∑ i ∈ u, totalMomentum f s i * singleSpatialMoment f s i := by
    intro u; induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi_int := integrable_prod_swap (integrable_timeSlice_space_coord hsol hloc hs i)
        (hsol.integrable_timeSlice_momentum hs i)
      refine ⟨hi_int.add ih.1, ?_⟩
      rw [integral_add hi_int ih.1, ih.2,
        integral_prod_swap (fun p ↦ f p.1 p.2 s * p.1 i) (fun p ↦ f p.1 p.2 s * p.2 i),
        ← singleSpatialMoment, ← totalMomentum_def]
  have h_exp : (fun q : Phase2 n ↦
      f q.2.1 q.2.2 s * f q.1.1 q.1.2 s * inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)) =
      fun q ↦ (f q.2.1 q.2.2 s * inner ℝ q.2.1 q.2.2) * f q.1.1 q.1.2 s +
        f q.2.1 q.2.2 s * (f q.1.1 q.1.2 s * inner ℝ q.1.1 q.1.2) -
        (∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i)) -
        (∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.2 i) * (f q.1.1 q.1.2 s * q.1.1 i)) :=
    funext fun q ↦ by
      have h_inn : inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) =
          inner ℝ q.2.1 q.2.2 + inner ℝ q.1.1 q.1.2 -
            (∑ i : Fin n, q.2.1 i * q.1.2 i) - (∑ i : Fin n, q.2.2 i * q.1.1 i) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          PiLp.inner_apply q.2.1 q.1.2, PiLp.inner_apply q.1.1 q.2.2]
        simp only [RCLike.inner_apply, conj_trivial]
        simp_rw [mul_comm (q.1.2.ofLp _)]; ring
      rw [h_inn, mul_sub, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h12 := h1.add h2
  have h123 := h12.sub (h_sum3 Finset.univ).1
  have h_sub1 : (∫ q : Phase2 n,
      (f q.2.1 q.2.2 s * inner ℝ q.2.1 q.2.2) * f q.1.1 q.1.2 s +
        f q.2.1 q.2.2 s * (f q.1.1 q.1.2 s * inner ℝ q.1.1 q.1.2) -
        (∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i)) -
        (∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.2 i) * (f q.1.1 q.1.2 s * q.1.1 i))) =
      (∫ q : Phase2 n,
        (f q.2.1 q.2.2 s * inner ℝ q.2.1 q.2.2) * f q.1.1 q.1.2 s +
          f q.2.1 q.2.2 s * (f q.1.1 q.1.2 s * inner ℝ q.1.1 q.1.2) -
          (∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i))) -
        ∫ q : Phase2 n,
          ∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.2 i) * (f q.1.1 q.1.2 s * q.1.1 i) :=
    integral_sub h123 (h_sum4 Finset.univ).1
  have h_sub2 : (∫ q : Phase2 n,
      (f q.2.1 q.2.2 s * inner ℝ q.2.1 q.2.2) * f q.1.1 q.1.2 s +
        f q.2.1 q.2.2 s * (f q.1.1 q.1.2 s * inner ℝ q.1.1 q.1.2) -
        (∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i))) =
      (∫ q : Phase2 n,
        (f q.2.1 q.2.2 s * inner ℝ q.2.1 q.2.2) * f q.1.1 q.1.2 s +
          f q.2.1 q.2.2 s * (f q.1.1 q.1.2 s * inner ℝ q.1.1 q.1.2)) -
        ∫ q : Phase2 n,
          ∑ i : Fin n, (f q.2.1 q.2.2 s * q.2.1 i) * (f q.1.1 q.1.2 s * q.1.2 i) :=
    integral_sub h12 (h_sum3 Finset.univ).1
  rw [h_exp, h_sub1, h_sub2, integral_add h1 h2,
    (h_sum3 Finset.univ).2, (h_sum4 Finset.univ).2,
    integral_prod_swap (fun p ↦ f p.1 p.2 s) (fun p ↦ f p.1 p.2 s * inner ℝ p.1 p.2),
    integral_prod_swap (fun p ↦ f p.1 p.2 s * inner ℝ p.1 p.2) (fun p ↦ f p.1 p.2 s),
    ← totalMass_def, ← singleAngularMomentum_def,
    Finset.sum_congr rfl fun i _ ↦ mul_comm (totalMomentum f s i) (singleSpatialMoment f s i)]
  ring

/-- Lemma 3.1: linear growth of the two-particle virial
`twoParticleVirial f t = twoParticleVirial f 0 + t * twoParticleRelEnergy f 0` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleVirial_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleVirial f t = twoParticleVirial f 0 + t * twoParticleRelEnergy f 0 := by
  rw [twoParticleVirial_formula hsol hloc ht, twoParticleVirial_formula hsol hloc le_rfl,
    hsol.twoParticleRelEnergy_formula le_rfl,
    hsol.totalMass_eq ht, hsol.singleAngularMomentum_eq hloc ht]
  have h_sum_eq : (∑ i : Fin n, singleSpatialMoment f t i * totalMomentum f t i) =
      (∑ i : Fin n, singleSpatialMoment f 0 i * totalMomentum f 0 i) +
        t * ∑ i : Fin n, totalMomentum f 0 i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [singleSpatialMoment_eq hsol hloc ht i, hsol.totalMomentum_eq ht i]; ring
  rw [h_sum_eq]; ring

end VirialEvolution

/-! ### Theorem 3.1: a priori bound and uncertainty divergence -/

section Theorem31

/-- Two-particle phase-space integrability of the interaction uncertainty integrand for `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_interactionUncertainty {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * (‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖)) volume := by
  have h_sp2 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_space_sq hloc ht)
  have h_sp1 := integrable_prod_swap (hsol.integrable_timeSlice_space_sq hloc ht)
    (hsol.integrable_timeSlice ht)
  have h_en2 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_energy ht)
  have h_en1 := integrable_prod_swap (hsol.integrable_timeSlice_energy ht)
    (hsol.integrable_timeSlice ht)
  refine (((h_sp2.add h_en2).add (h_sp1.add h_en1)).const_mul 2).mono'
    ((hsol.integrable_twoParticle_timeSlice ht).aestronglyMeasurable.mul
      (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).norm.mul
        ((continuous_snd.comp continuous_snd).sub
          (continuous_snd.comp continuous_fst)).norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
  have h_amgm : ‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖ ≤
      ‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖q.2.1 - q.1.1‖ - ‖q.2.2 - q.1.2‖),
      norm_nonneg (q.2.1 - q.1.1), norm_nonneg (q.2.2 - q.1.2)]
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  dsimp only [Pi.mul_apply, Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left (h_amgm.trans (twoParticle_diff_sq_bound q)) hf_nn]

/-- Two-particle phase-space integrability of the quadratic localization weight at any `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_twoParticle_quadDiff {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
        (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
          inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2))) volume := by
  have h_sp2 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_space_sq hloc ht)
  have h_sp1 := integrable_prod_swap (hsol.integrable_timeSlice_space_sq hloc ht)
    (hsol.integrable_timeSlice ht)
  have h_en2 := integrable_prod_swap (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice_energy ht)
  have h_en1 := integrable_prod_swap (hsol.integrable_timeSlice_energy ht)
    (hsol.integrable_timeSlice ht)
  have h_w_meas : Measurable (fun q : Phase2 n ↦
      ‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
        inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)) := by fun_prop
  refine (((h_sp2.add h_en2).add (h_sp1.add h_en1)).const_mul 4).mono'
    ((hsol.integrable_twoParticle_timeSlice ht).aestronglyMeasurable.mul
      h_w_meas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
  obtain ⟨h_lo, h_hi, _⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
  have h_nn : 0 ≤ ‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
      inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) := by
    linarith [sq_nonneg ‖q.2.1 - q.1.1‖, sq_nonneg ‖q.2.2 - q.1.2‖]
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs, abs_of_nonneg h_nn]
  dsimp only [Pi.mul_apply, Pi.add_apply]
  have h_bound := h_hi.trans
    (mul_le_mul_of_nonneg_left (twoParticle_diff_sq_bound q) zero_le_two)
  linarith [mul_le_mul_of_nonneg_left h_bound hf_nn]

/-- Two-particle phase-space integrability of `twoParticleInitialLocalizationBound`'s integrand. -/
theorem IsMesoscopicSolution.integrable_twoParticleInitialLocalization {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 0 * f q.1.1 q.1.2 0 *
        (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
          inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2))) volume :=
  hsol.integrable_twoParticle_quadDiff hloc le_rfl

private noncomputable def quadWeight₁ {n : ℕ} (p : Phase n) : ℝ :=
  ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - inner ℝ p.1 p.2

private noncomputable def quadWeight₂ {n : ℕ} (q : Phase2 n) : ℝ :=
  ‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 - inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)

private lemma measurable_quadWeight₁ {n : ℕ} : Measurable (quadWeight₁ (n := n)) := by
  unfold quadWeight₁; fun_prop

private lemma measurable_quadWeight₂ {n : ℕ} : Measurable (quadWeight₂ (n := n)) := by
  unfold quadWeight₂; fun_prop

private lemma quadWeight₁_nonneg {n : ℕ} (p : Phase n) : 0 ≤ quadWeight₁ p := by
  obtain ⟨h_lo, _, _⟩ := quadDiff_pointwise_bounds p.1 p.2
  dsimp [quadWeight₁]; linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

private lemma quadWeight₂_nonneg {n : ℕ} (q : Phase2 n) : 0 ≤ quadWeight₂ q := by
  obtain ⟨h_lo, _, _⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
  dsimp [quadWeight₂]; linarith [sq_nonneg ‖q.2.1 - q.1.1‖, sq_nonneg ‖q.2.2 - q.1.2‖]

private lemma phase_abs_moments {n : ℕ} {h : Phase n → ℝ}
    (hh : Integrable h volume) (hh_sp : Integrable (fun p ↦ h p * ‖p.1‖ ^ 2) volume)
    (hh_en : Integrable (fun p ↦ h p * ‖p.2‖ ^ 2) volume) :
    Integrable (fun p ↦ |h p|) volume ∧
      Integrable (fun p ↦ |h p| * ‖p.1‖ ^ 2) volume ∧
      Integrable (fun p ↦ |h p| * ‖p.2‖ ^ 2) volume ∧
      Integrable (fun p ↦ h p * quadWeight₁ p) volume ∧
      ∀ i : Fin n, Integrable (fun p ↦ h p * p.1 i) volume ∧
        Integrable (fun p ↦ h p * p.2 i) volume := by
  refine ⟨hh.norm, ?_, ?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · exact hh_sp.norm.congr (Filter.Eventually.of_forall fun p ↦ by simp [Real.norm_eq_abs])
  · exact hh_en.norm.congr (Filter.Eventually.of_forall fun p ↦ by simp [Real.norm_eq_abs])
  · refine ((hh_sp.norm.add hh_en.norm).const_mul 2).mono'
      (hh.aestronglyMeasurable.mul measurable_quadWeight₁.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    obtain ⟨_, h_hi, _⟩ := quadDiff_pointwise_bounds p.1 p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quadWeight₁_nonneg p), Pi.add_apply,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖p.1‖),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖p.2‖)]
    dsimp [quadWeight₁]; nlinarith [abs_nonneg (h p)]
  · refine (hh.norm.add hh_sp.norm).mono' (hh.aestronglyMeasurable.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        continuous_fst).aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    have h_c : |p.1 i| ≤ 1 + ‖p.1‖ ^ 2 := by
      have h0 := PiLp.norm_apply_le p.1 i
      rw [Real.norm_eq_abs] at h0
      nlinarith [sq_nonneg (‖p.1‖ - 1)]
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sq_nonneg ‖p.1‖)]
    exact (mul_le_mul_of_nonneg_left h_c (abs_nonneg _)).trans_eq (by ring)
  · refine (hh.norm.add hh_en.norm).mono' (hh.aestronglyMeasurable.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        continuous_snd).aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    have h_c : |p.2 i| ≤ 1 + ‖p.2‖ ^ 2 := by
      have h0 := PiLp.norm_apply_le p.2 i
      rw [Real.norm_eq_abs] at h0
      nlinarith [sq_nonneg (‖p.2‖ - 1)]
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sq_nonneg ‖p.2‖)]
    exact (mul_le_mul_of_nonneg_left h_c (abs_nonneg _)).trans_eq (by ring)

private lemma integrable_quadWeight₂_sep {n : ℕ} {h₂ h₁ : Phase n → ℝ}
    (h₂_m : Integrable h₂ volume) (h₂_sp : Integrable (fun p ↦ h₂ p * ‖p.1‖ ^ 2) volume)
    (h₂_en : Integrable (fun p ↦ h₂ p * ‖p.2‖ ^ 2) volume)
    (h₁_m : Integrable h₁ volume) (h₁_sp : Integrable (fun p ↦ h₁ p * ‖p.1‖ ^ 2) volume)
    (h₁_en : Integrable (fun p ↦ h₁ p * ‖p.2‖ ^ 2) volume) :
    Integrable (fun q : Phase2 n ↦ h₂ q.2 * h₁ q.1 * quadWeight₂ q) volume := by
  obtain ⟨h₂_am, h₂_asp, h₂_aen, _, _⟩ := phase_abs_moments h₂_m h₂_sp h₂_en
  obtain ⟨h₁_am, h₁_asp, h₁_aen, _, _⟩ := phase_abs_moments h₁_m h₁_sp h₁_en
  have h_dom := (((integrable_prod_swap h₁_am (h₂_asp.add h₂_aen)).add
    (integrable_prod_swap (h₁_asp.add h₁_aen) h₂_am)).const_mul 4)
  refine h_dom.mono'
    ((integrable_prod_swap h₁_m h₂_m).aestronglyMeasurable.mul
      measurable_quadWeight₂.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  obtain ⟨_, h_hi, _⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
  have h_bd : quadWeight₂ q ≤ 4 * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2 + ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) := by
    have := h_hi.trans (mul_le_mul_of_nonneg_left (twoParticle_diff_sq_bound q) zero_le_two)
    dsimp [quadWeight₂]; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (quadWeight₂_nonneg q)]
  exact (mul_le_mul_of_nonneg_left h_bd (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    (by dsimp only [Pi.add_apply]; ring)

private lemma quadWeight₂_expand {n : ℕ} (q : Phase2 n) :
    quadWeight₂ q =
      (quadWeight₁ q.2 + quadWeight₁ q.1) -
        2 * (∑ i : Fin n, q.2.1 i * q.1.1 i) -
        2 * (∑ i : Fin n, q.2.2 i * q.1.2 i) +
        (∑ i : Fin n, q.2.1 i * q.1.2 i) +
        (∑ i : Fin n, q.2.2 i * q.1.1 i) := by
  dsimp [quadWeight₂, quadWeight₁]
  rw [norm_sub_sq_real (x := q.2.1) (y := q.1.1),
    norm_sub_sq_real (x := q.2.2) (y := q.1.2),
    inner_sub_left, inner_sub_right, inner_sub_right,
    PiLp.inner_apply q.2.1 q.1.1, PiLp.inner_apply q.2.2 q.1.2,
    PiLp.inner_apply q.2.1 q.1.2, PiLp.inner_apply q.1.1 q.2.2]
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm (q.1.1.ofLp _), mul_comm (q.1.2.ofLp _)]
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ x : Fin n, 2 * (q.2.1.ofLp x * q.1.1.ofLp x) =
      2 * ∑ i : Fin n, q.2.1.ofLp i * q.1.1.ofLp i := by
    rw [Finset.mul_sum]
  have h2 : ∑ x : Fin n, 2 * (q.2.2.ofLp x * q.1.2.ofLp x) =
      2 * ∑ i : Fin n, q.2.2.ofLp i * q.1.2.ofLp i := by
    rw [Finset.mul_sum]
  rw [h1, h2]; ring

private lemma integral_quadWeight₂_vanish_left {n : ℕ} {g h : Phase n → ℝ}
    (hg_m : Integrable g volume) (hg_q₁ : Integrable (fun p ↦ g p * quadWeight₁ p) volume)
    (hg_coord : ∀ i : Fin n, Integrable (fun p ↦ g p * p.1 i) volume ∧
      Integrable (fun p ↦ g p * p.2 i) volume)
    (hg_zm : (∫ p : Phase n, g p) = 0)
    (hg_zq₁ : (∫ p : Phase n, g p * quadWeight₁ p) = 0)
    (hg_zx : ∀ i : Fin n, (∫ p : Phase n, g p * p.1 i) = 0)
    (hg_zξ : ∀ i : Fin n, (∫ p : Phase n, g p * p.2 i) = 0)
    (hh_m : Integrable h volume) (hh_q₁ : Integrable (fun p ↦ h p * quadWeight₁ p) volume)
    (hh_coord : ∀ i : Fin n, Integrable (fun p ↦ h p * p.1 i) volume ∧
      Integrable (fun p ↦ h p * p.2 i) volume) :
    (∫ q : Phase2 n, g q.2 * h q.1 * quadWeight₂ q) = 0 := by
  have ht1 := integrable_prod_swap hh_m hg_q₁
  have ht2 := integrable_prod_swap hh_q₁ hg_m
  have h_sum_gen : ∀ (w₂ w₁ : Fin n → Phase n → ℝ),
      (∀ i : Fin n, Integrable (w₂ i) volume) →
      (∀ i : Fin n, Integrable (w₁ i) volume) →
      (∀ i : Fin n, (∫ p : Phase n, w₂ i p) = 0) →
      ∀ u : Finset (Fin n),
        Integrable (fun q : Phase2 n ↦ ∑ i ∈ u, w₂ i q.2 * w₁ i q.1) volume ∧
        (∫ q : Phase2 n, ∑ i ∈ u, w₂ i q.2 * w₁ i q.1) = 0 := by
    intro w₂ w₁ hw₂ hw₁ hw₂_z u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi_i := integrable_prod_swap (hw₁ i) (hw₂ i)
      refine ⟨hi_i.add ih.1, ?_⟩
      rw [integral_add hi_i ih.1, ih.2, integral_prod_swap, hw₂_z i]; ring
  have hs1 := h_sum_gen (fun i p ↦ g p * p.1 i) (fun i p ↦ h p * p.1 i)
    (fun i ↦ (hg_coord i).1) (fun i ↦ (hh_coord i).1) hg_zx Finset.univ
  have hs2 := h_sum_gen (fun i p ↦ g p * p.2 i) (fun i p ↦ h p * p.2 i)
    (fun i ↦ (hg_coord i).2) (fun i ↦ (hh_coord i).2) hg_zξ Finset.univ
  have hs3 := h_sum_gen (fun i p ↦ g p * p.1 i) (fun i p ↦ h p * p.2 i)
    (fun i ↦ (hg_coord i).1) (fun i ↦ (hh_coord i).2) hg_zx Finset.univ
  have hs4 := h_sum_gen (fun i p ↦ g p * p.2 i) (fun i p ↦ h p * p.1 i)
    (fun i ↦ (hg_coord i).2) (fun i ↦ (hh_coord i).1) hg_zξ Finset.univ
  let f₁ : Phase2 n → ℝ := fun q ↦ (g q.2 * quadWeight₁ q.2) * h q.1
  let f₂ : Phase2 n → ℝ := fun q ↦ g q.2 * (h q.1 * quadWeight₁ q.1)
  let f₃ : Phase2 n → ℝ := fun q ↦ 2 * ∑ i : Fin n, (g q.2 * q.2.1 i) * (h q.1 * q.1.1 i)
  let f₄ : Phase2 n → ℝ := fun q ↦ 2 * ∑ i : Fin n, (g q.2 * q.2.2 i) * (h q.1 * q.1.2 i)
  let f₅ : Phase2 n → ℝ := fun q ↦ ∑ i : Fin n, (g q.2 * q.2.1 i) * (h q.1 * q.1.2 i)
  let f₆ : Phase2 n → ℝ := fun q ↦ ∑ i : Fin n, (g q.2 * q.2.2 i) * (h q.1 * q.1.1 i)
  have h_exp : (fun q : Phase2 n ↦ g q.2 * h q.1 * quadWeight₂ q) =
      fun q ↦ ((((f₁ q + f₂ q) - f₃ q) - f₄ q) + f₅ q) + f₆ q :=
    funext fun q ↦ by
      rw [quadWeight₂_expand q]
      dsimp only [f₁, f₂, f₃, f₄, f₅, f₆]
      rw [mul_add, mul_add, mul_sub, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
      have ht_1 : ∑ i : Fin n, g q.2 * h q.1 * (2 * (q.2.1.ofLp i * q.1.1.ofLp i)) =
          2 * ∑ i : Fin n, (g q.2 * q.2.1.ofLp i) * (h q.1 * q.1.1.ofLp i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have ht_2 : g q.2 * h q.1 * (2 * ∑ i : Fin n, q.2.2.ofLp i * q.1.2.ofLp i) =
          2 * ∑ i : Fin n, (g q.2 * q.2.2.ofLp i) * (h q.1 * q.1.2.ofLp i) := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have ht_3 : g q.2 * h q.1 * (∑ i : Fin n, q.2.1.ofLp i * q.1.2.ofLp i) =
          ∑ i : Fin n, (g q.2 * q.2.1.ofLp i) * (h q.1 * q.1.2.ofLp i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have ht_4 : g q.2 * h q.1 * (∑ i : Fin n, q.2.2.ofLp i * q.1.1.ofLp i) =
          ∑ i : Fin n, (g q.2 * q.2.2.ofLp i) * (h q.1 * q.1.1.ofLp i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [ht_1, ht_2, ht_3, ht_4]; ring
  have hi1 : Integrable (fun q ↦ f₁ q + f₂ q) volume := ht1.add ht2
  have hi2 : Integrable (fun q ↦ (f₁ q + f₂ q) - f₃ q) volume := hi1.sub (hs1.1.const_mul 2)
  have hi3 : Integrable (fun q ↦ ((f₁ q + f₂ q) - f₃ q) - f₄ q) volume :=
    hi2.sub (hs2.1.const_mul 2)
  have hi4 : Integrable (fun q ↦ (((f₁ q + f₂ q) - f₃ q) - f₄ q) + f₅ q) volume :=
    hi3.add hs3.1
  rw [h_exp, integral_add hi4 hs4.1, integral_add hi3 hs3.1,
    integral_sub hi2 (hs2.1.const_mul 2), integral_sub hi1 (hs1.1.const_mul 2),
    integral_add ht1 ht2]
  dsimp only [f₁, f₂, f₃, f₄, f₅, f₆]
  rw [integral_const_mul, integral_const_mul, hs1.2, hs2.2, hs3.2, hs4.2,
    integral_prod_swap h (fun p ↦ g p * quadWeight₁ p),
    integral_prod_swap (fun p ↦ h p * quadWeight₁ p) g, hg_zq₁, hg_zm]; ring

private lemma integral_charShift_quadDiff_eq {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ q : Phase2 n, f (q.2.1 + t • q.2.2) q.2.2 t * f (q.1.1 + t • q.1.2) q.1.2 t *
        (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
          inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2))) =
      twoParticleInitialLocalizationBound f := by
  obtain ⟨G₁, hG₁, hG₁_en, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  obtain ⟨G₂, hG₂, hG₂_sp, hG₂_bound⟩ := hloc.2 t ht
  let f₀ : Phase n → ℝ := fun p ↦ f p.1 p.2 0
  let ΔI : Phase n → ℝ := fun p ↦ ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s
  have h_meas_ΔI : Measurable ΔI := by
    dsimp [ΔI]; simp_rw [intervalIntegral.integral_of_le ht]
    exact hsol.2.2.2.1.stronglyMeasurable.integral_prod_right'.measurable
  have hΔI_int : Integrable ΔI volume := by
    refine (hG₁.const_mul t).mono' h_meas_ΔI.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := G₁ p) fun s hs ↦ by
        rw [Set.uIoc_of_le ht] at hs; rw [Real.norm_eq_abs]
        exact hG₁_bound p s (Set.Ioc_subset_Icc_self hs)
    rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h_norm
    exact h_norm.trans_eq (by ring)
  have hΔI_sp : Integrable (fun p : Phase n ↦ ΔI p * ‖p.1‖ ^ 2) volume :=
    integrable_char_timeIntegral₁ hsol ht hG₂_bound (continuous_fst.norm.pow 2).measurable
      (hG₂_sp.congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [abs_of_nonneg (sq_nonneg ‖p.1‖)]))
  have hΔI_en : Integrable (fun p : Phase n ↦ ΔI p * ‖p.2‖ ^ 2) volume :=
    integrable_char_timeIntegral₁ hsol ht hG₁_bound (continuous_snd.norm.pow 2).measurable
      (hG₁_en.congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [abs_of_nonneg (sq_nonneg ‖p.2‖)]))
  obtain ⟨_, _, _, hf₀_q₁, hf₀_coord⟩ :=
    phase_abs_moments hsol.2.2.2.2.2.1 hloc.1 hsol.2.2.2.2.2.2
  obtain ⟨_, _, _, hΔI_q₁, hΔI_coord⟩ := phase_abs_moments hΔI_int hΔI_sp hΔI_en
  have hΔI_zm : (∫ p : Phase n, ΔI p) = 0 := by
    have h_eq := integral_charInteraction_weight₁_eq_zero hsol ht (w := fun _ ↦ (1 : ℝ))
      measurable_const (by simpa using hG₁)
      (fun p s hs ↦ by rw [abs_one, mul_one]; exact hG₁_bound p s hs)
      (fun x s hs_s ↦ by simpa using hsol.2.1.integral_mass_eq_zero x hs_s)
    simpa [ΔI] using h_eq
  have hΔI_zx : ∀ i : Fin n, (∫ p : Phase n, ΔI p * p.1 i) = 0 := by
    intro i
    have h1 := singleSpatialMoment_eq hsol hloc ht i
    rw [singleSpatialMoment, ← integral_comp_charShift₁ (n := n) t] at h1
    let g₁ : Phase n → ℝ := fun p ↦ f₀ p * p.1 i
    let g₂ : Phase n → ℝ := fun p ↦ ΔI p * p.1 i
    let g₁₂ : Phase n → ℝ := fun p ↦ g₁ p + g₂ p
    let g₃ : Phase n → ℝ := fun p ↦ t * (f (p.1 + t • p.2) p.2 t * p.2 i)
    have h_sp : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * (p.1 + t • p.2) i) =
        fun p ↦ g₁₂ p + g₃ p :=
      funext fun p ↦ by
        have h_val := char_integral_eq₁ hsol ht hG₁_bound p
        dsimp only [g₁₂, g₁, g₂, g₃, f₀, ΔI]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          f (p.1 + t • p.2) p.2 t * (p.1.ofLp i + t * p.2.ofLp i)
            = f (p.1 + t • p.2) p.2 t * p.1.ofLp i +
                t * (f (p.1 + t • p.2) p.2 t * p.2.ofLp i) := by ring
          _ = (f p.1 p.2 0 + ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * p.1.ofLp i +
                t * (f (p.1 + t • p.2) p.2 t * p.2.ofLp i) := by rw [h_val]
          _ = _ := by ring
    have h_en_t := (integrable_comp_charShift₁_iff (n := n) t).mpr
      (hsol.integrable_timeSlice_momentum ht i)
    have hg₁₂_int : Integrable g₁₂ volume := (hf₀_coord i).1.add (hΔI_coord i).1
    have h1' : (∫ p : Phase n, (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * (p.1 + t • p.2) i) p) =
        singleSpatialMoment f 0 i + t * totalMomentum f 0 i := h1
    rw [h_sp, integral_add hg₁₂_int (h_en_t.const_mul t)] at h1'
    dsimp only [g₁₂, g₃] at h1'
    rw [integral_add (hf₀_coord i).1 (hΔI_coord i).1, integral_const_mul,
      integral_comp_charShift₁ (n := n) t (fun p ↦ f p.1 p.2 t * p.2 i),
      ← totalMomentum_def, hsol.totalMomentum_eq ht i, singleSpatialMoment] at h1'
    dsimp only [g₂] at h1'; linarith
  have hΔI_zξ : ∀ i : Fin n, (∫ p : Phase n, ΔI p * p.2 i) = 0 := by
    intro i
    have h1 := hsol.totalMomentum_eq ht i
    rw [totalMomentum_def, ← integral_comp_charShift₁ (n := n) t] at h1
    have h_sp : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * p.2 i) =
        fun p ↦ f₀ p * p.2 i + ΔI p * p.2 i :=
      funext fun p ↦ by rw [char_integral_eq₁ hsol ht hG₁_bound p, add_mul]
    rw [h_sp, integral_add (hf₀_coord i).2 (hΔI_coord i).2, totalMomentum_def] at h1
    linarith
  have hΔI_zq₁ : (∫ p : Phase n, ΔI p * quadWeight₁ p) = 0 := by
    refine integral_charInteraction_weight₁_eq_zero hsol ht measurable_quadWeight₁
      ((hG₂_sp.add hG₁_en).const_mul 2) (fun p s hs ↦ ?_) (fun x s hs_s ↦ ?_)
    · obtain ⟨_, h_hi, _⟩ := quadDiff_pointwise_bounds p.1 p.2
      rw [abs_of_nonneg (quadWeight₁_nonneg p)]
      simp only [Pi.add_apply]
      dsimp [quadWeight₁]
      nlinarith [abs_nonneg (I f (p.1 + s • p.2) p.2 s),
        hG₂_bound p s hs, hG₁_bound p s hs, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    · rw [show (fun ξ : RVec n ↦ I f x ξ s * quadWeight₁ (x + (-s) • ξ, ξ)) =
          fun ξ ↦ (‖x‖ ^ 2 * I f x ξ s - (2 * s + 1) * (I f x ξ s * inner ℝ x ξ)) +
            (s ^ 2 + s + 1) * (I f x ξ s * ‖ξ‖ ^ 2) from funext fun ξ ↦ by
        dsimp [quadWeight₁]
        have h_n : ‖x + (-s) • ξ‖ ^ 2 = ‖x‖ ^ 2 - 2 * s * inner ℝ x ξ + s ^ 2 * ‖ξ‖ ^ 2 := by
          rw [neg_smul, ← sub_eq_add_neg, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
            real_inner_smul_right]; nlinarith [sq_abs s]
        have h_i : inner ℝ (x + (-s) • ξ) ξ = inner ℝ x ξ - s * ‖ξ‖ ^ 2 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
        rw [h_n, h_i]; ring]
      have hI := hsol.2.1
      have h_m := (hI.integrable_mass x hs_s).const_mul (‖x‖ ^ 2)
      have h_in := (hI.integrable_inner x x hs_s).const_mul (2 * s + 1)
      have h_mi : Integrable (fun ξ ↦ ‖x‖ ^ 2 * I f x ξ s -
          (2 * s + 1) * (I f x ξ s * inner ℝ x ξ)) volume := h_m.sub h_in
      have h_e := (hI.integrable_energy x hs_s).const_mul (s ^ 2 + s + 1)
      have h_sum12 : (∫ ξ : RVec n, ‖x‖ ^ 2 * I f x ξ s -
          (2 * s + 1) * (I f x ξ s * inner ℝ x ξ)) = 0 := by
        rw [integral_sub h_m h_in, integral_const_mul, integral_const_mul,
          hI.integral_mass_eq_zero x hs_s, hI.integral_inner_eq_zero x x hs_s]; ring
      rw [integral_add h_mi h_e, h_sum12, zero_add, integral_const_mul,
        hI.integral_energy_eq_zero x hs_s, mul_zero]
  have h_z10 := integral_quadWeight₂_vanish_left hΔI_int hΔI_q₁ hΔI_coord hΔI_zm hΔI_zq₁
    hΔI_zx hΔI_zξ hsol.2.2.2.2.2.1 hf₀_q₁ hf₀_coord
  have h_z11 := integral_quadWeight₂_vanish_left hΔI_int hΔI_q₁ hΔI_coord hΔI_zm hΔI_zq₁
    hΔI_zx hΔI_zξ hΔI_int hΔI_q₁ hΔI_coord
  have h_z01 : (∫ q : Phase2 n, f₀ q.2 * ΔI q.1 * quadWeight₂ q) = 0 := by
    have h_swap : (∫ q : Phase2 n, f₀ q.2 * ΔI q.1 * quadWeight₂ q) =
        ∫ q : Phase2 n, ΔI q.2 * f₀ q.1 * quadWeight₂ q := by
      rw [Measure.volume_eq_prod,
        ← (Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
          (ν := (volume : Measure (Phase n)))).integral_comp
          (Homeomorph.prodComm (Phase n) (Phase n)).measurableEmbedding
          (fun q : Phase2 n ↦ f₀ q.2 * ΔI q.1 * quadWeight₂ q)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      have hQ_symm : quadWeight₂ q.swap = quadWeight₂ q := by
        dsimp [quadWeight₂]; rw [norm_sub_rev q.2.1 q.1.1, norm_sub_rev q.2.2 q.1.2,
          ← neg_sub q.2.1 q.1.1, ← neg_sub q.2.2 q.1.2, inner_neg_neg]
      dsimp [Homeomorph.prodComm]
      simp only [hQ_symm]; ring
    rw [h_swap]; exact h_z10
  have h_i00 := integrable_quadWeight₂_sep hsol.2.2.2.2.2.1 hloc.1 hsol.2.2.2.2.2.2
    hsol.2.2.2.2.2.1 hloc.1 hsol.2.2.2.2.2.2
  have h_i01 := integrable_quadWeight₂_sep hsol.2.2.2.2.2.1 hloc.1 hsol.2.2.2.2.2.2
    hΔI_int hΔI_sp hΔI_en
  have h_i10 := integrable_quadWeight₂_sep hΔI_int hΔI_sp hΔI_en
    hsol.2.2.2.2.2.1 hloc.1 hsol.2.2.2.2.2.2
  have h_i11 := integrable_quadWeight₂_sep hΔI_int hΔI_sp hΔI_en hΔI_int hΔI_sp hΔI_en
  let t00 : Phase2 n → ℝ := fun q ↦ f₀ q.2 * f₀ q.1 * quadWeight₂ q
  let t01 : Phase2 n → ℝ := fun q ↦ f₀ q.2 * ΔI q.1 * quadWeight₂ q
  let t10 : Phase2 n → ℝ := fun q ↦ ΔI q.2 * f₀ q.1 * quadWeight₂ q
  let t11 : Phase2 n → ℝ := fun q ↦ ΔI q.2 * ΔI q.1 * quadWeight₂ q
  let s01 : Phase2 n → ℝ := fun q ↦ t00 q + t01 q
  let s23 : Phase2 n → ℝ := fun q ↦ t10 q + t11 q
  have hs01_int : Integrable s01 volume := h_i00.add h_i01
  have hs23_int : Integrable s23 volume := h_i10.add h_i11
  have h_decomp : (fun q : Phase2 n ↦
      f (q.2.1 + t • q.2.2) q.2.2 t * f (q.1.1 + t • q.1.2) q.1.2 t * quadWeight₂ q) =
      fun q ↦ s01 q + s23 q :=
    funext fun q ↦ by
      rw [char_integral_eq₁ hsol ht hG₁_bound q.2, char_integral_eq₁ hsol ht hG₁_bound q.1]
      dsimp only [s01, s23, t00, t01, t10, t11, f₀, ΔI]; ring
  change (∫ q : Phase2 n,
      f (q.2.1 + t • q.2.2) q.2.2 t * f (q.1.1 + t • q.1.2) q.1.2 t * quadWeight₂ q) =
    twoParticleInitialLocalizationBound f
  rw [h_decomp, integral_add hs01_int hs23_int]
  dsimp only [s01, s23]
  rw [integral_add h_i00 h_i01, integral_add h_i10 h_i11]
  rw [h_z01, h_z10, h_z11, twoParticleInitialLocalizationBound_def]
  dsimp only [quadWeight₂]; ring

/-- Pointwise dominance `twoParticleVirial f t ≤ interactionUncertainty f t` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleVirial_le_interactionUncertainty {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleVirial f t ≤ interactionUncertainty f t := by
  rw [twoParticleVirial_def, interactionUncertainty_def]
  exact integral_mono (hsol.integrable_twoParticleVirial hloc ht)
    (hsol.integrable_interactionUncertainty hloc ht) fun q ↦
      mul_le_mul_of_nonneg_left (real_inner_le_norm (q.2.1 - q.1.1) (q.2.2 - q.1.2))
        (mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht))

private lemma interactionUncertainty_sub_twoParticleVirial_le_two_thirds {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    interactionUncertainty f t - twoParticleVirial f t ≤
      (2 / 3 : ℝ) * twoParticleInitialLocalizationBound f := by
  rw [interactionUncertainty_def, twoParticleVirial_def,
    ← integral_sub (hsol.integrable_interactionUncertainty hloc ht)
      (hsol.integrable_twoParticleVirial hloc ht),
    ← integral_comp_charShift₂ (n := n) t]
  let ft : Phase n → ℝ := fun p ↦ f (p.1 + t • p.2) p.2 t
  have hft_int : Integrable ft volume :=
    (integrable_comp_charShift₁_iff (n := n) t).mpr (hsol.integrable_timeSlice ht)
  have hft_en : Integrable (fun p : Phase n ↦ ft p * ‖p.2‖ ^ 2) volume :=
    (integrable_comp_charShift₁_iff (n := n) t).mpr (hsol.integrable_timeSlice_energy ht)
  have hft_sp_s : Integrable (fun p : Phase n ↦ ft p * ‖p.1 + t • p.2‖ ^ 2) volume :=
    (integrable_comp_charShift₁_iff (n := n) t).mpr
      (hsol.integrable_timeSlice_space_sq hloc ht)
  have hft_sp : Integrable (fun p : Phase n ↦ ft p * ‖p.1‖ ^ 2) volume := by
    refine ((hft_sp_s.const_mul 2).add (hft_en.const_mul (2 * t ^ 2))).mono'
      (hft_int.aestronglyMeasurable.mul
        (continuous_fst.norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hft_nn := hsol.1 (p.1 + t • p.2) p.2 t ht
    have h_p1 : p.1 = (p.1 + t • p.2) - t • p.2 := by abel
    have h_sq : ‖p.1‖ ^ 2 ≤ 2 * ‖p.1 + t • p.2‖ ^ 2 + 2 * t ^ 2 * ‖p.2‖ ^ 2 := by
      calc ‖p.1‖ ^ 2 = ‖(p.1 + t • p.2) - t • p.2‖ ^ 2 := by rw [← h_p1]
        _ ≤ (‖p.1 + t • p.2‖ + ‖t • p.2‖) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; exact norm_sub_le _ _)
        _ ≤ 2 * ‖p.1 + t • p.2‖ ^ 2 + 2 * (t * ‖p.2‖) ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
            nlinarith [sq_nonneg (‖p.1 + t • p.2‖ - t * ‖p.2‖)]
        _ = 2 * ‖p.1 + t • p.2‖ ^ 2 + 2 * t ^ 2 * ‖p.2‖ ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hft_nn, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left h_sq hft_nn).trans_eq (by ring)
  have h_lhs_int := (integrable_comp_charShift₂_iff (n := n) t).mpr
    ((hsol.integrable_interactionUncertainty hloc ht).sub
      (hsol.integrable_twoParticleVirial hloc ht))
  have h_rhs_int :=
    (integrable_quadWeight₂_sep hft_int hft_sp hft_en hft_int hft_sp hft_en).const_mul (2 / 3 : ℝ)
  refine (integral_mono h_lhs_int h_rhs_int fun q ↦ ?_).trans_eq ?_
  · simp only [Pi.sub_apply, charShiftHomeomorph₂_apply]
    have hf_nn := mul_nonneg (hsol.1 (q.2.1 + t • q.2.2) q.2.2 t ht)
      (hsol.1 (q.1.1 + t • q.1.2) q.1.2 t ht)
    have h_dx : (q.2.1 + t • q.2.2) - (q.1.1 + t • q.1.2) =
        (q.2.1 - q.1.1) + t • (q.2.2 - q.1.2) := by
      rw [smul_sub]; abel
    rw [h_dx, ← mul_sub]
    have h_tri : ‖(q.2.1 - q.1.1) + t • (q.2.2 - q.1.2)‖ ≤
        ‖q.2.1 - q.1.1‖ + t * ‖q.2.2 - q.1.2‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht])
    have h_inn : inner ℝ ((q.2.1 - q.1.1) + t • (q.2.2 - q.1.2)) (q.2.2 - q.1.2) =
        inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) + t * ‖q.2.2 - q.1.2‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    obtain ⟨_, _, h23⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
    have h_geo : ‖(q.2.1 - q.1.1) + t • (q.2.2 - q.1.2)‖ * ‖q.2.2 - q.1.2‖ -
        inner ℝ ((q.2.1 - q.1.1) + t • (q.2.2 - q.1.2)) (q.2.2 - q.1.2) ≤
        (2 / 3 : ℝ) * (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
          inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)) := by
      nlinarith [norm_nonneg (q.2.2 - q.1.2)]
    dsimp only [ft, quadWeight₂]
    exact (mul_le_mul_of_nonneg_left h_geo hf_nn).trans_eq (by ring)
  · dsimp only [ft, quadWeight₂]
    rw [integral_const_mul]; congr 1
    exact integral_charShift_quadDiff_eq hsol hloc ht

/-- Non-negativity of `twoParticleInitialLocalizationBound f`. -/
theorem IsMesoscopicSolution.twoParticleInitialLocalizationBound_nonneg {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) :
    0 ≤ twoParticleInitialLocalizationBound f := by
  rw [twoParticleInitialLocalizationBound_def]
  refine integral_nonneg fun q ↦ mul_nonneg
    (mul_nonneg (hsol.1 q.2.1 q.2.2 0 le_rfl) (hsol.1 q.1.1 q.1.2 0 le_rfl)) ?_
  obtain ⟨h_lo, _, _⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
  linarith [sq_nonneg ‖q.2.1 - q.1.1‖, sq_nonneg ‖q.2.2 - q.1.2‖]

private lemma volume_singleton_phase_eq_zero {n : ℕ} (hn : 1 ≤ n) (p₀ : Phase n) :
    volume ({p₀} : Set (Phase n)) = 0 := by
  have h_vec : ∀ x₀ : RVec n, volume ({x₀} : Set (RVec n)) = 0 := by
    intro x₀
    have h_bot : (⊥ : Submodule ℝ (RVec n)) ≠ ⊤ := fun h_top ↦ by
      have h_rank : Module.finrank ℝ (⊥ : Submodule ℝ (RVec n)) = 0 := finrank_bot ℝ _
      rw [h_top, finrank_top, finrank_euclideanSpace_fin] at h_rank; omega
    rw [← show ((fun x : RVec n ↦ x + -x₀) ⁻¹' ({(0 : RVec n)} : Set _)) = {x₀} by
      ext x; simp [eq_comm], measure_preimage_add_right]
    simpa using Measure.addHaar_submodule volume (⊥ : Submodule ℝ (RVec n)) h_bot
  rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod, h_vec p₀.1,
    zero_mul]

/-- Strict positivity of `twoParticleInitialLocalizationBound f` in dimension `n ≥ 1` when
initial total mass `M(0)` is strictly positive. -/
theorem IsMesoscopicSolution.twoParticleInitialLocalizationBound_pos {n : ℕ} (hn : 1 ≤ n)
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    (hM : 0 < totalMass f 0) :
    0 < twoParticleInitialLocalizationBound f := by
  refine lt_of_le_of_ne hsol.twoParticleInitialLocalizationBound_nonneg fun h_eq ↦ ?_
  have h_ae : (fun q : Phase2 n ↦ f q.2.1 q.2.2 0 * f q.1.1 q.1.2 0 *
      (‖q.2.1 - q.1.1‖ ^ 2 + ‖q.2.2 - q.1.2‖ ^ 2 -
        inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2))) =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun q ↦ ?_)
      (hsol.integrable_twoParticleInitialLocalization hloc)).mp h_eq.symm
    obtain ⟨h_lo, _, _⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
    exact mul_nonneg (mul_nonneg (hsol.1 q.2.1 q.2.2 0 le_rfl) (hsol.1 q.1.1 q.1.2 0 le_rfl))
      (by linarith [sq_nonneg ‖q.2.1 - q.1.1‖, sq_nonneg ‖q.2.2 - q.1.2‖])
  have h_diag_null : ∀ᵐ q : Phase2 n ∂volume, q.1 ≠ q.2 := by
    rw [ae_iff, show {q : Phase2 n | ¬q.1 ≠ q.2} = {q : Phase2 n | q.1 = q.2} by
      ext q; simp]
    have h_meas : MeasurableSet {q : Phase2 n | q.1 = q.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply h_meas]
    have h_slice : ∀ p₀ : Phase n, volume (Prod.mk p₀ ⁻¹' {q : Phase2 n | q.1 = q.2}) = 0 := by
      intro p₀
      rw [show Prod.mk p₀ ⁻¹' {q : Phase2 n | q.1 = q.2} = {p₀} by ext p; simp [eq_comm]]
      exact volume_singleton_phase_eq_zero hn p₀
    simp_rw [h_slice]; exact lintegral_zero
  have h_prod_ae : (fun q : Phase2 n ↦ f q.2.1 q.2.2 0 * f q.1.1 q.1.2 0) =ᵐ[volume] 0 := by
    filter_upwards [h_ae, h_diag_null] with q hq hne
    rcases mul_eq_zero.mp hq with h_f | h_q
    · exact h_f
    · exfalso
      obtain ⟨h_lo, _, _⟩ := quadDiff_pointwise_bounds (q.2.1 - q.1.1) (q.2.2 - q.1.2)
      have h_ne2 : q.2.1 - q.1.1 ≠ 0 ∨ q.2.2 - q.1.2 ≠ 0 := by
        by_contra h_all; push Not at h_all
        exact hne (Prod.ext (sub_eq_zero.mp h_all.1).symm (sub_eq_zero.mp h_all.2).symm)
      rcases h_ne2 with hx | hξ
      · have : 0 < ‖q.2.1 - q.1.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        linarith [sq_nonneg ‖q.2.2 - q.1.2‖]
      · have : 0 < ‖q.2.2 - q.1.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
        linarith [sq_nonneg ‖q.2.1 - q.1.1‖]
  have h_mass_sq : totalMass f 0 ^ 2 = 0 := by
    rw [← hsol.twoParticleMass_eq le_rfl, integral_congr_ae h_prod_ae]
    simp only [Pi.zero_apply, integral_zero]
  nlinarith

/-- Uniform time-slice bound
`U_I(t) - twoParticleVirial f t ≤ twoParticleInitialLocalizationBound f` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.interactionUncertainty_sub_twoParticleVirial_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    interactionUncertainty f t - twoParticleVirial f t ≤ twoParticleInitialLocalizationBound f := by
  have h23 := interactionUncertainty_sub_twoParticleVirial_le_two_thirds hsol hloc ht
  linarith [hsol.twoParticleInitialLocalizationBound_nonneg]

/-- Strict time-slice bound
`U_I(t) - twoParticleVirial f t < twoParticleInitialLocalizationBound f` in dimension `n ≥ 1`
when `0 < totalMass f 0`. -/
theorem IsMesoscopicSolution.interactionUncertainty_sub_twoParticleVirial_lt {n : ℕ} (hn : 1 ≤ n)
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    (hM : 0 < totalMass f 0) {t : ℝ} (ht : 0 ≤ t) :
    interactionUncertainty f t - twoParticleVirial f t < twoParticleInitialLocalizationBound f := by
  have h23 := interactionUncertainty_sub_twoParticleVirial_le_two_thirds hsol hloc ht
  linarith [hsol.twoParticleInitialLocalizationBound_pos hn hloc hM]

private lemma interactionRelAngularNorm_bddAbove {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    (hloc : HasSpatialLocalization I f) :
    BddAbove {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = interactionUncertainty f t - twoParticleVirial f t} :=
  ⟨twoParticleInitialLocalizationBound f, by
    rintro r ⟨t, ht, rfl⟩
    exact hsol.interactionUncertainty_sub_twoParticleVirial_le hloc ht⟩

/-- Every time slice `U_I(t) - twoParticleVirial f t` for `t ≥ 0` is bounded above by the
interaction relative angular norm `‖f‖_{IG}`. -/
theorem IsMesoscopicSolution.interactionUncertainty_sub_twoParticleVirial_le_norm {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    interactionUncertainty f t - twoParticleVirial f t ≤ interactionRelAngularNorm f :=
  le_csSup (interactionRelAngularNorm_bddAbove hsol hloc) ⟨t, ht, rfl⟩

/-- Non-negativity of the interaction relative angular norm `0 ≤ ‖f‖_{IG}`. -/
theorem IsMesoscopicSolution.interactionRelAngularNorm_nonneg {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) :
    0 ≤ interactionRelAngularNorm f := by
  linarith [hsol.twoParticleVirial_le_interactionUncertainty hloc le_rfl,
    hsol.interactionUncertainty_sub_twoParticleVirial_le_norm hloc le_rfl]

/-- Theorem 3.1, Part 1 (non-strict bound):
`‖f‖_{IG} ≤ twoParticleInitialLocalizationBound f`. -/
theorem IsMesoscopicSolution.interactionRelAngularNorm_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) :
    interactionRelAngularNorm f ≤ twoParticleInitialLocalizationBound f := by
  refine csSup_le ⟨interactionUncertainty f 0 - twoParticleVirial f 0, 0, le_rfl, rfl⟩ ?_
  rintro r ⟨t, ht, rfl⟩
  exact hsol.interactionUncertainty_sub_twoParticleVirial_le hloc ht

/-- Theorem 3.1, Part 1 (strict bound):
`‖f‖_{IG} < twoParticleInitialLocalizationBound f` in dimension `n ≥ 1` when `0 < totalMass f 0`. -/
theorem IsMesoscopicSolution.interactionRelAngularNorm_lt {n : ℕ} (hn : 1 ≤ n)
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    (hM : 0 < totalMass f 0) :
    interactionRelAngularNorm f < twoParticleInitialLocalizationBound f := by
  have h_le :
      interactionRelAngularNorm f ≤ (2 / 3 : ℝ) * twoParticleInitialLocalizationBound f := by
    refine csSup_le ⟨interactionUncertainty f 0 - twoParticleVirial f 0, 0, le_rfl, rfl⟩ ?_
    rintro r ⟨t, ht, rfl⟩
    exact interactionUncertainty_sub_twoParticleVirial_le_two_thirds hsol hloc ht
  linarith [hsol.twoParticleInitialLocalizationBound_pos hn hloc hM]

/-- Positivity of initial two-particle relative kinetic energy in dimension `n ≥ 1` for a
continuous initial phase-space density with positive total mass. -/
theorem IsMesoscopicSolution.twoParticleRelEnergy_pos_of_continuous {n : ℕ} (hn : 1 ≤ n)
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hM : 0 < totalMass f 0)
    (hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 0)) :
    0 < twoParticleRelEnergy f 0 := by
  have h_nonneg : 0 ≤ twoParticleRelEnergy f 0 := by
    rw [twoParticleRelEnergy_def]
    exact integral_nonneg fun q ↦ mul_nonneg
      (mul_nonneg (hsol.1 q.2.1 q.2.2 0 le_rfl) (hsol.1 q.1.1 q.1.2 0 le_rfl)) (sq_nonneg _)
  refine lt_of_le_of_ne h_nonneg fun h_eq ↦ ?_
  rw [twoParticleRelEnergy_def] at h_eq
  let Φ : Phase2 n → ℝ := fun q ↦ f q.2.1 q.2.2 0 * f q.1.1 q.1.2 0 * ‖q.2.2 - q.1.2‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    ((hcont.comp continuous_snd).mul (hcont.comp continuous_fst)).mul
      (((continuous_snd.comp continuous_snd).sub
        (continuous_snd.comp continuous_fst)).norm.pow 2)
  have hΦ_ae : Φ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (fun q : Phase2 n ↦ mul_nonneg
    (mul_nonneg (hsol.1 q.2.1 q.2.2 0 le_rfl) (hsol.1 q.1.1 q.1.2 0 le_rfl)) (sq_nonneg _))
    (hsol.integrable_twoParticleRelEnergy le_rfl)).mp h_eq.symm
  have : (volume : Measure (Phase n)).IsOpenPosMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (Phase2 n)).IsOpenPosMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hΦ_all : ∀ q : Phase2 n, Φ q = 0 :=
    fun q ↦ congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hΦ_cont continuous_const).mp hΦ_ae) q
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Phase n, 0 < f p₀.1 p₀.2 0 := by
    by_contra h_all; push Not at h_all
    have h_le : totalMass f 0 ≤ 0 := integral_nonpos fun p ↦ h_all p
    linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) p₀ hp₀
  let e : RVec n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let p₁ : Phase n := (p₀.1, p₀.2 + (r / 2) • e)
  have hp₁_ball : p₁ ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm,
      show p₁.2 - p₀.2 = (r / 2) • e by simp [p₁], norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos), he_norm, mul_one]
    exact max_lt hr_pos (half_lt_self hr_pos)
  have hp₁_pos : 0 < f p₁.1 p₁.2 0 := hr_sub hp₁_ball
  have h_zero := hΦ_all (p₀, p₁)
  dsimp [Φ] at h_zero
  have h_vel_zero : ‖p₁.2 - p₀.2‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h_zero with h_f | h_v
    · exfalso; linarith [mul_pos hp₁_pos hp₀]
    · exact h_v
  have h_vel_norm : ‖p₁.2 - p₀.2‖ = r / 2 := by
    rw [show p₁.2 - p₀.2 = (r / 2) • e by simp [p₁], norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos), he_norm, mul_one]
  rw [h_vel_norm] at h_vel_zero
  linarith [sq_pos_of_pos (half_pos hr_pos)]

/-- Theorem 3.1, Part 2: divergence of interaction uncertainty
`U_I(t) → +∞` as `t → +∞` whenever `0 < twoParticleRelEnergy f 0`. -/
theorem IsMesoscopicSolution.tendsto_interactionUncertainty_atTop {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    (hE₂ : 0 < twoParticleRelEnergy f 0) :
    Tendsto (interactionUncertainty f) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop
    (twoParticleVirial f 0) (tendsto_id.atTop_mul_const hE₂))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [id_eq]
  rw [← hsol.twoParticleVirial_eq hloc ht]
  exact hsol.twoParticleVirial_le_interactionUncertainty hloc ht

/-- Theorem 3.1, Part 2 (continuous initial data form):
divergence `U_I(t) → +∞` as `t → +∞` in dimension `n ≥ 1` for a continuous initial density
with `0 < totalMass f 0`. -/
theorem IsMesoscopicSolution.tendsto_interactionUncertainty_atTop_of_continuous {n : ℕ}
    (hn : 1 ≤ n)
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    (hM : 0 < totalMass f 0)
    (hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 0)) :
    Tendsto (interactionUncertainty f) atTop atTop :=
  hsol.tendsto_interactionUncertainty_atTop hloc
    (hsol.twoParticleRelEnergy_pos_of_continuous hn hM hcont)

end Theorem31

end Papers.arxiv_2109_05004
