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

public import Papers.arxiv_2109_05004.BlindCone
public import Papers.arxiv_2109_05004.BoltzmannExample
public import Papers.arxiv_2109_05004.InteractionMorawetz
public import Papers.arxiv_2109_05004.InteractionUncertainty

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Time-Averaged Concentration of Two-Particle Interactions

Formalization of Section 4 of `main.tex` (`arXiv:2109.05004v1`) on
`EuclideanSpace ℝ (Fin n)` together with the end-to-end three-dimensional Boltzmann/Maxwellian
instantiation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2109_05004.twoParticleBundleMass`,
  `Papers.arxiv_2109_05004.twoParticleBundleMass_def`,
  `Papers.arxiv_2109_05004.twoParticleTotalMass`,
  `Papers.arxiv_2109_05004.twoParticleTotalMass_def`,
  `Papers.arxiv_2109_05004.twoParticleBundleMass_univ`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleTotalMass_eq`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_twoParticleTotalMass_cesaro`:
  two-particle phase-space mass integrated over a bundle `S`, full two-particle mass, conservation
  of `M(0)²`, and Cesàro time-average identity (Equation (4.1)).
* `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_nearComplementMass`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_nearComplementMass_cesaro`:
  global time integrability on `(0, ∞)` and Cesàro vanishing of two-particle interactions in the
  near-complement region `M_R(c, v)` via the kinetic interaction Morawetz estimate.
* `Papers.arxiv_2109_05004.IsMesoscopicSolution.farComplementMass_le`:
  uniform-in-time bound `‖f‖_{IG} / (R v (1 - cos c))` on two-particle interactions in the
  far-complement region `N_R(c, v)`.
* `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_puncturedBlindCone_cesaro`:
  time-averaged concentration of two-particle interactions inside the punctured blind cone bundle
  `Γ(c, v)` for all `c, v > 0` (Theorem 4.1).
* `Papers.arxiv_2109_05004.isMesoscopicInteraction_hardSphere_gaussianKineticProfile`,
  `Papers.arxiv_2109_05004.isMesoscopicSolution_gaussianKineticProfile`,
  `Papers.arxiv_2109_05004.hasSpatialLocalization_gaussianKineticProfile`,
  `Papers.arxiv_2109_05004.isMesoscopicSolution_hardSphere_gaussianKineticProfile`,
  `Papers.arxiv_2109_05004.hasSpatialLocalization_hardSphere_gaussianKineticProfile`,
  `Papers.arxiv_2109_05004.gaussianKineticProfile_concentration_and_morawetz_witness`:
  end-to-end three-dimensional hard-sphere Boltzmann and Gaussian/Maxwellian witness instantiating
  positive initial mass, the kinetic interaction Morawetz estimate, the interaction relative
  angular norm bound, interaction uncertainty divergence, and punctured blind cone concentration.

## Source correspondence

* `main.tex` (`arXiv:2109.05004v1`):
  - Section 4, Equation (4.1) (lines 365–369):
    `Papers.arxiv_2109_05004.twoParticleTotalMass`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleTotalMass_eq`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_twoParticleTotalMass_cesaro`.
  - Section 4, Theorem 4.1 (lines 372–413):
    `Papers.arxiv_2109_05004.twoParticleBundleMass`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_nearComplementMass`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_nearComplementMass_cesaro`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.farComplementMass_le`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.tendsto_puncturedBlindCone_cesaro`.
  - Section 1, Definition 1.1 and Equations (1.1)–(1.3), spatial localization:
    `Papers.arxiv_2109_05004.isMesoscopicInteraction_hardSphere_gaussianKineticProfile`,
    `Papers.arxiv_2109_05004.isMesoscopicSolution_gaussianKineticProfile`,
    `Papers.arxiv_2109_05004.hasSpatialLocalization_gaussianKineticProfile`,
    `Papers.arxiv_2109_05004.gaussianKineticProfile_concentration_and_morawetz_witness`.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2109_05004

private abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Phase (n : ℕ) := RVec n × RVec n
private abbrev TwoPhase (n : ℕ) := Phase n × Phase n
private abbrev KOp (n : ℕ) := (RVec n → RVec n → ℝ → ℝ) → RVec n → RVec n → ℝ → ℝ

/-! ### Two-particle bundle mass and Cesàro total mass (Equation (4.1)) -/

section TwoParticleMass

/-- Two-particle phase-space interaction mass `∬_S f(x, ξ, t) f(x₀, ξ₀, t) dq` over a subset `S`
of two-particle phase space, with `q.1 = (x₀, ξ₀)` and `q.2 = (x, ξ)`. -/
@[expose] noncomputable def twoParticleBundleMass {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (S : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (t : ℝ) : ℝ :=
  ∫ q in S, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t

/-- Unfolding identity for `twoParticleBundleMass`. -/
theorem twoParticleBundleMass_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (S : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (t : ℝ) :
    twoParticleBundleMass f S t = ∫ q in S, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t :=
  rfl

/-- Total two-particle phase-space interaction mass
`∬_{ℝ^{4n}} f(x, ξ, t) f(x₀, ξ₀, t) dq` at time `t`. -/
@[expose] noncomputable def twoParticleTotalMass {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t

/-- Unfolding identity for `twoParticleTotalMass`. -/
theorem twoParticleTotalMass_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    twoParticleTotalMass f t =
      ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t :=
  rfl

/-- Integrating `twoParticleBundleMass` over `Set.univ` recovers `twoParticleTotalMass`. -/
theorem twoParticleBundleMass_univ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    twoParticleBundleMass f Set.univ t = twoParticleTotalMass f t := by
  rw [twoParticleBundleMass_def, twoParticleTotalMass_def, setIntegral_univ]

/-- Conservation of total two-particle mass `twoParticleTotalMass f t = totalMass f 0 ^ 2` for
`t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleTotalMass_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleTotalMass f t = totalMass f 0 ^ 2 :=
  hsol.twoParticleMass_eq ht

/-- Non-negativity of `twoParticleBundleMass f S t` for any subset `S` and time `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleBundleMass_nonneg {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f)
    (S : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ twoParticleBundleMass f S t :=
  integral_nonneg fun q ↦ mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)

/-- Monotonicity bound `twoParticleBundleMass f S t ≤ twoParticleTotalMass f t` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleBundleMass_le_total {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f)
    (S : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    twoParticleBundleMass f S t ≤ twoParticleTotalMass f t :=
  setIntegral_le_integral (hsol.integrable_twoParticle_timeSlice ht)
    (Filter.Eventually.of_forall fun q ↦
      mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht))

/-- Three-way decomposition of `twoParticleTotalMass f t` into the punctured blind cone bundle,
near-complement, and far-complement regions for `t ≥ 0`. -/
theorem IsMesoscopicSolution.twoParticleTotalMass_eq_add_near_add_far {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (R c v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleTotalMass f t =
      twoParticleBundleMass f (puncturedBlindConeBundle c v) t +
        twoParticleBundleMass f (nearComplementSet R c v) t +
        twoParticleBundleMass f (farComplementSet R c v) t := by
  have hint := hsol.integrable_twoParticle_timeSlice ht
  rw [← twoParticleBundleMass_univ, ← puncturedBlindConeBundle_union_near_union_far (n := n) R c v]
  simp only [twoParticleBundleMass_def]
  have hdisj₁ : Disjoint (puncturedBlindConeBundle (n := n) c v) (nearComplementSet R c v) :=
    disjoint_puncturedBlindConeBundle_nearComplementSet R c v
  have hdisj₂ :
      Disjoint (puncturedBlindConeBundle (n := n) c v ∪ nearComplementSet R c v)
        (farComplementSet R c v) :=
    Set.disjoint_union_left.mpr
      ⟨disjoint_puncturedBlindConeBundle_farComplementSet R c v,
        disjoint_nearComplementSet_farComplementSet R c v⟩
  rw [setIntegral_union hdisj₂ (measurableSet_farComplementSet R c v)
      (hint.integrableOn.union hint.integrableOn) hint.integrableOn,
    setIntegral_union hdisj₁ (measurableSet_nearComplementSet R c v)
      hint.integrableOn hint.integrableOn]

/-- Equation (4.1): time-averaged total two-particle mass converges to `M(0)²` as `T → +∞`. -/
theorem IsMesoscopicSolution.tendsto_twoParticleTotalMass_cesaro {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleTotalMass f t)
      atTop (nhds (totalMass f 0 ^ 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h_congr :
      (∫ t in (0 : ℝ)..T, twoParticleTotalMass f t) = ∫ _ in (0 : ℝ)..T, totalMass f 0 ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    exact hsol.twoParticleTotalMass_eq ht.1
  rw [h_congr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hT.ne']

end TwoParticleMass

/-! ### Measurability helpers for time-dependent two-particle bundle masses -/

section MeasurabilityHelpers

private def charShiftHomeo {n : ℕ} (t : ℝ) : Phase n ≃ₜ Phase n where
  toFun p := (p.1 + t • p.2, p.2)
  invFun p := (p.1 + (-t) • p.2, p.2)
  left_inv p := by ext <;> simp [add_assoc]
  right_inv p := by ext <;> simp [add_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_charShift {n : ℕ} (t : ℝ) :
    MeasurePreserving (charShiftHomeo t : Phase n → Phase n) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
    (ν := (volume : Measure (RVec n)))).comp
    (((MeasurePreserving.id volume).skew_product (g := fun ξ x ↦ x + t • ξ) (by fun_prop)
      (Filter.Eventually.of_forall fun ξ ↦
        (measurePreserving_add_right volume (t • ξ)).map_eq)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
        (ν := (volume : Measure (RVec n)))))

private lemma measurePreserving_fiberProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (φ : β → α → α) (h_meas : Measurable fun p : α × β ↦ (φ p.2 p.1, p.2))
    (h_mp : ∀ t, MeasurePreserving (φ t) μ μ) :
    MeasurePreserving (fun p : α × β ↦ (φ p.2 p.1, p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨h_meas, (Measure.prod_eq (μ := μ) (ν := ν) fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply h_meas (hA.prod hB), Measure.prod_apply_symm (h_meas (hA.prod hB))]
  simp_rw [show ∀ t : β,
      μ ((fun x : α ↦ (x, t)) ⁻¹' ((fun p : α × β ↦ (φ p.2 p.1, p.2)) ⁻¹' (A ×ˢ B))) =
        B.indicator 1 t * μ A from fun t ↦ by
      by_cases htB : t ∈ B
      · rw [show ((fun x : α ↦ (x, t)) ⁻¹' ((fun p : α × β ↦ (φ p.2 p.1, p.2)) ⁻¹' (A ×ˢ B))) =
            φ t ⁻¹' A by ext x; simp [htB],
          (h_mp t).measure_preimage hA.nullMeasurableSet, Set.indicator_of_mem htB, Pi.one_apply,
          one_mul]
      · rw [show ((fun x : α ↦ (x, t)) ⁻¹' ((fun p : α × β ↦ (φ p.2 p.1, p.2)) ⁻¹' (A ×ˢ B))) = ∅ by
            ext x; simp [htB],
          measure_empty, Set.indicator_of_notMem htB, zero_mul]]
  rw [show (fun t : β ↦ B.indicator (1 : β → ENNReal) t * μ A) =
      B.indicator (fun _ ↦ μ A) from funext fun t ↦ by by_cases ht : t ∈ B <;> simp [ht],
    lintegral_indicator hB, setLIntegral_const, mul_comm]

private lemma intervalIntegrable_of_bound_const {g : ℝ → ℝ} {T : ℝ} (C : ℝ) (hT : 0 ≤ T)
    (hm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 T)))
    (hb : ∀ s ∈ Set.Ioc 0 T, ‖g s‖ ≤ C) : IntervalIntegrable g volume 0 T := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ C) intervalIntegrable_const
    (by rwa [Set.uIoc_of_le hT]) ?_
  change ∀ᵐ s ∂volume.restrict (Set.uIoc 0 T), ‖g s‖ ≤ C
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
  exact Filter.Eventually.of_forall hb

private lemma aestronglyMeasurable_charShift_prod {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun q : Phase n × ℝ ↦ f (q.1.1 + q.2 • q.1.2) q.1.2 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 T hT
  have h_ind_meas : Measurable (fun r : (Phase n × ℝ) × ℝ ↦
      (Set.Ioc (0 : ℝ) r.1.2).indicator (fun s ↦ I f (r.1.1.1 + s • r.1.1.2) r.1.1.2 s) r.2) :=
    (hsol.2.2.2.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
  refine (hsol.2.2.2.2.2.1.aestronglyMeasurable.comp_fst.add
    (h_ind_meas.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable).congr
    ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono fun q hq ↦ ?_)
  dsimp only [Pi.add_apply]
  have hint : IntervalIntegrable (fun s ↦ I f (q.1.1 + s • q.1.2) q.1.2 s) volume 0 q.2 :=
    intervalIntegrable_of_bound_const (G₁ q.1) hq.1.le
      (hsol.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      fun s hs ↦ by rw [Real.norm_eq_abs]; exact hG₁_bound q.1 s ⟨hs.1.le, hs.2.trans hq.2⟩
  rw [hsol.2.2.1.integral_eq q.1.1 q.1.2 hq.1.le hint,
    intervalIntegral.integral_of_le hq.1.le, integral_indicator measurableSet_Ioc]

private lemma aestronglyMeasurable_eval_prod {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun q : Phase n × ℝ ↦ f q.1.1 q.1.2 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  have h_mp := measurePreserving_fiberProd (ν := volume.restrict (Set.Ioc (0 : ℝ) T))
    (fun (t : ℝ) (p : Phase n) ↦ (p.1 + (-t) • p.2, p.2)) (by fun_prop)
    (fun t ↦ measurePreserving_charShift (-t))
  exact ((aestronglyMeasurable_charShift_prod hsol hT).comp_measurePreserving h_mp).congr
    (Filter.Eventually.of_forall fun q ↦ by simp [neg_smul])

private lemma aestronglyMeasurable_lift_twoPhase {n : ℕ} {g : Phase n × ℝ → ℝ} {T : ℝ}
    {proj : TwoPhase n → Phase n} (hproj : QuasiMeasurePreserving proj volume volume)
    (hg : AEStronglyMeasurable g (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T)))) :
    AEStronglyMeasurable (fun r : TwoPhase n × ℝ ↦ g (proj r.1, r.2))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  exact hg.comp_quasiMeasurePreserving (hproj.prodMap (QuasiMeasurePreserving.id _))

private lemma aestronglyMeasurable_twoParticleBundleMass_Ioc {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    {S : Set (TwoPhase n)} (hS : MeasurableSet S) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun t ↦ twoParticleBundleMass f S t)
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
  have h_prod_eval : AEStronglyMeasurable
      (fun r : TwoPhase n × ℝ ↦ f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) :=
    (aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_snd
      (aestronglyMeasurable_eval_prod hsol hT)).mul
      (aestronglyMeasurable_lift_twoPhase Measure.quasiMeasurePreserving_fst
        (aestronglyMeasurable_eval_prod hsol hT))
  have h_joint : AEStronglyMeasurable
      (fun r : TwoPhase n × ℝ ↦
        S.indicator (1 : TwoPhase n → ℝ) r.1 * (f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) :=
    (((measurable_const : Measurable (1 : TwoPhase n → ℝ)).indicator
      hS).comp measurable_fst).aestronglyMeasurable.mul h_prod_eval
  refine (AEStronglyMeasurable.integral_prod_right'
    (h_joint.comp_measurePreserving Measure.measurePreserving_swap)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [twoParticleBundleMass_def, ← integral_indicator hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  by_cases hq : q ∈ S
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]

private lemma intervalIntegrable_twoParticleBundleMass {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    {S : Set (TwoPhase n)} (hS : MeasurableSet S) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ twoParticleBundleMass f S t) volume 0 T := by
  refine intervalIntegrable_of_bound_const (totalMass f 0 ^ 2) hT
    (aestronglyMeasurable_twoParticleBundleMass_Ioc hsol hS hT) fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hsol.twoParticleBundleMass_nonneg S ht.1.le),
    ← hsol.twoParticleTotalMass_eq ht.1.le]
  exact hsol.twoParticleBundleMass_le_total S ht.1.le

end MeasurabilityHelpers

/-! ### Near-complement integrability and far-complement uniform bound -/

section ComplementEstimates

/-- Global time integrability on `(0, ∞)` of two-particle interactions in the near-complement set
`M_R(c, v)` for `R, v > 0`. -/
theorem IsMesoscopicSolution.integrableOn_nearComplementMass {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R c v : ℝ} (hR : 0 < R) (hv : 0 < v) :
    IntegrableOn (fun t ↦ twoParticleBundleMass f (nearComplementSet R c v) t)
      (Set.Ioi (0 : ℝ)) volume := by
  have hR' : 0 < R + 1 := by linarith
  have hv_sq : 0 < v ^ 2 := sq_pos_of_pos hv
  have h_mor : IntegrableOn
      (fun t ↦ ((R + 1) / v ^ 2) * ((R + 1)⁻¹ * interactionMorawetzBallIntegral f (R + 1) t))
      (Set.Ioi (0 : ℝ)) volume :=
    (hsol.integrableOn_interactionMorawetz hR').const_mul ((R + 1) / v ^ 2)
  have h_meas : AEStronglyMeasurable
      (fun t ↦ twoParticleBundleMass f (nearComplementSet R c v) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h_union : Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Ioc (0 : ℝ) ((m : ℝ) + 1) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, by linarith [Nat.lt_floor_add_one t]⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [h_union, aestronglyMeasurable_iUnion_iff]
    intro m
    exact aestronglyMeasurable_twoParticleBundleMass_Ioc hsol
      (measurableSet_nearComplementSet R c v) (by positivity)
  refine h_mor.mono' h_meas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg (hsol.twoParticleBundleMass_nonneg _ ht0)]
  let M_set : Set (TwoPhase n) := nearComplementSet R c v
  let B_set : Set (TwoPhase n) := {q : TwoPhase n | q.2.1 ∈ Metric.ball q.1.1 (R + 1)}
  have h_sub : M_set ⊆ B_set := by
    intro q hq
    change q.2.1 ∈ Metric.ball q.1.1 (R + 1)
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hq.2 (by linarith)
  have h_step1 : v ^ 2 * twoParticleBundleMass f M_set t ≤
      ∫ q in M_set, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 := by
    rw [twoParticleBundleMass_def, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hsol.integrable_twoParticle_timeSlice ht0).integrableOn.const_mul (v ^ 2))
      (hsol.integrable_twoParticleRelEnergy ht0).integrableOn
      (measurableSet_nearComplementSet R c v) fun q hq ↦ ?_
    have hv_le := norm_vel_sub_ge_of_mem_nearComplementSet hq
    have hv_sq_le : v ^ 2 ≤ ‖q.2.2 - q.1.2‖ ^ 2 :=
      pow_le_pow_left₀ hv.le hv_le 2
    have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht0) (hsol.1 q.1.1 q.1.2 t ht0)
    calc
      v ^ 2 * (f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) =
          (f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) * v ^ 2 := by ring
      _ ≤ f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hv_sq_le hf_nn
  have h_step2 :
      (∫ q in M_set, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) ≤
        interactionMorawetzBallIntegral f (R + 1) t := by
    rw [interactionMorawetzBallIntegral_def]
    refine setIntegral_mono_set (hsol.integrable_twoParticleRelEnergy ht0).integrableOn
      (Filter.Eventually.of_forall fun q ↦
        mul_nonneg (mul_nonneg (hsol.1 q.2.1 q.2.2 t ht0) (hsol.1 q.1.1 q.1.2 t ht0))
          (sq_nonneg _))
      (Filter.Eventually.of_forall h_sub)
  have h_div : twoParticleBundleMass f M_set t ≤
      interactionMorawetzBallIntegral f (R + 1) t / v ^ 2 :=
    (le_div_iff₀ hv_sq).mpr (by linarith)
  refine h_div.trans_eq ?_
  field_simp [hR'.ne', hv.ne']

/-- Cesàro time-average vanishing of two-particle interactions in `nearComplementSet R c v` as
`T → +∞`. -/
theorem IsMesoscopicSolution.tendsto_nearComplementMass_cesaro {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R c v : ℝ} (hR : 0 < R) (hv : 0 < v) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleBundleMass f (nearComplementSet R c v) t)
      atTop (nhds 0) := by
  let g : ℝ → ℝ := fun t ↦ twoParticleBundleMass f (nearComplementSet R c v) t
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume :=
    hsol.integrableOn_nearComplementMass hR hv
  let C : ℝ := ∫ t in Set.Ioi (0 : ℝ), g t
  have h_upper : Tendsto (fun T : ℝ ↦ T⁻¹ * C) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_nonneg (inv_nonneg.mpr hT.le) ?_
    exact intervalIntegral.integral_nonneg hT.le fun t ht ↦
      hsol.twoParticleBundleMass_nonneg _ ht.1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    rw [intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_set hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        hsol.twoParticleBundleMass_nonneg _ ht.le)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)

/-- Uniform-in-time upper bound `‖f‖_{IG} / (R v (1 - cos c))` on two-particle interactions in the
far-complement region `N_R(c, v)` for `R, v > 0`, `0 < c ≤ π / 2`, and `t ≥ 0`. -/
theorem IsMesoscopicSolution.farComplementMass_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    {R c v t : ℝ} (hR : 0 < R) (hc₀ : 0 < c) (hc₁ : c ≤ Real.pi / 2)
    (hv : 0 < v) (ht : 0 ≤ t) :
    twoParticleBundleMass f (farComplementSet R c v) t ≤
      interactionRelAngularNorm f / (R * v * (1 - Real.cos c)) := by
  have hcos : 0 < 1 - Real.cos c := one_sub_cos_pos hc₀ hc₁
  have hκ : 0 < R * v * (1 - Real.cos c) := mul_pos (mul_pos hR hv) hcos
  rw [le_div_iff₀ hκ, mul_comm]
  let W : TwoPhase n → ℝ := fun q ↦
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
      (‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖ - inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2))
  have hW_split : W = fun q : TwoPhase n ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * (‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖) -
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) :=
    funext fun q ↦ by dsimp only [W]; ring
  have hW_int : Integrable W volume := by
    rw [hW_split]
    exact (hsol.integrable_interactionUncertainty hloc ht).sub
      (hsol.integrable_twoParticleVirial hloc ht)
  have hW_nn : ∀ q : TwoPhase n, 0 ≤ W q := fun q ↦ by
    have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
    have h_cs : inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2) ≤
        ‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖ := real_inner_le_norm _ _
    exact mul_nonneg hf_nn (sub_nonneg.mpr h_cs)
  have h_set_le : (R * v * (1 - Real.cos c)) *
      twoParticleBundleMass f (farComplementSet R c v) t ≤
      ∫ q in farComplementSet R c v, W q := by
    rw [twoParticleBundleMass_def, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hsol.integrable_twoParticle_timeSlice ht).integrableOn.const_mul (R * v * (1 - Real.cos c)))
      hW_int.integrableOn (measurableSet_farComplementSet R c v) fun q hq ↦ ?_
    have h_ang := farComplementSet_angular_lower_bound hc₀ hc₁ hv hR hq
    have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
    calc
      (R * v * (1 - Real.cos c)) * (f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) =
          (f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) * (R * v * (1 - Real.cos c)) := by ring
      _ ≤ f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
            (‖q.2.1 - q.1.1‖ * ‖q.2.2 - q.1.2‖ - inner ℝ (q.2.1 - q.1.1) (q.2.2 - q.1.2)) :=
          mul_le_mul_of_nonneg_left h_ang hf_nn
  have h_tot_le : (∫ q in farComplementSet R c v, W q) ≤
      interactionUncertainty f t - twoParticleVirial f t := by
    refine (setIntegral_le_integral hW_int (Filter.Eventually.of_forall hW_nn)).trans_eq ?_
    rw [hW_split, integral_sub (hsol.integrable_interactionUncertainty hloc ht)
      (hsol.integrable_twoParticleVirial hloc ht),
      ← interactionUncertainty_def, ← twoParticleVirial_def]
  exact h_set_le.trans
    (h_tot_le.trans (hsol.interactionUncertainty_sub_twoParticleVirial_le_norm hloc ht))

end ComplementEstimates

/-! ### Theorem 4.1: Concentration of two-particle interactions -/

section ConcentrationTheorem

/-- Theorem 4.1 (Concentration of 2-particle interactions):
for any mesoscopic kinetic solution `f` with finite initial mass, energy, and spatial
localization, and any `c > 0` and `v > 0`, the time-averaged two-particle interaction mass in the
punctured blind cone bundle `Γ(c, v)` converges to `M(0)²` as `T → +∞`. -/
theorem IsMesoscopicSolution.tendsto_puncturedBlindCone_cesaro {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    Tendsto
      (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleBundleMass f (puncturedBlindConeBundle c v) t)
      atTop (nhds (totalMass f 0 ^ 2)) := by
  rcases le_or_gt c (Real.pi / 2) with hc_le | hc_gt
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let N : ℝ := interactionRelAngularNorm f
    have hN : 0 ≤ N := hsol.interactionRelAngularNorm_nonneg hloc
    have hcos : 0 < 1 - Real.cos c := one_sub_cos_pos hc hc_le
    let R : ℝ := max 1 ((2 * N + 1) / (ε * v * (1 - Real.cos c)))
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h_far_eps : N / (R * v * (1 - Real.cos c)) < ε / 2 := by
      have hR_ge : (2 * N + 1) / (ε * v * (1 - Real.cos c)) ≤ R := le_max_right _ _
      have h_denom_pos : 0 < R * v * (1 - Real.cos c) := mul_pos (mul_pos hR hv) hcos
      have h_scale : (2 * N + 1) / ε ≤ R * v * (1 - Real.cos c) := by
        have h1 := mul_le_mul_of_nonneg_right hR_ge (mul_pos hv hcos).le
        refine le_trans ?_ (h1.trans_eq (by ring))
        have h_eq : ((2 * N + 1) / (ε * v * (1 - Real.cos c))) * (v * (1 - Real.cos c)) =
            (2 * N + 1) / ε := by
          field_simp [hε.ne', hv.ne', hcos.ne']
        exact h_eq.ge
      rw [div_lt_div_iff₀ h_denom_pos zero_lt_two]
      have h2 := mul_le_mul_of_nonneg_left h_scale hε.le
      have h3 : ε * ((2 * N + 1) / ε) = 2 * N + 1 := mul_div_cancel₀ _ hε.ne'
      nlinarith
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp
      (hsol.tendsto_nearComplementMass_cesaro (R := R) (c := c) hR hv) (ε / 2) (half_pos hε)
    refine ⟨max 1 T₁, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 T₁).trans hT)
    have hT_T₁ : T₁ ≤ T := (le_max_right 1 T₁).trans hT
    let A : ℝ :=
      T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleBundleMass f (puncturedBlindConeBundle c v) t
    let B_near : ℝ :=
      T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleBundleMass f (nearComplementSet R c v) t
    let B_far : ℝ :=
      T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleBundleMass f (farComplementSet R c v) t
    have h_int_cone :=
      intervalIntegrable_twoParticleBundleMass hsol (measurableSet_puncturedBlindConeBundle c v)
        hT_pos.le
    have h_int_near :=
      intervalIntegrable_twoParticleBundleMass hsol (measurableSet_nearComplementSet R c v)
        hT_pos.le
    have h_int_far :=
      intervalIntegrable_twoParticleBundleMass hsol (measurableSet_farComplementSet R c v)
        hT_pos.le
    have h_part : totalMass f 0 ^ 2 = A + B_near + B_far := by
      have h_const_int :
          (∫ _ in (0 : ℝ)..T, totalMass f 0 ^ 2) =
            (∫ t in (0 : ℝ)..T, twoParticleBundleMass f (puncturedBlindConeBundle c v) t) +
              (∫ t in (0 : ℝ)..T, twoParticleBundleMass f (nearComplementSet R c v) t) +
              (∫ t in (0 : ℝ)..T, twoParticleBundleMass f (farComplementSet R c v) t) := by
        rw [← intervalIntegral.integral_add h_int_cone h_int_near,
          ← intervalIntegral.integral_add (h_int_cone.add h_int_near) h_int_far]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT_pos.le] at ht
        rw [← hsol.twoParticleTotalMass_eq ht.1,
          hsol.twoParticleTotalMass_eq_add_near_add_far R c v ht.1]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_const_int
      have h_mul := congrArg (fun x : ℝ ↦ T⁻¹ * x) h_const_int
      rw [inv_mul_cancel_left₀ hT_pos.ne'] at h_mul
      dsimp only [A, B_near, B_far]
      linarith
    have h_near_nonneg : 0 ≤ B_near :=
      mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (intervalIntegral.integral_nonneg hT_pos.le fun t ht ↦
          hsol.twoParticleBundleMass_nonneg _ ht.1)
    have h_near_lt : B_near < ε / 2 := by
      have h_dist := hT₁ T hT_T₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h_near_nonneg] at h_dist
      exact h_dist
    have h_far_nonneg : 0 ≤ B_far :=
      mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (intervalIntegral.integral_nonneg hT_pos.le fun t ht ↦
          hsol.twoParticleBundleMass_nonneg _ ht.1)
    have h_far_le : B_far ≤ N / (R * v * (1 - Real.cos c)) := by
      have h_int_le :
          (∫ t in (0 : ℝ)..T, twoParticleBundleMass f (farComplementSet R c v) t) ≤
            ∫ _ in (0 : ℝ)..T, N / (R * v * (1 - Real.cos c)) := by
        refine intervalIntegral.integral_mono_on hT_pos.le h_int_far intervalIntegrable_const
          fun t ht ↦ ?_
        exact hsol.farComplementMass_le hloc hR hc hc_le hv ht.1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int_le
      calc
        B_far = T⁻¹ * ∫ t in (0 : ℝ)..T, twoParticleBundleMass f (farComplementSet R c v) t := rfl
        _ ≤ T⁻¹ * (T * (N / (R * v * (1 - Real.cos c)))) :=
            mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hT_pos.le)
        _ = N / (R * v * (1 - Real.cos c)) := inv_mul_cancel_left₀ hT_pos.ne' _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have h_bundle_univ : puncturedBlindConeBundle (n := n) c v = Set.univ := by
      ext q
      simp [blindCone_eq_univ_of_pi_div_two_lt _ _ _ hc_gt]
    simpa [h_bundle_univ, twoParticleBundleMass_univ] using hsol.tendsto_twoParticleTotalMass_cesaro

end ConcentrationTheorem

/-! ### End-to-end 3D Boltzmann and Maxwellian joint instantiation -/

section BoltzmannMaxwellianWitness

/-- The elastic hard-sphere Boltzmann collision operator is a mesoscopic interaction on the
three-dimensional Gaussian/Maxwellian kinetic profile `gaussianKineticProfile` (Definition 1.1). -/
theorem isMesoscopicInteraction_hardSphere_gaussianKineticProfile :
    IsMesoscopicInteraction hardSphereCollisionOp gaussianKineticProfile := by
  intro x t _
  have h_mass_zero :
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        hardSphereCollisionOp gaussianKineticProfile x ξ t) = 0 :=
    funext fun ξ ↦ hardSphereCollisionOp_gaussianKineticProfile_eq_zero x ξ t
  have h_en_zero :
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        hardSphereCollisionOp gaussianKineticProfile x ξ t * ‖ξ‖ ^ 2) = 0 :=
    funext fun ξ ↦ by
      dsimp only [Pi.zero_apply]
      rw [hardSphereCollisionOp_gaussianKineticProfile_eq_zero, zero_mul]
  refine ⟨by rw [h_mass_zero]; exact integrable_zero _ _ _,
    integral_hardSphereCollisionOp_gaussianKineticProfile_eq_zero x t,
    by rw [h_en_zero]; exact integrable_zero _ _ _,
    integral_hardSphereCollisionOp_gaussianKineticProfile_mul_norm_sq_eq_zero x t,
    fun i ↦ ?_⟩
  have h_mom_zero :
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        hardSphereCollisionOp gaussianKineticProfile x ξ t * ξ i) = 0 :=
    funext fun ξ ↦ by
      dsimp only [Pi.zero_apply]
      rw [hardSphereCollisionOp_gaussianKineticProfile_eq_zero, zero_mul]
  exact ⟨by rw [h_mom_zero]; exact integrable_zero _ _ _,
    integral_hardSphereCollisionOp_gaussianKineticProfile_mul_coord_eq_zero x t i⟩

/-- The three-dimensional travelling Gaussian/Maxwellian profile `gaussianKineticProfile` is a
global mesoscopic solution for the collisionless transport interaction `I = 0`. -/
theorem isMesoscopicSolution_gaussianKineticProfile :
    IsMesoscopicSolution (fun _ _ _ _ ↦ 0) gaussianKineticProfile := by
  have h_zero_int : Integrable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) volume :=
    integrable_zero _ _ _
  have h_zero_phase :
      Integrable (fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) volume :=
    integrable_zero _ _ _
  refine ⟨fun x ξ t _ ↦ gaussianKineticProfile_nonneg x ξ t,
    fun _ _ _ ↦ ⟨h_zero_int, by simp, by simpa only [zero_mul] using h_zero_int, by simp,
      fun _ ↦ ⟨by simpa only [zero_mul] using h_zero_int, by simp⟩⟩,
    fun x ξ t _ ↦ hasDerivAt_gaussianKineticProfile_characteristic x ξ t,
    measurable_const,
    fun _ _ ↦ ⟨fun _ ↦ 0, h_zero_phase, by simpa only [zero_mul] using h_zero_phase,
      fun _ _ _ ↦ by simp⟩,
    integrable_gaussianKineticProfile_zero,
    integrable_gaussianKineticProfile_zero_mul_norm_sq⟩

/-- Spatial localization holds for `gaussianKineticProfile` with `I = 0`. -/
theorem hasSpatialLocalization_gaussianKineticProfile :
    HasSpatialLocalization (fun _ _ _ _ ↦ 0) gaussianKineticProfile := by
  have h_zero_phase :
      Integrable (fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) volume :=
    integrable_zero _ _ _
  exact ⟨integrable_gaussianKineticProfile_zero_mul_fst_norm_sq,
    fun _ _ ↦ ⟨fun _ ↦ 0, h_zero_phase, by simpa only [zero_mul] using h_zero_phase,
      fun _ _ _ ↦ by simp⟩⟩

/-- The three-dimensional travelling Gaussian/Maxwellian profile `gaussianKineticProfile` is a
global mesoscopic solution of the full hard-sphere Boltzmann equation
(`I = hardSphereCollisionOp`). -/
theorem isMesoscopicSolution_hardSphere_gaussianKineticProfile :
    IsMesoscopicSolution hardSphereCollisionOp gaussianKineticProfile := by
  have h_zero_phase :
      Integrable (fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) volume :=
    integrable_zero _ _ _
  have h_ode : IsCharacteristicODE hardSphereCollisionOp gaussianKineticProfile := by
    intro x ξ t _
    rw [hardSphereCollisionOp_gaussianKineticProfile_eq_zero]
    exact hasDerivAt_gaussianKineticProfile_characteristic x ξ t
  have h_meas : Measurable
      (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
        hardSphereCollisionOp gaussianKineticProfile (q.1.1 + q.2 • q.1.2) q.1.2 q.2) := by
    have h_eq :
        (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
          hardSphereCollisionOp gaussianKineticProfile (q.1.1 + q.2 • q.1.2) q.1.2 q.2) = 0 :=
      funext fun q ↦ hardSphereCollisionOp_gaussianKineticProfile_eq_zero _ _ _
    rw [h_eq]
    exact measurable_const
  refine ⟨fun x ξ t _ ↦ gaussianKineticProfile_nonneg x ξ t,
    isMesoscopicInteraction_hardSphere_gaussianKineticProfile,
    h_ode,
    h_meas,
    fun _ _ ↦ ⟨fun _ ↦ 0, h_zero_phase, by simpa only [zero_mul] using h_zero_phase,
      fun p s _ ↦ by
        rw [hardSphereCollisionOp_gaussianKineticProfile_eq_zero, abs_zero]⟩,
    integrable_gaussianKineticProfile_zero,
    integrable_gaussianKineticProfile_zero_mul_norm_sq⟩

/-- Spatial localization holds for `gaussianKineticProfile` under the hard-sphere Boltzmann
collision operator `hardSphereCollisionOp`. -/
theorem hasSpatialLocalization_hardSphere_gaussianKineticProfile :
    HasSpatialLocalization hardSphereCollisionOp gaussianKineticProfile := by
  have h_zero_phase :
      Integrable (fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) volume :=
    integrable_zero _ _ _
  exact ⟨integrable_gaussianKineticProfile_zero_mul_fst_norm_sq,
    fun _ _ ↦ ⟨fun _ ↦ 0, h_zero_phase, by simpa only [zero_mul] using h_zero_phase,
      fun p s _ ↦ by
        rw [hardSphereCollisionOp_gaussianKineticProfile_eq_zero, abs_zero]⟩⟩

/-- Joint non-vacuity and end-to-end instantiation of all main theorems of `arXiv:2109.05004v1`
(strictly positive initial mass, kinetic interaction Morawetz estimate Theorem 2.1, interaction
relative angular norm bound and interaction uncertainty divergence Theorem 3.1, and time-averaged
concentration in punctured blind cones Theorem 4.1) on the three-dimensional travelling
Gaussian/Maxwellian witness `gaussianKineticProfile`. -/
theorem gaussianKineticProfile_concentration_and_morawetz_witness :
    0 < totalMass gaussianKineticProfile 0 ∧
    (∀ {R : ℝ}, 0 < R →
      R⁻¹ * ∫ t in Set.Ioi (0 : ℝ), interactionMorawetzBallIntegral gaussianKineticProfile R t <
        interactionMorawetzConstant (totalMass gaussianKineticProfile 0)
          (totalEnergy gaussianKineticProfile 0)) ∧
    interactionRelAngularNorm gaussianKineticProfile <
      twoParticleInitialLocalizationBound gaussianKineticProfile ∧
    Tendsto (interactionUncertainty gaussianKineticProfile) atTop atTop ∧
    (∀ {c v : ℝ}, 0 < c → 0 < v →
      Tendsto
        (fun T : ℝ ↦
          T⁻¹ * ∫ t in (0 : ℝ)..T,
            twoParticleBundleMass gaussianKineticProfile (puncturedBlindConeBundle c v) t)
        atTop (nhds (totalMass gaussianKineticProfile 0 ^ 2))) := by
  have hsol := isMesoscopicSolution_hardSphere_gaussianKineticProfile
  have hloc := hasSpatialLocalization_hardSphere_gaussianKineticProfile
  have hM : 0 < totalMass gaussianKineticProfile 0 := integral_gaussianKineticProfile_zero_pos
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        gaussianKineticProfile p.1 p.2 0) := by
    simp_rw [gaussianKineticProfile_apply]
    fun_prop
  refine ⟨hM,
    fun hR ↦ hsol.interaction_morawetz_estimate hR,
    hsol.interactionRelAngularNorm_lt (by decide : 1 ≤ 3) hloc hM,
    hsol.tendsto_interactionUncertainty_atTop_of_continuous (by decide : 1 ≤ 3) hloc hM hcont,
    fun hc hv ↦ hsol.tendsto_puncturedBlindCone_cesaro hloc hc hv⟩

end BoltzmannMaxwellianWitness

end Papers.arxiv_2109_05004
