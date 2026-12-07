module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2112_08985.ChannelDistributions
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Density

/-!
# Stochastic Geometry of Annular HPPP Deployment and Canonical RIS Network Space

First-principles stochastic-geometry derivation of the annular distance and path-loss densities
(Eq. (6)–(7)) and the canonical joint RIS network probability space for Kong, Kisseleff,
Chatzinotas, Ottersten, and Erol-Kantarci, *Effective Rate of RIS-aided Networks with Location
and Phase Estimation Uncertainty* (`arXiv:2112.08985v2`):

1. **Planar annulus volume and HPPP conditioning**: `planarAnnulus R₁ R₂` in `EuclideanSpace ℝ
   (Fin 2)` has Lebesgue area `ringCoverageArea R₁ R₂ = π (R₂² - R₁²)` for `0 ≤ R₁ ≤ R₂`;
   conditioning a homogeneous Poisson point process `N` of intensity `λ • volume` on a single
   point in `planarAnnulus R₁ R₂` induces `ringSpatialMeasure R₁ R₂`.
2. **Distance and path-loss laws (Eq. (6)–(7))**: under `ringSpatialMeasure R₁ R₂`,
   `d_{RD} = ‖loc‖` has density `ringDistancePDF R₁ R₂` and `Y = d_{RD}^δ` has density
   `pathLossPDF R₁ R₂ δ` for `0 ≤ R₁ < R₂` and `0 < δ`.
3. **Canonical RIS network probability space**: `risNetworkSpace L` and `risNetworkMeasure L R₁ R₂`
   witnessing joint existence and independence of all fading and location random variables.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology Real ENNReal NNReal

namespace Papers.arxiv_2112_08985

/-! ### 1. Planar Annulus Volume and HPPP Conditioning -/

/-- Planar deployment annulus `A(R₁, R₂) = {p ∈ ℝ² : R₁ ≤ ‖p‖ ≤ R₂}` centered at the RIS. -/
def planarAnnulus (R₁ R₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | R₁ ≤ ‖p‖ ∧ ‖p‖ ≤ R₂}

theorem planarAnnulus_def (R₁ R₂ : ℝ) :
    planarAnnulus R₁ R₂ = {p | R₁ ≤ ‖p‖ ∧ ‖p‖ ≤ R₂} := by rfl

@[measurability]
theorem measurableSet_planarAnnulus (R₁ R₂ : ℝ) : MeasurableSet (planarAnnulus R₁ R₂) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- Exact planar Lebesgue area of `planarAnnulus R₁ R₂` for `0 ≤ R₁ ≤ R₂`:
`volume (planarAnnulus R₁ R₂) = ENNReal.ofReal (ringCoverageArea R₁ R₂)`. -/
theorem volume_planarAnnulus {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    volume (planarAnnulus R₁ R₂) = ENNReal.ofReal (ringCoverageArea R₁ R₂) := by
  have hind : ∀ p : EuclideanSpace ℝ (Fin 2),
      (planarAnnulus R₁ R₂).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) p =
        ((Icc R₁ R₂).indicator fun _ : ℝ ↦ (1 : ℝ≥0∞)) ‖p‖ := fun p ↦ by
    by_cases hp : p ∈ planarAnnulus R₁ R₂
    · have hp' : ‖p‖ ∈ Icc R₁ R₂ := hp
      simp [hp, hp']
    · have hp' : ‖p‖ ∉ Icc R₁ R₂ := hp
      simp [hp, hp']
  rw [← lintegral_indicator_one (measurableSet_planarAnnulus R₁ R₂)]
  simp_rw [hind]
  rw [lintegral_comp_norm_euclideanTwo (g := (Icc R₁ R₂).indicator fun _ : ℝ ↦ (1 : ℝ≥0∞))
    (Measurable.indicator measurable_const measurableSet_Icc)]
  have hint_eq :
      (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * (Icc R₁ R₂).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r) =
        ENNReal.ofReal ((R₂ ^ 2 - R₁ ^ 2) / 2) := by
    have hae :
        (fun r : ℝ ↦
            ENNReal.ofReal r * (Icc R₁ R₂).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r) =ᵐ[
          volume.restrict (Ioi 0)]
          (Ioc R₁ R₂).indicator (fun r ↦ ENNReal.ofReal r) := by
      have hne : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ≠ R₁ :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hne, self_mem_ae_restrict measurableSet_Ioi] with r hr_ne _
      by_cases hr : r ∈ Ioc R₁ R₂
      · have hm : r ∈ Icc R₁ R₂ := ⟨hr.1.le, hr.2⟩
        simp [hr, hm]
      · have hr' : r ∉ Icc R₁ R₂ := fun hcc ↦ hr ⟨lt_of_le_of_ne hcc.1 hr_ne.symm, hcc.2⟩
        simp [hr, hr']
    have hsub : Ioc R₁ R₂ ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hR₁.trans_lt hr.1
    rw [lintegral_congr_ae hae, setLIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]
    have hint : IntegrableOn (fun r : ℝ ↦ r) (Ioc R₁ R₂) :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun r hr ↦
          hR₁.trans hr.1.le),
      ← intervalIntegral.integral_of_le hR]
    let F : ℝ → ℝ := fun r ↦ r ^ 2 / 2
    have hderiv : ∀ r ∈ uIcc R₁ R₂, HasDerivAt F r r := fun r _ ↦
      ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable R₁ R₂)]
    dsimp only [F]; rw [← sub_div]
  rw [hint_eq, ← ENNReal.ofReal_mul (by positivity), ringCoverageArea_def]
  congr 1; ring

/-- Uniform spatial probability measure on `planarAnnulus R₁ R₂` induced by an HPPP conditioned on
a single destination node inside the ring (`0 ≤ R₁ < R₂`). -/
def ringSpatialMeasure (R₁ R₂ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (planarAnnulus R₁ R₂))⁻¹ • volume.restrict (planarAnnulus R₁ R₂)

theorem ringSpatialMeasure_def (R₁ R₂ : ℝ) :
    ringSpatialMeasure R₁ R₂ =
      (volume (planarAnnulus R₁ R₂))⁻¹ • volume.restrict (planarAnnulus R₁ R₂) := by rfl

/-- `ringSpatialMeasure R₁ R₂` is a probability measure for `0 ≤ R₁ < R₂`. -/
theorem isProbabilityMeasure_ringSpatialMeasure {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IsProbabilityMeasure (ringSpatialMeasure R₁ R₂) := by
  refine ⟨?_⟩
  have hpos := ringCoverageArea_pos hR₁ hR
  rw [ringSpatialMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_planarAnnulus hR₁ hR.le]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Conditioning a homogeneous Poisson point process `N` of planar intensity `lam • volume`
(`0 < lam`) on a single destination node inside `planarAnnulus R₁ R₂` yields `ringSpatialMeasure R₁
R₂`. -/
theorem hppp_cond_singlePoint_eq_ringSpatialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam R₁ R₂ : ℝ}
    (hlam : 0 < lam) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) (hBA : B ⊆ planarAnnulus R₁ R₂) :
    P[{ω | N ω B = 1} | {ω | N ω (planarAnnulus R₁ R₂) = 1}] =
      ringSpatialMeasure R₁ R₂ B := by
  let A := planarAnnulus R₁ R₂
  have hBA' : B ⊆ A := hBA
  let Λ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hA_meas : MeasurableSet A := measurableSet_planarAnnulus R₁ R₂
  have hAB_meas : MeasurableSet (A \ B) := hA_meas.diff hB
  have harea_pos : 0 < ringCoverageArea R₁ R₂ := ringCoverageArea_pos hR₁ hR
  have hvolA : volume A = ENNReal.ofReal (ringCoverageArea R₁ R₂) :=
    volume_planarAnnulus hR₁ hR.le
  have hΛA : Λ A = ENNReal.ofReal (lam * ringCoverageArea R₁ R₂) := by
    simp only [Λ, smul_apply, smul_eq_mul, hvolA, ← ENNReal.ofReal_mul hlam.le]
  have hΛA_fin : Λ A < ∞ := by rw [hΛA]; exact ENNReal.ofReal_lt_top
  have hΛB_fin : Λ B < ∞ := (measure_mono hBA).trans_lt hΛA_fin
  have hΛAB_fin : Λ (A \ B) < ∞ := (measure_mono sdiff_subset).trans_lt hΛA_fin
  have hsplit : {ω | N ω A = 1} ∩ {ω | N ω B = 1} =
      {ω | N ω B = 1} ∩ {ω | N ω (A \ B) = 0} := by
    ext ω
    have hadd : N ω A = N ω B + N ω (A \ B) := by
      have hu : B ∪ (A \ B) = A := union_sdiff_cancel hBA'
      conv_lhs => rw [← hu]
      rw [measure_union disjoint_sdiff_self_right hAB_meas]
    simp only [mem_inter_iff, mem_ofPred_eq, hadd]
    constructor
    · rintro ⟨h1, hB1⟩
      rw [hB1] at h1
      have h0 : N ω (A \ B) = 0 := by
        by_contra hne
        have hgt : (1 : ℝ≥0∞) < 1 + N ω (A \ B) := by
          rcases eq_or_ne (N ω (A \ B)) ⊤ with htop | hntop
          · simp [htop]
          · rw [← ENNReal.coe_toNNReal hntop, ← ENNReal.coe_one, ← ENNReal.coe_add,
              ENNReal.coe_lt_coe]
            exact lt_add_of_pos_right 1 (ENNReal.toNNReal_pos hne hntop)
        exact hgt.ne' h1
      exact ⟨hB1, h0⟩
    · rintro ⟨hB1, h0⟩
      rw [hB1, h0, add_zero]; exact ⟨rfl, rfl⟩
  have hind : IndepFun (fun ω ↦ N ω B) (fun ω ↦ N ω (A \ B)) P := by
    let F : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![B, A \ B]
    have hF_meas : ∀ i, MeasurableSet (F i) := Fin.forall_fin_two.mpr ⟨hB, hAB_meas⟩
    have hF_fin : ∀ i, Λ (F i) < ∞ := Fin.forall_fin_two.mpr ⟨hΛB_fin, hΛAB_fin⟩
    have hF_disj : Pairwise (Function.onFun Disjoint F) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact (hij rfl).elim
    exact (hN.iIndepFun hF_meas hF_fin hF_disj).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hP_A : P {ω | N ω A = 1} =
      ENNReal.ofReal (Real.exp (-(Λ A).toReal) * (Λ A).toReal) := by
    have hl := congrArg (fun m : Measure ℝ≥0∞ ↦ m {1}) (hN.hasLaw hA_meas hΛA_fin).map_eq
    have hmeasA : Measurable fun ω ↦ N ω A := (Measure.measurable_coe hA_meas).comp hN.measurable
    rw [Measure.map_apply hmeasA (measurableSet_singleton 1),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)] at hl
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {1} = {1} := by ext n; simp
    rw [hpre, poissonMeasure_singleton] at hl
    change P {ω | N ω A = 1} = _ at hl
    rw [show (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) A = Λ A from rfl]
      at hl
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      ENNReal.coe_toNNReal_eq_toReal] using hl
  have hP_B : P {ω | N ω B = 1} =
      ENNReal.ofReal (Real.exp (-(Λ B).toReal) * (Λ B).toReal) := by
    have hl := congrArg (fun m : Measure ℝ≥0∞ ↦ m {1}) (hN.hasLaw hB hΛB_fin).map_eq
    have hmeasB : Measurable fun ω ↦ N ω B := (Measure.measurable_coe hB).comp hN.measurable
    rw [Measure.map_apply hmeasB (measurableSet_singleton 1),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)] at hl
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {1} = {1} := by ext n; simp
    rw [hpre, poissonMeasure_singleton] at hl
    change P {ω | N ω B = 1} = _ at hl
    rw [show (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) B = Λ B from rfl]
      at hl
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      ENNReal.coe_toNNReal_eq_toReal] using hl
  have hP_AB : P {ω | N ω (A \ B) = 0} = ENNReal.ofReal (Real.exp (-(Λ (A \ B)).toReal)) := by
    have hl := congrArg (fun m : Measure ℝ≥0∞ ↦ m {0}) (hN.hasLaw hAB_meas hΛAB_fin).map_eq
    have hmeasAB : Measurable fun ω ↦ N ω (A \ B) :=
      (Measure.measurable_coe hAB_meas).comp hN.measurable
    rw [Measure.map_apply hmeasAB (measurableSet_singleton 0),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at hl
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext n; simp
    rw [hpre, poissonMeasure_singleton] at hl
    change P {ω | N ω (A \ B) = 0} = _ at hl
    rw [show (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (A \ B) =
        Λ (A \ B) from rfl] at hl
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      ENNReal.coe_toNNReal_eq_toReal] using hl
  have hinter : P ({ω | N ω B = 1} ∩ {ω | N ω (A \ B) = 0}) =
      P {ω | N ω B = 1} * P {ω | N ω (A \ B) = 0} :=
    hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1) (measurableSet_singleton 0)
  have hsum_real : (Λ A).toReal = (Λ B).toReal + (Λ (A \ B)).toReal := by
    have haddΛ : Λ A = Λ B + Λ (A \ B) := by
      conv_lhs => rw [← union_sdiff_cancel hBA']
      rw [measure_union disjoint_sdiff_self_right hAB_meas]
    rw [haddΛ, ENNReal.toReal_add hΛB_fin.ne hΛAB_fin.ne]
  have hcond_meas : MeasurableSet {ω | N ω (planarAnnulus R₁ R₂) = 1} :=
    ((Measure.measurable_coe hA_meas).comp hN.measurable) (measurableSet_singleton 1)
  rw [cond_apply hcond_meas, hsplit, hinter, hP_A, hP_B, hP_AB,
    ← ENNReal.ofReal_mul (by positivity)]
  have hexp_eq : Real.exp (-(Λ B).toReal) * (Λ B).toReal * Real.exp (-(Λ (A \ B)).toReal) =
      Real.exp (-(Λ A).toReal) * (Λ B).toReal := by
    rw [hsum_real]
    calc Real.exp (-(Λ B).toReal) * (Λ B).toReal * Real.exp (-(Λ (A \ B)).toReal)
        = (Real.exp (-(Λ B).toReal) * Real.exp (-(Λ (A \ B)).toReal)) * (Λ B).toReal := by ring
      _ = Real.exp (-((Λ B).toReal + (Λ (A \ B)).toReal)) * (Λ B).toReal := by
          rw [← Real.exp_add]; congr 2; ring
  have hA_toReal : (Λ A).toReal = lam * ringCoverageArea R₁ R₂ := by
    rw [hΛA, ENNReal.toReal_ofReal (mul_pos hlam harea_pos).le]
  have hB_fin_vol : volume B < ∞ :=
    (measure_mono hBA).trans_lt (by rw [hvolA]; exact ENNReal.ofReal_lt_top)
  have hB_toReal : (Λ B).toReal = lam * (volume B).toReal := by
    simp [Λ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  rw [hexp_eq, ringSpatialMeasure_def]
  conv_rhs =>
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hB, inter_eq_self_of_subset_left hBA,
      hvolA]
  have hden_pos : 0 < Real.exp (-(Λ A).toReal) * (Λ A).toReal := by
    rw [hA_toReal]; exact mul_pos (Real.exp_pos _) (mul_pos hlam harea_pos)
  rw [← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
  have hLHS : (Real.exp (-(Λ A).toReal) * (Λ A).toReal)⁻¹ *
        (Real.exp (-(Λ A).toReal) * (Λ B).toReal) =
      (ringCoverageArea R₁ R₂)⁻¹ * (volume B).toReal := by
    rw [hA_toReal, hB_toReal]
    field_simp [(Real.exp_pos _).ne', hlam.ne', harea_pos.ne']
  rw [hLHS, ENNReal.ofReal_mul (inv_nonneg.mpr harea_pos.le),
    ENNReal.ofReal_inv_of_pos harea_pos, ENNReal.ofReal_toReal hB_fin_vol.ne]

/-! ### 2. Distance and Path-Loss Laws (Eq. (6)–(7)) -/

/-- Under `ringSpatialMeasure R₁ R₂`, the Euclidean distance `‖loc‖` has law `volume.withDensity
(ENNReal.ofReal ∘ ringDistancePDF R₁ R₂)` (Eq. (6)). -/
theorem hasLaw_norm_ringSpatial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {loc : Ω → EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hloc : HasLaw loc (ringSpatialMeasure R₁ R₂) P) :
    HasLaw (fun ω ↦ ‖loc ω‖)
      (volume.withDensity fun r ↦ ENNReal.ofReal (ringDistancePDF R₁ R₂ r)) P := by
  suffices hmap : (ringSpatialMeasure R₁ R₂).map norm =
      volume.withDensity fun r ↦ ENNReal.ofReal (ringDistancePDF R₁ R₂ r) from
    HasLaw.comp ⟨continuous_norm.measurable.aemeasurable, hmap⟩ hloc
  ext s hs
  rw [Measure.map_apply continuous_norm.measurable hs,
    ← lintegral_indicator_one (hs.preimage continuous_norm.measurable), ringSpatialMeasure_def,
    lintegral_smul_measure, ← lintegral_indicator (measurableSet_planarAnnulus R₁ R₂)]
  have hind : ∀ p : EuclideanSpace ℝ (Fin 2),
      (planarAnnulus R₁ R₂).indicator
          ((norm ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) p =
        (fun r : ℝ ↦ (Icc R₁ R₂).indicator 1 r * s.indicator 1 r) ‖p‖ := fun p ↦ by
    by_cases hp : p ∈ planarAnnulus R₁ R₂ <;> by_cases hs' : ‖p‖ ∈ s
    · have hm : ‖p‖ ∈ Icc R₁ R₂ := hp; simp [hp, hs', hm]
    · have hm : ‖p‖ ∈ Icc R₁ R₂ := hp; simp [hp, hs', hm]
    · have hm : ‖p‖ ∉ Icc R₁ R₂ := hp; simp [hp, hs', hm]
    · have hm : ‖p‖ ∉ Icc R₁ R₂ := hp; simp [hp, hs', hm]
  simp_rw [hind]
  have h_with : (volume.withDensity fun r ↦ ENNReal.ofReal (ringDistancePDF R₁ R₂ r)) s =
      ∫⁻ r, ENNReal.ofReal (ringDistancePDF R₁ R₂ r) * s.indicator 1 r := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ s <;> simp [hr]
  rw [lintegral_comp_norm_euclideanTwo
    (g := fun r : ℝ ↦ (Icc R₁ R₂).indicator 1 r * s.indicator 1 r)
    ((Measurable.indicator measurable_const measurableSet_Icc).mul
      (Measurable.indicator measurable_const hs)),
    volume_planarAnnulus hR₁ hR.le, h_with]
  have harea := ringCoverageArea_pos hR₁ hR
  have hpi :
      ENNReal.ofReal (ringCoverageArea R₁ R₂)⁻¹ * ENNReal.ofReal (2 * π) *
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal r * ((Icc R₁ R₂).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r *
              s.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (ringDistancePDF R₁ R₂ r) * s.indicator 1 r := by
    rw [mul_assoc (ENNReal.ofReal (ringCoverageArea R₁ R₂)⁻¹) (ENNReal.ofReal (2 * π)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
    by_cases hr : r ∈ Icc R₁ R₂
    · rw [Set.indicator_of_mem hr, one_mul,
        ← mul_assoc (ENNReal.ofReal (ringCoverageArea R₁ R₂)⁻¹) (ENNReal.ofReal (2 * π)),
        ← mul_assoc _ (ENNReal.ofReal r), ringDistancePDF_of_mem hr,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr harea.le), ← ENNReal.ofReal_mul (by positivity),
        ringCoverageArea_def]
      congr 1; congr 1; field_simp [Real.pi_ne_zero]
    · simp [hr]
  rw [smul_eq_mul, ← ENNReal.ofReal_inv_of_pos harea, ← mul_assoc]
  change ENNReal.ofReal (ringCoverageArea R₁ R₂)⁻¹ * ENNReal.ofReal (2 * π) *
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * ((Icc R₁ R₂).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r *
          s.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r)) = _
  rw [hpi]
  have hzero : ∫⁻ r in Iic (0 : ℝ), ENNReal.ofReal (ringDistancePDF R₁ R₂ r) * s.indicator 1 r =
      0 := by
    have hae0 : ∀ᵐ r ∂volume.restrict (Iic (0 : ℝ)),
        ENNReal.ofReal (ringDistancePDF R₁ R₂ r) * s.indicator 1 r = 0 := by
      have hne : ∀ᵐ r ∂volume.restrict (Iic (0 : ℝ)), r ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hne, self_mem_ae_restrict measurableSet_Iic] with r hr_ne (hr_le : r ≤ 0)
      have hlt : r < 0 := lt_of_le_of_ne hr_le hr_ne
      have hnot : r ∉ Icc R₁ R₂ := fun hm ↦ (hlt.trans_le (hR₁.trans hm.1)).false
      simp [ringDistancePDF_of_notMem hnot]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  have hunion : (Iic (0 : ℝ) ∪ Ioi 0) = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
  conv_rhs =>
    rw [← setLIntegral_univ, ← hunion, lintegral_union measurableSet_Ioi hdisj, hzero, zero_add]

/-- `HasPDF` consequence for the second-hop distance `d_{RD} = ‖loc‖` (Eq. (6)). -/
theorem hasPDF_norm_ringSpatial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {loc : Ω → EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hloc : HasLaw loc (ringSpatialMeasure R₁ R₂) P) :
    HasPDF (fun ω ↦ ‖loc ω‖) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_ringDistancePDF R₁ R₂).ennreal_ofReal.aemeasurable
    (hasLaw_norm_ringSpatial hR₁ hR hloc)

/-- The Lebesgue PDF of `d_{RD} = ‖loc‖` agrees a.e. with `ringDistancePDF R₁ R₂` (Eq. (6)). -/
theorem pdf_norm_ringSpatial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {loc : Ω → EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hloc : HasLaw loc (ringSpatialMeasure R₁ R₂) P) :
    pdf (fun ω ↦ ‖loc ω‖) P =ᵐ[volume] fun r ↦ ENNReal.ofReal (ringDistancePDF R₁ R₂ r) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_ringDistancePDF R₁ R₂).ennreal_ofReal.aemeasurable
    (hasLaw_norm_ringSpatial hR₁ hR hloc)

/-- Under `ringSpatialMeasure R₁ R₂`, the second-hop path loss `Y = ‖loc‖ ^ δ` (`0 < δ`) has law
`volume.withDensity (ENNReal.ofReal ∘ pathLossPDF R₁ R₂ δ)` (Eq. (7)). -/
theorem hasLaw_secondHopPathLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {loc : Ω → EuclideanSpace ℝ (Fin 2)} {R₁ R₂ δ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) (hloc : HasLaw loc (ringSpatialMeasure R₁ R₂) P) :
    HasLaw (fun ω ↦ secondHopPathLoss ‖loc ω‖ δ)
      (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P := by
  have hnorm := hasLaw_norm_ringSpatial hR₁ hR hloc
  have hmeas_pl : Measurable fun r : ℝ ↦ secondHopPathLoss r δ := by
    simp_rw [secondHopPathLoss_def]; fun_prop
  suffices hmap : (volume.withDensity fun r ↦ ENNReal.ofReal (ringDistancePDF R₁ R₂ r)).map
        (fun r : ℝ ↦ secondHopPathLoss r δ) =
      volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y) from
    HasLaw.comp ⟨hmeas_pl.aemeasurable, hmap⟩ hnorm
  ext s hs
  have hmap_lhs : (volume.withDensity fun r ↦ ENNReal.ofReal (ringDistancePDF R₁ R₂ r))
        ((fun r ↦ secondHopPathLoss r δ) ⁻¹' s) =
      ∫⁻ r, s.indicator 1 (secondHopPathLoss r δ) * ENNReal.ofReal (ringDistancePDF R₁ R₂ r) := by
    rw [withDensity_apply _ (hs.preimage hmeas_pl), ← lintegral_indicator (hs.preimage hmeas_pl)]
    refine lintegral_congr fun r ↦ ?_
    rw [secondHopPathLoss_def]
    by_cases hr : r ^ δ ∈ s <;> simp [hr]
  have hmap_rhs : (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) s =
      ∫⁻ y, s.indicator 1 y * ENNReal.ofReal (pathLossPDF R₁ R₂ δ y) := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy]
  rw [Measure.map_apply hmeas_pl hs, hmap_lhs, hmap_rhs]
  have himg : (fun r : ℝ ↦ r ^ δ) '' Ioc R₁ R₂ = Ioc (R₁ ^ δ) (R₂ ^ δ) := by
    ext y; simp only [mem_image, mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      exact ⟨Real.rpow_lt_rpow hR₁ hr1 hδ, Real.rpow_le_rpow (hR₁.trans hr1.le) hr2 hδ.le⟩
    · rintro ⟨hy1, hy2⟩
      have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy1
      refine ⟨y ^ δ⁻¹, ⟨?_, ?_⟩, ?_⟩
      · exact (Real.rpow_lt_rpow_iff hR₁ (by positivity) hδ).mp
          (by rwa [← Real.rpow_mul hy0.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one])
      · exact (Real.rpow_le_rpow_iff (by positivity) (hR₁.trans hR.le) hδ).mp
          (by rwa [← Real.rpow_mul hy0.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one])
      · rw [← Real.rpow_mul hy0.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  have hinj : InjOn (fun r : ℝ ↦ r ^ δ) (Ioc R₁ R₂) := fun r₁ hr₁ r₂ hr₂ heq ↦
    (Real.rpow_left_inj (hR₁.trans_lt hr₁.1).le (hR₁.trans_lt hr₂.1).le hδ.ne').mp heq
  have hderiv : ∀ r ∈ Ioc R₁ R₂, HasDerivWithinAt (fun t : ℝ ↦ t ^ δ) (δ * r ^ (δ - 1))
      (Ioc R₁ R₂) r := fun r hr ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hR₁.trans_lt hr.1).ne')).hasDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hderiv hinj
    (fun y : ℝ ↦ s.indicator 1 y * ENNReal.ofReal (pathLossPDF R₁ R₂ δ y))
  rw [himg] at hcov
  have hlhs_Ioc : (∫⁻ r, s.indicator 1 (secondHopPathLoss r δ) *
        ENNReal.ofReal (ringDistancePDF R₁ R₂ r)) =
      ∫⁻ r in Ioc R₁ R₂, ENNReal.ofReal (|δ * r ^ (δ - 1)|) *
        (s.indicator 1 (r ^ δ) * ENNReal.ofReal (pathLossPDF R₁ R₂ δ (r ^ δ))) := by
    have hae_eq : (fun r : ℝ ↦ s.indicator 1 (secondHopPathLoss r δ) *
          ENNReal.ofReal (ringDistancePDF R₁ R₂ r)) =ᵐ[volume]
        (Ioc R₁ R₂).indicator (fun r ↦ ENNReal.ofReal (|δ * r ^ (δ - 1)|) *
          (s.indicator 1 (r ^ δ) * ENNReal.ofReal (pathLossPDF R₁ R₂ δ (r ^ δ)))) := by
      have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ R₁ := ae_iff.mpr (by simp)
      filter_upwards [hne] with r hr_ne
      by_cases hr : r ∈ Ioc R₁ R₂
      · have hr0 : 0 < r := hR₁.trans_lt hr.1
        have hpos_d : 0 ≤ δ * r ^ (δ - 1) := by positivity
        rw [Set.indicator_of_mem hr, abs_of_nonneg hpos_d, secondHopPathLoss_def, mul_left_comm,
          ← ENNReal.ofReal_mul hpos_d, mul_comm (δ * r ^ (δ - 1)),
          pathLossPDF_rpow_mul_jacobian hR₁ hR hδ hr0 ⟨hr.1.le, hr.2⟩, mul_comm]
      · have hr_not : r ∉ Icc R₁ R₂ := fun hm ↦ hr ⟨lt_of_le_of_ne hm.1 hr_ne.symm, hm.2⟩
        rw [Set.indicator_of_notMem hr, ringDistancePDF_of_notMem hr_not, ENNReal.ofReal_zero,
          mul_zero]
    rw [lintegral_congr_ae hae_eq, lintegral_indicator measurableSet_Ioc]
  have hrhs_Ioc : (∫⁻ y, s.indicator 1 y * ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) =
      ∫⁻ y in Ioc (R₁ ^ δ) (R₂ ^ δ),
        s.indicator 1 y * ENNReal.ofReal (pathLossPDF R₁ R₂ δ y) := by
    have hae_eq : (fun y : ℝ ↦ s.indicator 1 y * ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) =ᵐ[volume]
        (Ioc (R₁ ^ δ) (R₂ ^ δ)).indicator
          (fun y ↦ s.indicator 1 y * ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) := by
      have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ R₁ ^ δ := ae_iff.mpr (by simp)
      filter_upwards [hne] with y hy_ne
      by_cases hy : y ∈ Ioc (R₁ ^ δ) (R₂ ^ δ)
      · rw [Set.indicator_of_mem hy]
      · have hy_not : y ∉ Icc (R₁ ^ δ) (R₂ ^ δ) :=
          fun hm ↦ hy ⟨lt_of_le_of_ne hm.1 hy_ne.symm, hm.2⟩
        rw [Set.indicator_of_notMem hy, pathLossPDF_of_notMem hy_not, ENNReal.ofReal_zero,
          mul_zero]
    rw [lintegral_congr_ae hae_eq, lintegral_indicator measurableSet_Ioc]
  rw [hlhs_Ioc, ← hcov, ← hrhs_Ioc]

/-- `HasPDF` consequence for the second-hop path loss `Y = d_{RD}^δ` (Eq. (7)). -/
theorem hasPDF_secondHopPathLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {loc : Ω → EuclideanSpace ℝ (Fin 2)} {R₁ R₂ δ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) (hloc : HasLaw loc (ringSpatialMeasure R₁ R₂) P) :
    HasPDF (fun ω ↦ secondHopPathLoss ‖loc ω‖ δ) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_pathLossPDF R₁ R₂ δ).ennreal_ofReal.aemeasurable
    (hasLaw_secondHopPathLoss hR₁ hR hδ hloc)

/-- The Lebesgue PDF of `Y = d_{RD}^δ` agrees a.e. with `pathLossPDF R₁ R₂ δ` (Eq. (7)). -/
theorem pdf_secondHopPathLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {loc : Ω → EuclideanSpace ℝ (Fin 2)} {R₁ R₂ δ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) (hloc : HasLaw loc (ringSpatialMeasure R₁ R₂) P) :
    pdf (fun ω ↦ secondHopPathLoss ‖loc ω‖ δ) P =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_pathLossPDF R₁ R₂ δ).ennreal_ofReal.aemeasurable
    (hasLaw_secondHopPathLoss hR₁ hR hδ hloc)

/-! ### 3. Canonical RIS Network Probability Space -/

/-- Canonical product sample space `((Fin L → ℝ) × (Fin L → ℝ) × (Fin L → ℝ)) × ℝ²` for the
`L`-element RIS fading amplitudes, phase errors, and destination location. -/
abbrev risNetworkSpace (L : ℕ) : Type :=
  ((Fin L → ℝ) × (Fin L → ℝ) × (Fin L → ℝ)) × EuclideanSpace ℝ (Fin 2)

/-- Canonical product probability measure on `risNetworkSpace L` matching the RIS system model
(`h_l, g_l ~ rayleighMeasure 1`, `ε_l ~ uniformMeasure (-π) π`, `loc ~ ringSpatialMeasure R₁ R₂`).
-/
def risNetworkMeasure (L : ℕ) (R₁ R₂ : ℝ) : Measure (risNetworkSpace L) :=
  ((Measure.pi fun _ : Fin L ↦ rayleighMeasure 1).prod
    ((Measure.pi fun _ : Fin L ↦ rayleighMeasure 1).prod
      (Measure.pi fun _ : Fin L ↦ uniformMeasure (-π) π))).prod
    (ringSpatialMeasure R₁ R₂)

theorem risNetworkMeasure_def (L : ℕ) (R₁ R₂ : ℝ) :
    risNetworkMeasure L R₁ R₂ =
      ((Measure.pi fun _ : Fin L ↦ rayleighMeasure 1).prod
        ((Measure.pi fun _ : Fin L ↦ rayleighMeasure 1).prod
          (Measure.pi fun _ : Fin L ↦ uniformMeasure (-π) π))).prod
        (ringSpatialMeasure R₁ R₂) := by rfl

/-- `risNetworkMeasure L R₁ R₂` is a probability measure for `0 ≤ R₁ < R₂`. -/
theorem isProbabilityMeasure_risNetworkMeasure (L : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) : IsProbabilityMeasure (risNetworkMeasure L R₁ R₂) := by
  have := isProbabilityMeasure_rayleighMeasure one_pos
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (neg_lt_self Real.pi_pos)
  have := isProbabilityMeasure_ringSpatialMeasure hR₁ hR
  rw [risNetworkMeasure_def]; infer_instance

/-- Joint non-vacuity witness constructing a bona fide probability space `(Ω, P)` with i.i.d.
Rayleigh amplitudes `h, g`, i.i.d. uniform phase errors `ε`, an annular destination location `loc`,
joint `HasLaw` for `X = cascadedGain` and `Y = secondHopPathLoss`, and mutual independence of `X`
and `Y` for all `L > 0`, `δ > 0`, and `0 ≤ R₁ < R₂`. -/
theorem exists_risNetworkModel {L : ℕ} (hL : 0 < L) {δ R₁ R₂ : ℝ} (hδ : 0 < δ) (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h g ε : Fin L → Ω → ℝ) (loc : Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ l, HasLaw (h l) (rayleighMeasure 1) P) ∧
      (∀ l, HasLaw (g l) (rayleighMeasure 1) P) ∧
      (∀ l, HasLaw (ε l) (uniformMeasure (-π) π) P) ∧
      iIndepFun (Sum.elim h (Sum.elim g ε)) P ∧
      HasLaw loc (ringSpatialMeasure R₁ R₂) P ∧
      HasLaw (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω))
        (cascadedGainMeasure L) P ∧
      HasLaw (fun ω ↦ secondHopPathLoss ‖loc ω‖ δ)
        (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P ∧
      IndepFun (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω))
        (fun ω ↦ secondHopPathLoss ‖loc ω‖ δ) P := by
  have := isProbabilityMeasure_rayleighMeasure one_pos
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (neg_lt_self Real.pi_pos)
  have := isProbabilityMeasure_ringSpatialMeasure hR₁ hR
  let μR : Measure (Fin L → ℝ) := Measure.pi fun _ ↦ rayleighMeasure 1
  let μU : Measure (Fin L → ℝ) := Measure.pi fun _ ↦ uniformMeasure (-π) π
  let P : Measure (risNetworkSpace L) := risNetworkMeasure L R₁ R₂
  have : IsProbabilityMeasure P := isProbabilityMeasure_risNetworkMeasure L hR₁ hR
  let h : Fin L → risNetworkSpace L → ℝ := fun l ω ↦ ω.1.1 l
  let g : Fin L → risNetworkSpace L → ℝ := fun l ω ↦ ω.1.2.1 l
  let ε : Fin L → risNetworkSpace L → ℝ := fun l ω ↦ ω.1.2.2 l
  let loc : risNetworkSpace L → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.2
  have hfst : HasLaw (fun ω : risNetworkSpace L ↦ ω.1) (μR.prod (μR.prod μU)) P :=
    ⟨measurable_fst.aemeasurable, by
      change (risNetworkMeasure L R₁ R₂).map Prod.fst = μR.prod (μR.prod μU)
      rw [risNetworkMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hsnd : HasLaw loc (ringSpatialMeasure R₁ R₂) P :=
    ⟨measurable_snd.aemeasurable, by
      change (risNetworkMeasure L R₁ R₂).map Prod.snd = ringSpatialMeasure R₁ R₂
      rw [risNetworkMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have h_h : ∀ l, HasLaw (h l) (rayleighMeasure 1) P := fun l ↦
    ((measurePreserving_eval (fun _ : Fin L ↦ rayleighMeasure 1) l).comp
      measurePreserving_fst).comp_hasLaw hfst
  have h_g : ∀ l, HasLaw (g l) (rayleighMeasure 1) P := fun l ↦
    ((measurePreserving_eval (fun _ : Fin L ↦ rayleighMeasure 1) l).comp
      (measurePreserving_fst.comp measurePreserving_snd)).comp_hasLaw hfst
  have h_ε : ∀ l, HasLaw (ε l) (uniformMeasure (-π) π) P := fun l ↦
    ((measurePreserving_eval (fun _ : Fin L ↦ uniformMeasure (-π) π) l).comp
      (measurePreserving_snd.comp measurePreserving_snd)).comp_hasLaw hfst
  let μ_all : Fin L ⊕ (Fin L ⊕ Fin L) → Measure ℝ :=
    Sum.elim (fun _ ↦ rayleighMeasure 1)
      (Sum.elim (fun _ ↦ rayleighMeasure 1) (fun _ ↦ uniformMeasure (-π) π))
  have : ∀ i, IsProbabilityMeasure (μ_all i) := by
    rintro (l | l | l) <;> dsimp [μ_all] <;> infer_instance
  let μ_tail : Fin L ⊕ Fin L → Measure ℝ :=
    Sum.elim (fun _ ↦ rayleighMeasure 1) (fun _ ↦ uniformMeasure (-π) π)
  have : ∀ i, IsProbabilityMeasure (μ_tail i) := by
    rintro (l | l) <;> dsimp [μ_tail] <;> infer_instance
  have hmp_sum : MeasurePreserving
      (fun q : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) ↦
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ (Fin L ⊕ Fin L) ↦ ℝ)).symm
          (q.1, (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ Fin L ↦ ℝ)).symm q.2)))
      (μR.prod (μR.prod μU)) (Measure.pi μ_all) :=
    (measurePreserving_sumPiEquivProdPi_symm μ_all).comp
      ((MeasurePreserving.id μR).prod (measurePreserving_sumPiEquivProdPi_symm μ_tail))
  have hlaw_sum : HasLaw (fun ω i ↦ Sum.elim h (Sum.elim g ε) i ω) (Measure.pi μ_all) P := by
    have hcomp := hmp_sum.comp_hasLaw hfst
    refine hcomp.congr (ae_of_all P fun ω ↦ funext ?_)
    rintro (l | l | l) <;> rfl
  have h_all : ∀ i : Fin L ⊕ (Fin L ⊕ Fin L),
      HasLaw (Sum.elim h (Sum.elim g ε) i) (μ_all i) P := by
    rintro (l | l | l)
    · exact h_h l
    · exact h_g l
    · exact h_ε l
  have hind_all : iIndepFun (Sum.elim h (Sum.elim g ε)) P :=
    (iIndepFun_iff_hasLaw_pi_pi h_all).mpr hlaw_sum
  have hX_meas : Measurable fun q : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) ↦
      cascadedGain q.1 q.2.1 q.2.2 := by
    simp only [cascadedGain_def, cascadedChannelSum_def]; fun_prop
  have hY_meas : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ secondHopPathLoss ‖p‖ δ := by
    simp only [secondHopPathLoss_def]; fun_prop
  have hind_XY : IndepFun (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω))
      (fun ω ↦ secondHopPathLoss ‖loc ω‖ δ) P :=
    indepFun_prod hX_meas hY_meas
  exact ⟨risNetworkSpace L, inferInstance, P, ‹_›, h, g, ε, loc,
    h_h, h_g, h_ε, hind_all, hsnd,
    hasLaw_cascadedGain hL h_h h_g h_ε hind_all,
    hasLaw_secondHopPathLoss hR₁ hR hδ hsnd, hind_XY⟩

end Papers.arxiv_2112_08985

end
