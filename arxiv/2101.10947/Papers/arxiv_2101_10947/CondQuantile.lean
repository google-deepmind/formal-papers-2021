module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import Papers.arxiv_2101_10947.CostOfCapital

/-!
# Conditional Distributions and Conditional Quantiles (`arXiv:2101.10947v2`, Section 3)

This module constructs regular conditional distributions (`condLaw`) and conditional quantile
functions (`condQuantile`) given a sub-$\sigma$-algebra `mHt ≤ m0` via
`ProbabilityTheory.condDistrib` and `MeasureTheory.Measure.quantile`, together with measurability,
almost-everywhere stochastic dominance monotonicity, negation symmetry, and Rockafellar–Uryasev
excess-loss identities used by both Section 3.1 (spectral risk measures) and Section 3.2
(conditional Value-at-Risk).

## Main declarations

- `condLaw`, `instIsMarkovKernel_condLaw`: Regular conditional probability kernel
  $\mathbb{P}(Y \in \cdot \mid \mathcal{H}_t)$ on standard Borel spaces.
- `condQuantile`, `condQuantile_stronglyMeasurable_prod`,
  `condQuantile_stronglyMeasurable_of_mem_Ioo`: Conditional quantile function
  $F^{-1}_{t,Y}(u)(\omega)$ and joint/marginal measurability on `(0, 1)`.
- `condLaw_integrable_id_ae`, `condLaw_integral_abs_ae_eq`: Conditional integrability and first
  absolute moment disintegration.
- `condLaw_cdf_mono_ae`: Almost-everywhere monotonicity of conditional CDFs under
  $X \le^{\text{a.s.}} Y$.
- `quantile_map_neg_eq_neg_upperQuantile`, `quantile_neg_ae_eq`: Quantile negation duality
  linking $F^{-1}_{-Y}(u)$ and $-F^{-1}_Y(1 - u)$.
- `neg_integral_quantile_Ioo_eq_expectedShortfall`, `dyadic_partial_subadditive`: Expected
  shortfall integral identity and conditional subadditivity of tail quantile integrals.

## Source correspondence

- Section 3.1 (Eq. (20)): Conditional quantile infrastructure for spectral
  risk measures.
- Section 3.2 (Eq. (21)): Conditional CDF and quantile infrastructure for
  $\mathrm{VaR}_{t,\alpha}(-Y) = F^{-1}_{t,Y}(1 - \alpha)$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2101_10947

section CondQuantiles

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [@StandardBorelSpace Ω m0] [Nonempty Ω]

/-- Regular conditional distribution of a real random variable `Y` given a sub-$\sigma$-algebra
`mHt`, realized via `ProbabilityTheory.condDistrib` on `id : (Ω, m0) → (Ω, mHt)`. -/
@[expose] noncomputable def condLaw (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    (Y : Ω → ℝ) : Kernel Ω ℝ :=
  @condDistrib Ω Ω ℝ Real.measurableSpace inferInstance inferInstance m0 mHt Y id P _

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Definitional equality for `condLaw`. -/
lemma condLaw_def (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    (Y : Ω → ℝ) :
    condLaw P mHt Y =
      @condDistrib Ω Ω ℝ Real.measurableSpace inferInstance inferInstance m0 mHt Y id P _ := rfl

/-- `condLaw P mHt Y` is a Markov kernel. -/
instance instIsMarkovKernel_condLaw (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (Y : Ω → ℝ) : IsMarkovKernel (condLaw P mHt Y) := by
  dsimp [condLaw]; infer_instance

/-- Conditional quantile function $F^{-1}_{t,Y}(u)(\omega)$ at level `u` given `mHt`. -/
@[expose] noncomputable def condQuantile (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (Y : Ω → ℝ) (u : ℝ) (ω : Ω) : ℝ :=
  (condLaw P mHt Y ω).quantile u

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Definitional equality for `condQuantile`. -/
lemma condQuantile_def (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    (Y : Ω → ℝ) (u : ℝ) (ω : Ω) :
    condQuantile P mHt Y u ω = (condLaw P mHt Y ω).quantile u := rfl

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- The identity map `(Ω, m0) → (Ω, mHt)` is measurable whenever `mHt ≤ m0`. -/
lemma id_measurable_of_le {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) :
    @Measurable Ω Ω m0 mHt id := fun _ hs ↦ hm _ hs

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- `condLaw P mHt Y` is `mHt`-measurable as a kernel into `Measure ℝ`. -/
lemma condLaw_measurable (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (Y : Ω → ℝ) :
    @Measurable Ω (Measure ℝ) mHt _ (condLaw P mHt Y) :=
  Kernel.measurable _

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Almost-everywhere equal random variables induce identical regular conditional laws. -/
lemma condLaw_congr_ae (P : Measure Ω) [IsFiniteMeasure P] (mHt : MeasurableSpace Ω)
    {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    condLaw P mHt X = condLaw P mHt Y :=
  @condDistrib_congr_left Ω Ω ℝ Real.measurableSpace inferInstance inferInstance
    m0 P _ id X mHt Y hXY

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Joint strong measurability of `(ω, u) ↦ condQuantile P mHt Y u ω` with respect to
`mHt ⊗ Borel(0, 1)`. -/
lemma condQuantile_stronglyMeasurable_prod (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (Y : Ω → ℝ) :
    @StronglyMeasurable (Ω × Set.Ioo (0 : ℝ) 1) ℝ _ (mHt.prod inferInstance)
      (fun p ↦ condQuantile P mHt Y p.2 p.1) := by
  let probMap : Ω → ProbabilityMeasure ℝ := fun ω ↦ ⟨condLaw P mHt Y ω, inferInstance⟩
  have hprob_meas : @Measurable Ω (ProbabilityMeasure ℝ) mHt _ probMap :=
    (condLaw_measurable P mHt Y).subtype_mk
  have hmeas : @Measurable (Ω × Set.Ioo (0 : ℝ) 1) ℝ (mHt.prod inferInstance) _
      (fun p ↦ (probMap p.1 : Measure ℝ).quantile p.2) :=
    Measure.measurable_quantile_probabilityMeasure.comp
      ((hprob_meas.comp measurable_fst).prodMk measurable_snd)
  exact hmeas.stronglyMeasurable

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- For every fixed level `u ∈ (0, 1)`, `condQuantile P mHt Y u` is `mHt`-strongly measurable. -/
lemma condQuantile_stronglyMeasurable_of_mem_Ioo (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (Y : Ω → ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    StronglyMeasurable[mHt] (condQuantile P mHt Y u) := by
  let pt : Ω → Ω × Set.Ioo (0 : ℝ) 1 := fun ω ↦ (ω, ⟨u, hu⟩)
  have hpt : @Measurable Ω (Ω × Set.Ioo (0 : ℝ) 1) mHt (mHt.prod inferInstance) pt :=
    measurable_id.prodMk measurable_const
  exact (condQuantile_stronglyMeasurable_prod P mHt Y).comp_measurable hpt

/-- Change of variables `∫_{u ∈ (0, 1)} |μ.quantile u| du = ∫ x, |x| dμ` for a probability
measure `μ`. -/
lemma integral_abs_quantile_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u| = ∫ x, |x| ∂μ := by
  rw [← integral_map (Measure.measurable_quantile μ).aemeasurable
    continuous_abs.aestronglyMeasurable, Measure.map_quantile_volume_Ioo]

/-- The quantile function of a first-moment-integrable probability measure is integrable
on `(0, 1)`. -/
lemma integrableOn_abs_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    IntegrableOn (fun u ↦ |μ.quantile u|) (Set.Ioo (0 : ℝ) 1) := by
  have hmp := Measure.measurePreserving_quantile μ
  have hint := hmp.integrable_comp_of_integrable (g := fun x : ℝ ↦ |x|) hμ.norm
  exact hint.congr (ae_of_all _ fun u ↦ by simp)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- For `Y ∈ L¹(P)`, the identity function is almost surely integrable under `condLaw P mHt Y ω`. -/
lemma condLaw_integrable_id_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∀ᵐ ω ∂P, Integrable id (condLaw P mHt Y ω) := by
  have htrunc : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ∫ x, min |x| (n : ℝ) ∂condLaw P mHt Y ω ≤ P[fun ω' ↦ |Y ω'| | mHt] ω := by
    intro n
    have hcont : Continuous (fun x : ℝ ↦ min |x| (n : ℝ)) := continuous_abs.min continuous_const
    have hint_n : Integrable (fun ω ↦ min |Y ω| (n : ℝ)) P :=
      hY.norm.mono' (hcont.measurable.comp_aemeasurable hY.1.aemeasurable).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
          exact min_le_left _ _)
    have hdis := condExp_ae_eq_integral_condDistrib (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hY.1.aemeasurable hcont.stronglyMeasurable hint_n
    have hmono : P[fun ω' ↦ min |Y ω'| (n : ℝ) | mHt] ≤ᵐ[P] P[fun ω' ↦ |Y ω'| | mHt] :=
      condExp_mono hint_n hY.norm (ae_of_all P fun _ ↦ min_le_left _ _)
    filter_upwards [hdis, hmono] with ω h1 h2
    dsimp [condLaw]
    simp only [MeasurableSpace.comap_id, id_eq] at h1
    rw [← h1]
    exact h2
  filter_upwards [ae_all_iff.mpr htrunc] with ω hω
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlint : ∫⁻ x, ‖x‖ₑ ∂condLaw P mHt Y ω ≤ ENNReal.ofReal (P[fun ω' ↦ |Y ω'| | mHt] ω) := by
    let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (min |x| (n : ℝ))
    have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
      ENNReal.measurable_ofReal.comp (continuous_abs.min continuous_const).measurable
    have hf_mono : Monotone f := by
      intro m n hmn x
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
    have hf_lim : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 ‖x‖ₑ) := by
      intro x
      rw [Real.eNorm_eq_ofReal_abs]
      obtain ⟨N, hN⟩ := exists_nat_ge |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      dsimp [f]
      rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
    have hsup : (⨆ n : ℕ, f n) = fun x : ℝ ↦ ‖x‖ₑ := by
      ext x
      rw [iSup_apply]
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hf_mono hmn x) (hf_lim x)
    have hlint_eq : ∫⁻ x, (⨆ n, f n) x ∂(condLaw P mHt Y ω) =
        ∫⁻ x, ⨆ n, f n x ∂(condLaw P mHt Y ω) := lintegral_congr fun _ ↦ iSup_apply
    rw [← hsup, hlint_eq, lintegral_iSup hf_meas hf_mono]
    refine iSup_le fun n ↦ ?_
    have hint_fin : Integrable (fun x : ℝ ↦ min |x| (n : ℝ)) (condLaw P mHt Y ω) :=
      Integrable.of_bound (continuous_abs.min continuous_const).aestronglyMeasurable (n : ℝ)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fin
      (ae_of_all _ fun _ ↦ le_min (abs_nonneg _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hω n)
  exact hlint.trans_lt ENNReal.ofReal_lt_top

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Disintegration identity `(ω ↦ ∫ x, |x| ∂condLaw P mHt Y ω) =ᵐ[P] P[|Y| | mHt]`. -/
lemma condLaw_integral_abs_ae_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {Y : Ω → ℝ} (hY : Integrable Y P) :
    (fun ω ↦ ∫ x, |x| ∂condLaw P mHt Y ω) =ᵐ[P] P[fun ω' ↦ |Y ω'| | mHt] := by
  have h := condExp_ae_eq_integral_condDistrib (μ := P) (mβ := mHt) (id_measurable_of_le hm)
    hY.1.aemeasurable continuous_abs.stronglyMeasurable hY.norm
  dsimp [condLaw]
  simp only [MeasurableSpace.comap_id, id_eq] at h
  exact h.symm

/-- Existence of a sequence of rationals converging to `z` strictly from the right. -/
lemma rat_seq_tendsto_nhdsWithin_Ioi (z : ℝ) :
    ∃ u : ℕ → ℚ, Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[>] z) := by
  have htend : Tendsto (fun n : ℕ ↦ z + 1 / ((n : ℝ) + 1)) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgt : ∀ n : ℕ, z < z + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose u hu1 hu2 using fun n ↦ exists_rat_btwn (hgt n)
  refine ⟨u, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ hu1 n⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun n ↦ (hu1 n).le) (fun n ↦ (hu2 n).le)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Almost-everywhere antitone comparison of conditional CDFs when `X ≤ᵐ[P] Y`. -/
lemma condLaw_cdf_mono_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ≤ᵐ[P] Y) :
    ∀ᵐ ω ∂P, ∀ z : ℝ, cdf (condLaw P mHt Y ω) z ≤ cdf (condLaw P mHt X ω) z := by
  let X' : Ω → ℝ := hX.mk X
  let Y' : Ω → ℝ := hY.mk Y
  have hX'_meas : @Measurable Ω ℝ m0 Real.measurableSpace X' := hX.measurable_mk
  have hY'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y' := hY.measurable_mk
  have hlawX : condLaw P mHt X = condLaw P mHt X' := condLaw_congr_ae P mHt hX.ae_eq_mk
  have hlawY : condLaw P mHt Y = condLaw P mHt Y' := condLaw_congr_ae P mHt hY.ae_eq_mk
  rw [hlawX, hlawY]
  have hXY' : X' ≤ᵐ[P] Y' := by
    filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk, hXY] with ω h1 h2 h3
    dsimp [X', Y']
    rw [← h1, ← h2]
    exact h3
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt Y' ω) (q : ℝ) ≤ cdf (condLaw P mHt X' ω) (q : ℝ) := by
    intro q
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hY'_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    have h2 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hX'_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hmono : P⟦Y' ⁻¹' Set.Iic (q : ℝ) | mHt⟧ ≤ᵐ[P] P⟦X' ⁻¹' Set.Iic (q : ℝ) | mHt⟧ := by
      refine condExp_mono ((integrable_const 1).indicator (hY'_meas measurableSet_Iic))
        ((integrable_const 1).indicator (hX'_meas measurableSet_Iic)) ?_
      filter_upwards [hXY'] with ω hω
      by_cases hYq : Y' ω ≤ (q : ℝ)
      · have hXq : X' ω ≤ (q : ℝ) := hω.trans hYq
        simp [Set.indicator_of_mem, hYq, hXq]
      · rw [Set.indicator_of_notMem (by simp [hYq])]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    filter_upwards [h1, h2, hmono] with ω hω1 hω2 hω3
    rw [cdf_eq_real, cdf_eq_real]
    dsimp [condLaw]
    simp only [MeasurableSpace.comap_id, id_eq] at hω1 hω2
    rw [hω1, hω2]
    exact hω3
  filter_upwards [ae_all_iff.mpr hrat] with ω hω z
  obtain ⟨u, hu⟩ := rat_seq_tendsto_nhdsWithin_Ioi z
  have hu' : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] z) :=
    hu.mono_right (nhdsWithin_mono z Set.Ioi_subset_Ici_self)
  have hlimY : Tendsto (fun n ↦ cdf (condLaw P mHt Y' ω) (u n : ℝ)) atTop
      (𝓝 (cdf (condLaw P mHt Y' ω) z)) :=
    ((cdf (condLaw P mHt Y' ω)).right_continuous z).tendsto.comp hu'
  have hlimX : Tendsto (fun n ↦ cdf (condLaw P mHt X' ω) (u n : ℝ)) atTop
      (𝓝 (cdf (condLaw P mHt X' ω) z)) :=
    ((cdf (condLaw P mHt X' ω)).right_continuous z).tendsto.comp hu'
  exact le_of_tendsto_of_tendsto hlimY hlimX (Eventually.of_forall fun n ↦ hω (u n))

/-- Measure of `(-∞, y]` under the pushforward by negation `μ.map Neg.neg`. -/
lemma measureReal_map_neg_Iic (μ : Measure ℝ) (y : ℝ) :
    (μ.map Neg.neg).real (Set.Iic y) = μ.real (Set.Ici (-y)) := by
  simp only [measureReal_def]
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  have hpre : Neg.neg ⁻¹' Set.Iic y = Set.Ici (-y) := by ext x; simp
  rw [hpre]

/-- Exact quantile duality `(μ.map Neg.neg).quantile u = -(μ.upperQuantile (1 - u))` on `(0, 1)`. -/
lemma quantile_map_neg_eq_neg_upperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (μ.map Neg.neg).quantile u = -(μ.upperQuantile (1 - u)) := by
  have h1u0 : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u1 : 1 - u < 1 := by linarith [hu.1]
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_eq_real, measureReal_map_neg_Iic, neg_neg]
    have huniv : μ.real (Set.Iio (μ.upperQuantile (1 - u))) +
        μ.real (Set.Ici (μ.upperQuantile (1 - u))) = 1 := by
      rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
        Set.Iio_union_Ici, probReal_univ]
    have hleft : μ.real (Set.Iio (μ.upperQuantile (1 - u))) ≤ 1 - u :=
      Measure.measureReal_Iio_upperQuantile_le μ h1u0
    linarith
  · rw [neg_le]
    have hcdf : u ≤ cdf (μ.map Neg.neg) ((μ.map Neg.neg).quantile u) :=
      Measure.le_cdf_quantile _ hu.2
    rw [cdf_eq_real, measureReal_map_neg_Iic] at hcdf
    rw [Measure.le_upperQuantile_iff μ h1u0 h1u1]
    set q := (μ.map Neg.neg).quantile u
    have huniv : μ.real (Set.Iio (-q)) + μ.real (Set.Ici (-q)) = 1 := by
      rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
        Set.Iio_union_Ici, probReal_univ]
    linarith

/-- Lower and upper quantiles of any measure `μ` coincide Lebesgue-almost everywhere on `(0, 1)`. -/
lemma upperQuantile_ae_eq_quantile (μ : Measure ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ.upperQuantile t = μ.quantile t := by
  let S : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | μ.quantile t < μ.upperQuantile t}
  have hS_count : S.Countable := by
    have hex : ∀ t ∈ S, ∃ q : ℚ, μ.quantile t < (q : ℝ) ∧ (q : ℝ) < μ.upperQuantile t :=
      fun t ht ↦ exists_rat_btwn ht.2
    choose q hq1 hq2 using hex
    refine Set.countable_iff_exists_injective.mpr
      ⟨fun t : S ↦ Encodable.encode (q t.1 t.2), ?_⟩
    rintro ⟨t1, ht1⟩ ⟨t2, ht2⟩ heq
    have hq_eq : q t1 ht1 = q t2 ht2 := Encodable.encode_injective heq
    rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
    · have h1 := Measure.upperQuantile_le_quantile μ ht1.1.1 hlt ht2.1.2
      have h2 : (q t1 ht1 : ℝ) < μ.quantile t2 := lt_of_lt_of_le (hq2 t1 ht1) h1
      have h3 : (q t1 ht1 : ℝ) < (q t2 ht2 : ℝ) := h2.trans (hq1 t2 ht2)
      rw [hq_eq] at h3
      exact absurd h3 (lt_irrefl _)
    · rfl
    · have h1 := Measure.upperQuantile_le_quantile μ ht2.1.1 hgt ht1.1.2
      have h2 : (q t2 ht2 : ℝ) < μ.quantile t1 := lt_of_lt_of_le (hq2 t2 ht2) h1
      have h3 : (q t2 ht2 : ℝ) < (q t1 ht1 : ℝ) := h2.trans (hq1 t1 ht1)
      rw [hq_eq] at h3
      exact absurd h3 (lt_irrefl _)
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hnull : volume S = 0 := hS_count.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht ht_mem
  have hle : μ.quantile t ≤ μ.upperQuantile t :=
    Measure.quantile_le_upperQuantile μ ht_mem.1 ht_mem.2
  by_contra hne
  exact ht ⟨ht_mem, lt_of_le_of_ne hle (Ne.symm hne)⟩

/-- Lebesgue-almost-everywhere quantile negation identity
`(μ.map Neg.neg).quantile u = -μ.quantile (1 - u)`. -/
lemma quantile_neg_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (μ.map Neg.neg).quantile u = -(μ.quantile (1 - u)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hsub := Measure.measurePreserving_sub_left volume (1 : ℝ)
    have himg : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hr := hsub.restrict_preimage (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
    rwa [himg] at hr
  have hae := hmp.quasiMeasurePreserving.ae_eq_comp (upperQuantile_ae_eq_quantile μ)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
  rw [quantile_map_neg_eq_neg_upperQuantile μ hu_mem]
  simp only [Function.comp_apply] at hu
  rw [hu]

/-- Expected shortfall identity
`-∫_{u ∈ (0, 1 - β)} μ.quantile u = (1 - β) * expectedShortfall (μ.map Neg.neg) β`. -/
lemma neg_integral_quantile_Ioo_eq_expectedShortfall (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (-∫ u in Set.Ioo (0 : ℝ) (1 - β), μ.quantile u) =
      (1 - β) * expectedShortfall (μ.map Neg.neg) β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  rw [expectedShortfall_apply, mul_inv_cancel_left₀ h1β.ne']
  have hq_neg := quantile_neg_ae_eq μ
  have hae_sub : ∀ᵐ u ∂(volume.restrict (Set.Ioo β 1)),
      (μ.map Neg.neg).quantile u = -(μ.quantile (1 - u)) :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hβ.1.le) hq_neg
  rw [integral_congr_ae hae_sub, integral_neg, neg_inj]
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (volume.restrict (Set.Ioo β 1)) (volume.restrict (Set.Ioo (0 : ℝ) (1 - β))) := by
    have hsub := Measure.measurePreserving_sub_left volume (1 : ℝ)
    have himg : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) (1 - β) = Set.Ioo β 1 := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hr := hsub.restrict_preimage (s := Set.Ioo (0 : ℝ) (1 - β)) measurableSet_Ioo
    rwa [himg] at hr
  rw [← hmp.integral_comp (Homeomorph.subLeft 1).measurableEmbedding μ.quantile]

private lemma measurable_prod_max_neg_sub {α : Type*} (mα : MeasurableSpace α)
    {t : α → ℝ} (ht : Measurable[mα] t) :
    @Measurable (α × ℝ) ℝ (@Prod.instMeasurableSpace α ℝ mα Real.measurableSpace)
      Real.measurableSpace (fun p ↦ max (-p.2 - t p.1) 0) :=
  ((measurable_snd.neg.sub (ht.comp measurable_fst)).sup measurable_const)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Conditional subadditivity of negated lower-tail quantile integrals
`-∫_{u ∈ (0, 1 - β)} F⁻¹_{t,X+Y}(u)`. -/
lemma dyadic_partial_subadditive (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P,
      (-∫ u in Set.Ioo (0 : ℝ) (1 - β), condQuantile P mHt (X + Y) u ω) ≤
        (-∫ u in Set.Ioo (0 : ℝ) (1 - β), condQuantile P mHt X u ω) +
        (-∫ u in Set.Ioo (0 : ℝ) (1 - β), condQuantile P mHt Y u ω) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  let X' : Ω → ℝ := hX.1.mk X
  let Y' : Ω → ℝ := hY.1.mk Y
  have hX'_meas : @Measurable Ω ℝ m0 Real.measurableSpace X' := hX.1.measurable_mk
  have hY'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y' := hY.1.measurable_mk
  have hlawX : condLaw P mHt X = condLaw P mHt X' := condLaw_congr_ae P mHt hX.1.ae_eq_mk
  have hlawY : condLaw P mHt Y = condLaw P mHt Y' := condLaw_congr_ae P mHt hY.1.ae_eq_mk
  have hlawXY : condLaw P mHt (X + Y) = condLaw P mHt (X' + Y') :=
    condLaw_congr_ae P mHt (hX.1.ae_eq_mk.add hY.1.ae_eq_mk)
  have hX' : Integrable X' P := hX.congr hX.1.ae_eq_mk
  have hY' : Integrable Y' P := hY.congr hY.1.ae_eq_mk
  simp only [condQuantile_def, hlawX, hlawY, hlawXY]
  let tX : Ω → ℝ := fun ω ↦ ((condLaw P mHt X' ω).map Neg.neg).quantile β
  let tY : Ω → ℝ := fun ω ↦ ((condLaw P mHt Y' ω).map Neg.neg).quantile β
  have htX_sm : StronglyMeasurable[mHt] tX := by
    have hmap_meas : @Measurable Ω (Measure ℝ) mHt _
        (fun ω ↦ (condLaw P mHt X' ω).map Neg.neg) :=
      (Measure.measurable_map _ measurable_neg).comp (condLaw_measurable P mHt X')
    let probMap : Ω → ProbabilityMeasure ℝ := fun ω ↦
      ⟨(condLaw P mHt X' ω).map Neg.neg,
        (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance⟩
    have hprob : @Measurable Ω (ProbabilityMeasure ℝ) mHt _ probMap := hmap_meas.subtype_mk
    exact (Measure.measurable_quantile_probabilityMeasure.comp
      (hprob.prodMk (measurable_const (a := (⟨β, hβ⟩ : Set.Ioo (0 : ℝ) 1))))).stronglyMeasurable
  have htY_sm : StronglyMeasurable[mHt] tY := by
    have hmap_meas : @Measurable Ω (Measure ℝ) mHt _
        (fun ω ↦ (condLaw P mHt Y' ω).map Neg.neg) :=
      (Measure.measurable_map _ measurable_neg).comp (condLaw_measurable P mHt Y')
    let probMap : Ω → ProbabilityMeasure ℝ := fun ω ↦
      ⟨(condLaw P mHt Y' ω).map Neg.neg,
        (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance⟩
    have hprob : @Measurable Ω (ProbabilityMeasure ℝ) mHt _ probMap := hmap_meas.subtype_mk
    exact (Measure.measurable_quantile_probabilityMeasure.comp
      (hprob.prodMk (measurable_const (a := (⟨β, hβ⟩ : Set.Ioo (0 : ℝ) 1))))).stronglyMeasurable
  have hru_Z : ∀ {Z' : Ω → ℝ} (hZ' : Integrable Z' P) (tZ : Ω → ℝ)
      (htZ : ∀ ω, tZ ω = ((condLaw P mHt Z' ω).map Neg.neg).quantile β),
      ∀ᵐ ω ∂P,
        (1 - β) * tZ ω + ∫ z, max (-z - tZ ω) 0 ∂(condLaw P mHt Z' ω) =
          -∫ u in Set.Ioo (0 : ℝ) (1 - β), (condLaw P mHt Z' ω).quantile u := by
    intro Z' hZ' tZ htZ
    filter_upwards [condLaw_integrable_id_ae P hm hZ'] with ω hω
    let μ := condLaw P mHt Z' ω
    have hprob_neg : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hneg_int : Integrable id (μ.map Neg.neg) :=
      (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hω.neg
    have hru := rockafellarUryasevObj_valueAtRisk hneg_int hβ
    rw [rockafellarUryasevObj_apply, valueAtRisk_apply,
      integral_map measurable_neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      ← htZ ω] at hru
    have hmul : (1 - β) * (tZ ω + (1 - β)⁻¹ * ∫ z, max (-z - tZ ω) 0 ∂μ) =
        (1 - β) * expectedShortfall (μ.map Neg.neg) β := congrArg ((1 - β) * ·) hru
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h1β.ne', one_mul,
      ← neg_integral_quantile_Ioo_eq_expectedShortfall μ hβ] at hmul
    exact hmul
  have hru_X_ae := hru_Z hX' tX (fun _ ↦ rfl)
  have hru_Y_ae := hru_Z hY' tY (fun _ ↦ rfl)
  have hru_XY_ae : ∀ᵐ ω ∂P,
      (-∫ u in Set.Ioo (0 : ℝ) (1 - β), (condLaw P mHt (X' + Y') ω).quantile u) ≤
        (1 - β) * (tX ω + tY ω) +
          ∫ z, max (-z - (tX ω + tY ω)) 0 ∂(condLaw P mHt (X' + Y') ω) := by
    filter_upwards [condLaw_integrable_id_ae P hm (hX'.add hY')] with ω hω
    let μ := condLaw P mHt (X' + Y') ω
    have hprob_neg : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hneg_int : Integrable id (μ.map Neg.neg) :=
      (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hω.neg
    have hru := expectedShortfall_le_rockafellarUryasevObj hneg_int hβ (tX ω + tY ω)
    rw [rockafellarUryasevObj_apply,
      integral_map measurable_neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      at hru
    have hmul : (1 - β) * expectedShortfall (μ.map Neg.neg) β ≤
        (1 - β) * (tX ω + tY ω + (1 - β)⁻¹ * ∫ z, max (-z - (tX ω + tY ω)) 0 ∂μ) :=
      mul_le_mul_of_nonneg_left hru h1β.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h1β.ne', one_mul,
      ← neg_integral_quantile_Ioo_eq_expectedShortfall μ hβ] at hmul
    exact hmul
  have ht_bound : ∀ {Z' : Ω → ℝ} (hZ' : Integrable Z' P) (tZ : Ω → ℝ)
      (htZ_def : ∀ ω, tZ ω = ((condLaw P mHt Z' ω).map Neg.neg).quantile β)
      (htZ_sm : StronglyMeasurable[mHt] tZ), Integrable tZ P := by
    intro Z' hZ' tZ htZ_def htZ_sm
    have hbdd : ∀ᵐ ω ∂P, ‖tZ ω‖ ≤ (min β (1 - β))⁻¹ * P[fun ω' ↦ |Z' ω'| | mHt] ω := by
      filter_upwards [condLaw_integrable_id_ae P hm hZ',
        condLaw_integral_abs_ae_eq P hm hZ'] with ω hω_int hω_eq
      let μ := condLaw P mHt Z' ω
      let ν := μ.map Neg.neg
      have hprob_ν : IsProbabilityMeasure ν :=
        (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
      have hν_int : Integrable id ν :=
        (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hω_int.neg
      have hmin_pos : 0 < min β (1 - β) := lt_min hβ.1 h1β
      have habs_le : |ν.quantile β| ≤ (min β (1 - β))⁻¹ * ∫ z, |z| ∂ν := by
        rcases le_or_gt 0 (ν.quantile β) with hpos | hneg
        · rw [abs_of_nonneg hpos]
          have h1 := Measure.measureReal_Iio_quantile_le ν hβ.1
          have hcompl : ν.real (Set.Ici (ν.quantile β)) ≥ 1 - β := by
            have huniv : ν.real (Set.Iio (ν.quantile β)) +
                ν.real (Set.Ici (ν.quantile β)) = 1 := by
              rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
                Set.Iio_union_Ici, probReal_univ]
            linarith
          have hmarkov : ν.quantile β * ν.real (Set.Ici (ν.quantile β)) ≤ ∫ z, |z| ∂ν := by
            calc ν.quantile β * ν.real (Set.Ici (ν.quantile β))
                = ∫ _ in Set.Ici (ν.quantile β), ν.quantile β ∂ν := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ ∫ z in Set.Ici (ν.quantile β), |z| ∂ν :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                    hν_int.norm.integrableOn measurableSet_Ici fun z hz ↦
                      hz.trans (le_abs_self z)
              _ ≤ ∫ z, |z| ∂ν :=
                  setIntegral_le_integral hν_int.norm (ae_of_all ν fun _ ↦ abs_nonneg _)
          have hmin_le : min β (1 - β) ≤ ν.real (Set.Ici (ν.quantile β)) :=
            (min_le_right _ _).trans hcompl
          rw [le_inv_mul_iff₀ hmin_pos]
          calc min β (1 - β) * ν.quantile β
              ≤ ν.real (Set.Ici (ν.quantile β)) * ν.quantile β :=
                mul_le_mul_of_nonneg_right hmin_le hpos
            _ = ν.quantile β * ν.real (Set.Ici (ν.quantile β)) := mul_comm _ _
            _ ≤ ∫ z, |z| ∂ν := hmarkov
        · rw [abs_of_neg hneg]
          have h2 : β ≤ ν.real (Set.Iic (ν.quantile β)) := by
            rw [← cdf_eq_real]; exact Measure.le_cdf_quantile ν hβ.2
          have hmarkov : (-ν.quantile β) * ν.real (Set.Iic (ν.quantile β)) ≤ ∫ z, |z| ∂ν := by
            calc (-ν.quantile β) * ν.real (Set.Iic (ν.quantile β))
                = ∫ _ in Set.Iic (ν.quantile β), (-ν.quantile β) ∂ν := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ ∫ z in Set.Iic (ν.quantile β), |z| ∂ν :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
                    hν_int.norm.integrableOn measurableSet_Iic fun z hz ↦ by
                      have : -ν.quantile β ≤ -z := neg_le_neg hz
                      exact this.trans (neg_le_abs z)
              _ ≤ ∫ z, |z| ∂ν :=
                  setIntegral_le_integral hν_int.norm (ae_of_all ν fun _ ↦ abs_nonneg _)
          have hmin_le : min β (1 - β) ≤ ν.real (Set.Iic (ν.quantile β)) :=
            (min_le_left _ _).trans h2
          rw [le_inv_mul_iff₀ hmin_pos]
          calc min β (1 - β) * (-ν.quantile β)
              ≤ ν.real (Set.Iic (ν.quantile β)) * (-ν.quantile β) :=
                mul_le_mul_of_nonneg_right hmin_le (by linarith)
            _ = (-ν.quantile β) * ν.real (Set.Iic (ν.quantile β)) := mul_comm _ _
            _ ≤ ∫ z, |z| ∂ν := hmarkov
      have hint_ν : ∫ z, |z| ∂ν = ∫ z, |z| ∂μ := by
        rw [integral_map measurable_neg.aemeasurable continuous_abs.aestronglyMeasurable]
        simp [abs_neg]
      rw [Real.norm_eq_abs, ← hω_eq, htZ_def ω]
      simpa [μ, ν, hint_ν] using habs_le
    exact (integrable_condExp.const_mul (min β (1 - β))⁻¹).mono'
      (htZ_sm.mono hm).aestronglyMeasurable hbdd
  have htX_int : Integrable tX P := ht_bound hX' tX (fun _ ↦ rfl) htX_sm
  have htY_int : Integrable tY P := ht_bound hY' tY (fun _ ↦ rfl) htY_sm
  have hint_posPart : ∀ {W : Ω → ℝ} (hW : Integrable W P), Integrable (fun ω ↦ max (W ω) 0) P :=
    fun hW ↦ hW.sup (integrable_zero Ω ℝ P)
  let fX : Ω × ℝ → ℝ := fun p ↦ max (-p.2 - tX p.1) 0
  let fY : Ω × ℝ → ℝ := fun p ↦ max (-p.2 - tY p.1) 0
  let fXY : Ω × ℝ → ℝ := fun p ↦ max (-p.2 - (tX p.1 + tY p.1)) 0
  have hfX_meas := measurable_prod_max_neg_sub mHt htX_sm.measurable
  have hfY_meas := measurable_prod_max_neg_sub mHt htY_sm.measurable
  have hfXY_meas := measurable_prod_max_neg_sub mHt (htX_sm.add htY_sm).measurable
  have hdis_X := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
    (id_measurable_of_le hm) hX'_meas.aemeasurable hfX_meas.stronglyMeasurable
    (hint_posPart (hX'.neg.sub htX_int))
  have hdis_Y := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
    (id_measurable_of_le hm) hY'_meas.aemeasurable hfY_meas.stronglyMeasurable
    (hint_posPart (hY'.neg.sub htY_int))
  have hdis_XY := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
    (id_measurable_of_le hm) (hX'_meas.add hY'_meas).aemeasurable hfXY_meas.stronglyMeasurable
    (hint_posPart ((hX'.add hY').neg.sub (htX_int.add htY_int)))
  have hce_mono : P[fun ω ↦ fXY (ω, (X' + Y') ω) | mHt] ≤ᵐ[P]
      P[fun ω ↦ fX (ω, X' ω) + fY (ω, Y' ω) | mHt] := by
    refine condExp_mono (hint_posPart ((hX'.add hY').neg.sub (htX_int.add htY_int)))
      ((hint_posPart (hX'.neg.sub htX_int)).add (hint_posPart (hY'.neg.sub htY_int)))
      (ae_of_all P fun ω ↦ ?_)
    dsimp [fXY, fX, fY]
    have heq : -(X' ω + Y' ω) - (tX ω + tY ω) = (-X' ω - tX ω) + (-Y' ω - tY ω) := by ring
    rw [heq]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hce_add : P[fun ω ↦ fX (ω, X' ω) + fY (ω, Y' ω) | mHt] =ᵐ[P]
      P[fun ω ↦ fX (ω, X' ω) | mHt] + P[fun ω ↦ fY (ω, Y' ω) | mHt] :=
    condExp_add (hint_posPart (hX'.neg.sub htX_int)) (hint_posPart (hY'.neg.sub htY_int)) mHt
  filter_upwards [hru_X_ae, hru_Y_ae, hru_XY_ae, hdis_X, hdis_Y, hdis_XY,
    hce_mono, hce_add] with ω hX_eq hY_eq hXY_le h1 h2 h3 h4 h5
  have h4' : P[fun ω' ↦ fXY (ω', (X' + Y') ω') | mHt] ω ≤
      P[fun ω' ↦ fX (ω', X' ω') | mHt] ω + P[fun ω' ↦ fY (ω', Y' ω') | mHt] ω :=
    h4.trans_eq h5
  dsimp [condLaw] at hX_eq hY_eq hXY_le ⊢
  simp only [MeasurableSpace.comap_id, id_eq] at h1 h2 h3
  simp only [Pi.add_apply] at h3
  dsimp [fXY, fX, fY] at h4'
  rw [h3, h1, h2] at h4'
  linarith

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma integrable_max_sub_zero_of_integrable_id (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (r : ℝ) :
    Integrable (fun x : ℝ ↦ max (r - x) 0) μ := by
  have hcont : Continuous (fun x : ℝ ↦ max (r - x) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  refine ((integrable_const (|r|)).add hμ.norm).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using abs_sub r x))
    (add_nonneg (abs_nonneg r) (norm_nonneg x))

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Disintegration of $\mathbb{E}[(R - X)^+ \mid \mathcal{H}_t]$ against `condLaw P mHt X`
whenever `R` is $\mathcal{H}_t$-measurable and integrable (`X ∈ L¹(ℙ)`). -/
lemma condExp_max_sub_zero_ae_eq_integral_condLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {X R : Ω → ℝ}
    (hX : Integrable X P) (hR_meas : AEStronglyMeasurable[mHt] R P) (hR : Integrable R P) :
    P[fun ω' ↦ max (R ω' - X ω') 0 | mHt] =ᵐ[P]
      fun ω ↦ ∫ x, max (R ω - x) 0 ∂(condLaw P mHt X ω) := by
  obtain ⟨R', hR'_sm, hRR'⟩ := hR_meas
  obtain ⟨X', hX'_sm, hXX'⟩ := hX.aestronglyMeasurable
  have hR'_int : Integrable R' P := hR.congr hRR'
  have hX'_int : Integrable X' P := hX.congr hXX'
  let f : Ω × ℝ → ℝ := fun p ↦ max (R' p.1 - p.2) 0
  have hf_meas : @Measurable (Ω × ℝ) ℝ (@Prod.instMeasurableSpace Ω ℝ mHt Real.measurableSpace)
      Real.measurableSpace f :=
    ((hR'_sm.measurable.comp measurable_fst).sub measurable_snd).sup measurable_const
  have hf_int : Integrable (fun ω ↦ f (ω, X' ω)) P := (hR'_int.sub hX'_int).pos_part
  have hdis := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
    (id_measurable_of_le hm) hX'_sm.measurable.aemeasurable hf_meas.stronglyMeasurable hf_int
  simp only [MeasurableSpace.comap_id, id_eq] at hdis
  have hce_congr : P[fun ω' ↦ max (R ω' - X ω') 0 | mHt] =ᵐ[P] P[fun ω ↦ f (ω, X' ω) | mHt] := by
    refine condExp_congr_ae ?_
    filter_upwards [hRR', hXX'] with ω hRω hXω
    dsimp [f]
    rw [hRω, hXω]
  have hlaw_eq : condLaw P mHt X = condLaw P mHt X' := condLaw_congr_ae P mHt hXX'
  filter_upwards [hce_congr, hdis, hRR'] with ω hce hdis_ω hRω
  rw [hce, hdis_ω, hlaw_eq]
  simp only [condLaw, f, hRω]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Lemma 9 (general $L^0(\mathcal{H}_t)$ form via `condLaw`)**:
for any $X \in L^1(\mathbb{P})$, $\eta \ge 0$, and arbitrary random variables
$R_1, R_2 : \Omega \to \mathbb{R}$ with $R_1 \le R_2$ a.s. (requiring no integrability on
$R_1, R_2$),
$$R_1 - \frac{1}{1+\eta}\int (R_1(\omega) - x)^+\,
  \mathrm{d}\mathbb{P}(X \in \cdot \mid \mathcal{H}_t)(\omega)
  \le R_2 - \frac{1}{1+\eta}\int (R_2(\omega) - x)^+\,
  \mathrm{d}\mathbb{P}(X \in \cdot \mid \mathcal{H}_t)(\omega)
  \quad \text{a.s.}$$ -/
theorem monotone_costOfCapital_threshold_condLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {X R1 R2 : Ω → ℝ}
    (hX : Integrable X P) {η : ℝ} (hη : 0 ≤ η) (hle : R1 ≤ᵐ[P] R2) :
    (fun ω ↦ R1 ω - (1 / (1 + η)) * ∫ x, max (R1 ω - x) 0 ∂(condLaw P mHt X ω)) ≤ᵐ[P]
      (fun ω ↦ R2 ω - (1 / (1 + η)) * ∫ x, max (R2 ω - x) 0 ∂(condLaw P mHt X ω)) := by
  filter_upwards [condLaw_integrable_id_ae P hm hX, hle] with ω hμ_id hω
  let μ : Measure ℝ := condLaw P mHt X ω
  have hint1 : Integrable (fun x ↦ max (R1 ω - x) 0) μ :=
    integrable_max_sub_zero_of_integrable_id μ hμ_id (R1 ω)
  have hint2 : Integrable (fun x ↦ max (R2 ω - x) 0) μ :=
    integrable_max_sub_zero_of_integrable_id μ hμ_id (R2 ω)
  have hdiff_nonneg : ∀ x : ℝ, 0 ≤ max (R2 ω - x) 0 - max (R1 ω - x) 0 := fun x ↦
    sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hω x))
  have hdiff_le : ∀ x : ℝ, max (R2 ω - x) 0 - max (R1 ω - x) 0 ≤ R2 ω - R1 ω := by
    intro x
    rcases le_or_gt (R2 ω) x with h2 | h2
    · have h1 : R1 ω ≤ x := hω.trans h2
      simp [max_eq_right (sub_nonpos.mpr h2), max_eq_right (sub_nonpos.mpr h1), sub_nonneg.mpr hω]
    · rcases le_or_gt (R1 ω) x with h1 | h1
      · simp [max_eq_left (sub_nonneg.mpr h2.le), max_eq_right (sub_nonpos.mpr h1)]
        linarith
      · simp [max_eq_left (sub_nonneg.mpr h2.le), max_eq_left (sub_nonneg.mpr h1.le)]
  have hint_diff_nonneg : 0 ≤ (∫ x, max (R2 ω - x) 0 ∂μ) - ∫ x, max (R1 ω - x) 0 ∂μ := by
    rw [← integral_sub hint2 hint1]
    exact integral_nonneg hdiff_nonneg
  have hint_diff_le : (∫ x, max (R2 ω - x) 0 ∂μ) - ∫ x, max (R1 ω - x) 0 ∂μ ≤ R2 ω - R1 ω := by
    rw [← integral_sub hint2 hint1]
    calc ∫ x, (max (R2 ω - x) 0 - max (R1 ω - x) 0) ∂μ
        ≤ ∫ _ : ℝ, R2 ω - R1 ω ∂μ :=
          integral_mono (hint2.sub hint1) (integrable_const _) hdiff_le
      _ = R2 ω - R1 ω := by
          rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_mul]
  have hcoeff_le_one : 1 / (1 + η) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hscaled : (1 / (1 + η)) * ((∫ x, max (R2 ω - x) 0 ∂μ) - ∫ x, max (R1 ω - x) 0 ∂μ) ≤
      R2 ω - R1 ω :=
    calc (1 / (1 + η)) * ((∫ x, max (R2 ω - x) 0 ∂μ) - ∫ x, max (R1 ω - x) 0 ∂μ)
        ≤ 1 * ((∫ x, max (R2 ω - x) 0 ∂μ) - ∫ x, max (R1 ω - x) 0 ∂μ) :=
          mul_le_mul_of_nonneg_right hcoeff_le_one hint_diff_nonneg
      _ = (∫ x, max (R2 ω - x) 0 ∂μ) - ∫ x, max (R1 ω - x) 0 ∂μ := one_mul _
      _ ≤ R2 ω - R1 ω := hint_diff_le
  dsimp [μ] at hscaled
  linarith

end CondQuantiles

end Papers.arxiv_2101_10947
