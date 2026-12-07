module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11512.AsymptoticEquivalence
public import Papers.arxiv_2112_11512.SpatialChannelLaws
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Gaussian Channel Moments, Process Prefix Bridges & Integrability

Process-prefix composite channel gains, measure-preserving projections from multi-user product and
projective-limit laws onto single-user Gaussian laws, Proposition 1 and Corollary 1 on `fadingLaw`
and `fadingProcessLaw`, exact composite-gain expectations $\mathbb{E}[H_u]$, and rate/SINR
integrability lemmas for Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`).

## Main declarations

* `processGainT`, `processGainR`: $N$-element prefix composite channel gains on
  `TwoUserProcessSample`.
* `prop1_fadingLaw_envelope_corr`, `prop1_fadingLaw_envelope_corr_of_ne`,
  `cor1_fadingLaw_envelope_corr_bounds`, `prop1_fadingProcessLaw_envelope_corr`: Proposition 1 and
  Corollary 1 on `fadingLaw` and `fadingProcessLaw`.
* `integral_compositeGain_singleUserGaussianLaw`, `integral_twoUserLaw_gainT`,
  `integral_twoUserLaw_gainR`, `integral_uncorrTwoUserLaw_gainT`,
  `integral_fourUserLaw_gainTPrime`, `integral_fourUserLaw_gainRPrime`,
  `integral_fourUserLaw_gainR`, `integral_twoUserProcessLaw_gainT`,
  `integral_twoUserProcessLaw_gainR`, `integral_uncorrTwoUserProcessLaw_gainT`: exact
  composite-gain expectations across the finite-$N$ and infinite-horizon Gaussian product laws.
* `mp_twoUser_pair`, `mp_fourUser_slots`, `mp_process_twoUser`, `mp_process_uncorrTwoUser`,
  `process_rateT_eq`, `process_rateR_eq`, `process_omaRateT_eq`, `process_omaRateR_eq`,
  `process_prob_hardening_eq`, `integrable_logb_postSNR_T`, `integrable_sinr_pair`: cross-module
  measure-preserving bridges and integrability lemmas.

## Source correspondence

* `irs.tex`: Section III-A Proposition 1 (`\label{prop1}`, Eq. (27))
  and Corollary 1 (`\label{corr11}`, Eq. (28)); Appendix C expected composite channel gain formulas.

## Formalization Notes

None (for Corollary 2, Eq. (17b), Section II-B.4, and Remark 6 errata, see
`GaussianChannelRates.lean`, `SystemModel.lean`, `UniformPhaseAsymptotics.lean`, and `README.md`
(`## Formalization Notes`)).
-/

public section
noncomputable section

namespace Papers.arxiv_2112_11512

open MeasureTheory ProbabilityTheory Real Complex Matrix Filter Set TauCeti.Probability
open scoped Topology Real Matrix ComplexConjugate ComplexOrder Papers.arxiv_2112_11512

/-! ### Process Gains, Measure-Preserving Bridges & Integrability -/

/-- Transmitting user $T$'s $N$-element prefix composite channel gain on `TwoUserProcessSample`. -/
def processGainT (N : ℕ) (ω : TwoUserProcessSample) : ℝ :=
  twoUserGainT (twoUserProcessPrefix N ω)

/-- Reflecting user $R$'s $N$-element prefix composite channel gain on `TwoUserProcessSample`. -/
def processGainR (N : ℕ) (ω : TwoUserProcessSample) : ℝ :=
  twoUserGainR (twoUserProcessPrefix N ω)

@[simp, grind =] theorem processGainT_apply (N : ℕ) (ω : TwoUserProcessSample) :
    processGainT N ω = twoUserGainT (twoUserProcessPrefix N ω) := by rfl

@[simp, grind =] theorem processGainR_apply (N : ℕ) (ω : TwoUserProcessSample) :
    processGainR N ω = twoUserGainR (twoUserProcessPrefix N ω) := by rfl

theorem continuous_compositeGain_proj {Ω : Type*} [TopologicalSpace Ω] {N : ℕ}
    {u h : Ω → Fin N → ℂ} {phi : Ω → Fin N → ℝ}
    (hu : Continuous u) (hh : Continuous h) (hphi : Continuous phi) :
    Continuous (fun ω ↦ compositeGain (u ω) (h ω) (phi ω)) := by
  simp_rw [compositeGain_def]; fun_prop

theorem continuous_singleUserCompositeGain (N : ℕ) :
    Continuous (fun p : SingleUserSample N ↦ compositeGain p.1 p.2.1 p.2.2) :=
  continuous_compositeGain_proj continuous_fst continuous_snd.fst continuous_snd.snd

theorem continuous_twoUserGainT (N : ℕ) : Continuous (twoUserGainT (N := N)) := by
  rw [show twoUserGainT (N := N) = fun ω ↦ compositeGain ω.2.1 ω.1 ω.2.2.2.1
    from funext twoUserGainT_apply]
  exact continuous_compositeGain_proj (by fun_prop) (by fun_prop) (by fun_prop)

theorem continuous_twoUserGainR (N : ℕ) : Continuous (twoUserGainR (N := N)) := by
  rw [show twoUserGainR (N := N) = fun ω ↦ compositeGain ω.2.2.1 ω.1 ω.2.2.2.2
    from funext twoUserGainR_apply]
  exact continuous_compositeGain_proj (by fun_prop) (by fun_prop) (by fun_prop)

theorem continuous_twoUserProcessPrefix (N : ℕ) : Continuous (twoUserProcessPrefix N) := by
  rw [show twoUserProcessPrefix N = fun ω : TwoUserProcessSample ↦
      (fun n ↦ ω.1 n.val, fun n ↦ ω.2.1 n.val, fun n ↦ ω.2.2.1 n.val,
        fun n ↦ ω.2.2.2.1 n.val, fun n ↦ ω.2.2.2.2 n.val)
    from funext (twoUserProcessPrefix_apply N)]
  have cp {X : Type} [TopologicalSpace X] {f : TwoUserProcessSample → ℕ → X}
      (hf : Continuous f) : Continuous fun ω ↦ fun n : Fin N ↦ f ω n.val :=
    continuous_pi fun n ↦ (continuous_apply n.val).comp hf
  exact (cp continuous_fst).prodMk ((cp (continuous_fst.comp continuous_snd)).prodMk
    ((cp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
    ((cp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prodMk
    (cp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))

theorem mp_extract_triple {α₁ β α₂ α₃ : Type*} [MeasurableSpace α₁] [MeasurableSpace β]
    [MeasurableSpace α₂] [MeasurableSpace α₃] {μ₁ : Measure α₁} {μ_β : Measure β}
    {μ₂ : Measure α₂} {μ₃ : Measure α₃} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ_β]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] {f : β → α₂ × α₃}
    (hf : MeasurePreserving f μ_β (μ₂.prod μ₃)) :
    MeasurePreserving (fun p : α₁ × β ↦ ((f p.2).1, (p.1, (f p.2).2)))
      (μ₁.prod μ_β) (μ₂.prod (μ₁.prod μ₃)) :=
  ((measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id μ₃)).comp (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm)).comp
    ((MeasurePreserving.id μ₁).prod hf)

theorem mp_twoUser_pair {α₁ α₂ γ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace γ] (μ : Measure α₁) (ν₁ : Measure α₂) (ν₂ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun ω : α₁ × α₁ × α₁ × α₂ × γ ↦ (ω.2.1, (ω.1, ω.2.2.2.1)))
      (μ.prod (μ.prod (μ.prod (ν₁.prod ν₂)))) (μ.prod (μ.prod ν₁)) ∧
    MeasurePreserving (fun ω : α₁ × α₁ × α₁ × α₂ × γ ↦ (ω.2.2.1, (ω.1, ω.2.2.2.2)))
      (μ.prod (μ.prod (μ.prod (ν₁.prod ν₂)))) (μ.prod (μ.prod ν₂)) :=
  ⟨mp_extract_triple ((MeasurePreserving.id _).prod
    (measurePreserving_fst.comp measurePreserving_snd)),
   mp_extract_triple (((MeasurePreserving.id _).prod measurePreserving_snd).comp
    measurePreserving_snd)⟩

theorem mp_fourUser_slots {α β γ δ η : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace η] (μ : Measure α) (ν₁ : Measure β)
    (ν₂ : Measure γ) (ν₃ : Measure δ) (ν₄ : Measure η) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃]
    [IsProbabilityMeasure ν₄] :
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦
      (ω.2.2.1, (ω.1, ω.2.2.2.2.2.2.1))) (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod
        (ν₂.prod (ν₃.prod ν₄)))))))) (μ.prod (μ.prod ν₂)) ∧
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦
      (ω.2.2.2.1, (ω.1, ω.2.2.2.2.2.2.2.1))) (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod
        (ν₂.prod (ν₃.prod ν₄)))))))) (μ.prod (μ.prod ν₃)) ∧
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦
      (ω.2.2.2.2.1, (ω.1, ω.2.2.2.2.2.2.2.2))) (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod
        (ν₂.prod (ν₃.prod ν₄)))))))) (μ.prod (μ.prod ν₄)) :=
  ⟨mp_extract_triple (((MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := ν₂)).comp
      ((measurePreserving_snd (μ := ν₁)).comp ((measurePreserving_snd (μ := μ)).comp
        (measurePreserving_snd (μ := μ)))))).comp (measurePreserving_snd (μ := μ))),
    mp_extract_triple ((((MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := ν₃)).comp
      ((measurePreserving_snd (μ := ν₂)).comp ((measurePreserving_snd (μ := ν₁)).comp
        (measurePreserving_snd (μ := μ)))))).comp (measurePreserving_snd (μ := μ))).comp
      (measurePreserving_snd (μ := μ))),
    mp_extract_triple (((((MeasurePreserving.id μ).prod ((measurePreserving_snd (μ := ν₃)).comp
      ((measurePreserving_snd (μ := ν₂)).comp (measurePreserving_snd (μ := ν₁))))).comp
        (measurePreserving_snd (μ := μ))).comp (measurePreserving_snd (μ := μ))).comp
      (measurePreserving_snd (μ := μ)))⟩

theorem mp_process_twoUser (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    MeasurePreserving (twoUserProcessPrefix N) (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r)
      (twoUserLaw N_h l w l_0 lam ν_t ν_r N) :=
  ⟨(continuous_twoUserProcessPrefix N).measurable,
    map_twoUserProcessPrefix_twoUserProcessLaw N_h l w l_0 lam ν_t ν_r N⟩

theorem mp_process_uncorrTwoUser (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    MeasurePreserving (twoUserProcessPrefix N) (uncorrTwoUserProcessLaw ν_t ν_r)
      (uncorrTwoUserLaw ν_t ν_r N) :=
  ⟨(continuous_twoUserProcessPrefix N).measurable,
    map_twoUserProcessPrefix_uncorrTwoUserProcessLaw ν_t ν_r N⟩

theorem integral_processPrefix {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)}
    (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n)
    {φ : TwoUserSample N → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (twoUserProcessPrefix N ω) ∂μ_p = ∫ ω, φ ω ∂μ_n := by
  rw [← integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable, hmp.map_eq]

theorem process_rateT_eq {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)}
    (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n) (gamma_0 q_t eta_t α : ℝ) :
    rateT μ_p gamma_0 q_t eta_t α (processGainT N) =
      rateT μ_n gamma_0 q_t eta_t α twoUserGainT := by
  simp only [rateT_def, processGainT_apply]
  refine integral_processPrefix hmp
    (φ := fun ω ↦ Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α (twoUserGainT ω))) ?_
  have := (continuous_twoUserGainT N).measurable
  simp only [postSNR_T_def, Real.logb]; fun_prop

theorem process_rateR_eq {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)}
    (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n)
    (P q_t q_r eta_t eta_r α β sigma_0_sq : ℝ) :
    rateR μ_p P q_t q_r eta_t eta_r α β sigma_0_sq (processGainT N) (processGainR N) =
      rateR μ_n P q_t q_r eta_t eta_r α β sigma_0_sq twoUserGainT twoUserGainR := by
  simp only [rateR_def, processGainT_apply, processGainR_apply]
  refine integral_processPrefix hmp (φ := fun ω ↦ min
    (Real.logb 2 (1 + postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (twoUserGainT ω)))
    (Real.logb 2 (1 + postSINR_R P q_t q_r eta_r β sigma_0_sq (twoUserGainR ω)))) ?_
  have := (continuous_twoUserGainT N).measurable; have := (continuous_twoUserGainR N).measurable
  simp only [postSINR_TtoR_def, postSINR_R_def, Real.logb]; fun_prop

private theorem process_omaRate_eq {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)} (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n)
    {H : TwoUserProcessSample → ℝ} {g : TwoUserSample N → ℝ} (hg : Measurable g)
    (hH : ∀ ω, H ω = g (twoUserProcessPrefix N ω)) (gamma_0 eta_u : ℝ) :
    omaRate μ_p gamma_0 eta_u H = omaRate μ_n gamma_0 eta_u g := by
  simp only [omaRate_def, funext hH]
  rw [integral_processPrefix hmp (φ := fun ω ↦ Real.logb 2 (1 + omaSNR gamma_0 eta_u (g ω)))
    (by simp only [omaSNR_def, Real.logb]; fun_prop)]

theorem process_omaRateT_eq {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)} (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n)
    (gamma_0 eta_t : ℝ) :
    omaRate μ_p gamma_0 eta_t (processGainT N) = omaRate μ_n gamma_0 eta_t twoUserGainT :=
  process_omaRate_eq hmp (continuous_twoUserGainT N).measurable (processGainT_apply N) _ _

theorem process_omaRateR_eq {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)} (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n)
    (gamma_0 eta_r : ℝ) :
    omaRate μ_p gamma_0 eta_r (processGainR N) = omaRate μ_n gamma_0 eta_r twoUserGainR :=
  process_omaRate_eq hmp (continuous_twoUserGainR N).measurable (processGainR_apply N) _ _

theorem process_prob_hardening_eq {N : ℕ} {μ_p : Measure TwoUserProcessSample}
    {μ_n : Measure (TwoUserSample N)}
    (hmp : MeasurePreserving (twoUserProcessPrefix N) μ_p μ_n) (δ c : ℝ) :
    μ_p {ω | δ ≤ |(1 / (N : ℝ) ^ 2) * processGainT N ω - c|} =
      μ_n {ω | δ ≤ |(1 / (N : ℝ) ^ 2) * twoUserGainT ω - c|} := by
  have hm : MeasurableSet {ω : TwoUserSample N | δ ≤ |(1 / (N : ℝ) ^ 2) * twoUserGainT ω - c|} :=
    (isClosed_le continuous_const ((continuous_const.mul
      (continuous_twoUserGainT N)).sub continuous_const).abs).measurableSet
  simp only [processGainT_apply]
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hm]; rfl

/-! ### Proposition 1, Corollary 1, and Exact Composite-Gain Expectations -/

/-- **Proposition 1 on `fadingLaw`**: for any planar rectangular IOS correlation parameters,
$\mathbb{E}[|w_m||w_n|] = f([\mathbf{R}]_{m,n}^2)$ under $\mathcal{CN}(\mathbf{0}_N, \mathbf{R})$.
-/
theorem prop1_fadingLaw_envelope_corr (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (m n : Fin N) :
    ∫ z : Fin N → ℂ, ‖z m‖ * ‖z n‖ ∂fadingLaw N_h l w l_0 lam N =
      envelopeCorr (spatialCorrMatrix N_h l w l_0 lam N m n ^ 2) := by
  have hdiag : ∀ k : Fin N, spatialCorrMatrixComplex N_h l w l_0 lam N k k = 1 := fun k ↦ by simp
  rw [fadingLaw_def, prop1_envelope_corr (posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N)
    hdiag m n]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Proposition 1 (elliptic integral form) on `fadingLaw`**: for $l, w, \lambda > 0$ and
distinct elements $m \ne n$, $\mathbb{E}[|w_m||w_n|] =
\frac{R_{m,n}^2 - 1}{2} K_{\mathrm{param}}(R_{m,n}^2) + E_{\mathrm{param}}(R_{m,n}^2)$. -/
theorem prop1_fadingLaw_envelope_corr_of_ne {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) {m n : Fin N} (hmn : m ≠ n) :
    let R_mn := spatialCorrMatrix N_h l w l_0 lam N m n
    ∫ z : Fin N → ℂ, ‖z m‖ * ‖z n‖ ∂fadingLaw N_h l w l_0 lam N =
      (R_mn ^ 2 / 2 - 1 / 2) * ellipticKParam (R_mn ^ 2) + ellipticEParam (R_mn ^ 2) := by
  intro R_mn
  have hlt : |R_mn| < 1 := abs_spatialCorrMatrix_lt_one_of_ne l_0 hl hw hlam hmn
  rw [prop1_fadingLaw_envelope_corr, envelopeCorr_of_lt_one ((sq_lt_one_iff_abs_lt_one _).mpr hlt)]

/-- **Corollary 1 on `fadingLaw`**: $\frac{\pi}{4} \le \mathbb{E}[|w_m||w_n|] \le 1$. -/
theorem cor1_fadingLaw_envelope_corr_bounds (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (m n : Fin N) :
    Real.pi / 4 ≤ ∫ z : Fin N → ℂ, ‖z m‖ * ‖z n‖ ∂fadingLaw N_h l w l_0 lam N ∧
    ∫ z : Fin N → ℂ, ‖z m‖ * ‖z n‖ ∂fadingLaw N_h l w l_0 lam N ≤ 1 := by
  have hdiag : ∀ k : Fin N, spatialCorrMatrixComplex N_h l w l_0 lam N k k = 1 := fun k ↦ by simp
  rw [fadingLaw_def]
  exact cor1_envelope_corr_bounds (posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N) hdiag m n

/-- **Proposition 1 on `fadingProcessLaw`**: for all $m, n \in \mathbb{N}$,
$\mathbb{E}[|w_m||w_n|] = f([\mathbf{R}]_{m+1, n+1}^2)$ under the infinite-horizon fading process
`fadingProcessLaw`. -/
theorem prop1_fadingProcessLaw_envelope_corr (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) :
    ∫ z : ℕ → ℂ, ‖z m‖ * ‖z n‖ ∂fadingProcessLaw N_h l w l_0 lam =
      envelopeCorr (spatialCorrEntry N_h l w l_0 lam (m + 1) (n + 1) ^ 2) := by
  let N := max m n + 1
  have hm_pref : Measurable (fun z : ℕ → ℂ ↦ fun k : Fin N ↦ z k.val) :=
    (continuous_pi fun k : Fin N ↦ continuous_apply k.val).measurable
  rw [← integral_map (φ := fun z : ℕ → ℂ ↦ fun k : Fin N ↦ z k.val) hm_pref.aemeasurable
      (f := fun w : Fin N → ℂ ↦ ‖w ⟨m, by omega⟩‖ * ‖w ⟨n, by omega⟩‖) (by fun_prop),
    map_prefix_fadingProcessLaw_eq_fadingLaw, prop1_fadingLaw_envelope_corr,
    spatialCorrMatrix_apply]

/-- Exact expected composite gain $\mathbb{E}[H_u] =
\mathrm{expectedCompositeGain}(\bar{\mathbf{R}}, \epsilon_u)$ on `singleUserGaussianLaw`. -/
theorem integral_compositeGain_singleUserGaussianLaw (N_h : ℕ) (l w l_0 lam : ℝ)
    {ν : Measure ℝ} {ε_u : ℝ} (hν : IsSymmetricPhaseMeasure ν ε_u) (N : ℕ) :
    let C := spatialCorrMatrixComplex N_h l w l_0 lam N
    let R := spatialCorrMatrix N_h l w l_0 lam N
    ∫ p : SingleUserSample N, compositeGain p.1 p.2.1 p.2.2
      ∂singleUserGaussianLaw C C (phaseVecLaw ν N) =
      expectedCompositeGain (envelopeCorrMatrix R) ε_u := by
  have := hν.toIsProbabilityMeasure
  simpa only [spatialCorrMatrixComplex_def] using
    integral_compositeGain_prod_properComplexGaussian
      (isSymm_spatialCorrMatrix N_h l w l_0 lam N)
      (by simpa [← spatialCorrMatrixComplex_def] using
        posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N)
      (spatialCorrMatrix_self N_h l w l_0 lam N) (phaseVecLaw ν N) ε_u
      (fun n i _ ↦ integrable_cos_mul_cos_phaseVecLaw ν n i)
      (fun n i hi ↦ integral_cos_mul_cos_phaseVecLaw hν (Finset.ne_of_mem_erase hi).symm)
      (fun n i _ ↦ integrable_sin_mul_sin_phaseVecLaw ν n i)
      (fun n i hi ↦ integral_sin_mul_sin_phaseVecLaw hν (Finset.ne_of_mem_erase hi).symm)

theorem integral_singleUser_of_mp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N_h N : ℕ} {l w l_0 lam : ℝ} {ν : Measure ℝ} {ε_u : ℝ}
    (hν : IsSymmetricPhaseMeasure ν ε_u) (f : Ω → SingleUserSample N)
    (hmp : MeasurePreserving f μ (singleUserGaussianLaw
      (spatialCorrMatrixComplex N_h l w l_0 lam N)
      (spatialCorrMatrixComplex N_h l w l_0 lam N) (phaseVecLaw ν N))) :
    ∫ ω, compositeGain (f ω).1 (f ω).2.1 (f ω).2.2 ∂μ =
      expectedCompositeGain (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_u := by
  rw [← integral_map hmp.measurable.aemeasurable
      (continuous_singleUserCompositeGain N).aestronglyMeasurable, hmp.map_eq]
  exact integral_compositeGain_singleUserGaussianLaw N_h l w l_0 lam hν N

/-- Exact expectation $\mathbb{E}[H_t]$ under `twoUserLaw`. -/
theorem integral_twoUserLaw_gainT (N_h : ℕ) (l w l_0 lam : ℝ) {ν_t ν_r : Measure ℝ}
    {ε_t : ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] (N : ℕ) :
    ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N =
      expectedCompositeGain (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_t := by
  have := hν_t.toIsProbabilityMeasure; simp only [twoUserGainT_apply]
  exact integral_singleUser_of_mp (twoUserLaw N_h l w l_0 lam ν_t ν_r N) hν_t
    (fun ω ↦ (ω.2.1, (ω.1, ω.2.2.2.1)))
    (by rw [twoUserLaw_def, fadingLaw_def]; exact (mp_twoUser_pair _ _ _).1)

/-- Exact expectation $\mathbb{E}[H_r]$ under `twoUserLaw`. -/
theorem integral_twoUserLaw_gainR (N_h : ℕ) (l w l_0 lam : ℝ) {ν_t ν_r : Measure ℝ}
    {ε_r : ℝ} [IsProbabilityMeasure ν_t] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) (N : ℕ) :
    ∫ ω, twoUserGainR ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N =
      expectedCompositeGain (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_r := by
  have := hν_r.toIsProbabilityMeasure; simp only [twoUserGainR_apply]
  exact integral_singleUser_of_mp (twoUserLaw N_h l w l_0 lam ν_t ν_r N) hν_r
    (fun ω ↦ (ω.2.2.1, (ω.1, ω.2.2.2.2)))
    (by rw [twoUserLaw_def, fadingLaw_def]; exact (mp_twoUser_pair _ _ _).2)

/-- Exact expectation $\mathbb{E}[H_{t, u}]$ under `uncorrTwoUserLaw`. -/
theorem integral_uncorrTwoUserLaw_gainT {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] (N : ℕ) :
    ∫ ω, twoUserGainT ω ∂uncorrTwoUserLaw ν_t ν_r N =
      expectedCompositeGain (uncorrEnvelopeCorrMatrix N) ε_t := by
  rw [uncorrTwoUserLaw_eq_twoUserLaw, integral_twoUserLaw_gainT 1 1 (1 / 2) 0 1 hν_t N,
    uncorrEnvelopeCorrMatrix_def, spatialCorrMatrix_linear_halfWavelength_eq_one 1 0 zero_lt_one N]

/-- Exact expectation $\mathbb{E}[H_{t'}] = N$ under `fourUserLaw`. -/
theorem integral_fourUserLaw_gainTPrime (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    ∫ ω, fourUserGainTPrime ω ∂fourUserLaw N_h l w l_0 lam ν_t ν_r N = (N : ℝ) := by
  simp only [fourUserGainTPrime_apply]
  rw [← expectedCompositeGain_zero (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N))]
  exact integral_singleUser_of_mp (fourUserLaw N_h l w l_0 lam ν_t ν_r N)
    isSymmetricPhaseMeasure_uniform (fun ω ↦ (ω.2.2.2.1, (ω.1, ω.2.2.2.2.2.2.2.1)))
    (by rw [fourUserLaw_def, fadingLaw_def]; exact (mp_fourUser_slots _ _ _ _ _).2.1)

/-- Exact expectation $\mathbb{E}[H_{r'}] = N$ under `fourUserLaw`. -/
theorem integral_fourUserLaw_gainRPrime (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    ∫ ω, fourUserGainRPrime ω ∂fourUserLaw N_h l w l_0 lam ν_t ν_r N = (N : ℝ) := by
  simp only [fourUserGainRPrime_apply]
  rw [← expectedCompositeGain_zero (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N))]
  exact integral_singleUser_of_mp (fourUserLaw N_h l w l_0 lam ν_t ν_r N)
    isSymmetricPhaseMeasure_uniform (fun ω ↦ (ω.2.2.2.2.1, (ω.1, ω.2.2.2.2.2.2.2.2)))
    (by rw [fourUserLaw_def, fadingLaw_def]; exact (mp_fourUser_slots _ _ _ _ _).2.2)

/-- Exact expectation $\mathbb{E}[H_r]$ under `fourUserLaw`. -/
theorem integral_fourUserLaw_gainR (N_h : ℕ) (l w l_0 lam : ℝ) {ν_t ν_r : Measure ℝ}
    {ε_r : ℝ} [IsProbabilityMeasure ν_t] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) (N : ℕ) :
    ∫ ω, fourUserGainR ω ∂fourUserLaw N_h l w l_0 lam ν_t ν_r N =
      expectedCompositeGain (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_r := by
  have := hν_r.toIsProbabilityMeasure; simp only [fourUserGainR_apply]
  exact integral_singleUser_of_mp (fourUserLaw N_h l w l_0 lam ν_t ν_r N) hν_r
    (fun ω ↦ (ω.2.2.1, (ω.1, ω.2.2.2.2.2.2.1)))
    (by rw [fourUserLaw_def, fadingLaw_def]; exact (mp_fourUser_slots _ _ _ _ _).1)

/-- Exact expectation $\mathbb{E}[H_t]$ under `twoUserProcessLaw`. -/
theorem integral_twoUserProcessLaw_gainT (N_h : ℕ) (l w l_0 lam : ℝ) {ν_t ν_r : Measure ℝ}
    {ε_t : ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] (N : ℕ) :
    ∫ ω, processGainT N ω ∂twoUserProcessLaw N_h l w l_0 lam ν_t ν_r =
      expectedCompositeGain (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_t := by
  simp only [processGainT_apply]
  rw [integral_processPrefix (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N)
    (continuous_twoUserGainT N).measurable, integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N]

/-- Exact expectation $\mathbb{E}[H_r]$ under `twoUserProcessLaw`. -/
theorem integral_twoUserProcessLaw_gainR (N_h : ℕ) (l w l_0 lam : ℝ) {ν_t ν_r : Measure ℝ}
    {ε_r : ℝ} [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r]
    (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) (N : ℕ) :
    ∫ ω, processGainR N ω ∂twoUserProcessLaw N_h l w l_0 lam ν_t ν_r =
      expectedCompositeGain (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_r := by
  simp only [processGainR_apply]
  rw [integral_processPrefix (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N)
    (continuous_twoUserGainR N).measurable, integral_twoUserLaw_gainR N_h l w l_0 lam hν_r N]

/-- Exact expectation $\mathbb{E}[H_{t, u}]$ under `uncorrTwoUserProcessLaw`. -/
theorem integral_uncorrTwoUserProcessLaw_gainT {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] (N : ℕ) :
    ∫ ω, processGainT N ω ∂uncorrTwoUserProcessLaw ν_t ν_r =
      expectedCompositeGain (uncorrEnvelopeCorrMatrix N) ε_t := by
  simp only [processGainT_apply]
  rw [integral_processPrefix (mp_process_uncorrTwoUser ν_t ν_r N)
    (continuous_twoUserGainT N).measurable, integral_uncorrTwoUserLaw_gainT hν_t N]

/-! ### Gain Nonnegativity & Rate/SINR Integrability -/

theorem twoUserGainT_nonneg {N : ℕ} (ω : TwoUserSample N) : 0 ≤ twoUserGainT ω :=
  twoUserGainT_apply ω ▸ compositeGain_nonneg _ _ _

theorem twoUserGainR_nonneg {N : ℕ} (ω : TwoUserSample N) : 0 ≤ twoUserGainR ω :=
  twoUserGainR_apply ω ▸ compositeGain_nonneg _ _ _

theorem fourUserGainT_nonneg {N : ℕ} (ω : FourUserSample N) : 0 ≤ fourUserGainT ω :=
  fourUserGainT_apply ω ▸ compositeGain_nonneg _ _ _

theorem fourUserGainR_nonneg {N : ℕ} (ω : FourUserSample N) : 0 ≤ fourUserGainR ω :=
  fourUserGainR_apply ω ▸ compositeGain_nonneg _ _ _

theorem fourUserGainTPrime_nonneg {N : ℕ} (ω : FourUserSample N) : 0 ≤ fourUserGainTPrime ω :=
  fourUserGainTPrime_apply ω ▸ compositeGain_nonneg _ _ _

theorem fourUserGainRPrime_nonneg {N : ℕ} (ω : FourUserSample N) : 0 ≤ fourUserGainRPrime ω :=
  fourUserGainRPrime_apply ω ▸ compositeGain_nonneg _ _ _

theorem integrable_logb_postSNR_T {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {gamma_0 q_t eta_t α : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    {H : Ω → ℝ} (hH_int : Integrable H μ) (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H ω) :
    Integrable (fun ω ↦ Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α (H ω))) μ := by
  simpa only [postSNR_T_def] using
    integrable_logb_one_add (c := gamma_0 * q_t ^ 2 * eta_t * α ^ 2) (by positivity) hH_int hH_nn

theorem integrable_sinr_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq : ℝ}
    (hP : 0 ≤ P) (heta : 0 ≤ eta_u) (hq_sig : 0 ≤ q_sig_sq) (hq_int : 0 ≤ q_int_sq)
    (hσ : 0 < sigma_0_sq) {H : Ω → ℝ} (hH_int : Integrable H μ) (hH_nn : ∀ ω, 0 ≤ H ω) :
    Integrable (fun ω ↦ multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H ω)) μ ∧
    Integrable (fun ω ↦ Real.logb 2
      (1 + multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H ω))) μ := by
  have hb (ω : Ω) : 0 ≤ multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H ω) ∧
      multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H ω) ≤
        (P * eta_u * coeff_u ^ 2 * q_sig_sq / sigma_0_sq) * H ω := by
    have hω := hH_nn ω; rw [multiUserSINR_raw_def]
    have hden : sigma_0_sq ≤ P * eta_u * coeff_u ^ 2 * H ω * q_int_sq + sigma_0_sq :=
      le_add_of_nonneg_left (by positivity)
    refine ⟨by positivity, ?_⟩
    rw [show (P * eta_u * coeff_u ^ 2 * q_sig_sq / sigma_0_sq) * H ω =
        (P * eta_u * coeff_u ^ 2 * H ω * q_sig_sq) / sigma_0_sq by ring]
    exact div_le_div_of_nonneg_left (by positivity) hσ hden
  have hm : Measurable fun x : ℝ ↦
      multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq x := by
    simp only [multiUserSINR_raw_def]; fun_prop
  refine ⟨(hH_int.const_mul (P * eta_u * coeff_u ^ 2 * q_sig_sq / sigma_0_sq)).mono'
      (hm.comp_aemeasurable hH_int.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ ?_),
    (integrable_logb_one_add (c := P * eta_u * coeff_u ^ 2 * q_sig_sq / sigma_0_sq)
        (by positivity) hH_int (.of_forall hH_nn)).mono'
      (((Real.measurable_log.div_const _).comp (measurable_const.add hm)).comp_aemeasurable
        hH_int.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2
  · rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith [(hb ω).1]))]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith [(hb ω).1]) (by linarith [(hb ω).2])

end Papers.arxiv_2112_11512
