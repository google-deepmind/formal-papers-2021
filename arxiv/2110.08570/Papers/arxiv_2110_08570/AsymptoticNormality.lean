module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ocran, R. Minkah, K. Doku-Amponsah, "A
   Reduced-Bias Weighted least square estimation of the Extreme Value Index", arXiv:2110.08570
   (v1), https://arxiv.org/abs/2110.08570. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08570.ExpRegressionNormality
public import Papers.arxiv_2110_08570.TailQuantileSpacing
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Quantile.Map

/-! # Asymptotic Normality of the Reduced-Bias WLS EVI Estimator

This module formalizes Theorem 1 (``, equation `(E18)`) of Ocran, Minkah, and
Doku-Amponsah, *A Reduced-bias weighted least squares estimation of the Extreme Value Index*
(`arXiv:2110.08570v2`), on sample weighted log-spacings `weightedLogSpacing` under `(E4) + (E10)`
with $k_n \to \infty$ and $k_n / n \to 0$, together with `(E2) + (E10)` transfer theorems and an
unconditional shifted-Pareto non-vacuity witness under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2110_08570`)

- `tendstoInDistribution_wlsEviEst_of_random_consistent_rho`,
  `tendstoInDistribution_hillScale_wlsEviEst_of_random_consistent_rho`,
  `tendstoInDistribution_wlsEviEst_of_consistent_rho`,
  `tendstoInDistribution_hillScale_wlsEviEst_of_consistent_rho`:
  Theorem 1 (``) and Hill-scaled corollaries on `weightedLogSpacing` under
  `(E4) + (E10)`.
- `tendstoInDistribution_wlsEviEst_of_add_one_random_consistent_rho`:
  `(E7)`-rate companion using $\sqrt{k_n} b((n + 1)/(k_n + 1)) \to 0$.
- `tendstoInDistribution_wlsEviEst_of_paretoTypeTail_random_consistent_rho`,
  `tendstoInDistribution_hillScale_wlsEviEst_of_paretoTypeTail_random_consistent_rho`,
  `tendstoInDistribution_wlsEviEst_of_paretoTypeTail_consistent_rho`,
  `tendstoInDistribution_hillScale_wlsEviEst_of_paretoTypeTail_consistent_rho`:
  `(E2) + (E10)` transfer theorems with limit index $\gamma \rho_F < 0$.
- `shiftedPareto_iIndepFun`, `shiftedPareto_identDistrib`, `shiftedPareto_cdf_continuous`,
  `isParetoTypeTail_shiftedPareto`, `hasSecondOrderSlowVariation_shiftedPareto`,
  `isParetoTypeTailQuantile_shiftedPareto`, `hasSecondOrderSlowVariation_shiftedParetoQuantile`,
  `exists_theorem1_shiftedPareto_witness`:
  unconditional shifted-Pareto standing-hypothesis non-vacuity witness.

## Source correspondence

- `WLS-April9-2022.tex`, Section 1 (``--``, ``) and Section 2.1
  (``, ``).

## Formalization Notes

See `Papers/arxiv_2110_08570/README.md` (`## Formalization Notes`) for the sharp asymptotic
variance constant $\sigma_{wls}^2(\rho) > 4/3$ correcting the variance factor in `(E18)`.
-/

public section

open scoped BigOperators ENNReal NNReal Asymptotics
open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Helper Lemmas for Sample Spacings, Rates, and Slutsky Perturbations -/

private theorem iIndepFun_const_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : iIndepFun (fun (_ : ι) (_ : Ω) ↦ (0 : ℝ)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h0 : ∀ i ∈ S, (0 : ℝ) ∈ sets i
  · have hL : (⋂ i ∈ S, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i) = Set.univ := by
      ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact h0
    have hR : ∀ i ∈ S, P ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i) = 1 := fun i hi ↦ by
      rw [show (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i = Set.univ by ext _; simp [h0 i hi], measure_univ]
    rw [hL, measure_univ, Finset.prod_congr rfl hR, Finset.prod_const_one]
  · push Not at h0
    rcases h0 with ⟨i₀, hi₀, hi₀_not⟩
    have hL : (⋂ i ∈ S, (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i) = ∅ := by
      ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hi₀_not (h i₀ hi₀)
    have hE : (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i₀ = ∅ := by ext _; simp [hi₀_not]
    rw [hL, measure_empty, eq_comm]; exact Finset.prod_eq_zero hi₀ (by rw [hE, measure_empty])

private theorem measurable_weightedLogSpacing {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) {n k : ℕ} (hk : k < n) (j : Fin k) :
    Measurable (fun ω ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) k j hk) := by
  have hfun : (fun ω ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) k j hk) =
      fun ω ↦ ((j : ℝ) + 1) *
        Real.log (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩
            (fun i : Fin n ↦ X (i : ℕ) ω) /
          TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩
            (fun i : Fin n ↦ X (i : ℕ) ω)) := funext fun _ ↦ weightedLogSpacing_def _ _ _ _
  rw [hfun]
  exact measurable_const.mul (Real.measurable_log.comp
    (((TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ hmeas i)).div
      ((TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ hmeas i))))

private theorem aemeasurable_wlsEviEst_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} {ρhat : Ω → ℝ} (hρhat : AEMeasurable ρhat P)
    {Z : ∀ _ : k < n, Fin k → Ω → ℝ} (hZ : ∀ hk j, AEMeasurable (Z hk j) P) (a b c : ℝ) :
    AEMeasurable (fun ω ↦
      if hk : k < n then a * (wlsEviEst k (ρhat ω) (fun j ↦ Z hk j ω) - b) / c else 0) P := by
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    exact (aemeasurable_const.mul ((aemeasurable_wlsEviEst_random k hρhat (hZ hk)).sub
      aemeasurable_const)).div_const _
  · simp only [hk, ↓reduceDIte]; exact aemeasurable_const

private theorem tendstoInDistribution_congr' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hY_meas : ∀ n, AEMeasurable (Y n) P) (hXY : ∀ᶠ n in atTop, X n = Y n)
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' where
  forall_aemeasurable := hY_meas
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := hX.tendsto.congr' (hXY.mono fun _ h ↦ by rw [h])

private theorem tendstoInDistribution_add_of_tendsto_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : AEMeasurable Z_norm P') {A B : ℕ → Ω → ℝ}
    (hA_meas : ∀ n, AEMeasurable (A n) P) (hB_meas : ∀ n, AEMeasurable (B n) P)
    (hA : TendstoInDistribution A atTop Z_norm (fun _ ↦ P) P')
    (hB_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |B n ω|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ A n ω + B n ω) atTop Z_norm (fun _ ↦ P) P' := by
  refine (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ (hA_meas n).add (hB_meas n)) hZ_norm).mpr fun t ↦ ?_
  have hcharA := (tendstoInDistribution_iff_tendsto_charFun hA_meas hZ_norm).mp hA t
  have hdiff_zero :
      Tendsto (fun n ↦ charFun (P.map (fun ω ↦ A n ω + B n ω)) t - charFun (P.map (A n)) t)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    set ε : ℝ := δ / (2 * (|t| + 1))
    have hε : 0 < ε := by positivity
    have htε : |t| * ε < δ / 2 := by
      have h1 : |t| * ε = (|t| / (|t| + 1)) * (δ / 2) := by dsimp [ε]; field_simp
      rw [h1]; exact (mul_lt_iff_lt_one_left (half_pos hδ)).mpr
        ((div_lt_one (by positivity : 0 < |t| + 1)).mpr (by linarith))
    have hprob_ev : ∀ᶠ n in atTop, 2 * P.real {ω | ε ≤ |B n ω|} < δ / 2 :=
      (by simpa using (hB_prob ε hε).const_mul 2 :
        Tendsto (fun n ↦ 2 * P.real {ω | ε ≤ |B n ω|}) atTop (𝓝 0)).eventually
        (gt_mem_nhds (half_pos hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hprob_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    linarith [norm_charFun_map_add_sub_charFun_map_le_of_cutoff (hA_meas n) (hB_meas n) t hε,
      hN n hn]
  have hlim := hdiff_zero.add hcharA
  rw [zero_add] at hlim
  exact hlim.congr (fun n ↦ sub_add_cancel _ _)

private theorem eventually_k_lt_n_of_tendsto {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0 < k n ∧ k n < n := by
  filter_upwards [hk_top.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ),
    hkn_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hk1 hn1 hdiv
  have hkn_lt : (k n : ℝ) / (n : ℝ) < 1 := by linarith
  rw [div_lt_one (Nat.cast_pos.mpr hn1)] at hkn_lt
  exact ⟨hk1, Nat.cast_lt.mp hkn_lt⟩

private theorem tendsto_div_atTop_of_kn_zero_aux {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hkn_zero ((eventually_k_lt_n_of_tendsto hk_top hkn_zero).mono fun _ hn ↦
      div_pos (Nat.cast_pos.mpr hn.1) (Nat.cast_pos.mpr (hn.1.trans hn.2))))).congr'
    (Eventually.of_forall fun _ ↦ inv_div _ _)

private theorem tendsto_sqrt_mul_of_isEquivalent {f g : ℝ → ℝ}
    (hg_ne : ∀ᶠ x in atTop, g x ≠ 0) (hfg : f ~[atTop] g)
    {k : ℕ → ℕ} {r : ℕ → ℝ} (hr_top : Tendsto r atTop atTop)
    (hf_rate : Tendsto (fun n ↦ √(k n : ℝ) * f (r n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(k n : ℝ) * g (r n)) atTop (𝓝 0) := by
  have hrat : Tendsto (fun x ↦ |f x / g x|) atTop (𝓝 1) := by
    simpa only [abs_one, Pi.div_apply] using
      ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp hfg).abs
  have hbd : ∀ᶠ x in atTop, |g x| ≤ 2 * |f x| := by
    filter_upwards [hg_ne, hrat.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))]
      with x hgx hlt
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hgx)] at hlt; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf_rate ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hf_rate.const_mul 2)
  filter_upwards [hr_top.eventually hbd] with n hn
  simp only [Real.norm_eq_abs]; rw [abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans_eq (by ring)

private theorem tendsto_measureReal_of_tendsto_nhds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : ℝ} {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ P.real {_ω : Ω | η ≤ |ρhat n - ρ|}) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n ↦ ρhat n - ρ) atTop (𝓝 0) := by
    simpa only [sub_self] using hρhat.sub_const ρ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hsub).eventually (gt_mem_nhds hη)]
    with n hn
  rw [Real.norm_eq_abs] at hn
  rw [show {_ω : Ω | η ≤ |ρhat n - ρ|} = ∅ by
    ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; linarith]
  simp

private theorem tendstoInDistribution_hillScale_of_std {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ} {X : ℕ → Ω → ℝ}
    {k : ℕ → ℕ} {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0) {ρhat : ℕ → Ω → ℝ}
    (hbase : TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (γ * √(wlsAsympVar ρ)) else 0)
      atTop Z_norm (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (2 * γ) else 0)
      atTop (fun ω ↦ (√(3 * wlsAsympVar ρ) / 2) * Z_norm ω) (fun _ ↦ P) P' := by
  have hcont_mul := hbase.continuous_comp
    (g := fun x : ℝ ↦ (√(3 * wlsAsympVar ρ) / 2) * x) (continuous_const.mul continuous_id)
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hv0 : √(wlsAsympVar ρ) ≠ 0 := (Real.sqrt_pos.mpr (wlsAsympVar_pos hρ)).ne'
  have heq :
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (2 * γ) else 0) =
      (fun (n : ℕ) ↦ (fun x : ℝ ↦ (√(3 * wlsAsympVar ρ) / 2) * x) ∘
        fun ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
          (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
          (γ * √(wlsAsympVar ρ)) else 0) := by
    ext n ω; dsimp only [Function.comp]
    by_cases hk : k n < n
    · simp only [hk, ↓reduceDIte]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (k n : ℝ),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (wlsAsympVar ρ)]
      field_simp
    · simp only [hk, ↓reduceDIte, mul_zero]
  rwa [heq]

/-! ### Core Bridge from Second-Order Regular Variation to Theorem 1 -/

private theorem tendstoInDistribution_wlsEviEst_of_secondOrderRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ} (hρ : ρ < 0)
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : Asymptotics.HasSecondOrderRegularVariation
      (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ρ b)
    (hb_meas : Measurable b) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat_meas : ∀ n, AEMeasurable (ρhat n) P)
    (hρhat : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        if hk : k n < n then
          √(k n : ℝ) *
            (wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
            (γ * √(wlsAsympVar ρ))
        else 0)
      atTop Z_norm (fun _ ↦ P) P' := by
  have hγ : 0 < γ := ((isParetoTypeTailQuantile_def _ _ _).mp hU).1
  set cscale : ℝ := γ * √(wlsAsympVar ρ)
  have hcscale_pos : 0 < cscale := mul_pos hγ (Real.sqrt_pos.mpr (wlsAsympVar_pos hρ))
  let F₀ : ℝ → ℝ := cdf (P.map (X 0))
  let Fstar : (n : ℕ) → Fin (k n) → Ω → ℝ := fun n j ω ↦ stdExpSpacing X F₀ n (k n) j ω
  have hFstar_meas : ∀ n j, AEMeasurable (Fstar n j) P := fun n j ↦
    (measurable_stdExpSpacing hmeas hcont.measurable n (k n) j).aemeasurable
  have hFstar_indep : ∀ n, iIndepFun (Fstar n) P := fun n ↦ by
    by_cases hk : k n < n
    · exact iIndepFun_stdExpSpacing hindep hident hmeas hcont hk
    · rw [show Fstar n = fun _ _ ↦ (0 : ℝ) by
        ext j ω; simp only [Fstar, stdExpSpacing_apply, hk, ↓reduceDIte]]
      exact iIndepFun_const_zero
  have hkn := eventually_k_lt_n_of_tendsto hk_top hkn_zero
  have hFstar_law : ∀ᶠ n in atTop, ∀ j : Fin (k n), HasLaw (Fstar n j) (expMeasure 1) P :=
    hkn.mono fun n hn j ↦ hasLaw_stdExpSpacing_coord hindep hident hmeas hcont hn.2 j
  let A : ℕ → Ω → ℝ := fun n ω ↦
    √(k n : ℝ) * (wlsEviEst (k n) ρ (fun j ↦ γ * Fstar n j ω) - γ) / cscale
  let B₁ : ℕ → Ω → ℝ := fun n ω ↦
    √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω) (fun j ↦ γ * Fstar n j ω) -
      wlsEviEst (k n) ρ (fun j ↦ γ * Fstar n j ω)) / cscale
  let B₂ : ℕ → Ω → ℝ := fun n ω ↦ if hk : k n < n then
    √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) -
      wlsEviEst (k n) (ρhat n ω) (fun j ↦ γ * Fstar n j ω)) / cscale else 0
  have hgF_meas : ∀ n j, AEMeasurable (fun ω ↦ γ * Fstar n j ω) P :=
    fun n j ↦ aemeasurable_const.mul (hFstar_meas n j)
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦
    (aemeasurable_const.mul ((aemeasurable_wlsEviEst_random (k n) aemeasurable_const
      (hgF_meas n)).sub aemeasurable_const)).div_const _
  have hB₁_meas : ∀ n, AEMeasurable (B₁ n) P := fun n ↦
    (aemeasurable_const.mul ((aemeasurable_wlsEviEst_random (k n) (hρhat_meas n) (hgF_meas n)).sub
      (aemeasurable_wlsEviEst_random (k n) aemeasurable_const (hgF_meas n)))).div_const _
  have hB₂_meas : ∀ n, AEMeasurable (B₂ n) P := fun n ↦ by
    have hB₂_eq : B₂ n = fun ω ↦ if hk : k n < n then
        √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω) (fun j ↦
          weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk - γ * Fstar n j ω) - 0) /
          cscale else 0 := by
      ext ω; by_cases hk : k n < n
      · simp only [B₂, hk, ↓reduceDIte, sub_zero, wlsEviEst_eq_sum, mul_sub, Finset.sum_sub_distrib]
      · simp only [B₂, hk, ↓reduceDIte]
    rw [hB₂_eq]
    exact aemeasurable_wlsEviEst_ite (hρhat_meas n)
      (fun hk j ↦ (measurable_weightedLogSpacing hmeas hk j).aemeasurable.sub (hgF_meas n j)) _ _ _
  have hB₁_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |B₁ n ω|}) atTop (𝓝 0) :=
    fun ε hε ↦ (tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_iid_exp_consistent_rho_along
      hγ hρ hk_top hρhat hFstar_indep hFstar_law (mul_pos hε hcscale_pos)).congr fun n ↦ by
      congr 1; ext ω
      simp only [B₁, Set.mem_ofPred_eq, abs_div, abs_of_pos hcscale_pos, le_div_iff₀ hcscale_pos]
  have hB₂_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |B₂ n ω|}) atTop (𝓝 0) :=
    fun ε hε ↦ (tendsto_measureReal_abs_sqrt_mul_wlsEviEst_weightedLogSpacing_sub_exp
      hindep hident hmeas hcont hρ hU h2nd hb_meas hk_top hkn_zero hb_rate hρhat
      (mul_pos hε hcscale_pos)).congr fun n ↦ by
      congr 1; ext ω; by_cases hk : k n < n
      · simp only [B₂, Fstar, F₀, Set.mem_ofPred_eq, hk, ↓reduceDIte, abs_div,
          abs_of_pos hcscale_pos, le_div_iff₀ hcscale_pos]
      · simp only [B₂, Set.mem_ofPred_eq, hk, ↓reduceDIte, abs_zero]
        exact ⟨fun h ↦ absurd h (mul_pos hε hcscale_pos).not_ge, fun h ↦ absurd h hε.not_ge⟩
  have hB_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |B₁ n ω + B₂ n ω|}) atTop (𝓝 0) := fun ε hε ↦ by
    have hsub : ∀ n, {ω | ε ≤ |B₁ n ω + B₂ n ω|} ⊆
        {ω | ε / 2 ≤ |B₁ n ω|} ∪ {ω | ε / 2 ≤ |B₂ n ω|} := fun n ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hnot; push Not at hnot; linarith [abs_add_le (B₁ n ω) (B₂ n ω)]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦
        (measureReal_mono (hsub n) (measure_ne_top P _)).trans (measureReal_union_le _ _)) ?_
    simpa only [add_zero] using (hB₁_prob (ε / 2) (half_pos hε)).add
      (hB₂_prob (ε / 2) (half_pos hε))
  have hadd := tendstoInDistribution_add_of_tendsto_measureReal hZ_norm.aemeasurable hA_meas
    (fun n ↦ (hB₁_meas n).add (hB₂_meas n))
    (tendstoInDistribution_wlsEviEst_of_iid_exp_along hZ_norm hγ hρ hk_top hFstar_meas
      hFstar_indep hFstar_law)
    hB_prob
  refine tendstoInDistribution_congr' (fun n ↦ aemeasurable_wlsEviEst_ite (hρhat_meas n)
    (fun hk j ↦ (measurable_weightedLogSpacing hmeas hk j).aemeasurable) _ _ _) ?_ hadd
  filter_upwards [hkn] with n hn
  ext ω; dsimp only [A, B₁, B₂, Pi.add_apply]; simp only [hn.2, ↓reduceDIte]; ring

/-! ### Theorem 1 (``) under `(E4) + (E10)` on Weighted Log-Spacings -/

/-- **Theorem 1 (``, sharp variance repair) under `(E4) + (E10)` for random consistent
$\hat{\rho}_n \to_p \rho < 0$**: for i.i.d. observations $X$ with continuous CDF, Pareto-type tail
quantile $U(t) = t^\gamma \ell_u(t)$ (`(E4)`), second-order slow variation `(E10)` on $\ell_u$
with auxiliary function $b$ and index $\rho < 0$, $k_n \to \infty$, $k_n / n \to 0$,
$\sqrt{k_n} b(n / k_n) \to 0$, and an arbitrary measurable consistent estimator
$\hat{\rho}_n \to_p \rho$, the studentized WLS estimator on `weightedLogSpacing` satisfies
$$\frac{\sqrt{k_n}\bigl(\hat{\gamma}_{wls}^+(\hat{\rho}_n) -
\gamma\bigr)}{\gamma\,\sigma_{wls}(\rho)} \xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem tendstoInDistribution_wlsEviEst_of_random_consistent_rho {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat_meas : ∀ n, AEMeasurable (ρhat n) P)
    (hρhat : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (γ * √(wlsAsympVar ρ)) else 0)
      atTop Z_norm (fun _ ↦ P) P' := by
  have hU_meas : Measurable (fun t : ℝ ↦ (P.map (X 0)).quantile (1 - 1 / t)) :=
    (Measure.measurable_quantile (P.map (X 0))).comp
      (measurable_const.sub (measurable_const.div measurable_id))
  obtain ⟨b₀, hb₀_meas, hb₀_eq, h2nd₀⟩ :=
    hasSecondOrderRegularVariation_of_isParetoTypeTailQuantile_of_hasSecondOrderSlowVariation
      hU h2nd hU_meas
  exact tendstoInDistribution_wlsEviEst_of_secondOrderRV hZ_norm hindep hident hmeas hcont
    ((hasSecondOrderSlowVariation_def _ _ _).mp h2nd).1 hU h2nd₀ hb₀_meas hk_top hkn_zero
    (tendsto_sqrt_mul_of_isEquivalent h2nd₀.eventually_ne_zero hb₀_eq.symm
      (tendsto_div_atTop_of_kn_zero_aux hk_top hkn_zero) hb_rate)
    hρhat_meas hρhat

/-- **Hill-scaled asymptotic distribution under `(E4) + (E10)` for random consistent
$\hat{\rho}_n \to_p \rho < 0$** (comparison with `(E18)` of ``): under the scaling
$\sqrt{3 k_n}(\hat{\gamma}_{wls}^+(\hat{\rho}_n) - \gamma)/(2\gamma)$, the limiting law is
centered Gaussian with variance $\frac{3}{4}\sigma_{wls}^2(\rho) > 1$. -/
theorem tendstoInDistribution_hillScale_wlsEviEst_of_random_consistent_rho {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat_meas : ∀ n, AEMeasurable (ρhat n) P)
    (hρhat : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (2 * γ) else 0)
      atTop (fun ω ↦ (√(3 * wlsAsympVar ρ) / 2) * Z_norm ω) (fun _ ↦ P) P' :=
  tendstoInDistribution_hillScale_of_std ((isParetoTypeTailQuantile_def _ _ _).mp hU).1
    ((hasSecondOrderSlowVariation_def _ _ _).mp h2nd).1
    (tendstoInDistribution_wlsEviEst_of_random_consistent_rho hZ_norm hindep hident hmeas hcont hU
      h2nd hk_top hkn_zero hb_rate hρhat_meas hρhat)

/-- **Theorem 1 (``) under `(E4) + (E10)` for deterministic consistent
$\hat{\rho}_n \to \rho < 0$**. -/
theorem tendstoInDistribution_wlsEviEst_of_consistent_rho {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (γ * √(wlsAsympVar ρ)) else 0)
      atTop Z_norm (fun _ ↦ P) P' :=
  tendstoInDistribution_wlsEviEst_of_random_consistent_rho hZ_norm hindep hident hmeas hcont hU h2nd
    hk_top hkn_zero hb_rate (fun _ ↦ aemeasurable_const)
    (fun _ hη ↦ tendsto_measureReal_of_tendsto_nhds hρhat hη)

/-- **Hill-scaled Theorem 1 under `(E4) + (E10)` for deterministic consistent
$\hat{\rho}_n \to \rho < 0$**. -/
theorem tendstoInDistribution_hillScale_wlsEviEst_of_consistent_rho {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 ρ)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (2 * γ) else 0)
      atTop (fun ω ↦ (√(3 * wlsAsympVar ρ) / 2) * Z_norm ω) (fun _ ↦ P) P' :=
  tendstoInDistribution_hillScale_wlsEviEst_of_random_consistent_rho hZ_norm hindep hident hmeas
    hcont hU h2nd hk_top hkn_zero hb_rate (fun _ ↦ aemeasurable_const)
    (fun _ hη ↦ tendsto_measureReal_of_tendsto_nhds hρhat hη)

/-- **Theorem 1 `(E7)`-rate companion under `(E4) + (E10)`**: replaces
$\sqrt{k_n} b(n/k_n) \to 0$ with $\sqrt{k_n} b((n+1)/(k_n+1)) \to 0$. -/
theorem tendstoInDistribution_wlsEviEst_of_add_one_random_consistent_rho {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b (((n : ℝ) + 1) / ((k n : ℝ) + 1))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat_meas : ∀ n, AEMeasurable (ρhat n) P)
    (hρhat : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (γ * √(wlsAsympVar ρ)) else 0)
      atTop Z_norm (fun _ ↦ P) P' :=
  tendstoInDistribution_wlsEviEst_of_random_consistent_rho hZ_norm hindep hident hmeas hcont hU h2nd
    hk_top hkn_zero
    ((tendsto_sqrt_mul_div_iff_add_one_of_slowVar hU h2nd
      ((Measure.measurable_quantile (P.map (X 0))).comp
        (measurable_const.sub (measurable_const.div measurable_id))) hk_top hkn_zero).mp hb_rate)
    hρhat_meas hρhat

/-! ### Transfer Theorems from `(E2) + (E10)` on the Common CDF -/

/-- **Theorem 1 transfer from `(E2) + (E10)` for random consistent
$\hat{\rho}_n \to_p \gamma \rho_F$**. -/
theorem tendstoInDistribution_wlsEviEst_of_paretoTypeTail_random_consistent_rho {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_F b_F : ℝ → ℝ} {γ ρ_F : ℝ}
    (hF : IsParetoTypeTail (cdf (P.map (X 0))) γ ℓ_F)
    (h2nd : HasSecondOrderSlowVariation ℓ_F b_F ρ_F) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) *
      b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat_meas : ∀ n, AEMeasurable (ρhat n) P)
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - γ * ρ_F|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (γ * √(wlsAsympVar (γ * ρ_F))) else 0)
      atTop Z_norm (fun _ ↦ P) P' := by
  have hγ : 0 < γ := ((isParetoTypeTail_def _ _ _).mp hF).1
  have hρF : ρ_F < 0 := ((hasSecondOrderSlowVariation_def _ _ _).mp h2nd).1
  obtain ⟨b_u, hb_u_meas, hb_u_eq, hU_1st, hU_rv⟩ :=
    hasSecondOrderRegularVariation_reciprocalRightTailQuantile_of_isParetoTypeTail hcont hF h2nd
  have hb_rate_scaled : Tendsto (fun n ↦ √(k n : ℝ) *
      (γ ^ 2 * b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ)))))) atTop (𝓝 0) :=
    (by simpa using hb_rate.const_mul (γ ^ 2) : Tendsto (fun n ↦ γ ^ 2 * (√(k n : ℝ) *
      b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ)))))) atTop (𝓝 0)).congr'
      (Eventually.of_forall fun _ ↦ by ring)
  exact tendstoInDistribution_wlsEviEst_of_secondOrderRV hZ_norm hindep hident hmeas hcont
    (mul_neg_of_pos_of_neg hγ hρF) hU_1st hU_rv hb_u_meas hk_top hkn_zero
    (tendsto_sqrt_mul_of_isEquivalent hU_rv.eventually_ne_zero hb_u_eq.symm
      (tendsto_div_atTop_of_kn_zero_aux hk_top hkn_zero) hb_rate_scaled)
    hρhat_meas hρhat

/-- **Hill-scaled Theorem 1 transfer from `(E2) + (E10)` for random consistent
$\hat{\rho}_n \to_p \gamma \rho_F$**. -/
theorem tendstoInDistribution_hillScale_wlsEviEst_of_paretoTypeTail_random_consistent_rho
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_F b_F : ℝ → ℝ} {γ ρ_F : ℝ}
    (hF : IsParetoTypeTail (cdf (P.map (X 0))) γ ℓ_F)
    (h2nd : HasSecondOrderSlowVariation ℓ_F b_F ρ_F) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) *
      b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat_meas : ∀ n, AEMeasurable (ρhat n) P)
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - γ * ρ_F|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n ω)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (2 * γ) else 0)
      atTop (fun ω ↦ (√(3 * wlsAsympVar (γ * ρ_F)) / 2) * Z_norm ω) (fun _ ↦ P) P' :=
  have hγ : 0 < γ := ((isParetoTypeTail_def _ _ _).mp hF).1
  have hρF : ρ_F < 0 := ((hasSecondOrderSlowVariation_def _ _ _).mp h2nd).1
  tendstoInDistribution_hillScale_of_std hγ (mul_neg_of_pos_of_neg hγ hρF)
    (tendstoInDistribution_wlsEviEst_of_paretoTypeTail_random_consistent_rho hZ_norm hindep hident
      hmeas hcont hF h2nd hk_top hkn_zero hb_rate hρhat_meas hρhat)

/-- **Theorem 1 transfer from `(E2) + (E10)` for deterministic consistent
$\hat{\rho}_n \to \gamma \rho_F$**. -/
theorem tendstoInDistribution_wlsEviEst_of_paretoTypeTail_consistent_rho {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_F b_F : ℝ → ℝ} {γ ρ_F : ℝ}
    (hF : IsParetoTypeTail (cdf (P.map (X 0))) γ ℓ_F)
    (h2nd : HasSecondOrderSlowVariation ℓ_F b_F ρ_F) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) *
      b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0))
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 (γ * ρ_F))) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (γ * √(wlsAsympVar (γ * ρ_F))) else 0)
      atTop Z_norm (fun _ ↦ P) P' :=
  tendstoInDistribution_wlsEviEst_of_paretoTypeTail_random_consistent_rho hZ_norm hindep hident
    hmeas hcont hF h2nd hk_top hkn_zero hb_rate (fun _ ↦ aemeasurable_const)
    (fun _ hη ↦ tendsto_measureReal_of_tendsto_nhds hρhat hη)

/-- **Hill-scaled Theorem 1 transfer from `(E2) + (E10)` for deterministic consistent
$\hat{\rho}_n \to \gamma \rho_F$**. -/
theorem tendstoInDistribution_hillScale_wlsEviEst_of_paretoTypeTail_consistent_rho {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z_norm : Ω' → ℝ}
    (hZ_norm : HasLaw Z_norm (gaussianReal 0 1) P') {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {ℓ_F b_F : ℝ → ℝ} {γ ρ_F : ℝ}
    (hF : IsParetoTypeTail (cdf (P.map (X 0))) γ ℓ_F)
    (h2nd : HasSecondOrderSlowVariation ℓ_F b_F ρ_F) {k : ℕ → ℕ}
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) *
      b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0))
    {ρhat : ℕ → ℝ} (hρhat : Tendsto ρhat atTop (𝓝 (γ * ρ_F))) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hk : k n < n then √(3 * (k n : ℝ)) * (wlsEviEst (k n) (ρhat n)
        (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
        (2 * γ) else 0)
      atTop (fun ω ↦ (√(3 * wlsAsympVar (γ * ρ_F)) / 2) * Z_norm ω) (fun _ ↦ P) P' :=
  tendstoInDistribution_hillScale_wlsEviEst_of_paretoTypeTail_random_consistent_rho hZ_norm hindep
    hident hmeas hcont hF h2nd hk_top hkn_zero hb_rate (fun _ ↦ aemeasurable_const)
    (fun _ hη ↦ tendsto_measureReal_of_tendsto_nhds hρhat hη)

/-! ### Unconditional Standing-Hypothesis Non-Vacuity Witness (Shifted Pareto) -/

local instance instIsProbabilityMeasureExpOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- Mutual independence of the shifted-Pareto coordinates $X_j(\omega) = \mathrm{e}^{\omega_j} - 1$
on the infinite product of unit-exponential laws. -/
theorem shiftedPareto_iIndepFun :
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ Real.exp (ω j) - 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
  iIndepFun_infinitePi (X := fun _ (y : ℝ) ↦ Real.exp y - 1)
    fun _ ↦ Real.measurable_exp.sub_const 1

private theorem shiftedPareto_map_eq (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (fun ω : ℕ → ℝ ↦ Real.exp (ω j) - 1) =
      (expMeasure 1).map (fun y : ℝ ↦ Real.exp y - 1) := by
  have hcomp : (fun ω : ℕ → ℝ ↦ Real.exp (ω j) - 1) =
      (fun y : ℝ ↦ Real.exp y - 1) ∘ (fun ω : ℕ → ℝ ↦ ω j) := rfl
  rw [hcomp, ← Measure.map_map (Real.measurable_exp.sub_const 1) (measurable_pi_apply j),
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ expMeasure 1) j).map_eq]

/-- Identical distribution of the shifted-Pareto coordinates
$X_j(\omega) = \mathrm{e}^{\omega_j} - 1$ on `Measure.infinitePi (fun _ ↦ expMeasure 1)`. -/
theorem shiftedPareto_identDistrib (j : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ Real.exp (ω j) - 1)
      (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) where
  aemeasurable_fst :=
    ((Real.measurable_exp.comp (measurable_pi_apply j)).sub_const 1).aemeasurable
  aemeasurable_snd :=
    ((Real.measurable_exp.comp (measurable_pi_apply 0)).sub_const 1).aemeasurable
  map_eq := by rw [shiftedPareto_map_eq j, shiftedPareto_map_eq 0]

private theorem cdf_shiftedPareto (x : ℝ) :
    cdf ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
        (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1)) x = 1 - (1 + max x 0)⁻¹ := by
  rw [shiftedPareto_map_eq 0, Measure.cdf_map (expMeasure 1) (fun y : ℝ ↦ Real.exp y - 1)
    (Real.measurable_exp.sub_const 1).aemeasurable x]
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
    have h1x : 0 < 1 + x := by linarith
    have hset : (fun y : ℝ ↦ Real.exp y - 1) ⁻¹' Iic x = Iic (Real.log (1 + x)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun hy ↦ (Real.le_log_iff_exp_le h1x).mpr (by linarith),
        fun hy ↦ by have := (Real.le_log_iff_exp_le h1x).mp hy; linarith⟩
    rw [hset, ← cdf_eq_real, ← sub_sub_cancel 1 (cdf (expMeasure 1) (Real.log (1 + x))),
      ← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_Ioi_expMeasure zero_lt_one]
    simp only [Real.log_nonneg (by linarith : 1 ≤ 1 + x), ↓reduceIte, one_mul, Real.exp_neg,
      Real.exp_log h1x]
  · rw [max_eq_right hx.le, add_zero, inv_one, sub_self]
    have hsub : (fun y : ℝ ↦ Real.exp y - 1) ⁻¹' Iic x ⊆ Iic 0 := by
      intro y hy; simp only [Set.mem_preimage, Set.mem_Iic] at hy ⊢
      by_contra hgt; have := Real.one_le_exp (not_le.mp hgt).le; linarith
    have hnull : expMeasure 1 (Iic (0 : ℝ)) = 0 :=
      measure_mono_null (fun _ hy ↦ not_lt.mpr hy) (ae_iff.mp (ae_pos_expMeasure 1))
    exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans_eq
      (by simp [measureReal_def, hnull])) measureReal_nonneg

/-- Continuity of the shifted-Pareto cumulative distribution function. -/
theorem shiftedPareto_cdf_continuous :
    Continuous (cdf ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
      (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1))) := by
  rw [show cdf ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
      (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1)) = fun x : ℝ ↦ 1 - (1 + max x 0)⁻¹ from
    funext cdf_shiftedPareto]
  exact continuous_const.sub (Continuous.inv₀
    (continuous_const.add (continuous_id.max continuous_const))
    fun x ↦ by linarith [le_max_right x (0 : ℝ)])

/-- Pareto-type tail condition `(E2)` for the shifted-Pareto distribution with $\gamma = 1$ and
$\ell_F(x) = (1 + x^{-1})^{-1}$. -/
theorem isParetoTypeTail_shiftedPareto :
    IsParetoTypeTail
      (cdf ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
        (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1)))
      1 (fun x ↦ (1 + x⁻¹)⁻¹) := by
  have hburr := isParetoTypeTail_burr (τ := 1) (lam := 1) zero_lt_one zero_lt_one
  rw [isParetoTypeTail_def] at hburr ⊢
  have hℓ_eq : (fun x : ℝ ↦ (1 + x⁻¹)⁻¹) = fun x : ℝ ↦ (1 + x ^ (-1 : ℝ)) ^ (-1 : ℝ) := by
    ext x; simp only [Real.rpow_neg_one]
  refine ⟨zero_lt_one, by rw [hℓ_eq]; exact hburr.2.1, fun x hx ↦ ?_⟩
  rw [cdf_shiftedPareto x, max_eq_left (by linarith : (0 : ℝ) ≤ x), sub_sub_cancel]
  have hbd := hburr.2.2 x hx
  simp only [mul_one, inv_one, Real.rpow_one, Real.rpow_neg_one, sub_sub_cancel] at hbd
  rwa [inv_one, Real.rpow_neg_one]

/-- Second-order slow variation `(E10)` for the shifted-Pareto slowly varying tail factor
$\ell_F(x) = (1 + x^{-1})^{-1}$ with auxiliary function $b_F(x) = x^{-1}$ and $\rho_F = -1$. -/
theorem hasSecondOrderSlowVariation_shiftedPareto :
    HasSecondOrderSlowVariation (fun x ↦ (1 + x⁻¹)⁻¹) (fun x ↦ x⁻¹) (-1) := by
  have hburr := hasSecondOrderSlowVariation_burr (τ := 1) (lam := 1) zero_lt_one zero_lt_one
  rwa [show (fun x : ℝ ↦ (1 + x ^ (-1 : ℝ)) ^ (-1 : ℝ)) = fun x ↦ (1 + x⁻¹)⁻¹ by
      ext x; simp only [Real.rpow_neg_one],
    show (fun x : ℝ ↦ 1 * 1 * x ^ (-1 : ℝ)) = fun x ↦ x⁻¹ by
      ext x; simp only [one_mul, Real.rpow_neg_one]] at hburr

private theorem quantile_shiftedPareto {t : ℝ} (ht : 1 < t) :
    ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
        (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1)).quantile (1 - 1 / t) = t - 1 := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hu0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  have hu1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr ht0)
  rw [shiftedPareto_map_eq 0,
    Measure.quantile_map_of_monotone (fun _ _ h ↦ sub_le_sub_right (Real.exp_le_exp.mpr h) 1)
      (Real.continuous_exp.sub continuous_const) hu0 hu1,
    quantile_expMeasure zero_lt_one ⟨hu0, hu1⟩, sub_sub_cancel, div_one, one_div, Real.log_inv,
    neg_neg, Real.exp_log ht0]

/-- Tail quantile condition `(E4)` for the shifted-Pareto distribution with $\gamma = 1$ and
$\ell_u(t) = 1 - t^{-1}$. -/
theorem isParetoTypeTailQuantile_shiftedPareto :
    IsParetoTypeTailQuantile
      (fun t ↦ ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
        (fun ω : ℕ → ℝ ↦ Real.exp (ω 0) - 1)).quantile (1 - 1 / t))
      1 (fun t ↦ 1 - t⁻¹) := by
  rw [isParetoTypeTailQuantile_def]
  refine ⟨zero_lt_one, Asymptotics.IsSlowlyVarying.of_tendsto_nhds zero_lt_one
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero), fun t ht ↦ ?_⟩
  rw [quantile_shiftedPareto ht, Real.rpow_one]; field_simp [(zero_lt_one.trans ht).ne']

/-- Second-order slow variation `(E10)` for the shifted-Pareto tail-quantile slowly varying factor
$\ell_u(t) = 1 - t^{-1}$ with auxiliary function $b(t) = t^{-1}$ and $\rho = -1$. -/
theorem hasSecondOrderSlowVariation_shiftedParetoQuantile :
    HasSecondOrderSlowVariation (fun t ↦ 1 - t⁻¹) (fun t ↦ t⁻¹) (-1) := by
  rw [hasSecondOrderSlowVariation_def]
  refine ⟨by norm_num, (Asymptotics.isRegularlyVarying_rpow (-1)).congr
    (Eventually.of_forall fun t ↦ Real.rpow_neg_one t),
    fun _ hx ↦ inv_pos.mpr (zero_lt_one.trans hx), tendsto_inv_atTop_zero, fun lam hlam ↦ ?_⟩
  have hbox : boxCoxKernel (-1) lam = 1 - lam⁻¹ := by
    rw [boxCoxKernel_def, Real.rpow_neg_one]; ring
  let f : ℝ → ℝ := fun u ↦ Real.log (1 - lam⁻¹ * u) - Real.log (1 - u)
  have hf_deriv : HasDerivAt f (1 - lam⁻¹) 0 := by
    have hg1 : HasDerivAt (fun u : ℝ ↦ 1 - lam⁻¹ * u) (-lam⁻¹) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul lam⁻¹).const_sub 1).congr_deriv (by ring)
    have hg2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).congr_deriv (by ring)
    exact ((by simpa using hg1.log (by norm_num) :
        HasDerivAt (fun u : ℝ ↦ Real.log (1 - lam⁻¹ * u)) (-lam⁻¹) 0).sub
      (by simpa using hg2.log (by norm_num) :
        HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1) 0)).congr_deriv (by ring)
  have h_inv_nhds : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ inv_ne_zero hx.ne')
  have hlim_sub : Tendsto (fun x : ℝ ↦ f x⁻¹ / x⁻¹ - boxCoxKernel (-1) lam) atTop (𝓝 0) := by
    have hcomp := ((hasDerivAt_iff_tendsto_slope.mp hf_deriv).comp h_inv_nhds).sub
      (tendsto_const_nhds (x := boxCoxKernel (-1) lam))
    rw [hbox, sub_self] at hcomp
    refine hcomp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [slope_def_field, sub_zero, show f 0 = 0 by simp [f], sub_zero, hbox]
  refine hlim_sub.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hlog : Real.log ((1 - (lam * x)⁻¹) / (1 - x⁻¹)) = f x⁻¹ := by
    rw [Real.log_div (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))).ne'
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)).ne']
    simp only [f, mul_inv]
  dsimp only; rw [hlog]; field_simp [hx0.ne']

/-- **Unconditional standing-hypothesis non-vacuity witness for Theorem 1 (``)**:
the shifted-Pareto model $X_j(\omega) = \mathrm{e}^{\omega_j} - 1$ on
`Measure.infinitePi (fun _ ↦ expMeasure 1)` with $k_n = \lfloor \sqrt{n} \rfloor$,
$\gamma = 1$, $\rho = -1$, and $\hat{\rho}_n \equiv -1$ satisfies `(E2)`, `(E4)`, `(E10)`,
$k_n \to \infty$, $k_n / n \to 0$, both second-order bias rate conditions, non-degeneracy, and
convergence in distribution on `weightedLogSpacing` to $\mathcal{N}(0, 1)$. -/
theorem exists_theorem1_shiftedPareto_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (k : ℕ → ℕ) (γ ρ : ℝ) (ρhat : ℕ → Ω → ℝ)
      (ℓ_F b_F ℓ_u b_u : ℝ → ℝ),
      0 < γ ∧ ρ < 0 ∧
      iIndepFun X P ∧
      (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ j, Measurable (X j)) ∧
      Continuous (cdf (P.map (X 0))) ∧
      IsParetoTypeTail (cdf (P.map (X 0))) γ ℓ_F ∧
      HasSecondOrderSlowVariation ℓ_F b_F ρ ∧
      IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u ∧
      HasSecondOrderSlowVariation ℓ_u b_u ρ ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ √(k n : ℝ) * b_u ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ √(k n : ℝ) *
        b_F ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0) ∧
      (∀ n, AEMeasurable (ρhat n) P) ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0)) ∧
      (∀ j, ∃ ω₁ ω₂, X j ω₁ ≠ X j ω₂) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ if hk : k n < n then √(k n : ℝ) * (wlsEviEst (k n) (ρhat n ω)
          (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) - γ) /
          (γ * √(wlsAsympVar ρ)) else 0)
        atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ Real.exp (ω j) - 1
  let k : ℕ → ℕ := Nat.sqrt
  let b : ℝ → ℝ := fun x ↦ x⁻¹
  have hmeas : ∀ j, Measurable (X j) := fun j ↦
    (Real.measurable_exp.comp (measurable_pi_apply j)).sub_const 1
  have hk_top : Tendsto k atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m * m, fun _ hn ↦ Nat.le_sqrt.mpr hn⟩
  have hk_sq : ∀ n : ℕ, (k n : ℝ) ^ 2 ≤ (n : ℝ) := fun n ↦ by
    rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hinv_nat
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_pow]; exact (div_le_div_of_nonneg_right (hk_sq n) (sq_nonneg _)).trans_eq
        (by field_simp [hn_pos.ne'])
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hs
    exact hs.congr (fun n ↦ Real.sqrt_sq (by positivity))
  have hb_rate_u : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ ↦ (√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) ^ 4) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hinv_nat
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpow4 : (√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) ^ 4 =
          ((k n : ℝ) ^ 2) ^ 3 / (n : ℝ) ^ 4 := by
        dsimp only [b]; rw [inv_div, mul_pow, show (√(k n : ℝ)) ^ 4 = (k n : ℝ) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
        ring
      rw [hpow4]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (hk_sq n) 3)
        (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
    have h2 : Tendsto (fun n : ℕ ↦ (√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) ^ 2) atTop (𝓝 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp h4
      rw [Real.sqrt_zero] at hs
      exact hs.congr (fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [show (√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) ^ 4 =
          ((√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)])
    have hs := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at hs
    exact hs.congr (fun n ↦ Real.sqrt_sq (by dsimp only [b]; positivity))
  have hb_rate_F : Tendsto (fun n ↦ √(k n : ℝ) *
      b ((P.map (X 0)).quantile (1 - 1 / ((n : ℝ) / (k n : ℝ))))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hb_rate_u.const_mul 2)
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
    have h2kn_le : 2 * k n ≤ n := by
      have hle := Nat.sqrt_le n; nlinarith [Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ n)]
    have hr_ge2 : 2 ≤ (n : ℝ) / (k n : ℝ) := (le_div_iff₀ hk_pos).mpr (by exact_mod_cast h2kn_le)
    have hq_ge : ((n : ℝ) / (k n : ℝ)) / 2 ≤ (n : ℝ) / (k n : ℝ) - 1 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      quantile_shiftedPareto (by linarith : 1 < (n : ℝ) / (k n : ℝ))]
    dsimp only [b]; rw [abs_of_pos (inv_pos.mpr (by linarith))]
    have hinv_le : ((n : ℝ) / (k n : ℝ) - 1)⁻¹ ≤ 2 * ((n : ℝ) / (k n : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hq_ge).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hclt := tendstoInDistribution_wlsEviEst_of_random_consistent_rho
    ⟨aemeasurable_id, Measure.map_id⟩ shiftedPareto_iIndepFun shiftedPareto_identDistrib hmeas
    shiftedPareto_cdf_continuous isParetoTypeTailQuantile_shiftedPareto
    hasSecondOrderSlowVariation_shiftedParetoQuantile hk_top hkn_zero hb_rate_u
    (fun _ ↦ aemeasurable_const)
    (fun _ hη ↦ tendsto_measureReal_of_tendsto_nhds (ρhat := fun _ ↦ (-1 : ℝ))
      tendsto_const_nhds hη)
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, k, 1, -1, fun _ _ ↦ -1,
    fun x ↦ (1 + x⁻¹)⁻¹, b, fun t ↦ 1 - t⁻¹, b,
    zero_lt_one, by norm_num, shiftedPareto_iIndepFun, shiftedPareto_identDistrib, hmeas,
    shiftedPareto_cdf_continuous, isParetoTypeTail_shiftedPareto,
    hasSecondOrderSlowVariation_shiftedPareto, isParetoTypeTailQuantile_shiftedPareto,
    hasSecondOrderSlowVariation_shiftedParetoQuantile, hk_top, hkn_zero, hb_rate_u, hb_rate_F,
    fun _ ↦ aemeasurable_const,
    fun _ hη ↦ tendsto_measureReal_of_tendsto_nhds (ρhat := fun _ ↦ (-1 : ℝ))
      tendsto_const_nhds hη,
    fun j ↦ ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩, hclt⟩
  simp only [X, Real.exp_zero, sub_self, ne_eq]
  linarith [Real.one_lt_exp_iff.mpr one_pos]

end Papers.arxiv_2110_08570
