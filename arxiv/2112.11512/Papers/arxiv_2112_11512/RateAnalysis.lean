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
public import Papers.arxiv_2112_11512.EnvelopeCorrelation
public import Papers.arxiv_2112_11512.SystemModel
/-!
# Average Achievable Rate Analysis and Multi-User NOMA Extension

Formalization under standard Lean axioms of the average achievable rate analysis for
transmitting user $T$ and reflecting user $R$, the OMA benchmark rate bounds, the multi-user
four-user NOMA extension, and concrete Section VI simulation parameter witnesses from Section III,
Section V, Section VI, Appendix C, and Appendix G of Wang, Badiu, Chen, and Coon
(`arXiv:2112.11512v2`).
## Main declarations

* `Papers.arxiv_2112_11512.integral_compositeGain_eq_expectedCompositeGain`,
  `Papers.arxiv_2112_11512.integral_compositeGain_prod_properComplexGaussian`:
  Appendix C decomposition of $\mathbb{E}[H_u]$ into diagonal ($N$) and off-diagonal
  ($\epsilon_u^2(\mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}}) - N)$) terms.
* `Papers.arxiv_2112_11512.integral_logb_one_add_le`,
  `Papers.arxiv_2112_11512.prop2_rateT_le_upperBound`,
  `Papers.arxiv_2112_11512.prop2_rateTUpperBound_vonMises`,
  `Papers.arxiv_2112_11512.prop2_rateTUpperBound_quantization`:
  Jensen's inequality for $\log_2(1 + X)$ and Proposition 2 upper bound $R_t \le R_t^*$.
* `Papers.arxiv_2112_11512.remark1_rateTUpperBound_perfectPhase`,
  `Papers.arxiv_2112_11512.remark2_rateTUpperBound_uniformPhase`,
  `Papers.arxiv_2112_11512.cor2_expectedCompositeGain_bounds`,
  `Papers.arxiv_2112_11512.cor2_expectedCompositeGain_lt`,
  `Papers.arxiv_2112_11512.remark3_rateTUpperBound_gt_uniformPhase`,
  `Papers.arxiv_2112_11512.cor3_omaRate_le_upperBound`:
  Remarks 1–3 and Corollaries 2–3 on $\mathbb{E}[H_t]$ bounds and OMA rate upper bounds.
* `Papers.arxiv_2112_11512.postSINR_TtoR_snr`, `Papers.arxiv_2112_11512.postSINR_R_snr`,
  `Papers.arxiv_2112_11512.tendsto_postSINR_TtoR_snr_atTop`,
  `Papers.arxiv_2112_11512.tendsto_postSINR_R_snr_atTop`,
  `Papers.arxiv_2112_11512.tendsto_rateR_snr_atTop`:
  large transmit-SNR limits $\gamma_{t \to r}, \gamma_r \to q_r^2 / q_t^2$ and
  $R_r \to \log_2(1 + q_r^2 / q_t^2)$ as $\gamma_0 \to \infty$.
* `Papers.arxiv_2112_11512.rateR_le_min_logb_integral`,
  `Papers.arxiv_2112_11512.integral_frac_le_frac_integral`,
  `Papers.arxiv_2112_11512.rateRUpperBoundFromGains_eq_ite`,
  `Papers.arxiv_2112_11512.rateR_le_rateRUpperBound`:
  two-stage Jensen upper bound $R_r \le R_r^*$ for finite transmit SNR.
* `Papers.arxiv_2112_11512.IsFourUserPathlossOrdered`,
  `Papers.arxiv_2112_11512.IsFourUserNOMAPower`,
  `Papers.arxiv_2112_11512.multiUserSINR`,
  `Papers.arxiv_2112_11512.rateTPrime`, `Papers.arxiv_2112_11512.rateRPrime`,
  `Papers.arxiv_2112_11512.rateTPrimeEffGain`, `Papers.arxiv_2112_11512.rateRPrimeEffGain`,
  `Papers.arxiv_2112_11512.rateTPrimeUpperBound`,
  `Papers.arxiv_2112_11512.rateRPrimeUpperBound`,
  `Papers.arxiv_2112_11512.prop7_rateTPrime_le_upperBound`,
  `Papers.arxiv_2112_11512.prop7_rateRPrime_le_upperBound`,
  `Papers.arxiv_2112_11512.remark9_tendsto_rateTPrime_atTop`,
  `Papers.arxiv_2112_11512.remark9_tendsto_rateRPrime_atTop`:
  Section V and Appendix G four-user NOMA rate analysis (Proposition 7 and Remarks 9–10).
* `Papers.arxiv_2112_11512.isPassiveIOS_sim`, `Papers.arxiv_2112_11512.isValidNOMAPower_sim`,
  `Papers.arxiv_2112_11512.isFourUserPathlossOrdered_sim`:
  concrete Section VI numerical setup non-vacuity witnesses.
## Source correspondence

* `irs.tex`:
  - Section III-A & Appendix C, Eq. (26)–(27), (30)–(37), Eq. (C.1)–(C.4):
    `integral_compositeGain_eq_expectedCompositeGain`,
    `integral_compositeGain_prod_properComplexGaussian`, `prop2_rateT_le_upperBound`,
    `prop2_rateTUpperBound_vonMises`, `prop2_rateTUpperBound_quantization`,
    `remark1_rateTUpperBound_perfectPhase`, `remark2_rateTUpperBound_uniformPhase`,
    `cor2_expectedCompositeGain_bounds`, `cor2_expectedCompositeGain_lt`,
    `remark3_rateTUpperBound_gt_uniformPhase`, `cor3_omaRate_le_upperBound`.
  - Section III-B, Eq. (38)–(45): `postSINR_TtoR_snr_eq_div_add_inv`,
    `tendsto_postSINR_TtoR_snr_atTop`, `tendsto_postSINR_R_snr_atTop`, `tendsto_rateR_snr_atTop`,
    `rateR_le_min_logb_integral`, `integral_frac_le_frac_integral`,
    `rateRUpperBoundFromGains_eq_ite`, `rateR_le_rateRUpperBound`.
  - Section V & Appendix G, Eq. (63)–(67), Eq. (G.1)–(G.3): `IsFourUserPathlossOrdered`,
    `IsFourUserNOMAPower`, `rateTPrime`, `rateRPrime`, `rateTPrimeEffGain_lt_rateREffGain`,
    `rateRPrimeEffGain_lt_rateREffGain`, `rateRPrimeUpperBound_eq_min_four`,
    `prop7_rateTPrime_le_upperBound`, `prop7_rateRPrime_le_upperBound`,
    `remark9_tendsto_rateTPrime_atTop`, `remark9_tendsto_rateRPrime_atTop`,
    `remark10_tendsto_rateTUpperBound_atTop`.
  - Section VI-A & VI-E simulation setup: `isPassiveIOS_sim`, `isValidNOMAPower_sim`,
    `pathloss_sim_lt`, `isFourUserPathlossOrdered_sim`, `isFourUserNOMAPower_sim`.
## Formalization Notes

None.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology Real Matrix ComplexOrder
namespace Papers.arxiv_2112_11512
/-! ### Section III-A & Appendix C: Expectation of Composite Channel Gain $H_u$ -/

/-- Appendix C, Eq. (C.1): when $\mathbb{E}[|u_n|^2 |h_n|^2] = 1$,
$\mathbb{E}[\sum_{n=1}^N |u_n|^2 |h_n|^2] = N$. -/
private theorem integral_sum_norm_sq_mul_norm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (u h : Ω → Fin N → ℂ)
    (hint : ∀ n : Fin N, Integrable (fun ω ↦ ‖u ω n‖ ^ 2 * ‖h ω n‖ ^ 2) μ)
    (hdiag : ∀ n : Fin N, ∫ ω, ‖u ω n‖ ^ 2 * ‖h ω n‖ ^ 2 ∂μ = 1) :
    ∫ ω, (∑ n : Fin N, ‖u ω n‖ ^ 2 * ‖h ω n‖ ^ 2) ∂μ = (N : ℝ) := by
  rw [integral_finsetSum _ fun n _ ↦ hint n]; simp_rw [hdiag]; simp
/-- Appendix C, Eq. (C.2): for symmetric $\mathbf{R}$, the off-diagonal sum of squared envelope
correlations equals $\mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}}) - N$. -/
theorem sum_offDiag_envelopeCorrMatrix_sq {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) :
    (∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2) =
      (envelopeCorrMatrix R * envelopeCorrMatrix R).trace - (N : ℝ) := by
  linarith [trace_mul_self_envelopeCorrMatrix hR]
/-- Appendix C, Eq. (C.3): off-diagonal cosine expectation sum
$\mathbb{E}[\sum_n \sum_{i \ne n} |u_n||h_n||u_i||h_i| \cos\phi_n \cos\phi_i] =
\epsilon_u^2 (\mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}}) - N)$. -/
theorem integral_offDiag_cos_compositeGain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm)
    (u h : Ω → Fin N → ℂ) (phi : Ω → Fin N → ℝ) (ε_u : ℝ)
    (hint : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      Integrable (fun ω ↦ ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.cos (phi ω n) * Real.cos (phi ω i))) μ)
    (hcos : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      ∫ ω, ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.cos (phi ω n) * Real.cos (phi ω i)) ∂μ =
        (envelopeCorrMatrix R n i) ^ 2 * ε_u ^ 2) :
    ∫ ω, (∑ n : Fin N, ∑ i ∈ Finset.univ.erase n,
        ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ * (Real.cos (phi ω n) * Real.cos (phi ω i))) ∂μ =
      ε_u ^ 2 * ((envelopeCorrMatrix R * envelopeCorrMatrix R).trace - (N : ℝ)) := by
  rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i hi ↦ hint n i hi]
  have hinner (n : Fin N) :
      ∫ ω, (∑ i ∈ Finset.univ.erase n,
        ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ * (Real.cos (phi ω n) * Real.cos (phi ω i))) ∂μ =
        ∑ i ∈ Finset.univ.erase n, (envelopeCorrMatrix R n i) ^ 2 * ε_u ^ 2 := by
    rw [integral_finsetSum _ fun i hi ↦ hint n i hi]
    exact Finset.sum_congr rfl fun i hi ↦ hcos n i hi
  simp_rw [hinner, ← Finset.sum_mul]; rw [sum_offDiag_envelopeCorrMatrix_sq hR, mul_comm]
/-- Appendix C, Eq. (C.4): off-diagonal sine expectation sum vanishes when each off-diagonal sine
cross-term has zero mean. -/
theorem integral_offDiag_sin_compositeGain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (u h : Ω → Fin N → ℂ) (phi : Ω → Fin N → ℝ)
    (hint : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      Integrable (fun ω ↦ ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.sin (phi ω n) * Real.sin (phi ω i))) μ)
    (hsin : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      ∫ ω, ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.sin (phi ω n) * Real.sin (phi ω i)) ∂μ = 0) :
    ∫ ω, (∑ n : Fin N, ∑ i ∈ Finset.univ.erase n,
        ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
          (Real.sin (phi ω n) * Real.sin (phi ω i))) ∂μ = 0 := by
  rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i hi ↦ hint n i hi]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [integral_finsetSum _ fun i hi ↦ hint n i hi]
  exact Finset.sum_eq_zero fun i hi ↦ hsin n i hi
/-- Appendix C main expectation identity (Eq. (27), Eq. (C.1)–(C.4)):
$\mathbb{E}[H_u] = N(1 - \epsilon_u^2) + \epsilon_u^2 \mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}})
= \mathrm{expectedCompositeGain}(\bar{\mathbf{R}}, \epsilon_u)$. -/
theorem integral_compositeGain_eq_expectedCompositeGain {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm)
    (u h : Ω → Fin N → ℂ) (phi : Ω → Fin N → ℝ) (ε_u : ℝ)
    (hint_diag : ∀ n : Fin N, Integrable (fun ω ↦ ‖u ω n‖ ^ 2 * ‖h ω n‖ ^ 2) μ)
    (hdiag : ∀ n : Fin N, ∫ ω, ‖u ω n‖ ^ 2 * ‖h ω n‖ ^ 2 ∂μ = 1)
    (hint_cos : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      Integrable (fun ω ↦ ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.cos (phi ω n) * Real.cos (phi ω i))) μ)
    (hcos : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      ∫ ω, ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.cos (phi ω n) * Real.cos (phi ω i)) ∂μ = (envelopeCorrMatrix R n i) ^ 2 * ε_u ^ 2)
    (hint_sin : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      Integrable (fun ω ↦ ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.sin (phi ω n) * Real.sin (phi ω i))) μ)
    (hsin : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      ∫ ω, ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ *
        (Real.sin (phi ω n) * Real.sin (phi ω i)) ∂μ = 0) :
    ∫ ω, compositeGain (u ω) (h ω) (phi ω) ∂μ =
      expectedCompositeGain (envelopeCorrMatrix R) ε_u := by
  let f1 : Ω → ℝ := fun ω ↦ ∑ n : Fin N, ‖u ω n‖ ^ 2 * ‖h ω n‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ ∑ n : Fin N, ∑ i ∈ Finset.univ.erase n,
    ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ * (Real.cos (phi ω n) * Real.cos (phi ω i))
  let f3 : Ω → ℝ := fun ω ↦ ∑ n : Fin N, ∑ i ∈ Finset.univ.erase n,
    ‖u ω n‖ * ‖h ω n‖ * ‖u ω i‖ * ‖h ω i‖ * (Real.sin (phi ω n) * Real.sin (phi ω i))
  have hpoint : (fun ω ↦ compositeGain (u ω) (h ω) (phi ω)) = fun ω ↦ f1 ω + (f2 ω + f3 ω) := by
    ext ω; dsimp [f1, f2, f3]; rw [compositeGain_eq_diag_add_offDiag]; congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint1 : Integrable f1 μ := integrable_finsetSum _ fun n _ ↦ hint_diag n
  have hint2 : Integrable f2 μ :=
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i hi ↦ hint_cos n i hi
  have hint3 : Integrable f3 μ :=
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun i hi ↦ hint_sin n i hi
  have hint23 : Integrable (fun ω ↦ f2 ω + f3 ω) μ := hint2.add hint3
  rw [hpoint, integral_add hint1 hint23, integral_add hint2 hint3]; dsimp [f1, f2, f3]
  rw [integral_sum_norm_sq_mul_norm_sq μ u h hint_diag hdiag,
    integral_offDiag_cos_compositeGain μ hR u h phi ε_u hint_cos hcos,
    integral_offDiag_sin_compositeGain μ u h phi hint_sin hsin, expectedCompositeGain_def]
  ring
private theorem integrable_prod_three_offDiag {N : ℕ}
    (μ_G : Measure (Fin N → ℂ)) (ν_phi : Measure (Fin N → ℝ))
    (n i : Fin N) (g : (Fin N → ℝ) → ℝ)
    (hint_G : Integrable (fun w : Fin N → ℂ ↦ ‖w n‖ * ‖w i‖) μ_G) (hint_g : Integrable g ν_phi) :
    Integrable (fun p : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ)) ↦
      ‖p.1 n‖ * ‖p.2.1 n‖ * ‖p.1 i‖ * ‖p.2.1 i‖ * g p.2.2) (μ_G.prod (μ_G.prod ν_phi)) := by
  have hrew : (fun p : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ)) ↦
      ‖p.1 n‖ * ‖p.2.1 n‖ * ‖p.1 i‖ * ‖p.2.1 i‖ * g p.2.2) =
      fun p ↦ (‖p.1 n‖ * ‖p.1 i‖) * ((‖p.2.1 n‖ * ‖p.2.1 i‖) * g p.2.2) := by ext p; ring
  rw [hrew]; exact hint_G.mul_prod (hint_G.mul_prod hint_g)
private theorem integral_prod_three_offDiag {N : ℕ}
    (μ_G : Measure (Fin N → ℂ)) [SFinite μ_G] (ν_phi : Measure (Fin N → ℝ)) [SFinite ν_phi]
    (n i : Fin N) (g : (Fin N → ℝ) → ℝ) :
    ∫ p : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ)),
        ‖p.1 n‖ * ‖p.2.1 n‖ * ‖p.1 i‖ * ‖p.2.1 i‖ * g p.2.2 ∂(μ_G.prod (μ_G.prod ν_phi)) =
      (∫ u : Fin N → ℂ, ‖u n‖ * ‖u i‖ ∂μ_G) ^ 2 * ∫ φ, g φ ∂ν_phi := by
  have hrew : (fun p : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ)) ↦
      ‖p.1 n‖ * ‖p.2.1 n‖ * ‖p.1 i‖ * ‖p.2.1 i‖ * g p.2.2) =
      fun p ↦ (‖p.1 n‖ * ‖p.1 i‖) * ((‖p.2.1 n‖ * ‖p.2.1 i‖) * g p.2.2) := by ext p; ring
  rw [hrew, integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ * ‖u i‖)
    (g := fun q : (Fin N → ℂ) × (Fin N → ℝ) ↦ (‖q.1 n‖ * ‖q.1 i‖) * g q.2),
    integral_prod_mul (f := fun h : Fin N → ℂ ↦ ‖h n‖ * ‖h i‖) (g := g)]
  ring
/-- Concrete product-measure evaluation of $\mathbb{E}[H_u]$ on independent proper complex Gaussian
fading channels $\mathbf{u}, \mathbf{h} \sim \mathcal{CN}(\mathbf{0}_N, \mathbf{R})$ and phase-error
distribution $\nu_\phi$: every envelope moment hypothesis is discharged from Proposition 1. -/
theorem integral_compositeGain_prod_properComplexGaussian {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR_symm : R.IsSymm)
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ m, R m m = 1)
    (ν_phi : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν_phi] (ε_u : ℝ)
    (hint_cos_phi : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      Integrable (fun φ : Fin N → ℝ ↦ Real.cos (φ n) * Real.cos (φ i)) ν_phi)
    (hcos_phi : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      ∫ φ, Real.cos (φ n) * Real.cos (φ i) ∂ν_phi = ε_u ^ 2)
    (hint_sin_phi : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      Integrable (fun φ : Fin N → ℝ ↦ Real.sin (φ n) * Real.sin (φ i)) ν_phi)
    (hsin_phi : ∀ n : Fin N, ∀ i ∈ Finset.univ.erase n,
      ∫ φ, Real.sin (φ n) * Real.sin (φ i) ∂ν_phi = 0) :
    let μ_G := TauCeti.Probability.properComplexGaussianMeasure 0 (R.map Complex.ofReal)
    ∫ p : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ)),
        compositeGain p.1 p.2.1 p.2.2 ∂(μ_G.prod (μ_G.prod ν_phi)) =
      expectedCompositeGain (envelopeCorrMatrix R) ε_u := by
  intro μ_G
  have hdiagC (m : Fin N) : (R.map Complex.ofReal) m m = 1 := by simp [hR_diag m]
  have hint_sq_G (n : Fin N) : Integrable (fun w : Fin N → ℂ ↦ ‖w n‖ ^ 2) μ_G := by
    have hmem := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (R.map Complex.ofReal) n 2 (by simp)).norm
    simpa using hmem.integrable_sq
  have hint_mul_G (n i : Fin N) : Integrable (fun w : Fin N → ℂ ↦ ‖w n‖ * ‖w i‖) μ_G :=
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (R.map Complex.ofReal) n 2 (by simp)).norm).integrable_mul
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (R.map Complex.ofReal) i 2 (by simp)).norm)
  have hsq_eval (n : Fin N) : ∫ w : Fin N → ℂ, ‖w n‖ ^ 2 ∂μ_G = 1 := by
    simpa [sq] using prop1_envelope_corr_diag hR_psd n (hdiagC n)
  apply integral_compositeGain_eq_expectedCompositeGain (μ_G.prod (μ_G.prod ν_phi)) hR_symm
    (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) ε_u
  · intro n
    simpa [mul_one] using (hint_sq_G n).mul_prod ((hint_sq_G n).mul_prod (integrable_const (1 : ℝ)))
  · intro n
    have hrew : (fun p : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ)) ↦
        ‖p.1 n‖ ^ 2 * ‖p.2.1 n‖ ^ 2) =
        fun p ↦ (‖p.1 n‖ ^ 2) * (‖p.2.1 n‖ ^ 2 * (1 : ℝ)) := by ext p; ring
    rw [hrew, integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2)
      (g := fun q : (Fin N → ℂ) × (Fin N → ℝ) ↦ ‖q.1 n‖ ^ 2 * (1 : ℝ)),
      integral_prod_mul (f := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) (g := fun _ : Fin N → ℝ ↦ (1 : ℝ)),
      hsq_eval n, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one, mul_one, mul_one]
  · exact fun n i hi ↦
      integrable_prod_three_offDiag μ_G ν_phi n i _ (hint_mul_G n i) (hint_cos_phi n i hi)
  · intro n i hi
    rw [integral_prod_three_offDiag μ_G ν_phi n i
      (fun φ : Fin N → ℝ ↦ Real.cos (φ n) * Real.cos (φ i)),
      ← envelopeCorrMatrix_eq_integral_norm_mul_norm hR_psd hR_diag n i, hcos_phi n i hi]
  · exact fun n i hi ↦
      integrable_prod_three_offDiag μ_G ν_phi n i _ (hint_mul_G n i) (hint_sin_phi n i hi)
  · intro n i hi
    rw [integral_prod_three_offDiag μ_G ν_phi n i
      (fun φ : Fin N → ℝ ↦ Real.sin (φ n) * Real.sin (φ i)), hsin_phi n i hi, mul_zero]
/-! ### Section III-A: Jensen's Inequality for $\log_2(1 + X)$, Proposition 2, Remarks 1–3,
and Corollaries 2–3 -/
/-- Tangent line upper bound $\log_2(1 + y) \le \log_2(1 + y_0) + \frac{y - y_0}{(1 + y_0)\ln 2}$
for $y, y_0 \ge 0$, witnessing the concavity of $y \mapsto \log_2(1 + y)$ on $[0, \infty)$. -/
private theorem logb_two_one_add_le_tangent {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) :
    Real.logb 2 (1 + y) ≤
      Real.logb 2 (1 + y₀) + ((1 + y₀) * Real.log 2)⁻¹ * (y - y₀) := by
  have h1y : 0 < 1 + y := by linarith
  have h1y₀ : 0 < 1 + y₀ := by linarith
  have hlog : Real.log ((1 + y) / (1 + y₀)) ≤ (1 + y) / (1 + y₀) - 1 := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos h1y h1y₀)]
    linarith [Real.add_one_le_exp ((1 + y) / (1 + y₀) - 1)]
  rw [Real.log_div h1y.ne' h1y₀.ne'] at hlog
  have hlog_le : Real.log (1 + y) ≤ Real.log (1 + y₀) + (y - y₀) / (1 + y₀) := by
    have hdiff : (1 + y) / (1 + y₀) - 1 = (y - y₀) / (1 + y₀) := by
      rw [div_sub_one h1y₀.ne']; ring
    linarith
  rw [Real.logb, Real.logb]
  calc Real.log (1 + y) / Real.log 2
      ≤ (Real.log (1 + y₀) + (y - y₀) / (1 + y₀)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le (Real.log_pos one_lt_two).le
    _ = Real.log (1 + y₀) / Real.log 2 + ((1 + y₀) * Real.log 2)⁻¹ * (y - y₀) := by
        rw [add_div, div_div, div_eq_inv_mul (y - y₀)]
/-- Nonnegativity $\log_2(1 + x) \ge 0$ for $x \ge 0$. -/
private theorem logb_two_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.logb 2 (1 + x) :=
  div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
/-- Monotonicity of $x \mapsto \log_2(1 + x)$ on $[0, \infty)$. -/
private theorem logb_two_one_add_le_logb_two_one_add {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
    (Real.log_pos one_lt_two).le
/-- Strict monotonicity of $x \mapsto \log_2(1 + x)$ on $[0, \infty)$. -/
private theorem logb_two_one_add_lt_logb_two_one_add {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Real.logb 2 (1 + x) < Real.logb 2 (1 + y) :=
  div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)
/-- **Jensen's inequality for $\log_2(1 + X)$**: for any a.e.-nonnegative integrable random variable
$X$ on a probability space $(\Omega, \mu)$ such that $\log_2(1 + X)$ is integrable,
$\mathbb{E}[\log_2(1 + X)] \le \log_2(1 + \mathbb{E}[X])$. -/
theorem integral_logb_one_add_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hX_int : Integrable X μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + X ω)) μ) :
    ∫ ω, Real.logb 2 (1 + X ω) ∂μ ≤ Real.logb 2 (1 + ∫ ω, X ω ∂μ) := by
  set y₀ : ℝ := ∫ ω, X ω ∂μ
  have hy₀ : 0 ≤ y₀ := integral_nonneg_of_ae hX_nn
  have hae : ∀ᵐ ω ∂μ,
      Real.logb 2 (1 + X ω) ≤
        Real.logb 2 (1 + y₀) + ((1 + y₀) * Real.log 2)⁻¹ * (X ω - y₀) := by
    filter_upwards [hX_nn] with ω hω; exact logb_two_one_add_le_tangent hω hy₀
  have hsub_int : Integrable (fun ω ↦ X ω - y₀) μ := hX_int.sub (integrable_const y₀)
  have hmul_int : Integrable (fun ω ↦ ((1 + y₀) * Real.log 2)⁻¹ * (X ω - y₀)) μ :=
    hsub_int.const_mul _
  have hint_rhs : Integrable
      (fun ω ↦ Real.logb 2 (1 + y₀) + ((1 + y₀) * Real.log 2)⁻¹ * (X ω - y₀)) μ :=
    (integrable_const _).add hmul_int
  refine (integral_mono_ae hlog_int hint_rhs hae).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) hmul_int, integral_const_mul,
    integral_sub hX_int (integrable_const y₀), integral_const, integral_const]
  simp [Measure.real_def, y₀]
/-- **Proposition 2** (`\label{prop22}`, Eq. (26) & (30)): Jensen upper bound
$R_t \le R_t^* = \log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2 (N(1 - \epsilon_t^2) +
\epsilon_t^2 \mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}})))$ on User $T$'s average achievable
rate. -/
theorem prop2_rateT_le_upperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ}
    {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) (H_t : Ω → ℝ)
    (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H_t ω) (hH_int : Integrable H_t μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α (H_t ω))) μ)
    (hH_mean : ∫ ω, H_t ω ∂μ = expectedCompositeGain R_bar ε_t) :
    rateT μ gamma_0 q_t eta_t α H_t ≤ rateTUpperBound gamma_0 q_t eta_t α ε_t R_bar := by
  rw [rateT_def, rateTUpperBound_def]
  have hsnr_nn : ∀ᵐ ω ∂μ, 0 ≤ postSNR_T gamma_0 q_t eta_t α (H_t ω) := by
    filter_upwards [hH_nn] with ω hω; rw [postSNR_T_def]; positivity
  have hsnr_int : Integrable (fun ω ↦ postSNR_T gamma_0 q_t eta_t α (H_t ω)) μ := by
    simp only [postSNR_T_def]; exact hH_int.const_mul (gamma_0 * q_t ^ 2 * eta_t * α ^ 2)
  refine (integral_logb_one_add_le μ hsnr_nn hsnr_int hlog_int).trans (le_of_eq ?_)
  congr 2; simp only [postSNR_T_def, integral_const_mul, hH_mean]
/-- **Proposition 2 for von Mises phase estimation errors** (Eq. (30) & (32)):
when $\epsilon_t = \mathbb{E}[\cos\phi_n^t]$ under `vonMisesPhaseErrorPDF κ_t`, $R_t^*$ is evaluated
at $\epsilon_t = I_1(\kappa_t) / I_0(\kappa_t)$. -/
theorem prop2_rateTUpperBound_vonMises {N : ℕ} (gamma_0 q_t eta_t α κ_t : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTUpperBound gamma_0 q_t eta_t α
        (∫ θ in -Real.pi..Real.pi, Real.cos θ * vonMisesPhaseErrorPDF κ_t θ) R_bar =
      rateTUpperBound gamma_0 q_t eta_t α (Real.besselI 1 κ_t / Real.besselI 0 κ_t) R_bar := by
  rw [integral_cos_mul_vonMisesPhaseErrorPDF, vonMisesPhaseFactor_def]
/-- **Proposition 2 for $b$-bit phase quantization errors** (Eq. (30) & (33)):
when $\epsilon_t = \mathbb{E}[\cos\phi_n^t]$ under $b$-bit uniform quantization, $R_t^*$ is
evaluated at $\epsilon_t = \frac{2^b \sin(\pi / 2^b)}{\pi}$. -/
theorem prop2_rateTUpperBound_quantization {N : ℕ} (gamma_0 q_t eta_t α b : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTUpperBound gamma_0 q_t eta_t α
        (∫ θ in -quantizationHalfWidth b..quantizationHalfWidth b,
          Real.cos θ * ((2 : ℝ) ^ b / (2 * Real.pi))) R_bar =
      rateTUpperBound gamma_0 q_t eta_t α
        ((2 : ℝ) ^ b * Real.sin (Real.pi / (2 : ℝ) ^ b) / Real.pi) R_bar := by
  rw [integral_cos_mul_quantizationPhaseErrorPDF_support, quantizationPhaseFactor_def]
/-- **Remark 1** (Eq. (34)): for perfect phase adjustment ($\phi_n^t = 0$, so $\epsilon_t = 1$),
$R_t^* = \log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2
\mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}}))$. -/
@[simp]
theorem remark1_rateTUpperBound_perfectPhase {N : ℕ} (gamma_0 q_t eta_t α : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTUpperBound gamma_0 q_t eta_t α 1 R_bar =
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * (R_bar * R_bar).trace) := by
  simp [rateTUpperBound_def]
/-- **Remark 2** (Eq. (35)): when the phase errors are uniformly distributed over $[-\pi, \pi)$
($\epsilon_t = 0$), $R_t^* = \log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2 N)$. -/
@[simp]
theorem remark2_rateTUpperBound_uniformPhase {N : ℕ} (gamma_0 q_t eta_t α : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTUpperBound gamma_0 q_t eta_t α 0 R_bar =
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * (N : ℝ)) := by
  simp [rateTUpperBound_def]
private theorem sum_offDiag_const_one (N : ℕ) :
    (∑ m : Fin N, ∑ _n ∈ Finset.univ.erase m, (1 : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hrow (m : Fin N) : (∑ _n ∈ Finset.univ.erase m, (1 : ℝ)) = (N : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- Explicit off-diagonal expansion of `expectedCompositeGain (envelopeCorrMatrix R) ε`:
$\mathbb{E}[H_u] = N + \epsilon^2 \sum_m \sum_{n \ne m} \bar{R}_{m,n}^2$. -/
theorem expectedCompositeGain_envelopeCorrMatrix_eq {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) (ε : ℝ) :
    expectedCompositeGain (envelopeCorrMatrix R) ε =
      (N : ℝ) + ε ^ 2 * ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2 := by
  rw [expectedCompositeGain_def, trace_mul_self_envelopeCorrMatrix hR]; ring
/-- Lower bound $\mathbb{E}[H_u] \ge N$ for any symmetric correlation matrix $\mathbf{R}$. -/
theorem natCast_le_expectedCompositeGain_envelopeCorrMatrix {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) (ε : ℝ) :
    (N : ℝ) ≤ expectedCompositeGain (envelopeCorrMatrix R) ε := by
  rw [expectedCompositeGain_envelopeCorrMatrix_eq hR]
  have hsum : 0 ≤ ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  linarith [mul_nonneg (sq_nonneg ε) hsum]
/-- **Corollary 2** (Eq. (36)): for any symmetric correlation matrix $\mathbf{R}$ with
$|R_{m,n}| \le 1$, the expected composite channel gain satisfies
$N + \frac{\pi^2 N(N - 1)}{16} \epsilon_t^2 \le \mathbb{E}[H_t] \le N + N(N - 1)\epsilon_t^2$. -/
theorem cor2_expectedCompositeGain_bounds {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) (hR_le : ∀ m n : Fin N, |R m n| ≤ 1) (ε_t : ℝ) :
    (N : ℝ) + Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2 ≤
      expectedCompositeGain (envelopeCorrMatrix R) ε_t ∧
    expectedCompositeGain (envelopeCorrMatrix R) ε_t ≤
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ε_t ^ 2 := by
  rw [expectedCompositeGain_envelopeCorrMatrix_eq hR]
  have hterm_lo (m n : Fin N) : (Real.pi / 4) ^ 2 ≤ (envelopeCorrMatrix R m n) ^ 2 := by
    nlinarith [pi_div_four_le_envelopeCorrMatrix R m n (hR_le m n), Real.pi_pos]
  have hterm_hi (m n : Fin N) : (envelopeCorrMatrix R m n) ^ 2 ≤ 1 := by
    nlinarith [pi_div_four_le_envelopeCorrMatrix R m n (hR_le m n),
      envelopeCorrMatrix_le_one R m n (hR_le m n), Real.pi_pos]
  have hsum_lo :
      (N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 4) ^ 2 ≤
        ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2 := by
    calc (N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 4) ^ 2
        = (∑ m : Fin N, ∑ _n ∈ Finset.univ.erase m, (1 : ℝ)) * (Real.pi / 4) ^ 2 := by
          rw [sum_offDiag_const_one]
      _ = ∑ m : Fin N, ∑ _n ∈ Finset.univ.erase m, (Real.pi / 4) ^ 2 := by
          simp_rw [Finset.sum_mul, one_mul]
      _ ≤ ∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hterm_lo m n
  have hsum_hi :
      (∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2) ≤
        (N : ℝ) * ((N : ℝ) - 1) := by
    calc (∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2)
        ≤ ∑ m : Fin N, ∑ _n ∈ Finset.univ.erase m, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hterm_hi m n
      _ = (N : ℝ) * ((N : ℝ) - 1) := sum_offDiag_const_one N
  constructor
  · have hm := mul_le_mul_of_nonneg_left hsum_lo (sq_nonneg ε_t)
    linarith [show ε_t ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (Real.pi / 4) ^ 2) =
      Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2 by ring]
  · have hm := mul_le_mul_of_nonneg_left hsum_hi (sq_nonneg ε_t)
    linarith
/-- **Corollary 2 strict upper bound** (Eq. (36)): when $N \ge 2$, $\epsilon_t \ne 0$, and the
off-diagonal correlations satisfy $|R_{m,n}| < 1$ for $m \ne n$,
$\mathbb{E}[H_t] < N + N(N - 1)\epsilon_t^2$. -/
theorem cor2_expectedCompositeGain_lt {N : ℕ} (hN : 2 ≤ N)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm)
    (hR_lt : ∀ m n : Fin N, m ≠ n → |R m n| < 1) {ε_t : ℝ} (hε : ε_t ≠ 0) :
    expectedCompositeGain (envelopeCorrMatrix R) ε_t <
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ε_t ^ 2 := by
  rw [expectedCompositeGain_envelopeCorrMatrix_eq hR]
  have hterm_lt (m : Fin N) (n : Fin N) (hn : n ∈ Finset.univ.erase m) :
      (envelopeCorrMatrix R m n) ^ 2 < 1 := by
    have hne : m ≠ n := (Finset.ne_of_mem_erase hn).symm
    rw [envelopeCorrMatrix_of_ne R hne]
    have habs : |R m n| < 1 := hR_lt m n hne
    have hsq_lt : R m n ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    have hlt1 : envelopeCorr (R m n ^ 2) < 1 := envelopeCorr_lt_one ⟨sq_nonneg _, hsq_lt⟩
    have hlo : Real.pi / 4 ≤ envelopeCorr (R m n ^ 2) :=
      pi_div_four_le_envelopeCorr ⟨sq_nonneg _, hsq_lt.le⟩
    nlinarith [Real.pi_pos]
  let m₀ : Fin N := ⟨0, by omega⟩
  let n₀ : Fin N := ⟨1, by omega⟩
  have hn₀ : n₀ ∈ Finset.univ.erase m₀ :=
    Finset.mem_erase.mpr ⟨by simp [m₀, n₀], Finset.mem_univ n₀⟩
  have hsum_lt :
      (∑ m : Fin N, ∑ n ∈ Finset.univ.erase m, (envelopeCorrMatrix R m n) ^ 2) <
        (N : ℝ) * ((N : ℝ) - 1) := by
    rw [← sum_offDiag_const_one N]
    refine Finset.sum_lt_sum (fun m _ ↦ Finset.sum_le_sum fun n hn ↦ (hterm_lt m n hn).le)
      ⟨m₀, Finset.mem_univ m₀, ?_⟩
    exact Finset.sum_lt_sum (fun n hn ↦ (hterm_lt m₀ n hn).le) ⟨n₀, hn₀, hterm_lt m₀ n₀ hn₀⟩
  have hm := mul_lt_mul_of_pos_left hsum_lt (sq_pos_of_ne_zero hε)
  linarith
/-- **Remark 3**: when $\epsilon_t \ne 0$ and $N \ge 2$, the quadratic $N(N - 1)$
off-diagonal array gain ensures that $R_t^*$ is lower-bounded by a $\log_2(\Theta(N^2))$ expression
and strictly exceeds the uniform phase-error bound $\log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2 N)$
of Remark 2. -/
theorem remark3_rateTUpperBound_gt_uniformPhase {N : ℕ} (hN : 2 ≤ N)
    {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0)
    (heta : 0 < eta_t) (hα : α ≠ 0) (hε : ε_t ≠ 0)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) (hR_le : ∀ m n : Fin N, |R m n| ≤ 1) :
    rateTUpperBound gamma_0 q_t eta_t α 0 (envelopeCorrMatrix R) <
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 *
        ((N : ℝ) + Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2)) ∧
    Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 *
        ((N : ℝ) + Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2)) ≤
      rateTUpperBound gamma_0 q_t eta_t α ε_t (envelopeCorrMatrix R) := by
  have hcoef : 0 < gamma_0 * q_t ^ 2 * eta_t * α ^ 2 :=
    mul_pos (mul_pos (mul_pos hg0 (sq_pos_of_ne_zero hqt)) heta) (sq_pos_of_ne_zero hα)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hquad_pos : 0 < Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2 := by
    have : 0 < (N : ℝ) - 1 := by linarith
    have : 0 < ε_t ^ 2 := sq_pos_of_ne_zero hε
    positivity
  constructor
  · rw [remark2_rateTUpperBound_uniformPhase]
    refine logb_two_one_add_lt_logb_two_one_add (by positivity) ?_; nlinarith
  · rw [rateTUpperBound_def]
    refine logb_two_one_add_le_logb_two_one_add (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (cor2_expectedCompositeGain_bounds hR hR_le ε_t).1 hcoef.le
/-- **Corollary 3** (Eq. (37a)–(37b)): Jensen upper bound $\tilde{R}_u \le \tilde{R}_u^*$ on the OMA
average achievable rate of user $u \in \{t, r\}$. -/
theorem cor3_omaRate_le_upperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ}
    {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_u)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) (H_u : Ω → ℝ)
    (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H_u ω) (hH_int : Integrable H_u μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + omaSNR gamma_0 eta_u (H_u ω))) μ)
    (hH_mean : ∫ ω, H_u ω ∂μ = expectedCompositeGain R_bar ε_u) :
    omaRate μ gamma_0 eta_u H_u ≤ omaRateUpperBound gamma_0 eta_u ε_u R_bar := by
  rw [omaRate_def, omaRateUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsnr_nn : ∀ᵐ ω ∂μ, 0 ≤ omaSNR gamma_0 eta_u (H_u ω) := by
    filter_upwards [hH_nn] with ω hω; rw [omaSNR_def]; positivity
  have hsnr_int : Integrable (fun ω ↦ omaSNR gamma_0 eta_u (H_u ω)) μ := by
    simp only [omaSNR_def]; exact hH_int.const_mul (gamma_0 * eta_u)
  refine (integral_logb_one_add_le μ hsnr_nn hsnr_int hlog_int).trans (le_of_eq ?_)
  congr 2; simp only [omaSNR_def, integral_const_mul, hH_mean]
/-! ### Section III-B.1: Large Transmit SNR Analysis for User $R$ (Eq. (38)–(40)) -/

/-- Post-adjustment SIC SINR $\gamma_{t \to r}$ parameterized by transmit SNR $\gamma_0$. -/
def postSINR_TtoR_snr (gamma_0 q_t q_r eta_t α H_t : ℝ) : ℝ :=
  (gamma_0 * q_r ^ 2 * eta_t * α ^ 2 * H_t) / (gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * H_t + 1)
/-- Post-adjustment SINR $\gamma_r$ of user $R$ parameterized by transmit SNR $\gamma_0$. -/
def postSINR_R_snr (gamma_0 q_t q_r eta_r β H_r : ℝ) : ℝ :=
  (gamma_0 * q_r ^ 2 * eta_r * β ^ 2 * H_r) / (gamma_0 * q_t ^ 2 * eta_r * β ^ 2 * H_r + 1)
/-- Unfolds `postSINR_TtoR_snr`. -/
@[simp, grind =]
theorem postSINR_TtoR_snr_def (gamma_0 q_t q_r eta_t α H_t : ℝ) :
    postSINR_TtoR_snr gamma_0 q_t q_r eta_t α H_t =
      (gamma_0 * q_r ^ 2 * eta_t * α ^ 2 * H_t) /
        (gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * H_t + 1) := by rfl
/-- Unfolds `postSINR_R_snr`. -/
@[simp, grind =]
theorem postSINR_R_snr_def (gamma_0 q_t q_r eta_r β H_r : ℝ) :
    postSINR_R_snr gamma_0 q_t q_r eta_r β H_r =
      (gamma_0 * q_r ^ 2 * eta_r * β ^ 2 * H_r) /
        (gamma_0 * q_t ^ 2 * eta_r * β ^ 2 * H_r + 1) := by rfl
/-- Equivalence of `postSINR_TtoR` and `postSINR_TtoR_snr` for $\sigma_0^2 \ne 0$. -/
theorem postSINR_TtoR_eq_postSINR_TtoR_snr {P q_t q_r eta_t α sigma_0_sq H_t : ℝ}
    (hσ : sigma_0_sq ≠ 0) :
    postSINR_TtoR P q_t q_r eta_t α sigma_0_sq H_t =
      postSINR_TtoR_snr (transmitSNR P sigma_0_sq) q_t q_r eta_t α H_t := by
  rw [postSINR_TtoR_def, postSINR_TtoR_snr_def, transmitSNR_def]; field_simp [hσ]
/-- Equivalence of `postSINR_R` and `postSINR_R_snr` for $\sigma_0^2 \ne 0$. -/
theorem postSINR_R_eq_postSINR_R_snr {P q_t q_r eta_r β sigma_0_sq H_r : ℝ}
    (hσ : sigma_0_sq ≠ 0) :
    postSINR_R P q_t q_r eta_r β sigma_0_sq H_r =
      postSINR_R_snr (transmitSNR P sigma_0_sq) q_t q_r eta_r β H_r := by
  rw [postSINR_R_def, postSINR_R_snr_def, transmitSNR_def]; field_simp [hσ]
/-- Section III-B.1, Eq. (38):
$\gamma_{t \to r} = \frac{q_r^2}{q_t^2 + (\gamma_0 \eta_t \alpha^2 H_t)^{-1}}$
whenever $\gamma_0 \eta_t \alpha^2 H_t \ne 0$. -/
theorem postSINR_TtoR_snr_eq_div_add_inv {gamma_0 q_t q_r eta_t α H_t : ℝ}
    (h : gamma_0 * eta_t * α ^ 2 * H_t ≠ 0) :
    postSINR_TtoR_snr gamma_0 q_t q_r eta_t α H_t =
      q_r ^ 2 / (q_t ^ 2 + (gamma_0 * eta_t * α ^ 2 * H_t)⁻¹) := by
  rw [postSINR_TtoR_snr_def]
  calc (gamma_0 * q_r ^ 2 * eta_t * α ^ 2 * H_t) /
        (gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * H_t + 1)
      = ((gamma_0 * eta_t * α ^ 2 * H_t) * q_r ^ 2) /
        ((gamma_0 * eta_t * α ^ 2 * H_t) *
          (q_t ^ 2 + (gamma_0 * eta_t * α ^ 2 * H_t)⁻¹)) := by
        congr 1; · ring
        · rw [mul_add, mul_inv_cancel₀ h]; ring
    _ = q_r ^ 2 / (q_t ^ 2 + (gamma_0 * eta_t * α ^ 2 * H_t)⁻¹) := mul_div_mul_left _ _ h
/-- Section III-B.1, Eq. (38) for user $R$:
$\gamma_r = \frac{q_r^2}{q_t^2 + (\gamma_0 \eta_r \beta^2 H_r)^{-1}}$ whenever
$\gamma_0 \eta_r \beta^2 H_r \ne 0$. -/
theorem postSINR_R_snr_eq_div_add_inv {gamma_0 q_t q_r eta_r β H_r : ℝ}
    (h : gamma_0 * eta_r * β ^ 2 * H_r ≠ 0) :
    postSINR_R_snr gamma_0 q_t q_r eta_r β H_r =
      q_r ^ 2 / (q_t ^ 2 + (gamma_0 * eta_r * β ^ 2 * H_r)⁻¹) := by
  simpa [postSINR_R_snr_def, postSINR_TtoR_snr_def] using
    postSINR_TtoR_snr_eq_div_add_inv (q_t := q_t) (q_r := q_r) h
theorem postSINR_TtoR_snr_nonneg {gamma_0 q_t q_r eta_t α H_t : ℝ}
    (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t) (hH : 0 ≤ H_t) :
    0 ≤ postSINR_TtoR_snr gamma_0 q_t q_r eta_t α H_t := by
  rw [postSINR_TtoR_snr_def]; positivity
theorem postSINR_TtoR_snr_le_div {gamma_0 q_t q_r eta_t α H_t : ℝ}
    (hg0 : 0 ≤ gamma_0) (hqt : q_t ≠ 0) (heta : 0 ≤ eta_t) (hH : 0 ≤ H_t) :
    postSINR_TtoR_snr gamma_0 q_t q_r eta_t α H_t ≤ q_r ^ 2 / q_t ^ 2 := by
  rw [postSINR_TtoR_snr_def]
  have hqt2 : 0 < q_t ^ 2 := sq_pos_of_ne_zero hqt
  have hden : 0 < gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * H_t + 1 := by positivity
  rw [div_le_div_iff₀ hden hqt2]; nlinarith [sq_nonneg q_r]
/-- Section III-B.1, Eq. (39): as $\gamma_0 \to \infty$, $\gamma_{t \to r} \to q_r^2 / q_t^2$. -/
theorem tendsto_postSINR_TtoR_snr_atTop {q_t q_r eta_t α H_t : ℝ}
    (hqt : q_t ≠ 0) (heta : 0 < eta_t) (hα : α ≠ 0) (hH : 0 < H_t) :
    Tendsto (fun gamma_0 ↦ postSINR_TtoR_snr gamma_0 q_t q_r eta_t α H_t)
      atTop (𝓝 (q_r ^ 2 / q_t ^ 2)) := by
  have hc : 0 < eta_t * α ^ 2 * H_t := mul_pos (mul_pos heta (sq_pos_of_ne_zero hα)) hH
  have hinv : Tendsto (fun gamma_0 : ℝ ↦ (gamma_0 * (eta_t * α ^ 2 * H_t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hc tendsto_id)
  have hlim : Tendsto
      (fun gamma_0 : ℝ ↦ q_r ^ 2 / (q_t ^ 2 + (gamma_0 * (eta_t * α ^ 2 * H_t))⁻¹))
      atTop (𝓝 (q_r ^ 2 / (q_t ^ 2 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by simpa using pow_ne_zero 2 hqt)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma_0 hg0
  have hne : gamma_0 * eta_t * α ^ 2 * H_t ≠ 0 := by
    have : gamma_0 * eta_t * α ^ 2 * H_t = gamma_0 * (eta_t * α ^ 2 * H_t) := by ring
    rw [this]; exact (mul_pos hg0 hc).ne'
  rw [postSINR_TtoR_snr_eq_div_add_inv hne]; ring_nf
/-- Section III-B.1, Eq. (39) for user $R$: as $\gamma_0 \to \infty$,
$\gamma_r \to q_r^2 / q_t^2$. -/
theorem tendsto_postSINR_R_snr_atTop {q_t q_r eta_r β H_r : ℝ}
    (hqt : q_t ≠ 0) (heta : 0 < eta_r) (hβ : β ≠ 0) (hH : 0 < H_r) :
    Tendsto (fun gamma_0 ↦ postSINR_R_snr gamma_0 q_t q_r eta_r β H_r)
      atTop (𝓝 (q_r ^ 2 / q_t ^ 2)) := by
  simpa [postSINR_R_snr_def, postSINR_TtoR_snr_def] using
    tendsto_postSINR_TtoR_snr_atTop (q_r := q_r) hqt heta hβ hH
/-- Dominated convergence helper for expectations of bounded nonnegative rate integrands. -/
private theorem tendsto_integral_of_nonneg_le_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : ℝ → Ω → ℝ} {C : ℝ}
    (hmeas : ∀ gamma_0, AEStronglyMeasurable (F gamma_0) μ)
    (hbound : ∀ᶠ gamma_0 in atTop, ∀ᵐ ω ∂μ, 0 ≤ F gamma_0 ω ∧ F gamma_0 ω ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun gamma_0 ↦ F gamma_0 ω) atTop (𝓝 C)) :
    Tendsto (fun gamma_0 ↦ ∫ ω, F gamma_0 ω ∂μ) atTop (𝓝 C) := by
  have hconst : ∫ _ω : Ω, C ∂μ = C := by simp [integral_const, Measure.real_def]
  rw [← hconst]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ |C|)
    (Eventually.of_forall hmeas) ?_ (integrable_const _) hlim
  filter_upwards [hbound] with gamma_0 hγ
  filter_upwards [hγ] with ω ⟨hnn, hle⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle.trans (le_abs_self C)
private theorem tendsto_logb_two_one_add {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun x ↦ Real.logb 2 (1 + f x)) atTop (𝓝 (Real.logb 2 (1 + a))) := by
  have hpos : 1 + a ≠ 0 := by linarith
  have hc : ContinuousAt (fun y : ℝ ↦ Real.logb 2 (1 + y)) a :=
    ((Real.continuousAt_log hpos).comp
      (continuous_const.add continuous_id).continuousAt).div_const (Real.log 2)
  exact hc.tendsto.comp hf
/-- Section III-B.1, Eq. (40): as $\gamma_0 \to \infty$, User $R$'s average
achievable rate $R_r(\gamma_0)$ converges to $\log_2(1 + q_r^2 / q_t^2)$. -/
theorem tendsto_rateR_snr_atTop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q_t q_r eta_t eta_r α β : ℝ}
    (hqt : q_t ≠ 0) (heta_t : 0 < eta_t) (heta_r : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    {H_t H_r : Ω → ℝ} (hHt_meas : AEStronglyMeasurable H_t μ)
    (hHr_meas : AEStronglyMeasurable H_r μ) (hH_pos : ∀ᵐ ω ∂μ, 0 < H_t ω ∧ 0 < H_r ω) :
    Tendsto
      (fun gamma_0 ↦ ∫ ω,
        min (Real.logb 2 (1 + postSINR_TtoR_snr gamma_0 q_t q_r eta_t α (H_t ω)))
            (Real.logb 2 (1 + postSINR_R_snr gamma_0 q_t q_r eta_r β (H_r ω))) ∂μ)
      atTop (𝓝 (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  refine tendsto_integral_of_nonneg_le_const μ (fun gamma_0 ↦ ?_) ?_ ?_
  · have hm1 : Measurable fun x : ℝ ↦
        Real.logb 2 (1 + postSINR_TtoR_snr gamma_0 q_t q_r eta_t α x) := by
      simp only [postSINR_TtoR_snr_def, Real.logb]; fun_prop
    have hm2 : Measurable fun x : ℝ ↦
        Real.logb 2 (1 + postSINR_R_snr gamma_0 q_t q_r eta_r β x) := by
      simp only [postSINR_R_snr_def, Real.logb]; fun_prop
    exact ((hm1.comp_aemeasurable hHt_meas.aemeasurable).aestronglyMeasurable).inf
      ((hm2.comp_aemeasurable hHr_meas.aemeasurable).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with gamma_0 hg0
    filter_upwards [hH_pos] with ω ⟨hHt, hHr⟩
    refine ⟨le_min (logb_two_one_add_nonneg (postSINR_TtoR_snr_nonneg hg0 heta_t.le hHt.le))
      (logb_two_one_add_nonneg (postSINR_TtoR_snr_nonneg hg0 heta_r.le hHr.le)),
      (min_le_left _ _).trans (logb_two_one_add_le_logb_two_one_add
        (postSINR_TtoR_snr_nonneg hg0 heta_t.le hHt.le)
        (postSINR_TtoR_snr_le_div hg0 hqt heta_t.le hHt.le))⟩
  · filter_upwards [hH_pos] with ω ⟨hHt, hHr⟩
    have hq_nn : 0 ≤ q_r ^ 2 / q_t ^ 2 := by positivity
    simpa only [min_self] using
      (tendsto_logb_two_one_add hq_nn
        (tendsto_postSINR_TtoR_snr_atTop hqt heta_t hα hHt)).min
      (tendsto_logb_two_one_add hq_nn
        (tendsto_postSINR_R_snr_atTop hqt heta_r hβ hHr))
/-! ### Section III-B.2: Finite Transmit SNR Two-Stage Jensen Upper Bound (Eq. (41)–(45)) -/

/-- Section III-B.2, Eq. (41): first-stage Jensen upper bound
$R_r \le \min\{\log_2(1 + \mathbb{E}[\gamma_{t \to r}]), \log_2(1 + \mathbb{E}[\gamma_r])\}$. -/
theorem rateR_le_min_logb_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {P q_t q_r eta_t eta_r α β sigma_0_sq : ℝ}
    (hP : 0 ≤ P) (heta_t : 0 ≤ eta_t) (heta_r : 0 ≤ eta_r) (hσ : 0 < sigma_0_sq)
    {H_t H_r : Ω → ℝ} (hHt_nn : ∀ᵐ ω ∂μ, 0 ≤ H_t ω) (hHr_nn : ∀ᵐ ω ∂μ, 0 ≤ H_r ω)
    (hγ1_int : Integrable (fun ω ↦ postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω)) μ)
    (hγ2_int : Integrable (fun ω ↦ postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω)) μ)
    (hlog1_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω))) μ)
    (hlog2_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω))) μ) :
    rateR μ P q_t q_r eta_t eta_r α β sigma_0_sq H_t H_r ≤
      min (Real.logb 2 (1 + ∫ ω, postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω) ∂μ))
          (Real.logb 2 (1 + ∫ ω, postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω) ∂μ)) := by
  rw [rateR_def]
  have hmin_int := hlog1_int.inf hlog2_int
  have hγ1_nn : ∀ᵐ ω ∂μ, 0 ≤ postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω) := by
    filter_upwards [hHt_nn] with ω hω; rw [postSINR_TtoR_def]; positivity
  have hγ2_nn : ∀ᵐ ω ∂μ, 0 ≤ postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω) := by
    filter_upwards [hHr_nn] with ω hω; rw [postSINR_R_def]; positivity
  exact le_min
    ((integral_mono hmin_int hlog1_int fun _ ↦ min_le_left _ _).trans
      (integral_logb_one_add_le μ hγ1_nn hγ1_int hlog1_int))
    ((integral_mono hmin_int hlog2_int fun _ ↦ min_le_right _ _).trans
      (integral_logb_one_add_le μ hγ2_nn hγ2_int hlog2_int))
/-- Concavity tangent inequality for the fractional SINR function $x \mapsto \frac{a x}{b x + c}$
on $[0, \infty)$ for $a, b \ge 0$ and $c > 0$. -/
private theorem frac_le_tangent {a b c x x₀ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) :
    (a * x) / (b * x + c) ≤
      (a * x₀) / (b * x₀ + c) + (a * c / (b * x₀ + c) ^ 2) * (x - x₀) := by
  have hdx : 0 < b * x + c := by positivity
  have hdx₀ : 0 < b * x₀ + c := by positivity
  have hdiff : ((a * x₀) / (b * x₀ + c) + (a * c / (b * x₀ + c) ^ 2) * (x - x₀)) -
      (a * x) / (b * x + c) =
      (a * b * c * (x - x₀) ^ 2) / ((b * x + c) * (b * x₀ + c) ^ 2) := by
    field_simp [hdx.ne', hdx₀.ne']; ring
  have hpos : 0 ≤ (a * b * c * (x - x₀) ^ 2) / ((b * x + c) * (b * x₀ + c) ^ 2) := by positivity
  linarith
/-- **Jensen's inequality for the fractional SINR function $x \mapsto \frac{a x}{b x + c}$**:
for $a, b \ge 0$, $c > 0$, and an a.e.-nonnegative integrable random variable $X$ on a probability
space $(\Omega, \mu)$,
$\mathbb{E}\left[\frac{a X}{b X + c}\right] \le \frac{a \mathbb{E}[X]}{b \mathbb{E}[X] + c}$. -/
theorem integral_frac_le_frac_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    {X : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hX_int : Integrable X μ)
    (hfrac_int : Integrable (fun ω ↦ (a * X ω) / (b * X ω + c)) μ) :
    ∫ ω, (a * X ω) / (b * X ω + c) ∂μ ≤
      (a * ∫ ω, X ω ∂μ) / (b * ∫ ω, X ω ∂μ + c) := by
  set x₀ : ℝ := ∫ ω, X ω ∂μ
  have hx₀ : 0 ≤ x₀ := integral_nonneg_of_ae hX_nn
  have hae : ∀ᵐ ω ∂μ,
      (a * X ω) / (b * X ω + c) ≤
        (a * x₀) / (b * x₀ + c) + (a * c / (b * x₀ + c) ^ 2) * (X ω - x₀) := by
    filter_upwards [hX_nn] with ω hω; exact frac_le_tangent ha hb hc hω hx₀
  have hsub_int : Integrable (fun ω ↦ X ω - x₀) μ := hX_int.sub (integrable_const x₀)
  have hmul_int : Integrable (fun ω ↦ (a * c / (b * x₀ + c) ^ 2) * (X ω - x₀)) μ :=
    hsub_int.const_mul _
  have hint_rhs : Integrable
      (fun ω ↦ (a * x₀) / (b * x₀ + c) + (a * c / (b * x₀ + c) ^ 2) * (X ω - x₀)) μ :=
    (integrable_const _).add hmul_int
  refine (integral_mono_ae hfrac_int hint_rhs hae).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) hmul_int, integral_const_mul,
    integral_sub hX_int (integrable_const x₀), integral_const, integral_const]
  simp [Measure.real_def, x₀]
/-- Monotonicity of $f \mapsto \log_2(1 + \frac{q_{\mathrm{sig}}^2}{q_{\mathrm{int}}^2 + f^{-1}})$
for $f > 0$. -/
private theorem logb_one_add_div_add_inv_le_of_le {q_sig_sq q_int_sq f₁ f₂ : ℝ}
    (hq_sig : 0 ≤ q_sig_sq) (hq_int : 0 ≤ q_int_sq) (hf₁ : 0 < f₁) (hf₁₂ : f₁ ≤ f₂) :
    Real.logb 2 (1 + q_sig_sq / (q_int_sq + f₁⁻¹)) ≤
      Real.logb 2 (1 + q_sig_sq / (q_int_sq + f₂⁻¹)) := by
  have hf₂ : 0 < f₂ := hf₁.trans_le hf₁₂
  refine logb_two_one_add_le_logb_two_one_add (by positivity) ?_
  exact div_le_div_of_nonneg_left hq_sig (by positivity) (by linarith [inv_anti₀ hf₁ hf₁₂])
/-- Section III-B.2, Eq. (43): piecewise representation of
`rateRUpperBoundFromGains q_t q_r f_t f_r` for $f_t, f_r > 0$. -/
theorem rateRUpperBoundFromGains_eq_ite {q_t q_r f_t f_r : ℝ}
    (hft : 0 < f_t) (hfr : 0 < f_r) :
    rateRUpperBoundFromGains q_t q_r f_t f_r =
      if f_t < f_r then
        Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + f_t⁻¹))
      else
        Real.logb 2 (1 + q_r ^ 2 / (q_t ^ 2 + f_r⁻¹)) := by
  rw [rateRUpperBoundFromGains_def]
  split_ifs with hlt
  · exact min_eq_left
      (logb_one_add_div_add_inv_le_of_le (sq_nonneg q_r) (sq_nonneg q_t) hft hlt.le)
  · push Not at hlt
    exact min_eq_right
      (logb_one_add_div_add_inv_le_of_le (sq_nonneg q_r) (sq_nonneg q_t) hfr hlt)
/-- Algebraic rewrite connecting $\frac{P q_{\mathrm{sig}}^2 \eta_u c_u^2 \mathbb{E}[H_u]}
{P q_{\mathrm{int}}^2 \eta_u c_u^2 \mathbb{E}[H_u] + \sigma_0^2}$ and
$\frac{q_{\mathrm{sig}}^2}{q_{\mathrm{int}}^2 + f_u^{-1}}$. -/
theorem frac_expectedCompositeGain_eq_div_add_inv {N : ℕ}
    {P q_sig_sq q_int_sq eta_u coeff_u sigma_0_sq ε_u : ℝ}
    {R_bar : Matrix (Fin N) (Fin N) ℝ}
    (hσ : sigma_0_sq ≠ 0)
    (hf : rateREffGain (transmitSNR P sigma_0_sq) eta_u coeff_u ε_u R_bar ≠ 0) :
    (P * q_sig_sq * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u) /
        (P * q_int_sq * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u + sigma_0_sq) =
      q_sig_sq /
        (q_int_sq + (rateREffGain (transmitSNR P sigma_0_sq) eta_u coeff_u ε_u R_bar)⁻¹) := by
  set F := rateREffGain (transmitSNR P sigma_0_sq) eta_u coeff_u ε_u R_bar
  have hPF : P * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u = sigma_0_sq * F := by
    dsimp [F]; rw [rateREffGain_def, transmitSNR_def]
    calc P * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u
        = (sigma_0_sq * (P / sigma_0_sq)) * eta_u * coeff_u ^ 2 *
            expectedCompositeGain R_bar ε_u := by rw [mul_div_cancel₀ P hσ]
      _ = sigma_0_sq * (P / sigma_0_sq * eta_u * coeff_u ^ 2 *
            expectedCompositeGain R_bar ε_u) := by ring
  calc (P * q_sig_sq * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u) /
        (P * q_int_sq * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u + sigma_0_sq)
      = ((P * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u) * q_sig_sq) /
        ((P * eta_u * coeff_u ^ 2 * expectedCompositeGain R_bar ε_u) * q_int_sq + sigma_0_sq) := by
        ring_nf
    _ = ((sigma_0_sq * F) * q_sig_sq) / ((sigma_0_sq * F) * (q_int_sq + F⁻¹)) := by
        rw [hPF]; congr 1; rw [mul_add, mul_assoc sigma_0_sq F F⁻¹, mul_inv_cancel₀ hf]; ring
    _ = q_sig_sq / (q_int_sq + F⁻¹) := mul_div_mul_left _ _ (mul_ne_zero hσ hf)
/-- Generic multi-user post-adjustment SINR
$\frac{P \eta_u c_u^2 H_u q_{\mathrm{sig}}^2}{P \eta_u c_u^2 H_u q_{\mathrm{int}}^2 + \sigma_0^2}$
matching Appendix G, Eq. (G.1a)–(G.1d). -/
def multiUserSINR_raw (P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq H_u : ℝ) : ℝ :=
  (P * eta_u * coeff_u ^ 2 * H_u * q_sig_sq) /
    (P * eta_u * coeff_u ^ 2 * H_u * q_int_sq + sigma_0_sq)
/-- Unfolds `multiUserSINR_raw`. -/
@[simp, grind =]
theorem multiUserSINR_raw_def (P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq H_u : ℝ) :
    multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq H_u =
      (P * eta_u * coeff_u ^ 2 * H_u * q_sig_sq) /
        (P * eta_u * coeff_u ^ 2 * H_u * q_int_sq + sigma_0_sq) := by rfl
private theorem integral_logb_multiUserSINR_raw_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ}
    {P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq ε_u : ℝ}
    (hP : 0 < P) (heta_u : 0 < eta_u) (hc : coeff_u ≠ 0)
    (hq_sig : 0 ≤ q_sig_sq) (hq_int : 0 ≤ q_int_sq) (hσ : 0 < sigma_0_sq)
    {R_bar : Matrix (Fin N) (Fin N) ℝ} (hE_pos : 0 < expectedCompositeGain R_bar ε_u)
    {H_u : Ω → ℝ} (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H_u ω) (hH_int : Integrable H_u μ)
    (hH_mean : ∫ ω, H_u ω ∂μ = expectedCompositeGain R_bar ε_u)
    (hγ_int : Integrable
      (fun ω ↦ multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H_u ω)) μ)
    (hlog_int : Integrable
      (fun ω ↦ Real.logb 2
        (1 + multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H_u ω))) μ) :
    ∫ ω, Real.logb 2
        (1 + multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H_u ω)) ∂μ ≤
      Real.logb 2 (1 + q_sig_sq /
        (q_int_sq + (rateREffGain (transmitSNR P sigma_0_sq) eta_u coeff_u ε_u R_bar)⁻¹)) := by
  have hγ_nn : ∀ᵐ ω ∂μ,
      0 ≤ multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H_u ω) := by
    filter_upwards [hH_nn] with ω hω; rw [multiUserSINR_raw_def]; positivity
  refine (integral_logb_one_add_le μ hγ_nn hγ_int hlog_int).trans ?_
  refine logb_two_one_add_le_logb_two_one_add (integral_nonneg_of_ae hγ_nn) ?_
  have hfu_pos : 0 < rateREffGain (transmitSNR P sigma_0_sq) eta_u coeff_u ε_u R_bar := by
    rw [rateREffGain_def, transmitSNR_def]; have : 0 < coeff_u ^ 2 := sq_pos_of_ne_zero hc
    positivity
  rw [← frac_expectedCompositeGain_eq_div_add_inv hσ.ne' hfu_pos.ne', ← hH_mean]
  have hcongr : (fun ω ↦ multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq (H_u ω)) =
      fun ω ↦ ((P * q_sig_sq * eta_u * coeff_u ^ 2) * H_u ω) /
        ((P * q_int_sq * eta_u * coeff_u ^ 2) * H_u ω + sigma_0_sq) := by
    ext ω; simp only [multiUserSINR_raw_def]; ring_nf
  rw [hcongr] at hγ_int ⊢
  exact integral_frac_le_frac_integral μ
    (a := P * q_sig_sq * eta_u * coeff_u ^ 2)
    (b := P * q_int_sq * eta_u * coeff_u ^ 2) (c := sigma_0_sq)
    (by positivity) (by positivity) hσ hH_nn hH_int hγ_int
/-- Section III-B.2, Eq. (42)–(45): two-stage Jensen upper bound
$R_r \le R_r^* = \mathrm{rateRUpperBound}$ on User $R$'s average achievable rate. -/
theorem rateR_le_rateRUpperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ}
    {P q_t q_r eta_t eta_r α β sigma_0_sq ε_t ε_r : ℝ}
    (hP : 0 < P) (heta_t : 0 < eta_t) (heta_r : 0 < eta_r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq)
    {R_bar : Matrix (Fin N) (Fin N) ℝ} {H_t H_r : Ω → ℝ}
    (hHt_nn : ∀ᵐ ω ∂μ, 0 ≤ H_t ω) (hHr_nn : ∀ᵐ ω ∂μ, 0 ≤ H_r ω)
    (hHt_int : Integrable H_t μ) (hHr_int : Integrable H_r μ)
    (hHt_mean : ∫ ω, H_t ω ∂μ = expectedCompositeGain R_bar ε_t)
    (hHr_mean : ∫ ω, H_r ω ∂μ = expectedCompositeGain R_bar ε_r)
    (hEt_pos : 0 < expectedCompositeGain R_bar ε_t)
    (hEr_pos : 0 < expectedCompositeGain R_bar ε_r)
    (hγ1_int : Integrable (fun ω ↦ postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω)) μ)
    (hγ2_int : Integrable (fun ω ↦ postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω)) μ)
    (hlog1_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω))) μ)
    (hlog2_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω))) μ) :
    rateR μ P q_t q_r eta_t eta_r α β sigma_0_sq H_t H_r ≤
      rateRUpperBound (transmitSNR P sigma_0_sq) q_t q_r eta_t eta_r α β ε_t ε_r R_bar := by
  rw [rateR_def, rateRUpperBound_def, rateRUpperBoundFromGains_def]
  have h1 (ω : Ω) : postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω) =
      multiUserSINR_raw P eta_t α (q_r ^ 2) (q_t ^ 2) sigma_0_sq (H_t ω) := by
    simp only [postSINR_TtoR_def, multiUserSINR_raw_def]; ring_nf
  have h2 (ω : Ω) : postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω) =
      multiUserSINR_raw P eta_r β (q_r ^ 2) (q_t ^ 2) sigma_0_sq (H_r ω) := by
    simp only [postSINR_R_def, multiUserSINR_raw_def]; ring_nf
  have hmin_int := hlog1_int.inf hlog2_int
  refine le_min
    ((integral_mono hmin_int hlog1_int fun _ ↦ min_le_left _ _).trans ?_)
    ((integral_mono hmin_int hlog2_int fun _ ↦ min_le_right _ _).trans ?_)
  · simp_rw [h1] at hγ1_int hlog1_int ⊢
    exact integral_logb_multiUserSINR_raw_le μ hP heta_t hα (sq_nonneg _) (sq_nonneg _) hσ
      hEt_pos hHt_nn hHt_int hHt_mean hγ1_int hlog1_int
  · simp_rw [h2] at hγ2_int hlog2_int ⊢
    exact integral_logb_multiUserSINR_raw_le μ hP heta_r hβ (sq_nonneg _) (sq_nonneg _) hσ
      hEr_pos hHr_nn hHr_int hHr_mean hγ2_int hlog2_int
/-! ### Section V & Appendix G: Multiple Users Scenario (Proposition 7, Remarks 9–10) -/

/-- Section V, Eq. (63): pathloss ordering $0 < \eta_{r'} < \eta_{t'} < \eta_r < \eta_t$ fixing the
four-user NOMA decoding order as $(R', T', R, T)$. -/
def IsFourUserPathlossOrdered (eta_r' eta_t' eta_r eta_t : ℝ) : Prop :=
  0 < eta_r' ∧ eta_r' < eta_t' ∧ eta_t' < eta_r ∧ eta_r < eta_t
/-- Unfolds `IsFourUserPathlossOrdered`. -/
@[simp, grind =]
theorem isFourUserPathlossOrdered_def (eta_r' eta_t' eta_r eta_t : ℝ) :
    IsFourUserPathlossOrdered eta_r' eta_t' eta_r eta_t ↔
      0 < eta_r' ∧ eta_r' < eta_t' ∧ eta_t' < eta_r ∧ eta_r < eta_t := by rfl
/-- Four-user NOMA power allocation condition $q_t, q_r, q_{t'}, q_{r'} > 0$ with
$q_{r'}^2 + q_{t'}^2 + q_r^2 + q_t^2 = 1$. -/
def IsFourUserNOMAPower (q_r' q_t' q_r q_t : ℝ) : Prop :=
  0 < q_t ∧ 0 < q_r ∧ 0 < q_t' ∧ 0 < q_r' ∧ q_r' ^ 2 + q_t' ^ 2 + q_r ^ 2 + q_t ^ 2 = 1
/-- Unfolds `IsFourUserNOMAPower`. -/
@[simp, grind =]
theorem isFourUserNOMAPower_def (q_r' q_t' q_r q_t : ℝ) :
    IsFourUserNOMAPower q_r' q_t' q_r q_t ↔
      0 < q_t ∧ 0 < q_r ∧ 0 < q_t' ∧ 0 < q_r' ∧
        q_r' ^ 2 + q_t' ^ 2 + q_r ^ 2 + q_t ^ 2 = 1 := by rfl
/-- Generic multi-user post-adjustment SINR parameterized by transmit SNR $\gamma_0$. -/
def multiUserSINR (gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u : ℝ) : ℝ :=
  (gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_sig_sq) /
    (gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_int_sq + 1)
/-- Unfolds `multiUserSINR`. -/
@[simp, grind =]
theorem multiUserSINR_def (gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u : ℝ) :
    multiUserSINR gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u =
      (gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_sig_sq) /
        (gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_int_sq + 1) := by rfl
theorem multiUserSINR_raw_eq_multiUserSINR {P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq H_u : ℝ}
    (hσ : sigma_0_sq ≠ 0) :
    multiUserSINR_raw P eta_u coeff_u q_sig_sq q_int_sq sigma_0_sq H_u =
      multiUserSINR (transmitSNR P sigma_0_sq) eta_u coeff_u q_sig_sq q_int_sq H_u := by
  rw [multiUserSINR_raw_def, multiUserSINR_def, transmitSNR_def]; field_simp [hσ]
/-- Section V, Eq. (64a): average achievable rate
$R_{t'} = \mathbb{E}[\min\{\log_2(1 + \gamma_{t'}), \log_2(1 + \gamma_{r \to t'}),
\log_2(1 + \gamma_{t \to t'})\}]$ of user $T'$. -/
def rateTPrime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq : ℝ) (H_t' H_r H_t : Ω → ℝ) : ℝ :=
  ∫ ω, min
    (min (Real.logb 2 (1 + multiUserSINR_raw P eta_t' α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
            sigma_0_sq (H_t' ω)))
         (Real.logb 2 (1 + multiUserSINR_raw P eta_r β (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
            sigma_0_sq (H_r ω))))
    (Real.logb 2 (1 + multiUserSINR_raw P eta_t α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
      sigma_0_sq (H_t ω))) ∂μ
/-- Unfolds `rateTPrime`. -/
theorem rateTPrime_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq : ℝ) (H_t' H_r H_t : Ω → ℝ) :
    rateTPrime μ P q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq H_t' H_r H_t =
      ∫ ω, min
        (min (Real.logb 2 (1 + multiUserSINR_raw P eta_t' α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
                sigma_0_sq (H_t' ω)))
             (Real.logb 2 (1 + multiUserSINR_raw P eta_r β (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
                sigma_0_sq (H_r ω))))
        (Real.logb 2 (1 + multiUserSINR_raw P eta_t α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
          sigma_0_sq (H_t ω))) ∂μ := by rfl
/-- Section V, Eq. (64b): average achievable rate
$R_{r'} = \mathbb{E}[\min\{\log_2(1 + \gamma_{r'}), \log_2(1 + \gamma_{t' \to r'}),
\log_2(1 + \gamma_{r \to r'}), \log_2(1 + \gamma_{t \to r'})\}]$ of user $R'$. -/
def rateRPrime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq : ℝ)
    (H_r' H_t' H_r H_t : Ω → ℝ) : ℝ :=
  ∫ ω, min
    (min
      (min (Real.logb 2 (1 + multiUserSINR_raw P eta_r' β (q_r' ^ 2)
              (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_r' ω)))
           (Real.logb 2 (1 + multiUserSINR_raw P eta_t' α (q_r' ^ 2)
              (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_t' ω))))
      (Real.logb 2 (1 + multiUserSINR_raw P eta_r β (q_r' ^ 2)
        (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_r ω))))
    (Real.logb 2 (1 + multiUserSINR_raw P eta_t α (q_r' ^ 2)
      (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_t ω))) ∂μ
/-- Unfolds `rateRPrime`. -/
theorem rateRPrime_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq : ℝ)
    (H_r' H_t' H_r H_t : Ω → ℝ) :
    rateRPrime μ P q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq H_r' H_t' H_r H_t =
      ∫ ω, min
        (min
          (min (Real.logb 2 (1 + multiUserSINR_raw P eta_r' β (q_r' ^ 2)
                  (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_r' ω)))
               (Real.logb 2 (1 + multiUserSINR_raw P eta_t' α (q_r' ^ 2)
                  (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_t' ω))))
          (Real.logb 2 (1 + multiUserSINR_raw P eta_r β (q_r' ^ 2)
            (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_r ω))))
        (Real.logb 2 (1 + multiUserSINR_raw P eta_t α (q_r' ^ 2)
          (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_t ω))) ∂μ := by rfl
/-- Effective expected SNR factor $f_{t'} = \gamma_0 \eta_{t'} \alpha^2 N$ for user $T'$. -/
def rateTPrimeEffGain (gamma_0 eta_t' α : ℝ) (N : ℕ) : ℝ := gamma_0 * eta_t' * α ^ 2 * (N : ℝ)
/-- Unfolds `rateTPrimeEffGain`. -/
@[simp, grind =]
theorem rateTPrimeEffGain_def (gamma_0 eta_t' α : ℝ) (N : ℕ) :
    rateTPrimeEffGain gamma_0 eta_t' α N = gamma_0 * eta_t' * α ^ 2 * (N : ℝ) := by rfl
/-- Effective expected SNR factor $f_{r'} = \gamma_0 \eta_{r'} \beta^2 N$ for user $R'$. -/
def rateRPrimeEffGain (gamma_0 eta_r' β : ℝ) (N : ℕ) : ℝ := gamma_0 * eta_r' * β ^ 2 * (N : ℝ)
/-- Unfolds `rateRPrimeEffGain`. -/
@[simp, grind =]
theorem rateRPrimeEffGain_def (gamma_0 eta_r' β : ℝ) (N : ℕ) :
    rateRPrimeEffGain gamma_0 eta_r' β N = gamma_0 * eta_r' * β ^ 2 * (N : ℝ) := by rfl
/-- `rateTPrimeEffGain` is the $\epsilon = 0$ specialization of `rateREffGain`. -/
theorem rateTPrimeEffGain_eq_rateREffGain_zero {N : ℕ} (gamma_0 eta_t' α : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTPrimeEffGain gamma_0 eta_t' α N = rateREffGain gamma_0 eta_t' α 0 R_bar := by
  simp [rateTPrimeEffGain_def, rateREffGain_def]
/-- `rateRPrimeEffGain` is the $\epsilon = 0$ specialization of `rateREffGain`. -/
theorem rateRPrimeEffGain_eq_rateREffGain_zero {N : ℕ} (gamma_0 eta_r' β : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateRPrimeEffGain gamma_0 eta_r' β N = rateREffGain gamma_0 eta_r' β 0 R_bar := by
  simp [rateRPrimeEffGain_def, rateREffGain_def]
/-- Appendix G dominance inequality $f_{t'} < f_t$ when $\eta_{t'} < \eta_t$, $\gamma_0 > 0$,
$\alpha \ne 0$, and $N \ge 1$. -/
theorem rateTPrimeEffGain_lt_rateREffGain {N : ℕ} (hN : 1 ≤ N)
    {gamma_0 eta_t' eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hα : α ≠ 0)
    (heta_pos : 0 < eta_t') (heta_lt : eta_t' < eta_t)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) :
    rateTPrimeEffGain gamma_0 eta_t' α N <
      rateREffGain gamma_0 eta_t α ε_t (envelopeCorrMatrix R) := by
  rw [rateTPrimeEffGain_def, rateREffGain_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have heta_t : 0 < eta_t := heta_pos.trans heta_lt
  have hE : (N : ℝ) ≤ expectedCompositeGain (envelopeCorrMatrix R) ε_t :=
    natCast_le_expectedCompositeGain_envelopeCorrMatrix hR ε_t
  calc gamma_0 * eta_t' * α ^ 2 * (N : ℝ)
      < gamma_0 * eta_t * α ^ 2 * (N : ℝ) := by nlinarith [mul_pos (mul_pos hg0 hα2) hN_pos]
    _ ≤ gamma_0 * eta_t * α ^ 2 * expectedCompositeGain (envelopeCorrMatrix R) ε_t :=
        mul_le_mul_of_nonneg_left hE (by positivity)
/-- Appendix G dominance inequality $f_{r'} < f_r$ when $\eta_{r'} < \eta_r$, $\gamma_0 > 0$,
$\beta \ne 0$, and $N \ge 1$. -/
theorem rateRPrimeEffGain_lt_rateREffGain {N : ℕ} (hN : 1 ≤ N)
    {gamma_0 eta_r' eta_r β ε_r : ℝ} (hg0 : 0 < gamma_0) (hβ : β ≠ 0)
    (heta_pos : 0 < eta_r') (heta_lt : eta_r' < eta_r)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm) :
    rateRPrimeEffGain gamma_0 eta_r' β N <
      rateREffGain gamma_0 eta_r β ε_r (envelopeCorrMatrix R) :=
  rateTPrimeEffGain_lt_rateREffGain hN hg0 hβ heta_pos heta_lt hR
/-- Closed-form upper bound $R_{t'}^*$ on User $T'$'s average achievable rate in terms of the
effective gains $f_{t'}$ and $f_r$ (Proposition 7, Eq. (65)). -/
def rateTPrimeUpperBoundFromGains (q_t q_r q_t' f_t' f_r : ℝ) : ℝ :=
  min (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_t'⁻¹)))
      (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_r⁻¹)))
/-- Unfolds `rateTPrimeUpperBoundFromGains`. -/
@[simp, grind =]
theorem rateTPrimeUpperBoundFromGains_def (q_t q_r q_t' f_t' f_r : ℝ) :
    rateTPrimeUpperBoundFromGains q_t q_r q_t' f_t' f_r =
      min (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_t'⁻¹)))
          (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_r⁻¹))) := by rfl
/-- Closed-form upper bound $R_{r'}^*$ on User $R'$'s average achievable rate in terms of the
effective gains $f_{t'}$ and $f_{r'}$ (Proposition 7, Eq. (66)). -/
def rateRPrimeUpperBoundFromGains (q_t q_r q_t' q_r' f_t' f_r' : ℝ) : ℝ :=
  min (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_t'⁻¹)))
      (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_r'⁻¹)))
/-- Unfolds `rateRPrimeUpperBoundFromGains`. -/
@[simp, grind =]
theorem rateRPrimeUpperBoundFromGains_def (q_t q_r q_t' q_r' f_t' f_r' : ℝ) :
    rateRPrimeUpperBoundFromGains q_t q_r q_t' q_r' f_t' f_r' =
      min (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_t'⁻¹)))
          (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_r'⁻¹))) := by rfl
/-- Closed-form Proposition 7 upper bound $R_{t'}^*$ on User $T'$'s average achievable rate. -/
def rateTPrimeUpperBound {N : ℕ} (gamma_0 q_t q_r q_t' eta_t' eta_r α β ε_r : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  rateTPrimeUpperBoundFromGains q_t q_r q_t'
    (rateTPrimeEffGain gamma_0 eta_t' α N) (rateREffGain gamma_0 eta_r β ε_r R_bar)
/-- Unfolds `rateTPrimeUpperBound`. -/
theorem rateTPrimeUpperBound_def {N : ℕ} (gamma_0 q_t q_r q_t' eta_t' eta_r α β ε_r : ℝ)
    (R_bar : Matrix (Fin N) (Fin N) ℝ) :
    rateTPrimeUpperBound gamma_0 q_t q_r q_t' eta_t' eta_r α β ε_r R_bar =
      rateTPrimeUpperBoundFromGains q_t q_r q_t'
        (rateTPrimeEffGain gamma_0 eta_t' α N) (rateREffGain gamma_0 eta_r β ε_r R_bar) := by rfl
/-- Closed-form Proposition 7 upper bound $R_{r'}^*$ on User $R'$'s average achievable rate. -/
def rateRPrimeUpperBound (gamma_0 q_t q_r q_t' q_r' eta_r' eta_t' α β : ℝ) (N : ℕ) : ℝ :=
  rateRPrimeUpperBoundFromGains q_t q_r q_t' q_r'
    (rateTPrimeEffGain gamma_0 eta_t' α N) (rateRPrimeEffGain gamma_0 eta_r' β N)
/-- Unfolds `rateRPrimeUpperBound`. -/
theorem rateRPrimeUpperBound_def (gamma_0 q_t q_r q_t' q_r' eta_r' eta_t' α β : ℝ) (N : ℕ) :
    rateRPrimeUpperBound gamma_0 q_t q_r q_t' q_r' eta_r' eta_t' α β N =
      rateRPrimeUpperBoundFromGains q_t q_r q_t' q_r'
        (rateTPrimeEffGain gamma_0 eta_t' α N) (rateRPrimeEffGain gamma_0 eta_r' β N) := by rfl
/-- Piecewise representation of `rateTPrimeUpperBoundFromGains` (Proposition 7, Eq. (65)). -/
theorem rateTPrimeUpperBoundFromGains_eq_ite {q_t q_r q_t' f_t' f_r : ℝ}
    (hft' : 0 < f_t') (hfr : 0 < f_r) :
    rateTPrimeUpperBoundFromGains q_t q_r q_t' f_t' f_r =
      if f_t' < f_r then
        Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_t'⁻¹))
      else
        Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_r⁻¹)) := by
  rw [rateTPrimeUpperBoundFromGains_def]
  have hqint : 0 ≤ q_t ^ 2 + q_r ^ 2 := by positivity
  split_ifs with hlt
  · exact min_eq_left (logb_one_add_div_add_inv_le_of_le (sq_nonneg q_t') hqint hft' hlt.le)
  · push Not at hlt
    exact min_eq_right (logb_one_add_div_add_inv_le_of_le (sq_nonneg q_t') hqint hfr hlt)
/-- Piecewise representation of `rateRPrimeUpperBoundFromGains` (Proposition 7, Eq. (66)). -/
theorem rateRPrimeUpperBoundFromGains_eq_ite {q_t q_r q_t' q_r' f_t' f_r' : ℝ}
    (hft' : 0 < f_t') (hfr' : 0 < f_r') :
    rateRPrimeUpperBoundFromGains q_t q_r q_t' q_r' f_t' f_r' =
      if f_t' < f_r' then
        Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_t'⁻¹))
      else
        Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_r'⁻¹)) := by
  rw [rateRPrimeUpperBoundFromGains_def]
  have hqint : 0 ≤ q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 := by positivity
  split_ifs with hlt
  · exact min_eq_left (logb_one_add_div_add_inv_le_of_le (sq_nonneg q_r') hqint hft' hlt.le)
  · push Not at hlt
    exact min_eq_right (logb_one_add_div_add_inv_le_of_le (sq_nonneg q_r') hqint hfr' hlt)
/-- Appendix G reduction for $T'$: because $0 < f_{t'} \le f_t$, the 3-way minimum over
$\zeta \in \{t', r, t\}$ simplifies to `rateTPrimeUpperBoundFromGains q_t q_r q_t' f_t' f_r`. -/
theorem rateTPrimeUpperBoundFromGains_eq_min_three {q_t q_r q_t' f_t' f_r f_t : ℝ}
    (hft' : 0 < f_t') (hft'_le : f_t' ≤ f_t) :
    min (rateTPrimeUpperBoundFromGains q_t q_r q_t' f_t' f_r)
        (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2 + f_t⁻¹))) =
      rateTPrimeUpperBoundFromGains q_t q_r q_t' f_t' f_r := by
  rw [rateTPrimeUpperBoundFromGains_def]
  refine min_eq_left ((min_le_left _ _).trans ?_)
  exact logb_one_add_div_add_inv_le_of_le (sq_nonneg q_t') (by positivity) hft' hft'_le
/-- Appendix G, Eq. (G.3) reduction for $R'$: because $0 < f_{t'} \le f_t$ and $0 < f_{r'} \le f_r$,
the 4-way minimum over $\zeta \in \{r', t', r, t\}$ simplifies to
`rateRPrimeUpperBoundFromGains q_t q_r q_t' q_r' f_t' f_r'`. -/
theorem rateRPrimeUpperBound_eq_min_four {q_t q_r q_t' q_r' f_r' f_t' f_r f_t : ℝ}
    (hfr' : 0 < f_r') (hft' : 0 < f_t') (hfr'_le : f_r' ≤ f_r) (hft'_le : f_t' ≤ f_t) :
    min
      (min
        (min (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_r'⁻¹)))
             (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_t'⁻¹))))
        (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_r⁻¹))))
      (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_t⁻¹))) =
    rateRPrimeUpperBoundFromGains q_t q_r q_t' q_r' f_t' f_r' := by
  have hqint : 0 ≤ q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 := by positivity
  have h1 := logb_one_add_div_add_inv_le_of_le (sq_nonneg q_r') hqint hfr' hfr'_le
  have h2 := logb_one_add_div_add_inv_le_of_le (sq_nonneg q_r') hqint hft' hft'_le
  rw [rateRPrimeUpperBoundFromGains_def, min_comm
    (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2 + f_t'⁻¹)))]
  rw [min_eq_left ((min_le_left _ _).trans h1), min_eq_left ((min_le_right _ _).trans h2)]
/-- **Proposition 7 for User $T'$** (Eq. (65)):
$R_{t'} \le R_{t'}^* = \mathrm{rateTPrimeUpperBound}$. -/
theorem prop7_rateTPrime_le_upperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {P q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq ε_r : ℝ}
    (hP : 0 < P) (heta_t' : 0 < eta_t') (heta_r : 0 < eta_r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq)
    {R_bar : Matrix (Fin N) (Fin N) ℝ} (hEr_pos : 0 < expectedCompositeGain R_bar ε_r)
    {H_t' H_r H_t : Ω → ℝ}
    (hHt'_nn : ∀ᵐ ω ∂μ, 0 ≤ H_t' ω) (hHr_nn : ∀ᵐ ω ∂μ, 0 ≤ H_r ω)
    (hHt'_int : Integrable H_t' μ) (hHr_int : Integrable H_r μ)
    (hHt'_mean : ∫ ω, H_t' ω ∂μ = (N : ℝ))
    (hHr_mean : ∫ ω, H_r ω ∂μ = expectedCompositeGain R_bar ε_r)
    (hγ_t'_int : Integrable
      (fun ω ↦ multiUserSINR_raw P eta_t' α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
        sigma_0_sq (H_t' ω)) μ)
    (hγ_r_int : Integrable
      (fun ω ↦ multiUserSINR_raw P eta_r β (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
        sigma_0_sq (H_r ω)) μ)
    (hlog_t'_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_t' α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
        sigma_0_sq (H_t' ω))) μ)
    (hlog_r_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_r β (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
        sigma_0_sq (H_r ω))) μ)
    (hlog_t_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_t α (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2)
        sigma_0_sq (H_t ω))) μ) :
    rateTPrime μ P q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq H_t' H_r H_t ≤
      rateTPrimeUpperBound (transmitSNR P sigma_0_sq) q_t q_r q_t' eta_t' eta_r α β ε_r R_bar := by
  rw [rateTPrime_def, rateTPrimeUpperBound_def, rateTPrimeUpperBoundFromGains_def]
  have hmin_int := (hlog_t'_int.inf hlog_r_int).inf hlog_t_int
  have hE0_pos : 0 < expectedCompositeGain R_bar 0 := by
    rw [expectedCompositeGain_zero]; exact_mod_cast hN
  have hHt'_mean' : ∫ ω, H_t' ω ∂μ = expectedCompositeGain R_bar 0 := by
    rw [expectedCompositeGain_zero, hHt'_mean]
  refine le_min ?_ ?_
  · refine (integral_mono hmin_int hlog_t'_int
      fun ω ↦ (min_le_left _ _).trans (min_le_left _ _)).trans ?_
    rw [rateTPrimeEffGain_eq_rateREffGain_zero _ _ _ R_bar]
    exact integral_logb_multiUserSINR_raw_le μ hP heta_t' hα (sq_nonneg _) (by positivity) hσ
      hE0_pos hHt'_nn hHt'_int hHt'_mean' hγ_t'_int hlog_t'_int
  · refine (integral_mono hmin_int hlog_r_int
      fun ω ↦ (min_le_left _ _).trans (min_le_right _ _)).trans ?_
    exact integral_logb_multiUserSINR_raw_le μ hP heta_r hβ (sq_nonneg _) (by positivity) hσ
      hEr_pos hHr_nn hHr_int hHr_mean hγ_r_int hlog_r_int
/-- **Proposition 7 for User $R'$** (Eq. (66)):
$R_{r'} \le R_{r'}^* = \mathrm{rateRPrimeUpperBound}$. -/
theorem prop7_rateRPrime_le_upperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {P q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq : ℝ}
    (hP : 0 < P) (heta_r' : 0 < eta_r') (heta_t' : 0 < eta_t')
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq)
    {H_r' H_t' H_r H_t : Ω → ℝ}
    (hHr'_nn : ∀ᵐ ω ∂μ, 0 ≤ H_r' ω) (hHt'_nn : ∀ᵐ ω ∂μ, 0 ≤ H_t' ω)
    (hHr'_int : Integrable H_r' μ) (hHt'_int : Integrable H_t' μ)
    (hHr'_mean : ∫ ω, H_r' ω ∂μ = (N : ℝ)) (hHt'_mean : ∫ ω, H_t' ω ∂μ = (N : ℝ))
    (hγ_r'_int : Integrable
      (fun ω ↦ multiUserSINR_raw P eta_r' β (q_r' ^ 2) (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2)
        sigma_0_sq (H_r' ω)) μ)
    (hγ_t'_int : Integrable
      (fun ω ↦ multiUserSINR_raw P eta_t' α (q_r' ^ 2) (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2)
        sigma_0_sq (H_t' ω)) μ)
    (hlog_r'_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_r' β (q_r' ^ 2)
        (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_r' ω))) μ)
    (hlog_t'_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_t' α (q_r' ^ 2)
        (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_t' ω))) μ)
    (hlog_r_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_r β (q_r' ^ 2)
        (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_r ω))) μ)
    (hlog_t_int : Integrable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR_raw P eta_t α (q_r' ^ 2)
        (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) sigma_0_sq (H_t ω))) μ) :
    rateRPrime μ P q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq H_r' H_t' H_r H_t ≤
      rateRPrimeUpperBound (transmitSNR P sigma_0_sq) q_t q_r q_t' q_r' eta_r' eta_t' α β N := by
  rw [rateRPrime_def, rateRPrimeUpperBound_def, rateRPrimeUpperBoundFromGains_def]
  have hmin_int := ((hlog_r'_int.inf hlog_t'_int).inf hlog_r_int).inf hlog_t_int
  let R0 : Matrix (Fin N) (Fin N) ℝ := 1
  have hE0_pos : 0 < expectedCompositeGain R0 0 := by
    rw [expectedCompositeGain_zero]; exact_mod_cast hN
  have hHt'_mean' : ∫ ω, H_t' ω ∂μ = expectedCompositeGain R0 0 := by
    rw [expectedCompositeGain_zero, hHt'_mean]
  have hHr'_mean' : ∫ ω, H_r' ω ∂μ = expectedCompositeGain R0 0 := by
    rw [expectedCompositeGain_zero, hHr'_mean]
  refine le_min ?_ ?_
  · refine (integral_mono hmin_int hlog_t'_int
      fun ω ↦ ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans ?_
    rw [rateTPrimeEffGain_eq_rateREffGain_zero _ _ _ R0]
    exact integral_logb_multiUserSINR_raw_le μ hP heta_t' hα (sq_nonneg _) (by positivity) hσ
      hE0_pos hHt'_nn hHt'_int hHt'_mean' hγ_t'_int hlog_t'_int
  · refine (integral_mono hmin_int hlog_r'_int
      fun ω ↦ ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans ?_
    rw [rateRPrimeEffGain_eq_rateREffGain_zero _ _ _ R0]
    exact integral_logb_multiUserSINR_raw_le μ hP heta_r' hβ (sq_nonneg _) (by positivity) hσ
      hE0_pos hHr'_nn hHr'_int hHr'_mean' hγ_r'_int hlog_r'_int
/-- Pointwise high-SNR limit $\lim_{\gamma_0 \to \infty} \mathrm{multiUserSINR}(\gamma_0) =
q_{\mathrm{sig}}^2 / q_{\mathrm{int}}^2$. -/
theorem tendsto_multiUserSINR_atTop {eta_u coeff_u q_sig_sq q_int_sq H_u : ℝ}
    (hq_int : 0 < q_int_sq) (heta : 0 < eta_u) (hc : coeff_u ≠ 0) (hH : 0 < H_u) :
    Tendsto (fun gamma_0 ↦ multiUserSINR gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u)
      atTop (𝓝 (q_sig_sq / q_int_sq)) := by
  have hpos : 0 < eta_u * coeff_u ^ 2 * H_u :=
    mul_pos (mul_pos heta (sq_pos_of_ne_zero hc)) hH
  have hinv : Tendsto (fun gamma_0 : ℝ ↦ (gamma_0 * (eta_u * coeff_u ^ 2 * H_u))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hpos tendsto_id)
  have hlim : Tendsto
      (fun gamma_0 : ℝ ↦ q_sig_sq / (q_int_sq + (gamma_0 * (eta_u * coeff_u ^ 2 * H_u))⁻¹))
      atTop (𝓝 (q_sig_sq / (q_int_sq + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by linarith)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma_0 hg0
  rw [multiUserSINR_def]
  have hne : gamma_0 * (eta_u * coeff_u ^ 2 * H_u) ≠ 0 := (mul_pos hg0 hpos).ne'
  calc q_sig_sq / (q_int_sq + (gamma_0 * (eta_u * coeff_u ^ 2 * H_u))⁻¹)
      = ((gamma_0 * (eta_u * coeff_u ^ 2 * H_u)) * q_sig_sq) /
        ((gamma_0 * (eta_u * coeff_u ^ 2 * H_u)) *
          (q_int_sq + (gamma_0 * (eta_u * coeff_u ^ 2 * H_u))⁻¹)) :=
        (mul_div_mul_left _ _ hne).symm
    _ = gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_sig_sq /
        (gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_int_sq + 1) := by
        congr 1; · ring
        · rw [mul_add, mul_inv_cancel₀ hne]; ring
private theorem multiUserSINR_nonneg {gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u : ℝ}
    (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_u) (hq_sig : 0 ≤ q_sig_sq) (hq_int : 0 ≤ q_int_sq)
    (hH : 0 ≤ H_u) :
    0 ≤ multiUserSINR gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u := by
  rw [multiUserSINR_def]; positivity
private theorem multiUserSINR_le_div {gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u : ℝ}
    (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_u) (hq_sig : 0 ≤ q_sig_sq) (hq_int : 0 < q_int_sq)
    (hH : 0 ≤ H_u) :
    multiUserSINR gamma_0 eta_u coeff_u q_sig_sq q_int_sq H_u ≤ q_sig_sq / q_int_sq := by
  rw [multiUserSINR_def]
  have hden : 0 < gamma_0 * eta_u * coeff_u ^ 2 * H_u * q_int_sq + 1 := by positivity
  rw [div_le_div_iff₀ hden hq_int]; nlinarith
private theorem aEStronglyMeasurable_logb_multiUserSINR {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (gamma_0 eta coeff q_sig_sq q_int_sq : ℝ)
    {H : Ω → ℝ} (hH : AEStronglyMeasurable H μ) :
    AEStronglyMeasurable
      (fun ω ↦ Real.logb 2 (1 + multiUserSINR gamma_0 eta coeff q_sig_sq q_int_sq (H ω))) μ := by
  have hm : Measurable fun x : ℝ ↦
      Real.logb 2 (1 + multiUserSINR gamma_0 eta coeff q_sig_sq q_int_sq x) := by
    simp only [multiUserSINR_def, Real.logb]; fun_prop
  exact (hm.comp_aemeasurable hH.aemeasurable).aestronglyMeasurable
/-- **Remark 9, Eq. (67a)**: as $\gamma_0 \to \infty$,
User $T'$'s average achievable rate converges to $\log_2(1 + \frac{q_{t'}^2}{q_t^2 + q_r^2})$. -/
theorem remark9_tendsto_rateTPrime_atTop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q_t q_r q_t' eta_t' eta_r eta_t α β : ℝ}
    (hq : 0 < q_t ^ 2 + q_r ^ 2) (heta_t' : 0 < eta_t') (heta_r : 0 < eta_r) (heta_t : 0 < eta_t)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    {H_t' H_r H_t : Ω → ℝ}
    (hHt'_meas : AEStronglyMeasurable H_t' μ) (hHr_meas : AEStronglyMeasurable H_r μ)
    (hHt_meas : AEStronglyMeasurable H_t μ)
    (hH_pos : ∀ᵐ ω ∂μ, 0 < H_t' ω ∧ 0 < H_r ω ∧ 0 < H_t ω) :
    Tendsto
      (fun gamma_0 ↦ ∫ ω, min
        (min (Real.logb 2 (1 + multiUserSINR gamma_0 eta_t' α (q_t' ^ 2)
                (q_t ^ 2 + q_r ^ 2) (H_t' ω)))
             (Real.logb 2 (1 + multiUserSINR gamma_0 eta_r β (q_t' ^ 2)
                (q_t ^ 2 + q_r ^ 2) (H_r ω))))
        (Real.logb 2 (1 + multiUserSINR gamma_0 eta_t α (q_t' ^ 2)
          (q_t ^ 2 + q_r ^ 2) (H_t ω))) ∂μ)
      atTop (𝓝 (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2)))) := by
  refine tendsto_integral_of_nonneg_le_const μ
    (fun gamma_0 ↦
      ((aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_t' α _ _ hHt'_meas).inf
        (aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_r β _ _ hHr_meas)).inf
        (aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_t α _ _ hHt_meas))
    ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with gamma_0 hg0
    filter_upwards [hH_pos] with ω ⟨hHt', hHr, hHt⟩
    have hnn (eta coeff h : ℝ) (heta : 0 < eta) (hh : 0 < h) :
        0 ≤ Real.logb 2 (1 + multiUserSINR gamma_0 eta coeff (q_t' ^ 2) (q_t ^ 2 + q_r ^ 2) h) :=
      logb_two_one_add_nonneg (multiUserSINR_nonneg hg0 heta.le (sq_nonneg _) hq.le hh.le)
    refine ⟨le_min (le_min (hnn _ _ _ heta_t' hHt') (hnn _ _ _ heta_r hHr))
      (hnn _ _ _ heta_t hHt),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (logb_two_one_add_le_logb_two_one_add
        (multiUserSINR_nonneg hg0 heta_t'.le (sq_nonneg _) hq.le hHt'.le)
        (multiUserSINR_le_div hg0 heta_t'.le (sq_nonneg _) hq hHt'.le))⟩
  · filter_upwards [hH_pos] with ω ⟨hHt', hHr, hHt⟩
    have hq_nn : 0 ≤ q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2) := by positivity
    simpa only [min_self] using
      ((tendsto_logb_two_one_add hq_nn
          (tendsto_multiUserSINR_atTop hq heta_t' hα hHt')).min
        (tendsto_logb_two_one_add hq_nn
          (tendsto_multiUserSINR_atTop hq heta_r hβ hHr))).min
      (tendsto_logb_two_one_add hq_nn
        (tendsto_multiUserSINR_atTop hq heta_t hα hHt))
/-- **Remark 9, Eq. (67b)**: as $\gamma_0 \to \infty$,
User $R'$'s average achievable rate converges to
$\log_2(1 + \frac{q_{r'}^2}{q_t^2 + q_r^2 + q_{t'}^2})$. -/
theorem remark9_tendsto_rateRPrime_atTop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β : ℝ}
    (hq : 0 < q_t ^ 2 + q_r ^ 2 + q_t' ^ 2)
    (heta_r' : 0 < eta_r') (heta_t' : 0 < eta_t') (heta_r : 0 < eta_r) (heta_t : 0 < eta_t)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    {H_r' H_t' H_r H_t : Ω → ℝ}
    (hHr'_meas : AEStronglyMeasurable H_r' μ) (hHt'_meas : AEStronglyMeasurable H_t' μ)
    (hHr_meas : AEStronglyMeasurable H_r μ) (hHt_meas : AEStronglyMeasurable H_t μ)
    (hH_pos : ∀ᵐ ω ∂μ, 0 < H_r' ω ∧ 0 < H_t' ω ∧ 0 < H_r ω ∧ 0 < H_t ω) :
    Tendsto
      (fun gamma_0 ↦ ∫ ω, min
        (min
          (min (Real.logb 2 (1 + multiUserSINR gamma_0 eta_r' β (q_r' ^ 2)
                  (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) (H_r' ω)))
               (Real.logb 2 (1 + multiUserSINR gamma_0 eta_t' α (q_r' ^ 2)
                  (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) (H_t' ω))))
          (Real.logb 2 (1 + multiUserSINR gamma_0 eta_r β (q_r' ^ 2)
            (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) (H_r ω))))
        (Real.logb 2 (1 + multiUserSINR gamma_0 eta_t α (q_r' ^ 2)
          (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) (H_t ω))) ∂μ)
      atTop (𝓝 (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2)))) := by
  refine tendsto_integral_of_nonneg_le_const μ
    (fun gamma_0 ↦
      (((aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_r' β _ _ hHr'_meas).inf
        (aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_t' α _ _ hHt'_meas)).inf
        (aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_r β _ _ hHr_meas)).inf
        (aEStronglyMeasurable_logb_multiUserSINR gamma_0 eta_t α _ _ hHt_meas))
    ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with gamma_0 hg0
    filter_upwards [hH_pos] with ω ⟨hHr', hHt', hHr, hHt⟩
    have hnn (eta coeff h : ℝ) (heta : 0 < eta) (hh : 0 < h) :
        0 ≤ Real.logb 2 (1 + multiUserSINR gamma_0 eta coeff (q_r' ^ 2)
          (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) h) :=
      logb_two_one_add_nonneg (multiUserSINR_nonneg hg0 heta.le (sq_nonneg _) hq.le hh.le)
    refine ⟨le_min (le_min (le_min (hnn _ _ _ heta_r' hHr') (hnn _ _ _ heta_t' hHt'))
        (hnn _ _ _ heta_r hHr)) (hnn _ _ _ heta_t hHt),
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans
        (logb_two_one_add_le_logb_two_one_add
          (multiUserSINR_nonneg hg0 heta_r'.le (sq_nonneg _) hq.le hHr'.le)
          (multiUserSINR_le_div hg0 heta_r'.le (sq_nonneg _) hq hHr'.le))⟩
  · filter_upwards [hH_pos] with ω ⟨hHr', hHt', hHr, hHt⟩
    have hq_nn : 0 ≤ q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) := by positivity
    simpa only [min_self] using
      (((tendsto_logb_two_one_add hq_nn
            (tendsto_multiUserSINR_atTop hq heta_r' hβ hHr')).min
          (tendsto_logb_two_one_add hq_nn
            (tendsto_multiUserSINR_atTop hq heta_t' hα hHt'))).min
        (tendsto_logb_two_one_add hq_nn
          (tendsto_multiUserSINR_atTop hq heta_r hβ hHr))).min
      (tendsto_logb_two_one_add hq_nn
        (tendsto_multiUserSINR_atTop hq heta_t hα hHt))
/-- **Remark 10**: unlike users $R, T', R'$ whose achievable rates saturate at power-allocation
ceilings as $\gamma_0 \to \infty$, the last-decoded user $T$'s rate upper bound $R_t^*(\gamma_0)$
grows without bound ($R_t^*(\gamma_0) \to \infty$ as $\gamma_0 \to \infty$). -/
theorem remark10_tendsto_rateTUpperBound_atTop {N : ℕ}
    {q_t eta_t α ε_t : ℝ} (hqt : q_t ≠ 0) (heta : 0 < eta_t) (hα : α ≠ 0)
    {R_bar : Matrix (Fin N) (Fin N) ℝ} (hE : 0 < expectedCompositeGain R_bar ε_t) :
    Tendsto (fun gamma_0 ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t R_bar) atTop atTop := by
  have hc : 0 < q_t ^ 2 * eta_t * α ^ 2 * expectedCompositeGain R_bar ε_t :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hqt) heta) (sq_pos_of_ne_zero hα)) hE
  have hlin : Tendsto
      (fun gamma_0 : ℝ ↦ 1 + gamma_0 * (q_t ^ 2 * eta_t * α ^ 2 * expectedCompositeGain R_bar ε_t))
      atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.atTop_mul_const hc tendsto_id)
  have hlog : Tendsto (fun x : ℝ ↦ Real.logb 2 x) atTop atTop := by
    simp only [Real.logb, div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two)) Real.tendsto_log_atTop
  refine (hlog.comp hlin).congr fun gamma_0 ↦ ?_
  dsimp only [Function.comp_apply]; rw [rateTUpperBound_def]; ring_nf
/-! ### Section VI: Concrete Numerical Simulation Setup Witnesses (Section VI-A & VI-E) -/

/-- Section VI-A TX-IOS distance $d_b = 10\,\mathrm{m}$. -/
def sim_d_b : ℝ := 10
/-- Section VI-A IOS-user $T$ distance $d_t = 5\,\mathrm{m}$. -/
def sim_d_t : ℝ := 5
/-- Section VI-A IOS-user $R$ distance $d_r = 10\,\mathrm{m}$. -/
def sim_d_r : ℝ := 10
/-- Section VI-E IOS-user $T'$ distance $d_{t'} = 12\,\mathrm{m}$. -/
def sim_d_t' : ℝ := 12
/-- Section VI-E IOS-user $R'$ distance $d_{r'} = 15\,\mathrm{m}$. -/
def sim_d_r' : ℝ := 15
/-- Section VI-A pathloss exponent $\chi = 2.4$. -/
def sim_chi : ℝ := 12 / 5
/-- Section VI-A carrier wavelength $\lambda = 0.1\,\mathrm{m}$ ($3\,\mathrm{GHz}$). -/
def sim_lam : ℝ := 1 / 10
/-- Section VI-A horizontal element length $l = \lambda / 2 = 0.05\,\mathrm{m}$. -/
def sim_l : ℝ := 1 / 20
/-- Section VI-A vertical element length $w = \lambda / 2 = 0.05\,\mathrm{m}$. -/
def sim_w : ℝ := 1 / 20
/-- Section VI-A IOS transmitting amplitude coefficient $\alpha = 0.8$. -/
def sim_alpha : ℝ := 4 / 5
/-- Section VI-A IOS reflecting amplitude coefficient $\beta = 0.6$. -/
def sim_beta : ℝ := 3 / 5
/-- Section VI-A NOMA user $T$ power allocation coefficient $q_t = 0.6$. -/
def sim_q_t : ℝ := 3 / 5
/-- Section VI-A NOMA user $R$ power allocation coefficient $q_r = 0.8$. -/
def sim_q_r : ℝ := 4 / 5
/-- Section VI-A reference pathloss intercept $\Lambda_t = \Lambda_r = -30\,\mathrm{dB}$. -/
def sim_Lambda : ℝ := 1 / 1000
/-- Section VI-A noise variance $\sigma_0^2 = -50\,\mathrm{dBm} = 10^{-8}\,\mathrm{W}$. -/
def sim_sigma_0_sq : ℝ := 1 / 100000000
@[simp, grind =] theorem sim_d_b_def : sim_d_b = 10 := by rfl
@[simp, grind =] theorem sim_d_t_def : sim_d_t = 5 := by rfl
@[simp, grind =] theorem sim_d_r_def : sim_d_r = 10 := by rfl
@[simp, grind =] theorem sim_d_t'_def : sim_d_t' = 12 := by rfl
@[simp, grind =] theorem sim_d_r'_def : sim_d_r' = 15 := by rfl
@[simp, grind =] theorem sim_chi_def : sim_chi = 12 / 5 := by rfl
@[simp, grind =] theorem sim_lam_def : sim_lam = 1 / 10 := by rfl
@[simp, grind =] theorem sim_l_def : sim_l = 1 / 20 := by rfl
@[simp, grind =] theorem sim_w_def : sim_w = 1 / 20 := by rfl
@[simp, grind =] theorem sim_alpha_def : sim_alpha = 4 / 5 := by rfl
@[simp, grind =] theorem sim_beta_def : sim_beta = 3 / 5 := by rfl
@[simp, grind =] theorem sim_q_t_def : sim_q_t = 3 / 5 := by rfl
@[simp, grind =] theorem sim_q_r_def : sim_q_r = 4 / 5 := by rfl
@[simp, grind =] theorem sim_Lambda_def : sim_Lambda = 1 / 1000 := by rfl
@[simp, grind =] theorem sim_sigma_0_sq_def : sim_sigma_0_sq = 1 / 100000000 := by rfl
/-- The Section VI-A IOS amplitude coefficients $(\alpha, \beta) = (0.8, 0.6)$ satisfy passive
lossless energy conservation `IsPassiveIOS`. -/
theorem isPassiveIOS_sim : IsPassiveIOS sim_alpha sim_beta := by
  rw [isPassiveIOS_def]; norm_num
/-- The Section VI-A NOMA power allocation coefficients $(q_t, q_r) = (0.6, 0.8)$ satisfy
`IsValidNOMAPower`. -/
theorem isValidNOMAPower_sim : IsValidNOMAPower sim_q_t sim_q_r := by
  rw [isValidNOMAPower_def]; norm_num
/-- Under the Section VI-A distances $d_t = 5 < d_r = 10$, user $T$ has strictly larger large-scale
channel gain than user $R$ ($\eta_r < \eta_t$). -/
theorem pathloss_sim_lt :
    pathloss sim_Lambda sim_d_b sim_d_r sim_chi <
      pathloss sim_Lambda sim_d_b sim_d_t sim_chi :=
  pathloss_lt_pathloss_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Under the Section VI-A & VI-E four-user distances
$(d_t, d_r, d_{t'}, d_{r'}) = (5, 10, 12, 15)$, the pathloss coefficients satisfy
`IsFourUserPathlossOrdered` ($0 < \eta_{r'} < \eta_{t'} < \eta_r < \eta_t$). -/
theorem isFourUserPathlossOrdered_sim :
    IsFourUserPathlossOrdered
      (pathloss sim_Lambda sim_d_b sim_d_r' sim_chi)
      (pathloss sim_Lambda sim_d_b sim_d_t' sim_chi)
      (pathloss sim_Lambda sim_d_b sim_d_r sim_chi)
      (pathloss sim_Lambda sim_d_b sim_d_t sim_chi) := by
  refine ⟨pathloss_pos _ (by norm_num) (by norm_num) (by norm_num),
    pathloss_lt_pathloss_of_lt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pathloss_lt_pathloss_of_lt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pathloss_sim_lt⟩
/-- The Section VI-E four-user power allocation
$(q_{r'}^2, q_{t'}^2, q_r^2, q_t^2) = (0.4, 0.3, 0.2, 0.1)$ satisfies `IsFourUserNOMAPower`. -/
theorem isFourUserNOMAPower_sim :
    IsFourUserNOMAPower (Real.sqrt (4 / 10)) (Real.sqrt (3 / 10))
      (Real.sqrt (2 / 10)) (Real.sqrt (1 / 10)) := by
  rw [isFourUserNOMAPower_def]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), Real.sqrt_pos.mpr (by norm_num),
    Real.sqrt_pos.mpr (by norm_num), Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num
end Papers.arxiv_2112_11512
