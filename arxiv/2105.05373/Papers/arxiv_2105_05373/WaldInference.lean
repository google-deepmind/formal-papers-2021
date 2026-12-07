module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_05373.Asymptotics

import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Studentized Wald Confidence Intervals and Asymptotic Coverage

This module formalizes the two-sided Studentized Wald confidence interval and its asymptotic
$1 - \alpha$ coverage guarantee from Section 3 (lines 414–420) of
`main.tex` (`arXiv:2105.05373v1`):

- Two-sided Wald confidence interval `waldInterval` and exact symmetric characterization
  `mem_waldInterval_iff`.
- Slutsky Studentization `tendstoInDistribution_studentized_of_normal`: whenever
  $\sqrt{n}(\hat{\psi}_n - \psi_0) \xrightarrow{d} \mathcal{N}(0, v)$ with $v > 0$ and
  $\hat{\sigma}_n \xrightarrow{P} \sqrt{v}$, the Studentized statistic
  $\sqrt{n}(\hat{\psi}_n - \psi_0) / \hat{\sigma}_n$ converges in distribution to
  $\mathcal{N}(0, 1)$.
- Exact $1 - \alpha$ asymptotic Wald confidence interval coverage `tendsto_waldInterval_coverage`
  for every $\alpha \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2105_05373.waldInterval`, `Papers.arxiv_2105_05373.mem_waldInterval_iff`:
  two-sided Wald confidence interval $[\hat{\psi}_n \pm z \hat{\sigma}_n / \sqrt{n}]$.
- `Papers.arxiv_2105_05373.tendstoInDistribution_studentized_of_normal`:
  Slutsky Studentization to $\mathcal{N}(0, 1)$.
- `Papers.arxiv_2105_05373.tendsto_waldInterval_coverage`:
  asymptotic $1 - \alpha$ coverage of `waldInterval` (Section 3 lines 414–420).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 3 (lines 414–420): `waldInterval`, `mem_waldInterval_iff`,
  `tendstoInDistribution_studentized_of_normal`, `tendsto_waldInterval_coverage`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

section WaldConfidenceIntervals

/-- Two-sided Wald confidence interval $[\hat{\psi}_n - z \hat{\sigma}_n / \sqrt{n},\;
\hat{\psi}_n + z \hat{\sigma}_n / \sqrt{n}]$ (Section 3 line 416). -/
noncomputable def waldInterval (psiHat sigmaHat : ℝ) (n : ℕ) (z : ℝ) : Set ℝ :=
  Set.Icc (psiHat - z * sigmaHat / Real.sqrt (n : ℝ))
    (psiHat + z * sigmaHat / Real.sqrt (n : ℝ))

/-- Definitional unfolding of `waldInterval`. -/
lemma waldInterval_def (psiHat sigmaHat : ℝ) (n : ℕ) (z : ℝ) :
    waldInterval psiHat sigmaHat n z =
      Set.Icc (psiHat - z * sigmaHat / Real.sqrt (n : ℝ))
        (psiHat + z * sigmaHat / Real.sqrt (n : ℝ)) := by rfl

/-- Membership in `waldInterval`: when $n \ge 1$ and $\hat{\sigma}_n > 0$,
$\psi_0 \in \mathrm{waldInterval}\,\hat{\psi}_n\,\hat{\sigma}_n\,n\,z \iff
\left|\frac{\sqrt{n}(\hat{\psi}_n - \psi_0)}{\hat{\sigma}_n}\right| \le z$. -/
theorem mem_waldInterval_iff {psiHat sigmaHat psi₀ z : ℝ} {n : ℕ}
    (hn : 0 < n) (hσ : 0 < sigmaHat) :
    psi₀ ∈ waldInterval psiHat sigmaHat n z ↔
      |Real.sqrt (n : ℝ) * (psiHat - psi₀) / sigmaHat| ≤ z := by
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [waldInterval_def, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [le_div_iff₀ hσ]
      have h2' : (psi₀ - psiHat) * Real.sqrt (n : ℝ) ≤ z * sigmaHat :=
        (le_div_iff₀ hsq_pos).mp (show psi₀ - psiHat ≤ z * sigmaHat / Real.sqrt (n : ℝ) by linarith)
      linarith
    · rw [div_le_iff₀ hσ]
      have h1' : (psiHat - psi₀) * Real.sqrt (n : ℝ) ≤ z * sigmaHat :=
        (le_div_iff₀ hsq_pos).mp (show psiHat - psi₀ ≤ z * sigmaHat / Real.sqrt (n : ℝ) by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hσ] at h1
    rw [div_le_iff₀ hσ] at h2
    constructor
    · have : psiHat - psi₀ ≤ z * sigmaHat / Real.sqrt (n : ℝ) := by
        rw [le_div_iff₀ hsq_pos]; linarith
      linarith
    · have : psi₀ - psiHat ≤ z * sigmaHat / Real.sqrt (n : ℝ) := by
        rw [le_div_iff₀ hsq_pos]; linarith
      linarith

/-- **Asymptotic Studentization and Wald CI validity** (Section 3 lines 414–420):
if $\sqrt{n}(\hat{\psi}_n - \psi_0) \xrightarrow{d} \mathcal{N}(0, \sigma_0^2)$ with $\sigma_0 > 0$
and $\hat{\sigma}_n \xrightarrow{P} \sigma_0$, then
$\sqrt{n}(\hat{\psi}_n - \psi_0) / \hat{\sigma}_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentized_of_normal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X sigmaHat : ℕ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : TendstoInDistribution X atTop (fun x : ℝ ↦ x) (fun _ ↦ μ) (gaussianReal 0 v))
    (hσ_meas : ∀ n, AEMeasurable (sigmaHat n) μ)
    (hσ_cons : TendstoInMeasure μ sigmaHat atTop (fun _ ↦ Real.sqrt (v : ℝ))) :
    TendstoInDistribution (fun n ω ↦ X n ω / sigmaHat n ω) atTop
      (fun x : ℝ ↦ x) (fun _ ↦ μ) (gaussianReal 0 1) := by
  have hc : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hv_sq : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hZ_law : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 ⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩)
      (gaussianReal 0 v) := by
    rw [hv_sq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hW_law : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std hc hX hZ_law hW_law hσ_meas ?_
  intro ε hε
  simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.mp hσ_cons ε hε

/-- **Asymptotic $1 - \alpha$ coverage of the Wald confidence interval** (Section 3 lines 414–420):
for any asymptotically linear estimator $\hat{\psi}_n$ whose scaled fluctuation
$\sqrt{n}(\hat{\psi}_n - \psi_0) \xrightarrow{d} \mathcal{N}(0, v)$ with $v > 0$ and consistent
standard-error estimator $\hat{\sigma}_n \xrightarrow{P} \sqrt{v}$, the Wald confidence interval
$\hat{\psi}_n \pm q_{1 - \alpha/2} \hat{\sigma}_n / \sqrt{n}$ covers $\psi_0$ with asymptotic
probability $1 - \alpha$ for every $\alpha \in (0, 1)$. -/
theorem tendsto_waldInterval_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {psiHat sigmaHat : ℕ → Ω → ℝ} {psi₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hpsi_al : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (psiHat n ω - psi₀))
      atTop (fun x : ℝ ↦ x) (fun _ ↦ μ) (gaussianReal 0 v))
    (hσ_meas : ∀ n, AEMeasurable (sigmaHat n) μ)
    (hσ_cons : TendstoInMeasure μ sigmaHat atTop (fun _ ↦ Real.sqrt (v : ℝ)))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ μ.real
        {ω | psi₀ ∈ waldInterval (psiHat n ω) (sigmaHat n ω) n
          ((gaussianReal 0 1).quantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  let q : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  have hstud := tendstoInDistribution_studentized_of_normal hv hpsi_al hσ_meas hσ_cons
  have hW_law : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hrej := ProbabilityTheory.tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution
    hstud hW_law hα
  have hlim : Tendsto (fun n : ℕ ↦ 1 - μ.real
      {ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|})
      atTop (𝓝 (1 - α)) :=
    tendsto_const_nhds.sub hrej
  have hsqrt_v : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hσ_bad : Tendsto (fun n : ℕ ↦
      μ.real {ω | Real.sqrt (v : ℝ) / 2 ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)|})
      atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      tendstoInMeasure_iff_measureReal_norm.mp hσ_cons (Real.sqrt (v : ℝ) / 2) (half_pos hsqrt_v)
  have hsub : ∀ n : ℕ, 1 ≤ n →
      |μ.real {ω | psi₀ ∈ waldInterval (psiHat n ω) (sigmaHat n ω) n q} -
        (1 - μ.real {ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|})| ≤
      μ.real {ω | Real.sqrt (v : ℝ) / 2 ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)|} := by
    intro n hn
    have hT_nm : NullMeasurableSet
        {ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|} μ := by
      have hX_meas : AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) * (psiHat n ω - psi₀)) μ :=
        hpsi_al.forall_aemeasurable n
      have hT_aem : AEMeasurable
          (fun ω ↦ |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|) μ :=
        continuous_abs.measurable.comp_aemeasurable (hX_meas.div (hσ_meas n))
      have hset :
          {ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|} =ᵐ[μ]
            {ω | q < hT_aem.mk _ ω} :=
        hT_aem.ae_eq_mk.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
      exact (measurableSet_lt measurable_const hT_aem.measurable_mk).nullMeasurableSet.congr
        hset.symm
    have hcomp_eq :
        1 - μ.real {ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|} =
        μ.real {ω | |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω| ≤ q} := by
      have hc : ({ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|})ᶜ =
          {ω | |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω| ≤ q} := by
        ext ω; simp [not_lt]
      rw [← hc, probReal_compl_eq_one_sub₀ hT_nm]
    rw [hcomp_eq]
    let A := {ω | psi₀ ∈ waldInterval (psiHat n ω) (sigmaHat n ω) n q}
    let B := {ω | |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω| ≤ q}
    let E := {ω | Real.sqrt (v : ℝ) / 2 ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)|}
    have hAB : A ⊆ B ∪ E := fun ω hω ↦ by
      by_cases hσ : 0 < sigmaHat n ω
      · left; exact (mem_waldInterval_iff hn hσ).mp hω
      · right
        have h1 : Real.sqrt (v : ℝ) - sigmaHat n ω ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hle : sigmaHat n ω ≤ 0 := not_lt.mp hσ
        change Real.sqrt (v : ℝ) / 2 ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)|
        linarith
    have hBA : B ⊆ A ∪ E := fun ω hω ↦ by
      by_cases hσ : 0 < sigmaHat n ω
      · left; exact (mem_waldInterval_iff hn hσ).mpr hω
      · right
        have h1 : Real.sqrt (v : ℝ) - sigmaHat n ω ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hle : sigmaHat n ω ≤ 0 := not_lt.mp hσ
        change Real.sqrt (v : ℝ) / 2 ≤ |sigmaHat n ω - Real.sqrt (v : ℝ)|
        linarith
    have h1 : μ.real A ≤ μ.real B + μ.real E :=
      (measureReal_mono hAB).trans (measureReal_union_le B E)
    have h2 : μ.real B ≤ μ.real A + μ.real E :=
      (measureReal_mono hBA).trans (measureReal_union_le A E)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop] at hlim hσ_bad ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hσ_bad (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have d1 := hN₁ n hN1
  have d2 := hN₂ n hN2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at d2
  rw [Real.dist_eq] at d1 ⊢
  have dsub := hsub n hn1
  set a := μ.real {ω | psi₀ ∈ waldInterval (psiHat n ω) (sigmaHat n ω) n q}
  set b := 1 - μ.real {ω | q < |Real.sqrt (n : ℝ) * (psiHat n ω - psi₀) / sigmaHat n ω|}
  have htri : |a - (1 - α)| ≤ |a - b| + |b - (1 - α)| := by
    have hs : a - (1 - α) = (a - b) + (b - (1 - α)) := by ring
    rw [hs]
    exact abs_add_le (a - b) (b - (1 - α))
  change |a - (1 - α)| < ε
  linarith

end WaldConfidenceIntervals

end Papers.arxiv_2105_05373
