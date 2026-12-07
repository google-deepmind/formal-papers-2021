module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataIntegral
public import PaperLib.Analysis.Asymptotics.MonotoneDensityZero
public import Papers.arxiv_2106_10939.Model
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Weight-Moment Asymptotics, Large Deviations, and Karamata Auxiliary Lemmas

This module formalizes all auxiliary analytic and probabilistic results from Section 4 and the
Appendix of Thierry Huillet and Martin Möhle, *Asymptotic genealogies for a class of generalized
Wright–Fisher models* (`arXiv:2106.10939v2`):

## Main declarations

* `Papers.arxiv_2106_10939.IsIIDPosSeq.exists_prob_partialSum_le_pow`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.exists_prob_partialSum_le_pow_of_lt_mean`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.exists_prob_partialSum_le_pow_of_ennrealMean_top`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.exists_prob_sum_Ico_one_le_pow`:
  exponential decay of lower partial-sum tail probabilities.
* `Papers.arxiv_2106_10939.IsIIDPosSeq.isEquivalent_integral_div_add_rpow`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.isEquivalent_integral_div_max_rpow`:
  tail-regularity asymptotics for $(X / (X + x))^p$ and $(X / (X \vee x))^p$.
* `Papers.arxiv_2106_10939.IsIIDPosSeq.integral_prod_simplicialWeight_eq`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.modelPhi_eq_integral_laplace`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.isEquivalent_integral_prod_simplicialWeight_Ioo`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.isEquivalent_modelPhi_Ioo`,
  `Papers.arxiv_2106_10939.IsIIDPosSeq.isEquivalent_one_div_integral_laplace_Ioo`:
  Laplace integral identity, localized $(0, \delta)$ asymptotics, and first-moment specialization.
* `Papers.arxiv_2106_10939.tendsto_monotoneDensityZero_tail`,
  `Papers.arxiv_2106_10939.tendsto_monotoneDensityZero_Ioi`,
  `Papers.arxiv_2106_10939.tendsto_monotoneDensityZero_deriv`:
  zero-side monotone density theorem and its logarithmic-derivative remark.
* `Papers.arxiv_2106_10939.karamata_slowlyVarying_integral_seq_atZero`,
  `Papers.arxiv_2106_10939.karamata_slowlyVarying_integral_seq_atTop`,
  `Papers.arxiv_2106_10939.karamata_regularlyVarying_integral_seq_atZero`,
  `Papers.arxiv_2106_10939.karamata_regularlyVarying_integral_seq_atTop`:
  repaired uniform-bound sequence Karamata integral extraction theorems.
* `Papers.arxiv_2106_10939.exists_karamatalemma_counterexample`,
  `Papers.arxiv_2106_10939.exists_karamatacorollary_counterexample`:
  explicit counterexamples under pointwise moment finiteness without a uniform moment-ratio bound.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 4,
  lines 731–957.
* `main.tex` (`arXiv:2106.10939v2`), Appendix, lines 1488–1620:
  Lemma 4 (`\label{mdt}` + Remark), Lemma 5, and Corollary 1.

## Formalization notes

Appendix Lemma 5 and Appendix Corollary 1
assume only pointwise finiteness of power moments for each `N`, omitting the uniform moment-ratio
bound across `N`. Both repaired uniform theorems and explicit counterexamples violating the
unrepaired statements are formalized here; see `Papers/arxiv_2106_10939/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 1. Section 4 Lemma 1: Exponential Decay of Lower Partial-Sum Tail Probabilities -/

section Lemma1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma exists_trunc_integral_gt [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {a : ℝ} (ha : 0 < a) (hmean : ENNReal.ofReal a < ennrealMean μ X) :
    ∃ M : ℝ, 0 < M ∧ a < ∫ ω, min (X 0 ω) M ∂μ := by
  have hsup : (fun ω : Ω ↦ ⨆ n : ℕ, ENNReal.ofReal (min (X 0 ω) (n : ℝ))) =
      fun ω ↦ ENNReal.ofReal (X 0 ω) := by
    ext ω
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (X 0 ω)
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
  have hm : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (min (X 0 ω) (n : ℝ))) := fun n ↦
    ((hX.measurable 0).min measurable_const).ennreal_ofReal
  have hmono : Monotone (fun n : ℕ ↦ fun ω : Ω ↦ ENNReal.ofReal (min (X 0 ω) (n : ℝ))) :=
    fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hlsup : ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (X 0 ω) (n : ℝ)) ∂μ = ennrealMean μ X := by
    rw [← lintegral_iSup hm hmono, hsup, ennrealMean_def]
  rw [← hlsup] at hmean
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hmean
  let M : ℝ := max 1 (n : ℝ)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left 1 (n : ℝ))
  have hint_M : Integrable (fun ω ↦ min (X 0 ω) M) μ := by
    refine Integrable.of_bound ((hX.measurable 0).min measurable_const).aestronglyMeasurable M ?_
    filter_upwards [hX.nonneg_ae_all 0] with ω hω
    rw [Real.norm_of_nonneg (le_min hω hM_pos.le)]
    exact min_le_right _ _
  have hnn_M : 0 ≤ᵐ[μ] fun ω ↦ min (X 0 ω) M :=
    (hX.nonneg_ae_all 0).mono fun _ hω ↦ le_min hω hM_pos.le
  have hle_M : ∫⁻ ω, ENNReal.ofReal (min (X 0 ω) (n : ℝ)) ∂μ ≤
      ENNReal.ofReal (∫ ω, min (X 0 ω) M ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_M hnn_M]
    exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (le_max_right 1 (n : ℝ)))
  exact ⟨M, hM_pos, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).mp (hn.trans_le hle_M)⟩

private lemma tendsto_one_sub_exp_div (c : ℝ) :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u * c)) / u) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u * c) (-c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const c
  have hd : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u * c)) c 0 := by
    convert h1.exp.neg using 1
    simp
  refine hd.tendsto_slope_zero_right.congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  have hu0 : u ≠ 0 := ne_of_gt hu
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul, sub_neg_eq_add]
  field_simp [hu0]
  ring

private lemma exists_laplace_lt_exp_neg [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {a : ℝ} (ha : 0 < a) (hmean : ENNReal.ofReal a < ennrealMean μ X) :
    ∃ u : ℝ, 0 < u ∧ laplaceX μ X u < Real.exp (-u * a) := by
  obtain ⟨M, hM_pos, hMa⟩ := exists_trunc_integral_gt hX ha hmean
  let μM : ℝ := ∫ ω, min (X 0 ω) M ∂μ
  let g : ℝ → Ω → ℝ := fun u ω ↦ (1 - Real.exp (-u * min (X 0 ω) M)) / u
  have hlim_g : Tendsto (fun u : ℝ ↦ ∫ ω, g u ω ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 μM) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrable_const M) ?_
    · filter_upwards [eventually_mem_nhdsWithin] with u _
      exact (((measurable_const.sub (((hX.measurable 0).min measurable_const).const_mul
        (-u)).exp)).div_const u).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
      filter_upwards [hX.nonneg_ae_all 0] with ω hω
      have hm0 : 0 ≤ min (X 0 ω) M := le_min hω hM_pos.le
      have hmM : min (X 0 ω) M ≤ M := min_le_right _ _
      have hexp_le : Real.exp (-u * min (X 0 ω) M) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have h1sub : 1 - Real.exp (-u * min (X 0 ω) M) ≤ u * min (X 0 ω) M := by
        linarith [Real.add_one_le_exp (-u * min (X 0 ω) M)]
      dsimp only [g]
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hexp_le) hu.le)]
      exact (div_le_iff₀ hu).mpr
        (h1sub.trans ((mul_le_mul_of_nonneg_left hmM hu.le).trans_eq (mul_comm _ _)))
    · filter_upwards [hX.nonneg_ae_all 0] with ω _
      exact tendsto_one_sub_exp_div (min (X 0 ω) M)
  have hdiff : Tendsto (fun u : ℝ ↦ (∫ ω, g u ω ∂μ) - (1 - Real.exp (-u * a)) / u)
      (𝓝[>] (0 : ℝ)) (𝓝 (μM - a)) := hlim_g.sub (tendsto_one_sub_exp_div a)
  obtain ⟨u, (hu : 0 < u), hdiff_pos⟩ :=
    (eventually_mem_nhdsWithin.and (hdiff.eventually (lt_mem_nhds (sub_pos.mpr hMa)))).exists
  refine ⟨u, hu, ?_⟩
  have hmono_g : ∫ ω, g u ω ∂μ ≤ (1 - laplaceX μ X u) / u := by
    have hint_exp : Integrable (fun ω ↦ Real.exp (-u * min (X 0 ω) M)) μ := by
      refine Integrable.of_bound
        (((hX.measurable 0).min measurable_const).const_mul (-u)).exp.aestronglyMeasurable
        1 ?_
      filter_upwards [hX.nonneg_ae_all 0] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [le_min hω hM_pos.le])
    have h1 : ∫ ω, g u ω ∂μ = (1 - ∫ ω, Real.exp (-u * min (X 0 ω) M) ∂μ) / u := by
      simp only [g, div_eq_mul_inv, integral_mul_const]
      rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul]
    have h2 : laplaceX μ X u ≤ ∫ ω, Real.exp (-u * min (X 0 ω) M) ∂μ := by
      rw [laplaceX_apply]
      refine integral_mono_ae (hX.integrable_exp_neg_mul hu.le 0) hint_exp ?_
      filter_upwards with ω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hu.le))
    rw [h1]
    exact div_le_div_of_nonneg_right (sub_le_sub_left h2 1) hu.le
  have hlt : (1 - Real.exp (-u * a)) / u < (1 - laplaceX μ X u) / u := by linarith
  have hlt2 := (div_lt_div_iff_of_pos_right hu).mp hlt
  linarith

/-- **Section 4 Lemma 1 (`\label{lem1}`, general `ENNReal` mean)**: for an i.i.d. almost surely
positive sequence `(X_k)` with extended mean $\mu = \mathbb{E}[X_0] \in (0, \infty]$ and any
$a \in (0, \mu)$, there exists $q \in (0, 1)$ such that
$\mathbb{P}(S_N \le a N) \le q^N$ for all $N \in \mathbb{N}$. -/
theorem IsIIDPosSeq.exists_prob_partialSum_le_pow [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {a : ℝ} (ha : 0 < a) (hmean : ENNReal.ofReal a < ennrealMean μ X) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ N : ℕ, μ.real {ω | partialSum X N ω ≤ a * (N : ℝ)} ≤ q ^ N := by
  obtain ⟨u, hu_pos, hlap⟩ := exists_laplace_lt_exp_neg hX ha hmean
  let q : ℝ := Real.exp (u * a) * laplaceX μ X u
  have hq_pos : 0 < q := mul_pos (Real.exp_pos _) (hX.laplaceX_pos hu_pos.le)
  have hq_lt : q < 1 := by
    calc q = Real.exp (u * a) * laplaceX μ X u := rfl
      _ < Real.exp (u * a) * Real.exp (-u * a) := mul_lt_mul_of_pos_left hlap (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  refine ⟨q, hq_pos, hq_lt, fun N ↦ ?_⟩
  let A : Set Ω := {ω | partialSum X N ω ≤ a * (N : ℝ)}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (hX.measurable_partialSum N) measurable_const
  have hint_exp : Integrable (fun ω ↦ Real.exp (-u * partialSum X N ω)) μ := by
    refine Integrable.of_bound
      ((hX.measurable_partialSum N).const_mul (-u)).exp.aestronglyMeasurable 1 ?_
    filter_upwards [hX.partialSum_nonneg_ae N] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hmarkov : Real.exp (-u * (a * (N : ℝ))) * μ.real A ≤
      ∫ ω, Real.exp (-u * partialSum X N ω) ∂μ := by
    calc Real.exp (-u * (a * (N : ℝ))) * μ.real A
        = ∫ _ in A, Real.exp (-u * (a * (N : ℝ))) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, Real.exp (-u * partialSum X N ω) ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint_exp.integrableOn hA_meas fun ω hω ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hu_pos.le))
      _ ≤ ∫ ω, Real.exp (-u * partialSum X N ω) ∂μ :=
          setIntegral_le_integral hint_exp (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [hX.integral_exp_neg_mul_partialSum u N] at hmarkov
  have hmul_le := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (u * a * (N : ℝ))).le
  have hcancel : Real.exp (u * a * (N : ℝ)) * (Real.exp (-u * (a * (N : ℝ))) * μ.real A) =
      μ.real A := by
    rw [← mul_assoc, ← Real.exp_add, show u * a * (N : ℝ) + -u * (a * (N : ℝ)) = 0 by ring,
      Real.exp_zero, one_mul]
  have hrhs : Real.exp (u * a * (N : ℝ)) * (laplaceX μ X u) ^ N = q ^ N := by
    rw [show u * a * (N : ℝ) = (N : ℕ) * (u * a) by ring, Real.exp_nat_mul, ← mul_pow]
  rwa [hcancel, hrhs] at hmul_le

/-- **Section 4 Lemma 1 (finite-mean corollary)**: when $\mathbb{E}[X_0] < \infty$ and
$0 < a < \mathbb{E}[X_0]$, $\mathbb{P}(S_N \le a N) \le q^N$ for all $N \in \mathbb{N}$ and some
$q \in (0, 1)$. -/
theorem IsIIDPosSeq.exists_prob_partialSum_le_pow_of_lt_mean [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (hint : Integrable (X 0) μ) {a : ℝ} (ha : 0 < a)
    (hamean : a < meanX μ X) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ N : ℕ, μ.real {ω | partialSum X N ω ≤ a * (N : ℝ)} ≤ q ^ N := by
  refine hX.exists_prob_partialSum_le_pow ha ?_
  rw [hX.ennrealMean_eq_ofReal_meanX hint]
  exact (ENNReal.ofReal_lt_ofReal_iff (hX.meanX_pos hint)).mpr hamean

/-- **Section 4 Lemma 1 (infinite-mean corollary)**: when $\mathbb{E}[X_0] = \infty$, for every
$a > 0$ there exists $q \in (0, 1)$ with $\mathbb{P}(S_N \le a N) \le q^N$ for all
$N \in \mathbb{N}$. -/
theorem IsIIDPosSeq.exists_prob_partialSum_le_pow_of_ennrealMean_top [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (htop : ennrealMean μ X = ⊤) {a : ℝ} (ha : 0 < a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ N : ℕ, μ.real {ω | partialSum X N ω ≤ a * (N : ℝ)} ≤ q ^ N :=
  hX.exists_prob_partialSum_le_pow ha (htop ▸ ENNReal.ofReal_lt_top)

/-- Shifted-sum exponential tail decay for $\sum_{i=1}^{N-1} X_i$: for $0 < a$ with
$\mathrm{ofReal}\,a < \mathbb{E}[X_0]$, there exist $N_0 \in \mathbb{N}$ and $q \in (0, 1)$ such
that $\mathbb{P}(\sum_{i \in [1, N)} X_i \le a N) \le q^N$ for all $N > N_0$. -/
theorem IsIIDPosSeq.exists_prob_sum_Ico_one_le_pow [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {a : ℝ} (ha : 0 < a) (hmean : ENNReal.ofReal a < ennrealMean μ X) :
    ∃ (N₀ : ℕ) (q : ℝ), 0 < q ∧ q < 1 ∧
      ∀ N : ℕ, N₀ < N → μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ a * (N : ℝ)} ≤ q ^ N := by
  have hmid : ∃ b : ℝ, a < b ∧ ENNReal.ofReal b < ennrealMean μ X := by
    by_cases htop : ennrealMean μ X = ⊤
    · exact ⟨a + 1, lt_add_one a, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hlt : a < (ennrealMean μ X).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal ha.le htop).mp hmean
      have hmid_lt : (a + (ennrealMean μ X).toReal) / 2 < (ennrealMean μ X).toReal := by linarith
      refine ⟨(a + (ennrealMean μ X).toReal) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal ((a + (ennrealMean μ X).toReal) / 2)
          < ENNReal.ofReal (ennrealMean μ X).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ha.trans hlt)).mpr hmid_lt
        _ = ennrealMean μ X := ENNReal.ofReal_toReal htop
  obtain ⟨b, hab, hbmean⟩ := hmid
  obtain ⟨r, hr0, hr1, hdec⟩ := hX.exists_prob_partialSum_le_pow (ha.trans hab) hbmean
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (b / (b - a))
  let q : ℝ := Real.sqrt r
  have hq0 : 0 < q := Real.sqrt_pos.mpr hr0
  have hq1 : q < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr1)
  refine ⟨max 1 N₀, q, hq0, hq1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_lt ((le_max_left 1 N₀).trans_lt hN)
  have hN_ge : b / (b - a) ≤ (N : ℝ) :=
    hN₀.trans (by exact_mod_cast ((le_max_right 1 N₀).trans_lt hN).le)
  have habN : a * (N : ℝ) ≤ b * ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
    have hmul := (div_le_iff₀ (sub_pos.mpr hab)).mp hN_ge
    linarith
  have hid : IdentDistrib (fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω) (partialSum X (N - 1)) μ μ := by
    simpa only [Nat.add_sub_cancel' hN1] using hX.identDistrib_sum_Ico 1 (N - 1)
  have hIic : μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ a * (N : ℝ)} =
      μ.real {ω | partialSum X (N - 1) ω ≤ a * (N : ℝ)} := by
    have hmap := congrArg (fun ν : Measure ℝ ↦ ν.real (Iic (a * (N : ℝ)))) hid.map_eq
    have hs1 : (fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω) ⁻¹' Iic (a * (N : ℝ)) =
        {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ a * (N : ℝ)} := rfl
    have hs2 : partialSum X (N - 1) ⁻¹' Iic (a * (N : ℝ)) =
        {ω | partialSum X (N - 1) ω ≤ a * (N : ℝ)} := rfl
    rwa [Measure.real_def, Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ hX.measurable i)
        measurableSet_Iic, hs1,
      Measure.real_def, Measure.map_apply (hX.measurable_partialSum (N - 1)) measurableSet_Iic,
        hs2] at hmap
  have hsub : μ.real {ω | partialSum X (N - 1) ω ≤ a * (N : ℝ)} ≤
      μ.real {ω | partialSum X (N - 1) ω ≤ b * ((N - 1 : ℕ) : ℝ)} :=
    measureReal_mono fun _ hω ↦ hω.trans habN
  have hr_le : r ^ (N - 1) ≤ q ^ N := by
    have h2N : N ≤ 2 * (N - 1) := by omega
    calc r ^ (N - 1) = (q ^ 2) ^ (N - 1) := by dsimp only [q]; rw [Real.sq_sqrt hr0.le]
      _ = q ^ (2 * (N - 1)) := by rw [← pow_mul]
      _ ≤ q ^ N := pow_le_pow_of_le_one hq0.le hq1.le h2N
  exact (hIic ▸ hsub).trans ((hdec (N - 1)).trans hr_le)

end Lemma1

/-! ### 2. Section 4 Lemma 2: Regular-Tail Rational and Truncated-Ratio Moment Asymptotics -/

section Lemma2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma integral_rpow_div_add_one_eq_gamma {α p : ℝ} (hα : 0 ≤ α) (hp : α < p) :
    (∫ t in Ioi (0 : ℝ), (p * t ^ (p - 1) / (t + 1) ^ (p + 1)) * t ^ (-α)) =
      Real.Gamma (α + 1) * Real.Gamma (p - α) / Real.Gamma p := by
  have ha : 0 < p - α := sub_pos.mpr hp
  have hb : 0 < α + 1 := by linarith
  have hcongr : EqOn (fun t : ℝ ↦ (p * t ^ (p - 1) / (t + 1) ^ (p + 1)) * t ^ (-α))
      (fun t : ℝ ↦ p * (t ^ ((p - α) - 1) * (1 + t) ^ (-((p - α) + (α + 1))))) (Ioi 0) := by
    intro t (ht : 0 < t)
    have ht1 : 0 < 1 + t := by linarith
    have hpow : t ^ (p - 1) * t ^ (-α) = t ^ ((p - α) - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hden : (t + 1) ^ (p + 1) = (1 + t) ^ ((p - α) + (α + 1)) := by
      rw [add_comm t 1]; congr 1; ring
    dsimp only
    rw [hden, Real.rpow_neg ht1.le]
    calc p * t ^ (p - 1) / (1 + t) ^ ((p - α) + (α + 1)) * t ^ (-α)
        = p * ((t ^ (p - 1) * t ^ (-α)) * ((1 + t) ^ ((p - α) + (α + 1)))⁻¹) := by ring
      _ = p * (t ^ ((p - α) - 1) * ((1 + t) ^ ((p - α) + (α + 1)))⁻¹) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    TauCeti.integral_rpow_mul_one_add_rpow ha hb,
    ProbabilityTheory.beta_comm, ProbabilityTheory.beta]
  have hpa : (α + 1) + (p - α) = p + 1 := by ring
  have hp_pos : 0 < p := hα.trans_lt hp
  rw [hpa, Real.Gamma_add_one hp_pos.ne']
  field_simp [hp_pos.ne']

private lemma tail_measureReal_isRegularlyVarying (hX : IsIIDPosSeq μ X)
    {α : ℝ} {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) :
    IsRegularlyVarying (fun x : ℝ ↦ (lawX μ X).real (Ioi x)) (-α) :=
  (ht.slowlyVarying.rpow_mul (-α)).of_isEquivalent (ht.lawX_tail_equiv hX)

private lemma tail_measureReal_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (fun x : ℝ ↦ ν.real (Ioi x)) :=
  Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

private lemma tail_measureReal_bddAbove (ν : Measure ℝ) [IsProbabilityMeasure ν] (T₁ : ℝ) :
    BddAbove ((fun u : ℝ ↦ |ν.real (Ioi u)|) '' Ioc 0 T₁) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  dsimp only
  rw [abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans probReal_univ.le

/-- **Section 4 Lemma 2 (rational kernel)**: if $X$ satisfies `\label{maincond}`
with index $\alpha \ge 0$ and slowly varying $\ell$, then for every $p > \alpha$,
$\mathbb{E}[(X / (X + x))^p] \sim \frac{\Gamma(\alpha + 1)\Gamma(p - \alpha)}{\Gamma(p)}
x^{-\alpha} \ell(x)$ as $x \to +\infty$. -/
theorem IsIIDPosSeq.isEquivalent_integral_div_add_rpow [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) {p : ℝ} (hp : α < p) :
    (fun x : ℝ ↦ ∫ ω, (X 0 ω / (X 0 ω + x)) ^ p ∂μ) ~[atTop]
      (fun x : ℝ ↦ (Real.Gamma (α + 1) * Real.Gamma (p - α) / Real.Gamma p) *
        (x ^ (-α) * ℓ x)) := by
  let ν := lawX μ X
  have hprob : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  have hp_pos : 0 < p := hα.trans_lt hp
  have hφ : IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioi x)) (-α) :=
    tail_measureReal_isRegularlyVarying hX ht
  let f : ℝ → ℝ := fun t ↦ p * t ^ (p - 1) / (t + 1) ^ (p + 1)
  have hf_nn : ∀ t > (0 : ℝ), 0 ≤ f t := fun t ht0 ↦ by dsimp only [f]; positivity
  have hI_eq := integral_rpow_div_add_one_eq_gamma hα hp
  have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t := by
    have hcongr : EqOn (fun t : ℝ ↦ t ^ (-α) * f t) (fun t : ℝ ↦ f t * t ^ (-α)) (Ioi 0) :=
      fun _ _ ↦ mul_comm _ _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hI_eq]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hp))) (Real.Gamma_pos_of_pos hp_pos)
  have hlow : IntegrableOn (fun t : ℝ ↦ t ^ (-α - (p - α) / 2) * f t) (Ioc 0 1) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ ((p - α) / 2 - 1)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (p - α) / 2 - 1))
    refine (h1.const_mul p).mono'
      (((measurable_id.pow_const (-α - (p - α) / 2)).mul
        (by fun_prop : Measurable f)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hden1 : 1 ≤ (t + 1) ^ (p + 1) := Real.one_le_rpow (by linarith) (by linarith)
    have hpow : t ^ (-α - (p - α) / 2) * t ^ (p - 1) = t ^ ((p - α) / 2 - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hf_nn t ht0)),
      show t ^ (-α - (p - α) / 2) * (p * t ^ (p - 1) / (t + 1) ^ (p + 1)) =
        p * (t ^ (-α - (p - α) / 2) * t ^ (p - 1)) / (t + 1) ^ (p + 1) by ring, hpow]
    exact div_le_self (mul_nonneg hp_pos.le (Real.rpow_nonneg ht0.le _)) hden1
  have hhigh : IntegrableOn (fun t : ℝ ↦ t ^ (-α + (α + 1) / 2) * f t) (Ioi 1) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-(α + 3) / 2)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 3) / 2 < -1) zero_lt_one
    refine (h1.const_mul p).mono'
      (((measurable_id.pow_const (-α + (α + 1) / 2)).mul
        (by fun_prop : Measurable f)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hden : t ^ (p + 1) ≤ (t + 1) ^ (p + 1) :=
      Real.rpow_le_rpow ht0.le (by linarith) (by linarith)
    have hpow : t ^ (-α + (α + 1) / 2) * t ^ (p - 1) / t ^ (p + 1) = t ^ (-(α + 3) / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_sub ht0]; congr 1; ring
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hf_nn t ht0))]
    calc t ^ (-α + (α + 1) / 2) * (p * t ^ (p - 1) / (t + 1) ^ (p + 1))
        = p * (t ^ (-α + (α + 1) / 2) * t ^ (p - 1)) / (t + 1) ^ (p + 1) := by ring
      _ ≤ p * (t ^ (-α + (α + 1) / 2) * t ^ (p - 1)) / t ^ (p + 1) :=
          div_le_div_of_nonneg_left (mul_nonneg hp_pos.le (mul_nonneg (Real.rpow_nonneg ht0.le _)
            (Real.rpow_nonneg ht0.le _))) (Real.rpow_pos_of_pos ht0 _) hden
      _ = p * t ^ (-(α + 3) / 2) := by rw [← hpow]; ring
  have hkar := (hφ.isEquivalent_integral_mul_of_nonpos (tail_measureReal_measurable ν)
    (neg_nonpos.mpr hα) (fun T₁ _ ↦ tail_measureReal_bddAbove ν T₁) hf_nn hI_pos zero_lt_one
    (half_pos (sub_pos.mpr hp)) (half_pos (by linarith)) hlow hhigh).2
  have hLHS : (fun x : ℝ ↦ ∫ ω, (X 0 ω / (X 0 ω + x)) ^ p ∂μ) =ᶠ[atTop]
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), ν.real (Ioi (x * t)) * f t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmap : ∫ ω, (X 0 ω / (X 0 ω + x)) ^ p ∂μ = ∫ y, (y / (y + x)) ^ p ∂ν := by
      have hm : Measurable (fun y : ℝ ↦ (y / (y + x)) ^ p) := by fun_prop
      dsimp only [ν]
      rw [lawX_def]
      exact (integral_map (hX.measurable 0).aemeasurable hm.aestronglyMeasurable).symm
    rw [hmap, integral_div_add_rpow_eq hX.lawX_Iio_zero hx hp_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
  have hRHS : (fun x : ℝ ↦ ν.real (Ioi x) * ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t) ~[atTop]
      (fun x : ℝ ↦ (Real.Gamma (α + 1) * Real.Gamma (p - α) / Real.Gamma p) *
        (x ^ (-α) * ℓ x)) := by
    have h1 := (ht.lawX_tail_equiv hX).mul (IsEquivalent.refl (l := atTop)
      (u := fun _ : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t))
    refine h1.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ ?_))
    have hcomm : ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t = ∫ t in Ioi (0 : ℝ), f t * t ^ (-α) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    dsimp only [Pi.mul_apply]
    rw [hcomm, hI_eq]; ring
  exact (EventuallyEq.isEquivalent hLHS).trans (hkar.trans hRHS)

/-- **Section 4 Lemma 2 (truncated ratio kernel)**: if $X$ satisfies
`\label{maincond}` with index $\alpha \ge 0$ and slowly varying $\ell$, then for every $p > \alpha$,
$\mathbb{E}[(X / (X \vee x))^p] \sim \frac{p}{p - \alpha} x^{-\alpha} \ell(x)$ as
$x \to +\infty$. -/
theorem IsIIDPosSeq.isEquivalent_integral_div_max_rpow [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα : 0 ≤ α) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) {p : ℝ} (hp : α < p) :
    (fun x : ℝ ↦ ∫ ω, (X 0 ω / max (X 0 ω) x) ^ p ∂μ) ~[atTop]
      (fun x : ℝ ↦ (p / (p - α)) * (x ^ (-α) * ℓ x)) := by
  let ν := lawX μ X
  have hprob : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  have hp_pos : 0 < p := hα.trans_lt hp
  have hφ : IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioi x)) (-α) :=
    tail_measureReal_isRegularlyVarying hX ht
  let f : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun t ↦ p * t ^ (p - 1))
  have hf_nn : ∀ t > (0 : ℝ), 0 ≤ f t := fun t _ ↦ by
    dsimp only [f]
    exact indicator_nonneg (fun s (hs : s ∈ Ioc (0 : ℝ) 1) ↦
      mul_nonneg hp_pos.le (Real.rpow_nonneg hs.1.le _)) t
  have hI_eq : ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t = p / (p - α) := by
    have hcongr : EqOn (fun t : ℝ ↦ t ^ (-α) * f t)
        ((Ioc (0 : ℝ) 1).indicator (fun t ↦ p * t ^ (p - α - 1))) (Ioi 0) := by
      intro t (ht0 : 0 < t)
      dsimp only [f]
      by_cases hm : t ∈ Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hm]
        have hpow : t ^ (-α) * t ^ (p - 1) = t ^ (p - α - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        rw [← hpow]; ring
      · simp only [Set.indicator_of_notMem hm, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - α - 1)),
      show p - α - 1 + 1 = p - α by ring,
      Real.zero_rpow (sub_pos.mpr hp).ne', Real.one_rpow, sub_zero]
    ring
  have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t := by
    rw [hI_eq]; exact div_pos hp_pos (sub_pos.mpr hp)
  have hlow : IntegrableOn (fun t : ℝ ↦ t ^ (-α - (p - α) / 2) * f t) (Ioc 0 1) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ ((p - α) / 2 - 1)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (p - α) / 2 - 1))
    refine (IntegrableOn.congr_fun (h1.const_mul p) (fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ?_)
      measurableSet_Ioc)
    dsimp only [f]
    rw [Set.indicator_of_mem ht]
    have hpow : t ^ (-α - (p - α) / 2) * t ^ (p - 1) = t ^ ((p - α) / 2 - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    rw [← hpow]; ring
  have hhigh : IntegrableOn (fun t : ℝ ↦ t ^ (-α + 1) * f t) (Ioi 1) volume := by
    refine IntegrableOn.congr_fun
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 1) volume)
      (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [Set.indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) 1) ↦ ht.not_ge h.2), mul_zero]
  have hkar := (hφ.isEquivalent_integral_mul_of_nonpos (tail_measureReal_measurable ν)
    (neg_nonpos.mpr hα) (fun T₁ _ ↦ tail_measureReal_bddAbove ν T₁) hf_nn hI_pos zero_lt_one
    (half_pos (sub_pos.mpr hp)) zero_lt_one hlow hhigh).2
  have hLHS : (fun x : ℝ ↦ ∫ ω, (X 0 ω / max (X 0 ω) x) ^ p ∂μ) =ᶠ[atTop]
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), ν.real (Ioi (x * t)) * f t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmap : ∫ ω, (X 0 ω / max (X 0 ω) x) ^ p ∂μ = ∫ y, (y / max y x) ^ p ∂ν := by
      have hm : Measurable (fun y : ℝ ↦ (y / max y x) ^ p) :=
        ((measurable_id.div (measurable_id.max measurable_const)).pow_const p)
      dsimp only [ν]
      rw [lawX_def]
      exact (integral_map (hX.measurable 0).aemeasurable hm.aestronglyMeasurable).symm
    rw [hmap, integral_div_max_rpow_eq hX.lawX_Iio_zero hx hp_pos]
    have hcongr : EqOn (fun t : ℝ ↦ ν.real (Ioi (x * t)) * f t)
        ((Ioc (0 : ℝ) 1).indicator (fun t ↦ p * t ^ (p - 1) * ν.real (Ioi (x * t)))) (Ioi 0) := by
      intro t _
      dsimp only [f]
      by_cases hm : t ∈ Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hm]; ring
      · simp only [Set.indicator_of_notMem hm, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hRHS : (fun x : ℝ ↦ ν.real (Ioi x) * ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t) ~[atTop]
      (fun x : ℝ ↦ (p / (p - α)) * (x ^ (-α) * ℓ x)) := by
    have h1 := (ht.lawX_tail_equiv hX).mul (IsEquivalent.refl (l := atTop)
      (u := fun _ : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (-α) * f t))
    refine h1.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.mul_apply]
    rw [hI_eq]; ring
  exact (EventuallyEq.isEquivalent hLHS).trans (hkar.trans hRHS)

end Lemma2

/-! ### 3. Section 4 Lemma 3: Fundamental Laplace Integral Representation and Localization -/

section Lemma3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma rpow_mul_exp_neg_mul_le {u x p : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hp : 0 < p) :
    x ^ p * Real.exp (-u * x) ≤ (p / u) ^ p := by
  have h1 : u * x / p ≤ Real.exp (u * x / p) :=
    (le_add_of_nonneg_left zero_le_one).trans (by simpa [add_comm] using Real.add_one_le_exp _)
  have hpow : (u * x / p) ^ p ≤ Real.exp (u * x) := by
    calc (u * x / p) ^ p ≤ (Real.exp (u * x / p)) ^ p :=
          Real.rpow_le_rpow (by positivity) h1 hp.le
      _ = Real.exp ((u * x / p) * p) := by rw [← Real.exp_mul]
      _ = Real.exp (u * x) := by rw [div_mul_cancel₀ _ hp.ne']
  have h2 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-u * x)).le
  rw [← Real.exp_add, show u * x + -u * x = 0 by ring, Real.exp_zero,
    Real.div_rpow (mul_nonneg hu.le hx) hp.le, Real.mul_rpow hu.le hx] at h2
  have hmul : (u ^ p * x ^ p) * Real.exp (-u * x) ≤ p ^ p := by
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hp p).le
    rw [one_mul] at h3
    calc (u ^ p * x ^ p) * Real.exp (-u * x)
        = u ^ p * x ^ p / p ^ p * Real.exp (-u * x) * p ^ p := by
          field_simp [(Real.rpow_pos_of_pos hp p).ne']
      _ ≤ p ^ p := h3
  rw [Real.div_rpow hp.le hu.le, le_div_iff₀ (Real.rpow_pos_of_pos hu p)]
  linarith [show (u ^ p * x ^ p) * Real.exp (-u * x) = x ^ p * Real.exp (-u * x) * u ^ p by ring]

private lemma integrable_rpow_mul_exp_neg_mul [IsFiniteMeasure μ] (hX : IsIIDPosSeq μ X)
    {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (k : ℕ) :
    Integrable (fun ω ↦ (X k ω) ^ p * Real.exp (-u * X k ω)) μ := by
  have hm : Measurable (fun ω ↦ (X k ω) ^ p * Real.exp (-u * X k ω)) :=
    ((hX.measurable k).pow_const p).mul ((hX.measurable k).const_mul (-u)).exp
  refine Integrable.of_bound hm.aestronglyMeasurable ((p / u) ^ p) ?_
  filter_upwards [hX.nonneg_ae_all k] with ω hω
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hω p) (Real.exp_pos _).le)]
  exact rpow_mul_exp_neg_mul_le hu hω hp

private lemma integral_rpow_mul_exp_neg_mul_pos [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {u p : ℝ} (hu : 0 < u) (hp : 0 < p) :
    0 < ∫ ω, (X 0 ω) ^ p * Real.exp (-u * X 0 ω) ∂μ := by
  have hint := integrable_rpow_mul_exp_neg_mul hX hu hp 0
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ (X 0 ω) ^ p * Real.exp (-u * X 0 ω) :=
    (hX.nonneg_ae_all 0).mono fun ω hω ↦ mul_nonneg (Real.rpow_nonneg hω p) (Real.exp_pos _).le
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  have h1 : μ {ω | 0 < X 0 ω} = 1 :=
    measure_univ (μ := μ) ▸ measure_congr (ae_eq_univ.mpr hX.pos_ae)
  have hsub : {ω | 0 < X 0 ω} ⊆
      Function.support (fun ω ↦ (X 0 ω) ^ p * Real.exp (-u * X 0 ω)) :=
    fun ω hω ↦ mul_ne_zero (Real.rpow_pos_of_pos hω p).ne' (Real.exp_pos _).ne'
  exact lt_of_lt_of_le (h1 ▸ zero_lt_one) (measure_mono hsub)

private lemma measurable_integral_rpow_mul_exp_neg_mul [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (p : ℝ) :
    Measurable (fun u : ℝ ↦ ∫ ω, (X 0 ω) ^ p * Real.exp (-u * X 0 ω) ∂μ) := by
  let g : ℝ × Ω → ℝ := fun q ↦ (X 0 q.2) ^ p * Real.exp (-q.1 * X 0 q.2)
  have hg : StronglyMeasurable (Function.uncurry fun u ω ↦ g (u, ω)) :=
    ((((hX.measurable 0).comp measurable_snd).pow_const p).mul
      (((measurable_fst.neg.mul ((hX.measurable 0).comp measurable_snd))).exp)).stronglyMeasurable
  exact hg.integral_prod_right.measurable

private lemma prod_rpow_neg_eq {j : ℕ} {S : ℝ} (hS : 0 < S) (p : Fin j → ℝ) :
    ∏ i : Fin j, S ^ (-p i) = (1 / S) ^ (∑ i : Fin j, p i) := by
  have hpow : ∀ s : Finset (Fin j), ∏ i ∈ s, S ^ (-p i) = S ^ (∑ i ∈ s, -p i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hS]
  rw [hpow Finset.univ, Finset.sum_neg_distrib, one_div, Real.inv_rpow hS.le, Real.rpow_neg hS.le]

private lemma integrable_laplace_kernel_prod [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) {p : Fin j → ℝ} (hp : ∀ i, 0 < p i) :
    let P : ℝ := ∑ i : Fin j, p i
    let F : ℝ × Ω → ℝ := fun q ↦ q.1 ^ (P - 1) *
      (∏ i : Fin j, ((X i.1 q.2) ^ (p i) * Real.exp (-q.1 * X i.1 q.2))) *
      Real.exp (-q.1 * ∑ m ∈ Finset.Ico j N, X m q.2)
    Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) ∧
      (∀ᵐ ω ∂μ, (∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i)) =
        (Real.Gamma P)⁻¹ * ∫ u in Ioi (0 : ℝ), F (u, ω)) ∧
      (∀ u > (0 : ℝ), ∫ ω, F (u, ω) ∂μ = u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
        ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) := by
  intro P F
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ ↦ hp i) ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  have hN_pos : 1 ≤ N := hj.trans hjN
  have hS_split : ∀ ω, partialSum X N ω =
      (∑ i : Fin j, X i.1 ω) + ∑ m ∈ Finset.Ico j N, X m ω := fun ω ↦ by
    rw [partialSum_apply, ← Finset.sum_range_add_sum_Ico (fun m ↦ X m ω) hjN,
      ← Fin.sum_univ_eq_sum_range]
  have hF_rw_all : ∀ (ω : Ω) (u : ℝ), F (u, ω) =
      (∏ i : Fin j, (X i.1 ω) ^ (p i)) * (u ^ (P - 1) * Real.exp (-(partialSum X N ω * u))) :=
    fun ω u ↦ by
      have hexp : Real.exp (-(partialSum X N ω * u)) =
          (∏ i : Fin j, Real.exp (-u * X i.1 ω)) *
            Real.exp (-u * ∑ m ∈ Finset.Ico j N, X m ω) := by
        rw [hS_split ω, add_mul, neg_add, Real.exp_add, ← Real.exp_sum]
        congr 1
        · congr 1
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · congr 1; ring
      dsimp only [F]
      rw [hexp, Finset.prod_mul_distrib]
      ring
  have hF_meas : Measurable F := by
    refine ((measurable_fst.pow_const (P - 1)).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (((hX.measurable i.1).comp measurable_snd).pow_const (p i)).mul
          ((measurable_fst.neg.mul ((hX.measurable i.1).comp measurable_snd)).exp))).mul
      ((measurable_fst.neg.mul (Finset.measurable_sum (Finset.Ico j N) fun m _ ↦
        (hX.measurable m).comp measurable_snd)).exp)
  have hae_pos : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.range N, 0 < X m ω :=
    (eventually_all_finset (Finset.range N)).mpr fun m _ ↦ hX.pos_ae_all m
  have hrow : ∀ᵐ ω ∂μ, IntegrableOn (fun u : ℝ ↦ F (u, ω)) (Ioi 0) volume ∧
      (∀ u ∈ Ioi (0 : ℝ), 0 ≤ F (u, ω)) ∧
      (∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i)) =
        (Real.Gamma P)⁻¹ * ∫ u in Ioi (0 : ℝ), F (u, ω) ∧
      ∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i) ≤ 1 := by
    filter_upwards [hae_pos] with ω hpos
    have hS : 0 < partialSum X N ω := by
      rw [partialSum_apply]
      exact lt_of_lt_of_le (hpos 0 (Finset.mem_range.mpr hN_pos))
        (Finset.single_le_sum (fun m hm ↦ (hpos m hm).le) (Finset.mem_range.mpr hN_pos))
    have hrow_int : IntegrableOn (fun u : ℝ ↦ F (u, ω)) (Ioi 0) volume := by
      rw [show (fun u : ℝ ↦ F (u, ω)) = fun u ↦ (∏ i : Fin j, (X i.1 ω) ^ (p i)) *
          (u ^ (P - 1) * Real.exp (-(partialSum X N ω * u))) from funext (hF_rw_all ω)]
      exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hP_pos hS).const_mul _
    have hrow_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ F (u, ω) := fun u (hu : 0 < u) ↦ by
      rw [hF_rw_all ω u]
      exact mul_nonneg (Finset.prod_nonneg fun i _ ↦
        Real.rpow_nonneg (hpos i.1 (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hjN))).le _)
        (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
    have hprod_W : ∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i) =
        (∏ i : Fin j, (X i.1 ω) ^ (p i)) * (1 / partialSum X N ω) ^ P := by
      have hterm : ∀ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i) =
          (X i.1 ω) ^ (p i) * (partialSum X N ω) ^ (-p i) := fun i ↦ by
        rw [simplicialWeight_apply, Fin.val_castLE,
          Real.div_rpow (hpos i.1 (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hjN))).le hS.le,
          div_eq_mul_inv, Real.rpow_neg hS.le]
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      exact prod_rpow_neg_eq hS p
    have hinvS : (1 / partialSum X N ω) ^ P = (Real.Gamma P)⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (P - 1) * Real.exp (-(partialSum X N ω * u)) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hP_pos hS, ← mul_assoc,
        mul_comm (Real.Gamma P)⁻¹, mul_assoc,
        inv_mul_cancel₀ (Real.Gamma_pos_of_pos hP_pos).ne', mul_one]
    have hrow_eq : ∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i) =
        (Real.Gamma P)⁻¹ * ∫ u in Ioi (0 : ℝ), F (u, ω) := by
      rw [hprod_W, hinvS, mul_left_comm, ← MeasureTheory.integral_const_mul]
      exact congrArg ((Real.Gamma P)⁻¹ * ·)
        (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hF_rw_all ω u).symm)
    have hle1 : ∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ ↦ Real.rpow_nonneg ?_ _) fun i _ ↦ ?_
      · rw [simplicialWeight_apply]
        exact div_nonneg (hpos i.1 (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hjN))).le hS.le
      · refine Real.rpow_le_one ?_ ?_ (hp i).le
        · rw [simplicialWeight_apply]
          exact div_nonneg (hpos i.1 (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hjN))).le hS.le
        · rw [simplicialWeight_apply, Fin.val_castLE, div_le_one hS, partialSum_apply]
          exact Finset.single_le_sum (fun m hm ↦ (hpos m hm).le)
            (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hjN))
    exact ⟨hrow_int, hrow_nn, hrow_eq, hle1⟩
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm.aemeasurable]
    have hle_gamma : ∀ᵐ ω ∂μ, ∫⁻ u in Ioi (0 : ℝ), ‖F (u, ω)‖ₑ ≤ ENNReal.ofReal (Real.Gamma P) := by
      filter_upwards [hrow] with ω ⟨hint_row, hnn, hrow_eq, hle1⟩
      have h_int_le : ∫ u in Ioi (0 : ℝ), F (u, ω) ≤ Real.Gamma P := by
        have h1 : (Real.Gamma P)⁻¹ * ∫ u in Ioi (0 : ℝ), F (u, ω) ≤ 1 := hrow_eq ▸ hle1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.Gamma_pos_of_pos hP_pos).le
        rwa [← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hP_pos).ne',
          one_mul, mul_one] at h2
      have hnn_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ F (u, ω) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hnn u hu
      rw [lintegral_congr_ae (hnn_ae.mono fun _ h ↦ Real.eNorm_eq_ofReal h),
        ← ofReal_integral_eq_lintegral_ofReal hint_row hnn_ae]
      exact ENNReal.ofReal_le_ofReal h_int_le
    refine lt_of_le_of_lt (lintegral_mono_ae hle_gamma) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have h_inner : ∀ u > (0 : ℝ), ∫ ω, F (u, ω) ∂μ = u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
      ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ := fun u _ ↦ by
    have hF_assoc : (fun ω ↦ F (u, ω)) = fun ω ↦ u ^ (P - 1) *
        ((∏ i : Fin j, (X i.1 ω) ^ (p i) * Real.exp (-u * X i.1 ω)) *
          Real.exp (-u * ∑ m ∈ Finset.Ico j N, X m ω)) := funext fun ω ↦ by
      dsimp only [F]; ring
    rw [hF_assoc, integral_const_mul]
    let κ := Fin j ⊕ Fin (N - j)
    let ιMap : κ → ℕ := Sum.elim Fin.val (fun m ↦ j + m.1)
    have hinj : Function.Injective ιMap := by
      rintro (a | a) (b | b) h
      · simp only [ιMap, Sum.elim_inl] at h; exact congrArg Sum.inl (Fin.ext h)
      · simp only [ιMap, Sum.elim_inl, Sum.elim_inr] at h; omega
      · simp only [ιMap, Sum.elim_inr, Sum.elim_inl] at h; omega
      · simp only [ιMap, Sum.elim_inr] at h; exact congrArg Sum.inr (Fin.ext (by omega))
    let f_κ : κ → ℝ → ℝ := Sum.elim (fun i x ↦ x ^ (p i) * Real.exp (-u * x))
      (fun _ x ↦ Real.exp (-u * x))
    have hind_κ : iIndepFun (fun k ω ↦ X (ιMap k) ω) μ := hX.iIndep.precomp hinj
    have hprod_eq := hind_κ.integral_fun_prod_comp (f := f_κ)
      (fun k ↦ (hX.measurable (ιMap k)).aemeasurable)
      (fun k ↦ by
        rcases k with i | m
        · exact ((measurable_id.pow_const (p i)).mul
            (measurable_id.const_mul (-u)).exp).aestronglyMeasurable
        · exact (measurable_id.const_mul (-u)).exp.aestronglyMeasurable)
    have hL_eq : (fun ω ↦ (∏ i : Fin j, (X i.1 ω) ^ (p i) * Real.exp (-u * X i.1 ω)) *
        Real.exp (-u * ∑ m ∈ Finset.Ico j N, X m ω)) =
        fun ω ↦ ∏ k : κ, f_κ k (X (ιMap k) ω) := by
      ext ω
      rw [Fintype.prod_sum_type]
      congr 1
      have hsum_Ico : ∑ m ∈ Finset.Ico j N, X m ω = ∑ m : Fin (N - j), X (j + m.1) ω := by
        rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      rw [hsum_Ico, Finset.mul_sum, Real.exp_sum]
      rfl
    rw [hL_eq, hprod_eq, Fintype.prod_sum_type]
    have hfac1 : ∀ i : Fin j, ∫ ω, (X i.1 ω) ^ (p i) * Real.exp (-u * X i.1 ω) ∂μ =
        ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ := fun i ↦ by
      have hm : Measurable (fun x : ℝ ↦ x ^ (p i) * Real.exp (-u * x)) :=
        (measurable_id.pow_const (p i)).mul (measurable_id.const_mul (-u)).exp
      exact ((hX.ident i.1).comp hm).integral_eq
    have hfac2 : ∀ m : Fin (N - j), ∫ ω, Real.exp (-u * X (j + m.1) ω) ∂μ = laplaceX μ X u :=
      fun m ↦ by
        rw [laplaceX_apply]
        exact ((hX.ident (j + m.1)).comp (measurable_id.const_mul (-u)).exp).integral_eq
    dsimp only [f_κ, ιMap, Sum.elim_inl, Sum.elim_inr]
    simp_rw [hfac1, hfac2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  exact ⟨hF_int, hrow.mono fun _ h ↦ h.2.2.1, h_inner⟩

/-- **Section 4 Lemma 3 (Eq. `\label{fundamental1}`)**: for $1 \le j \le N$ and
$p_1, \dots, p_j > 0$ with $P = p_1 + \cdots + p_j$,
$\mathbb{E}[W_1^{p_1} \cdots W_j^{p_j}] = \frac{1}{\Gamma(P)} \int_0^\infty u^{P - 1}
\psi(u)^{N - j} \prod_{i=1}^j \mathbb{E}[X_0^{p_i} \mathrm{e}^{-u X_0}]\,\mathrm{d}u$,
where $\psi(u) = \mathrm{laplaceX}\,\mu\,X\,u$ and $W_i = X_i / S_N$. -/
theorem IsIIDPosSeq.integral_prod_simplicialWeight_eq [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N)
    {p : Fin j → ℝ} (hp : ∀ i, 0 < p i) :
    ∫ ω, (∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i)) ∂μ =
      (Real.Gamma (∑ i : Fin j, p i))⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ ((∑ i : Fin j, p i) - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ := by
  obtain ⟨hF_int, hlap_S, h_inner⟩ := integrable_laplace_kernel_prod hX hj hjN hp
  have hswap := (integral_prod_symm _ hF_int).symm.trans (integral_prod _ hF_int)
  rw [integral_congr_ae hlap_S, integral_const_mul, hswap]
  exact congrArg ((Real.Gamma (∑ i : Fin j, p i))⁻¹ * ·)
    (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ h_inner u hu)

/-- `modelPhi` specialization of `\label{fundamental1}` for positive natural exponents
`k : Fin j → ℕ` (`∀ i, 1 ≤ k i`):
$\Phi_j^{(N)}(k_1, \dots, k_j) = \frac{(N)_j}{\Gamma(K)} \int_0^\infty u^{K - 1}
\psi(u)^{N - j} \prod_{i=1}^j \mathbb{E}[X_0^{k_i} \mathrm{e}^{-u X_0}]\,\mathrm{d}u$. -/
theorem IsIIDPosSeq.modelPhi_eq_integral_laplace [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) :
    modelPhi μ X N j k =
      ((Nat.descFactorial N j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
        ∫ u in Ioi (0 : ℝ), u ^ ((∑ i : Fin j, (k i : ℝ)) - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ := by
  rw [modelPhi_of_le μ X hjN k]
  have hp : ∀ i : Fin j, (0 : ℝ) < (k i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hk i)
  have h1 := hX.integral_prod_simplicialWeight_eq hj hjN hp
  simp_rw [Real.rpow_natCast] at h1
  rw [h1]
  ring

private lemma integrableOn_Ioi_prod_laplace [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {j : ℕ} (hj : 1 ≤ j) {p : Fin j → ℝ} (hp : ∀ i, 0 < p i) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((∑ i, p i) - 1) *
      ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) (Ioi 0) volume := by
  obtain ⟨hF_int, _, h_inner⟩ := integrable_laplace_kernel_prod hX hj le_rfl hp
  refine Integrable.congr (Integrable.integral_prod_left hF_int)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
  have hu_eq := h_inner u hu
  simp only [Nat.sub_self, pow_zero, mul_one] at hu_eq
  exact hu_eq

/-- **Section 4 Lemma 3 (Eq. `\label{fundamental2}`)**: for fixed $j \ge 1$, $p_1, \dots, p_j > 0$,
and $\delta > 0$, the asymptotic behaviour of $\mathbb{E}[W_1^{p_1} \cdots W_j^{p_j}]$ as
$N \to \infty$ is determined by $u \in (0, \delta)$:
$\mathbb{E}[W_1^{p_1} \cdots W_j^{p_j}] \sim \frac{1}{\Gamma(P)} \int_{(0, \delta)} u^{P - 1}
\psi(u)^{N - j} \prod_{i=1}^j \mathbb{E}[X_0^{p_i} \mathrm{e}^{-u X_0}]\,\mathrm{d}u$. -/
theorem IsIIDPosSeq.isEquivalent_integral_prod_simplicialWeight_Ioo [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {j : ℕ} (hj : 1 ≤ j) {p : Fin j → ℝ} (hp : ∀ i, 0 < p i)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun N : ℕ ↦ if h : j ≤ N then
        ∫ ω, ∏ i : Fin j, (simplicialWeight X N (Fin.castLE h i) ω) ^ (p i) ∂μ
      else 0) ~[atTop]
      (fun N : ℕ ↦ (Real.Gamma (∑ i : Fin j, p i))⁻¹ *
        ∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin j, p i) - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) := by
  let P : ℝ := ∑ i : Fin j, p i
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ ↦ hp i) ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  let f : ℝ → ℝ := fun u ↦ u ^ (P - 1) *
    ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ
  have hf_pos : ∀ u > (0 : ℝ), 0 < f u := fun u hu ↦
    mul_pos (Real.rpow_pos_of_pos hu _)
      (Finset.prod_pos fun i _ ↦ integral_rpow_mul_exp_neg_mul_pos hX hu (hp i))
  have hf_int0 : IntegrableOn f (Ioi 0) volume := integrableOn_Ioi_prod_laplace hX hj hp
  have hf_tail_int : IntegrableOn f (Ioi δ) volume := hf_int0.mono_set (Ioi_subset_Ioi hδ.le)
  have hf_head_int : IntegrableOn f (Ioo 0 (δ / 2)) volume := hf_int0.mono_set fun _ hu ↦ hu.1
  let c₁ : ℝ := (Real.Gamma P)⁻¹ * ∫ u in Ioi δ, f u
  let c₂ : ℝ := (Real.Gamma P)⁻¹ * ∫ u in Ioo 0 (δ / 2), f u
  have hc₁_pos : 0 < c₁ := mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hP_pos)) <|
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi δ))).mono
        fun u hu ↦ (hf_pos u (hδ.trans hu)).le)
      hf_tail_int).mpr (by
        have hinter : Function.support f ∩ Ioi δ = Ioi δ :=
          inter_eq_right.mpr fun u hu ↦ (hf_pos u (hδ.trans hu)).ne'
        rw [hinter, Real.volume_Ioi]
        exact WithTop.top_pos)
  have hc₂_pos : 0 < c₂ := mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hP_pos)) <|
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ (hf_pos u hu.1).le) hf_head_int).mpr
      (by
        have hinter : Function.support f ∩ Ioo 0 (δ / 2) = Ioo 0 (δ / 2) :=
          inter_eq_right.mpr fun u hu ↦ (hf_pos u hu.1).ne'
        rw [hinter, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith))
  have hψ_lt : laplaceX μ X δ < laplaceX μ X (δ / 2) :=
    hX.strictAntiOn_laplaceX (half_pos hδ).le hδ.le (half_lt_self hδ)
  have hψ_pos : 0 < laplaceX μ X (δ / 2) := hX.laplaceX_pos (half_pos hδ).le
  have hψδ_pos : 0 < laplaceX μ X δ := hX.laplaceX_pos hδ.le
  let q : ℝ := laplaceX μ X δ / laplaceX μ X (δ / 2)
  have hq_lim : Tendsto (fun N : ℕ ↦ 1 + (c₁ / c₂) * q ^ (N - j)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ q ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hψδ_pos.le hψ_pos.le)
        ((div_lt_one hψ_pos).mpr hψ_lt)
    simpa only [Function.comp_def, mul_zero, add_zero] using
      tendsto_const_nhds.add ((h1.comp (tendsto_sub_atTop_nat j)).const_mul (c₁ / c₂))
  have hψ_meas : Measurable (laplaceX μ X) := by
    let hq : ℝ × Ω → ℝ := fun q ↦ Real.exp (-q.1 * X 0 q.2)
    have hq_meas : StronglyMeasurable (Function.uncurry fun u ω ↦ hq (u, ω)) :=
      ((measurable_fst.neg.mul ((hX.measurable 0).comp measurable_snd)).exp).stronglyMeasurable
    simpa only [laplaceX_def] using hq_meas.integral_prod_right.measurable
  let A : ℕ → ℝ := fun N ↦ (Real.Gamma P)⁻¹ *
    ∫ u in Ioo (0 : ℝ) δ, u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
      ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ
  let B : ℕ → ℝ := fun N ↦ (Real.Gamma P)⁻¹ *
    ∫ u in Ioi δ, u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
      ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ
  have h_int_full : ∀ N : ℕ, IntegrableOn (fun u : ℝ ↦
      u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
        ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) (Ioi 0) volume := fun N ↦ by
    have hmeas_full : Measurable (fun u : ℝ ↦
        u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) :=
      ((measurable_id.pow_const (P - 1)).mul (hψ_meas.pow_const (N - j))).mul
        (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_integral_rpow_mul_exp_neg_mul hX (p i))
    refine hf_int0.mono' hmeas_full.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hψ_nn : 0 ≤ laplaceX μ X u := (hX.laplaceX_pos hu.le).le
    have hprod_nn : 0 ≤ ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
      Finset.prod_nonneg fun i _ ↦ (integral_rpow_mul_exp_neg_mul_pos hX hu (hp i)).le
    have hpow_le : (laplaceX μ X u) ^ (N - j) ≤ 1 := pow_le_one₀ hψ_nn (hX.laplaceX_le_one hu.le)
    have hnn_term : 0 ≤ u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
        ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (pow_nonneg hψ_nn _)) hprod_nn
    rw [Real.norm_of_nonneg hnn_term]
    calc u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ
        ≤ u ^ (P - 1) * 1 * ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hu.le _)) hprod_nn
      _ = f u := by dsimp only [f]; ring
  have hsplit : ∀ N : ℕ, (hjN : j ≤ N) →
      (∫ ω, ∏ i : Fin j, (simplicialWeight X N (Fin.castLE hjN i) ω) ^ (p i) ∂μ) =
        A N + B N := fun N hjN ↦ by
    rw [hX.integral_prod_simplicialWeight_eq hj hjN hp]
    have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ici δ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    have hu_int := h_int_full N
    have h_add : ∫ u in Ioi (0 : ℝ), u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
        ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ =
        (∫ u in Ioo (0 : ℝ) δ, u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) +
        ∫ u in Ioi δ, u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ := by
      rw [← Ioo_union_Ici_eq_Ioi hδ, setIntegral_union hdisj measurableSet_Ici
        (hu_int.mono_set Ioo_subset_Ioi_self) (hu_int.mono_set (Ici_subset_Ioi.mpr hδ)),
        integral_Ici_eq_integral_Ioi]
    dsimp only [A, B]; rw [h_add, mul_add]
  have hB_le : ∀ N : ℕ, B N ≤ c₁ * (laplaceX μ X δ) ^ (N - j) := fun N ↦ by
    have hmono := setIntegral_mono_on ((h_int_full N).mono_set (Ioi_subset_Ioi hδ.le))
      (hf_tail_int.const_mul ((laplaceX μ X δ) ^ (N - j))) measurableSet_Ioi
      fun u (hu : δ < u) ↦ by
        have hu0 : 0 < u := hδ.trans hu
        have hpow_le : (laplaceX μ X u) ^ (N - j) ≤ (laplaceX μ X δ) ^ (N - j) :=
          pow_le_pow_left₀ (hX.laplaceX_pos hu0.le).le
            ((hX.strictAntiOn_laplaceX.antitoneOn) hδ.le hu0.le hu.le) _
        have hprod_nn : 0 ≤ ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
          Finset.prod_nonneg fun i _ ↦ (integral_rpow_mul_exp_neg_mul_pos hX hu0 (hp i)).le
        dsimp only [f]
        calc u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
              ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ
            ≤ u ^ (P - 1) * (laplaceX μ X δ) ^ (N - j) *
                ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hu0.le _)) hprod_nn
          _ = (laplaceX μ X δ) ^ (N - j) *
                (u ^ (P - 1) * ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ) := by
              ring
    rw [MeasureTheory.integral_const_mul] at hmono
    dsimp only [B, c₁]
    exact (mul_le_mul_of_nonneg_left hmono (inv_pos.mpr (Real.Gamma_pos_of_pos hP_pos)).le).trans_eq
      (by ring)
  have hA_ge : ∀ N : ℕ, c₂ * (laplaceX μ X (δ / 2)) ^ (N - j) ≤ A N := fun N ↦ by
    have hsub_int : ∫ u in Ioo (0 : ℝ) (δ / 2),
        u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ ≤
        ∫ u in Ioo (0 : ℝ) δ,
          u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
            ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ := by
      refine setIntegral_mono_set ((h_int_full N).mono_set fun _ hu ↦ hu.1) ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith)))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (pow_nonneg (hX.laplaceX_pos hu.1.le).le _))
        (Finset.prod_nonneg fun i _ ↦ (integral_rpow_mul_exp_neg_mul_pos hX hu.1 (hp i)).le)
    have hmono := setIntegral_mono_on
      (hf_head_int.const_mul ((laplaceX μ X (δ / 2)) ^ (N - j)))
      ((h_int_full N).mono_set fun _ hu ↦ hu.1) measurableSet_Ioo
      fun u (hu : u ∈ Ioo 0 (δ / 2)) ↦ by
        have hpow_le : (laplaceX μ X (δ / 2)) ^ (N - j) ≤ (laplaceX μ X u) ^ (N - j) :=
          pow_le_pow_left₀ hψ_pos.le
            ((hX.strictAntiOn_laplaceX.antitoneOn) hu.1.le (half_pos hδ).le hu.2.le) _
        have hprod_nn : 0 ≤ ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
          Finset.prod_nonneg fun i _ ↦ (integral_rpow_mul_exp_neg_mul_pos hX hu.1 (hp i)).le
        dsimp only [f]
        calc (laplaceX μ X (δ / 2)) ^ (N - j) *
              (u ^ (P - 1) * ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ)
            = u ^ (P - 1) * (laplaceX μ X (δ / 2)) ^ (N - j) *
                ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ := by ring
          _ ≤ u ^ (P - 1) * (laplaceX μ X u) ^ (N - j) *
                ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (p i) * Real.exp (-u * X 0 ω) ∂μ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hu.1.le _)) hprod_nn
    rw [MeasureTheory.integral_const_mul] at hmono
    dsimp only [A, c₂]
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hsub_int)
      (inv_pos.mpr (Real.Gamma_pos_of_pos hP_pos)).le
    have hEq : c₂ * (laplaceX μ X (δ / 2)) ^ (N - j) =
        (Real.Gamma P)⁻¹ * ((laplaceX μ X (δ / 2)) ^ (N - j) * ∫ u in Ioo 0 (δ / 2), f u) := by
      dsimp only [c₂]; ring
    exact hEq.trans_le hmul
  have hA_pos : ∀ N : ℕ, 0 < A N := fun N ↦
    lt_of_lt_of_le (mul_pos hc₂_pos (pow_pos hψ_pos _)) (hA_ge N)
  have hB_nn : ∀ N : ℕ, 0 ≤ B N := fun N ↦
    mul_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos hP_pos)).le
      (setIntegral_nonneg measurableSet_Ioi fun u (hu : δ < u) ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hδ.trans hu).le _)
          (pow_nonneg (hX.laplaceX_pos (hδ.trans hu).le).le _))
          (Finset.prod_nonneg fun i _ ↦
            (integral_rpow_mul_exp_neg_mul_pos hX (hδ.trans hu) (hp i)).le))
  refine isEquivalent_of_tendsto_one (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hq_lim ?_ ?_)
  · filter_upwards [eventually_ge_atTop j] with N hjN
    dsimp only [Pi.div_apply]
    rw [dite_eq_left hjN, hsplit N hjN, one_le_div (hA_pos N)]
    linarith [hB_nn N]
  · filter_upwards [eventually_ge_atTop j] with N hjN
    dsimp only [Pi.div_apply]
    rw [dite_eq_left hjN, hsplit N hjN, add_div, div_self (hA_pos N).ne']
    have hdiv_le : B N / A N ≤ (c₁ / c₂) * q ^ (N - j) := by
      have hden_pos : 0 < c₂ * (laplaceX μ X (δ / 2)) ^ (N - j) :=
        mul_pos hc₂_pos (pow_pos hψ_pos _)
      calc B N / A N ≤ (c₁ * (laplaceX μ X δ) ^ (N - j)) /
            (c₂ * (laplaceX μ X (δ / 2)) ^ (N - j)) :=
            div_le_div₀ (mul_nonneg hc₁_pos.le (pow_nonneg hψδ_pos.le _)) (hB_le N)
              hden_pos (hA_ge N)
        _ = (c₁ / c₂) * q ^ (N - j) := by dsimp only [q]; rw [div_pow]; ring
    linarith

/-- `modelPhi` asymptotic localization for positive natural exponents
`k : Fin j → ℕ` (`∀ i, 1 ≤ k i`) and any fixed $\delta > 0$:
$\Phi_j^{(N)}(k_1, \dots, k_j) \sim \frac{(N)_j}{\Gamma(K)} \int_{(0, \delta)} u^{K - 1}
\psi(u)^{N - j} \prod_{i=1}^j \mathbb{E}[X_0^{k_i} \mathrm{e}^{-u X_0}]\,\mathrm{d}u$. -/
theorem IsIIDPosSeq.isEquivalent_modelPhi_Ioo [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) {δ : ℝ} (hδ : 0 < δ) :
    (fun N : ℕ ↦ modelPhi μ X N j k) ~[atTop]
      (fun N : ℕ ↦ ((Nat.descFactorial N j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
        ∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin j, (k i : ℝ)) - 1) * (laplaceX μ X u) ^ (N - j) *
          ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ) := by
  have hp : ∀ i : Fin j, (0 : ℝ) < (k i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hk i)
  have heq := ((IsEquivalent.refl (u := fun N : ℕ ↦ (Nat.descFactorial N j : ℝ)) (l := atTop)).mul
    (hX.isEquivalent_integral_prod_simplicialWeight_Ioo hj hp hδ))
  refine (heq.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop j] with N hjN
    dsimp only [Pi.mul_apply]
    rw [dite_eq_left hjN, modelPhi_of_le μ X hjN k]
    simp_rw [Real.rpow_natCast]
  · refine Eventually.of_forall fun N ↦ ?_
    dsimp only [Pi.mul_apply]
    simp_rw [Real.rpow_natCast]
    ring

/-- **Section 4 Lemma 3 (Eq. `\label{fundamentalspecial}`)**: for any fixed $\delta > 0$,
$\frac{1}{N} \sim \int_{(0, \delta)} \mathbb{E}[X_0 \mathrm{e}^{-u X_0}] \psi(u)^{N - 1}\,
\mathrm{d}u$ as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_one_div_integral_laplace_Ioo [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {δ : ℝ} (hδ : 0 < δ) :
    (fun N : ℕ ↦ 1 / (N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ ∫ u in Ioo (0 : ℝ) δ,
        (∫ ω, X 0 ω * Real.exp (-u * X 0 ω) ∂μ) * (laplaceX μ X u) ^ (N - 1)) := by
  have heq := hX.isEquivalent_integral_prod_simplicialWeight_Ioo (j := 1) le_rfl
    (p := ![(1 : ℝ)]) (fun _ ↦ by norm_num) hδ
  have hL : (fun N : ℕ ↦ if h : 1 ≤ N then
      ∫ ω, ∏ i : Fin 1, (simplicialWeight X N (Fin.castLE h i) ω) ^ (![(1 : ℝ)] i) ∂μ
    else 0) =ᶠ[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [dite_eq_left hN]
    have hfun : (fun ω ↦ ∏ i : Fin 1,
          (simplicialWeight X N (Fin.castLE hN i) ω) ^ (![(1 : ℝ)] i)) =
        fun ω ↦ simplicialWeight X N ⟨0, hN⟩ ω := by
      ext ω
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
      rw [Real.rpow_one]
      rfl
    rw [hfun]
    exact integral_simplicialWeight_eq_one_div hX hN ⟨0, hN⟩
  refine (EventuallyEq.isEquivalent hL).symm.trans
    (heq.congr_right (Eventually.of_forall fun N ↦ ?_))
  have hsum1 : ∑ i : Fin 1, (![(1 : ℝ)] i) = 1 := by simp
  dsimp only
  rw [hsum1, Real.Gamma_one, inv_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  have hprod : ∏ i : Fin 1, ∫ ω, (X 0 ω) ^ (![(1 : ℝ)] i) * Real.exp (-u * X 0 ω) ∂μ =
      ∫ ω, X 0 ω * Real.exp (-u * X 0 ω) ∂μ := by
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_one])
  rw [hprod, sub_self, Real.rpow_zero, one_mul, mul_comm]

end Lemma3

/-! ### 4. Appendix Lemma 4: Zero-Side Monotone Density Theorem and Remark -/

section AppendixLemma4

/-- **Appendix Lemma 4 (`\label{mdt}`, finite endpoint $x_0 > 0$)**: if
$G(x) = \int_{(x, x_0)} g(y)\,\mathrm{d}y$ satisfies $G(x) \sim x^{-\rho} \ell(x)$ as
$x \to 0^+$ with $\rho \in [0, \infty)$ and $\ell$ slowly varying at $0^+$, and $g$ is monotone or
antitone on $(0, \delta)$ for some $\delta > 0$, then $x^{\rho + 1} g(x) / \ell(x) \to \rho$ as
$x \to 0^+$. -/
theorem tendsto_monotoneDensityZero_tail {ℓ g G : ℝ → ℝ} {x₀ δ ρ : ℝ}
    (hx₀ : 0 < x₀) (hδ : 0 < δ) (_ : 0 ≤ ρ) (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hmono : MonotoneOn g (Ioo 0 δ) ∨ AntitoneOn g (Ioo 0 δ))
    (hint : ∀ x ∈ Ioo 0 x₀, IntegrableOn g (Ioo x x₀) volume)
    (hG : ∀ x ∈ Ioo 0 x₀, G x = ∫ y in Ioo x x₀, g y)
    (heq : G ~[𝓝[>] (0 : ℝ)] (fun x ↦ x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x : ℝ ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
  have heq' : (fun x ↦ ∫ y in Ioo x x₀, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ 1 * x ^ (-ρ) * ℓ x) := by
    have hcongr : (fun x ↦ ∫ y in Ioo x x₀, g y) =ᶠ[𝓝[>] (0 : ℝ)] G := by
      filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      exact (hG x hx).symm
    exact (EventuallyEq.isEquivalent hcongr).trans
      (heq.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by ring)))
  simpa only [one_mul] using
    hℓ.tendsto_mul_rpow_div_of_integral_tail_isEquivalent hx₀ hδ one_ne_zero hmono hint heq'

/-- **Appendix Lemma 4 (`\label{mdt}`, infinite endpoint $x_0 = \infty$)**: if
$G(x) = \int_{(x, \infty)} g(y)\,\mathrm{d}y$ satisfies $G(x) \sim x^{-\rho} \ell(x)$ as
$x \to 0^+$ with $\rho \in [0, \infty)$ and $\ell$ slowly varying at $0^+$, and $g$ is monotone or
antitone on $(0, \delta)$ for some $\delta > 0$, then $x^{\rho + 1} g(x) / \ell(x) \to \rho$ as
$x \to 0^+$. -/
theorem tendsto_monotoneDensityZero_Ioi {ℓ g G : ℝ → ℝ} {δ ρ : ℝ}
    (hδ : 0 < δ) (_ : 0 ≤ ρ) (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hmono : MonotoneOn g (Ioo 0 δ) ∨ AntitoneOn g (Ioo 0 δ))
    (hint : ∀ x > (0 : ℝ), IntegrableOn g (Ioi x) volume)
    (hG : ∀ x > (0 : ℝ), G x = ∫ y in Ioi x, g y)
    (heq : G ~[𝓝[>] (0 : ℝ)] (fun x ↦ x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x : ℝ ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
  have heq' : (fun x ↦ ∫ y in Ioi x, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ 1 * x ^ (-ρ) * ℓ x) := by
    have hcongr : (fun x ↦ ∫ y in Ioi x, g y) =ᶠ[𝓝[>] (0 : ℝ)] G := by
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact (hG x hx).symm
    exact (EventuallyEq.isEquivalent hcongr).trans
      (heq.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by ring)))
  simpa only [one_mul] using
    hℓ.tendsto_mul_rpow_div_of_integral_Ioi_isEquivalent hδ one_ne_zero hmono hint heq'

/-- **Appendix Remark after Lemma 4**: when $G'(x) = -g(x)$ near $0^+$, the
monotone density conclusion $x^{\rho + 1} g(x) / \ell(x) \to \rho$ is equivalent to
$x G'(x) / G(x) \to -\rho$ as $x \to 0^+$. -/
theorem tendsto_monotoneDensityZero_deriv {ℓ g G : ℝ → ℝ} {ρ : ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ)
    (heq : G ~[𝓝[>] (0 : ℝ)] (fun x ↦ x ^ (-ρ) * ℓ x))
    (hderiv : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt G (-g x) x) :
    Tendsto (fun x : ℝ ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 ρ) ↔
      Tendsto (fun x : ℝ ↦ x * deriv G x / G x) (𝓝[>] (0 : ℝ)) (𝓝 (-ρ)) := by
  have h_lim1 : Tendsto (fun x : ℝ ↦ G x / (x ^ (-ρ) * ℓ x)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_mem_nhdsWithin, hℓ.eventually_ne_zero] with x hx hℓx
      exact mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' hℓx)).mp heq
  have hG_ne : ∀ᶠ x in 𝓝[>] (0 : ℝ), G x ≠ 0 :=
    (h_lim1.eventually (eventually_ne_nhds one_ne_zero)).mono fun x hx hGx ↦ by
      simp only [hGx, zero_div] at hx
      exact hx rfl
  have hratio : Tendsto (fun x : ℝ ↦ (x ^ (-ρ) * ℓ x) / G x) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hG_ne).mp heq.symm
  constructor
  · intro hg
    have hmul := hg.neg.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hℓ.eventually_ne_zero, hG_ne, hderiv]
      with x (hx : 0 < x) hℓx _ hdx
    rw [hdx.deriv]
    have hpow : x ^ (ρ + 1) * x ^ (-ρ) = x := by
      rw [← Real.rpow_add hx, show ρ + 1 + -ρ = 1 by ring, Real.rpow_one]
    calc -(x ^ (ρ + 1) * g x / ℓ x) * ((x ^ (-ρ) * ℓ x) / G x)
        = -((x ^ (ρ + 1) * x ^ (-ρ)) * g x * (ℓ x / ℓ x)) / G x := by ring
      _ = x * (-g x) / G x := by rw [hpow, div_self hℓx, mul_one]; ring
  · intro hG
    have hmul := hG.neg.mul h_lim1
    rw [mul_one, neg_neg] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hℓ.eventually_ne_zero, hG_ne, hderiv]
      with x (hx : 0 < x) _ hGx hdx
    rw [hdx.deriv]
    have hpow : x / x ^ (-ρ) = x ^ (ρ + 1) := by
      rw [Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm, Real.rpow_add_one hx.ne']
    calc -(x * (-g x) / G x) * (G x / (x ^ (-ρ) * ℓ x))
        = (x / x ^ (-ρ)) * g x * (G x / G x) / ℓ x := by ring
      _ = x ^ (ρ + 1) * g x / ℓ x := by rw [div_self hGx, mul_one, hpow]

end AppendixLemma4

/-! ### 5. Appendix Lemma 5 & Corollary 1: Repaired Uniform Theorems and Counterexamples -/

section AppendixLemma5

/-- **Appendix Lemma 5 (`\label{karamatalemma}`, zero-side repaired form)**: if $L$ is Borel
measurable and slowly varying at $0^+$ with $L$ bounded on every $[x_1, \infty)$ ($x_1 > 0$),
$x_N \to 0^+$, $g_N \ge 0$ satisfies uniform negative- and positive-moment ratio bounds at $a > 0$,
then $\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$. -/
theorem karamata_slowlyVarying_integral_seq_atZero {L : ℝ → ℝ}
    (hL : IsSlowlyVaryingAtZero L) (hmeas : Measurable L)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ |L u|) '' Ici x₁))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ)))
    {g : ℕ → ℝ → ℝ} (hg_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ g N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (-η₁) * g N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g N t ≤ C * ∫ t in Ioi 0, g N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ η₂ * g N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g N t ≤ C * ∫ t in Ioi 0, g N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ L (x N * t) * g N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
        (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) :=
  hL.isEquivalent_integral_mul_seq hmeas hbdd hx hg_nonneg ha hη₁ hη₂ hmom_low hmom_high

/-- **Appendix Lemma 5 (`\label{karamatalemma}`, $+\infty$-side repaired form)**: if $L$ is Borel
measurable and slowly varying at $+\infty$ with $u^{\eta_1/2}|L(u)|$ bounded on $(0, T_1]$ for
every $T_1 > 0$, $x_N \to +\infty$, and $g_N \ge 0$ satisfies uniform negative- and positive-moment
ratio bounds at $a > 0$, then
$\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$. -/
theorem karamata_slowlyVarying_integral_seq_atTop {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {g : ℕ → ℝ → ℝ} (hg_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ g N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ u ^ (η₁ / 2) * |L u|) '' Ioc 0 T₁))
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (-η₁) * g N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (-η₁) * g N t ≤ C * ∫ t in Ioi 0, g N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ η₂ * g N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ η₂ * g N t ≤ C * ∫ t in Ioi 0, g N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ L (x N * t) * g N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
        (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) :=
  hL.isEquivalent_integral_mul_seq hmeas hx hg_nonneg ha hη₁ hη₂ hbdd hmom_low hmom_high

/-- **Appendix Corollary 1 (`\label{karamatacorollary}`, zero-side repaired form)**: for Borel
measurable $\varphi$ regularly varying of index $\gamma \in \mathbb{R}$ at $0^+$, $x_N \to 0^+$,
and $f_N \ge 0$ such that $t^\gamma f_N(t)$ satisfies uniform moment-ratio bounds in
$(\gamma - \eta_1, \gamma + \eta_2)$,
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim
\varphi(x_N) \int_0^\infty t^\gamma f_N(t)\,\mathrm{d}t$. -/
theorem karamata_regularlyVarying_integral_seq_atZero {φ : ℝ → ℝ} {γ : ℝ}
    (hφ : IsRegularlyVaryingAtZero φ γ) (hmeas : Measurable φ)
    (hbdd : ∀ x₁ > 0, BddAbove ((fun u ↦ u ^ (-γ) * |φ u|) '' Ici x₁))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ)))
    {f : ℕ → ℝ → ℝ} (hf_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ f N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (γ - η₁) * f N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (γ - η₁) * f N t ≤ C * ∫ t in Ioi 0, t ^ γ * f N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (γ + η₂) * f N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (γ + η₂) * f N t ≤ C * ∫ t in Ioi 0, t ^ γ * f N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ φ (x N * t) * f N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
        (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ γ * f N t)) :=
  hφ.isEquivalent_integral_mul_seq hmeas hbdd hx hf_nonneg ha hη₁ hη₂ hmom_low hmom_high

/-- **Appendix Corollary 1 (`\label{karamatacorollary}`, $+\infty$-side repaired form)**: for Borel
measurable $\varphi$ regularly varying of index $\gamma \in \mathbb{R}$ at $+\infty$,
$x_N \to +\infty$, and $f_N \ge 0$ with uniform moment-ratio bounds around $\gamma$,
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim
\varphi(x_N) \int_0^\infty t^\gamma f_N(t)\,\mathrm{d}t$. -/
theorem karamata_regularlyVarying_integral_seq_atTop {φ : ℝ → ℝ} {γ : ℝ}
    (hφ : IsRegularlyVarying φ γ) (hmeas : Measurable φ)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {f : ℕ → ℝ → ℝ} (hf_nonneg : ∀ᶠ N in atTop, ∀ t > 0, 0 ≤ f N t)
    {a η₁ η₂ C : ℝ} (ha : 0 < a) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hbdd : ∀ T₁ > 0, BddAbove ((fun u ↦ u ^ (η₁ / 2 - γ) * |φ u|) '' Ioc 0 T₁))
    (hmom_low : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (γ - η₁) * f N t) (Ioc 0 a) volume ∧
      ∫ t in Ioc 0 a, t ^ (γ - η₁) * f N t ≤ C * ∫ t in Ioi 0, t ^ γ * f N t)
    (hmom_high : ∀ᶠ N in atTop, IntegrableOn (fun t ↦ t ^ (γ + η₂) * f N t) (Ioi a) volume ∧
      ∫ t in Ioi a, t ^ (γ + η₂) * f N t ≤ C * ∫ t in Ioi 0, t ^ γ * f N t) :
    (∀ᶠ N in atTop, IntegrableOn (fun t ↦ φ (x N * t) * f N t) (Ioi 0) volume) ∧
      ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
        (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ γ * f N t)) :=
  hφ.isEquivalent_integral_mul_seq hmeas hx hf_nonneg ha hη₁ hη₂ hbdd hmom_low hmom_high

/-- **Counterexample to Appendix Lemma 5 without a uniform moment-ratio
bound**: every hypothesis of Lemma 5 holds (with $L : (0, \infty) \to (0, \infty)$ slowly varying
at $0^+$, $x_N > 0$, $x_N \to 0^+$, $g_N \ge 0$, $0 < \int_0^\infty g_N < \infty$, and both
$\int_0^a t^{-\eta} g_N < \infty$ and $\int_a^\infty t^\eta g_N < \infty$ for all $N, a, \eta$),
yet $\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \not\sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$.
-/
theorem exists_karamatalemma_counterexample :
    ∃ (L : ℝ → ℝ) (x : ℕ → ℝ) (g : ℕ → ℝ → ℝ),
      IsSlowlyVaryingAtZero L ∧ Measurable L ∧ (∀ u, 0 < L u ∧ L u ≤ 1) ∧
      (∀ N, 0 < x N) ∧ Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ N t, 0 ≤ g N t) ∧
      (∀ N, IntegrableOn (g N) (Ioi 0) volume ∧ 0 < ∫ t in Ioi 0, g N t) ∧
      (∀ N, ∀ a > (0 : ℝ), ∀ η > (0 : ℝ),
        IntegrableOn (fun t ↦ t ^ (-η) * g N t) (Ioc 0 a) volume ∧
        IntegrableOn (fun t ↦ t ^ η * g N t) (Ioi a) volume) ∧
      ¬ ((fun N ↦ ∫ t in Ioi 0, L (x N * t) * g N t) ~[atTop]
          (fun N ↦ L (x N) * ∫ t in Ioi 0, g N t)) := by
  obtain ⟨L, x, g, hL, hmeas, hLu, hx_pos, hx_lim, hg_nn, hg_int, _, hmom, hnot⟩ :=
    exists_not_isEquivalent_integral_mul_seq_without_uniform_bound
  exact ⟨L, x, g, hL, hmeas, hLu, hx_pos, hx_lim, hg_nn, hg_int, hmom, hnot⟩

/-- **Counterexample to Appendix Corollary 1 without a uniform
moment-ratio bound**: for any index $\gamma \in \mathbb{R}$, there exist $\varphi$ regularly
varying of index $\gamma$ at $0^+$ with $\varphi(u) > 0$, $x_N > 0$ with $x_N \to 0^+$, and
$f_N \ge 0$ such that $0 < \int_0^\infty t^\eta f_N(t)\,\mathrm{d}t < \infty$ for all
$N \in \mathbb{N}$ and all $\eta \in (\gamma - 1, \gamma + 1)$, yet
$\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \not\sim
\varphi(x_N) \int_0^\infty t^\gamma f_N(t)\,\mathrm{d}t$. -/
theorem exists_karamatacorollary_counterexample (γ : ℝ) :
    ∃ (φ : ℝ → ℝ) (x : ℕ → ℝ) (f : ℕ → ℝ → ℝ),
      IsRegularlyVaryingAtZero φ γ ∧ Measurable φ ∧ (∀ u > 0, 0 < φ u) ∧
      (∀ N, 0 < x N) ∧ Tendsto x atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ N t, 0 ≤ f N t) ∧
      (∀ N, ∀ η ∈ Ioo (γ - 1) (γ + 1),
        IntegrableOn (fun t ↦ t ^ η * f N t) (Ioi 0) volume ∧
        0 < ∫ t in Ioi 0, t ^ η * f N t) ∧
      ¬ ((fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) ~[atTop]
          (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ γ * f N t)) := by
  obtain ⟨L, x, g, hL, hmeas, hLu, hx_pos, hx_lim, hg_nn, hg_int, _, hmom, hnot⟩ :=
    exists_not_isEquivalent_integral_mul_seq_without_uniform_bound
  let φ : ℝ → ℝ := fun u ↦ u ^ γ * L u
  let f : ℕ → ℝ → ℝ := fun N t ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ s ^ (-γ) * g N s) t
  refine ⟨φ, x, f, ?_, (measurable_id.pow_const γ).mul hmeas, ?_, hx_pos, hx_lim, ?_, ?_, ?_⟩
  · refine isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mpr ?_
    refine hL.congr (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    dsimp only [φ]
    rw [← mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, one_mul]
  · intro u hu
    exact mul_pos (Real.rpow_pos_of_pos hu γ) (hLu u).1
  · intro N t
    exact indicator_nonneg
      (fun s (hs : 0 < s) ↦ mul_nonneg (Real.rpow_nonneg hs.le _) (hg_nn N s)) t
  · intro N η hη
    have hlow_pos : IntegrableOn (fun t ↦ t ^ (-(1 : ℝ)) * g N t) (Ioc 0 1) volume :=
      (hmom N 1 zero_lt_one 1 zero_lt_one).1
    have hhigh_pos : IntegrableOn (fun t ↦ t ^ (1 : ℝ) * g N t) (Ioi 1) volume :=
      (hmom N 1 zero_lt_one 1 zero_lt_one).2
    have hcongr : EqOn (fun t ↦ t ^ η * f N t) (fun t ↦ t ^ (η - γ) * g N t) (Ioi 0) :=
      fun t (ht : 0 < t) ↦ by
        dsimp only [f]
        rw [Set.indicator_of_mem ht, ← mul_assoc, ← Real.rpow_add ht, ← sub_eq_add_neg]
    have h_aem : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (η - γ) * g N t)
        (volume.restrict (Ioi 0)) :=
      (measurable_id.pow_const (η - γ)).aestronglyMeasurable.mul (hg_int N).1.aestronglyMeasurable
    have hint_diff : IntegrableOn (fun t ↦ t ^ (η - γ) * g N t) (Ioi 0) volume := by
      have hloc1 : IntegrableOn (fun t ↦ t ^ (η - γ) * g N t) (Ioc 0 1) volume := by
        refine hlow_pos.norm.mono' (h_aem.mono_set Ioc_subset_Ioi_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hg_nn N t)),
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hg_nn N t))]
        have hpow : t ^ (η - γ) ≤ t ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith [hη.1])
        exact mul_le_mul_of_nonneg_right hpow (hg_nn N t)
      have hloc2 : IntegrableOn (fun t ↦ t ^ (η - γ) * g N t) (Ioi 1) volume := by
        refine hhigh_pos.norm.mono' (h_aem.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hg_nn N t)),
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hg_nn N t))]
        have hpow : t ^ (η - γ) ≤ t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht.le (by linarith [hη.2])
        exact mul_le_mul_of_nonneg_right hpow (hg_nn N t)
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hloc1.union hloc2
    refine ⟨hint_diff.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hg_pos := (hg_int N).2
    have hnn_g : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ t ^ (η - γ) * g N t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg (Real.rpow_nonneg ht.le _) (hg_nn N t)
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnn_g hint_diff).mpr ?_
    have hsupp_eq : Function.support (fun t ↦ t ^ (η - γ) * g N t) ∩ Ioi 0 =
        Function.support (g N) ∩ Ioi 0 := by
      ext t; constructor
      · rintro ⟨ht, ht0⟩; exact ⟨fun hg0 ↦ ht (by simp [hg0]), ht0⟩
      · rintro ⟨ht, ht0⟩
        exact ⟨mul_ne_zero (Real.rpow_pos_of_pos ht0 _).ne' ht, ht0⟩
    rw [hsupp_eq]
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ hg_nn N t) (hg_int N).1).mp hg_pos
  · intro heq
    apply hnot
    have hL_eq : (fun N ↦ ∫ t in Ioi 0, φ (x N * t) * f N t) =
        fun N ↦ (x N) ^ γ * ∫ t in Ioi 0, L (x N * t) * g N t := by
      ext N
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [φ, f]
      rw [Set.indicator_of_mem ht, Real.mul_rpow (hx_pos N).le ht.le]
      have htc : t ^ γ * t ^ (-γ) = 1 := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      calc (x N) ^ γ * t ^ γ * L (x N * t) * (t ^ (-γ) * g N t)
          = (x N) ^ γ * ((t ^ γ * t ^ (-γ)) * (L (x N * t) * g N t)) := by ring
        _ = (x N) ^ γ * (L (x N * t) * g N t) := by rw [htc, one_mul]
    have hR_eq : (fun N ↦ φ (x N) * ∫ t in Ioi 0, t ^ γ * f N t) =
        fun N ↦ (x N) ^ γ * (L (x N) * ∫ t in Ioi 0, g N t) := by
      ext N
      have hcongr : EqOn (fun t ↦ t ^ γ * f N t) (g N) (Ioi 0) := fun t (ht : 0 < t) ↦ by
        dsimp only [f]
        rw [Set.indicator_of_mem ht, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel,
          Real.rpow_zero, one_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      dsimp only [φ]; ring
    rw [hL_eq, hR_eq] at heq
    have hcancel := (IsEquivalent.refl (u := fun N ↦ (x N) ^ (-γ)) (l := atTop)).mul heq
    refine (hcancel.congr_left (Eventually.of_forall fun N ↦ ?_)).congr_right
      (Eventually.of_forall fun N ↦ ?_)
    · dsimp only [Pi.mul_apply]
      have hxc : (x N) ^ (-γ) * (x N) ^ γ = 1 := by
        rw [← Real.rpow_add (hx_pos N), neg_add_cancel, Real.rpow_zero]
      rw [← mul_assoc, hxc, one_mul]
    · dsimp only [Pi.mul_apply]
      have hxc : (x N) ^ (-γ) * (x N) ^ γ = 1 := by
        rw [← Real.rpow_add (hx_pos N), neg_add_cancel, Real.rpow_zero]
      rw [← mul_assoc, hxc, one_mul]

end AppendixLemma5

end Papers.arxiv_2106_10939
