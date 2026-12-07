module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.StochasticApproximation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Repaired `FLO` Convergence (`thm:weak_conv` and Proposition 2.5 `thm:conv`)

Formalizes Appendix E (`` and repaired Proposition ``),
repaired Proposition 2.5 (``), and unconditional non-degenerate joint-hypothesis
witnesses for Guo et al., "Tight Mutual Information Estimation With Contrastive Fenchel-Legendre
Optimization" (`arXiv:2107.01131v3`), under standard Lean axioms only.

## Main declarations

* `L`-smoothness ascent lemma & repaired Appendix E Proposition `thm:weak_conv`:
  `ascent_le_of_lipschitz_gradient`, `tendsto_zero_grad_of_summable_step_sq_and_kc`,
  `generalizedSGD_ae_summable_and_tendsto_grad_zero`,
  `generalizedSGD_tendsto_integral_sq_grad_zero`.
* Repaired Proposition 2.5 (`thm:conv`): `flo_sgd_ae_tendsto_grad_uba_zero`,
  `flo_sgd_ae_tendsto_global_opt`.
* Unconditional non-degenerate witnesses: `correlatedBoolMeasure`, `correlatedBoolCritic`,
  `ubaFromContrast_correlatedBoolCritic`, `witness_flo_uba_grad_identity`,
  `witness_prop_2_5_and_weak_conv`, `witness_flo_sgd_global_opt`, `witness_generalizedSGD_gsa`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex`: Section 2.4 (lines 867–1000),
Proposition 2.5 (``, repaired), and Appendix E (lines 1845–1868: Assumption
`` and repaired Proposition ``).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_01131

/-! ### `L`-Smoothness Ascent Lemma & Repaired Proposition `thm:weak_conv` -/

section RepairedWeakConv

private lemma continuous_of_lip {E : Type*} [NormedAddCommGroup E]
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) :
    Continuous h :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hlip x y).continuous

private lemma memLp_smul_of_mem_Icc {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {w : Ω → ℝ} {d : Ω → E} {a b : ℝ}
    (ha : 0 < a) (hw_meas : StronglyMeasurable w) (hw : ∀ ω, w ω ∈ Set.Icc a b)
    (hd_L2 : MemLp d 2 μ) :
    MemLp (fun ω ↦ w ω • d ω) 2 μ := by
  refine (hd_L2.norm.const_mul b).mono'
    ((hw_meas.smul hd_L2.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr
      (hd_L2.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ congrArg (w ω • ·) hω.symm)) ?_
  filter_upwards with ω
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha (hw ω).1)]
  exact mul_le_mul_of_nonneg_right (hw ω).2 (norm_nonneg _)

private lemma smul_adapted_martingale_bdd {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {M : ℕ → Ω → E} (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {σ : ℝ} (hM_var : ∀ t, ∫ ω, ‖M t ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    IsMartingaleDifference (fun t ω ↦ ξ t ω • M t ω) ℱ μ ∧
    (∀ t, MemLp (fun ω ↦ ξ t ω • M t ω) 2 μ) ∧
    (∀ t, ∫ ω, ‖ξ t ω • M t ω‖ ^ 2 ∂μ ≤ b ^ 2 * σ ^ 2) := by
  have hd' : IsMartingaleDifference (fun t ω ↦ ξ t ω • M t ω) ℱ μ :=
    hM.smul_adapted_of_bdd hξ_adp fun t ↦ ⟨b, fun ω ↦ by
      rw [abs_of_pos (lt_of_lt_of_le ha (hξ_bdd t ω).1)]; exact (hξ_bdd t ω).2⟩
  have hd'_L2 : ∀ t, MemLp (fun ω ↦ ξ t ω • M t ω) 2 μ :=
    fun t ↦ memLp_smul_of_mem_Icc ha ((hξ_adp t).mono (ℱ.le t)) (hξ_bdd t) (hM_L2 t)
  refine ⟨hd', hd'_L2, fun t ↦ ?_⟩
  have hle : ∫ ω, ‖ξ t ω • M t ω‖ ^ 2 ∂μ ≤ ∫ ω, b ^ 2 * ‖M t ω‖ ^ 2 ∂μ :=
    integral_mono (hd'_L2 t).norm.integrable_sq ((hM_L2 t).norm.integrable_sq.const_mul _)
      fun ω ↦ by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha (hξ_bdd t ω).1)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [(hξ_bdd t ω).1, (hξ_bdd t ω).2, ha])
          (sq_nonneg _)
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (hM_var t) (sq_nonneg b))

/-- Quadratic lower bound (ascent lemma) for an `L`-smooth function on a real Hilbert space:
if `f` has `L`-Lipschitz gradient `gradF`, then
`f x + ⟪gradF x, v⟫ - (L / 2) * ‖v‖ ^ 2 ≤ f (x + v)`. -/
theorem ascent_le_of_lipschitz_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {gradF : E → E} {L : ℝ}
    (hf : ∀ x, HasGradientAt f (gradF x) x)
    (hlip : ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) (x v : E) :
    f x + ⟪gradF x, v⟫ - (L / 2) * ‖v‖ ^ 2 ≤ f (x + v) := by
  let ψ : ℝ → ℝ := fun t ↦
    f (x + t • v) - (f x + t * ⟪gradF x, v⟫ - (L / 2) * t ^ 2 * ‖v‖ ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (⟪gradF (x + t • v) - gradF x, v⟫ + L * t * ‖v‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hfcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪gradF (x + t • v), v⟫ t := by
      have hc := ((hasGradientAt_iff_hasFDerivAt).mp (hf (x + t • v))).comp_hasDerivAt t hline
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * ⟪gradF x, v⟫) ⟪gradF x, v⟫ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪gradF x, v⟫).const_add (f x)
    have h2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (hsq.const_mul (L / 2)).mul_const (‖v‖ ^ 2) using 1; ring
    convert hfcomp.sub (h1.sub h2) using 1; rw [inner_sub_left]; ring
  have h01 : ψ 0 ≤ ψ 1 := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    rw [(hderiv t).deriv]
    have hcs : |⟪gradF (x + t • v) - gradF x, v⟫| ≤ L * t * ‖v‖ ^ 2 :=
      calc |⟪gradF (x + t • v) - gradF x, v⟫|
          ≤ ‖gradF (x + t • v) - gradF x‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (L * ‖(x + t • v) - x‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
        _ = L * t * ‖v‖ ^ 2 := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (interior_subset ht).1]; ring
    linarith [(abs_le.mp hcs).1]
  simp only [ψ, zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_self, one_smul, one_mul, one_pow] at h01
  linarith

private lemma exists_upcrossing_of_not_tendsto_zero
    {G η : ℕ → ℝ} (hG_nn : ∀ t, 0 ≤ G t) (hη_pos : ∀ t, 0 < η t)
    (hη_div : ¬ Summable η) (hsum : Summable (fun t ↦ η t * G t ^ 2))
    (hnt : ¬ Tendsto G atTop (𝓝 0)) :
    ∃ ε > 0, ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ n ≤ m ∧
      2 * ε ≤ G n ∧ G m < ε ∧ (∀ k ∈ Finset.Ico n m, ε ≤ G k) ∧
      ∑ k ∈ Finset.Ico n m, η k * G k ≤ ε⁻¹ * ∑ k ∈ Finset.Ico n m, η k * G k ^ 2 := by
  rw [Metric.tendsto_atTop] at hnt; push Not at hnt
  obtain ⟨δ, hδ, hfreq⟩ := hnt
  refine ⟨δ / 2, half_pos hδ, fun N ↦ ?_⟩
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  obtain ⟨n, hn_ge, hn_big⟩ := hfreq N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG_nn n)] at hn_big
  have hn_big' : 2 * ε ≤ G n := by dsimp only [ε]; linarith
  have hex_small : ∃ m, n ≤ m ∧ G m < ε := by
    by_contra hall; push Not at hall
    apply hη_div; rw [← summable_nat_add_iff n]
    refine Summable.of_nonneg_of_le (fun _ ↦ (hη_pos _).le) (fun k ↦ ?_)
      (((summable_nat_add_iff n).mpr hsum).mul_left (ε ^ 2)⁻¹)
    have hsq : ε ^ 2 ≤ G (k + n) ^ 2 := by
      have hk := hall (k + n) (Nat.le_add_left n k); nlinarith
    calc η (k + n) = (ε ^ 2)⁻¹ * (η (k + n) * ε ^ 2) := by field_simp [hε.ne']
      _ ≤ (ε ^ 2)⁻¹ * (η (k + n) * G (k + n) ^ 2) := by gcongr; exact (hη_pos _).le
  classical
  let m : ℕ := Nat.find hex_small
  have hm_spec : n ≤ m ∧ G m < ε := Nat.find_spec hex_small
  have hm_min : ∀ k ∈ Finset.Ico n m, ε ≤ G k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hnot := Nat.find_min hex_small hk.2; push Not at hnot; exact hnot hk.1
  have hlin_le : ∑ k ∈ Finset.Ico n m, η k * G k ≤
      ε⁻¹ * ∑ k ∈ Finset.Ico n m, η k * G k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkε := hm_min k hk
    have hsq : ε * G k ≤ G k ^ 2 := by nlinarith [hG_nn k]
    calc η k * G k = ε⁻¹ * (η k * (ε * G k)) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (η k * G k ^ 2) := by gcongr; exact (hη_pos k).le
  exact ⟨n, m, hn_ge, hm_spec.1, hn_big', hm_spec.2, hm_min, hlin_le⟩

/-- Deterministic Bertsekas–Tsitsiklis gradient-convergence lemma: if `gradF` is `L`-Lipschitz,
`x (t + 1) = x t + a t • (gradF (x t) + M t)` with `0 < a t`, `¬ Summable a`,
`Summable (fun t ↦ a t * ‖gradF (x t)‖ ^ 2)`, and `IsKushnerClarkNoise a M`, then
`‖gradF (x t)‖ → 0` as `t → ∞`. -/
theorem tendsto_zero_grad_of_summable_step_sq_and_kc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gradF : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    {a : ℕ → ℝ} (ha_pos : ∀ t, 0 < a t) (ha_div : ¬ Summable a)
    {x M : ℕ → E} (hrec : ∀ t, x (t + 1) = x t + a t • (gradF (x t) + M t))
    (hsum : Summable (fun t ↦ a t * ‖gradF (x t)‖ ^ 2))
    (hKC : IsKushnerClarkNoise a M) :
    Tendsto (fun t ↦ ‖gradF (x t)‖) atTop (𝓝 0) := by
  by_contra hnt
  obtain ⟨ε, hε, hup⟩ :=
    exists_upcrossing_of_not_tendsto_zero (fun _ ↦ norm_nonneg _) ha_pos ha_div hsum hnt
  have hL1 : 0 < L + 1 := by linarith
  let η' : ℝ := min (ε ^ 2) (ε ^ 2 / (2 * (L + 1)))
  have hη' : 0 < η' := lt_min (sq_pos_of_pos hε) (div_pos (sq_pos_of_pos hε) (by positivity))
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq η' hη'
  obtain ⟨N₂, hN₂⟩ := (isKushnerClarkNoise_iff.mp hKC) 1 zero_lt_one (ε / (2 * (L + 1)))
    (div_pos hε (by positivity))
  obtain ⟨n, m, hn_ge, hnm, hn_big, hm_lt, hm_min, hlin_le⟩ := hup (max N₁ N₂)
  have htail_lt : ∑ k ∈ Finset.Ico n m, a k * ‖gradF (x k)‖ ^ 2 < η' := by
    have hd := hN₁ m (le_trans (le_trans (le_max_left N₁ N₂) hn_ge) hnm)
      n (le_trans (le_max_left N₁ N₂) hn_ge)
    rwa [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hnm,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_pos k).le (sq_nonneg _))] at hd
  have hclock : stepClock a m ≤ stepClock a n + 1 := by
    have hsum_le : (stepClock a m - stepClock a n) * ε ^ 2 ≤
        ∑ k ∈ Finset.Ico n m, a k * ‖gradF (x k)‖ ^ 2 := by
      rw [stepClock_sub_of_le hnm, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (ha_pos k).le
      have hkε := hm_min k hk; nlinarith
    have hlt1 : (stepClock a m - stepClock a n) * ε ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt hsum_le (lt_of_lt_of_le htail_lt (min_le_left _ _))
    nlinarith [sq_pos_of_pos hε]
  have hM_small := hN₂ n (le_trans (le_max_right N₁ N₂) hn_ge) m hnm hclock
  have hG_small : ‖∑ k ∈ Finset.Ico n m, a k • gradF (x k)‖ < ε / (2 * (L + 1)) := by
    have h1 : ‖∑ k ∈ Finset.Ico n m, a k • gradF (x k)‖ ≤
        ∑ k ∈ Finset.Ico n m, a k * ‖gradF (x k)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos k)])
    have h2 : ε⁻¹ * ∑ k ∈ Finset.Ico n m, a k * ‖gradF (x k)‖ ^ 2 < ε / (2 * (L + 1)) := by
      have hlt2 := mul_lt_mul_of_pos_left
        (lt_of_lt_of_le htail_lt (min_le_right _ _)) (inv_pos.mpr hε)
      have heq : ε⁻¹ * (ε ^ 2 / (2 * (L + 1))) = ε / (2 * (L + 1)) := by
        field_simp [hε.ne']
      rwa [heq] at hlt2
    exact lt_of_le_of_lt (h1.trans hlin_le) h2
  have htele : x m - x n =
      ∑ k ∈ Finset.Ico n m, a k • gradF (x k) + ∑ k ∈ Finset.Ico n m, a k • M k := by
    have hsum_step : ∀ m', n ≤ m' → ∑ k ∈ Finset.Ico n m', (x (k + 1) - x k) = x m' - x n := by
      intro m' hm'
      induction m', hm' using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; abel
    rw [← hsum_step m hnm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrec k, add_sub_cancel_left, smul_add]
  have hxm_xn : ‖x m - x n‖ < ε / (L + 1) := by
    rw [htele]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hG_small hM_small).trans_eq (by
      field_simp [hL1.ne']; ring))
  have hgrad_diff : ‖gradF (x m) - gradF (x n)‖ < ε :=
    calc ‖gradF (x m) - gradF (x n)‖
        ≤ L * ‖x m - x n‖ := hlip _ _
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxm_xn.le hL
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL1)
      _ = ε := by field_simp [hL1.ne']
  have hrev : ‖gradF (x n)‖ - ‖gradF (x m)‖ ≤ ‖gradF (x m) - gradF (x n)‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  linarith

section WeakConvMain

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma memLp_grad_of_lip {gradF : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) {Y : Ω → E} (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ gradF (Y ω)) 2 μ := by
  have hmeas := (continuous_of_lip hL hlip).comp_aestronglyMeasurable hY.aestronglyMeasurable
  refine ((memLp_const ‖gradF 0‖).add (hY.norm.const_mul L)).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  have h1 : ‖gradF (Y ω) - gradF 0‖ ≤ L * ‖Y ω‖ := by simpa using hlip (Y ω) 0
  have h2 : ‖gradF (Y ω)‖ - ‖gradF 0‖ ≤ ‖gradF (Y ω) - gradF 0‖ := norm_sub_norm_le _ _
  linarith

omit [CompleteSpace E] in
private lemma memLp_iter_of_lipschitz
    {gradF : E → E} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    {η : ℕ → ℝ} {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E}
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradF (θ t ω) + M t ω))
    (hθ0_L2 : MemLp (θ 0) 2 μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ) :
    ∀ t, MemLp (θ t) 2 μ := by
  intro t
  induction t with
  | zero => exact hθ0_L2
  | succ t ih =>
    have hξ_step := memLp_smul_of_mem_Icc ha ((hξ_adp t).mono (ℱ.le t)) (hξ_bdd t)
      ((memLp_grad_of_lip hL hlip ih).add (hM_L2 t))
    have hstep_L2 : MemLp (fun ω ↦ (η t * ξ t ω) • (gradF (θ t ω) + M t ω)) 2 μ :=
      (hξ_step.const_smul (η t)).ae_eq (ae_of_all _ fun ω ↦ (mul_smul _ _ _).symm)
    rw [show θ (t + 1) = fun ω ↦ θ t ω + (η t * ξ t ω) • (gradF (θ t ω) + M t ω) from
      funext (hrec t)]
    exact ih.add hstep_L2

private lemma step_lyapunov_bound
    {f : E → ℝ} {gradF : E → E} {L fMax η ξ b : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ b) (hLbη : L * b * η ≤ 1 / 2)
    (hf_grad : ∀ x, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) (x m : E) :
    fMax - f (x + (η * ξ) • (gradF x + m)) ≤
      (fMax - f x) - (1 / 2) * (η * ξ) * ‖gradF x‖ ^ 2 -
        ⟪(η * ξ) • gradF x, m⟫ + L * b ^ 2 * η ^ 2 * ‖m‖ ^ 2 := by
  have hstep := ascent_le_of_lipschitz_gradient hf_grad hgrad_lip x ((η * ξ) • (gradF x + m))
  have hα_pos : 0 < η * ξ := mul_pos hη hξ_pos
  have hα_le : η * ξ ≤ η * b := mul_le_mul_of_nonneg_left hξ_le hη.le
  have hnorm_add : ‖gradF x + m‖ ^ 2 ≤ 2 * ‖gradF x‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
    have htri : ‖gradF x + m‖ ^ 2 ≤ (‖gradF x‖ + ‖m‖) ^ 2 := by
      nlinarith [norm_add_le (gradF x) m, norm_nonneg (gradF x + m), norm_nonneg (gradF x),
        norm_nonneg m]
    nlinarith [sq_nonneg (‖gradF x‖ - ‖m‖)]
  have hα_sq : (η * ξ) ^ 2 ≤ b ^ 2 * η ^ 2 := by
    have hb_pos : 0 < b := lt_of_lt_of_le hξ_pos hξ_le
    nlinarith
  have hquad : (L / 2) * ‖(η * ξ) • (gradF x + m)‖ ^ 2 ≤
      L * (η * ξ) ^ 2 * ‖gradF x‖ ^ 2 + L * b ^ 2 * η ^ 2 * ‖m‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_add (sq_nonneg (η * ξ)))
      (show 0 ≤ L / 2 by linarith)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_sq hL) (sq_nonneg ‖m‖)
    linarith
  have hlin : ⟪gradF x, (η * ξ) • (gradF x + m)⟫ =
      (η * ξ) * ‖gradF x‖ ^ 2 + ⟪(η * ξ) • gradF x, m⟫ := by
    rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, mul_add,
      ← real_inner_smul_left]
  have hcoef : L * (η * ξ) ^ 2 ≤ (1 / 2) * (η * ξ) := by
    have h1 := mul_le_mul_of_nonneg_left hα_le hL; nlinarith
  have hmain : (1 / 2) * (η * ξ) * ‖gradF x‖ ^ 2 ≤
      (η * ξ) * ‖gradF x‖ ^ 2 - L * (η * ξ) ^ 2 * ‖gradF x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖gradF x‖]
  linarith

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma memLp_step_smul {w : Ω → ℝ} {d : Ω → E} {a b : ℝ} (c : ℝ)
    (ha : 0 < a) (hw_meas : StronglyMeasurable w) (hw : ∀ ω, w ω ∈ Set.Icc a b)
    (hd : MemLp d 2 μ) : MemLp (fun ω ↦ (c * w ω) • d ω) 2 μ :=
  ((memLp_smul_of_mem_Icc ha hw_meas hw hd).const_smul c).ae_eq
    (ae_of_all _ fun ω ↦ (mul_smul c (w ω) (d ω)).symm)

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma norm_toLp_eq_sqrt_integral {f : Ω → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = √(∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun a ha ↦ ?_)
    dsimp only; rw [ha, real_inner_self_eq_norm_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma sqrt_integral_norm_sub_le {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |√(∫ ω, ‖f ω‖ ^ 2 ∂μ) - √(∫ ω, ‖g ω‖ ^ 2 ∂μ)| ≤ √(∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ) := by
  have hfg : (fun ω ↦ ‖f ω - g ω‖ ^ 2) = fun ω ↦ ‖(f - g) ω‖ ^ 2 := rfl
  rw [hfg, ← norm_toLp_eq_sqrt_integral hf, ← norm_toLp_eq_sqrt_integral hg,
    ← norm_toLp_eq_sqrt_integral (hf.sub hg), hf.toLp_sub hg]
  exact abs_norm_sub_norm_le _ _

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma sqrt_integral_norm_add_le {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ) ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂μ) + √(∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hfg : (fun ω ↦ ‖f ω + g ω‖ ^ 2) = fun ω ↦ ‖(f + g) ω‖ ^ 2 := rfl
  rw [hfg, ← norm_toLp_eq_sqrt_integral (hf.add hg), ← norm_toLp_eq_sqrt_integral hf,
    ← norm_toLp_eq_sqrt_integral hg, hf.toLp_add hg]
  exact norm_add_le _ _

omit [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma memLp_sum_Ico (s : Finset ℕ) (h : ℕ → Ω → E) (hh : ∀ k ∈ s, MemLp (h k) 2 μ) :
    MemLp (fun ω ↦ ∑ k ∈ s, h k ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hh k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hh j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma sqrt_integral_norm_sum_le
    (s : Finset ℕ) (h : ℕ → Ω → E) (hh : ∀ k ∈ s, MemLp (h k) 2 μ) :
    √(∫ ω, ‖∑ k ∈ s, h k ω‖ ^ 2 ∂μ) ≤ ∑ k ∈ s, √(∫ ω, ‖h k ω‖ ^ 2 ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hk := hh k (Finset.mem_insert_self k s)
    have hs := memLp_sum_Ico s h fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hks]
    refine (sqrt_integral_norm_add_le hk hs).trans ?_
    gcongr; exact ih fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma sqrt_integral_norm_le_of_pointwise
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ ω, ‖f ω‖ ≤ C * ‖g ω‖) :
    √(∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ C * √(∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hint : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hf.norm.integrable_sq (hg.norm.integrable_sq.const_mul _) fun ω ↦ ?_
    have hω := hle ω; nlinarith [norm_nonneg (f ω), norm_nonneg (g ω)]
  calc √(∫ ω, ‖f ω‖ ^ 2 ∂μ)
      ≤ √(C ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ) := Real.sqrt_le_sqrt hint
    _ = C * √(∫ ω, ‖g ω‖ ^ 2 ∂μ) := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

private lemma exists_shift_lyapunov_step
    {f : E → ℝ} {gradF : E → E} {L fMax : ℝ} (hL : 0 ≤ L)
    (hf_grad : ∀ x, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hf_le : ∀ x, f x ≤ fMax)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E} (hθ_adp : StronglyAdapted ℱ θ) (hθ0_L2 : MemLp (θ 0) 2 μ)
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradF (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ) :
    ∃ T₀ : ℕ, ∀ t : ℕ,
      let s := t + T₀
      let V : Ω → ℝ := fun ω ↦ fMax - f (θ s ω)
      let D : Ω → ℝ := fun ω ↦ (1 / 2) * (η s * ξ s ω) * ‖gradF (θ s ω)‖ ^ 2
      StronglyMeasurable[ℱ s] V ∧ StronglyMeasurable[ℱ s] D ∧
      Integrable V μ ∧ Integrable D μ ∧
      (∀ ω, 0 ≤ V ω) ∧ (∀ ω, 0 ≤ D ω) ∧
      μ[fun ω ↦ fMax - f (θ (t + 1 + T₀) ω) | ℱ s] ≤ᵐ[μ]
        fun ω ↦ V ω - D ω +
          L * b ^ 2 * (η s) ^ 2 * μ[fun ω' ↦ ‖M s ω'‖ ^ 2 | ℱ s] ω := by
  have hθ_L2 := memLp_iter_of_lipschitz hL hgrad_lip ha hξ_adp hξ_bdd hrec hθ0_L2 hM_L2
  have hgrad_cont := continuous_of_lip hL hgrad_lip
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦
    ((hasGradientAt_iff_hasFDerivAt).mp (hf_grad x)).continuousAt
  have hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradF (θ t ω)) 2 μ :=
    fun t ↦ memLp_grad_of_lip hL hgrad_lip (hθ_L2 t)
  have hV_int_all : ∀ k, Integrable (fun ω ↦ fMax - f (θ k ω)) μ := fun k ↦ by
    have hdom : Integrable (fun ω ↦ (fMax - f 0) + ‖gradF 0‖ * ‖θ k ω‖ +
        (L / 2) * ‖θ k ω‖ ^ 2) μ :=
      ((integrable_const _).add (((hθ_L2 k).integrable one_le_two).norm.const_mul _)).add
        ((hθ_L2 k).norm.integrable_sq.const_mul _)
    refine hdom.mono' ((continuous_const.sub hf_cont).comp_aestronglyMeasurable
      (hθ_L2 k).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have hlow := ascent_le_of_lipschitz_gradient hf_grad hgrad_lip 0 (θ k ω)
    rw [zero_add] at hlow
    have hcs := abs_real_inner_le_norm (gradF 0) (θ k ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hf_le _))]
    linarith [(abs_le.mp hcs).1]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <|
    (by simpa using hη.tendsto_zero.const_mul (L * b) :
      Tendsto (fun t ↦ L * b * η t) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨T₀, fun t ↦ ?_⟩
  let s := t + T₀
  let V : Ω → ℝ := fun ω ↦ fMax - f (θ s ω)
  let D : Ω → ℝ := fun ω ↦ (1 / 2) * (η s * ξ s ω) * ‖gradF (θ s ω)‖ ^ 2
  let X : Ω → E := fun ω ↦ (η s * ξ s ω) • gradF (θ s ω)
  have hV_adp : StronglyMeasurable[ℱ s] V :=
    (continuous_const.sub hf_cont).comp_stronglyMeasurable (hθ_adp s)
  have hD_adp : StronglyMeasurable[ℱ s] D :=
    ((stronglyMeasurable_const.mul (hξ_adp s)).const_mul (1 / 2)).mul
      ((hgrad_cont.comp_stronglyMeasurable (hθ_adp s)).norm.pow 2)
  have hX_adp : StronglyMeasurable[ℱ s] X :=
    (stronglyMeasurable_const.mul (hξ_adp s)).smul (hgrad_cont.comp_stronglyMeasurable (hθ_adp s))
  have hD_int : Integrable D μ := by
    refine ((hgrad_L2 s).norm.integrable_sq.const_mul ((1 / 2) * (η s * b))).mono'
      (hD_adp.mono (ℱ.le s)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ D ω := mul_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hη_pos _).le (lt_of_lt_of_le ha (hξ_bdd s ω).1).le))
      (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hξ_bdd s ω).2 (hη_pos _).le) (by norm_num)) (sq_nonneg _)
  have hX_L2 : MemLp X 2 μ :=
    memLp_step_smul (η s) ha ((hξ_adp s).mono (ℱ.le s)) (hξ_bdd s) (hgrad_L2 s)
  have hpt : (fun ω ↦ fMax - f (θ (t + 1 + T₀) ω)) ≤ᵐ[μ]
      fun ω ↦ V ω - D ω - ⟪X ω, M s ω⟫ + L * b ^ 2 * (η s) ^ 2 * ‖M s ω‖ ^ 2 :=
    ae_of_all _ fun ω ↦ by
      have hnext : θ (t + 1 + T₀) ω = θ s ω + (η s * ξ s ω) • (gradF (θ s ω) + M s ω) := by
        rw [show t + 1 + T₀ = s + 1 from by omega]; exact hrec s ω
      dsimp only [V, D, X]; rw [hnext]
      exact step_lyapunov_bound hL (hη_pos s) (lt_of_lt_of_le ha (hξ_bdd s ω).1)
        (hξ_bdd s ω).2 (hT₀ s (Nat.le_add_left T₀ t)) hf_grad hgrad_lip (θ s ω) (M s ω)
  have hcross_int := hM.integrable_inner_left hX_L2 (hM_L2 s)
  have hM_sq_int : Integrable (fun ω ↦ L * b ^ 2 * (η s) ^ 2 * ‖M s ω‖ ^ 2) μ :=
    (hM_L2 s).norm.integrable_sq.const_mul _
  have hce : μ[fun ω ↦ fMax - f (θ (t + 1 + T₀) ω) | ℱ s] ≤ᵐ[μ]
      fun ω ↦ V ω - D ω + L * b ^ 2 * (η s) ^ 2 * μ[fun ω' ↦ ‖M s ω'‖ ^ 2 | ℱ s] ω := by
    have hce_mono := condExp_mono (m := ℱ s) (hV_int_all (t + 1 + T₀))
      (((hV_int_all s).sub hD_int).sub hcross_int |>.add hM_sq_int) hpt
    have hce_add := condExp_add ((hV_int_all s).sub hD_int |>.sub hcross_int) hM_sq_int (ℱ s)
    have hce_sub1 := condExp_sub ((hV_int_all s).sub hD_int) hcross_int (ℱ s)
    have hce_sub2 := condExp_sub (hV_int_all s) hD_int (ℱ s)
    have hce_V := condExp_of_stronglyMeasurable (ℱ.le s) hV_adp (hV_int_all s)
    have hce_D := condExp_of_stronglyMeasurable (ℱ.le s) hD_adp hD_int
    have hcross_ce := hM.condExp_inner_left_ae_eq_zero hX_adp hX_L2 (hM_L2 s)
    have hce_M := condExp_smul (μ := μ) (L * b ^ 2 * (η s) ^ 2) (fun ω' ↦ ‖M s ω'‖ ^ 2) (ℱ s)
    filter_upwards [hce_mono, hce_add, hce_sub1, hce_sub2, hcross_ce, hce_M]
      with ω h1 h2 h3 h4 h5 h6
    have h2' : μ[((fun ω ↦ fMax - f (θ s ω)) - D - fun ω ↦ ⟪X ω, M s ω⟫) +
        fun ω ↦ L * b ^ 2 * (η s) ^ 2 * ‖M s ω‖ ^ 2 | ℱ s] ω =
        (V ω - D ω - 0) + L * b ^ 2 * (η s) ^ 2 * μ[fun ω' ↦ ‖M s ω'‖ ^ 2 | ℱ s] ω := by
      have h6' : μ[fun ω ↦ L * b ^ 2 * (η s) ^ 2 * ‖M s ω‖ ^ 2 | ℱ s] ω =
          L * b ^ 2 * (η s) ^ 2 * μ[fun ω' ↦ ‖M s ω'‖ ^ 2 | ℱ s] ω := by
        rw [show (fun ω ↦ L * b ^ 2 * (η s) ^ 2 * ‖M s ω‖ ^ 2) =
            (L * b ^ 2 * (η s) ^ 2) • fun ω' ↦ ‖M s ω'‖ ^ 2 from rfl]
        simpa only [Pi.smul_apply, smul_eq_mul] using h6
      rw [h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.sub_apply,
        show μ[fun ω ↦ fMax - f (θ s ω) | ℱ s] ω = V ω from congrFun hce_V ω,
        show μ[D | ℱ s] ω = D ω from congrFun hce_D ω,
        show μ[fun ω ↦ ⟪X ω, M s ω⟫ | ℱ s] ω = 0 from by simpa using h5, h6']
    linarith [h1.trans_eq h2']
  exact ⟨hV_adp, hD_adp, hV_int_all s, hD_int, fun ω ↦ sub_nonneg.mpr (hf_le _),
    fun ω ↦ mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (hη_pos _).le (lt_of_lt_of_le ha (hξ_bdd s ω).1).le)) (sq_nonneg _), hce⟩

/-- **Repaired Proposition `thm:weak_conv` (Appendix E, Part 1: almost-sure stationarity)**:
under an `L`-smooth objective `f` bounded above by `fMax`, adapted iterates with `MemLp (θ 0) 2 μ`,
deterministic Robbins–Monro `η > 0`, adapted perturbations `ξ t ω ∈ [a, b]` (`0 < a`), and an
`L²` martingale-difference noise `M` with `∫ ‖M t‖² ≤ σ²`, the Generalized SGD iterates satisfy:
1. `∑ t, η t * ξ t ω * ‖gradF (θ t ω)‖ ^ 2 < ∞` a.s.,
2. `f (θ t ω)` converges a.s. to a finite limit `≤ fMax`, and
3. `‖gradF (θ t ω)‖ → 0` almost surely. -/
theorem generalizedSGD_ae_summable_and_tendsto_grad_zero
    {f : E → ℝ} {gradF : E → E} {L fMax : ℝ} (hL : 0 ≤ L)
    (hf_grad : ∀ x, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hf_le : ∀ x, f x ≤ fMax)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E} (hθ_adp : StronglyAdapted ℱ θ) (hθ0_L2 : MemLp (θ 0) 2 μ)
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradF (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {σ : ℝ} (hM_var : ∀ t, ∫ ω, ‖M t ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    (∀ᵐ ω ∂μ, Summable (fun t ↦ η t * ξ t ω * ‖gradF (θ t ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun t ↦ f (θ t ω)) atTop (𝓝 (fMax - v))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖gradF (θ t ω)‖) atTop (𝓝 0)) := by
  obtain ⟨T₀, hstep⟩ := exists_shift_lyapunov_step hL hf_grad hgrad_lip hf_le hη hη_pos ha
    hξ_adp hξ_bdd hθ_adp hθ0_L2 hrec hM hM_L2
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun t ↦ ℱ (t + T₀)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_right hij T₀)
      le' := fun t ↦ ℱ.le (t + T₀) }
  let V : ℕ → Ω → ℝ := fun t ω ↦ fMax - f (θ (t + T₀) ω)
  let D : ℕ → Ω → ℝ := fun t ω ↦
    (1 / 2) * (η (t + T₀) * ξ (t + T₀) ω) * ‖gradF (θ (t + T₀) ω)‖ ^ 2
  let ζ : ℕ → Ω → ℝ := fun t ω ↦
    L * b ^ 2 * (η (t + T₀)) ^ 2 * μ[fun ω' ↦ ‖M (t + T₀) ω'‖ ^ 2 | ℱ (t + T₀)] ω
  have hζ_nn : ∀ t, 0 ≤ᵐ[μ] ζ t := fun t ↦
    (condExp_nonneg (m := ℱ (t + T₀)) (ae_of_all μ fun ω' ↦ sq_nonneg ‖M (t + T₀) ω'‖)).mono
      fun _ hω ↦ mul_nonneg (by positivity) hω
  have hASM : IsAlmostSupermartingale V 0 D ζ 𝒢 μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun t ↦ (hstep t).1, fun _ ↦ stronglyMeasurable_const, fun t ↦ (hstep t).2.1,
      fun _ ↦ stronglyMeasurable_condExp.const_mul _, fun t ↦ (hstep t).2.2.1,
      fun t ↦ ae_of_all _ (hstep t).2.2.2.2.1, fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
      fun t ↦ ae_of_all _ (hstep t).2.2.2.2.2.1, hζ_nn, fun t ↦ ?_⟩
    filter_upwards [(hstep t).2.2.2.2.2.2] with ω hω
    change μ[V (t + 1) | ℱ (t + T₀)] ω ≤ (1 + 0) * V t ω - D t ω + ζ t ω
    dsimp only [V, D, ζ]; linarith
  have hζ_sum : Summable (fun t ↦ ∫ ω, ζ t ω ∂μ) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg_of_ae (hζ_nn t)) (fun t ↦ ?_)
      (((summable_nat_add_iff T₀).mpr hη.summable_sq).mul_left (L * b ^ 2 * σ ^ 2))
    dsimp only [ζ]; rw [integral_const_mul, integral_condExp (ℱ.le (t + T₀))]
    exact (mul_le_mul_of_nonneg_left (hM_var (t + T₀)) (by positivity)).trans_eq (by ring)
  have hRS := hASM.ae_summable_and_exists_tendsto_of_summable_integral
    (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ integrable_condExp.const_mul _) (by simp) hζ_sum
  have hsum_all : ∀ᵐ ω ∂μ, Summable (fun t ↦ η t * ξ t ω * ‖gradF (θ t ω)‖ ^ 2) :=
    hRS.2.2.1.mono fun ω hω ↦ (summable_nat_add_iff T₀).mp
      ((hω.mul_left (2 : ℝ)).congr fun t ↦ by dsimp only [D]; ring)
  have hlim_f : ∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun t ↦ f (θ t ω)) atTop (𝓝 (fMax - v)) := by
    filter_upwards [hRS.2.2.2] with ω ⟨v, hv, htend⟩
    have htend' : Tendsto (fun n ↦ fMax - f (θ n ω)) atTop (𝓝 v) :=
      (tendsto_add_atTop_iff_nat T₀).mp htend
    exact ⟨v, hv, (tendsto_const_nhds.sub htend').congr fun _ ↦ by ring⟩
  let d' : ℕ → Ω → E := fun t ω ↦ ξ t ω • M t ω
  obtain ⟨hd', hd'_L2, hd'_var⟩ := smul_adapted_martingale_bdd ha hξ_adp hξ_bdd hM hM_L2 hM_var
  have hgrad_zero : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖gradF (θ t ω)‖) atTop (𝓝 0) := by
    filter_upwards [hsum_all,
      ae_isKushnerClarkNoise_of_bdd_second_moment hd' hd'_L2 hη ⟨b ^ 2 * σ ^ 2, hd'_var⟩]
      with ω hsumω hkcω
    exact tendsto_zero_grad_of_summable_step_sq_and_kc hL hgrad_lip
      (fun t ↦ mul_pos (hη_pos t) (lt_of_lt_of_le ha (hξ_bdd t ω).1))
      (isRobbinsMonroStepSize_mul_of_mem_Icc hη ha (fun t ↦ hξ_bdd t ω)).not_summable
      (fun t ↦ hrec t ω) hsumω
      (isKushnerClarkNoise_mul_of_mem_Icc (fun t ↦ (hη_pos t).le) ha (fun t ↦ hξ_bdd t ω) hkcω)
  exact ⟨hsum_all, hlim_f, hgrad_zero⟩

private lemma summable_step_mul_integral_sq_grad
    {f : E → ℝ} {gradF : E → E} {L fMax : ℝ} (hL : 0 ≤ L)
    (hf_grad : ∀ x, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hf_le : ∀ x, f x ≤ fMax)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E} (hθ_adp : StronglyAdapted ℱ θ) (hθ0_L2 : MemLp (θ 0) 2 μ)
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradF (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {σ : ℝ} (hM_var : ∀ t, ∫ ω, ‖M t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradF (θ t ω)) 2 μ) :
    Summable (fun t ↦ η t * ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂μ) := by
  obtain ⟨T₀, hstep⟩ := exists_shift_lyapunov_step hL hf_grad hgrad_lip hf_le hη hη_pos ha
    hξ_adp hξ_bdd hθ_adp hθ0_L2 hrec hM hM_L2
  let v : ℕ → ℝ := fun t ↦ ∫ ω, (fMax - f (θ (t + T₀) ω)) ∂μ
  let dInt : ℕ → ℝ := fun t ↦
    ∫ ω, (1 / 2) * (η (t + T₀) * ξ (t + T₀) ω) * ‖gradF (θ (t + T₀) ω)‖ ^ 2 ∂μ
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ integral_nonneg (hstep t).2.2.2.2.1
  have hd_nn : ∀ t, 0 ≤ dInt t := fun t ↦ integral_nonneg (hstep t).2.2.2.2.2.1
  have hstep_int : ∀ t, dInt t ≤ (v t - v (t + 1)) + L * b ^ 2 * σ ^ 2 * η (t + T₀) ^ 2 := by
    intro t
    obtain ⟨_, _, hV_int, hD_int, _, _, hce⟩ := hstep t
    have hVD_int : Integrable (fun ω ↦ (fMax - f (θ (t + T₀) ω)) -
        (1 / 2) * (η (t + T₀) * ξ (t + T₀) ω) * ‖gradF (θ (t + T₀) ω)‖ ^ 2) μ :=
      hV_int.sub hD_int
    have hZ_int : Integrable (fun ω ↦
        L * b ^ 2 * (η (t + T₀)) ^ 2 * μ[fun ω' ↦ ‖M (t + T₀) ω'‖ ^ 2 | ℱ (t + T₀)] ω) μ :=
      integrable_condExp.const_mul _
    have hint := integral_mono_ae integrable_condExp (hVD_int.add hZ_int) hce
    dsimp only [Pi.add_apply] at hint
    rw [integral_condExp (ℱ.le _), integral_add hVD_int hZ_int,
      integral_sub hV_int hD_int, integral_const_mul, integral_condExp (ℱ.le _)] at hint
    have hM_le : L * b ^ 2 * η (t + T₀) ^ 2 * ∫ ω, ‖M (t + T₀) ω‖ ^ 2 ∂μ ≤
        L * b ^ 2 * σ ^ 2 * η (t + T₀) ^ 2 :=
      (mul_le_mul_of_nonneg_left (hM_var (t + T₀)) (by positivity)).trans_eq (by ring)
    change v (t + 1) ≤ v t - dInt t + L * b ^ 2 * η (t + T₀) ^ 2 * ∫ ω, ‖M (t + T₀) ω‖ ^ 2 ∂μ
      at hint
    linarith
  have hz_sum : Summable (fun t ↦ L * b ^ 2 * σ ^ 2 * η (t + T₀) ^ 2) :=
    ((summable_nat_add_iff T₀).mpr hη.summable_sq).mul_left (L * b ^ 2 * σ ^ 2)
  have hd_sum : Summable dInt := by
    refine summable_of_sum_range_le hd_nn (c := v 0 + ∑' t, L * b ^ 2 * σ ^ 2 * η (t + T₀) ^ 2)
      fun N ↦ ?_
    have htele : ∑ t ∈ Finset.range N, (v t - v (t + 1)) = v 0 - v N := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) ↦ hstep_int t
    have hz_part : ∑ t ∈ Finset.range N, L * b ^ 2 * σ ^ 2 * η (t + T₀) ^ 2 ≤
        ∑' t, L * b ^ 2 * σ ^ 2 * η (t + T₀) ^ 2 :=
      hz_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    rw [Finset.sum_add_distrib, htele] at hsum_le
    linarith [hv_nn N]
  rw [← summable_nat_add_iff T₀]
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (hη_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun t ↦ ?_) (hd_sum.mul_left (2 / a))
  have hint_le : (1 / 2) * a * (η (t + T₀) * ∫ ω, ‖gradF (θ (t + T₀) ω)‖ ^ 2 ∂μ) ≤ dInt t := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (((hgrad_L2 (t + T₀)).norm.integrable_sq.const_mul _).const_mul _)
      (hstep t).2.2.2.1 fun ω ↦ ?_
    have h1 : a ≤ ξ (t + T₀) ω := (hξ_bdd (t + T₀) ω).1
    have h2 : 0 ≤ η (t + T₀) := (hη_pos _).le
    have h3 : 0 ≤ ‖gradF (θ (t + T₀) ω)‖ ^ 2 := sq_nonneg _
    calc (1 / 2) * a * (η (t + T₀) * ‖gradF (θ (t + T₀) ω)‖ ^ 2)
        = (1 / 2) * (η (t + T₀) * a) * ‖gradF (θ (t + T₀) ω)‖ ^ 2 := by ring
      _ ≤ (1 / 2) * (η (t + T₀) * ξ (t + T₀) ω) * ‖gradF (θ (t + T₀) ω)‖ ^ 2 := by gcongr
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq' (by field_simp [ha.ne'])

private lemma tendsto_zero_of_summable_step_sq_and_modulus
    {G η : ℕ → ℝ} (hG_nn : ∀ t, 0 ≤ G t)
    (hη_pos : ∀ t, 0 < η t) (hη_div : ¬ Summable η) (hη_sq : Summable (fun t ↦ η t ^ 2))
    (hsum : Summable (fun t ↦ η t * G t ^ 2))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hmod : ∀ ⦃n m : ℕ⦄, n ≤ m →
      |G m - G n| ≤ C₁ * (∑ k ∈ Finset.Ico n m, η k * G k) +
        C₂ * √(∑ k ∈ Finset.Ico n m, η k ^ 2)) :
    Tendsto G atTop (𝓝 0) := by
  by_contra hnt
  obtain ⟨ε, hε, hup⟩ := exists_upcrossing_of_not_tendsto_zero hG_nn hη_pos hη_div hsum hnt
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq
    (ε ^ 2 / (2 * (C₁ + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hη_sq.hasSum.tendsto_sum_nat.cauchySeq
    ((ε / (2 * (C₂ + 1))) ^ 2) (by positivity)
  obtain ⟨n, m, hn_ge, hnm, hn_big, hm_lt, _, hlin_le⟩ := hup (max N₁ N₂)
  have hsum1_lt : ∑ k ∈ Finset.Ico n m, η k * G k ^ 2 < ε ^ 2 / (2 * (C₁ + 1)) := by
    have hd := hN₁ m (le_trans (le_trans (le_max_left N₁ N₂) hn_ge) hnm)
      n (le_trans (le_max_left N₁ N₂) hn_ge)
    rwa [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hnm,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη_pos k).le (sq_nonneg _))] at hd
  have hsum2_lt : ∑ k ∈ Finset.Ico n m, η k ^ 2 < (ε / (2 * (C₂ + 1))) ^ 2 := by
    have hd := hN₂ m (le_trans (le_trans (le_max_right N₁ N₂) hn_ge) hnm)
      n (le_trans (le_max_right N₁ N₂) hn_ge)
    rwa [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hnm,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hd
  have hC1' : C₁ + 1 ≠ 0 := by linarith
  have hC2' : C₂ + 1 ≠ 0 := by linarith
  have hterm1 : C₁ * ∑ k ∈ Finset.Ico n m, η k * G k < ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (hlin_le.trans (mul_le_mul_of_nonneg_left hsum1_lt.le (inv_nonneg.mpr hε.le))) hC₁
    have h2 : C₁ * (ε⁻¹ * (ε ^ 2 / (2 * (C₁ + 1)))) <
        (C₁ + 1) * (ε⁻¹ * (ε ^ 2 / (2 * (C₁ + 1)))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h3 : (C₁ + 1) * (ε⁻¹ * (ε ^ 2 / (2 * (C₁ + 1)))) = ε / 2 := by field_simp [hε.ne', hC1']
    linarith
  have hterm2 : C₂ * √(∑ k ∈ Finset.Ico n m, η k ^ 2) < ε / 2 := by
    have hsqrt : √(∑ k ∈ Finset.Ico n m, η k ^ 2) < ε / (2 * (C₂ + 1)) :=
      (Real.sqrt_lt' (by positivity)).mpr hsum2_lt
    have h1 := mul_le_mul_of_nonneg_left hsqrt.le hC₂
    have h2 : C₂ * (ε / (2 * (C₂ + 1))) < (C₂ + 1) * (ε / (2 * (C₂ + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h3 : (C₂ + 1) * (ε / (2 * (C₂ + 1))) = ε / 2 := by field_simp [hC2']
    linarith
  have habs : G n - G m ≤ |G m - G n| := by rw [abs_sub_comm]; exact le_abs_self _
  have hdiff := hmod hnm
  linarith

/-- **Repaired Proposition `thm:weak_conv` (Appendix E, Part 2: `L²` gradient convergence)**:
under the exact hypotheses of `generalizedSGD_ae_summable_and_tendsto_grad_zero` (without any
uniform boundedness assumption on `gradF`), the mean squared gradient norm converges to zero:
`∫ ‖gradF (θ t ω)‖² ∂μ → 0`. -/
theorem generalizedSGD_tendsto_integral_sq_grad_zero
    {f : E → ℝ} {gradF : E → E} {L fMax : ℝ} (hL : 0 ≤ L)
    (hf_grad : ∀ x, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hf_le : ∀ x, f x ≤ fMax)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E} (hθ_adp : StronglyAdapted ℱ θ) (hθ0_L2 : MemLp (θ 0) 2 μ)
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradF (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {σ : ℝ} (hM_var : ∀ t, ∫ ω, ‖M t ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    Tendsto (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hθ_L2 := memLp_iter_of_lipschitz hL hgrad_lip ha hξ_adp hξ_bdd hrec hθ0_L2 hM_L2
  have hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradF (θ t ω)) 2 μ :=
    fun t ↦ memLp_grad_of_lip hL hgrad_lip (hθ_L2 t)
  have hsum_int := summable_step_mul_integral_sq_grad hL hf_grad hgrad_lip hf_le hη hη_pos ha
    hξ_adp hξ_bdd hθ_adp hθ0_L2 hrec hM hM_L2 hM_var hgrad_L2
  let G : ℕ → ℝ := fun t ↦ √(∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂μ)
  have hb_nn : 0 ≤ b := by
    by_contra! hb
    have : IsEmpty Ω := ⟨fun ω ↦ by linarith [(hξ_bdd 0 ω).1, (hξ_bdd 0 ω).2]⟩
    exact absurd (measure_univ (μ := μ))
      (by rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty]; exact zero_ne_one)
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    refine tendsto_zero_of_summable_step_sq_and_modulus (fun _ ↦ Real.sqrt_nonneg _)
      hη_pos hη.not_summable hη.summable_sq
      (hsum_int.congr fun t ↦ by rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)])
      (mul_nonneg hL hb_nn) (mul_nonneg (mul_nonneg hL hb_nn) (abs_nonneg σ)) fun n m hnm ↦ ?_
    let U : ℕ → Ω → E := fun k ω ↦ (η k * ξ k ω) • gradF (θ k ω)
    let V : ℕ → Ω → E := fun k ω ↦ (η k * ξ k ω) • M k ω
    have hU_L2 : ∀ k, MemLp (U k) 2 μ := fun k ↦
      memLp_step_smul (η k) ha ((hξ_adp k).mono (ℱ.le k)) (hξ_bdd k) (hgrad_L2 k)
    have hV_L2 : ∀ k, MemLp (V k) 2 μ := fun k ↦
      memLp_step_smul (η k) ha ((hξ_adp k).mono (ℱ.le k)) (hξ_bdd k) (hM_L2 k)
    have htele : ∀ ω, θ m ω - θ n ω =
        (∑ k ∈ Finset.Ico n m, U k ω) + ∑ k ∈ Finset.Ico n m, V k ω := fun ω ↦ by
      have hstep : ∑ k ∈ Finset.Ico n m, (θ (k + 1) ω - θ k ω) = θ m ω - θ n ω := by
        induction m, hnm using Nat.le_induction with
        | base => simp
        | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; abel
      rw [← hstep, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hrec k ω, add_sub_cancel_left, smul_add]
    have hθ_split : √(∫ ω, ‖θ m ω - θ n ω‖ ^ 2 ∂μ) ≤
        (∑ k ∈ Finset.Ico n m, √(∫ ω, ‖U k ω‖ ^ 2 ∂μ)) +
          √(∫ ω, ‖∑ k ∈ Finset.Ico n m, V k ω‖ ^ 2 ∂μ) := by
      simp_rw [htele]
      refine (sqrt_integral_norm_add_le
        (memLp_sum_Ico (Finset.Ico n m) U fun k _ ↦ hU_L2 k)
        (memLp_sum_Ico (Finset.Ico n m) V fun k _ ↦ hV_L2 k)).trans ?_
      gcongr; exact sqrt_integral_norm_sum_le (Finset.Ico n m) U fun k _ ↦ hU_L2 k
    have hU_le : ∑ k ∈ Finset.Ico n m, √(∫ ω, ‖U k ω‖ ^ 2 ∂μ) ≤
        b * ∑ k ∈ Finset.Ico n m, η k * G k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (sqrt_integral_norm_le_of_pointwise (hU_L2 k) (hgrad_L2 k)
        (mul_nonneg (hη_pos k).le hb_nn) fun ω ↦ ?_).trans_eq (by ring)
      dsimp only [U]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (hη_pos k) (lt_of_lt_of_le ha (hξ_bdd k ω).1))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hξ_bdd k ω).2 (hη_pos k).le) (norm_nonneg _)
    have hV_le : √(∫ ω, ‖∑ k ∈ Finset.Ico n m, V k ω‖ ^ 2 ∂μ) ≤
        b * |σ| * √(∑ k ∈ Finset.Ico n m, η k ^ 2) := by
      let d' : ℕ → Ω → E := fun k ω ↦ ξ k ω • M k ω
      obtain ⟨hd', hd'_L2, hd'_var⟩ :=
        smul_adapted_martingale_bdd ha hξ_adp hξ_bdd hM hM_L2 hM_var
      let w : ℕ → Ω → ℝ := fun k _ ↦ η k
      have hpyth := hd'.integral_norm_weightedNoiseSum_sub_sq_eq
        (fun _ ↦ stronglyMeasurable_const) (fun k ↦ (hd'_L2 k).const_smul (η k)) hnm
      have hsum_eq : ∀ ω, ∑ k ∈ Finset.Ico n m, V k ω =
          weightedNoiseSum w d' m ω - weightedNoiseSum w d' n ω := fun ω ↦ by
        rw [weightedNoiseSum_sub_of_le w d' hnm ω]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [V, w, d']; rw [mul_smul]
      have hint_le : ∫ ω, ‖∑ k ∈ Finset.Ico n m, V k ω‖ ^ 2 ∂μ ≤
          (b * |σ|) ^ 2 * ∑ k ∈ Finset.Ico n m, η k ^ 2 := by
        simp_rw [hsum_eq]; rw [hpyth, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [integral_const_mul]
        calc η k ^ 2 * ∫ ω, ‖d' k ω‖ ^ 2 ∂μ
            ≤ η k ^ 2 * (b ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left (hd'_var k) (sq_nonneg _)
          _ = (b * |σ|) ^ 2 * η k ^ 2 := by rw [mul_pow, sq_abs]; ring
      exact (Real.sqrt_le_sqrt hint_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hb_nn (abs_nonneg σ))])
    calc |G m - G n|
        ≤ √(∫ ω, ‖gradF (θ m ω) - gradF (θ n ω)‖ ^ 2 ∂μ) :=
          sqrt_integral_norm_sub_le (hgrad_L2 m) (hgrad_L2 n)
      _ ≤ L * √(∫ ω, ‖θ m ω - θ n ω‖ ^ 2 ∂μ) :=
          sqrt_integral_norm_le_of_pointwise ((hgrad_L2 m).sub (hgrad_L2 n))
            ((hθ_L2 m).sub (hθ_L2 n)) hL fun ω ↦ hgrad_lip (θ m ω) (θ n ω)
      _ ≤ L * (b * ∑ k ∈ Finset.Ico n m, η k * G k +
            b * |σ| * √(∑ k ∈ Finset.Ico n m, η k ^ 2)) :=
          mul_le_mul_of_nonneg_left (hθ_split.trans (add_le_add hU_le hV_le)) hL
      _ = L * b * (∑ k ∈ Finset.Ico n m, η k * G k) +
            L * b * |σ| * √(∑ k ∈ Finset.Ico n m, η k ^ 2) := by ring
  have hsq : Tendsto (fun t ↦ G t ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hG_tend.pow 2
  rw [zero_pow two_ne_zero] at hsq
  exact hsq.congr fun t ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

end WeakConvMain

end RepairedWeakConv

/-! ### Repaired Proposition 2.5 (`thm:conv`) -/

section Proposition25

variable {α β Ω E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma nonneg_Ici_antitone_zero {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_deriv : ∀ s ≥ 0, HasDerivWithinAt φ (φ' s) (Set.Ici s) s)
    (hφ'_nonpos : ∀ s ≥ 0, φ' s ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ φ 0 := by
  by_contra! hlt
  let ε : ℝ := (φ t - φ 0) / (t + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  let ψ : ℝ → ℝ := fun s ↦ φ s - φ 0 - ε * s
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
    ((hφ_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)
  let A : Set ℝ := {s ∈ Set.Icc 0 t | ψ s ≤ 0}
  have hA_closed : IsClosed A :=
    hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht⟩, by simp [ψ]⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  let s₀ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
    have hψt : ψ t ≤ 0 := heq ▸ hs₀_mem.2
    have hεt : ε * t < φ t - φ 0 := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    dsimp only [ψ] at hψt; linarith
  have hslope_nn : ∀ s ∈ Set.Ioo s₀ t, 0 ≤ (s - s₀)⁻¹ • (ψ s - ψ s₀) := fun s hs ↦ by
    have hs_not : s ∉ A := fun hsA ↦ not_le_of_gt hs.1 (le_csSup hA_bdd hsA)
    have hψs : 0 < ψ s := lt_of_not_ge fun hle ↦
      hs_not ⟨⟨le_trans hs₀_mem.1.1 hs.1.le, hs.2.le⟩, hle⟩
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hs.1).le) (by linarith [hs₀_mem.2])
  have hψ_deriv : HasDerivWithinAt ψ (φ' s₀ - ε) (Set.Ioi s₀) s₀ := by
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ φ s - φ 0 - ε * s) (φ' s₀ - 0 - ε * 1)
        (Set.Ici s₀) s₀ :=
      ((hφ_deriv s₀ hs₀_mem.1.1).sub (hasDerivWithinAt_const s₀ (Set.Ici s₀) (φ 0))).sub
        ((hasDerivWithinAt_id s₀ (Set.Ici s₀)).const_mul ε)
    rw [sub_zero, mul_one] at h1
    exact h1.mono Set.Ioi_subset_Ici_self
  have hdiff : Set.Ioi s₀ \ {s₀} = Set.Ioi s₀ := Set.sdiff_singleton_eq_self (by simp)
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv
  rw [hdiff] at htend
  have hge : 0 ≤ φ' s₀ - ε :=
    ge_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsGT hs₀_lt) hslope_nn)
  linarith [hφ'_nonpos s₀ hs₀_mem.1.1]

private lemma isStrictLyapunovFunction_of_hasGradientAt
    {U : E → ℝ} {gradU : E → E} (hU_grad : ∀ θ, HasGradientAt U (gradU θ) θ)
    {S : ℝ → E → E} (hS : Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0,
      HasDerivWithinAt (fun u ↦ S u y) (gradU (S s y)) (Set.Ici s) s)
    (K : Set E) (θStar : E) :
    Dynamics.Semigroup.IsStrictLyapunovFunction S K (fun θ' ↦ U θStar - U θ') := by
  rw [Dynamics.Semigroup.isStrictLyapunovFunction_iff]
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun θ ↦
    ((hasGradientAt_iff_hasFDerivAt).mp (hU_grad θ)).continuousAt
  have hφ_deriv : ∀ x : E, ∀ s ≥ (0 : ℝ),
      HasDerivWithinAt (fun u ↦ U θStar - U (S u x)) (-‖gradU (S s x)‖ ^ 2) (Set.Ici s) s := by
    intro x s hs
    have hc := ((hasGradientAt_iff_hasFDerivAt).mp (hU_grad (S s x))).comp_hasDerivWithinAt s
      (hS_deriv x s hs)
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hc
    exact hc.const_sub (U θStar)
  refine ⟨(continuous_const.sub hU_cont).continuousOn, fun x _ t ht ↦ ?_, fun x _ hconst ↦ ?_⟩
  · have hle := nonneg_Ici_antitone_zero
      ((continuous_const.sub hU_cont).comp_continuousOn (hS_cont x))
      (hφ_deriv x) (fun s _ ↦ neg_nonpos.mpr (sq_nonneg _)) ht
    simpa [hS.map_zero x] using hle
  · rw [Dynamics.Semigroup.isStationaryPoint_iff]
    intro t ht
    have hgrad_zero : ∀ s ≥ (0 : ℝ), gradU (S s x) = 0 := fun s hs ↦ by
      have h0 : HasDerivWithinAt (fun u ↦ U θStar - U (S u x)) 0 (Set.Ici s) s :=
        (hasDerivWithinAt_const s (Set.Ici s) (U θStar - U x)).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun u hu ↦ hconst (le_trans hs hu)) (hconst hs)
      have heq : -‖gradU (S s x)‖ ^ 2 = 0 := by
        have hclm := (uniqueDiffWithinAt_Ici s).eq (hφ_deriv x s hs) h0
        simpa using DFunLike.congr_fun hclm (1 : ℝ)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp heq))
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s ↦ S s x - x) (f' := fun _ ↦ (0 : E)) (δ := 0) (K := 0) (ε := 0)
      ((hS_cont x).mono Set.Icc_subset_Ici_self |>.sub continuousOn_const)
      (fun s hs ↦ by
        have hd := (hS_deriv x s hs.1).sub (hasDerivWithinAt_const s (Set.Ici s) x)
        rw [sub_zero, hgrad_zero s hs.1] at hd; exact hd)
      (by simp [hS.map_zero x]) (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
    rw [gronwallBound_ε0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hgron
    exact hgron

/-- **Repaired Proposition 2.5 (`thm:conv`), Part 1 (stationarity of `FLO` under SGD)**:
when `mutualInfo ρ ≠ ⊤` and `θ ↦ ubaFromContrast ρ (g θ)` has `L`-Lipschitz gradient `gradUBA`,
stochastic `FLO` updates with spatially uniform normalizer ratio `ξ t ω ∈ [a, b]` (`0 < a`) and
bounded-variance martingale-difference noise `M` satisfy `‖gradUBA (θ t ω)‖ → 0` a.s. and in
`L²`. -/
theorem flo_sgd_ae_tendsto_grad_uba_zero
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hfin : mutualInfo ρ ≠ ⊤)
    (g : E → α → β → ℝ)
    (hg_meas : ∀ θ, Measurable (Function.uncurry (g θ)))
    (hg_int : ∀ θ, Integrable (fun z : α × β ↦ g θ z.1 z.2) ρ)
    (hExp_int : ∀ θ x, Integrable (fun y' ↦ Real.exp (g θ x y')) ρ.snd)
    (hLog_int : ∀ θ, Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g θ x y') ∂ρ.snd)) ρ.fst)
    {gradUBA : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hUBA_grad : ∀ θ, HasGradientAt (fun θ' ↦ ubaFromContrast ρ (g θ')) (gradUBA θ) θ)
    (hgrad_lip : ∀ θ₁ θ₂ : E, ‖gradUBA θ₁ - gradUBA θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E} (hθ_adp : StronglyAdapted ℱ θ) (hθ0_L2 : MemLp (θ 0) 2 μ)
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradUBA (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {σ : ℝ} (hM_var : ∀ t, ∫ ω, ‖M t ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖gradUBA (θ t ω)‖) atTop (𝓝 0)) ∧
    Tendsto (fun t ↦ ∫ ω, ‖gradUBA (θ t ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hf_le : ∀ θ', ubaFromContrast ρ (g θ') ≤ (mutualInfo ρ).toReal := fun θ' ↦
    ubaFromContrast_le_toReal_mutualInfo ρ (g θ') (hg_meas θ') (hg_int θ') (hExp_int θ')
      (hLog_int θ') hfin
  exact ⟨(generalizedSGD_ae_summable_and_tendsto_grad_zero hL hUBA_grad hgrad_lip hf_le
      hη hη_pos ha hξ_adp hξ_bdd hθ_adp hθ0_L2 hrec hM hM_L2 hM_var).2.2,
    generalizedSGD_tendsto_integral_sq_grad_zero hL hUBA_grad hgrad_lip hf_le
      hη hη_pos ha hξ_adp hξ_bdd hθ_adp hθ0_L2 hrec hM hM_L2 hM_var⟩

/-- **Repaired Proposition 2.5 (`thm:conv`), Part 2 (global convergence of `FLO` under SGD)**:
when `θ ↦ ubaFromContrast ρ (g θ)` has `L`-Lipschitz gradient `gradUBA` and the `UBA` gradient
ascent ODE admits a continuous semigroup `S` on a compact convex forward-invariant set `K` with
unique stationary point `θ*` containing all iterates a.s., `θ t ω → θ*` a.s. -/
theorem flo_sgd_ae_tendsto_global_opt
    (ρ : Measure (α × β)) (g : E → α → β → ℝ)
    {gradUBA : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hUBA_grad : ∀ θ, HasGradientAt (fun θ' ↦ ubaFromContrast ρ (g θ')) (gradUBA θ) θ)
    (hgrad_lip : ∀ θ₁ θ₂ : E, ‖gradUBA θ₁ - gradUBA θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {S : ℝ → E → E} (hS : Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0,
      HasDerivWithinAt (fun u ↦ S u y) (gradUBA (S s y)) (Set.Ici s) s)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E}
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (gradUBA (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {A B : ℝ} (hB : 0 ≤ B)
    (hM_var : ∀ t, μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun ω ↦ A + B * ‖θ t ω‖ ^ 2)
    {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hK_inv : IsForwardInvariant S K)
    (hθK : ∀ᵐ ω ∂μ, ∀ t, θ t ω ∈ K)
    {θStar : E}
    (h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint S z} = {θStar}) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ θ t ω) atTop (𝓝 θStar) :=
  generalizedSGD_ae_tendsto_of_lyapunov hL hgrad_lip hS hS_cont hS_deriv hη hη_pos ha hξ_adp
    hξ_bdd hrec hM hM_L2 hB hM_var hK hK_conv hK_inv hθK
    (isStrictLyapunovFunction_of_hasGradientAt hUBA_grad hS hS_cont hS_deriv K θStar) h_unique

end Proposition25

/-! ### Unconditional Non-Degenerate Witnesses -/

section Witnesses

/-- Correlated binary joint probability measure on `Bool × Bool` assigning mass `3/8` to diagonal
pairs and mass `1/8` to off-diagonal pairs. -/
noncomputable def correlatedBoolMeasure : Measure (Bool × Bool) :=
  (2⁻¹ : ℝ≥0∞) • diagonalBoolMeasure + (2⁻¹ : ℝ≥0∞) • (uniformBoolMeasure.prod uniformBoolMeasure)

/-- Definitional unfolding of `correlatedBoolMeasure`. -/
theorem correlatedBoolMeasure_def : correlatedBoolMeasure =
    (2⁻¹ : ℝ≥0∞) • diagonalBoolMeasure +
      (2⁻¹ : ℝ≥0∞) • (uniformBoolMeasure.prod uniformBoolMeasure) := (rfl)

/-- Singleton mass of `correlatedBoolMeasure` (`3/8` diagonal, `1/8` off-diagonal). -/
@[simp]
theorem correlatedBoolMeasure_singleton (p : Bool × Bool) :
    correlatedBoolMeasure {p} =
      if p.1 = p.2 then ((3 / 8 : ℝ≥0) : ℝ≥0∞) else ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  have hprod : (uniformBoolMeasure.prod uniformBoolMeasure) {p} =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton]; simp
  have hdiag : diagonalBoolMeasure {p} = if p.1 = p.2 then ((2⁻¹ : ℝ≥0) : ℝ≥0∞) else 0 := by
    rw [diagonalBoolMeasure_singleton]; split_ifs <;> simp
  have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
  simp only [correlatedBoolMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hdiag, hprod, h2]
  split_ifs
  · rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]; congr 1; norm_num
  · rw [mul_zero, zero_add, ← ENNReal.coe_mul, ← ENNReal.coe_mul]; congr 1; norm_num

/-- `correlatedBoolMeasure` is a probability measure. -/
theorem isProbabilityMeasure_correlatedBoolMeasure :
    IsProbabilityMeasure correlatedBoolMeasure :=
  ⟨by simp only [correlatedBoolMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩

/-- First marginal of `correlatedBoolMeasure` is `uniformBoolMeasure`. -/
@[simp]
theorem fst_correlatedBoolMeasure : correlatedBoolMeasure.fst = uniformBoolMeasure := by
  rw [Measure.fst, correlatedBoolMeasure_def, Measure.map_add _ _ measurable_fst,
    Measure.map_smul, Measure.map_smul, ← Measure.fst, ← Measure.fst, fst_diagonalBoolMeasure,
    Measure.fst_prod, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  all_goals exact measurable_fst.aemeasurable

/-- Second marginal of `correlatedBoolMeasure` is `uniformBoolMeasure`. -/
@[simp]
theorem snd_correlatedBoolMeasure : correlatedBoolMeasure.snd = uniformBoolMeasure := by
  rw [Measure.snd, correlatedBoolMeasure_def, Measure.map_add _ _ measurable_snd,
    Measure.map_smul, Measure.map_smul, ← Measure.snd, ← Measure.snd, snd_diagonalBoolMeasure,
    Measure.snd_prod, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  all_goals exact measurable_snd.aemeasurable

/-- Radon–Nikodym density representation of `correlatedBoolMeasure` with respect to
`uniformBoolMeasure.prod uniformBoolMeasure`. -/
theorem correlatedBoolMeasure_eq_withDensity :
    correlatedBoolMeasure =
      (uniformBoolMeasure.prod uniformBoolMeasure).withDensity
        fun z : Bool × Bool ↦ ENNReal.ofReal (if z.1 = z.2 then (3 / 2 : ℝ) else 1 / 2) := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [correlatedBoolMeasure_singleton, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, h2]
  all_goals
    first
    | rw [show ENNReal.ofReal (3 / 2 : ℝ) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) from
          ENNReal.ofReal_eq_coe_nnreal (by norm_num), ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    | rw [show ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) from
          ENNReal.ofReal_eq_coe_nnreal (by norm_num), ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    congr 1; norm_num

/-- `correlatedBoolMeasure` has finite mutual information. -/
theorem mutualInfo_correlatedBoolMeasure_ne_top :
    mutualInfo correlatedBoolMeasure ≠ ⊤ := by
  have := isProbabilityMeasure_correlatedBoolMeasure
  rw [mutualInfo_def, fst_correlatedBoolMeasure, snd_correlatedBoolMeasure,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton fun ⟨x, y⟩ ↦ by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
        uniformBoolMeasure_singleton]
      exact mul_ne_zero (by simp) (by simp)]
  exact ENNReal.ofReal_ne_top

/-- Expectation formula for `uniformBoolMeasure`. -/
theorem integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂uniformBoolMeasure = 2⁻¹ * f false + 2⁻¹ * f true := by
  rw [integral_fintype (μ := uniformBoolMeasure) .of_finite, Fintype.sum_bool, Measure.real,
    Measure.real, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  norm_num [smul_eq_mul]; ring

private lemma integral_diagonalBoolMeasure (f : Bool × Bool → ℝ) :
    ∫ z : Bool × Bool, f z ∂diagonalBoolMeasure =
      2⁻¹ * f (false, false) + 2⁻¹ * f (true, true) := by
  rw [diagonalBoolMeasure_def, integral_map (by fun_prop) (by fun_prop),
    integral_uniformBoolMeasure]

/-- Expectation formula for `correlatedBoolMeasure`. -/
theorem integral_correlatedBoolMeasure (f : Bool × Bool → ℝ) :
    ∫ z : Bool × Bool, f z ∂correlatedBoolMeasure =
      (3 / 8 : ℝ) * f (false, false) + (3 / 8 : ℝ) * f (true, true) +
        (1 / 8 : ℝ) * f (false, true) + (1 / 8 : ℝ) * f (true, false) := by
  have hp : ∫ z : Bool × Bool, f z ∂(uniformBoolMeasure.prod uniformBoolMeasure) =
      (4⁻¹ : ℝ) * (f (false, false) + f (false, true) + f (true, false) + f (true, true)) := by
    rw [integral_prod _ .of_finite, integral_uniformBoolMeasure,
      integral_uniformBoolMeasure, integral_uniformBoolMeasure]; ring
  rw [correlatedBoolMeasure_def,
    integral_add_measure (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_diagonalBoolMeasure, hp]
  norm_num [smul_eq_mul]; ring

/-- One-parameter Ising-type critic family `g θ x y = if x = y then θ else -θ` on `Bool × Bool`. -/
def correlatedBoolCritic (θ : ℝ) (x y : Bool) : ℝ :=
  if x = y then θ else -θ

/-- Definitional unfolding of `correlatedBoolCritic`. -/
theorem correlatedBoolCritic_def (θ : ℝ) (x y : Bool) :
    correlatedBoolCritic θ x y = if x = y then θ else -θ := (rfl)

/-- Pointwise evaluation of `correlatedBoolCritic`. -/
@[simp, grind =]
theorem correlatedBoolCritic_apply (θ : ℝ) (x y : Bool) :
    correlatedBoolCritic θ x y = if x = y then θ else -θ := (rfl)

private lemma contrastNormalizer_correlatedBoolCritic (θ : ℝ) (x y : Bool) :
    contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ) x y =
      Real.cosh θ / Real.exp (correlatedBoolCritic θ x y) := by
  rw [contrastNormalizer_apply,
    show (fun y' : Bool ↦ Real.exp (correlatedBoolCritic θ x y' - correlatedBoolCritic θ x y)) =
      fun y' ↦ Real.exp (correlatedBoolCritic θ x y') / Real.exp (correlatedBoolCritic θ x y) from
      funext fun _ ↦ Real.exp_sub _ _,
    integral_div]
  congr 1; cases x <;> rw [integral_uniformBoolMeasure] <;> simp [correlatedBoolCritic,
    Real.cosh_eq] <;>
    ring

/-- Closed-form `UBA` objective on `correlatedBoolMeasure` for `correlatedBoolCritic θ`:
$I_{\mathrm{UBA}}(g_\theta) = \frac{1}{2}\theta - \log(\cosh \theta)$. -/
theorem ubaFromContrast_correlatedBoolCritic (θ : ℝ) :
    ubaFromContrast correlatedBoolMeasure (correlatedBoolCritic θ) =
      (1 / 2 : ℝ) * θ - Real.log (Real.cosh θ) := by
  have hpt : ∀ z : Bool × Bool,
      Real.log
        (contrastInvNormalizer correlatedBoolMeasure.snd (correlatedBoolCritic θ) z.1 z.2) =
        correlatedBoolCritic θ z.1 z.2 - Real.log (Real.cosh θ) := fun ⟨x, y⟩ ↦ by
    rw [snd_correlatedBoolMeasure, contrastInvNormalizer_def,
      contrastNormalizer_correlatedBoolCritic, inv_div,
      Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos θ).ne', Real.log_exp]
  rw [ubaFromContrast_def]; simp_rw [hpt]; rw [integral_correlatedBoolMeasure]
  simp only [correlatedBoolCritic_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring

private lemma hasDerivAt_uba_correlated (θ : ℝ) :
    HasDerivAt (fun t ↦ ubaFromContrast correlatedBoolMeasure (correlatedBoolCritic t))
      ((1 / 2 : ℝ) - Real.tanh θ) θ := by
  rw [show (fun t ↦ ubaFromContrast correlatedBoolMeasure (correlatedBoolCritic t)) =
      fun t ↦ (1 / 2 : ℝ) * t - Real.log (Real.cosh t) from
    funext ubaFromContrast_correlatedBoolCritic]
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
  have h2 := (Real.hasDerivAt_cosh θ).log (Real.cosh_pos θ).ne'
  rw [← Real.tanh_eq_sinh_div_cosh] at h2
  exact h1.sub h2

private lemma lip_grad_uba_correlated :
    ∀ θ₁ θ₂ : ℝ, ‖((1 / 2 : ℝ) - Real.tanh θ₁) - ((1 / 2 : ℝ) - Real.tanh θ₂)‖ ≤
      1 * ‖θ₁ - θ₂‖ := by
  intro θ₁ θ₂
  have htanh : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t) ^ 2)⁻¹ t := fun t ↦ by
    rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
    have hid := Real.cosh_sq_sub_sinh_sq t; field_simp [(Real.cosh_pos t).ne']; linarith
  have hbd : ∀ t ∈ Set.univ, ‖-((Real.cosh t) ^ 2)⁻¹‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos t)))]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh t])
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ ((htanh t).const_sub (1 / 2 : ℝ)).hasDerivWithinAt) hbd convex_univ
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)

/-- **Unconditional non-degenerate witness 1 (FLO / UBA gradient identity & rescaling)**:
on `correlatedBoolMeasure` with `correlatedBoolCritic`, for any `θ₀ : ℝ` and ratio `ξ > 0`, the
auxiliary critic `u(x, y) = optimalFLOAux uniformBoolMeasure (correlatedBoolCritic θ₀) x y - log ξ`
yields exact scalar rescaling `∇_θ I_FLO = ξ • ∇_θ I_UBA` with `∇_θ I_UBA(θ) = 1/2 - tanh θ`,
nonzero gradient `1/2` at `θ = 0`, and unique stationary point `θ* = (1/2) * log 3 ≠ 0`. -/
theorem witness_flo_uba_grad_identity (θ₀ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    let u : Bool → Bool → ℝ := fun x y ↦
      optimalFLOAux uniformBoolMeasure (correlatedBoolCritic θ₀) x y - Real.log ξ
    (∀ z : Bool × Bool,
      auxNormalizerApprox u z.1 z.2 /
        contrastInvNormalizer correlatedBoolMeasure.snd (correlatedBoolCritic θ₀) z.1 z.2 = ξ) ∧
    HasDerivAt (fun θ ↦ floLowerBound correlatedBoolMeasure (correlatedBoolCritic θ) u)
      (ξ * ((1 / 2 : ℝ) - Real.tanh θ₀)) θ₀ ∧
    ((1 / 2 : ℝ) - Real.tanh 0 = 1 / 2) ∧
    ((1 / 2 : ℝ) * Real.log 3 ≠ 0 ∧ (1 / 2 : ℝ) - Real.tanh ((1 / 2 : ℝ) * Real.log 3) = 0) := by
  intro u
  have hNpos : ∀ x y : Bool,
      0 < contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ₀) x y := fun x y ↦ by
    rw [contrastNormalizer_correlatedBoolCritic]; positivity
  have hEpos : ∀ x y : Bool,
      0 < contrastInvNormalizer uniformBoolMeasure (correlatedBoolCritic θ₀) x y := fun x y ↦ by
    rw [contrastInvNormalizer_def]; exact inv_pos.mpr (hNpos x y)
  have hratio : ∀ z : Bool × Bool,
      auxNormalizerApprox u z.1 z.2 /
        contrastInvNormalizer correlatedBoolMeasure.snd (correlatedBoolCritic θ₀) z.1 z.2 =
          ξ := fun ⟨x, y⟩ ↦ by
    rw [snd_correlatedBoolMeasure, auxNormalizerApprox_def]; dsimp only [u]
    rw [neg_sub, Real.exp_sub, Real.exp_log hξ, div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg,
      ← auxNormalizerApprox_def, auxNormalizerApprox_optimalFLOAux_eq _ _ _ _ (hNpos x y),
      mul_assoc, mul_inv_cancel₀ (hEpos x y).ne', mul_one]
  have hpt_deriv : ∀ x y : Bool,
      HasDerivAt (fun θ ↦ -(u x y + Real.exp (-u x y) *
          contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ) x y))
        (ξ * ((if x = y then (1 : ℝ) else -1) - Real.tanh θ₀)) θ₀ := fun x y ↦ by
    have heu : Real.exp (-u x y) =
        ξ * contrastInvNormalizer uniformBoolMeasure (correlatedBoolCritic θ₀) x y := by
      have h := hratio (x, y); rw [snd_correlatedBoolMeasure, auxNormalizerApprox_def] at h
      exact (div_eq_iff (hEpos x y).ne').mp h
    have hdN : HasDerivAt
        (fun θ ↦ contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ) x y)
        (contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ₀) x y *
          (Real.tanh θ₀ - if x = y then (1 : ℝ) else -1)) θ₀ := by
      rw [show (fun θ ↦ contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ) x y) =
          fun θ ↦ Real.cosh θ / Real.exp (correlatedBoolCritic θ x y) from
        funext fun θ ↦ contrastNormalizer_correlatedBoolCritic θ x y,
        contrastNormalizer_correlatedBoolCritic]
      have hd_g : HasDerivAt (fun θ ↦ correlatedBoolCritic θ x y)
          (if x = y then (1 : ℝ) else -1) θ₀ := by
        by_cases hxy : x = y <;> simp only [correlatedBoolCritic, hxy, ↓reduceIte]
        · exact hasDerivAt_id θ₀
        · exact (hasDerivAt_id θ₀).neg
      convert (Real.hasDerivAt_cosh θ₀).div hd_g.exp (Real.exp_pos _).ne' using 1
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos θ₀).ne', (Real.exp_pos _).ne']
    convert ((hdN.const_mul (Real.exp (-u x y))).const_add (u x y)).neg using 1
    rw [heu, contrastInvNormalizer_def, ← mul_assoc (ξ * _), mul_assoc ξ,
      inv_mul_cancel₀ (hNpos x y).ne', mul_one]; ring
  have hderiv_flo : HasDerivAt
      (fun θ ↦ floLowerBound correlatedBoolMeasure (correlatedBoolCritic θ) u)
      (ξ * ((1 / 2 : ℝ) - Real.tanh θ₀)) θ₀ := by
    let ψ : Bool → Bool → ℝ → ℝ := fun x y θ ↦ -(u x y +
      Real.exp (-u x y) * contrastNormalizer uniformBoolMeasure (correlatedBoolCritic θ) x y)
    rw [show (fun θ ↦ floLowerBound correlatedBoolMeasure (correlatedBoolCritic θ) u) =
        fun θ ↦ 1 + ((3 / 8 : ℝ) * ψ false false θ + (3 / 8 : ℝ) * ψ true true θ +
          (1 / 8 : ℝ) * ψ false true θ + (1 / 8 : ℝ) * ψ true false θ) from funext fun θ ↦ by
      rw [floLowerBound_def, snd_correlatedBoolMeasure, integral_correlatedBoolMeasure]]
    convert (((((hpt_deriv false false).const_mul (3 / 8 : ℝ)).add
        ((hpt_deriv true true).const_mul (3 / 8 : ℝ))).add
        ((hpt_deriv false true).const_mul (1 / 8 : ℝ))).add
        ((hpt_deriv true false).const_mul (1 / 8 : ℝ))).const_add (1 : ℝ) using 1
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring
  have hstar_zero : (1 / 2 : ℝ) - Real.tanh ((1 / 2 : ℝ) * Real.log 3) = 0 := by
    rw [show (1 / 2 : ℝ) * Real.log 3 = Real.log 3 / 2 by ring,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hsq : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log 3 / 2) = Real.log 3 from by ring,
        Real.exp_log (by norm_num)]
    have hpos := Real.exp_pos (Real.log 3 / 2)
    have hden : Real.exp (Real.log 3 / 2) + (Real.exp (Real.log 3 / 2))⁻¹ ≠ 0 := by positivity
    field_simp [hpos.ne', hden]; linarith
  exact ⟨hratio, hderiv_flo, by simp [Real.tanh_zero],
    mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne', hstar_zero⟩

private def twoStepBoolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun t ↦ if t = 0 then ⊥ else ⊤
  mono' := fun i j hij ↦ by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' := fun t ↦ by
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]; exact fun _ _ ↦ MeasurableSet.of_discrete

private lemma isMartingaleDifference_boolStep (c : ℝ) :
    IsMartingaleDifference
      (fun t (b : Bool) ↦ if t = 0 then (if b then c else -c) else 0)
      twoStepBoolFiltration uniformBoolMeasure := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ .of_finite, fun n ↦ ?_⟩
  · rw [show twoStepBoolFiltration (n + 1) = ⊤ from rfl]; exact StronglyMeasurable.of_discrete
  · by_cases hn : n = 0
    · subst hn; rw [show twoStepBoolFiltration 0 = ⊥ from rfl, condExp_bot]
      exact ae_of_all _ fun _ ↦ by rw [integral_uniformBoolMeasure]; simp
    · rw [show (fun b : Bool ↦ if n = 0 then (if b then c else -c) else 0) = 0 from by
          ext b; simp [hn], condExp_zero]

/-- **Unconditional non-degenerate witness 2 (Repaired Proposition 2.5 Part 1 & `thm:weak_conv`)**:
on `correlatedBoolMeasure` with `correlatedBoolCritic`, harmonic step sizes `1 / (t + 2)`,
oscillating bounded perturbations `ξ t ∈ {1/2, 3/2}`, and nontrivial martingale-difference noise
`M ≠ 0` on `(Bool, uniformBoolMeasure)`, starting from `θ 0 = 0` (nonzero gradient `1/2 ≠ 0`),
the `FLO` / Generalized SGD iterates satisfy BOTH a.s. and `L²` convergence. -/
theorem witness_prop_2_5_and_weak_conv :
    let gradUBA : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) - Real.tanh θ
    let η : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
    let ξ : ℕ → Bool → ℝ := fun t _ ↦ if t % 2 = 0 then 1 / 2 else 3 / 2
    let M : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 1 else -1) else 0
    let θ : ℕ → Bool → ℝ := fun t ω ↦
      Nat.rec (0 : ℝ) (fun k x ↦ x + (η k * ξ k ω) • (gradUBA x + M k ω)) t
    gradUBA (θ 0 true) ≠ 0 ∧ M 0 true ≠ M 0 false ∧
    (∀ᵐ ω ∂uniformBoolMeasure, Tendsto (fun t ↦ ‖gradUBA (θ t ω)‖) atTop (𝓝 0)) ∧
    Tendsto (fun t ↦ ∫ ω, ‖gradUBA (θ t ω)‖ ^ 2 ∂uniformBoolMeasure) atTop (𝓝 0) := by
  intro gradUBA η ξ M θ
  have := isProbabilityMeasure_correlatedBoolMeasure
  have hη : IsRobbinsMonroStepSize η := by
    have h1 := isRobbinsMonroStepSize_polyStepSize_one (c := 1) (γ := 2) zero_lt_one (by norm_num)
    rwa [show polyStepSize 1 2 1 = η from funext fun t ↦ by simp [polyStepSize_apply, η]] at h1
  have hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun _ _ ↦ by
    dsimp only [ξ]; split_ifs <;> constructor <;> norm_num
  have hθ_adp : StronglyAdapted twoStepBoolFiltration θ := fun t ↦ by
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ k => rw [show twoStepBoolFiltration (k + 1) = ⊤ from rfl]; exact .of_discrete
  have hM_var : ∀ t, ∫ ω, ‖M t ω‖ ^ 2 ∂uniformBoolMeasure ≤ (1 : ℝ) ^ 2 := fun t ↦ by
    rw [integral_uniformBoolMeasure]
    by_cases ht : t = 0 <;> simp [M, ht]; norm_num
  have hmain := flo_sgd_ae_tendsto_grad_uba_zero (ℱ := twoStepBoolFiltration)
    (μ := uniformBoolMeasure) correlatedBoolMeasure mutualInfo_correlatedBoolMeasure_ne_top
    correlatedBoolCritic (fun _ ↦ measurable_of_finite _) (fun _ ↦ .of_finite)
    (fun _ _ ↦ .of_finite) (fun _ ↦ .of_finite) (L := 1) zero_le_one
    (fun θ' ↦ (hasDerivAt_uba_correlated θ').hasGradientAt') lip_grad_uba_correlated
    hη (fun t ↦ by dsimp only [η]; positivity) (a := 1 / 2) (b := 3 / 2) (by norm_num)
    (fun _ ↦ stronglyMeasurable_const) hξ_bdd hθ_adp MemLp.of_discrete (fun _ _ ↦ rfl)
    (isMartingaleDifference_boolStep 1) (fun _ ↦ MemLp.of_discrete) (σ := 1) hM_var
  refine ⟨by norm_num [gradUBA, θ, Real.tanh_zero], by norm_num [M], hmain.1, hmain.2⟩

private lemma isForwardInvariant_expContraction {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    IsForwardInvariant (fun t y : ℝ ↦ 1 + Real.exp (-t) * (y - 1)) (Set.Icc a b) :=
  fun t _ y hy ↦ by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := Real.exp_pos (-t)
    exact ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩

private lemma unique_stationary_expContraction {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    {z ∈ Set.Icc a b |
      Dynamics.Semigroup.IsStationaryPoint (fun t y : ℝ ↦ 1 + Real.exp (-t) * (y - 1)) z} =
      {1} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Dynamics.Semigroup.isStationaryPoint_iff]
  refine ⟨fun ⟨_, hst⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨ha, hb⟩, fun t _ ↦ by simp⟩⟩
  have h1 := hst (by norm_num : (0 : ℝ) ≤ 1)
  have hne : 1 - Real.exp (-1) ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (1 - Real.exp (-1)) * (z - 1) =
    0)).resolve_left hne)

private lemma affineContraction_semigroup_and_iterates :
    let h : ℝ → ℝ := fun y ↦ -(y - 1)
    let S : ℝ → ℝ → ℝ := fun t y ↦ 1 + Real.exp (-t) * (y - 1)
    let η : ℕ → ℝ := fun t ↦ 1 / (4 * ((t : ℝ) + 1))
    let ξ : ℕ → Bool → ℝ := fun t _ ↦ if t % 2 = 0 then 1 / 2 else 3 / 2
    let M : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 1 / 2 else -(1 / 2)) else 0
    let θ : ℕ → Bool → ℝ := fun t ω ↦
      Nat.rec (0 : ℝ) (fun k x ↦ x + (η k * ξ k ω) • (h x + M k ω)) t
    (∀ x y : ℝ, ‖h x - h y‖ ≤ 1 * ‖x - y‖) ∧
    Dynamics.Semigroup.IsContinuousSemigroup S ∧
    (∀ y : ℝ, ContinuousOn (fun u ↦ S u y) (Set.Ici 0)) ∧
    (∀ y : ℝ, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s) ∧
    IsRobbinsMonroStepSize η ∧ (∀ t, 0 < η t) ∧
    StronglyAdapted twoStepBoolFiltration ξ ∧
    (∀ t ω, ξ t ω ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) ∧
    IsMartingaleDifference M twoStepBoolFiltration uniformBoolMeasure ∧
    (∀ t, MemLp (M t) 2 uniformBoolMeasure) ∧
    (∀ t, uniformBoolMeasure[fun ω' ↦ ‖M t ω'‖ ^ 2 | twoStepBoolFiltration t] ≤ᵐ[
      uniformBoolMeasure] fun ω ↦ (1 : ℝ) + 0 * ‖θ t ω‖ ^ 2) ∧
    (∀ ω t, θ t ω ∈ Set.Icc (0 : ℝ) 1) := by
  intro h S η ξ M θ
  have hS : Dynamics.Semigroup.IsContinuousSemigroup S :=
    isContinuousSemigroup_of_continuousOn_uncurry (fun y ↦ by simp [S])
      (fun t s _ _ y ↦ by simp only [S, neg_add, Real.exp_add]; ring)
      (continuous_const.add ((Real.continuous_exp.comp continuous_fst.neg).mul
        (continuous_snd.sub continuous_const))).continuousOn
  have hS_cont : ∀ y : ℝ, ContinuousOn (fun u ↦ S u y) (Set.Ici 0) := fun y ↦
    (continuous_const.add
      ((Real.continuous_exp.comp continuous_neg).mul continuous_const)).continuousOn
  have hS_deriv : ∀ y : ℝ, ∀ s ≥ 0,
      HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s := fun y s _ ↦
    ((((hasDerivAt_id s).neg.exp).mul_const (y - 1)).const_add (1 : ℝ)).congr_deriv
      (by simp only [h, S, Pi.neg_apply, id_eq]; ring) |>.hasDerivWithinAt
  have hη : IsRobbinsMonroStepSize η := by
    have h1 := isRobbinsMonroStepSize_one_div_succ.const_mul (c := 1 / 4) (by norm_num)
    rwa [show (fun t : ℕ ↦ (1 / 4 : ℝ) * (1 / ((t : ℝ) + 1))) = η from
      funext fun t ↦ by dsimp only [η]; field_simp] at h1
  have hη_pos : ∀ t, 0 < η t := fun t ↦ by dsimp only [η]; positivity
  have hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun _ _ ↦ by
    dsimp only [ξ]; split_ifs <;> constructor <;> norm_num
  have hM_L2 : ∀ t, MemLp (M t) 2 uniformBoolMeasure := fun _ ↦ MemLp.of_discrete
  have hM_var : ∀ t, uniformBoolMeasure[fun ω' ↦ ‖M t ω'‖ ^ 2 | twoStepBoolFiltration t] ≤ᵐ[
      uniformBoolMeasure] fun ω ↦ (1 : ℝ) + 0 * ‖θ t ω‖ ^ 2 := fun t ↦ by
    have h1 := condExp_mono (m := twoStepBoolFiltration t) (hM_L2 t).norm.integrable_sq
      (integrable_const (1 : ℝ)) (ae_of_all _ fun b ↦ by
        by_cases ht : t = 0 <;> by_cases hb : b <;> norm_num [M, ht, hb])
    have h2 := condExp_const (μ := uniformBoolMeasure) (twoStepBoolFiltration.le t) (1 : ℝ)
    filter_upwards [h1] with ω hω; rw [h2] at hω; simpa using hω
  have hθK : ∀ ω, ∀ t, θ t ω ∈ Set.Icc (0 : ℝ) 1 := fun ω t ↦ by
    induction t with
    | zero => simp [θ]
    | succ k ih =>
      have hstep_pos : 0 < η k * ξ k ω :=
        mul_pos (hη_pos k) (lt_of_lt_of_le (by norm_num) (hξ_bdd k ω).1)
      have hstep_le : η k * ξ k ω ≤ 3 / 8 := by
        have hηk : η k ≤ 1 / 4 := by
          dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith [(hη_pos k).le, (hξ_bdd k ω).1, (hξ_bdd k ω).2]
      cases k with
      | zero =>
        change 0 + (η 0 * ξ 0 ω) • (h 0 + M 0 ω) ∈ Set.Icc (0 : ℝ) 1
        have hval : h 0 + M 0 ω ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
          cases ω <;> simp [h, M] <;> norm_num
        simp only [zero_add, smul_eq_mul]
        exact ⟨by nlinarith [hval.1, hstep_pos],
          (mul_le_mul hstep_le hval.2 (by linarith [hval.1]) (by norm_num)).trans (by norm_num)⟩
      | succ j =>
        change θ (j + 1) ω + (η (j + 1) * ξ (j + 1) ω) • (h (θ (j + 1) ω) + 0) ∈ Set.Icc (0 : ℝ) 1
        simp only [add_zero, smul_eq_mul, h]
        exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩
  exact ⟨fun x y ↦ by simp [h, Real.norm_eq_abs, abs_sub_comm], hS, hS_cont, hS_deriv, hη,
    hη_pos, fun _ ↦ stronglyMeasurable_const, hξ_bdd, isMartingaleDifference_boolStep (1 / 2),
    hM_L2, hM_var, hθK⟩

/-- **Unconditional non-degenerate witness 3 (Repaired Proposition 2.5 Part 2, global
convergence of `FLO` under SGD)**: on `diagonalBoolMeasure` (which has positive finite mutual
information `Real.log 2 > 0`) with smooth critic
`g θ x y = if x = y then 0 else Real.log (Real.sqrt 2 * Real.exp ((θ - 1) ^ 2 / 2) - 1)`,
we have `ubaFromContrast diagonalBoolMeasure (g θ) = (1 / 2) * Real.log 2 - (θ - 1) ^ 2 / 2`
with gradient `gradUBA θ = -(θ - 1)` and unique global maximizer `θ* = 1 ≠ 0` on
`K = Set.Icc (-2) 2`; under harmonic step sizes `1 / (4 * (t + 1))`, oscillating perturbations
`ξ t ∈ {1/2, 3/2}`, and nontrivial martingale-difference noise `M ≠ 0`, the `FLO` SGD iterates
converge almost surely to `1`. -/
theorem witness_flo_sgd_global_opt :
    let g : ℝ → Bool → Bool → ℝ := fun θ x y ↦
      if x = y then 0 else Real.log (Real.sqrt 2 * Real.exp ((θ - 1) ^ 2 / 2) - 1)
    let gradUBA : ℝ → ℝ := fun θ ↦ -(θ - 1)
    let η : ℕ → ℝ := fun t ↦ 1 / (4 * ((t : ℝ) + 1))
    let ξ : ℕ → Bool → ℝ := fun t _ ↦ if t % 2 = 0 then 1 / 2 else 3 / 2
    let M : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 1 / 2 else -(1 / 2)) else 0
    let θ : ℕ → Bool → ℝ := fun t ω ↦
      Nat.rec (0 : ℝ) (fun k x ↦ x + (η k * ξ k ω) • (gradUBA x + M k ω)) t
    0 < (mutualInfo diagonalBoolMeasure).toReal ∧
    (∀ θ', ubaFromContrast diagonalBoolMeasure (g θ') =
      (1 / 2 : ℝ) * Real.log 2 - (θ' - 1) ^ 2 / 2) ∧
    θ 0 true ≠ 1 ∧ M 0 true ≠ M 0 false ∧
    ∀ᵐ ω ∂uniformBoolMeasure, Tendsto (fun t ↦ θ t ω) atTop (𝓝 1) := by
  intro g gradUBA η ξ M θ
  have hmi_pos : 0 < (mutualInfo diagonalBoolMeasure).toReal := by
    rw [mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact Real.log_pos one_lt_two
  have huba_eq : ∀ θ', ubaFromContrast diagonalBoolMeasure (g θ') =
      (1 / 2 : ℝ) * Real.log 2 - (θ' - 1) ^ 2 / 2 := fun θ' ↦ by
    have harg_pos : 0 < Real.sqrt 2 * Real.exp ((θ' - 1) ^ 2 / 2) - 1 := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
      nlinarith [Real.one_le_exp (by positivity : 0 ≤ (θ' - 1) ^ 2 / 2)]
    have hlog_diag : ∀ x : Bool,
        Real.log (contrastInvNormalizer diagonalBoolMeasure.snd (g θ') x x) =
          (1 / 2 : ℝ) * Real.log 2 - (θ' - 1) ^ 2 / 2 := fun x ↦ by
      have hnorm : contrastNormalizer uniformBoolMeasure (g θ') x x =
          (Real.sqrt 2 / 2) * Real.exp ((θ' - 1) ^ 2 / 2) := by
        rw [contrastNormalizer_apply, integral_uniformBoolMeasure]
        cases x <;> simp only [g, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, sub_self,
          Real.exp_zero, sub_zero, Real.exp_log harg_pos] <;> ring
      have hinv : ((Real.sqrt 2 / 2) * Real.exp ((θ' - 1) ^ 2 / 2))⁻¹ =
          Real.sqrt 2 * Real.exp (-((θ' - 1) ^ 2 / 2)) := by
        rw [Real.exp_neg]; field_simp
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [snd_diagonalBoolMeasure, contrastInvNormalizer_def, hnorm, hinv,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt (by norm_num),
        Real.log_exp]; ring
    rw [ubaFromContrast_def, integral_diagonalBoolMeasure, hlog_diag false, hlog_diag true]; ring
  have huba_grad : ∀ θ', HasGradientAt (fun θ'' ↦ ubaFromContrast diagonalBoolMeasure (g θ''))
      (gradUBA θ') θ' := fun θ' ↦ by
    rw [show (fun θ'' ↦ ubaFromContrast diagonalBoolMeasure (g θ'')) =
        fun θ'' ↦ (1 / 2 : ℝ) * Real.log 2 - (θ'' - 1) ^ 2 / 2 from funext huba_eq]
    exact (((((hasDerivAt_id θ').sub_const (1 : ℝ)).pow 2).div_const (2 : ℝ)).const_sub
      ((1 / 2 : ℝ) * Real.log 2) |>.congr_deriv
      (by dsimp only [id_eq, gradUBA]; ring)).hasGradientAt'
  obtain ⟨hlip, hS, hS_cont, hS_deriv, hη, hη_pos, hξ_adp, hξ_bdd, hM, hM_L2, hM_var, hθ01⟩ :=
    affineContraction_semigroup_and_iterates
  exact ⟨hmi_pos, huba_eq, by norm_num [θ], by norm_num [M],
    flo_sgd_ae_tendsto_global_opt (ℱ := twoStepBoolFiltration) (μ := uniformBoolMeasure)
      diagonalBoolMeasure g (L := 1) zero_le_one huba_grad hlip hS hS_cont hS_deriv hη hη_pos
      (a := 1 / 2) (b := 3 / 2) (by norm_num) hξ_adp hξ_bdd (fun _ _ ↦ rfl) hM hM_L2
      (A := 1) (B := 0) le_rfl hM_var isCompact_Icc (convex_Icc (-2 : ℝ) 2)
      (isForwardInvariant_expContraction (by norm_num) (by norm_num))
      (ae_of_all _ fun ω t ↦ ⟨by linarith [(hθ01 ω t).1], by linarith [(hθ01 ω t).2]⟩)
      (unique_stationary_expContraction (by norm_num) (by norm_num))⟩

/-- **Unconditional non-degenerate witness 4 (Repaired Proposition `thm:gsa`)**:
for the affine contraction drift `h(y) = -(y - 1)` generating `S t y = 1 + exp(-t) * (y - 1)`
with strict Lyapunov function `V(y) = (y - 1)^2 / 2` on `K = [0, 1]`, unique stationary point
`θ* = 1`, harmonic step sizes `1 / (4 * (t + 1))`, oscillating perturbations `ξ t ∈ {1/2, 3/2}`,
and nontrivial martingale-difference noise `M ≠ 0` on `(Bool, uniformBoolMeasure)`, starting from
`θ 0 = 0 ≠ 1`, the Generalized SGD iterates converge almost surely to `1`. -/
theorem witness_generalizedSGD_gsa :
    let h : ℝ → ℝ := fun y ↦ -(y - 1)
    let η : ℕ → ℝ := fun t ↦ 1 / (4 * ((t : ℝ) + 1))
    let ξ : ℕ → Bool → ℝ := fun t _ ↦ if t % 2 = 0 then 1 / 2 else 3 / 2
    let M : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 1 / 2 else -(1 / 2)) else 0
    let θ : ℕ → Bool → ℝ := fun t ω ↦
      Nat.rec (0 : ℝ) (fun k x ↦ x + (η k * ξ k ω) • (h x + M k ω)) t
    θ 0 true ≠ 1 ∧ M 0 true ≠ M 0 false ∧
    ∀ᵐ ω ∂uniformBoolMeasure, Tendsto (fun t ↦ θ t ω) atTop (𝓝 1) := by
  intro h η ξ M θ
  obtain ⟨hlip, hS, hS_cont, hS_deriv, hη, hη_pos, hξ_adp, hξ_bdd, hM, hM_L2, hM_var, hθK⟩ :=
    affineContraction_semigroup_and_iterates
  exact ⟨by norm_num [θ], by norm_num [M],
    generalizedSGD_ae_tendsto_of_lyapunov (ℱ := twoStepBoolFiltration) (μ := uniformBoolMeasure)
      (L := 1) zero_le_one hlip hS hS_cont hS_deriv hη hη_pos (a := 1 / 2) (b := 3 / 2)
      (by norm_num) hξ_adp hξ_bdd (fun _ _ ↦ rfl) hM hM_L2 (A := 1) (B := 0) le_rfl hM_var
      isCompact_Icc (convex_Icc 0 1) (isForwardInvariant_expContraction zero_le_one le_rfl)
      (ae_of_all _ hθK)
      (isStrictLyapunovFunction_of_hasGradientAt
        (fun y ↦ (((((hasDerivAt_id y).sub_const 1).pow 2).div_const 2).neg.congr_deriv
          (show -(↑2 * (y - 1) ^ (2 - 1) * 1 / 2) = h y by dsimp only [h]; ring)).hasGradientAt')
        hS hS_cont hS_deriv (Set.Icc 0 1) 1)
      (unique_stationary_expContraction zero_le_one le_rfl)⟩

end Witnesses

end Papers.arxiv_2107_01131
