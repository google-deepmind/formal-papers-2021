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
public import Papers.arxiv_2105_05373.LogLinearRemainder

import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# TMLE Stopping Rule, Asymptotic Efficiency (Theorem 1), and Asymptotic Normality

This module formalizes the TMLE convergence guarantees from Section 4 (Algorithm 2) and
Appendix A.6 (Theorem 1, ``) of `main.tex`
(`arXiv:2105.05373v1`):

- Continuity transfer `tendstoInMeasure_eifLogLinear_sub`: any cellwise consistent estimator
  $P_n^* \xrightarrow{P} P_0$ at a strictly positive $P_0$ satisfies
  $D^*_{\Phi_I}(P_n^*)(b) \xrightarrow{P} D^*_{\Phi_I}(P_0)(b)$.
- Algorithm 2 stopping-rule bridges (`isLittleOPInvSqrt_of_le_div_max_log_sqrt`,
  `isLittleOPInvSqrt_of_tmle_stopping`): stopping once
  $|P_n D^*_{\Phi_I}(P_n^*)| \le \hat{\sigma}_n^0 / (\max(\log n, C)\sqrt{n})$ with tight or
  convergent initial standard error $\hat{\sigma}_n^0$ ensures $P_n D^*_{\Phi_I}(P_n^*) =
  o_P(n^{-1/2})$.
- **Theorem 1 (Appendix A.6, ``) — Asymptotic Efficiency of the Log-Linear
  TMLE**: given $K \ge 1$, an i.i.d. sequence $B_0, B_1, \dots$ distributed according to an
  observed law $P_0 > 0$, and $P_n^*$ satisfying $P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$ and
  $\max_{b \neq 0} |P_n^*(b) - P_0(b)| = o_P(n^{-1/4})$, the TMLE $\Psi_I(P_n^*)$ is
  asymptotically linear with influence curve $D^*_{\Phi_I}(P_0)$ (`tmle_asymptotically_linear`),
  and hence asymptotically normal (`tmle_asymptotically_normal`).

## Main declarations

- `Papers.arxiv_2105_05373.tendstoInMeasure_eifLogLinear_sub`:
  consistency transfer for the log-linear efficient influence function.
- `Papers.arxiv_2105_05373.isLittleOPInvSqrt_of_le_div_max_log_sqrt`,
  `Papers.arxiv_2105_05373.isLittleOPInvSqrt_of_tmle_stopping`:
  Algorithm 2 stopping-threshold bridge yielding $P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$.
- `Papers.arxiv_2105_05373.tmle_asymptotically_linear`: **Appendix A.6 Theorem 1
  (``)**,
  $\sqrt{n}\bigl((\Psi_I(P_n^*) - \Psi_I(P_0)) - (P_n - P_0) D^*_{\Phi_I}(P_0)\bigr)
  \xrightarrow{P} 0$.
- `Papers.arxiv_2105_05373.tmle_asymptotically_normal`:
  $\sqrt{n}(\Psi_I(P_n^*) - \Psi_I(P_0)) \xrightarrow{d}
  \mathcal{N}(0, E_{P_0}[D^*_{\Phi_I}(P_0)^2])$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 4 (lines 469–507, Algorithm 2): `isLittleOPInvSqrt_of_le_div_max_log_sqrt`,
  `isLittleOPInvSqrt_of_tmle_stopping`.
- Appendix A.6 (lines 1500–1548, Theorem ``):
  `tmle_asymptotically_linear`, `tmle_asymptotically_normal`.

## Formalization Notes

In Appendix A.6 (line 1537), the proof writes $P_n^* D^*_{\Phi_I}(P_n^*) = 0$ instead of the
empirical score condition $P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$ from the theorem statement
(line 1503); our proof of `tmle_asymptotically_linear` uses the exact theorem hypothesis
$P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

section Algorithm2StoppingAndConsistency

/-- Continuity transfer for the log-linear EIF: if $P_0 > 0$ on every observable cell and
$\hat{P}_n(c) - P_0(c) \xrightarrow{P} 0$ for every $c$, then
$D^*_{\Phi_I}(\hat{P}_n)(b) - D^*_{\Phi_I}(P_0)(b) \xrightarrow{P} 0$. -/
theorem tendstoInMeasure_eifLogLinear_sub {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P₀ : ObservedHistory K → ℝ}
    (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b)
    (Phat : ℕ → Ω → ObservedHistory K → ℝ)
    (hPhat_cons : ∀ c : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ Phat n ω c - P₀ c) atTop 0)
    (b : ObservedHistory K) :
    TendstoInMeasure μ (fun n ω ↦ eifLogLinear (Phat n ω) b - eifLogLinear P₀ b) atTop 0 := by
  have hcont := continuousAt_eifLogLinear hP₀_pos b
  rw [Metric.continuousAt_iff] at hcont
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  obtain ⟨r, hr_pos, hr⟩ := hcont ε hε
  have hcell : ∀ c ∈ (Finset.univ : Finset (ObservedHistory K)),
      Tendsto (fun n : ℕ ↦ μ {ω | r / 2 ≤ |Phat n ω c - P₀ c|}) atTop (𝓝 0) := fun c _ ↦ by
    have hc := tendstoInMeasure_iff_norm.mp (hPhat_cons c) (r / 2) (half_pos hr_pos)
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hc
  have hsum_lim :
      Tendsto (fun n : ℕ ↦ ∑ c : ObservedHistory K, μ {ω | r / 2 ≤ |Phat n ω c - P₀ c|})
        atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ hcell
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
  calc
    μ {ω | ε ≤ |eifLogLinear (Phat n ω) b - eifLogLinear P₀ b|}
      ≤ μ (⋃ c : ObservedHistory K, {ω | r / 2 ≤ |Phat n ω c - P₀ c|}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra h
        rw [Set.mem_iUnion] at h
        push Not at h
        have hdist : dist (Phat n ω) P₀ < r := by
          rw [dist_pi_lt_iff hr_pos]
          intro c
          have hc : |Phat n ω c - P₀ c| < r / 2 := lt_of_not_ge (h c)
          rw [Real.dist_eq]
          exact lt_trans hc (half_lt_self hr_pos)
        have hlt := hr hdist
        rw [Real.dist_eq] at hlt
        have hmem : ε ≤ |eifLogLinear (Phat n ω) b - eifLogLinear P₀ b| := hω
        linarith
    _ ≤ ∑ c : ObservedHistory K, μ {ω | r / 2 ≤ |Phat n ω c - P₀ c|} :=
        measure_iUnion_fintype_le _ _

/-- General stopping-threshold rate bound (Section 4 Algorithm 2): if eventually
$|X_n(\omega)| \le \sigma_n(\omega) / (\max(\log n, C) \sqrt{n})$ with $C > 0$ and
$\sigma_n$ tight in measure, then $X_n = o_P(n^{-1/2})$. -/
theorem isLittleOPInvSqrt_of_le_div_max_log_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X sigmaInit : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hσ_tight : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ (n : ℕ) in atTop, μ {ω | M ≤ |sigmaInit n ω|} ≤ η)
    (hbound : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
      |X n ω| ≤ sigmaInit n ω / (max (Real.log (n : ℝ)) C * Real.sqrt (n : ℝ))) :
    IsLittleOPInvSqrt μ X := by
  have hinv_meas :
      TendstoInMeasure μ (fun (n : ℕ) (_ : Ω) ↦ (max (Real.log (n : ℝ)) C)⁻¹) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    have hinv_lim : Tendsto (fun n : ℕ ↦ (max (Real.log (n : ℝ)) C)⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop
        (tendsto_atTop_mono (fun n ↦ le_max_left _ C)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_lim.eventually (Iio_mem_nhds hε)] with n hn_lt
    have hmax_pos : 0 < max (Real.log (n : ℝ)) C := lt_of_lt_of_le hC (le_max_right _ _)
    have hempty : {ω : Ω | ε ≤ |(max (Real.log (n : ℝ)) C)⁻¹|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rwa [abs_of_nonneg (inv_nonneg.mpr hmax_pos.le)]
    rw [hempty, measure_empty]
  have hprod := tendstoInMeasure_zero_mul_of_tight hinv_meas hσ_tight
  refine tendstoInMeasure_zero_of_abs_le hprod ?_
  filter_upwards [hbound, Filter.eventually_ge_atTop (1 : ℕ)] with n hn_bd hn_ge ω
  have hmax_pos : 0 < max (Real.log (n : ℝ)) C := lt_of_lt_of_le hC (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [abs_mul, abs_of_nonneg hsq_pos.le]
  calc
    Real.sqrt (n : ℝ) * |X n ω|
      ≤ Real.sqrt (n : ℝ) *
          (sigmaInit n ω / (max (Real.log (n : ℝ)) C * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hn_bd ω) hsq_pos.le
    _ = (max (Real.log (n : ℝ)) C)⁻¹ * sigmaInit n ω := by
        field_simp [hmax_pos.ne', hsq_pos.ne']
    _ ≤ |(max (Real.log (n : ℝ)) C)⁻¹ * sigmaInit n ω| := le_abs_self _

/-- **Algorithm 2 stopping-rule bridge** (Section 4 lines 476–480): whenever the TMLE iteration
terminates at $|P_n D^*_{\Phi_I}(P_n^*)| \le \hat{\sigma}_n^0 / (\max(\log n, C)\sqrt{n})$ with
$C > 0$ and $\hat{\sigma}_n^0 \xrightarrow{P} \sigma_0$, the empirical score equation
$P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$ holds automatically. -/
theorem isLittleOPInvSqrt_of_tmle_stopping {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {B : ℕ → Ω → ObservedHistory K} {Pstar : ℕ → Ω → ObservedHistory K → ℝ}
    {sigmaInit : ℕ → Ω → ℝ} {C σ₀ : ℝ} (hC : 0 < C)
    (hσ_cons : TendstoInMeasure μ sigmaInit atTop (fun _ ↦ σ₀))
    (hstop : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
      |observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))| ≤
        sigmaInit n ω / (max (Real.log (n : ℝ)) C * Real.sqrt (n : ℝ))) :
    IsLittleOPInvSqrt μ
      (fun n ω ↦ observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))) :=
  isLittleOPInvSqrt_of_le_div_max_log_sqrt hC (tight_of_tendstoInMeasure_const hσ_cons) hstop

end Algorithm2StoppingAndConsistency

section TMLEAsymptoticEfficiency

/-- **Theorem 1 (Appendix A.6, ``) — Asymptotic Efficiency of the Log-Linear
TMLE**: Let $K \ge 1$ and $B_0, B_1, \dots : \Omega \to \mathrm{ObservedHistory}\,K$ be i.i.d.
draws from an observed distribution $P_0$ with $P_0(b) > 0$ for all $b \neq 0$. Suppose a sequence
of random observed distributions $P_n^*$ satisfies:
1. the TMLE score equation $P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$,
2. fourth-root uniform consistency $\max_{b \neq 0} |P_n^*(b) - P_0(b)| = o_P(n^{-1/4})$.

Then $\Psi_I(P_n^*)$ is asymptotically linear with efficient influence function $D^*_{\Phi_I}(P_0)$:
$$\Psi_I(P_n^*) - \Psi_I(P_0) = (P_n - P_0) D^*_{\Phi_I}(P_0) + o_P(n^{-1/2}).$$ -/
theorem tmle_asymptotically_linear {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀ : IsObservedDist P₀) (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (Pstar : ℕ → Ω → ObservedHistory K → ℝ)
    (hscore : IsLittleOPInvSqrt μ
      (fun n ω ↦ observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))))
    (hrate : ∀ b : ObservedHistory K,
      IsLittleOPInvFourthRoot μ (fun n ω ↦ Pstar n ω b - P₀ b)) :
    IsLittleOPInvSqrt μ (fun n ω ↦
      (psiLogLinear (Pstar n ω) - psiLogLinear P₀) -
      (observedExpectation (empiricalCellDist B n ω) (eifLogLinear P₀) -
        observedExpectation P₀ (eifLogLinear P₀))) := by
  have hdecomp : ∀ (n : ℕ) ω,
      (psiLogLinear (Pstar n ω) - psiLogLinear P₀) -
        (observedExpectation (empiricalCellDist B n ω) (eifLogLinear P₀) -
          observedExpectation P₀ (eifLogLinear P₀)) =
      -observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω)) +
        (∑ b : ObservedHistory K,
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (empiricalCellDist B n ω b - P₀ b)) -
        logLinearRemainder (Pstar n ω) P₀ := by
    intro n ω
    rw [logLinearRemainder_def]
    have hexp :
        ∑ b : ObservedHistory K,
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (empiricalCellDist B n ω b - P₀ b) =
        observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω)) -
        observedExpectation P₀ (eifLogLinear (Pstar n ω)) -
        observedExpectation (empiricalCellDist B n ω) (eifLogLinear P₀) +
        observedExpectation P₀ (eifLogLinear P₀) := by
      simp only [observedExpectation_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp]
    ring
  have hterm1 : IsLittleOPInvSqrt μ
      (fun n ω ↦ -observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))) := by
    refine tendstoInMeasure_zero_of_abs_le hscore (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only
    rw [mul_neg, abs_neg]
  have hobs_ne : (Finset.univ : Finset (ObservedHistory K)).Nonempty := by
    let b₁ : ObservedHistory K := ⟨allOnesHistory K, fun h ↦ by
      have h0 := congrFun h ⟨0, hK⟩; simp at h0⟩
    exact ⟨b₁, Finset.mem_univ b₁⟩
  obtain ⟨bmin, _, hbmin⟩ := Finset.exists_min_image Finset.univ P₀ hobs_ne
  let δ : ℝ := P₀ bmin / 2
  have hδ_pos : 0 < δ := half_pos (hP₀_pos bmin)
  have hP₀_two_δ : ∀ b : ObservedHistory K, 2 * δ ≤ P₀ b := fun b ↦ by
    have hle := hbmin b (Finset.mem_univ b)
    change 2 * (P₀ bmin / 2) ≤ P₀ b
    linarith
  have hP₀_lb : ∀ b : ObservedHistory K, δ ≤ P₀ b := fun b ↦ by
    linarith [hP₀_two_δ b, hδ_pos]
  have hPstar_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ Pstar n ω b - P₀ b) atTop 0 := fun b ↦
    (hrate b).tendstoInMeasure_zero
  have heif_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) atTop 0 :=
    tendstoInMeasure_eifLogLinear_sub hP₀_pos Pstar hPstar_cons
  have hterm2 : IsLittleOPInvSqrt μ
      (fun n ω ↦ ∑ b : ObservedHistory K,
        (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
          (empiricalCellDist B n ω b - P₀ b)) := by
    have hcell : ∀ b ∈ (Finset.univ : Finset (ObservedHistory K)),
        TendstoInMeasure μ (fun (n : ℕ) ω ↦
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (Real.sqrt (n : ℝ) * (empiricalCellDist B n ω b - P₀ b))) atTop 0 := by
      intro b _
      let g : ObservedHistory K → ℝ := fun c ↦ if c = b then 1 else 0
      have htight := tight_sqrt_mul_empirical_sub hB_meas hB_indep hB_law g
      have htight' : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧
          ∀ᶠ (n : ℕ) in atTop,
            μ {ω | M ≤ |Real.sqrt (n : ℝ) * (empiricalCellDist B n ω b - P₀ b)|} ≤ η := by
        intro η hη
        obtain ⟨M, hM, hEv⟩ := htight η hη
        refine ⟨M, hM, ?_⟩
        filter_upwards [hEv] with n hn
        convert hn using 2
        ext ω
        simp [g, observedExpectation_def]
      exact tendstoInMeasure_zero_mul_of_tight (heif_cons b) htight'
    have hsum := tendstoInMeasure_zero_sum Finset.univ hcell
    refine tendstoInMeasure_zero_of_abs_le hsum (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    have heq :
        ∑ b : ObservedHistory K,
          Real.sqrt (n : ℝ) * ((eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (empiricalCellDist B n ω b - P₀ b)) =
        ∑ b : ObservedHistory K,
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (Real.sqrt (n : ℝ) * (empiricalCellDist B n ω b - P₀ b)) :=
      Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
  have hterm3 : IsLittleOPInvSqrt μ (fun n ω ↦ logLinearRemainder (Pstar n ω) P₀) := by
    let C : ℝ :=
      ((Fintype.card (ObservedHistory K) : ℝ) ^ 2 + (Fintype.card (ObservedHistory K) : ℝ)) /
        (8 * δ ^ 2)
    have hC_pos : 0 < C := by
      have hcard_pos : (0 : ℝ) < Fintype.card (ObservedHistory K) := by
        exact_mod_cast Finset.Nonempty.card_pos hobs_ne
      positivity
    have hsq_sum : TendstoInMeasure μ (fun (n : ℕ) ω ↦
        C * ∑ b : ObservedHistory K, Real.sqrt (n : ℝ) * (Pstar n ω b - P₀ b) ^ 2) atTop 0 := by
      refine tendstoInMeasure_zero_const_mul C ?_
      exact tendstoInMeasure_zero_sum Finset.univ fun b _ ↦
        isLittleOPInvSqrt_sq_of_invFourthRoot (hrate b)
    rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm]
    rw [tendstoInMeasure_iff_norm] at hsq_sum
    intro ε hε
    have hsq_lim := hsq_sum ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hsq_lim ⊢
    have hbad_cell : ∀ b ∈ (Finset.univ : Finset (ObservedHistory K)),
        Tendsto (fun n : ℕ ↦ μ {ω | δ ≤ |Pstar n ω b - P₀ b|}) atTop (𝓝 0) := fun b _ ↦ by
      have hb := tendstoInMeasure_iff_norm.mp (hPstar_cons b) δ hδ_pos
      simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hb
    have hbad_lim :
        Tendsto (fun n : ℕ ↦ ∑ b : ObservedHistory K, μ {ω | δ ≤ |Pstar n ω b - P₀ b|})
          atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ hbad_cell
    have htot := hsq_lim.add hbad_lim
    rw [add_zero] at htot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
    calc
      μ {ω | ε ≤ |Real.sqrt (n : ℝ) * logLinearRemainder (Pstar n ω) P₀|}
        ≤ μ ({ω | ε ≤ |C * ∑ b : ObservedHistory K,
              Real.sqrt (n : ℝ) * (Pstar n ω b - P₀ b) ^ 2|} ∪
              ⋃ b : ObservedHistory K, {ω | δ ≤ |Pstar n ω b - P₀ b|}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases hgood : ∀ b : ObservedHistory K, |Pstar n ω b - P₀ b| < δ
          · left
            have hP_lb : ∀ b : ObservedHistory K, δ ≤ Pstar n ω b := fun b ↦ by
              have h3 := (abs_lt.mp (hgood b)).1
              linarith [hP₀_two_δ b]
            let Mω : ℝ := Real.sqrt (∑ b : ObservedHistory K, (Pstar n ω b - P₀ b) ^ 2)
            have hdiff : ∀ b : ObservedHistory K, |P₀ b - Pstar n ω b| ≤ Mω := fun b ↦ by
              rw [abs_sub_comm]
              have hle : (Pstar n ω b - P₀ b) ^ 2 ≤
                  ∑ c : ObservedHistory K, (Pstar n ω c - P₀ c) ^ 2 :=
                Finset.single_le_sum (f := fun c ↦ (Pstar n ω c - P₀ c) ^ 2)
                  (fun c _ ↦ sq_nonneg _) (Finset.mem_univ b)
              rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
              exact Real.sqrt_le_sqrt hle
            have hrem := abs_logLinearRemainder_le hK hδ_pos hP₀ hP_lb hP₀_lb hdiff
            have hMsq : Mω ^ 2 = ∑ b : ObservedHistory K, (Pstar n ω b - P₀ b) ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
            rw [hMsq] at hrem
            have hmem : ε ≤ |Real.sqrt (n : ℝ) * logLinearRemainder (Pstar n ω) P₀| := hω
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hmem
            change ε ≤ |C * ∑ b : ObservedHistory K, Real.sqrt (n : ℝ) * (Pstar n ω b - P₀ b) ^ 2|
            have hbound :
                Real.sqrt (n : ℝ) * |logLinearRemainder (Pstar n ω) P₀| ≤
                  |C * ∑ b : ObservedHistory K, Real.sqrt (n : ℝ) * (Pstar n ω b - P₀ b) ^ 2| := by
              rw [abs_of_nonneg (mul_nonneg hC_pos.le
                (Finset.sum_nonneg fun b _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))]
              rw [← Finset.mul_sum, mul_left_comm]
              exact mul_le_mul_of_nonneg_left hrem (Real.sqrt_nonneg _)
            exact hmem.trans hbound
          · right
            push Not at hgood
            obtain ⟨b, hb⟩ := hgood
            exact Set.mem_iUnion.mpr ⟨b, hb⟩
      _ ≤ μ {ω | ε ≤ |C * ∑ b : ObservedHistory K,
              Real.sqrt (n : ℝ) * (Pstar n ω b - P₀ b) ^ 2|} +
            μ (⋃ b : ObservedHistory K, {ω | δ ≤ |Pstar n ω b - P₀ b|}) := measure_union_le _ _
      _ ≤ μ {ω | ε ≤ |C * ∑ b : ObservedHistory K,
              Real.sqrt (n : ℝ) * (Pstar n ω b - P₀ b) ^ 2|} +
            ∑ b : ObservedHistory K, μ {ω | δ ≤ |Pstar n ω b - P₀ b|} :=
          add_le_add le_rfl (measure_iUnion_fintype_le _ _)
  have hcomb : IsLittleOPInvSqrt μ (fun n ω ↦
      -observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω)) +
        (∑ b : ObservedHistory K,
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (empiricalCellDist B n ω b - P₀ b)) -
        logLinearRemainder (Pstar n ω) P₀) := by
    have h12 : TendstoInMeasure μ (fun (n : ℕ) ω ↦
        Real.sqrt (n : ℝ) *
          (-observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))) +
        Real.sqrt (n : ℝ) * (∑ b : ObservedHistory K,
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (empiricalCellDist B n ω b - P₀ b))) atTop 0 :=
      tendstoInMeasure_zero_add hterm1 hterm2
    have h123 := tendstoInMeasure_zero_sub h12 hterm3
    refine tendstoInMeasure_zero_of_abs_le h123 (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only
    have heq :
        Real.sqrt (n : ℝ) *
          (-observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω)) +
            (∑ b : ObservedHistory K,
              (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
                (empiricalCellDist B n ω b - P₀ b)) -
            logLinearRemainder (Pstar n ω) P₀) =
        Real.sqrt (n : ℝ) *
          (-observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))) +
        Real.sqrt (n : ℝ) * (∑ b : ObservedHistory K,
          (eifLogLinear (Pstar n ω) b - eifLogLinear P₀ b) *
            (empiricalCellDist B n ω b - P₀ b)) -
        Real.sqrt (n : ℝ) * logLinearRemainder (Pstar n ω) P₀ := by ring
    rw [heq]
  refine tendstoInMeasure_zero_of_abs_le hcomb (Eventually.of_forall fun n ω ↦ ?_)
  dsimp only
  rw [hdecomp n ω]

/-- **Asymptotic normality of the log-linear TMLE** (consequence of Appendix A.6 Theorem 1):
under the hypotheses of `tmle_asymptotically_linear`,
$\sqrt{n} (\Psi_I(P_n^*) - \Psi_I(P_0)) \xrightarrow{d}
\mathcal{N}(0, E_{P_0}[D^*_{\Phi_I}(P_0)^2])$. -/
theorem tmle_asymptotically_normal {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀ : IsObservedDist P₀) (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_ident : ∀ i, IdentDistrib (B i) (B 0) μ μ)
    (hB_law : ∀ (b : ObservedHistory K), (μ {ω | B 0 ω = b}).toReal = P₀ b)
    (Pstar : ℕ → Ω → ObservedHistory K → ℝ)
    (hpsi_meas : ∀ n, AEMeasurable (fun ω ↦ psiLogLinear (Pstar n ω)) μ)
    (hscore : IsLittleOPInvSqrt μ
      (fun n ω ↦ observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))))
    (hrate : ∀ b : ObservedHistory K,
      IsLittleOPInvFourthRoot μ (fun n ω ↦ Pstar n ω b - P₀ b)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (psiLogLinear (Pstar n ω) - psiLogLinear P₀))
      atTop (fun x : ℝ ↦ x) (fun _ ↦ μ)
      (gaussianReal 0 (observedExpectation P₀ (fun b ↦ eifLogLinear P₀ b ^ 2)).toNNReal) := by
  have hB_law_all : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b := fun i b ↦ by
    have hms : MeasurableSet ({b} : Set (ObservedHistory K)) := MeasurableSet.singleton b
    have heq := (hB_ident i).measure_mem_eq hms
    simpa [Set.preimage] using (congrArg ENNReal.toReal heq).trans (hB_law b)
  have hD₀_zero := observedExpectation_eifLogLinear hK hP₀ hP₀_pos
  have hal := tmle_asymptotically_linear hK hP₀ hP₀_pos hB_meas hB_indep hB_law_all Pstar
    hscore hrate
  rw [hD₀_zero] at hal
  simp only [sub_zero] at hal
  exact tendstoInDistribution_sqrt_mul_of_asymptotically_linear hB_meas hB_indep hB_ident hB_law
    (eifLogLinear P₀) hD₀_zero (fun n ω ↦ psiLogLinear (Pstar n ω)) hpsi_meas
    (psiLogLinear P₀) hal

end TMLEAsymptoticEfficiency

end Papers.arxiv_2105_05373
