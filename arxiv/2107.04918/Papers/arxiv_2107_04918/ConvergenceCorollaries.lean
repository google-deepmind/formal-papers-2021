module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04918.MainConvergence

/-!
# Convergence Corollaries for Positive Tolerances and Fixed Sampling Radius

Formalizes Corollaries `cor:convergence1` and `cor:convergence2` (lines 1670–1780) of Burke
and Lin (`arXiv:2107.04918`):

1. **Positive tolerances (`cor:convergence1`, `gs_convergence_pos_tol_ae`)**: when
   `0 < ε_{opt}` and `0 < ν_{opt}`, with probability 1 the GS Algorithm does not terminate in
   line `(ii)`, and either terminates at line `(iv)` with
   `dist(0 | conv(∂_C^{ε_{opt}} f(x^{k_0}))) ≤ ν_{opt}`, drives `f(x^k) ↓ -∞`, or maintains
   `0 < ν̄ := inf_k ν_k` and converges to a point `x̄` violating one of the three regularity
   conditions in `(11)` (note: when `ε_0 > ε_{opt} > 0`, finitely many initial null steps can
   reduce `ν_k` below `ν_{opt}` while `ε_k > ε_{opt}`, so `0 < ν̄` is the sharp lower bound).
2. **Fixed sampling radius (`cor:convergence2`, `gs_convergence_fixed_radius_ae`)**: when
   `ν_{opt} = ν_0 = 0`, `ε_{opt} = ε_0 > 0`, `θ_ν = 0`, and `θ_ε = 1`, with probability 1
   every step is an Armijo step (`J = ℕ` unless finite termination occurs) and either finite
   termination occurs with `∇f(x^{k_0}) = 0` or `g^{k_0} = 0`, `f(x^k) ↓ -∞`,
   `inf_{k ∈ J} ‖g^k‖ > 0` with `x^k → x̄` violating `(11)`, or `inf_{k ∈ J} ‖g^k‖ = 0` with every
   cluster point `x̄` satisfying `0 ∈ ⋂_{δ > 0} G_{ε_{opt} + δ}(x̄)`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise ENNReal NNReal

namespace Papers.arxiv_2107_04918

section ConvergenceCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma gradient_mem_innerErealClarkeSubdiff_coe {f : H → ℝ} {y : H}
    (hf_cont : Continuous f) (hf : DifferentiableAt ℝ f y) :
    gradient f y ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) y := by
  have hlsc := isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ y)
    hf_cont.continuousOn
  have hfr : gradient f y ∈
      VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) y := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    have hgrad := Asymptotics.isLittleO_iff.1 hf.hasGradientAt.hasFDerivAt.isLittleO
    intro c hc
    filter_upwards [hgrad hc] with z hz
    rw [Real.norm_eq_abs] at hz
    change |f z - f y - ⟪gradient f y, z - y⟫_ℝ| ≤ c * ‖z - y‖ at hz
    simp only [EReal.coe_sub, EReal.toReal_coe, innerSL_apply_apply]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsub := neg_le_abs (f z - f y - ⟪gradient f y, z - y⟫_ℝ)
    linarith
  have hlim := VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ hfr
  have h0 : (0 : H) ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) y := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
    exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
      ⟨innerSL ℝ (gradient f y), VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hlim⟩
  rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hlsc]
  simpa using subset_closure (Set.add_mem_add (subset_convexHull ℝ _ hlim)
    (subset_convexHull ℝ _ h0))

private lemma term_step_mem_conv_epsClarkeSubdiff [MeasureSpace H]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D) {P : GSParams H}
    (r : GSRun f D P) {k₀ : ℕ} (hk₀_act : k₀ ∈ r.active)
    (hsamp_D : ∀ i, r.sample k₀ i ∈ D)
    (hterm : gradient f (r.x k₀) = 0 ∨ (‖r.g k₀‖ ≤ P.nuOpt ∧ r.eps k₀ ≤ P.epsOpt)) :
    Metric.infDist 0 (convexHull ℝ (epsClarkeSubdiff f P.epsOpt (r.x k₀))) ≤ P.nuOpt := by
  rcases hterm with hgrad0 | ⟨hg_le, heps_le⟩
  · have h0_eps : (0 : H) ∈ epsClarkeSubdiff f P.epsOpt (r.x k₀) := by
      refine ⟨r.x k₀, Metric.mem_closedBall_self P.hepsOpt, ?_⟩
      rw [← hgrad0]
      exact gradient_mem_innerErealClarkeSubdiff_coe hH.continuous_f
        (hH.differentiableAt (r.x_mem_D k₀ hk₀_act))
    rw [Metric.infDist_zero_of_mem (subset_convexHull ℝ _ h0_eps)]
    exact P.hnuOpt
  · have hg_mem : r.g k₀ ∈ convexHull ℝ (epsClarkeSubdiff f P.epsOpt (r.x k₀)) := by
      rw [r.hg_def k₀ hk₀_act]
      let S_k : Set H :=
        insert (gradient f (r.x k₀)) (range (fun i ↦ gradient f (r.sample k₀ i)))
      have hS_ne : S_k.Nonempty := ⟨gradient f (r.x k₀), mem_insert _ _⟩
      have hS_cl : IsClosed (convexHull ℝ S_k) :=
        (((Set.finite_range (fun i : Fin P.m ↦ gradient f (r.sample k₀ i))).insert
          (gradient f (r.x k₀))).isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hS_sub : convexHull ℝ S_k ⊆ convexHull ℝ (epsClarkeSubdiff f P.epsOpt (r.x k₀)) := by
        refine convexHull_mono ?_
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact ⟨r.x k₀, Metric.mem_closedBall_self P.hepsOpt,
            gradient_mem_innerErealClarkeSubdiff_coe hH.continuous_f
              (hH.differentiableAt (r.x_mem_D k₀ hk₀_act))⟩
        · have hb : r.sample k₀ i ∈ Metric.closedBall (r.x k₀) P.epsOpt :=
            Metric.closedBall_subset_closedBall heps_le (r.hsample_ball k₀ i hk₀_act)
          exact ⟨r.sample k₀ i, hb,
            gradient_mem_innerErealClarkeSubdiff_coe hH.continuous_f
              (hH.differentiableAt (hsamp_D i))⟩
      exact hS_sub (projConvex_mem hS_cl (convex_convexHull ℝ S_k) hS_ne.convexHull 0)
    calc Metric.infDist 0 (convexHull ℝ (epsClarkeSubdiff f P.epsOpt (r.x k₀)))
          ≤ dist (0 : H) (r.g k₀) := Metric.infDist_le_dist_of_mem hg_mem
      _ = ‖r.g k₀‖ := dist_zero_left _
      _ ≤ P.nuOpt := hg_le

private lemma tendsto_zero_of_infinitely_many_mul_shrink' {u : ℕ → ℝ} {θ : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu_anti : Antitone u)
    (hθ_pos : 0 ≤ θ) (hθ_lt : θ < 1)
    (hfreq : ∃ᶠ k in atTop, u (k + 1) = θ * u k) :
    Tendsto u atTop (𝓝 0) := by
  have hbdd : BddBelow (range u) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hu_nn k⟩
  have hlim := tendsto_atTop_ciInf hu_anti hbdd
  let L : ℝ := ⨅ k, u k
  have hL_nn : 0 ≤ L := le_ciInf hu_nn
  have hL_le (k : ℕ) : L ≤ u k := ciInf_le hbdd k
  by_cases hL0 : L = 0
  · simpa [L, hL0] using hlim
  · exfalso
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    have hmax_pos : 0 < max θ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hmax_lt : max θ (1 / 2) < 1 := max_lt hθ_lt (by norm_num)
    have hev_lt : ∀ᶠ k in atTop, u k < L / max θ (1 / 2) := by
      have hgt : L < L / max θ (1 / 2) := (lt_div_iff₀ hmax_pos).2 (by nlinarith)
      exact hlim.eventually (Iio_mem_nhds hgt)
    obtain ⟨k, hku_lt, hk_shrink⟩ := (hev_lt.and_frequently hfreq).exists
    have h1 : L ≤ u (k + 1) := hL_le (k + 1)
    have h2 : θ * u k ≤ max θ (1 / 2) * (L / max θ (1 / 2)) :=
      mul_le_mul (le_max_left _ _) hku_lt.le (hu_nn k) hmax_pos.le
    have h3 : max θ (1 / 2) * (L / max θ (1 / 2)) = L := mul_div_cancel₀ _ hmax_pos.ne'
    have hlt_strict : θ * u k < L := by
      rcases eq_or_lt_of_le hθ_pos with rfl | hθ_p
      · simp [hL_pos]
      · have h2' : θ * u k < θ * (L / max θ (1 / 2)) := mul_lt_mul_of_pos_left hku_lt hθ_p
        have h3' : θ * (L / max θ (1 / 2)) ≤ max θ (1 / 2) * (L / max θ (1 / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hL_nn hmax_pos.le)
        linarith
    linarith

/-- **Corollary `cor:convergence1`** (Convergence: `0 < ε_{opt}`, `0 < ν_{opt}`, lines 1670–1705):
suppose `f : H → ℝ` satisfies `\mathcal{H}` and is absolutely continuous on line segments, and let
`R` be an adapted GS run with `0 < ε_{opt} ≤ ε_0`, `0 < ν_{opt} ≤ ν_0`, and `θ_ε, θ_ν ∈ (0, 1)`.
Then with probability 1, the algorithm does not terminate in line `(ii)` and one of `(a)`, `(b)`,
or `(c)` must occur. -/
theorem gs_convergence_pos_tol_ae [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_ac : IsACOnSegmentsOn f univ)
    {P : GSParams H} (hP_eps : 0 < P.epsOpt) (hP_nu : 0 < P.nuOpt)
    (hP_thetaEps : P.thetaEps ∈ Ioo (0 : ℝ) 1)
    (hP_thetaNu : P.thetaNu ∈ Ioo (0 : ℝ) 1)
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R) :
    ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m),
      (∀ k i, k ∈ (R ω).active → (R ω).sample k i ∈ D) ∧
      ((∃ k₀ : ℕ, k₀ ∈ (R ω).active ∧
          Metric.infDist 0 (convexHull ℝ (epsClarkeSubdiff f P.epsOpt ((R ω).x k₀))) ≤ P.nuOpt ∧
          k₀ + 1 ∉ (R ω).active) ∨
       ((∀ k, k ∈ (R ω).active) ∧ Antitone (fun k ↦ f ((R ω).x k)) ∧
         Tendsto (fun k ↦ f ((R ω).x k)) atTop atBot) ∨
       ((∀ k, k ∈ (R ω).active) ∧ (∃ nubar > 0, ∀ k, nubar ≤ (R ω).nu k) ∧
         ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
           (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
            (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
            -projConvex
              (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
              interior (polarSet
                (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))))) := by
  filter_upwards [ae_good_gs_sample_path hH hR] with ω hgood
  set r := R ω
  refine ⟨hgood.1, ?_⟩
  by_cases hall_act : ∀ k : ℕ, k ∈ r.active
  · right
    have hf_step (k : ℕ) :
        f (r.x (k + 1)) ≤ f (r.x k) - P.beta * r.t k * ‖r.g k‖ ∧
        ‖r.x (k + 1) - r.x k‖ ≤ 2 * r.t k ∧ 0 ≤ r.t k :=
      r.descent_and_step_bound k (hall_act (k + 1))
    have hf_anti : Antitone (fun k ↦ f (r.x k)) := antitone_nat_of_succ_le fun k ↦ by
      obtain ⟨hdec, _, ht_nn⟩ := hf_step k
      have hnonneg : 0 ≤ P.beta * r.t k * ‖r.g k‖ :=
        mul_nonneg (mul_nonneg P.hbeta.1.le ht_nn) (norm_nonneg _)
      linarith
    by_cases hbdd : BddBelow (range (fun k ↦ f (r.x k)))
    · right
      have hfin_null : ¬ ∃ᶠ k in atTop, ‖r.g k‖ ≤ r.nu k := by
        intro hfreq_null
        have hnu0 := tendsto_zero_of_infinitely_many_mul_shrink'
          (fun k ↦ r.nu_nonneg k (hall_act k))
          (antitone_nat_of_succ_le fun k ↦ r.nu_antitone k (hall_act (k + 1)))
          hP_thetaNu.1.le hP_thetaNu.2
          (hfreq_null.mono fun k hk ↦ (r.hstep_null k (hall_act (k + 1)) hk).1)
        have heps0 := tendsto_zero_of_infinitely_many_mul_shrink'
          (fun k ↦ (r.eps_pos k (hall_act k)).le)
          (antitone_nat_of_succ_le fun k ↦ r.eps_antitone k (hall_act (k + 1)))
          hP_thetaEps.1.le hP_thetaEps.2
          (hfreq_null.mono fun k hk ↦ (r.hstep_null k (hall_act (k + 1)) hk).2.1)
        obtain ⟨k, ⟨hnu_lt, heps_lt⟩, hgk_le⟩ :=
          (((hnu0.eventually (Iio_mem_nhds hP_nu)).and
            (heps0.eventually (Iio_mem_nhds hP_eps))).and_frequently hfreq_null).exists
        have hcond := (r.hactive_succ k).1 (hall_act (k + 1))
        exact hcond.2.2 (Or.inr ⟨hgk_le.trans hnu_lt.le, heps_lt.le⟩)
      rw [Filter.not_frequently, eventually_atTop] at hfin_null
      obtain ⟨K₀, hK₀⟩ := hfin_null
      push Not at hK₀
      have hnu_pos_all : ∀ k, 0 < r.nu k := by
        intro k
        induction k with
        | zero => rw [r.hnu0]; exact lt_of_lt_of_le hP_nu P.hnu0
        | succ k ih =>
          by_cases hle : ‖r.g k‖ ≤ r.nu k
          · rw [(r.hstep_null k (hall_act (k + 1)) hle).1]
            exact mul_pos hP_thetaNu.1 ih
          · push Not at hle
            rw [(r.hstep_armijo k (hall_act (k + 1)) hle).1]
            exact ih
      let nubar : ℝ := r.nu K₀
      have hnubar_pos : 0 < nubar := hnu_pos_all K₀
      have hnubar_le : ∀ k, nubar ≤ r.nu k := by
        intro k
        by_cases hk : k ≤ K₀
        · exact (antitone_nat_of_succ_le fun m ↦ r.nu_antitone m (hall_act (m + 1))) hk
        · push Not at hk
          have hconst : ∀ m ≥ K₀, r.nu m = r.nu K₀ := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => rfl
            | succ m hm ihm =>
              rw [(r.hstep_armijo m (hall_act (m + 1)) (hK₀ m hm)).1, ihm]
          rw [hconst k hk.le]
      let epsMin : ℝ := r.eps K₀
      have hepsMin_pos : 0 < epsMin := r.eps_pos K₀ (hall_act K₀)
      have hepsMin_le0 : epsMin ≤ P.eps0 := r.eps_le_eps0 K₀ (hall_act K₀)
      have hepsMin_all : ∀ k, epsMin ≤ r.eps k := by
        intro k
        by_cases hk : k ≤ K₀
        · exact (antitone_nat_of_succ_le fun m ↦ r.eps_antitone m (hall_act (m + 1))) hk
        · push Not at hk
          have hconst : ∀ m ≥ K₀, r.eps m = r.eps K₀ := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => rfl
            | succ m hm ihm =>
              rw [(r.hstep_armijo m (hall_act (m + 1)) (hK₀ m hm)).2.1, ihm]
          rw [hconst k hk.le]
      obtain ⟨xbar, hx_lim, hsing⟩ := gs_armijo_tail_converges_to_singular
        hH hf_ac R hgood hall_act hbdd hnubar_pos hepsMin_pos hepsMin_le0
        hK₀ (fun k hk ↦ (hnubar_le k).trans (hK₀ k hk).le) hepsMin_all
      exact ⟨hall_act, ⟨nubar, hnubar_pos, hnubar_le⟩, xbar, hx_lim, hsing⟩
    · left
      refine ⟨hall_act, hf_anti, tendsto_atBot.2 fun b ↦ ?_⟩
      obtain ⟨_, ⟨N, rfl⟩, hy_lt⟩ := not_bddBelow_iff.1 hbdd b
      exact eventually_atTop.2 ⟨N, fun n hn ↦ (hf_anti hn).trans hy_lt.le⟩
  · push Not at hall_act
    classical
    let k₁ : ℕ := Nat.find hall_act
    have hk₁_not : k₁ ∉ r.active := Nat.find_spec hall_act
    have hk₁_pos : 0 < k₁ := by
      by_contra h0
      have hk₁_eq : k₁ = 0 := by omega
      exact hk₁_not (hk₁_eq ▸ r.hactive0)
    let k₀ : ℕ := k₁ - 1
    have hk₀_succ : k₀ + 1 = k₁ := by omega
    have hk₀_act : k₀ ∈ r.active := by
      by_contra hnot
      exact Nat.find_min hall_act (by omega) hnot
    have hk₀_not_succ : k₀ + 1 ∉ r.active := by rwa [hk₀_succ]
    have hterm : gradient f (r.x k₀) = 0 ∨ (‖r.g k₀‖ ≤ P.nuOpt ∧ r.eps k₀ ≤ P.epsOpt) := by
      by_contra hnot; push Not at hnot
      exact hk₀_not_succ ((r.hactive_succ k₀).2 ⟨hk₀_act, fun i ↦ hgood.1 k₀ i hk₀_act, fun h ↦ by
        rcases h with h1 | h2
        · exact hnot.1 h1
        · exact not_le_of_gt (hnot.2 h2.1) h2.2⟩)
    exact Or.inl ⟨k₀, hk₀_act,
      term_step_mem_conv_epsClarkeSubdiff hH r hk₀_act (fun i ↦ hgood.1 k₀ i hk₀_act) hterm,
      hk₀_not_succ⟩

/-- **Corollary `cor:convergence2`** (Convergence: `0 < ε_{opt} = ε_0`, `0 = ν_{opt} = ν_0`,
lines 1722–1780): suppose `f : H → ℝ` satisfies `\mathcal{H}` and is absolutely continuous on line
segments, and let `R` be an adapted GS run with `ν_{opt} = ν_0 = 0`, `ε_{opt} = ε_0 > 0`,
`θ_ν = 0`, and `θ_ε = 1`. Then with probability 1, the algorithm does not terminate in line `(ii)`
and one of `(a)`, `(b)`, `(c)`, or `(d)` must occur (where in `(d)`, every cluster point `x̄`
satisfies both `0 ∈ ⋂_{δ > 0} G_{ε_{opt} + δ}(x̄)` and violation of `(11)`, which implies
`0 ∈ ∂_C f(x̄)` whenever `f` is locally Lipschitz). -/
theorem gs_convergence_fixed_radius_ae [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_ac : IsACOnSegmentsOn f univ)
    {P : GSParams H} (hP_nuOpt : P.nuOpt = 0) (hP_nu0 : P.nu0 = 0)
    (hP_epsOpt : 0 < P.epsOpt) (hP_eps0 : P.eps0 = P.epsOpt)
    (hP_thetaNu : P.thetaNu = 0) (hP_thetaEps : P.thetaEps = 1)
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R) :
    ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m),
      (∀ k i, k ∈ (R ω).active → (R ω).sample k i ∈ D) ∧
      ((∃ k₀ : ℕ, k₀ ∈ (R ω).active ∧
          (gradient f ((R ω).x k₀) = 0 ∨ (R ω).g k₀ = 0) ∧
          (0 : H) ∈ convexHull ℝ (epsClarkeSubdiff f P.epsOpt ((R ω).x k₀)) ∧
          k₀ + 1 ∉ (R ω).active) ∨
       ((∀ k, k ∈ (R ω).active) ∧ Antitone (fun k ↦ f ((R ω).x k)) ∧
         Tendsto (fun k ↦ f ((R ω).x k)) atTop atBot) ∨
       ((∀ k, k ∈ (R ω).active) ∧ (∀ k, (R ω).x (k + 1) ≠ (R ω).x k) ∧
         (∃ nubar > 0, ∀ k, nubar ≤ ‖(R ω).g k‖) ∧
         ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
           (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
            (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
            -projConvex
              (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
              interior (polarSet
                (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)))) ∨
       ((∀ k, k ∈ (R ω).active) ∧ (∀ k, (R ω).x (k + 1) ≠ (R ω).x k) ∧
         (¬ ∃ nubar > 0, ∀ k, nubar ≤ ‖(R ω).g k‖) ∧
         ∀ xbar : H, MapClusterPt xbar atTop (R ω).x →
           (0 : H) ∈ ⋂ δ > 0, gradHull f D (P.epsOpt + δ) xbar ∧
           (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
            (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
            -projConvex
              (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
              interior (polarSet
                (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))) ∧
           (LocallyLipschitz f →
             (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff
               (fun z ↦ (f z : EReal)) xbar))) := by
  filter_upwards [ae_good_gs_sample_path hH hR] with ω hgood
  set r := R ω
  refine ⟨hgood.1, ?_⟩
  by_cases hall_act : ∀ k : ℕ, k ∈ r.active
  · right
    have hnu_zero : ∀ k, r.nu k = 0 := by
      intro k
      induction k with
      | zero => rw [r.hnu0, hP_nu0]
      | succ k ih =>
        by_cases hle : ‖r.g k‖ ≤ r.nu k
        · rw [(r.hstep_null k (hall_act (k + 1)) hle).1, hP_thetaNu, zero_mul]
        · push Not at hle
          rw [(r.hstep_armijo k (hall_act (k + 1)) hle).1, ih]
    have heps_eq : ∀ k, r.eps k = P.epsOpt := by
      intro k
      induction k with
      | zero => rw [r.heps0, hP_eps0]
      | succ k ih =>
        by_cases hle : ‖r.g k‖ ≤ r.nu k
        · rw [(r.hstep_null k (hall_act (k + 1)) hle).2.1, hP_thetaEps, one_mul, ih]
        · push Not at hle
          rw [(r.hstep_armijo k (hall_act (k + 1)) hle).2.1, ih]
    have hg_ne : ∀ k, r.g k ≠ 0 := by
      intro k hg0
      have hcond := (r.hactive_succ k).1 (hall_act (k + 1))
      exact hcond.2.2 (Or.inr ⟨by simp [hg0, hP_nuOpt], by rw [heps_eq k]⟩)
    have harmijo_all : ∀ k, r.nu k < ‖r.g k‖ := fun k ↦ by
      rw [hnu_zero k]
      exact norm_pos_iff.2 (hg_ne k)
    have hJ_all : ∀ k, r.x (k + 1) ≠ r.x k := by
      intro k hxeq
      have hstep := r.hstep_armijo k (hall_act (k + 1)) (harmijo_all k)
      obtain ⟨j, htj, _, _⟩ := hstep.2.2.1
      have hdec := hstep.2.2.2.2.2.1
      rw [hxeq] at hdec
      have hpos : 0 < P.beta * r.t k * ‖r.g k‖ := by
        rw [htj]
        exact mul_pos (mul_pos P.hbeta.1 (pow_pos P.hgamma.1 j)) (norm_pos_iff.2 (hg_ne k))
      linarith
    have hf_step (k : ℕ) :
        f (r.x (k + 1)) ≤ f (r.x k) - P.beta * r.t k * ‖r.g k‖ ∧
        ‖r.x (k + 1) - r.x k‖ ≤ 2 * r.t k ∧ 0 ≤ r.t k :=
      r.descent_and_step_bound k (hall_act (k + 1))
    have hf_anti : Antitone (fun k ↦ f (r.x k)) := antitone_nat_of_succ_le fun k ↦ by
      obtain ⟨hdec, _, ht_nn⟩ := hf_step k
      have hnonneg : 0 ≤ P.beta * r.t k * ‖r.g k‖ :=
        mul_nonneg (mul_nonneg P.hbeta.1.le ht_nn) (norm_nonneg _)
      linarith
    by_cases hbdd : BddBelow (range (fun k ↦ f (r.x k)))
    · right
      by_cases hinf_pos : ∃ nubar > 0, ∀ k, nubar ≤ ‖r.g k‖
      · left
        obtain ⟨nubar, hnubar_pos, hnubar_le⟩ := hinf_pos
        obtain ⟨xbar, hx_lim, hsing⟩ := gs_armijo_tail_converges_to_singular (K₀ := 0)
          hH hf_ac R hgood hall_act hbdd hnubar_pos hP_epsOpt hP_eps0.ge
          (fun k _ ↦ harmijo_all k) (fun k _ ↦ hnubar_le k) (fun k ↦ (heps_eq k).ge)
        exact ⟨hall_act, hJ_all, ⟨nubar, hnubar_pos, hnubar_le⟩, xbar, hx_lim, hsing⟩
      · right
        refine ⟨hall_act, hJ_all, hinf_pos, fun xbar hxbar ↦ ?_⟩
        obtain ⟨φ, hφ, hx_sub, hg_sub⟩ := gs_cluster_point_has_zero_g_subseq r hall_act hbdd
          hxbar (fun bnu₀ hbnu₀_pos N₀ hbnu₀_prop hx_conv ↦ by
            obtain ⟨K, hK⟩ := eventually_atTop.1
              (hx_conv.eventually (Metric.ball_mem_nhds xbar hbnu₀_pos))
            let K₁ := max N₀ K
            let S_init := Finset.range (K₁ + 1)
            have hS_ne : S_init.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K₁)⟩
            let b_init : ℝ := S_init.inf' hS_ne (fun k ↦ ‖r.g k‖)
            have hb_init_pos : 0 < b_init := by
              rw [Finset.lt_inf'_iff]; intro k _
              exact norm_pos_iff.2 (hg_ne k)
            refine hinf_pos ⟨min bnu₀ b_init, lt_min hbnu₀_pos hb_init_pos, fun k ↦ ?_⟩
            by_cases hk : k ≤ K₁
            · have hk_mem : k ∈ S_init := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
              exact (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ ‖r.g j‖) hk_mem)
            · push Not at hk
              have hk_ge_K : K ≤ k := (le_max_right N₀ K).trans hk.le
              have hk_ge_N₀ : N₀ ≤ k := (le_max_left N₀ K).trans hk.le
              have hb := Metric.mem_ball.1 (hK k hk_ge_K)
              rw [dist_eq_norm] at hb
              exact (min_le_left _ _).trans (hbnu₀_prop k hk_ge_N₀ hb.le).le)
        have hmem_inter : (0 : H) ∈ ⋂ δ > 0, gradHull f D (P.epsOpt + δ) xbar := by
          rw [mem_iInter₂]
          intro δ hδ
          have hclose : IsClosed (gradHull f D (P.epsOpt + δ) xbar) :=
            isClosed_gradHull f D (P.epsOpt + δ) xbar
          refine hclose.mem_of_tendsto hg_sub ?_
          filter_upwards [hx_sub.eventually (Metric.ball_mem_nhds xbar hδ)] with m hxm
          rw [dist_eq_norm] at hxm
          rw [r.hg_def (φ m) (hall_act (φ m))]
          let S_m : Set H :=
            insert (gradient f (r.x (φ m))) (range (fun i ↦ gradient f (r.sample (φ m) i)))
          have hS_ne : S_m.Nonempty := ⟨gradient f (r.x (φ m)), mem_insert _ _⟩
          have hS_cl : IsClosed (convexHull ℝ S_m) :=
            (((Set.finite_range (fun i : Fin P.m ↦ gradient f (r.sample (φ m) i))).insert
              (gradient f (r.x (φ m)))).isCompact_convexHull (𝕜 := ℝ)).isClosed
          have hS_sub : convexHull ℝ S_m ⊆ gradHull f D (P.epsOpt + δ) xbar := by
            refine convexHull_min ?_ (convex_gradHull f D (P.epsOpt + δ) xbar)
            rintro _ (rfl | ⟨i, rfl⟩)
            · have hb : r.x (φ m) ∈ Metric.ball xbar (P.epsOpt + δ) := by
                rw [Metric.mem_ball, dist_eq_norm]; linarith
              exact gradient_mem_gradHull f D hb (r.x_mem_D (φ m) (hall_act (φ m)))
            · have hb_s := Metric.mem_closedBall.1 (r.hsample_ball (φ m) i (hall_act (φ m)))
              rw [dist_eq_norm, heps_eq (φ m)] at hb_s
              have hb : r.sample (φ m) i ∈ Metric.ball xbar (P.epsOpt + δ) := by
                rw [Metric.mem_ball, dist_eq_norm]
                calc ‖r.sample (φ m) i - xbar‖
                      ≤ ‖r.sample (φ m) i - r.x (φ m)‖ + ‖r.x (φ m) - xbar‖ := by
                        simpa [sub_add_sub_cancel] using
                          norm_add_le (r.sample (φ m) i - r.x (φ m)) (r.x (φ m) - xbar)
                  _ < P.epsOpt + δ := add_lt_add_of_le_of_lt hb_s hxm
              exact gradient_mem_gradHull f D hb (hgood.1 (φ m) i (hall_act (φ m)))
          exact hS_sub (projConvex_mem hS_cl (convex_convexHull ℝ S_m) hS_ne.convexHull 0)
        have hfail_reg :
            VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
            (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
            -projConvex
              (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
              interior (polarSet
                (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)) := by
          by_contra hreg; push Not at hreg
          obtain ⟨hne_c, hzero_not_c, hint_c⟩ := hreg
          obtain ⟨η, hη, hstep_ins⟩ := exists_stepsize_lower_bound_insert hH hf_ac P.hm
            P.hbeta P.hgamma hzero_not_c hne_c hint_c
          obtain ⟨η₀, hη₀, hgrad_del⟩ := exists_gradHull_delta_of_radius hH hf_ac
            hzero_not_c hne_c hint_c P.hbeta
          let ε : ℝ := min (min η η₀) (P.epsOpt / 4)
          have hε_pos : 0 < ε := lt_min (lt_min hη hη₀) (by positivity)
          have hε_eta : ε ∈ Ioc 0 η := ⟨hε_pos, (min_le_left _ _).trans (min_le_left _ _)⟩
          have hε_eta0 : ε ∈ Ioc 0 η₀ := ⟨hε_pos, (min_le_left _ _).trans (min_le_right _ _)⟩
          obtain ⟨_, _, hzero_not_ε, _⟩ := hgrad_del ε hε_eta0
          obtain ⟨δ, _, τ, hτ_mem, Vbar, hV_open, ⟨y₀, hy₀_V⟩, hy_xbarD, hstep_V⟩ :=
            hstep_ins ε hε_eta
          have hy₀_near : ∀ i, ‖y₀ i - xbar‖ < P.epsOpt / 4 := fun i ↦ by
            have hb := Metric.mem_ball.1 (hy_xbarD y₀ hy₀_V i).1
            rw [dist_eq_norm] at hb
            exact hb.trans_le (min_le_right _ _)
          have hfreq_visit := hgood.2 hP_epsOpt hP_eps0.ge hτ_mem.1 hV_open
            ⟨y₀, hy₀_V, hy₀_near⟩ hall_act ⟨0, fun k _ ↦ (heps_eq k).ge⟩ hxbar
          have hm_pos : 0 < P.m := Nat.lt_of_lt_of_le (Nat.succ_pos _) P.hm
          have hGH_ne : (gradHull f D ε xbar).Nonempty :=
            ⟨gradient f (y₀ ⟨0, hm_pos⟩), gradient_mem_gradHull f D
              (hy_xbarD y₀ hy₀_V ⟨0, hm_pos⟩).1 (hy_xbarD y₀ hy₀_V ⟨0, hm_pos⟩).2⟩
          have hGH_cl : IsClosed (gradHull f D ε xbar) := isClosed_gradHull f D ε xbar
          have hinf_pos : 0 < Metric.infDist 0 (gradHull f D ε xbar) := by
            rw [← dist_projConvex_eq_infDist hGH_cl (convex_gradHull f D ε xbar) hGH_ne 0, dist_pos]
            intro h0_eq
            apply hzero_not_ε
            rw [h0_eq]
            exact projConvex_mem hGH_cl (convex_gradHull f D ε xbar) hGH_ne 0
          let c_dec : ℝ :=
            P.beta * min 1 (P.gamma * ε / 3) * Metric.infDist 0 (gradHull f D ε xbar)
          have hge_pos : 0 < P.gamma * ε / 3 := div_pos (mul_pos P.hgamma.1 hε_pos) (by norm_num)
          have hc_pos : 0 < c_dec :=
            mul_pos (mul_pos P.hbeta.1 (lt_min zero_lt_one hge_pos)) hinf_pos
          have hdrop : ∀ n : ℕ, ∃ K : ℕ, f (r.x K) ≤ f (r.x 0) - (n : ℝ) * c_dec := by
            intro n
            induction n with
            | zero => exact ⟨0, by simp⟩
            | succ n ih =>
              obtain ⟨K, hK⟩ := ih
              obtain ⟨k, hk_ge, hxk_ball, hsk_V⟩ :=
                ((eventually_ge_atTop K).and_frequently hfreq_visit).exists
              have hxk_ballD : r.x k ∈ Metric.ball xbar τ ∩ D :=
                ⟨hxk_ball, r.x_mem_D k (hall_act k)⟩
              obtain ⟨j₀, hj₀_ge, hj₀_arm⟩ := hstep_V (r.x k) hxk_ballD (r.sample k) hsk_V
              rw [← r.hg_def k (hall_act k)] at hj₀_arm
              obtain ⟨_, _, ⟨j, htj, _, hj_min⟩, _, _, _, _⟩ :=
                r.hstep_armijo k (hall_act (k + 1)) (harmijo_all k)
              have hj_le : j ≤ j₀ := not_lt.1 fun hlt ↦ not_lt_of_ge (hj_min j₀ hlt) hj₀_arm
              have ht_ge : min 1 (P.gamma * ε / 3) ≤ r.t k := by
                refine hj₀_ge.trans ?_
                rw [htj]
                exact pow_le_pow_of_le_one P.hgamma.1.le P.hgamma.2.le hj_le
              have hgk_mem : r.g k ∈ gradHull f D ε xbar := by
                rw [r.hg_def k (hall_act k)]
                let S_k : Set H :=
                  insert (gradient f (r.x k)) (range (fun i ↦ gradient f (r.sample k i)))
                have hS_ne : S_k.Nonempty := ⟨gradient f (r.x k), mem_insert _ _⟩
                have hS_cl : IsClosed (convexHull ℝ S_k) :=
                  (((Set.finite_range (fun i : Fin P.m ↦ gradient f (r.sample k i))).insert
                    (gradient f (r.x k))).isCompact_convexHull (𝕜 := ℝ)).isClosed
                have hS_sub : convexHull ℝ S_k ⊆ gradHull f D ε xbar := by
                  refine convexHull_min ?_ (convex_gradHull f D ε xbar)
                  rintro _ (rfl | ⟨i, rfl⟩)
                  · have htau_lt : τ < ε := hτ_mem.2.trans (by linarith)
                    exact gradient_mem_gradHull f D
                      (Metric.ball_subset_ball htau_lt.le hxk_ball)
                      (r.x_mem_D k (hall_act k))
                  · exact gradient_mem_gradHull f D
                      (hy_xbarD (r.sample k) hsk_V i).1 (hy_xbarD (r.sample k) hsk_V i).2
                exact hS_sub (projConvex_mem hS_cl (convex_convexHull ℝ S_k) hS_ne.convexHull 0)
              have hg_ge : Metric.infDist 0 (gradHull f D ε xbar) ≤ ‖r.g k‖ := by
                simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hgk_mem
              have hc_le : c_dec ≤ P.beta * r.t k * ‖r.g k‖ := by
                dsimp [c_dec]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ht_ge P.hbeta.1.le)
                  hg_ge hinf_pos.le (mul_nonneg P.hbeta.1.le (hf_step k).2.2)
              have hstep_dec : f (r.x (k + 1)) ≤ f (r.x k) - c_dec := by
                linarith [(hf_step k).1]
              have hanti_k : f (r.x k) ≤ f (r.x K) := hf_anti hk_ge
              refine ⟨k + 1, ?_⟩
              push_cast
              linarith
          obtain ⟨fbar, hfbar⟩ := hbdd
          obtain ⟨n, hn⟩ := exists_nat_gt ((f (r.x 0) - fbar) / c_dec)
          obtain ⟨K, hK⟩ := hdrop n
          have hle_bar : fbar ≤ f (r.x K) := hfbar (mem_range_self K)
          have hmul : f (r.x 0) - fbar < (n : ℝ) * c_dec := (div_lt_iff₀ hc_pos).1 hn
          linarith
        exact ⟨hmem_inter, hfail_reg,
          fun hf_lip ↦ LocallyLipschitz.zero_mem_innerErealClarkeSubdiff_of_not_reg
            hH hf_lip hfail_reg⟩
    · left
      refine ⟨hall_act, hf_anti, tendsto_atBot.2 fun b ↦ ?_⟩
      obtain ⟨_, ⟨N, rfl⟩, hy_lt⟩ := not_bddBelow_iff.1 hbdd b
      exact eventually_atTop.2 ⟨N, fun n hn ↦ (hf_anti hn).trans hy_lt.le⟩
  · push Not at hall_act
    classical
    let k₁ : ℕ := Nat.find hall_act
    have hk₁_not : k₁ ∉ r.active := Nat.find_spec hall_act
    have hk₁_pos : 0 < k₁ := by
      by_contra h0
      have hk₁_eq : k₁ = 0 := by omega
      exact hk₁_not (hk₁_eq ▸ r.hactive0)
    let k₀ : ℕ := k₁ - 1
    have hk₀_succ : k₀ + 1 = k₁ := by omega
    have hk₀_act : k₀ ∈ r.active := by
      by_contra hnot
      exact Nat.find_min hall_act (by omega) hnot
    have hk₀_not_succ : k₀ + 1 ∉ r.active := by rwa [hk₀_succ]
    have hterm : gradient f (r.x k₀) = 0 ∨ (‖r.g k₀‖ ≤ P.nuOpt ∧ r.eps k₀ ≤ P.epsOpt) := by
      by_contra hnot; push Not at hnot
      exact hk₀_not_succ ((r.hactive_succ k₀).2 ⟨hk₀_act, fun i ↦ hgood.1 k₀ i hk₀_act, fun h ↦ by
        rcases h with h1 | h2
        · exact hnot.1 h1
        · exact not_le_of_gt (hnot.2 h2.1) h2.2⟩)
    have hterm_or : gradient f (r.x k₀) = 0 ∨ r.g k₀ = 0 := by
      rcases hterm with h1 | ⟨hg_le, _⟩
      · exact Or.inl h1
      · rw [hP_nuOpt] at hg_le
        exact Or.inr (norm_le_zero_iff.1 hg_le)
    have h0_mem : (0 : H) ∈ convexHull ℝ (epsClarkeSubdiff f P.epsOpt (r.x k₀)) := by
      rcases hterm with hgrad0 | ⟨hg_le, heps_le⟩
      · refine subset_convexHull ℝ _ ⟨r.x k₀, Metric.mem_closedBall_self P.hepsOpt, ?_⟩
        rw [← hgrad0]
        exact gradient_mem_innerErealClarkeSubdiff_coe hH.continuous_f
          (hH.differentiableAt (r.x_mem_D k₀ hk₀_act))
      · have hg0 : r.g k₀ = 0 := by rw [hP_nuOpt] at hg_le; exact norm_le_zero_iff.1 hg_le
        rw [← hg0, r.hg_def k₀ hk₀_act]
        let S_k : Set H :=
          insert (gradient f (r.x k₀)) (range (fun i ↦ gradient f (r.sample k₀ i)))
        have hS_ne : S_k.Nonempty := ⟨gradient f (r.x k₀), mem_insert _ _⟩
        have hS_cl : IsClosed (convexHull ℝ S_k) :=
          (((Set.finite_range (fun i : Fin P.m ↦ gradient f (r.sample k₀ i))).insert
            (gradient f (r.x k₀))).isCompact_convexHull (𝕜 := ℝ)).isClosed
        have hS_sub : convexHull ℝ S_k ⊆ convexHull ℝ (epsClarkeSubdiff f P.epsOpt (r.x k₀)) := by
          refine convexHull_mono ?_
          rintro _ (rfl | ⟨i, rfl⟩)
          · exact ⟨r.x k₀, Metric.mem_closedBall_self P.hepsOpt,
              gradient_mem_innerErealClarkeSubdiff_coe hH.continuous_f
                (hH.differentiableAt (r.x_mem_D k₀ hk₀_act))⟩
          · have hb : r.sample k₀ i ∈ Metric.closedBall (r.x k₀) P.epsOpt :=
              Metric.closedBall_subset_closedBall heps_le (r.hsample_ball k₀ i hk₀_act)
            exact ⟨r.sample k₀ i, hb,
              gradient_mem_innerErealClarkeSubdiff_coe hH.continuous_f
                (hH.differentiableAt (hgood.1 k₀ i hk₀_act))⟩
        exact hS_sub (projConvex_mem hS_cl (convex_convexHull ℝ S_k) hS_ne.convexHull 0)
    exact Or.inl ⟨k₀, hk₀_act, hterm_or, h0_mem, hk₀_not_succ⟩

end ConvergenceCorollaries

end Papers.arxiv_2107_04918
