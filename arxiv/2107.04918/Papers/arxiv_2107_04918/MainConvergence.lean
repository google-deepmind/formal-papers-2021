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

public import Papers.arxiv_2107_04918.ConvergenceAnalysis

/-!
# Main Convergence Theorems for the Gradient Sampling Algorithm

Formalizes `thm:convergence`, `cor:convergence1`, and `cor:convergence2` (lines 1517–1780)
of Burke and Lin (`arXiv:2107.04918`):

1. **Full-measure sample-path event**: `GoodGSSamplePath` and `ae_good_gs_sample_path`,
   combining almost-sure non-termination in line `(ii)` with frequent open-box visitation
   for convergent sequences of iterates.
2. **Locally Lipschitz specialization**: `LocallyLipschitz.isACOnSegmentsOn` and
   `LocallyLipschitz.innerErealClarkeSubdiff_nonempty_and_compact`, showing that outcome `(c)`
   cannot occur when `f` is locally Lipschitz.
3. **Deterministic and Almost-Sure Convergence (`thm:convergence`)**: `gs_convergence_deterministic`
   and `gs_convergence_ae` (with `cor:convergence1` and `cor:convergence2` in
   `ConvergenceCorollaries`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise ENNReal NNReal

namespace Papers.arxiv_2107_04918

/-! ### Full-Measure Sample-Path Event and Open-Set Visitation -/

section SamplePathEvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Full-measure sample-path regularity event for an adapted GS run `R`:
1. at every active iteration `k`, all sampled points `(R ω).sample k i` lie in `D`;
2. whenever `R ω` remains active for all `k`, `(R ω).eps k ≥ epsMin > 0` eventually, and
   `(R ω).x k → cbar`, then `(R ω).x k ∈ Metric.ball cbar τ` and `(R ω).sample k ∈ Vbar`
   infinitely often for any `τ > 0` and nonempty open `Vbar` containing a tuple `y₀` with
   `‖y₀ i - cbar‖ < epsMin / 4`. -/
@[expose]
def GoodGSSamplePath
    {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (ω : ℕ → StepSample H P.m) : Prop :=
  (∀ k i, k ∈ (R ω).active → (R ω).sample k i ∈ D) ∧
  ∀ {epsMin : ℝ}, 0 < epsMin → epsMin ≤ P.eps0 →
    ∀ {cbar : H} {τ : ℝ}, 0 < τ →
      ∀ {Vbar : Set (Fin P.m → H)}, IsOpen Vbar →
        (∃ y₀ ∈ Vbar, ∀ i, ‖y₀ i - cbar‖ < epsMin / 4) →
        (∀ k, k ∈ (R ω).active) →
        (∃ K, ∀ k ≥ K, epsMin ≤ (R ω).eps k) →
        MapClusterPt cbar atTop (R ω).x →
        ∃ᶠ k in atTop, (R ω).x k ∈ Metric.ball cbar τ ∧ (R ω).sample k ∈ Vbar

/-- `GoodGSSamplePath R` holds `gsProductMeasure P.m`-almost surely for every adapted GS run. -/
theorem ae_good_gs_sample_path [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D) {P : GSParams H}
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R) :
    ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m), GoodGSSamplePath R ω := by
  obtain ⟨S_dense, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable S_dense := hS_cnt.to_subtype
  have hae_D := ae_forall_active_sample_mem_D hH hR
  let Param := {p : ℚ × ℚ × ℚ × S_dense × (Fin P.m → S_dense) //
    0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ P.eps0 ∧ 0 < (p.2.1 : ℝ) ∧
    (p.2.1 : ℝ) < (p.1 : ℝ) / 4 ∧ 0 < (p.2.2.1 : ℝ) ∧
    ∀ i : Fin P.m, ∃ y₀ ∈ Metric.ball (p.2.2.2.2 i : H) ((p.2.2.1 : ℝ) / 2),
      ‖y₀ - (p.2.2.2.1 : H)‖ < (p.1 : ℝ) / 2}
  have hae_boxes : ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m), ∀ p : Param,
      (∀ k, k ∈ (R ω).active) →
      (∃ K, ∀ k ≥ K, (p.1.1 : ℝ) ≤ (R ω).eps k) →
      (∃ᶠ k in atTop, (R ω).x k ∈ Metric.ball (p.1.2.2.2.1 : H) (p.1.2.1 : ℝ)) →
      ∃ᶠ k in atTop,
        (R ω).x k ∈ Metric.ball (p.1.2.2.2.1 : H) (p.1.2.1 : ℝ) ∧
        ∀ i, (R ω).sample k i ∈ Metric.ball (p.1.2.2.2.2 i : H) (p.1.2.2.1 : ℝ) := by
    rw [ae_all_iff]
    rintro ⟨⟨q_eps, q_τ, q_r, cbar_s, c_s⟩, hq_eps, hq_eps0, hq_τ, hq_τ4, hq_r, hnear⟩
    exact ae_frequently_visit_ball_and_sample hR hq_eps hq_eps0 hq_τ hq_τ4 hq_r hnear
  filter_upwards [hae_D, hae_boxes] with ω hD hboxes
  refine ⟨hD, fun {epsMin} hepsMin heps0 {cbar τ} hτ {Vbar} hV_open
    ⟨y₀, hy₀_V, hy₀_cbar⟩ hall_act hK_eps hx_lim ↦ ?_⟩
  obtain ⟨q_eps, hq_eps_low, hq_eps_high⟩ := exists_rat_btwn (half_lt_self hepsMin)
  have hq_eps_pos : (0 : ℝ) < (q_eps : ℝ) := lt_trans (half_pos hepsMin) hq_eps_low
  have hq_eps0 : (q_eps : ℝ) ≤ P.eps0 := hq_eps_high.le.trans heps0
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hV_open y₀ hy₀_V
  obtain ⟨q_r, hq_r_pos, hq_r_lt⟩ := exists_rat_btwn (half_pos hr₀_pos)
  have hex_c : ∀ i : Fin P.m, ∃ ci : S_dense, dist (ci : H) (y₀ i) < (q_r : ℝ) / 2 := by
    intro i
    obtain ⟨x_d, hx_mem, hx_dist⟩ := hS_dense.exists_dist_lt (y₀ i) (half_pos hq_r_pos)
    exact ⟨⟨x_d, hx_mem⟩, by rwa [dist_comm]⟩
  choose c_s hc_dist using hex_c
  let slack : ℝ := (q_eps : ℝ) / 2 - epsMin / 4
  have hslack_pos : 0 < slack := by dsimp [slack]; linarith
  let τ_cap : ℝ := min (τ / 2) (min ((q_eps : ℝ) / 8) slack)
  have hτ_cap_pos : 0 < τ_cap := lt_min (half_pos hτ) (lt_min (by positivity) hslack_pos)
  obtain ⟨q_τ, hq_τ_pos, hq_τ_lt⟩ := exists_rat_btwn hτ_cap_pos
  obtain ⟨cbar_x, hcbar_mem, hcbar_dist0⟩ := hS_dense.exists_dist_lt cbar (half_pos hq_τ_pos)
  have hcbar_dist : dist cbar_x cbar < (q_τ : ℝ) / 2 := by rwa [dist_comm]
  let cbar_s : S_dense := ⟨cbar_x, hcbar_mem⟩
  have hnear : ∀ i : Fin P.m, ∃ z ∈ Metric.ball (c_s i : H) ((q_r : ℝ) / 2),
      ‖z - (cbar_s : H)‖ < (q_eps : ℝ) / 2 := by
    intro i
    refine ⟨y₀ i, Metric.mem_ball.2 (by rw [dist_comm]; exact hc_dist i), ?_⟩
    have hcbar_norm : ‖cbar - (cbar_s : H)‖ < (q_τ : ℝ) / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hcbar_dist
    have hq_τ_slack : (q_τ : ℝ) < slack :=
      hq_τ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖y₀ i - (cbar_s : H)‖ ≤ ‖y₀ i - cbar‖ + ‖cbar - (cbar_s : H)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y₀ i - cbar) (cbar - (cbar_s : H))
      _ < epsMin / 4 + (q_τ : ℝ) / 2 := add_lt_add (hy₀_cbar i) hcbar_norm
      _ < epsMin / 4 + slack := by linarith
      _ = (q_eps : ℝ) / 2 := by dsimp [slack]; ring
  have hq_τ_4 : (q_τ : ℝ) < (q_eps : ℝ) / 4 := by
    have h1 : (q_τ : ℝ) < (q_eps : ℝ) / 8 :=
      hq_τ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  let p : Param := ⟨(q_eps, q_τ, q_r, cbar_s, c_s),
    hq_eps_pos, hq_eps0, hq_τ_pos, hq_τ_4, hq_r_pos, hnear⟩
  have hfreq_cbar : ∃ᶠ k in atTop, (R ω).x k ∈ Metric.ball (cbar_s : H) (q_τ : ℝ) := by
    have hcbar_in : cbar ∈ Metric.ball (cbar_s : H) (q_τ : ℝ) := by
      rw [Metric.mem_ball, dist_comm]
      exact hcbar_dist.trans (half_lt_self hq_τ_pos)
    exact mapClusterPt_iff_frequently.1 hx_lim _ (Metric.isOpen_ball.mem_nhds hcbar_in)
  obtain ⟨K, hK⟩ := hK_eps
  have hfreq_box := hboxes p hall_act ⟨K, fun k hk ↦ hq_eps_high.le.trans (hK k hk)⟩ hfreq_cbar
  refine hfreq_box.mono fun k ⟨hxk, hsk⟩ ↦ ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hxk ⊢
    have hcbar_norm : ‖(cbar_s : H) - cbar‖ < (q_τ : ℝ) / 2 := by
      rw [← dist_eq_norm]; exact hcbar_dist
    have hq_τ_half : (q_τ : ℝ) < τ / 2 := hq_τ_lt.trans_le (min_le_left _ _)
    calc ‖(R ω).x k - cbar‖ ≤ ‖(R ω).x k - (cbar_s : H)‖ + ‖(cbar_s : H) - cbar‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le ((R ω).x k - (cbar_s : H)) ((cbar_s : H) - cbar)
      _ < (q_τ : ℝ) + (q_τ : ℝ) / 2 := add_lt_add hxk hcbar_norm
      _ < τ := by linarith
  · apply hr₀_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro i
    have hski := Metric.mem_ball.1 (hsk i)
    calc dist ((R ω).sample k i) (y₀ i) ≤ dist ((R ω).sample k i) (c_s i : H) +
          dist (c_s i : H) (y₀ i) := dist_triangle _ _ _
      _ < (q_r : ℝ) + (q_r : ℝ) / 2 := add_lt_add hski (hc_dist i)
      _ < r₀ := by linarith

end SamplePathEvent

/-! ### Locally Lipschitz Specialization and Deterministic Convergence Core -/

section DeterministicConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- Every locally Lipschitz function `f : H → ℝ` is absolutely continuous on every line
segment. -/
theorem LocallyLipschitz.isACOnSegmentsOn {f : H → ℝ} (hf : LocallyLipschitz f) :
    IsACOnSegmentsOn f univ := by
  intro x y _
  let γ : ℝ → H := fun s ↦ x + s • (y - x)
  have hγ_lip : LipschitzWith ‖y - x‖₊ γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    dsimp [γ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      mul_comm, Real.dist_eq]
  have hf_comp : LocallyLipschitz (f ∘ γ) := hf.comp hγ_lip.locallyLipschitz
  have hex_lip : ∃ K : ℝ≥0, LipschitzOnWith K (f ∘ γ) (uIcc 0 1) := by
    choose K U hU_nhds hU_lip using hf_comp
    choose r hr_pos hr_sub using fun t ↦ Metric.mem_nhds_iff.1 (hU_nhds t)
    obtain ⟨s_fin, hs_cov⟩ := isCompact_uIcc.elim_nhds_subcover
      (fun t ↦ Metric.ball t (r t)) (fun t _ ↦ Metric.ball_mem_nhds t (hr_pos t))
    have hs_cov' : uIcc (0 : ℝ) 1 ⊆ ⋃ t : s_fin, Metric.ball t.1 (r t.1) := by
      intro x hx
      obtain ⟨t, ht_s, hx_t⟩ := mem_iUnion₂.1 (hs_cov.2 hx)
      exact mem_iUnion.2 ⟨⟨t, ht_s⟩, hx_t⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := lebesgue_number_lemma_of_metric isCompact_uIcc
      (fun _ : s_fin ↦ Metric.isOpen_ball) hs_cov'
    let Kmax : ℝ≥0 := s_fin.sup K
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstep_lt : 1 / ((N : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hN
      nlinarith
    refine ⟨Kmax, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁]
      exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hle)
    let z (j : ℕ) : ℝ := s₁ + ((j : ℝ) / ((N : ℝ) + 1)) * (s₂ - s₁)
    have hz_mem (j : ℕ) (hj : j ≤ N + 1) : z j ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one] at hs₁ hs₂ ⊢
      have hfrac_nn : 0 ≤ (j : ℝ) / ((N : ℝ) + 1) := by positivity
      have hfrac_le : (j : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hN_pos]; exact_mod_cast hj
      refine ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩
    have hstep_bound (j : ℕ) (hj : j < N + 1) :
        dist ((f ∘ γ) (z (j + 1))) ((f ∘ γ) (z j)) ≤
          (Kmax : ℝ) * (z (j + 1) - z j) := by
      obtain ⟨t, ht_sub⟩ := hδ_ball (z j) (hz_mem j hj.le)
      have hz_diff : z (j + 1) - z j = (s₂ - s₁) / ((N : ℝ) + 1) := by
        dsimp [z]; push_cast; ring
      have hz_nn : 0 ≤ z (j + 1) - z j := by
        rw [hz_diff]; exact div_nonneg (sub_nonneg.2 hle) hN_pos.le
      have hz_lt_δ : dist (z (j + 1)) (z j) < δ := by
        rw [Real.dist_eq, abs_of_nonneg hz_nn, hz_diff]
        rw [uIcc_of_le zero_le_one] at hs₁ hs₂
        exact (div_le_div_of_nonneg_right (by linarith [hs₁.1, hs₂.2]) hN_pos.le).trans_lt hstep_lt
      have hz1_U : z (j + 1) ∈ U t.1 := hr_sub t.1 (ht_sub (Metric.mem_ball.2 hz_lt_δ))
      have hz0_U : z j ∈ U t.1 := hr_sub t.1 (ht_sub (Metric.mem_ball_self hδ_pos))
      have hlip_t := lipschitzOnWith_iff_dist_le_mul.1 (hU_lip t.1) _ hz1_U _ hz0_U
      have hK_le : (K t.1 : ℝ) ≤ (Kmax : ℝ) := NNReal.coe_le_coe.2 (Finset.le_sup t.2)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hz_nn] at hlip_t
      rw [Real.dist_eq]
      exact hlip_t.trans (mul_le_mul_of_nonneg_right hK_le hz_nn)
    have htri : dist ((f ∘ γ) s₂) ((f ∘ γ) s₁) ≤
        ∑ j ∈ Finset.range (N + 1), dist ((f ∘ γ) (z (j + 1))) ((f ∘ γ) (z j)) := by
      have hz0 : z 0 = s₁ := by simp [z]
      have hzN : z (N + 1) = s₂ := by
        dsimp [z]; push_cast; rw [div_self hN_pos.ne']; ring
      rw [← hz0, ← hzN]
      induction (N + 1) with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [dist_triangle ((f ∘ γ) (z (k + 1))) ((f ∘ γ) (z k)) ((f ∘ γ) (z 0))]
    have hsum_z : ∑ j ∈ Finset.range (N + 1), (z (j + 1) - z j) = s₂ - s₁ := by
      have hz0 : z 0 = s₁ := by simp [z]
      have hzN : z (N + 1) = s₂ := by
        dsimp [z]; push_cast; rw [div_self hN_pos.ne']; ring
      rw [Finset.sum_range_sub z (N + 1), hzN, hz0]
    calc dist ((f ∘ γ) s₁) ((f ∘ γ) s₂) = dist ((f ∘ γ) s₂) ((f ∘ γ) s₁) := dist_comm _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), dist ((f ∘ γ) (z (j + 1))) ((f ∘ γ) (z j)) := htri
      _ ≤ ∑ j ∈ Finset.range (N + 1), (Kmax : ℝ) * (z (j + 1) - z j) :=
          Finset.sum_le_sum fun j hj ↦ hstep_bound j (Finset.mem_range.1 hj)
      _ = (Kmax : ℝ) * ∑ j ∈ Finset.range (N + 1), (z (j + 1) - z j) :=
          (Finset.mul_sum _ _ _).symm
      _ = (Kmax : ℝ) * (s₂ - s₁) := by rw [hsum_z]
      _ = (Kmax : ℝ) * dist s₁ s₂ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  obtain ⟨K, hK⟩ := hex_lip
  exact hK.absolutelyContinuousOnInterval

/-- If `f : H → ℝ` is locally Lipschitz and satisfies `\mathcal{H}`, then at every `xbar : H`
its Clarke subdifferential `∂_C f(xbar)` is nonempty and bounded (hence compact). -/
theorem LocallyLipschitz.innerErealClarkeSubdiff_nonempty_and_compact
    [MeasureSpace H] [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D) (hf : LocallyLipschitz f)
    (xbar : H) :
    ∃ L : ℝ≥0,
      (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar).Nonempty ∧
      VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ⊆
        Metric.closedBall (0 : H) L := by
  obtain ⟨L, U, hU_nhds, hL⟩ := hf xbar
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
  have hgrad_bdd : ∀ y ∈ Metric.ball xbar (r / 2) ∩ D, ‖gradient f y‖ ≤ L := by
    intro y ⟨hy_ball, hy_D⟩
    have hy_in : Metric.ball xbar (r / 2) ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy_ball
    have hL_y : LipschitzOnWith L f (Metric.ball xbar (r / 2)) :=
      hL.mono ((Metric.ball_subset_ball (half_le_self hr_pos.le)).trans hr_sub)
    have hfderiv_le : ‖fderiv ℝ f y‖ ≤ L :=
      (hH.differentiableAt hy_D).hasFDerivAt.le_of_lipschitzOn hy_in hL_y
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact hfderiv_le
  have hG_bdd : ∀ {δ : ℝ}, 0 < δ → δ ≤ r / 2 →
      gradHull f D δ xbar ⊆ Metric.closedBall (0 : H) L := by
    intro δ _ hδ_le
    refine Metric.isClosed_closedBall.closure_subset_iff.2 ?_
    refine (convex_closedBall (0 : H) L).convexHull_subset_iff.2 ?_
    rintro _ ⟨y, ⟨hy_ball, hy_D⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hgrad_bdd y ⟨Metric.ball_subset_ball hδ_le hy_ball, hy_D⟩
  have hG_ne : ∀ {δ : ℝ}, 0 < δ → (gradHull f D δ xbar).Nonempty := by
    intro δ hδ
    have hne_ballD : (Metric.ball xbar δ ∩ D).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : Metric.ball xbar δ ⊆ Dᶜ := fun z hz hzD ↦ by
        have : z ∈ (∅ : Set H) := hemp ▸ ⟨hz, hzD⟩
        exact this
      exact (Metric.measure_ball_pos volume xbar hδ).ne' (measure_mono_null hsub hH.ae_mem_D)
    obtain ⟨z₀, hz₀_b, hz₀_D⟩ := hne_ballD
    exact ⟨gradient f z₀, gradient_mem_gradHull f D hz₀_b hz₀_D⟩
  have hD_full : volume (univ \ D) = 0 := by
    simpa [Set.compl_eq_univ_sdiff] using hH.ae_mem_D
  have hpt : IsPointedCone
      (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar) := by
    have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
        (fun z ↦ (f z : EReal)) xbar :=
      isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ xbar)
        hH.continuous_f.continuousOn
    refine ⟨isCone_innerHorizonSubdiff_of_lsc hF_lsc, fun k u hk hu ↦ ?_⟩
    have hu_sub (i : Fin k) : u i ∈ horizonCone (gradHull f D (r / 2) xbar) := by
      have hi_c : u i ∈ innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar :=
        innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc (hu i)
      rw [mem_innerErealClarkeHorizonSubdiff_iff] at hi_c
      rw [mem_horizonCone_iff_exists_seq]
      obtain ⟨_, _, xk, gk, tk, htk_pos, htk_lim, hgk_reg, hxk_lim, _, htg_lim⟩ :=
        VariationalAnalysis.mem_horizonSubdiff_iff.1
          (VariationalAnalysis.mem_innerHorizonSubdiff_iff.1 (hu i))
      have hev : ∀ᶠ n in atTop, Metric.ball (xk n) (r / 4) ⊆ Metric.ball xbar (r / 2) := by
        filter_upwards [hxk_lim.eventually (Metric.ball_mem_nhds xbar (by positivity : 0 < r / 4))]
          with n hn z hz
        rw [dist_eq_norm] at hn
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - xbar‖ ≤ ‖z - xk n‖ + ‖xk n - xbar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - xk n) (xk n - xbar)
          _ < r / 4 + r / 4 := add_lt_add hz hn
          _ = r / 2 := by ring
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine ⟨fun n ↦ (InnerProductSpace.toDual ℝ H).symm (gk (n + N)),
        fun n ↦ tk (n + N), fun n ↦ ?_, fun n ↦ htk_pos (n + N),
        htk_lim.comp (tendsto_add_atTop_nat N), ?_⟩
      · have hn := hN (n + N) (by omega)
        have hreg_vec : (InnerProductSpace.toDual ℝ H).symm (gk (n + N)) ∈
            VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) (xk (n + N)) := by
          rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
          change (InnerProductSpace.toDual ℝ H)
            ((InnerProductSpace.toDual ℝ H).symm (gk (n + N))) ∈ _
          rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
          exact hgk_reg (n + N)
        exact gradHull_subset_of_ball_subset f D hn
          (innerFrechetSubdiff_subset_gradHull (by positivity : 0 < r / 4)
            hH.continuous_f.continuousOn
            (fun _ _ hseg ↦ LocallyLipschitz.isACOnSegmentsOn hf (hseg.trans (subset_univ _)))
            (measure_mono_null (Set.sdiff_subset_sdiff_left (subset_univ _)) hD_full)
            (fun y hy ↦ hH.differentiableAt hy) hreg_vec)
      · have h1 := ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto (innerSL ℝ (u i))).comp
          (htg_lim.comp (tendsto_add_atTop_nat N))
        have h2 : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ (u i)) = u i :=
          (InnerProductSpace.toDual ℝ H).symm_apply_eq.2 (by ext v; simp [innerSL_apply_apply])
        rw [h2] at h1
        simpa [Function.comp_def] using h1
    have hhzn_zero : horizonCone (gradHull f D (r / 2) xbar) = {0} := by
      ext w
      refine ⟨fun hw ↦ ?_, fun hw ↦ by
        rw [mem_singleton_iff.1 hw]
        exact (isCone_horizonCone_of_nonempty (hG_ne (half_pos hr_pos))).1⟩
      rw [mem_horizonCone_iff_exists_seq] at hw
      obtain ⟨y, t, hy, ht, ht0, hty⟩ := hw
      have hnorm_lim : Tendsto (fun n ↦ ‖t n • y n‖) atTop (𝓝 ‖w‖) := hty.norm
      have hle_lim : Tendsto (fun n ↦ t n * L) atTop (𝓝 0) := by
        simpa using ht0.mul tendsto_const_nhds
      have hnorm_le : ‖w‖ ≤ 0 := le_of_tendsto_of_tendsto' hnorm_lim hle_lim fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (ht n).le]
        have hy_L : ‖y n‖ ≤ L := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hG_bdd (half_pos hr_pos) le_rfl (hy n)
        exact mul_le_mul_of_nonneg_left hy_L (ht n).le
      exact mem_singleton_iff.2 (norm_le_zero_iff.1 hnorm_le)
    have hzero_all : ∀ i, u i = 0 := fun i ↦ mem_singleton_iff.1 (hhzn_zero ▸ hu_sub i)
    simp [hzero_all]
  have happrox := innerErealClarkeSubdiff_eq_iInter_gradHull
    isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn (LocallyLipschitz.isACOnSegmentsOn hf)
    hD_full (fun y hy ↦ hH.differentiableAt hy) hpt
  let δ_k (k : ℕ) : ℝ := min (r / 2) (1 / ((k : ℝ) + 1))
  have hδk_pos (k : ℕ) : 0 < δ_k k := lt_min (half_pos hr_pos) (by positivity)
  have hδk_anti : Antitone δ_k := fun a b hab ↦
    min_le_min_left _ (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hcpt : ∀ k : ℕ, IsCompact (gradHull f D (δ_k k) xbar) := fun k ↦
    (isCompact_closedBall (0 : H) L).of_isClosed_subset
      (isClosed_gradHull f D (δ_k k) xbar) (hG_bdd (hδk_pos k) (min_le_left _ _))
  obtain ⟨v₀, hv₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ gradHull f D (δ_k k) xbar)
    (fun k ↦ gradHull_mono_radius f D xbar (hδk_anti (Nat.le_succ k)))
    (fun k ↦ hG_ne (hδk_pos k))
    (hcpt 0)
    (fun k ↦ isClosed_gradHull f D (δ_k k) xbar)
  refine ⟨L, ⟨v₀, ?_⟩, ?_⟩
  · rw [happrox, mem_iInter₂]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hδk_le : δ_k k ≤ δ := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).1 hk
      nlinarith
    exact gradHull_mono_radius f D xbar hδk_le (mem_iInter.1 hv₀ k)
  · rw [happrox]
    exact (iInter₂_subset (r / 2) (half_pos hr_pos)).trans (hG_bdd (half_pos hr_pos) le_rfl)

/-- Variant of `lem:stepsize` (`exists_stepsize_lower_bound`) for the minimum-norm element of
`conv({∇f(x)} ∪ {∇f(y^i)}_{i=1}^m)` used in line `(iv)` of the GS Algorithm (`GSRun.hg_def`). -/
theorem exists_stepsize_lower_bound_insert [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_ac : IsACOnSegmentsOn f univ)
    {m : ℕ} (hm : Module.finrank ℝ H + 1 ≤ m)
    {β γ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {xbar : H}
    (hzero_not : (0 : H) ∉ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar)
    (hne : (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar).Nonempty)
    (hint :
      -projConvex (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∈
        interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))) :
    ∃ η > 0, ∀ ε ∈ Ioc 0 η, ∃ δ > (0 : ℝ), ∃ τ ∈ Ioo 0 (ε / 3), ∃ Vbar : Set (Fin m → H),
      IsOpen Vbar ∧ Vbar.Nonempty ∧
      (∀ y ∈ Vbar, ∀ i, y i ∈ Metric.ball xbar ε ∩ D) ∧
      ∀ x ∈ Metric.ball xbar τ ∩ D, ∀ y ∈ Vbar,
        ∃ j : ℕ, min 1 (γ * ε / 3) ≤ γ ^ j ∧
          f (x + (γ ^ j) • (-‖projConvex (convexHull ℝ (insert (gradient f x)
            (range (fun i ↦ gradient f (y i))))) 0‖⁻¹ •
            projConvex (convexHull ℝ (insert (gradient f x)
              (range (fun i ↦ gradient f (y i))))) 0)) <
            f x - β * (γ ^ j) * ‖projConvex (convexHull ℝ (insert (gradient f x)
              (range (fun i ↦ gradient f (y i))))) 0‖ := by
  obtain ⟨η, hη, hη_prop⟩ := exists_gradHull_delta_of_radius hH hf_ac hzero_not hne hint hβ
  refine ⟨η, hη, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hzero_not_ε, hbd⟩ := hη_prop ε hε
  obtain ⟨τ₀, hτ₀, Vbar, hV_open, hV_ne, hy_xbarD, hV_sub⟩ :=
    exists_local_uniform_sample_open hH hm hε.1 xbar hδ
  let τ : ℝ := min (τ₀ / 2) (ε / 6)
  have hτ_mem : τ ∈ Ioo 0 (ε / 3) :=
    ⟨lt_min (half_pos hτ₀) (by linarith [hε.1]),
      (min_le_right _ _).trans_lt (by linarith [hε.1])⟩
  refine ⟨δ, hδ, τ, hτ_mem, Vbar, hV_open, hV_ne, hy_xbarD, ?_⟩
  intro x hx y hy
  let Ghat : Set H :=
    convexHull ℝ (insert (gradient f x) (range (fun i ↦ gradient f (y i))))
  have hGhat_ne : Ghat.Nonempty := ⟨gradient f x, subset_convexHull ℝ _ (mem_insert _ _)⟩
  have hGhat_cl : IsClosed Ghat :=
    (((Set.finite_range (fun i : Fin m ↦ gradient f (y i))).insert
      (gradient f x)).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hGhat_cv : Convex ℝ Ghat := convex_convexHull _ _
  have hx_epsD : x ∈ Metric.ball xbar ε ∩ D := by
    refine ⟨Metric.ball_subset_ball ?_ hx.1, hx.2⟩
    have h1 : τ < ε / 3 := hτ_mem.2
    linarith [hε.1]
  have hGhat_sub : Ghat ⊆ gradHull f D ε xbar := by
    refine convexHull_min ?_ (convex_gradHull f D ε xbar)
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact gradient_mem_gradHull f D hx_epsD.1 hx_epsD.2
    · exact gradient_mem_gradHull f D (hy_xbarD y hy i).1 (hy_xbarD y hy i).2
  let g : H := projConvex Ghat 0
  have hg_mem_Ghat : g ∈ Ghat := projConvex_mem hGhat_cl hGhat_cv hGhat_ne 0
  have hg_mem : g ∈ gradHull f D ε xbar := hGhat_sub hg_mem_Ghat
  have hg_ne : g ≠ 0 := fun h0 ↦ hzero_not_ε (h0 ▸ hg_mem)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  have hg_bd : ‖g‖ ≤ rhoEps f D ε xbar + δ := by
    have h1 : ‖g‖ = Metric.infDist 0 Ghat := by
      simpa [g, dist_zero_left] using dist_projConvex_eq_infDist hGhat_cl hGhat_cv hGhat_ne 0
    have hsub_range : convexHull ℝ (range (fun i ↦ gradient f (y i))) ⊆ Ghat :=
      convexHull_mono (subset_insert _ _)
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos _) hm
    have hne_range : (convexHull ℝ (range (fun i ↦ gradient f (y i)))).Nonempty :=
      ⟨gradient f (y (⟨0, hm_pos⟩ : Fin m)),
        subset_convexHull ℝ _ (mem_range_self (⟨0, hm_pos⟩ : Fin m))⟩
    rw [h1]
    exact (Metric.infDist_le_infDist_of_subset hsub_range hne_range).trans
      (hV_sub x (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hτ₀.le)) hx.1) hy).2
  let d : H := -‖g‖⁻¹ • g
  have hd_norm : ‖d‖ = 1 := by
    dsimp [d]; rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne']
  by_contra hnot; push Not at hnot
  let PArmijo (j : ℕ) : Prop := f (x + (γ ^ j) • d) < f x - β * (γ ^ j) * ‖g‖
  have hex_s : ∃ s > 0, s < ε / 3 ∧ f x - β * s * ‖g‖ ≤ f (x + s • d) := by
    classical
    by_cases hex_arm : ∃ j : ℕ, PArmijo j
    · let jmin := Nat.find hex_arm
      have hjmin_arm : PArmijo jmin := Nat.find_spec hex_arm
      have hjmin_lt : γ ^ jmin < min 1 (γ * ε / 3) := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (hnot jmin hge) hjmin_arm
      have hjmin_ne0 : jmin ≠ 0 := by
        intro hj0
        have h1 : γ ^ 0 < 1 := by
          have := hjmin_lt.trans_le (min_le_left _ _); rwa [hj0] at this
        simp at h1
      have hjmin_pos : 0 < jmin := Nat.pos_of_ne_zero hjmin_ne0
      have hprev_not : ¬ PArmijo (jmin - 1) :=
        Nat.find_min hex_arm (Nat.sub_lt hjmin_pos zero_lt_one)
      let s : ℝ := γ ^ (jmin - 1)
      have hs_pos : 0 < s := pow_pos hγ.1 _
      have hs_eq : γ * s = γ ^ jmin := by
        dsimp [s]; conv_rhs => rw [← Nat.sub_add_cancel hjmin_pos, pow_succ']
      have hs_lt : s < ε / 3 := by
        have h1 : γ * s < γ * (ε / 3) := by
          calc γ * s = γ ^ jmin := hs_eq
            _ < min 1 (γ * ε / 3) := hjmin_lt
            _ ≤ γ * ε / 3 := min_le_right _ _
            _ = γ * (ε / 3) := by ring
        exact lt_of_mul_lt_mul_left h1 hγ.1.le
      exact ⟨s, hs_pos, hs_lt, not_lt.1 hprev_not⟩
    · push Not at hex_arm
      have ht_lim : Tendsto (fun j : ℕ ↦ γ ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
      obtain ⟨j, hj_lt⟩ :=
        (ht_lim.eventually (Iio_mem_nhds (by linarith [hε.1] : 0 < ε / 3))).exists
      exact ⟨γ ^ j, pow_pos hγ.1 j, hj_lt, not_lt.1 (hex_arm j)⟩
  obtain ⟨s, hs_pos, hs_lt, hs_ge⟩ := hex_s
  let y' : H := x + s • d
  have hxy' : x ≠ y' := by
    intro heq
    have h0 : s • d = 0 := by
      have : y' - x = 0 := by rw [← heq, sub_self]
      simpa [y'] using this
    rw [smul_eq_zero] at h0
    rcases h0 with hs0 | hd0
    · linarith
    · rw [hd0, norm_zero] at hd_norm; norm_num at hd_norm
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : LowerSemicontinuous F :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      hH.continuous_f.lowerSemicontinuous EReal.coe_strictMono.monotone
  have hex_amvt : ∀ k : ℕ, ∃ (xtilde vtilde : H),
      vtilde ∈ VariationalAnalysis.innerFrechetSubdiff F xtilde ∧
      ‖xtilde - xbar‖ < ε ∧
      ⟪vtilde, g⟫_ℝ < β * ‖g‖ ^ 2 + (1 / ((k : ℝ) + 1)) * (‖g‖ / s) := by
    intro k
    let r : ℝ := -β * s * ‖g‖ - 1 / ((k : ℝ) + 1)
    have hr : (((F x).toReal + r : ℝ) : EReal) < F y' := by
      dsimp [F]; rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [r]
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨θ, hθ_ico, h_eps⟩ :=
      exists_approximate_mean_value hF_lsc (fun z ↦ EReal.coe_ne_bot (f z)) hxy'
        (EReal.coe_ne_top (f x)) hr
    obtain ⟨xtilde, vtilde, hv_sub, hx_near, _, _, hr_lt, _⟩ :=
      h_eps (by linarith [hε.1] : 0 < ε / 6)
    refine ⟨xtilde, vtilde, hv_sub, ?_, ?_⟩
    · let xhat : H := (1 - θ) • x + θ • y'
      have hxhat_x : ‖xhat - x‖ ≤ s := by
        have heq : xhat - x = (θ * s) • d := by dsimp [xhat, y']; module
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ_ico.1 hs_pos.le), hd_norm, mul_one]
        nlinarith [hθ_ico.2]
      have hx_xbar : ‖x - xbar‖ < ε / 6 := by
        have hb := Metric.mem_ball.1 hx.1
        rw [dist_eq_norm] at hb
        exact hb.trans_le (min_le_right _ _)
      have hdecomp : xtilde - xbar = (xtilde - xhat) + ((xhat - x) + (x - xbar)) := by abel
      have htri : ‖xtilde - xbar‖ ≤ ‖xtilde - xhat‖ + (‖xhat - x‖ + ‖x - xbar‖) := by
        conv_lhs => rw [hdecomp]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      linarith
    · have hy'_sub : y' - x = -(s * ‖g‖⁻¹) • g := by dsimp [y', d]; module
      rw [hy'_sub, real_inner_smul_right] at hr_lt
      dsimp [r] at hr_lt
      have hsc_pos : 0 < s * ‖g‖⁻¹ := mul_pos hs_pos (inv_pos.2 hg_pos)
      have h1 : (s * ‖g‖⁻¹) * ⟪vtilde, g⟫_ℝ <
          (s * ‖g‖⁻¹) * (β * ‖g‖ ^ 2 + (1 / ((k : ℝ) + 1)) * (‖g‖ / s)) := by
        have hcancel : (s * ‖g‖⁻¹) * (β * ‖g‖ ^ 2 + (1 / ((k : ℝ) + 1)) * (‖g‖ / s)) =
            β * s * ‖g‖ + 1 / ((k : ℝ) + 1) := by
          have hg2 : ‖g‖ ^ 2 = ‖g‖ * ‖g‖ := sq ‖g‖
          rw [hg2]; field_simp [hg_pos.ne', hs_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_left h1 hsc_pos.le
  choose xtilde vtilde hv_sub hxtilde_ball hv_inner using hex_amvt
  have hD_ball_full : volume (Metric.ball xbar ε \ D) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left (subset_univ _))
      (by simpa [Set.compl_eq_univ_sdiff] using hH.ae_mem_D)
  have hv_mem (k : ℕ) : vtilde k ∈ gradHull f D ε xbar := by
    have hk_ball := hxtilde_ball k
    have hrk_pos : 0 < ε - ‖xtilde k - xbar‖ := sub_pos.2 hk_ball
    have hb_sub : Metric.ball (xtilde k) (ε - ‖xtilde k - xbar‖) ⊆ Metric.ball xbar ε := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      calc ‖z - xbar‖ ≤ ‖z - xtilde k‖ + ‖xtilde k - xbar‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - xtilde k) (xtilde k - xbar)
        _ < (ε - ‖xtilde k - xbar‖) + ‖xtilde k - xbar‖ := add_lt_add_left hz _
        _ = ε := sub_add_cancel _ _
    exact gradHull_subset_of_ball_subset f D hb_sub
      (innerFrechetSubdiff_subset_gradHull hrk_pos
        (hH.continuous_f.continuousOn.mono hb_sub)
        (fun _ _ hseg ↦ hf_ac (hseg.trans (subset_univ _)))
        (measure_mono_null (Set.sdiff_subset_sdiff_left hb_sub) hD_ball_full)
        (fun y hy ↦ hH.differentiableAt hy) (hv_sub k))
  by_cases hv_bdd : Bornology.IsBounded (range vtilde)
  · obtain ⟨vbar, _, φ, hφ, hv_lim⟩ :=
      (hv_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
    have hvbar_mem : vbar ∈ gradHull f D ε xbar :=
      (isClosed_gradHull f D ε xbar).mem_of_tendsto hv_lim
        (Eventually.of_forall fun m ↦ hv_mem (φ m))
    have hlim_le : ⟪vbar, g⟫_ℝ ≤ β * ‖g‖ ^ 2 := by
      have h1 : Tendsto (fun m ↦ ⟪vtilde (φ m), g⟫_ℝ) atTop (𝓝 ⟪vbar, g⟫_ℝ) :=
        hv_lim.inner tendsto_const_nhds
      have h2 : Tendsto (fun m ↦ β * ‖g‖ ^ 2 + (1 / (((φ m : ℕ) : ℝ) + 1)) * (‖g‖ / s))
          atTop (𝓝 (β * ‖g‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add
          (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (StrictMono.tendsto_atTop hφ)).mul tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ (hv_inner (φ m)).le)
    have hgt := (hbd g hg_mem vbar hvbar_mem hg_bd).1
    linarith
  · obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_unbounded_subseq vtilde hv_bdd
    let wseq : ℕ → H := fun m ↦ ‖vtilde (φ m)‖⁻¹ • vtilde (φ m)
    have hw_sph (m : ℕ) : wseq m ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos m).le), inv_mul_cancel₀ (hnorm_pos m).ne']
    obtain ⟨wbar, hwbar_sph, ψ, hψ, hw_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sph
    have hwbar_ne : wbar ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hwbar_sph; norm_num at hwbar_sph
    have hwbar_hzn : wbar ∈ horizonCone (gradHull f D ε xbar) := by
      rw [mem_horizonCone_iff_exists_seq]
      refine ⟨fun r ↦ vtilde (φ (ψ r)), fun r ↦ ‖vtilde (φ (ψ r))‖⁻¹,
        fun r ↦ hv_mem (φ (ψ r)), fun r ↦ inv_pos.2 (hnorm_pos (ψ r)),
        tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hψ)), hw_lim⟩
    have hlim_nonpos : ⟪wbar, g⟫_ℝ ≤ 0 := by
      have h1 : Tendsto (fun r ↦ ⟪wseq (ψ r), g⟫_ℝ) atTop (𝓝 ⟪wbar, g⟫_ℝ) :=
        hw_lim.inner tendsto_const_nhds
      have hinv_lim : Tendsto (fun r ↦ ‖vtilde (φ (ψ r))‖⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hψ))
      have h2 : Tendsto
          (fun r ↦ ‖vtilde (φ (ψ r))‖⁻¹ *
            (β * ‖g‖ ^ 2 + (1 / (((φ (ψ r) : ℕ) : ℝ) + 1)) * (‖g‖ / s)))
          atTop (𝓝 0) := by
        have hrhs_lim : Tendsto
            (fun r ↦ β * ‖g‖ ^ 2 + (1 / (((φ (ψ r) : ℕ) : ℝ) + 1)) * (‖g‖ / s))
            atTop (𝓝 (β * ‖g‖ ^ 2)) := by
          have hsub_top : Tendsto (fun r ↦ φ (ψ r)) atTop atTop :=
            (StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)
          simpa using tendsto_const_nhds.add
            (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub_top).mul
              tendsto_const_nhds)
        simpa using hinv_lim.mul hrhs_lim
      refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun r ↦ ?_)
      dsimp [wseq]
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hv_inner (φ (ψ r))).le (inv_nonneg.2 (hnorm_pos (ψ r)).le)
    have hpos := (hbd g hg_mem g hg_mem hg_bd).2 wbar hwbar_hzn hwbar_ne
    linarith

private lemma tendsto_zero_of_infinitely_many_mul_shrink {u : ℕ → ℝ} {θ : ℝ}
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
    have hev_lt : ∀ᶠ k in atTop, u k < L / max θ (1 / 2) := by
      have hmax_pos : 0 < max θ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hmax_lt : max θ (1 / 2) < 1 := max_lt hθ_lt (by norm_num)
      have hgt : L < L / max θ (1 / 2) := (lt_div_iff₀ hmax_pos).2 (by nlinarith)
      exact hlim.eventually (Iio_mem_nhds hgt)
    obtain ⟨k, hku_lt, hk_shrink⟩ := (hev_lt.and_frequently hfreq).exists
    have h1 : L ≤ u (k + 1) := hL_le (k + 1)
    have hmax_pos : 0 < max θ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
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

private lemma tail_sum_nonneg_tendsto_zero {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    {B : ℝ} (hB : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ≤ B) :
    Tendsto (fun K : ℕ ↦ ⨆ N : ℕ, ∑ k ∈ Finset.Ico K (K + N), a k) atTop (𝓝 0) := by
  let S (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, a k
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    dsimp [S]; rw [Finset.sum_range_succ]; linarith [ha_nn n]
  have hS_bdd : BddAbove (range S) := ⟨B, by rintro _ ⟨N, rfl⟩; exact hB N⟩
  let Sbar : ℝ := ⨆ N, S N
  have hS_lim : Tendsto S atTop (𝓝 Sbar) := tendsto_atTop_ciSup hS_mono hS_bdd
  have htail_le (K : ℕ) :
      (⨆ N : ℕ, ∑ k ∈ Finset.Ico K (K + N), a k) ≤ Sbar - S K := by
    refine ciSup_le fun N ↦ ?_
    have hsplit : S (K + N) = S K + ∑ k ∈ Finset.Ico K (K + N), a k := by
      dsimp [S]; rw [← Finset.sum_range_add_sum_Ico a (Nat.le_add_right K N)]
    have hle_bar : S (K + N) ≤ Sbar := le_ciSup hS_bdd (K + N)
    linarith
  have htail_nn (K : ℕ) : 0 ≤ ⨆ N : ℕ, ∑ k ∈ Finset.Ico K (K + N), a k := by
    have hbdd_k : BddAbove (range fun N ↦ ∑ k ∈ Finset.Ico K (K + N), a k) :=
      ⟨Sbar - S K, by
        rintro _ ⟨N, rfl⟩
        have hsplit : S (K + N) = S K + ∑ k ∈ Finset.Ico K (K + N), a k := by
          dsimp [S]; rw [← Finset.sum_range_add_sum_Ico a (Nat.le_add_right K N)]
        have hle_bar : S (K + N) ≤ Sbar := le_ciSup hS_bdd (K + N)
        linarith⟩
    calc (0 : ℝ) = ∑ k ∈ Finset.Ico K (K + 0), a k := by simp
      _ ≤ ⨆ N : ℕ, ∑ k ∈ Finset.Ico K (K + N), a k := le_ciSup hbdd_k 0
  have hlim_sub : Tendsto (fun K : ℕ ↦ Sbar - S K) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Sbar)).sub hS_lim
  exact squeeze_zero htail_nn htail_le hlim_sub

/-- Shared Armijo-tail convergence lemma for `thm:convergence`, `cor:convergence1`, and
`cor:convergence2`: when `f(x^k)` is bounded below, `R ω` remains active for all `k`, and from
some `K₀` onward every step is an Armijo step (`nu k < ‖g k‖`) with `nubar ≤ ‖g k‖` and
`epsMin ≤ eps k`, the iterates `x^k` converge to a limit `xbar` at which at least one of the
three regularity conditions in `(11)` fails. -/
theorem gs_armijo_tail_converges_to_singular [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_ac : IsACOnSegmentsOn f univ)
    {P : GSParams H} (R : (ℕ → StepSample H P.m) → GSRun f D P)
    {ω : ℕ → StepSample H P.m} (hgood : GoodGSSamplePath R ω)
    (hall_act : ∀ k, k ∈ (R ω).active)
    (hbdd : BddBelow (range (fun k ↦ f ((R ω).x k))))
    {K₀ : ℕ} {nubar epsMin : ℝ}
    (hnubar_pos : 0 < nubar) (hepsMin_pos : 0 < epsMin) (hepsMin_le0 : epsMin ≤ P.eps0)
    (hK₀_armijo : ∀ k ≥ K₀, (R ω).nu k < ‖(R ω).g k‖)
    (hK₀_g : ∀ k ≥ K₀, nubar ≤ ‖(R ω).g k‖)
    (hepsMin_all : ∀ k, epsMin ≤ (R ω).eps k) :
    ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
      (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
       (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
       -projConvex
         (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
         interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))) := by
  set r := R ω
  have hf_step (k : ℕ) :
      f (r.x (k + 1)) ≤ f (r.x k) - P.beta * r.t k * ‖r.g k‖ ∧
      ‖r.x (k + 1) - r.x k‖ ≤ 2 * r.t k ∧ 0 ≤ r.t k :=
    r.descent_and_step_bound k (hall_act (k + 1))
  let fbar : ℝ := ⨅ k, f (r.x k)
  have hfbar_le (k : ℕ) : fbar ≤ f (r.x k) := ciInf_le hbdd k
  have hsum_t (N : ℕ) :
      ∑ k ∈ Finset.range N, P.beta * r.t k * ‖r.g k‖ ≤ f (r.x 0) - fbar := by
    have htel : ∑ k ∈ Finset.range N, P.beta * r.t k * ‖r.g k‖ ≤
        f (r.x 0) - f (r.x N) := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith [(hf_step n).1]
    linarith [hfbar_le N]
  have hsum_dx (N : ℕ) :
      ∑ k ∈ Finset.range N, ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ ≤
        (2 / P.beta) * (f (r.x 0) - fbar) := by
    have h1 : ∑ k ∈ Finset.range N, ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ ≤
        (2 / P.beta) * ∑ k ∈ Finset.range N, P.beta * r.t k * ‖r.g k‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmul : ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ ≤ (2 * r.t k) * ‖r.g k‖ :=
        mul_le_mul_of_nonneg_right (hf_step k).2.1 (norm_nonneg _)
      have heq : (2 / P.beta) * (P.beta * r.t k * ‖r.g k‖) = (2 * r.t k) * ‖r.g k‖ := by
        field_simp [P.hbeta.1.ne']
      linarith
    have h2b : 0 ≤ 2 / P.beta := div_nonneg zero_le_two P.hbeta.1.le
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum_t N) h2b)
  have hx_cauchy : CauchySeq r.x := by
    refine cauchySeq_of_summable_dist ?_
    rw [← summable_nat_add_iff K₀]
    refine summable_of_sum_range_le (c := ((2 / P.beta) * (f (r.x 0) - fbar)) / nubar)
      (fun _ ↦ dist_nonneg) fun N ↦ ?_
    rw [le_div_iff₀ hnubar_pos]
    calc (∑ m ∈ Finset.range N, dist (r.x (m + K₀)) (r.x (m + K₀ + 1))) * nubar
          = ∑ m ∈ Finset.range N,
              ‖r.x (m + K₀ + 1) - r.x (m + K₀)‖ * nubar := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [dist_comm, dist_eq_norm]
        _ ≤ ∑ m ∈ Finset.range N,
              ‖r.x (m + K₀ + 1) - r.x (m + K₀)‖ * ‖r.g (m + K₀)‖ :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left (hK₀_g (m + K₀) (Nat.le_add_left K₀ m)) (norm_nonneg _)
        _ ≤ ∑ k ∈ Finset.range (N + K₀), ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ := by
            rw [add_comm N K₀, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right K₀ N)]
            have hnn_pre : 0 ≤ ∑ k ∈ Finset.range K₀, ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ :=
              Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
            have hshift :
                ∑ m ∈ Finset.range N, ‖r.x (m + K₀ + 1) - r.x (m + K₀)‖ * ‖r.g (m + K₀)‖ =
                  ∑ k ∈ Finset.Ico K₀ (K₀ + N), ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hidx : K₀ + m = m + K₀ := add_comm K₀ m
              rw [hidx]
            linarith
        _ ≤ (2 / P.beta) * (f (r.x 0) - fbar) := hsum_dx (N + K₀)
  obtain ⟨xbar, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have ht_lim : Tendsto r.t atTop (𝓝 0) := by
    have hsum_t_only : Summable (fun m ↦ r.t (m + K₀)) := by
      refine summable_of_sum_range_le
        (c := (f (r.x 0) - fbar) / (P.beta * nubar))
        (fun m ↦ (hf_step (m + K₀)).2.2) fun N ↦ ?_
      rw [le_div_iff₀ (mul_pos P.hbeta.1 hnubar_pos)]
      calc (∑ m ∈ Finset.range N, r.t (m + K₀)) * (P.beta * nubar)
            = ∑ m ∈ Finset.range N, P.beta * r.t (m + K₀) * nubar := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ m ∈ Finset.range N, P.beta * r.t (m + K₀) * ‖r.g (m + K₀)‖ :=
              Finset.sum_le_sum fun m _ ↦
                mul_le_mul_of_nonneg_left (hK₀_g (m + K₀) (Nat.le_add_left K₀ m))
                  (mul_nonneg P.hbeta.1.le (hf_step (m + K₀)).2.2)
          _ ≤ ∑ k ∈ Finset.range (N + K₀), P.beta * r.t k * ‖r.g k‖ := by
              rw [add_comm N K₀, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right K₀ N)]
              have hnn_pre : 0 ≤ ∑ k ∈ Finset.range K₀, P.beta * r.t k * ‖r.g k‖ :=
                Finset.sum_nonneg fun k _ ↦
                  mul_nonneg (mul_nonneg P.hbeta.1.le (hf_step k).2.2) (norm_nonneg _)
              have hshift :
                  ∑ m ∈ Finset.range N, P.beta * r.t (m + K₀) * ‖r.g (m + K₀)‖ =
                    ∑ k ∈ Finset.Ico K₀ (K₀ + N), P.beta * r.t k * ‖r.g k‖ := by
                rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                have hidx : K₀ + m = m + K₀ := add_comm K₀ m
                rw [hidx]
              linarith
          _ ≤ f (r.x 0) - fbar := hsum_t (N + K₀)
    rw [← tendsto_add_atTop_iff_nat K₀]
    exact hsum_t_only.tendsto_atTop_zero
  refine ⟨xbar, hx_lim, ?_⟩
  by_contra hreg; push Not at hreg
  obtain ⟨hne_c, hzero_not_c, hint_c⟩ := hreg
  obtain ⟨η, hη, hstep_ins⟩ := exists_stepsize_lower_bound_insert hH hf_ac P.hm
    P.hbeta P.hgamma hzero_not_c hne_c hint_c
  let ε : ℝ := min η (epsMin / 4)
  have hε_mem : ε ∈ Ioc 0 η := ⟨lt_min hη (by positivity), min_le_left _ _⟩
  obtain ⟨δ, _, τ, hτ_mem, Vbar, hV_open, ⟨y₀, hy₀_V⟩, hy_xbarD, hstep_V⟩ :=
    hstep_ins ε hε_mem
  have hy₀_near : ∀ i, ‖y₀ i - xbar‖ < epsMin / 4 := by
    intro i
    have hb := Metric.mem_ball.1 (hy_xbarD y₀ hy₀_V i).1
    rw [dist_eq_norm] at hb
    exact hb.trans_le (min_le_right _ _)
  have hfreq_visit := hgood.2 hepsMin_pos hepsMin_le0 hτ_mem.1 hV_open
    ⟨y₀, hy₀_V, hy₀_near⟩ hall_act ⟨0, fun k _ ↦ hepsMin_all k⟩ hx_lim.mapClusterPt
  have hbt_pos : 0 < min 1 (P.gamma * ε / 3) :=
    lt_min zero_lt_one (by have := hε_mem.1; have := P.hgamma.1; positivity)
  have hev_large : ∀ᶠ k in atTop, K₀ ≤ k ∧ r.t k < min 1 (P.gamma * ε / 3) :=
    (eventually_ge_atTop K₀).and (ht_lim.eventually (Iio_mem_nhds hbt_pos))
  obtain ⟨k, ⟨hk_ge, htk_lt⟩, hxk_ball, hsk_V⟩ :=
    (hev_large.and_frequently hfreq_visit).exists
  have hxk_ballD : r.x k ∈ Metric.ball xbar τ ∩ D :=
    ⟨hxk_ball, r.x_mem_D k (hall_act k)⟩
  obtain ⟨j₀, hj₀_ge, hj₀_arm⟩ := hstep_V (r.x k) hxk_ballD (r.sample k) hsk_V
  rw [← r.hg_def k (hall_act k)] at hj₀_arm
  obtain ⟨_, _, ⟨j, htj, _, hj_min⟩, _, _, _, _⟩ :=
    r.hstep_armijo k (hall_act (k + 1)) (hK₀_armijo k hk_ge)
  have hj₀_lt_j : j₀ < j := by
    by_contra hle; push Not at hle
    have hpow_le : P.gamma ^ j₀ ≤ P.gamma ^ j :=
      pow_le_pow_of_le_one P.hgamma.1.le P.hgamma.2.le hle
    linarith
  exact not_lt_of_ge (hj_min j₀ hj₀_lt_j) hj₀_arm

/-- Shared cluster-subsequence extraction lemma for `thm:convergence` and `cor:convergence2`:
when `f(x^k)` is bounded below and `R ω` remains active for all `k` with `r.x` not converging to
`xbar` whenever `‖r.g k‖` has a uniform positive lower bound on a ball around `xbar`, every
cluster point `xbar` of `r.x` admits a strictly monotone subsequence `φ` with `r.x (φ m) → xbar`
and `r.g (φ m) → 0`. -/
theorem gs_cluster_point_has_zero_g_subseq
    {f : H → ℝ} {D : Set H} {P : GSParams H} (r : GSRun f D P)
    (hall_act : ∀ k, k ∈ r.active)
    (hbdd : BddBelow (range (fun k ↦ f (r.x k))))
    {xbar : H} (hxbar : MapClusterPt xbar atTop r.x)
    (hno_stall : ∀ bnu₀ > 0, ∀ N₀ : ℕ,
      (∀ k ≥ N₀, ‖r.x k - xbar‖ ≤ bnu₀ → bnu₀ < ‖r.g k‖) →
      ¬ Tendsto r.x atTop (𝓝 xbar)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ r.x (φ m)) atTop (𝓝 xbar) ∧
      Tendsto (fun m ↦ r.g (φ m)) atTop (𝓝 0) := by
  by_contra hgood_sub
  have hf_step (k : ℕ) :
      f (r.x (k + 1)) ≤ f (r.x k) - P.beta * r.t k * ‖r.g k‖ ∧
      ‖r.x (k + 1) - r.x k‖ ≤ 2 * r.t k ∧ 0 ≤ r.t k :=
    r.descent_and_step_bound k (hall_act (k + 1))
  let fbar : ℝ := ⨅ k, f (r.x k)
  have hfbar_le (k : ℕ) : fbar ≤ f (r.x k) := ciInf_le hbdd k
  have hsum_t (N : ℕ) :
      ∑ k ∈ Finset.range N, P.beta * r.t k * ‖r.g k‖ ≤ f (r.x 0) - fbar := by
    have htel : ∑ k ∈ Finset.range N, P.beta * r.t k * ‖r.g k‖ ≤
        f (r.x 0) - f (r.x N) := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith [(hf_step n).1]
    linarith [hfbar_le N]
  have hsum_dx (N : ℕ) :
      ∑ k ∈ Finset.range N, ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ ≤
        (2 / P.beta) * (f (r.x 0) - fbar) := by
    have h1 : ∑ k ∈ Finset.range N, ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ ≤
        (2 / P.beta) * ∑ k ∈ Finset.range N, P.beta * r.t k * ‖r.g k‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmul : ‖r.x (k + 1) - r.x k‖ * ‖r.g k‖ ≤ (2 * r.t k) * ‖r.g k‖ :=
        mul_le_mul_of_nonneg_right (hf_step k).2.1 (norm_nonneg _)
      have heq : (2 / P.beta) * (P.beta * r.t k * ‖r.g k‖) = (2 * r.t k) * ‖r.g k‖ := by
        field_simp [P.hbeta.1.ne']
      linarith
    have h2b : 0 ≤ 2 / P.beta := div_nonneg zero_le_two P.hbeta.1.le
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum_t N) h2b)
  have hex_bnu₀ : ∃ bnu₀ > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ‖r.x k - xbar‖ ≤ bnu₀ → bnu₀ < ‖r.g k‖ := by
    by_contra hnot_bnu; push Not at hnot_bnu
    have hfreq_small (m : ℕ) :
        ∃ᶠ k in atTop, ‖r.x k - xbar‖ ≤ 1 / ((m : ℝ) + 1) ∧
          ‖r.g k‖ ≤ 1 / ((m : ℝ) + 1) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨k, hk_ge, hkx, hkg⟩ := hnot_bnu (1 / ((m : ℝ) + 1)) (by positivity) N
      exact ⟨k, hk_ge, hkx, hkg⟩
    classical
    let buildPair : ℕ → ℕ × ℕ :=
      Nat.rec (0, Nat.find (hfreq_small 0).exists)
        (fun _ p ↦ (p.1 + 1,
          Nat.find (Filter.frequently_atTop.1 (hfreq_small (p.1 + 1)) (p.2 + 1))))
    have hbuild_fst (n : ℕ) : (buildPair n).1 = n := by
      induction n with
      | zero => rfl
      | succ n ih => change (buildPair n).1 + 1 = n + 1; rw [ih]
    let buildSub (n : ℕ) : ℕ := (buildPair n).2
    have hbuild_step (n : ℕ) :
        buildSub (n + 1) =
          Nat.find (Filter.frequently_atTop.1 (hfreq_small (n + 1)) (buildSub n + 1)) := by
      change (Nat.find (Filter.frequently_atTop.1
        (hfreq_small ((buildPair n).1 + 1)) ((buildPair n).2 + 1))) = _
      rw [hbuild_fst n]
    have hbuild_mono : StrictMono buildSub := strictMono_nat_of_lt_succ fun n ↦ by
      rw [hbuild_step n]
      exact Nat.lt_of_succ_le
        (Nat.find_spec (Filter.frequently_atTop.1 (hfreq_small (n + 1)) (buildSub n + 1))).1
    have hbuild_x (n : ℕ) : ‖r.x (buildSub n) - xbar‖ ≤ 1 / ((n : ℝ) + 1) := by
      cases n with
      | zero => exact (Nat.find_spec (hfreq_small 0).exists).1
      | succ n =>
        rw [hbuild_step n]
        exact (Nat.find_spec (Filter.frequently_atTop.1 (hfreq_small (n + 1))
          (buildSub n + 1))).2.1
    have hbuild_g (n : ℕ) : ‖r.g (buildSub n)‖ ≤ 1 / ((n : ℝ) + 1) := by
      cases n with
      | zero => exact (Nat.find_spec (hfreq_small 0).exists).2
      | succ n =>
        rw [hbuild_step n]
        exact (Nat.find_spec (Filter.frequently_atTop.1 (hfreq_small (n + 1))
          (buildSub n + 1))).2.2
    refine hgood_sub ⟨buildSub, hbuild_mono,
      tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hbuild_x
          tendsto_one_div_add_atTop_nhds_zero_nat),
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hbuild_g
          tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  obtain ⟨bnu₀, hbnu₀_pos, N₀, hbnu₀_prop⟩ := hex_bnu₀
  have hx_not_lim := hno_stall bnu₀ hbnu₀_pos N₀ hbnu₀_prop
  have hex_exit_rad : ∃ r_exit > 0, ∃ᶠ k in atTop, r_exit < ‖r.x k - xbar‖ := by
    by_contra hno_ex; push Not at hno_ex
    refine hx_not_lim (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hno_ex (ε / 2) (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    linarith [hN k hk]
  obtain ⟨r_exit, hr_exit_pos, hfreq_exit⟩ := hex_exit_rad
  let bnu : ℝ := min bnu₀ r_exit
  have hbnu_pos : 0 < bnu := lt_min hbnu₀_pos hr_exit_pos
  have hbnu_g : ∀ k ≥ N₀, ‖r.x k - xbar‖ ≤ bnu → bnu < ‖r.g k‖ := fun k hkN hk ↦
    lt_of_le_of_lt (min_le_left _ _) (hbnu₀_prop k hkN (hk.trans (min_le_left _ _)))
  have hfreq_bnu : ∃ᶠ k in atTop, bnu < ‖r.x k - xbar‖ :=
    hfreq_exit.mono fun k hk ↦ lt_of_le_of_lt (min_le_right _ _) hk
  have hfreq_in : ∃ᶠ k in atTop, ‖r.x k - xbar‖ ≤ bnu / 3 := by
    have h1 := (mapClusterPt_iff_frequently.1 hxbar
      (Metric.closedBall xbar (bnu / 3))
      (Metric.closedBall_mem_nhds xbar (by positivity)))
    refine h1.mono fun k hk ↦ ?_
    rwa [Metric.mem_closedBall, dist_eq_norm] at hk
  have htail_lim := tail_sum_nonneg_tendsto_zero
    (fun k ↦ mul_nonneg (norm_nonneg (r.x (k + 1) - r.x k)) (norm_nonneg (r.g k)))
    hsum_dx
  have hev_tail := (eventually_ge_atTop N₀).and
    (htail_lim.eventually (Iio_mem_nhds (by positivity : 0 < (bnu / 3) * bnu)))
  obtain ⟨k, ⟨hk_ge_N₀, htail_lt⟩, hxk_in⟩ := (hev_tail.and_frequently hfreq_in).exists
  have hex_after : ∃ m : ℕ, k < m ∧ bnu < ‖r.x m - xbar‖ :=
    Filter.frequently_atTop.1 hfreq_bnu (k + 1)
  classical
  let k' : ℕ := Nat.find hex_after
  have hk'_spec := Nat.find_spec hex_after
  have hk_lt_k' : k < k' := hk'_spec.1
  have hk'_out : bnu < ‖r.x k' - xbar‖ := hk'_spec.2
  have hseg_in : ∀ i ∈ Finset.Ico k k', ‖r.x i - xbar‖ ≤ bnu := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rcases eq_or_lt_of_le hi.1 with rfl | hlt
    · linarith
    · by_contra hout; push Not at hout
      exact Nat.find_min hex_after hi.2 ⟨hlt, hout⟩
  have htri_sum : ‖r.x k' - r.x k‖ ≤ ∑ i ∈ Finset.Ico k k', ‖r.x (i + 1) - r.x i‖ := by
    obtain ⟨d_step, hd_eq⟩ := Nat.exists_eq_add_of_lt hk_lt_k'
    rw [hd_eq]
    clear hd_eq
    induction d_step with
    | zero =>
      simp
    | succ d_step ih =>
      have hsplit_ico : Finset.Ico k (k + (d_step + 1) + 1) =
          insert (k + d_step + 1) (Finset.Ico k (k + d_step + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit_ico, Finset.sum_insert (by simp)]
      have hdecomp : r.x (k + (d_step + 1) + 1) - r.x k =
          (r.x (k + (d_step + 1) + 1) - r.x (k + d_step + 1)) +
            (r.x (k + d_step + 1) - r.x k) := by abel
      calc ‖r.x (k + (d_step + 1) + 1) - r.x k‖
            ≤ ‖r.x (k + (d_step + 1) + 1) - r.x (k + d_step + 1)‖ +
                ‖r.x (k + d_step + 1) - r.x k‖ := by
              conv_lhs => rw [hdecomp]
              exact norm_add_le _ _
          _ ≤ ‖r.x (k + (d_step + 1) + 1) - r.x (k + d_step + 1)‖ +
                ∑ i ∈ Finset.Ico k (k + d_step + 1), ‖r.x (i + 1) - r.x i‖ := by
              linarith [ih]
  have hdiff_ge : bnu / 3 ≤ ‖r.x k' - r.x k‖ := by
    have hdecomp : r.x k' - xbar = (r.x k' - r.x k) + (r.x k - xbar) := by abel
    have htri : ‖r.x k' - xbar‖ ≤ ‖r.x k' - r.x k‖ + ‖r.x k - xbar‖ := by
      conv_lhs => rw [hdecomp]
      exact norm_add_le _ _
    linarith
  have hmul_sum :
      (bnu / 3) * bnu ≤ ∑ i ∈ Finset.Ico k k', ‖r.x (i + 1) - r.x i‖ * ‖r.g i‖ := by
    calc (bnu / 3) * bnu ≤ ‖r.x k' - r.x k‖ * bnu :=
          mul_le_mul_of_nonneg_right hdiff_ge hbnu_pos.le
      _ ≤ (∑ i ∈ Finset.Ico k k', ‖r.x (i + 1) - r.x i‖) * bnu :=
          mul_le_mul_of_nonneg_right htri_sum hbnu_pos.le
      _ = ∑ i ∈ Finset.Ico k k', ‖r.x (i + 1) - r.x i‖ * bnu := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.Ico k k', ‖r.x (i + 1) - r.x i‖ * ‖r.g i‖ := by
          refine Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (hbnu_g i (hk_ge_N₀.trans (Finset.mem_Ico.1 hi).1) (hseg_in i hi)).le
              (norm_nonneg _)
  have hico_eq : Finset.Ico k k' = Finset.Ico k (k + (k' - k)) := by congr 1; omega
  rw [hico_eq] at hmul_sum
  have hbdd_tail : BddAbove (range fun N ↦
      ∑ i ∈ Finset.Ico k (k + N), ‖r.x (i + 1) - r.x i‖ * ‖r.g i‖) :=
    ⟨(2 / P.beta) * (f (r.x 0) - fbar), by
      rintro _ ⟨N, rfl⟩
      have hsub : ∑ i ∈ Finset.Ico k (k + N), ‖r.x (i + 1) - r.x i‖ * ‖r.g i‖ ≤
          ∑ i ∈ Finset.range (k + N), ‖r.x (i + 1) - r.x i‖ * ‖r.g i‖ := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k N)]
        have hnn_k : 0 ≤ ∑ i ∈ Finset.range k,
            ‖r.x (i + 1) - r.x i‖ * ‖r.g i‖ :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (norm_nonneg (r.x (i + 1) - r.x i)) (norm_nonneg (r.g i))
        linarith
      exact hsub.trans (hsum_dx (k + N))⟩
  have hle_sup := le_ciSup hbdd_tail (k' - k)
  linarith

lemma LocallyLipschitz.zero_mem_innerErealClarkeSubdiff_of_not_reg [MeasureSpace H]
    [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D) (hf_lip : LocallyLipschitz f)
    {xbar : H}
    (hfail :
      VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
      (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
      -projConvex
        (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
        interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))) :
    (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar := by
  obtain ⟨L, hne_c, hsub_ball⟩ :=
    LocallyLipschitz.innerErealClarkeSubdiff_nonempty_and_compact hH hf_lip xbar
  rcases hfail with hemp | hzero | hnot_int
  · exact False.elim (hne_c.ne_empty hemp)
  · exact hzero
  · exfalso
    have hhzn_zero : innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar = {0} := by
      rw [← horizonCone_innerErealClarkeSubdiff_eq hne_c]
      ext w
      refine ⟨fun hw ↦ ?_, fun hw ↦ by
        rw [mem_singleton_iff.1 hw]; exact (isCone_horizonCone_of_nonempty hne_c).1⟩
      rw [mem_horizonCone_iff_exists_seq] at hw
      obtain ⟨y, t, hy, ht, ht0, hty⟩ := hw
      have hnorm_le : ‖w‖ ≤ 0 := le_of_tendsto_of_tendsto' hty.norm
        (by simpa using ht0.mul (tendsto_const_nhds (x := (L : ℝ)))) fun n ↦ by
          rw [norm_smul, Real.norm_of_nonneg (ht n).le]
          have hyL : ‖y n‖ ≤ L := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball (hy n)
          exact mul_le_mul_of_nonneg_left hyL (ht n).le
      exact mem_singleton_iff.2 (norm_le_zero_iff.1 hnorm_le)
    have hpol_univ :
        polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar) = univ := by
      rw [hhzn_zero]; ext v; simp [mem_polarSet_iff]
    rw [hpol_univ, interior_univ] at hnot_int
    exact hnot_int (mem_univ _)

/-- **Deterministic Pathwise Convergence Core (`thm:convergence`, lines 1517–1648)**:
on any sample path `ω` satisfying `GoodGSSamplePath R ω`, when `ε_opt = ν_opt = 0` and
`θ_ε, θ_ν ∈ (0, 1)`, the run never terminates in line `(ii)` and one of `(a)`, `(b)`, `(c)`, or
`(d)` must occur; moreover, if `f` is locally Lipschitz, outcome `(c)` cannot occur. -/
theorem gs_convergence_deterministic [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] [Nontrivial H]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_dl : IsDirectionallyLipschitz (fun z ↦ (f z : EReal)))
    (hf_ac : IsACOnSegmentsOn f univ)
    {P : GSParams H} (hP_eps : P.epsOpt = 0) (_hP_nu : P.nuOpt = 0)
    (hP_nu0 : 0 < P.nu0) (hP_thetaEps : P.thetaEps ∈ Ioo (0 : ℝ) 1)
    (hP_thetaNu : P.thetaNu ∈ Ioo (0 : ℝ) 1)
    (R : (ℕ → StepSample H P.m) → GSRun f D P)
    {ω : ℕ → StepSample H P.m} (hgood : GoodGSSamplePath R ω) :
    (∀ k i, k ∈ (R ω).active → (R ω).sample k i ∈ D) ∧
    ((∃ k₀ : ℕ, k₀ ∈ (R ω).active ∧ gradient f ((R ω).x k₀) = 0 ∧ k₀ + 1 ∉ (R ω).active) ∨
     ((∀ k, k ∈ (R ω).active) ∧ Antitone (fun k ↦ f ((R ω).x k)) ∧
       Tendsto (fun k ↦ f ((R ω).x k)) atTop atBot) ∨
     ((∀ k, k ∈ (R ω).active) ∧ (∃ nubar > 0, ∀ k, nubar ≤ (R ω).nu k) ∧
       ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
         (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
          (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
          -projConvex
            (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
            interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)))) ∨
     ((∀ k, k ∈ (R ω).active) ∧ Tendsto (R ω).nu atTop (𝓝 0) ∧
       ∀ xbar : H, MapClusterPt xbar atTop (R ω).x →
         (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar)) ∧
    (LocallyLipschitz f →
      ¬ ((∀ k, k ∈ (R ω).active) ∧ (∃ nubar > 0, ∀ k, nubar ≤ (R ω).nu k) ∧
        ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
          (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
           (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
           -projConvex
             (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
             interior (polarSet
               (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))))) := by
  set r := R ω
  refine ⟨hgood.1, ?_, ?_⟩
  · by_cases ha : ∃ k₀ : ℕ, k₀ ∈ r.active ∧ gradient f (r.x k₀) = 0 ∧ k₀ + 1 ∉ r.active
    · exact Or.inl ha
    · right
      have hall_act : ∀ k : ℕ, k ∈ r.active := by
        intro k
        induction k with
        | zero => exact r.hactive0
        | succ k ih =>
          by_contra hnot_succ
          have hcond := (r.hactive_succ k).2
          have hnot_cond : ¬ (k ∈ r.active ∧ (∀ i, r.sample k i ∈ D) ∧
              ¬ (gradient f (r.x k) = 0 ∨ (‖r.g k‖ ≤ P.nuOpt ∧ r.eps k ≤ P.epsOpt))) :=
            fun h ↦ hnot_succ (hcond h)
          push Not at hnot_cond
          rcases hnot_cond ih (fun i ↦ hgood.1 k i ih) with hgrad0 | ⟨_, heps_le⟩
          · exact ha ⟨k, ih, hgrad0, hnot_succ⟩
          · linarith [r.eps_pos k ih]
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
        by_cases hnu_pos : ∃ nubar > 0, ∀ k, nubar ≤ r.nu k
        · left
          obtain ⟨nubar, hnubar_pos, hnubar_le⟩ := hnu_pos
          have hfin_null : ¬ ∃ᶠ k in atTop, ‖r.g k‖ ≤ r.nu k := by
            intro hfreq_null
            have hnu0 := tendsto_zero_of_infinitely_many_mul_shrink
              (fun k ↦ r.nu_nonneg k (hall_act k))
              (antitone_nat_of_succ_le fun k ↦ r.nu_antitone k (hall_act (k + 1)))
              hP_thetaNu.1.le hP_thetaNu.2
              (hfreq_null.mono fun k hk ↦ (r.hstep_null k (hall_act (k + 1)) hk).1)
            obtain ⟨k, hk⟩ := (hnu0.eventually (Iio_mem_nhds hnubar_pos)).exists
            linarith [hnubar_le k]
          rw [Filter.not_frequently, eventually_atTop] at hfin_null
          obtain ⟨K₀, hK₀⟩ := hfin_null
          push Not at hK₀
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
        · right
          have hnu_pos_all : ∀ k, 0 < r.nu k := by
            intro k
            induction k with
            | zero => rw [r.hnu0]; exact hP_nu0
            | succ k ih =>
              by_cases hle : ‖r.g k‖ ≤ r.nu k
              · rw [(r.hstep_null k (hall_act (k + 1)) hle).1]
                exact mul_pos hP_thetaNu.1 ih
              · push Not at hle
                rw [(r.hstep_armijo k (hall_act (k + 1)) hle).1]
                exact ih
          have hnu_lim : Tendsto r.nu atTop (𝓝 0) :=
            tendsto_zero_of_infinitely_many_mul_shrink
              (fun k ↦ r.nu_nonneg k (hall_act k))
              (antitone_nat_of_succ_le fun k ↦ r.nu_antitone k (hall_act (k + 1)))
              hP_thetaNu.1.le hP_thetaNu.2 (by
                by_contra hfin
                rw [Filter.not_frequently, eventually_atTop] at hfin
                obtain ⟨K₀, hK₀⟩ := hfin
                have hconst : ∀ m ≥ K₀, r.nu m = r.nu K₀ := by
                  intro m hm
                  induction m, hm using Nat.le_induction with
                  | base => rfl
                  | succ m hm ihm =>
                    by_cases hle : ‖r.g m‖ ≤ r.nu m
                    · exfalso; exact hK₀ m hm (r.hstep_null m (hall_act (m + 1)) hle).1
                    · push Not at hle
                      rw [(r.hstep_armijo m (hall_act (m + 1)) hle).1, ihm]
                refine hnu_pos ⟨r.nu K₀, hnu_pos_all K₀, fun k ↦ ?_⟩
                by_cases hk : k ≤ K₀
                · exact (antitone_nat_of_succ_le fun m ↦ r.nu_antitone m (hall_act (m + 1))) hk
                · push Not at hk; rw [hconst k hk.le])
          have heps_lim : Tendsto r.eps atTop (𝓝 0) := by
            refine tendsto_zero_of_infinitely_many_mul_shrink
              (fun k ↦ (r.eps_pos k (hall_act k)).le)
              (antitone_nat_of_succ_le fun k ↦ r.eps_antitone k (hall_act (k + 1)))
              hP_thetaEps.1.le hP_thetaEps.2 ?_
            by_contra hfin
            rw [Filter.not_frequently, eventually_atTop] at hfin
            obtain ⟨K₀, hK₀⟩ := hfin
            have hconst : ∀ m ≥ K₀, r.nu m = r.nu K₀ := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => rfl
              | succ m hm ihm =>
                by_cases hle : ‖r.g m‖ ≤ r.nu m
                · exfalso; exact hK₀ m hm (r.hstep_null m (hall_act (m + 1)) hle).2.1
                · push Not at hle
                  rw [(r.hstep_armijo m (hall_act (m + 1)) hle).1, ihm]
            obtain ⟨k, hk_ge, hk_lt⟩ :=
              ((eventually_ge_atTop K₀).and
                (hnu_lim.eventually (Iio_mem_nhds (hnu_pos_all K₀)))).exists
            rw [hconst k hk_ge] at hk_lt
            exact lt_irrefl _ hk_lt
          refine ⟨hall_act, hnu_lim, fun xbar hxbar ↦ ?_⟩
          have hg_mem_gradHull (k : ℕ) : r.g k ∈ gradHull f D (2 * r.eps k) (r.x k) := by
            rw [r.hg_def k (hall_act k)]
            let S_k : Set H :=
              insert (gradient f (r.x k)) (range (fun i ↦ gradient f (r.sample k i)))
            have hS_ne : S_k.Nonempty := ⟨gradient f (r.x k), mem_insert _ _⟩
            have hS_cl : IsClosed (convexHull ℝ S_k) :=
              (((Set.finite_range (fun i : Fin P.m ↦ gradient f (r.sample k i))).insert
                (gradient f (r.x k))).isCompact_convexHull (𝕜 := ℝ)).isClosed
            have hS_sub : convexHull ℝ S_k ⊆ gradHull f D (2 * r.eps k) (r.x k) := by
              refine convexHull_min ?_ (convex_gradHull f D (2 * r.eps k) (r.x k))
              rintro _ (rfl | ⟨i, rfl⟩)
              · exact gradient_mem_gradHull f D
                  (Metric.mem_ball_self (by linarith [r.eps_pos k (hall_act k)]))
                  (r.x_mem_D k (hall_act k))
              · have hb_c := Metric.mem_closedBall.1 (r.hsample_ball k i (hall_act k))
                have hb_o : r.sample k i ∈ Metric.ball (r.x k) (2 * r.eps k) := by
                  rw [Metric.mem_ball]; linarith [r.eps_pos k (hall_act k)]
                exact gradient_mem_gradHull f D hb_o (hgood.1 k i (hall_act k))
            exact hS_sub (projConvex_mem hS_cl (convex_convexHull ℝ S_k) hS_ne.convexHull 0)
          obtain ⟨φ, hφ, hx_sub, hg_sub⟩ := gs_cluster_point_has_zero_g_subseq r hall_act hbdd
            hxbar fun bnu₀ hbnu₀_pos N₀ hbnu₀_prop hx_conv ↦ by
              obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
                (hx_conv.eventually (Metric.ball_mem_nhds xbar hbnu₀_pos))
              obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
                (hnu_lim.eventually (Iio_mem_nhds hbnu₀_pos))
              let K₃ := max (max N₀ K₁) K₂
              have hconst : ∀ m ≥ K₃, r.nu m = r.nu K₃ := by
                intro m hm
                induction m, hm using Nat.le_induction with
                | base => rfl
                | succ m hm ihm =>
                  have hm_N₀ : N₀ ≤ m :=
                    (le_max_left N₀ K₁).trans ((le_max_left (max N₀ K₁) K₂).trans hm)
                  have hxm : ‖r.x m - xbar‖ ≤ bnu₀ := by
                    have hb := Metric.mem_ball.1
                      (hK₁ m ((le_max_right N₀ K₁).trans ((le_max_left (max N₀ K₁) K₂).trans hm)))
                    rw [dist_eq_norm] at hb; exact hb.le
                  have hgm : bnu₀ < ‖r.g m‖ := hbnu₀_prop m hm_N₀ hxm
                  have hnum : r.nu m < bnu₀ :=
                    hK₂ m ((le_max_right (max N₀ K₁) K₂).trans hm)
                  rw [(r.hstep_armijo m (hall_act (m + 1)) (hnum.trans hgm)).1, ihm]
              obtain ⟨k, hk_ge, hk_lt⟩ :=
                ((eventually_ge_atTop K₃).and
                  (hnu_lim.eventually (Iio_mem_nhds (hnu_pos_all K₃)))).exists
              rw [hconst k hk_ge] at hk_lt
              exact lt_irrefl _ hk_lt
          have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
              (fun z ↦ (f z : EReal)) xbar :=
            isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ xbar)
              hH.continuous_f.continuousOn
          have hpt_hzn : IsPointedCone
              (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar) :=
            (isDirectionallyLipschitzAt_iff_isPointedCone hF_lsc).1 (hf_dl xbar)
          have heps_sub : Tendsto (fun m ↦ 2 * r.eps (φ m)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (heps_lim.comp (StrictMono.tendsto_atTop hφ))
          exact tendsto_mem_innerErealClarkeSubdiff_of_gradHull
            isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn
            (fun y hy ↦ hH.differentiableAt hy) hpt_hzn
            hx_sub heps_sub (fun m ↦ hg_mem_gradHull (φ m)) hg_sub
      · left
        refine ⟨hall_act, hf_anti, tendsto_atBot.2 fun b ↦ ?_⟩
        obtain ⟨_, ⟨N, rfl⟩, hy_lt⟩ := not_bddBelow_iff.1 hbdd b
        exact eventually_atTop.2 ⟨N, fun n hn ↦ (hf_anti hn).trans hy_lt.le⟩
  · intro hf_lip ⟨hall_act, ⟨nubar, hnubar_pos, hnubar_le⟩, xbar, hx_lim, hfail⟩
    obtain ⟨L, hne_c, hsub_ball⟩ :=
      LocallyLipschitz.innerErealClarkeSubdiff_nonempty_and_compact hH hf_lip xbar
    have hzero_in :
        (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar := by
      rcases hfail with hemp | hzero | hnot_int
      · exact False.elim (hne_c.ne_empty hemp)
      · exact hzero
      · exfalso
        have hhzn_zero : innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar = {0} := by
          rw [← horizonCone_innerErealClarkeSubdiff_eq hne_c]
          ext w
          refine ⟨fun hw ↦ ?_, fun hw ↦ by
            rw [mem_singleton_iff.1 hw]; exact (isCone_horizonCone_of_nonempty hne_c).1⟩
          rw [mem_horizonCone_iff_exists_seq] at hw
          obtain ⟨y, t, hy, ht, ht0, hty⟩ := hw
          have hnorm_le : ‖w‖ ≤ 0 := le_of_tendsto_of_tendsto' hty.norm
            (by simpa using ht0.mul (tendsto_const_nhds (x := (L : ℝ)))) fun n ↦ by
              rw [norm_smul, Real.norm_of_nonneg (ht n).le]
              have hyL : ‖y n‖ ≤ L := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball (hy n)
              exact mul_le_mul_of_nonneg_left hyL (ht n).le
          exact mem_singleton_iff.2 (norm_le_zero_iff.1 hnorm_le)
        have hpol_univ :
            polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar) = univ := by
          rw [hhzn_zero]; ext v; simp [mem_polarSet_iff]
        rw [hpol_univ, interior_univ] at hnot_int
        exact hnot_int (mem_univ _)
    have hfin_null : ¬ ∃ᶠ k in atTop, ‖r.g k‖ ≤ r.nu k := by
      intro hfreq_null
      have hnu0 := tendsto_zero_of_infinitely_many_mul_shrink
        (fun k ↦ r.nu_nonneg k (hall_act k))
        (antitone_nat_of_succ_le fun k ↦ r.nu_antitone k (hall_act (k + 1)))
        hP_thetaNu.1.le hP_thetaNu.2
        (hfreq_null.mono fun k hk ↦ (r.hstep_null k (hall_act (k + 1)) hk).1)
      obtain ⟨k, hk⟩ := (hnu0.eventually (Iio_mem_nhds hnubar_pos)).exists
      linarith [hnubar_le k]
    rw [Filter.not_frequently, eventually_atTop] at hfin_null
    obtain ⟨K₀, hK₀⟩ := hfin_null
    push Not at hK₀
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
    let ε : ℝ := min P.eps0 (epsMin / 4)
    have hε_pos : 0 < ε := lt_min P.heps0_pos (by positivity)
    obtain ⟨τ, hτ_pos, Vbar, hV_open, ⟨y₀, hy₀_V⟩, hy_xbarD, hV_sub⟩ :=
      exists_local_uniform_sample_open hH P.hm hε_pos xbar (half_pos hnubar_pos)
    have hy₀_near : ∀ i, ‖y₀ i - xbar‖ < epsMin / 4 := by
      intro i
      have hb := Metric.mem_ball.1 (hy_xbarD y₀ hy₀_V i).1
      rw [dist_eq_norm] at hb
      exact hb.trans_le (min_le_right _ _)
    have hfreq_visit := hgood.2 hepsMin_pos hepsMin_le0 hτ_pos hV_open
      ⟨y₀, hy₀_V, hy₀_near⟩ hall_act ⟨0, fun k _ ↦ hepsMin_all k⟩ hx_lim.mapClusterPt
    obtain ⟨k, hk_ge, hxk_ball, hsk_V⟩ :=
      ((eventually_ge_atTop K₀).and_frequently hfreq_visit).exists
    have hrho0 : rhoEps f D ε xbar = 0 := by
      have h0_G : (0 : H) ∈ gradHull f D ε xbar := by
        have happrox := innerErealClarkeSubdiff_eq_iInter_gradHull
          isOpen_univ (mem_univ xbar) hH.continuous_f.continuousOn
          (LocallyLipschitz.isACOnSegmentsOn hf_lip)
          (by simpa [Set.compl_eq_univ_sdiff] using hH.ae_mem_D)
          (fun y hy ↦ hH.differentiableAt hy)
          ((isDirectionallyLipschitzAt_iff_isPointedCone
            (isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ xbar)
              hH.continuous_f.continuousOn)).1 (hf_dl xbar))
        rw [happrox] at hzero_in
        exact iInter₂_subset ε hε_pos hzero_in
      rw [rhoEps_def]
      exact Metric.infDist_zero_of_mem h0_G
    have hgk_le : ‖r.g k‖ ≤ nubar / 2 := by
      rw [r.hg_def k (hall_act k)]
      let S_ins : Set H :=
        insert (gradient f (r.x k)) (range (fun i ↦ gradient f (r.sample k i)))
      let S_rng : Set H := range (fun i ↦ gradient f (r.sample k i))
      have hS_ins_ne : S_ins.Nonempty := ⟨gradient f (r.x k), mem_insert _ _⟩
      have hS_ins_cl : IsClosed (convexHull ℝ S_ins) :=
        (((Set.finite_range (fun i : Fin P.m ↦ gradient f (r.sample k i))).insert
          (gradient f (r.x k))).isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hm_pos : 0 < P.m := Nat.lt_of_lt_of_le (Nat.succ_pos _) P.hm
      have hS_rng_ne : (convexHull ℝ S_rng).Nonempty :=
        ⟨gradient f (r.sample k (⟨0, hm_pos⟩ : Fin P.m)),
          subset_convexHull ℝ _ (mem_range_self (⟨0, hm_pos⟩ : Fin P.m))⟩
      have h1 : ‖projConvex (convexHull ℝ S_ins) 0‖ =
          Metric.infDist 0 (convexHull ℝ S_ins) := by
        simpa [dist_zero_left] using
          dist_projConvex_eq_infDist hS_ins_cl (convex_convexHull ℝ S_ins) hS_ins_ne.convexHull 0
      rw [h1]
      have h2 := Metric.infDist_le_infDist_of_subset (x := 0)
        (convexHull_mono (subset_insert (gradient f (r.x k)) S_rng)) hS_rng_ne
      have h3 := (hV_sub (r.x k) hxk_ball hsk_V).2
      linarith
    linarith [hK₀ k hk_ge, hnubar_le k]

end DeterministicConvergence

/-! ### Almost-Sure Main Convergence Theorem (`thm:convergence`) -/

section AlmostSureConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Theorem `thm:convergence`** (Convergence: `0 = ν_{opt} = ε_{opt}`, lines 1517–1552):
suppose `f : H → ℝ` satisfies `\mathcal{H}` and is directionally Lipschitz and absolutely
continuous on line segments, and let `R` be an adapted GS Algorithm run with `ν_0, ε_0 > 0`,
`θ_ε, θ_ν ∈ (0, 1)`, and `ε_{opt} = ν_{opt} = 0`. Then with probability 1, the algorithm does
not terminate in line `(ii)` and one of `(a)`, `(b)`, `(c)`, or `(d)` must occur; moreover, if
`f` is locally Lipschitz, outcome `(c)` cannot occur. -/
theorem gs_convergence_ae [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] [Nontrivial H]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D)
    (hf_dl : IsDirectionallyLipschitz (fun z ↦ (f z : EReal)))
    (hf_ac : IsACOnSegmentsOn f univ)
    {P : GSParams H} (hP_eps : P.epsOpt = 0) (hP_nu : P.nuOpt = 0)
    (hP_nu0 : 0 < P.nu0) (hP_thetaEps : P.thetaEps ∈ Ioo (0 : ℝ) 1)
    (hP_thetaNu : P.thetaNu ∈ Ioo (0 : ℝ) 1)
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R) :
    ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m),
      (∀ k i, k ∈ (R ω).active → (R ω).sample k i ∈ D) ∧
      ((∃ k₀ : ℕ, k₀ ∈ (R ω).active ∧ gradient f ((R ω).x k₀) = 0 ∧ k₀ + 1 ∉ (R ω).active) ∨
       ((∀ k, k ∈ (R ω).active) ∧ Antitone (fun k ↦ f ((R ω).x k)) ∧
         Tendsto (fun k ↦ f ((R ω).x k)) atTop atBot) ∨
       ((∀ k, k ∈ (R ω).active) ∧ (∃ nubar > 0, ∀ k, nubar ≤ (R ω).nu k) ∧
         ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
           (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
            (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
            -projConvex
              (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
              interior (polarSet
                (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)))) ∨
       ((∀ k, k ∈ (R ω).active) ∧ Tendsto (R ω).nu atTop (𝓝 0) ∧
         ∀ xbar : H, MapClusterPt xbar atTop (R ω).x →
           (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar)) ∧
      (LocallyLipschitz f →
        ¬ ((∀ k, k ∈ (R ω).active) ∧ (∃ nubar > 0, ∀ k, nubar ≤ (R ω).nu k) ∧
          ∃ xbar : H, Tendsto (R ω).x atTop (𝓝 xbar) ∧
            (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar = ∅ ∨
             (0 : H) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∨
             -projConvex
               (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∉
               interior (polarSet
                 (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))))) := by
  filter_upwards [ae_good_gs_sample_path hH hR] with ω hgood
  exact gs_convergence_deterministic hH hf_dl hf_ac hP_eps hP_nu hP_nu0 hP_thetaEps hP_thetaNu
    R hgood

end AlmostSureConvergence

end Papers.arxiv_2107_04918
