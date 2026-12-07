module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.AgentJacobianAndLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 3, Lemma 3.1 (``): Joint `(t, (X, V))` Local Lipschitz Flow

This module completes Lemma 3.1 (`main.tex:847-856`, ``) of
Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`): around every configuration
$(X_0, V_0) \in \mathcal{R} \cup \mathcal{S}_r^*$, there exist $\tau > 0$, an open neighborhood
$U \subseteq \mathcal{R} \cup \mathcal{S}_r^*$ of $(X_0, V_0)$, a local flow map
$\Phi : \mathbb{R} \to \text{AgentState} \to \text{AgentState}$, and a Lipschitz constant
$L \ge 0$ such that:
1. for every $z \in U$, $t \mapsto \Phi_t(z)$ is the unique `IsAgentTrajectory` on $(-\tau, \tau)$
   with $\Phi_0(z) = z$, and
2. $(t, z) \mapsto \Phi_t(z)$ is jointly $L$-Lipschitz on $(-\tau, \tau) \times U$.

## Main declarations

* `exists_tendsto_nhdsLT_of_dist_le`
* `exists_localFlow_lipschitzOnWith`

## Source correspondence

* Section 3, Lemma 3.1 (`main.tex:847-856`, ``):
  `Papers.arxiv_2110_08099.exists_localFlow_lipschitzOnWith`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

section JointLocalLipschitz

/-- Any map `F : ℝ → E` into a complete metric space that is `B`-Lipschitz on `[a, b)` (`a < b`)
admits a left limit as `t → b⁻`. -/
theorem exists_tendsto_nhdsLT_of_dist_le {E : Type*} [MetricSpace E] [CompleteSpace E]
    {a b B : ℝ} (hab : a < b) (hB : 0 ≤ B) {F : ℝ → E}
    (hlip : ∀ t₁ ∈ Ico a b, ∀ t₂ ∈ Ico a b, dist (F t₁) (F t₂) ≤ B * |t₁ - t₂|) :
    ∃ wStar : E, Tendsto F (𝓝[<] b) (𝓝 wStar) := by
  have : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot le_rfl
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
  let η : ℝ := min (b - a) (ε / (2 * (B + 1)))
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hab) (div_pos hε (by positivity))
  refine ⟨F '' Ioo (b - η) b, image_mem_map (Ioo_mem_nhdsLT (sub_lt_self b hη_pos)), ?_⟩
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  have hle1 : η ≤ b - a := min_le_left _ _
  have hle2 : η ≤ ε / (2 * (B + 1)) := min_le_right _ _
  have hs₁_mem : s₁ ∈ Ico a b := ⟨by linarith [hs₁.1], hs₁.2⟩
  have hs₂_mem : s₂ ∈ Ico a b := ⟨by linarith [hs₂.1], hs₂.2⟩
  have habs : |s₁ - s₂| < η := abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
  calc dist (F s₁) (F s₂)
      ≤ B * |s₁ - s₂| := hlip s₁ hs₁_mem s₂ hs₂_mem
    _ ≤ (B + 1) * |s₁ - s₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (B + 1) * η := mul_lt_mul_of_pos_left habs (by positivity)
    _ ≤ (B + 1) * (ε / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hle2 (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : (B + 1) ≠ 0)]
    _ < ε := half_lt_self hε

private def kernelFiniteBound (K : ℝ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun c ↦ |K ((c : ℝ) / N)|

private lemma kernelFiniteBound_nonneg (K : ℝ → ℝ) (N : ℕ) : 0 ≤ kernelFiniteBound K N :=
  (abs_nonneg (K ((0 : ℕ) / (N : ℝ)))).trans
    (Finset.le_sup' (fun c : ℕ ↦ |K ((c : ℝ) / N)|) (Finset.mem_range.mpr (Nat.succ_pos N)))

private lemma abs_resolvedWeightMatrix_le_kernelFiniteBound {N d : ℕ}
    (K : ℝ → ℝ) (X V : AgentPos N d) (sgn : ℝ) (i j : Fin N) :
    |resolvedWeightMatrix K X V sgn i j| ≤ kernelFiniteBound K N := by
  simp only [resolvedWeightMatrix_def, resolvedRankMass_def, kernelFiniteBound]
  refine Finset.le_sup' (fun c : ℕ ↦ |K ((c : ℝ) / N)|) (Finset.mem_range.mpr ?_)
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))

private lemma norm_resolvedAgentVelField_le_kernelFiniteBound {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) (X V : AgentPos N d) (sgn : ℝ) :
    ‖resolvedAgentVelField K X V sgn‖ ≤ 2 * kernelFiniteBound K N * ‖V‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMK := kernelFiniteBound_nonneg K N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [resolvedAgentVelField_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, resolvedWeightMatrix K X V sgn i j • (V j - V i)‖
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖resolvedWeightMatrix K X V sgn i j • (V j - V i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, kernelFiniteBound K N * (2 * ‖V‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (inv_nonneg.mpr hN_pos.le)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_resolvedWeightMatrix_le_kernelFiniteBound K X V sgn i j)
          ((norm_sub_le _ _).trans (by linarith [norm_le_pi_norm V j, norm_le_pi_norm V i]))
          (norm_nonneg _) hMK
    _ = 2 * kernelFiniteBound K N * ‖V‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

private lemma agentTrajectory_mono_Ioo {N d : ℕ} {K : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) {X V : ℝ → AgentPos N d}
    (htr : IsAgentTrajectory K (Ioo a₁ b₁) X V) :
    IsAgentTrajectory K (Ioo a₂ b₂) X V := by
  have hs : Ioo a₂ b₂ ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo ha hb
  have hsi : Ioo a₂ b₂ ⊆ interior (Ioo a₁ b₁) := by rw [interior_Ioo]; exact hs
  rw [isAgentTrajectory_iff, interior_Ioo]
  exact ⟨fun i ↦ ⟨(htr.1 i).1.mono hs, (htr.1 i).2.mono hs⟩,
    fun i t ht ↦ htr.2.1 i t (hsi ht),
    fun t ht ↦ htr.2.2.1 t (hsi ht),
    fun i t ht ↦ htr.2.2.2 i t (hsi ht)⟩

private def velDiff {N d : ℕ} (i j k : Fin N) (w : AgentState N d) : ℝ :=
  inner ℝ (w.2 i - w.2 k) ((dist (w.1 i) (w.1 k))⁻¹ • (w.1 i - w.1 k)) -
    inner ℝ (w.2 j - w.2 k) ((dist (w.1 j) (w.1 k))⁻¹ • (w.1 j - w.1 k))

private lemma exists_good_ball {N d : ℕ} (z₀ : AgentState N d)
    (h0 : isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2) :
    ∃ (r₁ c_vel : ℝ) (TiedPos : Finset (Fin N × Fin N × Fin N)),
      0 < r₁ ∧ 0 < c_vel ∧
      (∀ p ∈ TiedPos, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
        dist (z₀.1 p.1) (z₀.1 p.2.2) = dist (z₀.1 p.2.1) (z₀.1 p.2.2)) ∧
      (∀ w ∈ Metric.closedBall z₀ r₁,
        (isRegularAgentState w.1 w.2 ∨ isIsoRankRegularStateExt w.1 w.2) ∧
        (∀ p ∈ TiedPos, w.1 p.1 ≠ w.1 p.2.2 ∧ w.1 p.2.1 ≠ w.1 p.2.2 ∧
          c_vel ≤ velDiff p.1 p.2.1 p.2.2 w) ∧
        (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
          dist (z₀.1 i) (z₀.1 k) ≠ dist (z₀.1 j) (z₀.1 k) →
          dist (w.1 i) (w.1 k) ≠ dist (w.1 j) (w.1 k) ∧
          (dist (w.1 i) (w.1 k) < dist (w.1 j) (w.1 k) ↔
            dist (z₀.1 i) (z₀.1 k) < dist (z₀.1 j) (z₀.1 k))) ∧
        (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
          dist (z₀.1 i) (z₀.1 k) = dist (z₀.1 j) (z₀.1 k) →
          (i, j, k) ∈ TiedPos ∨ (j, i, k) ∈ TiedPos)) := by
  classical
  let AllT : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let Tied : Finset (Fin N × Fin N × Fin N) :=
    AllT.filter fun p ↦ dist (z₀.1 p.1) (z₀.1 p.2.2) = dist (z₀.1 p.2.1) (z₀.1 p.2.2)
  let Untied : Finset (Fin N × Fin N × Fin N) :=
    AllT.filter fun p ↦ dist (z₀.1 p.1) (z₀.1 p.2.2) ≠ dist (z₀.1 p.2.1) (z₀.1 p.2.2)
  let TiedPos : Finset (Fin N × Fin N × Fin N) :=
    Tied.filter fun p ↦ 0 < velDiff p.1 p.2.1 p.2.2 z₀
  have hTied_props : ∀ p ∈ Tied,
      z₀.1 p.1 ≠ z₀.1 p.2.2 ∧ z₀.1 p.2.1 ≠ z₀.1 p.2.2 ∧ velDiff p.1 p.2.1 p.2.2 z₀ ≠ 0 := by
    intro p hp
    obtain ⟨hpA, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hij, hik, hjk⟩ := (Finset.mem_filter.mp hpA).2
    rcases h0 with hreg | hsr
    · exact absurd hd (hreg p.1 p.2.1 p.2.2 hij hik hjk)
    · obtain ⟨h1, h2, h3⟩ := hsr.2 p.1 p.2.1 p.2.2 hij hik hjk hd
      exact ⟨h1, h2, sub_ne_zero.mpr h3⟩
  let c_vel : ℝ := if hne : TiedPos.Nonempty then
      (TiedPos.inf' hne fun p ↦ velDiff p.1 p.2.1 p.2.2 z₀) / 2
    else 1
  have hc_pos : 0 < c_vel := by
    dsimp only [c_vel]
    split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  have hc_le : ∀ p ∈ TiedPos, 2 * c_vel ≤ velDiff p.1 p.2.1 p.2.2 z₀ := fun p hp ↦ by
    have hne : TiedPos.Nonempty := ⟨p, hp⟩
    have hc_eq : c_vel = (TiedPos.inf' hne fun q ↦ velDiff q.1 q.2.1 q.2.2 z₀) / 2 := by
      dsimp only [c_vel]; split_ifs; rfl
    rw [hc_eq]
    linarith [Finset.inf'_le (fun q ↦ velDiff q.1 q.2.1 q.2.2 z₀) hp]
  have hpos_c (m : Fin N) : Continuous (fun w : AgentState N d ↦ w.1 m) :=
    (continuous_apply (A := fun _ : Fin N ↦ Space d) m).comp continuous_fst
  have hvel_c (m : Fin N) : Continuous (fun w : AgentState N d ↦ w.2 m) :=
    (continuous_apply (A := fun _ : Fin N ↦ Space d) m).comp continuous_snd
  have hev_untied : ∀ᶠ w in 𝓝 z₀, ∀ p ∈ Untied,
      dist (w.1 p.1) (w.1 p.2.2) ≠ dist (w.1 p.2.1) (w.1 p.2.2) ∧
      (dist (w.1 p.1) (w.1 p.2.2) < dist (w.1 p.2.1) (w.1 p.2.2) ↔
        dist (z₀.1 p.1) (z₀.1 p.2.2) < dist (z₀.1 p.2.1) (z₀.1 p.2.2)) := by
    refine (Filter.eventually_all_finset Untied).mpr fun p hp ↦ ?_
    have hd_ne : dist (z₀.1 p.1) (z₀.1 p.2.2) ≠ dist (z₀.1 p.2.1) (z₀.1 p.2.2) :=
      (Finset.mem_filter.mp hp).2
    have hcont_d : ContinuousAt
        (fun w : AgentState N d ↦ dist (w.1 p.1) (w.1 p.2.2) - dist (w.1 p.2.1) (w.1 p.2.2)) z₀ :=
      (((hpos_c p.1).dist (hpos_c p.2.2)).sub ((hpos_c p.2.1).dist (hpos_c p.2.2))).continuousAt
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · filter_upwards [hcont_d.eventually (Iio_mem_nhds (sub_neg.mpr hlt))] with w hw
      have hw_lt : dist (w.1 p.1) (w.1 p.2.2) < dist (w.1 p.2.1) (w.1 p.2.2) := sub_neg.mp hw
      exact ⟨hw_lt.ne, by simp [hw_lt, hlt]⟩
    · filter_upwards [hcont_d.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with w hw
      have hw_gt : dist (w.1 p.2.1) (w.1 p.2.2) < dist (w.1 p.1) (w.1 p.2.2) := sub_pos.mp hw
      exact ⟨hw_gt.ne', by simp [not_lt.mpr hw_gt.le, not_lt.mpr hgt.le]⟩
  have hev_tied : ∀ᶠ w in 𝓝 z₀, ∀ p ∈ TiedPos,
      w.1 p.1 ≠ w.1 p.2.2 ∧ w.1 p.2.1 ≠ w.1 p.2.2 ∧ c_vel ≤ velDiff p.1 p.2.1 p.2.2 w := by
    refine (Filter.eventually_all_finset TiedPos).mpr fun p hp ↦ ?_
    have hpT : p ∈ Tied := (Finset.mem_filter.mp hp).1
    obtain ⟨hne1, hne2, _⟩ := hTied_props p hpT
    have hev1 : ∀ᶠ w in 𝓝 z₀, w.1 p.1 ≠ w.1 p.2.2 :=
      (((hpos_c p.1).sub (hpos_c p.2.2)).continuousAt.eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne1))).mono fun w hw ↦ sub_ne_zero.mp hw
    have hev2 : ∀ᶠ w in 𝓝 z₀, w.1 p.2.1 ≠ w.1 p.2.2 :=
      (((hpos_c p.2.1).sub (hpos_c p.2.2)).continuousAt.eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne2))).mono fun w hw ↦ sub_ne_zero.mp hw
    have hvd_cont : ContinuousAt (velDiff p.1 p.2.1 p.2.2) z₀ := by
      unfold velDiff
      refine ContinuousAt.sub ?_ ?_
      · exact ((hvel_c p.1).sub (hvel_c p.2.2)).continuousAt.inner
          ((((hpos_c p.1).dist (hpos_c p.2.2)).continuousAt.inv₀
            (dist_ne_zero.mpr hne1)).smul ((hpos_c p.1).sub (hpos_c p.2.2)).continuousAt)
      · exact ((hvel_c p.2.1).sub (hvel_c p.2.2)).continuousAt.inner
          ((((hpos_c p.2.1).dist (hpos_c p.2.2)).continuousAt.inv₀
            (dist_ne_zero.mpr hne2)).smul ((hpos_c p.2.1).sub (hpos_c p.2.2)).continuousAt)
    have hgt_c : c_vel < velDiff p.1 p.2.1 p.2.2 z₀ := by linarith [hc_le p hp, hc_pos]
    filter_upwards [hev1, hev2, hvd_cont.eventually (Ioi_mem_nhds hgt_c)] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3.le⟩
  obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hev_untied.and hev_tied)
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hcover_tied : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      dist (z₀.1 i) (z₀.1 k) = dist (z₀.1 j) (z₀.1 k) →
      (i, j, k) ∈ TiedPos ∨ (j, i, k) ∈ TiedPos := by
    intro i j k hij hik hjk hd
    have hpT : (i, j, k) ∈ Tied :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩, hd⟩
    have hqT : (j, i, k) ∈ Tied :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, hjk, hik⟩, hd.symm⟩
    obtain ⟨_, _, hvn⟩ := hTied_props (i, j, k) hpT
    rcases lt_or_gt_of_ne hvn with hneg | hpos
    · right
      refine Finset.mem_filter.mpr ⟨hqT, ?_⟩
      have hanti : velDiff j i k z₀ = -velDiff i j k z₀ := by unfold velDiff; ring
      linarith
    · left
      exact Finset.mem_filter.mpr ⟨hpT, hpos⟩
  refine ⟨r₁, c_vel, TiedPos, hr₁_pos, hc_pos, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨hpT, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpA, hd⟩ := Finset.mem_filter.mp hpT
    obtain ⟨hij, hik, hjk⟩ := (Finset.mem_filter.mp hpA).2
    exact ⟨hij, hik, hjk, hd⟩
  · have hw_dist : dist w z₀ < r₀ :=
      (Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr₀_pos)
    obtain ⟨hu_w, ht_w⟩ := hball hw_dist
    have hunt : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        dist (z₀.1 i) (z₀.1 k) ≠ dist (z₀.1 j) (z₀.1 k) →
        dist (w.1 i) (w.1 k) ≠ dist (w.1 j) (w.1 k) ∧
        (dist (w.1 i) (w.1 k) < dist (w.1 j) (w.1 k) ↔
          dist (z₀.1 i) (z₀.1 k) < dist (z₀.1 j) (z₀.1 k)) := fun i j k hij hik hjk hd ↦
      hu_w (i, j, k)
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩, hd⟩)
    have hw_om : isRegularAgentState w.1 w.2 ∨ isIsoRankRegularStateExt w.1 w.2 := by
      by_cases hreg_w : isRegularAgentState w.1 w.2
      · exact Or.inl hreg_w
      · right
        rw [isRegularAgentState_iff_not_isIsoRankState, not_not] at hreg_w
        refine ⟨hreg_w, fun i j k hij hik hjk hdw ↦ ?_⟩
        by_cases hd0 : dist (z₀.1 i) (z₀.1 k) = dist (z₀.1 j) (z₀.1 k)
        · rcases hcover_tied i j k hij hik hjk hd0 with hp | hq
          · obtain ⟨h1, h2, h3⟩ := ht_w (i, j, k) hp
            dsimp only [velDiff] at h3
            exact ⟨h1, h2, sub_ne_zero.mp (by linarith [hc_pos])⟩
          · obtain ⟨h1, h2, h3⟩ := ht_w (j, i, k) hq
            dsimp only [velDiff] at h3
            exact ⟨h2, h1, sub_ne_zero.mp (by linarith [hc_pos])⟩
        · exact absurd hdw (hunt i j k hij hik hjk hd0).1
    exact ⟨hw_om, ht_w, hunt, hcover_tied⟩

private lemma mvt_lower_bound_on_Icc {a b c_vel : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ u ∈ Ioo a b, ∃ g' : ℝ, HasDerivAt g g' u ∧ c_vel ≤ g')
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hle : s₁ ≤ s₂) :
    c_vel * (s₂ - s₁) ≤ g s₂ - g s₁ := by
  have hinterior {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p < q) :
      c_vel * (q - p) ≤ g q - g p := by
    by_contra hlt_c
    push Not at hlt_c
    have hqp_pos : 0 < q - p := sub_pos.mpr hpq
    let m : ℝ := ((g q - g p) / (q - p) + c_vel) / 2
    have hm_lt : m < c_vel := by
      have hdiv : (g q - g p) / (q - p) < c_vel := (div_lt_iff₀ hqp_pos).mpr hlt_c
      dsimp only [m]; linarith
    have hgq_lt : g q - g p < m * (q - p) := by
      have hdiv : (g q - g p) / (q - p) < m := by
        have h1 : (g q - g p) / (q - p) < c_vel := (div_lt_iff₀ hqp_pos).mpr hlt_c
        dsimp only [m]; linarith
      exact (div_lt_iff₀ hqp_pos).mp hdiv
    let S : Set ℝ := {u | u ∈ Icc p q ∧ m * (u - p) ≤ g u - g p}
    have hp_S : p ∈ S := ⟨⟨le_rfl, hpq.le⟩, by simp⟩
    have hS_bdd : BddAbove S := ⟨q, fun _ hu ↦ hu.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.isClosed_le
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      ((hg_cont.mono (Icc_subset_Icc hp.1.le hq.2.le)).sub continuousOn_const)
    let uStar : ℝ := sSup S
    have hu_mem : uStar ∈ S := hS_closed.csSup_mem ⟨p, hp_S⟩ hS_bdd
    have hu_lt_q : uStar < q := lt_of_le_of_ne hu_mem.1.2 fun heq ↦ by
      rw [heq] at hu_mem; linarith [hu_mem.2]
    obtain ⟨g', hg'_d, hg'_ge⟩ := hg_deriv uStar ⟨hp.1.trans_le hu_mem.1.1, hu_lt_q.trans hq.2⟩
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hg'_d.hasDerivWithinAt).mono_left
      (nhdsWithin_mono uStar fun u (hu : u ∈ Ioi uStar) ↦
        ⟨Set.mem_Ici.mpr hu.le, Set.mem_compl_singleton_iff.mpr hu.ne'⟩)
    have hev := hsl.eventually (Ioi_mem_nhds (hm_lt.trans_le hg'_ge))
    obtain ⟨u, hu_sl, hu_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hu_lt_q)).exists
    have hu_pos : 0 < u - uStar := sub_pos.mpr hu_Ioo.1
    rw [slope_def_field, lt_div_iff₀ hu_pos] at hu_sl
    have hu_S : u ∈ S := ⟨⟨hu_mem.1.1.trans hu_Ioo.1.le, hu_Ioo.2.le⟩, by linarith [hu_mem.2]⟩
    exact not_lt_of_ge (le_csSup hS_bdd hu_S) hu_Ioo.1
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · let pseq (n : ℕ) : ℝ := s₁ + (s₂ - s₁) / ((n : ℝ) + 3)
    let qseq (n : ℕ) : ℝ := s₂ - (s₂ - s₁) / ((n : ℝ) + 3)
    have hpq (n : ℕ) : pseq n ∈ Ioo a b ∧ qseq n ∈ Ioo a b ∧ pseq n < qseq n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h3 : 3 * ((s₂ - s₁) / ((n : ℝ) + 3)) ≤ s₂ - s₁ := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        nlinarith [sub_pos.mpr hlt, Nat.cast_nonneg (α := ℝ) n]
      have hd_pos : 0 < (s₂ - s₁) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hlt) hn_pos
      exact ⟨⟨by dsimp only [pseq]; linarith [hs₁.1], by dsimp only [pseq]; linarith [hs₂.2]⟩,
        ⟨by dsimp only [qseq]; linarith [hs₁.1], by dsimp only [qseq]; linarith [hs₂.2]⟩,
        by dsimp only [pseq, qseq]; linarith⟩
    have hstep (n : ℕ) : c_vel * (qseq n - pseq n) ≤ g (qseq n) - g (pseq n) :=
      hinterior (hpq n).1 (hpq n).2.1 (hpq n).2.2
    have hzero : Tendsto (fun n : ℕ ↦ (s₂ - s₁) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hp_t : Tendsto pseq atTop (𝓝 s₁) := by simpa [pseq] using tendsto_const_nhds.add hzero
    have hq_t : Tendsto qseq atTop (𝓝 s₂) := by simpa [qseq] using tendsto_const_nhds.sub hzero
    have hp_mem : ∀ n : ℕ, pseq n ∈ Icc a b := fun n ↦ Ioo_subset_Icc_self (hpq n).1
    have hq_mem : ∀ n : ℕ, qseq n ∈ Icc a b := fun n ↦ Ioo_subset_Icc_self (hpq n).2.1
    have hgp : Tendsto (fun n ↦ g (pseq n)) atTop (𝓝 (g s₁)) :=
      (hg_cont s₁ hs₁).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_t
          (Filter.Eventually.of_forall hp_mem))
    have hgq : Tendsto (fun n ↦ g (qseq n)) atTop (𝓝 (g s₂)) :=
      (hg_cont s₂ hs₂).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_t
          (Filter.Eventually.of_forall hq_mem))
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hq_t.sub hp_t))
      (hgq.sub hgp) (Filter.Eventually.of_forall hstep)

private def clampedRoot (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  if 0 ≤ g t then sInf {s | s ∈ Icc 0 t ∧ 0 ≤ g s} else t

private lemma clampedRoot_spec {t c_vel : ℝ} (ht : 0 < t) (hc_pos : 0 < c_vel) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 t))
    (hg_inc : ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t, s₁ ≤ s₂ → c_vel * (s₂ - s₁) ≤ g s₂ - g s₁) :
    let r := clampedRoot t g
    r ∈ Icc 0 t ∧
    (∀ s ∈ Icc 0 t, s < r → g s < 0) ∧
    (∀ s ∈ Icc 0 t, r < s → 0 < g s) ∧
    (r < t → 0 ≤ g r) ∧
    (0 < r → g r ≤ 0) := by
  intro r
  by_cases hgt : 0 ≤ g t
  · let S : Set ℝ := {s | s ∈ Icc 0 t ∧ 0 ≤ g s}
    have hr_eq : r = sInf S := ite_eq_left_iff.mpr fun h ↦ absurd hgt h
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.le, le_rfl⟩, hgt⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hg_cont
    have hr_mem_S : r ∈ S := hr_eq ▸ hS_closed.csInf_mem hS_ne hS_bdd
    refine ⟨hr_mem_S.1, fun s hs hsr ↦ ?_, fun s hs hrs ↦ ?_, fun _ ↦ hr_mem_S.2, fun hr0 ↦ ?_⟩
    · by_contra hge
      push Not at hge
      have hle : r ≤ s := hr_eq ▸ csInf_le hS_bdd ⟨hs, hge⟩
      linarith
    · have hinc := hg_inc r hr_mem_S.1 s hs hrs.le
      have hpos : 0 < c_vel * (s - r) := mul_pos hc_pos (sub_pos.mpr hrs)
      linarith [hr_mem_S.2]
    · by_contra hpos_r
      push Not at hpos_r
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hg_cont r hr_mem_S.1) (g r / 2) (half_pos hpos_r)
      let u : ℝ := max (r / 2) (r - δ / 2)
      have hu_lt_r : u < r := max_lt (half_lt_self hr0) (by linarith)
      have hu_Icc : u ∈ Icc 0 t := ⟨(half_pos hr0).le.trans (le_max_left _ _),
        hu_lt_r.le.trans hr_mem_S.1.2⟩
      have hu_dist : dist u r < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt_r)]
        have hle : r - δ / 2 ≤ u := le_max_right _ _
        linarith
      have hgu_close := Real.dist_eq (g u) (g r) ▸ hδ_ball hu_Icc hu_dist
      have hgu_nn : 0 ≤ g u := by linarith [abs_lt.mp hgu_close]
      have hu_ge : r ≤ u := hr_eq ▸ csInf_le hS_bdd ⟨hu_Icc, hgu_nn⟩
      linarith
  · have hr_eq : r = t := ite_eq_right_iff.mpr fun h ↦ absurd h hgt
    have hgt_neg : g t < 0 := not_le.mp hgt
    rw [hr_eq]
    refine ⟨⟨ht.le, le_rfl⟩, fun s hs hst ↦ ?_, fun s hs hts ↦ absurd hts (not_lt.mpr hs.2),
      fun htt ↦ absurd htt (lt_irrefl t), fun _ ↦ hgt_neg.le⟩
    have hinc := hg_inc s hs t ⟨ht.le, le_rfl⟩ hst.le
    have hpos : 0 < c_vel * (t - s) := mul_pos hc_pos (sub_pos.mpr hst)
    linarith

private lemma norm_trajectory_sub_le_of_bound {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {a b s_end R_max : ℝ} (ha : a < 0) (hs0 : 0 ≤ s_end) (hsb : s_end < b)
    (hRmax : 0 ≤ R_max) {X V : ℝ → AgentPos N d}
    (htraj : IsAgentTrajectory K (Ioo a b) X V)
    (hbnd : ∀ s ∈ Icc 0 s_end, ‖(X s, V s)‖ ≤ R_max) :
    ∀ t₁ ∈ Icc 0 s_end, ∀ t₂ ∈ Icc 0 s_end,
      ‖(X t₁, V t₁) - (X t₂, V t₂)‖ ≤ (1 + 2 * kernelFiniteBound K N) * R_max * |t₁ - t₂| := by
  set B_vel : ℝ := (1 + 2 * kernelFiniteBound K N) * R_max
  have hMK_nn := kernelFiniteBound_nonneg K N
  have hB_nn : 0 ≤ B_vel := by positivity
  have hsub : Icc 0 s_end ⊆ Ioo a b := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hsb⟩
  have hlip_X (i : Fin N) :
      LipschitzOnWith (Real.toNNReal B_vel) (fun s ↦ X s i) (Icc 0 s_end) :=
    lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hs0 hB_nn
      ((htraj.1 i).1.mono hsub) fun u hu ↦ by
      have hu_int : u ∈ interior (Ioo a b) := by
        rw [interior_Ioo]; exact hsub (Ioo_subset_Icc_self hu)
      have hv_norm : ‖V u i‖ ≤ B_vel := by
        have h1 : ‖V u i‖ ≤ ‖V u‖ := norm_le_pi_norm (V u) i
        have h2 : ‖V u‖ ≤ ‖(X u, V u)‖ := le_max_right _ _
        have h3 : ‖(X u, V u)‖ ≤ R_max := hbnd u (Ioo_subset_Icc_self hu)
        calc ‖V u i‖ ≤ R_max := (h1.trans h2).trans h3
          _ = 1 * R_max := (one_mul _).symm
          _ ≤ (1 + 2 * kernelFiniteBound K N) * R_max :=
              mul_le_mul_of_nonneg_right (by linarith) hRmax
      exact ⟨V u i, (htraj.2.1 i u hu_int).hasDerivWithinAt, hv_norm⟩
  have hlip_V (i : Fin N) :
      LipschitzOnWith (Real.toNNReal B_vel) (fun s ↦ V s i) (Icc 0 s_end) :=
    lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hs0 hB_nn
      ((htraj.1 i).2.mono hsub) fun u hu ↦ by
      have hu_int : u ∈ interior (Ioo a b) := by
        rw [interior_Ioo]; exact hsub (Ioo_subset_Icc_self hu)
      have hf_norm : ‖resolvedAgentVelField K (X u) (V u) 1 i‖ ≤ B_vel := by
        have h1 := (norm_le_pi_norm (resolvedAgentVelField K (X u) (V u) 1) i).trans
          (norm_resolvedAgentVelField_le_kernelFiniteBound K (X u) (V u) 1)
        have h2 : ‖V u‖ ≤ R_max := (le_max_right _ _).trans (hbnd u (Ioo_subset_Icc_self hu))
        calc ‖resolvedAgentVelField K (X u) (V u) 1 i‖
            ≤ 2 * kernelFiniteBound K N * ‖V u‖ := h1
          _ ≤ 2 * kernelFiniteBound K N * R_max := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 + 2 * kernelFiniteBound K N) * R_max :=
              mul_le_mul_of_nonneg_right (by linarith) hRmax
      exact ⟨resolvedAgentVelField K (X u) (V u) 1 i, (htraj.2.2.2 i u hu_int).1, hf_norm⟩
  intro t₁ ht₁ t₂ ht₂
  have hbound : 0 ≤ B_vel * |t₁ - t₂| := mul_nonneg hB_nn (abs_nonneg _)
  refine max_le ((pi_norm_le_iff_of_nonneg hbound).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hbound).mpr fun i ↦ ?_)
  · have hd := (hlip_X i).dist_le_mul t₁ ht₁ t₂ ht₂
    rwa [Real.coe_toNNReal _ hB_nn, dist_eq_norm, Real.dist_eq] at hd
  · have hd := (hlip_V i).dist_le_mul t₁ ht₁ t₂ ht₂
    rwa [Real.coe_toNNReal _ hB_nn, dist_eq_norm, Real.dist_eq] at hd

private lemma forward_ball_confinement {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {z₀ z : AgentState N d} {r₁ τ a b : ℝ}
    (hr₁_pos : 0 < r₁) (hz : z ∈ Metric.ball z₀ (r₁ / 2))
    (ha : a < 0) (hb_le : b ≤ 2 * τ)
    (h2τ : (1 + 2 * kernelFiniteBound K N) * (‖z₀‖ + r₁ + 1) * (2 * τ) ≤ r₁ / 8)
    {X V : ℝ → AgentPos N d} (htraj : IsAgentTrajectory K (Ioo a b) X V)
    (hXz : X 0 = z.1) (hVz : V 0 = z.2) :
    (∀ t ∈ Ico 0 b, (X t, V t) ∈ Metric.closedBall z₀ (3 * r₁ / 4)) ∧
    ∀ t₁ ∈ Ico 0 b, ∀ t₂ ∈ Ico 0 b,
      ‖(X t₁, V t₁) - (X t₂, V t₂)‖ ≤
        (1 + 2 * kernelFiniteBound K N) * (‖z₀‖ + r₁ + 1) * |t₁ - t₂| := by
  set R_max : ℝ := ‖z₀‖ + r₁ + 1
  have hRmax_nn : 0 ≤ R_max := by positivity
  set B_vel : ℝ := (1 + 2 * kernelFiniteBound K N) * R_max
  have hBvel_nn : 0 ≤ B_vel := mul_nonneg (by linarith [kernelFiniteBound_nonneg K N]) hRmax_nn
  have hcont : ContinuousOn (fun s ↦ (X s, V s)) (Ico 0 b) :=
    ((continuousOn_pi.mpr fun i ↦ (htraj.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htraj.1 i).2)).mono (fun s hs ↦ ⟨ha.trans_le hs.1, hs.2⟩)
  have hstay : ∀ t ∈ Ico 0 b, (X t, V t) ∈ Metric.closedBall z₀ (3 * r₁ / 4) := by
    intro t ht
    by_contra h_out
    let S_out : Set ℝ := {s | s ∈ Icc 0 t ∧ 3 * r₁ / 4 ≤ dist (X s, V s) z₀}
    have hS_ne : S_out.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩,
      (not_le.mp fun hle ↦ h_out (Metric.mem_closedBall.mpr hle)).le⟩
    have hS_bdd : BddBelow S_out := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S_out := isClosed_Icc.isClosed_le continuousOn_const
      (continuous_dist.comp_continuousOn
        ((hcont.mono fun s (hs : s ∈ Icc 0 t) ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩).prodMk
          continuousOn_const))
    let t_exit : ℝ := sInf S_out
    have htex_mem : t_exit ∈ S_out := hS_closed.csInf_mem hS_ne hS_bdd
    have hz_dist : dist z z₀ < r₁ / 2 := Metric.mem_ball.mp hz
    have h0_dist : dist (X 0, V 0) z₀ < r₁ / 2 := by rwa [hXz, hVz]
    have htex_pos : 0 < t_exit := lt_of_le_of_ne htex_mem.1.1 fun h0_eq ↦ by
      rw [← h0_eq] at htex_mem; linarith [htex_mem.2]
    have hin_ball : ∀ s ∈ Icc 0 t_exit, ‖(X s, V s)‖ ≤ R_max := fun s hs ↦ by
      have hd_le : dist (X s, V s) z₀ ≤ 3 * r₁ / 4 := by
        rcases eq_or_lt_of_le hs.2 with hs_eq | hslt
        · rw [hs_eq]
          by_contra hgt
          push Not at hgt
          have hc_d : ContinuousOn (fun u ↦ dist (X u, V u) z₀) (Icc 0 t) :=
            continuous_dist.comp_continuousOn
              ((hcont.mono fun u (hu : u ∈ Icc 0 t) ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩).prodMk
                continuousOn_const)
          let ε_d : ℝ := (dist (X t_exit, V t_exit) z₀ - 3 * r₁ / 4) / 2
          obtain ⟨δ, hδ_pos, hδ_b⟩ :=
            Metric.continuousWithinAt_iff.mp (hc_d t_exit htex_mem.1) ε_d
              (by dsimp only [ε_d]; linarith)
          let u : ℝ := max (t_exit / 2) (t_exit - δ / 2)
          have hu_lt_s : u < t_exit := max_lt (half_lt_self htex_pos) (by linarith)
          have hu_Icc : u ∈ Icc 0 t := ⟨(half_pos htex_pos).le.trans (le_max_left _ _),
            hu_lt_s.le.trans htex_mem.1.2⟩
          have hu_dist : dist u t_exit < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt_s)]
            have hle : t_exit - δ / 2 ≤ u := le_max_right _ _
            linarith
          have hdu_close :=
            Real.dist_eq (dist (X u, V u) z₀) (dist (X t_exit, V t_exit) z₀) ▸
              hδ_b hu_Icc hu_dist
          have hdu_ge : 3 * r₁ / 4 ≤ dist (X u, V u) z₀ := by
            dsimp only [ε_d] at hdu_close; linarith [abs_lt.mp hdu_close]
          have hu_ge : t_exit ≤ u := csInf_le hS_bdd ⟨hu_Icc, hdu_ge⟩
          linarith
        · by_contra hgt
          push Not at hgt
          have hs_ge : t_exit ≤ s :=
            csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans htex_mem.1.2⟩, hgt.le⟩
          linarith
      have hnorm_le : ‖(X s, V s)‖ ≤ dist (X s, V s) z₀ + ‖z₀‖ := by
        rw [dist_eq_norm]
        calc ‖(X s, V s)‖ = ‖((X s, V s) - z₀) + z₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖(X s, V s) - z₀‖ + ‖z₀‖ := norm_add_le _ _
      dsimp only [R_max]
      linarith
    have hstep := norm_trajectory_sub_le_of_bound ha htex_pos.le
      (htex_mem.1.2.trans_lt ht.2) hRmax_nn htraj hin_ball
      t_exit ⟨htex_pos.le, le_rfl⟩ 0 ⟨le_rfl, htex_pos.le⟩
    rw [hXz, hVz, Prod.mk.eta, sub_zero, abs_of_pos htex_pos, ← dist_eq_norm] at hstep
    have htex_le_2τ : t_exit ≤ 2 * τ := (htex_mem.1.2.trans ht.2.le).trans hb_le
    have hdist_ex : dist (X t_exit, V t_exit) z ≤ r₁ / 8 :=
      (hstep.trans (mul_le_mul_of_nonneg_left htex_le_2τ hBvel_nn)).trans h2τ
    have htri := dist_triangle (X t_exit, V t_exit) z z₀
    linarith [htex_mem.2]
  refine ⟨hstay, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  let s_end : ℝ := max t₁ t₂
  have hs0 : 0 ≤ s_end := ht₁.1.trans (le_max_left _ _)
  have hsb : s_end < b := max_lt ht₁.2 ht₂.2
  refine norm_trajectory_sub_le_of_bound ha hs0 hsb hRmax_nn htraj (fun s hs ↦ ?_)
    t₁ ⟨ht₁.1, le_max_left _ _⟩ t₂ ⟨ht₂.1, le_max_right _ _⟩
  have hd := Metric.mem_closedBall.mp (hstay s ⟨hs.1, hs.2.trans_lt hsb⟩)
  have hnorm_le : ‖(X s, V s)‖ ≤ dist (X s, V s) z₀ + ‖z₀‖ := by
    rw [dist_eq_norm]
    calc ‖(X s, V s)‖ = ‖((X s, V s) - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖(X s, V s) - z₀‖ + ‖z₀‖ := norm_add_le _ _
  dsimp only [R_max]; linarith

private lemma exists_forward_trajectory_two_tau {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {z₀ z : AgentState N d} {r₁ τ : ℝ}
    (hr₁_pos : 0 < r₁) (hτ_pos : 0 < τ)
    (hball_om : ∀ w ∈ Metric.closedBall z₀ r₁,
      isRegularAgentState w.1 w.2 ∨ isIsoRankRegularStateExt w.1 w.2)
    (h2τ : (1 + 2 * kernelFiniteBound K N) * (‖z₀‖ + r₁ + 1) * (2 * τ) ≤ r₁ / 8)
    (hz : z ∈ Metric.ball z₀ (r₁ / 2)) :
    ∃ δ_z > 0, ∃ X V : ℝ → AgentPos N d,
      X 0 = z.1 ∧ V 0 = z.2 ∧ IsAgentTrajectory K (Ioo (-δ_z) (2 * τ)) X V := by
  classical
  have hz_om : isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2 :=
    hball_om z (Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hz).le.trans (by linarith)))
  obtain ⟨δ₀, hδ₀_pos, X_init, V_init, htr_init, hXi0, hVi0, _, _⟩ :=
    exists_unique_local_agentTrajectory K hz_om
  let δ_z : ℝ := min δ₀ (2 * τ)
  have hδz_pos : 0 < δ_z := lt_min hδ₀_pos (by positivity)
  have htr_δz : IsAgentTrajectory K (Ioo (-δ_z) δ_z) X_init V_init :=
    agentTrajectory_mono_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) htr_init
  let B_set : Set ℝ := {b | b ∈ Ioc 0 (2 * τ) ∧
    ∃ X V : ℝ → AgentPos N d, IsAgentTrajectory K (Ioo (-δ_z) b) X V ∧ X 0 = z.1 ∧ V 0 = z.2}
  have hδz_mem : δ_z ∈ B_set :=
    ⟨⟨hδz_pos, min_le_right _ _⟩, X_init, V_init, htr_δz, hXi0, hVi0⟩
  have hB_ne : B_set.Nonempty := ⟨δ_z, hδz_mem⟩
  have hB_bdd : BddAbove B_set := ⟨2 * τ, fun _ hb ↦ hb.1.2⟩
  let T_sup : ℝ := sSup B_set
  have hT_pos : 0 < T_sup := hδz_pos.trans_le (le_csSup hB_bdd hδz_mem)
  have hT_le : T_sup ≤ 2 * τ := csSup_le hB_ne fun _ hb ↦ hb.1.2
  have hex_witness (t : ℝ) (ht : t < T_sup) : ∃ b ∈ B_set, max 0 t < b := by
    have hlt_sup : max 0 t < T_sup := max_lt hT_pos ht
    exact (lt_csSup_iff hB_bdd hB_ne).mp hlt_sup
  let b_of (t : ℝ) (ht : t < T_sup) : ℝ := (hex_witness t ht).choose
  let X_of (t : ℝ) (ht : t < T_sup) : ℝ → AgentPos N d :=
    (hex_witness t ht).choose_spec.1.2.choose
  let V_of (t : ℝ) (ht : t < T_sup) : ℝ → AgentPos N d :=
    (hex_witness t ht).choose_spec.1.2.choose_spec.choose
  have h_of_spec (t : ℝ) (ht : t < T_sup) :
      max 0 t < b_of t ht ∧
      IsAgentTrajectory K (Ioo (-δ_z) (b_of t ht)) (X_of t ht) (V_of t ht) ∧
      X_of t ht 0 = z.1 ∧ V_of t ht 0 = z.2 := by
    have h1 := (hex_witness t ht).choose_spec
    exact ⟨h1.2, h1.1.2.choose_spec.choose_spec⟩
  let X_max (t : ℝ) : AgentPos N d := if ht : t < T_sup then X_of t ht t else z.1
  let V_max (t : ℝ) : AgentPos N d := if ht : t < T_sup then V_of t ht t else z.2
  have h_agree_any {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T_sup) {Xb Vb : ℝ → AgentPos N d}
      (htrb : IsAgentTrajectory K (Ioo (-δ_z) b) Xb Vb) (hXb0 : Xb 0 = z.1) (hVb0 : Vb 0 = z.2) :
      ∀ t ∈ Ioo (-δ_z) b, X_max t = Xb t ∧ V_max t = Vb t := by
    intro t ht
    have htT : t < T_sup := ht.2.trans_le hbT
    obtain ⟨hbt, htr_of, hXo0, hVo0⟩ := h_of_spec t htT
    let bm : ℝ := min b (b_of t htT)
    have hbm_pos : 0 < bm := lt_min hb0 ((le_max_left 0 t).trans_lt hbt)
    have heq := agentTrajectory_unique_on_Ioo
      (agentTrajectory_mono_Ioo le_rfl (min_le_right _ _) htr_of)
      (agentTrajectory_mono_Ioo le_rfl (min_le_left _ _) htrb)
      (t₀ := 0) ⟨neg_lt_zero.mpr hδz_pos, hbm_pos⟩
      (hXo0.trans hXb0.symm) (hVo0.trans hVb0.symm)
      t ⟨ht.1, lt_min ht.2 ((le_max_right 0 t).trans_lt hbt)⟩
    exact ⟨(dite_eq_left_iff.mpr fun h ↦ absurd htT h).trans heq.1,
      (dite_eq_left_iff.mpr fun h ↦ absurd htT h).trans heq.2⟩
  have hmax_traj : IsAgentTrajectory K (Ioo (-δ_z) T_sup) X_max V_max := by
    rw [isAgentTrajectory_iff, interior_Ioo]
    have hlocal (t : ℝ) (ht : t ∈ Ioo (-δ_z) T_sup) :
        ∃ b ∈ Ioo 0 (T_sup + 1), b ≤ T_sup ∧ t ∈ Ioo (-δ_z) b ∧
          ∃ Xb Vb : ℝ → AgentPos N d,
            IsAgentTrajectory K (Ioo (-δ_z) b) Xb Vb ∧
            (∀ s ∈ Ioo (-δ_z) b, X_max s = Xb s ∧ V_max s = Vb s) := by
      obtain ⟨b, hbB, hbt⟩ := hex_witness t ht.2
      obtain ⟨Xb, Vb, htrb, hXb0, hVb0⟩ := hbB.2
      have hb_le : b ≤ T_sup := le_csSup hB_bdd hbB
      exact ⟨b, ⟨hbB.1.1, hb_le.trans_lt (lt_add_one T_sup)⟩, hb_le,
        ⟨ht.1, (le_max_right 0 t).trans_lt hbt⟩,
        Xb, Vb, htrb, h_agree_any hbB.1.1 hb_le htrb hXb0 hVb0⟩
    refine ⟨fun i ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · obtain ⟨b, _, _, htb, Xb, _, htrb, hag⟩ := hlocal t ht
      exact (((htrb.1 i).1.continuousAt (Ioo_mem_nhds htb.1 htb.2)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds htb.1 htb.2) fun s hs ↦
          (congrFun (hag s hs).1 i).symm)).continuousWithinAt
    · obtain ⟨b, _, _, htb, _, Vb, htrb, hag⟩ := hlocal t ht
      exact (((htrb.1 i).2.continuousAt (Ioo_mem_nhds htb.1 htb.2)).congr
        (Filter.Eventually.mono (Ioo_mem_nhds htb.1 htb.2) fun s hs ↦
          (congrFun (hag s hs).2 i).symm)).continuousWithinAt
    · obtain ⟨b, _, _, htb, Xb, Vb, htrb, hag⟩ := hlocal t ht
      rw [(hag t htb).2]
      exact (htrb.2.1 i t (by rw [interior_Ioo]; exact htb)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds htb.1 htb.2) fun s hs ↦ congrFun (hag s hs).1 i)
    · obtain ⟨b, _, _, htb, Xb, Vb, htrb, hag⟩ := hlocal t ht
      rw [(hag t htb).1, (hag t htb).2]
      exact htrb.2.2.1 t (by rw [interior_Ioo]; exact htb)
    · obtain ⟨b, _, _, htb, Xb, Vb, htrb, hag⟩ := hlocal t ht
      obtain ⟨hr, hl⟩ := htrb.2.2.2 i t (by rw [interior_Ioo]; exact htb)
      have hev : (fun s ↦ V_max s i) =ᶠ[𝓝 t] fun s ↦ Vb s i :=
        Filter.Eventually.mono (Ioo_mem_nhds htb.1 htb.2) fun s hs ↦ congrFun (hag s hs).2 i
      rw [(hag t htb).1, (hag t htb).2]
      exact ⟨hr.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
        hl.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩
  have h0_agree := h_agree_any hδz_pos (le_csSup hB_bdd hδz_mem) htr_δz hXi0 hVi0
    0 ⟨neg_lt_zero.mpr hδz_pos, hδz_pos⟩
  have hXm0 : X_max 0 = z.1 := h0_agree.1.trans hXi0
  have hVm0 : V_max 0 = z.2 := h0_agree.2.trans hVi0
  have hT_eq : T_sup = 2 * τ := by
    refine le_antisymm hT_le ?_
    by_contra hlt_2τ
    push Not at hlt_2τ
    obtain ⟨hstay, hlip_t⟩ := forward_ball_confinement hr₁_pos hz (neg_lt_zero.mpr hδz_pos)
      hT_le h2τ hmax_traj hXm0 hVm0
    set B_vel : ℝ := (1 + 2 * kernelFiniteBound K N) * (‖z₀‖ + r₁ + 1)
    have hB_nn : 0 ≤ B_vel :=
      mul_nonneg (by linarith [kernelFiniteBound_nonneg K N]) (by positivity)
    obtain ⟨wStar, h_tend⟩ := exists_tendsto_nhdsLT_of_dist_le hT_pos hB_nn
      (F := fun s ↦ (X_max s, V_max s)) fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [dist_eq_norm]; exact hlip_t t₁ ht₁ t₂ ht₂
    have : (𝓝[<] T_sup).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hw_closed : wStar ∈ Metric.closedBall z₀ (3 * r₁ / 4) :=
      Metric.isClosed_closedBall.mem_of_tendsto h_tend
        (Filter.Eventually.mono (Ico_mem_nhdsLT hT_pos) fun s hs ↦ hstay s hs)
    have hw_om : isRegularAgentState wStar.1 wStar.2 ∨ isIsoRankRegularStateExt wStar.1 wStar.2 :=
      hball_om wStar (Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp hw_closed).trans (by linarith)))
    obtain ⟨η, hη_pos, X_ext, V_ext, htr_ext, hag_ext, _, _⟩ :=
      agentTrajectory_extend_right_of_tendsto
        (by linarith [hδz_pos, hT_pos] : -δ_z < T_sup) hmax_traj h_tend hw_om
    let b' : ℝ := min (2 * τ) (T_sup + η / 2)
    have hb'_gt : T_sup < b' := lt_min hlt_2τ (by linarith)
    have htr_b' : IsAgentTrajectory K (Ioo (-δ_z) b') X_ext V_ext :=
      agentTrajectory_mono_Ioo le_rfl ((min_le_right _ _).trans (by linarith)) htr_ext
    have h0_ext := hag_ext 0 ⟨neg_lt_zero.mpr hδz_pos, hT_pos⟩
    have hb'_B : b' ∈ B_set := ⟨⟨hT_pos.trans hb'_gt, min_le_left _ _⟩,
      X_ext, V_ext, htr_b', h0_ext.1.trans hXm0, h0_ext.2.trans hVm0⟩
    exact not_lt_of_ge (le_csSup hB_bdd hb'_B) hb'_gt
  refine ⟨δ_z, hδz_pos, X_max, V_max, hXm0, hVm0, ?_⟩
  rwa [← hT_eq]

private lemma forward_good_interval_bound {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {a₁ a₂ b u₁ u₂ : ℝ} (hu₁₂ : u₁ ≤ u₂)
    (hsub₁ : Icc u₁ u₂ ⊆ Ioo a₁ b) (hsub₂ : Icc u₁ u₂ ⊆ Ioo a₂ b)
    (hsmall : (1 + 2 * kernelFiniteBound K N) * (u₂ - u₁) ≤ 1 / 2)
    {X V Y W : ℝ → AgentPos N d}
    (hX_tr : IsAgentTrajectory K (Ioo a₁ b) X V)
    (hY_tr : IsAgentTrajectory K (Ioo a₂ b) Y W)
    (hgood : ∀ s ∈ Ioo u₁ u₂,
      isRegularAgentState (X s) (V s) ∧ isRegularAgentState (Y s) (W s) ∧
      ∀ i j : Fin N, j ≠ i →
        resolvedWeightMatrix K (X s) (V s) 1 i j = resolvedWeightMatrix K (Y s) (W s) 1 i j) :
    ‖(X u₂, V u₂) - (Y u₂, W u₂)‖ ≤ 2 * ‖(X u₁, V u₁) - (Y u₁, W u₁)‖ := by
  set D : ℝ → AgentState N d := fun s ↦ (X s, V s) - (Y s, W s)
  rcases eq_or_lt_of_le hu₁₂ with rfl | hlt_u
  · linarith [norm_nonneg (D u₁)]
  · have hD_cont : ContinuousOn D (Icc u₁ u₂) :=
      (((continuousOn_pi.mpr fun i ↦ (hX_tr.1 i).1.mono hsub₁).prodMk
        (continuousOn_pi.mpr fun i ↦ (hX_tr.1 i).2.mono hsub₁)).sub
        ((continuousOn_pi.mpr fun i ↦ (hY_tr.1 i).1.mono hsub₂).prodMk
          (continuousOn_pi.mpr fun i ↦ (hY_tr.1 i).2.mono hsub₂)))
    obtain ⟨sStar, hs_mem, hs_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨u₁, le_rfl, hu₁₂⟩ hD_cont.norm
    set M_D : ℝ := ‖D sStar‖
    have hMD_nn : 0 ≤ M_D := norm_nonneg _
    set C_K : ℝ := 1 + 2 * kernelFiniteBound K N
    have hCK_nn : 0 ≤ C_K := by dsimp only [C_K]; linarith [kernelFiniteBound_nonneg K N]
    have hCM_nn : 0 ≤ C_K * M_D := mul_nonneg hCK_nn hMD_nn
    have hlip_DX (i : Fin N) :
        LipschitzOnWith (Real.toNNReal (C_K * M_D)) (fun s ↦ X s i - Y s i) (Icc u₁ sStar) :=
      lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hs_mem.1 hCM_nn
        (((hX_tr.1 i).1.mono (Icc_subset_Icc_right hs_mem.2 |>.trans hsub₁)).sub
          ((hY_tr.1 i).1.mono (Icc_subset_Icc_right hs_mem.2 |>.trans hsub₂)))
        fun s hs ↦ by
          have hs_u : s ∈ Ioo u₁ u₂ := ⟨hs.1, hs.2.trans_le hs_mem.2⟩
          have hs1 : s ∈ interior (Ioo a₁ b) := by
            rw [interior_Ioo]; exact hsub₁ (Ioo_subset_Icc_self hs_u)
          have hs2 : s ∈ interior (Ioo a₂ b) := by
            rw [interior_Ioo]; exact hsub₂ (Ioo_subset_Icc_self hs_u)
          have hv_le : ‖V s i - W s i‖ ≤ C_K * M_D := by
            have h1 : ‖V s i - W s i‖ ≤ ‖V s - W s‖ := norm_le_pi_norm (V s - W s) i
            have h2 : ‖V s - W s‖ ≤ ‖D s‖ := le_max_right _ _
            have h3 : ‖D s‖ ≤ M_D := hs_max (Ioo_subset_Icc_self hs_u)
            calc ‖V s i - W s i‖ ≤ M_D := (h1.trans h2).trans h3
              _ = 1 * M_D := (one_mul _).symm
              _ ≤ C_K * M_D := mul_le_mul_of_nonneg_right
                  (by dsimp only [C_K]; linarith [kernelFiniteBound_nonneg K N]) hMD_nn
          exact ⟨V s i - W s i,
            ((hX_tr.2.1 i s hs1).fun_sub (hY_tr.2.1 i s hs2)).hasDerivWithinAt, hv_le⟩
    have hlip_DV (i : Fin N) :
        LipschitzOnWith (Real.toNNReal (C_K * M_D)) (fun s ↦ V s i - W s i) (Icc u₁ sStar) :=
      lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hs_mem.1 hCM_nn
        (((hX_tr.1 i).2.mono (Icc_subset_Icc_right hs_mem.2 |>.trans hsub₁)).sub
          ((hY_tr.1 i).2.mono (Icc_subset_Icc_right hs_mem.2 |>.trans hsub₂)))
        fun s hs ↦ by
          have hs_u : s ∈ Ioo u₁ u₂ := ⟨hs.1, hs.2.trans_le hs_mem.2⟩
          obtain ⟨hregX, hregY, hw_eq⟩ := hgood s hs_u
          have hs1 : s ∈ interior (Ioo a₁ b) := by
            rw [interior_Ioo]; exact hsub₁ (Ioo_subset_Icc_self hs_u)
          have hs2 : s ∈ interior (Ioo a₂ b) := by
            rw [interior_Ioo]; exact hsub₂ (Ioo_subset_Icc_self hs_u)
          have hdX := hX_tr.hasDerivAt_vel_of_isRegularAgentState hs1 hregX i
          dsimp only at hdX
          rw [← resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState
            K hregX 1 i] at hdX
          have hdY := hY_tr.hasDerivAt_vel_of_isRegularAgentState hs2 hregY i
          dsimp only at hdY
          rw [← resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState
            K hregY 1 i] at hdY
          have hdiff_eq : resolvedAgentVelField K (X s) (V s) 1 i -
              resolvedAgentVelField K (Y s) (W s) 1 i =
              resolvedAgentVelField K (X s) (V s - W s) 1 i := by
            rw [resolvedAgentVelField_def, resolvedAgentVelField_def, resolvedAgentVelField_def,
              ← smul_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hji : j = i
            · subst hji; simp
            · have hw_ji := hw_eq i j hji
              have hw_sub : resolvedWeightMatrix K (X s) (V s - W s) 1 i j =
                  resolvedWeightMatrix K (X s) (V s) 1 i j := by
                simp only [resolvedWeightMatrix_def,
                  resolvedRankMass_eq_rankMass_of_isRegularAgentState hregX,
                  resolvedRankMass_eq_rankMass_of_isRegularAgentState
                    (show isRegularAgentState (X s) (V s - W s) from hregX)]
              rw [← hw_ji, hw_sub, ← smul_sub]
              congr 1
              simp only [Pi.sub_apply]
              abel
          have hf_le : ‖resolvedAgentVelField K (X s) (V s) 1 i -
              resolvedAgentVelField K (Y s) (W s) 1 i‖ ≤ C_K * M_D := by
            rw [hdiff_eq]
            have h1 := (norm_le_pi_norm (resolvedAgentVelField K (X s) (V s - W s) 1) i).trans
              (norm_resolvedAgentVelField_le_kernelFiniteBound K (X s) (V s - W s) 1)
            have h2 : ‖V s - W s‖ ≤ M_D :=
              (le_max_right _ _).trans (hs_max (Ioo_subset_Icc_self hs_u))
            calc ‖resolvedAgentVelField K (X s) (V s - W s) 1 i‖
                ≤ 2 * kernelFiniteBound K N * ‖V s - W s‖ := h1
              _ ≤ 2 * kernelFiniteBound K N * M_D :=
                  mul_le_mul_of_nonneg_left h2
                    (mul_nonneg zero_le_two (kernelFiniteBound_nonneg K N))
              _ ≤ C_K * M_D := mul_le_mul_of_nonneg_right (by dsimp only [C_K]; linarith) hMD_nn
          exact ⟨_, (hdX.fun_sub hdY).hasDerivWithinAt, hf_le⟩
    have hD_step : ‖D sStar - D u₁‖ ≤ C_K * M_D * (sStar - u₁) := by
      have hbnd_nn : 0 ≤ C_K * M_D * (sStar - u₁) :=
        mul_nonneg hCM_nn (sub_nonneg.mpr hs_mem.1)
      refine max_le ((pi_norm_le_iff_of_nonneg hbnd_nn).mpr fun i ↦ ?_)
        ((pi_norm_le_iff_of_nonneg hbnd_nn).mpr fun i ↦ ?_)
      · have hd := (hlip_DX i).dist_le_mul sStar ⟨hs_mem.1, le_rfl⟩ u₁ ⟨le_rfl, hs_mem.1⟩
        rw [Real.coe_toNNReal _ hCM_nn, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_mem.1),
          dist_eq_norm] at hd
        simpa [D] using hd
      · have hd := (hlip_DV i).dist_le_mul sStar ⟨hs_mem.1, le_rfl⟩ u₁ ⟨le_rfl, hs_mem.1⟩
        rw [Real.coe_toNNReal _ hCM_nn, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_mem.1),
          dist_eq_norm] at hd
        simpa [D] using hd
    have hMD_half : C_K * M_D * (sStar - u₁) ≤ (1 / 2) * M_D := by
      calc C_K * M_D * (sStar - u₁)
          ≤ C_K * M_D * (u₂ - u₁) :=
            mul_le_mul_of_nonneg_left (by linarith [hs_mem.2]) hCM_nn
        _ = M_D * (C_K * (u₂ - u₁)) := by ring
        _ ≤ M_D * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hMD_nn
        _ = (1 / 2) * M_D := mul_comm _ _
    have hMD_tri : M_D ≤ ‖D u₁‖ + ‖D sStar - D u₁‖ := by
      calc ‖D sStar‖ = ‖D u₁ + (D sStar - D u₁)‖ := by rw [add_sub_cancel]
        _ ≤ ‖D u₁‖ + ‖D sStar - D u₁‖ := norm_add_le _ _
    have hMD_le : M_D ≤ 2 * ‖D u₁‖ := by linarith
    exact (hs_max ⟨hu₁₂, le_rfl⟩).trans hMD_le

private lemma forward_pair_state_lip {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {z₀ z y : AgentState N d} {r₁ c_vel τ δ_z δ_y t : ℝ}
    {TiedPos : Finset (Fin N × Fin N × Fin N)}
    (hr₁_pos : 0 < r₁) (hc_pos : 0 < c_vel) (hτ_pos : 0 < τ)
    (hδz_pos : 0 < δ_z) (hδy_pos : 0 < δ_y)
    (hball_props : ∀ w ∈ Metric.closedBall z₀ r₁,
      (isRegularAgentState w.1 w.2 ∨ isIsoRankRegularStateExt w.1 w.2) ∧
      (∀ p ∈ TiedPos, w.1 p.1 ≠ w.1 p.2.2 ∧ w.1 p.2.1 ≠ w.1 p.2.2 ∧
        c_vel ≤ velDiff p.1 p.2.1 p.2.2 w) ∧
      (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        dist (z₀.1 i) (z₀.1 k) ≠ dist (z₀.1 j) (z₀.1 k) →
        dist (w.1 i) (w.1 k) ≠ dist (w.1 j) (w.1 k) ∧
        (dist (w.1 i) (w.1 k) < dist (w.1 j) (w.1 k) ↔
          dist (z₀.1 i) (z₀.1 k) < dist (z₀.1 j) (z₀.1 k))) ∧
      (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        dist (z₀.1 i) (z₀.1 k) = dist (z₀.1 j) (z₀.1 k) →
        (i, j, k) ∈ TiedPos ∨ (j, i, k) ∈ TiedPos))
    (h2τ : (1 + 2 * kernelFiniteBound K N) * (‖z₀‖ + r₁ + 1) * (2 * τ) ≤ r₁ / 8)
    (hτ_small : (1 + 2 * kernelFiniteBound K N) * τ ≤ 1 / 2)
    (hz : z ∈ Metric.ball z₀ (r₁ / 2)) (hy : y ∈ Metric.ball z₀ (r₁ / 2))
    {X V Y W : ℝ → AgentPos N d}
    (hX_tr : IsAgentTrajectory K (Ioo (-δ_z) (2 * τ)) X V) (hXz : X 0 = z.1) (hVz : V 0 = z.2)
    (hY_tr : IsAgentTrajectory K (Ioo (-δ_y) (2 * τ)) Y W) (hYy : Y 0 = y.1) (hWy : W 0 = y.2)
    (ht : t ∈ Icc 0 τ) :
    let B_vel := (1 + 2 * kernelFiniteBound K N) * (‖z₀‖ + r₁ + 1)
    ‖(X t, V t) - (Y t, W t)‖ ≤
      (2 * (1 + 8 * B_vel / c_vel)) ^ (TiedPos.card + 1) * ‖z - y‖ := by
  classical
  intro B_vel
  have hB_nn : 0 ≤ B_vel := mul_nonneg (by linarith [kernelFiniteBound_nonneg K N]) (by positivity)
  set C_step : ℝ := 2 * (1 + 8 * B_vel / c_vel)
  have hC_ge_two : 2 ≤ C_step := by
    dsimp only [C_step]
    have hdiv_nn : 0 ≤ 8 * B_vel / c_vel := div_nonneg (by positivity) hc_pos.le
    linarith
  have hpow_ge_one (n : ℕ) : 1 ≤ C_step ^ n := one_le_pow₀ (by linarith)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hXz, hVz, hYy, hWy, Prod.mk.eta, Prod.mk.eta]
    calc ‖z - y‖ = 1 * ‖z - y‖ := (one_mul _).symm
      _ ≤ C_step ^ (TiedPos.card + 1) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right (hpow_ge_one _) (norm_nonneg _)
  · obtain ⟨hX_stay, hX_lip⟩ := forward_ball_confinement hr₁_pos hz (neg_lt_zero.mpr hδz_pos)
      le_rfl h2τ hX_tr hXz hVz
    obtain ⟨hY_stay, hY_lip⟩ := forward_ball_confinement hr₁_pos hy (neg_lt_zero.mpr hδy_pos)
      le_rfl h2τ hY_tr hYy hWy
    have hX_ball : ∀ s ∈ Icc 0 t, (X s, V s) ∈ Metric.closedBall z₀ r₁ := fun s hs ↦
      Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp (hX_stay s ⟨hs.1, by linarith [hs.2, ht.2, hτ_pos]⟩)).trans
          (by linarith))
    have hY_ball : ∀ s ∈ Icc 0 t, (Y s, W s) ∈ Metric.closedBall z₀ r₁ := fun s hs ↦
      Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp (hY_stay s ⟨hs.1, by linarith [hs.2, ht.2, hτ_pos]⟩)).trans
          (by linarith))
    let gX (p : Fin N × Fin N × Fin N) (s : ℝ) : ℝ :=
      dist (X s p.1) (X s p.2.2) - dist (X s p.2.1) (X s p.2.2)
    let gY (p : Fin N × Fin N × Fin N) (s : ℝ) : ℝ :=
      dist (Y s p.1) (Y s p.2.2) - dist (Y s p.2.1) (Y s p.2.2)
    have hsubX_t : Icc 0 t ⊆ Ioo (-δ_z) (2 * τ) := fun s hs ↦
      ⟨by linarith [hs.1, hδz_pos], by linarith [hs.2, ht.2, hτ_pos]⟩
    have hsubY_t : Icc 0 t ⊆ Ioo (-δ_y) (2 * τ) := fun s hs ↦
      ⟨by linarith [hs.1, hδy_pos], by linarith [hs.2, ht.2, hτ_pos]⟩
    have hg_inc_gen {δ_q : ℝ} {Q P : ℝ → AgentPos N d}
        (hQ_tr : IsAgentTrajectory K (Ioo (-δ_q) (2 * τ)) Q P)
        (hsubQ : Icc 0 t ⊆ Ioo (-δ_q) (2 * τ))
        (hQ_ball : ∀ s ∈ Icc 0 t, (Q s, P s) ∈ Metric.closedBall z₀ r₁)
        (p : Fin N × Fin N × Fin N) (hp : p ∈ TiedPos) :
        let gQ := fun s ↦ dist (Q s p.1) (Q s p.2.2) - dist (Q s p.2.1) (Q s p.2.2)
        ContinuousOn gQ (Icc 0 t) ∧
        ∀ s₁ ∈ Icc 0 t, ∀ s₂ ∈ Icc 0 t, s₁ ≤ s₂ → c_vel * (s₂ - s₁) ≤ gQ s₂ - gQ s₁ := by
      intro gQ
      have hg_c : ContinuousOn gQ (Icc 0 t) :=
        (continuous_dist.comp_continuousOn
          (((hQ_tr.1 p.1).1.mono hsubQ).prodMk ((hQ_tr.1 p.2.2).1.mono hsubQ))).sub
          (continuous_dist.comp_continuousOn
            (((hQ_tr.1 p.2.1).1.mono hsubQ).prodMk ((hQ_tr.1 p.2.2).1.mono hsubQ)))
      refine ⟨hg_c, fun s₁ hs₁ s₂ hs₂ hle ↦ mvt_lower_bound_on_Icc hg_c (fun u hu ↦ ?_) hs₁ hs₂ hle⟩
      have hu_int : u ∈ interior (Ioo (-δ_q) (2 * τ)) := by
        rw [interior_Ioo]; exact hsubQ (Ioo_subset_Icc_self hu)
      obtain ⟨hne1, hne2, hvd⟩ :=
        (hball_props (Q u, P u) (hQ_ball u (Ioo_subset_Icc_self hu))).2.1 p hp
      exact ⟨velDiff p.1 p.2.1 p.2.2 (Q u, P u),
        (hasDerivAt_dist_of_ne_euclidean (hQ_tr.2.1 p.1 u hu_int)
          (hQ_tr.2.1 p.2.2 u hu_int) hne1).fun_sub
          (hasDerivAt_dist_of_ne_euclidean (hQ_tr.2.1 p.2.1 u hu_int)
            (hQ_tr.2.1 p.2.2 u hu_int) hne2), hvd⟩
    have hgX_inc := hg_inc_gen hX_tr hsubX_t hX_ball
    have hgY_inc := hg_inc_gen hY_tr hsubY_t hY_ball
    let rX (p : Fin N × Fin N × Fin N) : ℝ := clampedRoot t (gX p)
    let rY (p : Fin N × Fin N × Fin N) : ℝ := clampedRoot t (gY p)
    let a_p (p : Fin N × Fin N × Fin N) : ℝ := min (rX p) (rY p)
    let b_p (p : Fin N × Fin N × Fin N) : ℝ := max (rX p) (rY p)
    set D : ℝ → ℝ := fun s ↦ ‖(X s, V s) - (Y s, W s)‖
    have hg_diff_le (p : Fin N × Fin N × Fin N) (s : ℝ) : |gX p s - gY p s| ≤ 4 * D s := by
      have hdist_sub (a b : Fin N) : |dist (X s a) (X s b) - dist (Y s a) (Y s b)| ≤
          ‖X s a - Y s a‖ + ‖X s b - Y s b‖ := by
        calc |dist (X s a) (X s b) - dist (Y s a) (Y s b)|
            ≤ dist (X s a) (Y s a) + dist (X s b) (Y s b) := abs_sub_le_iff.mpr
              ⟨by linarith [dist_triangle (X s a) (Y s a) (X s b),
                  dist_triangle (Y s a) (Y s b) (X s b), dist_comm (Y s b) (X s b)],
               by linarith [dist_triangle (Y s a) (X s a) (Y s b),
                  dist_triangle (X s a) (X s b) (Y s b),
                  dist_comm (Y s a) (X s a)]⟩
          _ = ‖X s a - Y s a‖ + ‖X s b - Y s b‖ := by rw [dist_eq_norm, dist_eq_norm]
      have hn (m : Fin N) : ‖X s m - Y s m‖ ≤ D s :=
        (norm_le_pi_norm (X s - Y s) m).trans (le_max_left _ _)
      have hsub_eq : gX p s - gY p s =
          (dist (X s p.1) (X s p.2.2) - dist (Y s p.1) (Y s p.2.2)) -
          (dist (X s p.2.1) (X s p.2.2) - dist (Y s p.2.1) (Y s p.2.2)) := by
        dsimp only [gX, gY]; ring
      rw [hsub_eq]
      calc |_ - _| ≤ |dist (X s p.1) (X s p.2.2) - dist (Y s p.1) (Y s p.2.2)| +
            |dist (X s p.2.1) (X s p.2.2) - dist (Y s p.2.1) (Y s p.2.2)| := abs_sub _ _
        _ ≤ 4 * D s := by
          linarith [hdist_sub p.1 p.2.2, hdist_sub p.2.1 p.2.2, hn p.1, hn p.2.1, hn p.2.2]
    have hbp_gap (p : Fin N × Fin N × Fin N) (hp : p ∈ TiedPos) {v₁ : ℝ}
        (hv₁ : v₁ ∈ Icc (a_p p) (b_p p)) :
        b_p p ∈ Icc 0 t ∧ b_p p - v₁ ≤ 4 / c_vel * D v₁ := by
      have hspX := clampedRoot_spec ht_pos hc_pos (hgX_inc p hp).1 (hgX_inc p hp).2
      have hspY := clampedRoot_spec ht_pos hc_pos (hgY_inc p hp).1 (hgY_inc p hp).2
      have hbp_mem : b_p p ∈ Icc 0 t := ⟨le_max_of_le_left hspX.1.1, max_le hspX.1.2 hspY.1.2⟩
      have hap_mem : a_p p ∈ Icc 0 t := ⟨le_min hspX.1.1 hspY.1.1, min_le_of_left_le hspX.1.2⟩
      have hv₁_Icc : v₁ ∈ Icc 0 t := ⟨hap_mem.1.trans hv₁.1, hv₁.2.trans hbp_mem.2⟩
      refine ⟨hbp_mem, ?_⟩
      rcases eq_or_lt_of_le hv₁.2 with h_eq | h_lt
      · rw [h_eq, sub_self]; positivity
      · rcases le_total (rX p) (rY p) with hXY | hYX
        · have ha_eq : a_p p = rX p := min_eq_left hXY
          have hb_eq : b_p p = rY p := max_eq_right hXY
          rw [hb_eq] at h_lt ⊢
          have hrX_lt_t : rX p < t := (ha_eq ▸ hv₁.1).trans_lt (h_lt.trans_le hspY.1.2)
          have hrY_pos : 0 < rY p := hv₁_Icc.1.trans_lt h_lt
          have hgX_v1 : 0 ≤ gX p v₁ := by
            have h0 := hspX.2.2.2.1 hrX_lt_t
            have hinc := (hgX_inc p hp).2 (rX p) hspX.1 v₁ hv₁_Icc (ha_eq ▸ hv₁.1)
            have hnn : 0 ≤ c_vel * (v₁ - rX p) :=
              mul_nonneg hc_pos.le (sub_nonneg.mpr (ha_eq ▸ hv₁.1))
            linarith
          have hgY_rY : gY p (rY p) ≤ 0 := hspY.2.2.2.2 hrY_pos
          have hincY := (hgY_inc p hp).2 v₁ hv₁_Icc (rY p) hspY.1 h_lt.le
          have hle_4D : c_vel * (rY p - v₁) ≤ 4 * D v₁ := by
            have habs := le_abs_self (gX p v₁ - gY p v₁)
            linarith [hg_diff_le p v₁]
          calc rY p - v₁ = c_vel⁻¹ * (c_vel * (rY p - v₁)) := by field_simp [hc_pos.ne']
            _ ≤ c_vel⁻¹ * (4 * D v₁) := mul_le_mul_of_nonneg_left hle_4D (inv_nonneg.mpr hc_pos.le)
            _ = 4 / c_vel * D v₁ := by ring
        · have ha_eq : a_p p = rY p := min_eq_right hYX
          have hb_eq : b_p p = rX p := max_eq_left hYX
          rw [hb_eq] at h_lt ⊢
          have hrY_lt_t : rY p < t := (ha_eq ▸ hv₁.1).trans_lt (h_lt.trans_le hspX.1.2)
          have hrX_pos : 0 < rX p := hv₁_Icc.1.trans_lt h_lt
          have hgY_v1 : 0 ≤ gY p v₁ := by
            have h0 := hspY.2.2.2.1 hrY_lt_t
            have hinc := (hgY_inc p hp).2 (rY p) hspY.1 v₁ hv₁_Icc (ha_eq ▸ hv₁.1)
            have hnn : 0 ≤ c_vel * (v₁ - rY p) :=
              mul_nonneg hc_pos.le (sub_nonneg.mpr (ha_eq ▸ hv₁.1))
            linarith
          have hgX_rX : gX p (rX p) ≤ 0 := hspX.2.2.2.2 hrX_pos
          have hincX := (hgX_inc p hp).2 v₁ hv₁_Icc (rX p) hspX.1 h_lt.le
          have hle_4D : c_vel * (rX p - v₁) ≤ 4 * D v₁ := by
            have habs := neg_le_abs (gX p v₁ - gY p v₁)
            linarith [hg_diff_le p v₁]
          calc rX p - v₁ = c_vel⁻¹ * (c_vel * (rX p - v₁)) := by field_simp [hc_pos.ne']
            _ ≤ c_vel⁻¹ * (4 * D v₁) := mul_le_mul_of_nonneg_left hle_4D (inv_nonneg.mpr hc_pos.le)
            _ = 4 / c_vel * D v₁ := by ring
    -- Outside `⋃_{p ∈ TiedPos} Icc (a_p p) (b_p p)`, both states lie in `ℛ` with equal weights
    have houtside_good {s : ℝ} (hs : s ∈ Icc 0 t)
        (hout : ∀ p ∈ TiedPos, s ∉ Icc (a_p p) (b_p p)) :
        isRegularAgentState (X s) (V s) ∧ isRegularAgentState (Y s) (W s) ∧
        ∀ i j : Fin N, j ≠ i →
          resolvedWeightMatrix K (X s) (V s) 1 i j = resolvedWeightMatrix K (Y s) (W s) 1 i j := by
      have hpX := hball_props (X s, V s) (hX_ball s hs)
      have hpY := hball_props (Y s, W s) (hY_ball s hs)
      have hsign_tied (p : Fin N × Fin N × Fin N) (hp : p ∈ TiedPos) :
          (gX p s < 0 ∧ gY p s < 0) ∨ (0 < gX p s ∧ 0 < gY p s) := by
        have hspX := clampedRoot_spec ht_pos hc_pos (hgX_inc p hp).1 (hgX_inc p hp).2
        have hspY := clampedRoot_spec ht_pos hc_pos (hgY_inc p hp).1 (hgY_inc p hp).2
        by_cases hsa : s < a_p p
        · left
          exact ⟨hspX.2.1 s hs (hsa.trans_le (min_le_left _ _)),
            hspY.2.1 s hs (hsa.trans_le (min_le_right _ _))⟩
        · have hbs : b_p p < s := lt_of_not_ge fun hle ↦ hout p hp ⟨not_lt.mp hsa, hle⟩
          right
          exact ⟨hspX.2.2.1 s hs ((le_max_left _ _).trans_lt hbs),
            hspY.2.2.1 s hs ((le_max_right _ _).trans_lt hbs)⟩
      have hpair_ord (m j i : Fin N) (hmj : m ≠ j) (hmi : m ≠ i) (hji : j ≠ i) :
          (dist (X s m) (X s i) ≠ dist (X s j) (X s i) ∧
            dist (Y s m) (Y s i) ≠ dist (Y s j) (Y s i)) ∧
          (dist (X s m) (X s i) < dist (X s j) (X s i) ↔
            dist (Y s m) (Y s i) < dist (Y s j) (Y s i)) := by
        by_cases hd0 : dist (z₀.1 m) (z₀.1 i) = dist (z₀.1 j) (z₀.1 i)
        · rcases hpX.2.2.2 m j i hmj hmi hji hd0 with hp | hq
          · rcases hsign_tied (m, j, i) hp with ⟨hx, hy_s⟩ | ⟨hx, hy_s⟩
            · have hx' : dist (X s m) (X s i) < dist (X s j) (X s i) := sub_neg.mp hx
              have hy' : dist (Y s m) (Y s i) < dist (Y s j) (Y s i) := sub_neg.mp hy_s
              exact ⟨⟨hx'.ne, hy'.ne⟩, by simp [hx', hy']⟩
            · have hx' : dist (X s j) (X s i) < dist (X s m) (X s i) := sub_pos.mp hx
              have hy' : dist (Y s j) (Y s i) < dist (Y s m) (Y s i) := sub_pos.mp hy_s
              exact ⟨⟨hx'.ne', hy'.ne'⟩, by simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le]⟩
          · rcases hsign_tied (j, m, i) hq with ⟨hx, hy_s⟩ | ⟨hx, hy_s⟩
            · have hx' : dist (X s j) (X s i) < dist (X s m) (X s i) := sub_neg.mp hx
              have hy' : dist (Y s j) (Y s i) < dist (Y s m) (Y s i) := sub_neg.mp hy_s
              exact ⟨⟨hx'.ne', hy'.ne'⟩, by simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le]⟩
            · have hx' : dist (X s m) (X s i) < dist (X s j) (X s i) := sub_pos.mp hx
              have hy' : dist (Y s m) (Y s i) < dist (Y s j) (Y s i) := sub_pos.mp hy_s
              exact ⟨⟨hx'.ne, hy'.ne⟩, by simp [hx', hy']⟩
        · obtain ⟨hneX, hiffX⟩ := hpX.2.2.1 m j i hmj hmi hji hd0
          obtain ⟨hneY, hiffY⟩ := hpY.2.2.1 m j i hmj hmi hji hd0
          exact ⟨⟨hneX, hneY⟩, hiffX.trans hiffY.symm⟩
      have hregX : isRegularAgentState (X s) (V s) := fun m j i hmj hmi hji ↦
        (hpair_ord m j i hmj hmi hji).1.1
      have hregY : isRegularAgentState (Y s) (W s) := fun m j i hmj hmi hji ↦
        (hpair_ord m j i hmj hmi hji).1.2
      refine ⟨hregX, hregY, fun i j hji ↦ ?_⟩
      simp only [resolvedWeightMatrix_def,
        resolvedRankMass_eq_rankMass_of_isRegularAgentState hregX,
        resolvedRankMass_eq_rankMass_of_isRegularAgentState hregY,
        rankMass_empiricalMeasureOfFintype, dist_comm (X s i) (X s j), dist_comm (Y s i) (Y s j)]
      congr 4; ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hmi : m = i
      · subst hmi; simp [dist_nonneg]
      · by_cases hmj : m = j
        · subst hmj; simp
        · obtain ⟨⟨hneX, hneY⟩, hiff⟩ := hpair_ord m j i hmj hmi hji
          exact ⟨fun hle ↦ (hiff.mp (lt_of_le_of_ne hle hneX)).le,
            fun hle ↦ (hiff.mpr (lt_of_le_of_ne hle hneY)).le⟩
    -- Strong induction on the number of active bad intervals `{p ∈ TiedPos | u < b_p p}`
    let remSet (u : ℝ) : Finset (Fin N × Fin N × Fin N) := TiedPos.filter fun p ↦ u < b_p p
    have hempty_bound {u : ℝ} (hu : u ∈ Icc 0 t) (hemp : remSet u = ∅) :
        D t ≤ C_step * D u := by
      have hgood_ut : ∀ s ∈ Ioo u t,
          isRegularAgentState (X s) (V s) ∧ isRegularAgentState (Y s) (W s) ∧
          ∀ i j : Fin N, j ≠ i →
            resolvedWeightMatrix K (X s) (V s) 1 i j =
              resolvedWeightMatrix K (Y s) (W s) 1 i j := fun s hs ↦
        houtside_good ⟨hu.1.trans hs.1.le, hs.2.le⟩ fun p hp hmem ↦ by
          have hmem_rem : p ∈ remSet u := Finset.mem_filter.mpr ⟨hp, hs.1.trans_le hmem.2⟩
          rw [hemp] at hmem_rem; exact Finset.notMem_empty p hmem_rem
      exact (forward_good_interval_bound hu.2
        ((Icc_subset_Icc_left hu.1).trans hsubX_t)
        ((Icc_subset_Icc_left hu.1).trans hsubY_t)
        ((mul_le_mul_of_nonneg_left (by linarith [hu.1, ht.2])
          (by linarith [kernelFiniteBound_nonneg K N])).trans hτ_small)
        hX_tr hY_tr hgood_ut).trans (mul_le_mul_of_nonneg_right hC_ge_two (norm_nonneg _))
    have hind : ∀ n : ℕ, ∀ u ∈ Icc 0 t, (remSet u).card ≤ n →
        D t ≤ C_step ^ (n + 1) * D u := by
      intro n
      induction n with
      | zero =>
          intro u hu hcard0
          rw [zero_add, pow_one]
          exact hempty_bound hu (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0))
      | succ n ih =>
          intro u hu hcard
          by_cases hrem_ne : (remSet u).Nonempty
          · obtain ⟨p₀, hp₀_rem, hp₀_min⟩ := (remSet u).exists_min_image a_p hrem_ne
            have hp₀_T : p₀ ∈ TiedPos := (Finset.mem_filter.mp hp₀_rem).1
            have hu_lt_bp₀ : u < b_p p₀ := (Finset.mem_filter.mp hp₀_rem).2
            let v₁ : ℝ := min t (max u (a_p p₀))
            have huv₁ : u ≤ v₁ := le_min hu.2 (le_max_left _ _)
            have hv₁_t : v₁ ≤ t := min_le_left _ _
            have hgood_uv₁ : ∀ s ∈ Ioo u v₁,
                isRegularAgentState (X s) (V s) ∧ isRegularAgentState (Y s) (W s) ∧
                ∀ i j : Fin N, j ≠ i →
                  resolvedWeightMatrix K (X s) (V s) 1 i j =
                    resolvedWeightMatrix K (Y s) (W s) 1 i j := fun s hs ↦
              houtside_good ⟨hu.1.trans hs.1.le, hs.2.le.trans hv₁_t⟩ fun p hp hmem ↦ by
                by_cases hp_in : p ∈ remSet u
                · have hap_le : a_p p₀ ≤ a_p p := hp₀_min p hp_in
                  have hs_lt_ap₀ : s < a_p p₀ := lt_of_not_ge fun hge ↦
                    not_lt_of_ge (max_le hs.1.le hge) (hs.2.trans_le (min_le_right _ _))
                  linarith [hmem.1]
                · have hbp_le_u : b_p p ≤ u := not_lt.mp fun hlt ↦
                    hp_in (Finset.mem_filter.mpr ⟨hp, hlt⟩)
                  linarith [hs.1, hmem.2]
            have hDv₁ : D v₁ ≤ 2 * D u := forward_good_interval_bound huv₁
              ((Icc_subset_Icc hu.1 hv₁_t).trans hsubX_t)
              ((Icc_subset_Icc hu.1 hv₁_t).trans hsubY_t)
              ((mul_le_mul_of_nonneg_left (by linarith [hu.1, hv₁_t, ht.2])
                (by linarith [kernelFiniteBound_nonneg K N])).trans hτ_small)
              hX_tr hY_tr hgood_uv₁
            rcases eq_or_lt_of_le hv₁_t with hv₁_eq | hv₁_lt
            · rw [← hv₁_eq]
              calc D v₁ ≤ 2 * D u := hDv₁
                _ ≤ C_step * D u := mul_le_mul_of_nonneg_right hC_ge_two (norm_nonneg _)
                _ = 1 * (C_step * D u) := (one_mul _).symm
                _ ≤ C_step ^ (n + 1) * (C_step * D u) :=
                    mul_le_mul_of_nonneg_right (hpow_ge_one _)
                      (mul_nonneg (by positivity) (norm_nonneg _))
                _ = C_step ^ (n + 1 + 1) * D u := by simp only [pow_succ]; ring
            · have hv₁_eq_max : v₁ = max u (a_p p₀) :=
                min_eq_right (le_of_not_gt fun hgt ↦ hv₁_lt.ne (min_eq_left hgt.le))
              have hv₁_ab : v₁ ∈ Icc (a_p p₀) (b_p p₀) := by
                rw [hv₁_eq_max]
                exact ⟨le_max_right _ _,
                  max_le hu_lt_bp₀.le (le_trans (min_le_left _ _) (le_max_left _ _))⟩
              obtain ⟨hbp₀_Icc, hgap⟩ := hbp_gap p₀ hp₀_T hv₁_ab
              let u₂ : ℝ := min t (b_p p₀)
              have hv₁_u₂ : v₁ ≤ u₂ := le_min hv₁_lt.le hv₁_ab.2
              have hu₂_t : u₂ ≤ t := min_le_left _ _
              have hu₂_sub : u₂ - v₁ ≤ 4 / c_vel * D v₁ :=
                (sub_le_sub_right (min_le_right t (b_p p₀)) v₁).trans hgap
              have hX_step := hX_lip u₂ ⟨(hu.1.trans huv₁).trans hv₁_u₂,
                by linarith [hu₂_t, ht.2, hτ_pos]⟩
                v₁ ⟨hu.1.trans huv₁, by linarith [hv₁_t, ht.2, hτ_pos]⟩
              have hY_step := hY_lip u₂ ⟨(hu.1.trans huv₁).trans hv₁_u₂,
                by linarith [hu₂_t, ht.2, hτ_pos]⟩
                v₁ ⟨hu.1.trans huv₁, by linarith [hv₁_t, ht.2, hτ_pos]⟩
              rw [abs_of_nonneg (sub_nonneg.mpr hv₁_u₂)] at hX_step hY_step
              have hDu₂_tri : D u₂ ≤ D v₁ + ‖(X u₂, V u₂) - (X v₁, V v₁)‖ +
                  ‖(Y u₂, W u₂) - (Y v₁, W v₁)‖ := by
                have hdecomp : (X u₂, V u₂) - (Y u₂, W u₂) =
                    ((X v₁, V v₁) - (Y v₁, W v₁)) +
                    (((X u₂, V u₂) - (X v₁, V v₁)) - ((Y u₂, W u₂) - (Y v₁, W v₁))) := by abel
                dsimp only [D]
                rw [hdecomp]
                linarith [norm_add_le ((X v₁, V v₁) - (Y v₁, W v₁))
                    (((X u₂, V u₂) - (X v₁, V v₁)) - ((Y u₂, W u₂) - (Y v₁, W v₁))),
                  norm_sub_le ((X u₂, V u₂) - (X v₁, V v₁)) ((Y u₂, W u₂) - (Y v₁, W v₁))]
              have hDu₂_le : D u₂ ≤ C_step * D u := by
                have h1 : D u₂ ≤ (1 + 8 * B_vel / c_vel) * D v₁ := by
                  have hmul : 2 * B_vel * (u₂ - v₁) ≤ (8 * B_vel / c_vel) * D v₁ := by
                    calc 2 * B_vel * (u₂ - v₁)
                        ≤ 2 * B_vel * (4 / c_vel * D v₁) :=
                          mul_le_mul_of_nonneg_left hu₂_sub (mul_nonneg zero_le_two hB_nn)
                      _ = (8 * B_vel / c_vel) * D v₁ := by ring
                  linarith
                calc D u₂ ≤ (1 + 8 * B_vel / c_vel) * (2 * D u) :=
                      h1.trans (mul_le_mul_of_nonneg_left hDv₁
                        (add_nonneg zero_le_one (div_nonneg (by positivity) hc_pos.le)))
                  _ = C_step * D u := by dsimp only [C_step]; ring
              have hrem_sub : remSet u₂ ⊆ (remSet u).erase p₀ := by
                intro p hp
                obtain ⟨hpT, hu₂_lt⟩ := Finset.mem_filter.mp hp
                refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
                  Finset.mem_filter.mpr ⟨hpT, (huv₁.trans hv₁_u₂).trans_lt hu₂_lt⟩⟩
                subst heq
                have hu₂_le_bp : u₂ ≤ b_p p := min_le_right _ _
                dsimp only [u₂] at hu₂_lt
                rw [min_eq_right hbp₀_Icc.2] at hu₂_lt
                exact lt_irrefl _ hu₂_lt
              have hcard_u₂ : (remSet u₂).card ≤ n := by
                have hc1 := Finset.card_le_card hrem_sub
                rw [Finset.card_erase_of_mem hp₀_rem] at hc1
                have hpos_c : 1 ≤ (remSet u).card := Finset.card_pos.mpr hrem_ne
                omega
              calc D t ≤ C_step ^ (n + 1) * D u₂ :=
                    ih u₂ ⟨(hu.1.trans huv₁).trans hv₁_u₂, hu₂_t⟩ hcard_u₂
                _ ≤ C_step ^ (n + 1) * (C_step * D u) :=
                    mul_le_mul_of_nonneg_left hDu₂_le (by positivity)
                _ = C_step ^ (n + 1 + 1) * D u := by simp only [pow_succ]; ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hrem_ne
            calc D t ≤ 1 * (C_step * D u) := by rw [one_mul]; exact hempty_bound hu hrem_ne
              _ ≤ C_step ^ (n + 1) * (C_step * D u) :=
                  mul_le_mul_of_nonneg_right (hpow_ge_one _)
                    (mul_nonneg (by positivity) (norm_nonneg _))
              _ = C_step ^ (n + 1 + 1) * D u := by simp only [pow_succ]; ring
    have h0_card : (remSet 0).card ≤ TiedPos.card := Finset.card_filter_le _ _
    have hfin := hind TiedPos.card 0 ⟨le_rfl, ht_pos.le⟩ h0_card
    dsimp only [D] at hfin
    rwa [hXz, hVz, hYy, hWy, Prod.mk.eta, Prod.mk.eta] at hfin

private lemma exists_forward_localFlow_lipschitzOnWith {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) (z₀ : AgentState N d)
    (h0 : isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2) :
    ∃ (τ r₀ : ℝ) (Φ_fwd : ℝ → AgentState N d → AgentState N d) (L : ℝ≥0),
      0 < τ ∧ 0 < r₀ ∧
      (∀ z ∈ Metric.ball z₀ r₀, isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2) ∧
      (∀ z ∈ Metric.ball z₀ r₀, ∃ δ_z > 0,
        Φ_fwd 0 z = z ∧
        IsAgentTrajectory K (Ioo (-δ_z) (2 * τ))
          (fun t ↦ (Φ_fwd t z).1) (fun t ↦ (Φ_fwd t z).2)) ∧
      LipschitzOnWith L (fun p : ℝ × AgentState N d ↦ Φ_fwd p.1 p.2)
        (Icc 0 τ ×ˢ Metric.ball z₀ r₀) := by
  classical
  obtain ⟨r₁, c_vel, TiedPos, hr₁_pos, hc_pos, _, hball_props⟩ :=
    exists_good_ball z₀ h0
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  set C_K : ℝ := 1 + 2 * kernelFiniteBound K N
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; linarith [kernelFiniteBound_nonneg K N]
  set R_max : ℝ := ‖z₀‖ + r₁ + 1
  have hRmax_pos : 0 < R_max := by positivity
  set B_vel : ℝ := C_K * R_max
  have hBvel_pos : 0 < B_vel := mul_pos hCK_pos hRmax_pos
  let τ : ℝ := min (r₁ / (16 * B_vel)) (1 / (2 * C_K))
  have hτ_pos : 0 < τ :=
    lt_min (div_pos hr₁_pos (by positivity)) (div_pos zero_lt_one (by positivity))
  have h2τ : B_vel * (2 * τ) ≤ r₁ / 8 := by
    calc B_vel * (2 * τ) ≤ B_vel * (2 * (r₁ / (16 * B_vel))) :=
          mul_le_mul_of_nonneg_left (by linarith [min_le_left (r₁ / (16 * B_vel)) (1 / (2 * C_K))])
            hBvel_pos.le
      _ = r₁ / 8 := by field_simp [hBvel_pos.ne']; ring
  have hτ_small : C_K * τ ≤ 1 / 2 := by
    calc C_K * τ ≤ C_K * (1 / (2 * C_K)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCK_pos.le
      _ = 1 / 2 := by field_simp [hCK_pos.ne']
  have hex_z (z : AgentState N d) (hz : z ∈ Metric.ball z₀ r₀) :
      ∃ δ_z > 0, ∃ X V : ℝ → AgentPos N d,
        X 0 = z.1 ∧ V 0 = z.2 ∧ IsAgentTrajectory K (Ioo (-δ_z) (2 * τ)) X V :=
    exists_forward_trajectory_two_tau hr₁_pos hτ_pos (fun w hw ↦ (hball_props w hw).1) h2τ hz
  let Φ_fwd (t : ℝ) (z : AgentState N d) : AgentState N d :=
    if hz : z ∈ Metric.ball z₀ r₀ then
      ((hex_z z hz).choose_spec.2.choose t, (hex_z z hz).choose_spec.2.choose_spec.choose t)
    else z
  have hΦ_spec (z : AgentState N d) (hz : z ∈ Metric.ball z₀ r₀) :
      ∃ δ_z > 0, Φ_fwd 0 z = z ∧
        IsAgentTrajectory K (Ioo (-δ_z) (2 * τ))
          (fun t ↦ (Φ_fwd t z).1) (fun t ↦ (Φ_fwd t z).2) := by
    let δ_z := (hex_z z hz).choose
    have hδz_pos : 0 < δ_z := (hex_z z hz).choose_spec.1
    obtain ⟨hX0, hV0, htr⟩ := (hex_z z hz).choose_spec.2.choose_spec.choose_spec
    have hΦ_eq (t : ℝ) : Φ_fwd t z =
        ((hex_z z hz).choose_spec.2.choose t, (hex_z z hz).choose_spec.2.choose_spec.choose t) := by
      dsimp only [Φ_fwd]; split_ifs; rfl
    refine ⟨δ_z, hδz_pos, (hΦ_eq 0).trans (Prod.ext hX0 hV0), ?_⟩
    simpa only [hΦ_eq] using htr
  set C_lip : ℝ := (2 * (1 + 8 * B_vel / c_vel)) ^ (TiedPos.card + 1) + B_vel
  have hClip_nn : 0 ≤ C_lip := by positivity
  let L : ℝ≥0 := Real.toNNReal C_lip
  refine ⟨τ, r₀, Φ_fwd, L, hτ_pos, hr₀_pos,
    fun z hz ↦ (hball_props z (Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hz).le.trans (by dsimp only [r₀]; linarith)))).1,
    hΦ_spec, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  obtain ⟨ht₁, hz₁⟩ := hp
  obtain ⟨ht₂, hz₂⟩ := hq
  obtain ⟨δ₁, hδ₁, h0₁, htr₁⟩ := hΦ_spec p.2 hz₁
  obtain ⟨δ₂, hδ₂, h0₂, htr₂⟩ := hΦ_spec q.2 hz₂
  have hstate_lip := forward_pair_state_lip hr₁_pos hc_pos hτ_pos hδ₁ hδ₂ hball_props
    h2τ hτ_small hz₁ hz₂ htr₁ (congrArg Prod.fst h0₁) (congrArg Prod.snd h0₁)
    htr₂ (congrArg Prod.fst h0₂) (congrArg Prod.snd h0₂) ht₁
  obtain ⟨_, htime_lip⟩ := forward_ball_confinement hr₁_pos hz₂ (neg_lt_zero.mpr hδ₂)
    le_rfl h2τ htr₂ (congrArg Prod.fst h0₂) (congrArg Prod.snd h0₂)
  have ht_step := htime_lip p.1 ⟨ht₁.1, by linarith [ht₁.2, hτ_pos]⟩
    q.1 ⟨ht₂.1, by linarith [ht₂.2, hτ_pos]⟩
  rw [Real.coe_toNNReal _ hClip_nn]
  have hd_t : |p.1 - q.1| ≤ dist p q := le_max_left _ _
  have hd_z : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_right _ _
  calc dist (Φ_fwd p.1 p.2) (Φ_fwd q.1 q.2)
      ≤ dist (Φ_fwd p.1 p.2) (Φ_fwd p.1 q.2) + dist (Φ_fwd p.1 q.2) (Φ_fwd q.1 q.2) :=
        dist_triangle _ _ _
    _ = ‖(Φ_fwd p.1 p.2) - (Φ_fwd p.1 q.2)‖ + ‖(Φ_fwd p.1 q.2) - (Φ_fwd q.1 q.2)‖ := by
        rw [dist_eq_norm, dist_eq_norm]
    _ ≤ (2 * (1 + 8 * B_vel / c_vel)) ^ (TiedPos.card + 1) * ‖p.2 - q.2‖ +
          B_vel * |p.1 - q.1| := add_le_add hstate_lip ht_step
    _ ≤ (2 * (1 + 8 * B_vel / c_vel)) ^ (TiedPos.card + 1) * dist p q +
          B_vel * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_left hd_z (by positivity))
          (mul_le_mul_of_nonneg_left hd_t hBvel_pos.le)
    _ = C_lip * dist p q := by dsimp only [C_lip]; ring

/-- **Lemma 3.1 (``, `main.tex:847-856`) — Joint Local Lipschitz Flow**:
for every initial datum $(X_0, V_0) \in \mathcal{R} \cup \mathcal{S}_r^*$, there exist $\tau > 0$,
an open neighborhood $U \subseteq \mathcal{R} \cup \mathcal{S}_r^*$ of $(X_0, V_0)$, a flow map
$\Phi$, and $L \ge 0$ such that:
1. for every $z \in U$, $t \mapsto \Phi_t(z)$ is the unique `IsAgentTrajectory` on $(-\tau, \tau)$
   with $\Phi_0(z) = z$, and
2. $(t, z) \mapsto \Phi_t(z)$ is jointly $L$-Lipschitz on $(-\tau, \tau) \times U$. -/
theorem exists_localFlow_lipschitzOnWith {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (h0 : isRegularAgentState X₀ V₀ ∨ isIsoRankRegularStateExt X₀ V₀) :
    ∃ (τ : ℝ) (U : Set ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))))
      (Φ : ℝ → ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))) →
        (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
      (L : ℝ≥0),
      0 < τ ∧ IsOpen U ∧ (X₀, V₀) ∈ U ∧
      (∀ z ∈ U, isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2) ∧
      (∀ z ∈ U, Φ 0 z = z ∧
        IsAgentTrajectory K (Ioo (-τ) τ) (fun t ↦ (Φ t z).1) (fun t ↦ (Φ t z).2)) ∧
      LipschitzOnWith L (fun p : ℝ × ((Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))) ↦ Φ p.1 p.2) (Ioo (-τ) τ ×ˢ U) := by
  let z₀ : AgentState N d := (X₀, V₀)
  let negVel (z : AgentState N d) : AgentState N d := (z.1, -z.2)
  have hneg_inv (z : AgentState N d) : negVel (negVel z) = z := by simp [negVel]
  have hneg_dist (z y : AgentState N d) : dist (negVel z) (negVel y) = dist z y := by
    simp [negVel, Prod.dist_eq, dist_neg_neg]
  have h0_neg : isRegularAgentState X₀ (-V₀) ∨ isIsoRankRegularStateExt X₀ (-V₀) := by
    simp only [isRegularAgentState_iff, isIsoRankRegularStateExt_iff, isIsoRankState_iff,
      Pi.neg_apply] at h0 ⊢
    have hneg_sub (a b : Fin N) : -V₀ a - -V₀ b = -(V₀ a - V₀ b) := by abel
    rcases h0 with hreg | ⟨hiso, hsr⟩
    · exact Or.inl hreg
    · refine Or.inr ⟨hiso, fun i j k hij hik hjk hd ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hsr i j k hij hik hjk hd
      refine ⟨h1, h2, ?_⟩
      rw [hneg_sub i k, hneg_sub j k, inner_neg_left, inner_neg_left, neg_inj.ne]
      exact h3
  obtain ⟨τ₁, r₁, Φ_pos, L₁, hτ₁, hr₁, hom₁, htr₁, hlip₁⟩ :=
    exists_forward_localFlow_lipschitzOnWith K z₀ h0
  obtain ⟨τ₂, r₂, Φ_neg, L₂, hτ₂, hr₂, _, htr₂, hlip₂⟩ :=
    exists_forward_localFlow_lipschitzOnWith (-K) (negVel z₀) h0_neg
  let τ : ℝ := min τ₁ τ₂
  have hτ_pos : 0 < τ := lt_min hτ₁ hτ₂
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  let U : Set (AgentState N d) := Metric.ball z₀ r
  let Φ (t : ℝ) (z : AgentState N d) : AgentState N d :=
    if 0 ≤ t then Φ_pos t z else negVel (Φ_neg (-t) (negVel z))
  have hΦ_zero (z : AgentState N d) (hz : z ∈ U) : Φ 0 z = z := by
    have hz₁ : z ∈ Metric.ball z₀ r₁ := Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    exact (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).trans (htr₁ z hz₁).choose_spec.2.1
  have hΦ_neg_le (t : ℝ) (ht : t ≤ 0) (z : AgentState N d) (hz : z ∈ U) :
      Φ t z = negVel (Φ_neg (-t) (negVel z)) := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hz₂ : negVel z ∈ Metric.ball (negVel z₀) r₂ := by
        rw [Metric.mem_ball, hneg_dist]
        exact (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
      rw [hΦ_zero z hz, neg_zero, (htr₂ (negVel z) hz₂).choose_spec.2.1, hneg_inv]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  refine ⟨τ, U, Φ, L₁ + L₂, hτ_pos, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
    fun z hz ↦ hom₁ z (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))),
    fun z hz ↦ ⟨hΦ_zero z hz, ?_⟩, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  · have hz₁ : z ∈ Metric.ball z₀ r₁ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    have hz₂ : negVel z ∈ Metric.ball (negVel z₀) r₂ := by
      rw [Metric.mem_ball, hneg_dist]
      exact (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    obtain ⟨δ₁, hδ₁, h0₁, htraj_pos⟩ := htr₁ z hz₁
    obtain ⟨δ₂, hδ₂, h0₂, htraj_neg⟩ := htr₂ (negVel z) hz₂
    have hrev : IsAgentTrajectory K (Ioo (-(2 * τ₂)) δ₂)
        (fun t ↦ (negVel (Φ_neg (-t) (negVel z))).1)
        (fun t ↦ (negVel (Φ_neg (-t) (negVel z))).2) := by
      simpa [negVel, neg_neg] using htraj_neg.time_rev
    let a_gl : ℝ := max (-(2 * τ₂)) (-2 * τ)
    let c_gl : ℝ := max a_gl (-δ₁)
    let b_gl : ℝ := min δ₂ (2 * τ₁)
    let d_gl : ℝ := 2 * τ₁
    have hτ_le1 : τ ≤ τ₁ := min_le_left _ _
    have hτ_le2 : τ ≤ τ₂ := min_le_right _ _
    have hc_neg : c_gl < 0 := max_lt (max_lt (by linarith) (by linarith)) (by linarith)
    have hb_pos : 0 < b_gl := lt_min hδ₂ (by linarith)
    have hrestr_l := agentTrajectory_mono_Ioo
      (le_max_left (-(2 * τ₂)) (-2 * τ)) (min_le_left δ₂ (2 * τ₁)) hrev
    have hrestr_r := agentTrajectory_mono_Ioo (le_max_right a_gl (-δ₁)) le_rfl htraj_pos
    have h0_neg_eq : negVel (Φ_neg (-0) (negVel z)) = z := by
      rw [neg_zero, h0₂, hneg_inv]
    obtain ⟨hglued, hag1, hag2⟩ := agentTrajectory_glue_Ioo (le_max_left _ _)
      (hc_neg.trans hb_pos) (min_le_right _ _) hrestr_l hrestr_r
      (t₀ := 0) ⟨hc_neg, hb_pos⟩
      (congrArg Prod.fst (h0_neg_eq.trans h0₁.symm))
      (congrArg Prod.snd (h0_neg_eq.trans h0₁.symm))
    have hsub_τ : Ioo (-τ) τ ⊆ Ioo a_gl d_gl :=
      Ioo_subset_Ioo (max_le (by linarith) (by linarith)) (by linarith)
    have hΦ_eq_gl : ∀ t ∈ Ioo a_gl d_gl,
        Φ t z = (if t < b_gl then (negVel (Φ_neg (-t) (negVel z))).1 else (Φ_pos t z).1,
          if t < b_gl then (negVel (Φ_neg (-t) (negVel z))).2 else (Φ_pos t z).2) := by
      intro t ht
      by_cases ht0 : 0 ≤ t
      · have hΦt : Φ t z = Φ_pos t z := ite_eq_left_iff.mpr fun h ↦ absurd ht0 h
        have hcd : t ∈ Ioo c_gl d_gl := ⟨hc_neg.trans_le ht0, ht.2⟩
        rw [hΦt]
        exact Prod.ext (hag2 t hcd).1.symm (hag2 t hcd).2.symm
      · have ht_lt0 : t < 0 := not_le.mp ht0
        have hΦt : Φ t z = negVel (Φ_neg (-t) (negVel z)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h ht0
        have hab : t ∈ Ioo a_gl b_gl := ⟨ht.1, ht_lt0.trans hb_pos⟩
        rw [hΦt]
        exact Prod.ext (hag1 t hab).1.symm (hag1 t hab).2.symm
    have hsi_τ : Ioo (-τ) τ ⊆ interior (Ioo a_gl d_gl) := by rw [interior_Ioo]; exact hsub_τ
    rw [isAgentTrajectory_iff, interior_Ioo]
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · exact ((hglued.1 i).1.mono hsub_τ).congr fun s hs ↦
        congrFun (congrArg Prod.fst (hΦ_eq_gl s (hsub_τ hs))) i
    · exact ((hglued.1 i).2.mono hsub_τ).congr fun s hs ↦
        congrFun (congrArg Prod.snd (hΦ_eq_gl s (hsub_τ hs))) i
    · rw [congrArg Prod.snd (hΦ_eq_gl t (hsub_τ ht))]
      exact (hglued.2.1 i t (hsi_τ ht)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          congrFun (congrArg Prod.fst (hΦ_eq_gl s (hsub_τ hs))) i)
    · rw [congrArg Prod.fst (hΦ_eq_gl t (hsub_τ ht)), congrArg Prod.snd (hΦ_eq_gl t (hsub_τ ht))]
      exact hglued.2.2.1 t (hsi_τ ht)
    · obtain ⟨hr_g, hl_g⟩ := hglued.2.2.2 i t (hsi_τ ht)
      have hev : (fun s ↦ (Φ s z).2 i) =ᶠ[𝓝 t]
          fun s ↦ (if s < b_gl then (negVel (Φ_neg (-s) (negVel z))).2 else (Φ_pos s z).2) i :=
        Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          congrFun (congrArg Prod.snd (hΦ_eq_gl s (hsub_τ hs))) i
      rw [congrArg Prod.fst (hΦ_eq_gl t (hsub_τ ht)), congrArg Prod.snd (hΦ_eq_gl t (hsub_τ ht))]
      exact ⟨hr_g.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
        hl_g.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩
  · -- Joint Lipschitz on `Ioo (-τ) τ ×ˢ U`
    have hpos_lip {a b : ℝ × AgentState N d} (ha : 0 ≤ a.1) (ha_hi : a.1 ≤ τ) (haU : a.2 ∈ U)
        (hb : 0 ≤ b.1) (hb_hi : b.1 ≤ τ) (hbU : b.2 ∈ U) :
        dist (Φ a.1 a.2) (Φ b.1 b.2) ≤ (L₁ : ℝ) * dist a b := by
      have ha_pos : Φ a.1 a.2 = Φ_pos a.1 a.2 := ite_eq_left_iff.mpr fun h ↦ absurd ha h
      have hb_pos : Φ b.1 b.2 = Φ_pos b.1 b.2 := ite_eq_left_iff.mpr fun h ↦ absurd hb h
      rw [ha_pos, hb_pos]
      exact hlip₁.dist_le_mul a
        ⟨⟨ha, ha_hi.trans (min_le_left _ _)⟩,
          Metric.mem_ball.mpr ((Metric.mem_ball.mp haU).trans_le (min_le_left _ _))⟩
        b ⟨⟨hb, hb_hi.trans (min_le_left _ _)⟩,
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hbU).trans_le (min_le_left _ _))⟩
    have hneg_lip {a b : ℝ × AgentState N d} (ha_lo : -τ ≤ a.1) (ha : a.1 ≤ 0) (haU : a.2 ∈ U)
        (hb_lo : -τ ≤ b.1) (hb : b.1 ≤ 0) (hbU : b.2 ∈ U) :
        dist (Φ a.1 a.2) (Φ b.1 b.2) ≤ (L₂ : ℝ) * dist a b := by
      rw [hΦ_neg_le a.1 ha a.2 haU, hΦ_neg_le b.1 hb b.2 hbU, hneg_dist]
      have ha' : (-a.1, negVel a.2) ∈ Icc 0 τ₂ ×ˢ Metric.ball (negVel z₀) r₂ :=
        ⟨⟨neg_nonneg.mpr ha, by linarith [ha_lo, min_le_right τ₁ τ₂]⟩, by
          rw [Metric.mem_ball, hneg_dist]
          exact (Metric.mem_ball.mp haU).trans_le (min_le_right _ _)⟩
      have hb' : (-b.1, negVel b.2) ∈ Icc 0 τ₂ ×ˢ Metric.ball (negVel z₀) r₂ :=
        ⟨⟨neg_nonneg.mpr hb, by linarith [hb_lo, min_le_right τ₁ τ₂]⟩, by
          rw [Metric.mem_ball, hneg_dist]
          exact (Metric.mem_ball.mp hbU).trans_le (min_le_right _ _)⟩
      have hd := hlip₂.dist_le_mul (-a.1, negVel a.2) ha' (-b.1, negVel b.2) hb'
      have hdist_eq : dist (-a.1, negVel a.2) (-b.1, negVel b.2) = dist a b := by
        simp [Prod.dist_eq, dist_neg_neg, hneg_dist]
      rwa [hdist_eq] at hd
    obtain ⟨hp_t, hp_U⟩ := hp
    obtain ⟨hq_t, hq_U⟩ := hq
    push_cast
    by_cases hp0 : 0 ≤ p.1
    · by_cases hq0 : 0 ≤ q.1
      · calc dist (Φ p.1 p.2) (Φ q.1 q.2)
            ≤ (L₁ : ℝ) * dist p q := hpos_lip hp0 hp_t.2.le hp_U hq0 hq_t.2.le hq_U
          _ ≤ ((L₁ : ℝ) + (L₂ : ℝ)) * dist p q :=
              mul_le_mul_of_nonneg_right (by linarith [L₂.coe_nonneg]) dist_nonneg
      · have hq_neg : q.1 ≤ 0 := (not_le.mp hq0).le
        have hd1 := hpos_lip hp0 hp_t.2.le hp_U le_rfl hτ_pos.le hp_U (b := (0, p.2))
        have hd2 := hneg_lip (by linarith [hτ_pos]) le_rfl hp_U hq_t.1.le hq_neg hq_U
          (a := (0, p.2))
        have hd_p0 : dist p (0, p.2) ≤ dist p q := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_nonneg hp0]
          exact (by linarith [abs_nonneg (p.1 - q.1), le_abs_self (p.1 - q.1)] :
            p.1 ≤ |p.1 - q.1|).trans (le_max_left _ _)
        have hd_0q : dist ((0 : ℝ), p.2) q ≤ dist p q := by
          rw [Prod.dist_eq]
          refine max_le ?_ (le_max_right _ _)
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hq_neg]
          exact (by linarith [le_abs_self (p.1 - q.1)] : -q.1 ≤ |p.1 - q.1|).trans
            (le_max_left _ _)
        calc dist (Φ p.1 p.2) (Φ q.1 q.2)
            ≤ dist (Φ p.1 p.2) (Φ 0 p.2) + dist (Φ 0 p.2) (Φ q.1 q.2) := dist_triangle _ _ _
          _ ≤ (L₁ : ℝ) * dist p (0, p.2) + (L₂ : ℝ) * dist ((0 : ℝ), p.2) q := add_le_add hd1 hd2
          _ ≤ (L₁ : ℝ) * dist p q + (L₂ : ℝ) * dist p q :=
              add_le_add (mul_le_mul_of_nonneg_left hd_p0 L₁.coe_nonneg)
                (mul_le_mul_of_nonneg_left hd_0q L₂.coe_nonneg)
          _ = ((L₁ : ℝ) + (L₂ : ℝ)) * dist p q := by ring
    · have hp_neg : p.1 ≤ 0 := (not_le.mp hp0).le
      by_cases hq0 : 0 ≤ q.1
      · have hd1 := hneg_lip hp_t.1.le hp_neg hp_U (by linarith [hτ_pos]) le_rfl hp_U
          (b := (0, p.2))
        have hd2 := hpos_lip le_rfl hτ_pos.le hp_U hq0 hq_t.2.le hq_U (a := (0, p.2))
        have hd_p0 : dist p (0, p.2) ≤ dist p q := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_nonpos hp_neg]
          exact (by linarith [neg_le_abs (p.1 - q.1)] : -p.1 ≤ |p.1 - q.1|).trans (le_max_left _ _)
        have hd_0q : dist ((0 : ℝ), p.2) q ≤ dist p q := by
          rw [Prod.dist_eq]
          refine max_le ?_ (le_max_right _ _)
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hq0]
          exact (by linarith [neg_le_abs (p.1 - q.1)] : q.1 ≤ |p.1 - q.1|).trans (le_max_left _ _)
        calc dist (Φ p.1 p.2) (Φ q.1 q.2)
            ≤ dist (Φ p.1 p.2) (Φ 0 p.2) + dist (Φ 0 p.2) (Φ q.1 q.2) := dist_triangle _ _ _
          _ ≤ (L₂ : ℝ) * dist p (0, p.2) + (L₁ : ℝ) * dist ((0 : ℝ), p.2) q := add_le_add hd1 hd2
          _ ≤ (L₂ : ℝ) * dist p q + (L₁ : ℝ) * dist p q :=
              add_le_add (mul_le_mul_of_nonneg_left hd_p0 L₂.coe_nonneg)
                (mul_le_mul_of_nonneg_left hd_0q L₁.coe_nonneg)
          _ = ((L₁ : ℝ) + (L₂ : ℝ)) * dist p q := by ring
      · have hq_neg : q.1 ≤ 0 := (not_le.mp hq0).le
        calc dist (Φ p.1 p.2) (Φ q.1 q.2)
            ≤ (L₂ : ℝ) * dist p q := hneg_lip hp_t.1.le hp_neg hp_U hq_t.1.le hq_neg hq_U
          _ ≤ ((L₁ : ℝ) + (L₂ : ℝ)) * dist p q :=
              mul_le_mul_of_nonneg_right (by linarith [L₁.coe_nonneg]) dist_nonneg

end JointLocalLipschitz

end Papers.arxiv_2110_08099
end
