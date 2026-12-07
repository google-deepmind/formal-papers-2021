module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Galvis, Freddy Hernández-Romero,
   Francisco Gómez, "A note on averaging prediction accuracy, Green's functions and other
   kernels", arXiv:2111.08146 (v2), https://arxiv.org/abs/2111.08146. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08146.PredictionAccuracy

/-!
# Level-Set Extensions and Example 1 Bridge Lemmas

This module proves:
* `forall_eps_levelPPAI_self_lt` and `exists_eps_levelPPAI_self_lt`: Bullet 4 in Section 2.2
  (`main.tex:278-281`) for all $\varepsilon \in (0, s)$ under non-atomic level sets;
* the bridge lemmas connecting `levelThreshold`, `levelSubregion`, and `densityKernel` applied to
  `example1Density` on $[-1, 1]$ with the explicit Example 1 formulas `example1Threshold`,
  `example1KernelIntegral`, and `example1KernelFormula` (`main.tex:384-411`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2111_08146

/-- Bridge lemma for Example 1 (`main.tex:384-385`): for $p > 1$ and $s \in [0, 1]$, the
abstract level threshold $r(s)$ of `example1Density p` on $[-1, 1]$ equals `example1Threshold p s`.
-/
theorem levelThreshold_example1Density {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    levelThreshold (Set.Icc (-1 : ℝ) 1) (example1Density p) s = example1Threshold p s := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr₀_mem : example1Threshold p s ∈ Set.Icc 0 (p / 2) := by
    rw [example1Threshold_def]
    refine ⟨by have := hs.1; positivity, ?_⟩
    have h_le : s ^ ((p - 1) / p) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (div_nonneg hp1.le hp0.le)
    calc
      (1 / 2) * p * s ^ ((p - 1) / p) ≤ (1 / 2) * p * 1 := by gcongr
      _ = p / 2 := by ring
  have h_int_eq : ∀ r ∈ Set.Icc 0 (p / 2),
      ∫ z in superlevelSet (example1Density p) r ∩ Set.Icc (-1 : ℝ) 1, example1Density p z =
        1 - (2 * r / p) ^ (p / (p - 1)) := fun r hr ↦ by
    have hsub : superlevelSet (example1Density p) r ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [superlevelSet_example1Density hp hr]
      have h2r0 : 0 ≤ 2 * r / p := by have := hr.1; positivity
      have hδ : 0 ≤ (2 * r / p) ^ (1 / (p - 1)) := Real.rpow_nonneg h2r0 _
      intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [inter_eq_left.mpr hsub, integral_superlevelSet_example1Density hp hr]
  have hr₀_val : (2 * example1Threshold p s / p) ^ (p / (p - 1)) = s := by
    have h_inner : 2 * example1Threshold p s / p = s ^ ((p - 1) / p) := by
      rw [example1Threshold_def]; field_simp [hp0.ne']
    rw [h_inner, ← Real.rpow_mul hs.1]
    have hp1_ne : p - 1 ≠ 0 := hp1.ne'
    have hp0_ne : p ≠ 0 := hp0.ne'
    rw [show ((p - 1) / p) * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
  rw [levelThreshold_def, integral_example1Density_Icc hp0, mul_one]
  refine IsLeast.csInf_eq ⟨⟨hr₀_mem.1, ?_⟩, fun r ⟨hr0, hr_eq⟩ ↦ ?_⟩
  · rw [h_int_eq _ hr₀_mem, hr₀_val]
  · by_cases hr_le : r ≤ p / 2
    · rw [h_int_eq r ⟨hr0, hr_le⟩] at hr_eq
      have hpow : (2 * r / p) ^ (p / (p - 1)) = (2 * example1Threshold p s / p) ^ (p / (p - 1)) :=
        by linarith
      have hinj : 2 * r / p = 2 * example1Threshold p s / p := by
        rcases lt_trichotomy (2 * r / p) (2 * example1Threshold p s / p) with hlt | heq | hgt
        · exact absurd hpow
            (Real.rpow_lt_rpow (by positivity) hlt (div_pos hp0 hp1)).ne
        · exact heq
        · exact absurd hpow.symm
            (Real.rpow_lt_rpow (by have := hr₀_mem.1; positivity) hgt (div_pos hp0 hp1)).ne
      linarith [mul_left_cancel₀ (div_ne_zero two_ne_zero hp0.ne') (by simpa [div_eq_mul_inv,
        mul_comm, mul_assoc] using hinj)]
    · exact hr₀_mem.2.trans (le_of_not_ge hr_le)

/-- Bridge lemma for Example 1: for $p > 1$ and $s \in [0, 1]$, `levelSubregion` on $[-1, 1]$
equals $(-1 + s^{1/p}, 1 - s^{1/p})$. -/
theorem levelSubregion_example1Density {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    levelSubregion (Set.Icc (-1 : ℝ) 1) (example1Density p) s =
      Set.Ioo (-1 + s ^ (1 / p)) (1 - s ^ (1 / p)) := by
  rw [levelSubregion_def, levelThreshold_example1Density hp hs,
    superlevelSet_example1Threshold_inter_Icc hp hs]

/-- Bridge lemma for Example 1: for $p > 1$ and $s \in [0, 1]$, the volume of `levelSubregion`
on $[-1, 1]$ equals $2(1 - s^{1/p})$. -/
theorem volume_real_levelSubregion_example1Density {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (levelSubregion (Set.Icc (-1 : ℝ) 1) (example1Density p) s) =
      2 * (1 - s ^ (1 / p)) := by
  rw [levelSubregion_def, levelThreshold_example1Density hp hs,
    volume_real_superlevelSet_example1Threshold hp hs]

/-- Bridge lemma for Example 1 (`main.tex:404-408`): for $p > 1$ and $y \in (0, 1]$,
`densityKernel` applied to `example1Density p` on $[-1, 1]$ with $\lambda = 1$ equals
`example1KernelIntegral p y`. -/
theorem densityKernel_example1Density_eq_example1KernelIntegral {p y : ℝ} (hp : 1 < p)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    densityKernel (Set.Icc (-1 : ℝ) 1) (fun _ ↦ 1) (example1Density p) y =
      example1KernelIntegral p y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1y_nonneg : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1y_lt : 1 - y < 1 := by linarith [hy.1]
  have h_ub_nonneg : 0 ≤ (1 - y) ^ p := Real.rpow_nonneg h1y_nonneg p
  have h_ub_le : (1 - y) ^ p ≤ 1 := Real.rpow_le_one h1y_nonneg h1y_lt.le hp0.le
  rw [densityKernel_def, example1KernelIntegral_def]
  have hcongr :
      (∫ s in Set.Icc (0 : ℝ) 1,
        (levelSubregion (Set.Icc (-1 : ℝ) 1) (example1Density p) s).indicator
          (fun _ ↦ (1 : ℝ) / volume.real
            (levelSubregion (Set.Icc (-1 : ℝ) 1) (example1Density p) s)) y) =
      ∫ s in Set.Icc (0 : ℝ) 1,
        (Set.Iio ((1 - y) ^ p)).indicator (fun s ↦ 1 / (2 * (1 - s ^ (1 / p)))) s := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hvol_s := volume_real_levelSubregion_example1Density hp hs
    have hsub_s := levelSubregion_example1Density hp hs
    rw [hvol_s, hsub_s]
    have hmem : y ∈ Set.Ioo (-1 + s ^ (1 / p)) (1 - s ^ (1 / p)) ↔ s < (1 - y) ^ p := by
      have hs_le : s ^ (1 / p) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by positivity)
      have hs_nonneg : 0 ≤ s ^ (1 / p) := Real.rpow_nonneg hs.1 _
      have hleft : -1 + s ^ (1 / p) < y := by linarith [hy.1]
      simp only [mem_Ioo, hleft, true_and]
      constructor
      · intro h
        have hlt : (s ^ (1 / p)) ^ p < (1 - y) ^ p :=
          Real.rpow_lt_rpow hs_nonneg (by linarith) hp0
        rwa [← Real.rpow_mul hs.1, one_div_mul_cancel hp0.ne', Real.rpow_one] at hlt
      · intro h
        have hlt : s ^ (1 / p) < ((1 - y) ^ p) ^ (1 / p) :=
          Real.rpow_lt_rpow hs.1 h (one_div_pos.mpr hp0)
        rw [← Real.rpow_mul h1y_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hlt
        linarith
    by_cases hsy : s < (1 - y) ^ p
    · rw [indicator_of_mem (hmem.mpr hsy), indicator_of_mem hsy]
    · rw [indicator_of_notMem (mt hmem.mp hsy), indicator_of_notMem hsy]
  rw [hcongr, setIntegral_indicator measurableSet_Iio]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iio ((1 - y) ^ p) = Set.Ico 0 ((1 - y) ^ p) := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun ⟨⟨h0, _⟩, hlt⟩ ↦ ⟨h0, hlt⟩, fun ⟨h0, hlt⟩ ↦ ⟨⟨h0, hlt.le.trans h_ub_le⟩, hlt⟩⟩
  rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le h_ub_nonneg]

/-- Combined bridge for integer $p \ge 2$ and $y \in (0, 1]$: `densityKernel` applied to
`example1Density p` on $[-1, 1]$ equals the exact closed-form `example1KernelFormula p y`. -/
theorem densityKernel_example1Density_eq_example1KernelFormula {p : ℕ} (hp : 2 ≤ p)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    densityKernel (Set.Icc (-1 : ℝ) 1) (fun _ ↦ 1) (example1Density p) y =
      example1KernelFormula p y := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  rw [densityKernel_example1Density_eq_example1KernelIntegral hp1 hy,
    example1KernelIntegral_eq_example1KernelFormula (by omega) hy]

/-- Section 2.2 Bullet 4 (`main.tex:278-281`) for every $\varepsilon \in (0, s)$ under non-atomic
level sets $\forall r \in [0, R],\, |[\phi = r] \cap A| = 0$: for any $s \in (0, 1)$ with
$|B_s| > 0$, every $\varepsilon \in (0, s)$ satisfies $B_s \subsetneq B_{s-\varepsilon}$ and
$p(s-\varepsilon; \phi, \phi) < p(s; \phi, \phi) \le R / \fint_A \phi$. -/
theorem forall_eps_levelPPAI_self_lt {α : Type*} [MeasureSpace α]
    {A : Set α} {ϕ : α → ℝ} {s R : ℝ}
    (hmeasA : MeasurableSet A) (hvolA : 0 < volume.real A)
    (hϕ_meas : Measurable ϕ) (hϕ_int : IntegrableOn ϕ A)
    (hϕ_nonneg : ∀ z ∈ A, 0 ≤ ϕ z) (hϕ_le : ∀ z ∈ A, ϕ z ≤ R)
    (hA : 0 < ⨍ z in A, ϕ z) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hvol_s : 0 < volume.real (levelSubregion A ϕ s))
    (hlevel_null : ∀ r ∈ Set.Icc 0 R, volume (ϕ ⁻¹' {r} ∩ A) = 0) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) s,
      levelSubregion A ϕ s ⊂ levelSubregion A ϕ (s - ε) ∧
      0 < volume.real (levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s) ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ (s - ε) < levelPPAI A (fun _ ↦ 1) ϕ ϕ s ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ s ≤ R / (⨍ z in A, ϕ z) := by
  have hR : 0 < R := hA.trans_le (setAverage_le_of_forall_le hvolA hϕ_int hϕ_le)
  have hA_int_pos : 0 < ∫ z in A, ϕ z := by
    rw [setAverage_eq, smul_eq_mul] at hA
    exact pos_of_mul_pos_right hA (inv_nonneg.mpr ENNReal.toReal_nonneg)
  let F : ℝ → ℝ := fun r ↦ ∫ z in superlevelSet ϕ r ∩ A, ϕ z
  have hF_ind : ∀ r, F r = ∫ z in A, (superlevelSet ϕ r).indicator ϕ z := fun r ↦ by
    rw [setIntegral_indicator (measurableSet_superlevelSet hϕ_meas r), inter_comm]
  have hF_anti : Antitone F := fun _ _ hle ↦
    setIntegral_mono_set (hϕ_int.mono_set inter_subset_right)
      (ae_restrict_of_forall_mem ((measurableSet_superlevelSet hϕ_meas _).inter hmeasA)
        fun _ hz ↦ hϕ_nonneg _ hz.2)
      (Eventually.of_forall fun _ hz ↦
        inter_subset_inter_left A (superlevelSet_antitone ϕ hle) hz)
  have hF_zero : F 0 = ∫ z in A, ϕ z := by
    have hdisj : Disjoint (superlevelSet ϕ 0 ∩ A) {z ∈ A | ϕ z = 0} :=
      disjoint_left.mpr fun z h1 h2 ↦ ((mem_superlevelSet_iff ϕ 0 z).mp h1.1).ne' h2.2
    have hunion : (superlevelSet ϕ 0 ∩ A) ∪ {z ∈ A | ϕ z = 0} = A := by
      ext z; refine ⟨fun h ↦ h.elim And.right And.left, fun hz ↦ ?_⟩
      rcases eq_or_lt_of_le (hϕ_nonneg z hz) with h0 | hpos
      · exact Or.inr ⟨hz, h0.symm⟩
      · exact Or.inl ⟨(mem_superlevelSet_iff ϕ 0 z).mpr hpos, hz⟩
    have hm2 := hmeasA.inter (hϕ_meas (measurableSet_singleton 0))
    have h0 : ∫ z in {z ∈ A | ϕ z = 0}, ϕ z = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun _ h ↦ h.2
    have hsub1 : superlevelSet ϕ 0 ∩ A ⊆ A := inter_subset_right
    have hsub2 : {z ∈ A | ϕ z = 0} ⊆ A := fun _ h ↦ h.1
    rw [← hunion, setIntegral_union hdisj hm2 (hϕ_int.mono_set hsub1) (hϕ_int.mono_set hsub2),
      h0, add_zero]
  have hF_R : F R = 0 := by
    have he : superlevelSet ϕ R ∩ A = ∅ := by
      ext z; simp only [mem_inter_iff, mem_superlevelSet_iff, mem_empty_iff_false, iff_false,
        not_and]; exact fun hz hA ↦ (hϕ_le z hA).not_gt hz
    dsimp only [F]; rw [he, setIntegral_empty]
  have hF_cont : ContinuousOn F (Set.Icc 0 R) := by
    let G : ℝ → ℝ := fun r ↦ ∫ z in A, (superlevelSet ϕ r).indicator ϕ z
    have hG_cont : ContinuousOn G (Set.Icc 0 R) := fun r hr ↦ ContinuousAt.continuousWithinAt <| by
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖ϕ z‖)
        (Eventually.of_forall fun r' ↦
          (hϕ_meas.indicator (measurableSet_superlevelSet hϕ_meas r')).aestronglyMeasurable)
        (Eventually.of_forall fun r' ↦ Eventually.of_forall fun z ↦
          norm_indicator_le_norm_self _ _)
        hϕ_int.norm ?_
      have hnull : (volume.restrict A) (ϕ ⁻¹' {r}) = 0 := by
        rw [Measure.restrict_apply (hϕ_meas (measurableSet_singleton r))]; exact hlevel_null r hr
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z (hz : ϕ z ≠ r)
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioi_mem_nhds hlt] with r' hr'
        have hr'' : ϕ z < r' := hr'
        simp [superlevelSet_def, hr''.not_gt, hlt.not_gt]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Iio_mem_nhds hgt] with r' hr'
        have hr'' : r' < ϕ z := hr'
        simp [superlevelSet_def, hr'', hgt]
    exact hG_cont.congr fun r _ ↦ hF_ind r
  have h_attained :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, F (levelThreshold A ϕ t) = (1 - t) * ∫ z in A, ϕ z := by
    intro t ht
    have hivt : (1 - t) * ∫ z in A, ϕ z ∈ Set.Icc (F R) (F 0) := by
      rw [hF_R, hF_zero]
      exact ⟨mul_nonneg (sub_nonneg.mpr ht.2.le) hA_int_pos.le,
        mul_le_of_le_one_left hA_int_pos.le (sub_le_self 1 ht.1.le)⟩
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc' hR.le hF_cont hivt
    let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ F r = (1 - t) * ∫ z in A, ϕ z}
    let S' : Set ℝ := S ∩ Set.Icc 0 R
    have hS'_ne : S'.Nonempty := ⟨r₀, ⟨hr₀_mem.1, hr₀_eq⟩, hr₀_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ (Set.mem_ofPred_eq.mp h).1⟩
    have hS'_bdd : BddBelow S' := ⟨0, fun _ h ↦ (Set.mem_ofPred_eq.mp h.1).1⟩
    have h_sInf_eq : sInf S = sInf S' := by
      refine le_antisymm (csInf_le_csInf hS_bdd hS'_ne inter_subset_left) ?_
      refine le_csInf ⟨r₀, hr₀_mem.1, hr₀_eq⟩ fun r hr ↦ ?_
      by_cases hrR : r ≤ R
      · exact csInf_le hS'_bdd ⟨hr, (Set.mem_ofPred_eq.mp hr).1, hrR⟩
      · exact (csInf_le hS'_bdd hS'_ne.some_mem).trans
          (hS'_ne.some_mem.2.2.trans (le_of_not_ge hrR))
    have hS'_closed : IsClosed S' := by
      have heq : S' = Set.Icc 0 R ∩ F ⁻¹' {(1 - t) * ∫ z in A, ϕ z} := by
        ext r; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h2⟩, h1⟩⟩
      rw [heq]
      exact hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hmem : levelThreshold A ϕ t ∈ S' := by
      rw [levelThreshold_def]; change sInf S ∈ S'; rw [h_sInf_eq]
      exact hS'_closed.csInf_mem hS'_ne hS'_bdd
    exact hmem.1.2
  intro ε hε
  have hε_mem : s - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, by linarith [hε.1, hs.2]⟩
  have hF_lt : F (levelThreshold A ϕ s) < F (levelThreshold A ϕ (s - ε)) := by
    rw [h_attained s hs, h_attained (s - ε) hε_mem]; nlinarith [hε.1, hA_int_pos]
  have hr_lt : levelThreshold A ϕ (s - ε) < levelThreshold A ϕ s := by
    by_contra hle; exact hF_lt.not_ge (hF_anti (le_of_not_gt hle))
  have hsub : levelSubregion A ϕ s ⊆ levelSubregion A ϕ (s - ε) := by
    rw [levelSubregion_def, levelSubregion_def]
    exact inter_subset_inter_left A (superlevelSet_antitone ϕ hr_lt.le)
  have hm_s : MeasurableSet (levelSubregion A ϕ s) := by
    rw [levelSubregion_def]
    exact (measurableSet_superlevelSet hϕ_meas _).inter hmeasA
  have hint_eps : IntegrableOn ϕ (levelSubregion A ϕ (s - ε)) :=
    hϕ_int.mono_set (levelSubregion_subset A ϕ (s - ε))
  have h_int_diff : 0 < ∫ z in levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s, ϕ z := by
    rw [setIntegral_sdiff hm_s hint_eps hsub,
      levelSubregion_def A ϕ (s - ε), levelSubregion_def A ϕ s]
    exact sub_pos.mpr hF_lt
  have h_vol_ne0 : volume (levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s) ≠ 0 := by
    intro h0; rw [setIntegral_measure_zero ϕ h0] at h_int_diff; exact lt_irrefl 0 h_int_diff
  have h_vol_top : volume A ≠ ⊤ := by
    intro htop; simp [Measure.real, htop] at hvolA
  have h_vol_lt_top : volume (levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s) < ⊤ :=
    (measure_mono (sdiff_subset.trans (levelSubregion_subset A ϕ (s - ε)))).trans_lt
      h_vol_top.lt_top
  have hvol_diff : 0 < volume.real (levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s) :=
    ENNReal.toReal_pos h_vol_ne0 h_vol_lt_top.ne
  have hssub : levelSubregion A ϕ s ⊂ levelSubregion A ϕ (s - ε) := by
    refine ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
    rw [hEq, Set.sdiff_self, measureReal_empty] at hvol_diff; exact lt_irrefl 0 hvol_diff
  exact ⟨hssub, hvol_diff,
    levelPPAI_self_lt_of_strict_subregion hA hsub hm_s hvol_s hvol_diff hint_eps,
    levelPPAI_one_le hvol_s hA (hϕ_int.mono_set (levelSubregion_subset A ϕ s)) hϕ_le⟩

/-- Existence of $\varepsilon > 0$ in Section 2.2 Bullet 4 (`main.tex:278-281`) under non-atomic
level sets $\forall r \in [0, R],\, |[\phi = r] \cap A| = 0$: for any $s \in (0, 1)$ with
$|B_s| > 0$, there exists $\varepsilon \in (0, s)$ with $B_s \subsetneq B_{s-\varepsilon}$ and
$p(s-\varepsilon; \phi, \phi) < p(s; \phi, \phi) \le R / \fint_A \phi$. -/
theorem exists_eps_levelPPAI_self_lt {α : Type*} [MeasureSpace α]
    {A : Set α} {ϕ : α → ℝ} {s R : ℝ}
    (hmeasA : MeasurableSet A) (hvolA : 0 < volume.real A)
    (hϕ_meas : Measurable ϕ) (hϕ_int : IntegrableOn ϕ A)
    (hϕ_nonneg : ∀ z ∈ A, 0 ≤ ϕ z) (hϕ_le : ∀ z ∈ A, ϕ z ≤ R)
    (hA : 0 < ⨍ z in A, ϕ z) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hvol_s : 0 < volume.real (levelSubregion A ϕ s))
    (hlevel_null : ∀ r ∈ Set.Icc 0 R, volume (ϕ ⁻¹' {r} ∩ A) = 0) :
    ∃ ε > 0, ε < s ∧
      levelSubregion A ϕ s ⊂ levelSubregion A ϕ (s - ε) ∧
      0 < volume.real (levelSubregion A ϕ (s - ε) \ levelSubregion A ϕ s) ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ (s - ε) < levelPPAI A (fun _ ↦ 1) ϕ ϕ s ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ s ≤ R / (⨍ z in A, ϕ z) :=
  ⟨s / 2, half_pos hs.1, half_lt_self hs.1,
    forall_eps_levelPPAI_self_lt hmeasA hvolA hϕ_meas hϕ_int hϕ_nonneg hϕ_le hA hs hvol_s
      hlevel_null (s / 2) ⟨half_pos hs.1, half_lt_self hs.1⟩⟩

/-- Concrete counterexample to Section 2.2 Bullet 3 using a continuous probability density
$\phi : \mathbb{R} \to \mathbb{R}$ ($\int_{\mathbb{R}} \phi = 1$, $0 \le \phi \le 1/2$) on
$A = (-1, 2) = [\phi > 0]$ with $B^* = [0, 1]$ ($|B^*| = 1 > 0$). -/
theorem example_levelPPAI_one_self_ne :
    let A : Set ℝ := Set.Ioo (-1 : ℝ) 2
    let ϕ : ℝ → ℝ := fun x ↦ max 0 (min (1 / 2 : ℝ) (min ((x + 1) / 2) ((2 - x) / 2)))
    Continuous ϕ ∧ (∀ z, 0 ≤ ϕ z) ∧ (∀ z, ϕ z ≤ 1 / 2) ∧ (∫ z : ℝ, ϕ z = 1) ∧
      A = superlevelSet ϕ 0 ∧ 0 < volume.real (maximizerSet A ϕ (1 / 2)) ∧
      0 < (⨍ z in A, ϕ z) ∧ levelPPAI A (fun _ ↦ 1) ϕ ϕ 1 = 0 ∧
      (1 / 2 : ℝ) / (⨍ z in A, ϕ z) = 3 / 2 ∧
      levelPPAI A (fun _ ↦ 1) ϕ ϕ 1 ≠ (1 / 2 : ℝ) / (⨍ z in A, ϕ z) := by
  intro A ϕ
  have hcont : Continuous ϕ := continuous_const.max (continuous_const.min
    (((continuous_id.add continuous_const).div_const 2).min
      ((continuous_const.sub continuous_id).div_const 2)))
  have hnonneg : ∀ z, 0 ≤ ϕ z := fun z ↦ le_max_left _ _
  have hle : ∀ z, ϕ z ≤ 1 / 2 := fun z ↦ max_le (by norm_num) (min_le_left _ _)
  have hA_eq : A = superlevelSet ϕ 0 := by
    ext z; simp only [A, mem_Ioo, mem_superlevelSet_iff, ϕ, lt_max_iff, lt_irrefl, false_or,
      lt_min_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by norm_num, by linarith, by linarith⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsupp : Function.support ϕ ⊆ A := fun z hz ↦ by
    rw [hA_eq, mem_superlevelSet_iff]
    exact lt_of_le_of_ne (hnonneg z) (Ne.symm (Function.mem_support.mp hz))
  have hmax : maximizerSet A ϕ (1 / 2) = Set.Icc 0 1 := by
    ext z; simp only [mem_maximizerSet_iff, mem_Icc, A, mem_Ioo, ϕ]
    constructor
    · rintro ⟨hz, _, _⟩
      have hmin : (1 / 2 : ℝ) ≤ min (1 / 2 : ℝ) (min ((z + 1) / 2) ((2 - z) / 2)) := by
        by_contra! hlt; exact (max_lt (by norm_num) hlt).ne hz
      have h1 := le_min_iff.mp (le_min_iff.mp hmin).2; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨?_, by linarith, by linarith⟩
      rw [min_eq_left (le_min (by linarith) (by linarith))]; norm_num
  have hvol_max : 0 < volume.real (maximizerSet A ϕ (1 / 2)) := by
    rw [hmax, Real.volume_real_Icc]; norm_num
  have h_int_R : ∫ z : ℝ, ϕ z = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz ↦ Function.notMem_support.mp fun h ↦ hz (hsupp.trans Ioo_subset_Icc_self h)),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hi : ∀ a b, IntervalIntegrable ϕ volume a b := fun a b ↦ hcont.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2)]
    have h1 : ∫ z in (-1 : ℝ)..0, ϕ z = 1 / 4 := by
      have hcon : EqOn ϕ (fun z ↦ (z + 1) / 2) (Set.uIcc (-1) 0) := fun z hz ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hz
        simp only [ϕ, min_eq_left (by linarith [hz.1, hz.2] : (z + 1) / 2 ≤ (2 - z) / 2),
          min_eq_right (by linarith [hz.2] : (z + 1) / 2 ≤ 1 / 2),
          max_eq_right (by linarith [hz.1] : 0 ≤ (z + 1) / 2)]
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_div,
        intervalIntegral.integral_add (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 : ℝ))
          (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const]; norm_num
    have h2 : ∫ z in (0 : ℝ)..1, ϕ z = 1 / 2 := by
      have hcon : EqOn ϕ (fun _ ↦ (1 / 2 : ℝ)) (Set.uIcc 0 1) := fun z hz ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hz
        have h12 : min (1 / 2 : ℝ) (min ((z + 1) / 2) ((2 - z) / 2)) = 1 / 2 :=
          min_eq_left (le_min (by linarith [hz.1]) (by linarith [hz.2]))
        simp only [ϕ, h12]; norm_num
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const]; norm_num
    have h3 : ∫ z in (1 : ℝ)..2, ϕ z = 1 / 4 := by
      have hcon : EqOn ϕ (fun z ↦ (2 - z) / 2) (Set.uIcc 1 2) := fun z hz ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hz
        simp only [ϕ, min_eq_right (by linarith [hz.1, hz.2] : (z + 1) / 2 ≥ (2 - z) / 2),
          min_eq_right (by linarith [hz.1] : (2 - z) / 2 ≤ 1 / 2),
          max_eq_right (by linarith [hz.2] : 0 ≤ (2 - z) / 2)]
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_div,
        intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun x : ℝ ↦ x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const]
      norm_num
    linarith
  have h_int_A : ∫ z in A, ϕ z = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz ↦ Function.notMem_support.mp fun h ↦ hz (hsupp h)), h_int_R]
  have havg : (⨍ z in A, ϕ z) = 1 / 3 := by
    rw [setAverage_eq, smul_eq_mul, h_int_A, mul_one]; norm_num [A, Real.volume_real_Ioo]
  have hϕ_int : IntegrableOn ϕ A := hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hne := levelPPAI_one_self_ne_of_maximizerSet_pos (A := A) (ϕ := ϕ) (R := 1 / 2)
    measurableSet_Ioo hcont.measurable hvol_max hϕ_int (fun z _ ↦ hnonneg z) (fun z _ ↦ hle z)
    (by norm_num) (by rw [havg]; norm_num)
  refine ⟨hcont, hnonneg, hle, h_int_R, hA_eq, hvol_max, by rw [havg]; norm_num, hne.1,
    by rw [havg]; norm_num, hne.2⟩

end Papers.arxiv_2111_08146
