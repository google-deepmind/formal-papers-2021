module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.PartitionSignaling
public import Papers.arxiv_2111_11637.EntropyMax

/-!
# Section VII Deterministic Special Case, Examples 1–3, and Case-1 Errata

This module formalizes the remaining mathematical claims of Section VII (`sec: signaling`,
lines 1575–1653) of Chen, Li, Zhang, Zhang, and Zhou, *On the Capacity of MISO Optical Intensity
Channels With Per-Antenna Intensity Constraints* (`arXiv:2111.11637v2`):

* Total-average deterministic partition special case (`Remark`, lines 1575–1577), including the
  Case-1 disproof `disproof_remark_totalAvg_raw_signal` of the unclipped literal formula
  `X_k = (S - H_{[k]})_+ / h_k` and the repaired deterministic optimality theorem
  `remark_deterministic_partition_totalAvg`
* Example 1 (signaling for `maxConvexMeasure`, lines 1588–1590)
* Example 2 (`3 × 1` EC-OIC max-entropy signaling, lines 1592–1598, Fig. `fig:partition`)
* Example 3 (mergeable `3 × 1` BC-OIC signaling with max-entropy, nonequiprobable OOK, and
  `8`ASK + footnote 6 linear scheme, lines 1626–1653), including the Case-1 disproof
  `disproof_example3_ook_mean` of `E[S] = 0.15` for `P{S = 1} = 0.1`
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

/-! ### Private Measure and Partition Helpers -/

private lemma measure_finsetSum_apply'' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma map_finsetSum_dirac' {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (w : ι → ℝ) (x : ι → α) {f : α → β} (hf : Measurable f) :
    (∑ m ∈ s, ENNReal.ofReal (w m) • Measure.dirac (x m)).map f =
      ∑ m ∈ s, ENNReal.ofReal (w m) • Measure.dirac (f (x m)) := by
  ext A hA; rw [Measure.map_apply hf hA, measure_finsetSum_apply'', measure_finsetSum_apply'']
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hf hA)]
    rfl

private lemma stopLossIntegral_finsetSum_dirac' {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m) {ν : Measure ℝ}
    (hν_eq : ν = ∑ m ∈ s, ENNReal.ofReal (w m) • Measure.dirac (x m))
    (hν : IsUnitSupportLaw ν) {t : ℝ} (ht : t ≤ 1) :
    stopLossIntegral ν t = ∑ m ∈ s, w m * max (x m - t) 0 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_eq_callPriceMeasure hν ht, callPriceMeasure_apply, hν_eq,
    integral_finsetSum_measure fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw m hm), smul_eq_mul,
      callPayoff_apply]

private lemma vol_Ico_ne_top' (a b : ℝ) : volume (Set.Ico a b) ≠ ⊤ :=
  Real.volume_Ico ▸ ENNReal.ofReal_ne_top

private lemma vol_sub_Ico_ne_top' {S : Set ℝ} {a b : ℝ} (h : S ⊆ Set.Ico a b) : volume S ≠ ⊤ :=
  measure_ne_top_of_subset h (vol_Ico_ne_top' a b)

private lemma min_div_right' {a b c : ℝ} (hc : 0 < c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

private lemma partitionEta_last_eq {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (v : Fin n → ℝ)
    (k : Fin n) (hk : k.1 + 1 = n) (κ : ℝ) : partitionEta h v k κ = κ + h k := by
  have hU : (⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = ∅ :=
    Set.iUnion_eq_empty.mpr fun j ↦ Set.iUnion_eq_empty.mpr fun _ ↦ absurd j.isLt (by omega)
  have hs := partitionEta_spec (fun i ↦ (hh.pos i).le) v k κ
  refine le_antisymm (hs.2.2 (κ + h k) (le_add_of_nonneg_right (hh.pos k).le) ?_) hs.1
  rw [hU, Set.sdiff_empty, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal
    (hh.pos k).le]

private lemma partitionSet_last_eq {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (v : Fin n → ℝ)
    (k : Fin n) (hk : k.1 + 1 = n) :
    partitionSet h v k.1 = Set.Ico (v k) (v k + h k) := by
  have hU : (⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = ∅ :=
    Set.iUnion_eq_empty.mpr fun j ↦ Set.iUnion_eq_empty.mpr fun _ ↦ absurd j.isLt (by omega)
  rw [partitionSet_lt h v k.isLt, hU, Set.sdiff_empty, partitionEta_last_eq hh v k hk]

private lemma partitionEta_eq_one_of_Ico {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (v : Fin n → ℝ) (k : Fin n) {b c : ℝ} (hκ : v k ≤ partialGainSum h k.1)
    (hκb : v k ≤ b) (hbc : b ≤ c) (hc1 : c < 1) (hsum : (b - v k) + (1 - c) = h k)
    (hU : (⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = Set.Ico b c) :
    partitionEta h v k (v k) = 1 ∧ partitionSet h v k.1 = Set.Ico (v k) b ∪ Set.Ico c 1 := by
  have hle1 : partitionEta h v k (v k) ≤ 1 := partitionEta_le_one hh v k hκ
  have hge1 : 1 ≤ partitionEta h v k (v k) := by
    by_contra hlt; have hlt1 : partitionEta h v k (v k) < 1 := lt_of_not_ge hlt
    have hsp := partitionEta_spec (fun i ↦ (hh.pos i).le) v k (v k)
    have hκ_le : v k ≤ partitionEta h v k (v k) := le_trans (by linarith [hh.pos k]) hsp.1
    have hsub : Set.Ico (v k) (partitionEta h v k (v k)) \ Set.Ico b c ⊆
        Set.Ico (v k) b ∪ Set.Ico c (partitionEta h v k (v k)) := fun x ⟨hx, hnot⟩ ↦
      (lt_or_ge x b).imp (fun hb ↦ ⟨hx.1, hb⟩)
        fun hb ↦ ⟨le_of_not_gt fun hc ↦ hnot ⟨hb, hc⟩, hx.2⟩
    have hm := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨vol_Ico_ne_top' _ _, vol_Ico_ne_top' _ _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
    rw [hU] at hsp
    rw [hsp.2.1] at hm
    rw [ENNReal.toReal_add (vol_Ico_ne_top' _ _) (vol_Ico_ne_top' _ _), Real.volume_Ico,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hκb)] at hm
    rcases le_or_gt (partitionEta h v k (v k)) c with hηc | hcη
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hηc), ENNReal.toReal_zero] at hm; linarith
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hcη.le)] at hm; linarith
  have hη1 : partitionEta h v k (v k) = 1 := le_antisymm hle1 hge1
  refine ⟨hη1, ?_⟩
  rw [partitionSet_lt h v k.isLt]
  change Set.Ico (v k) (partitionEta h v k (v k)) \
    (⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = _
  rw [hη1, hU]
  ext x; exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ (lt_or_ge x b).imp (⟨h1, ·⟩) fun hb ↦
      ⟨le_of_not_gt fun hc ↦ hn ⟨hb, hc⟩, h2⟩,
    fun hx ↦ hx.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hbc.trans_lt hc1)⟩,
      fun ⟨hb, _⟩ ↦ h2.not_ge hb⟩) fun ⟨h1, h2⟩ ↦ ⟨⟨hκb.trans (hbc.trans h1), h2⟩,
        fun ⟨_, hc⟩ ↦ hc.not_ge h1⟩⟩

private lemma volume_Ico_inter_Iic_le {a b s : ℝ} (hab : a ≤ b) (has : a ≤ s) :
    (volume {p ∈ Set.Ico a b | p ≤ s}).toReal = min (s - a) (b - a) := by
  have hs_sub : Set.Ico a (min s b) ⊆ {p ∈ Set.Ico a b | p ≤ s} := fun p ⟨hp1, hp2⟩ ↦
    ⟨⟨hp1, hp2.trans_le (min_le_right _ _)⟩, hp2.le.trans (min_le_left _ _)⟩
  have hs_sup : {p ∈ Set.Ico a b | p ≤ s} ⊆ Set.Ico a (min s b) ∪ {min s b} := by
    intro p ⟨⟨hp1, hp2⟩, hps⟩
    by_cases hlt : p < min s b
    · exact Or.inl ⟨hp1, hlt⟩
    · have hge : min s b ≤ p := le_of_not_gt hlt
      exact Or.inr (Set.mem_singleton_iff.mpr (le_antisymm (le_min hps hp2.le) hge))
  have hle := ENNReal.toReal_mono (vol_sub_Ico_ne_top' (Set.sep_subset (Set.Ico a b) (· ≤ s)))
    (measure_mono hs_sub)
  have hge := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨vol_Ico_ne_top' a (min s b), by simp⟩)
    ((measure_mono hs_sup).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add (vol_Ico_ne_top' a (min s b)) (by simp), Real.volume_singleton,
    ENNReal.toReal_zero, add_zero] at hge
  have heq : (volume {p ∈ Set.Ico a b | p ≤ s}).toReal =
      (volume (Set.Ico a (min s b))).toReal := le_antisymm hge hle
  rw [heq, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min has hab)),
    min_sub_sub_right]

private lemma volume_Ico_union_Ico_inter_Iic_mid {a b c s : ℝ} (hab : a ≤ b) (_hbc : b ≤ c)
    (_hc1 : c ≤ 1) (hbs : b ≤ s) (hsc : s ≤ c) :
    (volume {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s}).toReal = b - a := by
  have hs_sub : Set.Ico a b ⊆ {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s} := fun p hp ↦
    ⟨Or.inl hp, hp.2.le.trans hbs⟩
  have hs_sup : {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s} ⊆ Set.Ico a b ∪ {c} :=
    fun p ⟨hp, hps⟩ ↦ hp.elim Or.inl fun hq ↦
      Or.inr (Set.mem_singleton_iff.mpr (le_antisymm (hps.trans hsc) hq.1))
  have hsub_ne : volume {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s} ≠ ⊤ :=
    vol_sub_Ico_ne_top' (a := min a c) (b := max b 1) fun p ⟨hp, _⟩ ↦ hp.elim
      (fun h ↦ ⟨(min_le_left _ _).trans h.1, h.2.trans_le (le_max_left _ _)⟩)
      (fun h ↦ ⟨(min_le_right _ _).trans h.1, h.2.trans_le (le_max_right _ _)⟩)
  have hle := ENNReal.toReal_mono hsub_ne (measure_mono hs_sub)
  have hge := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨vol_Ico_ne_top' a b, by simp⟩)
    ((measure_mono hs_sup).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add (vol_Ico_ne_top' a b) (by simp), Real.volume_singleton,
    ENNReal.toReal_zero, add_zero] at hge
  have heq : (volume {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s}).toReal =
      (volume (Set.Ico a b)).toReal := le_antisymm hge hle
  rw [heq, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma volume_Ico_union_Ico_inter_Iic_top {a b c s : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc1 : c ≤ 1) (hcs : c ≤ s) :
    (volume {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s}).toReal =
      (b - a) + min (s - c) (1 - c) := by
  have hdisj : Disjoint (Set.Ico a b) {p ∈ Set.Ico c 1 | p ≤ s} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge (hbc.trans h2.1.1)
  have hA : {p ∈ Set.Ico a b ∪ Set.Ico c 1 | p ≤ s} =
      Set.Ico a b ∪ {p ∈ Set.Ico c 1 | p ≤ s} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
    exact ⟨fun ⟨hp, hps⟩ ↦ hp.elim Or.inl fun hq ↦ Or.inr ⟨hq, hps⟩,
      fun hp ↦ hp.elim (fun hq ↦ ⟨Or.inl hq, hq.2.le.trans (hbc.trans hcs)⟩)
        fun ⟨hq, hps⟩ ↦ ⟨Or.inr hq, hps⟩⟩
  rw [hA, measure_union hdisj (measurableSet_Ico.inter measurableSet_Iic),
    ENNReal.toReal_add (vol_Ico_ne_top' a b)
      (vol_sub_Ico_ne_top' (Set.sep_subset (Set.Ico c 1) (· ≤ s))),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    volume_Ico_inter_Iic_le hc1 hcs]

private lemma partitionSignal_of_Ico {n : ℕ} {h v : Fin n → ℝ}
    {k : Fin n} {a b : ℝ} (hva : v k = a) (hab : a ≤ b)
    (hPk : partitionSet h v k.1 = Set.Ico a b) (s : ℝ) :
    partitionSignal h v k.1 s =
      if s ≤ a then 0 else min (s - a) (b - a) / h k := by
  rw [partitionSignal_lt h v k.isLt, hva, hPk]
  split_ifs with hle
  · rfl
  · rw [volume_Ico_inter_Iic_le hab (lt_of_not_ge hle).le]

/-! ### Deterministic Total-Average Remark (`revisionV3_black.tex:1575–1577`) -/

/-- Literal raw total-average formula `X_k = (S - H_{[k]})_+ / h_k` from the Remark at
`revisionV3_black.tex:1576` (with `H_{[k]} = partialGainSum h (k + 1)` in 0-based `Fin n`
indexing). -/
noncomputable def rawTotalAvgSignal {n : ℕ} (h : Fin n → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : k < n then max (s - partialGainSum h (k + 1)) 0 / h ⟨k, hk⟩ else 0

lemma rawTotalAvgSignal_def {n : ℕ} (h : Fin n → ℝ) (k : ℕ) :
    rawTotalAvgSignal h k = fun s ↦
      if hk : k < n then max (s - partialGainSum h (k + 1)) 0 / h ⟨k, hk⟩ else 0 := by
  ext s; rw [rawTotalAvgSignal]

@[simp] lemma rawTotalAvgSignal_apply {n : ℕ} (h : Fin n → ℝ) (k : ℕ) (s : ℝ) :
    rawTotalAvgSignal h k s =
      if hk : k < n then max (s - partialGainSum h (k + 1)) 0 / h ⟨k, hk⟩ else 0 := by
  rw [rawTotalAvgSignal]

/-- Deterministic total-average greedy signaling map `min ((S - H_{[k-1]})_+ / h_k, 1)`
(`partialGainSum h k` in 0-based indexing), matching `Algorithm:partition` on the deterministic
partition `P_k = [H_{[k-1]}, H_{[k]})`. -/
noncomputable def detTotalAvgSignal {n : ℕ} (h : Fin n → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : k < n then min (max (s - partialGainSum h k) 0 / h ⟨k, hk⟩) 1 else 0

lemma detTotalAvgSignal_def {n : ℕ} (h : Fin n → ℝ) (k : ℕ) :
    detTotalAvgSignal h k = fun s ↦
      if hk : k < n then min (max (s - partialGainSum h k) 0 / h ⟨k, hk⟩) 1 else 0 := by
  ext s; rw [detTotalAvgSignal]

@[simp] lemma detTotalAvgSignal_apply {n : ℕ} (h : Fin n → ℝ) (k : ℕ) (s : ℝ) :
    detTotalAvgSignal h k s =
      if hk : k < n then min (max (s - partialGainSum h k) 0 / h ⟨k, hk⟩) 1 else 0 := by
  rw [detTotalAvgSignal]

/-- Case-1 disproof for the Section VII Remark (`revisionV3_black.tex:1576`): the literal
unclipped expression `X_k = (S - H_{[k]})_+ / h_k` fails even for descending gain vectors
(`h₀ ≥ h₁ ≥ ⋯ ≥ h_{n-1}`), both violating `X₀ ∈ [0, 1]` and failing `∑ h_k X_k = S`. -/
theorem disproof_remark_totalAvg_raw_signal :
    ∃ (n : ℕ) (_ : 2 ≤ n) (h : Fin n → ℝ) (s : ℝ),
      IsGainVector h ∧ Antitone h ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      rawTotalAvgSignal h 0 s ∉ Set.Icc (0 : ℝ) 1 ∧
      ∑ k : Fin n, h k * rawTotalAvgSignal h k.1 s ≠ s := by
  let h : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
  refine ⟨3, by omega, h, 1, isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h], by
      simp [h, Fin.sum_univ_three]; norm_num⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [h],
    ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · have hp1 : partialGainSum h 1 = 2 / 5 := by simp [partialGainSum_def, h]
    intro hmem
    have h0 : rawTotalAvgSignal h 0 1 = 3 / 2 := by
      simp only [rawTotalAvgSignal_apply, Nat.zero_lt_succ, ↓reduceDIte, zero_add, hp1]
      norm_num [h]
    linarith [h0, hmem.2]
  · have hp1 : partialGainSum h 1 = 2 / 5 := by simp [partialGainSum_def, h]
    have hp2 : partialGainSum h 2 = 4 / 5 := by
      simp [partialGainSum_def, h, Fin.sum_univ_three]; norm_num
    have hp3 : partialGainSum h 3 = 1 := by
      simp [partialGainSum_def, h, Fin.sum_univ_three]; norm_num
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, rawTotalAvgSignal_apply,
      Nat.reduceLT, ↓reduceDIte, hp1, hp2, hp3]
    norm_num [h]

private lemma iterGreedyRemainder_partialGainSum' {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    iterGreedyRemainder h (fun j ↦ partialGainSum h j.1) k s = min s (partialGainSum h k) := by
  by_cases hk : k < n
  · rw [iterGreedyRemainder_lt _ _ hk, iterGreedyRemainder_partialGainSum' hh (k + 1) hs,
      greedyMap_eq_min_add_posPart (hh.pos ⟨k, hk⟩).le]
    change min (min s (partialGainSum h (k + 1))) (partialGainSum h k) +
      max (min s (partialGainSum h (k + 1)) - (partialGainSum h k + h ⟨k, hk⟩)) 0 = _
    rw [← partialGainSum_succ_of_lt h hk, max_eq_right (sub_nonpos.mpr (min_le_right _ _)),
      add_zero, min_assoc,
      min_eq_right (monotone_partialGainSum (fun i ↦ (hh.pos i).le) (Nat.le_succ k))]
  · rw [iterGreedyRemainder_of_ge _ _ (Nat.le_of_not_lt hk),
      partialGainSum_eq_one_of_ge hh (Nat.le_of_not_lt hk), min_eq_left hs.2]
termination_by n - k

private lemma partitionSet_partialGainSum_aux {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) :
    let v : Fin n → ℝ := fun j ↦ partialGainSum h j.1
    ∀ d ≤ n, ∀ k : Fin n, n - d ≤ k.1 →
      partitionEta h v k (v k) = partialGainSum h (k.1 + 1) ∧
        partitionSet h v k.1 = Set.Ico (partialGainSum h k.1) (partialGainSum h (k.1 + 1)) := by
  intro v d hd; induction d with
  | zero => intro k hk; exact absurd k.isLt (by omega)
  | succ d ih =>
    intro k hk
    have hlt_eq : ∀ j : Fin n, k.1 < j.1 →
        partitionSet h v j.1 = Set.Ico (partialGainSum h j.1) (partialGainSum h (j.1 + 1)) :=
      fun j hkj ↦ (ih (Nat.le_of_succ_le hd) j (by omega)).2
    let U := ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1
    have hdisj : Disjoint (Set.Ico (v k) (partialGainSum h (k.1 + 1))) U :=
      Set.disjoint_left.mpr fun x hxI hxU ↦ by
        rcases Set.mem_iUnion₂.mp hxU with ⟨j, hkj, hxj⟩
        rw [hlt_eq j hkj] at hxj
        exact hxI.2.not_ge ((monotone_partialGainSum (fun i ↦ (hh.pos i).le) hkj).trans hxj.1)
    have hstep : v k + h k = partialGainSum h (k.1 + 1) :=
      (partialGainSum_succ_of_lt h k.isLt).symm
    have hsp := partitionEta_spec (fun i ↦ (hh.pos i).le) v k (v k)
    have hη_le : partitionEta h v k (v k) ≤ partialGainSum h (k.1 + 1) :=
      hsp.2.2 (partialGainSum h (k.1 + 1)) (hstep ▸ le_add_of_nonneg_right (hh.pos k).le) (by
        rw [sdiff_eq_left.mpr hdisj, Real.volume_Ico, show partialGainSum h (k.1 + 1) - v k = h k
          by linarith, ENNReal.toReal_ofReal (hh.pos k).le])
    have hη : partitionEta h v k (v k) = partialGainSum h (k.1 + 1) :=
      le_antisymm hη_le (hstep ▸ hsp.1)
    refine ⟨hη, ?_⟩
    rw [partitionSet_lt h v k.isLt, hη, sdiff_eq_left.mpr hdisj]

/-- Repaired deterministic interval-partition Remark (`revisionV3_black.tex:1575–1577`):
with `v_k = H_{[k-1]}` (`partialGainSum h k.1`), `Algorithm:partition` produces the fixed,
distribution-independent interval partition `P_k = [H_{[k-1]}, H_{[k]})`, agrees with
`Algorithm:iteration` and `detTotalAvgSignal` on `[0, 1]`, and when `h` is ordered descending
(`h₀ ≥ h₁ ≥ ⋯ ≥ h_{n-1}`) minimizes total average intensity `∑ k, W_k` pointwise and in
expectation among all `[0, 1]ⁿ`-valued vectors satisfying `∑ k, h_k W_k = s`. -/
theorem remark_deterministic_partition_totalAvg {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) :
    let v : Fin n → ℝ := fun j ↦ partialGainSum h j.1
    (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧ Monotone v ∧
      (∀ k : Fin n, partitionEta h v k (v k) = partialGainSum h (k.1 + 1) ∧
        partitionSet h v k.1 = Set.Ico (partialGainSum h k.1) (partialGainSum h (k.1 + 1))) ∧
      (∀ k : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iterGreedySignal h v k.1 s = partitionSignal h v k.1 s ∧
          partitionSignal h v k.1 s = detTotalAvgSignal h k.1 s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∀ k : Fin n, detTotalAvgSignal h k.1 s ∈ Set.Icc (0 : ℝ) 1) ∧
        ∑ k : Fin n, h k * detTotalAvgSignal h k.1 s = s) ∧
      (Antitone h →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w : Fin n → ℝ,
          (∀ k, w k ∈ Set.Icc (0 : ℝ) 1) → ∑ k, h k * w k = s →
          ∑ k : Fin n, detTotalAvgSignal h k.1 s ≤ ∑ k : Fin n, w k) ∧
        (∀ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ →
          (∀ᵐ w ∂μ, ∀ k, w k ∈ Set.Icc (0 : ℝ) 1) →
          ∫ x, ∑ k, x k ∂((μ.map (fun w ↦ ∑ k, h k * w k)).map
            (fun (s : ℝ) (k : Fin n) ↦ partitionSignal h v k.1 s)) ≤
            ∫ x, ∑ k, x k ∂μ)) := by
  intro v
  have hv_mem : ∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1) := fun k ↦
    ⟨partialGainSum_nonneg (fun i ↦ (hh.pos i).le) k.1, le_rfl⟩
  have hv_mono : Monotone v := fun _ _ hij ↦
    monotone_partialGainSum (fun i ↦ (hh.pos i).le) hij
  have hpart : ∀ k : Fin n, partitionEta h v k (v k) = partialGainSum h (k.1 + 1) ∧
      partitionSet h v k.1 = Set.Ico (partialGainSum h k.1) (partialGainSum h (k.1 + 1)) :=
    fun k ↦ partitionSet_partialGainSum_aux hh n le_rfl k (by simp)
  have hsig : ∀ k : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      iterGreedySignal h v k.1 s = partitionSignal h v k.1 s ∧
        partitionSignal h v k.1 s = detTotalAvgSignal h k.1 s := fun k s _ ↦ by
    refine ⟨iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k.1 s, ?_⟩
    rw [partitionSignal_of_Ico (k := k) rfl
        (partialGainSum_succ_of_lt h k.isLt ▸ le_add_of_nonneg_right (hh.pos k).le)
        (hpart k).2 s,
      detTotalAvgSignal_apply, dite_eq_left k.isLt, partialGainSum_succ_sub h k.isLt]
    split_ifs with hs
    · rw [max_eq_right (sub_nonpos.mpr hs), zero_div, min_eq_left zero_le_one]
    · have hs' : partialGainSum h k.1 < s := lt_of_not_ge hs
      rw [max_eq_left (sub_nonneg.mpr hs'.le), min_div_right' (hh.pos k),
        div_self (hh.pos k).ne']
  have hfeas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ k : Fin n, detTotalAvgSignal h k.1 s ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ k : Fin n, h k * detTotalAvgSignal h k.1 s = s := fun s hs ↦
    ⟨fun k ↦ (hsig k s hs).2 ▸ (hsig k s hs).1 ▸ iterGreedySignal_mem_Icc hh v k.1 s, by
      simp_rw [fun k ↦ (hsig k s hs).2.symm, fun k ↦ (hsig k s hs).1.symm]
      exact sum_mul_iterGreedySignal_eq hh hv_mem hs⟩
  refine ⟨hv_mem, hv_mono, hpart, hsig, hfeas, fun hh_anti ↦ ?_⟩
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w : Fin n → ℝ,
      (∀ k, w k ∈ Set.Icc (0 : ℝ) 1) → ∑ k, h k * w k = s →
      ∑ k : Fin n, detTotalAvgSignal h k.1 s ≤ ∑ k : Fin n, w k := by
    intro s hs w hw hsum
    let x : Fin n → ℝ := fun k ↦ detTotalAvgSignal h k.1 s
    have hsum_x : ∑ k, h k * x k = s := (hfeas s hs).2
    rcases (Finset.univ.filter fun k : Fin n ↦ x k < 1).eq_empty_or_nonempty with hem | hne
    · have hx1 : ∀ k, x k = 1 := fun k ↦ by
        have hk := (hfeas s hs).1 k
        by_contra hne1
        have hlt := lt_of_le_of_ne hk.2 hne1
        exact Finset.notMem_empty k (hem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hs1 : s = 1 := by simpa [hx1, hh.sum_eq_one] using hsum_x.symm
      have hzero : ∑ k : Fin n, h k * (1 - w k) = 0 := by
        calc ∑ k : Fin n, h k * (1 - w k)
            = ∑ k : Fin n, (h k - h k * w k) := Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k : Fin n, h k - ∑ k : Fin n, h k * w k :=
            Finset.sum_sub_distrib (f := fun k ↦ h k) (g := fun k ↦ h k * w k)
          _ = 1 - s := by rw [hh.sum_eq_one, hsum]
          _ = 0 := by rw [hs1, sub_self]
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ h k * (1 - w k) := fun k _ ↦
        mul_nonneg (hh.pos k).le (sub_nonneg.mpr (hw k).2)
      have hwk1 : ∀ k, x k = w k := fun k ↦ by
        have h0 : h k * (1 - w k) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero k (Finset.mem_univ k)
        rcases mul_eq_zero.mp h0 with hhk | hw1
        · exact absurd hhk (hh.pos k).ne'
        · rw [hx1 k]; linarith
      exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ hwk1 k)
    · let k₀ := (Finset.univ.filter fun k : Fin n ↦ x k < 1).min' hne
      have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin n ↦ x k < 1 := Finset.min'_mem _ _
      have hk₀_lt : x k₀ < 1 := (Finset.mem_filter.mp hk₀_mem).2
      have hterm : ∀ k : Fin n, h k * (w k - x k) ≤ h k₀ * (w k - x k) := fun k ↦ by
        rcases lt_trichotomy k k₀ with hlt | rfl | hgt
        · have hxk : x k = 1 := by
            by_contra hne1
            have hmem : k ∈ Finset.univ.filter fun j : Fin n ↦ x j < 1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne ((hfeas s hs).1 k).2 hne1⟩
            exact hlt.not_ge (Finset.min'_le _ _ hmem)
          exact mul_le_mul_of_nonpos_right (hh_anti hlt.le) (by linarith [(hw k).2])
        · exact le_rfl
        · have hx0 : x k = 0 := by
            have hk_lt_s : s ≤ partialGainSum h k.1 := by
              have hnot : ¬ (partialGainSum h (k₀.1 + 1) ≤ s) := by
                intro hge; apply hk₀_lt.not_ge
                simp only [x, detTotalAvgSignal_apply, dite_eq_left k₀.isLt]
                refine le_min ?_ le_rfl
                rw [le_div_iff₀ (hh.pos k₀), one_mul]
                exact (by linarith [partialGainSum_succ_of_lt h k₀.isLt] :
                  h k₀ ≤ s - partialGainSum h k₀.1).trans (le_max_left _ _)
              have hle_k : partialGainSum h (k₀.1 + 1) ≤ partialGainSum h k.1 :=
                monotone_partialGainSum (fun i ↦ (hh.pos i).le) hgt
              exact (not_le.mp hnot).le.trans hle_k
            simp [x, detTotalAvgSignal_apply, max_eq_right (sub_nonpos.mpr hk_lt_s)]
          exact mul_le_mul_of_nonneg_right (hh_anti hgt.le) (by linarith [(hw k).1])
      have hsum_le : 0 ≤ h k₀ * ∑ k : Fin n, (w k - x k) := by
        rw [Finset.mul_sum]
        calc 0 = s - s := (sub_self s).symm
          _ = ∑ k, h k * w k - ∑ k, h k * x k := by rw [hsum, hsum_x]
          _ = ∑ k, h k * (w k - x k) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ∑ k, h k₀ * (w k - x k) := Finset.sum_le_sum fun k _ ↦ hterm k
      have hdiff : 0 ≤ ∑ k : Fin n, (w k - x k) :=
        nonneg_of_mul_nonneg_right hsum_le (hh.pos k₀)
      rw [Finset.sum_sub_distrib] at hdiff; linarith
  refine ⟨hpt, fun μ hμ hsupp ↦ ?_⟩
  let ν : Measure ℝ := μ.map (fun w ↦ ∑ k, h k * w k)
  have hm_dot : Measurable (fun w : Fin n → ℝ ↦ ∑ k, h k * w k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hm_sig : Measurable (fun (s : ℝ) (k : Fin n) ↦ partitionSignal h v k.1 s) :=
    measurable_pi_iff.mpr fun k ↦ (continuous_partitionSignal hh hv_mem hv_mono k.1).measurable
  have hsum_ones : (∑ _ : Fin n, (1 : ℝ)) = n := by simp
  have hint_sig : Integrable (fun w : Fin n → ℝ ↦
      ∑ k : Fin n, partitionSignal h v k.1 (∑ j, h j * w j)) μ :=
    Integrable.of_bound (Finset.measurable_sum _ fun k _ ↦
      ((continuous_partitionSignal hh hv_mem hv_mono k.1).measurable.comp
        hm_dot)).aestronglyMeasurable n (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq hsum_ones
      have hk := partitionSignal_mem_Icc hh hv_mem hv_mono k.1 (∑ j, h j * w j)
      rw [abs_of_nonneg hk.1]; exact hk.2)
  have hint_w : Integrable (fun w : Fin n → ℝ ↦ ∑ k, w k) μ :=
    Integrable.of_bound (Finset.measurable_sum _ fun k _ ↦
      measurable_pi_apply k).aestronglyMeasurable n (hsupp.mono fun w hw ↦ by
      rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ by
          rw [abs_of_nonneg (hw k).1]; exact (hw k).2).trans_eq hsum_ones))
  have hmap_int : ∫ x, ∑ k, x k ∂(ν.map (fun (s : ℝ) (k : Fin n) ↦ partitionSignal h v k.1 s)) =
      ∫ w, ∑ k : Fin n, partitionSignal h v k.1 (∑ j, h j * w j) ∂μ := by
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hm_dot.aemeasurable).mpr hμ
    rw [integral_map hm_sig.aemeasurable (Finset.measurable_sum _ fun k _ ↦
      measurable_pi_apply k).aestronglyMeasurable,
      integral_map hm_dot.aemeasurable (Finset.measurable_sum _ fun k _ ↦
        (continuous_partitionSignal hh hv_mem hv_mono k.1).measurable).aestronglyMeasurable]
  change ∫ x, ∑ k, x k ∂(ν.map (fun (s : ℝ) (k : Fin n) ↦ partitionSignal h v k.1 s)) ≤ _
  rw [hmap_int]
  refine integral_mono_ae hint_sig hint_w ?_
  filter_upwards [hsupp] with w hw
  have hs_mem : (∑ j, h j * w j) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hh.pos k).le (hw k).1,
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw k).2 (hh.pos k).le).trans_eq
        (by simp [hh.sum_eq_one])⟩
  simpa only [fun k ↦ (hsig k _ hs_mem).2] using hpt _ hs_mem w hw rfl

/-! ### Example 1: Signaling for the Maximally Convex Distribution (`lines 1588–1590`) -/

/-- Example 1 (`revisionV3_black.tex:1588–1590`): for `ν = maxConvexMeasure h α` and
`v_k = H_{[k-1]}`, `v` solves both `eq:145` and repaired `eq:65`, `Algorithm:partition` yields
`P_k = [H_{[k-1]}, H_{[k]})`, and both greedy signaling algorithms map `maxConvexMeasure h α`
to the maximally correlated `n`-variate binary distribution of Proposition `Prob:MCD`. -/
theorem example1_maxConvex_signaling {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    let ν : Measure ℝ := maxConvexMeasure h α
    let v : Fin n → ℝ := fun j ↦ partialGainSum h j.1
    let φ₁ : ℝ → Fin n → ℝ := fun s k ↦ iterGreedySignal h v k.1 s
    let φ₂ : ℝ → Fin n → ℝ := fun s k ↦ partitionSignal h v k.1 s
    let μBin : Measure (Fin n → ℝ) := ∑ m : Fin (n + 1),
      ENNReal.ofReal (maxConvexMass α m) •
        Measure.dirac (fun k : Fin n ↦ if k.1 < m.1 then 1 else 0)
    (∀ k : Fin n,
      partitionSet h v k.1 = Set.Ico (partialGainSum h k.1) (partialGainSum h (k.1 + 1))) ∧
    (∀ k : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) ∧
    (∀ k : Fin n,
      stopLossIntegral ν (v k) - stopLossIntegral ν (partitionEta h v k (v k)) =
        ∑ m ∈ Finset.univ.filter
          (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k (v k))),
          h m * α m) ∧
    ν.map φ₁ = μBin ∧ ν.map φ₂ = μBin ∧
      IsComonotonicLaw μBin ∧ IsEqualCostLaw α μBin ∧ μBin.map (fun w ↦ ∑ k, h k * w k) = ν := by
  intro ν v φ₁ φ₂ μBin
  have hν : IsUnitSupportLaw ν := isUnitSupportLaw_maxConvexMeasure hh hα
  have hrem := remark_deterministic_partition_totalAvg hh
  obtain ⟨hv_mem, hv_mono, hpart, hsig, _, _⟩ := hrem
  have heq145 : ∀ k : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
        h k * α k := fun k ↦ by
    have hm_c := (continuous_iterGreedyRemainder (fun i ↦ (hh.pos i).le) v (k.1 + 1)).measurable
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hRn : IsUnitSupportLaw (ν.map (iterGreedyRemainder h v (k.1 + 1))) :=
      isUnitSupportLaw_iff.mpr ⟨(Measure.isProbabilityMeasure_map_iff hm_c.aemeasurable).mpr
        inferInstance, (ae_map_iff hm_c.aemeasurable measurableSet_Icc).mpr
          (hν.ae_mem_Icc.mono fun s hs ↦ ⟨(iterGreedyRemainder_mem_Icc hh hv_mem _ hs).1,
            (iterGreedyRemainder_mem_Icc hh hv_mem _ hs).2.trans (partialGainSum_le_one hh _)⟩)⟩
    have hmap : ν.map (iterGreedyRemainder h v (k.1 + 1)) = ∑ m : Fin (n + 1),
        ENNReal.ofReal (maxConvexMass α m) •
          Measure.dirac (min (partialGainSum h m.1) (partialGainSum h (k.1 + 1))) := by
      rw [show ν = ∑ m : Fin (n + 1), ENNReal.ofReal (maxConvexMass α m) •
          Measure.dirac (partialGainSum h m.1) from maxConvexMeasure_def h α,
        map_finsetSum_dirac' _ _ _ hm_c]
      exact Finset.sum_congr rfl fun m _ ↦ congrArg (ENNReal.ofReal (maxConvexMass α m) •
        Measure.dirac ·) (iterGreedyRemainder_partialGainSum' hh (k.1 + 1)
          (partialGainSum_mem_Icc hh m.1))
    have hstep : v k + h k = partialGainSum h (k.1 + 1) := (partialGainSum_succ_of_lt h k.isLt).symm
    have hzero : (∑ m : Fin (n + 1), maxConvexMass α m * max (min (partialGainSum h m.1)
        (partialGainSum h (k.1 + 1)) - partialGainSum h (k.1 + 1)) 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [max_eq_right (sub_nonpos.mpr (min_le_right _ _)), mul_zero]
    rw [stopLossIntegral_finsetSum_dirac' _ _ _ (fun m _ ↦ maxConvexMass_nonneg hα m) hmap hRn
        (partialGainSum_mem_Icc hh k.1).2,
      stopLossIntegral_finsetSum_dirac' _ _ _ (fun m _ ↦ maxConvexMass_nonneg hα m) hmap hRn
        (hstep ▸ (partialGainSum_mem_Icc hh (k.1 + 1)).2), hstep, hzero, sub_zero]
    have hm := monotone_partialGainSum (fun i ↦ (hh.pos i).le)
    have htail : (∑ m : Fin (n + 1), if k.1 < m.1 then maxConvexMass α m else 0) = α k := by
      let g : ℕ → ℝ := fun j ↦
        if hj : j = 0 then 1 else if hj' : j ≤ n then α ⟨j - 1, by omega⟩ else 0
      have hgm (m : Fin (n + 1)) : maxConvexMass α m = g m.1 - g (m.1 + 1) := by
        have := Nat.lt_succ_iff.mp m.isLt; rw [maxConvexMass_def]; dsimp only [g]
        by_cases hn : m.1 < n <;> by_cases h0 : m.1 = 0 <;> simp [h0, hn, this, Nat.succ_le_iff]
      simp_rw [hgm, Fin.sum_univ_eq_sum_range (fun j ↦ if k.1 < j then g j - g (j + 1) else 0),
        ← Finset.sum_filter, show (Finset.range (n + 1)).filter (fun j ↦ k.1 < j) =
          Finset.Ico (k.1 + 1) (n + 1) from by ext; simp; omega]
      have ha := Finset.sum_range_add_sum_Ico (fun j ↦ g j - g (j + 1))
        (by omega : k.1 + 1 ≤ n + 1)
      rw [Finset.sum_range_sub' g, Finset.sum_range_sub' g] at ha
      have h1 : g (k.1 + 1) = α k := by simp [g, Nat.succ_le_of_lt k.isLt]
      have h2 : g (n + 1) = 0 := by simp [g]
      linarith
    rw [show ∑ m : Fin (n + 1), maxConvexMass α m * max (min (partialGainSum h m.1)
        (partialGainSum h (k.1 + 1)) - v k) 0 =
        (∑ m : Fin (n + 1), if k.1 < m.1 then maxConvexMass α m else 0) * h k by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs with hkm
      · rw [min_eq_right (hm hkm), ← hstep]; dsimp only [v]
        rw [add_sub_cancel_left, max_eq_left (hh.pos k).le, mul_comm]
      · rw [max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans (hm (by omega)))),
          mul_zero, zero_mul], htail, mul_comm]
  have heq65 : ∀ k : Fin n,
      stopLossIntegral ν (v k) - stopLossIntegral ν (partitionEta h v k (v k)) =
        ∑ m ∈ Finset.univ.filter
          (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k (v k))),
          h m * α m := fun k ↦ by
    by_cases hk1 : k.1 + 1 < n
    · exact (prop_partition_repaired hh hν hv_mem hv_mono k hk1 (fun j _ ↦ heq145 j)
        ⟨(hv_mem k).1, le_min (hv_mono (show k ≤ ⟨k.1 + 1, hk1⟩ from Nat.le_succ k.1))
          (hv_mem k).2⟩).mpr (heq145 k)
    · exact (prop_partition_repaired_last hh ν k (by omega) (v k)).2.2.mpr (heq145 k)
  have hphi_eq : ∀ m : Fin (n + 1),
      φ₁ (partialGainSum h m.1) = fun k : Fin n ↦ if k.1 < m.1 then 1 else 0 := fun m ↦ by
    ext k
    have hs_mem := partialGainSum_mem_Icc hh m.1
    rw [show φ₁ (partialGainSum h m.1) k = detTotalAvgSignal h k.1 (partialGainSum h m.1) from
      (hsig k _ hs_mem).1.trans (hsig k _ hs_mem).2, detTotalAvgSignal_apply, dite_eq_left k.isLt]
    have hm := monotone_partialGainSum (fun i ↦ (hh.pos i).le)
    split_ifs with hkm
    · have hle : partialGainSum h (k.1 + 1) ≤ partialGainSum h m.1 := hm (Nat.succ_le_of_lt hkm)
      rw [partialGainSum_succ_of_lt h k.isLt] at hle
      have hge1 : 1 ≤ (partialGainSum h m.1 - partialGainSum h k.1) / h k :=
        (le_div_iff₀ (hh.pos k)).mpr (by linarith)
      rw [max_eq_left (by linarith [(hh.pos k).le]), min_eq_right hge1]
    · have hle : partialGainSum h m.1 ≤ partialGainSum h k.1 := hm (Nat.le_of_not_lt hkm)
      rw [max_eq_right (sub_nonpos.mpr hle), zero_div, min_eq_left zero_le_one]
  have hm_φ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun k ↦
    (continuous_iterGreedySignal hh v k.1).measurable
  have hm_φ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun k ↦
    (continuous_partitionSignal hh hv_mem hv_mono k.1).measurable
  have hmap1 : ν.map φ₁ = μBin := by
    rw [show ν = ∑ m : Fin (n + 1), ENNReal.ofReal (maxConvexMass α m) •
        Measure.dirac (partialGainSum h m.1) from maxConvexMeasure_def h α,
      map_finsetSum_dirac' _ _ _ hm_φ₁]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (ENNReal.ofReal (maxConvexMass α m) •
      Measure.dirac ·) (hphi_eq m)
  have hmap2 : ν.map φ₂ = μBin := by
    have hcongr : φ₂ = φ₁ := funext₂ fun s k ↦
      (iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k.1 s).symm
    rw [hcongr, hmap1]
  have halg := algorithm_partition_decomposable hh hv_mem hv_mono hν heq145
  refine ⟨fun k ↦ (hpart k).2, heq145, heq65, hmap1, hmap2, ?_⟩
  simpa only [← hmap2] using halg

/-! ### Example 2: `3 × 1` EC-OIC Maximum-Entropy Signaling (`lines 1592–1598`) -/

/-- Example 2 (`revisionV3_black.tex:1592–1598`, Fig. `fig:partition`): for the `3 × 1` EC-OIC
with `h = ![2/5, 1/5, 2/5]` (`(0.4, 0.2, 0.4)`) and `α = ![4/5, 3/10, 1/10]` (`(0.8, 0.3, 0.1)`),
there exists an exact KKT-optimal maximum-entropy law achieving `gammaE h α` with exact
partition-based signaling; moreover, for the reported threshold vector
`v = ![0, 2/5, 141/250]` (`(0, 0.4, 0.564)`), the partition endpoints and sets are exactly
`P₂ = [0.564, 0.964)`, `P₁ = [0.4, 0.564) ∪ [0.964, 1)` (fixing the `[(0.964, 1)` typo at
line 1596), and `P₀ = [0, 0.4)`, with exact piecewise signaling matching `fig:partition`. -/
theorem example2_ec_maxEntropy_signaling :
    let h : Fin 3 → ℝ := ![2 / 5, 1 / 5, 2 / 5]
    let α : Fin 3 → ℝ := ![4 / 5, 3 / 10, 1 / 10]
    let v : Fin 3 → ℝ := ![0, 2 / 5, 141 / 250]
    (∃ lamStar ∈ ecDualCone 3,
      let μ := maxEntropyMeasure h lamStar
      IsUnitSupportLaw μ ∧ (∫ s, s ∂μ = ∑ k, h k * α k) ∧
      shannonDiffEntropy (maxEntropyPDF h lamStar) = gammaE h α ∧
      ∃ vOpt : Fin 3 → ℝ,
        (∀ j, vOpt j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) ∧ Monotone vOpt ∧
        IsComonotonicLaw (μ.map (fun (s : ℝ) (k : Fin 3) ↦ partitionSignal h vOpt k.1 s)) ∧
        IsEqualCostLaw α (μ.map (fun (s : ℝ) (k : Fin 3) ↦ partitionSignal h vOpt k.1 s)) ∧
        (μ.map (fun (s : ℝ) (k : Fin 3) ↦ partitionSignal h vOpt k.1 s)).map
          (fun w ↦ ∑ k, h k * w k) = μ) ∧
    ((∀ j : Fin 3, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) ∧ Monotone v ∧
      partitionEta h v ⟨2, by omega⟩ (v 2) = 241 / 250 ∧
      partitionSet h v 2 = Set.Ico (141 / 250) (241 / 250) ∧
      partitionEta h v ⟨1, by omega⟩ (v 1) = 1 ∧
      partitionSet h v 1 = Set.Ico (2 / 5) (141 / 250) ∪ Set.Ico (241 / 250) 1 ∧
      partitionEta h v ⟨0, by omega⟩ (v 0) = 2 / 5 ∧
      partitionSet h v 0 = Set.Ico (0 : ℝ) (2 / 5) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∀ k : Fin 3, iterGreedySignal h v k.1 s = partitionSignal h v k.1 s) ∧
        partitionSignal h v 0 s = min (s / (2 / 5)) 1 ∧
        partitionSignal h v 1 s =
          (if s ≤ 2 / 5 then 0
           else if s ≤ 141 / 250 then (s - 2 / 5) / (1 / 5)
           else if s ≤ 241 / 250 then 41 / 50
           else (s - 4 / 5) / (1 / 5)) ∧
        partitionSignal h v 2 s =
          if s ≤ 141 / 250 then 0 else min ((s - 141 / 250) / (2 / 5)) 1)) := by
  intro h α v
  have hh : IsGainVector h := isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h], by
    simp [h, Fin.sum_univ_three]; norm_num⟩
  have hα : IsStrictOrderedIntensity α := isStrictOrderedIntensity_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [α],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [α]⟩
  have hH1 : partialGainSum h 1 = 2 / 5 := by simp [partialGainSum_def, h]
  have hH2 : partialGainSum h 2 = 3 / 5 := by
    simp [partialGainSum_def, h, Fin.sum_univ_three]; norm_num
  have hv_mem : ∀ j : Fin 3, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1) := fun j ↦ by
    fin_cases j
    · norm_num [v]
    · rw [hH1]; norm_num [v]
    · rw [hH2]; norm_num [v]
  have hv_mono : Monotone v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [v]
  have hP2_eta : partitionEta h v ⟨2, by omega⟩ (v 2) = 241 / 250 := by
    rw [partitionEta_last_eq hh v ⟨2, by omega⟩ rfl]; norm_num [v, h]
  have hP2_set : partitionSet h v 2 = Set.Ico (141 / 250) (241 / 250) := by
    have hp := partitionSet_last_eq hh v ⟨2, by omega⟩ rfl
    norm_num [v, h] at hp; exact hp
  have hU1 : (⋃ (j : Fin 3) (_ : (1 : Fin 3).1 < j.1), partitionSet h v j.1) =
      Set.Ico (141 / 250) (241 / 250) := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp at hj; exact hP2_set ▸ hx,
      fun hx ↦ ⟨2, by decide, hP2_set.symm ▸ hx⟩⟩
  have hP1 := partitionEta_eq_one_of_Ico hh v ⟨1, by omega⟩ (hv_mem 1).2
    (by norm_num [v]) (by norm_num) (by norm_num) (by norm_num [v, h]) hU1
  have hP1_eta : partitionEta h v ⟨1, by omega⟩ (v 1) = 1 := by simpa [v] using hP1.1
  have hP1_set : partitionSet h v 1 = Set.Ico (2 / 5) (141 / 250) ∪ Set.Ico (241 / 250) 1 := by
    simpa [v] using hP1.2
  have hU0 : (⋃ (j : Fin 3) (_ : (0 : Fin 3).1 < j.1), partitionSet h v j.1) =
      Set.Ico (2 / 5 : ℝ) 1 := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hx⟩
      fin_cases j
      · simp at hj
      · rw [hP1_set] at hx
        rcases hx with hx1 | hx2
        · exact ⟨hx1.1, hx1.2.trans (by norm_num)⟩
        · exact ⟨(by norm_num : (2 / 5 : ℝ) ≤ 241 / 250).trans hx2.1, hx2.2⟩
      · rw [hP2_set] at hx
        exact ⟨(by norm_num : (2 / 5 : ℝ) ≤ 141 / 250).trans hx.1, hx.2.trans (by norm_num)⟩
    · intro ⟨h1, h2⟩
      rcases lt_or_ge x (141 / 250) with hx1 | hx1
      · exact ⟨1, by decide, hP1_set.symm ▸ Or.inl ⟨h1, hx1⟩⟩
      · rcases lt_or_ge x (241 / 250) with hx2 | hx2
        · exact ⟨2, by decide, hP2_set.symm ▸ ⟨hx1, hx2⟩⟩
        · exact ⟨1, by decide, hP1_set.symm ▸ Or.inr ⟨hx2, h2⟩⟩
  have hdisj0 : Disjoint (Set.Ico (0 : ℝ) (2 / 5))
      (⋃ (j : Fin 3) (_ : (0 : Fin 3).1 < j.1), partitionSet h v j.1) := by
    rw [hU0]; exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have hP0_eta : partitionEta h v ⟨0, by omega⟩ (v 0) = 2 / 5 := by
    have hsp := partitionEta_spec (fun i ↦ (hh.pos i).le) v ⟨0, by omega⟩ (v 0)
    have hv0 : v 0 = 0 := by simp [v]
    have hh0 : h ⟨0, by omega⟩ = 2 / 5 := by simp [h]
    refine le_antisymm (hsp.2.2 (2 / 5) (by norm_num [hv0]) ?_) (by linarith [hsp.1])
    change h ⟨0, by omega⟩ ≤ (volume (Set.Ico (v ⟨0, by omega⟩) (2 / 5) \ _)).toReal
    rw [show v ⟨0, by omega⟩ = 0 from hv0,
      show (⋃ (j : Fin 3) (_ : (⟨0, by omega⟩ : Fin 3).1 < j.1), partitionSet h v j.1) =
        ⋃ (j : Fin 3) (_ : (0 : Fin 3).1 < j.1), partitionSet h v j.1 from rfl,
      sdiff_eq_left.mpr hdisj0, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num),
      hh0]
  have hP0_set : partitionSet h v 0 = Set.Ico (0 : ℝ) (2 / 5) := by
    rw [partitionSet_lt h v (by omega)]
    change Set.Ico (v 0) (partitionEta h v ⟨0, by omega⟩ (v 0)) \
      ⋃ (j : Fin 3) (_ : (0 : Fin 3).1 < j.1), partitionSet h v j.1 = _
    rw [hP0_eta, show v 0 = 0 by simp [v], sdiff_eq_left.mpr hdisj0]
  refine ⟨?_, hv_mem, hv_mono, hP2_eta, hP2_set, hP1_eta, hP1_set, hP0_eta, hP0_set, ?_⟩
  · obtain ⟨lamStar, hlam, hunit, hmean, hstop, hent⟩ :=
      exists_maxEntropyMeasure_ec hh hα (by norm_num [α])
    have hdec : IsDecomposable h α (maxEntropyMeasure h lamStar) :=
      ((thm_main hh hα.isOrderedIntensity hunit hmean).out 2 1).mp hstop
    obtain ⟨vOpt, hvOpt_mem, hvOpt_mono, _, hcom, hec, hmap⟩ :=
      exists_partition_decomposable hh hα.isOrderedIntensity hdec
    exact ⟨lamStar, hlam, hunit, hmean, hent, vOpt, hvOpt_mem, hvOpt_mono, hcom, hec, hmap⟩
  · intro s hs
    refine ⟨fun k ↦ iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k.1 s, ?_, ?_, ?_⟩
    · rw [partitionSignal_of_Ico (k := ⟨0, by omega⟩) (by simp [v]) (by norm_num) hP0_set s]
      split_ifs with hs0
      · have hle : s / (2 / 5) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 (by norm_num)
        rw [min_eq_left (hle.trans zero_le_one)]
        exact (le_antisymm hle (div_nonneg hs.1 (by norm_num))).symm
      · rw [show h ⟨0, by omega⟩ = 2 / 5 by simp [h], sub_zero, sub_zero,
          min_div_right' (by norm_num), div_self (by norm_num)]
    · rw [partitionSignal_lt h v (by omega)]
      have hv1 : v ⟨1, by omega⟩ = 2 / 5 := by simp [v]
      have hh1 : h ⟨1, by omega⟩ = 1 / 5 := by simp [h]
      rw [hv1, hh1, hP1_set]
      split_ifs with h1 h2 h3
      · rfl
      · have hA : {p ∈ Set.Ico (2 / 5 : ℝ) (141 / 250) ∪ Set.Ico (241 / 250) 1 | p ≤ s} =
            {p ∈ Set.Ico (2 / 5 : ℝ) (141 / 250) | p ≤ s} := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, and_congr_left_iff]
          exact fun hps ↦ ⟨fun hp ↦ hp.elim id fun hq ↦ absurd (hq.1.trans hps) (by linarith),
            Or.inl⟩
        rw [hA, volume_Ico_inter_Iic_le (by norm_num) (lt_of_not_ge h1).le,
          min_eq_left (by linarith)]
      · rw [volume_Ico_union_Ico_inter_Iic_mid (by norm_num) (by norm_num) (by norm_num)
          (lt_of_not_ge h2).le h3]
        norm_num
      · rw [volume_Ico_union_Ico_inter_Iic_top (by norm_num) (by norm_num) (by norm_num)
          (lt_of_not_ge h3).le, min_eq_left (by linarith [hs.2])]
        ring
    · rw [partitionSignal_of_Ico (k := ⟨2, by omega⟩) (by simp [v]) (by norm_num) hP2_set s]
      split_ifs with hs2
      · rfl
      · rw [show h ⟨2, by omega⟩ = 2 / 5 by simp [h],
          min_div_right' (by norm_num),
          show (241 / 250 - 141 / 250) / (2 / 5 : ℝ) = 1 by norm_num]

/-! ### Example 3: Mergeable `3 × 1` BC-OIC Signaling and Case-1 OOK Erratum (`lines 1626–1653`) -/

/-- Normalization and mergeability reduction in Example 3 (`revisionV3_black.tex:1626–1632`):
the unnormalized `3 × 1` BC-OIC with `hTilde = (4e-6, 1.5e-6, 3e-6)`, `A = (2, 3, 2.5)`,
`αTilde = (0.4, 0.1, 0.1)` reduces exactly to the `2 × 1` BC-OIC with `h = (0.4, 0.6)` and
`α = (0.4, 0.1)` (`D = 2e-5`). -/
theorem example3_normalization_and_merge :
    let hTilde : Fin 3 → ℝ := ![4 / 10 ^ 6, 3 / (2 * 10 ^ 6), 3 / 10 ^ 6]
    let A : Fin 3 → ℝ := ![2, 3, 5 / 2]
    let αTilde : Fin 3 → ℝ := ![2 / 5, 1 / 10, 1 / 10]
    let D : ℝ := ∑ i, hTilde i * A i
    let h' : Fin 3 → ℝ := fun i ↦ hTilde i * A i / D
    let h : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let α : Fin 2 → ℝ := ![2 / 5, 1 / 10]
    D = 1 / 50000 ∧ h' = ![2 / 5, 9 / 40, 3 / 8] ∧
      mergeGain h' ⟨1, by omega⟩ = h ∧ dropCoord αTilde ⟨1, by omega⟩ = α ∧
      ∀ {σTilde : ℝ}, 0 < σTilde →
        sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel hTilde σTilde)).toReal) ''
          {μ : Measure (Fin 3 → ℝ) | IsProbabilityMeasure μ ∧
            (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧ ∀ k, ∫ x, x k ∂μ ≤ αTilde k * A k}) =
          bcCapacity h α (σTilde / D) := by
  intro hTilde A αTilde D h' h α
  have hD : D = 1 / 50000 := by
    simp only [D, Fin.sum_univ_three, hTilde, A]; norm_num
  have hh'_eq : h' = ![2 / 5, 9 / 40, 3 / 8] := by
    ext i; fin_cases i <;> simp [h', hD, hTilde, A] <;> norm_num
  have hmerge : mergeGain h' ⟨1, by omega⟩ = h := by
    ext i; fin_cases i <;> simp [mergeGain_apply, hh'_eq, h]; norm_num
  have hdrop : dropCoord αTilde ⟨1, by omega⟩ = α := by
    ext i; fin_cases i <;> simp [dropCoord_apply, αTilde, α]
  refine ⟨hD, hh'_eq, hmerge, hdrop, fun {σTilde} hσTilde ↦ ?_⟩
  have hh'_vec : IsGainVector h' := isGainVector_iff.mpr
    ⟨fun i ↦ by rw [hh'_eq]; fin_cases i <;> norm_num, by
      rw [hh'_eq, Fin.sum_univ_three]; norm_num⟩
  have hαT : IsIntensityVector αTilde := isIntensityVector_iff.mpr fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [αTilde]
  have hD_pos : 0 < D := by rw [hD]; norm_num
  have h1 := (unnormalized_capacity_eq (by omega : 0 < 3) (A := A) (hTilde := hTilde)
    (fun i ↦ by fin_cases i <;> norm_num [A])
    (fun i ↦ by fin_cases i <;> norm_num [hTilde]) hαT hσTilde).2
  have h2 := bcCapacity_merge (n := 2) hh'_vec hαT (div_pos hσTilde hD_pos) ⟨1, by omega⟩
    (by norm_num [αTilde])
  change _ = bcCapacity h' αTilde (σTilde / D) at h1
  rw [h1, h2, hmerge, hdrop]

/-- Example 3(1) (`revisionV3_black.tex:1634–1644`): max-entropy BC-OIC partition for
`h = (0.4, 0.6)`, `α = (0.4, 0.1)`, `v = (0, 0.272)`, giving `P₁ = [0.272, 0.872)`,
`P₀ = [0, 0.272) ∪ [0.872, 1)`, and exact unnormalized realizations at `s = 0.2, 0.5, 0.9`. -/
theorem example3_maxEntropy_signaling :
    let A : Fin 3 → ℝ := ![2, 3, 5 / 2]
    let h : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let α : Fin 2 → ℝ := ![2 / 5, 1 / 10]
    let v : Fin 2 → ℝ := ![0, 34 / 125]
    let unnormSig : ℝ → Fin 3 → ℝ := fun s k ↦
      if k.1 = 0 then A k * partitionSignal h v 0 s else A k * partitionSignal h v 1 s
    (∃ lamStar ∈ bcDualCone 2,
      let μ := maxEntropyMeasure h lamStar
      IsUnitSupportLaw μ ∧ shannonDiffEntropy (maxEntropyPDF h lamStar) = gammaB h α) ∧
    ((∀ j : Fin 2, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) ∧ Monotone v ∧
      partitionEta h v ⟨1, by omega⟩ (v 1) = 109 / 125 ∧
      partitionSet h v 1 = Set.Ico (34 / 125) (109 / 125) ∧
      partitionEta h v ⟨0, by omega⟩ (v 0) = 1 ∧
      partitionSet h v 0 = Set.Ico (0 : ℝ) (34 / 125) ∪ Set.Ico (109 / 125) 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 2,
        iterGreedySignal h v k.1 s = partitionSignal h v k.1 s) ∧
      unnormSig (1 / 5) = ![1, 0, 0] ∧
      unnormSig (1 / 2) = ![34 / 25, 57 / 50, 19 / 20] ∧
      unnormSig (9 / 10) = ![3 / 2, 3, 5 / 2]) := by
  intro A h α v unnormSig
  have hh : IsGainVector h := isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h], by
    simp [h, Fin.sum_univ_two]; norm_num⟩
  have hα : IsStrictOrderedIntensity α := isStrictOrderedIntensity_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [α],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [α]⟩
  have hH1 : partialGainSum h 1 = 2 / 5 := by simp [partialGainSum_def, h]
  have hv_mem : ∀ j : Fin 2, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1) := fun j ↦ by
    fin_cases j
    · norm_num [v]
    · rw [hH1]; norm_num [v]
  have hv_mono : Monotone v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [v]
  have hP1_eta : partitionEta h v ⟨1, by omega⟩ (v 1) = 109 / 125 := by
    rw [partitionEta_last_eq hh v ⟨1, by omega⟩ rfl]; norm_num [v, h]
  have hP1_set : partitionSet h v 1 = Set.Ico (34 / 125) (109 / 125) := by
    have hp := partitionSet_last_eq hh v ⟨1, by omega⟩ rfl
    norm_num [v, h] at hp; exact hp
  have hU0 : (⋃ (j : Fin 2) (_ : (0 : Fin 2).1 < j.1), partitionSet h v j.1) =
      Set.Ico (34 / 125) (109 / 125) := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp at hj; exact hP1_set ▸ hx,
      fun hx ↦ ⟨1, by decide, hP1_set.symm ▸ hx⟩⟩
  have hP0 := partitionEta_eq_one_of_Ico hh v ⟨0, by omega⟩ (hv_mem 0).2
    (by norm_num [v]) (by norm_num) (by norm_num) (by norm_num [v, h]) hU0
  have hP0_eta : partitionEta h v ⟨0, by omega⟩ (v 0) = 1 := by simpa [v] using hP0.1
  have hP0_set : partitionSet h v 0 = Set.Ico (0 : ℝ) (34 / 125) ∪ Set.Ico (109 / 125) 1 := by
    simpa [v] using hP0.2
  have hsig_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 2,
      iterGreedySignal h v k.1 s = partitionSignal h v k.1 s := fun s _ k ↦
    iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k.1 s
  have hsig1 : ∀ s : ℝ, partitionSignal h v 1 s =
      if s ≤ 34 / 125 then 0 else min (s - 34 / 125) (3 / 5) / (3 / 5) := fun s ↦ by
    rw [partitionSignal_of_Ico (k := ⟨1, by omega⟩) (by simp [v]) (by norm_num) hP1_set s]
    have hh1 : h ⟨1, by omega⟩ = 3 / 5 := by simp [h]
    rw [hh1, show (109 / 125 - 34 / 125 : ℝ) = 3 / 5 by norm_num]
  have hsig0 : ∀ s : ℝ, s ≤ 1 → partitionSignal h v 0 s =
      if s ≤ 0 then 0 else if s ≤ 34 / 125 then s / (2 / 5)
      else if s ≤ 109 / 125 then (34 / 125) / (2 / 5)
      else (34 / 125 + (s - 109 / 125)) / (2 / 5) := fun s hs1 ↦ by
    rw [partitionSignal_lt h v (by omega)]
    rw [show v ⟨0, by omega⟩ = 0 by simp [v], show h ⟨0, by omega⟩ = 2 / 5 by simp [h],
      hP0_set]
    split_ifs with h0 h1 h2
    · rfl
    · have hA : {p ∈ Set.Ico (0 : ℝ) (34 / 125) ∪ Set.Ico (109 / 125) 1 | p ≤ s} =
          {p ∈ Set.Ico (0 : ℝ) (34 / 125) | p ≤ s} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, and_congr_left_iff]
        exact fun hps ↦ ⟨fun hp ↦ hp.elim id fun hq ↦ absurd (hq.1.trans hps) (by linarith), Or.inl⟩
      rw [hA, volume_Ico_inter_Iic_le (by norm_num) (lt_of_not_ge h0).le,
        min_eq_left (by linarith), sub_zero]
    · rw [volume_Ico_union_Ico_inter_Iic_mid (by norm_num) (by norm_num) (by norm_num)
        (lt_of_not_ge h1).le h2, sub_zero]
    · rw [volume_Ico_union_Ico_inter_Iic_top (by norm_num) (by norm_num) (by norm_num)
        (lt_of_not_ge h2).le, sub_zero, min_eq_left (by linarith)]
  obtain ⟨lamStar, hlam, hunit, _, hent⟩ := exists_maxEntropyMeasure_bc hh hα
  refine ⟨⟨lamStar, hlam, hunit, hent⟩, hv_mem, hv_mono, hP1_eta, hP1_set, hP0_eta, hP0_set,
    hsig_eq, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp only [unnormSig, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte] <;>
      first | (rw [hsig0 _ (by norm_num)]; norm_num [A]) | (rw [hsig1]; norm_num [A])

/-- Case-1 disproof for Example 3(2) (`revisionV3_black.tex:1646`): for binary OOK on `{0, 1}`
with `P{S = 1} = 0.1` (`1/10`), `h = (0.4, 0.6)`, and `a† = (0.1, 0.1)`, the true expectation
is `E[S] = 0.1 = hᵀ a†`, refuting the paper's literal statement `E[S] = 0.15 = hᵀ a†`. -/
theorem disproof_example3_ook_mean :
    let νOOK : Measure ℝ := (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (1 / 10 : ℝ≥0∞) • Measure.dirac 1
    let h : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let aDagger : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    IsProbabilityMeasure νOOK ∧ νOOK {1} = (1 / 10 : ℝ≥0∞) ∧
      ∫ s, s ∂νOOK = 1 / 10 ∧ ∑ k, h k * aDagger k = 1 / 10 ∧
      ∫ s, s ∂νOOK ≠ 3 / 20 ∧ ∑ k, h k * aDagger k ≠ 3 / 20 := by
  intro νOOK h aDagger
  have hν_real : νOOK = ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac 1 := by
    simp [νOOK, ENNReal.ofReal_div_of_pos]
  have hp : IsProbabilityMeasure νOOK := ⟨by
    rw [hν_real]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have h1 : νOOK {1} = (1 / 10 : ℝ≥0∞) := by
    simp [νOOK, add_apply, smul_apply, smul_eq_mul]
  have hint : ∫ s, s ∂νOOK = 1 / 10 := by
    rw [hν_real, integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hdot : ∑ k, h k * aDagger k = 1 / 10 := by simp [Fin.sum_univ_two, h, aDagger]; norm_num
  exact ⟨hp, h1, hint, hdot, by rw [hint]; norm_num, by rw [hdot]; norm_num⟩

/-- Repaired realization for Example 3(2) (`revisionV3_black.tex:1646–1647`): OOK with
`P{S = 1} = 0.1` is `(h, a†)`-decomposable for `a† = (0.1, 0.1) ≤ α` and realized in the
unnormalized `3 × 1` BC-OIC by spatial repetition `X_k = A_k S`. -/
theorem example3_ook_realization :
    let νOOK : Measure ℝ := (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (1 / 10 : ℝ≥0∞) • Measure.dirac 1
    let hTilde : Fin 3 → ℝ := ![4 / 10 ^ 6, 3 / (2 * 10 ^ 6), 3 / 10 ^ 6]
    let A : Fin 3 → ℝ := ![2, 3, 5 / 2]
    let αTilde : Fin 3 → ℝ := ![2 / 5, 1 / 10, 1 / 10]
    let h : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let α : Fin 2 → ℝ := ![2 / 5, 1 / 10]
    let aDagger : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let μ₂ : Measure (Fin 2 → ℝ) := νOOK.map (fun s _ ↦ s)
    let μ₃ : Measure (Fin 3 → ℝ) := νOOK.map (fun s k ↦ A k * s)
    (IsDecomposable h aDagger νOOK ∧ IsComonotonicLaw μ₂ ∧ IsEqualCostLaw aDagger μ₂ ∧
      IsBoundedCostLaw α μ₂ ∧ μ₂.map (fun w ↦ ∑ k, h k * w k) = νOOK) ∧
    (IsProbabilityMeasure μ₃ ∧ (∀ᵐ x ∂μ₃, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧
      (∀ k, ∫ x, x k ∂μ₃ = (1 / 10) * A k ∧ ∫ x, x k ∂μ₃ ≤ αTilde k * A k) ∧
      μ₃.map (fun x ↦ ∑ k, hTilde k * x k) = νOOK.map (fun s ↦ (1 / 50000 : ℝ) * s)) := by
  intro νOOK hTilde A αTilde h α aDagger μ₂ μ₃
  obtain ⟨hprob, _, hint, _, _, _⟩ := disproof_example3_ook_mean
  have hae01 : ∀ᵐ s ∂νOOK, s ∈ ({(0 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff]
    simp [νOOK, add_apply, smul_apply, smul_eq_mul]
  have hm2 : Measurable (fun (s : ℝ) (_ : Fin 2) ↦ s) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hm3 : Measurable (fun (s : ℝ) (k : Fin 3) ↦ A k * s) :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul measurable_id
  have hprob2 : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).mpr hprob
  have hprob3 : IsProbabilityMeasure μ₃ :=
    (Measure.isProbabilityMeasure_map_iff hm3.aemeasurable).mpr hprob
  have hdiag : Set.range (fun (s : ℝ) (_ : Fin 2) ↦ s) = {x : Fin 2 → ℝ | x 0 = x 1} := by
    ext x
    refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ rfl, fun hx ↦ ⟨x 0, by
      ext k; fin_cases k
      · rfl
      · dsimp; exact hx⟩⟩
  have hdiag_meas : MeasurableSet (Set.range (fun (s : ℝ) (_ : Fin 2) ↦ s)) := by
    rw [hdiag]
    exact (isClosed_eq (continuous_apply 0) (continuous_apply 1)).measurableSet
  have hcom2 : IsComonotonicLaw μ₂ := isComonotonicLaw_iff.mpr
    ⟨Set.range (fun (s : ℝ) (_ : Fin 2) ↦ s), hdiag_meas,
      isComonotonicSet_iff.mpr fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ ↦
        (le_total a b).imp (fun h k ↦ ha ▸ hb ▸ h) (fun h k ↦ ha ▸ hb ▸ h),
      by dsimp only [μ₂]; rw [Measure.map_apply hm2 hdiag_meas.compl]
         simp [show (fun (s : ℝ) (_ : Fin 2) ↦ s) ⁻¹'
           (Set.range fun (s : ℝ) (_ : Fin 2) ↦ s)ᶜ = ∅ from by ext s; simp]⟩
  have hsupp2 : ∀ᵐ x ∂μ₂, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
    have hmCube : MeasurableSet {x : Fin 2 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} :=
      (show {x : Fin 2 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} = Set.univ.pi fun _ ↦ Set.Icc 0 1 from
        by ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]) ▸
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    exact (ae_map_iff hm2.aemeasurable hmCube).mpr
      (hae01.mono fun s hs _ ↦ by rcases hs with rfl | rfl <;> norm_num)
  have hint2 : ∀ k : Fin 2, ∫ x, x k ∂μ₂ = aDagger k := fun k ↦ by
    dsimp only [μ₂]
    rw [integral_map hm2.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
    dsimp only; rw [hint]; fin_cases k <;> rfl
  have hec2 : IsEqualCostLaw aDagger μ₂ := isEqualCostLaw_iff.mpr ⟨hprob2, hsupp2, hint2⟩
  have hbc2 : IsBoundedCostLaw α μ₂ := isBoundedCostLaw_iff.mpr ⟨hprob2, hsupp2, fun k ↦ by
    rw [hint2 k]; fin_cases k <;> norm_num [aDagger, α]⟩
  have hm_sum2 : Measurable (fun w : Fin 2 → ℝ ↦ ∑ k, h k * w k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hmap2 : μ₂.map (fun w ↦ ∑ k, h k * w k) = νOOK := by
    dsimp only [μ₂]
    rw [Measure.map_map hm_sum2 hm2]
    convert Measure.map_id using 2; ext s
    simp only [Function.comp_apply, id_eq, Fin.sum_univ_two, h]; norm_num; ring
  have hmBox : MeasurableSet {x : Fin 3 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) (A k)} :=
    (show {x : Fin 3 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) (A k)} = Set.univ.pi fun k ↦ Set.Icc 0 (A k)
      from by ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]) ▸
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hm_sum3 : Measurable (fun x : Fin 3 → ℝ ↦ ∑ k, hTilde k * x k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  refine ⟨⟨isDecomposable_iff.mpr ⟨μ₂, hec2, hmap2⟩, hcom2, hec2, hbc2, hmap2⟩, hprob3, ?_, ?_, ?_⟩
  · refine (ae_map_iff hm3.aemeasurable hmBox).mpr ?_
    filter_upwards [hae01] with s hs k
    rcases hs with rfl | rfl
    · simp only [mul_zero]; fin_cases k <;> norm_num [A]
    · simp only [mul_one]; fin_cases k <;> norm_num [A]
  · intro k
    have hi : ∫ x, x k ∂μ₃ = (1 / 10) * A k := by
      dsimp only [μ₃]
      rw [integral_map hm3.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      change ∫ s, A k * s ∂νOOK = _; rw [integral_const_mul, hint]; ring
    exact ⟨hi, hi.le.trans (mul_le_mul_of_nonneg_right
      (by fin_cases k <;> norm_num [αTilde]) (by fin_cases k <;> norm_num [A]))⟩
  · dsimp only [μ₃]
    rw [Measure.map_map hm_sum3 hm3]
    congr 1; ext s; simp [Fin.sum_univ_three, hTilde, A]; ring

/-- Example 3(3) (`revisionV3_black.tex:1649–1652`): equally spaced equiprobable `8`ASK
`{i Δ : i < 8}` achieves `E[S] = hᵀ α = 0.22` iff `Δ = 11 / 175` (exact form of the 4-decimal
`0.0629`); at `Δ = 11 / 175`, the exact threshold `κ₂* = 79 / 350` (rounded to `0.226` in text)
solves `eq:65` and `eq:145`, yields `P₁ = [79/350, 289/350)`, `P₀ = [0, 79/350) ∪ [289/350, 1)`
and the simplified piecewise signaling rule, and Footnote 6's linear scaling is feasible and
cost-tight in the `3 × 1` unnormalized BC-OIC. -/
theorem example3_8ask_signaling :
    let ν8 : ℝ → Measure ℝ := fun Δ ↦ (8⁻¹ : ℝ≥0∞) • ∑ i : Fin 8, Measure.dirac (i.1 * Δ)
    let hTilde : Fin 3 → ℝ := ![4 / 10 ^ 6, 3 / (2 * 10 ^ 6), 3 / 10 ^ 6]
    let A : Fin 3 → ℝ := ![2, 3, 5 / 2]
    let αTilde : Fin 3 → ℝ := ![2 / 5, 1 / 10, 1 / 10]
    let h : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let α : Fin 2 → ℝ := ![2 / 5, 1 / 10]
    let Δ : ℝ := 11 / 175
    let v : Fin 2 → ℝ := ![0, 79 / 350]
    (∀ δ : ℝ, IsProbabilityMeasure (ν8 δ) ∧ ∫ s, s ∂(ν8 δ) = 7 / 2 * δ ∧
      (∫ s, s ∂(ν8 δ) = ∑ k, h k * α k ↔ δ = 11 / 175)) ∧
    7 / 2 * (629 / 10000 : ℝ) ≠ ∑ k, h k * α k ∧
    IsDecomposable h α (ν8 Δ) ∧
    (v ⟨0, by omega⟩ ∈ Set.Icc (0 : ℝ) (partialGainSum h 0) ∧
      v ⟨1, by omega⟩ ∈ Set.Icc (0 : ℝ) (partialGainSum h 1) ∧ Monotone v ∧
      partitionEta h v ⟨1, by omega⟩ (v 1) = 289 / 350 ∧
      partitionSet h v 1 = Set.Ico (79 / 350) (289 / 350) ∧
      partitionEta h v ⟨0, by omega⟩ (v 0) = 1 ∧
      partitionSet h v 0 = Set.Ico (0 : ℝ) (79 / 350) ∪ Set.Ico (289 / 350) 1 ∧
      (∀ k : Fin 2, stopLossIntegral (ν8 Δ) (v k) -
          stopLossIntegral (ν8 Δ) (partitionEta h v k (v k)) =
        ∑ m ∈ Finset.univ.filter
          (fun m : Fin 2 ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k (v k))),
          h m * α m) ∧
      (∀ k : Fin 2,
        stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
          stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
          h k * α k) ∧
      IsComonotonicLaw ((ν8 Δ).map (fun (s : ℝ) (k : Fin 2) ↦ partitionSignal h v k.1 s)) ∧
      IsEqualCostLaw α ((ν8 Δ).map (fun (s : ℝ) (k : Fin 2) ↦ partitionSignal h v k.1 s)) ∧
      ((ν8 Δ).map (fun (s : ℝ) (k : Fin 2) ↦ partitionSignal h v k.1 s)).map
        (fun w ↦ ∑ k, h k * w k) = ν8 Δ ∧
      (∀ i : Fin 8,
        if i.1 ≤ 3 then
          partitionSignal h v 0 (i.1 * Δ) = i.1 * Δ / h 0 ∧ partitionSignal h v 1 (i.1 * Δ) = 0
        else
          partitionSignal h v 0 (i.1 * Δ) = (79 / 350) / h 0 ∧
            partitionSignal h v 1 (i.1 * Δ) = (i.1 * Δ - 79 / 350) / h 1)) ∧
    (let den : ℝ := h 0 * α 0 + h 1 * α 1
     let φLin : ℝ → Fin 3 → ℝ := fun s k ↦
       if k.1 = 0 then α 0 / den * A k * s else α 1 / den * A k * s
     let μLin : Measure (Fin 3 → ℝ) := (ν8 Δ).map φLin
     IsProbabilityMeasure μLin ∧ (∀ᵐ x ∂μLin, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧
       (∀ k, ∫ x, x k ∂μLin = αTilde k * A k) ∧
       μLin.map (fun x ↦ ∑ k, hTilde k * x k) = (ν8 Δ).map (fun s ↦ (1 / 50000 : ℝ) * s)) := by
  intro ν8 hTilde A αTilde h α Δ v
  have hh : IsGainVector h := isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h], by
    simp [h, Fin.sum_univ_two]; norm_num⟩
  have hα : IsOrderedIntensity α := isOrderedIntensity_iff.mpr
    ⟨isIntensityVector_iff.mpr fun i ↦ by fin_cases i <;> constructor <;> norm_num [α],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [α]⟩
  have hν_eq : ∀ δ : ℝ, ν8 δ = ∑ i : Fin 8, ENNReal.ofReal (1 / 8 : ℝ) • Measure.dirac (i.1 * δ) :=
    fun δ ↦ by
      dsimp only [ν8]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]
  have hprob8 : ∀ δ : ℝ, IsProbabilityMeasure (ν8 δ) := fun δ ↦ ⟨by
    dsimp only [ν8]
    rw [smul_apply, measure_finsetSum_apply'']
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_eq_mul, mul_one, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hint8 : ∀ δ : ℝ, ∫ s, s ∂(ν8 δ) = 7 / 2 * δ := fun δ ↦ by
    rw [hν_eq δ, integral_finsetSum_measure
      (fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
    simp_rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8), smul_eq_mul, Fin.sum_univ_eight]
    norm_num; ring
  have hdot : ∑ k, h k * α k = 11 / 50 := by simp [Fin.sum_univ_two, h, α]; norm_num
  have hΔ_bd : ∀ i : Fin 8, (i.1 : ℝ) * Δ ∈ Set.Icc (0 : ℝ) (77 / 175) := fun i ↦ by
    have h1 : (i.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (by norm_num [Δ]), by
      nlinarith [show Δ = 11 / 175 from rfl]⟩
  have hae8 : ∀ᵐ s ∂(ν8 Δ), s ∈ Set.Icc (0 : ℝ) (77 / 175) := by
    rw [ae_iff, hν_eq Δ, measure_finsetSum_apply'']
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hm_c : MeasurableSet {a : ℝ | a ∉ Set.Icc (0 : ℝ) (77 / 175)} := measurableSet_Icc.compl
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_c,
      Set.indicator_of_notMem (not_not.mpr (hΔ_bd i)), mul_zero]
  have hunitΔ : IsUnitSupportLaw (ν8 Δ) := isUnitSupportLaw_iff.mpr ⟨hprob8 Δ,
    hae8.mono fun _ hs ↦ ⟨hs.1, hs.2.trans (by norm_num)⟩⟩
  have hH1 : partialGainSum h 1 = 2 / 5 := by simp [partialGainSum_def, h]
  have hv_mem : ∀ j : Fin 2, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1) := fun j ↦ by
    fin_cases j
    · norm_num [v]
    · rw [hH1]; norm_num [v]
  have hv_mono : Monotone v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [v]
  have hP1_eta : partitionEta h v ⟨1, by omega⟩ (v 1) = 289 / 350 := by
    rw [partitionEta_last_eq hh v ⟨1, by omega⟩ rfl]; norm_num [v, h]
  have hP1_set : partitionSet h v 1 = Set.Ico (79 / 350) (289 / 350) := by
    have hp := partitionSet_last_eq hh v ⟨1, by omega⟩ rfl
    norm_num [v, h] at hp; exact hp
  have hU0 : (⋃ (j : Fin 2) (_ : (0 : Fin 2).1 < j.1), partitionSet h v j.1) =
      Set.Ico (79 / 350) (289 / 350) := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp at hj; exact hP1_set ▸ hx,
      fun hx ↦ ⟨1, by decide, hP1_set.symm ▸ hx⟩⟩
  have hP0 := partitionEta_eq_one_of_Ico hh v ⟨0, by omega⟩ (hv_mem 0).2
    (by norm_num [v]) (by norm_num) (by norm_num) (by norm_num [v, h]) hU0
  have hP0_eta : partitionEta h v ⟨0, by omega⟩ (v 0) = 1 := by simpa [v] using hP0.1
  have hP0_set : partitionSet h v 0 = Set.Ico (0 : ℝ) (79 / 350) ∪ Set.Ico (289 / 350) 1 := by
    simpa [v] using hP0.2
  have heq145_1 : stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v 2)) (v 1) -
      stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v 2)) (v 1 + h 1) = h 1 * α 1 := by
    rw [show iterGreedyRemainder h v 2 = id from funext (iterGreedyRemainder_of_ge h v le_rfl),
      Measure.map_id, stopLossIntegral_finsetSum_dirac' Finset.univ _ _ (fun _ _ ↦ by norm_num)
        (hν_eq Δ) hunitΔ (by norm_num [v]),
      stopLossIntegral_finsetSum_dirac' Finset.univ _ _ (fun _ _ ↦ by norm_num) (hν_eq Δ) hunitΔ
        (by norm_num [v, h]), Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, one_mul, v, h, Δ]
    norm_num [α]
  have heq145_0 : stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v 1)) (v 0) -
      stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v 1)) (v 0 + h 0) = h 0 * α 0 := by
    have hrem1 : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) (77 / 175) → iterGreedyRemainder h v 1 s =
        if s ≤ 79 / 350 then s else 79 / 350 := fun s hs ↦ by
      rw [iterGreedyRemainder_lt h v (by omega),
        iterGreedyRemainder_of_ge h v le_rfl, greedyMap_apply,
        show v ⟨1, by omega⟩ = 79 / 350 by simp [v],
        show h ⟨1, by omega⟩ = 3 / 5 by simp [h]]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; linarith [hs.2]
    have hm1 : Measurable (iterGreedyRemainder h v 1) :=
      (continuous_iterGreedyRemainder (fun i ↦ (hh.pos i).le) v 1).measurable
    have : IsProbabilityMeasure (ν8 Δ) := hprob8 Δ
    have hR1 : IsUnitSupportLaw ((ν8 Δ).map (iterGreedyRemainder h v 1)) :=
      isUnitSupportLaw_iff.mpr ⟨(Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).mpr
        inferInstance, (ae_map_iff hm1.aemeasurable measurableSet_Icc).mpr
          (hunitΔ.ae_mem_Icc.mono fun s hs ↦ ⟨(iterGreedyRemainder_mem_Icc hh hv_mem 1 hs).1,
            (iterGreedyRemainder_mem_Icc hh hv_mem 1 hs).2.trans (partialGainSum_le_one hh 1)⟩)⟩
    have hmap1 : (ν8 Δ).map (iterGreedyRemainder h v 1) = ∑ i : Fin 8,
        ENNReal.ofReal (1 / 8 : ℝ) • Measure.dirac (iterGreedyRemainder h v 1 (i.1 * Δ)) := by
      rw [hν_eq Δ, map_finsetSum_dirac' _ _ _ hm1]
    rw [stopLossIntegral_finsetSum_dirac' Finset.univ _ _ (fun _ _ ↦ by norm_num) hmap1 hR1
        (by norm_num [v]),
      stopLossIntegral_finsetSum_dirac' Finset.univ _ _ (fun _ _ ↦ by norm_num) hmap1 hR1
        (by norm_num [v, h]), Fin.sum_univ_eight, Fin.sum_univ_eight]
    have hvals : ∀ i : Fin 8, iterGreedyRemainder h v 1 (i.1 * Δ) =
        if (i.1 : ℝ) * Δ ≤ 79 / 350 then (i.1 : ℝ) * Δ else 79 / 350 := fun i ↦
      hrem1 _ (hΔ_bd i)
    simp_rw [hvals]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, one_mul, v, h, Δ]
    norm_num [α]
  have heq145 : ∀ k : Fin 2,
      stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral ((ν8 Δ).map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
        h k * α k := fun k ↦ by fin_cases k <;> [exact heq145_0; exact heq145_1]
  have heq65 : ∀ k : Fin 2, stopLossIntegral (ν8 Δ) (v k) -
      stopLossIntegral (ν8 Δ) (partitionEta h v k (v k)) =
        ∑ m ∈ Finset.univ.filter
          (fun m : Fin 2 ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k (v k))),
          h m * α m := fun k ↦ by
    fin_cases k
    · exact (prop_partition_repaired hh hunitΔ hv_mem hv_mono (0 : Fin 2) (by decide)
        (fun j hj ↦ by fin_cases j <;> [exact absurd hj (by decide); exact heq145 1])
        ⟨(hv_mem 0).1, le_min (hv_mono (by decide)) (hv_mem 0).2⟩).mpr (heq145 0)
    · exact (prop_partition_repaired_last hh (ν8 Δ) ⟨1, by omega⟩ rfl (v 1)).2.2.mpr (heq145 1)
  have halg := algorithm_partition_decomposable hh hv_mem hv_mono hunitΔ heq145
  have hdec8 : IsDecomposable h α (ν8 Δ) := isDecomposable_iff.mpr ⟨_, halg.2.1, halg.2.2⟩
  refine ⟨fun δ ↦ ⟨hprob8 δ, hint8 δ, ?_⟩, ?_, hdec8, ⟨hv_mem 0, hv_mem 1, hv_mono, hP1_eta,
    hP1_set, hP0_eta, hP0_set, heq65, heq145, halg.1, halg.2.1, halg.2.2, ?_⟩, ?_⟩
  · rw [hint8 δ, hdot]; constructor <;> intro he <;> linarith
  · rw [hdot]; norm_num
  · intro i
    have hi_le : (i.1 : ℝ) * Δ ≤ 77 / 175 := (hΔ_bd i).2
    have h0_lt : partitionSignal h v 0 (i.1 * Δ) = if (i.1 : ℝ) * Δ ≤ 0 then 0
        else if (i.1 : ℝ) * Δ ≤ 79 / 350 then (i.1 : ℝ) * Δ / h 0
        else (79 / 350) / h 0 := by
      rw [partitionSignal_lt h v (by omega)]
      change (if (i.1 : ℝ) * Δ ≤ v 0 then 0 else _) = _
      rw [show v 0 = 0 by simp [v], show h ⟨0, by omega⟩ = h 0 from rfl, hP0_set]
      split_ifs with h0 h1
      · rfl
      · have hA : {p ∈ Set.Ico (0 : ℝ) (79 / 350) ∪ Set.Ico (289 / 350) 1 | p ≤ i.1 * Δ} =
            {p ∈ Set.Ico (0 : ℝ) (79 / 350) | p ≤ i.1 * Δ} := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, and_congr_left_iff]
          exact fun hps ↦ ⟨fun hp ↦ hp.elim id fun hq ↦ absurd (hq.1.trans hps) (by linarith),
            Or.inl⟩
        rw [hA, volume_Ico_inter_Iic_le (by norm_num) (lt_of_not_ge h0).le,
          min_eq_left (by linarith), sub_zero]
      · have hA : {p ∈ Set.Ico (0 : ℝ) (79 / 350) ∪ Set.Ico (289 / 350) 1 | p ≤ i.1 * Δ} =
            Set.Ico (0 : ℝ) (79 / 350) := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
          exact ⟨fun ⟨hp, hps⟩ ↦ hp.elim id fun hq ↦ absurd (hq.1.trans hps) (by linarith),
            fun hp ↦ ⟨Or.inl hp, hp.2.le.trans (lt_of_not_ge h1).le⟩⟩
        rw [hA, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    have h1_lt : partitionSignal h v 1 (i.1 * Δ) = if (i.1 : ℝ) * Δ ≤ 79 / 350 then 0
        else (i.1 * Δ - 79 / 350) / h 1 := by
      rw [partitionSignal_of_Ico (k := ⟨1, by omega⟩) (by simp [v]) (by norm_num) hP1_set]
      change (if _ then 0 else _ / h 1) = _
      split_ifs with h1
      · rfl
      · rw [min_eq_left (by linarith)]
    split_ifs with hi3
    · have hi_le3 : (i.1 : ℝ) ≤ 3 := by exact_mod_cast hi3
      have hbd : (i.1 : ℝ) * Δ ≤ 79 / 350 := by nlinarith [show Δ = 11 / 175 from rfl]
      rw [h0_lt, h1_lt]
      simp only [hbd, ↓reduceIte, and_true]
      split_ifs with h0
      · have hi0 : (i.1 : ℝ) = 0 := le_antisymm
          (nonpos_of_mul_nonpos_left h0 (by norm_num [Δ])) (Nat.cast_nonneg _)
        rw [hi0]; simp
      · rfl
    · have hi_ge4_nat : 4 ≤ i.1 := by omega
      have hi_ge4 : (4 : ℝ) ≤ i.1 := by exact_mod_cast hi_ge4_nat
      have hgt : ¬ ((i.1 : ℝ) * Δ ≤ 79 / 350) := by nlinarith [show Δ = 11 / 175 from rfl]
      have hgt0 : ¬ ((i.1 : ℝ) * Δ ≤ 0) :=
        not_le.mpr (mul_pos (by linarith [hi_ge4]) (by norm_num [Δ]))
      rw [h0_lt, h1_lt]
      simp only [hgt0, hgt, ↓reduceIte, and_self]
  · intro den φLin μLin
    have hden : den = 11 / 50 := by simp [den, h, α]; norm_num
    have hm_lin : Measurable φLin := measurable_pi_iff.mpr fun k ↦ by
      dsimp only [φLin]; split_ifs <;> fun_prop
    have hmBox : MeasurableSet {x : Fin 3 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) (A k)} :=
      (show {x : Fin 3 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) (A k)} =
        Set.univ.pi fun k ↦ Set.Icc 0 (A k) from by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]) ▸
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hm_sum3 : Measurable (fun x : Fin 3 → ℝ ↦ ∑ k, hTilde k * x k) :=
      Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    have : IsProbabilityMeasure (ν8 Δ) := hprob8 Δ
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm_lin.aemeasurable).mpr inferInstance,
      ?_, ?_, ?_⟩
    · refine (ae_map_iff hm_lin.aemeasurable hmBox).mpr ?_
      filter_upwards [hae8] with s hs k
      dsimp only [φLin]
      fin_cases k <;> dsimp [α, A] <;> rw [hden] <;> norm_num <;>
        exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · intro k
      dsimp only [μLin]
      rw [integral_map hm_lin.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      have hid : ∫ s, s ∂(ν8 Δ) = 11 / 50 := by rw [hint8 Δ]; norm_num [Δ]
      dsimp only [φLin]
      fin_cases k <;> dsimp [α, αTilde, A] <;> rw [hden] <;> norm_num <;>
        rw [integral_const_mul, hid] <;> norm_num
    · dsimp only [μLin]
      rw [Measure.map_map hm_sum3 hm_lin]
      congr 1; ext s
      simp only [Function.comp_apply, Fin.sum_univ_three, φLin, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, hTilde, A, α]
      rw [hden]; norm_num; ring

end Papers.arxiv_2111_11637

end
