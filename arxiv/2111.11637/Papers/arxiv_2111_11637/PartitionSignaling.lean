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

public import Papers.arxiv_2111_11637.Signaling

/-!
# Partition-Based Greedy Signaling, Erratum Disproofs, and Section VII Examples

Formalizes the interval-partition characterization (`Prop:Partition`), its Case-1 source
discrepancies
and repaired form, and `Algorithm:partition` of Section VII (`sec: signaling`, lines 1537-1573)
and Appendix E (`app:Partition`, lines 2090-2149) of Chen, Li, Zhang, Zhang, and Zhou, *On the
Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`). See `SignalingExamples.lean` for the deterministic total-average special
case and Examples 1-3, and `README.md#formalization-notes` for all Case-1 source discrepancies.
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ### Partition Definitions (`Prop:Partition`, lines 1537-1557) -/

/-- Backward-recursive Borel partition sets `P_k` of `[0, 1)` for `k < n`, with
`P_k = [v_k, η_k(v_k)) \ ⋃_{j > k} P_j` and `P_k = ∅` for `k ≥ n`
(`Prop:Partition`, `revisionV3_black.tex:1539,1550`). -/
noncomputable def partitionSet {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) : Set ℝ :=
  if hk : k < n then
    let U := ⋃ (j : ℕ) (_ : k < j ∧ j < n), partitionSet h v j
    let η := sInf {η : ℝ | v ⟨k, hk⟩ ≤ η ∧
      volume (Set.Ico (v ⟨k, hk⟩) η \ U) = ENNReal.ofReal (h ⟨k, hk⟩)}
    Set.Ico (v ⟨k, hk⟩) η \ U
  else ∅
termination_by n - k

lemma partitionSet_def {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) :
    partitionSet h v k = if hk : k < n then
      let U := ⋃ (j : ℕ) (_ : k < j ∧ j < n), partitionSet h v j
      let η := sInf {η : ℝ | v ⟨k, hk⟩ ≤ η ∧
        volume (Set.Ico (v ⟨k, hk⟩) η \ U) = ENNReal.ofReal (h ⟨k, hk⟩)}
      Set.Ico (v ⟨k, hk⟩) η \ U else ∅ := by rw [partitionSet]

@[simp] lemma partitionSet_of_ge {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    partitionSet h v k = ∅ := by rw [partitionSet_def]; simp [hk.not_gt]

/-- Repaired minimal upper endpoint `η_k(κ)` defined as the infimum of `η ≥ κ` such that
`[κ, η) \ ⋃_{j > k} P_j` has Lebesgue measure `h_k`
(repair of `Prop:Partition`, `revisionV3_black.tex:1544-1547`). -/
noncomputable def partitionEta {n : ℕ} (h v : Fin n → ℝ) (k : Fin n) (κ : ℝ) : ℝ :=
  sInf {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \
    ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = ENNReal.ofReal (h k)}

lemma partitionEta_def {n : ℕ} (h v : Fin n → ℝ) (k : Fin n) :
    partitionEta h v k = fun κ ↦ sInf {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \
      ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = ENNReal.ofReal (h k)} := by
  ext κ; rw [partitionEta]

@[simp] lemma partitionEta_apply {n : ℕ} (h v : Fin n → ℝ) (k : Fin n) (κ : ℝ) :
    partitionEta h v k κ = sInf {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \
      ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = ENNReal.ofReal (h k)} := by
  rw [partitionEta]

private lemma iUnion_nat_eq_fin {n : ℕ} (P : ℕ → Set ℝ) (k : ℕ) :
    (⋃ (j : ℕ) (_ : k < j ∧ j < n), P j) = ⋃ (j : Fin n) (_ : k < j.1), P j.1 := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, hx⟩ ↦ ⟨⟨j, h2⟩, h1, hx⟩, fun ⟨j, h1, hx⟩ ↦ ⟨j.1, ⟨h1, j.isLt⟩, hx⟩⟩

lemma partitionSet_lt {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partitionSet h v k = Set.Ico (v ⟨k, hk⟩) (partitionEta h v ⟨k, hk⟩ (v ⟨k, hk⟩)) \
      ⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1 := by
  rw [partitionSet_def]; simp only [hk, ↓reduceDIte, iUnion_nat_eq_fin, partitionEta_apply]

/-- Repaired strict partition count `N_k(η) = |{j : k < j ∧ v_j < η}|`
(repair of `Prop:Partition`, `revisionV3_black.tex:1554,2114`). -/
noncomputable def partitionCount {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (η : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j < η).card

lemma partitionCount_def {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    partitionCount v k = fun η ↦
      (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j < η).card := by
  ext η; rw [partitionCount]

@[simp] lemma partitionCount_apply {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (η : ℝ) :
    partitionCount v k η =
      (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j < η).card := by
  rw [partitionCount]

/-! ### Measure-Theoretic Endpoint Helper (`etaOfSet`) -/

private noncomputable def etaOfSet (U : Set ℝ) (z κ : ℝ) : ℝ :=
  sInf {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \ U) = ENNReal.ofReal z}

private lemma vol_Ico_ne_top (a b : ℝ) : volume (Set.Ico a b) ≠ ⊤ :=
  Real.volume_Ico ▸ ENNReal.ofReal_ne_top

private lemma vol_sub_Ico_ne_top {S : Set ℝ} {a b : ℝ} (h : S ⊆ Set.Ico a b) : volume S ≠ ⊤ :=
  measure_ne_top_of_subset h (vol_Ico_ne_top a b)

private lemma vol_Ico_sdiff_split (U : Set ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume (Set.Ico a c \ U)).toReal =
      (volume (Set.Ico a b \ U)).toReal + (volume (Set.Ico b c \ U)).toReal := by
  have h := congrArg ENNReal.toReal
    (measure_inter_add_sdiff (μ := volume) (Set.Ico a c \ U) (measurableSet_Iio (a := b)))
  rw [show (Set.Ico a c \ U) ∩ Set.Iio b = Set.Ico a b \ U from by
        ext; exact ⟨fun ⟨⟨h1, u⟩, h2⟩ ↦ ⟨⟨h1.1, h2⟩, u⟩,
          fun ⟨⟨h1, h2⟩, u⟩ ↦ ⟨⟨⟨h1, h2.trans_le hbc⟩, u⟩, h2⟩⟩,
      show (Set.Ico a c \ U) \ Set.Iio b = Set.Ico b c \ U from by
        ext; exact ⟨fun ⟨⟨h1, u⟩, h2⟩ ↦ ⟨⟨le_of_not_gt h2, h1.2⟩, u⟩,
          fun ⟨⟨h1, h2⟩, u⟩ ↦ ⟨⟨⟨hab.trans h1, h2⟩, u⟩, not_lt.mpr h1⟩⟩,
      ENNReal.toReal_add (vol_sub_Ico_ne_top Set.sdiff_subset)
        (vol_sub_Ico_ne_top Set.sdiff_subset)] at h; exact h.symm

private lemma vol_Ico_sdiff_mono (U : Set ℝ) (κ : ℝ) :
    Monotone fun η ↦ (volume (Set.Ico κ η \ U)).toReal := fun _ _ h12 ↦
  ENNReal.toReal_mono (vol_sub_Ico_ne_top Set.sdiff_subset)
    (measure_mono (Set.sdiff_subset_sdiff_left (Set.Ico_subset_Ico_right h12)))

private lemma vol_Ico_sdiff_lip (U : Set ℝ) (κ : ℝ) :
    LipschitzWith 1 (fun η ↦ (volume (Set.Ico κ η \ U)).toReal) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro η₁ η₂
  wlog h12 : η₁ ≤ η₂ generalizing η₁ η₂
  · rw [dist_comm, dist_comm η₁ η₂]; exact this η₂ η₁ (le_of_not_ge h12)
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨vol_sub_Ico_ne_top Set.sdiff_subset, vol_Ico_ne_top η₁ η₂⟩)
    ((measure_mono fun (x : ℝ) (hx : x ∈ Set.Ico κ η₂ \ U) ↦ (lt_or_ge x η₁).imp
      (fun h ↦ ⟨⟨hx.1.1, h⟩, hx.2⟩) (fun h ↦ ⟨h, hx.1.2⟩)).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add (vol_sub_Ico_ne_top Set.sdiff_subset) (vol_Ico_ne_top η₁ η₂),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)] at hle
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (vol_Ico_sdiff_mono U κ h12)),
    abs_of_nonpos (sub_nonpos.mpr h12)]; dsimp only; linarith

private lemma exists_Ico_sdiff_eq {U : Set ℝ} {z κ b : ℝ} (hz : 0 ≤ z) (hκb : κ ≤ b)
    (hb : z ≤ (volume (Set.Ico κ b \ U)).toReal) :
    ∃ η ∈ Set.Icc κ b, volume (Set.Ico κ η \ U) = ENNReal.ofReal z :=
  let ⟨η, hη, hf⟩ := intermediate_value_Icc hκb
    (vol_Ico_sdiff_lip U κ).continuous.continuousOn ⟨by simp [hz], hb⟩
  ⟨η, hη, by rw [← hf, ENNReal.ofReal_toReal (vol_sub_Ico_ne_top Set.sdiff_subset)]⟩

private lemma etaOfSet_mem {U : Set ℝ} (hU : volume U ≠ ⊤) {z : ℝ} (hz : 0 ≤ z) (κ : ℝ) :
    κ ≤ etaOfSet U z κ ∧ volume (Set.Ico κ (etaOfSet U z κ) \ U) = ENNReal.ofReal z := by
  have hS : IsClosed {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \ U) = ENNReal.ofReal z} := by
    rw [show {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \ U) = ENNReal.ofReal z} =
        {η : ℝ | κ ≤ η ∧ (volume (Set.Ico κ η \ U)).toReal = z} from by
      ext; exact and_congr_right fun _ ↦ ⟨(· ▸ ENNReal.toReal_ofReal hz),
        fun h ↦ by rw [← h, ENNReal.ofReal_toReal (vol_sub_Ico_ne_top Set.sdiff_subset)]⟩]
    exact isClosed_Ici.inter (isClosed_eq (vol_Ico_sdiff_lip U κ).continuous continuous_const)
  have hhi : κ ≤ κ + z + (volume U).toReal := by linarith [ENNReal.toReal_nonneg (a := volume U)]
  have hv := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vol_sub_Ico_ne_top Set.sdiff_subset, hU⟩)
    ((measure_mono (show Set.Ico κ (κ + z + (volume U).toReal) ⊆
        (Set.Ico κ (κ + z + (volume U).toReal) \ U) ∪ U from fun _ hx ↦
      by_cases (fun h : _ ∈ U ↦ Or.inr h) fun h ↦ Or.inl ⟨hx, h⟩)).trans
      (measure_union_le _ _))
  rw [ENNReal.toReal_add (vol_sub_Ico_ne_top Set.sdiff_subset) hU, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hhi)] at hv
  obtain ⟨η, hη, hveq⟩ := exists_Ico_sdiff_eq hz hhi (by linarith)
  exact hS.csInf_mem ⟨η, hη.1, hveq⟩ ⟨κ, fun _ hr ↦ hr.1⟩

private lemma etaOfSet_le_iff {U : Set ℝ} (hU : volume U ≠ ⊤) {z : ℝ} (hz : 0 ≤ z) {κ η : ℝ}
    (hκη : κ ≤ η) : etaOfSet U z κ ≤ η ↔ z ≤ (volume (Set.Ico κ η \ U)).toReal := by
  refine ⟨fun hle ↦ ?_, fun hz_le ↦ ?_⟩
  · have hm := vol_Ico_sdiff_mono U κ hle; dsimp only at hm
    rwa [(etaOfSet_mem hU hz κ).2, ENNReal.toReal_ofReal hz] at hm
  · obtain ⟨t, ht, hteq⟩ := exists_Ico_sdiff_eq hz hκη hz_le
    dsimp only [etaOfSet]
    refine (csInf_le (s := {η : ℝ | κ ≤ η ∧ volume (Set.Ico κ η \ U) = ENNReal.ofReal z})
      ⟨κ, fun _ hr ↦ hr.1⟩ ⟨ht.1, hteq⟩).trans ht.2

private lemma add_le_etaOfSet {U : Set ℝ} (hU : volume U ≠ ⊤) {z : ℝ} (hz : 0 ≤ z) (κ : ℝ) :
    κ + z ≤ etaOfSet U z κ := by
  have hm := etaOfSet_mem hU hz κ
  have hr := ENNReal.toReal_mono (vol_Ico_ne_top _ _)
    (measure_mono (μ := volume) (Set.sdiff_subset : Set.Ico κ (etaOfSet U z κ) \ U ⊆ _))
  rw [hm.2, Real.volume_Ico, ENNReal.toReal_ofReal hz,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hm.1)] at hr; linarith

private lemma etaOfSet_eq_add_of_disjoint {U : Set ℝ} (hU : volume U ≠ ⊤) {z : ℝ} (hz : 0 ≤ z)
    {κ : ℝ} (hdisj : Disjoint (Set.Ico κ (κ + z)) U) :
    etaOfSet U z κ = κ + z ∧ Set.Ico κ (κ + z) \ U = Set.Ico κ (κ + z) :=
  ⟨le_antisymm ((etaOfSet_le_iff hU hz (le_add_of_nonneg_right hz)).mpr (by
    rw [sdiff_eq_left.mpr hdisj, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hz]))
    (add_le_etaOfSet hU hz κ), sdiff_eq_left.mpr hdisj⟩

private lemma etaOfSet_eq_one_of_Ico {κ b c z : ℝ} (hκb : κ ≤ b) (hbc : b ≤ c) (hc1 : c < 1)
    (hz : 0 ≤ z) (hsum : (b - κ) + (1 - c) = z) :
    etaOfSet (Set.Ico b c) z κ = 1 ∧
      Set.Ico κ 1 \ Set.Ico b c = Set.Ico κ b ∪ Set.Ico c 1 := by
  have hs1 : Set.Ico κ 1 \ Set.Ico b c = Set.Ico κ b ∪ Set.Ico c 1 := by
    ext; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ (lt_or_ge _ b).imp (⟨h1, ·⟩)
        fun hb ↦ ⟨le_of_not_gt fun hc ↦ h3 ⟨hb, hc⟩, h2⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hbc.trans_lt hc1)⟩, fun ⟨hb, _⟩ ↦
        h2.not_ge hb⟩) fun ⟨h1, h2⟩ ↦ ⟨⟨hκb.trans (hbc.trans h1), h2⟩, fun ⟨_, hc⟩ ↦
          hc.not_ge h1⟩⟩
  have hvol1 : (volume (Set.Ico κ 1 \ Set.Ico b c)).toReal = z := by
    rw [hs1, measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le hbc).not_ge h2.1)
        measurableSet_Ico, ENNReal.toReal_add (vol_Ico_ne_top _ _) (vol_Ico_ne_top _ _),
      Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hκb),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hc1.le), hsum]
  refine ⟨le_antisymm ((etaOfSet_le_iff (vol_Ico_ne_top b c) hz
      (hκb.trans (hbc.trans hc1.le))).mpr hvol1.ge) ?_, hs1⟩
  by_contra hlt; have hlt1 : etaOfSet (Set.Ico b c) z κ < 1 := lt_of_not_ge hlt
  have hm := etaOfSet_mem (vol_Ico_ne_top b c) hz κ
  have hs := vol_Ico_sdiff_split (Set.Ico b c) hm.1 hlt1.le
  have hle := ENNReal.toReal_mono (vol_sub_Ico_ne_top Set.sdiff_subset) (measure_mono
    (show Set.Ico (max (etaOfSet (Set.Ico b c) z κ) c) 1 ⊆
        Set.Ico (etaOfSet (Set.Ico b c) z κ) 1 \ Set.Ico b c from fun _ hx ↦
      ⟨⟨(le_max_left _ _).trans hx.1, hx.2⟩,
        fun ⟨_, hc⟩ ↦ hc.not_ge ((le_max_right _ _).trans hx.1)⟩))
  rw [hvol1, hm.2, ENNReal.toReal_ofReal hz] at hs
  rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hlt1.le hc1.le))] at hle
  linarith [max_lt hlt1 hc1]

/-! ### Basic Partition Set Properties -/

/-- Measurability of every `partitionSet h v k`. -/
theorem measurableSet_partitionSet {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) :
    MeasurableSet (partitionSet h v k) := by
  by_cases hk : k < n
  · rw [partitionSet_lt h v hk]
    exact measurableSet_Ico.diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      have : n - j.1 < n - k := by omega
      measurableSet_partitionSet h v j.1)
  · rw [partitionSet_of_ge h v (Nat.le_of_not_lt hk)]; exact MeasurableSet.empty
termination_by n - k

private lemma partitionSet_disjoint_of_lt {n : ℕ} (h v : Fin n → ℝ) {i j : ℕ} (hij : i < j) :
    Disjoint (partitionSet h v i) (partitionSet h v j) := by
  by_cases hj : j < n
  · rw [partitionSet_lt h v (hij.trans hj)]
    exact Set.disjoint_sdiff_left.mono_right fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨⟨j, hj⟩, hij, hx⟩
  · rw [partitionSet_of_ge h v (Nat.le_of_not_lt hj)]; exact disjoint_bot_right

/-- Pairwise disjointness of `partitionSet h v`. -/
theorem partitionSet_disjoint {n : ℕ} (h v : Fin n → ℝ) :
    Pairwise fun i j ↦ Disjoint (partitionSet h v i) (partitionSet h v j) := fun _ _ hij ↦
  (lt_or_gt_of_ne hij).elim (partitionSet_disjoint_of_lt h v)
    fun hgt ↦ (partitionSet_disjoint_of_lt h v hgt).symm

private lemma vol_partitionSet_eq_ofReal {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) :
    volume (partitionSet h v k) = if hk : k < n then ENNReal.ofReal (h ⟨k, hk⟩) else 0 := by
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    have hU_ne : volume (⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun j hj ↦ by
        have : n - j.1 < n - k := by have := (Finset.mem_filter.mp hj).2; omega
        rw [vol_partitionSet_eq_ofReal h v j.1]; simp [j.isLt])
        ((measure_mono fun _ hx ↦ let ⟨j, hkj, hxj⟩ := Set.mem_iUnion₂.mp hx
          Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, hxj⟩).trans
          (measure_biUnion_finset_le _ (fun j ↦ partitionSet h v j.1)))
    rw [partitionSet_lt h v hk]
    rcases le_or_gt 0 (h ⟨k, hk⟩) with hz | hz
    · exact (etaOfSet_mem hU_ne hz (v ⟨k, hk⟩)).2
    · have h0 : ENNReal.ofReal (h ⟨k, hk⟩) = ENNReal.ofReal 0 := by simp [hz.le]
      rw [h0, partitionEta_apply, h0]; exact (etaOfSet_mem hU_ne le_rfl (v ⟨k, hk⟩)).2
  · simp only [hk, ↓reduceDIte, partitionSet_of_ge h v (Nat.le_of_not_lt hk), measure_empty]
termination_by n - k

private lemma vol_iUnion_gt_ne_top {n : ℕ} (h v : Fin n → ℝ) (k : Fin n) :
    volume (⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun j _ ↦ by
      rw [vol_partitionSet_eq_ofReal h v j.1]; simp [j.isLt])
    ((measure_mono fun _ hx ↦ let ⟨j, _, hx⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hx⟩).trans
      (measure_biUnion_finset_le _ (fun j ↦ partitionSet h v j.1)))

/-- Exact Lebesgue measure of each partition set: `(volume (partitionSet h v k.1)).toReal = h k`
whenever `0 ≤ h k`. -/
theorem volume_partitionSet {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (v : Fin n → ℝ)
    (k : Fin n) : (volume (partitionSet h v k.1)).toReal = h k := by
  rw [vol_partitionSet_eq_ofReal]; simp [k.isLt, ENNReal.toReal_ofReal (hh k)]

/-- Minimal existence and characterization of `partitionEta h v k κ` when `0 ≤ h`. -/
theorem partitionEta_spec {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (v : Fin n → ℝ)
    (k : Fin n) (κ : ℝ) :
    κ + h k ≤ partitionEta h v k κ ∧
      (volume (Set.Ico κ (partitionEta h v k κ) \
        ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1)).toReal = h k ∧
      ∀ η : ℝ, κ ≤ η →
        h k ≤ (volume (Set.Ico κ η \
          ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1)).toReal →
        partitionEta h v k κ ≤ η := by
  have hU := vol_iUnion_gt_ne_top h v k; have hm := etaOfSet_mem hU (hh k) κ
  refine ⟨add_le_etaOfSet hU (hh k) κ, ?_,
    fun η hκη hle ↦ (etaOfSet_le_iff hU (hh k) hκη).mpr hle⟩
  change (volume (Set.Ico κ (etaOfSet _ (h k) κ) \ _)).toReal = h k
  rw [hm.2, ENNReal.toReal_ofReal (hh k)]

private lemma toReal_vol_biUnion_partitionSet {n : ℕ} {h : Fin n → ℝ} (hh0 : ∀ i, 0 ≤ h i)
    (v : Fin n → ℝ) (S : Finset (Fin n)) :
    volume (⋃ j ∈ S, partitionSet h v j.1) ≠ ⊤ ∧
      (volume (⋃ j ∈ S, partitionSet h v j.1)).toReal = ∑ j ∈ S, h j := by
  have hv : volume (⋃ j ∈ S, partitionSet h v j.1) = ∑ j ∈ S, volume (partitionSet h v j.1) :=
    measure_biUnion_finset (fun _ _ _ _ hij ↦ partitionSet_disjoint h v
      (Fin.val_injective.ne hij)) fun j _ ↦ measurableSet_partitionSet h v j.1
  refine ⟨hv ▸ ENNReal.sum_ne_top.mpr fun j _ ↦ by
    rw [vol_partitionSet_eq_ofReal]; simp [j.isLt], ?_⟩
  rw [hv, ENNReal.toReal_sum fun j _ ↦ by rw [vol_partitionSet_eq_ofReal]; simp [j.isLt]]
  exact Finset.sum_congr rfl fun j _ ↦ volume_partitionSet hh0 v j

private lemma iUnion_ge_eq_empty {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    (⋃ (j : Fin n) (_ : k ≤ j.1), partitionSet h v j.1) = ∅ :=
  Set.iUnion_eq_empty.mpr fun j ↦ Set.iUnion_eq_empty.mpr fun _ ↦ absurd j.isLt (by omega)

private lemma iUnion_gt_last_eq_empty {n : ℕ} (h v : Fin n → ℝ) {k : Fin n} (hk : k.1 + 1 = n) :
    (⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1) = ∅ :=
  Set.iUnion_eq_empty.mpr fun j ↦ Set.iUnion_eq_empty.mpr fun _ ↦ absurd j.isLt (by omega)

private lemma partitionEta_last {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (v : Fin n → ℝ)
    (k : Fin n) (hk : k.1 + 1 = n) (κ : ℝ) : partitionEta h v k κ = κ + h k :=
  let hs := partitionEta_spec hh v k κ
  le_antisymm (hs.2.2 (κ + h k) (le_add_of_nonneg_right (hh k)) (by
    rw [iUnion_gt_last_eq_empty h v hk, Set.sdiff_empty, Real.volume_Ico, add_sub_cancel_left,
      ENNReal.toReal_ofReal (hh k)])) hs.1

private lemma partitionSet_last {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (v : Fin n → ℝ)
    (k : Fin n) (hk : k.1 + 1 = n) : partitionSet h v k.1 = Set.Ico (v k) (v k + h k) := by
  rw [partitionSet_lt h v k.isLt, iUnion_gt_last_eq_empty h v hk, Set.sdiff_empty,
    partitionEta_last hh v k hk]

private lemma measure_finsetSum_apply' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma map_finsetSum_dirac {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (w : ι → ℝ) (x : ι → α) {f : α → β} (hf : Measurable f) :
    (∑ m ∈ s, ENNReal.ofReal (w m) • Measure.dirac (x m)).map f =
      ∑ m ∈ s, ENNReal.ofReal (w m) • Measure.dirac (f (x m)) := by
  ext A hA; rw [Measure.map_apply hf hA, measure_finsetSum_apply', measure_finsetSum_apply']
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hf hA)]
    rfl

private lemma stopLossIntegral_finsetSum_dirac {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m) {ν : Measure ℝ}
    (hν_eq : ν = ∑ m ∈ s, ENNReal.ofReal (w m) • Measure.dirac (x m))
    (hν : IsUnitSupportLaw ν) {t : ℝ} (ht : t ≤ 1) :
    stopLossIntegral ν t = ∑ m ∈ s, w m * max (x m - t) 0 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_eq_callPriceMeasure hν ht, callPriceMeasure_apply, hν_eq,
    integral_finsetSum_measure fun _ _ ↦ (integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw m hm), smul_eq_mul,
      callPayoff_apply]

private lemma sum_maxConvexMass_tail' {n : ℕ} (α : Fin n → ℝ) (k : Fin n) :
    (∑ m : Fin (n + 1), if k.1 < m.1 then maxConvexMass α m else 0) = α k := by
  let g : ℕ → ℝ :=
    fun j ↦ if hj : j = 0 then 1 else if hj' : j ≤ n then α ⟨j - 1, by omega⟩ else 0
  have hm (m : Fin (n + 1)) : maxConvexMass α m = g m.1 - g (m.1 + 1) := by
    have := Nat.lt_succ_iff.mp m.isLt; rw [maxConvexMass_def]; dsimp only [g]
    by_cases hn : m.1 < n <;> by_cases h0 : m.1 = 0 <;> simp [h0, hn, this, Nat.succ_le_iff]
  simp_rw [hm, Fin.sum_univ_eq_sum_range (fun j ↦ if k.1 < j then g j - g (j + 1) else 0),
    ← Finset.sum_filter, show (Finset.range (n + 1)).filter (fun j ↦ k.1 < j) =
      Finset.Ico (k.1 + 1) (n + 1) from by ext; simp; omega]
  have ha := Finset.sum_range_add_sum_Ico (fun j ↦ g j - g (j + 1)) (by omega : k.1 + 1 ≤ n + 1)
  rw [Finset.sum_range_sub' g, Finset.sum_range_sub' g] at ha
  have : g (k.1 + 1) = α k := by simp [g, Nat.succ_le_of_lt k.isLt]
  have : g (n + 1) = 0 := by simp [g]
  linarith

/-! ### Raw `Prop:Partition` Definitions and Case-1 Source Discrepancies (`lines 1542-1556`) -/

/-- Literal raw `η`-condition from Proposition `Prop:Partition`
(`revisionV3_black.tex:1544-1547`): `η ∈ [κ + h_k, 1]` and
`volume ([κ, η] \ ⋃_{j > k} P_j) = h_k`. -/
def rawEtaCond {n : ℕ} (h v : Fin n → ℝ) (k : Fin n) (κ η : ℝ) : Prop :=
  η ∈ Set.Icc (κ + h k) 1 ∧ (volume (Set.Icc κ η \
    ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1)).toReal = h k

lemma rawEtaCond_def {n : ℕ} (h v : Fin n → ℝ) (k : Fin n) :
    rawEtaCond h v k = fun κ η ↦ η ∈ Set.Icc (κ + h k) 1 ∧ (volume (Set.Icc κ η \
      ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1)).toReal = h k := by
  ext κ η; rw [rawEtaCond]

@[simp] lemma rawEtaCond_iff {n : ℕ} {h v : Fin n → ℝ} {k : Fin n} {κ η : ℝ} :
    rawEtaCond h v k κ η ↔ η ∈ Set.Icc (κ + h k) 1 ∧ (volume (Set.Icc κ η \
      ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1)).toReal = h k := Iff.rfl

/-- Literal raw partition count `N_k(η) = |{j : k < j ∧ v_j ≤ η}|` from Proposition
`Prop:Partition` (`revisionV3_black.tex:1554`). -/
noncomputable def rawPartitionCount {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (η : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j ≤ η).card

lemma rawPartitionCount_def {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    rawPartitionCount v k = fun η ↦
      (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j ≤ η).card := by
  ext η; rw [rawPartitionCount]

@[simp] lemma rawPartitionCount_apply {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (η : ℝ) :
    rawPartitionCount v k η =
      (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j ≤ η).card := by
  rw [rawPartitionCount]

private lemma sum_fin_ge_split {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    (∑ m : Fin n, if k.1 ≤ m.1 then f m else 0) =
      f k + ∑ m : Fin n, if k.1 + 1 ≤ m.1 then f m else 0 := by
  rw [← show (∑ m : Fin n, if m.1 = k.1 then f m else 0) = f k by simp [← Fin.ext_iff],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> first | ring1 | (exfalso; omega)

private lemma iterGreedyRemainder_partialGainSum {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    iterGreedyRemainder h (fun j ↦ partialGainSum h j.1) k s = min s (partialGainSum h k) := by
  by_cases hk : k < n
  · rw [iterGreedyRemainder_lt _ _ hk, iterGreedyRemainder_partialGainSum hh (k + 1) hs,
      greedyMap_eq_min_add_posPart (hh.pos ⟨k, hk⟩).le]
    change min (min s (partialGainSum h (k + 1))) (partialGainSum h k) +
      max (min s (partialGainSum h (k + 1)) - (partialGainSum h k + h ⟨k, hk⟩)) 0 = _
    rw [← partialGainSum_succ_of_lt h hk, max_eq_right (sub_nonpos.mpr (min_le_right _ _)),
      add_zero, min_assoc, min_eq_right (monotone_partialGainSum (fun i ↦ (hh.pos i).le)
      (Nat.le_succ k))]
  · rw [iterGreedyRemainder_of_ge _ _ (Nat.le_of_not_lt hk),
      partialGainSum_eq_one_of_ge hh (Nat.le_of_not_lt hk), min_eq_left hs.2]
termination_by n - k

private lemma isUnitSupportLaw_iterGreedyRem' {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) (k : ℕ) :
    IsUnitSupportLaw (ν.map (iterGreedyRemainder h v k)) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hc := (continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v k).measurable
  exact isUnitSupportLaw_iff.mpr ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr
    inferInstance, (ae_map_iff hc.aemeasurable measurableSet_Icc).mpr (hν.ae_mem_Icc.mono
      fun _ hs ↦ ⟨(iterGreedyRemainder_mem_Icc hh hv k hs).1,
        (iterGreedyRemainder_mem_Icc hh hv k hs).2.trans (partialGainSum_le_one hh k)⟩)⟩

private lemma maxConvex_partialGainSum_solves_eq145 {n : ℕ} {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsOrderedIntensity α) (k : Fin n) :
    let v : Fin n → ℝ := fun j ↦ partialGainSum h j.1
    stopLossIntegral ((maxConvexMeasure h α).map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
      stopLossIntegral ((maxConvexMeasure h α).map (iterGreedyRemainder h v (k.1 + 1)))
        (v k + h k) = h k * α k := by
  intro v; let ν := maxConvexMeasure h α; have hν := isUnitSupportLaw_maxConvexMeasure hh hα
  have hRn := isUnitSupportLaw_iterGreedyRem' hh (fun j ↦
    ⟨partialGainSum_nonneg (fun i ↦ (hh.pos i).le) j.1, le_rfl⟩) hν (k.1 + 1)
  have hmap : ν.map (iterGreedyRemainder h v (k.1 + 1)) = ∑ m : Fin (n + 1),
      ENNReal.ofReal (maxConvexMass α m) •
        Measure.dirac (min (partialGainSum h m.1) (partialGainSum h (k.1 + 1))) := by
    rw [show ν = ∑ m : Fin (n + 1), ENNReal.ofReal (maxConvexMass α m) •
        Measure.dirac (partialGainSum h m.1) from maxConvexMeasure_def h α,
      map_finsetSum_dirac _ _ _ (continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v
        (k.1 + 1)).measurable]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (ENNReal.ofReal (maxConvexMass α m) •
      Measure.dirac ·) (iterGreedyRemainder_partialGainSum hh (k.1 + 1)
        (partialGainSum_mem_Icc hh m.1))
  have hstep : v k + h k = partialGainSum h (k.1 + 1) := (partialGainSum_succ_of_lt h k.isLt).symm
  have hzero : (∑ m : Fin (n + 1), maxConvexMass α m * max (min (partialGainSum h m.1)
      (partialGainSum h (k.1 + 1)) - partialGainSum h (k.1 + 1)) 0) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [max_eq_right (sub_nonpos.mpr (min_le_right _ _)), mul_zero]
  rw [stopLossIntegral_finsetSum_dirac _ _ _ (fun m _ ↦ maxConvexMass_nonneg hα m) hmap hRn
      (partialGainSum_mem_Icc hh k.1).2,
    stopLossIntegral_finsetSum_dirac _ _ _ (fun m _ ↦ maxConvexMass_nonneg hα m) hmap hRn
      (hstep ▸ (partialGainSum_mem_Icc hh (k.1 + 1)).2), hstep, hzero, sub_zero]
  have hm := monotone_partialGainSum (fun i ↦ (hh.pos i).le)
  rw [show ∑ m : Fin (n + 1), maxConvexMass α m * max (min (partialGainSum h m.1)
        (partialGainSum h (k.1 + 1)) - v k) 0 =
      (∑ m : Fin (n + 1), if k.1 < m.1 then maxConvexMass α m else 0) * h k by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs with hkm
      · rw [min_eq_right (hm hkm), ← hstep]; dsimp only [v]
        rw [add_sub_cancel_left, max_eq_left (hh.pos k).le, mul_comm]
      · rw [max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans (hm (by omega)))),
          mul_zero, zero_mul], sum_maxConvexMass_tail' α k, mul_comm]

private lemma witness_standing_assumptions :
    let h : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]; let α : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]
    let ν : Measure ℝ := maxConvexMeasure h α; let v : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
    IsGainVector h ∧ IsStrictOrderedIntensity α ∧ α ⟨2, by omega⟩ ≤ 1 / 2 ∧
      IsDecomposable h α ν ∧
      (∀ k : Fin 3, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧ Monotone v ∧
      (∀ k : Fin 3, stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) ∧
      partialGainSum h 1 = 1 / 4 ∧ partialGainSum h 2 = 1 / 2 ∧
      (⋃ (j : Fin 3) (_ : (1 : Fin 3).1 < j.1), partitionSet h v j.1) =
        Set.Ico (1 / 2 : ℝ) 1 := by
  intro h α ν v
  have hh : IsGainVector h := isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h],
    by simp [h, Fin.sum_univ_three]; norm_num⟩
  have hα : IsStrictOrderedIntensity α := isStrictOrderedIntensity_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [α],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [α]⟩
  have hH1 : partialGainSum h 1 = 1 / 4 := by simp [partialGainSum_def, h]
  have hH2 : partialGainSum h 2 = 1 / 2 := by
    simp [partialGainSum_def, h, Fin.sum_univ_three]; norm_num
  have hv_eq : v = fun j : Fin 3 ↦ partialGainSum h j.1 := by
    ext j; fin_cases j <;> simp [v, hH1, hH2]
  have hP2 : partitionSet h v 2 = Set.Ico (1 / 2 : ℝ) 1 := by
    have hp := partitionSet_last (fun i ↦ (hh.pos i).le) v ⟨2, by omega⟩ rfl
    norm_num [v, h] at hp; exact hp
  refine ⟨hh, hα, by norm_num [α], ((thm_main hh hα.isOrderedIntensity
      (isUnitSupportLaw_maxConvexMeasure hh hα.isOrderedIntensity)
      (integral_id_maxConvexMeasure hh hα.isOrderedIntensity)).out 4 1).mp
      (prop_mcd hh hα.isOrderedIntensity),
    fun k ↦ hv_eq ▸ ⟨partialGainSum_nonneg (fun i ↦ (hh.pos i).le) k.1, le_rfl⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [v],
    fun k ↦ hv_eq ▸ maxConvex_partialGainSum_solves_eq145 hh hα.isOrderedIntensity k, hH1, hH2,
    by ext; simp only [Set.mem_iUnion, exists_prop]; exact ⟨fun ⟨j, hj, hx⟩ ↦ by
        fin_cases j <;> simp at hj; exact hP2 ▸ hx, fun hx ↦ ⟨2, by decide, hP2.symm ▸ hx⟩⟩⟩

private lemma vol_Icc_14_sdiff_Ico_12 {η : ℝ} (hη : 1 / 2 ≤ η) (hη1 : η < 1) :
    (volume (Set.Icc (1 / 4 : ℝ) η \ Set.Ico (1 / 2 : ℝ) 1)).toReal = 1 / 4 := by
  rw [show Set.Icc (1 / 4 : ℝ) η \ Set.Ico (1 / 2 : ℝ) 1 = Set.Ico (1 / 4 : ℝ) (1 / 2) from by
    ext; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, lt_of_not_ge fun h4 ↦ h3 ⟨h4, h2.trans_lt hη1⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hη⟩, fun ⟨h3, _⟩ ↦ h2.not_ge h3⟩⟩,
    Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Case-1 disproof 1 for Proposition `Prop:Partition` (`revisionV3_black.tex:1542`):
the stated upper domain endpoint `min (v_{k+1}) H_{[k+1]}` (in 1-based indexing `H_{[i-1]}`)
is too large; at `κ = min (v 2) (partialGainSum h 2) = 1/2` for `k = 1`, no `η ∈ [κ + h 1, 1]`
satisfies `rawEtaCond`. -/
theorem disproof_prop_partition_upper_domain :
    ∃ (n : ℕ) (_ : 2 ≤ n) (h α : Fin n → ℝ) (ν : Measure ℝ) (v : Fin n → ℝ),
      IsGainVector h ∧ IsStrictOrderedIntensity α ∧ α ⟨n - 1, by omega⟩ ≤ 1 / 2 ∧
      IsDecomposable h α ν ∧
      (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧ Monotone v ∧
      (∀ k : Fin n, stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) ∧
      ∃ (k : Fin n) (hk : k.1 + 1 < n),
        let κ := min (v ⟨k.1 + 1, hk⟩) (partialGainSum h (k.1 + 1))
        0 ≤ κ ∧ ∀ η ∈ Set.Icc (κ + h k) 1, ¬ rawEtaCond h v k κ η := by
  obtain ⟨hh, hα, hhalf, hdec, hv_mem, hv_mono, heq145, _, hH2, hU⟩ :=
    witness_standing_assumptions
  have hκ : min ((![0, 1 / 4, 1 / 2] : Fin 3 → ℝ) ⟨(1 : Fin 3).1 + 1, by omega⟩)
      (partialGainSum ![1 / 4, 1 / 4, 1 / 2] ((1 : Fin 3).1 + 1)) = 1 / 2 := by
    simp only [Fin.val_one, Nat.reduceAdd]; rw [hH2]; norm_num
  refine ⟨3, by omega, _, _, _, _, hh, hα, hhalf, hdec, hv_mem, hv_mono, heq145,
    1, by omega, by rw [hκ]; norm_num, fun η _ hraw ↦ ?_⟩
  rw [rawEtaCond_iff, hκ, hU] at hraw; have hvol := hraw.2
  rw [measure_mono_null (show Set.Icc (1 / 2 : ℝ) η \ Set.Ico (1 / 2 : ℝ) 1 ⊆ {(1 : ℝ)} from
    fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ le_antisymm (h2.trans hraw.1.2) (by_contra fun h ↦
      h3 ⟨h1, lt_of_not_ge h⟩)) Real.volume_singleton, ENNReal.toReal_zero] at hvol
  norm_num at hvol

/-- Case-1 disproof 2 for Proposition `Prop:Partition` (`revisionV3_black.tex:1544-1546`):
`η` is not uniquely determined by `volume ([κ, η] \ ⋃_{j > k} P_j) = h_k` on `[κ + h_k, 1]`,
even at `κ = v_k` inside the repaired domain `[0, min (v_{k+1}) H_{[k]}]`. -/
theorem disproof_prop_partition_eta_nonunique :
    ∃ (n : ℕ) (_ : 2 ≤ n) (h α : Fin n → ℝ) (ν : Measure ℝ) (v : Fin n → ℝ),
      IsGainVector h ∧ IsStrictOrderedIntensity α ∧ α ⟨n - 1, by omega⟩ ≤ 1 / 2 ∧
      IsDecomposable h α ν ∧
      (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧ Monotone v ∧
      (∀ k : Fin n, stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) ∧
      ∃ (k : Fin n) (hk : k.1 + 1 < n) (κ : ℝ),
        κ = v k ∧ κ ∈ Set.Icc (0 : ℝ) (min (v ⟨k.1 + 1, hk⟩) (partialGainSum h k.1)) ∧
        ∃ η₁ η₂ : ℝ, η₁ ≠ η₂ ∧ rawEtaCond h v k κ η₁ ∧ rawEtaCond h v k κ η₂ := by
  obtain ⟨hh, hα, hhalf, hdec, hv_mem, hv_mono, heq145, hH1, _, hU⟩ :=
    witness_standing_assumptions
  refine ⟨3, by omega, _, _, _, _, hh, hα, hhalf, hdec, hv_mem, hv_mono, heq145, 1, by omega,
    1 / 4, rfl, by simp only [Fin.val_one, Nat.reduceAdd]; rw [hH1]; norm_num, 1 / 2, 3 / 4,
    by norm_num, ?_, ?_⟩ <;>
  · rw [rawEtaCond_iff, hU]; exact ⟨⟨by norm_num, by norm_num⟩,
      by rw [vol_Icc_14_sdiff_Ico_12 (by norm_num) (by norm_num)]; norm_num⟩

/-- Case-1 disproof 3 for Proposition `Prop:Partition` (`revisionV3_black.tex:1554`):
using the non-strict `rawPartitionCount` (`v_j ≤ η`) in `eq:65` fails even at `κ = v_k`
with the minimal `η` solving `rawEtaCond`. -/
theorem disproof_prop_partition_count_le :
    ∃ (n : ℕ) (_ : 2 ≤ n) (h α : Fin n → ℝ) (ν : Measure ℝ) (v : Fin n → ℝ),
      IsGainVector h ∧ IsStrictOrderedIntensity α ∧ α ⟨n - 1, by omega⟩ ≤ 1 / 2 ∧
      IsDecomposable h α ν ∧
      (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧ Monotone v ∧
      (∀ k : Fin n, stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) ∧
      ∃ (k : Fin n) (hk : k.1 + 1 < n) (κ η : ℝ),
        κ = v k ∧ κ ∈ Set.Icc (0 : ℝ) (min (v ⟨k.1 + 1, hk⟩) (partialGainSum h k.1)) ∧
        rawEtaCond h v k κ η ∧ (∀ η', rawEtaCond h v k κ η' → η ≤ η') ∧
        (∑ m ∈ Finset.univ.filter
            (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + rawPartitionCount v k η), h m * α m ≠
          stopLossIntegral ν κ - stopLossIntegral ν η) := by
  let h : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]; let α : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]
  let ν : Measure ℝ := maxConvexMeasure h α; let v : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
  obtain ⟨hh, hα, hhalf, hdec, hv_mem, hv_mono, heq145, hH1, hH2, hU⟩ :=
    witness_standing_assumptions
  refine ⟨3, by omega, h, α, ν, v, hh, hα, hhalf, hdec, hv_mem, hv_mono, heq145, 1, by omega,
    1 / 4, 1 / 2, rfl, by simp only [Fin.val_one, Nat.reduceAdd]; rw [hH1]; norm_num [v],
    by rw [rawEtaCond_iff, hU]; exact ⟨⟨by norm_num [h], by norm_num⟩,
      by rw [vol_Icc_14_sdiff_Ico_12 le_rfl (by norm_num)]; norm_num [h]⟩,
    fun η' hraw' ↦ by linarith [(rawEtaCond_iff.mp hraw').1.1, show h 1 = 1 / 4 by simp [h]], ?_⟩
  rw [rawPartitionCount_apply, show (Finset.univ.filter fun j : Fin 3 ↦
      (1 : Fin 3).1 < j.1 ∧ v j ≤ 1 / 2) = {2} from by ext j; fin_cases j <;> simp [v],
    Finset.card_singleton, show (Finset.univ.filter fun m : Fin 3 ↦
      (1 : Fin 3).1 ≤ m.1 ∧ m.1 ≤ (1 : Fin 3).1 + 1) = {1, 2} from by
    ext m; fin_cases m <;> decide, Finset.sum_pair (by decide),
    show stopLossIntegral ν (1 / 4) = maxConvexSLT h α (partialGainSum h 1) from by
      rw [maxConvexSLT_eq_stopLossIntegral hh hα.isOrderedIntensity
        (partialGainSum_le_one hh 1), hH1],
    show stopLossIntegral ν (1 / 2) = maxConvexSLT h α (partialGainSum h 2) from by
      rw [maxConvexSLT_eq_stopLossIntegral hh hα.isOrderedIntensity
        (partialGainSum_le_one hh 2), hH2],
    maxConvexSLT_partialGainSum hh hα.isOrderedIntensity 1,
    maxConvexSLT_partialGainSum hh hα.isOrderedIntensity 2]
  simp [Fin.sum_univ_three]; norm_num [h, α]

/-! ### Repaired `Prop:Partition` Properties and Equivalence (`lines 1537-1557, 2090-2149`) -/

/-- For `κ ≤ H_{[k]}`, the minimal endpoint `partitionEta h v k κ` stays at most `1`. -/
theorem partitionEta_le_one {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (v : Fin n → ℝ)
    (k : Fin n) {κ : ℝ} (hκ : κ ≤ partialGainSum h k.1) : partitionEta h v k κ ≤ 1 := by
  have hh0 : ∀ i, 0 ≤ h i := fun i ↦ (hh.pos i).le
  have hκ1 : κ ≤ 1 := hκ.trans (partialGainSum_le_one hh k.1)
  refine (partitionEta_spec hh0 v k κ).2.2 1 hκ1 ?_
  let U := ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1
  let F := Finset.univ.filter fun j : Fin n ↦ k.1 < j.1
  have hF := toReal_vol_biUnion_partitionSet hh0 v F
  have hvolU : (volume U).toReal ≤ ∑ j ∈ F, h j := hF.2 ▸ ENNReal.toReal_mono hF.1
    (measure_mono fun _ hx ↦ let ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hxj⟩)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨vol_sub_Ico_ne_top Set.sdiff_subset, vol_iUnion_gt_ne_top h v k⟩) ((measure_mono
      (show Set.Ico κ 1 ⊆ (Set.Ico κ 1 \ U) ∪ U from fun _ hx ↦
        by_cases (fun h : _ ∈ U ↦ Or.inr h) fun h ↦ Or.inl ⟨hx, h⟩)).trans
      (measure_union_le _ _))
  rw [ENNReal.toReal_add (vol_sub_Ico_ne_top Set.sdiff_subset) (vol_iUnion_gt_ne_top h v k),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hκ1)] at hr
  have htail : ∑ j ∈ F, h j = 1 - partialGainSum h (k.1 + 1) := by
    rw [one_sub_partialGainSum_eq hh (k.1 + 1), ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp [F]) fun _ _ ↦ rfl
  linarith [partialGainSum_succ_of_lt h k.isLt]

/-- For `v k ∈ [0, H_{[k]}]`, `partitionSet h v k.1` is contained in `[v k, 1)`. -/
theorem partitionSet_subset_Ico {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (k : Fin n) :
    partitionSet h v k.1 ⊆ Set.Ico (v k) 1 :=
  (partitionSet_lt h v k.isLt).symm ▸
    Set.sdiff_subset.trans (Set.Ico_subset_Ico_right (partitionEta_le_one hh v k (hv k).2))

private lemma partitionSet_subset_Ico_zero_one {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (k : ℕ) :
    partitionSet h v k ⊆ Set.Ico (0 : ℝ) 1 := by
  by_cases hk : k < n
  · exact (partitionSet_subset_Ico hh hv ⟨k, hk⟩).trans (Set.Ico_subset_Ico_left (hv ⟨k, hk⟩).1)
  · rw [partitionSet_of_ge h v (Nat.le_of_not_lt hk)]; exact Set.empty_subset _

/-- Nestedness of partition endpoints (`eq:189`, `revisionV3_black.tex:2108`):
if `k < j` and `v j < partitionEta h v k κ`, then
`partitionEta h v j (v j) ≤ partitionEta h v k κ`. -/
theorem partitionEta_nested {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (v : Fin n → ℝ)
    {k j : Fin n} (hkj : k < j) {κ : ℝ} (hvj : v j < partitionEta h v k κ) :
    partitionEta h v j (v j) ≤ partitionEta h v k κ := by
  by_contra hlt; have hlt' := lt_of_not_ge hlt
  let η := partitionEta h v k κ; let Uk := ⋃ (m : Fin n) (_ : k.1 < m.1), partitionSet h v m.1
  have hIco : Set.Ico (v j) η ⊆ Uk := fun x hx ↦ by
    by_cases hxU : x ∈ ⋃ (m : Fin n) (_ : j.1 < m.1), partitionSet h v m.1
    · rcases Set.mem_iUnion₂.mp hxU with ⟨m, hm, hxm⟩
      exact Set.mem_iUnion₂.mpr ⟨m, hkj.trans hm, hxm⟩
    · refine Set.mem_iUnion₂.mpr ⟨j, hkj, ?_⟩
      rw [partitionSet_lt h v j.isLt]; exact ⟨⟨hx.1, hx.2.trans hlt'⟩, hxU⟩
  have hsp := partitionEta_spec (fun i ↦ (hh.pos i).le) v k κ
  have haη : max κ (v j) < η :=
    max_lt (lt_of_lt_of_le (lt_add_of_pos_right κ (hh.pos k)) hsp.1) hvj
  have hsd : Set.Ico κ (max κ (v j)) \ Uk = Set.Ico κ η \ Uk :=
    Subset.antisymm (Set.sdiff_subset_sdiff_left (Set.Ico_subset_Ico_right haη.le))
      fun _ ⟨⟨h1, h2⟩, hU⟩ ↦
        ⟨⟨h1, lt_of_not_ge fun h ↦ hU (hIco ⟨(le_max_right _ _).trans h, h2⟩)⟩, hU⟩
  exact haη.not_ge (hsp.2.2 (max κ (v j)) (le_max_left _ _) (by rw [hsd, hsp.2.1]))

/-- Explicit endpoint length formula (`revisionV3_black.tex:2128`): whenever `κ ≤ v j` for all
`j > k`, `partitionEta h v k κ = κ + h k + ∑_{j > k, v j < η} h j`. -/
theorem partitionEta_eq_add_sum {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (v : Fin n → ℝ)
    (k : Fin n) {κ : ℝ} (hκ : ∀ j : Fin n, k < j → κ ≤ v j) :
    partitionEta h v k κ = κ + h k +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k.1 < j.1 ∧ v j < partitionEta h v k κ),
        h j := by
  let η := partitionEta h v k κ
  let J := Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j < η
  let Uk := ⋃ (j : Fin n) (_ : k.1 < j.1), partitionSet h v j.1
  have hB_sub : (⋃ j ∈ J, partitionSet h v j.1) ⊆ Set.Ico κ η := Set.iUnion₂_subset fun j hj ↦ by
    rcases Finset.mem_filter.mp hj with ⟨_, hkj, hjη⟩; rw [partitionSet_lt h v j.isLt]
    exact Set.sdiff_subset.trans
      (Set.Ico_subset_Ico (hκ j hkj) (partitionEta_nested hh v hkj hjη))
  have hsdiff : Set.Ico κ η \ (⋃ j ∈ J, partitionSet h v j.1) = Set.Ico κ η \ Uk := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Ico, Uk, Set.mem_iUnion, exists_prop, J,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun ⟨j, hk, hx'⟩ ↦ hn ⟨j, ⟨hk, by
        rw [partitionSet_lt h v j.isLt] at hx'; exact hx'.1.1.trans_lt hx.2⟩, hx'⟩⟩,
      fun ⟨hx, hn⟩ ↦ ⟨hx, fun ⟨j, ⟨hk, _⟩, hx'⟩ ↦ hn ⟨j, hk, hx'⟩⟩⟩
  have hadd := measure_inter_add_sdiff (μ := volume) (Set.Ico κ η)
    (Finset.measurableSet_biUnion J fun j _ ↦ measurableSet_partitionSet h v j.1)
  rw [Set.inter_eq_self_of_subset_right hB_sub, hsdiff] at hadd
  have hB := toReal_vol_biUnion_partitionSet (fun i ↦ (hh.pos i).le) v J
  have hsp := partitionEta_spec (fun i ↦ (hh.pos i).le) v k κ
  have hr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hB.1 (vol_sub_Ico_ne_top Set.sdiff_subset), hB.2, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith [hsp.1, hh.pos k]), hsp.2.1] at hr; linarith

private lemma card_filter_Ioc_fin {n : ℕ} (k m : ℕ) (hm : m < n) (hkm : k ≤ m) :
    (Finset.univ.filter fun j : Fin n ↦ k < j.1 ∧ j.1 ≤ m).card = m - k := by
  rw [show Finset.univ.filter (fun j : Fin n ↦ k < j.1 ∧ j.1 ≤ m) =
      Finset.image (fun t : Fin (m - k) ↦ ⟨k + 1 + t.1, by have := t.isLt; omega⟩)
        Finset.univ from by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.1 - (k + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨t, ht⟩ ↦ ⟨by rw [← ht]; dsimp; omega, by have := t.isLt; rw [← ht]; dsimp; omega⟩⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by simp at h; omega)), Finset.card_fin]

private lemma partitionCount_mem_iff {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v) (k : Fin n)
    (η : ℝ) {m : Fin n} (hkm : k.1 < m.1) : v m < η ↔ m.1 ≤ k.1 + partitionCount v k η := by
  rw [partitionCount_apply]; refine ⟨fun hvm ↦ ?_, fun hm_le ↦ by_contra fun hge ↦ ?_⟩
  · have hc := Finset.card_le_card (show (Finset.univ.filter fun j : Fin n ↦
        k.1 < j.1 ∧ j.1 ≤ m.1) ⊆ Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j < η from
      fun _ hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                    exact ⟨hj.1, (hv hj.2).trans_lt hvm⟩)
    rw [card_filter_Ioc_fin k.1 m.1 m.isLt hkm.le] at hc; omega
  · have hc := Finset.card_le_card (show (Finset.univ.filter fun j : Fin n ↦
        k.1 < j.1 ∧ v j < η) ⊆ Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ j.1 ≤ m.1 - 1 from
      fun j hj ↦ by rcases Finset.mem_filter.mp hj with ⟨_, hkj, hvj⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, by_contra fun hn ↦
                      ((le_of_not_gt hge).trans (hv (show m ≤ j by
                        change m.1 ≤ j.1; omega))).not_gt hvj⟩)
    rw [card_filter_Ioc_fin k.1 (m.1 - 1) (by omega) (by omega)] at hc; omega

private lemma stopLossIntegral_iterGreedy_le {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {m : ℕ} (hm : m ≤ n)
    (heq_ge : ∀ j : Fin n, m ≤ j.1 →
      stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j + h j) = h j * α j)
    {t : ℝ} (ht : ∀ j : Fin n, m ≤ j.1 → t ≤ v j) :
    stopLossIntegral ν t = stopLossIntegral (ν.map (iterGreedyRemainder h v m)) t +
      ∑ j : Fin n, if m ≤ j.1 then h j * α j else 0 := by
  by_cases hmn : m < n
  · have ih := stopLossIntegral_iterGreedy_le (α := α) hh hv_mem hν hmn
      (fun j hj ↦ heq_ge j (Nat.le_of_succ_le hj)) (fun j hj ↦ ht j (Nat.le_of_succ_le hj))
    have hs := ((iterGreedyRemainder_step_slt hh hv_mem hν ⟨m, hmn⟩).2.2
      (heq_ge ⟨m, hmn⟩ le_rfl)).1 t
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (ht ⟨m, hmn⟩ le_rfl) hn] at hs
    linarith [sum_fin_ge_split (fun j ↦ h j * α j) ⟨m, hmn⟩]
  · rw [show iterGreedyRemainder h v m = id from
        funext (iterGreedyRemainder_of_ge h v (by omega)), Measure.map_id,
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun _ ↦ absurd j.isLt (by omega),
      add_zero]
termination_by n - m

private lemma stopLossIntegral_iterGreedy_shift {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (heq_btw : ∀ j : Fin n, a ≤ j.1 → j.1 < b →
      stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j + h j) = h j * α j)
    (s : ℕ → ℝ) (hs_step : ∀ j (hj : j < n), a ≤ j → j < b → s (j + 1) = s j + h ⟨j, hj⟩)
    (hs_gt : ∀ j (hj : j < n), a ≤ j → j < b → v ⟨j, hj⟩ < s j) :
    stopLossIntegral (ν.map (iterGreedyRemainder h v a)) (s a) =
      stopLossIntegral (ν.map (iterGreedyRemainder h v b)) (s b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have han : a < n := hlt.trans_le hbn
    have h1 := ((iterGreedyRemainder_step_slt hh hv_mem hν ⟨a, han⟩).2.2
      (heq_btw ⟨a, han⟩ le_rfl hlt)).1 (s a)
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (hs_gt a han le_rfl hlt).not_ge,
      ← hs_step a han le_rfl hlt] at h1
    exact h1.trans (stopLossIntegral_iterGreedy_shift (α := α) hh hv_mem hν hlt hbn
      (fun j hj1 hj2 ↦ heq_btw j (Nat.le_of_succ_le hj1) hj2) s
      (fun j hj ha1 ha2 ↦ hs_step j hj (Nat.le_of_succ_le ha1) ha2)
      (fun j hj ha1 ha2 ↦ hs_gt j hj (Nat.le_of_succ_le ha1) ha2))
termination_by b - a

/-- Repaired Proposition `Prop:Partition` (`revisionV3_black.tex:1537-1556, 2090-2149`):
for `k + 1 < n`, monotone `v` with `v_j ∈ [0, H_{[j]}]` solving `eq:145` for all `j > k`,
and `κ ∈ [0, min v_{k+1} H_{[k]}]`, the interval-partition equation `eq:65` (with
`partitionEta` and strict `partitionCount`) is equivalent to `eq:145` at index `k`. -/
theorem prop_partition_repaired {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    (k : Fin n) (hk : k.1 + 1 < n)
    (heq_gt : ∀ j : Fin n, k.1 < j.1 →
      stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j + h j) = h j * α j)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) (min (v ⟨k.1 + 1, hk⟩) (partialGainSum h k.1))) :
    (stopLossIntegral ν κ - stopLossIntegral ν (partitionEta h v k κ) =
      ∑ m ∈ Finset.univ.filter
        (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k κ)),
        h m * α m) ↔
    (stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) κ -
      stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (κ + h k) = h k * α k) := by
  let η := partitionEta h v k κ; let M : ℕ := k.1 + partitionCount v k η
  have hκ_ge : ∀ j : Fin n, k < j → κ ≤ v j := fun j hkj ↦
    hκ.2.trans ((min_le_left _ _).trans (hv_mono (show ⟨k.1 + 1, hk⟩ ≤ j from hkj)))
  have hη_eq := partitionEta_eq_add_sum hh v k hκ_ge
  have hM_lt : M < n := by
    have hc := Finset.card_le_card (show (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ v j < η)
        ⊆ Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 ∧ j.1 ≤ n - 1 from fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1,
        Nat.le_pred_of_lt j.isLt⟩)
    rw [card_filter_Ioc_fin k.1 (n - 1) (Nat.sub_lt hh.pos_dim Nat.one_pos) (by omega)] at hc
    change k.1 + (Finset.univ.filter _).card < n; omega
  rw [show Finset.univ.filter (fun j : Fin n ↦ k.1 < j.1 ∧ v j < η) =
      Finset.univ.filter (fun j : Fin n ↦ k.1 < j.1 ∧ j.1 ≤ M) from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hkj ↦ partitionCount_mem_iff hv_mono k η hkj,
    Finset.sum_filter] at hη_eq
  let s : ℕ → ℝ := fun j ↦ κ + h k + ∑ m : Fin n, if k.1 < m.1 ∧ m.1 < j then h m else 0
  have hs_start : s (k.1 + 1) = κ + h k := by
    dsimp only [s]
    rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm (by omega), add_zero]
  have hs_end : s (M + 1) = η := by dsimp only [η, s]; rw [hη_eq]; congr 2; ext; simp
  have hs_step : ∀ j (hj : j < n), k.1 + 1 ≤ j → j < M + 1 → s (j + 1) = s j + h ⟨j, hj⟩ := by
    intro j hj _ _; dsimp only [s]
    rw [← show (∑ m : Fin n, if m.1 = j then h m else 0) = h ⟨j, hj⟩ by
        simpa [Fin.ext_iff] using Finset.sum_ite_eq' Finset.univ ⟨j, hj⟩ h,
      add_assoc (κ + h k), ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> first | ring1 | (exfalso; omega))
  have hs_gt : ∀ j (hj : j < n), k.1 + 1 ≤ j → j < M + 1 → v ⟨j, hj⟩ < s j := by
    intro j hj hkj hjM; let j' : Fin n := ⟨j, hj⟩
    have hvj_lt : v j' < η :=
      (partitionCount_mem_iff hv_mono k η (show k.1 < j'.1 from hkj)).mpr (Nat.lt_succ_iff.mp hjM)
    let Uk := ⋃ (m : Fin n) (_ : k.1 < m.1), partitionSet h v m.1
    have hvol_lt : (volume (Set.Ico κ (v j') \ Uk)).toReal < h k := by_contra fun hle ↦
      hvj_lt.not_ge ((partitionEta_spec (fun i ↦ (hh.pos i).le) v k κ).2.2 (v j')
        (hκ_ge j' hkj) (le_of_not_gt hle))
    have hsplit := vol_Ico_sdiff_split Uk (hκ_ge j' hkj) hvj_lt.le
    rw [(partitionEta_spec (fun i ↦ (hh.pos i).le) v k κ).2.1] at hsplit
    let T := Finset.univ.filter fun m : Fin n ↦ j ≤ m.1 ∧ m.1 ≤ M
    have hC_sub : (⋃ m ∈ T, partitionSet h v m.1) ⊆ Set.Ico (v j') η :=
      Set.iUnion₂_subset fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨_, hjm, hmM⟩
        have hkm : k < m := Fin.lt_def.mpr (lt_of_lt_of_le hkj hjm)
        rw [partitionSet_lt h v m.isLt]
        exact Set.sdiff_subset.trans (Set.Ico_subset_Ico (hv_mono (show j' ≤ m from hjm))
          (partitionEta_nested hh v hkm ((partitionCount_mem_iff hv_mono k η hkm).mpr hmM)))
    have hC_Uk : (⋃ m ∈ T, partitionSet h v m.1) ⊆ Uk := Set.iUnion₂_subset fun m hm _ hx ↦
      Set.mem_iUnion₂.mpr ⟨m, lt_of_lt_of_le hkj (Finset.mem_filter.mp hm).2.1, hx⟩
    have hadd_C := measure_inter_add_sdiff (μ := volume) (Set.Ico (v j') η)
      (Finset.measurableSet_biUnion T fun m _ ↦ measurableSet_partitionSet h v m.1)
    rw [Set.inter_eq_self_of_subset_right hC_sub] at hadd_C
    have hC := toReal_vol_biUnion_partitionSet (fun i ↦ (hh.pos i).le) v T
    have hreal_C := ENNReal.toReal_mono (vol_Ico_ne_top (v j') η)
      ((add_le_add le_rfl (measure_mono (Set.sdiff_subset_sdiff_right hC_Uk))).trans_eq hadd_C)
    rw [ENNReal.toReal_add hC.1 (vol_sub_Ico_ne_top Set.sdiff_subset), hC.2, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hvj_lt.le)] at hreal_C
    have hη_split : η = s j + ∑ m ∈ T, h m := by
      dsimp only [η]; rw [hη_eq]; dsimp only [s, T]
      rw [add_assoc (κ + h k), Finset.sum_filter, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> first | ring1 | (exfalso; omega))
    linarith
  have hpi_κ := stopLossIntegral_iterGreedy_le hh hv_mem hν (m := k.1 + 1) hk.le heq_gt hκ_ge
  have hpi_η := stopLossIntegral_iterGreedy_le hh hv_mem hν (m := M + 1) hM_lt
    (fun j hj ↦ heq_gt j (by omega)) fun j hj ↦ by_contra fun hlt ↦
      absurd ((partitionCount_mem_iff hv_mono k η (show k.1 < j.1 from by omega)).mp
        (lt_of_not_ge hlt)) (by omega)
  have hshift := stopLossIntegral_iterGreedy_shift hh hv_mem hν (a := k.1 + 1) (b := M + 1)
    (by omega) hM_lt (fun j hj1 _ ↦ heq_gt j hj1) s hs_step hs_gt
  rw [hs_start, hs_end] at hshift
  have hsum_eq : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ M), h m * α m =
      h k * α k + ((∑ j : Fin n, if k.1 + 1 ≤ j.1 then h j * α j else 0) -
        ∑ j : Fin n, if M + 1 ≤ j.1 then h j * α j else 0) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib,
      ← show (∑ m : Fin n, if m.1 = k.1 then h m * α m else 0) = h k * α k by
        simp [← Fin.ext_iff],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> first | ring1 | (exfalso; omega)
  change (stopLossIntegral ν κ - stopLossIntegral ν η =
    ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ M), h m * α m) ↔ _
  constructor <;> intro h_eq <;> linarith

/-- At the last coordinate `k + 1 = n`, `partitionEta h v k κ = κ + h k`, `partitionCount = 0`,
and `eq:65` coincides identically with `eq:145` (`revisionV3_black.tex:1539`). -/
theorem prop_partition_repaired_last {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (ν : Measure ℝ) (k : Fin n) (hk : k.1 + 1 = n) (κ : ℝ) :
    partitionEta h v k κ = κ + h k ∧ partitionCount v k (partitionEta h v k κ) = 0 ∧
      ((stopLossIntegral ν κ - stopLossIntegral ν (partitionEta h v k κ) =
        ∑ m ∈ Finset.univ.filter
          (fun m : Fin n ↦ k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k κ)),
          h m * α m) ↔
      (stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) κ -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (κ + h k) = h k * α k)) := by
  have hη : partitionEta h v k κ = κ + h k := partitionEta_last (fun i ↦ (hh.pos i).le) v k hk κ
  have hcnt : partitionCount v k (partitionEta h v k κ) = 0 := by
    rw [partitionCount_apply, Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ by omega
  refine ⟨hη, hcnt, ?_⟩
  rw [show Finset.univ.filter (fun m : Fin n ↦
        k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k κ)) = {k} from by
      rw [hcnt, add_zero]; ext m; simp [Fin.ext_iff]; omega, Finset.sum_singleton, hη,
    show iterGreedyRemainder h v (k.1 + 1) = id from
      funext (iterGreedyRemainder_of_ge h v hk.ge), Measure.map_id]

/-! ### `Algorithm:partition` (`eq:68`, lines 1564-1573) -/

/-- Partition-based greedy signaling map `x_k^c(s)` (`Algorithm:partition`, `eq:68`,
`revisionV3_black.tex:1566-1570`). -/
noncomputable def partitionSignal {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : k < n then
    if s ≤ v ⟨k, hk⟩ then 0
    else (volume {p ∈ partitionSet h v k | p ≤ s}).toReal / h ⟨k, hk⟩
  else 0

lemma partitionSignal_def {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) :
    partitionSignal h v k = fun s ↦ if hk : k < n then if s ≤ v ⟨k, hk⟩ then 0
      else (volume {p ∈ partitionSet h v k | p ≤ s}).toReal / h ⟨k, hk⟩ else 0 := by
  ext s; rw [partitionSignal]

@[simp] lemma partitionSignal_apply {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) (s : ℝ) :
    partitionSignal h v k s = if hk : k < n then if s ≤ v ⟨k, hk⟩ then 0
      else (volume {p ∈ partitionSet h v k | p ≤ s}).toReal / h ⟨k, hk⟩ else 0 := by
  rw [partitionSignal]

lemma partitionSignal_lt {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : k < n) (s : ℝ) :
    partitionSignal h v k s = if s ≤ v ⟨k, hk⟩ then 0
      else (volume {p ∈ partitionSet h v k | p ≤ s}).toReal / h ⟨k, hk⟩ := by simp [hk]

lemma partitionSignal_of_ge {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) (s : ℝ) :
    partitionSignal h v k s = 0 := by simp [hk.not_gt]

private lemma vol_Ico_sdiff_step {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : k < n) (s : ℝ) :
    (volume (Set.Ico 0 s \ ⋃ (j : Fin n) (_ : k + 1 ≤ j.1), partitionSet h v j.1)).toReal -
      (volume (Set.Ico 0 s \ ⋃ (j : Fin n) (_ : k ≤ j.1), partitionSet h v j.1)).toReal =
      (volume (partitionSet h v k ∩ Set.Ico 0 s)).toReal := by
  let U := ⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1
  have hU1 : (⋃ (j : Fin n) (_ : k + 1 ≤ j.1), partitionSet h v j.1) = U := by ext; simp [U]
  have hUk : (⋃ (j : Fin n) (_ : k ≤ j.1), partitionSet h v j.1) = partitionSet h v k ∪ U := by
    ext x; simp only [U, Set.mem_iUnion, exists_prop, Set.mem_union]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ (eq_or_lt_of_le hj).elim (· ▸ Or.inl hx) (Or.inr ⟨j, ·, hx⟩),
      fun hx ↦ hx.elim (⟨⟨k, hk⟩, le_rfl, ·⟩) fun ⟨j, l, h2⟩ ↦ ⟨j, l.le, h2⟩⟩
  have hdisj : Disjoint (partitionSet h v k) U := (partitionSet_lt h v hk).symm ▸
    Set.disjoint_sdiff_left
  have hadd := congrArg ENNReal.toReal (measure_inter_add_sdiff (μ := volume) (Set.Ico 0 s \ U)
    (measurableSet_partitionSet h v k))
  rw [show (Set.Ico 0 s \ U) ∩ partitionSet h v k = partitionSet h v k ∩ Set.Ico 0 s from by
        ext; exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨b, a⟩,
          fun ⟨b, a⟩ ↦ ⟨⟨a, Set.disjoint_left.mp hdisj b⟩, b⟩⟩,
      show (Set.Ico 0 s \ U) \ partitionSet h v k = Set.Ico 0 s \ (partitionSet h v k ∪ U) from by
        ext; simp; tauto,
      ENNReal.toReal_add (vol_sub_Ico_ne_top Set.inter_subset_right)
        (vol_sub_Ico_ne_top Set.sdiff_subset)] at hadd
  rw [hU1, hUk]; linarith

private lemma partition_step_measure_eq {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    {k : ℕ} (hk : k < n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (volume (partitionSet h v k ∩ Set.Ico 0 s)).toReal =
      (volume (Set.Ico 0 s \ ⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1)).toReal -
        greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩)
          (volume (Set.Ico 0 s \ ⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1)).toReal := by
  let j₀ : Fin n := ⟨k, hk⟩; let U := ⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1
  let ηk := partitionEta h v j₀ (v j₀); let Pk := partitionSet h v k
  let u := (volume (Set.Ico 0 s \ U)).toReal
  have hPk_eq : Pk = Set.Ico (v j₀) ηk \ U := partitionSet_lt h v hk
  have hPk_real : (volume Pk).toReal = h j₀ := volume_partitionSet (fun i ↦ (hh.pos i).le) v j₀
  have hU_disj : Disjoint U (Set.Ico 0 (v j₀)) := Set.disjoint_left.mpr fun _ hxU hxI ↦ by
    rcases Set.mem_iUnion₂.mp hxU with ⟨j, hkj, hxj⟩
    exact hxI.2.not_ge ((hv_mono hkj.le).trans (partitionSet_subset_Ico hh hv_mem j hxj).1)
  have hv_le_η : v j₀ ≤ ηk := le_trans (le_add_of_nonneg_right (hh.pos j₀).le)
    (partitionEta_spec (fun i ↦ (hh.pos i).le) v j₀ (v j₀)).1
  change (volume (Pk ∩ Set.Ico 0 s)).toReal = u - greedyMap (v j₀) (h j₀) u
  rcases le_or_gt s (v j₀) with hs_le | hs_gt
  · have hu : u = s := by dsimp only [u]; rw [sdiff_eq_left.mpr (hU_disj.symm.mono_left
      (Set.Ico_subset_Ico_right hs_le)), Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hs.1]
    rw [show Pk ∩ Set.Ico 0 s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hxP, hxI⟩ ↦
        (hxI.2.trans_le hs_le).not_ge (hPk_eq ▸ hxP).1.1, measure_empty, ENNReal.toReal_zero,
      greedyMap_apply, ite_eq_left_iff.mpr fun hn ↦ absurd (hu ▸ hs_le) hn, sub_self]
  · rcases le_or_gt s ηk with hs_le_η | hη_lt
    · have hi2 : Set.Ico (v j₀) s \ U = Pk ∩ Set.Ico 0 s := by
        ext; simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_inter_iff, hPk_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, hU⟩ ↦ ⟨⟨⟨h1, h2.trans_le hs_le_η⟩, hU⟩, (hv_mem j₀).1.trans h1, h2⟩,
          fun ⟨⟨⟨h1, _⟩, hU⟩, _, h2⟩ ↦ ⟨⟨h1, h2⟩, hU⟩⟩
      have hspt := vol_Ico_sdiff_split U (hv_mem j₀).1 hs_gt.le
      rw [sdiff_eq_left.mpr hU_disj.symm, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal (hv_mem j₀).1, hi2] at hspt
      have hle_h : (volume (Pk ∩ Set.Ico 0 s)).toReal ≤ h j₀ := hPk_real ▸ ENNReal.toReal_mono
        (vol_sub_Ico_ne_top (partitionSet_subset_Ico_zero_one hh hv_mem k))
        (measure_mono Set.inter_subset_left)
      have hnn : 0 ≤ (volume (Pk ∩ Set.Ico 0 s)).toReal := ENNReal.toReal_nonneg
      rw [greedyMap_eq_min_add_posPart (hh.pos j₀).le,
        min_eq_right (show v j₀ ≤ u by dsimp only [u]; linarith),
        max_eq_right (sub_nonpos.mpr (show u ≤ v j₀ + h j₀ by dsimp only [u]; linarith)),
        add_zero]; dsimp only [u] at hspt ⊢; linarith
    · have hspt1 := vol_Ico_sdiff_split U ((hv_mem j₀).1.trans hv_le_η) hη_lt.le
      have hspt2 := vol_Ico_sdiff_split U (hv_mem j₀).1 hv_le_η
      rw [sdiff_eq_left.mpr hU_disj.symm, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal (hv_mem j₀).1, ← hPk_eq, hPk_real] at hspt2
      have hnn : 0 ≤ (volume (Set.Ico ηk s \ U)).toReal := ENNReal.toReal_nonneg
      rw [Set.inter_eq_self_of_subset_left ((hPk_eq ▸ Set.sdiff_subset).trans
          (Set.Ico_subset_Ico (hv_mem j₀).1 hη_lt.le)), hPk_real,
        greedyMap_eq_min_add_posPart (hh.pos j₀).le,
        min_eq_right (show v j₀ ≤ u by dsimp only [u]; linarith [(hh.pos j₀).le]),
        max_eq_left (sub_nonneg.mpr (show v j₀ + h j₀ ≤ u by dsimp only [u]; linarith))]
      dsimp only [u] at hspt1 ⊢; linarith

/-- Characterization of `iterGreedyRemainder h v k s` as the Lebesgue measure of
`[0, s) \ ⋃_{j ≥ k} P_j` for `s ∈ [0, 1]` (`Algorithm:partition`, `revisionV3_black.tex:1560`). -/
theorem iterGreedyRemainder_eq_volume_sdiff {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    iterGreedyRemainder h v k s =
      (volume (Set.Ico 0 s \ ⋃ (j : Fin n) (_ : k ≤ j.1), partitionSet h v j.1)).toReal := by
  by_cases hk : k < n
  · have ih := iterGreedyRemainder_eq_volume_sdiff hh hv_mem hv_mono (k + 1) hs
    have hstep := partition_step_measure_eq hh hv_mem hv_mono hk hs
    have hvol := vol_Ico_sdiff_step h v hk s
    have hU1 : (⋃ (j : Fin n) (_ : k + 1 ≤ j.1), partitionSet h v j.1) =
        ⋃ (j : Fin n) (_ : k < j.1), partitionSet h v j.1 := by ext; simp
    rw [hU1] at hvol; rw [iterGreedyRemainder_lt h v hk, ih, hU1]; linarith
  · rw [iterGreedyRemainder_of_ge h v (Nat.le_of_not_lt hk), iUnion_ge_eq_empty h v
      (Nat.le_of_not_lt hk), Set.sdiff_empty, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hs.1]
termination_by n - k

private lemma iterGreedyRemainder_of_le_zero {n : ℕ} {h v : Fin n → ℝ} (hh : ∀ j, 0 ≤ h j)
    (hv : ∀ j, 0 ≤ v j) (k : ℕ) {s : ℝ} (hs : s ≤ 0) : iterGreedyRemainder h v k s = s := by
  by_cases hk : k < n
  · rw [iterGreedyRemainder_lt h v hk, iterGreedyRemainder_of_le_zero hh hv (k + 1) hs,
      greedyMap_apply, ite_eq_left_iff.mpr fun hn ↦ absurd (hs.trans (hv ⟨k, hk⟩)) hn]
  · exact iterGreedyRemainder_of_ge h v (Nat.le_of_not_lt hk) s
termination_by n - k

private lemma iterGreedyRemainder_of_one_le {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ≤ partialGainSum h j.1) (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    iterGreedyRemainder h v k s = s - (1 - partialGainSum h k) := by
  by_cases hk : k < n
  · rw [iterGreedyRemainder_lt h v hk, iterGreedyRemainder_of_one_le hh hv (k + 1) hs,
      greedyMap_eq_min_add_posPart (hh.pos ⟨k, hk⟩).le]
    have hstep := (partialGainSum_succ_of_lt h hk).symm
    rw [min_eq_right (by linarith [hv ⟨k, hk⟩, hstep, hh.pos ⟨k, hk⟩]),
      max_eq_left (sub_nonneg.mpr (by linarith [hv ⟨k, hk⟩, hstep]))]; linarith [hstep]
  · rw [iterGreedyRemainder_of_ge h v (Nat.le_of_not_lt hk),
      partialGainSum_eq_one_of_ge hh (Nat.le_of_not_lt hk), sub_self, sub_zero]
termination_by n - k

/-- Equivalence of `Algorithm:iteration` and `Algorithm:partition` on all `s : ℝ`
(`eq:68`, `revisionV3_black.tex:1566-1573`). -/
theorem iterGreedySignal_eq_partitionSignal {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    (k : ℕ) (s : ℝ) : iterGreedySignal h v k s = partitionSignal h v k s := by
  by_cases hk : k < n
  · rcases le_or_gt s 0 with hs0 | hs0
    · rw [iterGreedySignal_lt h v hk, partitionSignal_lt h v hk,
        iterGreedyRemainder_of_le_zero (fun j ↦ (hh.pos j).le) (fun j ↦ (hv_mem j).1) (k + 1) hs0,
        iterGreedyRemainder_of_le_zero (fun j ↦ (hh.pos j).le) (fun j ↦ (hv_mem j).1) k hs0,
        sub_self, zero_div, ite_eq_left_iff.mpr fun hn ↦ absurd (hs0.trans (hv_mem ⟨k, hk⟩).1) hn]
    · rcases le_or_gt 1 s with hs1 | hs1
      · rw [iterGreedySignal_lt h v hk, partitionSignal_lt h v hk,
          iterGreedyRemainder_of_one_le hh (fun j ↦ (hv_mem j).2) (k + 1) hs1,
          iterGreedyRemainder_of_one_le hh (fun j ↦ (hv_mem j).2) k hs1,
          ite_eq_right_iff.mpr fun hle ↦ absurd hle ((hv_mem ⟨k, hk⟩).2.trans_lt
            (partialGainSum_lt_one hh hk) |>.trans_le hs1).not_ge,
          show {p ∈ partitionSet h v k | p ≤ s} = partitionSet h v k from by
            ext p; exact ⟨(·.1), fun hp ↦ ⟨hp,
              (partitionSet_subset_Ico hh hv_mem ⟨k, hk⟩ hp).2.le.trans hs1⟩⟩,
          volume_partitionSet (fun j ↦ (hh.pos j).le) v ⟨k, hk⟩, div_self (hh.pos ⟨k, hk⟩).ne',
          show s - (1 - partialGainSum h (k + 1)) - (s - (1 - partialGainSum h k)) = h ⟨k, hk⟩ by
            linarith [partialGainSum_succ_of_lt h hk], div_self (hh.pos ⟨k, hk⟩).ne']
      · rw [iterGreedySignal_lt h v hk, partitionSignal_lt h v hk,
          iterGreedyRemainder_eq_volume_sdiff hh hv_mem hv_mono (k + 1) ⟨hs0.le, hs1.le⟩,
          iterGreedyRemainder_eq_volume_sdiff hh hv_mem hv_mono k ⟨hs0.le, hs1.le⟩,
          vol_Ico_sdiff_step h v hk s]
        split_ifs with hle
        · rw [show partitionSet h v k ∩ Set.Ico 0 s = ∅ from Set.eq_empty_iff_forall_notMem.mpr
            fun _ ⟨hxP, hxI⟩ ↦ (hxI.2.trans_le hle).not_ge
              (partitionSet_subset_Ico hh hv_mem ⟨k, hk⟩ hxP).1,
            measure_empty, ENNReal.toReal_zero, zero_div]
        · rw [show volume {p ∈ partitionSet h v k | p ≤ s} =
              volume (partitionSet h v k ∩ Set.Ico 0 s) from le_antisymm
            ((measure_mono fun (x : ℝ) (hx : x ∈ {p ∈ partitionSet h v k | p ≤ s}) ↦
              (eq_or_lt_of_le hx.2).elim Or.inr fun hlt ↦
                Or.inl ⟨hx.1, (partitionSet_subset_Ico_zero_one hh hv_mem k hx.1).1, hlt⟩).trans
              ((measure_union_le (μ := volume) (partitionSet h v k ∩ Set.Ico 0 s) {s}).trans_eq
                (by simp))) (measure_mono fun _ ⟨hxP, hxI⟩ ↦ ⟨hxP, hxI.2.le⟩)]
  · rw [iterGreedySignal_of_ge h v (Nat.le_of_not_lt hk),
      partitionSignal_of_ge h v (Nat.le_of_not_lt hk)]

private lemma iterGreedyRem_congr_ge' {n : ℕ} (h : Fin n → ℝ) {v₁ v₂ : Fin n → ℝ} {k : ℕ}
    (hv : ∀ j : Fin n, k ≤ j.1 → v₁ j = v₂ j) (s : ℝ) :
    iterGreedyRemainder h v₁ k s = iterGreedyRemainder h v₂ k s := by
  by_cases hk : k < n
  · rw [iterGreedyRemainder_lt h v₁ hk, iterGreedyRemainder_lt h v₂ hk, hv ⟨k, hk⟩ le_rfl,
      iterGreedyRem_congr_ge' h (fun j hj ↦ hv j (Nat.le_of_succ_le hj)) s]
  · rw [iterGreedyRemainder_of_ge h v₁ (Nat.le_of_not_lt hk),
      iterGreedyRemainder_of_ge h v₂ (Nat.le_of_not_lt hk)]
termination_by n - k

private lemma stopLossIntegral_sub_eq' (ν : Measure ℝ) (t₁ t₂ : ℝ) :
    stopLossIntegral ν t₁ - stopLossIntegral ν t₂ = ∫ x in t₁..t₂, (1 - cdf ν x) := by
  have ha : Antitone (fun x ↦ 1 - cdf ν x) := fun _ _ h ↦ sub_le_sub_left (monotone_cdf ν h) 1
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ha.intervalIntegrable (a := t₁) (b := t₂)) (ha.intervalIntegrable (a := t₂) (b := 1))
  rw [← stopLossIntegral_def ν t₁, ← stopLossIntegral_def ν t₂] at hadj; linarith

private lemma antitone_stopLossIntegral_sub' (ν : Measure ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Antitone (fun t ↦ stopLossIntegral ν t - stopLossIntegral ν (t + z)) := fun t₁ t₂ ht ↦ by
  have ha (t : ℝ) : Antitone (fun u ↦ 1 - cdf ν (u + t)) := fun _ _ hab ↦
    sub_le_sub_left (monotone_cdf ν (add_le_add_left hab t)) 1
  have hc (t : ℝ) : ∫ x in t..(t + z), (1 - cdf ν x) = ∫ u in 0..z, (1 - cdf ν (u + t)) := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ 1 - cdf ν x) t, zero_add, add_comm t]
  dsimp only; rw [stopLossIntegral_sub_eq' ν t₁ _, stopLossIntegral_sub_eq' ν t₂ _, hc t₁, hc t₂]
  exact intervalIntegral.integral_mono_on hz (ha t₂).intervalIntegrable (ha t₁).intervalIntegrable
    fun u _ ↦ sub_le_sub_left (monotone_cdf ν (add_le_add_right ht u)) 1

private lemma stopLossIntegral_avg_bounds' (ξ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    1 - cdf ξ b ≤ (stopLossIntegral ξ a - stopLossIntegral ξ b) / (b - a) ∧
      (stopLossIntegral ξ a - stopLossIntegral ξ b) / (b - a) ≤ 1 - cdf ξ a := by
  have ha : Antitone (fun u ↦ 1 - cdf ξ u) := fun _ _ hu ↦ sub_le_sub_left (monotone_cdf ξ hu) 1
  rw [stopLossIntegral_sub_eq' ξ a b, le_div_iff₀ (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)]
  have hlo := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume))
    ha.intervalIntegrable fun u hu ↦ sub_le_sub_left (monotone_cdf ξ hu.2) 1
  have hhi := intervalIntegral.integral_mono_on hab.le ha.intervalIntegrable
    (intervalIntegrable_const (μ := volume)) fun u hu ↦ sub_le_sub_left (monotone_cdf ξ hu.1) 1
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo hhi; exact ⟨hlo, hhi⟩

private lemma map_iterGreedyRemainder_lt {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (v : Fin n → ℝ) (ν : Measure ℝ) {k : ℕ} (hk : k < n) :
    ν.map (iterGreedyRemainder h v k) =
      (ν.map (iterGreedyRemainder h v (k + 1))).map (greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩)) := by
  rw [Measure.map_map (continuous_greedyMap (hh.pos ⟨k, hk⟩).le).measurable
    (continuous_iterGreedyRemainder (fun i ↦ (hh.pos i).le) v (k + 1)).measurable]
  exact congrArg (Measure.map · ν) (funext fun s ↦ iterGreedyRemainder_lt h v hk s)

private lemma step_make_monotone {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    (heq : ∀ j : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (j.1 + 1))) (v j + h j) = h j * α j)
    {m : ℕ} (hm1 : m + 1 < n) (hlt : v ⟨m + 1, hm1⟩ < v ⟨m, by omega⟩) :
    let w : Fin n → ℝ := fun j ↦ if j.1 = m then v ⟨m + 1, hm1⟩ else v j
    (∀ j : Fin n, w j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) ∧
    (∀ j : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h w (j.1 + 1))) (w j) -
        stopLossIntegral (ν.map (iterGreedyRemainder h w (j.1 + 1))) (w j + h j) =
          h j * α j) := by
  intro w; have hm : m < n := by omega
  let v_hi := v ⟨m + 1, hm1⟩; let R₂ := ν.map (iterGreedyRemainder h v (m + 2))
  let R₁ := ν.map (iterGreedyRemainder h v (m + 1))
  have hslt := (@iterGreedyRemainder_step_slt n h α v hh hv_mem ν hν ⟨m + 1, hm1⟩).2.1
  have hs1 := hslt v_hi; have hs2 := hslt (v_hi + h ⟨m, hm⟩); dsimp only [v_hi] at hs1 hs2
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn, sub_self, zero_add] at hs1
  rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn (lt_add_of_pos_right _ (hh.pos ⟨m, hm⟩)).not_ge,
    show v ⟨m + 1, hm1⟩ + h ⟨m, hm⟩ + h ⟨m + 1, hm1⟩ =
      v ⟨m + 1, hm1⟩ + h ⟨m + 1, hm1⟩ + h ⟨m, hm⟩ by ring] at hs2
  have hb1 := (stopLossIntegral_avg_bounds' R₂
    (lt_add_of_pos_right (v_hi + h ⟨m + 1, hm1⟩) (hh.pos ⟨m, hm⟩))).2
  have hb2 := (stopLossIntegral_avg_bounds' R₂
    (lt_add_of_pos_right v_hi (hh.pos ⟨m + 1, hm1⟩))).1
  rw [add_sub_cancel_left] at hb1 hb2
  have hdiv_hi : (stopLossIntegral R₂ v_hi - stopLossIntegral R₂ (v_hi + h ⟨m + 1, hm1⟩)) /
      h ⟨m + 1, hm1⟩ = α ⟨m + 1, hm1⟩ := by
    rw [heq ⟨m + 1, hm1⟩, mul_div_cancel_left₀ _ (hh.pos ⟨m + 1, hm1⟩).ne']
  have hanti := antitone_stopLossIntegral_sub' R₁ (hh.pos ⟨m, hm⟩).le hlt.le
  have hdiv_lo : α ⟨m, hm⟩ ≤
      (stopLossIntegral R₁ v_hi - stopLossIntegral R₁ (v_hi + h ⟨m, hm⟩)) / h ⟨m, hm⟩ :=
    (le_div_iff₀ (hh.pos ⟨m, hm⟩)).mpr (by dsimp only at hanti; linarith [heq ⟨m, hm⟩])
  have hcon := congrArg (· / h ⟨m, hm⟩) (show stopLossIntegral R₁ v_hi -
    stopLossIntegral R₁ (v_hi + h ⟨m, hm⟩) = stopLossIntegral R₂ (v_hi + h ⟨m + 1, hm1⟩) -
      stopLossIntegral R₂ (v_hi + h ⟨m + 1, hm1⟩ + h ⟨m, hm⟩) by
    dsimp only [R₁, R₂, v_hi]; rw [hs1, hs2])
  have hord := hα.antitone (show (⟨m, hm⟩ : Fin n) ≤ ⟨m + 1, hm1⟩ from Nat.le_succ m)
  have heq_vhi : stopLossIntegral R₁ v_hi - stopLossIntegral R₁ (v_hi + h ⟨m, hm⟩) =
      h ⟨m, hm⟩ * α ⟨m, hm⟩ := by
    rw [← show (stopLossIntegral R₁ v_hi - stopLossIntegral R₁ (v_hi + h ⟨m, hm⟩)) / h ⟨m, hm⟩ =
      α ⟨m, hm⟩ by linarith, mul_div_cancel₀ _ (hh.pos ⟨m, hm⟩).ne']
  have hw_mem : ∀ j : Fin n, w j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1) := fun j ↦ by
    dsimp only [w]; split_ifs with hjm
    · exact (Fin.ext hjm : j = ⟨m, hm⟩) ▸
        ⟨(hv_mem ⟨m + 1, hm1⟩).1, hlt.le.trans (hv_mem ⟨m, hm⟩).2⟩
    · exact hv_mem j
  have hcab : ∀ k : ℕ, m + 1 ≤ k → iterGreedyRemainder h w k = iterGreedyRemainder h v k :=
    fun _ _ ↦ funext (iterGreedyRem_congr_ge' h fun j _ ↦ by simp [w, show j.1 ≠ m by omega])
  have hmap_m : ν.map (iterGreedyRemainder h w m) = ν.map (iterGreedyRemainder h v m) := by
    have huniq := (appE_lemma1_stopLoss_unique (α := α) hh ⟨m, hm⟩
      (isUnitSupportLaw_iterGreedyRem' hh hv_mem hν (m + 1)) (hw_mem ⟨m, hm⟩) (hv_mem ⟨m, hm⟩)
      (by simpa [w] using heq_vhi) (heq ⟨m, hm⟩)).2
    rw [map_iterGreedyRemainder_lt hh w ν hm, map_iterGreedyRemainder_lt hh v ν hm,
      show ν.map (iterGreedyRemainder h w (m + 1)) = R₁ by dsimp only [R₁]; rw [hcab _ le_rfl]]
    simpa [R₁, w, v_hi] using huniq
  have hmap_le : ∀ k ≤ m, ν.map (iterGreedyRemainder h w k) =
      ν.map (iterGreedyRemainder h v k) := fun k hkm ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    induction d generalizing k with
    | zero => rw [show k = m by omega]; exact hmap_m
    | succ d ih =>
      have hkn : k < n := by omega
      rw [map_iterGreedyRemainder_lt hh w ν hkn, map_iterGreedyRemainder_lt hh v ν hkn,
        show w ⟨k, hkn⟩ = v ⟨k, hkn⟩ by simp [w, show k ≠ m by omega],
        ih (k + 1) (by omega) (by omega)]
  refine ⟨hw_mem, fun j ↦ ?_⟩
  rcases lt_trichotomy j.1 m with hjm | hjm | hjm
  · rw [hmap_le (j.1 + 1) hjm, show w j = v j by simp [w, hjm.ne]]; exact heq j
  · rw [show j = ⟨m, hm⟩ from Fin.ext hjm, show ν.map (iterGreedyRemainder h w (m + 1)) = R₁
      from by dsimp only [R₁]; rw [hcab (m + 1) le_rfl]]; simpa [w] using heq_vhi
  · rw [show ν.map (iterGreedyRemainder h w (j.1 + 1)) = ν.map (iterGreedyRemainder h v (j.1 + 1))
      from by rw [hcab (j.1 + 1) (by omega)], show w j = v j by simp [w, hjm.ne']]; exact heq j

/-- Existence of a **monotone** threshold vector `v : Fin n → ℝ` with `v k ∈ [0, H_{[k]}]`
solving `eq:145` for any ordered intensity vector `IsOrderedIntensity α` and `(h, α)`-decomposable
law `ν`. -/
theorem exists_monotone_iterGreedy_thresholds {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {ν : Measure ℝ} (hdec : IsDecomposable h α ν) :
    ∃ v : Fin n → ℝ,
      (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧ Monotone v ∧
      ∀ k : Fin n,
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
          stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
          h k * α k := by
  have hν : IsUnitSupportLaw ν := (lemma_necessary hh hα.isIntensityVector hdec).1
  have hstep : ∀ d ≤ n, ∃ v : Fin n → ℝ,
      (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧
      (∀ i j : Fin n, n - d ≤ i.1 → i ≤ j → v i ≤ v j) ∧
      ∀ k : Fin n, stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
          h k * α k := by
    intro d hd; induction d with
    | zero =>
      obtain ⟨v, hv_mem, heq⟩ := exists_iterGreedy_thresholds hh hα hdec
      exact ⟨v, hv_mem, fun i _ hni _ ↦ absurd i.isLt (by omega), heq⟩
    | succ d ih =>
      obtain ⟨v, hv_mem, hmono, heq⟩ := ih (Nat.le_of_succ_le hd)
      let m := n - (d + 1); have hm1_eq : m + 1 = n - d := by dsimp only [m]; omega
      by_cases hm1 : m + 1 < n
      · have hmk (u : Fin n → ℝ) (hu : ∀ i j : Fin n, n - d ≤ i.1 → i ≤ j → u i ≤ u j)
            (hle : u ⟨m, by omega⟩ ≤ u ⟨m + 1, hm1⟩) :
            ∀ i j : Fin n, m ≤ i.1 → i ≤ j → u i ≤ u j := fun i j hi hij ↦ by
          rcases eq_or_lt_of_le hi with hmi | hmi
          · rcases eq_or_lt_of_le hij with rfl | hlt_ij
            · exact le_rfl
            · have hj1 : m + 1 ≤ j.1 := by have : i.1 < j.1 := hlt_ij; omega
              exact (hle.trans (hu ⟨m + 1, hm1⟩ j hm1_eq.ge hj1)).trans_eq'
                (congrArg u (Fin.ext hmi))
          · exact hu i j (hm1_eq ▸ hmi) hij
        by_cases hlt : v ⟨m + 1, hm1⟩ < v ⟨m, by omega⟩
        · obtain ⟨hw_mem, hweq⟩ := step_make_monotone hh hα hν hv_mem heq hm1 hlt
          exact ⟨_, hw_mem, hmk _ (fun i j hi hij ↦ by
            have : i.1 ≤ j.1 := hij
            simp only [show ¬ i.1 = m by omega, show ¬ j.1 = m by omega, ↓reduceIte]
            exact hmono i j hi hij) (by simp), hweq⟩
        · exact ⟨v, hv_mem, hmk v hmono (le_of_not_gt hlt), heq⟩
      · exact ⟨v, hv_mem, fun i j hi hij ↦ by
          have : i.1 ≤ j.1 := hij
          rw [show i = j from Fin.ext (by have := i.isLt; have := j.isLt; omega)], heq⟩
  obtain ⟨v, hv_mem, hmono, heq⟩ := hstep n le_rfl
  exact ⟨v, hv_mem, fun i j hij ↦ hmono i j (by simp) hij, heq⟩

/-- Continuity of `partitionSignal h v k` for gain vectors `h`, monotone `v`, and
`v j ∈ [0, H_{[j]}]`. -/
theorem continuous_partitionSignal {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    (k : ℕ) : Continuous (partitionSignal h v k) :=
  (funext fun s ↦ iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k s) ▸
    continuous_iterGreedySignal hh v k

/-- Monotonicity of `partitionSignal h v k`. -/
theorem monotone_partitionSignal {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    (k : ℕ) : Monotone (partitionSignal h v k) :=
  (funext fun s ↦ iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k s) ▸
    monotone_iterGreedySignal hh v k

/-- Pointwise `[0, 1]` range of `partitionSignal h v k s`. -/
theorem partitionSignal_mem_Icc {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    (k : ℕ) (s : ℝ) : partitionSignal h v k s ∈ Set.Icc (0 : ℝ) 1 :=
  iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k s ▸ iterGreedySignal_mem_Icc hh v k s

/-- Sum reconstruction `∑ k, h k * partitionSignal h v k.1 s = s` on `[0, 1]`. -/
theorem sum_mul_partitionSignal_eq {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ∑ k : Fin n, h k * partitionSignal h v k.1 s = s := by
  simp_rw [← iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono]
  exact sum_mul_iterGreedySignal_eq hh hv_mem hs

/-- When `v` is monotone with `v j ∈ [0, H_{[j]}]` and solves `eq:145`, `Algorithm:partition`
(`eq:68`) outputs a comonotonic equal-cost feasible law decomposing `ν`
(`revisionV3_black.tex:1564-1573`). -/
theorem algorithm_partition_decomposable {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hv_mem : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (hv_mono : Monotone v)
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (heq : ∀ k : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) :
    let φ : ℝ → Fin n → ℝ := fun s k ↦ partitionSignal h v k.1 s
    let μ : Measure (Fin n → ℝ) := ν.map φ
    IsComonotonicLaw μ ∧ IsEqualCostLaw α μ ∧ μ.map (fun w ↦ ∑ k, h k * w k) = ν := by
  intro φ μ; dsimp only [μ]
  rw [show φ = fun s k ↦ iterGreedySignal h v k.1 s from
    funext₂ fun s k ↦ (iterGreedySignal_eq_partitionSignal hh hv_mem hv_mono k.1 s).symm]
  exact algorithm_iteration_decomposable hh hv_mem hν heq

/-- Full existence of partition thresholds solving both `eq:145` and repaired `eq:65` whose
`Algorithm:partition` pushforward is comonotonic equal-cost feasible decomposing `ν`. -/
theorem exists_partition_decomposable {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {ν : Measure ℝ} (hdec : IsDecomposable h α ν) :
    ∃ v : Fin n → ℝ,
      (∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) ∧ Monotone v ∧
      (∀ k : Fin n,
        stopLossIntegral ν (v k) - stopLossIntegral ν (partitionEta h v k (v k)) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦
            k.1 ≤ m.1 ∧ m.1 ≤ k.1 + partitionCount v k (partitionEta h v k (v k))), h m * α m) ∧
      let μ : Measure (Fin n → ℝ) := ν.map (fun s k ↦ partitionSignal h v k.1 s)
      IsComonotonicLaw μ ∧ IsEqualCostLaw α μ ∧ μ.map (fun w ↦ ∑ k, h k * w k) = ν := by
  have hν : IsUnitSupportLaw ν := (lemma_necessary hh hα.isIntensityVector hdec).1
  obtain ⟨v, hv_mem, hv_mono, heq⟩ := exists_monotone_iterGreedy_thresholds hh hα hdec
  refine ⟨v, hv_mem, hv_mono, fun k ↦ ?_,
    algorithm_partition_decomposable hh hv_mem hv_mono hν heq⟩
  by_cases hk1 : k.1 + 1 < n
  · exact (prop_partition_repaired hh hν hv_mem hv_mono k hk1 (fun j _ ↦ heq j)
      ⟨(hv_mem k).1, le_min (hv_mono (show k ≤ ⟨k.1 + 1, hk1⟩ from Nat.le_succ k.1))
        (hv_mem k).2⟩).mpr (heq k)
  · exact (prop_partition_repaired_last hh ν k (by omega) (v k)).2.2.mpr (heq k)

/-- BC-OIC realization via `Theorem main2` (`thm_main2`) and `Algorithm:partition`
(`revisionV3_black.tex:1579-1581`): any `ν` decomposable under bounded-cost constraints
`0 ≤ a ≤ α` is realized as a comonotonic equal-cost `(h, a†)` decomposition via
`Algorithm:partition` with `a† = min(β 1, α)`. -/
theorem bc_partition_realization {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (hdecB : ∃ a : Fin n → ℝ, (∀ k, 0 ≤ a k ∧ a k ≤ α k) ∧ IsDecomposable h a ν) :
    ∃ β ∈ Set.Icc (0 : ℝ) (α ⟨0, hh.pos_dim⟩),
      let aDagger : Fin n → ℝ := fun k ↦ min β (α k)
      (∑ k : Fin n, h k * aDagger k = ∫ s, s ∂ν) ∧
      ∃ v : Fin n → ℝ,
        (∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) ∧ Monotone v ∧
        let μ : Measure (Fin n → ℝ) := ν.map (fun s k ↦ partitionSignal h v k.1 s)
        IsComonotonicLaw μ ∧ IsEqualCostLaw aDagger μ ∧ IsBoundedCostLaw α μ ∧
          μ.map (fun w ↦ ∑ k, h k * w k) = ν := by
  have hle : ∫ s, s ∂ν ≤ ∑ k : Fin n, h k * α k := by
    rcases hdecB with ⟨a, ha, hdec⟩; rcases isDecomposable_iff.mp hdec with ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have hm : Measurable fun w : Fin n → ℝ ↦ ∑ k, h k * w k :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    rw [integral_map (f := fun s : ℝ ↦ s) hm.aemeasurable (by fun_prop), integral_finsetSum _
      fun k _ ↦ (Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1
        (hμ.ae_mem_Icc.mono fun w hw ↦ by
          rw [Real.norm_of_nonneg (hw k).1]; exact (hw k).2)).const_mul (h k)]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [integral_const_mul, hμ.integral_eq k]
      exact mul_le_mul_of_nonneg_left (ha k).2 (hh.pos k).le
  obtain ⟨β, hβ_mem, hsum_eq, hdec_adag⟩ := ((thm_main2 hh hα hν hle).out 1 3).mp hdecB
  let aDagger : Fin n → ℝ := fun k ↦ min β (α k)
  have ha_ord : IsOrderedIntensity aDagger := isOrderedIntensity_iff.mpr
    ⟨isIntensityVector_iff.mpr fun k ↦ ⟨le_min hβ_mem.1 (hα.isIntensityVector.mem_Icc k).1,
      (min_le_right _ _).trans (hα.isIntensityVector.mem_Icc k).2⟩,
      fun _ _ hij ↦ min_le_min le_rfl (hα.antitone hij)⟩
  obtain ⟨v, hv_mem, hv_mono, _, hcom, hec, hmap⟩ :=
    exists_partition_decomposable hh ha_ord hdec_adag
  exact ⟨β, hβ_mem, hsum_eq, v, hv_mem, hv_mono, hcom, hec,
    isBoundedCostLaw_iff.mpr ⟨hec.isProbabilityMeasure, hec.ae_mem_Icc, fun k ↦
      (hec.integral_eq k).le.trans (min_le_right _ _)⟩, hmap⟩

end Papers.arxiv_2111_11637

end
