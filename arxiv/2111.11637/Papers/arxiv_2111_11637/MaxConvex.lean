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

public import Papers.arxiv_2111_11637.Prelims

/-!
# Partial Gain Sums, Residual Means, and Maximally Convex Distributions

This module formalizes Section III-E and III-F of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `partialGainSum_*`: monotonicity, bounds, and differences of cumulative channel gains `H_{[k]}`
* `residualMean_*`: monotonicity and endpoint formulas for `ᾱ_k` (`eqn:constraint3`)
* `maxConvexMeasure_*`: probability law, `[0, 1]` support, mean, and second-moment / variance
  formula `Var[id; S̄_{h,α}] = maxVarE h α` (`app:max-var-bnd`, `eq:maxvar_ecmc`)
* `maxConvexSLT_partialGainSum`, `maxConvexSLT_piecewise_linear`, `convexOn_le_maxConvexSLT`:
  piecewise-linear upper envelope proposition (`revisionV3_black.tex:669-671`)
* `prop_mcd`: comonotonic `(h, α)`-decomposability of `maxConvexMeasure h α` (`Prob:MCD`)

## Source correspondence

* Section III-E and III-F (`revisionV3_black.tex:621-707`)
* Variance calculation in Appendix B (`revisionV3_black.tex:1742-1744`)

## Formalization notes

None for Section III-E and III-F.
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Partial Gain Sums `H_{[k]}` (`revisionV3_black.tex:622-630`) -/

@[simp]
lemma partialGainSum_zero {n : ℕ} (h : Fin n → ℝ) : partialGainSum h 0 = 0 := by
  simp [partialGainSum_def]

lemma partialGainSum_succ {n : ℕ} (h : Fin n → ℝ) (k : ℕ) :
    partialGainSum h (k + 1) =
      if hk : k < n then partialGainSum h k + h ⟨k, hk⟩ else partialGainSum h k := by
  rw [partialGainSum_def, partialGainSum_def]
  split_ifs with hk
  · have hsingle : (∑ i : Fin n, if (i : ℕ) = k then h i else 0) = h ⟨k, hk⟩ := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        have hne : (i : ℕ) ≠ k := fun hval ↦ hi (Fin.ext hval)
        simp [hne]
      · simp
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : (i : ℕ) < k <;> by_cases h2 : (i : ℕ) = k <;> simp [h1, h2] <;> omega
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
    simp [hlt]

lemma partialGainSum_succ_of_lt {n : ℕ} (h : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partialGainSum h (k + 1) = partialGainSum h k + h ⟨k, hk⟩ := by
  simp [partialGainSum_succ, hk]

lemma partialGainSum_succ_sub {n : ℕ} (h : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partialGainSum h (k + 1) - partialGainSum h k = h ⟨k, hk⟩ := by
  rw [partialGainSum_succ_of_lt h hk, add_sub_cancel_left]

lemma partialGainSum_of_ge {n : ℕ} (h : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    partialGainSum h k = ∑ i : Fin n, h i := by
  rw [partialGainSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt.trans_le hk]

lemma partialGainSum_eq_one_of_ge {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) {k : ℕ}
    (hk : n ≤ k) : partialGainSum h k = 1 := by
  rw [partialGainSum_of_ge h hk, hh.sum_eq_one]

lemma partialGainSum_n {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) :
    partialGainSum h n = 1 :=
  partialGainSum_eq_one_of_ge hh le_rfl

lemma monotone_partialGainSum {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) :
    Monotone (partialGainSum h) := by
  intro j k hjk
  rw [partialGainSum_def, partialGainSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hjk) h2
  · exact hh i
  · exact le_rfl

lemma partialGainSum_strictMonoOn {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) :
    StrictMonoOn (partialGainSum h) {k : ℕ | k ≤ n} := by
  intro j _ k hk hjk
  have hstep : ∀ m : ℕ, j < m → m ≤ n → partialGainSum h j < partialGainSum h m := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm2
      rw [partialGainSum_succ_of_lt h hmn]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm1) with rfl | hjm
      · exact lt_add_of_pos_right _ (hh.pos ⟨j, hmn⟩)
      · exact (ih hjm hmn.le).trans (lt_add_of_pos_right _ (hh.pos ⟨m, hmn⟩))
  exact hstep k hjk hk

lemma partialGainSum_nonneg {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) (k : ℕ) :
    0 ≤ partialGainSum h k := by
  simpa only [partialGainSum_zero] using monotone_partialGainSum hh (Nat.zero_le k)

lemma partialGainSum_le_one {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (k : ℕ) :
    partialGainSum h k ≤ 1 := by
  rcases le_or_gt k n with hk | hk
  · simpa only [partialGainSum_n hh] using
      monotone_partialGainSum (fun i ↦ (hh.pos i).le) hk
  · rw [partialGainSum_eq_one_of_ge hh hk.le]

lemma partialGainSum_mem_Icc {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (k : ℕ) :
    partialGainSum h k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨partialGainSum_nonneg (fun i ↦ (hh.pos i).le) k, partialGainSum_le_one hh k⟩

lemma partialGainSum_lt_one {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) {k : ℕ}
    (hk : k < n) : partialGainSum h k < 1 := by
  simpa only [partialGainSum_n hh] using
    partialGainSum_strictMonoOn hh hk.le (le_refl n) hk

lemma partialGainSum_pos {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) {k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) : 0 < partialGainSum h k := by
  simpa only [partialGainSum_zero] using
    partialGainSum_strictMonoOn hh (Nat.zero_le n) hkn hk0

lemma one_sub_partialGainSum_eq {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (k : ℕ) :
    1 - partialGainSum h k = ∑ i : Fin n, if k ≤ (i : ℕ) then h i else 0 := by
  rw [← hh.sum_eq_one, partialGainSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : (i : ℕ) < k
  · simp [hlt, hlt.not_ge]
  · have hle : k ≤ (i : ℕ) := Nat.le_of_not_lt hlt
    simp [hlt, hle]

lemma one_sub_partialGainSum_pos {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) {k : ℕ}
    (hk : k < n) : 0 < 1 - partialGainSum h k :=
  sub_pos.mpr (partialGainSum_lt_one hh hk)

/-! ### Residual Weighted Average Intensity `ᾱ_k` (`eqn:constraint3`) -/

lemma residualMean_of_ge {n : ℕ} (h α : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    residualMean h α k = 0 := by
  simp [residualMean_def, hk.not_gt]

lemma residualMean_mul {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (α : Fin n → ℝ) (k : ℕ) :
    (1 - partialGainSum h k) * residualMean h α k =
      ∑ i : Fin n, if k ≤ (i : ℕ) then h i * α i else 0 := by
  rw [residualMean_def]
  split_ifs with hk
  · exact mul_div_cancel₀ _ (one_sub_partialGainSum_pos hh hk).ne'
  · rw [mul_zero, Finset.sum_eq_zero]
    intro i _
    have hlt : (i : ℕ) < k := lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hk)
    simp [hlt.not_ge]

lemma residualMean_zero {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (α : Fin n → ℝ) :
    residualMean h α 0 = ∑ i : Fin n, h i * α i := by
  have hm := residualMean_mul hh α 0
  simp only [partialGainSum_zero, sub_zero, one_mul, Nat.zero_le, ↓reduceIte] at hm
  exact hm

lemma residualMean_pred {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (α : Fin n → ℝ)
    (hn : 0 < n) : residualMean h α (n - 1) = α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have hlt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hden : 1 - partialGainSum h (n - 1) = h ⟨n - 1, hlt⟩ := by
    rw [one_sub_partialGainSum_eq hh (n - 1), Finset.sum_eq_single ⟨n - 1, hlt⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ n - 1 := fun hval ↦ hi (Fin.ext hval)
      have hle : ¬ (n - 1 ≤ (i : ℕ)) := by omega
      simp [hle]
    · simp
  have hnum : (∑ i : Fin n, if n - 1 ≤ (i : ℕ) then h i * α i else 0) =
      h ⟨n - 1, hlt⟩ * α ⟨n - 1, hlt⟩ := by
    rw [Finset.sum_eq_single ⟨n - 1, hlt⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ n - 1 := fun hval ↦ hi (Fin.ext hval)
      have hle : ¬ (n - 1 ≤ (i : ℕ)) := by omega
      simp [hle]
    · simp
  simp only [residualMean_def, hlt, ↓reduceIte, hden, hnum]
  exact mul_div_cancel_left₀ _ (hh.pos ⟨n - 1, hlt⟩).ne'

lemma residualMean_nonneg {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : ∀ i, 0 ≤ α i) (k : ℕ) : 0 ≤ residualMean h α k := by
  rw [residualMean_def]
  split_ifs with hk
  · refine div_nonneg ?_ (one_sub_partialGainSum_pos hh hk).le
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact mul_nonneg (hh.pos i).le (hα i)
      · exact le_rfl
  · exact le_rfl

lemma residualMean_le_self {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {k : ℕ} (hk : k < n) :
    residualMean h α k ≤ α ⟨k, hk⟩ := by
  have hpos : 0 < 1 - partialGainSum h k := one_sub_partialGainSum_pos hh hk
  simp only [residualMean_def, hk, ↓reduceIte]
  rw [div_le_iff₀ hpos, one_sub_partialGainSum_eq hh k, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact (mul_le_mul_of_nonneg_left (hα.antitone (show (⟨k, hk⟩ : Fin n) ≤ i from hi))
      (hh.pos i).le).trans_eq (mul_comm _ _)
  · simp

lemma residualMean_succ_le_self {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {k : ℕ} (hk : k < n) :
    residualMean h α (k + 1) ≤ α ⟨k, hk⟩ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
  · rw [residualMean_of_ge h α hk1.ge]
    exact (hα.isIntensityVector.mem_Icc ⟨k, hk⟩).1
  · exact (residualMean_le_self hh hα hk1).trans (hα.antitone (Nat.le_succ k))

private lemma residualMean_mul_succ_split {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    (1 - partialGainSum h m) * residualMean h α m =
      h ⟨m, hm⟩ * α ⟨m, hm⟩ + (1 - partialGainSum h (m + 1)) * residualMean h α (m + 1) := by
  rw [residualMean_mul hh α m, residualMean_mul hh α (m + 1)]
  have hterm : (∑ i : Fin n, if (i : ℕ) = m then h i * α i else 0) =
      h ⟨m, hm⟩ * α ⟨m, hm⟩ := by
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ m := fun hval ↦ hi (Fin.ext hval)
      simp [hne]
    · simp
  rw [← hterm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : (i : ℕ) = m <;> by_cases h2 : m + 1 ≤ (i : ℕ) <;>
    simp [h1, h2] <;> omega

lemma residualMean_antitoneOn {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) : AntitoneOn (residualMean h α) {k : ℕ | k ≤ n} := by
  intro j _ k hk hjk
  have hstep : ∀ m : ℕ, m < n → residualMean h α (m + 1) ≤ residualMean h α m := by
    intro m hm
    have hm_pos : 0 < 1 - partialGainSum h m := one_sub_partialGainSum_pos hh hm
    have hsplit := residualMean_mul_succ_split hh α hm
    have hden : 1 - partialGainSum h m = h ⟨m, hm⟩ + (1 - partialGainSum h (m + 1)) := by
      rw [partialGainSum_succ_of_lt h hm]
      ring
    have hle := mul_le_mul_of_nonneg_left (residualMean_succ_le_self hh hα hm) (hh.pos ⟨m, hm⟩).le
    have hineq : (1 - partialGainSum h m) * residualMean h α (m + 1) ≤
        (1 - partialGainSum h m) * residualMean h α m := by
      calc (1 - partialGainSum h m) * residualMean h α (m + 1)
          = h ⟨m, hm⟩ * residualMean h α (m + 1) +
              (1 - partialGainSum h (m + 1)) * residualMean h α (m + 1) := by
            rw [hden, add_mul]
        _ ≤ h ⟨m, hm⟩ * α ⟨m, hm⟩ +
              (1 - partialGainSum h (m + 1)) * residualMean h α (m + 1) := by linarith
        _ = (1 - partialGainSum h m) * residualMean h α m := hsplit.symm
    exact le_of_mul_le_mul_left hineq hm_pos
  have hind : ∀ d : ℕ, j + d ≤ n → residualMean h α (j + d) ≤ residualMean h α j := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih => exact (hstep (j + d) (by omega)).trans (ih (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact hind d hk

lemma residualMean_strictAntiOn {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) : StrictAntiOn (residualMean h α) {k : ℕ | k ≤ n} := by
  intro j _ k hk hjk
  have hstep : ∀ m : ℕ, m < n → residualMean h α (m + 1) < residualMean h α m := by
    intro m hm
    have hm_pos : 0 < 1 - partialGainSum h m := one_sub_partialGainSum_pos hh hm
    have hlt_step : residualMean h α (m + 1) < α ⟨m, hm⟩ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm1
      · rw [residualMean_of_ge h α hm1.ge]
        exact hα.pos ⟨m, hm⟩
      · exact (residualMean_le_self hh hα.isOrderedIntensity hm1).trans_lt
          (hα.strictAnti (Nat.lt_succ_self m))
    have hsplit := residualMean_mul_succ_split hh α hm
    have hden : 1 - partialGainSum h m = h ⟨m, hm⟩ + (1 - partialGainSum h (m + 1)) := by
      rw [partialGainSum_succ_of_lt h hm]
      ring
    have hlt_mul := mul_lt_mul_of_pos_left hlt_step (hh.pos ⟨m, hm⟩)
    have hineq : (1 - partialGainSum h m) * residualMean h α (m + 1) <
        (1 - partialGainSum h m) * residualMean h α m := by
      calc (1 - partialGainSum h m) * residualMean h α (m + 1)
          = h ⟨m, hm⟩ * residualMean h α (m + 1) +
              (1 - partialGainSum h (m + 1)) * residualMean h α (m + 1) := by
            rw [hden, add_mul]
        _ < h ⟨m, hm⟩ * α ⟨m, hm⟩ +
              (1 - partialGainSum h (m + 1)) * residualMean h α (m + 1) := by linarith
        _ = (1 - partialGainSum h m) * residualMean h α m := hsplit.symm
    exact lt_of_mul_lt_mul_left hineq hm_pos.le
  have hind : ∀ m : ℕ, j < m → m ≤ n → residualMean h α m < residualMean h α j := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm1) with rfl | hjm
      · exact hstep j (Nat.lt_of_succ_le hm2)
      · exact (hstep m (Nat.lt_of_succ_le hm2)).trans
          (ih hjm (Nat.le_of_lt (Nat.lt_of_succ_le hm2)))
  exact hind k hjk hk

/-! ### Maximally Convex Distribution `S̄_{h, α}` (`Prob:MCD`, `revisionV3_black.tex:662-702`) -/

lemma maxConvexMass_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : IsOrderedIntensity α)
    (k : Fin (n + 1)) : 0 ≤ maxConvexMass α k := by
  rw [maxConvexMass_def]
  split_ifs with hk0 hkn hkn
  · linarith [(hα.isIntensityVector.mem_Icc ⟨(k : ℕ), hkn⟩).2]
  · norm_num
  · exact sub_nonneg.mpr (hα.antitone (show (⟨(k : ℕ) - 1, by omega⟩ : Fin n) ≤ ⟨k, hkn⟩ by
      change (k : ℕ) - 1 ≤ (k : ℕ); omega))
  · rw [sub_zero]
    exact (hα.isIntensityVector.mem_Icc ⟨(k : ℕ) - 1, by omega⟩).1

lemma sum_maxConvexMass_eq_one {n : ℕ} (α : Fin n → ℝ) :
    ∑ k : Fin (n + 1), maxConvexMass α k = 1 := by
  have hfun : ∀ k : Fin (n + 1), maxConvexMass α k =
      (if hk0 : (k : ℕ) = 0 then (1 : ℝ) else α ⟨(k : ℕ) - 1, by omega⟩) -
        (if hkn : (k : ℕ) < n then α ⟨(k : ℕ), hkn⟩ else 0) :=
    fun k ↦ maxConvexMass_def α k
  simp_rw [hfun, Finset.sum_sub_distrib]
  have hshift : (∑ k : Fin (n + 1),
      if hk0 : (k : ℕ) = 0 then (1 : ℝ) else α ⟨(k : ℕ) - 1, by omega⟩) =
      1 + ∑ k : Fin n, α k := by
    rw [Fin.sum_univ_succ]
    simp
  have htail : (∑ k : Fin (n + 1), if hkn : (k : ℕ) < n then α ⟨(k : ℕ), hkn⟩ else 0) =
      ∑ k : Fin n, α k := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hshift, htail, add_sub_cancel_right]

private lemma measure_finsetSum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma isProbabilityMeasure_maxConvexMeasure {n : ℕ} (h : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : IsOrderedIntensity α) : IsProbabilityMeasure (maxConvexMeasure h α) := by
  refine ⟨?_⟩
  rw [maxConvexMeasure_def, measure_finsetSum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ maxConvexMass_nonneg hα k),
    sum_maxConvexMass_eq_one α, ENNReal.ofReal_one]

theorem isUnitSupportLaw_maxConvexMeasure {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) : IsUnitSupportLaw (maxConvexMeasure h α) := by
  have hprob : IsProbabilityMeasure (maxConvexMeasure h α) :=
    isProbabilityMeasure_maxConvexMeasure h hα
  rw [isUnitSupportLaw_iff]
  refine ⟨hprob, ?_⟩
  rw [ae_iff, maxConvexMeasure_def, measure_finsetSum_apply]
  simp only [smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmem : partialGainSum h k ∈ Set.Icc (0 : ℝ) 1 := partialGainSum_mem_Icc hh k
  have hnot : partialGainSum h k ∉ (Set.Icc (0 : ℝ) 1)ᶜ := fun hc ↦ hc hmem
  change ENNReal.ofReal (maxConvexMass α k) *
    Measure.dirac (partialGainSum h k) (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [Measure.dirac_apply' _ (measurableSet_Icc.compl), Set.indicator_of_notMem hnot, mul_zero]

lemma integrable_maxConvexMeasure {n : ℕ} (h : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : IsOrderedIntensity α) (f : ℝ → ℝ) :
    Integrable f (maxConvexMeasure h α) := by
  have : IsProbabilityMeasure (maxConvexMeasure h α) :=
    isProbabilityMeasure_maxConvexMeasure h hα
  rw [maxConvexMeasure_def]
  refine integrable_finsetSum_measure.mpr fun k _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_maxConvexMeasure {n : ℕ} (h : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : IsOrderedIntensity α) (f : ℝ → ℝ) :
    ∫ x, f x ∂(maxConvexMeasure h α) =
      ∑ k : Fin (n + 1), maxConvexMass α k * f (partialGainSum h k) := by
  rw [maxConvexMeasure_def, integral_finsetSum_measure
    (fun k _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (maxConvexMass_nonneg hα k),
    smul_eq_mul]

private noncomputable def basisBump {n : ℕ} (h : Fin n → ℝ) (k : Fin n) (s : ℝ) : ℝ :=
  (max (s - partialGainSum h k.1) 0 - max (s - partialGainSum h (k.1 + 1)) 0) / h k

private lemma posPart_sub_posPart_eq (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    max x 0 - max (x - d) 0 = min (max x 0) d := by
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_right hx0, max_eq_right (by linarith), sub_zero, min_eq_left hd]
  · rcases le_total x d with hxd | hxd
    · rw [max_eq_left hx0, max_eq_right (sub_nonpos.mpr hxd), sub_zero, min_eq_left hxd]
    · rw [max_eq_left hx0, max_eq_left (sub_nonneg.mpr hxd), min_eq_right hxd]
      ring

private lemma basisBump_eq_min {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (k : Fin n)
    (s : ℝ) : basisBump h k s = min (max (s - partialGainSum h k.1) 0) (h k) / h k := by
  have hsub : partialGainSum h (k.1 + 1) = partialGainSum h k.1 + h k :=
    partialGainSum_succ_of_lt h k.isLt
  rw [basisBump, hsub, show s - (partialGainSum h k.1 + h k) =
    (s - partialGainSum h k.1) - h k by ring,
    posPart_sub_posPart_eq _ (hh.pos k).le]

private lemma continuous_basisBump {n : ℕ} (h : Fin n → ℝ) (k : Fin n) :
    Continuous (basisBump h k) := by
  unfold basisBump
  fun_prop

private lemma monotone_basisBump {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (k : Fin n) :
    Monotone (basisBump h k) := by
  intro s₁ s₂ hs
  rw [basisBump_eq_min hh, basisBump_eq_min hh]
  exact div_le_div_of_nonneg_right
    (min_le_min (max_le_max (sub_le_sub_right hs _) le_rfl) le_rfl) (hh.pos k).le

private lemma basisBump_mem_Icc {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (k : Fin n)
    (s : ℝ) : basisBump h k s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [basisBump_eq_min hh]
  exact ⟨div_nonneg (le_min (le_max_right _ _) (hh.pos k).le) (hh.pos k).le,
    (div_le_one (hh.pos k)).mpr (min_le_right _ _)⟩

private lemma basisBump_partialGainSum {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (k : Fin n) (m : Fin (n + 1)) :
    basisBump h k (partialGainSum h m) = if (k : ℕ) < (m : ℕ) then 1 else 0 := by
  have hm := monotone_partialGainSum (fun i ↦ (hh.pos i).le)
  unfold basisBump
  split_ifs with hkm
  · have h1 : partialGainSum h k.1 ≤ partialGainSum h m := hm hkm.le
    have h2 : partialGainSum h (k.1 + 1) ≤ partialGainSum h m := hm (Nat.succ_le_of_lt hkm)
    rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2)]
    have hdiff : partialGainSum h m - partialGainSum h k.1 -
        (partialGainSum h m - partialGainSum h (k.1 + 1)) = h k := by
      linarith [partialGainSum_succ_sub h k.isLt]
    rw [hdiff, div_self (hh.pos k).ne']
  · have hmk : (m : ℕ) ≤ k.1 := Nat.le_of_not_lt hkm
    have h1 : partialGainSum h m ≤ partialGainSum h k.1 := hm hmk
    have h2 : partialGainSum h m ≤ partialGainSum h (k.1 + 1) := hm (hmk.trans (Nat.le_succ _))
    rw [max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2), sub_self, zero_div]

private lemma sum_mul_basisBump {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : ∑ k : Fin n, h k * basisBump h k s = s := by
  have h1 : ∀ k : Fin n, h k * basisBump h k s =
      max (s - partialGainSum h k.1) 0 - max (s - partialGainSum h (k.1 + 1)) 0 := fun k ↦ by
    unfold basisBump
    exact mul_div_cancel₀ _ (hh.pos k).ne'
  simp_rw [h1]
  let f : ℕ → ℝ := fun j ↦ max (s - partialGainSum h j) 0
  have htel : ∀ p : ℕ, ∑ i : Fin p, (f i.1 - f (i.1 + 1)) = f 0 - f p := fun p ↦ by
    induction p with
    | zero => simp
    | succ q ihq =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihq]
      ring
  change ∑ k : Fin n, (f k.1 - f (k.1 + 1)) = s
  rw [htel n]
  simp only [f, partialGainSum_zero, sub_zero, max_eq_left hs.1, partialGainSum_n hh,
    max_eq_right (sub_nonpos.mpr hs.2), sub_zero]

private lemma sum_maxConvexMass_tail {n : ℕ} {α : Fin n → ℝ} (k : Fin n) :
    ∑ m : Fin (n + 1), (if (k : ℕ) < (m : ℕ) then maxConvexMass α m else 0) = α k := by
  let A : ℕ → ℝ := fun j ↦
    if hj0 : j = 0 then 1 else if hj : j ≤ n then α ⟨j - 1, by omega⟩ else 0
  have hmass : ∀ m : Fin (n + 1), maxConvexMass α m = A m.1 - A (m.1 + 1) := fun m ↦ by
    rw [maxConvexMass_def]
    simp only [A]
    by_cases hm0 : (m : ℕ) = 0
    · by_cases hmn : (m : ℕ) < n
      · have hn0 : 0 < n := by omega
        simp [hm0, hn0, Nat.succ_le_iff]
      · have hn0 : ¬ (0 < n) := by omega
        have hn1 : ¬ (1 ≤ n) := by omega
        simp [hm0, hn0, hn1]
    · have hm_le : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.isLt
      by_cases hmn : (m : ℕ) < n
      · have hle : (m : ℕ) + 1 ≤ n := hmn
        simp [hm0, hm_le, hmn, hle]
      · have hle : ¬ ((m : ℕ) + 1 ≤ n) := by omega
        simp [hm0, hm_le, hmn, hle]
  have htel : ∀ p : ℕ, k.1 + 1 ≤ p → p ≤ n + 1 →
      (∑ m : Fin (n + 1), if k.1 < m.1 ∧ m.1 < p then maxConvexMass α m else 0) =
        A (k.1 + 1) - A p := by
    intro p hk1 hp
    induction p with
    | zero => omega
    | succ q ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk1) with hq | hq
      · have hzero : (∑ m : Fin (n + 1),
            if k.1 < m.1 ∧ m.1 < q + 1 then maxConvexMass α m else 0) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            split_ifs with hm
            · omega
            · rfl
        rw [hzero, ← hq, sub_self]
      · have hq_sum : (∑ m : Fin (n + 1),
            if k.1 < m.1 ∧ m.1 < q + 1 then maxConvexMass α m else 0) =
            (∑ m : Fin (n + 1), if k.1 < m.1 ∧ m.1 < q then maxConvexMass α m else 0) +
              maxConvexMass α ⟨q, by omega⟩ := by
          have hsingle : (∑ m : Fin (n + 1), if (m : ℕ) = q then maxConvexMass α m else 0) =
              maxConvexMass α ⟨q, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨q, by omega⟩]
            · simp
            · intro m _ hm
              have hne : (m : ℕ) ≠ q := fun hv ↦ hm (Fin.ext hv)
              simp [hne]
            · simp
          rw [← hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h1 : k.1 < m.1 ∧ m.1 < q <;> by_cases h2 : (m : ℕ) = q <;>
            simp [h1, h2] <;> omega
        rw [hq_sum, ih hq (by omega), hmass]
        dsimp only
        ring
  have hfull := htel (n + 1) (by omega) le_rfl
  have hcongr : (∑ m : Fin (n + 1), if (k : ℕ) < (m : ℕ) then maxConvexMass α m else 0) =
      ∑ m : Fin (n + 1), if k.1 < m.1 ∧ m.1 < n + 1 then maxConvexMass α m else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]
  have hAk : A (k.1 + 1) = α k := by simp [A, Nat.succ_le_of_lt k.isLt]
  have hAn1 : A (n + 1) = 0 := by simp [A]
  rw [hcongr, hfull, hAk, hAn1, sub_zero]

private lemma integral_basisBump_maxConvexMeasure {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (k : Fin n) :
    ∫ s, basisBump h k s ∂(maxConvexMeasure h α) = α k := by
  rw [integral_maxConvexMeasure h hα]
  have heq : ∑ m : Fin (n + 1), maxConvexMass α m * basisBump h k (partialGainSum h m) =
      ∑ m : Fin (n + 1), if (k : ℕ) < (m : ℕ) then maxConvexMass α m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [basisBump_partialGainSum hh k m]
    split_ifs <;> simp
  rw [heq, sum_maxConvexMass_tail k]

theorem integral_id_maxConvexMeasure {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    ∫ x, x ∂(maxConvexMeasure h α) = ∑ i : Fin n, h i * α i := by
  have hunit := isUnitSupportLaw_maxConvexMeasure hh hα
  have hcongr : (fun x : ℝ ↦ x) =ᵐ[maxConvexMeasure h α]
      fun x ↦ ∑ k : Fin n, h k * basisBump h k x := by
    filter_upwards [hunit.ae_mem_Icc] with x hx
    exact (sum_mul_basisBump hh hx).symm
  rw [integral_congr_ae hcongr, integral_finsetSum _ fun k _ ↦
    (integrable_maxConvexMeasure h hα _).const_mul (h k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_basisBump_maxConvexMeasure hh hα k]

theorem variance_maxConvexMeasure {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    Var[id; maxConvexMeasure h α] = maxVarE h α := by
  have hunit := isUnitSupportLaw_maxConvexMeasure hh hα
  have : IsProbabilityMeasure (maxConvexMeasure h α) := hunit.isProbabilityMeasure
  rw [variance_eq_sub hunit.memLp_id_two]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_maxConvexMeasure hh hα]
  have hcongr2 : (fun x : ℝ ↦ x ^ 2) =ᵐ[maxConvexMeasure h α]
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        (h i * h j) * (basisBump h i x * basisBump h j x) := by
    filter_upwards [hunit.ae_mem_Icc] with x hx
    have hs := sum_mul_basisBump hh hx
    calc x ^ 2 = (∑ i : Fin n, h i * basisBump h i x) * (∑ j : Fin n, h j * basisBump h j x) := by
          rw [hs, sq]
      _ = ∑ i : Fin n, ∑ j : Fin n, (h i * h j) * (basisBump h i x * basisBump h j x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_prod : ∀ i j : Fin n,
      Integrable (fun x ↦ (h i * h j) * (basisBump h i x * basisBump h j x))
        (maxConvexMeasure h α) := fun i j ↦ integrable_maxConvexMeasure h hα _
  have hmom2 : ∫ x, x ^ 2 ∂(maxConvexMeasure h α) =
      ∑ i : Fin n, ∑ j : Fin n, h i * h j * min (α i) (α j) := by
    rw [integral_congr_ae hcongr2, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_maxConvexMeasure h hα]
    congr 1
    have hij : (∑ m : Fin (n + 1), maxConvexMass α m *
        (basisBump h i (partialGainSum h m) * basisBump h j (partialGainSum h m))) =
        ∑ m : Fin (n + 1), if (max i j : Fin n).1 < (m : ℕ) then maxConvexMass α m else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [basisBump_partialGainSum hh i m, basisBump_partialGainSum hh j m]
      have hmax : ((max i j : Fin n) : ℕ) = max (i : ℕ) (j : ℕ) := by
        rcases le_total i j with hle | hle <;> simp [hle]
      rw [hmax]
      by_cases h1 : (i : ℕ) < (m : ℕ) <;> by_cases h2 : (j : ℕ) < (m : ℕ) <;> simp [h1, h2]
    rw [hij, sum_maxConvexMass_tail (max i j)]
    rcases le_total i j with hle | hle
    · rw [max_eq_right hle, min_eq_right (hα.antitone hle)]
    · rw [max_eq_left hle, min_eq_left (hα.antitone hle)]
  have hsq : (∑ i : Fin n, h i * α i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, h i * h j * (α i * α j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmom2, hsq, ← Finset.sum_sub_distrib, maxVarE_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Piecewise-Linear Upper Envelope `maxConvexSLT` (`revisionV3_black.tex:669-671`) -/

theorem maxConvexSLT_eq_stopLossIntegral {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {t : ℝ} (ht : t ≤ 1) :
    maxConvexSLT h α t = stopLossIntegral (maxConvexMeasure h α) t := by
  rw [maxConvexSLT_def,
    stopLossIntegral_eq_callPriceMeasure (isUnitSupportLaw_maxConvexMeasure hh hα) ht]

theorem maxConvexSLT_eq_sum {n : ℕ} (h : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : IsOrderedIntensity α) (t : ℝ) :
    maxConvexSLT h α t =
      ∑ k : Fin (n + 1), maxConvexMass α k * max (partialGainSum h k - t) 0 := by
  rw [maxConvexSLT_def, callPriceMeasure_apply]
  simp only [callPayoff_apply]
  exact integral_maxConvexMeasure h hα (fun s ↦ max (s - t) 0)

theorem maxConvexSLT_partialGainSum {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (i : ℕ) :
    maxConvexSLT h α (partialGainSum h i) =
      ∑ m : Fin n, if i ≤ (m : ℕ) then h m * α m else 0 := by
  rw [maxConvexSLT_eq_sum h hα]
  have hm := monotone_partialGainSum (fun j ↦ (hh.pos j).le)
  have h1 : ∀ k : Fin (n + 1),
      maxConvexMass α k * max (partialGainSum h k - partialGainSum h i) 0 =
      maxConvexMass α k * (partialGainSum h k - partialGainSum h i) *
        (if i < (k : ℕ) then 1 else 0) := fun k ↦ by
    split_ifs with hik
    · rw [mul_one, max_eq_left (sub_nonneg.mpr (hm hik.le))]
    · rw [mul_zero, max_eq_right (sub_nonpos.mpr (hm (Nat.le_of_not_lt hik))), mul_zero]
  simp_rw [h1]
  have hdiff : ∀ k : Fin (n + 1), i < (k : ℕ) →
      partialGainSum h k - partialGainSum h i =
        ∑ m : Fin n, if i ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) then h m else 0 := fun k hik ↦ by
    rw [partialGainSum_def, partialGainSum_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h1 : (m : ℕ) < (k : ℕ)
    · by_cases h2 : (m : ℕ) < i
      · have hle : ¬ (i ≤ (m : ℕ)) := by omega
        simp [h1, h2, hle]
      · have hle : i ≤ (m : ℕ) := by omega
        simp [h1, h2, hle]
    · by_cases h2 : (m : ℕ) < i
      · omega
      · simp [h1, h2]
  have hterm : ∑ k : Fin (n + 1), maxConvexMass α k * (partialGainSum h k - partialGainSum h i) *
      (if i < (k : ℕ) then (1 : ℝ) else 0) =
      ∑ k : Fin (n + 1), ∑ m : Fin n,
        if i ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) then maxConvexMass α k * h m else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hik
    · rw [mul_one, hdiff k hik, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    · simp only [mul_zero]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hk_le : (k : ℕ) ≤ i := Nat.le_of_not_lt hik
      have hf : ¬ (i ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ)) := by omega
      simp [hf]
  rw [hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases him : i ≤ (m : ℕ)
  · simp only [him, true_and, ↓reduceIte]
    have hm_sum : (∑ k : Fin (n + 1),
        if (m : ℕ) < (k : ℕ) then maxConvexMass α k * h m else 0) =
        (∑ k : Fin (n + 1), if (m : ℕ) < (k : ℕ) then maxConvexMass α k else 0) * h m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hm_sum, sum_maxConvexMass_tail m, mul_comm]
  · simp only [him, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem maxConvexSLT_partialGainSum_eq_residualMean {n : ℕ} {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsOrderedIntensity α) (i : ℕ) :
    maxConvexSLT h α (partialGainSum h i) =
      (1 - partialGainSum h i) * residualMean h α i := by
  rw [maxConvexSLT_partialGainSum hh hα i, residualMean_mul hh α i]

/-- Piecewise linearity of `maxConvexSLT h α` on each interval `[H_{[i]}, H_{[i+1]}]`
(`revisionV3_black.tex:669-671`). -/
theorem maxConvexSLT_piecewise_linear {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Set.Icc (partialGainSum h i) (partialGainSum h (i + 1))) :
    let θ := (t - partialGainSum h i) / h ⟨i, hi⟩
    0 ≤ θ ∧ θ ≤ 1 ∧ t = (1 - θ) * partialGainSum h i + θ * partialGainSum h (i + 1) ∧
      maxConvexSLT h α t = (1 - θ) * maxConvexSLT h α (partialGainSum h i) +
        θ * maxConvexSLT h α (partialGainSum h (i + 1)) := by
  intro θ
  have hhi_pos : 0 < h ⟨i, hi⟩ := hh.pos ⟨i, hi⟩
  have hstep : partialGainSum h (i + 1) = partialGainSum h i + h ⟨i, hi⟩ :=
    partialGainSum_succ_of_lt h hi
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hhi_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hhi_pos).mpr (by linarith [ht.2, hstep])
  have ht_eq : t = (1 - θ) * partialGainSum h i + θ * partialGainSum h (i + 1) := by
    have hmul : θ * h ⟨i, hi⟩ = t - partialGainSum h i :=
      div_mul_cancel₀ _ hhi_pos.ne'
    rw [hstep]
    linarith
  refine ⟨hθ0, hθ1, ht_eq, ?_⟩
  rw [maxConvexSLT_eq_sum h hα t, maxConvexSLT_eq_sum h hα (partialGainSum h i),
    maxConvexSLT_eq_sum h hα (partialGainSum h (i + 1))]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm := monotone_partialGainSum (fun j ↦ (hh.pos j).le)
  rcases le_or_gt (k : ℕ) i with hki | hki
  · have hk1 : partialGainSum h k ≤ partialGainSum h i := hm hki
    have hk2 : partialGainSum h k ≤ partialGainSum h (i + 1) := hm (hki.trans (Nat.le_succ i))
    have hk_t : partialGainSum h k ≤ t := hk1.trans ht.1
    rw [max_eq_right (sub_nonpos.mpr hk_t), max_eq_right (sub_nonpos.mpr hk1),
      max_eq_right (sub_nonpos.mpr hk2)]
    ring
  · have hki' : i + 1 ≤ (k : ℕ) := Nat.succ_le_of_lt hki
    have hk1 : partialGainSum h i ≤ partialGainSum h k := hm hki.le
    have hk2 : partialGainSum h (i + 1) ≤ partialGainSum h k := hm hki'
    have hk_t : t ≤ partialGainSum h k := ht.2.trans hk2
    rw [max_eq_left (sub_nonneg.mpr hk_t), max_eq_left (sub_nonneg.mpr hk1),
      max_eq_left (sub_nonneg.mpr hk2), ht_eq]
    ring

/-- Convex upper-envelope property (`revisionV3_black.tex:1326-1329, 1427-1430`): any convex
function on `[0, 1]` dominated by `maxConvexSLT h α` at the breakpoints `{H_{[i]}}` is dominated
by `maxConvexSLT h α` everywhere on `[0, 1]`. -/
theorem convexOn_le_maxConvexSLT {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {π : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) π)
    (hpts : ∀ i : ℕ, i ≤ n → π (partialGainSum h i) ≤ maxConvexSLT h α (partialGainSum h i)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, π t ≤ maxConvexSLT h α t := by
  intro t ht
  have hn : 0 < n := hh.pos_dim
  have hex : ∃ i : ℕ, i < n ∧ t ∈ Set.Icc (partialGainSum h i) (partialGainSum h (i + 1)) := by
    have hmem_n : t ≤ partialGainSum h n := by rw [partialGainSum_n hh]; exact ht.2
    let k₀ : ℕ := Nat.find (⟨n, hmem_n⟩ : ∃ k : ℕ, t ≤ partialGainSum h k)
    have hk₀_le : k₀ ≤ n := Nat.find_min' _ hmem_n
    have hk₀_ge : t ≤ partialGainSum h k₀ :=
      Nat.find_spec (⟨n, hmem_n⟩ : ∃ k, t ≤ partialGainSum h k)
    rcases Nat.eq_zero_or_pos k₀ with hk0 | hk0
    · refine ⟨0, hn, ?_, ?_⟩
      · rw [partialGainSum_zero]; exact ht.1
      · have h0' : t ≤ partialGainSum h 0 := by simpa [hk0] using hk₀_ge
        exact h0'.trans (monotone_partialGainSum (fun j ↦ (hh.pos j).le) (Nat.zero_le 1))
    · refine ⟨k₀ - 1, by omega, ?_, ?_⟩
      · have hnot := Nat.find_min (⟨n, hmem_n⟩ : ∃ k : ℕ, t ≤ partialGainSum h k)
          (show k₀ - 1 < Nat.find (⟨n, hmem_n⟩ : ∃ k : ℕ, t ≤ partialGainSum h k) by
            change k₀ - 1 < k₀; omega)
        exact (not_le.mp hnot).le
      · simpa [Nat.sub_add_cancel hk0] using hk₀_ge
  rcases hex with ⟨i, hi, hti⟩
  have hlin := maxConvexSLT_piecewise_linear hh hα hi hti
  set θ := (t - partialGainSum h i) / h ⟨i, hi⟩
  rcases hlin with ⟨hθ0, hθ1, ht_eq, hflt⟩
  have hconv_ineq := hconv.2 (partialGainSum_mem_Icc hh i) (partialGainSum_mem_Icc hh (i + 1))
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hconv_ineq
  rw [← ht_eq] at hconv_ineq
  calc π t ≤ (1 - θ) * π (partialGainSum h i) + θ * π (partialGainSum h (i + 1)) := hconv_ineq
    _ ≤ (1 - θ) * maxConvexSLT h α (partialGainSum h i) +
          θ * maxConvexSLT h α (partialGainSum h (i + 1)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hpts i hi.le) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (hpts (i + 1) hi) hθ0)
    _ = maxConvexSLT h α t := hflt.symm

/-- Explicit comonotonic `(h, α)`-decomposability of the maximally convex distribution
(`Prob:MCD`, `revisionV3_black.tex:676-702`). -/
theorem prop_mcd {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h) (hα : IsOrderedIntensity α) :
    IsComonotoneDecomposable h α (maxConvexMeasure h α) := by
  let Sbar := maxConvexMeasure h α
  have hSbar : IsUnitSupportLaw Sbar := isUnitSupportLaw_maxConvexMeasure hh hα
  have hSbar_prop := prop_quantile hSbar
  let φ : Fin n → ℝ → ℝ := fun k u ↦ basisBump h k (Sbar.quantile u)
  have hφ_prop : ∀ k : Fin n, IsUnitSupportLaw ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map (φ k)) ∧
      ∀ p ∈ Set.Ioc (0 : ℝ) 1,
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map (φ k)).quantile p = φ k p := by
    intro k
    refine quantile_eq_of_map_leftContinuous ?_ ?_ ?_
    · intro p hp q hq hpq
      exact monotone_basisBump hh k (hSbar.monotoneOn_quantile_Ioc hp hq hpq)
    · intro p hp
      exact (continuous_basisBump h k).continuousAt.comp_continuousWithinAt
        (hSbar.continuousWithinAt_Iio_quantile_Ioc hp)
    · intro p _
      exact basisBump_mem_Icc hh k _
  let marginals : Fin n → Measure ℝ := fun k ↦ (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (φ k)
  rw [isComonotoneDecomposable_iff]
  refine ⟨marginals, fun k ↦ ⟨(hφ_prop k).1, ?_⟩, ?_⟩
  · have hmeas : AEMeasurable (φ k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Ioc fun p hp q hq hpq ↦
        monotone_basisBump hh k (hSbar.monotoneOn_quantile_Ioc hp hq hpq)
    dsimp only [marginals]
    rw [integral_map (f := fun x : ℝ ↦ x) hmeas aestronglyMeasurable_id]
    have hcomp : ∫ p in Set.Ioc (0 : ℝ) 1, φ k p =
        ∫ s, basisBump h k s ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).map Sbar.quantile) := by
      have hm_q : AEMeasurable Sbar.quantile (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        (Measure.measurable_quantile Sbar).aemeasurable
      rw [integral_map hm_q (continuous_basisBump h k).aestronglyMeasurable]
    rw [hcomp, hSbar_prop.1, integral_basisBump_maxConvexMeasure hh hα k]
  · have hres : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    dsimp only [Sbar] at hSbar_prop
    rw [← hSbar_prop.1, ← hres]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Ioc : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have hq_mem : Sbar.quantile u ∈ Set.Icc (0 : ℝ) 1 := hSbar.quantile_mem_Icc hu_Ioc
    have heq : ∑ k : Fin n, h k * (marginals k).quantile u = ∑ k : Fin n, h k * φ k u := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hφ_prop k).2 u hu_Ioc]
    rw [heq]
    exact (sum_mul_basisBump hh hq_mem).symm

end Papers.arxiv_2111_11637

end
