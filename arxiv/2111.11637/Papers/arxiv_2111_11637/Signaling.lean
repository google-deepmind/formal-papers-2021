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

public import Papers.arxiv_2111_11637.Decomposition

/-!
# Iterative Greedy Signaling Algorithm and Threshold Properties

This module formalizes Section VII (`Algorithm:iteration`) and the threshold uniqueness and
monotonicity lemmas of Appendix E (`app:Partition`) of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `iterGreedyRemainder`, `iterGreedySignal`: iterative greedy decomposition (`Algorithm:iteration`)
* `continuous_iterGreedyRemainder`, `monotone_iterGreedyRemainder`, `iterGreedyRemainder_mem_Icc`:
  regularity and `[0, 1]` bounds of iterative remainders `R_k(s)`
* `continuous_iterGreedySignal`, `monotone_iterGreedySignal`, `iterGreedySignal_mem_Icc`,
  `sum_mul_iterGreedySignal_eq`: regularity, comonotonicity, and sum reconstruction
  `∑ k, h_k x_k = s`
* `algorithm_iteration_decomposable`, `exists_iterGreedy_thresholds`: comonotonic equal-cost
  realization and existence of `eq:145` thresholds
* `appE_lemma1_stopLoss_unique`, `appE_lemma2_monotone_thresholds`: Appendix E uniqueness and
  monotonicity of iterative thresholds

## Source correspondence

* Section VII (`sec: signaling`, `Algorithm:iteration`, lines 1501-1525) of
  `revisionV3_black.tex` (`arXiv:2111.11637v2`)
* Appendix E (`app:Partition`, Lemma 1 and Lemma 2, lines 2026-2088) of `revisionV3_black.tex`

## Formalization notes

None for `Algorithm:iteration` or the Appendix E threshold lemmas (see `PartitionSignaling.lean` and
`README.md#formalization-notes` for Proposition `Prop:Partition`).
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ### Iterative Greedy Decomposition (`Algorithm:iteration`, lines 1508-1519) -/

/-- Iterative greedy remainder map `R_k(s)` satisfying `R_n(s) = s` and
`R_k(s) = φ(R_{k+1}(s); v_k, h_k)` for `k < n`
(`Algorithm:iteration`, `revisionV3_black.tex:1508-1519`). -/
noncomputable def iterGreedyRemainder {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : k < n then
    greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩) (iterGreedyRemainder h v (k + 1) s)
  else s
termination_by n - k

lemma iterGreedyRemainder_def {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) (s : ℝ) :
    iterGreedyRemainder h v k s =
      if hk : k < n then
        greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩) (iterGreedyRemainder h v (k + 1) s)
      else s := by
  rw [iterGreedyRemainder]

lemma iterGreedyRemainder_of_ge {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) (s : ℝ) :
    iterGreedyRemainder h v k s = s := by
  rw [iterGreedyRemainder_def]
  simp [hk.not_gt]

lemma iterGreedyRemainder_lt {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : k < n) (s : ℝ) :
    iterGreedyRemainder h v k s =
      greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩) (iterGreedyRemainder h v (k + 1) s) := by
  rw [iterGreedyRemainder_def]
  simp [hk]

private lemma iterGreedyRemainder_congr_of_ge {n : ℕ} (h : Fin n → ℝ) {v₁ v₂ : Fin n → ℝ}
    {k : ℕ} (hv : ∀ j : Fin n, k ≤ j.1 → v₁ j = v₂ j) (s : ℝ) :
    iterGreedyRemainder h v₁ k s = iterGreedyRemainder h v₂ k s := by
  by_cases hk : k < n
  · rw [iterGreedyRemainder_lt h v₁ hk, iterGreedyRemainder_lt h v₂ hk, hv ⟨k, hk⟩ le_rfl,
      iterGreedyRemainder_congr_of_ge h (fun j hj ↦ hv j (Nat.le_of_succ_le hj)) s]
  · rw [iterGreedyRemainder_of_ge h v₁ (Nat.le_of_not_lt hk),
      iterGreedyRemainder_of_ge h v₂ (Nat.le_of_not_lt hk)]
termination_by n - k

/-- Iterative greedy channel input `x_k^c(s) = (R_{k+1}(s) - R_k(s)) / h_k` for `k < n`
(`Algorithm:iteration`, `revisionV3_black.tex:1512-1518`). -/
noncomputable def iterGreedySignal {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : k < n then
    (iterGreedyRemainder h v (k + 1) s - iterGreedyRemainder h v k s) / h ⟨k, hk⟩
  else 0

lemma iterGreedySignal_def {n : ℕ} (h v : Fin n → ℝ) (k : ℕ) (s : ℝ) :
    iterGreedySignal h v k s =
      if hk : k < n then
        (iterGreedyRemainder h v (k + 1) s - iterGreedyRemainder h v k s) / h ⟨k, hk⟩
      else 0 := by
  rw [iterGreedySignal]

lemma iterGreedySignal_lt {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : k < n) (s : ℝ) :
    iterGreedySignal h v k s =
      (iterGreedyRemainder h v (k + 1) s - iterGreedyRemainder h v k s) / h ⟨k, hk⟩ := by
  simp [iterGreedySignal_def, hk]

lemma iterGreedySignal_of_ge {n : ℕ} (h v : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) (s : ℝ) :
    iterGreedySignal h v k s = 0 := by
  simp [iterGreedySignal_def, hk.not_gt]

/-- Continuity of `iterGreedyRemainder h v k` when `0 ≤ h`. -/
theorem continuous_iterGreedyRemainder {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 ≤ h j)
    (v : Fin n → ℝ) (k : ℕ) : Continuous (iterGreedyRemainder h v k) := by
  by_cases hk : k < n
  · rw [show iterGreedyRemainder h v k = fun s ↦ greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩)
        (iterGreedyRemainder h v (k + 1) s) from funext (iterGreedyRemainder_lt h v hk)]
    exact (continuous_greedyMap (hh ⟨k, hk⟩)).comp (continuous_iterGreedyRemainder hh v (k + 1))
  · rw [show iterGreedyRemainder h v k = id from
        funext (iterGreedyRemainder_of_ge h v (Nat.le_of_not_lt hk))]
    exact continuous_id
termination_by n - k

/-- Monotonicity of `iterGreedyRemainder h v k` when `0 ≤ h`. -/
theorem monotone_iterGreedyRemainder {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 ≤ h j)
    (v : Fin n → ℝ) (k : ℕ) : Monotone (iterGreedyRemainder h v k) := by
  by_cases hk : k < n
  · intro s₁ s₂ hs
    rw [iterGreedyRemainder_lt h v hk, iterGreedyRemainder_lt h v hk]
    exact monotone_greedyMap (hh ⟨k, hk⟩) (monotone_iterGreedyRemainder hh v (k + 1) hs)
  · intro s₁ s₂ hs
    rw [iterGreedyRemainder_of_ge h v (Nat.le_of_not_lt hk),
      iterGreedyRemainder_of_ge h v (Nat.le_of_not_lt hk)]
    exact hs
termination_by n - k

/-- Support bound `0 ≤ R_k(s) ≤ H_{[k]}` for `s ∈ [0, 1]` and `v_j ∈ [0, H_{[j]}]`. -/
theorem iterGreedyRemainder_mem_Icc {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    iterGreedyRemainder h v k s ∈ Set.Icc (0 : ℝ) (partialGainSum h k) := by
  by_cases hk : k < n
  · have ih := iterGreedyRemainder_mem_Icc hh hv (k + 1) hs
    rw [iterGreedyRemainder_lt h v hk]
    exact ⟨(greedyMap_mem_Icc_of_nonneg (hv ⟨k, hk⟩).1 (hh.pos ⟨k, hk⟩).le ih.1).1,
      greedyMap_le_of_le (hh.pos ⟨k, hk⟩).le (hv ⟨k, hk⟩).2
        (ih.2.trans_eq (partialGainSum_succ_of_lt h hk))⟩
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    rwa [iterGreedyRemainder_of_ge h v hge, partialGainSum_eq_one_of_ge hh hge]
termination_by n - k

/-- At `k = 0`, `iterGreedyRemainder h v 0 s = 0` for `s ∈ [0, 1]` and `v_j ∈ [0, H_{[j]}]`. -/
theorem iterGreedyRemainder_zero_eq_zero {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : iterGreedyRemainder h v 0 s = 0 := by
  have hm := iterGreedyRemainder_mem_Icc hh hv 0 hs
  rw [partialGainSum_zero] at hm
  exact le_antisymm hm.2 hm.1

/-- Continuity of `iterGreedySignal h v k` for gain vectors `h`. -/
theorem continuous_iterGreedySignal {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (v : Fin n → ℝ) (k : ℕ) : Continuous (iterGreedySignal h v k) := by
  by_cases hk : k < n
  · have heq : iterGreedySignal h v k = fun s ↦ (iterGreedyRemainder h v (k + 1) s -
        greedyMap (v ⟨k, hk⟩) (h ⟨k, hk⟩) (iterGreedyRemainder h v (k + 1) s)) / h ⟨k, hk⟩ := by
      ext s; rw [iterGreedySignal_lt h v hk, iterGreedyRemainder_lt h v hk]
    rw [heq]
    exact (continuous_sub_greedyMap_div (hh.pos ⟨k, hk⟩)).comp
      (continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v (k + 1))
  · rw [show iterGreedySignal h v k = fun _ ↦ 0 from
      funext (iterGreedySignal_of_ge h v (Nat.le_of_not_lt hk))]
    exact continuous_const

/-- Monotonicity of `iterGreedySignal h v k` for gain vectors `h`. -/
theorem monotone_iterGreedySignal {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (v : Fin n → ℝ) (k : ℕ) : Monotone (iterGreedySignal h v k) := by
  by_cases hk : k < n
  · intro s₁ s₂ hs
    rw [iterGreedySignal_lt h v hk, iterGreedySignal_lt h v hk,
      iterGreedyRemainder_lt h v hk, iterGreedyRemainder_lt h v hk]
    exact monotone_sub_greedyMap_div (hh.pos ⟨k, hk⟩)
      (monotone_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v (k + 1) hs)
  · intro s₁ s₂ _
    rw [iterGreedySignal_of_ge h v (Nat.le_of_not_lt hk),
      iterGreedySignal_of_ge h v (Nat.le_of_not_lt hk)]

/-- Pointwise `[0, 1]` range of `iterGreedySignal h v k s`. -/
theorem iterGreedySignal_mem_Icc {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (v : Fin n → ℝ) (k : ℕ) (s : ℝ) : iterGreedySignal h v k s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hk : k < n
  · rw [iterGreedySignal_lt h v hk, iterGreedyRemainder_lt h v hk]
    exact sub_greedyMap_div_mem_Icc (hh.pos ⟨k, hk⟩) _
  · rw [iterGreedySignal_of_ge h v (Nat.le_of_not_lt hk)]
    exact ⟨le_rfl, zero_le_one⟩

/-- Telescoping reconstruction `∑ k, h_k x_k^c(s) = s` on `[0, 1]`. -/
theorem sum_mul_iterGreedySignal_eq {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin n, h k * iterGreedySignal h v k.1 s = s := by
  have hterm : ∀ k : Fin n, h k * iterGreedySignal h v k.1 s =
      iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s := fun k ↦ by
    rw [iterGreedySignal_lt h v k.isLt, mul_div_cancel₀ _ (hh.pos k).ne']
  simp_rw [hterm]
  have htel : ∀ m : ℕ, m ≤ n →
      ∑ k : Fin n, (if k.1 < m then
        iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s else 0) =
        iterGreedyRemainder h v m s - iterGreedyRemainder h v 0 s := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsingle : (∑ k : Fin n, if k.1 = m then
          iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s else 0) =
          iterGreedyRemainder h v (m + 1) s - iterGreedyRemainder h v m s := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ m := fun heq ↦ hb (Fin.ext heq)
          simp [hne]
        · simp
      have hadd : (∑ k : Fin n, if k.1 < m + 1 then
          iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s else 0) =
          (∑ k : Fin n, if k.1 < m then
            iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s else 0) +
          (∑ k : Fin n, if k.1 = m then
            iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1 : k.1 < m <;> by_cases h2 : k.1 = m <;> simp [h1, h2] <;> omega
      rw [hadd, ih (Nat.le_of_succ_le hm), hsingle]
      ring
  have hfull := htel n le_rfl
  simp only [Fin.isLt, ↓reduceIte] at hfull
  rw [hfull, iterGreedyRemainder_of_ge h v le_rfl, iterGreedyRemainder_zero_eq_zero hh hv hs,
    sub_zero]

private lemma isUnitSupportLaw_iterGreedyRemainder {n : ℕ} {h v : Fin n → ℝ}
    (hh : IsGainVector h) (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) (k : ℕ) :
    IsUnitSupportLaw (ν.map (iterGreedyRemainder h v k)) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hc := continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v k
  refine isUnitSupportLaw_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance,
      (ae_map_iff hc.measurable.aemeasurable measurableSet_Icc).mpr ?_⟩
  filter_upwards [hν.ae_mem_Icc] with s hs
  have hm := iterGreedyRemainder_mem_Icc hh hv k hs
  exact ⟨hm.1, hm.2.trans (partialGainSum_le_one hh k)⟩

private lemma integrable_iterGreedyRemainder {n : ℕ} {h v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1)) {ν : Measure ℝ}
    (hν : IsUnitSupportLaw ν) (k : ℕ) : Integrable (iterGreedyRemainder h v k) ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hc := continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v k
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [hν.ae_mem_Icc] with s hs
  have hm := iterGreedyRemainder_mem_Icc hh hv k hs
  rw [Real.norm_of_nonneg hm.1]
  exact hm.2.trans (partialGainSum_le_one hh k)

/-- One-step `prop_slt` characterization and mean formula for `iterGreedyRemainder` when `v_k`
solves `eq:145` (`revisionV3_black.tex:1374-1386, 1508-1522`). -/
theorem iterGreedyRemainder_step_slt {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) (k : Fin n) :
    let Rnext := ν.map (iterGreedyRemainder h v (k.1 + 1))
    let Rk := ν.map (iterGreedyRemainder h v k.1)
    Rk = Rnext.map (greedyMap (v k) (h k)) ∧
      (∀ t : ℝ, stopLossIntegral Rk t =
        if t ≤ v k then stopLossIntegral Rnext t - stopLossIntegral Rnext (v k) +
          stopLossIntegral Rnext (v k + h k)
        else stopLossIntegral Rnext (t + h k)) ∧
      (stopLossIntegral Rnext (v k) - stopLossIntegral Rnext (v k + h k) = h k * α k →
        (∀ t : ℝ, stopLossIntegral Rk t =
          if t ≤ v k then stopLossIntegral Rnext t - h k * α k
          else stopLossIntegral Rnext (t + h k)) ∧
          ∫ s, iterGreedySignal h v k.1 s ∂ν = α k) := by
  intro Rnext Rk
  have hc_next := continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v (k.1 + 1)
  have hc_g := continuous_greedyMap (v := v k) (hh.pos k).le
  have hmap : Rk = Rnext.map (greedyMap (v k) (h k)) := by
    dsimp only [Rk, Rnext]
    rw [Measure.map_map hc_g.measurable hc_next.measurable]
    congr 1; ext s; exact iterGreedyRemainder_lt h v k.isLt s
  have hRnext := isUnitSupportLaw_iterGreedyRemainder hh hv hν (k.1 + 1)
  have hv1 : v k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hv k).1, (hv k).2.trans (partialGainSum_le_one hh k.1)⟩
  have hz1 : h k ∈ Set.Icc (0 : ℝ) (1 - v k) := by
    have := partialGainSum_succ_of_lt h k.isLt
    have := partialGainSum_le_one hh (k.1 + 1)
    exact ⟨(hh.pos k).le, by linarith [(hv k).2]⟩
  have hslt := prop_slt hRnext hv1 hz1
  rw [← hmap] at hslt
  refine ⟨hmap, hslt.2.2, fun heq ↦ ⟨fun t ↦ ?_, ?_⟩⟩
  · rw [hslt.2.2 t]; split_ifs <;> linarith
  · have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hc_k := continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v k.1
    have hfn : iterGreedySignal h v k.1 =
        fun s ↦ (iterGreedyRemainder h v (k.1 + 1) s - iterGreedyRemainder h v k.1 s) / h k :=
      funext (iterGreedySignal_lt h v k.isLt)
    rw [hfn, integral_div, integral_sub (integrable_iterGreedyRemainder hh hv hν (k.1 + 1))
      (integrable_iterGreedyRemainder hh hv hν k.1)]
    have hm1 : ∫ s, iterGreedyRemainder h v (k.1 + 1) s ∂ν = stopLossIntegral Rnext 0 := by
      rw [stopLossIntegral_zero hRnext]
      exact (integral_map (f := fun x : ℝ ↦ x) hc_next.measurable.aemeasurable
        aestronglyMeasurable_id).symm
    have hm2 : ∫ s, iterGreedyRemainder h v k.1 s ∂ν = stopLossIntegral Rk 0 := by
      rw [stopLossIntegral_zero hslt.1]
      exact (integral_map (f := fun x : ℝ ↦ x) hc_k.measurable.aemeasurable
        aestronglyMeasurable_id).symm
    have hs0 := hslt.2.2 0
    simp only [(hv k).1, ↓reduceIte] at hs0
    rw [hm1, hm2, hs0, show stopLossIntegral Rnext 0 - (stopLossIntegral Rnext 0 -
      stopLossIntegral Rnext (v k) + stopLossIntegral Rnext (v k + h k)) = h k * α k by linarith,
      mul_div_cancel_left₀ _ (hh.pos k).ne']

/-- When `v : Fin n → ℝ` solves `eq:145` for every `k : Fin n`, `Algorithm:iteration` outputs a
comonotonic equal-cost feasible law `μ` decomposing `ν`. -/
theorem algorithm_iteration_decomposable {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hv : ∀ j : Fin n, v j ∈ Set.Icc (0 : ℝ) (partialGainSum h j.1))
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (heq : ∀ k : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) :
    let φ : ℝ → Fin n → ℝ := fun s k ↦ iterGreedySignal h v k.1 s
    let μ : Measure (Fin n → ℝ) := ν.map φ
    IsComonotonicLaw μ ∧ IsEqualCostLaw α μ ∧ μ.map (fun w ↦ ∑ k, h k * w k) = ν := by
  intro φ μ
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hφ_cont : Continuous φ :=
    continuous_pi fun (k : Fin n) ↦ continuous_iterGreedySignal hh v k.1
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hcomon : IsComonotonicLaw μ := isComonotonicLaw_map_of_monotoneOn (D := Set.univ) (by simp)
    hφ_meas.aemeasurable fun k s₁ _ s₂ _ hs ↦ monotone_iterGreedySignal hh v k.1 hs
  have hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hφ_meas.aemeasurable ?_).mpr
      (Eventually.of_forall fun s k ↦ iterGreedySignal_mem_Icc hh v k.1 s)
    have hset : {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
        Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [hset]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmean : ∀ k : Fin n, ∫ x, x k ∂μ = α k := fun k ↦ by
    rw [integral_map hφ_meas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
    exact ((iterGreedyRemainder_step_slt hh hv hν k).2.2 (heq k)).2
  have hdot : Measurable (fun w : Fin n → ℝ ↦ ∑ k, h k * w k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hpush : μ.map (fun w ↦ ∑ k, h k * w k) = ν := by
    dsimp only [μ]
    have hcomp : ((fun w : Fin n → ℝ ↦ ∑ k, h k * w k) ∘ φ) =ᵐ[ν] id :=
      hν.ae_mem_Icc.mono fun s hs ↦ sum_mul_iterGreedySignal_eq hh hv hs
    rw [Measure.map_map hdot hφ_meas, Measure.map_congr hcomp, Measure.map_id]
  exact ⟨hcomon, isEqualCostLaw_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance, hsupp, hmean⟩,
    hpush⟩

private lemma sum_fin_lt_succ_split {n : ℕ} (f : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    (∑ k : Fin n, if k.1 < m + 1 then f k else 0) =
      (∑ k : Fin n, if k.1 < m then f k else 0) + f ⟨m, hm⟩ := by
  have hs : (∑ k : Fin n, if k.1 = m then f k else 0) = f ⟨m, hm⟩ := by
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ m := fun heq ↦ hb (Fin.ext heq)
      simp [hne]
    · simp
  rw [← hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : k.1 < m <;> by_cases h2 : k.1 = m <;> simp [h1, h2] <;> omega

private lemma integral_id_of_isDecomposable {n : ℕ} {h α : Fin n → ℝ} (_hh : IsGainVector h)
    {ν : Measure ℝ} (hdec : IsDecomposable h α ν) :
    ∫ s, s ∂ν = ∑ k : Fin n, h k * α k := by
  rcases isDecomposable_iff.mp hdec with ⟨μ, hμ, rfl⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdot : Measurable fun w : Fin n → ℝ ↦ ∑ k, h k * w k :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hc : ∀ k : Fin n, Integrable (fun w : Fin n → ℝ ↦ w k) μ := fun k ↦
    Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 <|
      hμ.ae_mem_Icc.mono fun w hw ↦ by rw [Real.norm_of_nonneg (hw k).1]; exact (hw k).2
  rw [integral_map (f := fun s : ℝ ↦ s) hdot.aemeasurable aestronglyMeasurable_id,
    integral_finsetSum _ fun k _ ↦ (hc k).const_mul (h k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, hμ.integral_eq k]

/-- Existence of a threshold vector `v : Fin n → ℝ` with `v k ∈ [0, H_{[k]}]` solving `eq:145`
at every coordinate `k : Fin n` for any `(h, α)`-decomposable law `ν`. -/
theorem exists_iterGreedy_thresholds {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {ν : Measure ℝ} (hdec : IsDecomposable h α ν) :
    ∃ v : Fin n → ℝ,
      (∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧
      ∀ k : Fin n,
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
          stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
          h k * α k := by
  have hν : IsUnitSupportLaw ν := (lemma_necessary hh hα.isIntensityVector hdec).1
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmean := integral_id_of_isDecomposable hh hdec
  have hcx : ConvexOrder ν (maxConvexMeasure h α) :=
    ((thm_main hh hα hν hmean).out 1 3).mp hdec
  have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ v : Fin n → ℝ,
        (∀ k : Fin n, m ≤ k.1 → v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1)) ∧
        (∀ k : Fin n, m ≤ k.1 →
          stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
            stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) =
            h k * α k) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          iterGreedyRemainder h v m s ∈ Set.Icc 0 (partialGainSum h m)) ∧
        (∫ s, iterGreedyRemainder h v m s ∂ν =
          ∑ k : Fin n, if k.1 < m then h k * α k else 0) ∧
        ConvexOrder (ν.map (iterGreedyRemainder h v m))
          (maxConvexMeasure h (truncIntensity α m)) := by
    intro m hm1 hmn
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    induction d generalizing m with
    | zero =>
      have hm_eq : m = n := by omega
      have heq : iterGreedyRemainder h (fun _ ↦ 0) m = id :=
        funext (iterGreedyRemainder_of_ge h _ hm_eq.symm.le)
      refine ⟨fun _ ↦ 0, fun k hk ↦ absurd (hm_eq ▸ k.isLt) (Nat.not_lt_of_ge hk),
        fun k hk ↦ absurd (hm_eq ▸ k.isLt) (Nat.not_lt_of_ge hk), fun s hs ↦ ?_, ?_, ?_⟩
      · rwa [iterGreedyRemainder_of_ge h _ hm_eq.symm.le, hm_eq, partialGainSum_n hh]
      · rw [heq]; change ∫ s, s ∂ν = _; rw [hmean, hm_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
      · have ht : truncIntensity α m = α := by ext k; simp [truncIntensity_apply, hm_eq]
        rw [heq, ht, Measure.map_id]; exact hcx
    | succ d ih =>
      have hmi : m < n := by omega
      obtain ⟨v', hv'_mem, hv'_eq, hr'_Icc, hr'_mean, hr'_cx⟩ :=
        ih (m + 1) (by omega) (by omega) (by omega)
      let R' := ν.map (iterGreedyRemainder h v' (m + 1))
      have hc' := continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v' (m + 1)
      have hR'_prob : IsProbabilityMeasure R' :=
        (Measure.isProbabilityMeasure_map_iff hc'.measurable.aemeasurable).mpr inferInstance
      have hR'_supp : IsProbabilityMeasure R' ∧
          ∀ᵐ x ∂R', x ∈ Set.Icc (0 : ℝ) (partialGainSum h (m + 1)) :=
        ⟨hR'_prob, (ae_map_iff hc'.measurable.aemeasurable measurableSet_Icc).mpr
          (hν.ae_mem_Icc.mono fun s hs ↦ hr'_Icc s hs)⟩
      obtain ⟨v_m, hv_m_mem, _, _, hR_mean, hR_cx⟩ :=
        greedy_decomp_step hh hα hm1 hmi hR'_supp hr'_cx
      let v : Fin n → ℝ := fun k ↦ if k.1 = m then v_m else v' k
      have hcongr : ∀ s, iterGreedyRemainder h v (m + 1) s =
          iterGreedyRemainder h v' (m + 1) s :=
        iterGreedyRemainder_congr_of_ge h fun j hj ↦ by simp [v, show j.1 ≠ m by omega]
      have hR_eq : ν.map (iterGreedyRemainder h v (m + 1)) = R' := by
        dsimp only [R']; congr 1; exact funext hcongr
      have hc_g := continuous_greedyMap (v := v_m) (hh.pos ⟨m, hmi⟩).le
      have hR_map : ν.map (iterGreedyRemainder h v m) =
          R'.map (greedyMap v_m (h ⟨m, hmi⟩)) := by
        rw [← hR_eq, Measure.map_map hc_g.measurable
          (continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v (m + 1)).measurable]
        congr 1; ext s; rw [iterGreedyRemainder_lt h v hmi, show v ⟨m, hmi⟩ = v_m by simp [v]]; rfl
      have hR'_unit : IsUnitSupportLaw R' := isUnitSupportLaw_iff.mpr ⟨hR'_prob,
        hR'_supp.2.mono fun _ hx ↦ ⟨hx.1, hx.2.trans (partialGainSum_le_one hh (m + 1))⟩⟩
      have heq_m : stopLossIntegral R' v_m - stopLossIntegral R' (v_m + h ⟨m, hmi⟩) =
          h ⟨m, hmi⟩ * α ⟨m, hmi⟩ := by
        have := partialGainSum_succ_of_lt h hmi
        have := partialGainSum_le_one hh (m + 1)
        have hg := integral_greedyMap hR'_unit
          ⟨hv_m_mem.1, hv_m_mem.2.trans (partialGainSum_le_one hh m)⟩
          ⟨(hh.pos ⟨m, hmi⟩).le, by linarith [hv_m_mem.2]⟩
        have hm1_eq : ∫ x, x ∂R' = ∑ k : Fin n, if k.1 < m + 1 then h k * α k else 0 := by
          dsimp only [R']
          rw [integral_map (f := fun x : ℝ ↦ x) hc'.measurable.aemeasurable
            aestronglyMeasurable_id, hr'_mean]
        have hm2_eq : ∫ x, greedyMap v_m (h ⟨m, hmi⟩) x ∂R' =
            ∑ k : Fin n, if k.1 < m then h k * α k else 0 := by
          rw [← integral_map (f := fun x : ℝ ↦ x) hc_g.measurable.aemeasurable
            aestronglyMeasurable_id]
          exact hR_mean
        rw [hm2_eq, stopLossIntegral_zero hR'_unit, hm1_eq,
          sum_fin_lt_succ_split (fun k ↦ h k * α k) hmi] at hg
        linarith
      refine ⟨v, fun k hk ↦ ?_, fun k hk ↦ ?_, fun s hs ↦ ?_, ?_, ?_⟩
      · dsimp only [v]; split_ifs with hkm
        · exact hkm ▸ hv_m_mem
        · exact hv'_mem k (by omega)
      · rcases eq_or_lt_of_le hk with hkm | hmk
        · rw [show k = ⟨m, hmi⟩ from Fin.ext hkm.symm,
            show v ⟨m, hmi⟩ = v_m by simp [v], hR_eq]
          exact heq_m
        · have hcongr_k : ∀ s, iterGreedyRemainder h v (k.1 + 1) s =
              iterGreedyRemainder h v' (k.1 + 1) s :=
            iterGreedyRemainder_congr_of_ge h (k := k.1 + 1)
              fun j hj ↦ by simp [v, show j.1 ≠ m by omega]
          rw [show v k = v' k by simp [v, hmk.ne'],
            show ν.map (iterGreedyRemainder h v (k.1 + 1)) =
              ν.map (iterGreedyRemainder h v' (k.1 + 1)) by congr 1; exact funext hcongr_k]
          exact hv'_eq k hmk
      · rw [iterGreedyRemainder_lt h v hmi, hcongr s, show v ⟨m, hmi⟩ = v_m by simp [v]]
        have hm' := hr'_Icc s hs
        exact ⟨(greedyMap_mem_Icc_of_nonneg hv_m_mem.1 (hh.pos ⟨m, hmi⟩).le hm'.1).1,
          greedyMap_le_of_le (hh.pos ⟨m, hmi⟩).le hv_m_mem.2
            (hm'.2.trans_eq (partialGainSum_succ_of_lt h hmi))⟩
      · rw [← integral_map (f := fun x : ℝ ↦ x)
          (continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v m).measurable.aemeasurable
          aestronglyMeasurable_id, hR_map]
        exact hR_mean
      · rw [hR_map]; exact hR_cx
  obtain ⟨v, hv_mem, hv_eq, hr1_Icc, hr1_mean, _⟩ := hrec 1 le_rfl hh.pos_dim
  let hn := hh.pos_dim
  let v₀ : Fin n → ℝ := fun k ↦ if k.1 = 0 then 0 else v k
  have hv₀_mem : ∀ k : Fin n, v₀ k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1) := fun k ↦ by
    dsimp only [v₀]; split_ifs with hk0
    · rw [hk0, partialGainSum_zero]; exact ⟨le_rfl, le_rfl⟩
    · exact hv_mem k (Nat.pos_of_ne_zero hk0)
  refine ⟨v₀, hv₀_mem, fun k ↦ ?_⟩
  have hcongr1 : ∀ s, iterGreedyRemainder h v₀ 1 s = iterGreedyRemainder h v 1 s :=
    iterGreedyRemainder_congr_of_ge h fun j hj ↦ by simp [v₀, show j.1 ≠ 0 by omega]
  by_cases hk0 : k.1 = 0
  · let R₁ := ν.map (iterGreedyRemainder h v 1)
    have hc1 := continuous_iterGreedyRemainder (fun j ↦ (hh.pos j).le) v 1
    have hR₁_unit : IsUnitSupportLaw R₁ := isUnitSupportLaw_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hc1.measurable.aemeasurable).mpr inferInstance,
        (ae_map_iff hc1.measurable.aemeasurable measurableSet_Icc).mpr
          (hν.ae_mem_Icc.mono fun s hs ↦ ⟨(hr1_Icc s hs).1,
            (hr1_Icc s hs).2.trans (partialGainSum_le_one hh 1)⟩)⟩
    have hR₁_top : stopLossIntegral R₁ (h ⟨0, hn⟩) = 0 := by
      refine stopLossIntegral_eq_zero_of_ae_le hR₁_unit
        ((ae_map_iff hc1.measurable.aemeasurable measurableSet_Iic).mpr
          (hν.ae_mem_Icc.mono fun s hs ↦ (hr1_Icc s hs).2.trans_eq
            (by rw [partialGainSum_succ_of_lt h hn, partialGainSum_zero, zero_add])))
    have hR₁_zero : stopLossIntegral R₁ 0 = h ⟨0, hn⟩ * α ⟨0, hn⟩ := by
      rw [stopLossIntegral_zero hR₁_unit]
      dsimp only [R₁]
      rw [integral_map (f := fun x : ℝ ↦ x) hc1.measurable.aemeasurable aestronglyMeasurable_id,
        hr1_mean, sum_fin_lt_succ_split (fun j ↦ h j * α j) hn]
      simp
    rw [show k = ⟨0, hn⟩ from Fin.ext hk0, show v₀ ⟨0, hn⟩ = 0 by simp [v₀],
      show ν.map (iterGreedyRemainder h v₀ 1) = R₁ by
        dsimp only [R₁]; congr 1; exact funext hcongr1,
      zero_add, hR₁_zero, hR₁_top, sub_zero]
  · have hcongrk : ∀ s, iterGreedyRemainder h v₀ (k.1 + 1) s =
        iterGreedyRemainder h v (k.1 + 1) s :=
      iterGreedyRemainder_congr_of_ge h (k := k.1 + 1)
        fun j hj ↦ by simp [v₀, show j.1 ≠ 0 by omega]
    rw [show v₀ k = v k by simp [v₀, hk0],
      show ν.map (iterGreedyRemainder h v₀ (k.1 + 1)) =
        ν.map (iterGreedyRemainder h v (k.1 + 1)) by congr 1; exact funext hcongrk]
    exact hv_eq k (Nat.pos_of_ne_zero hk0)

/-! ### Appendix E Lemmas 1–2 (`app:Partition`, lines 2028-2088) -/

private lemma stopLossIntegral_sub_eq (ν : Measure ℝ) (t₁ t₂ : ℝ) :
    stopLossIntegral ν t₁ - stopLossIntegral ν t₂ = ∫ x in t₁..t₂, (1 - cdf ν x) := by
  have hanti : Antitone (fun x ↦ 1 - cdf ν x) := fun _ _ hab ↦
    sub_le_sub_left (monotone_cdf ν hab) 1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hanti.intervalIntegrable (a := t₁) (b := t₂))
    (hanti.intervalIntegrable (a := t₂) (b := 1))
  rw [← stopLossIntegral_def ν t₁, ← stopLossIntegral_def ν t₂] at hadj
  linarith

private lemma antitone_stopLossIntegral_sub (ν : Measure ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Antitone (fun t ↦ stopLossIntegral ν t - stopLossIntegral ν (t + z)) := fun t₁ t₂ ht ↦ by
  dsimp only
  have hc1 : ∫ x in t₁..(t₁ + z), (1 - cdf ν x) = ∫ u in 0..z, (1 - cdf ν (u + t₁)) := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ 1 - cdf ν x) t₁,
      zero_add, add_comm t₁ z]
  have hc2 : ∫ x in t₂..(t₂ + z), (1 - cdf ν x) = ∫ u in 0..z, (1 - cdf ν (u + t₂)) := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ 1 - cdf ν x) t₂,
      zero_add, add_comm t₂ z]
  rw [stopLossIntegral_sub_eq ν t₁ (t₁ + z), stopLossIntegral_sub_eq ν t₂ (t₂ + z), hc1, hc2]
  have hanti1 : Antitone (fun u ↦ 1 - cdf ν (u + t₁)) := fun _ _ hab ↦
    sub_le_sub_left (monotone_cdf ν (add_le_add_left hab t₁)) 1
  have hanti2 : Antitone (fun u ↦ 1 - cdf ν (u + t₂)) := fun _ _ hab ↦
    sub_le_sub_left (monotone_cdf ν (add_le_add_left hab t₂)) 1
  exact intervalIntegral.integral_mono_on hz hanti2.intervalIntegrable hanti1.intervalIntegrable
    fun u _ ↦ sub_le_sub_left (monotone_cdf ν (add_le_add_right ht u)) 1

private lemma stopLossIntegral_avg_bounds (ξ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    1 - cdf ξ b ≤ (stopLossIntegral ξ a - stopLossIntegral ξ b) / (b - a) ∧
      (stopLossIntegral ξ a - stopLossIntegral ξ b) / (b - a) ≤ 1 - cdf ξ a := by
  have hanti : Antitone (fun u ↦ 1 - cdf ξ u) := fun _ _ hu ↦
    sub_le_sub_left (monotone_cdf ξ hu) 1
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [stopLossIntegral_sub_eq ξ a b, le_div_iff₀ hba, div_le_iff₀ hba]
  have hlo := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume))
    hanti.intervalIntegrable fun u hu ↦ sub_le_sub_left (monotone_cdf ξ hu.2) 1
  have hhi := intervalIntegral.integral_mono_on hab.le hanti.intervalIntegrable
    (intervalIntegrable_const (μ := volume)) fun u hu ↦ sub_le_sub_left (monotone_cdf ξ hu.1) 1
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma eq_of_stopLossIntegral_eq {μ ν : Measure ℝ} (hμ : IsUnitSupportLaw μ)
    (hν : IsUnitSupportLaw ν) (heq : ∀ t : ℝ, stopLossIntegral μ t = stopLossIntegral ν t) :
    μ = ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine Measure.eq_of_cdf μ ν (StieltjesFunction.ext fun x ↦ ?_)
  have htend : ∀ ξ : Measure ℝ,
      Tendsto (fun δ : ℝ ↦ (stopLossIntegral ξ x - stopLossIntegral ξ (x + δ)) / δ)
        (𝓝[>] 0) (𝓝 (1 - cdf ξ x)) := fun ξ ↦ by
    have hrc : Tendsto (fun δ : ℝ ↦ 1 - cdf ξ (x + δ)) (𝓝[>] 0) (𝓝 (1 - cdf ξ x)) := by
      have hadd0 : Tendsto (fun δ : ℝ ↦ x + δ) (𝓝[>] 0) (𝓝 x) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ x + δ) 0 :=
          ContinuousAt.add continuousAt_const continuousAt_id
        simpa using hc.tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
      have hadd : Tendsto (fun δ : ℝ ↦ x + δ) (𝓝[>] 0) (𝓝[Set.Ici x] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨hadd0, eventually_mem_nhdsWithin.mono fun δ hδ ↦
          Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hδ])⟩
      exact tendsto_const_nhds.sub (((cdf ξ).right_continuous x).tendsto.comp hadd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrc tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      simpa [add_sub_cancel_left] using
        (stopLossIntegral_avg_bounds ξ (lt_add_of_pos_right x hδ)).1
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      simpa [add_sub_cancel_left] using
        (stopLossIntegral_avg_bounds ξ (lt_add_of_pos_right x hδ)).2
  have hsub := tendsto_nhds_unique (htend μ)
    ((htend ν).congr fun δ ↦ by rw [← heq x, ← heq (x + δ)])
  linarith

/-- Appendix E Lemma 1 (`revisionV3_black.tex:2028-2047`): any two thresholds
`v₁, v₂ ∈ [0, H_{[k]}]` solving `eq:145` for `R` yield identical remainder stop-loss transforms
(and hence identical remainder probability laws). -/
theorem appE_lemma1_stopLoss_unique {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (k : Fin n) {R : Measure ℝ} (hR : IsUnitSupportLaw R) {v₁ v₂ : ℝ}
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1))
    (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1))
    (h₁ : stopLossIntegral R v₁ - stopLossIntegral R (v₁ + h k) = h k * α k)
    (h₂ : stopLossIntegral R v₂ - stopLossIntegral R (v₂ + h k) = h k * α k) :
    (∀ t : ℝ, stopLossIntegral (R.map (greedyMap v₁ (h k))) t =
      stopLossIntegral (R.map (greedyMap v₂ (h k))) t) ∧
    R.map (greedyMap v₁ (h k)) = R.map (greedyMap v₂ (h k)) := by
  have wlog_fun : ∀ u₁ u₂ : ℝ, u₁ ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1) →
      u₂ ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1) → u₁ ≤ u₂ →
      (stopLossIntegral R u₁ - stopLossIntegral R (u₁ + h k) = h k * α k) →
      (stopLossIntegral R u₂ - stopLossIntegral R (u₂ + h k) = h k * α k) →
      ∀ t : ℝ, stopLossIntegral (R.map (greedyMap u₁ (h k))) t =
        stopLossIntegral (R.map (greedyMap u₂ (h k))) t := by
    intro u₁ u₂ hu₁ hu₂ hu12 he1 he2 t
    have := partialGainSum_succ_of_lt h k.isLt
    have := partialGainSum_le_one hh (k.1 + 1)
    have hslt1 := prop_slt hR ⟨hu₁.1, hu₁.2.trans (partialGainSum_le_one hh k.1)⟩
      ⟨(hh.pos k).le, by linarith [hu₁.2]⟩
    have hslt2 := prop_slt hR ⟨hu₂.1, hu₂.2.trans (partialGainSum_le_one hh k.1)⟩
      ⟨(hh.pos k).le, by linarith [hu₂.2]⟩
    rw [hslt1.2.2 t, hslt2.2.2 t]
    rcases le_or_gt t u₁ with htu1 | htu1
    · simp only [htu1, htu1.trans hu12, ↓reduceIte]; linarith
    · rcases le_or_gt t u₂ with htu2 | htu2
      · simp only [htu1.not_ge, htu2, ↓reduceIte]
        have hlo := antitone_stopLossIntegral_sub R (hh.pos k).le htu2
        have hhi := antitone_stopLossIntegral_sub R (hh.pos k).le htu1.le
        dsimp only at hlo hhi; linarith
      · simp only [(hu12.trans_lt htu2).not_ge, htu2.not_ge, ↓reduceIte]
  have heq_slt : ∀ t : ℝ, stopLossIntegral (R.map (greedyMap v₁ (h k))) t =
      stopLossIntegral (R.map (greedyMap v₂ (h k))) t := by
    rcases le_total v₁ v₂ with h12 | h21
    · exact wlog_fun v₁ v₂ hv₁ hv₂ h12 h₁ h₂
    · exact fun t ↦ (wlog_fun v₂ v₁ hv₂ hv₁ h21 h₂ h₁ t).symm
  have := partialGainSum_succ_of_lt h k.isLt
  have := partialGainSum_le_one hh (k.1 + 1)
  exact ⟨heq_slt, eq_of_stopLossIntegral_eq
    (prop_slt hR ⟨hv₁.1, hv₁.2.trans (partialGainSum_le_one hh k.1)⟩
      ⟨(hh.pos k).le, by linarith [hv₁.2]⟩).1
    (prop_slt hR ⟨hv₂.1, hv₂.2.trans (partialGainSum_le_one hh k.1)⟩
      ⟨(hh.pos k).le, by linarith [hv₂.2]⟩).1
    heq_slt⟩

private lemma greedyMap_comp_same {v a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    greedyMap v b (greedyMap v a s) = greedyMap v (a + b) s := by
  rw [greedyMap_apply, greedyMap_apply, greedyMap_apply]
  by_cases h1 : s ≤ v
  · simp [h1]
  · by_cases h2 : s ≤ v + a
    · simp [h1, h2, show s ≤ v + (a + b) by linarith]
    · by_cases h3 : s ≤ v + (a + b)
      · have hle : s - a ≤ v + b := by linarith
        simp [h1, h2, h3, show ¬ s - a ≤ v by linarith, hle]
      · have hgt : ¬ s - a ≤ v + b := by linarith
        simp [h1, h2, h3, show ¬ s - a ≤ v by linarith, hgt]; ring

/-- Appendix E Lemma 2 (`revisionV3_black.tex:2049-2088`): under strictly decreasing positive
intensities, any threshold vector `v` solving `eq:145` with `v_k ∈ [0, H_{[k]}]` is monotone. -/
theorem appE_lemma2_monotone_thresholds {n : ℕ} {h α v : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (hv : ∀ k : Fin n, v k ∈ Set.Icc (0 : ℝ) (partialGainSum h k.1))
    (heq : ∀ k : Fin n,
      stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k) -
        stopLossIntegral (ν.map (iterGreedyRemainder h v (k.1 + 1))) (v k + h k) = h k * α k) :
    Monotone v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.monotone v
  have hv_step : ∀ k : ℕ, (hk1 : k + 1 < n) → v ⟨k, by omega⟩ ≤ v ⟨k + 1, hk1⟩ := by
    intro k hk1
    have hk : k < n := by omega
    by_cases hk0 : k = 0
    · have hm := hv ⟨k, hk⟩
      rw [show partialGainSum h (⟨k, hk⟩ : Fin n).1 = 0 by simp [hk0]] at hm
      exact (le_antisymm hm.2 hm.1) ▸ (hv ⟨k + 1, hk1⟩).1
    by_contra hlt
    have hlt' : v ⟨k + 1, hk1⟩ < v ⟨k, hk⟩ := lt_of_not_ge hlt
    let v_hi := v ⟨k + 1, hk1⟩
    let R₂ := ν.map (iterGreedyRemainder h v (k + 2))
    let R₁ := ν.map (iterGreedyRemainder h v (k + 1))
    have hR₂_unit := isUnitSupportLaw_iterGreedyRemainder hh hv hν (k + 2)
    have hR₁_unit := isUnitSupportLaw_iterGreedyRemainder hh hv hν (k + 1)
    have hstep_map : R₁ = R₂.map (greedyMap v_hi (h ⟨k + 1, hk1⟩)) :=
      (@iterGreedyRemainder_step_slt n h α v hh hv ν hν ⟨k + 1, hk1⟩).1
    have hc_g0 := continuous_greedyMap (v := v_hi) (hh.pos ⟨k, hk⟩).le
    have hc_g1 := continuous_greedyMap (v := v_hi) (hh.pos ⟨k + 1, hk1⟩).le
    have hc_g01 := continuous_greedyMap (v := v_hi)
      (add_pos (hh.pos ⟨k + 1, hk1⟩) (hh.pos ⟨k, hk⟩)).le
    have hR₁_comp : R₁.map (greedyMap v_hi (h ⟨k, hk⟩)) =
        R₂.map (greedyMap v_hi (h ⟨k + 1, hk1⟩ + h ⟨k, hk⟩)) := by
      rw [hstep_map, Measure.map_map hc_g0.measurable hc_g1.measurable]
      congr 1; ext s
      exact greedyMap_comp_same (hh.pos ⟨k + 1, hk1⟩).le (hh.pos ⟨k, hk⟩).le s
    have hv_hi_1 : v_hi ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hv ⟨k + 1, hk1⟩).1, (hlt'.le.trans (hv ⟨k, hk⟩).2).trans (partialGainSum_le_one hh k)⟩
    have h_sum_mem : h ⟨k + 1, hk1⟩ + h ⟨k, hk⟩ ∈ Set.Icc (0 : ℝ) (1 - v_hi) := by
      have := partialGainSum_succ_of_lt h hk
      have := partialGainSum_succ_of_lt h hk1
      have := partialGainSum_le_one hh (k + 2)
      have := hlt'.le.trans (hv ⟨k, hk⟩).2
      exact ⟨(add_pos (hh.pos ⟨k + 1, hk1⟩) (hh.pos ⟨k, hk⟩)).le, by linarith⟩
    have h_lo_mem : h ⟨k, hk⟩ ∈ Set.Icc (0 : ℝ) (1 - v_hi) :=
      ⟨(hh.pos ⟨k, hk⟩).le, by linarith [h_sum_mem.2, hh.pos ⟨k + 1, hk1⟩]⟩
    have hint1 := integral_greedyMap hR₁_unit hv_hi_1 h_lo_mem
    have hint2 := integral_greedyMap hR₂_unit hv_hi_1 h_sum_mem
    rw [← add_assoc] at hint2
    have heq_int : ∫ s, greedyMap v_hi (h ⟨k, hk⟩) s ∂R₁ =
        ∫ s, greedyMap v_hi (h ⟨k + 1, hk1⟩ + h ⟨k, hk⟩) s ∂R₂ := by
      have : IsProbabilityMeasure R₁ := hR₁_unit.isProbabilityMeasure
      have : IsProbabilityMeasure R₂ := hR₂_unit.isProbabilityMeasure
      rw [← integral_map (f := fun x : ℝ ↦ x) hc_g0.measurable.aemeasurable
        aestronglyMeasurable_id, hR₁_comp,
        integral_map (f := fun x : ℝ ↦ x) hc_g01.measurable.aemeasurable
          aestronglyMeasurable_id]
    have hR₁_zero : stopLossIntegral R₁ 0 =
        stopLossIntegral R₂ 0 - stopLossIntegral R₂ v_hi +
          stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩) := by
      have hslt := (@iterGreedyRemainder_step_slt n h α v hh hv ν hν ⟨k + 1, hk1⟩).2.1 0
      simpa only [(hv ⟨k + 1, hk1⟩).1, ↓reduceIte] using hslt
    have hgap_eq : stopLossIntegral R₁ v_hi - stopLossIntegral R₁ (v_hi + h ⟨k, hk⟩) =
        stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩) -
          stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩ + h ⟨k, hk⟩) := by linarith
    have hb1 := (stopLossIntegral_avg_bounds R₂
      (lt_add_of_pos_right (v_hi + h ⟨k + 1, hk1⟩) (hh.pos ⟨k, hk⟩))).2
    have hb2 := (stopLossIntegral_avg_bounds R₂
      (lt_add_of_pos_right v_hi (hh.pos ⟨k + 1, hk1⟩))).1
    rw [add_sub_cancel_left] at hb1 hb2
    have hdiv_hi : (stopLossIntegral R₂ v_hi - stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩)) /
        h ⟨k + 1, hk1⟩ = α ⟨k + 1, hk1⟩ := by
      rw [show stopLossIntegral R₂ v_hi - stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩) =
        h ⟨k + 1, hk1⟩ * α ⟨k + 1, hk1⟩ from heq ⟨k + 1, hk1⟩,
        mul_div_cancel_left₀ _ (hh.pos ⟨k + 1, hk1⟩).ne']
    have hanti_R₁ := antitone_stopLossIntegral_sub R₁ (hh.pos ⟨k, hk⟩).le hlt'.le
    dsimp only at hanti_R₁
    have hdiv_lo : α ⟨k, hk⟩ ≤
        (stopLossIntegral R₁ v_hi - stopLossIntegral R₁ (v_hi + h ⟨k, hk⟩)) / h ⟨k, hk⟩ :=
      (le_div_iff₀ (hh.pos ⟨k, hk⟩)).mpr (by linarith [heq ⟨k, hk⟩])
    have hstrict : α ⟨k + 1, hk1⟩ < α ⟨k, hk⟩ :=
      hα.strictAnti (show (⟨k, hk⟩ : Fin n) < ⟨k + 1, hk1⟩ from Nat.lt_succ_self k)
    have hdiv_eq : (stopLossIntegral R₁ v_hi - stopLossIntegral R₁ (v_hi + h ⟨k, hk⟩)) /
        h ⟨k, hk⟩ =
        (stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩) -
          stopLossIntegral R₂ (v_hi + h ⟨k + 1, hk1⟩ + h ⟨k, hk⟩)) / h ⟨k, hk⟩ :=
      congrArg (· / h ⟨k, hk⟩) hgap_eq
    linarith
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [Fin.monotone_iff_le_succ]
  intro i
  exact hv_step i.1 (Nat.succ_lt_succ i.isLt)

end Papers.arxiv_2111_11637

end
