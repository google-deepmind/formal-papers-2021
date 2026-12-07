module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Region Bounds for the K user Dispersive Nonlinear
   Optical WDM Channel with Peak Power Constraints", arXiv:2110.09405 (v3),
   https://arxiv.org/abs/2110.09405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2110_09405.OperationalCapacity

/-!
# Time-Sharing and Convexity of the WDM Capacity Region

Formalization of Definition 5 (`\label{timeshare}`, eq. (14)) and Proposition 4.1 (time-sharing
achievability and convexity of $\mathcal{C}_K$, Example 2 `\label{ex:it}`) of Ramachandran, Liga,
Barreiro, and Alvarado (`arXiv:2110.09405v3`), proved rigorously via $2M$-symbol zero guard-band
block concatenation, in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_09405.timeShareTuple`,
  `Papers.arxiv_2110_09405.timeShareTuple_apply`:
  Convex time-sharing combination `t * R₁ + (1 - t) * R₂`.
- `Papers.arxiv_2110_09405.concatGuardSignal`,
  `Papers.arxiv_2110_09405.leftWindow`,
  `Papers.arxiv_2110_09405.rightWindow`,
  `Papers.arxiv_2110_09405.concatWDMCode`:
  Block concatenation separated by `2 * M` zero guard symbols, window projections, and concatenated
  multi-user codes.
- `Papers.arxiv_2110_09405.nliPhaseShift_concatGuardSignal_left`,
  `Papers.arxiv_2110_09405.nliPhaseShift_concatGuardSignal_right`,
  `Papers.arxiv_2110_09405.wdmBlockOutputMeasure_concatGuardSignal_map_left`,
  `Papers.arxiv_2110_09405.wdmBlockOutputMeasure_concatGuardSignal_map_right`:
  Exact decoupling of active transmission windows across the `2 * M` zero guard band.
- `Papers.arxiv_2110_09405.wdmCodeErrorProb_concatWDMCode_le`,
  `Papers.arxiv_2110_09405.smul_timeShareTuple_isAchievable`,
  `Papers.arxiv_2110_09405.timeShareTuple_mem_capacityRegion`,
  `Papers.arxiv_2110_09405.convex_capacityRegion`,
  `Papers.arxiv_2110_09405.convexHull_subset_capacityRegion`,
  `Papers.arxiv_2110_09405.isInnerBound_convexHull`:
  Error-probability union bound, interior scaled time-sharing achievability, closure of
  `capacityRegion` under time-sharing, and convexity / convex-hull inner-bound transfer.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`, Section II-B):
- Definition 5 (`\label{timeshare}`, eq. (14)) and time-sharing achievability / Example 2
  (`\label{ex:it}`, Fig. `\ref{fig:capillus}`): `timeShareTuple`, `concatWDMCode`,
  `wdmCodeErrorProb_concatWDMCode_le`, `timeShareTuple_mem_capacityRegion`,
  `convex_capacityRegion`, `convexHull_subset_capacityRegion`, `isInnerBound_convexHull`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2110_09405

/-! ### Time-sharing and `2 * M` zero-padded guard-band block concatenation -/

section TimeSharing

/-- Time-shared rate tuple `t * R₁ + (1 - t) * R₂` for weight `t ∈ [0, 1]`. -/
def timeShareTuple {K : ℕ} (t : ℝ) (R₁ R₂ : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ t * R₁ k + (1 - t) * R₂ k

/-- Definitional unfolding of `timeShareTuple`. -/
theorem timeShareTuple_def {K : ℕ} (t : ℝ) (R₁ R₂ : Fin K → ℝ) :
    timeShareTuple t R₁ R₂ = fun k ↦ t * R₁ k + (1 - t) * R₂ k := by rfl

/-- Pointwise evaluation of `timeShareTuple`. -/
@[simp, grind =]
theorem timeShareTuple_apply {K : ℕ} (t : ℝ) (R₁ R₂ : Fin K → ℝ) (k : Fin K) :
    timeShareTuple t R₁ R₂ k = t * R₁ k + (1 - t) * R₂ k := by rfl

/-- Concatenation of two symbol blocks `x₁ : Fin n₁ → ℂ` and `x₂ : Fin n₂ → ℂ` separated by
`2 * M` zero guard symbols on `[n₁, n₁ + 2 * M)` and trailing zeros on `[n₁ + 2 * M + n₂, n)`. -/
def concatGuardSignal (n₁ M n₂ n : ℕ) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ) : Fin n → ℂ :=
  fun (i : Fin n) ↦
    if h₁ : i.val < n₁ then x₁ ⟨i.val, h₁⟩
    else if h₂ : n₁ + 2 * M ≤ i.val ∧ i.val < n₁ + 2 * M + n₂ then
      x₂ ⟨i.val - (n₁ + 2 * M), by omega⟩
    else 0

/-- Definitional unfolding of `concatGuardSignal`. -/
theorem concatGuardSignal_def (n₁ M n₂ n : ℕ) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ) :
    concatGuardSignal n₁ M n₂ n x₁ x₂ =
      fun (i : Fin n) ↦
        if h₁ : i.val < n₁ then x₁ ⟨i.val, h₁⟩
        else if h₂ : n₁ + 2 * M ≤ i.val ∧ i.val < n₁ + 2 * M + n₂ then
          x₂ ⟨i.val - (n₁ + 2 * M), by omega⟩
        else 0 := by rfl

/-- On the first active window `[0, n₁)`, `concatGuardSignal` agrees with `x₁`. -/
@[simp]
theorem concatGuardSignal_left (n₁ M n₂ n : ℕ) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ)
    {i : ℕ} (hi₁ : i < n₁) (hi : i < n) :
    concatGuardSignal n₁ M n₂ n x₁ x₂ ⟨i, hi⟩ = x₁ ⟨i, hi₁⟩ := by
  rw [concatGuardSignal_def]; dsimp only; split_ifs; rfl

/-- On the guard interval `[n₁, n₁ + 2 * M)`, `concatGuardSignal` vanishes. -/
theorem concatGuardSignal_guard (n₁ M n₂ n : ℕ) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ)
    {i : ℕ} (hlo : n₁ ≤ i) (hhi : i < n₁ + 2 * M) (hi : i < n) :
    concatGuardSignal n₁ M n₂ n x₁ x₂ ⟨i, hi⟩ = 0 := by
  rw [concatGuardSignal_def]; dsimp only; split_ifs <;> first | omega | rfl

/-- On the second active window `[n₁ + 2 * M, n₁ + 2 * M + n₂)`, `concatGuardSignal` agrees with
`x₂`. -/
@[simp]
theorem concatGuardSignal_right (n₁ M n₂ n : ℕ) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ)
    {j : ℕ} (hj₂ : j < n₂) (hj : n₁ + 2 * M + j < n) :
    concatGuardSignal n₁ M n₂ n x₁ x₂ ⟨n₁ + 2 * M + j, hj⟩ = x₂ ⟨j, hj₂⟩ := by
  rw [concatGuardSignal_def]; dsimp only; split_ifs
  · omega
  · exact congrArg x₂ (Fin.ext (Nat.add_sub_cancel_left _ _))
  · omega

/-- On the trailing interval `[n₁ + 2 * M + n₂, n)`, `concatGuardSignal` vanishes. -/
theorem concatGuardSignal_tail (n₁ M n₂ n : ℕ) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ)
    {i : ℕ} (hlo : n₁ + 2 * M + n₂ ≤ i) (hi : i < n) :
    concatGuardSignal n₁ M n₂ n x₁ x₂ ⟨i, hi⟩ = 0 := by
  rw [concatGuardSignal_def]; dsimp only; split_ifs <;> first | omega | rfl

/-- `concatGuardSignal` preserves per-symbol peak power constraints whenever `0 ≤ P`. -/
theorem satisfiesPeakPower_concatGuardSignal {n₁ M n₂ n : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {x₁ : Fin n₁ → ℂ} {x₂ : Fin n₂ → ℂ}
    (hx₁ : SatisfiesPeakPower P x₁) (hx₂ : SatisfiesPeakPower P x₂) :
    SatisfiesPeakPower P (concatGuardSignal n₁ M n₂ n x₁ x₂) := by
  intro i; rw [concatGuardSignal_def]; dsimp only; split_ifs
  · exact hx₁ _
  · exact hx₂ _
  · simpa using hP

/-- Projection onto the first active symbol window `[0, n₁)`. -/
def leftWindow (n₁ n : ℕ) (hn : n₁ ≤ n) (y : Fin n → ℂ) : Fin n₁ → ℂ :=
  fun i ↦ y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩

/-- Projection onto the second active symbol window `[n₁ + 2 * M, n₁ + 2 * M + n₂)`. -/
def rightWindow (n₁ M n₂ n : ℕ) (hn : n₁ + 2 * M + n₂ ≤ n) (y : Fin n → ℂ) : Fin n₂ → ℂ :=
  fun j ↦ y ⟨n₁ + 2 * M + j.val, by omega⟩

/-- Measurability of `leftWindow`. -/
theorem measurable_leftWindow (n₁ n : ℕ) (hn : n₁ ≤ n) :
    Measurable (leftWindow n₁ n hn) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ : Fin n)

/-- Measurability of `rightWindow`. -/
theorem measurable_rightWindow (n₁ M n₂ n : ℕ) (hn : n₁ + 2 * M + n₂ ≤ n) :
    Measurable (rightWindow n₁ M n₂ n hn) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨n₁ + 2 * M + j.val, by omega⟩ : Fin n)

private lemma measurable_of_finite_prod {A B C : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace C]
    (f : A × B → C) : Measurable f := by
  classical
  intro s _
  have hpre : f ⁻¹' s =
      ⋃ p ∈ ({p : A × B | f p ∈ s} : Set (A × B)),
        ({p.1} : Set A) ×ˢ ({p.2} : Set B) := by
    ext ⟨a, b⟩; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun p _ ↦
    (measurableSet_singleton p.1).prod (measurableSet_singleton p.2)

/-- Concatenation of two multi-user codes `C₁` (length `n₁`) and `C₂` (length `n₂`) into a code of
length `n ≥ n₁ + 2 * M + n₂` separated by `2 * M` zero guard symbols. -/
def concatWDMCode {params : WDMChannelParams} {n₁ n₂ n : ℕ}
    {M₁ M₂ : Fin params.numUsers → ℕ}
    (C₁ : WDMCode params n₁ M₁) (C₂ : WDMCode params n₂ M₂)
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n) :
    WDMCode params n (fun k ↦ M₁ k * M₂ k) where
  encoder k m :=
    let p := finProdFinEquiv.symm m
    concatGuardSignal n₁ params.memoryLength n₂ n (C₁.encoder k p.1) (C₂.encoder k p.2)
  peakPower_spec k m :=
    satisfiesPeakPower_concatGuardSignal (params.peakPower_nonneg k)
      (C₁.peakPower_spec k _) (C₂.peakPower_spec k _)
  decoder k y :=
    finProdFinEquiv
      (C₁.decoder k (leftWindow n₁ n (by omega) y),
       C₂.decoder k (rightWindow n₁ params.memoryLength n₂ n hn y))
  measurable_decoder k :=
    (measurable_of_finite_prod (fun p : Fin (M₁ k) × Fin (M₂ k) ↦ finProdFinEquiv p)).comp
      (((C₁.measurable_decoder k).comp (measurable_leftWindow n₁ n (by omega))).prodMk
        ((C₂.measurable_decoder k).comp
          (measurable_rightWindow n₁ params.memoryLength n₂ n hn)))

private lemma zeroPadSymbol_concatGuardSignal_left (n₁ M n₂ n : ℕ)
    (hn : n₁ + 2 * M + n₂ ≤ n) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ)
    {i : ℕ} (hi₁ : i < n₁) {m : ℤ} (hm : m ∈ memoryWindow M) :
    zeroPadSymbol (concatGuardSignal n₁ M n₂ n x₁ x₂) ((i : ℤ) - m) =
      zeroPadSymbol x₁ ((i : ℤ) - m) := by
  rw [mem_memoryWindow_iff] at hm
  set idx : ℤ := (i : ℤ) - m
  by_cases hneg : idx < 0
  · rw [zeroPadSymbol_of_neg _ hneg, zeroPadSymbol_of_neg _ hneg]
  · set t : ℕ := idx.toNat
    have ht_eq : (t : ℤ) = idx := Int.toNat_of_nonneg (not_lt.mp hneg)
    have ht_n : t < n := by omega
    rw [← ht_eq, zeroPadSymbol_nat _ t ht_n]
    by_cases ht₁ : t < n₁
    · rw [zeroPadSymbol_nat _ t ht₁, concatGuardSignal_left n₁ M n₂ n x₁ x₂ ht₁ ht_n]
    · have hguard : n₁ ≤ t := not_lt.mp ht₁
      rw [zeroPadSymbol_of_ge _ (Int.ofNat_le.mpr hguard),
        concatGuardSignal_guard n₁ M n₂ n x₁ x₂ hguard (by omega) ht_n]

private lemma zeroPadSymbol_concatGuardSignal_right (n₁ M n₂ n : ℕ)
    (hn : n₁ + 2 * M + n₂ ≤ n) (x₁ : Fin n₁ → ℂ) (x₂ : Fin n₂ → ℂ)
    (j : ℕ) {m : ℤ} (hm : m ∈ memoryWindow M) :
    zeroPadSymbol (concatGuardSignal n₁ M n₂ n x₁ x₂) (((n₁ + 2 * M + j : ℕ) : ℤ) - m) =
      zeroPadSymbol x₂ ((j : ℤ) - m) := by
  rw [mem_memoryWindow_iff] at hm
  set idx₂ : ℤ := (j : ℤ) - m
  set idx : ℤ := ((n₁ + 2 * M + j : ℕ) : ℤ) - m
  set t : ℕ := idx.toNat
  have ht_eq : (t : ℤ) = idx := Int.toNat_of_nonneg (by omega)
  rw [← ht_eq]
  by_cases hneg₂ : idx₂ < 0
  · have ht_n : t < n := by omega
    rw [zeroPadSymbol_nat _ t ht_n, zeroPadSymbol_of_neg _ hneg₂,
      concatGuardSignal_guard n₁ M n₂ n x₁ x₂ (by omega) (by omega) ht_n]
  · set s : ℕ := idx₂.toNat
    have hs_eq : (s : ℤ) = idx₂ := Int.toNat_of_nonneg (not_lt.mp hneg₂)
    rw [← hs_eq, show t = n₁ + 2 * M + s by omega]
    by_cases hs₂ : s < n₂
    · have ht_n : n₁ + 2 * M + s < n := by omega
      rw [zeroPadSymbol_nat _ (n₁ + 2 * M + s) ht_n, zeroPadSymbol_nat _ s hs₂,
        concatGuardSignal_right n₁ M n₂ n x₁ x₂ hs₂ ht_n]
    · rw [zeroPadSymbol_of_ge _ (Int.ofNat_le.mpr (not_lt.mp hs₂))]
      by_cases ht_n : n₁ + 2 * M + s < n
      · rw [zeroPadSymbol_nat _ (n₁ + 2 * M + s) ht_n,
          concatGuardSignal_tail n₁ M n₂ n x₁ x₂ (by omega) ht_n]
      · exact zeroPadSymbol_of_ge _ (Int.ofNat_le.mpr (not_lt.mp ht_n))

/-- Exact invariance of `nliPhaseShift` on the first active window `[0, n₁)`. -/
theorem nliPhaseShift_concatGuardSignal_left (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ)
    (k : Fin params.numUsers) (i : Fin n₁) :
    nliPhaseShift params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))
        k ⟨i.1, by omega⟩ =
      nliPhaseShift params x₁ k i := by
  rw [nliPhaseShift_def, nliPhaseShift_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [zeroPadSymbol_concatGuardSignal_left n₁ params.memoryLength n₂ n hn (x₁ w) (x₂ w) i.isLt hm]

/-- Exact invariance of `nliPhaseShift` on the second active window
`[n₁ + 2 * M, n₁ + 2 * M + n₂)`. -/
theorem nliPhaseShift_concatGuardSignal_right (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ)
    (k : Fin params.numUsers) (j : Fin n₂) :
    nliPhaseShift params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))
        k ⟨n₁ + 2 * params.memoryLength + j.1, by omega⟩ =
      nliPhaseShift params x₂ k j := by
  rw [nliPhaseShift_def, nliPhaseShift_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [zeroPadSymbol_concatGuardSignal_right n₁ params.memoryLength n₂ n hn (x₁ w) (x₂ w) j.1 hm]

/-- Exact invariance of `wdmSignalOutput` on the first active window `[0, n₁)`. -/
theorem wdmSignalOutput_concatGuardSignal_left (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ)
    (k : Fin params.numUsers) (i : Fin n₁) :
    wdmSignalOutput params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))
        k ⟨i.1, by omega⟩ =
      wdmSignalOutput params x₁ k i := by
  rw [wdmSignalOutput_def, wdmSignalOutput_def,
    concatGuardSignal_left n₁ params.memoryLength n₂ n (x₁ k) (x₂ k) i.isLt (by omega),
    nliPhaseShift_concatGuardSignal_left params hn x₁ x₂ k i]

/-- Exact invariance of `wdmSignalOutput` on the second active window
`[n₁ + 2 * M, n₁ + 2 * M + n₂)`. -/
theorem wdmSignalOutput_concatGuardSignal_right (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ)
    (k : Fin params.numUsers) (j : Fin n₂) :
    wdmSignalOutput params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))
        k ⟨n₁ + 2 * params.memoryLength + j.1, by omega⟩ =
      wdmSignalOutput params x₂ k j := by
  rw [wdmSignalOutput_def, wdmSignalOutput_def,
    concatGuardSignal_right n₁ params.memoryLength n₂ n (x₁ k) (x₂ k) j.isLt (by omega),
    nliPhaseShift_concatGuardSignal_right params hn x₁ x₂ k j]

/-- Exact invariance of `wdmOutputMeasure` on the first active window `[0, n₁)`. -/
theorem wdmOutputMeasure_concatGuardSignal_left (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ)
    (k : Fin params.numUsers) (i : Fin n₁) :
    wdmOutputMeasure params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))
        k ⟨i.1, by omega⟩ =
      wdmOutputMeasure params x₁ k i := by
  rw [wdmOutputMeasure_def, wdmOutputMeasure_def,
    wdmSignalOutput_concatGuardSignal_left params hn x₁ x₂ k i]

/-- Exact invariance of `wdmOutputMeasure` on the second active window
`[n₁ + 2 * M, n₁ + 2 * M + n₂)`. -/
theorem wdmOutputMeasure_concatGuardSignal_right (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ)
    (k : Fin params.numUsers) (j : Fin n₂) :
    wdmOutputMeasure params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))
        k ⟨n₁ + 2 * params.memoryLength + j.1, by omega⟩ =
      wdmOutputMeasure params x₂ k j := by
  rw [wdmOutputMeasure_def, wdmOutputMeasure_def,
    wdmSignalOutput_concatGuardSignal_right params hn x₁ x₂ k j]

private lemma measure_pi_map_comp {m n : ℕ} (μ : Fin n → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : Fin m → Fin n) (hf : Function.Injective f) :
    (Measure.pi μ).map (fun (y : Fin n → ℂ) (i : Fin m) ↦ y (f i)) =
      Measure.pi (fun i : Fin m ↦ μ (f i)) := by
  classical
  rcases isEmpty_or_nonempty (Fin m) with hempty | _
  · refine (Measure.pi_eq fun S hS ↦ ?_).symm
    have h1 : (fun (y : Fin n → ℂ) (i : Fin m) ↦ y (f i)) ⁻¹' Set.univ.pi S = Set.univ := by
      ext; simp
    rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i))
      (MeasurableSet.univ_pi hS), h1, measure_univ, Finset.prod_eq_one fun i ↦ hempty.elim i]
  · let g : Fin n → Fin m := Function.invFun f
    have hg : ∀ i : Fin m, g (f i) = i := Function.leftInverse_invFun hf
    let π : (Fin n → ℂ) → (Fin m → ℂ) := fun y i ↦ y (f i)
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i))
      (MeasurableSet.univ_pi hS)]
    let T : Fin n → Set ℂ := fun j ↦ if j ∈ Set.range f then S (g j) else Set.univ
    have hpre : π ⁻¹' Set.univ.pi S = Set.univ.pi T := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, π, T]
      refine ⟨fun hy j ↦ ?_, fun hy i ↦ ?_⟩
      · split_ifs with hj
        · rcases hj with ⟨i, rfl⟩; rw [hg i]; exact hy i
        · exact Set.mem_univ _
      · have hyi := hy (f i)
        split_ifs at hyi with h'
        · rw [hg i] at hyi; exact hyi
        · exact absurd ⟨i, rfl⟩ h'
    rw [hpre, Measure.pi_pi]
    have hterm : (∏ j : Fin n, μ j (T j)) =
        ∏ j ∈ Finset.univ.filter (· ∈ Set.range f), μ j (S (g j)) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [T]; split_ifs
      · rfl
      · exact measure_univ
    rw [hterm]
    exact (Finset.prod_bij (fun i _ ↦ f i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
      (fun _ _ _ _ hab ↦ hf hab)
      (fun j hj ↦ let ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2; ⟨i, Finset.mem_univ i, hi⟩)
      fun i _ ↦ by rw [hg i]).symm

private lemma measure_pi_map_users {K m n : ℕ} (η : Fin K → Measure (Fin n → ℂ))
    [∀ k, IsProbabilityMeasure (η k)] (T : Fin K → (Fin n → ℂ) → (Fin m → ℂ))
    (hT : ∀ k, Measurable (T k)) :
    (Measure.pi η).map (fun y k ↦ T k (y k)) = Measure.pi (fun k ↦ (η k).map (T k)) := by
  have hmeas : Measurable (fun (y : Fin K → Fin n → ℂ) (k : Fin K) ↦ T k (y k)) :=
    measurable_pi_iff.mpr fun k ↦ (hT k).comp (measurable_pi_apply k)
  refine (Measure.pi_eq fun U hU ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hU),
    show (fun (y : Fin K → Fin n → ℂ) (k : Fin K) ↦ T k (y k)) ⁻¹' Set.univ.pi U =
      Set.univ.pi (fun k ↦ T k ⁻¹' U k) by ext; simp,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ ↦ (Measure.map_apply (hT k) (hU k)).symm

/-- Pushforward of `wdmBlockOutputMeasure` along `leftWindow` equals the block output measure of
the first block `x₁`. -/
theorem wdmBlockOutputMeasure_concatGuardSignal_map_left (params : WDMChannelParams)
    {n₁ n₂ n : ℕ} (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ) :
    (wdmBlockOutputMeasure params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))).map
        (fun y k ↦ leftWindow n₁ n (by omega) (y k)) =
      wdmBlockOutputMeasure params x₁ := by
  rw [wdmBlockOutputMeasure_def, wdmBlockOutputMeasure_def,
    measure_pi_map_users _ _ (fun _ ↦ measurable_leftWindow n₁ n (by omega))]
  refine congrArg Measure.pi (funext fun k ↦ ?_)
  change (Measure.pi _).map (fun (y : Fin n → ℂ) (i : Fin n₁) ↦ y ⟨i.val, _⟩) = _
  rw [measure_pi_map_comp _ _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab))]
  exact congrArg Measure.pi (funext fun i ↦
    wdmOutputMeasure_concatGuardSignal_left params hn x₁ x₂ k i)

/-- Pushforward of `wdmBlockOutputMeasure` along `rightWindow` equals the block output measure of
the second block `x₂`. -/
theorem wdmBlockOutputMeasure_concatGuardSignal_map_right (params : WDMChannelParams)
    {n₁ n₂ n : ℕ} (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (x₁ : Fin params.numUsers → Fin n₁ → ℂ) (x₂ : Fin params.numUsers → Fin n₂ → ℂ) :
    (wdmBlockOutputMeasure params
        (fun w ↦ concatGuardSignal n₁ params.memoryLength n₂ n (x₁ w) (x₂ w))).map
        (fun y k ↦ rightWindow n₁ params.memoryLength n₂ n hn (y k)) =
      wdmBlockOutputMeasure params x₂ := by
  rw [wdmBlockOutputMeasure_def, wdmBlockOutputMeasure_def,
    measure_pi_map_users _ _ (fun _ ↦ measurable_rightWindow n₁ params.memoryLength n₂ n hn)]
  refine congrArg Measure.pi (funext fun k ↦ ?_)
  change (Measure.pi _).map (fun (y : Fin n → ℂ) (j : Fin n₂) ↦
    y ⟨n₁ + 2 * params.memoryLength + j.val, _⟩) = _
  rw [measure_pi_map_comp _ _ (fun a b hab ↦ Fin.ext (by have h := Fin.mk.inj hab; omega))]
  exact congrArg Measure.pi (funext fun j ↦
    wdmOutputMeasure_concatGuardSignal_right params hn x₁ x₂ k j)

/-- Union bound for block concatenation across `2 * M` guard symbols:
`P_e(concatWDMCode C₁ C₂ hn) ≤ P_e(C₁) + P_e(C₂)`. -/
theorem wdmCodeErrorProb_concatWDMCode_le (params : WDMChannelParams) {n₁ n₂ n : ℕ}
    {M₁ M₂ : Fin params.numUsers → ℕ}
    (C₁ : WDMCode params n₁ M₁) (C₂ : WDMCode params n₂ M₂)
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (hM₁ : ∀ k, 1 ≤ M₁ k) (hM₂ : ∀ k, 1 ≤ M₂ k) :
    wdmCodeErrorProb params (concatWDMCode C₁ C₂ hn) ≤
      wdmCodeErrorProb params C₁ + wdmCodeErrorProb params C₂ := by
  have : ∀ k, NeZero (M₁ k) := fun k ↦ ⟨Nat.pos_iff_ne_zero.mp (hM₁ k)⟩
  have : ∀ k, NeZero (M₂ k) := fun k ↦ ⟨Nat.pos_iff_ne_zero.mp (hM₂ k)⟩
  have : ∀ k, NeZero (M₁ k * M₂ k) :=
    fun k ↦ ⟨mul_ne_zero (NeZero.ne (M₁ k)) (NeZero.ne (M₂ k))⟩
  rw [wdmCodeErrorProb_eq_avg, wdmCodeErrorProb_eq_avg, wdmCodeErrorProb_eq_avg]
  let π₁ : (Fin params.numUsers → Fin n → ℂ) → (Fin params.numUsers → Fin n₁ → ℂ) :=
    fun y k ↦ leftWindow n₁ n (by omega) (y k)
  let π₂ : (Fin params.numUsers → Fin n → ℂ) → (Fin params.numUsers → Fin n₂ → ℂ) :=
    fun y k ↦ rightWindow n₁ params.memoryLength n₂ n hn (y k)
  have hπ₁_meas : Measurable π₁ :=
    measurable_pi_iff.mpr fun k ↦ (measurable_leftWindow n₁ n (by omega)).comp
      (measurable_pi_apply k)
  have hπ₂_meas : Measurable π₂ :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_rightWindow n₁ params.memoryLength n₂ n hn).comp (measurable_pi_apply k)
  let f₁ : (∀ k, Fin (M₁ k)) → ℝ := fun m₁ ↦
    (wdmBlockOutputMeasure params (fun k ↦ C₁.encoder k (m₁ k))).real
      {y₁ | ∃ k, C₁.decoder k (y₁ k) ≠ m₁ k}
  let f₂ : (∀ k, Fin (M₂ k)) → ℝ := fun m₂ ↦
    (wdmBlockOutputMeasure params (fun k ↦ C₂.encoder k (m₂ k))).real
      {y₂ | ∃ k, C₂.decoder k (y₂ k) ≠ m₂ k}
  let e : (∀ k, Fin (M₁ k * M₂ k)) ≃ (∀ k, Fin (M₁ k)) × (∀ k, Fin (M₂ k)) :=
    { toFun := fun m ↦
        (fun k ↦ (finProdFinEquiv.symm (m k)).1, fun k ↦ (finProdFinEquiv.symm (m k)).2)
      invFun := fun p k ↦ finProdFinEquiv (p.1 k, p.2 k)
      left_inv := fun m ↦ funext fun k ↦ finProdFinEquiv.apply_symm_apply (m k)
      right_inv := fun p ↦ Prod.ext
        (funext fun k ↦ congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (p.1 k, p.2 k)))
        (funext fun k ↦ congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (p.1 k, p.2 k))) }
  have hterm : ∀ m : ∀ k, Fin (M₁ k * M₂ k),
      (wdmBlockOutputMeasure params
          (fun k ↦ (concatWDMCode C₁ C₂ hn).encoder k (m k))).real
        {y | ∃ k, (concatWDMCode C₁ C₂ hn).decoder k (y k) ≠ m k} ≤
        f₁ (e m).1 + f₂ (e m).2 := fun m ↦ by
    let m₁ := (e m).1; let m₂ := (e m).2
    let A₁ : Set (Fin params.numUsers → Fin n₁ → ℂ) := {y₁ | ∃ k, C₁.decoder k (y₁ k) ≠ m₁ k}
    let A₂ : Set (Fin params.numUsers → Fin n₂ → ℂ) := {y₂ | ∃ k, C₂.decoder k (y₂ k) ≠ m₂ k}
    have hA₁_meas : MeasurableSet A₁ := by
      rw [show A₁ = ⋃ k, ((fun y₁ ↦ C₁.decoder k (y₁ k)) ⁻¹' ({m₁ k}ᶜ)) by ext y₁; simp [A₁]]
      exact MeasurableSet.iUnion fun k ↦
        ((C₁.measurable_decoder k).comp (measurable_pi_apply k)) (measurableSet_singleton _).compl
    have hA₂_meas : MeasurableSet A₂ := by
      rw [show A₂ = ⋃ k, ((fun y₂ ↦ C₂.decoder k (y₂ k)) ⁻¹' ({m₂ k}ᶜ)) by ext y₂; simp [A₂]]
      exact MeasurableSet.iUnion fun k ↦
        ((C₂.measurable_decoder k).comp (measurable_pi_apply k)) (measurableSet_singleton _).compl
    have hsub : {y | ∃ k, (concatWDMCode C₁ C₂ hn).decoder k (y k) ≠ m k} ⊆
        (π₁ ⁻¹' A₁) ∪ (π₂ ⁻¹' A₂) := by
      rintro y ⟨k, hk⟩
      by_cases h1 : C₁.decoder k (π₁ y k) = m₁ k
      · right
        refine ⟨k, fun h2 ↦ hk ?_⟩
        change finProdFinEquiv
            (C₁.decoder k (leftWindow n₁ n (by omega) (y k)),
             C₂.decoder k (rightWindow n₁ params.memoryLength n₂ n hn (y k))) = m k
        change C₁.decoder k (leftWindow n₁ n (by omega) (y k)) =
            (finProdFinEquiv.symm (m k)).1 at h1
        change C₂.decoder k (rightWindow n₁ params.memoryLength n₂ n hn (y k)) =
            (finProdFinEquiv.symm (m k)).2 at h2
        rw [h1, h2]
        exact finProdFinEquiv.apply_symm_apply (m k)
      · exact Or.inl ⟨k, h1⟩
    let μ := wdmBlockOutputMeasure params (fun k ↦ (concatWDMCode C₁ C₂ hn).encoder k (m k))
    have h1 : μ.real (π₁ ⁻¹' A₁) = f₁ m₁ := by
      rw [measureReal_def, ← Measure.map_apply hπ₁_meas hA₁_meas, ← measureReal_def]
      exact congrArg (fun ν : Measure (Fin params.numUsers → Fin n₁ → ℂ) ↦ ν.real A₁)
        (wdmBlockOutputMeasure_concatGuardSignal_map_left params hn
          (fun k ↦ C₁.encoder k (m₁ k)) (fun k ↦ C₂.encoder k (m₂ k)))
    have h2 : μ.real (π₂ ⁻¹' A₂) = f₂ m₂ := by
      rw [measureReal_def, ← Measure.map_apply hπ₂_meas hA₂_meas, ← measureReal_def]
      exact congrArg (fun ν : Measure (Fin params.numUsers → Fin n₂ → ℂ) ↦ ν.real A₂)
        (wdmBlockOutputMeasure_concatGuardSignal_map_right params hn
          (fun k ↦ C₁.encoder k (m₁ k)) (fun k ↦ C₂.encoder k (m₂ k)))
    calc μ.real {y | ∃ k, (concatWDMCode C₁ C₂ hn).decoder k (y k) ≠ m k}
        ≤ μ.real ((π₁ ⁻¹' A₁) ∪ (π₂ ⁻¹' A₂)) := measureReal_mono hsub
      _ ≤ μ.real (π₁ ⁻¹' A₁) + μ.real (π₂ ⁻¹' A₂) := measureReal_union_le _ _
      _ = f₁ m₁ + f₂ m₂ := by rw [h1, h2]
  have hequiv :
      (∑ m : ∀ k, Fin (M₁ k * M₂ k), (f₁ (e m).1 + f₂ (e m).2)) =
        ∑ p : (∀ k, Fin (M₁ k)) × (∀ k, Fin (M₂ k)), (f₁ p.1 + f₂ p.2) :=
    Fintype.sum_equiv e _ (fun p ↦ f₁ p.1 + f₂ p.2) (fun _ ↦ rfl)
  have hsum_le :
      (∑ m : ∀ k, Fin (M₁ k * M₂ k),
        (wdmBlockOutputMeasure params
            (fun k ↦ (concatWDMCode C₁ C₂ hn).encoder k (m k))).real
          {y | ∃ k, (concatWDMCode C₁ C₂ hn).decoder k (y k) ≠ m k}) ≤
        (∏ k : Fin params.numUsers, (M₂ k : ℝ)) * (∑ m₁, f₁ m₁) +
          (∏ k : Fin params.numUsers, (M₁ k : ℝ)) * (∑ m₂, f₂ m₂) := by
    refine le_trans (Finset.sum_le_sum fun m _ ↦ hterm m) ?_
    rw [hequiv, Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    simp [Finset.sum_const, Fintype.card_pi, Nat.cast_prod]
  have hP₁_pos : (0 : ℝ) < ∏ k : Fin params.numUsers, (M₁ k : ℝ) :=
    Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (hM₁ k)
  have hP₂_pos : (0 : ℝ) < ∏ k : Fin params.numUsers, (M₂ k : ℝ) :=
    Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (hM₂ k)
  rw [show (∏ k : Fin params.numUsers, ((M₁ k * M₂ k : ℕ) : ℝ)) =
      (∏ k : Fin params.numUsers, (M₁ k : ℝ)) * (∏ k : Fin params.numUsers, (M₂ k : ℝ)) by
    simp_rw [Nat.cast_mul, Finset.prod_mul_distrib]]
  refine le_trans (div_le_div_of_nonneg_right hsum_le (mul_pos hP₁_pos hP₂_pos).le) ?_
  field_simp; rfl

private def concatWDMCodeCast {params : WDMChannelParams} {n₁ n₂ n : ℕ}
    {M₁ M₂ M : Fin params.numUsers → ℕ}
    (C₁ : WDMCode params n₁ M₁) (C₂ : WDMCode params n₂ M₂)
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (hM : (fun k ↦ M₁ k * M₂ k) = M) : WDMCode params n M :=
  hM ▸ concatWDMCode C₁ C₂ hn

private lemma wdmCodeErrorProb_concatWDMCodeCast {params : WDMChannelParams} {n₁ n₂ n : ℕ}
    {M₁ M₂ M : Fin params.numUsers → ℕ}
    (C₁ : WDMCode params n₁ M₁) (C₂ : WDMCode params n₂ M₂)
    (hn : n₁ + 2 * params.memoryLength + n₂ ≤ n)
    (hM : (fun k ↦ M₁ k * M₂ k) = M)
    (hM₁ : ∀ k, 1 ≤ M₁ k) (hM₂ : ∀ k, 1 ≤ M₂ k) :
    wdmCodeErrorProb params (concatWDMCodeCast C₁ C₂ hn hM) ≤
      wdmCodeErrorProb params C₁ + wdmCodeErrorProb params C₂ := by
  subst hM; exact wdmCodeErrorProb_concatWDMCode_le params C₁ C₂ hn hM₁ hM₂

/-- Any interior scaled time-share `θ • timeShareTuple t R₁ R₂` (`t ∈ [0, 1]`, `θ ∈ (0, 1)`) of
two achievable rate tuples is achievable via `2 * M` guard-band block concatenation. -/
theorem smul_timeShareTuple_isAchievable (params : WDMChannelParams)
    {R₁ R₂ : Fin params.numUsers → ℝ}
    (hR₁ : IsAchievableRateTuple params R₁) (hR₂ : IsAchievableRateTuple params R₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAchievableRateTuple params (θ • timeShareTuple t R₁ R₂) := by
  rw [isAchievableRateTuple_iff] at hR₁ hR₂
  have hR'_nonneg : ∀ k, 0 ≤ (θ • timeShareTuple t R₁ R₂) k := fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, timeShareTuple_apply]
    exact mul_nonneg hθ.1.le (add_nonneg (mul_nonneg ht.1 (hR₁.1 k))
      (mul_nonneg (sub_nonneg.mpr ht.2) (hR₂.1 k)))
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · refine isAchievableRateTuple_mono params ((isAchievableRateTuple_iff _ _).mpr hR₂)
        hR'_nonneg fun k ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, timeShareTuple_apply, zero_mul, sub_zero, one_mul,
      zero_add]
    exact mul_le_of_le_one_left (hR₂.1 k) hθ.2.le
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt_one
  · refine isAchievableRateTuple_mono params ((isAchievableRateTuple_iff _ _).mpr hR₁)
        hR'_nonneg fun k ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, timeShareTuple_apply, one_mul, sub_self, zero_mul,
      add_zero]
    exact mul_le_of_le_one_left (hR₁.1 k) hθ.2.le
  rcases hR₁ with ⟨hR₁_nonneg, M₁, C₁, hrate₁, htend₁⟩
  rcases hR₂ with ⟨hR₂_nonneg, M₂, C₂, hrate₂, htend₂⟩
  let θ' : ℝ := (θ + 1) / 2
  have hθ_lt : θ < θ' := by dsimp only [θ']; linarith [hθ.2]
  have hθ'_lt_one : θ' < 1 := by dsimp only [θ']; linarith [hθ.2]
  have hθ'_pos : 0 < θ' := by dsimp only [θ']; linarith [hθ.1]
  let n₁ : ℕ → ℕ := fun n ↦ max 1 (Nat.floor (θ' * t * (n : ℝ)))
  let n₂ : ℕ → ℕ := fun n ↦ max 1 (Nat.floor (θ' * (1 - t) * (n : ℝ)))
  have hn₁_ge : ∀ n, 1 ≤ n₁ n := fun n ↦ le_max_left 1 _
  have hn₂_ge : ∀ n, 1 ≤ n₂ n := fun n ↦ le_max_left 1 _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * params.memoryLength + 2 : ℝ) / (1 - θ'))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ((θ' - θ) * t))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / ((θ' - θ) * (1 - t)))
  let N₀ : ℕ := max 1 (max N₁ (max N₂ N₃))
  have hN₀_ge : ∀ n, N₀ ≤ n →
      n₁ n + 2 * params.memoryLength + n₂ n ≤ n ∧
        θ * t * (n : ℝ) ≤ (n₁ n : ℝ) ∧ θ * (1 - t) * (n : ℝ) ≤ (n₂ n : ℝ) := by
    intro n hn
    have h1 : (N₁ : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have h2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn)
    have h3 : (N₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn)
    have h1' : (2 * params.memoryLength + 2 : ℝ) ≤ (1 - θ') * (n : ℝ) := by
      have hdiv := (div_lt_iff₀ (sub_pos.mpr hθ'_lt_one)).mp (hN₁.trans_le h1); linarith
    have h2' : 1 ≤ (θ' - θ) * t * (n : ℝ) := by
      have hdiv := (div_lt_iff₀ (mul_pos (sub_pos.mpr hθ_lt) ht_pos)).mp (hN₂.trans_le h2); linarith
    have h3' : 1 ≤ (θ' - θ) * (1 - t) * (n : ℝ) := by
      have hdiv := (div_lt_iff₀ (mul_pos (sub_pos.mpr hθ_lt) (sub_pos.mpr ht_lt_one))).mp
        (hN₃.trans_le h3)
      linarith
    have hn₁_real : (n₁ n : ℝ) ≤ 1 + θ' * t * (n : ℝ) := by
      dsimp only [n₁]; rw [Nat.cast_max, Nat.cast_one]
      have hfl := Nat.floor_le (show 0 ≤ θ' * t * (n : ℝ) by positivity)
      exact max_le (by linarith [show 0 ≤ θ' * t * (n : ℝ) by positivity]) (by linarith)
    have hn₂_real : (n₂ n : ℝ) ≤ 1 + θ' * (1 - t) * (n : ℝ) := by
      dsimp only [n₂]; rw [Nat.cast_max, Nat.cast_one]
      have hfl := Nat.floor_le (show 0 ≤ θ' * (1 - t) * (n : ℝ) by positivity)
      exact max_le (by linarith [show 0 ≤ θ' * (1 - t) * (n : ℝ) by positivity]) (by linarith)
    have hlen_real : ((n₁ n + 2 * params.memoryLength + n₂ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have hrate₁_n : θ * t * (n : ℝ) ≤ (n₁ n : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (θ' * t * (n : ℝ))
      have hle_max : (Nat.floor (θ' * t * (n : ℝ)) : ℝ) ≤ (n₁ n : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hrate₂_n : θ * (1 - t) * (n : ℝ) ≤ (n₂ n : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (θ' * (1 - t) * (n : ℝ))
      have hle_max : (Nat.floor (θ' * (1 - t) * (n : ℝ)) : ℝ) ≤ (n₂ n : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      linarith
    exact ⟨Nat.cast_le.mp hlen_real, hrate₁_n, hrate₂_n⟩
  let R' := θ • timeShareTuple t R₁ R₂
  let M : ℕ → Fin params.numUsers → ℕ := fun n k ↦
    if N₀ ≤ n then M₁ (n₁ n) k * M₂ (n₂ n) k else msgCount n (R' k)
  have hM_eq : ∀ n, N₀ ≤ n → (fun k ↦ M₁ (n₁ n) k * M₂ (n₂ n) k) = M n := by
    intro n hn; ext k; dsimp only [M]; split_ifs; rfl
  let C : ∀ n, WDMCode params n (M n) := fun n ↦
    if hn : N₀ ≤ n then
      concatWDMCodeCast (C₁ (n₁ n)) (C₂ (n₂ n)) (hN₀_ge n hn).1 (hM_eq n hn)
    else
      trivialWDMCode params n (M n) fun k ↦ by
        dsimp only [M]; split_ifs; exact one_le_msgCount n (R' k)
  rw [isAchievableRateTuple_iff]
  refine ⟨hR'_nonneg, M, C, ?_, ?_⟩
  · intro n hn1 k
    by_cases hn : N₀ ≤ n
    · have hMk_eq : M n k = M₁ (n₁ n) k * M₂ (n₂ n) k := by dsimp only [M]; split_ifs; rfl
      rw [hMk_eq]
      have hm₁ := hrate₁ (n₁ n) (hn₁_ge n) k
      have hm₂ := hrate₂ (n₂ n) (hn₂_ge n) k
      refine ⟨Nat.succ_le_of_lt (Nat.mul_pos hm₁.1 hm₂.1), ?_⟩
      have hm₁_pos : (0 : ℝ) < (M₁ (n₁ n) k : ℝ) := Nat.cast_pos.mpr hm₁.1
      have hm₂_pos : (0 : ℝ) < (M₂ (n₂ n) k : ℝ) := Nat.cast_pos.mpr hm₂.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlog₁ : (n₁ n : ℝ) * R₁ k ≤ Real.logb 2 (M₁ (n₁ n) k : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ (Nat.cast_pos.mpr (hn₁_ge n))).mp hm₁.2
      have hlog₂ : (n₂ n : ℝ) * R₂ k ≤ Real.logb 2 (M₂ (n₂ n) k : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ (Nat.cast_pos.mpr (hn₂_ge n))).mp hm₂.2
      have hge := hN₀_ge n hn
      have hprod_log :
          (n : ℝ) * R' k ≤ Real.logb 2 ((M₁ (n₁ n) k * M₂ (n₂ n) k : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Real.logb_mul hm₁_pos.ne' hm₂_pos.ne']
        have hr₁ := mul_le_mul_of_nonneg_right hge.2.1 (hR₁_nonneg k)
        have hr₂ := mul_le_mul_of_nonneg_right hge.2.2 (hR₂_nonneg k)
        have hR'k : (n : ℝ) * R' k = θ * t * (n : ℝ) * R₁ k + θ * (1 - t) * (n : ℝ) * R₂ k := by
          simp only [R', Pi.smul_apply, smul_eq_mul, timeShareTuple_apply]; ring
        linarith
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    · have hMk_eq : M n k = msgCount n (R' k) := by dsimp only [M]; split_ifs; rfl
      rw [hMk_eq]
      exact ⟨one_le_msgCount n (R' k), le_logb_msgCount_div hn1 (R' k)⟩
  · have hn₁_tend : Filter.Tendsto n₁ Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      obtain ⟨m, hm⟩ := exists_nat_gt ((b : ℝ) / (θ' * t))
      refine ⟨m, fun n hn ↦ le_trans (Nat.le_floor ?_) (le_max_right 1 _)⟩
      nlinarith [(div_lt_iff₀ (mul_pos hθ'_pos ht_pos)).mp (hm.trans_le (Nat.cast_le.mpr hn))]
    have hn₂_tend : Filter.Tendsto n₂ Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      obtain ⟨m, hm⟩ := exists_nat_gt ((b : ℝ) / (θ' * (1 - t)))
      refine ⟨m, fun n hn ↦ le_trans (Nat.le_floor ?_) (le_max_right 1 _)⟩
      nlinarith [(div_lt_iff₀ (mul_pos hθ'_pos (sub_pos.mpr ht_lt_one))).mp
        (hm.trans_le (Nat.cast_le.mpr hn))]
    have herr_sum_tend :
        Filter.Tendsto
          (fun n ↦ wdmCodeErrorProb params (C₁ (n₁ n)) + wdmCodeErrorProb params (C₂ (n₂ n)))
          Filter.atTop (nhds 0) := by
      simpa using (htend₁.comp hn₁_tend).add (htend₂.comp hn₂_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_sum_tend
      (Filter.Eventually.of_forall fun n ↦ wdmCodeErrorProb_nonneg params (C n)) ?_
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hC_eq :
        C n = concatWDMCodeCast (C₁ (n₁ n)) (C₂ (n₂ n)) (hN₀_ge n hn).1 (hM_eq n hn) := by
      dsimp only [C]
      split_ifs with h'
      · rfl
      · exact absurd hn h'
    rw [hC_eq]
    exact wdmCodeErrorProb_concatWDMCodeCast (C₁ (n₁ n)) (C₂ (n₂ n)) (hN₀_ge n hn).1
      (hM_eq n hn) (fun k ↦ (hrate₁ (n₁ n) (hn₁_ge n) k).1)
      (fun k ↦ (hrate₂ (n₂ n) (hn₂_ge n) k).1)

private lemma timeShareTuple_mem_capacityRegion_of_isAchievable (params : WDMChannelParams)
    {R₁ R₂ : Fin params.numUsers → ℝ}
    (hR₁ : IsAchievableRateTuple params R₁) (hR₂ : IsAchievableRateTuple params R₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeShareTuple t R₁ R₂ ∈ capacityRegion params := by
  let θ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hθ_mem : ∀ m : ℕ, θ m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hdiv_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
    have hdiv_lt : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hθ_tend : Filter.Tendsto θ Filter.atTop (nhds (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa [θ] using tendsto_const_nhds.sub hinv
  exact (isClosed_capacityRegion params).mem_of_tendsto
    (by simpa using hθ_tend.smul_const (timeShareTuple t R₁ R₂))
    (Filter.Eventually.of_forall fun m ↦
      achievableRateTuples_subset_capacityRegion params
        ((mem_achievableRateTuples_iff params _).mpr
          (smul_timeShareTuple_isAchievable params hR₁ hR₂ ht (hθ_mem m))))

/-- `capacityRegion params` is closed under time-sharing: for any `R₁, R₂ ∈ capacityRegion params`
and `t ∈ [0, 1]`, `timeShareTuple t R₁ R₂ ∈ capacityRegion params`. -/
theorem timeShareTuple_mem_capacityRegion (params : WDMChannelParams)
    {R₁ R₂ : Fin params.numUsers → ℝ}
    (hR₁ : R₁ ∈ capacityRegion params) (hR₂ : R₂ ∈ capacityRegion params)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeShareTuple t R₁ R₂ ∈ capacityRegion params := by
  rw [capacityRegion_def] at hR₁ hR₂
  have hhalf : ∀ x ∈ achievableRateTuples params, ∀ y ∈ closure (achievableRateTuples params),
      timeShareTuple t x y ∈ capacityRegion params := fun x hx y hy ↦
    closure_minimal
      (fun z hz ↦ timeShareTuple_mem_capacityRegion_of_isAchievable params
        ((mem_achievableRateTuples_iff params x).mp hx)
        ((mem_achievableRateTuples_iff params z).mp hz) ht)
      ((isClosed_capacityRegion params).preimage
        (continuous_pi fun k ↦ continuous_const.add (continuous_const.mul (continuous_apply k)))) hy
  exact closure_minimal (fun x hx ↦ hhalf x hx R₂ hR₂)
    ((isClosed_capacityRegion params).preimage
      (continuous_pi fun k ↦ (continuous_const.mul (continuous_apply k)).add continuous_const)) hR₁

/-- Convexity of the operational capacity region `capacityRegion params`. -/
theorem convex_capacityRegion (params : WDMChannelParams) :
    Convex ℝ (capacityRegion params) := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  have heq : a • R₁ + b • R₂ = timeShareTuple a R₁ R₂ := by
    ext k; simp [show b = 1 - a by linarith]
  rw [heq]
  exact timeShareTuple_mem_capacityRegion params hR₁ hR₂ ⟨ha, by linarith⟩

/-- The convex hull of any subset of `capacityRegion params` is contained in
`capacityRegion params`. -/
theorem convexHull_subset_capacityRegion (params : WDMChannelParams)
    {S : Set (Fin params.numUsers → ℝ)} (hS : S ⊆ capacityRegion params) :
    convexHull ℝ S ⊆ capacityRegion params :=
  convexHull_min hS (convex_capacityRegion params)

/-- The convex hull of any inner bound is an inner bound. -/
theorem isInnerBound_convexHull (params : WDMChannelParams)
    {S : Set (Fin params.numUsers → ℝ)} (hS : IsInnerBound params S) :
    IsInnerBound params (convexHull ℝ S) :=
  (isInnerBound_iff _ _).mpr
    (convexHull_subset_capacityRegion params ((isInnerBound_iff _ _).mp hS))

end TimeSharing

end Papers.arxiv_2110_09405

end
