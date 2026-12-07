module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Goal Seeking
   Quadratic Unconstrained Binary Optimization", arXiv:2103.12951 (v2),
   https://arxiv.org/abs/2103.12951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12951.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2, Tabu Search Soundness, Non-Starvation, and Diversity Bounds

Formalizes Lemma 2, Algorithm 1 (Tabu Search Heuristic) soundness and non-starvation guarantees,
and the Section 4–5 diversity and multi-target extensions from Verma and Lewis
(`arXiv:2103.12951v2`).

## Main declarations

- **Lemma 2 (`AF(x^*) ≤ 0` iff satisficing)**: `lemma2_exact`, `lemma2_interval`,
  `lemma2_goalAF_nonpos_iff`.
- **Tabu Search soundness (Algorithm 1)**: `tabuStep_isBinaryVec`, `tabuSearch_isBinaryVec`,
  `tabuSearch_goalAF_nonpos`, `tabuSearch_sound`.
- **Non-starvation & Hamming-1 trajectory when `maxTenure < n`**: `tabuIndices`,
  `ValidTenureSchedule`, `validTenureSchedule_zero`, `validTenureSchedule_updateTenure`,
  `ValidTenureSchedule.card_tabuIndices_le`, `ValidTenureSchedule.le_card_nonTabuIndices`,
  `ValidTenureSchedule.nonTabuIndices_nonempty`, `tabuStep_validTenureSchedule`,
  `tabuSearchLoop_validTenureSchedule`, `tabuStep_hammingDist_eq_one`, `tabuStep_best_nonTabu`.
- **Diversity & multi-target extensions (Sections 4–5)**: `int_open_interval_iff_closed`,
  `meanHammingDist_nonneg`, `meanHammingDist_eq_zero_of_card_le_one`, `meanHammingDist_le_dim`,
  `meanHammingDist_pair_oneFlip`, `weightedMultiGoalAF_nonpos_iff`, `twoTargetExactAF_nonpos_iff`.
- **Non-vacuity concrete witnesses**: `sampleQ`, `sampleQ_isSymm`, `sampleExactSat_witness`,
  `sampleIntervalSat_witness`, `sampleTabuSearch_mem`.

## Source correspondence

Corresponds to `targetQv8a.tex` (`arXiv:2103.12951v2`):

- Section 2 Lemma 2 (lines 202–209): `lemma2_exact`, `lemma2_interval`,
  `lemma2_goalAF_nonpos_iff`.
- Section 3 Algorithm 1 (``, lines 219–250): `tabuStep_isBinaryVec`,
  `tabuSearch_isBinaryVec`, `tabuSearch_goalAF_nonpos`, `tabuSearch_sound`,
  `ValidTenureSchedule`, `tabuSearchLoop_validTenureSchedule`, `tabuStep_hammingDist_eq_one`,
  and `tabuStep_best_nonTabu`.
- Section 4 & Section 5 (lines 329–370): `int_open_interval_iff_closed`,
  `meanHammingDist_nonneg`, `meanHammingDist_eq_zero_of_card_le_one`, `meanHammingDist_le_dim`,
  `meanHammingDist_pair_oneFlip`, `weightedMultiGoalAF_nonpos_iff`, `twoTargetExactAF_nonpos_iff`.

## Formalization Notes

None in these sections; all claims in Lemma 2, Algorithm 1, and Sections 4–5 hold under the
stated hypotheses (with `lb ≤ ub` made explicit via `GoalVariant.WellFormed`).
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2103_12951

/-! ### Lemma 2: Achievement function nonpositivity characterizes satisficing solutions -/

section Lemma2

variable {ι : Type*} [Fintype ι]

/-- **Lemma 2 (Exact variant, lines 202–209)**: for binary `x ∈ {0, 1}^ι`, the exact achievement
function `(xᵀ Q x - t)^2` is nonpositive if and only if `x` is a satisficing solution with
`xᵀ Q x = t`. -/
theorem lemma2_exact (Q : Matrix ι ι ℝ) (t : ℝ) {x : ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    exactAF Q t x ≤ 0 ↔ IsExactGoalSat Q t x := by
  rw [exactAF_def, isExactGoalSat_iff]
  constructor
  · intro hle
    have hzero : (x ⬝ᵥ Q *ᵥ x - t) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact ⟨hx, sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)⟩
  · rintro ⟨_, heq⟩
    rw [heq, sub_self]
    norm_num

/-- **Lemma 2 (Interval variant, lines 202–209)**: for `lb ≤ ub` and binary `x ∈ {0, 1}^ι`, the
interval achievement function `(xᵀ Q x - lb)(xᵀ Q x - ub)` is nonpositive if and only if
`xᵀ Q x ∈ [lb, ub]`. -/
theorem lemma2_interval (Q : Matrix ι ι ℝ) {lb ub : ℝ} (hlb : lb ≤ ub) {x : ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    intervalAF Q lb ub x ≤ 0 ↔ IsIntervalGoalSat Q lb ub x := by
  rw [intervalAF_def, isIntervalGoalSat_iff, Set.mem_Icc]
  constructor
  · intro hle
    refine ⟨hx, ?_⟩
    rcases mul_nonpos_iff.mp hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨_, h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- **Lemma 2 (Unified form)**: for any well-formed goal variant `v` and binary `x ∈ {0, 1}^ι`,
`goalAF Q v x ≤ 0` holds if and only if `IsGoalSat Q v x`. -/
theorem lemma2_goalAF_nonpos_iff (Q : Matrix ι ι ℝ) {v : GoalVariant} (hv : v.WellFormed)
    {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    goalAF Q v x ≤ 0 ↔ IsGoalSat Q v x := by
  cases v with
  | exact t => exact lemma2_exact Q t hx
  | interval lb ub => exact lemma2_interval Q hv hx

end Lemma2

/-! ### Section 3 Algorithm 1: Soundness and non-starvation of Tabu Search -/

section TabuSearchSoundness

private lemma tabuStep_of_nonempty {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) (st : TabuState n) (hS : (nonTabuIndices st.tenure).Nonempty) :
    tabuStep Q v maxTenure st =
      let iStar := bestNonTabuIndex Q v st.xCurr (nonTabuIndices st.tenure) hS
      let xNext := oneFlip st.xCurr iStar
      let tenureNext := updateTenure st.tenure iStar maxTenure
      let collectedNext := if goalAF Q v xNext ≤ 0 then xNext :: st.collected else st.collected
      { xCurr := xNext, tenure := tenureNext, collected := collectedNext } := by
  change (if h : (nonTabuIndices st.tenure).Nonempty then _ else _) = _
  split_ifs; rfl

private lemma tabuStep_of_not_nonempty {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) (st : TabuState n) (hS : ¬ (nonTabuIndices st.tenure).Nonempty) :
    tabuStep Q v maxTenure st = { st with tenure := fun j ↦ st.tenure j - 1 } := by
  change (if h : (nonTabuIndices st.tenure).Nonempty then _ else _) = _
  split_ifs; rfl

/-- Every step of `tabuStep` preserves binarity of `st.xCurr`. -/
theorem tabuStep_isBinaryVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) {st : TabuState n} (hx : UnitCommitment.IsBinaryVec st.xCurr) :
    UnitCommitment.IsBinaryVec (tabuStep Q v maxTenure st).xCurr := by
  by_cases hS : (nonTabuIndices st.tenure).Nonempty
  · rw [tabuStep_of_nonempty Q v maxTenure st hS]
    exact isBinaryVec_oneFlip hx _
  · rw [tabuStep_of_not_nonempty Q v maxTenure st hS]
    exact hx

private lemma tabuSearchLoop_collected_isBinaryVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : GoalVariant) (maxTenure : ℕ) :
    ∀ (k : ℕ) (st : TabuState n),
      UnitCommitment.IsBinaryVec st.xCurr →
      (∀ x ∈ st.collected, UnitCommitment.IsBinaryVec x) →
      ∀ x ∈ (tabuSearchLoop Q v maxTenure k st).collected, UnitCommitment.IsBinaryVec x
  | 0, st, _, hcol, x, hxMem => hcol x hxMem
  | k + 1, st, hx, hcol, x, hxMem => by
    rw [tabuSearchLoop_succ] at hxMem
    refine tabuSearchLoop_collected_isBinaryVec Q v maxTenure k (tabuStep Q v maxTenure st)
      (tabuStep_isBinaryVec Q v maxTenure hx) ?_ x hxMem
    intro y hyMem
    by_cases hS : (nonTabuIndices st.tenure).Nonempty
    · rw [tabuStep_of_nonempty Q v maxTenure st hS] at hyMem
      dsimp only at hyMem
      split_ifs at hyMem with hAF
      · rcases List.mem_cons.mp hyMem with rfl | hyOld
        · exact isBinaryVec_oneFlip hx _
        · exact hcol y hyOld
      · exact hcol y hyMem
    · rw [tabuStep_of_not_nonempty Q v maxTenure st hS] at hyMem
      exact hcol y hyMem

private lemma tabuSearchLoop_collected_goalAF_nonpos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : GoalVariant) (maxTenure : ℕ) :
    ∀ (k : ℕ) (st : TabuState n),
      (∀ x ∈ st.collected, goalAF Q v x ≤ 0) →
      ∀ x ∈ (tabuSearchLoop Q v maxTenure k st).collected, goalAF Q v x ≤ 0
  | 0, st, hcol, x, hxMem => hcol x hxMem
  | k + 1, st, hcol, x, hxMem => by
    rw [tabuSearchLoop_succ] at hxMem
    refine tabuSearchLoop_collected_goalAF_nonpos Q v maxTenure k (tabuStep Q v maxTenure st)
      ?_ x hxMem
    intro y hyMem
    by_cases hS : (nonTabuIndices st.tenure).Nonempty
    · rw [tabuStep_of_nonempty Q v maxTenure st hS] at hyMem
      dsimp only at hyMem
      split_ifs at hyMem with hAF
      · rcases List.mem_cons.mp hyMem with rfl | hyOld
        · exact hAF
        · exact hcol y hyOld
      · exact hcol y hyMem
    · rw [tabuStep_of_not_nonempty Q v maxTenure st hS] at hyMem
      exact hcol y hyMem

/-- Every vector returned by `tabuSearch` starting from a binary initial vector `xInit` is
binary. -/
theorem tabuSearch_isBinaryVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure K : ℕ) {xInit : Fin n → ℝ} (hx : UnitCommitment.IsBinaryVec xInit) :
    ∀ x ∈ tabuSearch Q v maxTenure K xInit, UnitCommitment.IsBinaryVec x := by
  simp only [tabuSearch_def, List.mem_toFinset]
  intro x hxMem
  exact tabuSearchLoop_collected_isBinaryVec Q v maxTenure K
    { xCurr := xInit, tenure := 0, collected := [] } hx (by simp) x hxMem

/-- Every vector returned by `tabuSearch` satisfies `goalAF Q v x ≤ 0`. -/
theorem tabuSearch_goalAF_nonpos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure K : ℕ) (xInit : Fin n → ℝ) :
    ∀ x ∈ tabuSearch Q v maxTenure K xInit, goalAF Q v x ≤ 0 := by
  simp only [tabuSearch_def, List.mem_toFinset]
  intro x hxMem
  exact tabuSearchLoop_collected_goalAF_nonpos Q v maxTenure K
    { xCurr := xInit, tenure := 0, collected := [] } (by simp) x hxMem

/-- **Soundness of Algorithm 1**: for any well-formed goal variant `v` and binary starting point
`xInit`, every vector returned by `tabuSearch` is a genuine satisficing solution
`IsGoalSat Q v x`. -/
theorem tabuSearch_sound {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {v : GoalVariant}
    (hv : v.WellFormed) (maxTenure K : ℕ) {xInit : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec xInit) :
    ∀ x ∈ tabuSearch Q v maxTenure K xInit, IsGoalSat Q v x := by
  intro x hxMem
  exact (lemma2_goalAF_nonpos_iff Q hv (tabuSearch_isBinaryVec Q v maxTenure K hx x hxMem)).mp
    (tabuSearch_goalAF_nonpos Q v maxTenure K xInit x hxMem)

/-- Set of variable indices currently marked tabu (`0 < tenure i`). -/
@[expose] def tabuIndices {n : ℕ} (tenure : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < tenure i

lemma tabuIndices_def {n : ℕ} (tenure : Fin n → ℕ) :
    tabuIndices tenure = Finset.univ.filter fun i ↦ 0 < tenure i := rfl

@[simp, grind =]
lemma mem_tabuIndices {n : ℕ} (tenure : Fin n → ℕ) (i : Fin n) :
    i ∈ tabuIndices tenure ↔ 0 < tenure i := by
  simp [tabuIndices]

/-- Schedule invariant on tabu tenures: currently tabu variables (`0 < tenure i`) carry pairwise
distinct tenures in `{1, ..., maxTenure}`, so at most `maxTenure` variables can be tabu at once. -/
@[expose] def ValidTenureSchedule {n : ℕ} (maxTenure : ℕ) (tenure : Fin n → ℕ) : Prop :=
  Set.InjOn tenure (tabuIndices tenure) ∧
    ∀ i ∈ tabuIndices tenure, 1 ≤ tenure i ∧ tenure i ≤ maxTenure

lemma validTenureSchedule_def {n : ℕ} (maxTenure : ℕ) (tenure : Fin n → ℕ) :
    ValidTenureSchedule maxTenure tenure =
      (Set.InjOn tenure (tabuIndices tenure) ∧
        ∀ i ∈ tabuIndices tenure, 1 ≤ tenure i ∧ tenure i ≤ maxTenure) := rfl

/-- The all-zero initial tenure vector satisfies `ValidTenureSchedule maxTenure`. -/
theorem validTenureSchedule_zero (n maxTenure : ℕ) :
    ValidTenureSchedule maxTenure (0 : Fin n → ℕ) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

private lemma validTenureSchedule_pred {n maxTenure : ℕ} {tenure : Fin n → ℕ}
    (hValid : ValidTenureSchedule maxTenure tenure) :
    ValidTenureSchedule maxTenure (fun j ↦ tenure j - 1) := by
  refine ⟨?_, ?_⟩
  · intro i hi j hj heq
    rw [Finset.mem_coe, mem_tabuIndices] at hi hj
    dsimp only at hi hj heq
    have hi0 : i ∈ tabuIndices tenure := (mem_tabuIndices tenure i).mpr (by omega)
    have hj0 : j ∈ tabuIndices tenure := (mem_tabuIndices tenure j).mpr (by omega)
    exact hValid.1 hi0 hj0 (by omega)
  · intro i hi
    rw [mem_tabuIndices] at hi
    dsimp only at hi ⊢
    have hi0 : i ∈ tabuIndices tenure := (mem_tabuIndices tenure i).mpr (by omega)
    rcases hValid.2 i hi0 with ⟨hlo, hhi⟩
    omega

/-- Flipping a non-tabu variable `iStar` (`tenure iStar = 0`) and assigning it tenure `maxTenure`
while decrementing all other positive tenures preserves `ValidTenureSchedule maxTenure`. -/
theorem validTenureSchedule_updateTenure {n maxTenure : ℕ} {tenure : Fin n → ℕ}
    (hValid : ValidTenureSchedule maxTenure tenure) {iStar : Fin n} (hiStar : tenure iStar = 0) :
    ValidTenureSchedule maxTenure (updateTenure tenure iStar maxTenure) := by
  refine ⟨?_, ?_⟩
  · intro i hi j hj heq
    rw [Finset.mem_coe, mem_tabuIndices] at hi hj
    by_cases h1 : i = iStar <;> by_cases h2 : j = iStar
    · exact h1.trans h2.symm
    · exfalso
      subst h1
      simp only [updateTenure_apply_self, updateTenure_apply_of_ne tenure h2] at hi hj heq
      have hj0 : j ∈ tabuIndices tenure := (mem_tabuIndices tenure j).mpr (by omega)
      rcases hValid.2 j hj0 with ⟨hlo, hhi⟩
      omega
    · exfalso
      subst h2
      simp only [updateTenure_apply_of_ne tenure h1, updateTenure_apply_self] at hi hj heq
      have hi0 : i ∈ tabuIndices tenure := (mem_tabuIndices tenure i).mpr (by omega)
      rcases hValid.2 i hi0 with ⟨hlo, hhi⟩
      omega
    · simp only [updateTenure_apply_of_ne tenure h1,
        updateTenure_apply_of_ne tenure h2] at hi hj heq
      have hi0 : i ∈ tabuIndices tenure := (mem_tabuIndices tenure i).mpr (by omega)
      have hj0 : j ∈ tabuIndices tenure := (mem_tabuIndices tenure j).mpr (by omega)
      exact hValid.1 hi0 hj0 (by omega)
  · intro i hi
    rw [mem_tabuIndices] at hi
    by_cases h1 : i = iStar
    · subst h1
      simp only [updateTenure_apply_self] at hi ⊢
      omega
    · simp only [updateTenure_apply_of_ne tenure h1] at hi ⊢
      have hi0 : i ∈ tabuIndices tenure := (mem_tabuIndices tenure i).mpr (by omega)
      rcases hValid.2 i hi0 with ⟨hlo, hhi⟩
      omega

/-- Under a valid tenure schedule, at most `maxTenure` variables are tabu simultaneously. -/
theorem ValidTenureSchedule.card_tabuIndices_le {n maxTenure : ℕ} {tenure : Fin n → ℕ}
    (hValid : ValidTenureSchedule maxTenure tenure) :
    (tabuIndices tenure).card ≤ maxTenure := by
  have hsub : (tabuIndices tenure).image tenure ⊆ Finset.Icc 1 maxTenure := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr (hValid.2 i hi)
  have hcard_img : ((tabuIndices tenure).image tenure).card = (tabuIndices tenure).card :=
    Finset.card_image_of_injOn hValid.1
  have hle := Finset.card_le_card hsub
  rw [hcard_img, Nat.card_Icc] at hle
  omega

/-- Under a valid tenure schedule, at least `n - maxTenure` variables remain non-tabu. -/
theorem ValidTenureSchedule.le_card_nonTabuIndices {n maxTenure : ℕ} {tenure : Fin n → ℕ}
    (hValid : ValidTenureSchedule maxTenure tenure) :
    n - maxTenure ≤ (nonTabuIndices tenure).card := by
  have hunion : nonTabuIndices tenure ∪ tabuIndices tenure = Finset.univ := by
    ext i
    simp [nonTabuIndices_def, tabuIndices_def]
    omega
  have hdisj : Disjoint (nonTabuIndices tenure) (tabuIndices tenure) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [mem_nonTabuIndices, mem_tabuIndices] at h1 h2
    omega
  have hsum : (nonTabuIndices tenure).card + (tabuIndices tenure).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle := hValid.card_tabuIndices_le
  omega

/-- **Non-starvation**: whenever `maxTenure < n`, any valid tenure schedule leaves at least one
variable non-tabu (`1 ≤ n - maxTenure ≤ (nonTabuIndices tenure).card`). -/
theorem ValidTenureSchedule.nonTabuIndices_nonempty {n maxTenure : ℕ} {tenure : Fin n → ℕ}
    (hValid : ValidTenureSchedule maxTenure tenure) (hlt : maxTenure < n) :
    (nonTabuIndices tenure).Nonempty := by
  have hcard := hValid.le_card_nonTabuIndices
  exact Finset.card_pos.mp (by omega)

/-- `tabuStep` preserves `ValidTenureSchedule maxTenure`. -/
theorem tabuStep_validTenureSchedule {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) {st : TabuState n} (hValid : ValidTenureSchedule maxTenure st.tenure) :
    ValidTenureSchedule maxTenure (tabuStep Q v maxTenure st).tenure := by
  by_cases hS : (nonTabuIndices st.tenure).Nonempty
  · rw [tabuStep_of_nonempty Q v maxTenure st hS]
    have hiStar : st.tenure (bestNonTabuIndex Q v st.xCurr (nonTabuIndices st.tenure) hS) = 0 :=
      (mem_nonTabuIndices st.tenure _).mp
        (bestNonTabuIndex_mem Q v st.xCurr (nonTabuIndices st.tenure) hS)
    exact validTenureSchedule_updateTenure hValid hiStar
  · rw [tabuStep_of_not_nonempty Q v maxTenure st hS]
    exact validTenureSchedule_pred hValid

/-- `tabuSearchLoop` preserves `ValidTenureSchedule maxTenure` across arbitrarily many steps. -/
theorem tabuSearchLoop_validTenureSchedule {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : GoalVariant) (maxTenure : ℕ) :
    ∀ (k : ℕ) {st : TabuState n},
      ValidTenureSchedule maxTenure st.tenure →
      ValidTenureSchedule maxTenure (tabuSearchLoop Q v maxTenure k st).tenure
  | 0, _, hValid => hValid
  | k + 1, st, hValid => by
    rw [tabuSearchLoop_succ]
    exact tabuSearchLoop_validTenureSchedule Q v maxTenure k
      (tabuStep_validTenureSchedule Q v maxTenure hValid)

/-- When `maxTenure < n` and `st.tenure` is valid, every iteration of `tabuStep` moves to a
strict Hamming-distance-`1` neighbor of `st.xCurr`. -/
theorem tabuStep_hammingDist_eq_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    {maxTenure : ℕ} (hlt : maxTenure < n) {st : TabuState n}
    (hValid : ValidTenureSchedule maxTenure st.tenure)
    (hx : UnitCommitment.IsBinaryVec st.xCurr) :
    hammingDist st.xCurr (tabuStep Q v maxTenure st).xCurr = 1 := by
  have hS : (nonTabuIndices st.tenure).Nonempty := hValid.nonTabuIndices_nonempty hlt
  rw [tabuStep_of_nonempty Q v maxTenure st hS]
  exact hammingDist_oneFlip hx _

/-- When `maxTenure < n` and `st.tenure` is valid, `tabuStep` selects a non-tabu one-flip
neighbor whose achievement function value is minimal among all non-tabu one-flip moves. -/
theorem tabuStep_best_nonTabu {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    {maxTenure : ℕ} (hlt : maxTenure < n) {st : TabuState n}
    (hValid : ValidTenureSchedule maxTenure st.tenure)
    {j : Fin n} (hj : j ∈ nonTabuIndices st.tenure) :
    goalAF Q v (tabuStep Q v maxTenure st).xCurr ≤ goalAF Q v (oneFlip st.xCurr j) := by
  have hS : (nonTabuIndices st.tenure).Nonempty := hValid.nonTabuIndices_nonempty hlt
  rw [tabuStep_of_nonempty Q v maxTenure st hS]
  exact bestNonTabuIndex_le Q v st.xCurr (nonTabuIndices st.tenure) hS hj

end TabuSearchSoundness

/-! ### Sections 4 & 5: Integer interval conversion, diversity bounds, and multi-target AFs -/

section DiversityAndMultiTargetProperties

/-- **Section 4 integer open-to-closed interval equivalence**: for an integer QUBO matrix `Q` and
integer vector `x`, strict bounds `lb < xᵀ Q x < ub` are equivalent to
`lb + 1 ≤ xᵀ Q x ≤ ub - 1`. -/
theorem int_open_interval_iff_closed {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℤ) (x : ι → ℤ)
    (lb ub : ℤ) :
    lb < x ⬝ᵥ Q *ᵥ x ∧ x ⬝ᵥ Q *ᵥ x < ub ↔
      lb + 1 ≤ x ⬝ᵥ Q *ᵥ x ∧ x ⬝ᵥ Q *ᵥ x ≤ ub - 1 := by
  omega

/-- The mean pairwise Hamming distance `meanHammingDist S` is always nonnegative. -/
theorem meanHammingDist_nonneg {n : ℕ} (S : Finset (Fin n → ℝ)) :
    0 ≤ meanHammingDist S := by
  rw [meanHammingDist_def]
  have hdenom : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hpos
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact div_nonneg (Nat.cast_nonneg _) hdenom

/-- For `|S| ≤ 1`, `meanHammingDist S` equals `0` (under Lean's totalized division by zero). -/
theorem meanHammingDist_eq_zero_of_card_le_one {n : ℕ} {S : Finset (Fin n → ℝ)}
    (hS : S.card ≤ 1) :
    meanHammingDist S = 0 := by
  rw [meanHammingDist_def]
  have hcases : S.card = 0 ∨ S.card = 1 := by omega
  rcases hcases with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For `2 ≤ |S|`, the mean pairwise Hamming distance of `S ⊆ ℝ^n` is bounded above by `n`. -/
theorem meanHammingDist_le_dim {n : ℕ} {S : Finset (Fin n → ℝ)} (hS : 2 ≤ S.card) :
    meanHammingDist S ≤ (n : ℝ) := by
  rw [meanHammingDist_def]
  have hsum_le : orderedPairHammingSum S ≤ S.card * ((S.card - 1) * n) := by
    rw [orderedPairHammingSum_def]
    calc
      ∑ x ∈ S, ∑ y ∈ S, hammingDist x y
          ≤ ∑ _x ∈ S, (S.card - 1) * n := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [← Finset.add_sum_erase S _ hx, hammingDist_self, zero_add]
            calc
              ∑ y ∈ S.erase x, hammingDist x y
                  ≤ ∑ _y ∈ S.erase x, n := by
                    refine Finset.sum_le_sum fun y _ ↦ ?_
                    rw [hammingDist]
                    calc
                      (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card
                          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                      _ = n := Finset.card_fin n
              _ = (S.erase x).card * n := by simp
              _ = (S.card - 1) * n := by rw [Finset.card_erase_of_mem hx]
      _ = S.card * ((S.card - 1) * n) := by simp
  have hsub_cast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ S.card by omega), Nat.cast_one]
  have hsum_real :
      (orderedPairHammingSum S : ℝ) ≤ ((S.card : ℝ) * ((S.card : ℝ) - 1)) * (n : ℝ) := by
    have hcast : (orderedPairHammingSum S : ℝ) ≤ (S.card * ((S.card - 1) * n) : ℕ) :=
      Nat.cast_le.mpr hsum_le
    push_cast [hsub_cast] at hcast
    linarith
  have hcard_ge : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.mpr hS
  have hdenom_pos : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
  exact (div_le_iff₀ hdenom_pos).mpr (by linarith)

/-- A binary vector `x` paired with a one-flip neighbor `oneFlip x i` has mean Hamming distance
`1`. -/
theorem meanHammingDist_pair_oneFlip {n : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (i : Fin n) :
    let := Classical.decEq (Fin n → ℝ)
    meanHammingDist ({x, oneFlip x i} : Finset (Fin n → ℝ)) = 1 := by
  intro inst
  have hne : x ≠ oneFlip x i := (oneFlip_ne_self hx i).symm
  rw [meanHammingDist_def, orderedPairHammingSum_def, Finset.card_pair hne]
  rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  rw [hammingDist_self, hammingDist_self, hammingDist_comm (oneFlip x i) x,
    hammingDist_oneFlip hx i]
  norm_num

/-- **Section 5 weighted multi-target characterization**: for strictly positive weights
`w₁, w₂ > 0`, `weightedMultiGoalAF Q₁ Q₂ t₁ t₂ w₁ w₂ x ≤ 0` holds if and only if `x` simultaneously
satisfies `xᵀ Q₁ x = t₁` and `xᵀ Q₂ x = t₂`. -/
theorem weightedMultiGoalAF_nonpos_iff {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (x : ι → ℝ) :
    weightedMultiGoalAF Q₁ Q₂ t₁ t₂ w₁ w₂ x ≤ 0 ↔
      x ⬝ᵥ Q₁ *ᵥ x = t₁ ∧ x ⬝ᵥ Q₂ *ᵥ x = t₂ := by
  rw [weightedMultiGoalAF_def]
  constructor
  · intro hle
    have ha : 0 ≤ exactAF Q₁ t₁ x := exactAF_nonneg Q₁ t₁ x
    have hb : 0 ≤ exactAF Q₂ t₂ x := exactAF_nonneg Q₂ t₂ x
    have hwa : 0 ≤ w₁ * exactAF Q₁ t₁ x := mul_nonneg hw₁.le ha
    have hwb : 0 ≤ w₂ * exactAF Q₂ t₂ x := mul_nonneg hw₂.le hb
    have hwa0 : w₁ * exactAF Q₁ t₁ x ≤ 0 := by linarith
    have hwb0 : w₂ * exactAF Q₂ t₂ x ≤ 0 := by linarith
    have ha0 : exactAF Q₁ t₁ x = 0 := by
      rcases mul_nonpos_iff.mp hwa0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact le_antisymm h2 ha
      · linarith
    have hb0 : exactAF Q₂ t₂ x = 0 := by
      rcases mul_nonpos_iff.mp hwb0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact le_antisymm h2 hb
      · linarith
    rw [exactAF_def, sq_eq_zero_iff, sub_eq_zero] at ha0 hb0
    exact ⟨ha0, hb0⟩
  · rintro ⟨h1, h2⟩
    rw [exactAF_def, exactAF_def, h1, h2]
    norm_num

/-- **Section 5 disjunctive two-target characterization**: `twoTargetExactAF Q t₁ t₂ x ≤ 0` holds
if and only if `xᵀ Q x = t₁` or `xᵀ Q x = t₂`. -/
theorem twoTargetExactAF_nonpos_iff {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (x : ι → ℝ) :
    twoTargetExactAF Q t₁ t₂ x ≤ 0 ↔ x ⬝ᵥ Q *ᵥ x = t₁ ∨ x ⬝ᵥ Q *ᵥ x = t₂ := by
  rw [twoTargetExactAF_def]
  constructor
  · intro hle
    have ha : 0 ≤ exactAF Q t₁ x := exactAF_nonneg Q t₁ x
    have hb : 0 ≤ exactAF Q t₂ x := exactAF_nonneg Q t₂ x
    have hprod : exactAF Q t₁ x * exactAF Q t₂ x = 0 :=
      le_antisymm hle (mul_nonneg ha hb)
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left
      rw [exactAF_def, sq_eq_zero_iff, sub_eq_zero] at h1
      exact h1
    · right
      rw [exactAF_def, sq_eq_zero_iff, sub_eq_zero] at h2
      exact h2
  · rintro (h1 | h2)
    · simp [h1]
    · simp [h2]

end DiversityAndMultiTargetProperties

/-! ### Non-vacuity concrete 3 × 3 symmetric QUBO witnesses -/

section ConcreteWitnesses

/-- Concrete `3 × 3` symmetric tridiagonal QUBO matrix with diagonal `(2, 3, 2)` and off-diagonal
entries `-1` on adjacent indices. -/
@[expose] def sampleQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 1 then 3 else 2)
    else if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then -1 else 0

lemma sampleQ_def :
    sampleQ =
      Matrix.of fun i j ↦
        if i = j then (if i = 1 then 3 else 2)
        else if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then -1 else 0 := rfl

@[simp, grind =]
lemma sampleQ_apply (i j : Fin 3) :
    sampleQ i j =
      if i = j then (if i = 1 then 3 else 2)
      else if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then -1 else 0 := rfl

/-- `sampleQ` is symmetric. -/
theorem sampleQ_isSymm : sampleQ.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleQ]

/-- `(1, 1, 0)` satisfies `sampleQ` with exact target `3` (`2 + 3 - 1 - 1 = 3`). -/
theorem sampleExactSat_witness :
    IsExactGoalSat sampleQ 3 (fun i : Fin 3 ↦ if i.1 < 2 then 1 else 0) := by
  rw [isExactGoalSat_iff]
  refine ⟨?_, ?_⟩
  · rw [UnitCommitment.isBinaryVec_iff]
    intro i
    fin_cases i <;> simp
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, sampleQ]
    norm_num

/-- `(1, 0, 1)` satisfies `sampleQ` in the target interval `[2, 4]` (`2 + 2 = 4`). -/
theorem sampleIntervalSat_witness :
    IsIntervalGoalSat sampleQ 2 4 (fun i : Fin 3 ↦ if i = 1 then 0 else 1) := by
  rw [isIntervalGoalSat_iff, Set.mem_Icc]
  refine ⟨?_, ?_, ?_⟩
  · rw [UnitCommitment.isBinaryVec_iff]
    intro i
    fin_cases i <;> simp
  · have hval :
        (fun i : Fin 3 ↦ if i = 1 then 0 else 1) ⬝ᵥ sampleQ *ᵥ
          (fun i : Fin 3 ↦ if i = 1 then 0 else 1) = 4 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, sampleQ]
      norm_num
    linarith
  · have hval :
        (fun i : Fin 3 ↦ if i = 1 then 0 else 1) ⬝ᵥ sampleQ *ᵥ
          (fun i : Fin 3 ↦ if i = 1 then 0 else 1) = 4 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, sampleQ]
      norm_num
    linarith

private lemma sample_exactAF_oneFlip_zero :
    goalAF sampleQ (.exact 2) (oneFlip (0 : Fin 3 → ℝ) 0) = 0 := by
  simp [goalAF_exact, oneFlip_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three, sampleQ]

private lemma sample_bestNonTabuIndex_eq_zero
    (hS : (nonTabuIndices (0 : Fin 3 → ℕ)).Nonempty) :
    bestNonTabuIndex sampleQ (.exact 2) 0 (nonTabuIndices (0 : Fin 3 → ℕ)) hS = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  apply Finset.min'_le
  rw [Finset.mem_filter]
  refine ⟨by simp, ?_⟩
  rw [sample_exactAF_oneFlip_zero]
  refine (le_antisymm ?_ ?_).symm
  · rw [minAFVal_def]
    calc
      Finset.inf' (nonTabuIndices (0 : Fin 3 → ℕ)) hS
          (fun i ↦ goalAF sampleQ (.exact 2) (oneFlip (0 : Fin 3 → ℝ) i))
          ≤ goalAF sampleQ (.exact 2) (oneFlip (0 : Fin 3 → ℝ) 0) :=
        Finset.inf'_le _ (by simp)
      _ = 0 := sample_exactAF_oneFlip_zero
  · rw [minAFVal_def, Finset.le_inf'_iff]
    intro i _
    exact exactAF_nonneg sampleQ 2 _

/-- Starting from `0 = (0, 0, 0)`, one iteration of `tabuSearch` on `sampleQ` with exact target
`2` and `maxTenure = 1` finds `(1, 0, 0)`. -/
theorem sampleTabuSearch_mem :
    (fun i : Fin 3 ↦ if i = 0 then 1 else 0) ∈ tabuSearch sampleQ (.exact 2) 1 1 0 := by
  simp only [tabuSearch_def, List.mem_toFinset, tabuSearchLoop_succ, tabuSearchLoop_zero]
  have hS : (nonTabuIndices (0 : Fin 3 → ℕ)).Nonempty := ⟨0, by simp⟩
  rw [tabuStep_of_nonempty sampleQ (.exact 2) 1 _ hS]
  dsimp only
  rw [sample_bestNonTabuIndex_eq_zero hS]
  have hstep :
      oneFlip (0 : Fin 3 → ℝ) 0 = (fun i : Fin 3 ↦ if i = 0 then 1 else 0) := by
    ext i
    fin_cases i <;> simp
  have hle : goalAF sampleQ (.exact 2) (oneFlip (0 : Fin 3 → ℝ) 0) ≤ 0 := by
    rw [sample_exactAF_oneFlip_zero]
  split_ifs
  rw [hstep]
  exact List.mem_cons_self ..

end ConcreteWitnesses

end Papers.arxiv_2103_12951
