module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.Instances.Nat

/-!
# Mean-Field Model of Foam Coarsening

Formalization of Section 3 and the Section 5 normalized-density and gelation-fraction definitions
of Joseph Klobusicky, "Markov models of coarsening in two-dimensional foams with edge rupture"
(`arXiv:2101.00966v2`).

## Main declarations

* `MeanFieldSpace`, `IsValidMeanFieldState`, `MeanFieldState`: the ambient space
  `\ell_1(\mathbb{N})` and the countable discrete subspace of valid finite-cell polygon counts.
* `cellCountNorm`, `sideCountNorm`, `countGeThree`, `countGeFour`, `sideCountGeFour`: total cell
  and side sums, together with `IsNonAbsorbingMeanField`.
* `removeGon`, `addGon`, `meanFieldUpdate`: deterministic cell-count updates for Eq. (`trans1`).
* `probQ`, `probQTilde`, `pmfQ`, `pmfQTilde`: side-weighted neighbor selection distributions.
* `facePairRawPMF`, `facePairPMF`, `meanFieldStepPMF`, `meanFieldKernel`, `meanFieldChain`:
  the 5-step without-replacement mean-field transition kernel and its Markov chain law.
* `cellCountNorm_eq_of_mem_support_meanFieldStepPMF`,
  `sideCountNorm_eq_of_mem_support_meanFieldStepPMF`, `meanFieldChain_ae_norm_decrease`:
  one-step conservation and decrease laws (`\|L'\| = \|L\| - 1`, `\|L'\|_s = \|L\|_s - 6`).
* `hexagonalInitState`: non-vacuity witness of a non-absorbing hexagonal foam state.
* `scaledDensity`, `scaledDensity_isCadlag`, `normalizedDensity`, `gelFractionMeanField`:
  càdlàg scaled density process, normalized subprobabilities, and mean-field gelation fraction.

## Source correspondence

* `manuscript.tex:791-811` (`qprobs`): `MeanFieldSpace`, `probQ`, `probQTilde`.
* `manuscript.tex:826-886` (`trans1`): `meanFieldUpdate`, `meanFieldStepPMF`, `meanFieldKernel`.
* `manuscript.tex:903-913`: `meanFieldChain`, norm-decrease and a.s. recurrence theorems.
* `manuscript.tex:923-926` (`subprobs`): `scaledDensity`, `scaledDensity_isCadlag`.
* `manuscript.tex:1257-1279`: `normalizedDensity`, `gelFractionMeanField`.

## Formalization notes

None in the sections formalized by this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_00966

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- Ambient sequence space `E = \ell_1(\mathbb{N})` for the mean-field foam model. -/
abbrev MeanFieldSpace : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- Total number of cells `\|L\| = \sum_{i \ge 3} L_i`. -/
def cellCountNorm (L : MeanFieldSpace) : ℝ :=
  ∑' i : ℕ, if 3 ≤ i then L i else 0

theorem cellCountNorm_def (L : MeanFieldSpace) :
    cellCountNorm L = ∑' i : ℕ, if 3 ≤ i then L i else 0 := by rfl

/-- Total number of cell sides `\|L\|_s = \sum_{i \ge 3} i L_i`. -/
def sideCountNorm (L : MeanFieldSpace) : ℝ :=
  ∑' i : ℕ, if 3 ≤ i then (i : ℝ) * L i else 0

theorem sideCountNorm_def (L : MeanFieldSpace) :
    sideCountNorm L = ∑' i : ℕ, if 3 ≤ i then (i : ℝ) * L i else 0 := by rfl

/-- Total number of sides belonging to polygons with at least 4 sides. -/
def sideCountGeFour (L : MeanFieldSpace) : ℝ :=
  ∑' i : ℕ, if 4 ≤ i then (i : ℝ) * L i else 0

theorem sideCountGeFour_def (L : MeanFieldSpace) :
    sideCountGeFour L = ∑' i : ℕ, if 4 ≤ i then (i : ℝ) * L i else 0 := by rfl

/-- Total number of polygons with at least 3 sides (`\sum_{i \ge 3} L_i`). -/
def countGeThree (L : MeanFieldSpace) : ℝ :=
  ∑' i : ℕ, if 3 ≤ i then L i else 0

theorem countGeThree_def (L : MeanFieldSpace) :
    countGeThree L = ∑' i : ℕ, if 3 ≤ i then L i else 0 := by rfl

@[simp]
theorem countGeThree_eq_cellCountNorm (L : MeanFieldSpace) :
    countGeThree L = cellCountNorm L := by rfl

/-- Total number of polygons with at least 4 sides (`\sum_{i \ge 4} L_i`). -/
def countGeFour (L : MeanFieldSpace) : ℝ :=
  ∑' i : ℕ, if 4 ≤ i then L i else 0

theorem countGeFour_def (L : MeanFieldSpace) :
    countGeFour L = ∑' i : ℕ, if 4 ≤ i then L i else 0 := by rfl

/-- Validity predicate for mean-field states: zero for `< 3` sides, nonnegative integers for
`\ge 3` sides. -/
def IsValidMeanFieldState (L : MeanFieldSpace) : Prop :=
  ∀ i, (i < 3 → L i = 0) ∧ (3 ≤ i → ∃ k : ℕ, L i = (k : ℝ))

theorem isValidMeanFieldState_def (L : MeanFieldSpace) :
    IsValidMeanFieldState L ↔
      ∀ i, (i < 3 → L i = 0) ∧ (3 ≤ i → ∃ k : ℕ, L i = (k : ℝ)) := by rfl

/-- Subtype of valid mean-field polygon-count states. -/
abbrev MeanFieldState : Type := {L : MeanFieldSpace // IsValidMeanFieldState L}

section ValidityAPI

theorem IsValidMeanFieldState.apply_eq_zero_of_lt {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) {i : ℕ} (hi : i < 3) : L i = 0 := by
  rw [isValidMeanFieldState_def] at hL
  exact (hL i).1 hi

theorem IsValidMeanFieldState.exists_nat {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) {i : ℕ} (hi : 3 ≤ i) : ∃ k : ℕ, L i = (k : ℝ) := by
  rw [isValidMeanFieldState_def] at hL
  exact (hL i).2 hi

/-- Every coordinate of a valid mean-field state is nonnegative. -/
theorem IsValidMeanFieldState.nonneg {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) (i : ℕ) : 0 ≤ L i := by
  rcases lt_or_ge i 3 with hi | hi
  · rw [hL.apply_eq_zero_of_lt hi]
  · obtain ⟨k, hk⟩ := hL.exists_nat hi
    rw [hk]
    exact Nat.cast_nonneg k

/-- A nonzero coordinate of a valid mean-field state is at least `1` and has index `\ge 3`. -/
theorem IsValidMeanFieldState.one_le_of_ne_zero {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) {i : ℕ} (hne : L i ≠ 0) : 3 ≤ i ∧ 1 ≤ L i := by
  have hi : 3 ≤ i := by
    by_contra hlt
    exact hne (hL.apply_eq_zero_of_lt (lt_of_not_ge hlt))
  obtain ⟨k, hk⟩ := hL.exists_nat hi
  have hk0 : k ≠ 0 := by
    intro h0
    apply hne
    simp [hk, h0]
  refine ⟨hi, ?_⟩
  rw [hk]
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)

/-- Any valid mean-field state in `\ell_1` has finite support. -/
theorem IsValidMeanFieldState.finite_support {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) : Set.Finite {i : ℕ | L i ≠ 0} := by
  have hmem : Memℓp (⇑L) 1 := lp.memℓp L
  have h1pos : 0 < (1 : ℝ≥0∞).toReal := by simp
  have hsum : Summable (fun i : ℕ ↦ ‖L i‖) := by
    simpa using (memℓp_gen_iff h1pos).1 hmem
  have htend : Tendsto (fun i : ℕ ↦ ‖L i‖) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (1 / 2) (by norm_num)
  refine (Finset.range N).finite_toSet.subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi
  have hge1 : 1 ≤ ‖L i‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hL.nonneg i)]
    exact (hL.one_le_of_ne_zero hi).2
  by_contra hmem_range
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hmem_range
  have hlt := hN i hmem_range
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  have hcontra : (1 : ℝ) < 1 / 2 := hge1.trans_lt hlt
  norm_num at hcontra

/-- Finite support `Finset` of a valid mean-field state. -/
def supportFinset (L : MeanFieldState) : Finset ℕ :=
  L.2.finite_support.toFinset

@[simp]
theorem mem_supportFinset_iff (L : MeanFieldState) (i : ℕ) :
    i ∈ supportFinset L ↔ L.1 i ≠ 0 := by
  simp [supportFinset]

theorem mem_supportFinset_iff_pos (L : MeanFieldState) (i : ℕ) :
    i ∈ supportFinset L ↔ 0 < L.1 i := by
  rw [mem_supportFinset_iff]
  constructor
  · intro hne
    exact lt_of_le_of_ne (L.2.nonneg i) (Ne.symm hne)
  · exact ne_of_gt

private def toCountList (L : MeanFieldState) : List (ℕ × ℕ) :=
  ((supportFinset L).sort (· ≤ ·)).map fun i ↦ (i, Nat.floor (L.1 i))

private theorem toCountList_injective : Function.Injective toCountList := by
  intro L₁ L₂ heq
  have hmem : ∀ i, i ∈ supportFinset L₁ →
      (i, Nat.floor (L₁.1 i)) ∈ toCountList L₂ := by
    intro i hi
    rw [← heq, toCountList, List.mem_map]
    exact ⟨i, (Finset.mem_sort _).2 hi, rfl⟩
  have hmem' : ∀ i, i ∈ supportFinset L₂ →
      (i, Nat.floor (L₂.1 i)) ∈ toCountList L₁ := by
    intro i hi
    rw [heq, toCountList, List.mem_map]
    exact ⟨i, (Finset.mem_sort _).2 hi, rfl⟩
  ext1
  apply lp.ext
  funext i
  by_cases hi1 : i ∈ supportFinset L₁
  · obtain ⟨j, _, hj⟩ := List.mem_map.1 (hmem i hi1)
    have hji : j = i := congrArg Prod.fst hj
    have hfl : Nat.floor (L₂.1 i) = Nat.floor (L₁.1 i) := hji ▸ congrArg Prod.snd hj
    have hi3 : 3 ≤ i := (L₁.2.one_le_of_ne_zero ((mem_supportFinset_iff L₁ i).1 hi1)).1
    obtain ⟨k₁, hk₁⟩ := L₁.2.exists_nat hi3
    obtain ⟨k₂, hk₂⟩ := L₂.2.exists_nat hi3
    rw [hk₁, Nat.floor_natCast, hk₂, Nat.floor_natCast] at hfl
    rw [hk₁, hk₂, hfl]
  · by_cases hi2 : i ∈ supportFinset L₂
    · obtain ⟨j, hj_sort, hj⟩ := List.mem_map.1 (hmem' i hi2)
      have hji : j = i := congrArg Prod.fst hj
      have hjmem : j ∈ supportFinset L₁ := (Finset.mem_sort _).1 hj_sort
      exact absurd (hji ▸ hjmem) hi1
    · rw [mem_supportFinset_iff, not_not] at hi1 hi2
      rw [hi1, hi2]

instance instCountableMeanFieldState : Countable MeanFieldState :=
  toCountList_injective.countable

instance instMeasurableSpaceMeanFieldState : MeasurableSpace MeanFieldState := ⊤

instance instMeasurableSingletonClassMeanFieldState :
    MeasurableSingletonClass MeanFieldState :=
  ⟨fun _ ↦ trivial⟩

/-- Every valid mean-field state has summable coordinates. -/
theorem IsValidMeanFieldState.summable {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) : Summable (fun i : ℕ ↦ L i) := by
  have h1pos : 0 < (1 : ℝ≥0∞).toReal := by simp
  have hsum : Summable (fun i : ℕ ↦ ‖L i‖) := by
    simpa using (memℓp_gen_iff h1pos).1 (lp.memℓp L)
  exact hsum.of_norm_bounded (fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hL.nonneg i)])

/-- Every valid mean-field state has summable side counts `i * L i`. -/
theorem IsValidMeanFieldState.summable_mul {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) : Summable (fun i : ℕ ↦ (i : ℝ) * L i) := by
  refine summable_of_ne_finset_zero (s := hL.finite_support.toFinset) ?_
  intro i hi
  have h0 : L i = 0 := by
    by_contra hne
    exact hi (hL.finite_support.mem_toFinset.2 hne)
  simp [h0]

/-- Summability of the restricted cell count `\sum_{i \ge 3} L_i`. -/
theorem IsValidMeanFieldState.summable_geThree {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) : Summable (fun i : ℕ ↦ if 3 ≤ i then L i else 0) :=
  hL.summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> simp [hL.nonneg i])
    (fun i ↦ by split_ifs <;> simp [hL.nonneg i])

/-- Summability of `\sum_{i \ge 4} L_i`. -/
theorem IsValidMeanFieldState.summable_geFour {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) : Summable (fun i : ℕ ↦ if 4 ≤ i then L i else 0) :=
  hL.summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> simp [hL.nonneg i])
    (fun i ↦ by split_ifs <;> simp [hL.nonneg i])

/-- Summability of `\sum_{i \ge 3} i L_i`. -/
theorem IsValidMeanFieldState.summable_mul_geThree {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) :
    Summable (fun i : ℕ ↦ if 3 ≤ i then (i : ℝ) * L i else 0) :=
  hL.summable_mul.of_nonneg_of_le
    (fun i ↦ by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hL.nonneg i); exact le_rfl])
    (fun i ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (hL.nonneg i)])

/-- Summability of `\sum_{i \ge 4} i L_i`. -/
theorem IsValidMeanFieldState.summable_mul_geFour {L : MeanFieldSpace}
    (hL : IsValidMeanFieldState L) :
    Summable (fun i : ℕ ↦ if 4 ≤ i then (i : ℝ) * L i else 0) :=
  hL.summable_mul.of_nonneg_of_le
    (fun i ↦ by split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (hL.nonneg i); exact le_rfl])
    (fun i ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (hL.nonneg i)])

end ValidityAPI

section NormsAndBounds

theorem cellCountNorm_nonneg (L : MeanFieldState) : 0 ≤ cellCountNorm L.1 := by
  rw [cellCountNorm_def]
  exact tsum_nonneg fun i ↦ by split_ifs <;> [exact L.2.nonneg i; exact le_rfl]

theorem countGeFour_nonneg (L : MeanFieldState) : 0 ≤ countGeFour L.1 := by
  rw [countGeFour_def]
  exact tsum_nonneg fun i ↦ by split_ifs <;> [exact L.2.nonneg i; exact le_rfl]

theorem sideCountNorm_nonneg (L : MeanFieldState) : 0 ≤ sideCountNorm L.1 := by
  rw [sideCountNorm_def]
  exact tsum_nonneg fun i ↦ by
    split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (L.2.nonneg i); exact le_rfl]

theorem sideCountGeFour_nonneg (L : MeanFieldState) : 0 ≤ sideCountGeFour L.1 := by
  rw [sideCountGeFour_def]
  exact tsum_nonneg fun i ↦ by
    split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (L.2.nonneg i); exact le_rfl]

theorem countGeFour_le_cellCountNorm (L : MeanFieldState) :
    countGeFour L.1 ≤ cellCountNorm L.1 := by
  rw [countGeFour_def, cellCountNorm_def]
  refine L.2.summable_geFour.tsum_le_tsum (fun i ↦ ?_) L.2.summable_geThree
  split_ifs with h4 h3 h3
  · exact le_rfl
  · omega
  · exact L.2.nonneg i
  · exact le_rfl

theorem sideCountGeFour_le_sideCountNorm (L : MeanFieldState) :
    sideCountGeFour L.1 ≤ sideCountNorm L.1 := by
  rw [sideCountGeFour_def, sideCountNorm_def]
  refine L.2.summable_mul_geFour.tsum_le_tsum (fun i ↦ ?_) L.2.summable_mul_geThree
  split_ifs with h4 h3 h3
  · exact le_rfl
  · omega
  · exact mul_nonneg (Nat.cast_nonneg _) (L.2.nonneg i)
  · exact le_rfl

theorem three_mul_cellCountNorm_le_sideCountNorm (L : MeanFieldState) :
    3 * cellCountNorm L.1 ≤ sideCountNorm L.1 := by
  rw [cellCountNorm_def, sideCountNorm_def, ← tsum_mul_left]
  refine (L.2.summable_geThree.mul_left 3).tsum_le_tsum (fun i ↦ ?_) L.2.summable_mul_geThree
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (L.2.nonneg i)
  · simp

theorem four_mul_countGeFour_le_sideCountGeFour (L : MeanFieldState) :
    4 * countGeFour L.1 ≤ sideCountGeFour L.1 := by
  rw [countGeFour_def, sideCountGeFour_def, ← tsum_mul_left]
  refine (L.2.summable_geFour.mul_left 4).tsum_le_tsum (fun i ↦ ?_) L.2.summable_mul_geFour
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (L.2.nonneg i)
  · simp

theorem sideCountNorm_pos_of_one_le {L : MeanFieldState} (h : 1 ≤ cellCountNorm L.1) :
    0 < sideCountNorm L.1 := by
  have hle := three_mul_cellCountNorm_le_sideCountNorm L
  linarith

theorem sideCountGeFour_pos_of_one_le {L : MeanFieldState} (h : 1 ≤ countGeFour L.1) :
    0 < sideCountGeFour L.1 := by
  have hle := four_mul_countGeFour_le_sideCountGeFour L
  linarith

theorem cellCountNorm_eq_add_countGeFour (L : MeanFieldState) :
    cellCountNorm L.1 = L.1 3 + countGeFour L.1 := by
  rw [cellCountNorm_def, countGeFour_def,
    L.2.summable_geThree.tsum_eq_add_tsum_ite (3 : ℕ)]
  simp only [le_refl, ↓reduceIte]
  congr 1
  refine tsum_congr fun i ↦ ?_
  by_cases hi3 : i = 3
  · simp [hi3]
  · by_cases h3 : 3 ≤ i
    · have h4 : 4 ≤ i := by omega
      simp [hi3, h3, h4]
    · have h4 : ¬ 4 ≤ i := by omega
      simp [hi3, h3, h4]

theorem sideCountNorm_eq_three_mul_add_sideCountGeFour (L : MeanFieldState) :
    sideCountNorm L.1 = 3 * L.1 3 + sideCountGeFour L.1 := by
  rw [sideCountNorm_def, sideCountGeFour_def,
    L.2.summable_mul_geThree.tsum_eq_add_tsum_ite (3 : ℕ)]
  simp only [le_refl, ↓reduceIte, Nat.cast_ofNat]
  congr 1
  refine tsum_congr fun i ↦ ?_
  by_cases hi3 : i = 3
  · simp [hi3]
  · by_cases h3 : 3 ≤ i
    · have h4 : 4 ≤ i := by omega
      simp [hi3, h3, h4]
    · have h4 : ¬ 4 ≤ i := by omega
      simp [hi3, h3, h4]

theorem exists_ge_four_of_pos_countGeFour {L : MeanFieldState} (h : 0 < countGeFour L.1) :
    ∃ n, 4 ≤ n ∧ 1 ≤ L.1 n := by
  by_contra hnone
  push Not at hnone
  have hzero : countGeFour L.1 = 0 := by
    rw [countGeFour_def]
    have hpt : ∀ i, (if 4 ≤ i then L.1 i else 0) = 0 := by
      intro i
      split_ifs with hi
      · by_contra hne
        exact absurd (L.2.one_le_of_ne_zero hne).2 (not_le_of_gt (hnone i hi))
      · rfl
    simp [hpt]
  linarith

theorem exists_ge_three_of_pos_cellCountNorm {L : MeanFieldState} (h : 0 < cellCountNorm L.1) :
    ∃ n, 3 ≤ n ∧ 1 ≤ L.1 n := by
  by_contra hnone
  push Not at hnone
  have hzero : cellCountNorm L.1 = 0 := by
    rw [cellCountNorm_def]
    have hpt : ∀ i, (if 3 ≤ i then L.1 i else 0) = 0 := by
      intro i
      split_ifs with hi
      · by_contra hne
        exact absurd (L.2.one_le_of_ne_zero hne).2 (not_le_of_gt (hnone i hi))
      · rfl
    simp [hpt]
  linarith

/-- Non-absorbing condition for the mean-field Markov chain: at least three `(\ge 4)`-gons
and at least four total polygons. -/
def IsNonAbsorbingMeanField (L : MeanFieldSpace) : Prop :=
  3 ≤ countGeFour L ∧ 4 ≤ cellCountNorm L

theorem isNonAbsorbingMeanField_def (L : MeanFieldSpace) :
    IsNonAbsorbingMeanField L ↔ 3 ≤ countGeFour L ∧ 4 ≤ cellCountNorm L := by rfl

theorem IsNonAbsorbingMeanField.sideCountGeFour_pos {L : MeanFieldState}
    (h : IsNonAbsorbingMeanField L.1) : 0 < sideCountGeFour L.1 := by
  rw [isNonAbsorbingMeanField_def] at h
  have hle := four_mul_countGeFour_le_sideCountGeFour L
  linarith

theorem IsNonAbsorbingMeanField.sideCountNorm_pos {L : MeanFieldState}
    (h : IsNonAbsorbingMeanField L.1) : 0 < sideCountNorm L.1 := by
  rw [isNonAbsorbingMeanField_def] at h
  have hle := three_mul_cellCountNorm_le_sideCountNorm L
  linarith

end NormsAndBounds

section Updates

private theorem isValid_sub_single {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n)
    (hL : 1 ≤ L.1 n) : IsValidMeanFieldState (L.1 - lp.single 1 n (1 : ℝ)) := by
  rw [isValidMeanFieldState_def]
  intro i
  constructor
  · intro hi
    have hne : i ≠ n := by omega
    rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_of_ne hne,
      L.2.apply_eq_zero_of_lt hi, sub_zero]
  · intro hi
    obtain ⟨k, hk⟩ := L.2.exists_nat hi
    by_cases hin : i = n
    · subst hin
      have hk1 : 1 ≤ k := by
        have hle : (1 : ℝ) ≤ (k : ℝ) := hk ▸ hL
        exact_mod_cast hle
      refine ⟨k - 1, ?_⟩
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same, hk,
        Nat.cast_sub hk1, Nat.cast_one]
    · refine ⟨k, ?_⟩
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_of_ne hin, hk, sub_zero]

private theorem isValid_add_single {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) :
    IsValidMeanFieldState (L.1 + lp.single 1 n (1 : ℝ)) := by
  rw [isValidMeanFieldState_def]
  intro i
  constructor
  · intro hi
    have hne : i ≠ n := by omega
    rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne hne,
      L.2.apply_eq_zero_of_lt hi, add_zero]
  · intro hi
    obtain ⟨k, hk⟩ := L.2.exists_nat hi
    by_cases hin : i = n
    · subst hin
      refine ⟨k + 1, ?_⟩
      rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same, hk,
        Nat.cast_add, Nat.cast_one]
    · refine ⟨k, ?_⟩
      rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne hin, hk, add_zero]

/-- Remove one `n`-gon from `L` when `n \ge 3` and `L_n \ge 1`; otherwise leave `L` unchanged. -/
def removeGon (L : MeanFieldState) (n : ℕ) : MeanFieldState :=
  if h : 3 ≤ n ∧ 1 ≤ L.1 n then
    ⟨L.1 - lp.single 1 n (1 : ℝ), isValid_sub_single h.1 h.2⟩
  else L

theorem removeGon_val (L : MeanFieldState) (n : ℕ) :
    (removeGon L n).1 =
      if 3 ≤ n ∧ 1 ≤ L.1 n then L.1 - lp.single 1 n (1 : ℝ) else L.1 := by
  change (if h : 3 ≤ n ∧ 1 ≤ L.1 n then
    (⟨L.1 - lp.single 1 n (1 : ℝ), isValid_sub_single h.1 h.2⟩ : MeanFieldState) else L).1 = _
  split_ifs <;> rfl

@[simp]
theorem removeGon_apply_self {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L.1 n) :
    (removeGon L n).1 n = L.1 n - 1 := by
  rw [removeGon_val]
  split_ifs with h
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same]
  · exact absurd ⟨hn, hL⟩ h

@[simp]
theorem removeGon_apply_ne (L : MeanFieldState) {n i : ℕ} (hi : i ≠ n) :
    (removeGon L n).1 i = L.1 i := by
  rw [removeGon_val]
  split_ifs
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_of_ne hi, sub_zero]
  · rfl

theorem removeGon_eq_of_not {L : MeanFieldState} {n : ℕ} (h : ¬ (3 ≤ n ∧ 1 ≤ L.1 n)) :
    removeGon L n = L := by
  ext1
  rw [removeGon_val]
  split_ifs
  rfl

/-- Add one `n`-gon to `L` when `n \ge 3`; otherwise leave `L` unchanged. -/
def addGon (L : MeanFieldState) (n : ℕ) : MeanFieldState :=
  if h : 3 ≤ n then
    ⟨L.1 + lp.single 1 n (1 : ℝ), isValid_add_single h⟩
  else L

theorem addGon_val (L : MeanFieldState) (n : ℕ) :
    (addGon L n).1 = if 3 ≤ n then L.1 + lp.single 1 n (1 : ℝ) else L.1 := by
  change (if h : 3 ≤ n then
    (⟨L.1 + lp.single 1 n (1 : ℝ), isValid_add_single h⟩ : MeanFieldState) else L).1 = _
  split_ifs <;> rfl

@[simp]
theorem addGon_apply_self {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) :
    (addGon L n).1 n = L.1 n + 1 := by
  rw [addGon_val]
  split_ifs
  rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same]

@[simp]
theorem addGon_apply_ne (L : MeanFieldState) {n i : ℕ} (hi : i ≠ n) :
    (addGon L n).1 i = L.1 i := by
  rw [addGon_val]
  split_ifs
  · rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne hi, add_zero]
  · rfl

theorem addGon_eq_of_lt {L : MeanFieldState} {n : ℕ} (hn : n < 3) :
    addGon L n = L := by
  ext1
  rw [addGon_val]
  split_ifs with h
  · exact absurd h (not_le_of_gt hn)
  · rfl

private theorem tsum_pointwise_add {f g : ℕ → ℝ} (hf : Summable f) (n : ℕ) (c : ℝ)
    (hfg : ∀ i, g i = f i + if i = n then c else 0) :
    ∑' i, g i = (∑' i, f i) + c := by
  have hg : g = fun i ↦ f i + (if i = n then c else 0) := funext hfg
  have hsingle : Summable (fun i : ℕ ↦ if i = n then c else 0) :=
    summable_of_ne_finset_zero (s := {n}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi
      simp [hi]
  rw [hg, hf.tsum_add hsingle, tsum_ite_eq]

private theorem tsum_pointwise_sub {f g : ℕ → ℝ} (hf : Summable f) (n : ℕ) (c : ℝ)
    (hfg : ∀ i, g i = f i - if i = n then c else 0) :
    ∑' i, g i = (∑' i, f i) - c := by
  simpa [sub_eq_add_neg] using
    tsum_pointwise_add hf n (-c) fun i ↦ by rw [hfg i]; split_ifs <;> ring

theorem cellCountNorm_removeGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L.1 n) :
    cellCountNorm (removeGon L n).1 = cellCountNorm L.1 - 1 := by
  rw [cellCountNorm_def, cellCountNorm_def]
  refine tsum_pointwise_sub L.2.summable_geThree n 1 fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    simp [hn, hL]
  · simp [hin]

theorem sideCountNorm_removeGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L.1 n) :
    sideCountNorm (removeGon L n).1 = sideCountNorm L.1 - (n : ℝ) := by
  rw [sideCountNorm_def, sideCountNorm_def]
  refine tsum_pointwise_sub L.2.summable_mul_geThree n (n : ℝ) fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    simp only [hn, ↓reduceIte, removeGon_apply_self hn hL]
    ring
  · simp [hin]

theorem countGeFour_removeGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L.1 n) :
    countGeFour (removeGon L n).1 = countGeFour L.1 - (if 4 ≤ n then 1 else 0) := by
  rw [countGeFour_def, countGeFour_def]
  refine tsum_pointwise_sub L.2.summable_geFour n (if 4 ≤ n then 1 else 0) fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    by_cases h4 : 4 ≤ i
    · simp [hn, hL, h4]
    · simp [h4]
  · simp [hin]

theorem sideCountGeFour_removeGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n)
    (hL : 1 ≤ L.1 n) :
    sideCountGeFour (removeGon L n).1 =
      sideCountGeFour L.1 - (if 4 ≤ n then (n : ℝ) else 0) := by
  rw [sideCountGeFour_def, sideCountGeFour_def]
  refine tsum_pointwise_sub L.2.summable_mul_geFour n (if 4 ≤ n then (n : ℝ) else 0) fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    by_cases h4 : 4 ≤ i
    · simp only [h4, ↓reduceIte, removeGon_apply_self hn hL]
      ring
    · simp [h4]
  · simp [hin]

theorem cellCountNorm_sub_one_le_removeGon (L : MeanFieldState) (n : ℕ) :
    cellCountNorm L.1 - 1 ≤ cellCountNorm (removeGon L n).1 := by
  by_cases h : 3 ≤ n ∧ 1 ≤ L.1 n
  · rw [cellCountNorm_removeGon h.1 h.2]
  · rw [removeGon_eq_of_not h]
    linarith

theorem countGeFour_sub_one_le_removeGon (L : MeanFieldState) (n : ℕ) :
    countGeFour L.1 - 1 ≤ countGeFour (removeGon L n).1 := by
  by_cases h : 3 ≤ n ∧ 1 ≤ L.1 n
  · rw [countGeFour_removeGon h.1 h.2]
    split_ifs <;> linarith
  · rw [removeGon_eq_of_not h]
    linarith

theorem cellCountNorm_addGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) :
    cellCountNorm (addGon L n).1 = cellCountNorm L.1 + 1 := by
  rw [cellCountNorm_def, cellCountNorm_def]
  refine tsum_pointwise_add L.2.summable_geThree n 1 fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    simp [hn]
  · simp [hin]

theorem sideCountNorm_addGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) :
    sideCountNorm (addGon L n).1 = sideCountNorm L.1 + (n : ℝ) := by
  rw [sideCountNorm_def, sideCountNorm_def]
  refine tsum_pointwise_add L.2.summable_mul_geThree n (n : ℝ) fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    simp only [hn, ↓reduceIte, addGon_apply_self hn]
    ring
  · simp [hin]

theorem countGeFour_addGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) :
    countGeFour (addGon L n).1 = countGeFour L.1 + (if 4 ≤ n then 1 else 0) := by
  rw [countGeFour_def, countGeFour_def]
  refine tsum_pointwise_add L.2.summable_geFour n (if 4 ≤ n then 1 else 0) fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    by_cases h4 : 4 ≤ i
    · simp [hn, h4]
    · simp [h4]
  · simp [hin]

theorem sideCountGeFour_addGon {L : MeanFieldState} {n : ℕ} (hn : 3 ≤ n) :
    sideCountGeFour (addGon L n).1 =
      sideCountGeFour L.1 + (if 4 ≤ n then (n : ℝ) else 0) := by
  rw [sideCountGeFour_def, sideCountGeFour_def]
  refine tsum_pointwise_add L.2.summable_mul_geFour n (if 4 ≤ n then (n : ℝ) else 0) fun i ↦ ?_
  by_cases hin : i = n
  · subst hin
    by_cases h4 : 4 ≤ i
    · simp only [h4, ↓reduceIte, addGon_apply_self hn]
      ring
    · simp [h4]
  · simp [hin]

/-- Deterministic mean-field transition matching Eq. (`trans1`): remove reactants
`\nu_1, \nu_2, \sigma_1, \sigma_2` sequentially and add products
`\sigma_1 + \sigma_2 - 4`, `\nu_1 - 1`, and `\nu_2 - 1`. -/
def meanFieldUpdate (L : MeanFieldState) (ν₁ ν₂ σ₁ σ₂ : ℕ) : MeanFieldState :=
  let L₁ := removeGon L ν₁
  let L₂ := removeGon L₁ ν₂
  let L₃ := removeGon L₂ σ₁
  let L₄ := removeGon L₃ σ₂
  addGon (addGon (addGon L₄ (σ₁ + σ₂ - 4)) (ν₁ - 1)) (ν₂ - 1)

theorem meanFieldUpdate_def (L : MeanFieldState) (ν₁ ν₂ σ₁ σ₂ : ℕ) :
    meanFieldUpdate L ν₁ ν₂ σ₁ σ₂ =
      let L₁ := removeGon L ν₁
      let L₂ := removeGon L₁ ν₂
      let L₃ := removeGon L₂ σ₁
      let L₄ := removeGon L₃ σ₂
      addGon (addGon (addGon L₄ (σ₁ + σ₂ - 4)) (ν₁ - 1)) (ν₂ - 1) := by rfl

theorem cellCountNorm_meanFieldUpdate {L : MeanFieldState} {ν₁ ν₂ σ₁ σ₂ : ℕ}
    (hν₁ : 4 ≤ ν₁) (hν₂ : 4 ≤ ν₂) (hσ₁ : 3 ≤ σ₁) (hσ₂ : 3 ≤ σ₂) (h33 : (σ₁, σ₂) ≠ (3, 3))
    (h1 : 1 ≤ L.1 ν₁)
    (h2 : 1 ≤ (removeGon L ν₁).1 ν₂)
    (h3 : 1 ≤ (removeGon (removeGon L ν₁) ν₂).1 σ₁)
    (h4 : 1 ≤ (removeGon (removeGon (removeGon L ν₁) ν₂) σ₁).1 σ₂) :
    cellCountNorm (meanFieldUpdate L ν₁ ν₂ σ₁ σ₂).1 = cellCountNorm L.1 - 1 := by
  have hface : 3 ≤ σ₁ + σ₂ - 4 := by
    by_cases heq1 : σ₁ = 3
    · have hne2 : σ₂ ≠ 3 := fun heq2 ↦ h33 (Prod.ext heq1 heq2)
      omega
    · omega
  have hedge1 : 3 ≤ ν₁ - 1 := by omega
  have hedge2 : 3 ≤ ν₂ - 1 := by omega
  rw [meanFieldUpdate_def,
    cellCountNorm_addGon hedge2,
    cellCountNorm_addGon hedge1,
    cellCountNorm_addGon hface,
    cellCountNorm_removeGon hσ₂ h4,
    cellCountNorm_removeGon hσ₁ h3,
    cellCountNorm_removeGon (by omega : 3 ≤ ν₂) h2,
    cellCountNorm_removeGon (by omega : 3 ≤ ν₁) h1]
  ring

theorem sideCountNorm_meanFieldUpdate {L : MeanFieldState} {ν₁ ν₂ σ₁ σ₂ : ℕ}
    (hν₁ : 4 ≤ ν₁) (hν₂ : 4 ≤ ν₂) (hσ₁ : 3 ≤ σ₁) (hσ₂ : 3 ≤ σ₂) (h33 : (σ₁, σ₂) ≠ (3, 3))
    (h1 : 1 ≤ L.1 ν₁)
    (h2 : 1 ≤ (removeGon L ν₁).1 ν₂)
    (h3 : 1 ≤ (removeGon (removeGon L ν₁) ν₂).1 σ₁)
    (h4 : 1 ≤ (removeGon (removeGon (removeGon L ν₁) ν₂) σ₁).1 σ₂) :
    sideCountNorm (meanFieldUpdate L ν₁ ν₂ σ₁ σ₂).1 = sideCountNorm L.1 - 6 := by
  have hface : 3 ≤ σ₁ + σ₂ - 4 := by
    by_cases heq1 : σ₁ = 3
    · have hne2 : σ₂ ≠ 3 := fun heq2 ↦ h33 (Prod.ext heq1 heq2)
      omega
    · omega
  have hedge1 : 3 ≤ ν₁ - 1 := by omega
  have hedge2 : 3 ≤ ν₂ - 1 := by omega
  have hsum4 : 4 ≤ σ₁ + σ₂ := by omega
  have h1le1 : 1 ≤ ν₁ := by omega
  have h1le2 : 1 ≤ ν₂ := by omega
  rw [meanFieldUpdate_def,
    sideCountNorm_addGon hedge2,
    sideCountNorm_addGon hedge1,
    sideCountNorm_addGon hface,
    sideCountNorm_removeGon hσ₂ h4,
    sideCountNorm_removeGon hσ₁ h3,
    sideCountNorm_removeGon (by omega : 3 ≤ ν₂) h2,
    sideCountNorm_removeGon (by omega : 3 ≤ ν₁) h1,
    Nat.cast_sub h1le2, Nat.cast_sub h1le1, Nat.cast_sub hsum4]
  push_cast
  ring

end Updates

section NeighborDistributions

/-- Face-merging neighbor selection weight `Q(n; L) = n L_n / \|L\|_s` for `n \ge 3`. -/
def probQ (L : MeanFieldSpace) (n : ℕ) : ℝ :=
  (if 3 ≤ n then (n : ℝ) * L n else 0) / sideCountNorm L

theorem probQ_def (L : MeanFieldSpace) (n : ℕ) :
    probQ L n = (if 3 ≤ n then (n : ℝ) * L n else 0) / sideCountNorm L := by rfl

/-- Edge-merging neighbor selection weight `\widetilde Q(n; L)` restricted to `n \ge 4`. -/
def probQTilde (L : MeanFieldSpace) (n : ℕ) : ℝ :=
  (if 4 ≤ n then (n : ℝ) * L n else 0) / sideCountGeFour L

theorem probQTilde_def (L : MeanFieldSpace) (n : ℕ) :
    probQTilde L n = (if 4 ≤ n then (n : ℝ) * L n else 0) / sideCountGeFour L := by rfl

theorem probQ_nonneg (L : MeanFieldState) (n : ℕ) : 0 ≤ probQ L.1 n := by
  rw [probQ_def]
  refine div_nonneg ?_ (sideCountNorm_nonneg L)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (L.2.nonneg n)
  · exact le_rfl

theorem probQTilde_nonneg (L : MeanFieldState) (n : ℕ) : 0 ≤ probQTilde L.1 n := by
  rw [probQTilde_def]
  refine div_nonneg ?_ (sideCountGeFour_nonneg L)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (L.2.nonneg n)
  · exact le_rfl

/-- Probability mass function `Q(\cdot; L)` on `ℕ` when `\|L\|_s > 0`. -/
def pmfQ (L : MeanFieldState) (hpos : 0 < sideCountNorm L.1) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (probQ L.1 n), by
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    have hsum : Summable (fun n ↦ probQ L.1 n) :=
      L.2.summable_mul_geThree.div_const (sideCountNorm L.1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (probQ_nonneg L) hsum]
    have htsum : ∑' n, probQ L.1 n = 1 := by
      simp only [probQ_def]
      rw [tsum_div_const, ← sideCountNorm_def, div_self (ne_of_gt hpos)]
    rw [htsum, ENNReal.ofReal_one]⟩

@[simp]
theorem pmfQ_apply (L : MeanFieldState) (hpos : 0 < sideCountNorm L.1) (n : ℕ) :
    pmfQ L hpos n = ENNReal.ofReal (probQ L.1 n) := by rfl

theorem pmfQ_apply_toReal (L : MeanFieldState) (hpos : 0 < sideCountNorm L.1) (n : ℕ) :
    (pmfQ L hpos n).toReal = probQ L.1 n := by
  rw [pmfQ_apply, ENNReal.toReal_ofReal (probQ_nonneg L n)]

theorem mem_support_pmfQ_iff (L : MeanFieldState) (hpos : 0 < sideCountNorm L.1) (n : ℕ) :
    n ∈ (pmfQ L hpos).support ↔ 3 ≤ n ∧ 1 ≤ L.1 n := by
  rw [PMF.mem_support_iff, pmfQ_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le, probQ_def,
    div_pos_iff_of_pos_right hpos]
  constructor
  · intro h
    split_ifs at h with hn
    · have hLpos : 0 < L.1 n := by
        nlinarith [show (0 : ℝ) < n by positivity]
      exact ⟨hn, (L.2.one_le_of_ne_zero (ne_of_gt hLpos)).2⟩
    · linarith
  · rintro ⟨hn, hL⟩
    simp only [hn, ↓reduceIte]
    have hnpos : (0 : ℝ) < n := by positivity
    positivity

/-- Probability mass function `\widetilde Q(\cdot; L)` on `ℕ` when `\sum_{i \ge 4} i L_i > 0`. -/
def pmfQTilde (L : MeanFieldState) (hpos : 0 < sideCountGeFour L.1) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (probQTilde L.1 n), by
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    have hsum : Summable (fun n ↦ probQTilde L.1 n) :=
      L.2.summable_mul_geFour.div_const (sideCountGeFour L.1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (probQTilde_nonneg L) hsum]
    have htsum : ∑' n, probQTilde L.1 n = 1 := by
      simp only [probQTilde_def]
      rw [tsum_div_const, ← sideCountGeFour_def, div_self (ne_of_gt hpos)]
    rw [htsum, ENNReal.ofReal_one]⟩

@[simp]
theorem pmfQTilde_apply (L : MeanFieldState) (hpos : 0 < sideCountGeFour L.1) (n : ℕ) :
    pmfQTilde L hpos n = ENNReal.ofReal (probQTilde L.1 n) := by rfl

theorem pmfQTilde_apply_toReal (L : MeanFieldState) (hpos : 0 < sideCountGeFour L.1) (n : ℕ) :
    (pmfQTilde L hpos n).toReal = probQTilde L.1 n := by
  rw [pmfQTilde_apply, ENNReal.toReal_ofReal (probQTilde_nonneg L n)]

theorem mem_support_pmfQTilde_iff (L : MeanFieldState) (hpos : 0 < sideCountGeFour L.1)
    (n : ℕ) :
    n ∈ (pmfQTilde L hpos).support ↔ 4 ≤ n ∧ 1 ≤ L.1 n := by
  rw [PMF.mem_support_iff, pmfQTilde_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    probQTilde_def, div_pos_iff_of_pos_right hpos]
  constructor
  · intro h
    split_ifs at h with hn
    · have hLpos : 0 < L.1 n := by
        nlinarith [show (0 : ℝ) < n by positivity]
      exact ⟨hn, (L.2.one_le_of_ne_zero (ne_of_gt hLpos)).2⟩
    · linarith
  · rintro ⟨hn, hL⟩
    simp only [hn, ↓reduceIte]
    have hnpos : (0 : ℝ) < n := by positivity
    positivity

end NeighborDistributions

section FiveStepTransition

/-- Joint 2-step without-replacement distribution on `(\sigma_1, \sigma_2)` from `pmfQ L₂`
followed by `pmfQ (removeGon L₂ σ₁)`. -/
def facePairRawPMF (L₂ : MeanFieldState) (h2 : 2 ≤ cellCountNorm L₂.1) : PMF (ℕ × ℕ) :=
  have hpos₂ : 0 < sideCountNorm L₂.1 := sideCountNorm_pos_of_one_le (by linarith)
  (pmfQ L₂ hpos₂).bind fun σ₁ ↦
    have h1 : 1 ≤ cellCountNorm (removeGon L₂ σ₁).1 := by
      linarith [cellCountNorm_sub_one_le_removeGon L₂ σ₁]
    (pmfQ (removeGon L₂ σ₁) (sideCountNorm_pos_of_one_le h1)).map fun σ₂ ↦ (σ₁, σ₂)

theorem mem_support_facePairRawPMF_iff (L₂ : MeanFieldState) (h2 : 2 ≤ cellCountNorm L₂.1)
    (p : ℕ × ℕ) :
    p ∈ (facePairRawPMF L₂ h2).support ↔
      (3 ≤ p.1 ∧ 1 ≤ L₂.1 p.1) ∧ (3 ≤ p.2 ∧ 1 ≤ (removeGon L₂ p.1).1 p.2) := by
  rw [facePairRawPMF, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨σ₁, hσ₁, hp⟩
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨σ₂, hσ₂, rfl⟩
    rw [mem_support_pmfQ_iff] at hσ₁ hσ₂
    exact ⟨hσ₁, hσ₂⟩
  · rintro ⟨h1, h2'⟩
    refine ⟨p.1, (mem_support_pmfQ_iff _ _ _).2 h1, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨p.2, (mem_support_pmfQ_iff _ _ _).2 h2', by ext <;> rfl⟩

/-- Acceptance probability `P((\sigma_1, \sigma_2) \neq (3, 3))` in Steps 3-4 of the mean-field
sampling procedure. -/
def faceAcceptProb (L₂ : MeanFieldState) (h2 : 2 ≤ cellCountNorm L₂.1) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, if p ≠ (3, 3) then facePairRawPMF L₂ h2 p else 0

theorem faceAcceptProb_def (L₂ : MeanFieldState) (h2 : 2 ≤ cellCountNorm L₂.1) :
    faceAcceptProb L₂ h2 =
      ∑' p : ℕ × ℕ, if p ≠ (3, 3) then facePairRawPMF L₂ h2 p else 0 := by rfl

theorem exists_non33_mem_support_facePairRawPMF (L₂ : MeanFieldState)
    (h1 : 1 ≤ countGeFour L₂.1) (h2 : 2 ≤ cellCountNorm L₂.1) :
    ∃ p ∈ {q : ℕ × ℕ | q ≠ (3, 3)}, p ∈ (facePairRawPMF L₂ h2).support := by
  obtain ⟨σ₁, hσ₁_ge4, hσ₁_L2⟩ := exists_ge_four_of_pos_countGeFour (by linarith)
  have hcell3 : 1 ≤ cellCountNorm (removeGon L₂ σ₁).1 := by
    linarith [cellCountNorm_sub_one_le_removeGon L₂ σ₁]
  obtain ⟨σ₂, hσ₂_ge3, hσ₂_L3⟩ := exists_ge_three_of_pos_cellCountNorm (by linarith)
  refine ⟨(σ₁, σ₂), ?_, ?_⟩
  · intro heq
    have : σ₁ = 3 := congrArg Prod.fst heq
    omega
  · rw [mem_support_facePairRawPMF_iff]
    exact ⟨⟨by omega, hσ₁_L2⟩, ⟨hσ₂_ge3, hσ₂_L3⟩⟩

theorem faceAcceptProb_pos (L₂ : MeanFieldState) (h1 : 1 ≤ countGeFour L₂.1)
    (h2 : 2 ≤ cellCountNorm L₂.1) : 0 < faceAcceptProb L₂ h2 := by
  obtain ⟨p, hp_ne, hp_supp⟩ := exists_non33_mem_support_facePairRawPMF L₂ h1 h2
  rw [faceAcceptProb_def]
  have hne : p ≠ (3, 3) := hp_ne
  have hle : facePairRawPMF L₂ h2 p ≤
      ∑' q : ℕ × ℕ, if q ≠ (3, 3) then facePairRawPMF L₂ h2 q else 0 := by
    have hle' := le_tsum (fun q ↦ if q ≠ (3, 3) then facePairRawPMF L₂ h2 q else 0) p
    simpa [hne] using hle'
  have hp_pos : 0 < facePairRawPMF L₂ h2 p := (PMF.apply_pos_iff _ _).2 hp_supp
  exact lt_of_lt_of_le hp_pos hle

/-- Conditioned face-merging pair distribution on `{(\sigma_1, \sigma_2) \neq (3, 3)}`. -/
def facePairPMF (L₂ : MeanFieldState) (h1 : 1 ≤ countGeFour L₂.1)
    (h2 : 2 ≤ cellCountNorm L₂.1) : PMF (ℕ × ℕ) :=
  (facePairRawPMF L₂ h2).filter {p : ℕ × ℕ | p ≠ (3, 3)}
    (exists_non33_mem_support_facePairRawPMF L₂ h1 h2)

theorem mem_support_facePairPMF_iff (L₂ : MeanFieldState) (h1 : 1 ≤ countGeFour L₂.1)
    (h2 : 2 ≤ cellCountNorm L₂.1) (p : ℕ × ℕ) :
    p ∈ (facePairPMF L₂ h1 h2).support ↔
      p ≠ (3, 3) ∧ (3 ≤ p.1 ∧ 1 ≤ L₂.1 p.1) ∧
        (3 ≤ p.2 ∧ 1 ≤ (removeGon L₂ p.1).1 p.2) := by
  rw [facePairPMF, PMF.mem_support_filter_iff, Set.mem_ofPred_eq,
    mem_support_facePairRawPMF_iff]

/-- Non-absorbing 5-step transition PMF given an explicit proof of `IsNonAbsorbingMeanField`. -/
def meanFieldActiveStepPMF (L : MeanFieldState) (h : IsNonAbsorbingMeanField L.1) :
    PMF MeanFieldState :=
  (pmfQTilde L h.sideCountGeFour_pos).bind fun ν₁ ↦
    let L₁ := removeGon L ν₁
    have h4_1 : 2 ≤ countGeFour L₁.1 := by
      have := countGeFour_sub_one_le_removeGon L ν₁
      rw [isNonAbsorbingMeanField_def] at h
      linarith
    have h3_1 : 3 ≤ cellCountNorm L₁.1 := by
      have := cellCountNorm_sub_one_le_removeGon L ν₁
      rw [isNonAbsorbingMeanField_def] at h
      linarith
    (pmfQTilde L₁ (sideCountGeFour_pos_of_one_le (by linarith))).bind fun ν₂ ↦
      let L₂ := removeGon L₁ ν₂
      have h4_2 : 1 ≤ countGeFour L₂.1 := by
        linarith [countGeFour_sub_one_le_removeGon L₁ ν₂]
      have h3_2 : 2 ≤ cellCountNorm L₂.1 := by
        linarith [cellCountNorm_sub_one_le_removeGon L₁ ν₂]
      (facePairPMF L₂ h4_2 h3_2).map fun σ ↦
        meanFieldUpdate L ν₁ ν₂ σ.1 σ.2

theorem meanFieldActiveStepPMF_def (L : MeanFieldState) (h : IsNonAbsorbingMeanField L.1) :
    meanFieldActiveStepPMF L h =
      (pmfQTilde L h.sideCountGeFour_pos).bind fun ν₁ ↦
        let L₁ := removeGon L ν₁
        have h4_1 : 2 ≤ countGeFour L₁.1 := by
          have := countGeFour_sub_one_le_removeGon L ν₁
          rw [isNonAbsorbingMeanField_def] at h
          linarith
        have h3_1 : 3 ≤ cellCountNorm L₁.1 := by
          have := cellCountNorm_sub_one_le_removeGon L ν₁
          rw [isNonAbsorbingMeanField_def] at h
          linarith
        (pmfQTilde L₁ (sideCountGeFour_pos_of_one_le (by linarith))).bind fun ν₂ ↦
          let L₂ := removeGon L₁ ν₂
          have h4_2 : 1 ≤ countGeFour L₂.1 := by
            linarith [countGeFour_sub_one_le_removeGon L₁ ν₂]
          have h3_2 : 2 ≤ cellCountNorm L₂.1 := by
            linarith [cellCountNorm_sub_one_le_removeGon L₁ ν₂]
          (facePairPMF L₂ h4_2 h3_2).map fun σ ↦
            meanFieldUpdate L ν₁ ν₂ σ.1 σ.2 := by rfl

/-- One-step transition PMF of the mean-field Markov chain on `MeanFieldState`. -/
def meanFieldStepPMF (L : MeanFieldState) : PMF MeanFieldState := by
  classical
  exact if h : IsNonAbsorbingMeanField L.1 then
    meanFieldActiveStepPMF L h
  else
    PMF.pure L

theorem meanFieldStepPMF_of_nonAbsorbing {L : MeanFieldState}
    (h : IsNonAbsorbingMeanField L.1) :
    meanFieldStepPMF L = meanFieldActiveStepPMF L h := by
  classical
  change (if h' : IsNonAbsorbingMeanField L.1 then meanFieldActiveStepPMF L h' else PMF.pure L) = _
  split_ifs
  rfl

theorem meanFieldStepPMF_of_not_nonAbsorbing {L : MeanFieldState}
    (h : ¬ IsNonAbsorbingMeanField L.1) :
    meanFieldStepPMF L = PMF.pure L := by
  classical
  change (if h' : IsNonAbsorbingMeanField L.1 then meanFieldActiveStepPMF L h' else PMF.pure L) = _
  split_ifs
  rfl

/-- Transition Markov kernel of the mean-field foam model. -/
def meanFieldKernel : ProbabilityTheory.Kernel MeanFieldState MeanFieldState :=
  ProbabilityTheory.Kernel.ofPMF meanFieldStepPMF

theorem meanFieldKernel_def :
    meanFieldKernel = ProbabilityTheory.Kernel.ofPMF meanFieldStepPMF := by rfl

instance instIsMarkovKernelMeanFieldKernel : IsMarkovKernel meanFieldKernel := by
  rw [meanFieldKernel_def]
  infer_instance

/-- Path law of the homogeneous mean-field Markov chain starting from initial distribution
`\nu`. -/
def meanFieldChain (ν : Measure MeanFieldState) :
    Measure (ℕ → MeanFieldState) :=
  TauCeti.Probability.markovChainLaw ν meanFieldKernel

theorem meanFieldChain_def (ν : Measure MeanFieldState) :
    meanFieldChain ν = TauCeti.Probability.markovChainLaw ν meanFieldKernel := by rfl

end FiveStepTransition

section NormDecreaseLaws

private theorem exists_update_params_of_mem_support {L L' : MeanFieldState}
    (hnonabs : IsNonAbsorbingMeanField L.1) (hmem : L' ∈ (meanFieldStepPMF L).support) :
    ∃ ν₁ ν₂ σ₁ σ₂ : ℕ,
      4 ≤ ν₁ ∧ 4 ≤ ν₂ ∧ 3 ≤ σ₁ ∧ 3 ≤ σ₂ ∧ (σ₁, σ₂) ≠ (3, 3) ∧
      1 ≤ L.1 ν₁ ∧
      1 ≤ (removeGon L ν₁).1 ν₂ ∧
      1 ≤ (removeGon (removeGon L ν₁) ν₂).1 σ₁ ∧
      1 ≤ (removeGon (removeGon (removeGon L ν₁) ν₂) σ₁).1 σ₂ ∧
      L' = meanFieldUpdate L ν₁ ν₂ σ₁ σ₂ := by
  rw [meanFieldStepPMF_of_nonAbsorbing hnonabs, meanFieldActiveStepPMF_def,
    PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨ν₁, hν₁_supp, hmem1⟩
  rw [PMF.mem_support_bind_iff] at hmem1
  rcases hmem1 with ⟨ν₂, hν₂_supp, hmem2⟩
  rw [PMF.mem_support_map_iff] at hmem2
  rcases hmem2 with ⟨⟨σ₁, σ₂⟩, hσ_supp, rfl⟩
  rw [mem_support_pmfQTilde_iff] at hν₁_supp hν₂_supp
  rw [mem_support_facePairPMF_iff] at hσ_supp
  exact ⟨ν₁, ν₂, σ₁, σ₂, hν₁_supp.1, hν₂_supp.1, hσ_supp.2.1.1, hσ_supp.2.2.1,
    hσ_supp.1, hν₁_supp.2, hν₂_supp.2, hσ_supp.2.1.2, hσ_supp.2.2.2, rfl⟩

/-- At every non-absorbing state, every reachable next state loses one polygon
(`\|L'\| = \|L\| - 1`). -/
theorem cellCountNorm_eq_of_mem_support_meanFieldStepPMF {L L' : MeanFieldState}
    (hnonabs : IsNonAbsorbingMeanField L.1) (hmem : L' ∈ (meanFieldStepPMF L).support) :
    cellCountNorm L'.1 = cellCountNorm L.1 - 1 := by
  obtain ⟨ν₁, ν₂, σ₁, σ₂, hν₁, hν₂, hσ₁, hσ₂, h33, h1, h2, h3, h4, rfl⟩ :=
    exists_update_params_of_mem_support hnonabs hmem
  exact cellCountNorm_meanFieldUpdate hν₁ hν₂ hσ₁ hσ₂ h33 h1 h2 h3 h4

/-- At every non-absorbing state, every reachable next state loses six total sides
(`\|L'\|_s = \|L\|_s - 6`). -/
theorem sideCountNorm_eq_of_mem_support_meanFieldStepPMF {L L' : MeanFieldState}
    (hnonabs : IsNonAbsorbingMeanField L.1) (hmem : L' ∈ (meanFieldStepPMF L).support) :
    sideCountNorm L'.1 = sideCountNorm L.1 - 6 := by
  obtain ⟨ν₁, ν₂, σ₁, σ₂, hν₁, hν₂, hσ₁, hσ₂, h33, h1, h2, h3, h4, rfl⟩ :=
    exists_update_params_of_mem_support hnonabs hmem
  exact sideCountNorm_meanFieldUpdate hν₁ hν₂ hσ₁ hσ₂ h33 h1 h2 h3 h4

/-- Almost-sure sample-path recurrence under `meanFieldChain`: whenever `L(m)` is
non-absorbing, `\|L(m+1)\| = \|L(m)\| - 1` and `\|L(m+1)\|_s = \|L(m)\|_s - 6`. -/
theorem meanFieldChain_ae_norm_decrease (ν : Measure MeanFieldState) [IsProbabilityMeasure ν]
    (m : ℕ) :
    ∀ᵐ ω ∂(meanFieldChain ν), IsNonAbsorbingMeanField (ω m).1 →
      cellCountNorm (ω (m + 1)).1 = cellCountNorm (ω m).1 - 1 ∧
      sideCountNorm (ω (m + 1)).1 = sideCountNorm (ω m).1 - 6 := by
  classical
  let P : MeanFieldState × MeanFieldState → Prop := fun p ↦
    IsNonAbsorbingMeanField p.1.1 →
      cellCountNorm p.2.1 = cellCountNorm p.1.1 - 1 ∧
      sideCountNorm p.2.1 = sideCountNorm p.1.1 - 6
  change ∀ᵐ ω ∂(meanFieldChain ν), P (ω m, ω (m + 1))
  rw [ae_iff]
  have hpair : Measurable (fun ω : ℕ → MeanFieldState ↦ (ω m, ω (m + 1))) :=
    (measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))
  have hS : MeasurableSet {p : MeanFieldState × MeanFieldState | ¬ P p} :=
    (Set.to_countable _).measurableSet
  have hpre : {ω : ℕ → MeanFieldState | ¬ P (ω m, ω (m + 1))} =
      (fun ω ↦ (ω m, ω (m + 1))) ⁻¹' {p | ¬ P p} := rfl
  rw [hpre, ← Measure.map_apply hpair hS, meanFieldChain_def,
    TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hS]
  have hslice : ∀ s : MeanFieldState, meanFieldKernel s {t | ¬ P (s, t)} = 0 := by
    intro s
    rw [meanFieldKernel_def, Kernel.ofPMF_apply,
      PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet, Set.disjoint_left]
    intro t ht_supp ht_bad
    simp only [Set.mem_ofPred_eq, P] at ht_bad
    apply ht_bad
    intro hnonabs
    exact ⟨cellCountNorm_eq_of_mem_support_meanFieldStepPMF hnonabs ht_supp,
      sideCountNorm_eq_of_mem_support_meanFieldStepPMF hnonabs ht_supp⟩
  change ∫⁻ s, meanFieldKernel s {t | ¬ P (s, t)} ∂_ = 0
  simp [hslice]

private theorem isValid_hexagonal (k : ℕ) :
    IsValidMeanFieldState (lp.single (E := fun _ : ℕ ↦ ℝ) 1 6 (k : ℝ)) := by
  rw [isValidMeanFieldState_def]
  intro i
  constructor
  · intro hi
    have hne : i ≠ 6 := by omega
    rw [lp.single_apply, Pi.single_eq_of_ne hne]
  · intro _
    by_cases hi6 : i = 6
    · subst hi6
      exact ⟨k, by rw [lp.single_apply, Pi.single_eq_same]⟩
    · exact ⟨0, by rw [lp.single_apply, Pi.single_eq_of_ne hi6, Nat.cast_zero]⟩

/-- Non-vacuity witness: an ordered hexagonal initial state with `k` hexagons (`6`-gons). -/
def hexagonalInitState (k : ℕ) : MeanFieldState :=
  ⟨lp.single 1 6 (k : ℝ), isValid_hexagonal k⟩

theorem hexagonalInitState_apply (k i : ℕ) :
    (hexagonalInitState k).1 i = if i = 6 then (k : ℝ) else 0 := by
  change lp.single (E := fun _ : ℕ ↦ ℝ) 1 6 (k : ℝ) i = _
  rw [lp.single_apply]
  by_cases hi6 : i = 6
  · subst hi6
    simp
  · rw [Pi.single_eq_of_ne hi6]
    simp [hi6]

theorem hexagonalInitState_cellCountNorm (k : ℕ) :
    cellCountNorm (hexagonalInitState k).1 = (k : ℝ) := by
  rw [cellCountNorm_def]
  have heq : (fun i : ℕ ↦ if 3 ≤ i then (hexagonalInitState k).1 i else 0) =
      fun i : ℕ ↦ if i = 6 then (k : ℝ) else 0 := by
    funext i
    rw [hexagonalInitState_apply]
    by_cases hi6 : i = 6
    · subst hi6; simp
    · simp [hi6]
  rw [heq, tsum_ite_eq]

theorem hexagonalInitState_countGeFour (k : ℕ) :
    countGeFour (hexagonalInitState k).1 = (k : ℝ) := by
  rw [countGeFour_def]
  have heq : (fun i : ℕ ↦ if 4 ≤ i then (hexagonalInitState k).1 i else 0) =
      fun i : ℕ ↦ if i = 6 then (k : ℝ) else 0 := by
    funext i
    rw [hexagonalInitState_apply]
    by_cases hi6 : i = 6
    · subst hi6; simp
    · simp [hi6]
  rw [heq, tsum_ite_eq]

theorem hexagonalInitState_sideCountNorm (k : ℕ) :
    sideCountNorm (hexagonalInitState k).1 = 6 * (k : ℝ) := by
  rw [sideCountNorm_def]
  have heq : (fun i : ℕ ↦ if 3 ≤ i then (i : ℝ) * (hexagonalInitState k).1 i else 0) =
      fun i : ℕ ↦ if i = 6 then 6 * (k : ℝ) else 0 := by
    funext i
    rw [hexagonalInitState_apply]
    by_cases hi6 : i = 6
    · subst hi6; simp
    · simp [hi6]
  rw [heq, tsum_ite_eq]

theorem hexagonalInitState_isNonAbsorbing {k : ℕ} (hk : 4 ≤ k) :
    IsNonAbsorbingMeanField (hexagonalInitState k).1 := by
  rw [isNonAbsorbingMeanField_def, hexagonalInitState_countGeFour,
    hexagonalInitState_cellCountNorm]
  have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  constructor <;> linarith

end NormDecreaseLaws

section CadlagAndGelation

/-- Scaled `n`-gon density process `u_n^N(t; \gamma)` from Eq. (`subprobs`), taking value
`L_n^N(m) / N` on `[m / (N \gamma), (m + 1) / (N \gamma))` and `0` for `t < 0`. -/
def scaledDensity (L_seq : ℕ → MeanFieldState) (N n : ℕ) (γ t : ℝ) : ℝ :=
  ∑' m : ℕ,
    if t ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) then
      (L_seq m).1 n / (N : ℝ)
    else 0

theorem scaledDensity_def (L_seq : ℕ → MeanFieldState) (N n : ℕ) (γ t : ℝ) :
    scaledDensity L_seq N n γ t =
      ∑' m : ℕ,
        if t ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) then
          (L_seq m).1 n / (N : ℝ)
        else 0 := by rfl

theorem scaledDensity_eq_of_mem_Ico (L_seq : ℕ → MeanFieldState) {N : ℕ} (hN : 0 < N)
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) {m : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ))) :
    scaledDensity L_seq N n γ t = (L_seq m).1 n / (N : ℝ) := by
  have hc : 0 < (N : ℝ) * γ := mul_pos (Nat.cast_pos.2 hN) hγ
  rw [scaledDensity_def]
  have huniq : (∑' k : ℕ,
      if t ∈ Set.Ico ((k : ℝ) / ((N : ℝ) * γ)) (((k + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) then
        (L_seq k).1 n / (N : ℝ)
      else 0) = ∑' k : ℕ, if k = m then (L_seq m).1 n / (N : ℝ) else 0 := by
    refine tsum_congr fun k ↦ ?_
    by_cases hkm : k = m
    · subst hkm
      simp only [ht, ↓reduceIte]
    · have hnotin :
          t ∉ Set.Ico ((k : ℝ) / ((N : ℝ) * γ)) (((k + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) := by
        intro hk
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · have hle : k + 1 ≤ m := hlt
          have h1 : (((k + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) ≤ (m : ℝ) / ((N : ℝ) * γ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle) hc.le
          linarith [hk.2, ht.1]
        · have hle : m + 1 ≤ k := hgt
          have h1 : (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) ≤ (k : ℝ) / ((N : ℝ) * γ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hle) hc.le
          linarith [ht.2, hk.1]
      simp only [hnotin, hkm, ↓reduceIte]
  rw [huniq, tsum_ite_eq]

theorem scaledDensity_eq_zero_of_neg (L_seq : ℕ → MeanFieldState) {N : ℕ} (hN : 0 < N)
    (n : ℕ) {γ t : ℝ} (hγ : 0 < γ) (ht : t < 0) :
    scaledDensity L_seq N n γ t = 0 := by
  have hc : 0 < (N : ℝ) * γ := mul_pos (Nat.cast_pos.2 hN) hγ
  rw [scaledDensity_def]
  have hzero : ∀ m : ℕ,
      (if t ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) then
        (L_seq m).1 n / (N : ℝ)
      else 0) = 0 := by
    intro m
    have hnonneg : 0 ≤ (m : ℝ) / ((N : ℝ) * γ) := div_nonneg (Nat.cast_nonneg _) hc.le
    split_ifs with hmem
    · linarith [hmem.1]
    · rfl
  simp_rw [hzero]
  simp

theorem scaledDensity_continuousWithinAt_Ici (L_seq : ℕ → MeanFieldState) {N : ℕ}
    (hN : 0 < N) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    ContinuousWithinAt (scaledDensity L_seq N n γ) (Set.Ici t) t := by
  have hc : 0 < (N : ℝ) * γ := mul_pos (Nat.cast_pos.2 hN) hγ
  rcases lt_or_ge t 0 with ht | ht
  · have hev : ∀ᶠ s in 𝓝[Set.Ici t] t,
        scaledDensity L_seq N n γ s = scaledDensity L_seq N n γ t := by
      have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht
      filter_upwards [nhdsWithin_le_nhds hmem] with s hs
      rw [scaledDensity_eq_zero_of_neg L_seq hN n hγ hs,
        scaledDensity_eq_zero_of_neg L_seq hN n hγ ht]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  · let m : ℕ := Nat.floor (t * ((N : ℝ) * γ))
    have hm_le : (m : ℝ) / ((N : ℝ) * γ) ≤ t := by
      rw [div_le_iff₀ hc]
      exact Nat.floor_le (mul_nonneg ht hc.le)
    have ht_lt : t < ((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ) := by
      rw [lt_div_iff₀ hc]
      exact_mod_cast Nat.lt_floor_add_one (t * ((N : ℝ) * γ))
    have hmem_nhds : Set.Ico t (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) ∈ 𝓝[Set.Ici t] t :=
      Ico_mem_nhdsGE ht_lt
    have hev : ∀ᶠ s in 𝓝[Set.Ici t] t,
        scaledDensity L_seq N n γ s = scaledDensity L_seq N n γ t := by
      filter_upwards [hmem_nhds] with s hs
      have hs_ico : s ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) :=
        ⟨hm_le.trans hs.1, hs.2⟩
      have ht_ico : t ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) :=
        ⟨hm_le, ht_lt⟩
      rw [scaledDensity_eq_of_mem_Ico L_seq hN n hγ hs_ico,
        scaledDensity_eq_of_mem_Ico L_seq hN n hγ ht_ico]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

theorem scaledDensity_exists_tendsto_nhdsLT (L_seq : ℕ → MeanFieldState) {N : ℕ}
    (hN : 0 < N) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    ∃ l, Tendsto (scaledDensity L_seq N n γ) (𝓝[<] t) (𝓝 l) := by
  have hc : 0 < (N : ℝ) * γ := mul_pos (Nat.cast_pos.2 hN) hγ
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (scaledDensity_eq_zero_of_neg L_seq hN n hγ (lt_of_lt_of_le hs ht)).symm
  · have htc_pos : 0 < t * ((N : ℝ) * γ) := mul_pos ht hc
    by_cases hex : ∃ k : ℕ, t * ((N : ℝ) * γ) = ((k + 1 : ℕ) : ℝ)
    · rcases hex with ⟨k, hk⟩
      refine ⟨(L_seq k).1 n / (N : ℝ), tendsto_const_nhds.congr' ?_⟩
      have hlo : (k : ℝ) / ((N : ℝ) * γ) < t := by
        rw [div_lt_iff₀ hc, hk]
        exact_mod_cast Nat.lt_succ_self k
      have hhi : t = ((k + 1 : ℕ) : ℝ) / ((N : ℝ) * γ) := by
        rw [← hk, mul_div_cancel_right₀ _ hc.ne']
      filter_upwards [Ioo_mem_nhdsLT hlo] with s hs
      have hs_ico : s ∈ Set.Ico ((k : ℝ) / ((N : ℝ) * γ)) (((k + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) :=
        ⟨hs.1.le, hhi ▸ hs.2⟩
      exact (scaledDensity_eq_of_mem_Ico L_seq hN n hγ hs_ico).symm
    · let m : ℕ := Nat.floor (t * ((N : ℝ) * γ))
      refine ⟨(L_seq m).1 n / (N : ℝ), tendsto_const_nhds.congr' ?_⟩
      have hm_le : (m : ℝ) ≤ t * ((N : ℝ) * γ) := Nat.floor_le htc_pos.le
      have hm_ne : (m : ℝ) ≠ t * ((N : ℝ) * γ) := by
        intro heq
        by_cases hm0 : m = 0
        · rw [hm0, Nat.cast_zero] at heq
          linarith
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          exact hex ⟨k, by rw [← heq, hk]⟩
      have hm_lt : (m : ℝ) / ((N : ℝ) * γ) < t := by
        rw [div_lt_iff₀ hc]
        exact lt_of_le_of_ne hm_le hm_ne
      have ht_lt : t < ((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ) := by
        rw [lt_div_iff₀ hc]
        exact_mod_cast Nat.lt_floor_add_one (t * ((N : ℝ) * γ))
      filter_upwards [Ioo_mem_nhdsLT hm_lt] with s hs
      have hs_ico : s ∈ Set.Ico ((m : ℝ) / ((N : ℝ) * γ)) (((m + 1 : ℕ) : ℝ) / ((N : ℝ) * γ)) :=
        ⟨hs.1.le, hs.2.trans ht_lt⟩
      exact (scaledDensity_eq_of_mem_Ico L_seq hN n hγ hs_ico).symm

/-- For `0 < N` and `0 < \gamma`, `t \mapsto u_n^N(t; \gamma)` is càdlàg on `ℝ`. -/
theorem scaledDensity_isCadlag (L_seq : ℕ → MeanFieldState) {N : ℕ} (hN : 0 < N) (n : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    IsCadlag (scaledDensity L_seq N n γ) where
  isRightContinuous t :=
    (scaledDensity_continuousWithinAt_Ici L_seq hN n hγ t).mono Set.Ioi_subset_Ici_self
  tendsto_nhdsLT t := scaledDensity_exists_tendsto_nhdsLT L_seq hN n hγ t

/-- Normalized `n`-gon density `\hat u_n = u_n / \sum_{j \ge 3} u_j` (Section 5,
`manuscript.tex:1260`). -/
def normalizedDensity (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  u n / ∑' j : ℕ, if 3 ≤ j then u j else 0

theorem normalizedDensity_def (u : ℕ → ℝ) (n : ℕ) :
    normalizedDensity u n = u n / ∑' j : ℕ, if 3 ≤ j then u j else 0 := by rfl

theorem normalizedDensity_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (n : ℕ) :
    0 ≤ normalizedDensity u n := by
  rw [normalizedDensity_def]
  exact div_nonneg (hu n) (tsum_nonneg fun j ↦ by split_ifs <;> [exact hu j; exact le_rfl])

theorem normalizedDensity_le_one {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hsum : Summable u)
    {n : ℕ} (hn : 3 ≤ n) :
    normalizedDensity u n ≤ 1 := by
  rw [normalizedDensity_def]
  have hsum3 : Summable (fun j : ℕ ↦ if 3 ≤ j then u j else 0) :=
    hsum.of_nonneg_of_le (fun j ↦ by by_cases hj : 3 ≤ j <;> simp [hj, hu j])
      (fun j ↦ by by_cases hj : 3 ≤ j <;> simp [hj, hu j])
  have hle : u n ≤ ∑' j : ℕ, if 3 ≤ j then u j else 0 := by
    have hterm : (if 3 ≤ n then u n else 0) ≤ ∑' j : ℕ, if 3 ≤ j then u j else 0 :=
      hsum3.le_tsum n fun j _ ↦ by by_cases hj : 3 ≤ j <;> simp [hj, hu j]
    simpa [hn] using hterm
  have hnn : 0 ≤ ∑' j : ℕ, if 3 ≤ j then u j else 0 :=
    tsum_nonneg fun j ↦ by
      split_ifs
      · exact hu j
      · exact le_rfl
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).2 hle

theorem tsum_normalizedDensity_eq_one {u : ℕ → ℝ}
    (hpos : 0 < ∑' j : ℕ, if 3 ≤ j then u j else 0) :
    ∑' n : ℕ, (if 3 ≤ n then normalizedDensity u n else 0) = 1 := by
  simp only [normalizedDensity_def]
  have hrew : (∑' n : ℕ, if 3 ≤ n then u n / ∑' j : ℕ, (if 3 ≤ j then u j else 0) else 0) =
      ∑' n : ℕ, (if 3 ≤ n then u n else 0) / ∑' j : ℕ, (if 3 ≤ j then u j else 0) := by
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> simp
  rw [hrew, tsum_div_const, div_self (ne_of_gt hpos)]

/-- Gelation fraction `\mathrm{Gel}(L) = \max\{i : L_i > 0\} / \|L\|_s` (`0` when `L` has
no polygons; `manuscript.tex:1273`). -/
def gelFractionMeanField (L : MeanFieldState) : ℝ :=
  if h : (supportFinset L).Nonempty then
    ((supportFinset L).max' h : ℝ) / sideCountNorm L.1
  else 0

theorem gelFractionMeanField_def (L : MeanFieldState) :
    gelFractionMeanField L =
      if h : (supportFinset L).Nonempty then
        ((supportFinset L).max' h : ℝ) / sideCountNorm L.1
      else 0 := by rfl

theorem gelFractionMeanField_nonneg (L : MeanFieldState) : 0 ≤ gelFractionMeanField L := by
  rw [gelFractionMeanField_def]
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (sideCountNorm_nonneg L)
  · exact le_rfl

theorem gelFractionMeanField_le_one (L : MeanFieldState) : gelFractionMeanField L ≤ 1 := by
  rw [gelFractionMeanField_def]
  split_ifs with h
  · let m := (supportFinset L).max' h
    have hm_mem : m ∈ supportFinset L := Finset.max'_mem _ h
    have hm_ne : L.1 m ≠ 0 := (mem_supportFinset_iff L m).1 hm_mem
    obtain ⟨hm3, hm1⟩ := L.2.one_le_of_ne_zero hm_ne
    have hterm : (m : ℝ) ≤ if 3 ≤ m then (m : ℝ) * L.1 m else 0 := by
      split_ifs
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hle_sum : (m : ℝ) ≤ sideCountNorm L.1 := by
      rw [sideCountNorm_def]
      refine hterm.trans (L.2.summable_mul_geThree.le_tsum m fun j _ ↦ ?_)
      split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (L.2.nonneg j); exact le_rfl]
    have hpos : 0 < sideCountNorm L.1 := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      linarith
    exact (div_le_one hpos).2 hle_sum
  · norm_num

theorem gelFractionMeanField_eq_of_pos {L : MeanFieldState} (hpos : 0 < cellCountNorm L.1) :
    ∃ (h : (supportFinset L).Nonempty),
      gelFractionMeanField L = ((supportFinset L).max' h : ℝ) / sideCountNorm L.1 := by
  obtain ⟨n, _, hn1⟩ := exists_ge_three_of_pos_cellCountNorm hpos
  have hne : (supportFinset L).Nonempty := ⟨n, (mem_supportFinset_iff L n).2 (by linarith)⟩
  refine ⟨hne, ?_⟩
  rw [gelFractionMeanField_def]
  split_ifs
  rfl

theorem gelFractionMeanField_hexagonalInitState {k : ℕ} (hk : 1 ≤ k) :
    gelFractionMeanField (hexagonalInitState k) = 1 / (k : ℝ) := by
  have hsupp : supportFinset (hexagonalInitState k) = {6} := by
    ext i
    rw [mem_supportFinset_iff, hexagonalInitState_apply]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    by_cases hi6 : i = 6 <;> simp [hi6, hk0]
  have hne : (supportFinset (hexagonalInitState k)).Nonempty := by
    rw [hsupp]
    exact ⟨6, Finset.mem_singleton_self 6⟩
  have hmax : (supportFinset (hexagonalInitState k)).max' hne = 6 := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      rw [hsupp, Finset.mem_singleton] at hy
      omega
    · refine Finset.le_max' _ _ ?_
      rw [hsupp, Finset.mem_singleton]
  rw [gelFractionMeanField_def]
  split_ifs
  rw [hmax, hexagonalInitState_sideCountNorm]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  norm_num
  field_simp [hk0]

end CadlagAndGelation

end Papers.arxiv_2101_00966
