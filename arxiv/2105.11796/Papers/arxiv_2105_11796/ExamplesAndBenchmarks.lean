module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Kim, Stanley Bak, Parasara Sridhar
   Duggirala, "Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear
   Systems", arXiv:2105.11796 (v2), https://arxiv.org/abs/2105.11796. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11796.DynamicReachability

/-!
# Worked Examples, Diagonal Template Combinatorics, and Benchmark Models

This module formalizes the concrete worked examples, diagonal template counting arguments, and
nonlinear benchmark models from Sections 3 and 5 (`prelims.tex:60-98`, `evaluation.tex:14-87`) of
Kim, Bak, and Duggirala, *Automatic Dynamic Parallelotope Bundles for Reachability Analysis of
Nonlinear Systems* (`arXiv:2105.11796v2`):

- **Example 1 (`ex:ptope`, Eq. (4))**: the two-dimensional parallelotope `0 ≤ x - y ≤ 1`,
  `0 ≤ y ≤ 1`, its template matrix `example1Template`, invertibility, exact anchor and vertices
  `(0, 0)`, `(1, 0)`, `(2, 1)`, `(1, 1)`, and converted generators `(1, 0)` and `(1, 1)`.
- **Example 2 and diagonal template combinatorics (`evaluation.tex:14-31, 84-86`)**: unit
  axis-aligned directions `unitAxisDir`, diagonal sum and difference directions `diagSumDir` and
  `diagDiffDir`, exact cardinalities `n` and `2 * Nat.choose n 2`, disjointness, total count
  `n ^ 2`, total diagonal parallelotope templates `Nat.choose (n ^ 2) n`, and the two-dimensional
  counts `6` and `5`.
- **Table 1 benchmark initial boxes and the 7D COVID supermodel (`evaluation.tex:35-76`,
  Eq. (9))**: axis-aligned initial boxes for all six benchmark systems (`vanderpolInitBox`,
  `jetEngineInitBox`, `fitzHughNagumoInitBox`, `sirInitBox`, `coupledVanderpolInitBox`,
  `covidInitBox`), continuity of the 7D discrete-time COVID supermodel dynamics
  `covidSupermodelStep`, and soundness of static and dynamic parallelotope bundle reachability from
  `covidInitBox.toSet`.
-/

namespace Papers.arxiv_2105_11796

open Matrix

public section

/-! ### Example 1: Two-Dimensional Parallelotope Conversion (`ex:ptope`, Eq. (4)) -/

/-- Template matrix `Λ = [[1, -1], [0, 1]]` for the two-dimensional parallelotope `P` given by
`0 ≤ x - y ≤ 1`, `0 ≤ y ≤ 1` (Section 3, Example 1, Eq. (4)). -/
@[expose] def example1Template : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -1; 0, 1]

/-- Definitional unfolding of `example1Template`. -/
theorem example1Template_def : example1Template = !![1, -1; 0, 1] := rfl

/-- Half-space parallelotope `P` in `ℝ²` defined by `0 ≤ x - y ≤ 1` and `0 ≤ y ≤ 1`
(Section 3, Example 1, Eq. (4)). -/
@[expose] def example1Parallelotope : HalfSpaceParallelotope 2 where
  template := example1Template
  lower := ![0, 0]
  upper := ![1, 1]
  lower_le_upper i := by
    fin_cases i <;> norm_num

/-- The template matrix `example1Template` has determinant `1` and is therefore invertible. -/
theorem example1Template_isUnit : IsUnit example1Template := by
  rw [Matrix.isUnit_iff_isUnit_det, example1Template_def, Matrix.det_fin_two]
  norm_num

private lemma example1Template_inv_mulVec_of_mulVec_eq {v b : Fin 2 → ℝ}
    (h : example1Template *ᵥ v = b) :
    example1Template⁻¹ *ᵥ b = v := by
  have hdet : IsUnit example1Template.det :=
    (Matrix.isUnit_iff_isUnit_det example1Template).mp example1Template_isUnit
  have hinv_mul : example1Template⁻¹ * example1Template = 1 :=
    Matrix.nonsing_inv_mul example1Template hdet
  rw [← h, mulVec_mulVec, hinv_mul, one_mulVec]

/-- In Example 1, the anchor vertex `v₁` solving `x - y = 0, y = 0` is `(0, 0)`
(`prelims.tex:76-78`). -/
theorem example1_vertexZero : example1Parallelotope.vertexZero = ![0, 0] := by
  rw [HalfSpaceParallelotope.vertexZero_def]
  apply example1Template_inv_mulVec_of_mulVec_eq
  ext i
  fin_cases i <;> norm_num [example1Parallelotope, example1Template, Matrix.mulVec, dotProduct]

/-- In Example 1, the vertex `v₂` solving `x - y = 1, y = 0` is `(1, 0)`
(`prelims.tex:82-84`). -/
theorem example1_vertexSucc_zero : example1Parallelotope.vertexSucc 0 = ![1, 0] := by
  rw [HalfSpaceParallelotope.vertexSucc_def]
  apply example1Template_inv_mulVec_of_mulVec_eq
  ext i
  fin_cases i <;> norm_num [example1Parallelotope, example1Template, Matrix.mulVec, dotProduct]

/-- In Example 1, the vertex `v₃` solving `x - y = 0, y = 1` is `(1, 1)`
(`prelims.tex:86-88`). -/
theorem example1_vertexSucc_one : example1Parallelotope.vertexSucc 1 = ![1, 1] := by
  rw [HalfSpaceParallelotope.vertexSucc_def]
  apply example1Template_inv_mulVec_of_mulVec_eq
  ext i
  fin_cases i <;> norm_num [example1Parallelotope, example1Template, Matrix.mulVec, dotProduct]

/-- In Example 1, the first converted generator is `g₁ = v₂ - a = (1, 0)`
(`prelims.tex:90`). -/
theorem example1_generator_zero :
    example1Parallelotope.toGenParallelotope.generators 0 = ![1, 0] := by
  rw [HalfSpaceParallelotope.toGenParallelotope_generators, example1_vertexSucc_zero,
    example1_vertexZero]
  ext i
  fin_cases i <;> norm_num

/-- In Example 1, the second converted generator is `g₂ = v₃ - a = (1, 1)`
(`prelims.tex:92`). -/
theorem example1_generator_one :
    example1Parallelotope.toGenParallelotope.generators 1 = ![1, 1] := by
  rw [HalfSpaceParallelotope.toGenParallelotope_generators, example1_vertexSucc_one,
    example1_vertexZero]
  ext i
  fin_cases i <;> norm_num

/-- The four extreme vertices `(0, 0)`, `(1, 0)`, `(2, 1)`, and `(1, 1)` all belong to the
half-space parallelotope `example1Parallelotope` (`prelims.tex:64`). -/
theorem example1_vertices_mem :
    ![0, 0] ∈ example1Parallelotope.toSet ∧
      ![1, 0] ∈ example1Parallelotope.toSet ∧
      ![2, 1] ∈ example1Parallelotope.toSet ∧
      ![1, 1] ∈ example1Parallelotope.toSet := by
  simp only [HalfSpaceParallelotope.mem_toSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro i
      fin_cases i <;> norm_num [example1Parallelotope, example1Template, Matrix.mulVec, dotProduct]

/-- Generator-form and half-space representations of `example1Parallelotope` define the exact
same planar set (`prelims.tex:94`). -/
theorem example1_toGenParallelotope_toSet_eq :
    example1Parallelotope.toGenParallelotope.toSet = example1Parallelotope.toSet :=
  example1Parallelotope.toGenParallelotope_toSet_eq example1Template_isUnit

/-! ### Diagonal Directions and Template Combinatorics (Example 2, Section 5) -/

/-- The `i`-th unit axis-aligned direction `eᵢ` in `ℝⁿ` (`evaluation.tex:14`). -/
@[expose] def unitAxisDir (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

/-- Definitional unfolding of `unitAxisDir`. -/
theorem unitAxisDir_def (n : ℕ) (i : Fin n) : unitAxisDir n i = Pi.single i 1 := rfl

/-- Coordinate evaluation of `unitAxisDir`. -/
@[simp]
theorem unitAxisDir_apply (n : ℕ) (i k : Fin n) :
    unitAxisDir n i k = if k = i then 1 else 0 := by
  simp [unitAxisDir, Pi.single_apply]

/-- The diagonal sum direction `eᵢ + eⱼ` in `ℝⁿ` (`evaluation.tex:14`). -/
@[expose] def diagSumDir (n : ℕ) (i j : Fin n) : Fin n → ℝ :=
  Pi.single i 1 + Pi.single j 1

/-- Definitional unfolding of `diagSumDir`. -/
theorem diagSumDir_def (n : ℕ) (i j : Fin n) :
    diagSumDir n i j = Pi.single i 1 + Pi.single j 1 := rfl

/-- Coordinate evaluation of `diagSumDir`. -/
@[simp]
theorem diagSumDir_apply (n : ℕ) (i j k : Fin n) :
    diagSumDir n i j k = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  simp [diagSumDir, Pi.single_apply]

/-- The diagonal difference direction `eᵢ - eⱼ` in `ℝⁿ` (`evaluation.tex:14`). -/
@[expose] def diagDiffDir (n : ℕ) (i j : Fin n) : Fin n → ℝ :=
  Pi.single i 1 - Pi.single j 1

/-- Definitional unfolding of `diagDiffDir`. -/
theorem diagDiffDir_def (n : ℕ) (i j : Fin n) :
    diagDiffDir n i j = Pi.single i 1 - Pi.single j 1 := rfl

/-- Coordinate evaluation of `diagDiffDir`. -/
@[simp]
theorem diagDiffDir_apply (n : ℕ) (i j k : Fin n) :
    diagDiffDir n i j k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  simp [diagDiffDir, Pi.single_apply]

/-- The finite set of `n` unit axis-aligned directions `{ eᵢ | i : Fin n }` in `ℝⁿ`. -/
noncomputable def axisDirectionSet (n : ℕ) : Finset (Fin n → ℝ) :=
  Finset.univ.image (unitAxisDir n)

private def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

/-- The finite set of diagonal template directions `{ eᵢ + eⱼ | i < j } ∪ { eᵢ - eⱼ | i < j }`
formed by adding and subtracting distinct pairs of unit axis-aligned vectors in `ℝⁿ`
(`evaluation.tex:14, 84-86`). -/
noncomputable def diagonalDirectionSet (n : ℕ) : Finset (Fin n → ℝ) :=
  (orderedPairs n).image (fun p ↦ diagSumDir n p.1 p.2) ∪
    (orderedPairs n).image (fun p ↦ diagDiffDir n p.1 p.2)

private lemma sum_unitAxisDir (n : ℕ) (i : Fin n) :
    ∑ k : Fin n, unitAxisDir n i k = 1 := by
  simp [unitAxisDir]

private lemma sum_diagSumDir (n : ℕ) (i j : Fin n) :
    ∑ k : Fin n, diagSumDir n i j k = 2 := by
  simp only [diagSumDir, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ↓reduceIte]
  norm_num

private lemma sum_diagDiffDir (n : ℕ) (i j : Fin n) :
    ∑ k : Fin n, diagDiffDir n i j k = 0 := by
  simp [diagDiffDir, Finset.sum_sub_distrib]

private lemma unitAxisDir_injective (n : ℕ) : Function.Injective (unitAxisDir n) := by
  intro i j hij
  have h := congr_fun hij i
  simp only [unitAxisDir_apply, ↓reduceIte] at h
  by_contra hne
  simp [hne] at h

/-- There are `n` unit axis-aligned template directions in `ℝⁿ`. -/
theorem card_axisDirectionSet (n : ℕ) : (axisDirectionSet n).card = n := by
  rw [axisDirectionSet, Finset.card_image_of_injective _ (unitAxisDir_injective n),
    Finset.card_univ, Fintype.card_fin]

private lemma card_orderedPairs (n : ℕ) : (orderedPairs n).card = Nat.choose n 2 := by
  let swapEmb : (Fin n × Fin n) ↪ (Fin n × Fin n) := ⟨Prod.swap, Prod.swap_injective⟩
  have hunion :
      (Finset.univ : Finset (Fin n)).offDiag = orderedPairs n ∪ (orderedPairs n).map swapEmb := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      orderedPairs, Finset.mem_filter, Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨p.swap, hgt, Prod.swap_swap p⟩
    · rintro (hlt | ⟨q, hlt, rfl⟩)
      · exact ne_of_lt hlt
      · exact ne_of_gt hlt
  have hdisj : Disjoint (orderedPairs n) ((orderedPairs n).map swapEmb) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      swapEmb, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    exact lt_asymm hp1 hq
  have hoff : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hcard2 : n * (n - 1) = 2 * (orderedPairs n).card := by
    rw [← hoff, hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  obtain ⟨k, hk⟩ := heven
  rw [Nat.choose_two_right]
  omega

private lemma diagSumDir_injOn_orderedPairs (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦ diagSumDir n p.1 p.2) (orderedPairs n) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hp_ne : p.1 ≠ p.2 := ne_of_lt hp
  have h1 := congr_fun heq p.1
  have h2 := congr_fun heq p.2
  simp only [diagSumDir_apply, ↓reduceIte, hp_ne, Ne.symm hp_ne] at h1 h2
  have hc1 : p.1 = q.1 ∨ p.1 = q.2 := by
    by_cases hq1 : p.1 = q.1
    · exact Or.inl hq1
    · by_cases hq2 : p.1 = q.2
      · exact Or.inr hq2
      · simp [hq1, hq2] at h1
  have hc2 : p.2 = q.1 ∨ p.2 = q.2 := by
    by_cases hq1 : p.2 = q.1
    · exact Or.inl hq1
    · by_cases hq2 : p.2 = q.2
      · exact Or.inr hq2
      · simp [hq1, hq2] at h2
  ext
  · rcases hc1 with h | h <;> rcases hc2 with h' | h' <;> omega
  · rcases hc1 with h | h <;> rcases hc2 with h' | h' <;> omega

private lemma diagDiffDir_injOn_orderedPairs (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦ diagDiffDir n p.1 p.2) (orderedPairs n) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hp_ne : p.1 ≠ p.2 := ne_of_lt hp
  have h1 := congr_fun heq p.1
  have h2 := congr_fun heq p.2
  simp only [diagDiffDir_apply, ↓reduceIte, hp_ne, Ne.symm hp_ne] at h1 h2
  have hc1 : p.1 = q.1 := by
    split_ifs at h1 <;> first | assumption | linarith
  have hc2 : p.2 = q.2 := by
    split_ifs at h2 <;> first | assumption | linarith
  exact Prod.ext hc1 hc2

private lemma disjoint_diagSum_diagDiff (n : ℕ) :
    Disjoint ((orderedPairs n).image (fun p ↦ diagSumDir n p.1 p.2))
      ((orderedPairs n).image (fun p ↦ diagDiffDir n p.1 p.2)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [Finset.mem_image] at hv1 hv2
  obtain ⟨p, _, rfl⟩ := hv1
  obtain ⟨q, _, hq⟩ := hv2
  have hs1 := sum_diagSumDir n p.1 p.2
  have hs2 := sum_diagDiffDir n q.1 q.2
  rw [hq] at hs2
  linarith

/-- There are `2 * Nat.choose n 2` diagonal template directions in `ℝⁿ` (`evaluation.tex:86`). -/
theorem card_diagonalDirectionSet (n : ℕ) :
    (diagonalDirectionSet n).card = 2 * Nat.choose n 2 := by
  rw [diagonalDirectionSet, Finset.card_union_of_disjoint (disjoint_diagSum_diagDiff n),
    Finset.card_image_of_injOn (diagSumDir_injOn_orderedPairs n),
    Finset.card_image_of_injOn (diagDiffDir_injOn_orderedPairs n),
    card_orderedPairs, two_mul]

/-- The unit axis-aligned directions and diagonal directions in `ℝⁿ` are disjoint. -/
theorem disjoint_axisDirectionSet_diagonalDirectionSet (n : ℕ) :
    Disjoint (axisDirectionSet n) (diagonalDirectionSet n) := by
  rw [Finset.disjoint_left]
  intro v hv_axis hv_diag
  rw [axisDirectionSet, Finset.mem_image] at hv_axis
  obtain ⟨i, _, rfl⟩ := hv_axis
  have hs_axis := sum_unitAxisDir n i
  rw [diagonalDirectionSet, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv_diag
  rcases hv_diag with ⟨p, _, hp⟩ | ⟨q, _, hq⟩
  · have hs := sum_diagSumDir n p.1 p.2
    rw [hp] at hs
    linarith
  · have hs := sum_diagDiffDir n q.1 q.2
    rw [hq] at hs
    linarith

/-- Total number of axis-aligned and diagonal template directions in `ℝⁿ`, written as
`n + 2 * Nat.choose n 2` (`evaluation.tex:86`). -/
theorem card_axis_union_diagonal (n : ℕ) :
    (axisDirectionSet n ∪ diagonalDirectionSet n).card = n + 2 * Nat.choose n 2 := by
  rw [Finset.card_union_of_disjoint (disjoint_axisDirectionSet_diagonalDirectionSet n),
    card_axisDirectionSet, card_diagonalDirectionSet]

/-- Identity `n + 2 * Nat.choose n 2 = n ^ 2`: there are `n²` axis-aligned and diagonal template
directions in `ℝⁿ` (`evaluation.tex:86`). -/
theorem card_axis_union_diagonal_eq_sq (n : ℕ) :
    (axisDirectionSet n ∪ diagonalDirectionSet n).card = n ^ 2 := by
  rw [card_axis_union_diagonal]
  cases n with
  | zero => simp
  | succ m =>
      have heven : Even ((m + 1) * m) := Nat.even_mul_pred_self (m + 1)
      obtain ⟨k, hk⟩ := heven
      rw [Nat.choose_two_right, Nat.add_sub_cancel, hk]
      have hdiv : (k + k) / 2 = k := by omega
      rw [hdiv]
      calc
        m + 1 + 2 * k = m + 1 + (k + k) := by ring
        _ = m + 1 + (m + 1) * m := by rw [← hk]
        _ = (m + 1) ^ 2 := by ring

/-- Number of `n`-element template selections chosen from the `n²` axis-aligned and diagonal
directions in `ℝⁿ` (`evaluation.tex:86`). -/
theorem card_diagonal_parallelotope_templates (n : ℕ) :
    Nat.choose ((axisDirectionSet n ∪ diagonalDirectionSet n).card) n = Nat.choose (n ^ 2) n := by
  rw [card_axis_union_diagonal_eq_sq]

/-- Verification of Example 2 (`evaluation.tex:20-31`): in `ℝ²` there are `Nat.choose 4 2 = 6`
diagonal parallelotope templates in total and `6 - 1 = 5` non-axis-aligned templates. -/
theorem example2_two_dim_counts :
    Nat.choose ((axisDirectionSet 2 ∪ diagonalDirectionSet 2).card) 2 = 6 ∧
      Nat.choose ((axisDirectionSet 2 ∪ diagonalDirectionSet 2).card) 2 - 1 = 5 := by
  rw [card_axis_union_diagonal_eq_sq]
  decide

/-! ### Table 1 Benchmark Initial Boxes and the 7D COVID Supermodel (`evaluation.tex:35-76`) -/

/-- Axis-aligned box `{ x ∈ ℝⁿ | ∀ i, lo i ≤ x i ∧ x i ≤ hi i }` represented as a
`HalfSpaceParallelotope n` with identity template matrix `1` (`evaluation.tex:15, 35-57`). -/
@[expose] def axisBoxParallelotope {n : ℕ} (lo hi : Fin n → ℝ) (hle : ∀ i, lo i ≤ hi i) :
    HalfSpaceParallelotope n where
  template := 1
  lower := lo
  upper := hi
  lower_le_upper := hle

/-- Template accessor for `axisBoxParallelotope`. -/
@[simp]
theorem axisBoxParallelotope_template {n : ℕ} (lo hi : Fin n → ℝ) (hle : ∀ i, lo i ≤ hi i) :
    (axisBoxParallelotope lo hi hle).template = 1 := rfl

/-- Lower-bound accessor for `axisBoxParallelotope`. -/
@[simp]
theorem axisBoxParallelotope_lower {n : ℕ} (lo hi : Fin n → ℝ) (hle : ∀ i, lo i ≤ hi i) :
    (axisBoxParallelotope lo hi hle).lower = lo := rfl

/-- Upper-bound accessor for `axisBoxParallelotope`. -/
@[simp]
theorem axisBoxParallelotope_upper {n : ℕ} (lo hi : Fin n → ℝ) (hle : ∀ i, lo i ≤ hi i) :
    (axisBoxParallelotope lo hi hle).upper = hi := rfl

/-- Every axis-aligned box parallelotope has invertible identity template matrix `1`. -/
theorem isUnit_axisBoxParallelotope {n : ℕ} (lo hi : Fin n → ℝ) (hle : ∀ i, lo i ≤ hi i) :
    IsUnit (axisBoxParallelotope lo hi hle).template :=
  isUnit_one

/-- Membership in `axisBoxParallelotope` is coordinatewise interval membership
`lo i ≤ x i ≤ hi i`. -/
theorem mem_axisBoxParallelotope_toSet_iff {n : ℕ} (lo hi : Fin n → ℝ) (hle : ∀ i, lo i ≤ hi i)
    (x : Fin n → ℝ) :
    x ∈ (axisBoxParallelotope lo hi hle).toSet ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp [HalfSpaceParallelotope.mem_toSet_iff]

/-- Initial box `x ∈ [0, 0.1], y ∈ [1.99, 2]` for the 2D Van der Pol oscillator
(Table 1, `evaluation.tex:42`). -/
@[expose] noncomputable def vanderpolInitBox : HalfSpaceParallelotope 2 :=
  axisBoxParallelotope ![0, 199 / 100] ![1 / 10, 2] (by intro i; fin_cases i <;> norm_num)

/-- Initial box `x ∈ [0.8, 1.2], y ∈ [0.8, 1.2]` for the 2D Jet Engine benchmark
(Table 1, `evaluation.tex:44`, resolving the printed comma typo `y ∈ [0,8, 1.2]`). -/
@[expose] noncomputable def jetEngineInitBox : HalfSpaceParallelotope 2 :=
  axisBoxParallelotope ![4 / 5, 4 / 5] ![6 / 5, 6 / 5] (by intro i; fin_cases i <;> norm_num)

/-- Initial box `x ∈ [0.9, 1.1], y ∈ [2.4, 2.6]` for the 2D FitzHugh–Nagumo neuron benchmark
(Table 1, `evaluation.tex:46`). -/
@[expose] noncomputable def fitzHughNagumoInitBox : HalfSpaceParallelotope 2 :=
  axisBoxParallelotope ![9 / 10, 12 / 5] ![11 / 10, 13 / 5] (by intro i; fin_cases i <;> norm_num)

/-- Initial box `s ∈ [0.79, 0.8], i ∈ [0.19, 0.2], r = 0` for the 3D SIR epidemic benchmark
(Table 1, `evaluation.tex:48`). -/
@[expose] noncomputable def sirInitBox : HalfSpaceParallelotope 3 :=
  axisBoxParallelotope ![79 / 100, 19 / 100, 0] ![4 / 5, 1 / 5, 0]
    (by intro i; fin_cases i <;> norm_num)

/-- Initial box `[1.25, 2.25]⁴` for the 4D Coupled Van der Pol benchmark
(Table 1, `evaluation.tex:50`). -/
@[expose] noncomputable def coupledVanderpolInitBox : HalfSpaceParallelotope 4 :=
  axisBoxParallelotope ![5 / 4, 5 / 4, 5 / 4, 5 / 4] ![9 / 4, 9 / 4, 9 / 4, 9 / 4]
    (by intro i; fin_cases i <;> norm_num)

/-- Initial box `S_A ∈ [0.69, 0.7], S_I ∈ [0.09, 0.1], A ∈ [0.14, 0.15], I ∈ [0.04, 0.05],
R_A = 0, R_I = 0, D = 0` for the 7D COVID supermodel benchmark (`evaluation.tex:75`). -/
@[expose] noncomputable def covidInitBox : HalfSpaceParallelotope 7 :=
  axisBoxParallelotope
    ![69 / 100, 9 / 100, 7 / 50, 1 / 25, 0, 0, 0]
    ![7 / 10, 1 / 10, 3 / 20, 1 / 20, 0, 0, 0]
    (by intro i; fin_cases i <;> norm_num)

/-- All six Table 1 benchmark initial boxes have invertible template matrices. -/
theorem table1_initBoxes_isUnit :
    IsUnit vanderpolInitBox.template ∧
      IsUnit jetEngineInitBox.template ∧
      IsUnit fitzHughNagumoInitBox.template ∧
      IsUnit sirInitBox.template ∧
      IsUnit coupledVanderpolInitBox.template ∧
      IsUnit covidInitBox.template :=
  ⟨isUnit_one, isUnit_one, isUnit_one, isUnit_one, isUnit_one, isUnit_one⟩

/-- The initial box `covidInitBox` is nonempty (witnessed by its lower-bound corner). -/
theorem covidInitBox_nonempty : covidInitBox.toSet.Nonempty :=
  covidInitBox.nonempty_toSet_of_isUnit isUnit_one

/-- Discrete-time transition map `x ↦ x'` of the seven-dimensional COVID supermodel
`(S_A, S_I, A, I, R_A, R_I, D)` with infection rate `β`, removal rate `γ`, mortality rate `η`,
and step size `Δ` (Section 5, Eq. (9), `evaluation.tex:65-73`, transcribing the printed `A'`
equation verbatim). -/
@[expose] def covidSupermodelStep (β γ η Δ : ℝ) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![x 0 - (β * x 0 * (x 2 + x 3)) * Δ,
    x 1 - (β * x 1 * (x 2 + x 3)) * Δ,
    x 2 + (β * x 1 * (x 2 + x 3) - γ * x 3) * Δ,
    x 3 + (β * x 1 * (x 2 + x 3) - γ * x 3) * Δ,
    x 4 + (γ * x 2) * Δ,
    x 5 + (γ * x 3) * Δ,
    x 6 + (η * x 3) * Δ]

/-- Definitional unfolding of `covidSupermodelStep`. -/
theorem covidSupermodelStep_def (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x =
      ![x 0 - (β * x 0 * (x 2 + x 3)) * Δ,
        x 1 - (β * x 1 * (x 2 + x 3)) * Δ,
        x 2 + (β * x 1 * (x 2 + x 3) - γ * x 3) * Δ,
        x 3 + (β * x 1 * (x 2 + x 3) - γ * x 3) * Δ,
        x 4 + (γ * x 2) * Δ,
        x 5 + (γ * x 3) * Δ,
        x 6 + (η * x 3) * Δ] :=
  rfl

/-- Coordinate `0` (`S_A'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_zero (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 0 = x 0 - (β * x 0 * (x 2 + x 3)) * Δ := rfl

/-- Coordinate `1` (`S_I'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_one (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 1 = x 1 - (β * x 1 * (x 2 + x 3)) * Δ := rfl

/-- Coordinate `2` (`A'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_two (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 2 = x 2 + (β * x 1 * (x 2 + x 3) - γ * x 3) * Δ := rfl

/-- Coordinate `3` (`I'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_three (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 3 = x 3 + (β * x 1 * (x 2 + x 3) - γ * x 3) * Δ := rfl

/-- Coordinate `4` (`R_A'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_four (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 4 = x 4 + (γ * x 2) * Δ := rfl

/-- Coordinate `5` (`R_I'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_five (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 5 = x 5 + (γ * x 3) * Δ := rfl

/-- Coordinate `6` (`D'`) of `covidSupermodelStep`. -/
@[simp]
theorem covidSupermodelStep_six (β γ η Δ : ℝ) (x : Fin 7 → ℝ) :
    covidSupermodelStep β γ η Δ x 6 = x 6 + (η * x 3) * Δ := rfl

/-- The polynomial transition map `covidSupermodelStep β γ η Δ` is continuous on `ℝ⁷` for all
parameter values `β, γ, η, Δ : ℝ`. -/
theorem continuous_covidSupermodelStep (β γ η Δ : ℝ) :
    Continuous (covidSupermodelStep β γ η Δ) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp [covidSupermodelStep] <;> fun_prop

/-- Parametric soundness of multi-step static parallelotope bundle reachability for the 7D COVID
supermodel for arbitrary parameters `β, γ, η, Δ : ℝ` starting from `covidInitBox.toSet`
(`evaluation.tex:52, 65-76`). -/
theorem covidSupermodel_staticReachability_sound_param {m : ℕ} (β γ η Δ : ℝ)
    (solver : BoxUpperBoundSolver 7) (Λ : Matrix (Fin m) (Fin 7) ℝ)
    {indexSets : List (Fin 7 → Fin m)} (hI_ne : indexSets ≠ [])
    (hΛ : ∀ I ∈ indexSets, IsUnit (Λ.submatrix I id)) (k : ℕ) :
    reachableSet (covidSupermodelStep β γ η Δ) covidInitBox.toSet k ⊆
      (staticReachability (covidSupermodelStep β γ η Δ)
        solver covidInitBox Λ indexSets k).toSet :=
  staticReachability_sound (continuous_covidSupermodelStep β γ η Δ)
    solver Set.Subset.rfl isUnit_one Λ hI_ne hΛ k

/-- Parametric soundness of automatic dynamic reachability (`Algorithm 2`) for the 7D COVID
supermodel for arbitrary parameters `β, γ, η, Δ : ℝ` starting from `covidInitBox.toSet`
(`evaluation.tex:52, 65-76`). -/
theorem covidSupermodel_dynamicReachability_sound_param (β γ η Δ : ℝ)
    (solver : BoxUpperBoundSolver 7) (oracle : BundleSupportOracle 7) (L k : ℕ) :
    reachableSet (covidSupermodelStep β γ η Δ) covidInitBox.toSet k ⊆
      (dynamicReachability (covidSupermodelStep β γ η Δ)
        solver oracle covidInitBox L k).toSet :=
  dynamicReachability_sound (continuous_covidSupermodelStep β γ η Δ)
    solver oracle Set.Subset.rfl isUnit_one L k

/-- Soundness of multi-step static parallelotope bundle reachability for the 7D COVID supermodel
with the prose parameters `β = 0.25`, `γ = 0.02`, `η = 0.02`, and `Δ = 0.1` starting from
`covidInitBox.toSet` (`evaluation.tex:65-76`). -/
theorem covidSupermodel_staticReachability_sound {m : ℕ}
    (solver : BoxUpperBoundSolver 7) (Λ : Matrix (Fin m) (Fin 7) ℝ)
    {indexSets : List (Fin 7 → Fin m)} (hI_ne : indexSets ≠ [])
    (hΛ : ∀ I ∈ indexSets, IsUnit (Λ.submatrix I id)) (k : ℕ) :
    reachableSet (covidSupermodelStep (1 / 4) (1 / 50) (1 / 50) (1 / 10))
        covidInitBox.toSet k ⊆
      (staticReachability (covidSupermodelStep (1 / 4) (1 / 50) (1 / 50) (1 / 10))
        solver covidInitBox Λ indexSets k).toSet :=
  covidSupermodel_staticReachability_sound_param (1 / 4) (1 / 50) (1 / 50) (1 / 10)
    solver Λ hI_ne hΛ k

/-- Concrete axis-aligned instantiation of `staticReachability_sound` on the 7D COVID supermodel
(prose parameters `β = 0.25`, `γ = 0.02`, `η = 0.02`, `Δ = 0.1`) using the exact supremum box
solver `exactBoxSolver 7` and the 7-dimensional identity template. -/
theorem covidSupermodel_axis_staticReachability_sound (k : ℕ) :
    reachableSet (covidSupermodelStep (1 / 4) (1 / 50) (1 / 50) (1 / 10))
        covidInitBox.toSet k ⊆
      (staticReachability (covidSupermodelStep (1 / 4) (1 / 50) (1 / 50) (1 / 10))
        (exactBoxSolver 7) covidInitBox (1 : Matrix (Fin 7) (Fin 7) ℝ) [id] k).toSet := by
  refine covidSupermodel_staticReachability_sound (exactBoxSolver 7) 1 (List.cons_ne_nil _ _)
    (fun I hI ↦ ?_) k
  simp only [List.mem_singleton] at hI
  subst hI
  simp

/-- Concrete instantiation of `dynamicReachability_sound` (Algorithm 2) on the 7D COVID supermodel
(prose parameters `β = 0.25`, `γ = 0.02`, `η = 0.02`, `Δ = 0.1`) starting from `covidInitBox.toSet`
with exact box upper bounds `exactBoxSolver 7`, canonical compact-bundle support oracle
`compactBundleSupportOracle 7`, and arbitrary template lifespan `L : ℕ`. -/
theorem covidSupermodel_dynamicReachability_sound (L k : ℕ) :
    reachableSet (covidSupermodelStep (1 / 4) (1 / 50) (1 / 50) (1 / 10))
        covidInitBox.toSet k ⊆
      (dynamicReachability (covidSupermodelStep (1 / 4) (1 / 50) (1 / 50) (1 / 10))
        (exactBoxSolver 7) (compactBundleSupportOracle 7) covidInitBox L k).toSet :=
  covidSupermodel_dynamicReachability_sound_param (1 / 4) (1 / 50) (1 / 50) (1 / 10)
    (exactBoxSolver 7) (compactBundleSupportOracle 7) L k

/-- Table 1 parameter instantiation (`evaluation.tex:52`, `β = 0.05`, `γ = 0.0`, `η = 0.02`,
`Δ = 0.08`) of static reachability soundness for the 7D COVID supermodel. -/
theorem covidSupermodel_table1_staticReachability_sound {m : ℕ}
    (solver : BoxUpperBoundSolver 7) (Λ : Matrix (Fin m) (Fin 7) ℝ)
    {indexSets : List (Fin 7 → Fin m)} (hI_ne : indexSets ≠ [])
    (hΛ : ∀ I ∈ indexSets, IsUnit (Λ.submatrix I id)) (k : ℕ) :
    reachableSet (covidSupermodelStep (1 / 20) 0 (1 / 50) (2 / 25))
        covidInitBox.toSet k ⊆
      (staticReachability (covidSupermodelStep (1 / 20) 0 (1 / 50) (2 / 25))
        solver covidInitBox Λ indexSets k).toSet :=
  covidSupermodel_staticReachability_sound_param (1 / 20) 0 (1 / 50) (2 / 25)
    solver Λ hI_ne hΛ k

/-- Table 1 parameter instantiation (`evaluation.tex:52`, `β = 0.05`, `γ = 0.0`, `η = 0.02`,
`Δ = 0.08`) of dynamic reachability soundness (`Algorithm 2`) for the 7D COVID supermodel. -/
theorem covidSupermodel_table1_dynamicReachability_sound (L k : ℕ) :
    reachableSet (covidSupermodelStep (1 / 20) 0 (1 / 50) (2 / 25))
        covidInitBox.toSet k ⊆
      (dynamicReachability (covidSupermodelStep (1 / 20) 0 (1 / 50) (2 / 25))
        (exactBoxSolver 7) (compactBundleSupportOracle 7) covidInitBox L k).toSet :=
  covidSupermodel_dynamicReachability_sound_param (1 / 20) 0 (1 / 50) (2 / 25)
    (exactBoxSolver 7) (compactBundleSupportOracle 7) L k

/-- At step 1 of Algorithm 2 on `covidInitBox`, because `R_A = R_I = D = 0` initially, the linear
transition fit `matA = approxLinearTrans matX matX'` is guaranteed singular for *any* support oracle
`oracle` and *any* dynamics `f`, confirming that the `IsUnit` guard in `updateLinearTemplate` is
necessary even on the paper's own COVID-19 benchmark (`evaluation.tex:75`,
`algorithm_new.tex:35-36`). -/
theorem covidInitBox_step1_approxLinearTrans_not_isUnit (oracle : BundleSupportOracle 7)
    (f : (Fin 7 → ℝ) → (Fin 7 → ℝ)) :
    let pSupp := getSupportPoints oracle ⟨[covidInitBox]⟩
    let matX := pointsToMatrix fun j : Fin pSupp.length ↦ pSupp[j]
    let matX' := pointsToMatrix fun j : Fin pSupp.length ↦ f pSupp[j]
    ¬ IsUnit (approxLinearTrans matX matX') := by
  intro pSupp matX matX' hunit
  let e4 : Fin 7 → ℝ := Pi.single (4 : Fin 7) 1
  have hrow4 : ∀ j : Fin pSupp.length, matX 4 j = 0 := by
    intro j
    have hmem_box : pSupp[j] ∈ covidInitBox.toSet := by
      have hmem_bun : pSupp[j] ∈ (⟨[covidInitBox]⟩ : ParallelotopeBundle 7).toSet :=
        getSupportPoints_mem_toSet oracle (by simpa using covidInitBox_nonempty)
          (List.getElem_mem _)
      simpa using hmem_bun
    have h4 := (mem_axisBoxParallelotope_toSet_iff _ _ _ _).mp hmem_box 4
    change 0 ≤ pSupp[j] 4 ∧ pSupp[j] 4 ≤ 0 at h4
    exact le_antisymm h4.2 h4.1
  have hvecMul : e4 ᵥ* matX = 0 := by
    ext j
    simp only [e4, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    exact hrow4 j
  have hproj_vecMul : e4 ᵥ* (matX * matX.pinv) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvecMul, Matrix.zero_vecMul]
  have hproj_mulVec : (matX * matX.pinv) *ᵥ e4 = 0 := by
    have hherm : (matX * matX.pinv).IsHermitian := Matrix.isHermitian_mul_pinv matX
    have htr : (matX * matX.pinv)ᵀ = matX * matX.pinv := by
      simpa [Matrix.IsHermitian] using hherm
    calc
      (matX * matX.pinv) *ᵥ e4 = (matX * matX.pinv)ᵀ *ᵥ e4 := by rw [htr]
      _ = e4 ᵥ* (matX * matX.pinv) := Matrix.mulVec_transpose (matX * matX.pinv) e4
      _ = 0 := hproj_vecMul
  have hpinv_e4 : matX.pinv *ᵥ e4 = 0 := by
    calc
      matX.pinv *ᵥ e4 = (matX.pinv * matX * matX.pinv) *ᵥ e4 := by
        rw [Matrix.pinv_mul_self_mul_pinv]
      _ = matX.pinv *ᵥ ((matX * matX.pinv) *ᵥ e4) := by
        rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = matX.pinv *ᵥ 0 := by rw [hproj_mulVec]
      _ = 0 := Matrix.mulVec_zero _
  have hA_e4 : approxLinearTrans matX matX' *ᵥ e4 = 0 := by
    rw [approxLinearTrans_def, ← Matrix.mulVec_mulVec, hpinv_e4, Matrix.mulVec_zero]
  obtain ⟨u, hu⟩ := hunit
  have he4_zero : e4 = 0 := by
    have hmul : (u⁻¹ : Matrix (Fin 7) (Fin 7) ℝ) *ᵥ (approxLinearTrans matX matX' *ᵥ e4) = 0 := by
      rw [hA_e4, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← hu] at hmul
    simpa using hmul
  have := congr_fun he4_zero 4
  simp [e4] at this

end

end Papers.arxiv_2105_11796
