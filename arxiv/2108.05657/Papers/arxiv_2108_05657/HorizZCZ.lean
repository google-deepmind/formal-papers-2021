module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Avik Ranjan
   Adhikary, Yanghe Feng, Pingzhi Fan, "New Constructions of Golay Complementary Pair/Array with
   Large Zero Correlation Zone", arXiv:2108.05657 (v2), https://arxiv.org/abs/2108.05657.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05657.HorizGCAP

/-!
# Rectangular Zero Correlation Zone for `s₁ × 4s₂` GCAPs (Theorem 2)

This module proves Theorem 2 (``) of Gu, Zhou, Adhikary, Feng, and Fan
(`arXiv:2108.05657v2`), establishing that the horizontal `s₁ × (4 * s₂)` construction
`P = [x₁ A, x₂ B, x₃ A, x₄ B]`, `Q = [x₁ C, x₂ D, x₃ C, x₄ D]` from a Golay complementary array
pair `(A, B)` of size `s₁ × s₂` (`s₁, s₂ ≥ 1`) and any Golay array mate `(C, D)` of `(A, B)`
with `x₁, x₂, x₃, x₄ ∈ {+1, -1}` and `x₁ * x₂ + x₃ * x₄ = 0` has two-dimensional periodic zero
correlation zone `s₁ × (s₂ + 1)`.

## Main declarations

* `Papers.arxiv_2108_05657.periodicCrossCorr2D_eq_sum_aperiodic`:
  decomposition of two-dimensional periodic cross-correlation on `|τ₁| < U`, `|τ₂| < V` into four
  aperiodic cross-correlations.
* `Papers.arxiv_2108_05657.periodicAutoCorr2D_arrayHorizZCZLeft_of_zcz`,
  `Papers.arxiv_2108_05657.periodicCrossCorr2D_arrayHorizZCZ_of_zcz`:
  exact periodic autocorrelation and cross-correlation formulas in the zone `|τ₁| < s₁` and
  `|τ₂| < s₂ + 1` (Eqs. 544–546 in ``).
* `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ`,
  `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ_reverseConj`:
  Theorem 2 (``), proving `(P, Q)` is a GCAP of size `s₁ × (4 * s₂)` with
  rectangular periodic ZCZ `s₁ × (s₂ + 1)`.

## Source correspondence

* `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`):
  - Section 4, ``: `isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_05657

open scoped BigOperators
open PaperLib
open PaperLib.InformationTheory.GolayComplementary

/-! ### Periodic-to-Aperiodic Splitting on Bounded Shift Windows -/

section PeriodicAperiodicSplit

/-- Characterization of cyclic index shift `i' = i.cyclicShift τ` for `-(U : ℤ) < τ < U` as a
disjoint disjunction of two integer shifts `τ` and `τ ∓ U`. -/
theorem cyclicShift_eq_iff_or {U : ℕ} [NeZero U] (i i' : Fin U) {τ : ℤ}
    (hlo : -(U : ℤ) < τ) (hhi : τ < (U : ℤ)) :
    i' = i.cyclicShift τ ↔
      (i' : ℤ) = (i : ℤ) + τ ∨
        (i' : ℤ) = (i : ℤ) + (if 0 ≤ τ then τ - (U : ℤ) else τ + (U : ℤ)) := by
  have hU : 0 < U := NeZero.pos U
  have hcast : i' = i.cyclicShift τ ↔ ((i' : ℕ) : ZMod U) = (i : ZMod U) + (τ : ZMod U) := by
    rw [← Fin.natCast_cyclicShift]
    refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt i'.2, ← ZMod.val_natCast_of_lt (i.cyclicShift τ).2, h]
  rw [hcast]
  have hzmod : ((i' : ℕ) : ZMod U) = (i : ZMod U) + (τ : ZMod U) ↔
      (U : ℤ) ∣ ((i' : ℤ) - ((i : ℤ) + τ)) := by
    rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  rw [hzmod]
  have hi : 0 ≤ (i : ℤ) ∧ (i : ℤ) < U := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.2⟩
  have hi' : 0 ≤ (i' : ℤ) ∧ (i' : ℤ) < U := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i'.2⟩
  have hU1 : (1 : ℤ) ≤ U := by omega
  by_cases hnonneg : 0 ≤ τ
  · simp only [hnonneg, ↓reduceIte]
    refine ⟨fun hdvd ↦ ?_, fun hor ↦ ?_⟩
    · rcases hdvd with ⟨k, hk⟩
      have hk_lt : k < 1 := by nlinarith
      have hk_gt : -2 < k := by nlinarith
      have hk_cases : k = 0 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl
      · left; omega
      · right; omega
    · rcases hor with h1 | h2
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
  · simp only [hnonneg, ↓reduceIte]
    refine ⟨fun hdvd ↦ ?_, fun hor ↦ ?_⟩
    · rcases hdvd with ⟨k, hk⟩
      have hk_lt : k < 2 := by nlinarith
      have hk_gt : -1 < k := by nlinarith
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · left; omega
      · right; omega
    · rcases hor with h1 | h2
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩

/-- Two-dimensional periodic cross-correlation on `-(U : ℤ) < τ₁ < U` and `-(V : ℤ) < τ₂ < V`
decomposes into the sum of four two-dimensional aperiodic cross-correlations. -/
theorem periodicCrossCorr2D_eq_sum_aperiodic {U V : ℕ} [NeZero U] [NeZero V]
    (M N : Matrix (Fin U) (Fin V) ℂ) {τ₁ τ₂ : ℤ}
    (h₁lo : -(U : ℤ) < τ₁) (h₁hi : τ₁ < (U : ℤ))
    (h₂lo : -(V : ℤ) < τ₂) (h₂hi : τ₂ < (V : ℤ)) :
    let σ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (U : ℤ) else τ₁ + (U : ℤ)
    let σ₂ : ℤ := if 0 ≤ τ₂ then τ₂ - (V : ℤ) else τ₂ + (V : ℤ)
    Matrix.periodicCrossCorr2D M N τ₁ τ₂ =
      Matrix.aperiodicCrossCorr2D M N τ₁ τ₂ +
      Matrix.aperiodicCrossCorr2D M N σ₁ τ₂ +
      Matrix.aperiodicCrossCorr2D M N τ₁ σ₂ +
      Matrix.aperiodicCrossCorr2D M N σ₁ σ₂ := by
  intro σ₁ σ₂
  have hU : (0 : ℤ) < U := Nat.cast_pos.mpr (NeZero.pos U)
  have hV : (0 : ℤ) < V := Nat.cast_pos.mpr (NeZero.pos V)
  rw [Matrix.periodicCrossCorr2D_apply, Matrix.aperiodicCrossCorr2D_apply,
    Matrix.aperiodicCrossCorr2D_apply, Matrix.aperiodicCrossCorr2D_apply,
    Matrix.aperiodicCrossCorr2D_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle :
      M i j * star (N (i.cyclicShift τ₁) (j.cyclicShift τ₂)) =
        ∑ i' : Fin U, ∑ j' : Fin V,
          if i' = i.cyclicShift τ₁ ∧ j' = j.cyclicShift τ₂ then
            M i j * star (N i' j')
          else 0 := by
    rw [Finset.sum_eq_single (i.cyclicShift τ₁)]
    · rw [Finset.sum_eq_single (j.cyclicShift τ₂)]
      · simp
      · intro j' _ hne
        simp [hne]
      · intro hj
        exact absurd (Finset.mem_univ _) hj
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  rw [hsingle, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  have hshift₁ := cyclicShift_eq_iff_or i i' h₁lo h₁hi
  have hshift₂ := cyclicShift_eq_iff_or j j' h₂lo h₂hi
  have hdisj₁ : ¬ ((i' : ℤ) = (i : ℤ) + τ₁ ∧ (i' : ℤ) = (i : ℤ) + σ₁) := by
    dsimp [σ₁]
    split_ifs <;> omega
  have hdisj₂ : ¬ ((j' : ℤ) = (j : ℤ) + τ₂ ∧ (j' : ℤ) = (j : ℤ) + σ₂) := by
    dsimp [σ₂]
    split_ifs <;> omega
  have hite_pos : ∀ {P : Prop} [Decidable P], P → ∀ (x : ℂ), (if P then x else 0) = x :=
    fun h _ ↦ ite_eq_left_of_eq_true _ _ (eq_true h)
  have hite_neg : ∀ {P : Prop} [Decidable P], ¬P → ∀ (x : ℂ), (if P then x else 0) = 0 :=
    fun h _ ↦ ite_eq_right_of_eq_false _ _ (eq_false h)
  by_cases hp₁ : (i' : ℤ) = (i : ℤ) + τ₁
  · have hp₂ : ¬ ((i' : ℤ) = (i : ℤ) + σ₁) := fun h ↦ hdisj₁ ⟨hp₁, h⟩
    have hs₁ : i' = i.cyclicShift τ₁ := hshift₁.mpr (Or.inl hp₁)
    by_cases hq₁ : (j' : ℤ) = (j : ℤ) + τ₂
    · have hq₂ : ¬ ((j' : ℤ) = (j : ℤ) + σ₂) := fun h ↦ hdisj₂ ⟨hq₁, h⟩
      have hs₂ : j' = j.cyclicShift τ₂ := hshift₂.mpr (Or.inl hq₁)
      rw [hite_pos ⟨hs₁, hs₂⟩, hite_pos ⟨hp₁, hq₁⟩, hite_neg (fun h ↦ hp₂ h.1),
        hite_neg (fun h ↦ hq₂ h.2), hite_neg (fun h ↦ hp₂ h.1)]
      ring
    · by_cases hq₂ : (j' : ℤ) = (j : ℤ) + σ₂
      · have hs₂ : j' = j.cyclicShift τ₂ := hshift₂.mpr (Or.inr hq₂)
        rw [hite_pos ⟨hs₁, hs₂⟩, hite_neg (fun h ↦ hq₁ h.2), hite_neg (fun h ↦ hp₂ h.1),
          hite_pos ⟨hp₁, hq₂⟩, hite_neg (fun h ↦ hp₂ h.1)]
        ring
      · have hs₂ : ¬ (j' = j.cyclicShift τ₂) := fun h ↦ (hshift₂.mp h).elim hq₁ hq₂
        rw [hite_neg (fun h ↦ hs₂ h.2), hite_neg (fun h ↦ hq₁ h.2), hite_neg (fun h ↦ hp₂ h.1),
          hite_neg (fun h ↦ hq₂ h.2), hite_neg (fun h ↦ hp₂ h.1)]
        ring
  · by_cases hp₂ : (i' : ℤ) = (i : ℤ) + σ₁
    · have hs₁ : i' = i.cyclicShift τ₁ := hshift₁.mpr (Or.inr hp₂)
      by_cases hq₁ : (j' : ℤ) = (j : ℤ) + τ₂
      · have hq₂ : ¬ ((j' : ℤ) = (j : ℤ) + σ₂) := fun h ↦ hdisj₂ ⟨hq₁, h⟩
        have hs₂ : j' = j.cyclicShift τ₂ := hshift₂.mpr (Or.inl hq₁)
        rw [hite_pos ⟨hs₁, hs₂⟩, hite_neg (fun h ↦ hp₁ h.1), hite_pos ⟨hp₂, hq₁⟩,
          hite_neg (fun h ↦ hp₁ h.1), hite_neg (fun h ↦ hq₂ h.2)]
        ring
      · by_cases hq₂ : (j' : ℤ) = (j : ℤ) + σ₂
        · have hs₂ : j' = j.cyclicShift τ₂ := hshift₂.mpr (Or.inr hq₂)
          rw [hite_pos ⟨hs₁, hs₂⟩, hite_neg (fun h ↦ hp₁ h.1), hite_neg (fun h ↦ hq₁ h.2),
            hite_neg (fun h ↦ hp₁ h.1), hite_pos ⟨hp₂, hq₂⟩]
          ring
        · have hs₂ : ¬ (j' = j.cyclicShift τ₂) := fun h ↦ (hshift₂.mp h).elim hq₁ hq₂
          rw [hite_neg (fun h ↦ hs₂ h.2), hite_neg (fun h ↦ hp₁ h.1), hite_neg (fun h ↦ hq₁ h.2),
            hite_neg (fun h ↦ hp₁ h.1), hite_neg (fun h ↦ hq₂ h.2)]
          ring
    · have hs₁ : ¬ (i' = i.cyclicShift τ₁) := fun h ↦ (hshift₁.mp h).elim hp₁ hp₂
      rw [hite_neg (fun h ↦ hs₁ h.1), hite_neg (fun h ↦ hp₁ h.1), hite_neg (fun h ↦ hp₂ h.1),
        hite_neg (fun h ↦ hp₁ h.1), hite_neg (fun h ↦ hp₂ h.1)]
      ring

end PeriodicAperiodicSplit

/-! ### Periodic Correlations of `s₁ × 4s₂` Arrays in the ZCZ -/

section HorizPeriodicZCZ

/-- General periodic cross-correlation formula for horizontal `s₁ × (4 * s₂)` arrays in the
rectangular zone `|τ₁| < s₁` and `|τ₂| < s₂ + 1`. -/
theorem periodicCrossCorr2D_arrayHorizZCZLeft_of_zcz {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    (A₁ B₁ A₂ B₂ : Matrix (Fin s₁) (Fin s₂) ℂ)
    (x₁ x₂ x₃ x₄ : ℂ) {y₁ y₂ y₃ y₄ : ℂ}
    (hy₁ : IsBinarySign y₁) (hy₂ : IsBinarySign y₂)
    (hy₃ : IsBinarySign y₃) (hy₄ : IsBinarySign y₄)
    {τ₁ τ₂ : ℤ} (hτ₁ : |τ₁| < (s₁ : ℤ)) (hτ₂ : |τ₂| < (s₂ : ℤ) + 1) :
    let σ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (s₁ : ℤ) else τ₁ + (s₁ : ℤ)
    let δ₂ : ℤ := if 0 ≤ τ₂ then τ₂ - (s₂ : ℤ) else τ₂ + (s₂ : ℤ)
    Matrix.periodicCrossCorr2D
      (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄)
      (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄) τ₁ τ₂ =
      (x₁ * y₁ + x₃ * y₃) *
        (Matrix.aperiodicCrossCorr2D A₁ A₂ τ₁ τ₂ + Matrix.aperiodicCrossCorr2D A₁ A₂ σ₁ τ₂) +
      (x₂ * y₂ + x₄ * y₄) *
        (Matrix.aperiodicCrossCorr2D B₁ B₂ τ₁ τ₂ + Matrix.aperiodicCrossCorr2D B₁ B₂ σ₁ τ₂) +
      (if 0 ≤ τ₂ then x₁ * y₂ + x₃ * y₄ else x₁ * y₄ + x₃ * y₂) *
        (Matrix.aperiodicCrossCorr2D A₁ B₂ τ₁ δ₂ + Matrix.aperiodicCrossCorr2D A₁ B₂ σ₁ δ₂) +
      (if 0 ≤ τ₂ then x₂ * y₃ + x₄ * y₁ else x₂ * y₁ + x₄ * y₃) *
        (Matrix.aperiodicCrossCorr2D B₁ A₂ τ₁ δ₂ + Matrix.aperiodicCrossCorr2D B₁ A₂ σ₁ δ₂) := by
  intro σ₁ δ₂
  have hs₂ : 0 < s₂ := NeZero.pos s₂
  have h₁bounds : -(s₁ : ℤ) < τ₁ ∧ τ₁ < (s₁ : ℤ) := abs_lt.mp hτ₁
  have h₂abs : -(s₂ : ℤ) ≤ τ₂ ∧ τ₂ ≤ (s₂ : ℤ) := by
    have := abs_lt.mp hτ₂
    omega
  have h₂bounds : -((4 * s₂ : ℕ) : ℤ) < τ₂ ∧ τ₂ < ((4 * s₂ : ℕ) : ℤ) := by
    push_cast
    omega
  have hsplit := periodicCrossCorr2D_eq_sum_aperiodic
    (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄) (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄)
    h₁bounds.1 h₁bounds.2 h₂bounds.1 h₂bounds.2
  rw [hsplit]
  by_cases hτ₂_nonneg : 0 ≤ τ₂
  · have hδ₂ : δ₂ = τ₂ - (s₂ : ℤ) := by dsimp [δ₂]; simp [hτ₂_nonneg]
    have h4s₂ : ((4 * s₂ : ℕ) : ℤ) = 4 * (s₂ : ℤ) := by push_cast; ring
    simp only [hτ₂_nonneg, ↓reduceIte, hδ₂, h4s₂]
    have hpair : ∀ τ : ℤ,
        Matrix.aperiodicCrossCorr2D
          (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄)
          (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄) τ τ₂ +
        Matrix.aperiodicCrossCorr2D
          (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄)
          (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄) τ (τ₂ - 4 * (s₂ : ℤ)) =
        (x₁ * y₁ + x₃ * y₃) * Matrix.aperiodicCrossCorr2D A₁ A₂ τ τ₂ +
        (x₂ * y₂ + x₄ * y₄) * Matrix.aperiodicCrossCorr2D B₁ B₂ τ τ₂ +
        (x₁ * y₂ + x₃ * y₄) * Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - (s₂ : ℤ)) +
        (x₂ * y₃ + x₄ * y₁) * Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ - (s₂ : ℤ)) := by
      intro τ
      rw [aperiodicCrossCorr2D_arrayHorizZCZLeft A₁ B₁ A₂ B₂ x₁ x₂ x₃ x₄ hy₁ hy₂ hy₃ hy₄,
        aperiodicCrossCorr2D_arrayHorizZCZLeft A₁ B₁ A₂ B₂ x₁ x₂ x₃ x₄ hy₁ hy₂ hy₃ hy₄]
      have hz1 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz2 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz3 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - 3 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz4 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hz5 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ + s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hz6 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hz7 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hz8 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + 3 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw1 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ - 4 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw2 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ - 4 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw3 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - 4 * s₂ - s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw4 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ - 4 * s₂ - s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw5 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ - 4 * s₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw6 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ - 4 * s₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw7 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - 4 * s₂ - 3 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw8 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ - 4 * s₂ + s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw9 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - 4 * s₂ + s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw10 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ - 4 * s₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw11 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ - 4 * s₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hw12 : τ₂ - 4 * (s₂ : ℤ) + 3 * (s₂ : ℤ) = τ₂ - (s₂ : ℤ) := by ring
      rw [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8,
        hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12]
      ring
    have hp_main := hpair τ₁
    have hp_wrap := hpair σ₁
    linear_combination hp_main + hp_wrap
  · have hδ₂ : δ₂ = τ₂ + (s₂ : ℤ) := by dsimp [δ₂]; simp [hτ₂_nonneg]
    have h4s₂ : ((4 * s₂ : ℕ) : ℤ) = 4 * (s₂ : ℤ) := by push_cast; ring
    simp only [hτ₂_nonneg, ↓reduceIte, hδ₂, h4s₂]
    have hpair : ∀ τ : ℤ,
        Matrix.aperiodicCrossCorr2D
          (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄)
          (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄) τ τ₂ +
        Matrix.aperiodicCrossCorr2D
          (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄)
          (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄) τ (τ₂ + 4 * (s₂ : ℤ)) =
        (x₁ * y₁ + x₃ * y₃) * Matrix.aperiodicCrossCorr2D A₁ A₂ τ τ₂ +
        (x₂ * y₂ + x₄ * y₄) * Matrix.aperiodicCrossCorr2D B₁ B₂ τ τ₂ +
        (x₂ * y₁ + x₄ * y₃) * Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + (s₂ : ℤ)) +
        (x₁ * y₄ + x₃ * y₂) * Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ + (s₂ : ℤ)) := by
      intro τ
      rw [aperiodicCrossCorr2D_arrayHorizZCZLeft A₁ B₁ A₂ B₂ x₁ x₂ x₃ x₄ hy₁ hy₂ hy₃ hy₄,
        aperiodicCrossCorr2D_arrayHorizZCZLeft A₁ B₁ A₂ B₂ x₁ x₂ x₃ x₄ hy₁ hy₂ hy₃ hy₄]
      have hz1 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz2 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ - s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz3 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz4 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz5 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ - 3 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonpos (by omega)]; omega)
      have hz6 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hz7 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hz8 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + 3 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw1 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ + 4 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw2 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ + 4 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw3 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ + 4 * s₂ - s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw4 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + 4 * s₂ - s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw5 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ + 4 * s₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw6 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ + 4 * s₂ - 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw7 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + 4 * s₂ + s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw8 : Matrix.aperiodicCrossCorr2D A₁ B₂ τ (τ₂ + 4 * s₂ + s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw9 : Matrix.aperiodicCrossCorr2D A₁ A₂ τ (τ₂ + 4 * s₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw10 : Matrix.aperiodicCrossCorr2D B₁ B₂ τ (τ₂ + 4 * s₂ + 2 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw11 : Matrix.aperiodicCrossCorr2D B₁ A₂ τ (τ₂ + 4 * s₂ + 3 * s₂) = 0 :=
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
          rw [abs_of_nonneg (by omega)]; omega)
      have hw12 : τ₂ + 4 * (s₂ : ℤ) - 3 * (s₂ : ℤ) = τ₂ + (s₂ : ℤ) := by ring
      rw [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8,
        hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12]
      ring
    have hp_main := hpair τ₁
    have hp_wrap := hpair σ₁
    linear_combination hp_main + hp_wrap

/-- Periodic autocorrelation formula for `arrayHorizZCZLeft A B x₁ x₂ x₃ x₄` inside the ZCZ
`|τ₁| < s₁` and `|τ₂| < s₂ + 1` (Eqs. 544–545 in ``). -/
theorem periodicAutoCorr2D_arrayHorizZCZLeft_of_zcz {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0)
    {τ₁ τ₂ : ℤ} (hτ₁ : |τ₁| < (s₁ : ℤ)) (hτ₂ : |τ₂| < (s₂ : ℤ) + 1) :
    let σ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (s₁ : ℤ) else τ₁ + (s₁ : ℤ)
    Matrix.periodicAutoCorr2D (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) τ₁ τ₂ =
      2 * (Matrix.aperiodicAutoCorr2D A τ₁ τ₂ + Matrix.aperiodicAutoCorr2D B τ₁ τ₂ +
        Matrix.aperiodicAutoCorr2D A σ₁ τ₂ + Matrix.aperiodicAutoCorr2D B σ₁ τ₂) := by
  intro σ₁
  rw [Matrix.periodicAutoCorr2D_apply,
    periodicCrossCorr2D_arrayHorizZCZLeft_of_zcz A B A B x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ hτ₁ hτ₂,
    Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
    Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply]
  have hortho' : x₂ * x₃ + x₁ * x₄ = 0 :=
    (hx₁.ortho_swap hx₂ hx₃ hx₄).mp hortho
  have hortho₁ : x₁ * x₂ + x₃ * x₄ = 0 := hortho
  have hortho₂ : x₂ * x₃ + x₄ * x₁ = 0 := by linear_combination hortho'
  have hortho₃ : x₂ * x₁ + x₄ * x₃ = 0 := by linear_combination hortho
  have hortho₄ : x₁ * x₄ + x₃ * x₂ = 0 := by linear_combination hortho'
  have hsq1 := hx₁.mul_self
  have hsq2 := hx₂.mul_self
  have hsq3 := hx₃.mul_self
  have hsq4 := hx₄.mul_self
  by_cases hτ₂_sign : 0 ≤ τ₂
  · simp only [hτ₂_sign, ↓reduceIte]
    linear_combination (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ +
      (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A A σ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B B τ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B B σ₁ τ₂ +
      hortho₁ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) +
      hortho₁ * Matrix.aperiodicCrossCorr2D A B σ₁ (τ₂ - s₂) +
      hortho₂ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) +
      hortho₂ * Matrix.aperiodicCrossCorr2D B A σ₁ (τ₂ - s₂)
  · simp only [hτ₂_sign, ↓reduceIte]
    linear_combination (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ +
      (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A A σ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B B τ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B B σ₁ τ₂ +
      hortho₄ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ + s₂) +
      hortho₄ * Matrix.aperiodicCrossCorr2D A B σ₁ (τ₂ + s₂) +
      hortho₃ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + s₂) +
      hortho₃ * Matrix.aperiodicCrossCorr2D B A σ₁ (τ₂ + s₂)

/-- Periodic cross-correlation formula between `P` and `Q` in Construction 2 inside the ZCZ
`|τ₁| < s₁` and `|τ₂| < s₂ + 1` (Eq. 546 in ``). -/
theorem periodicCrossCorr2D_arrayHorizZCZ_of_zcz {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    (A B C D : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0)
    {τ₁ τ₂ : ℤ} (hτ₁ : |τ₁| < (s₁ : ℤ)) (hτ₂ : |τ₂| < (s₂ : ℤ) + 1) :
    let σ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (s₁ : ℤ) else τ₁ + (s₁ : ℤ)
    Matrix.periodicCrossCorr2D
      (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄)
      (arrayHorizZCZRight C D x₁ x₂ x₃ x₄) τ₁ τ₂ =
      2 * (Matrix.aperiodicCrossCorr2D A C τ₁ τ₂ + Matrix.aperiodicCrossCorr2D B D τ₁ τ₂ +
        Matrix.aperiodicCrossCorr2D A C σ₁ τ₂ + Matrix.aperiodicCrossCorr2D B D σ₁ τ₂) := by
  intro σ₁
  rw [arrayHorizZCZRight_def,
    periodicCrossCorr2D_arrayHorizZCZLeft_of_zcz A B C D x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ hτ₁ hτ₂]
  have hortho' : x₂ * x₃ + x₁ * x₄ = 0 :=
    (hx₁.ortho_swap hx₂ hx₃ hx₄).mp hortho
  have hortho₁ : x₁ * x₂ + x₃ * x₄ = 0 := hortho
  have hortho₂ : x₂ * x₃ + x₄ * x₁ = 0 := by linear_combination hortho'
  have hortho₃ : x₂ * x₁ + x₄ * x₃ = 0 := by linear_combination hortho
  have hortho₄ : x₁ * x₄ + x₃ * x₂ = 0 := by linear_combination hortho'
  have hsq1 := hx₁.mul_self
  have hsq2 := hx₂.mul_self
  have hsq3 := hx₃.mul_self
  have hsq4 := hx₄.mul_self
  by_cases hτ₂_sign : 0 ≤ τ₂
  · simp only [hτ₂_sign, ↓reduceIte]
    linear_combination (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A C τ₁ τ₂ +
      (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A C σ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B D τ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B D σ₁ τ₂ +
      hortho₁ * Matrix.aperiodicCrossCorr2D A D τ₁ (τ₂ - s₂) +
      hortho₁ * Matrix.aperiodicCrossCorr2D A D σ₁ (τ₂ - s₂) +
      hortho₂ * Matrix.aperiodicCrossCorr2D B C τ₁ (τ₂ - s₂) +
      hortho₂ * Matrix.aperiodicCrossCorr2D B C σ₁ (τ₂ - s₂)
  · simp only [hτ₂_sign, ↓reduceIte]
    linear_combination (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A C τ₁ τ₂ +
      (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A C σ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B D τ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B D σ₁ τ₂ +
      hortho₄ * Matrix.aperiodicCrossCorr2D A D τ₁ (τ₂ + s₂) +
      hortho₄ * Matrix.aperiodicCrossCorr2D A D σ₁ (τ₂ + s₂) +
      hortho₃ * Matrix.aperiodicCrossCorr2D B C τ₁ (τ₂ + s₂) +
      hortho₃ * Matrix.aperiodicCrossCorr2D B C σ₁ (τ₂ + s₂)

/-- **Theorem 2** (``): Let `(A, B)` be a Golay complementary array
pair of size `s₁ × s₂` (`s₁, s₂ ≥ 1`) and `(C, D)` be a Golay array mate of `(A, B)`. For any
binary signs `x₁, x₂, x₃, x₄ ∈ {+1, -1}` satisfying `x₁ * x₂ + x₃ * x₄ = 0`, the horizontal array
pair `(P, Q)` of size `s₁ × (4 * s₂)` from Construction 2 (``) is a
GCAP with rectangular periodic zero correlation zone `s₁ × (s₂ + 1)`. -/
theorem isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsGolayComplementaryArrayPairRectZCZ s₁ (s₂ + 1)
      (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄)
      (arrayHorizZCZRight C D x₁ x₂ x₃ x₄) := by
  have hs₁ : (0 : ℤ) < s₁ := Nat.cast_pos.mpr (NeZero.pos s₁)
  have hMate' := isGolayArrayMate_iff.mp hMate
  have hAB' := isGolayComplementaryArrayPair_iff.mp hMate'.1
  have hCD' := isGolayComplementaryArrayPair_iff.mp hMate'.2.1
  rw [isGolayComplementaryArrayPairRectZCZ_iff]
  refine ⟨isGolayComplementaryArrayPair_arrayHorizZCZ hMate hx₁ hx₂ hx₃ hx₄ hortho,
    fun τ₁ τ₂ hτ₁ hτ₂ hne ↦ ?_, fun τ₁ τ₂ hτ₁ hτ₂ ↦ ?_⟩
  · push_cast at hτ₂
    have h₁bounds := abs_lt.mp hτ₁
    set σ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (s₁ : ℤ) else τ₁ + (s₁ : ℤ)
    have hσ₁_ne : (σ₁, τ₂) ≠ (0, 0) := by
      intro h0
      have hσ0 : σ₁ = 0 := congrArg Prod.fst h0
      dsimp [σ₁] at hσ0
      split_ifs at hσ0 <;> omega
    have hautoP := periodicAutoCorr2D_arrayHorizZCZLeft_of_zcz A B hx₁ hx₂ hx₃ hx₄ hortho hτ₁ hτ₂
    have hautoQ := periodicAutoCorr2D_arrayHorizZCZLeft_of_zcz C D hx₁ hx₂ hx₃ hx₄ hortho hτ₁ hτ₂
    have hAB1 := hAB'.2.2 τ₁ τ₂ hne
    have hAB2 := hAB'.2.2 σ₁ τ₂ hσ₁_ne
    have hCD1 := hCD'.2.2 τ₁ τ₂ hne
    have hCD2 := hCD'.2.2 σ₁ τ₂ hσ₁_ne
    rw [arrayHorizZCZRight_def]
    refine ⟨?_, ?_⟩
    · linear_combination hautoP + 2 * hAB1 + 2 * hAB2
    · linear_combination hautoQ + 2 * hCD1 + 2 * hCD2
  · push_cast at hτ₂
    set σ₁ : ℤ := if 0 ≤ τ₁ then τ₁ - (s₁ : ℤ) else τ₁ + (s₁ : ℤ)
    have hcross :=
      periodicCrossCorr2D_arrayHorizZCZ_of_zcz A B C D hx₁ hx₂ hx₃ hx₄ hortho hτ₁ hτ₂
    have hm1 := hMate'.2.2 τ₁ τ₂
    have hm2 := hMate'.2.2 σ₁ τ₂
    linear_combination hcross + 2 * hm1 + 2 * hm2

/-- Canonical-mate specialization of Theorem 2 (``) using
`(C, D) = (overleftarrow{B^*}, -overleftarrow{A^*})`. -/
theorem isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ_reverseConj
    {s₁ s₂ : ℕ} [NeZero s₁] [NeZero s₂]
    {A B : Matrix (Fin s₁) (Fin s₂) ℂ} (hAB : IsGolayComplementaryArrayPair A B)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsGolayComplementaryArrayPairRectZCZ s₁ (s₂ + 1)
      (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄)
      (arrayHorizZCZRight (arrayReverseConj B) (-arrayReverseConj A) x₁ x₂ x₃ x₄) :=
  isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ (isGolayArrayMate_reverseConj hAB)
    hx₁ hx₂ hx₃ hx₄ hortho

end HorizPeriodicZCZ

end Papers.arxiv_2108_05657
