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

public import Papers.arxiv_2108_05657.Defs

/-!
# Horizontal `s₁ × 4s₂` Golay Complementary Array Pairs (Lemma 2)

This module proves Lemma 2 (``) of Gu, Zhou, Adhikary, Feng, and Fan
(`arXiv:2108.05657v2`), establishing that horizontal concatenation
`P = [x₁ A, x₂ B, x₃ A, x₄ B]` and `Q = [x₁ C, x₂ D, x₃ C, x₄ D]` of a Golay complementary
array pair `(A, B)` of size `s₁ × s₂` and any Golay array mate `(C, D)` of `(A, B)` with binary
signs `x₁, x₂, x₃, x₄ ∈ {+1, -1}` satisfying `x₁ * x₂ + x₃ * x₄ = 0` forms a Golay
complementary array pair of size `s₁ × (4 * s₂)`.

It also derives the column-band autocorrelation decompositions used in the paper's proof, the
mate identities `C_C = C_B`, `C_D = C_A`, and `C_{A, B} + C_{C, D} = 0` for arbitrary Golay array
mates, and the horizontal mate preservation needed to lift Lemma 2 to `(4 * s₁) × (4 * s₂)` arrays
in Construction 3.

## Main declarations

* `Papers.arxiv_2108_05657.IsGolayArrayMate.aperiodicAutoCorr2D_left_eq`,
  `Papers.arxiv_2108_05657.IsGolayArrayMate.aperiodicAutoCorr2D_right_eq`,
  `Papers.arxiv_2108_05657.IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero`:
  autocorrelation and cross-correlation identities `C_C = C_B`, `C_D = C_A`, and
  `C_{A, B} + C_{C, D} = 0` for any Golay array mate `(C, D)` of `(A, B)`.
* `Papers.arxiv_2108_05657.aperiodicCrossCorr2D_arrayHorizZCZLeft`:
  exact 16-block decomposition of two-dimensional aperiodic cross-correlation for horizontal
  `s₁ × (4 * s₂)` constructions.
* `Papers.arxiv_2108_05657.isGolayComplementaryArrayPair_arrayHorizZCZ`,
  `Papers.arxiv_2108_05657.isGolayComplementaryArrayPair_arrayHorizZCZ_reverseConj`:
  Lemma 2 (``), proving `(P, Q)` is a GCAP of size `s₁ × (4 * s₂)`.
* `Papers.arxiv_2108_05657.isGolayArrayMate_arrayHorizZCZ_blockPair`:
  proves that `(arrayHorizZCZLeft A B 1 1 (-1) 1, arrayHorizZCZRight C D 1 1 (-1) 1)` is a Golay
  array mate of `(arrayHorizZCZLeft A B 1 1 1 (-1), arrayHorizZCZRight C D 1 1 1 (-1))`.

## Source correspondence

* `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`):
  - Section 3, ``: `isGolayComplementaryArrayPair_arrayHorizZCZ` and column-band
    formulas `aperiodicAutoCorr2D_arrayHorizZCZLeft_band0`..`band3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_05657

open scoped BigOperators
open PaperLib
open PaperLib.InformationTheory.GolayComplementary

/-! ### Private 2D Discrete Fourier Orthogonality Helpers -/

section MateAutoCorrHelpers

private lemma star_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := (ZMod.stdAddChar (N := q)).norm_apply x
  have hne : ZMod.stdAddChar x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul : ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
    change ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  apply mul_left_cancel₀ hne
  rw [hmul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma sum_stdAddChar_zmod {q : ℕ} [NeZero q] (d : ZMod q) :
    (∑ k : Fin q, ZMod.stdAddChar ((k.1 : ZMod q) * d)) = if d = 0 then (q : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [AddChar.map_zero_eq_one]
  · rw [ite_eq_right hd]
    let ζ : ℂ := ZMod.stdAddChar d
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      have h0 : ZMod.stdAddChar d = ZMod.stdAddChar (0 : ZMod q) := by
        simpa [ζ, AddChar.map_zero_eq_one] using h1
      exact hd (ZMod.injective_stdAddChar h0)
    have hζ_pow : ζ ^ q = 1 := by
      dsimp [ζ]
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    have hterm : ∀ k : ℕ, ZMod.stdAddChar ((k : ZMod q) * d) = ζ ^ k := fun k ↦ by
      dsimp [ζ]
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have hgeom : (∑ k : Fin q, ζ ^ k.1) * (ζ - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k), geom_sum_mul, hζ_pow, sub_self]
    have hsum_zero : (∑ k : Fin q, ζ ^ k.1) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    simpa only [hterm] using hsum_zero

private lemma intCast_zmod_eq_zero_iff {q : ℕ} (hq : 0 < q) {d : ℤ}
    (hlo : -(q : ℤ) < d) (hhi : d < (q : ℤ)) :
    (d : ZMod q) = 0 ↔ d = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun hdvd ↦ ?_, fun h0 ↦ h0 ▸ dvd_zero _⟩
  rcases hdvd with ⟨k, hk⟩
  have hq' : (1 : ℤ) ≤ q := by omega
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : -1 < k := by nlinarith
  have hk0 : k = 0 := by omega
  subst hk0
  omega

private noncomputable def dft2D {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (X : Matrix (Fin s₁) (Fin s₂) ℂ) (k₁ : Fin M₁) (k₂ : Fin M₂) : ℂ :=
  ∑ i : Fin s₁, ∑ j : Fin s₂,
    X i j * ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i.1 : ZMod M₁)) *
      ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j.1 : ZMod M₂))

private lemma dft2D_mul_star {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (X Y : Matrix (Fin s₁) (Fin s₂) ℂ) (k₁ : Fin M₁) (k₂ : Fin M₂) :
    dft2D X k₁ k₂ * star (dft2D Y k₁ k₂) =
      ∑ τ₁ ∈ Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ), ∑ τ₂ ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ),
        Matrix.aperiodicCrossCorr2D X Y τ₁ τ₂ *
          ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁))) *
          ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) := by
  dsimp [dft2D]
  simp_rw [map_sum]
  rw [Finset.sum_mul]
  have hexpand :
      (∑ i : Fin s₁,
        (∑ j : Fin s₂,
          X i j * ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i.1 : ZMod M₁)) *
            ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j.1 : ZMod M₂))) *
          ∑ i' : Fin s₁, ∑ j' : Fin s₂, starRingEnd ℂ (
            Y i' j' * ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i'.1 : ZMod M₁)) *
              ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j'.1 : ZMod M₂)))) =
      ∑ i : Fin s₁, ∑ j : Fin s₂, ∑ i' : Fin s₁, ∑ j' : Fin s₂,
        X i j * star (Y i' j') *
          ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (((i' : ℤ) - (i : ℤ) : ℤ) : ZMod M₁))) *
          ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (((j' : ℤ) - (j : ℤ) : ℤ) : ZMod M₂))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    change X i j * ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i.1 : ZMod M₁)) *
        ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j.1 : ZMod M₂)) *
        star (Y i' j' * ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i'.1 : ZMod M₁)) *
          ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j'.1 : ZMod M₂))) = _
    rw [star_mul', star_mul', star_stdAddChar, star_stdAddChar]
    have hc1 : ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i.1 : ZMod M₁)) *
        ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (i'.1 : ZMod M₁))) =
        ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (((i' : ℤ) - (i : ℤ) : ℤ) : ZMod M₁))) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    have hc2 : ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j.1 : ZMod M₂)) *
        ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (j'.1 : ZMod M₂))) =
        ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (((j' : ℤ) - (j : ℤ) : ℤ) : ZMod M₂))) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    calc X i j * ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i.1 : ZMod M₁)) *
          ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j.1 : ZMod M₂)) *
          (star (Y i' j') * ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (i'.1 : ZMod M₁))) *
            ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (j'.1 : ZMod M₂))))
      _ = X i j * star (Y i' j') *
            (ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (i.1 : ZMod M₁)) *
              ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (i'.1 : ZMod M₁)))) *
            (ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (j.1 : ZMod M₂)) *
              ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (j'.1 : ZMod M₂)))) := by ring
      _ = _ := by rw [hc1, hc2]
  rw [hexpand]
  simp_rw [Matrix.aperiodicCrossCorr2D_apply, Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [← Fintype.sum_prod_type' (γ := ℂ)]
  conv_rhs =>
    enter [2, τ₁]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨i, j, i', j'⟩
  have hi : (i : ℤ) < s₁ := Nat.cast_lt.mpr i.2
  have hi' : (i' : ℤ) < s₁ := Nat.cast_lt.mpr i'.2
  have hj : (j : ℤ) < s₂ := Nat.cast_lt.mpr j.2
  have hj' : (j' : ℤ) < s₂ := Nat.cast_lt.mpr j'.2
  rw [Finset.sum_eq_single ((i' : ℤ) - (i : ℤ))]
  · rw [Finset.sum_eq_single ((j' : ℤ) - (j : ℤ))]
    · have heq : (i' : ℤ) = (i : ℤ) + ((i' : ℤ) - (i : ℤ)) ∧
          (j' : ℤ) = (j : ℤ) + ((j' : ℤ) - (j : ℤ)) := ⟨by omega, by omega⟩
      rw [ite_eq_left heq]
    · intro τ₂ _ hne₂
      have hnot : ¬ ((i' : ℤ) = (i : ℤ) + ((i' : ℤ) - (i : ℤ)) ∧
          (j' : ℤ) = (j : ℤ) + τ₂) := by
        rintro ⟨_, h2⟩
        exact hne₂ (by omega)
      rw [ite_eq_right hnot]
    · intro hmem₂
      exfalso
      apply hmem₂
      rw [Finset.mem_Ioo]
      omega
  · intro τ₁ _ hne₁
    refine Finset.sum_eq_zero fun τ₂ _ ↦ ?_
    have hnot : ¬ ((i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂) := by
      rintro ⟨h1, _⟩
      exact hne₁ (by omega)
    rw [ite_eq_right hnot]
  · intro hmem₁
    exfalso
    apply hmem₁
    rw [Finset.mem_Ioo]
    omega

private lemma dft2D_norm_sq_add_of_gcap {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {A B : Matrix (Fin s₁) (Fin s₂) ℂ} (hAB : IsGolayComplementaryArrayPair A B)
    (k₁ : Fin M₁) (k₂ : Fin M₂) :
    dft2D A k₁ k₂ * star (dft2D A k₁ k₂) + dft2D B k₁ k₂ * star (dft2D B k₁ k₂) =
      (2 * s₁ * s₂ : ℂ) := by
  by_cases hs₁ : s₁ = 0
  · subst hs₁
    simp [dft2D]
  by_cases hs₂ : s₂ = 0
  · subst hs₂
    simp [dft2D]
  rw [dft2D_mul_star, dft2D_mul_star, ← Finset.sum_add_distrib]
  have h01 : (0 : ℤ) ∈ Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ) := by
    rw [Finset.mem_Ioo]
    omega
  have h02 : (0 : ℤ) ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ) := by
    rw [Finset.mem_Ioo]
    omega
  have hAB' := isGolayComplementaryArrayPair_iff.mp hAB
  have hsum :
      (∑ τ₁ ∈ Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ),
        (∑ τ₂ ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ),
          Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ *
            ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁))) *
            ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) +
        ∑ τ₂ ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ),
          Matrix.aperiodicCrossCorr2D B B τ₁ τ₂ *
            ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁))) *
            ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))))) =
      (Matrix.aperiodicAutoCorr2D A 0 0 + Matrix.aperiodicAutoCorr2D B 0 0) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [← Finset.sum_add_distrib, Finset.sum_eq_single (0 : ℤ)]
      · simp [Matrix.aperiodicAutoCorr2D_apply, AddChar.map_zero_eq_one]
      · intro τ₂ _ hτ₂
        have hne : ((0 : ℤ), τ₂) ≠ (0, 0) := fun h ↦ hτ₂ (congrArg Prod.snd h)
        have hzero : Matrix.aperiodicAutoCorr2D A 0 τ₂ + Matrix.aperiodicAutoCorr2D B 0 τ₂ = 0 :=
          hAB'.2.2 0 τ₂ hne
        rw [← add_mul, ← add_mul, ← Matrix.aperiodicAutoCorr2D_apply,
          ← Matrix.aperiodicAutoCorr2D_apply, hzero, zero_mul, zero_mul]
      · intro hnot
        exact absurd h02 hnot
    · intro τ₁ _ hτ₁
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun τ₂ _ ↦ ?_
      have hne : (τ₁, τ₂) ≠ (0, 0) := fun h ↦ hτ₁ (congrArg Prod.fst h)
      have hzero : Matrix.aperiodicAutoCorr2D A τ₁ τ₂ + Matrix.aperiodicAutoCorr2D B τ₁ τ₂ = 0 :=
        hAB'.2.2 τ₁ τ₂ hne
      rw [← add_mul, ← add_mul, ← Matrix.aperiodicAutoCorr2D_apply,
        ← Matrix.aperiodicAutoCorr2D_apply, hzero, zero_mul, zero_mul]
    · intro hnot
      exact absurd h01 hnot
  rw [hsum, Matrix.aperiodicAutoCorr2D_zero_of_norm_eq_one (isUnimodularArray_iff.mp hAB'.1),
    Matrix.aperiodicAutoCorr2D_zero_of_norm_eq_one (isUnimodularArray_iff.mp hAB'.2.1)]
  ring

private lemma dft2D_mate_ortho {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D)
    (k₁ : Fin M₁) (k₂ : Fin M₂) :
    dft2D A k₁ k₂ * star (dft2D C k₁ k₂) + dft2D B k₁ k₂ * star (dft2D D k₁ k₂) = 0 := by
  have hMate' := isGolayArrayMate_iff.mp hMate
  rw [dft2D_mul_star, dft2D_mul_star, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun τ₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun τ₂ _ ↦ ?_
  rw [← add_mul, ← add_mul, hMate'.2.2 τ₁ τ₂, zero_mul, zero_mul]

private lemma dft2D_norm_sq_eq_of_mate {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D)
    (k₁ : Fin M₁) (k₂ : Fin M₂) :
    dft2D C k₁ k₂ * star (dft2D C k₁ k₂) = dft2D B k₁ k₂ * star (dft2D B k₁ k₂) := by
  set a := dft2D A k₁ k₂
  set b := dft2D B k₁ k₂
  set c := dft2D C k₁ k₂
  set d := dft2D D k₁ k₂
  set S : ℂ := (2 * s₁ * s₂ : ℂ)
  have hMate' := isGolayArrayMate_iff.mp hMate
  have h1 : a * star a + b * star b = S := dft2D_norm_sq_add_of_gcap hMate'.1 k₁ k₂
  have h2 : c * star c + d * star d = S := dft2D_norm_sq_add_of_gcap hMate'.2.1 k₁ k₂
  have h3 : a * star c + b * star d = 0 := dft2D_mate_ortho hMate k₁ k₂
  have h3' : a * star c = -(b * star d) := eq_neg_of_add_eq_zero_left h3
  have hprod : (a * star a) * (c * star c) = (b * star b) * (d * star d) := by
    have hconj := congrArg star h3'
    rw [star_mul', star_star, star_neg, star_mul', star_star] at hconj
    calc (a * star a) * (c * star c)
      _ = (a * star c) * (star a * c) := by ring
      _ = (-(b * star d)) * (-(star b * d)) := by rw [h3', hconj]
      _ = (b * star b) * (d * star d) := by ring
  have hb_eq : b * star b = S - a * star a := eq_sub_of_add_eq' h1
  have hd_eq : d * star d = S - c * star c := eq_sub_of_add_eq' h2
  have hzero : S * (a * star a + c * star c - S) = 0 := by
    calc S * (a * star a + c * star c - S)
      _ = (a * star a) * (c * star c) - (S - a * star a) * (S - c * star c) := by ring
      _ = (a * star a) * (c * star c) - (b * star b) * (d * star d) := by rw [← hb_eq, ← hd_eq]
      _ = 0 := sub_eq_zero.mpr hprod
  have hS_ne : S ≠ 0 := by
    dsimp [S]
    have h1' : (s₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2' : (s₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero two_ne_zero h1') h2'
  have hac : a * star a + c * star c - S = 0 := (mul_eq_zero.mp hzero).resolve_left hS_ne
  linear_combination hac - h1

private lemma dft2D_mate_swap_ortho {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D)
    (k₁ : Fin M₁) (k₂ : Fin M₂) :
    dft2D B k₁ k₂ * star (dft2D A k₁ k₂) + dft2D D k₁ k₂ * star (dft2D C k₁ k₂) = 0 := by
  set a := dft2D A k₁ k₂
  set b := dft2D B k₁ k₂
  set c := dft2D C k₁ k₂
  set d := dft2D D k₁ k₂
  set S : ℂ := (2 * s₁ * s₂ : ℂ)
  have hMate' := isGolayArrayMate_iff.mp hMate
  have h1 : a * star a + b * star b = S := dft2D_norm_sq_add_of_gcap hMate'.1 k₁ k₂
  have h2 : c * star c + d * star d = S := dft2D_norm_sq_add_of_gcap hMate'.2.1 k₁ k₂
  have h3 : a * star c + b * star d = 0 := dft2D_mate_ortho hMate k₁ k₂
  have hcb : c * star c = b * star b := dft2D_norm_sq_eq_of_mate hs₁ hs₂ hMate k₁ k₂
  have hda : d * star d = a * star a := by linear_combination h2 - h1 - hcb
  by_cases ha : a = 0
  · have hda0 : d * star d = 0 := by rw [hda, ha, zero_mul]
    have hd0 : d = 0 := by
      rcases mul_eq_zero.mp hda0 with h | h
      · exact h
      · exact star_eq_zero.mp h
    simp [a, d, ha, hd0]
  · apply mul_left_cancel₀ ha
    have hmul : a * (b * star a + d * star c) =
        b * (a * star a - d * star d) + d * (a * star c + b * star d) := by ring
    rw [hmul, hda, sub_self, mul_zero, h3, mul_zero, add_zero, mul_zero]

private lemma dft2D_invert_crossCorr {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hM₁ : M₁ = 2 * s₁ + 1) (hM₂ : M₂ = 2 * s₂ + 1)
    (X Y : Matrix (Fin s₁) (Fin s₂) ℂ) {τ₁ τ₂ : ℤ}
    (hτ₁ : -(s₁ : ℤ) < τ₁ ∧ τ₁ < (s₁ : ℤ)) (hτ₂ : -(s₂ : ℤ) < τ₂ ∧ τ₂ < (s₂ : ℤ)) :
    (∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
      dft2D X k₁ k₂ * star (dft2D Y k₁ k₂) *
        ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
        ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) =
      (M₁ : ℂ) * (M₂ : ℂ) * Matrix.aperiodicCrossCorr2D X Y τ₁ τ₂ := by
  simp_rw [dft2D_mul_star, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₂)))
    (t := Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₁)))
    (t := Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ))]
  have hfactor :
      (∑ τ₁' ∈ Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ), ∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
        ∑ τ₂' ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ),
          Matrix.aperiodicCrossCorr2D X Y τ₁' τ₂' *
            ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁' : ZMod M₁))) *
            ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂' : ZMod M₂))) *
            ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
            ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) =
      ∑ τ₁' ∈ Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ), ∑ τ₂' ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ),
        Matrix.aperiodicCrossCorr2D X Y τ₁' τ₂' *
          (if ((τ₁ - τ₁' : ℤ) : ZMod M₁) = 0 then (M₁ : ℂ) else 0) *
          (if ((τ₂ - τ₂' : ℤ) : ZMod M₂) = 0 then (M₂ : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun τ₁' _ ↦ ?_
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₂)))
      (t := Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₁)))
      (t := Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ))]
    refine Finset.sum_congr rfl fun τ₂' _ ↦ ?_
    rw [← sum_stdAddChar_zmod ((τ₁ - τ₁' : ℤ) : ZMod M₁),
      ← sum_stdAddChar_zmod ((τ₂ - τ₂' : ℤ) : ZMod M₂)]
    have hprod :
        Matrix.aperiodicCrossCorr2D X Y τ₁' τ₂' *
          (∑ k₁ : Fin M₁, ZMod.stdAddChar ((k₁.1 : ZMod M₁) * ((τ₁ - τ₁' : ℤ) : ZMod M₁))) *
          (∑ k₂ : Fin M₂, ZMod.stdAddChar ((k₂.1 : ZMod M₂) * ((τ₂ - τ₂' : ℤ) : ZMod M₂))) =
        ∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
          Matrix.aperiodicCrossCorr2D X Y τ₁' τ₂' *
            ZMod.stdAddChar ((k₁.1 : ZMod M₁) * ((τ₁ - τ₁' : ℤ) : ZMod M₁)) *
            ZMod.stdAddChar ((k₂.1 : ZMod M₂) * ((τ₂ - τ₂' : ℤ) : ZMod M₂)) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [hprod]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hc1 : ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁' : ZMod M₁))) *
        ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) =
        ZMod.stdAddChar ((k₁.1 : ZMod M₁) * ((τ₁ - τ₁' : ℤ) : ZMod M₁)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    have hc2 : ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂' : ZMod M₂))) *
        ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂)) =
        ZMod.stdAddChar ((k₂.1 : ZMod M₂) * ((τ₂ - τ₂' : ℤ) : ZMod M₂)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    calc Matrix.aperiodicCrossCorr2D X Y τ₁' τ₂' *
          ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁' : ZMod M₁))) *
          ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂' : ZMod M₂))) *
          ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
          ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))
      _ = Matrix.aperiodicCrossCorr2D X Y τ₁' τ₂' *
            (ZMod.stdAddChar (-((k₁.1 : ZMod M₁) * (τ₁' : ZMod M₁))) *
              ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁))) *
            (ZMod.stdAddChar (-((k₂.1 : ZMod M₂) * (τ₂' : ZMod M₂))) *
              ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) := by ring
      _ = _ := by rw [hc1, hc2]
  rw [hfactor]
  have h01 : τ₁ ∈ Finset.Ioo (-(s₁ : ℤ)) (s₁ : ℤ) := Finset.mem_Ioo.mpr hτ₁
  have h02 : τ₂ ∈ Finset.Ioo (-(s₂ : ℤ)) (s₂ : ℤ) := Finset.mem_Ioo.mpr hτ₂
  rw [Finset.sum_eq_single τ₁]
  · rw [Finset.sum_eq_single τ₂]
    · simp only [sub_self, Int.cast_zero, ↓reduceIte]
      ring
    · intro τ₂' hmem₂ hne₂
      have hlt₂ := Finset.mem_Ioo.mp hmem₂
      have hdiff₂ : ((τ₂ - τ₂' : ℤ) : ZMod M₂) ≠ 0 := by
        rw [ne_eq, intCast_zmod_eq_zero_iff (by omega) (by omega) (by omega)]
        omega
      rw [ite_eq_right hdiff₂, mul_zero]
    · intro hnot
      exact absurd h02 hnot
  · intro τ₁' hmem₁ hne₁
    have hlt₁ := Finset.mem_Ioo.mp hmem₁
    have hdiff₁ : ((τ₁ - τ₁' : ℤ) : ZMod M₁) ≠ 0 := by
      rw [ne_eq, intCast_zmod_eq_zero_iff (by omega) (by omega) (by omega)]
      omega
    refine Finset.sum_eq_zero fun τ₂' _ ↦ ?_
    rw [ite_eq_right hdiff₁, mul_zero, zero_mul]
  · intro hnot
    exact absurd h01 hnot

private lemma dft2D_invert_autoCorr {s₁ s₂ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hM₁ : M₁ = 2 * s₁ + 1) (hM₂ : M₂ = 2 * s₂ + 1)
    (X : Matrix (Fin s₁) (Fin s₂) ℂ) {τ₁ τ₂ : ℤ}
    (hτ₁ : -(s₁ : ℤ) < τ₁ ∧ τ₁ < (s₁ : ℤ)) (hτ₂ : -(s₂ : ℤ) < τ₂ ∧ τ₂ < (s₂ : ℤ)) :
    (∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
      dft2D X k₁ k₂ * star (dft2D X k₁ k₂) *
        ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
        ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) =
      (M₁ : ℂ) * (M₂ : ℂ) * Matrix.aperiodicAutoCorr2D X τ₁ τ₂ := by
  rw [Matrix.aperiodicAutoCorr2D_apply]
  exact dft2D_invert_crossCorr hM₁ hM₂ X X hτ₁ hτ₂

end MateAutoCorrHelpers

/-! ### Autocorrelation Equality for Golay Array Mates -/

section MateAutoCorr

/-- For any Golay array mate `(C, D)` of `(A, B)`, the two-dimensional aperiodic autocorrelation
of `C` equals that of `B` at every shift `(τ₁, τ₂) : ℤ × ℤ`. -/
theorem IsGolayArrayMate.aperiodicAutoCorr2D_left_eq {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicAutoCorr2D C τ₁ τ₂ = Matrix.aperiodicAutoCorr2D B τ₁ τ₂ := by
  by_cases hs₁ : s₁ = 0
  · subst hs₁
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by simp),
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by simp)]
  by_cases hs₂ : s₂ = 0
  · subst hs₂
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by simp),
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by simp)]
  by_cases hτ₁ : -(s₁ : ℤ) < τ₁ ∧ τ₁ < (s₁ : ℤ)
  · by_cases hτ₂ : -(s₂ : ℤ) < τ₂ ∧ τ₂ < (s₂ : ℤ)
    · let M₁ := 2 * s₁ + 1
      let M₂ := 2 * s₂ + 1
      have : NeZero M₁ := ⟨by omega⟩
      have : NeZero M₂ := ⟨by omega⟩
      have hinvC := dft2D_invert_autoCorr (M₁ := M₁) (M₂ := M₂) rfl rfl C hτ₁ hτ₂
      have hinvB := dft2D_invert_autoCorr (M₁ := M₁) (M₂ := M₂) rfl rfl B hτ₁ hτ₂
      have hsum :
          (∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
            dft2D C k₁ k₂ * star (dft2D C k₁ k₂) *
              ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
              ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) =
          ∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
            dft2D B k₁ k₂ * star (dft2D B k₁ k₂) *
              ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
              ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂)) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [dft2D_norm_sq_eq_of_mate (by omega) (by omega) hMate k₁ k₂]
      rw [hinvC, hinvB] at hsum
      have hM₁_ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM₂_ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_left_cancel₀ (mul_ne_zero hM₁_ne hM₂_ne) hsum
    · have hle : (s₂ : ℤ) ≤ |τ₂| := by
        rcases lt_or_ge τ₂ 0 with hneg | hnonneg
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_nonneg hnonneg]; omega
      rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ hle,
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ hle]
  · have hle : (s₁ : ℤ) ≤ |τ₁| := by
      rcases lt_or_ge τ₁ 0 with hneg | hnonneg
      · rw [abs_of_neg hneg]; omega
      · rw [abs_of_nonneg hnonneg]; omega
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ hle,
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ hle]

/-- For any Golay array mate `(C, D)` of `(A, B)`, the two-dimensional aperiodic autocorrelation
of `D` equals that of `A` at every shift `(τ₁, τ₂) : ℤ × ℤ`. -/
theorem IsGolayArrayMate.aperiodicAutoCorr2D_right_eq {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicAutoCorr2D D τ₁ τ₂ = Matrix.aperiodicAutoCorr2D A τ₁ τ₂ := by
  have hMate0 := isGolayArrayMate_iff.mp hMate
  have hAB0 := isGolayComplementaryArrayPair_iff.mp hMate0.1
  have hCD0 := isGolayComplementaryArrayPair_iff.mp hMate0.2.1
  have hMate' : IsGolayArrayMate B A D C := by
    rw [isGolayArrayMate_iff, isGolayComplementaryArrayPair_iff, isGolayComplementaryArrayPair_iff]
    refine ⟨⟨hAB0.2.1, hAB0.1, fun τ₁ τ₂ hne ↦ ?_⟩,
      ⟨hCD0.2.1, hCD0.1, fun τ₁ τ₂ hne ↦ ?_⟩, fun τ₁ τ₂ ↦ ?_⟩
    · rw [add_comm]; exact hAB0.2.2 τ₁ τ₂ hne
    · rw [add_comm]; exact hCD0.2.2 τ₁ τ₂ hne
    · rw [add_comm]; exact hMate0.2.2 τ₁ τ₂
  exact IsGolayArrayMate.aperiodicAutoCorr2D_left_eq hMate' τ₁ τ₂

/-- For any Golay array mate `(C, D)` of `(A, B)`, the sum of two-dimensional aperiodic
cross-correlations `C_{A, B}(τ₁, τ₂) + C_{C, D}(τ₁, τ₂)` vanishes at every shift
`(τ₁, τ₂) : ℤ × ℤ`. -/
theorem IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicCrossCorr2D A B τ₁ τ₂ + Matrix.aperiodicCrossCorr2D C D τ₁ τ₂ = 0 := by
  by_cases hs₁ : s₁ = 0
  · subst hs₁
    rw [Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by simp),
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by simp), add_zero]
  by_cases hs₂ : s₂ = 0
  · subst hs₂
    rw [Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by simp),
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by simp), add_zero]
  by_cases hτ₁ : -(s₁ : ℤ) < τ₁ ∧ τ₁ < (s₁ : ℤ)
  · by_cases hτ₂ : -(s₂ : ℤ) < τ₂ ∧ τ₂ < (s₂ : ℤ)
    · let M₁ := 2 * s₁ + 1
      let M₂ := 2 * s₂ + 1
      have : NeZero M₁ := ⟨by omega⟩
      have : NeZero M₂ := ⟨by omega⟩
      have hinvAB := dft2D_invert_crossCorr (M₁ := M₁) (M₂ := M₂) rfl rfl A B hτ₁ hτ₂
      have hinvCD := dft2D_invert_crossCorr (M₁ := M₁) (M₂ := M₂) rfl rfl C D hτ₁ hτ₂
      have hsum :
          (∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
            (dft2D A k₁ k₂ * star (dft2D B k₁ k₂) + dft2D C k₁ k₂ * star (dft2D D k₁ k₂)) *
              ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
              ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) = 0 := by
        refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
        have hortho := congrArg star (dft2D_mate_swap_ortho (by omega) (by omega) hMate k₁ k₂)
        rw [star_add, star_mul', star_star, star_mul', star_star, mul_comm (star (dft2D B k₁ k₂)),
          mul_comm (star (dft2D D k₁ k₂)), star_zero] at hortho
        rw [hortho, zero_mul, zero_mul]
      have hlin :
          (M₁ : ℂ) * (M₂ : ℂ) *
            (Matrix.aperiodicCrossCorr2D A B τ₁ τ₂ +
              Matrix.aperiodicCrossCorr2D C D τ₁ τ₂) = 0 := by
        calc (M₁ : ℂ) * (M₂ : ℂ) *
              (Matrix.aperiodicCrossCorr2D A B τ₁ τ₂ + Matrix.aperiodicCrossCorr2D C D τ₁ τ₂)
          _ = (M₁ : ℂ) * (M₂ : ℂ) * Matrix.aperiodicCrossCorr2D A B τ₁ τ₂ +
              (M₁ : ℂ) * (M₂ : ℂ) * Matrix.aperiodicCrossCorr2D C D τ₁ τ₂ := by ring
          _ = (∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
                dft2D A k₁ k₂ * star (dft2D B k₁ k₂) *
                  ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
                  ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂))) +
              ∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
                dft2D C k₁ k₂ * star (dft2D D k₁ k₂) *
                  ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
                  ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂)) := by rw [hinvAB, hinvCD]
          _ = ∑ k₁ : Fin M₁, ∑ k₂ : Fin M₂,
                (dft2D A k₁ k₂ * star (dft2D B k₁ k₂) + dft2D C k₁ k₂ * star (dft2D D k₁ k₂)) *
                  ZMod.stdAddChar ((k₁.1 : ZMod M₁) * (τ₁ : ZMod M₁)) *
                  ZMod.stdAddChar ((k₂.1 : ZMod M₂) * (τ₂ : ZMod M₂)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
          _ = 0 := hsum
      have hM₁_ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM₂_ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hM₁_ne hM₂_ne)
    · have hle : (s₂ : ℤ) ≤ |τ₂| := by
        rcases lt_or_ge τ₂ 0 with hneg | hnonneg
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_nonneg hnonneg]; omega
      rw [Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ hle,
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ hle, add_zero]
  · have hle : (s₁ : ℤ) ≤ |τ₁| := by
      rcases lt_or_ge τ₁ 0 with hneg | hnonneg
      · rw [abs_of_neg hneg]; omega
      · rw [abs_of_nonneg hnonneg]; omega
    rw [Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ hle,
      Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ hle, add_zero]

end MateAutoCorr

/-! ### Block Decomposition of Horizontal `s₁ × 4s₂` Aperiodic Correlation -/

section HorizBlockCorrelation

private def blockIndexEquiv (s₂ : ℕ) : Fin 4 × Fin s₂ ≃ Fin (4 * s₂) where
  toFun p := ⟨p.1.1 * s₂ + p.2.1, by
    have hu : p.1.1 < 4 := p.1.2
    have hc : p.2.1 < s₂ := p.2.2
    nlinarith⟩
  invFun j :=
    have hs₂ : 0 < s₂ := by have := j.2; omega
    ⟨⟨j.1 / s₂, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨j.1 % s₂, Nat.mod_lt j.1 hs₂⟩⟩
  left_inv p := by
    have hs₂ : 0 < s₂ := by have := p.2.2; omega
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hs₂, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv j := by
    ext
    dsimp only
    linarith [Nat.div_add_mod j.1 s₂]

private def horizBlocks {s₁ s₂ : ℕ} (X : Fin 4 → Matrix (Fin s₁) (Fin s₂) ℂ) :
    Matrix (Fin s₁) (Fin (4 * s₂)) ℂ :=
  Matrix.of fun i j ↦ X (blockIndexEquiv s₂ |>.symm j).1 i (blockIndexEquiv s₂ |>.symm j).2

private lemma horizBlocks_block {s₁ s₂ : ℕ} (X : Fin 4 → Matrix (Fin s₁) (Fin s₂) ℂ)
    (i : Fin s₁) (u : Fin 4) (c : Fin s₂) :
    horizBlocks X i (blockIndexEquiv s₂ (u, c)) = X u i c := by
  dsimp [horizBlocks]
  rw [Equiv.symm_apply_apply]

private lemma arrayHorizZCZLeft_eq_horizBlocks {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) (x₁ x₂ x₃ x₄ : ℂ) :
    arrayHorizZCZLeft A B x₁ x₂ x₃ x₄ =
      horizBlocks ![x₁ • A, x₂ • B, x₃ • A, x₄ • B] := by
  ext i j
  rw [← (blockIndexEquiv s₂).apply_symm_apply j]
  rcases (blockIndexEquiv s₂).symm j with ⟨u, c⟩
  rw [horizBlocks_block]
  dsimp [blockIndexEquiv]
  rw [arrayHorizZCZLeft_apply, seqZCZLeft_block]
  fin_cases u <;> simp

private lemma aperiodicCrossCorr2D_horizBlocks {s₁ s₂ : ℕ}
    (X Y : Fin 4 → Matrix (Fin s₁) (Fin s₂) ℂ) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicCrossCorr2D (horizBlocks X) (horizBlocks Y) τ₁ τ₂ =
      ∑ u : Fin 4, ∑ u' : Fin 4,
        Matrix.aperiodicCrossCorr2D (X u) (Y u') τ₁
          (τ₂ - (((u'.1 : ℤ) - (u.1 : ℤ)) * (s₂ : ℤ))) := by
  rw [Matrix.aperiodicCrossCorr2D_apply]
  have hreindex :
      (∑ i : Fin s₁, ∑ j : Fin (4 * s₂), ∑ i' : Fin s₁, ∑ j' : Fin (4 * s₂),
        if (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ then
          horizBlocks X i j * star (horizBlocks Y i' j')
        else 0) =
      ∑ i : Fin s₁, ∑ u : Fin 4, ∑ c : Fin s₂, ∑ i' : Fin s₁, ∑ u' : Fin 4, ∑ c' : Fin s₂,
        if (i' : ℤ) = (i : ℤ) + τ₁ ∧
            (c' : ℤ) = (c : ℤ) + (τ₂ - (((u'.1 : ℤ) - (u.1 : ℤ)) * (s₂ : ℤ))) then
          X u i c * star (Y u' i' c')
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Fintype.sum_equiv (blockIndexEquiv s₂).symm _
      (fun p : Fin 4 × Fin s₂ ↦ ∑ i' : Fin s₁, ∑ j' : Fin (4 * s₂),
        if (i' : ℤ) = (i : ℤ) + τ₁ ∧
            (j' : ℤ) = ((blockIndexEquiv s₂ p : Fin (4 * s₂)) : ℤ) + τ₂ then
          X p.1 i p.2 * star (horizBlocks Y i' j')
        else 0) fun j ↦ ?_).trans ?_
    · simp [horizBlocks]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      refine (Fintype.sum_equiv (blockIndexEquiv s₂).symm _
        (fun p' : Fin 4 × Fin s₂ ↦
          if (i' : ℤ) = (i : ℤ) + τ₁ ∧
              ((blockIndexEquiv s₂ p' : Fin (4 * s₂)) : ℤ) =
                ((blockIndexEquiv s₂ (u, c) : Fin (4 * s₂)) : ℤ) + τ₂ then
            X u i c * star (Y p'.1 i' p'.2)
          else 0) fun j' ↦ ?_).trans ?_
      · simp [horizBlocks]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
        have hcond :
            ((blockIndexEquiv s₂ (u', c') : Fin (4 * s₂)) : ℤ) =
              ((blockIndexEquiv s₂ (u, c) : Fin (4 * s₂)) : ℤ) + τ₂ ↔
            (c' : ℤ) = (c : ℤ) + (τ₂ - (((u'.1 : ℤ) - (u.1 : ℤ)) * (s₂ : ℤ))) := by
          dsimp [blockIndexEquiv]
          constructor <;> intro h <;> linarith
        by_cases hc : (i' : ℤ) = (i : ℤ) + τ₁ ∧
            ((blockIndexEquiv s₂ (u', c') : Fin (4 * s₂)) : ℤ) =
              ((blockIndexEquiv s₂ (u, c) : Fin (4 * s₂)) : ℤ) + τ₂
        · have hc' : (i' : ℤ) = (i : ℤ) + τ₁ ∧
              (c' : ℤ) = (c : ℤ) + (τ₂ - (((u'.1 : ℤ) - (u.1 : ℤ)) * (s₂ : ℤ))) :=
            ⟨hc.1, hcond.mp hc.2⟩
          rw [ite_eq_left hc]
          symm
          rw [ite_eq_left hc']
        · have hc' : ¬ ((i' : ℤ) = (i : ℤ) + τ₁ ∧
              (c' : ℤ) = (c : ℤ) + (τ₂ - (((u'.1 : ℤ) - (u.1 : ℤ)) * (s₂ : ℤ)))) := fun h ↦
            hc ⟨h.1, hcond.mpr h.2⟩
          rw [ite_eq_right hc]
          symm
          rw [ite_eq_right hc']
  rw [hreindex]
  simp_rw [Matrix.aperiodicCrossCorr2D_apply]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s₁)))
    (t := (Finset.univ : Finset (Fin 4)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s₂)))
    (t := (Finset.univ : Finset (Fin 4)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s₁)))
    (t := (Finset.univ : Finset (Fin 4)))]

/-- Exact 16-block expansion of two-dimensional aperiodic cross-correlation for horizontal
`s₁ × (4 * s₂)` arrays `arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄` and
`arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄` for binary signs `y_r ∈ {+1, -1}`. -/
theorem aperiodicCrossCorr2D_arrayHorizZCZLeft {s₁ s₂ : ℕ}
    (A₁ B₁ A₂ B₂ : Matrix (Fin s₁) (Fin s₂) ℂ)
    (x₁ x₂ x₃ x₄ : ℂ) {y₁ y₂ y₃ y₄ : ℂ}
    (hy₁ : IsBinarySign y₁) (hy₂ : IsBinarySign y₂)
    (hy₃ : IsBinarySign y₃) (hy₄ : IsBinarySign y₄)
    (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicCrossCorr2D
      (arrayHorizZCZLeft A₁ B₁ x₁ x₂ x₃ x₄)
      (arrayHorizZCZLeft A₂ B₂ y₁ y₂ y₃ y₄) τ₁ τ₂ =
      (x₁ * y₁ * Matrix.aperiodicCrossCorr2D A₁ A₂ τ₁ τ₂ +
       x₂ * y₂ * Matrix.aperiodicCrossCorr2D B₁ B₂ τ₁ τ₂ +
       x₃ * y₃ * Matrix.aperiodicCrossCorr2D A₁ A₂ τ₁ τ₂ +
       x₄ * y₄ * Matrix.aperiodicCrossCorr2D B₁ B₂ τ₁ τ₂) +
      (x₁ * y₂ * Matrix.aperiodicCrossCorr2D A₁ B₂ τ₁ (τ₂ - s₂) +
       x₂ * y₃ * Matrix.aperiodicCrossCorr2D B₁ A₂ τ₁ (τ₂ - s₂) +
       x₃ * y₄ * Matrix.aperiodicCrossCorr2D A₁ B₂ τ₁ (τ₂ - s₂)) +
      (x₁ * y₃ * Matrix.aperiodicCrossCorr2D A₁ A₂ τ₁ (τ₂ - 2 * s₂) +
       x₂ * y₄ * Matrix.aperiodicCrossCorr2D B₁ B₂ τ₁ (τ₂ - 2 * s₂)) +
      (x₁ * y₄ * Matrix.aperiodicCrossCorr2D A₁ B₂ τ₁ (τ₂ - 3 * s₂)) +
      (x₂ * y₁ * Matrix.aperiodicCrossCorr2D B₁ A₂ τ₁ (τ₂ + s₂) +
       x₃ * y₂ * Matrix.aperiodicCrossCorr2D A₁ B₂ τ₁ (τ₂ + s₂) +
       x₄ * y₃ * Matrix.aperiodicCrossCorr2D B₁ A₂ τ₁ (τ₂ + s₂)) +
      (x₃ * y₁ * Matrix.aperiodicCrossCorr2D A₁ A₂ τ₁ (τ₂ + 2 * s₂) +
       x₄ * y₂ * Matrix.aperiodicCrossCorr2D B₁ B₂ τ₁ (τ₂ + 2 * s₂)) +
      (x₄ * y₁ * Matrix.aperiodicCrossCorr2D B₁ A₂ τ₁ (τ₂ + 3 * s₂)) := by
  rw [arrayHorizZCZLeft_eq_horizBlocks, arrayHorizZCZLeft_eq_horizBlocks,
    aperiodicCrossCorr2D_horizBlocks, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.aperiodicCrossCorr2D_smul_left, Matrix.aperiodicCrossCorr2D_smul_right,
    hy₁.star_eq_self, hy₂.star_eq_self, hy₃.star_eq_self, hy₄.star_eq_self,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hval3 : ((3 : Fin 4).1 : ℤ) = 3 := rfl
  simp only [hval3]
  have hs0 : τ₂ - (0 - 0) * (s₂ : ℤ) = τ₂ := by ring
  have hs1 : τ₂ - (1 - 1) * (s₂ : ℤ) = τ₂ := by ring
  have hs2 : τ₂ - (2 - 2) * (s₂ : ℤ) = τ₂ := by ring
  have hs3 : τ₂ - (3 - 3) * (s₂ : ℤ) = τ₂ := by ring
  have h10 : τ₂ - (1 - 0) * (s₂ : ℤ) = τ₂ - s₂ := by ring
  have h21 : τ₂ - (2 - 1) * (s₂ : ℤ) = τ₂ - s₂ := by ring
  have h32 : τ₂ - (3 - 2) * (s₂ : ℤ) = τ₂ - s₂ := by ring
  have h20 : τ₂ - (2 - 0) * (s₂ : ℤ) = τ₂ - 2 * s₂ := by ring
  have h31 : τ₂ - (3 - 1) * (s₂ : ℤ) = τ₂ - 2 * s₂ := by ring
  have h30 : τ₂ - (3 - 0) * (s₂ : ℤ) = τ₂ - 3 * s₂ := by ring
  have hm10 : τ₂ - (0 - 1) * (s₂ : ℤ) = τ₂ + s₂ := by ring
  have hm21 : τ₂ - (1 - 2) * (s₂ : ℤ) = τ₂ + s₂ := by ring
  have hm32 : τ₂ - (2 - 3) * (s₂ : ℤ) = τ₂ + s₂ := by ring
  have hm20 : τ₂ - (0 - 2) * (s₂ : ℤ) = τ₂ + 2 * s₂ := by ring
  have hm31 : τ₂ - (1 - 3) * (s₂ : ℤ) = τ₂ + 2 * s₂ := by ring
  have hm30 : τ₂ - (0 - 3) * (s₂ : ℤ) = τ₂ + 3 * s₂ := by ring
  rw [hs0, hs1, hs2, hs3, h10, h21, h32, h20, h31, h30, hm10, hm21, hm32, hm20, hm31, hm30]
  ring

private lemma aperiodicCrossCorr2D_pos_shifts_zero {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂_lo : 0 ≤ τ₂) :
    Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + s₂) = 0 ∧
      Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ + s₂) = 0 ∧
      Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ + 2 * s₂) = 0 ∧
      Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ + 2 * s₂) = 0 ∧
      Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + 3 * s₂) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)

/-- Column-band `0 ≤ τ₂ < s₂` autocorrelation formula (Eqs. 315–316 in ``). -/
theorem aperiodicAutoCorr2D_arrayHorizZCZLeft_band0 {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂_lo : 0 ≤ τ₂) (hτ₂_hi : τ₂ < (s₂ : ℤ)) :
    Matrix.aperiodicAutoCorr2D (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) τ₁ τ₂ =
      2 * (Matrix.aperiodicAutoCorr2D A τ₁ τ₂ + Matrix.aperiodicAutoCorr2D B τ₁ τ₂) +
        (x₁ * x₂ + x₃ * x₄) * star (Matrix.aperiodicCrossCorr2D B A (-τ₁) (s₂ - τ₂)) +
        x₂ * x₃ * star (Matrix.aperiodicCrossCorr2D A B (-τ₁) (s₂ - τ₂)) := by
  rw [Matrix.aperiodicAutoCorr2D_apply,
    aperiodicCrossCorr2D_arrayHorizZCZLeft A B A B x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄]
  have hz2 : Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ - 2 * s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonpos (by omega)]; omega)
  have hz2' : Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ - 2 * s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonpos (by omega)]; omega)
  have hz3 : Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - 3 * s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonpos (by omega)]; omega)
  obtain ⟨hzm1, hzm1', hzm2, hzm2', hzm3⟩ := aperiodicCrossCorr2D_pos_shifts_zero A B τ₁ hτ₂_lo
  have hnegAB : Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) =
      star (Matrix.aperiodicCrossCorr2D B A (-τ₁) (s₂ - τ₂)) := by
    have h1 := Matrix.aperiodicCrossCorr2D_neg A B (-τ₁) (s₂ - τ₂)
    have h2 : -(-τ₁) = τ₁ := neg_neg τ₁
    have h3 : -(s₂ - τ₂) = τ₂ - s₂ := by ring
    rw [h2, h3] at h1
    exact h1
  have hnegBA : Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) =
      star (Matrix.aperiodicCrossCorr2D A B (-τ₁) (s₂ - τ₂)) := by
    have h1 := Matrix.aperiodicCrossCorr2D_neg B A (-τ₁) (s₂ - τ₂)
    have h2 : -(-τ₁) = τ₁ := neg_neg τ₁
    have h3 : -(s₂ - τ₂) = τ₂ - s₂ := by ring
    rw [h2, h3] at h1
    exact h1
  rw [hz2, hz2', hz3, hzm1, hzm1', hzm2, hzm2', hzm3, hnegAB, hnegBA,
    Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply]
  have hsq1 := hx₁.mul_self
  have hsq2 := hx₂.mul_self
  have hsq3 := hx₃.mul_self
  have hsq4 := hx₄.mul_self
  linear_combination (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ +
    (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B B τ₁ τ₂

private lemma aperiodicAutoCorr2D_arrayHorizZCZLeft_of_ge {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂_lo : (s₂ : ℤ) ≤ τ₂) :
    Matrix.aperiodicAutoCorr2D (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) τ₁ τ₂ =
      (x₁ * x₂ + x₃ * x₄) * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) +
        x₂ * x₃ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) +
        x₁ * x₃ * Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ - 2 * s₂) +
        x₂ * x₄ * Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ - 2 * s₂) +
        x₁ * x₄ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - 3 * s₂) := by
  rw [Matrix.aperiodicAutoCorr2D_apply,
    aperiodicCrossCorr2D_arrayHorizZCZLeft A B A B x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄]
  have hz0 : Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  have hz0' : Matrix.aperiodicCrossCorr2D B B τ₁ τ₂ = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  obtain ⟨hzm1, hzm1', hzm2, hzm2', hzm3⟩ :=
    aperiodicCrossCorr2D_pos_shifts_zero A B τ₁ (τ₂ := τ₂) (by omega)
  rw [hz0, hz0', hzm1, hzm1', hzm2, hzm2', hzm3]
  ring

/-- Column-band `s₂ ≤ τ₂ < 2 * s₂` autocorrelation formula (Eqs. 327–328 in ``). -/
theorem aperiodicAutoCorr2D_arrayHorizZCZLeft_band1 {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂_lo : (s₂ : ℤ) ≤ τ₂) (hτ₂_hi : τ₂ < 2 * (s₂ : ℤ)) :
    Matrix.aperiodicAutoCorr2D (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) τ₁ τ₂ =
      (x₁ * x₂ + x₃ * x₄) * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) +
        x₂ * x₃ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) +
        x₁ * x₃ * star (Matrix.aperiodicAutoCorr2D A (-τ₁) (2 * s₂ - τ₂)) +
        x₂ * x₄ * star (Matrix.aperiodicAutoCorr2D B (-τ₁) (2 * s₂ - τ₂)) := by
  rw [aperiodicAutoCorr2D_arrayHorizZCZLeft_of_ge A B hx₁ hx₂ hx₃ hx₄ τ₁ hτ₂_lo]
  have hz3 : Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - 3 * s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonpos (by omega)]; omega)
  have hnegA : Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ - 2 * s₂) =
      star (Matrix.aperiodicAutoCorr2D A (-τ₁) (2 * s₂ - τ₂)) := by
    have h1 := Matrix.aperiodicAutoCorr2D_neg A (-τ₁) (2 * s₂ - τ₂)
    have h2 : -(-τ₁) = τ₁ := neg_neg τ₁
    have h3 : -(2 * s₂ - τ₂) = τ₂ - 2 * s₂ := by ring
    rw [h2, h3, Matrix.aperiodicAutoCorr2D_apply] at h1
    exact h1
  have hnegB : Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ - 2 * s₂) =
      star (Matrix.aperiodicAutoCorr2D B (-τ₁) (2 * s₂ - τ₂)) := by
    have h1 := Matrix.aperiodicAutoCorr2D_neg B (-τ₁) (2 * s₂ - τ₂)
    have h2 : -(-τ₁) = τ₁ := neg_neg τ₁
    have h3 : -(2 * s₂ - τ₂) = τ₂ - 2 * s₂ := by ring
    rw [h2, h3, Matrix.aperiodicAutoCorr2D_apply] at h1
    exact h1
  rw [hz3, hnegA, hnegB]
  ring

/-- Column-band `2 * s₂ ≤ τ₂ < 3 * s₂` autocorrelation formula (Eqs. 341–342 in ``). -/
theorem aperiodicAutoCorr2D_arrayHorizZCZLeft_band2 {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂_lo : 2 * (s₂ : ℤ) ≤ τ₂) (hτ₂_hi : τ₂ < 3 * (s₂ : ℤ)) :
    Matrix.aperiodicAutoCorr2D (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) τ₁ τ₂ =
      x₁ * x₃ * Matrix.aperiodicAutoCorr2D A τ₁ (τ₂ - 2 * s₂) +
        x₂ * x₄ * Matrix.aperiodicAutoCorr2D B τ₁ (τ₂ - 2 * s₂) +
        x₁ * x₄ * star (Matrix.aperiodicCrossCorr2D B A (-τ₁) (3 * s₂ - τ₂)) := by
  rw [aperiodicAutoCorr2D_arrayHorizZCZLeft_of_ge A B hx₁ hx₂ hx₃ hx₄ τ₁ (by omega)]
  have hz1 : Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  have hz1' : Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  have hnegAB : Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - 3 * s₂) =
      star (Matrix.aperiodicCrossCorr2D B A (-τ₁) (3 * s₂ - τ₂)) := by
    have h1 := Matrix.aperiodicCrossCorr2D_neg A B (-τ₁) (3 * s₂ - τ₂)
    have h2 : -(-τ₁) = τ₁ := neg_neg τ₁
    have h3 : -(3 * s₂ - τ₂) = τ₂ - 3 * s₂ := by ring
    rw [h2, h3] at h1
    exact h1
  rw [hz1, hz1', hnegAB, Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply]
  ring

/-- Column-band `3 * s₂ ≤ τ₂` autocorrelation formula (Eqs. 354–355 in ``). -/
theorem aperiodicAutoCorr2D_arrayHorizZCZLeft_band3 {s₁ s₂ : ℕ}
    (A B : Matrix (Fin s₁) (Fin s₂) ℂ) {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂_lo : 3 * (s₂ : ℤ) ≤ τ₂) :
    Matrix.aperiodicAutoCorr2D (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) τ₁ τ₂ =
      x₁ * x₄ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - 3 * s₂) := by
  rw [aperiodicAutoCorr2D_arrayHorizZCZLeft_of_ge A B hx₁ hx₂ hx₃ hx₄ τ₁ (by omega)]
  have hz1 : Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  have hz1' : Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  have hz2 : Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ - 2 * s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  have hz2' : Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ - 2 * s₂) = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ (by
      rw [abs_of_nonneg (by omega)]; omega)
  rw [hz1, hz1', hz2, hz2']
  ring

end HorizBlockCorrelation

/-! ### Lemma 2 and Horizontal Mate Preservation -/

section LemmaTwo

private lemma IsBinarySign.prod_two_four_eq_neg {x₁ x₂ x₃ x₄ : ℂ}
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    x₂ * x₄ = -(x₁ * x₃) := by
  rw [isBinarySign_iff] at hx₁ hx₂ hx₃ hx₄
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
    rcases hx₃ with rfl | rfl <;> rcases hx₄ with rfl | rfl <;>
    simp_all

private lemma IsGolayArrayMate.crossCorr_swap_add_eq_zero {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicCrossCorr2D B A τ₁ τ₂ + Matrix.aperiodicCrossCorr2D D C τ₁ τ₂ = 0 := by
  have h1 := Matrix.aperiodicCrossCorr2D_neg B A (-τ₁) (-τ₂)
  have h2 := Matrix.aperiodicCrossCorr2D_neg D C (-τ₁) (-τ₂)
  rw [neg_neg, neg_neg] at h1 h2
  have hsum := congrArg star
    (IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero hMate (-τ₁) (-τ₂))
  rw [star_add, star_zero, ← h1, ← h2] at hsum
  exact hsum

/-- **Lemma 2** (``): Let `(A, B)` be a Golay complementary array pair of size
`s₁ × s₂` and `(C, D)` be a Golay array mate of `(A, B)`. For any binary signs
`x₁, x₂, x₃, x₄ ∈ {+1, -1}` satisfying `x₁ * x₂ + x₃ * x₄ = 0`, the horizontal `s₁ × 4s₂`
arrays `P = [x₁ A, x₂ B, x₃ A, x₄ B]` and `Q = [x₁ C, x₂ D, x₃ C, x₄ D]` form a Golay
complementary array pair of size `s₁ × (4 * s₂)`. -/
theorem isGolayComplementaryArrayPair_arrayHorizZCZ {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsGolayComplementaryArrayPair
      (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄)
      (arrayHorizZCZRight C D x₁ x₂ x₃ x₄) := by
  have hMate' := isGolayArrayMate_iff.mp hMate
  have hAB' := isGolayComplementaryArrayPair_iff.mp hMate'.1
  have hCD' := isGolayComplementaryArrayPair_iff.mp hMate'.2.1
  rw [arrayHorizZCZRight_def, isGolayComplementaryArrayPair_iff]
  refine ⟨isUnimodularArray_arrayHorizZCZLeft hAB'.1 hAB'.2.1 hx₁ hx₂ hx₃ hx₄,
    isUnimodularArray_arrayHorizZCZLeft hCD'.1 hCD'.2.1 hx₁ hx₂ hx₃ hx₄,
    fun τ₁ τ₂ hne ↦ ?_⟩
  rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
    aperiodicCrossCorr2D_arrayHorizZCZLeft A B A B x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄,
    aperiodicCrossCorr2D_arrayHorizZCZLeft C D C D x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄]
  have h24 : x₂ * x₄ = -(x₁ * x₃) := hx₁.prod_two_four_eq_neg hx₂ hx₃ hx₄ hortho
  have hsq1 := hx₁.mul_self
  have hsq2 := hx₂.mul_self
  have hsq3 := hx₃.mul_self
  have hsq4 := hx₄.mul_self
  have hlag0 :
      (x₁ * x₁ * Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ +
       x₂ * x₂ * Matrix.aperiodicCrossCorr2D B B τ₁ τ₂ +
       x₃ * x₃ * Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ +
       x₄ * x₄ * Matrix.aperiodicCrossCorr2D B B τ₁ τ₂) +
      (x₁ * x₁ * Matrix.aperiodicCrossCorr2D C C τ₁ τ₂ +
       x₂ * x₂ * Matrix.aperiodicCrossCorr2D D D τ₁ τ₂ +
       x₃ * x₃ * Matrix.aperiodicCrossCorr2D C C τ₁ τ₂ +
       x₄ * x₄ * Matrix.aperiodicCrossCorr2D D D τ₁ τ₂) = 0 := by
    have hAB := hAB'.2.2 τ₁ τ₂ hne
    have hCD := hCD'.2.2 τ₁ τ₂ hne
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply] at hAB hCD
    linear_combination (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D A A τ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D B B τ₁ τ₂ +
      (hsq1 + hsq3) * Matrix.aperiodicCrossCorr2D C C τ₁ τ₂ +
      (hsq2 + hsq4) * Matrix.aperiodicCrossCorr2D D D τ₁ τ₂ +
      2 * hAB + 2 * hCD
  have hlag1 :
      (x₁ * x₂ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) +
       x₂ * x₃ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ - s₂) +
       x₃ * x₄ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂)) +
      (x₁ * x₂ * Matrix.aperiodicCrossCorr2D C D τ₁ (τ₂ - s₂) +
       x₂ * x₃ * Matrix.aperiodicCrossCorr2D D C τ₁ (τ₂ - s₂) +
       x₃ * x₄ * Matrix.aperiodicCrossCorr2D C D τ₁ (τ₂ - s₂)) = 0 := by
    have hms := IsGolayArrayMate.crossCorr_swap_add_eq_zero hMate τ₁ (τ₂ - s₂)
    linear_combination hortho * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - s₂) +
      hortho * Matrix.aperiodicCrossCorr2D C D τ₁ (τ₂ - s₂) +
      x₂ * x₃ * hms
  have hlag2 :
      (x₁ * x₃ * Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ - 2 * s₂) +
       x₂ * x₄ * Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ - 2 * s₂)) +
      (x₁ * x₃ * Matrix.aperiodicCrossCorr2D C C τ₁ (τ₂ - 2 * s₂) +
       x₂ * x₄ * Matrix.aperiodicCrossCorr2D D D τ₁ (τ₂ - 2 * s₂)) = 0 := by
    have hCB := IsGolayArrayMate.aperiodicAutoCorr2D_left_eq hMate τ₁ (τ₂ - 2 * s₂)
    have hDA := IsGolayArrayMate.aperiodicAutoCorr2D_right_eq hMate τ₁ (τ₂ - 2 * s₂)
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply] at hCB hDA
    linear_combination (Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ - 2 * s₂) +
        Matrix.aperiodicCrossCorr2D D D τ₁ (τ₂ - 2 * s₂)) * h24 +
      x₁ * x₃ * hCB - x₁ * x₃ * hDA
  have hlag3 :
      x₁ * x₄ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ - 3 * s₂) +
      x₁ * x₄ * Matrix.aperiodicCrossCorr2D C D τ₁ (τ₂ - 3 * s₂) = 0 := by
    have hm := IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero hMate τ₁ (τ₂ - 3 * s₂)
    linear_combination x₁ * x₄ * hm
  have hlagm1 :
      (x₂ * x₁ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + s₂) +
       x₃ * x₂ * Matrix.aperiodicCrossCorr2D A B τ₁ (τ₂ + s₂) +
       x₄ * x₃ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + s₂)) +
      (x₂ * x₁ * Matrix.aperiodicCrossCorr2D D C τ₁ (τ₂ + s₂) +
       x₃ * x₂ * Matrix.aperiodicCrossCorr2D C D τ₁ (τ₂ + s₂) +
       x₄ * x₃ * Matrix.aperiodicCrossCorr2D D C τ₁ (τ₂ + s₂)) = 0 := by
    have hm := IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero hMate τ₁ (τ₂ + s₂)
    linear_combination hortho * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + s₂) +
      hortho * Matrix.aperiodicCrossCorr2D D C τ₁ (τ₂ + s₂) +
      x₃ * x₂ * hm
  have hlagm2 :
      (x₃ * x₁ * Matrix.aperiodicCrossCorr2D A A τ₁ (τ₂ + 2 * s₂) +
       x₄ * x₂ * Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ + 2 * s₂)) +
      (x₃ * x₁ * Matrix.aperiodicCrossCorr2D C C τ₁ (τ₂ + 2 * s₂) +
       x₄ * x₂ * Matrix.aperiodicCrossCorr2D D D τ₁ (τ₂ + 2 * s₂)) = 0 := by
    have hCB := IsGolayArrayMate.aperiodicAutoCorr2D_left_eq hMate τ₁ (τ₂ + 2 * s₂)
    have hDA := IsGolayArrayMate.aperiodicAutoCorr2D_right_eq hMate τ₁ (τ₂ + 2 * s₂)
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply] at hCB hDA
    linear_combination (Matrix.aperiodicCrossCorr2D B B τ₁ (τ₂ + 2 * s₂) +
        Matrix.aperiodicCrossCorr2D D D τ₁ (τ₂ + 2 * s₂)) * h24 +
      x₃ * x₁ * hCB - x₃ * x₁ * hDA
  have hlagm3 :
      x₄ * x₁ * Matrix.aperiodicCrossCorr2D B A τ₁ (τ₂ + 3 * s₂) +
      x₄ * x₁ * Matrix.aperiodicCrossCorr2D D C τ₁ (τ₂ + 3 * s₂) = 0 := by
    have hms := IsGolayArrayMate.crossCorr_swap_add_eq_zero hMate τ₁ (τ₂ + 3 * s₂)
    linear_combination x₄ * x₁ * hms
  linear_combination hlag0 + hlag1 + hlag2 + hlag3 + hlagm1 + hlagm2 + hlagm3

/-- Canonical-mate specialization of Lemma 2 (``) using
`(C, D) = (overleftarrow{B^*}, -overleftarrow{A^*})`. -/
theorem isGolayComplementaryArrayPair_arrayHorizZCZ_reverseConj {s₁ s₂ : ℕ}
    {A B : Matrix (Fin s₁) (Fin s₂) ℂ} (hAB : IsGolayComplementaryArrayPair A B)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsGolayComplementaryArrayPair
      (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄)
      (arrayHorizZCZRight (arrayReverseConj B) (-arrayReverseConj A) x₁ x₂ x₃ x₄) :=
  isGolayComplementaryArrayPair_arrayHorizZCZ (isGolayArrayMate_reverseConj hAB)
    hx₁ hx₂ hx₃ hx₄ hortho

/-- The two horizontal `s₁ × 4s₂` GCAPs `[A, B, A, -B]` / `[C, D, C, -D]` and
`[A, B, -A, B]` / `[C, D, -C, D]` used as row-blocks in Construction 3 form a Golay array mate
pair whenever `(C, D)` is a Golay array mate of `(A, B)`. -/
theorem isGolayArrayMate_arrayHorizZCZ_blockPair {s₁ s₂ : ℕ}
    {A B C D : Matrix (Fin s₁) (Fin s₂) ℂ} (hMate : IsGolayArrayMate A B C D) :
    IsGolayArrayMate
      (arrayHorizZCZLeft A B 1 1 1 (-1))
      (arrayHorizZCZRight C D 1 1 1 (-1))
      (arrayHorizZCZLeft A B 1 1 (-1) 1)
      (arrayHorizZCZRight C D 1 1 (-1) 1) := by
  have h1 : IsBinarySign 1 := isBinarySign_one
  have hm1 : IsBinarySign (-1) := isBinarySign_neg_one
  have hMate' := isGolayArrayMate_iff.mp hMate
  rw [isGolayArrayMate_iff]
  refine ⟨isGolayComplementaryArrayPair_arrayHorizZCZ hMate h1 h1 h1 hm1 (by norm_num),
    isGolayComplementaryArrayPair_arrayHorizZCZ hMate h1 h1 hm1 h1 (by norm_num),
    fun τ₁ τ₂ ↦ ?_⟩
  rw [arrayHorizZCZRight_def, arrayHorizZCZRight_def,
    aperiodicCrossCorr2D_arrayHorizZCZLeft A B A B 1 1 1 (-1) h1 h1 hm1 h1,
    aperiodicCrossCorr2D_arrayHorizZCZLeft C D C D 1 1 1 (-1) h1 h1 hm1 h1]
  have hc1 := IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero hMate τ₁ (τ₂ - s₂)
  have hcs1 := IsGolayArrayMate.crossCorr_swap_add_eq_zero hMate τ₁ (τ₂ - s₂)
  have hc3 := IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero hMate τ₁ (τ₂ - 3 * s₂)
  have hcm1 := IsGolayArrayMate.aperiodicCrossCorr2D_add_eq_zero hMate τ₁ (τ₂ + s₂)
  have hcsm1 := IsGolayArrayMate.crossCorr_swap_add_eq_zero hMate τ₁ (τ₂ + s₂)
  have hcsm3 := IsGolayArrayMate.crossCorr_swap_add_eq_zero hMate τ₁ (τ₂ + 3 * s₂)
  have hCB2 := IsGolayArrayMate.aperiodicAutoCorr2D_left_eq hMate τ₁ (τ₂ - 2 * s₂)
  have hDA2 := IsGolayArrayMate.aperiodicAutoCorr2D_right_eq hMate τ₁ (τ₂ - 2 * s₂)
  have hCBm2 := IsGolayArrayMate.aperiodicAutoCorr2D_left_eq hMate τ₁ (τ₂ + 2 * s₂)
  have hDAm2 := IsGolayArrayMate.aperiodicAutoCorr2D_right_eq hMate τ₁ (τ₂ + 2 * s₂)
  rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply]
    at hCB2 hDA2 hCBm2 hDAm2
  linear_combination 2 * hc1 - hcs1 + hc3 + hcm1 + 2 * hcsm1 - hcsm3 -
    hCB2 + hDA2 + hCBm2 - hDAm2

end LemmaTwo

end Papers.arxiv_2108_05657
