module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2111_10825.Unary

import PaperLib.NumberTheory.QuadraticForm.HermiteFifteen
import PaperLib.NumberTheory.QuadraticForm.UniversalMixedSums
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.ClassGroup

/-!
# Preliminary Lemmas and Ideal-Class Engines

Section 2 (Lemmas 2.1, 2.2, 2.3), Section 4 (Lemma 4.1), and
ideal-class exhaustion engines for Jingbo Liu, *g-invariant on unary Hermitian lattices over
imaginary quadratic fields with class number 2 or 3* (`arXiv:2111.10825v3`), proved in Lean with
standard axioms:

- **Lemma 2.1**: coordinate divisibility conditions **(1.1)** (`d % 4 ≠ 3`) and
  **(1.2)** (`d % 4 = 3`) for any representation `σ : L^r → I_m` of `L^r = 𝔘 v^r` with
  `𝔘 = (k, s + t ω_d)`, together with the exact biconditional
  `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_orthonormal_iff`.
- **Lemma 2.2**: the minimal universal norm sum count
  `Papers.arxiv_2111_10825.minUniversalNormCount` (`m_d`) on `quadNormInt d` and on free unary
  lattices `L_1^r`, proving **(2.1)** (`d ∈ {1, 2, 3, 7, 11} → m_d = 2`), **(2.2)**
  (`d % 4 ≠ 3`: `5 ≤ d ≤ 7 → m_d = 3` and `8 ≤ d → m_d = 4`), and **(2.3)** (`d % 4 = 3`:
  `15 ≤ d ≤ 27 → m_d = 3` and `28 ≤ d → m_d = 4`).
- **Lemma 2.3**: every `L_I^r` with `k ∣ r` (`r > 0`) is represented by `I_{m_d}`
  via coordinate scaling `a_ℓ = k ã_ℓ`, `b_ℓ = k b̃_ℓ`.
- **Lemma 4.1**: explicit involution `(a, b) ↦ (a + b, -b)` giving an equivalence
  between representations of `L_2^r` and `L_3^r` in `I_m` (and hence membership in `𝔖_d(1)`) when
  `d % 4 = 3`, `𝔘_2 = (k, s + ω_d)`, and `𝔘_3 = (k, -(s + 1) + ω_d)` (`conjIdeal 𝔘_2`).
- **Ideal-class engines**: product verification `I * conjIdeal I = Ideal.span {k}`,
  non-principality criterion, and class-group exhaustion for class numbers `2` and `3`.

## Main declarations

- `Papers.arxiv_2111_10825.IsValidIdealCoord`,
  `Papers.arxiv_2111_10825.lemma_2_1_mod_four_ne_three`,
  `Papers.arxiv_2111_10825.lemma_2_1_mod_four_eq_three`,
  `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_orthonormal_iff`
- `Papers.arxiv_2111_10825.minUniversalNormCount`,
  `Papers.arxiv_2111_10825.minUniversalFreeRank`,
  `Papers.arxiv_2111_10825.minUniversalFreeRank_eq_minUniversalNormCount`,
  `Papers.arxiv_2111_10825.minUniversalNormCount_eq_two`,
  `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_ne_three_three`,
  `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_ne_three_four`,
  `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_eq_three_three`,
  `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_eq_three_four`
- `Papers.arxiv_2111_10825.exists_valid_norm_sum_of_dvd`,
  `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_of_dvd`
- `Papers.arxiv_2111_10825.conjIdeal_span_pair_eq_three`,
  `Papers.arxiv_2111_10825.isRepresentedBy_conjIdeal_iff_of_mod_four_eq_three`,
  `Papers.arxiv_2111_10825.isInUnaryRepSet_conjIdeal_iff_of_mod_four_eq_three`
- `Papers.arxiv_2111_10825.mul_conjIdeal_span_pair_eq`,
  `Papers.arxiv_2111_10825.not_isPrincipal_of_mul_conjIdeal_eq`,
  `Papers.arxiv_2111_10825.classGroup_cover_of_classNumber_eq_two`,
  `Papers.arxiv_2111_10825.classGroup_cover_of_classNumber_eq_three`

## Source correspondence

- `main.tex`:
  - Lemma 2.1 (lines 215–245): `Papers.arxiv_2111_10825.lemma_2_1_mod_four_ne_three`,
    `Papers.arxiv_2111_10825.lemma_2_1_mod_four_eq_three`,
    `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_orthonormal_iff`.
  - Lemma 2.2 (lines 248–314): `Papers.arxiv_2111_10825.minUniversalNormCount`,
    `Papers.arxiv_2111_10825.minUniversalFreeRank`,
    `Papers.arxiv_2111_10825.minUniversalFreeRank_eq_minUniversalNormCount`,
    `Papers.arxiv_2111_10825.minUniversalNormCount_eq_two`,
    `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_ne_three_three`,
    `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_ne_three_four`,
    `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_eq_three_three`,
    `Papers.arxiv_2111_10825.minUniversalNormCount_mod_four_eq_three_four`.
  - Lemma 2.3 (lines 317–329): `Papers.arxiv_2111_10825.exists_valid_norm_sum_of_dvd`,
    `Papers.arxiv_2111_10825.isRepresentedBy_modelUnaryLattice_of_dvd`.
  - Lemma 4.1 (lines 1232–1264): `Papers.arxiv_2111_10825.conjIdeal_span_pair_eq_three`,
    `Papers.arxiv_2111_10825.isRepresentedBy_conjIdeal_iff_of_mod_four_eq_three`,
    `Papers.arxiv_2111_10825.isInUnaryRepSet_conjIdeal_iff_of_mod_four_eq_three`.

## Formalization notes

None.
-/

public section
noncomputable section

open Module Submodule
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### 1. Lemma 2.1: Coordinate Congruence Conditions for `L^r → I_m` -/

section Lemma2_1

/-- Coordinate divisibility predicate from Lemma 2.1 (conditions **(1.1)** and
**(1.2)**) for `(a, b) ∈ ℤ × ℤ` with respect to an ideal `(k, s + t ω_d)`:
- when `d % 4 ≠ 3`: `k ∣ s * a - d * t * b` and `k ∣ t * a + s * b`;
- when `d % 4 = 3`: `k ∣ s * a - ((1 + d) / 4) * t * b` and `k ∣ t * a + (s + t) * b`. -/
def IsValidIdealCoord (d k : ℕ) (s t a b : ℤ) : Prop :=
  if d % 4 = 3 then
    (k : ℤ) ∣ s * a - ((1 + (d : ℤ)) / 4) * t * b ∧ (k : ℤ) ∣ t * a + (s + t) * b
  else
    (k : ℤ) ∣ s * a - (d : ℤ) * t * b ∧ (k : ℤ) ∣ t * a + s * b

/-- Definitional unfolding of `IsValidIdealCoord`. -/
theorem isValidIdealCoord_def (d k : ℕ) (s t a b : ℤ) :
    IsValidIdealCoord d k s t a b =
      if d % 4 = 3 then
        (k : ℤ) ∣ s * a - ((1 + (d : ℤ)) / 4) * t * b ∧ (k : ℤ) ∣ t * a + (s + t) * b
      else
        (k : ℤ) ∣ s * a - (d : ℤ) * t * b ∧ (k : ℤ) ∣ t * a + s * b := by
  rw [IsValidIdealCoord]

/-- Unfolding of `IsValidIdealCoord` when `d % 4 ≠ 3` (condition **(1.1)**). -/
theorem isValidIdealCoord_of_mod_four_ne_three {d k : ℕ} (hd4 : d % 4 ≠ 3) (s t a b : ℤ) :
    IsValidIdealCoord d k s t a b ↔
      (k : ℤ) ∣ s * a - (d : ℤ) * t * b ∧ (k : ℤ) ∣ t * a + s * b := by
  simp [IsValidIdealCoord, hd4]

/-- Unfolding of `IsValidIdealCoord` when `d % 4 = 3` (condition **(1.2)**). -/
theorem isValidIdealCoord_of_mod_four_eq_three {d k : ℕ} (hd4 : d % 4 = 3) (s t a b : ℤ) :
    IsValidIdealCoord d k s t a b ↔
      (k : ℤ) ∣ s * a - ((1 + (d : ℤ)) / 4) * t * b ∧ (k : ℤ) ∣ t * a + (s + t) * b := by
  simp [IsValidIdealCoord, hd4]

/-- Decidability of `IsValidIdealCoord d k s t a b`. -/
instance instDecidableIsValidIdealCoord (d k : ℕ) (s t a b : ℤ) :
    Decidable (IsValidIdealCoord d k s t a b) :=
  decidable_of_iff _ (isValidIdealCoord_def d k s t a b).symm.to_iff

/-- `(0, 0)` always satisfies `IsValidIdealCoord`. -/
@[simp]
theorem isValidIdealCoord_zero (d k : ℕ) (s t : ℤ) : IsValidIdealCoord d k s t 0 0 := by
  rw [IsValidIdealCoord]
  split_ifs <;> simp

/-- Scaling by `k` always satisfies `IsValidIdealCoord`: `(k * a, k * b)` is valid. -/
theorem isValidIdealCoord_mul_left (d k : ℕ) (s t a b : ℤ) :
    IsValidIdealCoord d k s t ((k : ℤ) * a) ((k : ℤ) * b) := by
  rw [IsValidIdealCoord]
  split_ifs
  · exact ⟨⟨s * a - ((1 + (d : ℤ)) / 4) * t * b, by ring⟩, ⟨t * a + (s + t) * b, by ring⟩⟩
  · exact ⟨⟨s * a - (d : ℤ) * t * b, by ring⟩, ⟨t * a + s * b, by ring⟩⟩

/-- Shifting `a` by a multiple of `k` preserves `IsValidIdealCoord`. -/
theorem isValidIdealCoord_add_k_mul {d k : ℕ} (s t x a b : ℤ) :
    IsValidIdealCoord d k s t ((k : ℤ) * x + a) b ↔ IsValidIdealCoord d k s t a b := by
  rw [IsValidIdealCoord, IsValidIdealCoord]
  split_ifs
  · exact and_congr
      (by
        rw [show s * ((k : ℤ) * x + a) - ((1 + (d : ℤ)) / 4) * t * b =
          (k : ℤ) * (s * x) + (s * a - ((1 + (d : ℤ)) / 4) * t * b) by ring]
        exact dvd_add_right ⟨s * x, rfl⟩)
      (by
        rw [show t * ((k : ℤ) * x + a) + (s + t) * b =
          (k : ℤ) * (t * x) + (t * a + (s + t) * b) by ring]
        exact dvd_add_right ⟨t * x, rfl⟩)
  · exact and_congr
      (by
        rw [show s * ((k : ℤ) * x + a) - (d : ℤ) * t * b =
          (k : ℤ) * (s * x) + (s * a - (d : ℤ) * t * b) by ring]
        exact dvd_add_right ⟨s * x, rfl⟩)
      (by
        rw [show t * ((k : ℤ) * x + a) + s * b =
          (k : ℤ) * (t * x) + (t * a + s * b) by ring]
        exact dvd_add_right ⟨t * x, rfl⟩)

/-- Divisibility equivalence `(k : 𝓞 E) ∣ mkInt hsf s t * mkInt hsf a b ↔ IsValidIdealCoord`. -/
theorem dvd_mkInt_mul_iff_isValidIdealCoord {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (k : ℕ) (s t a b : ℤ) :
    ((k : ℤ) : 𝓞 (ImagQuadField d)) ∣ mkInt hsf s t * mkInt hsf a b ↔
      IsValidIdealCoord d k s t a b := by
  by_cases hd4 : d % 4 = 3
  · rw [mkInt_mul_of_mod_four_eq_three hsf hd4, intCast_dvd_mkInt_iff,
      isValidIdealCoord_of_mod_four_eq_three hd4]
  · rw [mkInt_mul_of_mod_four_ne_three hsf hd4, intCast_dvd_mkInt_iff,
      isValidIdealCoord_of_mod_four_ne_three hd4]

private lemma algebraMap_rat_eq_cast' (d : ℕ) (q : ℚ) :
    algebraMap ℚ (ImagQuadField d) q = (q : ImagQuadField d) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
      smul_eq_mul, mul_one]; rfl
  · rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one,
      smul_eq_mul, mul_zero]; rfl

private lemma sigma_gen_mul_dvd {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {k r m : ℕ} (s t : ℤ)
    (σ : Representation (unarySpace d ((r : ℚ) / (k : ℚ)))
      (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
      (orthonormalSpace d m) (orthonormalLattice d m))
    (hk_lat : ((k : 𝓞 (ImagQuadField d)) : ImagQuadField d) ∈
      modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
    (a b : Fin m → ℤ)
    (hσk : ∀ ℓ : Fin m,
      (σ.toLinearMap ⟨((k : 𝓞 (ImagQuadField d)) : ImagQuadField d), hk_lat⟩).1 ℓ =
        (mkInt hsf (a ℓ) (b ℓ) : ImagQuadField d)) :
    ∀ ℓ : Fin m, IsValidIdealCoord d k s t (a ℓ) (b ℓ) := by
  intro ℓ
  let I := Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}
  let α : 𝓞 (ImagQuadField d) := mkInt hsf s t
  let k_elem : 𝓞 (ImagQuadField d) := k
  have hα_mem : α ∈ I := Ideal.subset_span (by simp [α])
  have hα_lat : (α : ImagQuadField d) ∈ modelUnaryLattice I :=
    mem_modelUnaryLattice_iff.mpr ⟨α, hα_mem, rfl⟩
  have hlin : k_elem • σ.toLinearMap ⟨(α : ImagQuadField d), hα_lat⟩ =
      α • σ.toLinearMap ⟨(k_elem : ImagQuadField d), hk_lat⟩ := by
    rw [← map_smul, ← map_smul]
    congr 1
    apply Subtype.ext
    change k_elem • (α : ImagQuadField d) = α • (k_elem : ImagQuadField d)
    rw [← algebraMap_smul (ImagQuadField d) k_elem, ← algebraMap_smul (ImagQuadField d) α,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have hℓ := congr_fun (congr_arg Subtype.val hlin) ℓ
  simp only [SetLike.val_smul, Pi.smul_apply] at hℓ
  rw [← algebraMap_smul (ImagQuadField d) k_elem, ← algebraMap_smul (ImagQuadField d) α,
    smul_eq_mul, smul_eq_mul, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap] at hℓ
  have hℓ' : (k_elem : ImagQuadField d) * (σ.toLinearMap ⟨(α : ImagQuadField d), hα_lat⟩).1 ℓ =
      (α : ImagQuadField d) * (mkInt hsf (a ℓ) (b ℓ) : ImagQuadField d) := by
    rw [← hσk ℓ]
    exact hℓ
  let z : 𝓞 (ImagQuadField d) :=
    ⟨(σ.toLinearMap ⟨(α : ImagQuadField d), hα_lat⟩).1 ℓ,
      mem_orthonormalLattice_iff.mp (σ.toLinearMap _).2 ℓ⟩
  have hdvd : ((k : ℤ) : 𝓞 (ImagQuadField d)) ∣ α * mkInt hsf (a ℓ) (b ℓ) := by
    refine ⟨z, NumberField.RingOfIntegers.coe_injective ?_⟩
    push_cast
    change (α : ImagQuadField d) * (mkInt hsf (a ℓ) (b ℓ) : ImagQuadField d) =
      (((k : ℤ) : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
        (σ.toLinearMap ⟨(α : ImagQuadField d), hα_lat⟩).1 ℓ
    simpa [k_elem] using hℓ'.symm
  exact (dvd_mkInt_mul_iff_isValidIdealCoord hsf k s t (a ℓ) (b ℓ)).mp hdvd

/-- **Lemma 2.1 (condition (1.1))**: when `d % 4 ≠ 3`, if `σ : L^r → I_m` is a
representation of `L^r = 𝔘 v^r` with `𝔘 = (k, s + t ω_d)` and
`σ(k v^r) = ∑ ℓ, (a ℓ + b ℓ ω_d) z_ℓ`, then `k ∣ s * a ℓ - d * t * b ℓ` and `k ∣ t * a ℓ + s * b ℓ`
for every `ℓ : Fin m`. -/
theorem lemma_2_1_mod_four_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 ≠ 3)
    {k r m : ℕ} (s t : ℤ)
    (σ : Representation (unarySpace d ((r : ℚ) / (k : ℚ)))
      (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
      (orthonormalSpace d m) (orthonormalLattice d m))
    (hk_lat : ((k : 𝓞 (ImagQuadField d)) : ImagQuadField d) ∈
      modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
    (a b : Fin m → ℤ)
    (hσk : ∀ ℓ : Fin m,
      (σ.toLinearMap ⟨((k : 𝓞 (ImagQuadField d)) : ImagQuadField d), hk_lat⟩).1 ℓ =
        (mkInt hsf (a ℓ) (b ℓ) : ImagQuadField d)) :
    ∀ ℓ : Fin m, (k : ℤ) ∣ s * a ℓ - (d : ℤ) * t * b ℓ ∧ (k : ℤ) ∣ t * a ℓ + s * b ℓ := fun ℓ ↦
  (isValidIdealCoord_of_mod_four_ne_three hd4 s t (a ℓ) (b ℓ)).mp
    (sigma_gen_mul_dvd hsf s t σ hk_lat a b hσk ℓ)

/-- **Lemma 2.1 (condition (1.2))**: when `d % 4 = 3`, if `σ : L^r → I_m` is a
representation of `L^r = 𝔘 v^r` with `𝔘 = (k, s + t ω_d)` and
`σ(k v^r) = ∑ ℓ, (a ℓ + b ℓ ω_d) z_ℓ`, then `k ∣ s * a ℓ - ((1 + d) / 4) * t * b ℓ` and
`k ∣ t * a ℓ + (s + t) * b ℓ` for every `ℓ : Fin m`. -/
theorem lemma_2_1_mod_four_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 = 3)
    {k r m : ℕ} (s t : ℤ)
    (σ : Representation (unarySpace d ((r : ℚ) / (k : ℚ)))
      (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
      (orthonormalSpace d m) (orthonormalLattice d m))
    (hk_lat : ((k : 𝓞 (ImagQuadField d)) : ImagQuadField d) ∈
      modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
    (a b : Fin m → ℤ)
    (hσk : ∀ ℓ : Fin m,
      (σ.toLinearMap ⟨((k : 𝓞 (ImagQuadField d)) : ImagQuadField d), hk_lat⟩).1 ℓ =
        (mkInt hsf (a ℓ) (b ℓ) : ImagQuadField d)) :
    ∀ ℓ : Fin m,
      (k : ℤ) ∣ s * a ℓ - ((1 + (d : ℤ)) / 4) * t * b ℓ ∧
        (k : ℤ) ∣ t * a ℓ + (s + t) * b ℓ := fun ℓ ↦
  (isValidIdealCoord_of_mod_four_eq_three hd4 s t (a ℓ) (b ℓ)).mp
    (sigma_gen_mul_dvd hsf s t σ hk_lat a b hσk ℓ)

/-- Biconditional reduction of `L_𝔘^r → I_m` (Section 2 lines 208 and 215–245): for
`𝔘 = Ideal.span {k, s + t ω_d}` with `k > 0` and `r > 0`, `modelUnaryLattice 𝔘` on
`unarySpace d (r / k)` is represented by `I_m` if and only if there exist `a, b : Fin m → ℤ`
satisfying `IsValidIdealCoord d k s t (a ℓ) (b ℓ)` for all `ℓ` and
`∑ ℓ, quadNormInt d (a ℓ) (b ℓ) = k * r`. -/
theorem isRepresentedBy_modelUnaryLattice_orthonormal_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {k r m : ℕ} (hk : 0 < k) (hr : 0 < r) (s t : ℤ) :
    IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ)))
      (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
      (orthonormalSpace d m) (orthonormalLattice d m) ↔
      ∃ a b : Fin m → ℤ,
        (∀ ℓ : Fin m, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ : Fin m, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  let I := Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}
  let k_elem : 𝓞 (ImagQuadField d) := k
  have hk_mem : k_elem ∈ I := Ideal.subset_span (by simp [k_elem])
  have hk_lat : (k_elem : ImagQuadField d) ∈ modelUnaryLattice I :=
    mem_modelUnaryLattice_iff.mpr ⟨k_elem, hk_mem, rfl⟩
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hkE : ((k : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · intro hrep
    obtain ⟨σ⟩ := (isRepresentedBy_iff _ _ _ _).mp hrep
    let y := (σ.toLinearMap ⟨(k_elem : ImagQuadField d), hk_lat⟩).1
    have hy :=
      mem_orthonormalLattice_iff.mp (σ.toLinearMap ⟨(k_elem : ImagQuadField d), hk_lat⟩).2
    choose a b hab using fun ℓ : Fin m ↦ exists_mkInt hsf ⟨y ℓ, hy ℓ⟩
    have hσk : ∀ ℓ : Fin m, y ℓ = (mkInt hsf (a ℓ) (b ℓ) : ImagQuadField d) := fun ℓ ↦
      (congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) (hab ℓ)).symm
    refine ⟨a, b, sigma_gen_mul_dvd hsf s t σ hk_lat a b hσk, ?_⟩
    have hform := σ.map_form ⟨(k_elem : ImagQuadField d), hk_lat⟩
      ⟨(k_elem : ImagQuadField d), hk_lat⟩
    have hdiag_lhs : (unarySpace d ((r : ℚ) / (k : ℚ))).diagRat (k_elem : ImagQuadField d) =
        (k : ℚ) * (r : ℚ) := by
      have hk_coe : (k_elem : ImagQuadField d) = (k : ImagQuadField d) := by simp [k_elem]
      rw [hk_coe, unarySpace_diagRat_apply]
      have hnorm_k : QuadraticAlgebra.norm (k : ImagQuadField d) = (k : ℚ) ^ 2 := by
        rw [QuadraticAlgebra.norm_def]; simp [pow_two]
      rw [hnorm_k]
      field_simp [hkQ]
    have hdiag_rhs : (orthonormalSpace d m).diagRat y =
        ∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ) := by
      rw [orthonormalSpace_diagRat_apply]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hσk ℓ, norm_coe_mkInt]
    have heqE : algebraMap ℚ (ImagQuadField d)
          ((unarySpace d ((r : ℚ) / (k : ℚ))).diagRat (k_elem : ImagQuadField d)) =
        algebraMap ℚ (ImagQuadField d) ((orthonormalSpace d m).diagRat y) := by
      rw [HermitianSpace.algebraMap_diagRat, HermitianSpace.algebraMap_diagRat]
      exact hform
    have heqQ : (unarySpace d ((r : ℚ) / (k : ℚ))).diagRat (k_elem : ImagQuadField d) =
        (orthonormalSpace d m).diagRat y := by
      have hre := congr_arg QuadraticAlgebra.re heqE
      simpa only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.re_one, smul_eq_mul, mul_one] using hre
    rw [hdiag_lhs, hdiag_rhs] at heqQ
    exact_mod_cast heqQ.symm
  · rintro ⟨a, b, hvalid, hsum⟩
    let γ : Fin m → 𝓞 (ImagQuadField d) := fun ℓ ↦ mkInt hsf (a ℓ) (b ℓ)
    let f : ImagQuadField d →ₗ[𝓞 (ImagQuadField d)] (Fin m → ImagQuadField d) :=
      { toFun x ℓ := x * ((k : ℚ) : ImagQuadField d)⁻¹ * (γ ℓ : ImagQuadField d)
        map_add' x y := funext fun ℓ ↦ by simp only [Pi.add_apply]; ring
        map_smul' c x := funext fun ℓ ↦ by
          simp [← algebraMap_smul (ImagQuadField d), smul_eq_mul, mul_assoc] }
    have hf_mem : ∀ x ∈ modelUnaryLattice I, f x ∈ orthonormalLattice d m := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_modelUnaryLattice_iff.mp hx
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
      rw [mem_orthonormalLattice_iff]
      intro ℓ
      obtain ⟨qℓ, hqℓ⟩ := (dvd_mkInt_mul_iff_isValidIdealCoord hsf k s t (a ℓ) (b ℓ)).mpr
        (hvalid ℓ)
      let wℓ : 𝓞 (ImagQuadField d) := u * γ ℓ + v * qℓ
      have hval : f (z : ImagQuadField d) ℓ = (wℓ : ImagQuadField d) := by
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        have hzγ : z * γ ℓ = k_elem * wℓ := by
          rw [← huv]
          calc
            (u * (k : 𝓞 (ImagQuadField d)) + v * mkInt hsf s t) * γ ℓ
              = u * (k : 𝓞 (ImagQuadField d)) * γ ℓ + v * (mkInt hsf s t * γ ℓ) := by ring
            _ = u * k_elem * γ ℓ + v * (((k : ℤ) : 𝓞 (ImagQuadField d)) * qℓ) := by
                rw [hqℓ]
            _ = k_elem * wℓ := by simp [k_elem, wℓ]; ring
        have hzγE : (z : ImagQuadField d) * (γ ℓ : ImagQuadField d) =
            ((k : ℚ) : ImagQuadField d) * (wℓ : ImagQuadField d) := by
          have h1 := congr_arg (fun e : 𝓞 (ImagQuadField d) ↦ (e : ImagQuadField d)) hzγ
          simpa [k_elem] using h1
        calc
          (z : ImagQuadField d) * ((k : ℚ) : ImagQuadField d)⁻¹ * (γ ℓ : ImagQuadField d)
            = ((z : ImagQuadField d) * (γ ℓ : ImagQuadField d)) *
                ((k : ℚ) : ImagQuadField d)⁻¹ := by ring
          _ = ((k : ℚ) : ImagQuadField d) * (wℓ : ImagQuadField d) *
                ((k : ℚ) : ImagQuadField d)⁻¹ := by rw [hzγE]
          _ = (wℓ : ImagQuadField d) := by
              rw [mul_right_comm, mul_inv_cancel₀ hkE, one_mul]
      rw [hval]
      exact wℓ.isIntegral_coe
    refine (isRepresentedBy_iff _ _ _ _).mpr ⟨{
      toLinearMap := f.restrict hf_mem
      injective := fun x y hxy ↦ Subtype.ext <| by
        have hex_ne : ∃ ℓ : Fin m, (γ ℓ : ImagQuadField d) ≠ 0 := by
          by_contra! hall
          have h0 : (∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ)) = 0 := by
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            rw [← norm_coe_mkInt hsf, hall ℓ, QuadraticAlgebra.norm_zero]
          have hkr_pos : (0 : ℤ) < (k : ℤ) * (r : ℤ) :=
            mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hr)
          have hsumQ :
              (∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ)) = ((k : ℤ) * (r : ℤ) : ℚ) := by
            exact_mod_cast hsum
          rw [h0] at hsumQ
          have hkr0 : (k : ℤ) * (r : ℤ) = 0 := by exact_mod_cast hsumQ.symm
          omega
        obtain ⟨ℓ₀, hℓ₀⟩ := hex_ne
        have hdiff : (x.1 - y.1) * (((k : ℚ) : ImagQuadField d)⁻¹ * (γ ℓ₀ : ImagQuadField d)) =
            0 := by
          have h := congr_fun (congr_arg Subtype.val hxy) ℓ₀
          dsimp only [LinearMap.restrict_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
          linear_combination h
        have hne : ((k : ℚ) : ImagQuadField d)⁻¹ * (γ ℓ₀ : ImagQuadField d) ≠ 0 :=
          mul_ne_zero (inv_ne_zero hkE) hℓ₀
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
      map_form := fun x y ↦ by
        rw [unarySpace_form_apply, orthonormalSpace_form_apply]
        dsimp only [LinearMap.restrict_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
        have hstar_kinv : star (((k : ℚ) : ImagQuadField d)⁻¹) =
            ((k : ℚ) : ImagQuadField d)⁻¹ := by
          rw [star_inv₀]
          congr 1
          refine QuadraticAlgebra.ext ?_ ?_ <;> simp
        have hsum_pull : ∑ ℓ : Fin m,
            (x.1 * ((k : ℚ) : ImagQuadField d)⁻¹ * (γ ℓ : ImagQuadField d)) *
              star (y.1 * ((k : ℚ) : ImagQuadField d)⁻¹ * (γ ℓ : ImagQuadField d)) =
            x.1 * star y.1 * (((k : ℚ) : ImagQuadField d)⁻¹ ^ 2 *
              ∑ ℓ : Fin m, (γ ℓ : ImagQuadField d) * star (γ ℓ : ImagQuadField d)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [star_mul', star_mul', hstar_kinv]
          ring
        rw [hsum_pull]
        have hγ_sum : ∑ ℓ : Fin m, (γ ℓ : ImagQuadField d) * star (γ ℓ : ImagQuadField d) =
            ((k : ℚ) * (r : ℚ) : ImagQuadField d) := by
          calc
            ∑ ℓ : Fin m, (γ ℓ : ImagQuadField d) * star (γ ℓ : ImagQuadField d)
              = ∑ ℓ : Fin m,
                  algebraMap ℚ (ImagQuadField d)
                    (QuadraticAlgebra.norm (γ ℓ : ImagQuadField d)) := by
                refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
                rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
            _ = algebraMap ℚ (ImagQuadField d)
                  (∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ)) := by
                rw [← map_sum]
                congr 1
                exact Finset.sum_congr rfl fun ℓ _ ↦ norm_coe_mkInt hsf (a ℓ) (b ℓ)
            _ = algebraMap ℚ (ImagQuadField d) ((k : ℚ) * (r : ℚ)) := by
                congr 1
                exact_mod_cast hsum
            _ = (((k : ℚ) * (r : ℚ) : ℚ) : ImagQuadField d) :=
                algebraMap_rat_eq_cast' d ((k : ℚ) * (r : ℚ))
            _ = ((k : ℚ) * (r : ℚ) : ImagQuadField d) := by push_cast; rfl
        rw [hγ_sum]
        have hcancel : (((r : ℚ) / (k : ℚ) : ℚ) : ImagQuadField d) =
            ((k : ℚ) : ImagQuadField d)⁻¹ ^ 2 * ((k : ℚ) * (r : ℚ) : ImagQuadField d) := by
          push_cast
          field_simp [hkE]
        rw [hcancel]
        ring }⟩

end Lemma2_1

/-! ### 2. Lemma 2.2: Minimal Universal Norm Count `m_d` -/

section Lemma2_2

/-- Predicate that sums of `m` values of `quadNormInt d` represent all positive integers. -/
def IsUniversalNormCount (d m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ n : ℕ, 0 < n →
    ∃ a b : Fin m → ℤ, (∑ ℓ : Fin m, quadNormInt d (a ℓ) (b ℓ)) = (n : ℤ)

/-- `4` is always a universal norm count for `quadNormInt d` by Lagrange's four-square theorem. -/
theorem isUniversalNormCount_four (d : ℕ) : IsUniversalNormCount d 4 := by
  refine ⟨by decide, fun n _ ↦ ?_⟩
  obtain ⟨x, y, z, w, h4⟩ := Nat.sum_four_squares n
  refine ⟨![(x : ℤ), (y : ℤ), (z : ℤ), (w : ℤ)], ![0, 0, 0, 0], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    quadNormInt_intCast_zero]
  exact_mod_cast h4

/-- The smallest positive integer `m_d` such that sums of `m_d` norms `quadNormInt d` represent
all positive integers (Lemma 2.2). -/
def minUniversalNormCount (d : ℕ) : ℕ :=
  sInf {m : ℕ | IsUniversalNormCount d m}

/-- `minUniversalNormCount d` itself satisfies `IsUniversalNormCount d`. -/
theorem isUniversalNormCount_minUniversalNormCount (d : ℕ) :
    IsUniversalNormCount d (minUniversalNormCount d) := by
  rw [minUniversalNormCount]
  exact Nat.sInf_mem (s := {m : ℕ | IsUniversalNormCount d m}) ⟨4, isUniversalNormCount_four d⟩

/-- Exact characterization of `minUniversalNormCount d = m`. -/
theorem minUniversalNormCount_eq_iff {d m : ℕ}
    (huni : IsUniversalNormCount d m)
    (hmin : ∀ m' : ℕ, 1 ≤ m' → m' < m → ¬ IsUniversalNormCount d m') :
    minUniversalNormCount d = m := by
  rw [minUniversalNormCount]
  apply le_antisymm
  · exact Nat.sInf_le huni
  · refine le_csInf ⟨m, huni⟩ fun m' hm' ↦ ?_
    by_contra! hlt
    exact hmin m' hm'.1 hlt hm'

/-- Geometric counterpart of `m_d`: the smallest positive integer `m` such that `I_m` represents
every free positive-definite unary Hermitian lattice `L_1^r` (`r > 0`) over
`𝓞 (ImagQuadField d)`. -/
def minUniversalFreeRank (d : ℕ) [NeZero d] : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ r : ℕ, 0 < r →
    IsRepresentedBy (unarySpace d (r : ℚ)) (modelUnaryLattice 1)
      (orthonormalSpace d m) (orthonormalLattice d m)}

/-- For squarefree `d > 0`, the geometric minimal rank `minUniversalFreeRank d` agrees with
`minUniversalNormCount d` (Section 2 lines 184 and 250). -/
theorem minUniversalFreeRank_eq_minUniversalNormCount {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    minUniversalFreeRank d = minUniversalNormCount d := by
  rw [minUniversalFreeRank, minUniversalNormCount]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, IsUniversalNormCount]
  refine and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ ?_
  rw [isRepresentedBy_modelUnaryLattice_one_iff hr]
  constructor
  · rintro ⟨γ, hγ⟩
    choose a b hab using fun ℓ : Fin m ↦ exists_mkInt hsf (γ ℓ)
    refine ⟨a, b, ?_⟩
    have hsumQ : (∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ)) = (r : ℚ) := by
      rw [← hγ]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← hab ℓ, norm_coe_mkInt]
    exact_mod_cast hsumQ
  · rintro ⟨a, b, hab⟩
    refine ⟨fun ℓ ↦ mkInt hsf (a ℓ) (b ℓ), ?_⟩
    have hsumQ : (∑ ℓ : Fin m,
        QuadraticAlgebra.norm ((mkInt hsf (a ℓ) (b ℓ) : 𝓞 (ImagQuadField d)) : ImagQuadField d)) =
        ∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ) :=
      Finset.sum_congr rfl fun ℓ _ ↦ norm_coe_mkInt hsf (a ℓ) (b ℓ)
    rw [hsumQ]
    exact_mod_cast hab

private lemma eq_sq_when_quadNormInt_le {d : ℕ} {a b : ℤ} {M : ℤ}
    (h1 : quadNormInt d a b ≤ M) (hd : M < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    b = 0 ∧ quadNormInt d a b = a ^ 2 := by
  have hb0 : b = 0 := by
    by_contra hbne
    have hpos_abs : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hbne
    have hb2_nat : 1 ≤ b.natAbs ^ 2 := by nlinarith
    have hb2 : 1 ≤ b ^ 2 := by
      have : ((1 : ℕ) : ℤ) ≤ ((b.natAbs ^ 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hb2_nat
      simpa [Int.natAbs_sq] using this
    have h4 := four_mul_quadNormInt d a b
    split_ifs at h4 hd with hd4
    · have hdiv : (4 : ℤ) ∣ 1 + (d : ℤ) := by omega
      have hmul := Int.mul_ediv_cancel' hdiv
      have h4d : 4 * M < (d : ℤ) := by omega
      have h0 : 0 ≤ (2 * a + b) ^ 2 := sq_nonneg _
      nlinarith
    · have h0 : 0 ≤ 4 * a ^ 2 := mul_nonneg (by decide) (sq_nonneg _)
      nlinarith
  exact ⟨hb0, by rw [hb0, quadNormInt_intCast_zero]⟩

private lemma int_natAbs_lt_of_sq_le (t : ℤ) {N B : ℕ} (ht : t ^ 2 ≤ (N : ℤ))
    (hNB : N < B ^ 2) : t.natAbs < B := by
  by_contra! hge
  have h1 : (B : ℤ) ≤ (t.natAbs : ℤ) := Int.ofNat_le.mpr hge
  have h2 : (B : ℤ) ^ 2 ≤ (t.natAbs : ℤ) ^ 2 := by
    have h0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
    nlinarith
  rw [Int.natAbs_sq] at h2
  have h3 : (N : ℤ) < (B : ℤ) ^ 2 := by exact_mod_cast hNB
  omega

private lemma not_exists_sum_two_squares_three :
    ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 3 := by
  rintro ⟨x, y, h⟩
  have hx := int_natAbs_lt_of_sq_le x (N := 3) (B := 3)
    (by norm_num; nlinarith [sq_nonneg y]) (by decide)
  have hy := int_natAbs_lt_of_sq_le y (N := 3) (B := 3)
    (by norm_num; nlinarith [sq_nonneg x]) (by decide)
  have hnat : x.natAbs ^ 2 + y.natAbs ^ 2 = 3 := by
    have hZ : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = (3 : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]; exact h
    exact_mod_cast hZ
  have hdec : ∀ a ∈ Finset.range 3, ∀ b ∈ Finset.range 3, a ^ 2 + b ^ 2 ≠ 3 := by decide
  exact hdec x.natAbs (Finset.mem_range.mpr hx) y.natAbs (Finset.mem_range.mpr hy) hnat

private lemma not_exists_sum_three_squares_seven :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 7 := by
  rintro ⟨x, y, z, h⟩
  have hx := int_natAbs_lt_of_sq_le x (N := 7) (B := 4)
    (by norm_num; nlinarith [sq_nonneg y, sq_nonneg z]) (by decide)
  have hy := int_natAbs_lt_of_sq_le y (N := 7) (B := 4)
    (by norm_num; nlinarith [sq_nonneg x, sq_nonneg z]) (by decide)
  have hz := int_natAbs_lt_of_sq_le z (N := 7) (B := 4)
    (by norm_num; nlinarith [sq_nonneg x, sq_nonneg y]) (by decide)
  have hnat : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = 7 := by
    have hZ : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = (7 : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]; exact h
    exact_mod_cast hZ
  have hdec : ∀ a ∈ Finset.range 4, ∀ b ∈ Finset.range 4, ∀ c ∈ Finset.range 4,
      a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  exact hdec x.natAbs (Finset.mem_range.mpr hx) y.natAbs (Finset.mem_range.mpr hy)
    z.natAbs (Finset.mem_range.mpr hz) hnat

private lemma not_exists_quadNormInt_two_eq_five :
    ¬ ∃ a b : ℤ, quadNormInt 2 a b = 5 := by
  rintro ⟨a, b, hab⟩
  rw [quadNormInt_of_mod_four_ne_three (by decide)] at hab
  have hab' : a ^ 2 + 2 * b ^ 2 = 5 := by norm_num at hab; exact hab
  have ha := int_natAbs_lt_of_sq_le a (N := 5) (B := 4)
    (by norm_num; nlinarith [sq_nonneg b]) (by decide)
  have hb := int_natAbs_lt_of_sq_le b (N := 5) (B := 3)
    (by norm_num; nlinarith [sq_nonneg a]) (by decide)
  have hnat : a.natAbs ^ 2 + 2 * b.natAbs ^ 2 = 5 := by
    have hZ : ((a.natAbs ^ 2 + 2 * b.natAbs ^ 2 : ℕ) : ℤ) = (5 : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
      exact hab'
    exact_mod_cast hZ
  have hdec : ∀ x ∈ Finset.range 4, ∀ y ∈ Finset.range 3, x ^ 2 + 2 * y ^ 2 ≠ 5 := by decide
  exact hdec a.natAbs (Finset.mem_range.mpr ha) b.natAbs (Finset.mem_range.mpr hb) hnat

private lemma not_exists_quadNormInt_three_eq_two :
    ¬ ∃ a b : ℤ, quadNormInt 3 a b = 2 := by
  rintro ⟨a, b, hab⟩
  have h4 := four_mul_quadNormInt 3 a b
  rw [hab] at h4
  simp only [show (3 : ℕ) % 4 = 3 from rfl, ↓reduceIte] at h4
  have h4' : (2 * a + b) ^ 2 + 3 * b ^ 2 = 8 := by norm_num at h4; exact h4.symm
  have ha := int_natAbs_lt_of_sq_le (2 * a + b) (N := 8) (B := 4)
    (by norm_num; nlinarith [sq_nonneg b]) (by decide)
  have hb := int_natAbs_lt_of_sq_le b (N := 8) (B := 3)
    (by norm_num; nlinarith [sq_nonneg (2 * a + b)]) (by decide)
  have hnat : (2 * a + b).natAbs ^ 2 + 3 * b.natAbs ^ 2 = 8 := by
    have hZ : (((2 * a + b).natAbs ^ 2 + 3 * b.natAbs ^ 2 : ℕ) : ℤ) = (8 : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
      exact h4'
    exact_mod_cast hZ
  have hdec : ∀ x ∈ Finset.range 4, ∀ y ∈ Finset.range 3, x ^ 2 + 3 * y ^ 2 ≠ 8 := by decide
  exact hdec (2 * a + b).natAbs (Finset.mem_range.mpr ha) b.natAbs (Finset.mem_range.mpr hb) hnat

private lemma not_exists_quadNormInt_seven_eq_three :
    ¬ ∃ a b : ℤ, quadNormInt 7 a b = 3 := by
  rintro ⟨a, b, hab⟩
  have h4 := four_mul_quadNormInt 7 a b
  rw [hab] at h4
  simp only [show (7 : ℕ) % 4 = 3 from rfl, ↓reduceIte] at h4
  have h4' : (2 * a + b) ^ 2 + 7 * b ^ 2 = 12 := by norm_num at h4; exact h4.symm
  have ha := int_natAbs_lt_of_sq_le (2 * a + b) (N := 12) (B := 4)
    (by norm_num; nlinarith [sq_nonneg b]) (by decide)
  have hb := int_natAbs_lt_of_sq_le b (N := 12) (B := 4)
    (by norm_num; nlinarith [sq_nonneg (2 * a + b)]) (by decide)
  have hnat : (2 * a + b).natAbs ^ 2 + 7 * b.natAbs ^ 2 = 12 := by
    have hZ : (((2 * a + b).natAbs ^ 2 + 7 * b.natAbs ^ 2 : ℕ) : ℤ) = (12 : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
      exact h4'
    exact_mod_cast hZ
  have hdec : ∀ x ∈ Finset.range 4, ∀ y ∈ Finset.range 4, x ^ 2 + 7 * y ^ 2 ≠ 12 := by decide
  exact hdec (2 * a + b).natAbs (Finset.mem_range.mpr ha) b.natAbs (Finset.mem_range.mpr hb) hnat

private lemma not_isUniversalNormCount_one (d : ℕ) [NeZero d] :
    ¬ IsUniversalNormCount d 1 := by
  intro ⟨_, h⟩
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨a, b, hab⟩ := h 3 (by decide)
    simp only [Fin.sum_univ_one, quadNormInt_of_mod_four_ne_three (by decide : 1 % 4 ≠ 3),
      Nat.cast_one, one_mul] at hab
    exact not_exists_sum_two_squares_three ⟨a 0, b 0, by simpa using hab⟩
  · by_cases hd2 : d = 2
    · subst hd2
      obtain ⟨a, b, hab⟩ := h 5 (by decide)
      simp only [Fin.sum_univ_one] at hab
      exact not_exists_quadNormInt_two_eq_five ⟨a 0, b 0, by simpa using hab⟩
    · by_cases hd3 : d = 3
      · subst hd3
        obtain ⟨a, b, hab⟩ := h 2 (by decide)
        simp only [Fin.sum_univ_one] at hab
        exact not_exists_quadNormInt_three_eq_two ⟨a 0, b 0, by simpa using hab⟩
      · by_cases hd7 : d = 7
        · subst hd7
          obtain ⟨a, b, hab⟩ := h 3 (by decide)
          simp only [Fin.sum_univ_one] at hab
          exact not_exists_quadNormInt_seven_eq_three ⟨a 0, b 0, by simpa using hab⟩
        · obtain ⟨a, b, hab⟩ := h 2 (by decide)
          simp only [Fin.sum_univ_one] at hab
          have hbig : (2 : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ) := by
            have hd_pos : 1 ≤ d := NeZero.pos d
            have hmod : d % 4 < 4 := Nat.mod_lt d (by decide)
            split_ifs with hd4 <;> omega
          have hle2 : quadNormInt d (a 0) (b 0) ≤ 2 := by rw [hab]; decide
          have hsq := (eq_sq_when_quadNormInt_le hle2 hbig).2
          rw [hsq] at hab
          have hnat : (a 0).natAbs ^ 2 = 2 := by
            have hZ : ((a 0).natAbs ^ 2 : ℕ) = (2 : ℤ) := by
              simp only [Nat.cast_pow, Int.natAbs_sq]; exact_mod_cast hab
            exact_mod_cast hZ
          have ha := int_natAbs_lt_of_sq_le (a 0) (N := 2) (B := 3) (by rw [hab]) (by decide)
          have hdec : ∀ x ∈ Finset.range 3, x ^ 2 ≠ 2 := by decide
          exact hdec (a 0).natAbs (Finset.mem_range.mpr ha) hnat

private lemma not_isUniversalNormCount_two_of_gt {d : ℕ}
    (hd : 3 < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    ¬ IsUniversalNormCount d 2 := by
  intro ⟨_, h⟩
  obtain ⟨a, b, hab⟩ := h 3 (by decide)
  rw [Fin.sum_univ_two] at hab
  have h0_nn := quadNormInt_nonneg d (a 0) (b 0)
  have h1_nn := quadNormInt_nonneg d (a 1) (b 1)
  have h0_le : quadNormInt d (a 0) (b 0) ≤ 3 := by omega
  have h1_le : quadNormInt d (a 1) (b 1) ≤ 3 := by omega
  have h0 := (eq_sq_when_quadNormInt_le h0_le hd).2
  have h1 := (eq_sq_when_quadNormInt_le h1_le hd).2
  rw [h0, h1] at hab
  exact not_exists_sum_two_squares_three ⟨a 0, a 1, by simpa using hab⟩

private lemma not_isUniversalNormCount_three_of_gt {d : ℕ}
    (hd : 7 < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    ¬ IsUniversalNormCount d 3 := by
  intro ⟨_, h⟩
  obtain ⟨a, b, hab⟩ := h 7 (by decide)
  rw [Fin.sum_univ_three] at hab
  have h0_nn := quadNormInt_nonneg d (a 0) (b 0)
  have h1_nn := quadNormInt_nonneg d (a 1) (b 1)
  have h2_nn := quadNormInt_nonneg d (a 2) (b 2)
  have h0_le : quadNormInt d (a 0) (b 0) ≤ 7 := by omega
  have h1_le : quadNormInt d (a 1) (b 1) ≤ 7 := by omega
  have h2_le : quadNormInt d (a 2) (b 2) ≤ 7 := by omega
  have h0 := (eq_sq_when_quadNormInt_le h0_le hd).2
  have h1 := (eq_sq_when_quadNormInt_le h1_le hd).2
  have h2 := (eq_sq_when_quadNormInt_le h2_le hd).2
  rw [h0, h1, h2] at hab
  exact not_exists_sum_three_squares_seven ⟨a 0, a 1, a 2, by simpa using hab⟩

/-- **Lemma 2.2 (2.1)**: `m_d = 2` for `d ∈ {1, 2, 3, 7, 11}`. -/
theorem minUniversalNormCount_eq_two {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11) :
    minUniversalNormCount d = 2 := by
  have hdne : NeZero d := ⟨by rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide⟩
  refine minUniversalNormCount_eq_iff ⟨by decide, fun n _ ↦ ?_⟩ fun m _ hm2 ↦ ?_
  · rcases hd with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a₁, b₁, a₂, b₂, h⟩ := Nat.exists_sum_two_norm_neg_one n
      exact ⟨![a₁, a₂], ![b₁, b₂], by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          quadNormInt_of_mod_four_ne_three (by decide : 1 % 4 ≠ 3)]
        norm_num; linarith⟩
    · obtain ⟨a₁, b₁, a₂, b₂, h⟩ := Nat.exists_sum_two_norm_neg_two n
      exact ⟨![a₁, a₂], ![b₁, b₂], by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          quadNormInt_of_mod_four_ne_three (by decide : 2 % 4 ≠ 3)]
        exact h⟩
    · obtain ⟨a₁, b₁, a₂, b₂, h⟩ := Nat.exists_sum_two_norm_neg_three n
      exact ⟨![a₁, a₂], ![b₁, b₂], by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          quadNormInt_of_mod_four_eq_three (by decide : 3 % 4 = 3)]
        norm_num; linarith⟩
    · obtain ⟨a₁, b₁, a₂, b₂, h⟩ := Nat.exists_sum_two_norm_neg_seven n
      exact ⟨![a₁, a₂], ![b₁, b₂], by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          quadNormInt_of_mod_four_eq_three (by decide : 7 % 4 = 3)]
        exact h⟩
    · obtain ⟨a₁, b₁, a₂, b₂, h⟩ := Nat.exists_sum_two_norm_neg_eleven n
      exact ⟨![a₁, a₂], ![b₁, b₂], by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          quadNormInt_of_mod_four_eq_three (by decide : 11 % 4 = 3)]
        exact h⟩
  · have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    exact not_isUniversalNormCount_one d

/-- **Lemma 2.2 (2.2a)**: when `d % 4 ≠ 3` and `5 ≤ d ≤ 7`, `m_d = 3`. -/
theorem minUniversalNormCount_mod_four_ne_three_three {d : ℕ} (hd4 : d % 4 ≠ 3)
    (hd_lo : 5 ≤ d) (hd_hi : d ≤ 7) :
    minUniversalNormCount d = 3 := by
  have hdne : NeZero d := ⟨by omega⟩
  refine minUniversalNormCount_eq_iff ⟨by decide, fun n _ ↦ ?_⟩ fun m _ hm2 ↦ ?_
  · have hsum : ∃ a₁ a₂ a₃ w : ℤ,
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + (d : ℤ) * w ^ 2 = (n : ℤ) := by
      have hlt : d = 5 ∨ d = 6 := by omega
      rcases hlt with rfl | rfl
      · exact Nat.exists_sum_three_sq_add_five_mul_sq n
      · exact Nat.exists_sum_three_sq_add_six_mul_sq n
    obtain ⟨a₁, a₂, a₃, w, h⟩ := hsum
    refine ⟨![a₁, a₂, a₃], ![w, 0, 0], ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      quadNormInt_of_mod_four_ne_three hd4]
    linarith
  · have h12 : m = 1 ∨ m = 2 := by omega
    rcases h12 with rfl | rfl
    · exact not_isUniversalNormCount_one d
    · exact not_isUniversalNormCount_two_of_gt (by simp [hd4]; omega)

/-- **Lemma 2.2 (2.2b)**: when `d % 4 ≠ 3` and `8 ≤ d`, `m_d = 4`. -/
theorem minUniversalNormCount_mod_four_ne_three_four {d : ℕ} (hd4 : d % 4 ≠ 3)
    (hd_lo : 8 ≤ d) :
    minUniversalNormCount d = 4 := by
  have hdne : NeZero d := ⟨by omega⟩
  refine minUniversalNormCount_eq_iff (isUniversalNormCount_four d) fun m _ hm2 ↦ ?_
  have h123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h123 with rfl | rfl | rfl
  · exact not_isUniversalNormCount_one d
  · exact not_isUniversalNormCount_two_of_gt (by simp [hd4]; omega)
  · exact not_isUniversalNormCount_three_of_gt (by simp [hd4]; omega)

/-- **Lemma 2.2 (2.3a)**: when `d % 4 = 3` and `15 ≤ d ≤ 27`, `m_d = 3`. -/
theorem minUniversalNormCount_mod_four_eq_three_three {d : ℕ} (hd4 : d % 4 = 3)
    (hd_lo : 15 ≤ d) (hd_hi : d ≤ 27) :
    minUniversalNormCount d = 3 := by
  have hdne : NeZero d := ⟨by omega⟩
  refine minUniversalNormCount_eq_iff ⟨by decide, fun n _ ↦ ?_⟩ fun m _ hm2 ↦ ?_
  · let k : ℕ := (1 + d) / 4
    have hk7 : k ≤ 7 := by dsimp only [k]; omega
    obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, h⟩ := Nat.exists_sum_three_quadNorm_of_le_seven hk7 n
    refine ⟨![a₁, a₂, a₃], ![b₁, b₂, b₃], ?_⟩
    have hkZ : (k : ℤ) = (1 + (d : ℤ)) / 4 := by dsimp only [k]; omega
    simp only [Fin.sum_univ_three, quadNormInt_of_mod_four_eq_three hd4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [← hkZ]
    exact h
  · have h12 : m = 1 ∨ m = 2 := by omega
    rcases h12 with rfl | rfl
    · exact not_isUniversalNormCount_one d
    · exact not_isUniversalNormCount_two_of_gt (by simp [hd4]; omega)

/-- **Lemma 2.2 (2.3b)**: when `d % 4 = 3` and `28 ≤ d`, `m_d = 4`. -/
theorem minUniversalNormCount_mod_four_eq_three_four {d : ℕ} (hd4 : d % 4 = 3)
    (hd_lo : 28 ≤ d) :
    minUniversalNormCount d = 4 := by
  have hdne : NeZero d := ⟨by omega⟩
  refine minUniversalNormCount_eq_iff (isUniversalNormCount_four d) fun m _ hm2 ↦ ?_
  have h123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h123 with rfl | rfl | rfl
  · exact not_isUniversalNormCount_one d
  · exact not_isUniversalNormCount_two_of_gt (by simp [hd4]; omega)
  · exact not_isUniversalNormCount_three_of_gt (by simp [hd4]; omega)

end Lemma2_2

/-! ### 3. Lemma 2.3: Representation When `k ∣ r` -/

section Lemma2_3

/-- **Lemma 2.3**: whenever `k ∣ r` with `r > 0`, `r * k` is a sum of
`m_d = minUniversalNormCount d` norms `quadNormInt d (a ℓ) (b ℓ)` with `(a ℓ, b ℓ)` satisfying
`IsValidIdealCoord d k s t (a ℓ) (b ℓ)`. -/
theorem exists_valid_norm_sum_of_dvd {d k r : ℕ} (hr : 0 < r) (hdvd : k ∣ r)
    (s t : ℤ) :
    ∃ a b : Fin (minUniversalNormCount d) → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | hq <;> [simp at hr; exact hq]
  obtain ⟨_, huni⟩ := isUniversalNormCount_minUniversalNormCount d
  obtain ⟨a₀, b₀, hsum⟩ := huni q hq
  refine ⟨fun ℓ ↦ (k : ℤ) * a₀ ℓ, fun ℓ ↦ (k : ℤ) * b₀ ℓ,
    fun ℓ ↦ isValidIdealCoord_mul_left d k s t (a₀ ℓ) (b₀ ℓ), ?_⟩
  simp_rw [quadNormInt_mul_left, ← Finset.mul_sum, hsum]
  push_cast
  ring

/-- Geometric corollary of Lemma 2.3: if `k ∣ r` (`k > 0`, `r > 0`), then `L_𝔘^r` is represented by
`I_{m_d}` (and hence belongs to `𝔖_d(1)`). -/
theorem isRepresentedBy_modelUnaryLattice_of_dvd {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hdvd : k ∣ r) (s t : ℤ) :
    IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ)))
      (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}))
      (orthonormalSpace d (minUniversalNormCount d))
      (orthonormalLattice d (minUniversalNormCount d)) :=
  (isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr s t).mpr
    (exists_valid_norm_sum_of_dvd hr hdvd s t)

end Lemma2_3

/-! ### 4. Ideal-Class and Conjugate-Ideal Engines (Section 3, Section 4 Lemma 4.1) -/

section IdealEngines

/-- Trace formula `mkInt hsf s t + ringConj d (mkInt hsf s t)` as an integer in `𝓞 E`. -/
theorem two_mul_re_mkInt_eq_add_ringConj {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (s t : ℤ) :
    mkInt hsf s t + ringConj d (mkInt hsf s t) =
      ((if d % 4 = 3 then 2 * s + t else 2 * s : ℤ) : 𝓞 (ImagQuadField d)) := by
  by_cases hd4 : d % 4 = 3
  · rw [show (if d % 4 = 3 then 2 * s + t else 2 * s) = 2 * s + t by simp [hd4]]
    rw [ringConj_mkInt_of_mod_four_eq_three hsf hd4, mkInt_add, ← mkInt_intCast_zero hsf]
    congr 1 <;> ring
  · rw [show (if d % 4 = 3 then 2 * s + t else 2 * s) = 2 * s by simp [hd4]]
    rw [ringConj_mkInt_of_mod_four_ne_three hsf hd4, mkInt_add, ← mkInt_intCast_zero hsf]
    congr 1 <;> ring

/-- Verifies `I * conjIdeal I = Ideal.span {k}` and `I ≠ ⊥` for a two-generator ideal
`I = Ideal.span {k, mkInt hsf s t}` whenever `quadNormInt d s t = k * q` and
`u * k + v * q + w * tr(s + t ω_d) = 1`. -/
theorem mul_conjIdeal_span_pair_eq {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {k : ℕ} (hk : 0 < k) (s t q u v w : ℤ)
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1) :
    let I : Ideal (𝓞 (ImagQuadField d)) := Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t}
    I ≠ ⊥ ∧ I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
  intro I
  let α : 𝓞 (ImagQuadField d) := mkInt hsf s t
  let αc : 𝓞 (ImagQuadField d) := ringConj d α
  let k_elem : 𝓞 (ImagQuadField d) := k
  have hk_ne_zero : k_elem ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) h0
    have hkQ : ((k : ℚ) : ImagQuadField d) ≠ 0 := by exact_mod_cast hk.ne'
    exact hkQ (by simpa [k_elem] using h1)
  have hk_mem : k_elem ∈ I := Ideal.subset_span (by simp [k_elem])
  have hI_ne : I ≠ ⊥ := fun hbot ↦ hk_ne_zero (Ideal.mem_bot.mp (hbot ▸ hk_mem))
  have hconj_span : conjIdeal I = Ideal.span {k_elem, αc} := by
    rw [conjIdeal_def, Ideal.map_span]
    have himg : ((ringConj d).toRingHom '' ({k_elem, α} : Set (𝓞 (ImagQuadField d)))) =
        {k_elem, αc} := by
      ext z
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · left; simp [k_elem]
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨k_elem, Or.inl rfl, by simp [k_elem]⟩
        · exact ⟨α, Or.inr rfl, rfl⟩
    rw [show ({(k : 𝓞 (ImagQuadField d)), mkInt hsf s t} : Set (𝓞 (ImagQuadField d))) =
      {k_elem, α} from rfl, himg]
  have hprod_eq : I * conjIdeal I = Ideal.span {k_elem} := by
    rw [hconj_span]
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Ideal.mem_span_singleton.mpr ⟨k_elem, rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨αc, rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨α, mul_comm _ _⟩
      · change α * αc ∈ Ideal.span {k_elem}
        have hααc : α * αc = k_elem * (q : 𝓞 (ImagQuadField d)) := by
          dsimp only [α, αc]
          rw [mkInt_mul_ringConj, hnorm]
          push_cast; rfl
        rw [hααc]
        exact Ideal.mem_span_singleton.mpr ⟨(q : 𝓞 (ImagQuadField d)), rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hα_mem : α ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton α))
      have hk_mem' : k_elem ∈ Ideal.span {k_elem, αc} :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hαc_mem : αc ∈ Ideal.span {k_elem, αc} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton αc))
      have hk2_mem : k_elem * k_elem ∈ I * Ideal.span {k_elem, αc} :=
        Ideal.mul_mem_mul hk_mem hk_mem'
      have hααc_mem : α * αc ∈ I * Ideal.span {k_elem, αc} :=
        Ideal.mul_mem_mul hα_mem hαc_mem
      have htr_mem : (α + αc) * k_elem ∈ I * Ideal.span {k_elem, αc} := by
        rw [add_mul]
        have h1 : α * k_elem ∈ I * Ideal.span {k_elem, αc} := Ideal.mul_mem_mul hα_mem hk_mem'
        have h2 : αc * k_elem ∈ I * Ideal.span {k_elem, αc} := by
          rw [mul_comm αc k_elem]
          exact Ideal.mul_mem_mul hk_mem hαc_mem
        exact Submodule.add_mem _ h1 h2
      have hααc_eq : α * αc = (q : 𝓞 (ImagQuadField d)) * k_elem := by
        dsimp only [α, αc]
        rw [mkInt_mul_ringConj, hnorm]
        push_cast; ring
      have htr_eq : α + αc = ((if d % 4 = 3 then 2 * s + t else 2 * s : ℤ) :
          𝓞 (ImagQuadField d)) := two_mul_re_mkInt_eq_add_ringConj hsf s t
      have hcomb : ((u : 𝓞 (ImagQuadField d)) * k_elem +
          (v : 𝓞 (ImagQuadField d)) * (q : 𝓞 (ImagQuadField d)) +
          (w : 𝓞 (ImagQuadField d)) * (α + αc)) * k_elem ∈ I * Ideal.span {k_elem, αc} := by
        have hsum : ((u : 𝓞 (ImagQuadField d)) * k_elem +
            (v : 𝓞 (ImagQuadField d)) * (q : 𝓞 (ImagQuadField d)) +
            (w : 𝓞 (ImagQuadField d)) * (α + αc)) * k_elem =
            (u : 𝓞 (ImagQuadField d)) * (k_elem * k_elem) +
            (v : 𝓞 (ImagQuadField d)) * (α * αc) +
            (w : 𝓞 (ImagQuadField d)) * ((α + αc) * k_elem) := by
          rw [hααc_eq]; ring
        rw [hsum]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Ideal.mul_mem_left _ _ hk2_mem) (Ideal.mul_mem_left _ _ hααc_mem))
          (Ideal.mul_mem_left _ _ htr_mem)
      have h1_coe : (u : 𝓞 (ImagQuadField d)) * k_elem +
          (v : 𝓞 (ImagQuadField d)) * (q : 𝓞 (ImagQuadField d)) +
          (w : 𝓞 (ImagQuadField d)) * (α + αc) = 1 := by
        rw [htr_eq]
        have hbez' : ((u * (k : ℤ) + v * q +
            w * (if d % 4 = 3 then 2 * s + t else 2 * s) : ℤ) : 𝓞 (ImagQuadField d)) = 1 := by
          rw [hbez]; norm_num
        simpa [k_elem] using hbez'
      rwa [h1_coe, one_mul] at hcomb
  exact ⟨hI_ne, hprod_eq⟩

/-- Non-principality criterion: if `I * conjIdeal I = Ideal.span {k}` (`k > 0`),
`¬ IsSquare (k : ℤ)`, and `k` is smaller than the minimum non-rational-square norm
(`k < d` when `d % 4 ≠ 3`, or `4 * k < 1 + d` when `d % 4 = 3`), then `I` is not principal. -/
theorem not_isPrincipal_of_mul_conjIdeal_eq {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {I : Ideal (𝓞 (ImagQuadField d))} {k : ℕ} (hk : 0 < k)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hnsq : ¬ IsSquare (k : ℤ))
    (hlt : (k : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    ¬ I.IsPrincipal := by
  rintro ⟨α, hα⟩
  have hspan_norm : Ideal.span {α * ringConj d α} = Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
    have hconj : conjIdeal I = Ideal.span {ringConj d α} := by
      rw [hα, Ideal.submodule_span_eq, conjIdeal_def, Ideal.map_span]
      simp
    have h1 := hprod
    rw [hconj, hα, Ideal.submodule_span_eq, Ideal.span_singleton_mul_span_singleton] at h1
    exact h1
  obtain ⟨a, b, rfl⟩ := exists_mkInt hsf α
  rw [mkInt_mul_ringConj] at hspan_norm
  have hnorm_pos : 0 ≤ quadNormInt d a b := quadNormInt_nonneg d a b
  have hquad_pos_rat : (quadNormInt d a b : ℚ) = (k : ℚ) := by
    have hα_ne : mkInt hsf a b ≠ 0 := by
      intro h0
      have hq0 : quadNormInt d a b = 0 := by
        have hnormE : QuadraticAlgebra.norm (mkInt hsf a b : ImagQuadField d) = 0 := by
          have h0E : (mkInt hsf a b : ImagQuadField d) = 0 := by simp [h0]
          rw [h0E, QuadraticAlgebra.norm_zero]
        rw [norm_coe_mkInt] at hnormE
        exact_mod_cast hnormE
      rw [hq0, Int.cast_zero] at hspan_norm
      have hk0 : ((k : ℤ) : 𝓞 (ImagQuadField d)) = 0 := by
        have hmem : ((k : ℤ) : 𝓞 (ImagQuadField d)) ∈ Ideal.span {(0 : 𝓞 (ImagQuadField d))} := by
          rw [hspan_norm]
          exact Ideal.mem_span_singleton_self _
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
        have hc0 : (k : 𝓞 (ImagQuadField d)) = 0 := by simpa using hc
        exact_mod_cast hc0
      have hkQ : ((k : ℚ) : ImagQuadField d) = 0 := by
        simpa using congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hk0
      exact (by exact_mod_cast hk.ne' : ((k : ℚ) : ImagQuadField d) ≠ 0) hkQ
    have hnorm_rat_pos : 0 < QuadraticAlgebra.norm (mkInt hsf a b : ImagQuadField d) :=
      norm_imagQuad_pos_of_ne_zero (by simpa using hα_ne)
    have hq_nat : ∃ m : ℕ, 0 < m ∧ quadNormInt d a b = (m : ℤ) := by
      rw [norm_coe_mkInt] at hnorm_rat_pos
      have hp : 0 < quadNormInt d a b := by exact_mod_cast hnorm_rat_pos
      exact ⟨(quadNormInt d a b).toNat, by omega, (Int.toNat_of_nonneg hnorm_pos).symm⟩
    obtain ⟨m, hm_pos, hm_eq⟩ := hq_nat
    have hfrac : FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((m : ℚ) : ImagQuadField d) =
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((k : ℚ) : ImagQuadField d) := by
      have hm_span : Ideal.span {(m : 𝓞 (ImagQuadField d))} =
          Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
        convert hspan_norm using 2
        rw [hm_eq]; norm_cast
      have hcoe := congr_arg
        (fun J : Ideal (𝓞 (ImagQuadField d)) ↦
          (J : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d))) hm_span
      simpa [FractionalIdeal.coeIdeal_span_singleton] using hcoe
    have hmk : (m : ℚ) = (k : ℚ) :=
      (spanSingleton_rat_eq_iff_of_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hk)).mp hfrac
    rw [hm_eq]
    exact_mod_cast hmk
  have hquad_eq_k : quadNormInt d a b = (k : ℤ) := by exact_mod_cast hquad_pos_rat
  have hsq := (eq_sq_when_quadNormInt_le (by linarith) hlt).2
  rw [hquad_eq_k] at hsq
  exact hnsq ⟨a, by linarith⟩

/-- Class-group exhaustion for class number `2`: any non-principal ideal `𝔘_2` covers the class
group together with `1`. -/
theorem classGroup_cover_of_classNumber_eq_two {d : ℕ} [NeZero d]
    (hcl : NumberField.classNumber (ImagQuadField d) = 2)
    {𝔘₂ : Ideal (𝓞 (ImagQuadField d))} (h𝔘₂_ne : 𝔘₂ ≠ ⊥) (h𝔘₂_np : ¬ 𝔘₂.IsPrincipal) :
    ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin 2,
        ClassGroup.mk0 ⟨![1, 𝔘₂] j,
          mem_nonZeroDivisors_iff_ne_zero.mpr (by fin_cases j <;> simp [h𝔘₂_ne])⟩ = c := by
  classical
  have hcard : Fintype.card (ClassGroup (𝓞 (ImagQuadField d))) = 2 := hcl
  let I₂ : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨𝔘₂, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔘₂_ne⟩
  let c₀ : ClassGroup (𝓞 (ImagQuadField d)) := ClassGroup.mk0 I₂
  have hc₀_ne : c₀ ≠ 1 := fun h1 ↦
    h𝔘₂_np ((ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr h𝔘₂_ne)).mp h1)
  intro c
  have hsub : ({1, c₀} : Finset (ClassGroup (𝓞 (ImagQuadField d)))) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hc₀_ne.symm, hcard]
  have hc_mem : c ∈ ({1, c₀} : Finset (ClassGroup (𝓞 (ImagQuadField d)))) := by
    rw [hsub]; exact Finset.mem_univ c
  rcases Finset.mem_insert.mp hc_mem with rfl | hc_eq
  · refine ⟨0, (ClassGroup.mk0_eq_one_iff _).mpr ⟨1, by simp⟩⟩
  · rw [Finset.mem_singleton] at hc_eq
    exact ⟨1, by simpa [c₀, I₂] using hc_eq.symm⟩

/-- Class-group exhaustion for class number `3`: any non-principal ideal `𝔘_2` and its conjugate
`𝔘_3 = conjIdeal 𝔘_2` cover the class group together with `1`. -/
theorem classGroup_cover_of_classNumber_eq_three {d : ℕ} [NeZero d]
    (hcl : NumberField.classNumber (ImagQuadField d) = 3)
    {𝔘₂ : Ideal (𝓞 (ImagQuadField d))} (h𝔘₂_ne : 𝔘₂ ≠ ⊥) (h𝔘₂_np : ¬ 𝔘₂.IsPrincipal)
    {k : ℕ} (hk : 0 < k) (hprod : 𝔘₂ * conjIdeal 𝔘₂ = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    let 𝔘₃ : Ideal (𝓞 (ImagQuadField d)) := conjIdeal 𝔘₂
    have h𝔘₃_ne : 𝔘₃ ≠ ⊥ := by
      intro hbot
      have hbot' : Ideal.span {(k : 𝓞 (ImagQuadField d))} = ⊥ := by
        change conjIdeal 𝔘₂ = ⊥ at hbot
        rw [← hprod, hbot, mul_bot]
      have hk0 : (k : 𝓞 (ImagQuadField d)) = 0 := Ideal.span_singleton_eq_bot.mp hbot'
      have hkE : ((k : ℚ) : ImagQuadField d) = 0 := by
        simpa using congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hk0
      exact (by exact_mod_cast hk.ne' : ((k : ℚ) : ImagQuadField d) ≠ 0) hkE
    ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin 3,
        ClassGroup.mk0 ⟨![1, 𝔘₂, 𝔘₃] j,
          mem_nonZeroDivisors_iff_ne_zero.mpr (by fin_cases j <;> simp [h𝔘₂_ne, h𝔘₃_ne])⟩ = c := by
  classical
  intro 𝔘₃ h𝔘₃_ne c
  have hcard : Fintype.card (ClassGroup (𝓞 (ImagQuadField d))) = 3 := hcl
  let I₂ : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨𝔘₂, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔘₂_ne⟩
  let I₃ : (Ideal (𝓞 (ImagQuadField d)))⁰ := ⟨𝔘₃, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔘₃_ne⟩
  let c₂ : ClassGroup (𝓞 (ImagQuadField d)) := ClassGroup.mk0 I₂
  let c₃ : ClassGroup (𝓞 (ImagQuadField d)) := ClassGroup.mk0 I₃
  have hc₂_ne : c₂ ≠ 1 := fun h1 ↦
    h𝔘₂_np ((ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr h𝔘₂_ne)).mp h1)
  have hc_mul : c₂ * c₃ = 1 := by
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    change (𝔘₂ * 𝔘₃ : Ideal (𝓞 (ImagQuadField d))).IsPrincipal
    refine ⟨(k : 𝓞 (ImagQuadField d)), ?_⟩
    rw [show 𝔘₂ * 𝔘₃ = Ideal.span {(k : 𝓞 (ImagQuadField d))} from hprod, Ideal.submodule_span_eq]
  have hc₃_eq_inv : c₃ = c₂⁻¹ := eq_inv_of_mul_eq_one_right hc_mul
  have hc₃_ne : c₃ ≠ 1 := by rw [hc₃_eq_inv]; simp [hc₂_ne]
  have hc₂_ne_c₃ : c₂ ≠ c₃ := by
    intro heq
    have hpow2 : c₂ ^ 2 = 1 := by
      rw [sq]
      conv_lhs => rhs; rw [heq]
      exact hc_mul
    have hpow3 : c₂ ^ 3 = 1 := by
      have hcard_eq : c₂ ^ Fintype.card (ClassGroup (𝓞 (ImagQuadField d))) = 1 := pow_card_eq_one
      rwa [hcard] at hcard_eq
    have hc₂_1 : c₂ = 1 := by
      calc
        c₂ = c₂ ^ 3 * (c₂ ^ 2)⁻¹ := by group
        _ = 1 := by rw [hpow3, hpow2]; simp
    exact hc₂_ne hc₂_1
  have hsub : ({1, c₂, c₃} : Finset (ClassGroup (𝓞 (ImagQuadField d)))) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem, Finset.card_pair hc₂_ne_c₃, hcard]
    simp [hc₂_ne.symm, hc₃_ne.symm]
  have hc_mem : c ∈ ({1, c₂, c₃} : Finset (ClassGroup (𝓞 (ImagQuadField d)))) := by
    rw [hsub]; exact Finset.mem_univ c
  rcases Finset.mem_insert.mp hc_mem with rfl | hmem
  · refine ⟨0, (ClassGroup.mk0_eq_one_iff _).mpr ⟨1, by simp⟩⟩
  · rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact ⟨1, by simp [c₂, I₂]⟩
    · rw [Finset.mem_singleton] at hmem'
      exact ⟨2, by simpa [c₃, I₃] using hmem'.symm⟩

/-- **Lemma 4.1 ideal identification**: when `d % 4 = 3` and
`𝔘_2 = Ideal.span {k, s + ω_d}` satisfies `𝔘_2 * conjIdeal 𝔘_2 = Ideal.span {k}`, we have
`conjIdeal 𝔘_2 = Ideal.span {k, -(s + 1) + ω_d}`. -/
theorem conjIdeal_span_pair_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 = 3)
    {k : ℕ} (s : ℤ) :
    conjIdeal (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1}) =
      Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1} := by
  rw [conjIdeal_def, Ideal.map_span]
  have helem : ringConj d (mkInt hsf s 1) = -mkInt hsf (-(s + 1)) 1 := by
    rw [ringConj_mkInt_of_mod_four_eq_three hsf hd4, mkInt_neg]
    congr 1; ring
  have himg : ((ringConj d).toRingHom ''
      ({(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1} : Set (𝓞 (ImagQuadField d)))) =
      {(k : 𝓞 (ImagQuadField d)), -mkInt hsf (-(s + 1)) 1} := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; simp
      · right; exact helem
    · rintro (rfl | rfl)
      · exact ⟨k, Or.inl rfl, by simp⟩
      · exact ⟨mkInt hsf s 1, Or.inr rfl, helem⟩
  rw [himg]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have h := Submodule.neg_mem
        (Ideal.span {(k : 𝓞 (ImagQuadField d)), -mkInt hsf (-(s + 1)) 1})
        (Ideal.subset_span (by simp : (-mkInt hsf (-(s + 1)) 1) ∈
          ({(k : 𝓞 (ImagQuadField d)), -mkInt hsf (-(s + 1)) 1} : Set _)))
      simpa using h

private lemma valid_coord_conj_three_iff {d k : ℕ} (hd4 : d % 4 = 3) (s a b : ℤ) :
    IsValidIdealCoord d k s 1 a b ↔ IsValidIdealCoord d k (-(s + 1)) 1 (a + b) (-b) := by
  rw [isValidIdealCoord_of_mod_four_eq_three hd4, isValidIdealCoord_of_mod_four_eq_three hd4]
  have hid1 : (-(s + 1)) * (a + b) - ((1 + (d : ℤ)) / 4) * 1 * (-b) =
      -(s * a - ((1 + (d : ℤ)) / 4) * 1 * b) - (1 * a + (s + 1) * b) := by ring
  have hid2 : 1 * (a + b) + (-(s + 1) + 1) * (-b) = 1 * a + (s + 1) * b := by ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hid1]
      exact dvd_sub (dvd_neg.mpr h1) h2
    · rw [hid2]; exact h2
  · rintro ⟨h1, h2⟩
    rw [hid1] at h1
    rw [hid2] at h2
    refine ⟨?_, h2⟩
    have hneg : (k : ℤ) ∣ -(s * a - ((1 + (d : ℤ)) / 4) * 1 * b) := by
      have := dvd_add h1 h2
      simpa using this
    exact dvd_neg.mp hneg

/-- **Lemma 4.1**: when `d % 4 = 3`, the involution `(a, b) ↦ (a + b, -b)`
induces an equivalence between representations of
`L_2^r = modelUnaryLattice (Ideal.span {k, s + ω_d})` and
`L_3^r = modelUnaryLattice (Ideal.span {k, -(s + 1) + ω_d})` in `I_m` for every `m`. -/
theorem isRepresentedBy_conjIdeal_iff_of_mod_four_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) {k r m : ℕ} (hk : 0 < k) (hr : 0 < r) (s : ℤ) :
    IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ)))
      (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1}))
      (orthonormalSpace d m) (orthonormalLattice d m) ↔
      IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ)))
        (modelUnaryLattice (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}))
        (orthonormalSpace d m) (orthonormalLattice d m) := by
  rw [isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr,
    isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr]
  have hnorm_inv : ∀ x y : ℤ, quadNormInt d (x + y) (-y) = quadNormInt d x y := fun x y ↦ by
    rw [quadNormInt_of_mod_four_eq_three hd4, quadNormInt_of_mod_four_eq_three hd4]; ring
  constructor
  · rintro ⟨a, b, hvalid, hsum⟩
    refine ⟨fun ℓ ↦ a ℓ + b ℓ, fun ℓ ↦ -b ℓ,
      fun ℓ ↦ (valid_coord_conj_three_iff hd4 s (a ℓ) (b ℓ)).mp (hvalid ℓ), ?_⟩
    simp_rw [hnorm_inv]
    exact hsum
  · rintro ⟨a', b', hvalid, hsum⟩
    refine ⟨fun ℓ ↦ a' ℓ + b' ℓ, fun ℓ ↦ -b' ℓ, fun ℓ ↦ ?_, ?_⟩
    · rw [valid_coord_conj_three_iff hd4 s (a' ℓ + b' ℓ) (-b' ℓ)]
      simpa [add_assoc] using hvalid ℓ
    · have hnorm_back : ∀ ℓ, quadNormInt d (a' ℓ + b' ℓ) (-b' ℓ) = quadNormInt d (a' ℓ) (b' ℓ) :=
        fun ℓ ↦ hnorm_inv (a' ℓ) (b' ℓ)
      simp_rw [hnorm_back]
      exact hsum

/-- Membership of `L_2^r` and `L_3^r` in `𝔖_d(1)` is identical under Lemma 4.1. -/
theorem isInUnaryRepSet_conjIdeal_iff_of_mod_four_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (s : ℤ)
    {I₂ : Ideal (𝓞 (ImagQuadField d))}
    (hI₂_eq : I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1})
    (hI₂_ne : I₂ ≠ ⊥)
    (hprod₂ : I₂ * conjIdeal I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    {I₃ : Ideal (𝓞 (ImagQuadField d))}
    (hI₃_eq : I₃ = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1})
    (hI₃_ne : I₃ ≠ ⊥)
    (hprod₃ : I₃ * conjIdeal I₃ = Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    IsInUnaryRepSet d (bundledModelUnaryLattice hI₂_ne hk hr hprod₂) ↔
      IsInUnaryRepSet d (bundledModelUnaryLattice hI₃_ne hk hr hprod₃) := by
  rw [isInUnaryRepSet_def, isInUnaryRepSet_def]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff,
    isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff]
  subst hI₂_eq hI₃_eq
  exact isRepresentedBy_conjIdeal_iff_of_mod_four_eq_three hsf hd4 hk hr s

end IdealEngines

end Papers.arxiv_2111_10825
