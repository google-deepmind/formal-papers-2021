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

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.ClassGroup

/-!
# Imaginary Quadratic Field Model, Conjugation, and Integral Basis `1, ω_d`

Field-theoretic and ideal-theoretic foundations for Section 1 and Section 2 of Jingbo Liu,
*g-invariant on unary Hermitian lattices over imaginary quadratic fields with class number 2 or 3*
(`arXiv:2111.10825v3`), proved under standard Lean axioms:

- `Papers.arxiv_2111_10825.ImagQuadField`: the imaginary quadratic field
  `QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0` for `d : ℕ`.
- `Papers.arxiv_2111_10825.ringConj`: Galois/complex conjugation `𝓞 E ≃+* 𝓞 E` induced by
  `QuadraticAlgebra.starAlgEquiv`, together with ideal conjugation
  `Papers.arxiv_2111_10825.conjIdeal`, fractional-ideal conjugation
  `Papers.arxiv_2111_10825.conjFractionalIdeal`, and rational principal-ideal product theorems
  `Papers.arxiv_2111_10825.exists_unique_pos_nat_mul_conjIdeal` and
  `Papers.arxiv_2111_10825.exists_unique_pos_rat_mul_conjFractionalIdeal`.
- `Papers.arxiv_2111_10825.omegaField`, `Papers.arxiv_2111_10825.omegaInt`, and
  `Papers.arxiv_2111_10825.mkInt`: the canonical integral basis generator `ω_d ∈ 𝓞 E`
  (`√(-d)` when `d ≡ 1, 2 (mod 4)` and `(1 + √(-d)) / 2` when `d ≡ 3 (mod 4)`) and coordinate
  constructor `a + b ω_d ∈ 𝓞 E`, with coordinate injectivity, surjectivity, multiplication formulas,
  conjugation formulas, and integer norm form `Papers.arxiv_2111_10825.quadNormInt`.

## Main declarations

- `Papers.arxiv_2111_10825.ImagQuadField`, `Papers.arxiv_2111_10825.ringConj`,
  `Papers.arxiv_2111_10825.conjIdeal`, `Papers.arxiv_2111_10825.conjFractionalIdeal`,
  `Papers.arxiv_2111_10825.conjFractionalIdealHom`
- `Papers.arxiv_2111_10825.norm_imagQuad_nonneg`,
  `Papers.arxiv_2111_10825.norm_imagQuad_pos_of_ne_zero`,
  `Papers.arxiv_2111_10825.exists_nat_norm_eq_of_isIntegral`,
  `Papers.arxiv_2111_10825.spanSingleton_rat_eq_iff_of_pos`,
  `Papers.arxiv_2111_10825.exists_unique_pos_nat_mul_conjIdeal`,
  `Papers.arxiv_2111_10825.exists_unique_pos_rat_mul_conjFractionalIdeal`
- `Papers.arxiv_2111_10825.omegaField`, `Papers.arxiv_2111_10825.omegaInt`,
  `Papers.arxiv_2111_10825.mkInt`, `Papers.arxiv_2111_10825.exists_mkInt`,
  `Papers.arxiv_2111_10825.quadNormInt`, `Papers.arxiv_2111_10825.four_mul_quadNormInt`,
  `Papers.arxiv_2111_10825.intCast_dvd_mkInt_iff`

## Source correspondence

- `main.tex` (Sections 1–2, lines 127–194).

## Formalization notes

None.
-/

public section
noncomputable section

open Module Submodule Polynomial
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### Imaginary Quadratic Field Model, Conjugation, and Integral Basis `1, ω_d` -/

section FieldModel

/-- The imaginary quadratic field `E = ℚ(√(-d))`, modeled canonically as
`QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0`. -/
abbrev ImagQuadField (d : ℕ) : Type :=
  QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0

/-- For `d > 0`, `(-d : ℚ)` is negative and hence not a rational square. -/
scoped instance instFactNotIsSquareNegCastRat (d : ℕ) [NeZero d] :
    Fact (¬ IsSquare (((-d : ℤ) : ℚ))) :=
  ⟨fun ⟨r, hr⟩ ↦ by
    have hd : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hsq : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    linarith [show ((-d : ℤ) : ℚ) = -(d : ℚ) by push_cast; ring]⟩

/-- For `d > 0`, `(-d : ℤ)` is negative and hence not an integer square. -/
scoped instance instFactNotIsSquareNegInt (d : ℕ) [NeZero d] :
    Fact (¬ IsSquare (-d : ℤ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by
    have hd : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hsq : (0 : ℤ) ≤ r * r := mul_self_nonneg r
    omega⟩

/-- Complex conjugation restricted to a ring automorphism of `𝓞 (ImagQuadField d)`. -/
def ringConj (d : ℕ) [NeZero d] : 𝓞 (ImagQuadField d) ≃+* 𝓞 (ImagQuadField d) :=
  NumberField.RingOfIntegers.mapRingEquiv
    (QuadraticAlgebra.starAlgEquiv : ImagQuadField d ≃ₐ[ℚ] ImagQuadField d).toRingEquiv

/-- Coercing `ringConj d x` to `ImagQuadField d` applies `star`. -/
@[simp, grind =]
theorem coe_ringConj (d : ℕ) [NeZero d] (x : 𝓞 (ImagQuadField d)) :
    ((ringConj d x : 𝓞 (ImagQuadField d)) : ImagQuadField d) = star (x : ImagQuadField d) := by
  rw [ringConj, NumberField.RingOfIntegers.mapRingEquiv_apply]
  rfl

/-- `ringConj d` is an involution on `𝓞 (ImagQuadField d)`. -/
@[simp]
theorem ringConj_apply_self (d : ℕ) [NeZero d] (x : 𝓞 (ImagQuadField d)) :
    ringConj d (ringConj d x) = x :=
  NumberField.RingOfIntegers.coe_injective (by simp [NumberField.RingOfIntegers.coe_eq_algebraMap])

/-- The inverse of `ringConj d` is `ringConj d` itself. -/
@[simp]
theorem ringConj_symm (d : ℕ) [NeZero d] : (ringConj d).symm = ringConj d :=
  RingEquiv.ext fun x ↦
    (ringConj d).injective (by rw [RingEquiv.apply_symm_apply, ringConj_apply_self])

/-- `ringConj d` agrees with `NumberField.ringOfIntegersQuadraticConj` on `√(-d)`. -/
theorem ringConj_eq_quadraticConj (d : ℕ) [NeZero d] :
    ringConj d =
      NumberField.ringOfIntegersQuadraticConj
        (QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-d : ℤ)))
        (QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-d : ℤ))) := by
  refine RingEquiv.ext fun x ↦ NumberField.RingOfIntegers.coe_injective ?_
  rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_ringConj,
    NumberField.coe_ringOfIntegersQuadraticConj]
  let σ := NumberField.quadraticConj
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-d : ℤ)))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-d : ℤ)))
  rcases QuadraticAlgebra.algHom_eq_id_or_eq_starAlgEquiv σ.toAlgHom with h | h
  · exfalso
    exact NumberField.quadraticConj_ne_one
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-d : ℤ)))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-d : ℤ)))
      (AlgEquiv.ext fun z ↦ AlgHom.congr_fun h z)
  · exact (AlgHom.congr_fun h (x : ImagQuadField d)).symm

/-- Product of `x : 𝓞 (ImagQuadField d)` with its conjugate equals its norm in `ImagQuadField d`. -/
theorem mul_ringConj_eq_norm {d : ℕ} [NeZero d] (x : 𝓞 (ImagQuadField d)) :
    ((x * ringConj d x : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
      ((QuadraticAlgebra.norm (x : ImagQuadField d) : ℚ) : ImagQuadField d) := by
  have hm : ((x * ringConj d x : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
      (x : ImagQuadField d) * (ringConj d x : ImagQuadField d) := rfl
  rw [hm, coe_ringConj, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

/-- Conjugate ideal `Ī = σ(I)` of an ideal `I` in `𝓞 (ImagQuadField d)`. -/
def conjIdeal {d : ℕ} [NeZero d] (I : Ideal (𝓞 (ImagQuadField d))) :
    Ideal (𝓞 (ImagQuadField d)) :=
  I.map (ringConj d).toRingHom

/-- Definitional unfolding of `conjIdeal`. -/
theorem conjIdeal_def {d : ℕ} [NeZero d] (I : Ideal (𝓞 (ImagQuadField d))) :
    conjIdeal I = I.map (ringConj d).toRingHom := by
  rw [conjIdeal]

/-- Membership in `conjIdeal I`: `x ∈ Ī ↔ ringConj d x ∈ I`. -/
@[simp, grind =]
theorem mem_conjIdeal_iff {d : ℕ} [NeZero d] {I : Ideal (𝓞 (ImagQuadField d))}
    {x : 𝓞 (ImagQuadField d)} :
    x ∈ conjIdeal I ↔ ringConj d x ∈ I := by
  rw [conjIdeal]
  constructor
  · intro hx
    have h := Ideal.mem_map_of_mem (ringConj d).toRingHom hx
    rwa [Ideal.map_map,
      show (ringConj d).toRingHom.comp (ringConj d).toRingHom = RingHom.id _ from
        RingHom.ext (ringConj_apply_self d),
      Ideal.map_id] at h
  · intro hx
    have h := Ideal.mem_map_of_mem (ringConj d).toRingHom hx
    rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ringConj_apply_self] at h

/-- Conjugating an ideal twice returns the original ideal. -/
@[simp]
theorem conjIdeal_conjIdeal {d : ℕ} [NeZero d] (I : Ideal (𝓞 (ImagQuadField d))) :
    conjIdeal (conjIdeal I) = I := by
  ext x; simp

/-- `ringConj d` preserves non-zero-divisors of `𝓞 (ImagQuadField d)`. -/
theorem nonZeroDivisors_le_comap_ringConj (d : ℕ) [NeZero d] :
    (𝓞 (ImagQuadField d))⁰ ≤
      Submonoid.comap (ringConj d).toRingHom (𝓞 (ImagQuadField d))⁰ := by
  intro x hx
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact mem_nonZeroDivisors_iff_ne_zero.mp hx ((ringConj d).injective (by simpa using h0))

/-- Conjugate fractional ideal `𝒜̄` of a fractional ideal `𝒜` of `ImagQuadField d`. -/
def conjFractionalIdeal {d : ℕ} [NeZero d]
    (𝒜 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :
    FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d) :=
  FractionalIdeal.extended (ImagQuadField d) (nonZeroDivisors_le_comap_ringConj d) 𝒜

/-- Conjugation of fractional ideals as a ring homomorphism. -/
def conjFractionalIdealHom (d : ℕ) [NeZero d] :
    FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d) →+*
      FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d) :=
  FractionalIdeal.extendedHom' (ImagQuadField d) (nonZeroDivisors_le_comap_ringConj d)

/-- `conjFractionalIdeal` agrees with `conjFractionalIdealHom`. -/
@[simp]
theorem conjFractionalIdealHom_apply {d : ℕ} [NeZero d]
    (𝒜 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :
    conjFractionalIdealHom d 𝒜 = conjFractionalIdeal 𝒜 := by
  rw [conjFractionalIdealHom, conjFractionalIdeal]
  rfl

/-- Conjugation of a coerced integral ideal equals the coercion of `conjIdeal`. -/
@[simp]
theorem conjFractionalIdeal_coeIdeal {d : ℕ} [NeZero d]
    (I : Ideal (𝓞 (ImagQuadField d))) :
    conjFractionalIdeal (I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) =
      (conjIdeal I : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) := by
  rw [conjFractionalIdeal, conjIdeal, FractionalIdeal.extended_coeIdeal_eq_map]

/-- Conjugation of fractional ideals distributes over multiplication. -/
@[simp]
theorem conjFractionalIdeal_mul {d : ℕ} [NeZero d]
    (𝒜 ℬ : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :
    conjFractionalIdeal (𝒜 * ℬ) = conjFractionalIdeal 𝒜 * conjFractionalIdeal ℬ :=
  map_mul (conjFractionalIdealHom d) 𝒜 ℬ

/-- Conjugation of fractional ideals maps `1` to `1`. -/
@[simp]
theorem conjFractionalIdeal_one {d : ℕ} [NeZero d] :
    conjFractionalIdeal (1 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) = 1 :=
  map_one (conjFractionalIdealHom d)

/-- Conjugation of fractional ideals maps `0` to `0`. -/
@[simp]
theorem conjFractionalIdeal_zero {d : ℕ} [NeZero d] :
    conjFractionalIdeal (0 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) = 0 :=
  map_zero (conjFractionalIdealHom d)

private lemma isLocalizationMap_ringConj_eq_star (d : ℕ) [NeZero d] :
    IsLocalization.map (S := ImagQuadField d) (ImagQuadField d) (ringConj d).toRingHom
        (nonZeroDivisors_le_comap_ringConj d) =
      (QuadraticAlgebra.starAlgEquiv : ImagQuadField d ≃ₐ[ℚ] ImagQuadField d).toRingEquiv.toRingHom
    := by
  apply IsLocalization.ringHom_ext (𝓞 (ImagQuadField d))⁰
  refine RingHom.ext fun x ↦ ?_
  simp only [RingHom.comp_apply, IsLocalization.map_eq, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  exact coe_ringConj d x

/-- Conjugation of `spanSingleton` sends `spanSingleton x` to `spanSingleton (star x)`. -/
@[simp]
theorem conjFractionalIdeal_spanSingleton {d : ℕ} [NeZero d] (x : ImagQuadField d) :
    conjFractionalIdeal (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ x) =
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (star x) := by
  rw [conjFractionalIdeal, FractionalIdeal.extended_spanSingleton,
    isLocalizationMap_ringConj_eq_star]
  rfl

/-- Conjugating a fractional ideal twice returns the original fractional ideal. -/
@[simp]
theorem conjFractionalIdeal_conjFractionalIdeal {d : ℕ} [NeZero d]
    (𝒜 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)) :
    conjFractionalIdeal (conjFractionalIdeal 𝒜) = 𝒜 := by
  obtain ⟨a, I, _, hIeq⟩ := FractionalIdeal.exists_eq_spanSingleton_mul 𝒜
  rw [hIeq, conjFractionalIdeal_mul, conjFractionalIdeal_mul,
    conjFractionalIdeal_spanSingleton, conjFractionalIdeal_spanSingleton, star_star,
    conjFractionalIdeal_coeIdeal, conjFractionalIdeal_coeIdeal, conjIdeal_conjIdeal]

/-- Membership in `conjFractionalIdeal 𝒜`: `x ∈ 𝒜̄ ↔ star x ∈ 𝒜`. -/
@[simp, grind =]
theorem mem_conjFractionalIdeal_iff {d : ℕ} [NeZero d]
    {𝒜 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)} {x : ImagQuadField d} :
    x ∈ conjFractionalIdeal 𝒜 ↔ star x ∈ 𝒜 := by
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← FractionalIdeal.spanSingleton_le_iff_mem]
  constructor
  · intro h
    have h' : conjFractionalIdeal
        (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ x) ≤
        conjFractionalIdeal (conjFractionalIdeal 𝒜) := by
      intro z hz
      rw [← FractionalIdeal.mem_coeToSubmodule, conjFractionalIdeal,
        FractionalIdeal.coeToSubmodule_extended_eq_span]
        at hz ⊢
      exact Submodule.span_mono (Set.image_mono h) hz
    rwa [conjFractionalIdeal_spanSingleton, conjFractionalIdeal_conjFractionalIdeal] at h'
  · intro h
    have h' : conjFractionalIdeal
        (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (star x)) ≤
        conjFractionalIdeal 𝒜 := by
      intro z hz
      rw [← FractionalIdeal.mem_coeToSubmodule, conjFractionalIdeal,
        FractionalIdeal.coeToSubmodule_extended_eq_span]
        at hz ⊢
      exact Submodule.span_mono (Set.image_mono h) hz
    rwa [conjFractionalIdeal_spanSingleton, star_star] at h'

/-- The norm of any element of `ImagQuadField d` is nonnegative. -/
theorem norm_imagQuad_nonneg {d : ℕ} (z : ImagQuadField d) :
    0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  linarith [mul_self_nonneg z.re, mul_nonneg hd0 (mul_self_nonneg z.im),
    show z.re * z.re + 0 * z.re * z.im - ((-d : ℤ) : ℚ) * z.im * z.im =
      z.re * z.re + (d : ℚ) * (z.im * z.im) by push_cast; ring]

/-- The norm of any nonzero element of `ImagQuadField d` (`d > 0`) is strictly positive. -/
theorem norm_imagQuad_pos_of_ne_zero {d : ℕ} [NeZero d] {z : ImagQuadField d} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hxy : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact hz (QuadraticAlgebra.ext h.1 h.2)
  have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rcases hxy with hx | hy
  · linarith [mul_self_pos.mpr hx, mul_nonneg hd_pos.le (mul_self_nonneg z.im),
      show z.re * z.re + 0 * z.re * z.im - ((-d : ℤ) : ℚ) * z.im * z.im =
        z.re * z.re + (d : ℚ) * (z.im * z.im) by push_cast; ring]
  · linarith [mul_self_nonneg z.re, mul_pos hd_pos (mul_self_pos.mpr hy),
      show z.re * z.re + 0 * z.re * z.im - ((-d : ℤ) : ℚ) * z.im * z.im =
        z.re * z.re + (d : ℚ) * (z.im * z.im) by push_cast; ring]

private lemma norm_ratCast_imagQuad {d : ℕ} (r : ℚ) :
    QuadraticAlgebra.norm (r : ImagQuadField d) = r ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  have hre : (r : ImagQuadField d).re = r := by simp
  have him : (r : ImagQuadField d).im = 0 := by simp
  rw [hre, him]
  ring

private lemma norm_unit_ringOfIntegers_eq_one {d : ℕ} [NeZero d]
    (u : (𝓞 (ImagQuadField d))ˣ) :
    QuadraticAlgebra.norm ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) = 1 := by
  let θ_min := QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-d : ℤ))
  let θ_gen := QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-d : ℤ))
  have hnorm_int := NumberField.mul_ringOfIntegersQuadraticConj_unit_eq_one_or_neg_one
    θ_min θ_gen u
  rw [← ringConj_eq_quadraticConj] at hnorm_int
  have hnonneg := norm_imagQuad_nonneg ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d)
  rcases hnorm_int with h1 | hm1
  · have h1' := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) h1
    change ((u.1 * ringConj d u.1 : 𝓞 (ImagQuadField d)) : ImagQuadField d) = 1 at h1'
    rw [mul_ringConj_eq_norm] at h1'
    have hre := congr_arg QuadraticAlgebra.re h1'
    simpa [QuadraticAlgebra.re_one] using hre
  · exfalso
    have hm1' := congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hm1
    change ((u.1 * ringConj d u.1 : 𝓞 (ImagQuadField d)) : ImagQuadField d) = -1 at hm1'
    rw [mul_ringConj_eq_norm] at hm1'
    have hre := congr_arg QuadraticAlgebra.re hm1'
    have hneg1 : QuadraticAlgebra.norm ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) = -1 := by
      simpa [QuadraticAlgebra.re_one] using hre
    linarith

/-- Two rational principal fractional ideals in `ImagQuadField d` coincide iff their positive
rational generators are equal. -/
theorem spanSingleton_rat_eq_iff_of_pos {d : ℕ} [NeZero d] {p q : ℚ} (hp : 0 < p) (hq : 0 < q) :
    FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (p : ImagQuadField d) =
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (q : ImagQuadField d) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [FractionalIdeal.spanSingleton_eq_spanSingleton] at h
  obtain ⟨u, hu⟩ := h
  have hnorm_eq := congr_arg QuadraticAlgebra.norm hu
  rw [Units.smul_def, Algebra.smul_def, map_mul, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    at hnorm_eq
  rw [norm_unit_ringOfIntegers_eq_one u, one_mul, norm_ratCast_imagQuad, norm_ratCast_imagQuad]
    at hnorm_eq
  nlinarith

/-- For every nonzero ideal `I` of `𝓞 (ImagQuadField d)`, there exists a unique positive integer
`k` such that `I * conjIdeal I = Ideal.span {k}` (Section 1 line 139). -/
theorem exists_unique_pos_nat_mul_conjIdeal {d : ℕ} [NeZero d]
    {I : Ideal (𝓞 (ImagQuadField d))} (hI : I ≠ ⊥) :
    ∃! k : ℕ, 0 < k ∧ I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
  let θ_min := QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-d : ℤ))
  let θ_gen := QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-d : ℤ))
  have hprodI : I * conjIdeal I =
      Ideal.map (algebraMap ℤ (𝓞 (ImagQuadField d))) (Ideal.relNorm ℤ I) := by
    rw [conjIdeal, ringConj_eq_quadraticConj]
    exact NumberField.mul_map_ringOfIntegersQuadraticConj_eq_map_relNorm θ_min θ_gen I
  obtain ⟨m, hm⟩ := IsPrincipalIdealRing.principal (Ideal.relNorm ℤ I)
  have hm0 : m ≠ 0 := fun hm0 ↦ hI <| Ideal.relNorm_eq_bot_iff.mp <| by
    rw [hm, Submodule.span_singleton_eq_bot, hm0]
  let k : ℕ := m.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hm0
  have hspanZ : Ideal.relNorm ℤ I = Ideal.span {(k : ℤ)} := by
    rw [hm]
    rcases Int.natAbs_eq m with h | h
    · rw [← h]
    · rw [show m = -(k : ℤ) by omega]
      exact Ideal.span_singleton_neg (k : ℤ)
  have hprodI' : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
    rw [hprodI, hspanZ, Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨k, ⟨hk_pos, hprodI'⟩, ?_⟩
  rintro k' ⟨hk'_pos, hk'_eq⟩
  have hfrac_eq :
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((k' : ℚ) : ImagQuadField d) =
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((k : ℚ) : ImagQuadField d) := by
    have hcoe := congr_arg
      (fun J : Ideal (𝓞 (ImagQuadField d)) ↦
        (J : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)))
      (hk'_eq.symm.trans hprodI')
    simpa [FractionalIdeal.coeIdeal_span_singleton] using hcoe
  have hrat := (spanSingleton_rat_eq_iff_of_pos (d := d)
    (Nat.cast_pos.mpr hk'_pos) (Nat.cast_pos.mpr hk_pos)).mp hfrac_eq
  exact_mod_cast hrat

/-- For every nonzero fractional ideal `𝒜` of `ImagQuadField d`, `𝒜 * 𝒜̄` is generated by a unique
positive rational number. -/
theorem exists_unique_pos_rat_mul_conjFractionalIdeal {d : ℕ} [NeZero d]
    {𝒜 : FractionalIdeal (𝓞 (ImagQuadField d))⁰ (ImagQuadField d)} (h𝒜 : 𝒜 ≠ 0) :
    ∃! q : ℚ, 0 < q ∧
      𝒜 * conjFractionalIdeal 𝒜 =
        FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (q : ImagQuadField d) := by
  obtain ⟨a, I, ha0, hIeq⟩ := FractionalIdeal.exists_eq_spanSingleton_mul 𝒜
  have hI0 : I ≠ ⊥ := fun hbot ↦ h𝒜 (by rw [hIeq, hbot, FractionalIdeal.coeIdeal_bot, mul_zero])
  obtain ⟨n, ⟨hn_pos, hprodI'⟩, -⟩ := exists_unique_pos_nat_mul_conjIdeal hI0
  have ha_ne : ((a : 𝓞 (ImagQuadField d)) : ImagQuadField d) ≠ 0 := by simpa using ha0
  let na : ℚ := QuadraticAlgebra.norm ((a : 𝓞 (ImagQuadField d)) : ImagQuadField d)
  have hna_pos : 0 < na := norm_imagQuad_pos_of_ne_zero ha_ne
  let q : ℚ := (n : ℚ) / na
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hn_pos) hna_pos
  have hprod𝒜 : 𝒜 * conjFractionalIdeal 𝒜 =
      FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (q : ImagQuadField d) := by
    rw [hIeq, conjFractionalIdeal_mul, conjFractionalIdeal_spanSingleton,
      conjFractionalIdeal_coeIdeal]
    have hna_eq : (a : ImagQuadField d) * star (a : ImagQuadField d) = (na : ImagQuadField d) := by
      rw [← coe_ringConj]
      exact mul_ringConj_eq_norm a
    calc
      (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
            (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d) a)⁻¹ * ↑I) *
          (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
            (star (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d) a)⁻¹) *
            ↑(conjIdeal I))
        = (FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((a : ImagQuadField d)⁻¹) *
            FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
              (star ((a : ImagQuadField d)⁻¹))) *
            (↑I * ↑(conjIdeal I)) := by
          simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap]
          ring
      _ = FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
            (((a : ImagQuadField d) * star (a : ImagQuadField d))⁻¹) *
            ↑(I * conjIdeal I) := by
          rw [← map_mul, star_inv₀, ← mul_inv, FractionalIdeal.coeIdeal_mul]
      _ = FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ ((na : ImagQuadField d)⁻¹) *
            FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰
              ((n : ℚ) : ImagQuadField d) := by
          rw [hna_eq, hprodI', FractionalIdeal.coeIdeal_span_singleton]
          congr 2
      _ = FractionalIdeal.spanSingleton (𝓞 (ImagQuadField d))⁰ (q : ImagQuadField d) := by
          rw [← map_mul]
          congr 1
          dsimp only [q]
          push_cast
          ring
  refine ⟨q, ⟨hq_pos, hprod𝒜⟩, ?_⟩
  rintro q' ⟨hq'_pos, hq'_eq⟩
  exact (spanSingleton_rat_eq_iff_of_pos hq'_pos hq_pos).mp (hq'_eq.symm.trans hprod𝒜)

/-! #### Explicit Integral Basis `1, ω_d` and Integer Norm Form -/

/-- Canonical generator `ω_d : ImagQuadField d` of `𝓞 (ImagQuadField d)` in `E = ℚ(√(-d))`:
`√(-d)` when `d % 4 ≠ 3`, and `(1 + √(-d)) / 2` when `d % 4 = 3`. -/
def omegaField (d : ℕ) : ImagQuadField d :=
  if d % 4 = 3 then (1 / 2 : ℚ) • (1 + QuadraticAlgebra.omega) else QuadraticAlgebra.omega

private lemma re_omegaField_of_ne_three {d : ℕ} (hd4 : d % 4 ≠ 3) :
    (omegaField d).re = 0 := by
  simp [omegaField, hd4]

private lemma im_omegaField_of_ne_three {d : ℕ} (hd4 : d % 4 ≠ 3) :
    (omegaField d).im = 1 := by
  simp [omegaField, hd4]

private lemma re_omegaField_of_eq_three {d : ℕ} (hd4 : d % 4 = 3) :
    (omegaField d).re = 1 / 2 := by
  simp only [omegaField, hd4, ↓reduceIte, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega]
  norm_num

private lemma im_omegaField_of_eq_three {d : ℕ} (hd4 : d % 4 = 3) :
    (omegaField d).im = 1 / 2 := by
  simp only [omegaField, hd4, ↓reduceIte, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega]
  norm_num

private lemma isIntegral_omegaField (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    IsIntegral ℤ (omegaField d) := by
  have hsfZ : Squarefree (-d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hsf)
  by_cases hd4 : d % 4 = 3
  · rw [QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsfZ (by omega)]
    exact ⟨⟨0, by simp [re_omegaField_of_eq_three hd4, im_omegaField_of_eq_three hd4]⟩,
      ⟨1, by simp [im_omegaField_of_eq_three hd4]⟩⟩
  · rw [QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsfZ (by omega)]
    exact ⟨⟨0, by simp [re_omegaField_of_ne_three hd4]⟩,
      ⟨1, by simp [im_omegaField_of_ne_three hd4]⟩⟩

/-- Canonical integral basis generator `ω_d ∈ 𝓞 (ImagQuadField d)`:
`ω_d = √(-d)` if `d ≡ 1, 2 (mod 4)` and `ω_d = (1 + √(-d)) / 2` if `d ≡ 3 (mod 4)`. -/
def omegaInt {d : ℕ} [NeZero d] (hsf : Squarefree d) : 𝓞 (ImagQuadField d) :=
  ⟨omegaField d, isIntegral_omegaField d hsf⟩

/-- Coercing `omegaInt hsf` to `ImagQuadField d` yields `omegaField d`. -/
@[simp]
theorem coe_omegaInt {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    (omegaInt hsf : ImagQuadField d) = omegaField d := by
  rw [omegaInt]
  rfl

/-- Constructor `a + b ω_d` for elements of `𝓞 (ImagQuadField d)` in the basis `1, ω_d`. -/
def mkInt {d : ℕ} [NeZero d] (hsf : Squarefree d) (a b : ℤ) : 𝓞 (ImagQuadField d) :=
  (a : 𝓞 (ImagQuadField d)) + (b : 𝓞 (ImagQuadField d)) * omegaInt hsf

private lemma re_coe_mkInt_of_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 ≠ 3) (a b : ℤ) :
    (mkInt hsf a b : ImagQuadField d).re = (a : ℚ) := by
  have h : (mkInt hsf a b : ImagQuadField d) =
      (a : ImagQuadField d) + (b : ImagQuadField d) * omegaField d := by
    rw [mkInt]; push_cast; rfl
  rw [h]
  simp [re_omegaField_of_ne_three hd4, im_omegaField_of_ne_three hd4]

private lemma im_coe_mkInt_of_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 ≠ 3) (a b : ℤ) :
    (mkInt hsf a b : ImagQuadField d).im = (b : ℚ) := by
  have h : (mkInt hsf a b : ImagQuadField d) =
      (a : ImagQuadField d) + (b : ImagQuadField d) * omegaField d := by
    rw [mkInt]; push_cast; rfl
  rw [h]
  simp [re_omegaField_of_ne_three hd4, im_omegaField_of_ne_three hd4]

private lemma re_coe_mkInt_of_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) (a b : ℤ) :
    (mkInt hsf a b : ImagQuadField d).re = (a : ℚ) + (b : ℚ) / 2 := by
  have h : (mkInt hsf a b : ImagQuadField d) =
      (a : ImagQuadField d) + (b : ImagQuadField d) * omegaField d := by
    rw [mkInt]; push_cast; rfl
  rw [h]
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_intCast, re_omegaField_of_eq_three hd4, im_omegaField_of_eq_three hd4]
  ring

private lemma im_coe_mkInt_of_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) (a b : ℤ) :
    (mkInt hsf a b : ImagQuadField d).im = (b : ℚ) / 2 := by
  have h : (mkInt hsf a b : ImagQuadField d) =
      (a : ImagQuadField d) + (b : ImagQuadField d) * omegaField d := by
    rw [mkInt]; push_cast; rfl
  rw [h]
  simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_intCast, re_omegaField_of_eq_three hd4, im_omegaField_of_eq_three hd4]
  ring

/-- Coercion of `mkInt hsf a b` to `ImagQuadField d` when `d % 4 ≠ 3`. -/
theorem coe_mkInt_of_mod_four_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 ≠ 3)
    (a b : ℤ) :
    (mkInt hsf a b : ImagQuadField d) = (a : ℚ) • 1 + (b : ℚ) • QuadraticAlgebra.omega := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [re_coe_mkInt_of_ne_three hsf hd4, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega]
    ring
  · rw [im_coe_mkInt_of_ne_three hsf hd4, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega]
    ring

/-- Coercion of `mkInt hsf a b` to `ImagQuadField d` when `d % 4 = 3`. -/
theorem coe_mkInt_of_mod_four_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 = 3)
    (a b : ℤ) :
    (mkInt hsf a b : ImagQuadField d) =
      ((a : ℚ) + (b : ℚ) / 2) • 1 + ((b : ℚ) / 2) • QuadraticAlgebra.omega := by
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [re_coe_mkInt_of_eq_three hsf hd4, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega]
    ring
  · rw [im_coe_mkInt_of_eq_three hsf hd4, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega]
    ring

/-- `mkInt hsf 0 0 = 0`. -/
theorem mkInt_zero_zero {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    mkInt hsf 0 0 = 0 := by
  simp [mkInt]

/-- `mkInt hsf 1 0 = 1`. -/
theorem mkInt_one_zero {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    mkInt hsf 1 0 = 1 := by
  simp [mkInt]

/-- `mkInt hsf 0 1 = omegaInt hsf`. -/
@[simp]
theorem mkInt_zero_one {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    mkInt hsf 0 1 = omegaInt hsf := by
  simp [mkInt]

/-- `mkInt hsf n 0` equals the integer cast `(n : 𝓞 E)`. -/
@[simp]
theorem mkInt_intCast_zero {d : ℕ} [NeZero d] (hsf : Squarefree d) (n : ℤ) :
    mkInt hsf n 0 = (n : 𝓞 (ImagQuadField d)) := by
  simp [mkInt]

/-- Addition of `mkInt` elements adds coordinates. -/
theorem mkInt_add {d : ℕ} [NeZero d] (hsf : Squarefree d) (a₁ b₁ a₂ b₂ : ℤ) :
    mkInt hsf a₁ b₁ + mkInt hsf a₂ b₂ = mkInt hsf (a₁ + a₂) (b₁ + b₂) := by
  simp only [mkInt, Int.cast_add]; ring

/-- Negation of `mkInt` negates coordinates. -/
theorem mkInt_neg {d : ℕ} [NeZero d] (hsf : Squarefree d) (a b : ℤ) :
    -mkInt hsf a b = mkInt hsf (-a) (-b) := by
  simp only [mkInt, Int.cast_neg]; ring

/-- Integer scalar multiplication on `mkInt`. -/
theorem zsmul_mkInt {d : ℕ} [NeZero d] (hsf : Squarefree d) (c a b : ℤ) :
    c • mkInt hsf a b = mkInt hsf (c * a) (c * b) := by
  simp only [mkInt, zsmul_eq_mul, Int.cast_mul]; ring

/-- Uniqueness of integral coordinates in `1, ω_d`. -/
@[simp]
theorem mkInt_inj {d : ℕ} [NeZero d] {hsf : Squarefree d} {a₁ b₁ a₂ b₂ : ℤ} :
    mkInt hsf a₁ b₁ = mkInt hsf a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hre : (mkInt hsf a₁ b₁ : ImagQuadField d).re = (mkInt hsf a₂ b₂ : ImagQuadField d).re :=
    congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d).re) h
  have him : (mkInt hsf a₁ b₁ : ImagQuadField d).im = (mkInt hsf a₂ b₂ : ImagQuadField d).im :=
    congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d).im) h
  by_cases hd4 : d % 4 = 3
  · rw [re_coe_mkInt_of_eq_three hsf hd4, re_coe_mkInt_of_eq_three hsf hd4] at hre
    rw [im_coe_mkInt_of_eq_three hsf hd4, im_coe_mkInt_of_eq_three hsf hd4] at him
    have hbQ : (b₁ : ℚ) = (b₂ : ℚ) := by linarith
    have haQ : (a₁ : ℚ) = (a₂ : ℚ) := by linarith
    exact ⟨by exact_mod_cast haQ, by exact_mod_cast hbQ⟩
  · rw [re_coe_mkInt_of_ne_three hsf hd4, re_coe_mkInt_of_ne_three hsf hd4] at hre
    rw [im_coe_mkInt_of_ne_three hsf hd4, im_coe_mkInt_of_ne_three hsf hd4] at him
    exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

/-- Every element of `𝓞 (ImagQuadField d)` is of the form `a + b ω_d` for integers `a, b`. -/
theorem exists_mkInt {d : ℕ} [NeZero d] (hsf : Squarefree d) (x : 𝓞 (ImagQuadField d)) :
    ∃ a b : ℤ, mkInt hsf a b = x := by
  have hsfZ : Squarefree (-d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hsf)
  by_cases hd4 : d % 4 = 3
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      (QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsfZ (by omega) (x : ImagQuadField d)).mp
        x.isIntegral_coe
    refine ⟨a, b, NumberField.RingOfIntegers.coe_injective ?_⟩
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, re_coe_mkInt_of_eq_three hsf hd4]
      linarith
    · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, im_coe_mkInt_of_eq_three hsf hd4]
      linarith
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      (QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsfZ (by omega) (x : ImagQuadField d)).mp
        x.isIntegral_coe
    refine ⟨a, b, NumberField.RingOfIntegers.coe_injective ?_⟩
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, re_coe_mkInt_of_ne_three hsf hd4]
      exact ha.symm
    · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap, im_coe_mkInt_of_ne_three hsf hd4]
      exact hb.symm

/-- Multiplication formula for `mkInt` when `d ≡ 1, 2 (mod 4)`. -/
theorem mkInt_mul_of_mod_four_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 ≠ 3)
    (s t a b : ℤ) :
    mkInt hsf s t * mkInt hsf a b = mkInt hsf (s * a - (d : ℤ) * t * b) (t * a + s * b) := by
  apply NumberField.RingOfIntegers.coe_injective
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    change ((mkInt hsf s t : ImagQuadField d) * (mkInt hsf a b : ImagQuadField d)).re =
      (mkInt hsf (s * a - (d : ℤ) * t * b) (t * a + s * b) : ImagQuadField d).re
    simp only [QuadraticAlgebra.re_mul, re_coe_mkInt_of_ne_three hsf hd4,
      im_coe_mkInt_of_ne_three hsf hd4]
    push_cast
    ring
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    change ((mkInt hsf s t : ImagQuadField d) * (mkInt hsf a b : ImagQuadField d)).im =
      (mkInt hsf (s * a - (d : ℤ) * t * b) (t * a + s * b) : ImagQuadField d).im
    simp only [QuadraticAlgebra.im_mul, re_coe_mkInt_of_ne_three hsf hd4,
      im_coe_mkInt_of_ne_three hsf hd4]
    push_cast
    ring

/-- Multiplication formula for `mkInt` when `d ≡ 3 (mod 4)`. -/
theorem mkInt_mul_of_mod_four_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d) (hd4 : d % 4 = 3)
    (s t a b : ℤ) :
    mkInt hsf s t * mkInt hsf a b =
      mkInt hsf (s * a - ((1 + (d : ℤ)) / 4) * t * b) (t * a + (s + t) * b) := by
  apply NumberField.RingOfIntegers.coe_injective
  have hdiv : (4 : ℤ) ∣ 1 + (d : ℤ) := by omega
  have hmul : (4 : ℚ) * (((1 + (d : ℤ)) / 4 : ℤ) : ℚ) = 1 + (d : ℚ) := by
    exact_mod_cast Int.mul_ediv_cancel' hdiv
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    change ((mkInt hsf s t : ImagQuadField d) * (mkInt hsf a b : ImagQuadField d)).re =
      (mkInt hsf (s * a - ((1 + (d : ℤ)) / 4) * t * b) (t * a + (s + t) * b) : ImagQuadField d).re
    simp only [QuadraticAlgebra.re_mul, re_coe_mkInt_of_eq_three hsf hd4,
      im_coe_mkInt_of_eq_three hsf hd4]
    push_cast
    linarith [congr_arg (fun q : ℚ ↦ q * (t : ℚ) * (b : ℚ) / 4) hmul]
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    change ((mkInt hsf s t : ImagQuadField d) * (mkInt hsf a b : ImagQuadField d)).im =
      (mkInt hsf (s * a - ((1 + (d : ℤ)) / 4) * t * b) (t * a + (s + t) * b) : ImagQuadField d).im
    simp only [QuadraticAlgebra.im_mul, re_coe_mkInt_of_eq_three hsf hd4,
      im_coe_mkInt_of_eq_three hsf hd4]
    push_cast
    ring

/-- Conjugation formula on `mkInt` when `d ≡ 1, 2 (mod 4)`: `conj(a + b √(-d)) = a - b √(-d)`. -/
theorem ringConj_mkInt_of_mod_four_ne_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 ≠ 3) (a b : ℤ) :
    ringConj d (mkInt hsf a b) = mkInt hsf a (-b) := by
  apply NumberField.RingOfIntegers.coe_injective
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_ringConj, QuadraticAlgebra.re_star]
    simp [re_coe_mkInt_of_ne_three hsf hd4]
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_ringConj, QuadraticAlgebra.im_star]
    simp [im_coe_mkInt_of_ne_three hsf hd4]

/-- Conjugation formula on `mkInt` when `d ≡ 3 (mod 4)`:
`conj(a + b (1 + √(-d))/2) = (a + b) - b (1 + √(-d))/2`. -/
theorem ringConj_mkInt_of_mod_four_eq_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) (a b : ℤ) :
    ringConj d (mkInt hsf a b) = mkInt hsf (a + b) (-b) := by
  apply NumberField.RingOfIntegers.coe_injective
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_ringConj, QuadraticAlgebra.re_star]
    simp only [re_coe_mkInt_of_eq_three hsf hd4, zero_mul, add_zero]
    push_cast; ring
  · rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_ringConj, QuadraticAlgebra.im_star]
    simp only [im_coe_mkInt_of_eq_three hsf hd4]
    push_cast; ring

/-- Integer norm form `Q_d(a, b) = N(a + b ω_d)` on `ℤ × ℤ`:
`a^2 + d b^2` when `d % 4 ≠ 3`, and `a^2 + a b + ((1 + d) / 4) b^2` when `d % 4 = 3`. -/
@[expose] def quadNormInt (d : ℕ) (a b : ℤ) : ℤ :=
  if d % 4 = 3 then a ^ 2 + a * b + ((1 + (d : ℤ)) / 4) * b ^ 2
  else a ^ 2 + (d : ℤ) * b ^ 2

/-- Definitional unfolding of `quadNormInt`. -/
theorem quadNormInt_def (d : ℕ) (a b : ℤ) :
    quadNormInt d a b =
      if d % 4 = 3 then a ^ 2 + a * b + ((1 + (d : ℤ)) / 4) * b ^ 2
      else a ^ 2 + (d : ℤ) * b ^ 2 := by
  rw [quadNormInt]

/-- Evaluation of `quadNormInt d a b` when `d % 4 = 3`. -/
theorem quadNormInt_of_mod_four_eq_three {d : ℕ} (hd4 : d % 4 = 3) (a b : ℤ) :
    quadNormInt d a b = a ^ 2 + a * b + ((1 + (d : ℤ)) / 4) * b ^ 2 := by
  simp [quadNormInt, hd4]

/-- Evaluation of `quadNormInt d a b` when `d % 4 ≠ 3`. -/
theorem quadNormInt_of_mod_four_ne_three {d : ℕ} (hd4 : d % 4 ≠ 3) (a b : ℤ) :
    quadNormInt d a b = a ^ 2 + (d : ℤ) * b ^ 2 := by
  simp [quadNormInt, hd4]

/-- `quadNormInt d 0 0 = 0`. -/
theorem quadNormInt_zero (d : ℕ) : quadNormInt d 0 0 = 0 := by
  rw [quadNormInt_def]
  split_ifs <;> ring

/-- `quadNormInt d a 0 = a ^ 2`. -/
@[simp]
theorem quadNormInt_intCast_zero (d : ℕ) (a : ℤ) : quadNormInt d a 0 = a ^ 2 := by
  rw [quadNormInt_def]
  split_ifs <;> ring

/-- `quadNormInt d (k * a) (k * b) = k ^ 2 * quadNormInt d a b`. -/
theorem quadNormInt_mul_left (d : ℕ) (k a b : ℤ) :
    quadNormInt d (k * a) (k * b) = k ^ 2 * quadNormInt d a b := by
  rw [quadNormInt_def, quadNormInt_def]
  split_ifs <;> ring

/-- Rational norm of `mkInt hsf a b` equals `(quadNormInt d a b : ℚ)`. -/
theorem norm_coe_mkInt {d : ℕ} [NeZero d] (hsf : Squarefree d) (a b : ℤ) :
    QuadraticAlgebra.norm (mkInt hsf a b : ImagQuadField d) = (quadNormInt d a b : ℚ) := by
  rw [quadNormInt, QuadraticAlgebra.norm_def]
  split_ifs with hd4
  · rw [re_coe_mkInt_of_eq_three hsf hd4, im_coe_mkInt_of_eq_three hsf hd4]
    have hdiv : (4 : ℤ) ∣ 1 + (d : ℤ) := by omega
    have hmul : (4 : ℚ) * (((1 + (d : ℤ)) / 4 : ℤ) : ℚ) = 1 + (d : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' hdiv
    push_cast
    linarith [congr_arg (fun q : ℚ ↦ q * (b : ℚ) ^ 2 / 4) hmul]
  · rw [re_coe_mkInt_of_ne_three hsf hd4, im_coe_mkInt_of_ne_three hsf hd4]
    push_cast
    ring

/-- Product `mkInt hsf a b * ringConj d (mkInt hsf a b)` in `𝓞 E` equals `(quadNormInt d a b)`. -/
theorem mkInt_mul_ringConj {d : ℕ} [NeZero d] (hsf : Squarefree d) (a b : ℤ) :
    mkInt hsf a b * ringConj d (mkInt hsf a b) = (quadNormInt d a b : 𝓞 (ImagQuadField d)) := by
  apply NumberField.RingOfIntegers.coe_injective
  rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, mul_ringConj_eq_norm, norm_coe_mkInt]
  simp

/-- `4 * quadNormInt d a b` completed-square identity:
`(2 a + b)^2 + d b^2` if `d % 4 = 3`, and `4 a^2 + 4 d b^2` otherwise. -/
theorem four_mul_quadNormInt (d : ℕ) (a b : ℤ) :
    4 * quadNormInt d a b =
      if d % 4 = 3 then (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2
      else 4 * a ^ 2 + 4 * (d : ℤ) * b ^ 2 := by
  rw [quadNormInt]
  split_ifs with hd4
  · have hdiv : (4 : ℤ) ∣ 1 + (d : ℤ) := by omega
    have hmul := Int.mul_ediv_cancel' hdiv
    nlinarith
  · ring

/-- `quadNormInt d a b` is always nonnegative. -/
theorem quadNormInt_nonneg (d : ℕ) (a b : ℤ) : 0 ≤ quadNormInt d a b := by
  have h4 := four_mul_quadNormInt d a b
  split_ifs at h4 with hd4
  · have : 0 ≤ (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
    omega
  · have : 0 ≤ 4 * a ^ 2 + 4 * (d : ℤ) * b ^ 2 :=
      add_nonneg (mul_nonneg (by decide) (sq_nonneg _))
        (mul_nonneg (by omega) (sq_nonneg _))
    omega

/-- Divisibility of `mkInt` by an integer `k` in `𝓞 (ImagQuadField d)` is coordinatewise. -/
theorem intCast_dvd_mkInt_iff {d : ℕ} [NeZero d] (hsf : Squarefree d) {k a b : ℤ} :
    (k : 𝓞 (ImagQuadField d)) ∣ mkInt hsf a b ↔ k ∣ a ∧ k ∣ b := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, v, rfl⟩ := exists_mkInt hsf z
    rw [← mkInt_intCast_zero hsf k] at hz
    by_cases hd4 : d % 4 = 3
    · rw [mkInt_mul_of_mod_four_eq_three hsf hd4] at hz
      obtain ⟨ha, hb⟩ := mkInt_inj.mp hz
      exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩⟩
    · rw [mkInt_mul_of_mod_four_ne_three hsf hd4] at hz
      obtain ⟨ha, hb⟩ := mkInt_inj.mp hz
      exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    refine ⟨mkInt hsf u v, ?_⟩
    simpa [zsmul_eq_mul] using (zsmul_mkInt hsf k u v).symm

/-- If `z ∈ ImagQuadField d` (`d > 0`) is integral over `ℤ`, then `QuadraticAlgebra.norm z` is a
nonnegative integer. -/
theorem exists_nat_norm_eq_of_isIntegral {d : ℕ} [NeZero d] {z : ImagQuadField d}
    (hz : IsIntegral ℤ z) : ∃ k : ℕ, QuadraticAlgebra.norm z = (k : ℚ) := by
  let zi : 𝓞 (ImagQuadField d) := ⟨z, hz⟩
  let θ_min := QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-d : ℤ))
  let θ_gen := QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-d : ℤ))
  have hisIntQ : IsIntegral ℤ (QuadraticAlgebra.norm z) := by
    have h_eq : QuadraticAlgebra.norm z = Algebra.norm ℚ z := by
      apply (algebraMap ℚ (ImagQuadField d)).injective
      have h1 := NumberField.algebraMap_norm_eq_mul_ringOfIntegersQuadraticConj θ_min θ_gen zi
      rw [← ringConj_eq_quadraticConj] at h1
      change (algebraMap ℚ (ImagQuadField d)) (Algebra.norm ℚ z) =
        ((zi * ringConj d zi : 𝓞 (ImagQuadField d)) : ImagQuadField d) at h1
      rw [mul_ringConj_eq_norm] at h1
      exact h1.symm
    rw [h_eq, show z = algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d) zi from rfl,
      ← Algebra.coe_norm_int]
    exact isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hisIntQ
  have hmQ : (m : ℚ) = QuadraticAlgebra.norm z := by simpa using hm
  have hm0 : 0 ≤ m := by
    have hnn := norm_imagQuad_nonneg z
    rw [← hmQ] at hnn
    exact_mod_cast hnn
  exact ⟨m.toNat, by rw [← hmQ]; exact_mod_cast (Int.toNat_of_nonneg hm0).symm⟩

end FieldModel

end Papers.arxiv_2111_10825
