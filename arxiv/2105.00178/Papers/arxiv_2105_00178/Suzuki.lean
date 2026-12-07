module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Puchinger, Johan Rosenkilde, Grigory
   Solomatov, "Improved Power Decoding of Algebraic Geometry Codes", arXiv:2105.00178 (v2),
   https://arxiv.org/abs/2105.00178. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Isomorphisms
import Papers.arxiv_2105_00178.CurveExtensions
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.FieldTheory.ArtinSchreier.Additive
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Different.Hilbert
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Suzuki Function Field `S_q : y ^ q + y = x ^ q₀ * (x ^ q + x)`

Existence, irreducibility, genus `g = q₀ * (q - 1)`, rational place count `q ^ 2 + 1` over `𝔽_q`,
rational place count `25` for `S_1` (`q₀ = 1`, `q = 2`) over `𝔽_{16}`, and strict inequality
`q ^ 2 + 1 < Nat.card {P // P.degree = 1}` over `𝔽_{q^4}` for `q = 2 * q₀ ^ 2 > 2`
(`arXiv:2105.00178v2`, Section 6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00178.IsSuzukiCoordinates`, `Papers.arxiv_2105_00178.suzukiPoly`,
  `Papers.arxiv_2105_00178.irreducible_suzukiPoly`,
  `Papers.arxiv_2105_00178.SuzukiFunctionField`,
  `Papers.arxiv_2105_00178.exists_suzukiFunctionField`: defining equation, irreducibility, and
  concrete construction of `S_q`.
- `Papers.arxiv_2105_00178.suzuki_genus_eq`: genus formula `g = q₀ * (q - 1)`.
- `Papers.arxiv_2105_00178.suzuki_natCard_degree_one_places`: `q ^ 2 + 1` rational places over
  `𝔽_q`.
- `Papers.arxiv_2105_00178.suzuki_q_eq_two_over_gf16_natCard_degree_one_places`: `25` rational
  places for `S_1` over `𝔽_{16}`.
- `Papers.arxiv_2105_00178.suzuki_q_eq_eight_over_gf4096_natCard_degree_one_places_gt`: strictly
  more than `65 = 8 ^ 2 + 1` rational places for `S_8` (`q₀ = 2`, `q = 8 > 2`) over `𝔽_{8^4}`.

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`, Section 6,
  Suzuki function field bullet and Table 1 Rows 5–8): `IsSuzukiCoordinates`, `SuzukiFunctionField`,
  `suzuki_genus_eq`, `suzuki_natCard_degree_one_places`,
  `suzuki_q_eq_two_over_gf16_natCard_degree_one_places`,
  `suzuki_q_eq_eight_over_gf4096_natCard_degree_one_places_gt`.

## Formalization Notes

- Section 6 states `q ^ 2 + 1` rational places over `𝔽_{q^4}` for `S_q` (`q = 2 * q₀ ^ 2 > 2`),
  whereas `q ^ 2 + 1` holds over `𝔽_q` and strictly more rational places exist over `𝔽_{q^4}`
  (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2105_00178

open Polynomial
open scoped IntermediateField

universe u

/-- **Suzuki coordinates** with parameter `q₀`: `x` is transcendental over `K`, `x` and `y`
generate `F` over `K`, and `y ^ q + y = x ^ q₀ * (x ^ q + x)` where `q = 2 * q₀ ^ 2`. -/
structure IsSuzukiCoordinates (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    (q₀ : ℕ) (x y : F) : Prop where
  /-- `x` is transcendental over `K`. -/
  transcendental_x : Transcendental K x
  /-- `x` and `y` generate `F` over `K`. -/
  adjoin_eq_top : K⟮x, y⟯ = ⊤
  /-- The Suzuki equation `y ^ q + y = x ^ q₀ * (x ^ q + x)` with `q = 2 * q₀ ^ 2`. -/
  equation : y ^ (2 * q₀ ^ 2) + y = x ^ q₀ * (x ^ (2 * q₀ ^ 2) + x)

namespace IsSuzukiCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {q₀ : ℕ} {x y : F}
variable (h : IsSuzukiCoordinates K q₀ x y)
include h

/-- `y` generates `F` over `K(x)`. -/
theorem adjoin_adjoin_eq_top : K⟮x⟯⟮y⟯ = ⊤ :=
  IntermediateField.restrictScalars_injective K <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, h.adjoin_eq_top,
      IntermediateField.restrictScalars_top]

/-- `y` is integral over `K(x)`. -/
theorem isIntegral_adjoin_x : IsIntegral K⟮x⟯ y := by
  rcases Nat.eq_zero_or_pos q₀ with rfl | hq₀
  · have hgen := IntermediateField.AdjoinSimple.algebraMap_gen K x
    have hy : y = algebraMap K⟮x⟯ F (IntermediateField.AdjoinSimple.gen K x) := by
      have heq := h.equation
      simp at heq
      rw [hgen]
      linear_combination heq
    exact hy ▸ isIntegral_algebraMap
  · have hq : 1 < 2 * q₀ ^ 2 := by nlinarith
    set q := 2 * q₀ ^ 2
    set u : K⟮x⟯ := IntermediateField.AdjoinSimple.gen K x ^ q₀ *
      (IntermediateField.AdjoinSimple.gen K x ^ q + IntermediateField.AdjoinSimple.gen K x)
    have hmon : (X ^ q + X - C u : K⟮x⟯[X]).Monic := by
      rw [add_sub_assoc]
      exact monic_X_pow_add ((degree_X_sub_C_le u).trans_lt (by exact_mod_cast hq))
    refine ⟨X ^ q + X - C u, hmon, ?_⟩
    rw [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [u, q, map_mul, map_add, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    exact sub_eq_zero.mpr h.equation

/-- `F` is finite-dimensional over `K(x)`. -/
theorem finiteDimensional_adjoin_x : FiniteDimensional K⟮x⟯ F := by
  have := IntermediateField.adjoin.finiteDimensional h.isIntegral_adjoin_x
  rw [h.adjoin_adjoin_eq_top] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- A field with Suzuki coordinates is an algebraic function field over `K`. -/
theorem isFunctionField : TauCeti.IsFunctionField K F :=
  have := h.finiteDimensional_adjoin_x
  h.transcendental_x.isFunctionField_adjoin.finite_extension

end IsSuzukiCoordinates

/-- The defining polynomial `Y ^ q + Y - X ^ q₀ * (X ^ q + X)` of the Suzuki function field
over `RatFunc K`, where `q = 2 * q₀ ^ 2`. -/
noncomputable def suzukiPoly (K : Type*) [Field K] (q₀ : ℕ) : (RatFunc K)[X] :=
  X ^ (2 * q₀ ^ 2) + X - C (RatFunc.X ^ q₀ * (RatFunc.X ^ (2 * q₀ ^ 2) + RatFunc.X))

/-- Existence of a Suzuki function field `S_q : y ^ q + y = x ^ q₀ * (x ^ q + x)` over any
field `K` and any `q₀ = 2 ^ r`. -/
theorem exists_suzukiFunctionField (K : Type u) [Field K]
    {r q₀ : ℕ} (hq₀ : q₀ = 2 ^ r) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F),
      TauCeti.IsFunctionField K F ∧ ∃ x y : F, IsSuzukiCoordinates K q₀ x y := by
  classical
  have : 1 ≤ q₀ := hq₀ ▸ Nat.one_le_two_pow
  have hq : 1 < 2 * q₀ ^ 2 := by nlinarith
  set q := 2 * q₀ ^ 2
  let L := AlgebraicClosure (RatFunc K)
  let a : L := algebraMap (RatFunc K) L RatFunc.X
  let f : (RatFunc K)[X] := suzukiPoly K q₀
  have hdeg : f.degree = q := by
    dsimp [f, suzukiPoly]
    rw [add_sub_assoc, degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast hq)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero L f
    (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
  let E := IntermediateField.adjoin K {a, b}
  let x : E := ⟨a, IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)⟩
  let y : E := ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)⟩
  have hcoord : IsSuzukiCoordinates K q₀ x y := by
    refine ⟨?_, ?_, ?_⟩
    · have ha : Transcendental K a :=
        (transcendental_algebraMap_iff (algebraMap (RatFunc K) L).injective).mpr
          RatFunc.transcendental_X
      exact fun hx ↦ ha ((isAlgebraic_algHom_iff E.val E.val.injective).mpr hx)
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, Set.image_pair,
        ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
      rfl
    · apply Subtype.ext
      have hb' : b ^ q + b - a ^ q₀ * (a ^ q + a) = 0 := by
        simpa [f, suzukiPoly, a, q] using hb
      exact sub_eq_zero.mp hb'
  exact ⟨E, inferInstance, inferInstance, hcoord.isFunctionField, x, y, hcoord⟩

private theorem suzuki_w_equation {F : Type*} [Field F] [CharP F 2]
    {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2) {x y : F}
    (heq : y ^ q + y = x ^ q₀ * (x ^ q + x)) :
    let v := y ^ (2 * q₀) + x ^ (2 * q₀ + 1)
    let w := x * y ^ (2 * q₀) + v ^ (2 * q₀)
    v ^ (2 * q₀) = y ^ 2 + x ^ (2 * q₀ + 2) ∧
      w = x * y ^ (2 * q₀) + y ^ 2 + x ^ (2 * q₀ + 2) ∧
      w ^ q + w = (x ^ q + x) * y ^ (2 * q₀) := by
  have : ExpChar F 2 := inferInstance
  have add_sq_char2 (u v : F) : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
    linear_combination (u * v) * (CharP.cast_eq_zero F 2)
  have h2q₀ : 2 * q₀ = 2 ^ (r + 1) := by rw [hq₀, pow_succ']
  have hqpow : q = 2 ^ (2 * r + 1) := by rw [hq, hq₀]; ring
  have hmul1 : (2 * q₀) * (2 * q₀) = 2 * q := by rw [hq]; ring
  have hmul2 : (2 * q₀ + 1) * (2 * q₀) = 2 * q + 2 * q₀ := by rw [hq]; ring
  have hmul3 : q₀ * (2 * q₀) = q := by rw [hq]; ring
  have hmul5 : (2 * q₀ + 2) * q = 2 * q₀ * q + 2 * q := by ring
  have hy2q : y ^ (2 * q) = y ^ 2 + x ^ (2 * q + 2 * q₀) + x ^ (2 * q₀ + 2) := by
    have hsq := congrArg (· ^ 2) heq
    rw [add_sq_char2, mul_pow, add_sq_char2, ← pow_mul, ← pow_mul, ← pow_mul] at hsq
    have hexp1 : q * 2 = 2 * q := by ring
    have hexp2 : q₀ * 2 = 2 * q₀ := by ring
    rw [hexp1, hexp2, mul_add, ← pow_add, ← pow_add] at hsq
    have hpow_comm : x ^ (2 * q₀ + 2 * q) = x ^ (2 * q + 2 * q₀) := by ring
    rw [hpow_comm] at hsq
    have hc2 : (y ^ 2 : F) + y ^ 2 = 0 := CharTwo.add_self_eq_zero _
    linear_combination hsq - hc2
  intro v w
  have hv : v ^ (2 * q₀) = y ^ 2 + x ^ (2 * q₀ + 2) := by
    dsimp [v]
    rw [h2q₀, add_pow_expChar_pow, ← h2q₀, ← pow_mul, ← pow_mul, hmul1, hmul2, hy2q]
    have hcancel : x ^ (2 * q + 2 * q₀) + x ^ (2 * q + 2 * q₀) = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination hcancel
  have hw : w = x * y ^ (2 * q₀) + y ^ 2 + x ^ (2 * q₀ + 2) := by
    dsimp [w]
    rw [hv]
    ring
  refine ⟨hv, hw, ?_⟩
  have hyq2q₀ : y ^ (2 * q₀ * q) = y ^ (2 * q₀) + x ^ (2 * q₀ * q + q) + x ^ (q + 2 * q₀) := by
    have hpow := congrArg (· ^ (2 * q₀)) heq
    rw [h2q₀, add_pow_expChar_pow, mul_pow, add_pow_expChar_pow, ← h2q₀,
      ← pow_mul, ← pow_mul, ← pow_mul, show q * (2 * q₀) = 2 * q₀ * q by ring, hmul3,
      mul_add, ← pow_add, ← pow_add, show q + 2 * q₀ * q = 2 * q₀ * q + q by ring] at hpow
    have hc1 : (y ^ (2 * q₀) : F) + y ^ (2 * q₀) = 0 := CharTwo.add_self_eq_zero _
    linear_combination hpow - hc1
  rw [hw, hqpow, add_pow_expChar_pow, add_pow_expChar_pow, mul_pow, ← hqpow,
    ← pow_mul, ← pow_mul, ← pow_mul, hmul5, hyq2q₀,
    mul_add, mul_add, ← pow_add, ← pow_add,
    show q + (2 * q₀ * q + q) = 2 * q₀ * q + 2 * q by ring,
    show q + (q + 2 * q₀) = 2 * q + 2 * q₀ by ring, hy2q]
  have hc1 : x ^ (2 * q₀ * q + 2 * q) + x ^ (2 * q₀ * q + 2 * q) = 0 :=
    CharTwo.add_self_eq_zero _
  have hc2 : x ^ (2 * q + 2 * q₀) + x ^ (2 * q + 2 * q₀) = 0 := CharTwo.add_self_eq_zero _
  have hc3 : (y ^ 2 : F) + y ^ 2 = 0 := CharTwo.add_self_eq_zero _
  have hc4 : x ^ (2 * q₀ + 2) + x ^ (2 * q₀ + 2) = 0 := CharTwo.add_self_eq_zero _
  linear_combination hc1 + hc2 + hc3 + hc4

private theorem suzuki_infty_totallyRamified {K F : Type*} [Field K] [Field F] [Algebra K F]
    [CharP K 2] {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2) {x y : F}
    (h : IsSuzukiCoordinates K q₀ x y) :
    let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
    let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
    have := h.finiteDimensional_adjoin_x
    have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
    Module.finrank (RatFunc K) F = q ∧
      ∀ P' : TauCeti.Place K F, P'.restrict K (RatFunc K) = TauCeti.Place.infty K →
        TauCeti.Place.IsTotallyRamified (RatFunc K) P' ∧
          P'.ord x = -(q : ℤ) ∧
          P'.ord (x * y ^ (2 * q₀) + (y ^ (2 * q₀) + x ^ (2 * q₀ + 1)) ^ (2 * q₀)) =
            -(q + 2 * q₀ + 1 : ℤ) := by
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField
  have h1_le : 1 ≤ q₀ := hq₀ ▸ Nat.one_le_two_pow
  have hq1 : 1 < q := by rw [hq]; nlinarith
  have hqpos : 0 < q := by omega
  have heq : y ^ q + y = x ^ q₀ * (x ^ q + x) := hq ▸ h.equation
  obtain ⟨_, _, hw_eq⟩ := suzuki_w_equation hq₀ hq heq
  set w := x * y ^ (2 * q₀) + (y ^ (2 * q₀) + x ^ (2 * q₀ + 1)) ^ (2 * q₀)
  have hle_fin : Module.finrank (RatFunc K) F ≤ q := by
    rw [← TauCeti.finrank_adjoin_algebraMap_X (k := K) (F := F),
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    have hint := h.isIntegral_adjoin_x
    set u : K⟮x⟯ := IntermediateField.AdjoinSimple.gen K x ^ q₀ *
      (IntermediateField.AdjoinSimple.gen K x ^ q + IntermediateField.AdjoinSimple.gen K x)
    have hltC : (X - C u : K⟮x⟯[X]).degree < q :=
      (degree_X_sub_C_le u).trans_lt (by exact_mod_cast hq1)
    have hmon : (X ^ q + X - C u : K⟮x⟯[X]).Monic := by
      rw [add_sub_assoc]
      exact monic_X_pow_add hltC
    have hnat : (X ^ q + X - C u : K⟮x⟯[X]).natDegree = q := by
      rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]),
        natDegree_X_pow]
    rw [← IntermediateField.finrank_top', ← h.adjoin_adjoin_eq_top,
      IntermediateField.adjoin.finrank hint, ← hnat]
    refine natDegree_le_of_dvd (minpoly.dvd K⟮x⟯ y ?_) hmon.ne_zero
    rw [map_sub, map_add, map_pow, aeval_X, aeval_C]
    simp only [u, map_mul, map_add, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    exact sub_eq_zero.mpr heq
  have hplace : ∀ P' : TauCeti.Place K F, P'.restrict K (RatFunc K) = TauCeti.Place.infty K →
      TauCeti.Place.IsTotallyRamified (RatFunc K) P' ∧
        P'.ord x = -(q : ℤ) ∧ P'.ord w = -(q + 2 * q₀ + 1 : ℤ) := by
    intro P' hP'
    set e := TauCeti.Place.ramificationIdx (RatFunc K) P'
    have hepos : (0 : ℤ) < e := by exact_mod_cast TauCeti.Place.ramificationIdx_pos (RatFunc K) P'
    have hordx : P'.ord x = -(e : ℤ) := by
      have hx_alg : x = algebraMap (RatFunc K) F RatFunc.X :=
        (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_x).symm
      rw [hx_alg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P' RatFunc.X, hP',
        TauCeti.Place.ord_infty, RatFunc.intDegree_X]
      ring
    have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
    have hordxq : P'.ord (x ^ q + x) = -(q : ℤ) * e := by
      have hlt : P'.ord (x ^ q) < P'.ord x := by
        rw [P'.ord_pow, hordx]
        have : (1 : ℤ) < q := by exact_mod_cast hq1
        nlinarith
      rw [P'.ord_add_eq_min_of_ord_ne (pow_ne_zero q hx0) hx0 hlt.ne, min_eq_left hlt.le,
        P'.ord_pow, hordx]
      ring
    have hord_rhs : P'.ord (y ^ q + y) = -(q + q₀ : ℤ) * e := by
      rw [heq, P'.ord_mul (pow_ne_zero q₀ hx0) (by
        intro h0
        rw [h0, P'.ord_zero] at hordxq
        nlinarith), P'.ord_pow, hordx, hordxq]
      ring
    have hordy_neg : P'.ord y < 0 := by
      by_contra hy_nonneg
      have hymem : y ∈ P'.integers := P'.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hy_nonneg)
      have hmem : y ^ q + y ∈ P'.integers := add_mem (pow_mem hymem q) hymem
      have := P'.mem_integers_iff_ord_nonneg.mp hmem
      rw [hord_rhs] at this
      have : (0 : ℤ) < q + q₀ := by positivity
      nlinarith
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hordy_neg
    have hordy : (q : ℤ) * P'.ord y = -(q + q₀ : ℤ) * e := by
      have hlt : P'.ord (y ^ q) < P'.ord y := by
        rw [P'.ord_pow]
        have : (1 : ℤ) < q := by exact_mod_cast hq1
        nlinarith
      rw [← hord_rhs, P'.ord_add_eq_min_of_ord_ne (pow_ne_zero q hy0) hy0 hlt.ne,
        min_eq_left hlt.le, P'.ord_pow]
    have hord_wrhs : P'.ord (w ^ q + w) = -(q + 2 * q₀ + 1 : ℤ) * e := by
      have hqord : (q : ℤ) * P'.ord (w ^ q + w) = (q : ℤ) * (-(q + 2 * q₀ + 1 : ℤ) * e) := by
        rw [hw_eq, P'.ord_mul (by
          intro h0
          rw [h0, P'.ord_zero] at hordxq
          nlinarith) (pow_ne_zero (2 * q₀) hy0), P'.ord_pow, hordxq, mul_add]
        rw [← mul_assoc (q : ℤ) (2 * q₀ : ℕ), mul_comm (q : ℤ) (2 * q₀ : ℕ), mul_assoc, hordy]
        have h2q₀_sq : (2 : ℤ) * q₀ * q₀ = q := by
          rw [mul_assoc, ← sq]
          exact_mod_cast hq.symm
        push_cast
        linear_combination -(e : ℤ) * h2q₀_sq
      exact mul_left_cancel₀ (by exact_mod_cast hqpos.ne') hqord
    have hordw_neg : P'.ord w < 0 := by
      by_contra hw_nonneg
      have hwmem : w ∈ P'.integers := P'.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hw_nonneg)
      have hmem : w ^ q + w ∈ P'.integers := add_mem (pow_mem hwmem q) hwmem
      have := P'.mem_integers_iff_ord_nonneg.mp hmem
      rw [hord_wrhs] at this
      have : (0 : ℤ) < q + 2 * q₀ + 1 := by positivity
      nlinarith
    have hw0 : w ≠ 0 := by
      intro hw_eq0
      rw [hw_eq0, P'.ord_zero] at hordw_neg
      omega
    have hordw : (q : ℤ) * P'.ord w = -(q + 2 * q₀ + 1 : ℤ) * e := by
      have hlt : P'.ord (w ^ q) < P'.ord w := by
        rw [P'.ord_pow]
        have : (1 : ℤ) < q := by exact_mod_cast hq1
        nlinarith
      rw [← hord_wrhs, P'.ord_add_eq_min_of_ord_ne (pow_ne_zero q hw0) hw0 hlt.ne,
        min_eq_left hlt.le, P'.ord_pow]
    have hcop : Nat.Coprime q (q + 2 * q₀ + 1) := by
      rw [hq]
      have hodd : ¬ 2 ∣ (2 * q₀ ^ 2 + 2 * q₀ + 1) := by omega
      have h2pow : Nat.Coprime (2 ^ (2 * r + 1)) (2 * q₀ ^ 2 + 2 * q₀ + 1) :=
        Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
      simpa [hq₀, show 2 * (2 ^ r) ^ 2 = 2 ^ (2 * r + 1) by ring] using h2pow
    have hdvd : (q : ℤ) ∣ e := by
      have hcast : (q : ℤ) + 2 * (q₀ : ℤ) + 1 = ((q + 2 * q₀ + 1 : ℕ) : ℤ) := by
        push_cast
        rfl
      have hgcd : Int.gcd (q : ℤ) (-(q + 2 * q₀ + 1 : ℤ)) = 1 := by
        rw [Int.gcd_neg, hcast, Int.gcd_natCast_natCast]
        exact hcop
      have hcopZ : IsCoprime (q : ℤ) (-(q + 2 * q₀ + 1 : ℤ)) :=
        Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      refine hcopZ.dvd_of_dvd_mul_left ⟨P'.ord w, ?_⟩
      linarith
    have hqe : q ≤ e := Nat.le_of_dvd (TauCeti.Place.ramificationIdx_pos (RatFunc K) P')
      (by exact_mod_cast hdvd)
    have hele : e ≤ Module.finrank (RatFunc K) F :=
      TauCeti.Place.ramificationIdx_le_finrank (RatFunc K) P'
    have heq_e : e = q := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [TauCeti.Place.isTotallyRamified_iff]
      omega
    · rw [hordx, heq_e]
    · apply mul_left_cancel₀ (by exact_mod_cast hqpos.ne' : (q : ℤ) ≠ 0)
      rw [hordw, heq_e]
      ring
  obtain ⟨Pinf, hPinf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.infty K)
  dsimp only at hPinf
  obtain ⟨_, hordx_inf, _⟩ := hplace Pinf hPinf
  have hfin_eq : Module.finrank (RatFunc K) F = q := by
    have hx_alg : x = algebraMap (RatFunc K) F RatFunc.X :=
      (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_x).symm
    have hord_ram : Pinf.ord x = -(TauCeti.Place.ramificationIdx (RatFunc K) Pinf : ℤ) := by
      rw [hx_alg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Pinf RatFunc.X, hPinf,
        TauCeti.Place.ord_infty, RatFunc.intDegree_X]
      ring
    have hram_le := TauCeti.Place.ramificationIdx_le_finrank (RatFunc K) Pinf
    omega
  exact ⟨hfin_eq, hplace⟩

/-- Irreducibility of the Suzuki polynomial `Y ^ q + Y - X ^ q₀ * (X ^ q + X)` over `RatFunc K`
in characteristic `2`. -/
theorem irreducible_suzukiPoly (K : Type*) [Field K] [CharP K 2]
    {r q₀ : ℕ} (hq₀ : q₀ = 2 ^ r) :
    Irreducible (suzukiPoly K q₀) := by
  obtain ⟨F, _, _, _, x, y, h⟩ := exists_suzukiFunctionField K hq₀
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have : 1 ≤ q₀ := hq₀ ▸ Nat.one_le_two_pow
  have hq : 1 < 2 * q₀ ^ 2 := by nlinarith
  set q := 2 * q₀ ^ 2
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  obtain ⟨hfin, _⟩ := suzuki_infty_totallyRamified hq₀ rfl h
  have hmin : minpoly (RatFunc K) y = suzukiPoly K q₀ := by
    refine minpoly_eq_X_pow_add_X_sub_C hq hgen hfin ?_
    simp only [map_mul, map_add, map_pow, TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  rw [← hmin]
  exact minpoly.irreducible (IsIntegral.of_finite (RatFunc K) y)

/-- The Suzuki function field `S_q` over `K`, defined as
`AdjoinRoot (Y ^ q + Y - X ^ q₀ * (X ^ q + X))` over `RatFunc K` where `q = 2 * q₀ ^ 2`. -/
@[expose] def SuzukiFunctionField (K : Type*) [Field K] (q₀ : ℕ) : Type _ :=
  AdjoinRoot (suzukiPoly K q₀)

/-- Canonical `CommRing` structure on `SuzukiFunctionField K q₀`. -/
noncomputable instance instCommRingSuzukiFunctionField (K : Type*) [Field K] (q₀ : ℕ) :
    CommRing (SuzukiFunctionField K q₀) :=
  inferInstanceAs (CommRing (AdjoinRoot (suzukiPoly K q₀)))

/-- Field structure on `SuzukiFunctionField K q₀` when `suzukiPoly K q₀` is irreducible. -/
noncomputable instance instFieldSuzukiFunctionField (K : Type*) [Field K] (q₀ : ℕ)
    [Fact (Irreducible (suzukiPoly K q₀))] :
    Field (SuzukiFunctionField K q₀) :=
  inferInstanceAs (Field (AdjoinRoot (suzukiPoly K q₀)))

/-- Canonical `RatFunc K`-algebra structure on `SuzukiFunctionField K q₀`. -/
noncomputable instance instAlgebraRatFuncSuzukiFunctionField (K : Type*) [Field K] (q₀ : ℕ) :
    Algebra (RatFunc K) (SuzukiFunctionField K q₀) :=
  inferInstanceAs (Algebra (RatFunc K) (AdjoinRoot (suzukiPoly K q₀)))

/-- Canonical `K`-algebra structure on `SuzukiFunctionField K q₀`. -/
noncomputable instance instAlgebraSuzukiFunctionField (K : Type*) [Field K] (q₀ : ℕ) :
    Algebra K (SuzukiFunctionField K q₀) :=
  Algebra.compHom (SuzukiFunctionField K q₀) (algebraMap K (RatFunc K))

/-- Scalar tower `K → RatFunc K → SuzukiFunctionField K q₀`. -/
noncomputable instance instIsScalarTowerSuzukiFunctionField (K : Type*) [Field K] (q₀ : ℕ) :
    IsScalarTower K (RatFunc K) (SuzukiFunctionField K q₀) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical coordinates on `SuzukiFunctionField K q₀` satisfy `IsSuzukiCoordinates`. -/
theorem isSuzukiCoordinates_suzukiFunctionField (K : Type*) [Field K] [CharP K 2]
    {r q₀ : ℕ} (hq₀ : q₀ = 2 ^ r) :
    let := (⟨irreducible_suzukiPoly K hq₀⟩ : Fact (Irreducible (suzukiPoly K q₀)))
    IsSuzukiCoordinates K q₀
      (AdjoinRoot.of (suzukiPoly K q₀) RatFunc.X : SuzukiFunctionField K q₀)
      (AdjoinRoot.root (suzukiPoly K q₀) : SuzukiFunctionField K q₀) := by
  let := (⟨irreducible_suzukiPoly K hq₀⟩ : Fact (Irreducible (suzukiPoly K q₀)))
  refine ⟨?_, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff
      (AdjoinRoot.of (suzukiPoly K q₀)).injective).mpr RatFunc.transcendental_X
  · refine adjoin_pair_adjoinRoot_eq_top
      (AdjoinRoot.root (suzukiPoly K q₀) : SuzukiFunctionField K q₀) fun w ↦ ?_
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective w
    exact ⟨P, adjoinRoot_mk_eq_eval₂ (suzukiPoly K q₀) P⟩
  · have hroot : ((X ^ (2 * q₀ ^ 2) + X -
        C (RatFunc.X ^ q₀ * (RatFunc.X ^ (2 * q₀ ^ 2) + RatFunc.X)) : (RatFunc K)[X])).eval₂
        (AdjoinRoot.of (suzukiPoly K q₀)) (AdjoinRoot.root (suzukiPoly K q₀)) = 0 :=
      AdjoinRoot.eval₂_root (suzukiPoly K q₀)
    rw [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C] at hroot
    simp only [map_mul, map_add, map_pow] at hroot
    exact sub_eq_zero.mp hroot

private theorem differentExponent_eq_sum_ord_sub_aut_of_ord_eq_one
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [IsGalois (RatFunc K) F]
    [DecidableEq (F ≃ₐ[RatFunc K] F)]
    (hF : TauCeti.IsFunctionField K F) {Pinf : TauCeti.Place K F}
    (htot : TauCeti.Place.IsTotallyRamified (RatFunc K) Pinf)
    {π : F} (hord : Pinf.ord π = 1) :
    (TauCeti.Place.differentExponent K (RatFunc K) Pinf : ℤ) =
      ∑ σ ∈ (Finset.univ : Finset (F ≃ₐ[RatFunc K] F)).erase 1, Pinf.ord (π - σ π) := by
  have hπint : IsIntegral (Pinf.restrict K (RatFunc K)).integers π := by
    rw [TauCeti.Place.isIntegral_iff_forall_restrict_eq_mem_integers hF]
    intro P' hP'
    rcases TauCeti.Place.eq_of_isTotallyRamified K (RatFunc K) htot hP' with rfl
    exact (TauCeti.Place.mem_integers_iff_ord_nonneg P').mpr (by omega)
  let π' : integralClosure (Pinf.restrict K (RatFunc K)).integers F := ⟨π, hπint⟩
  have hadj : Algebra.adjoin (Pinf.restrict K (RatFunc K)).integers {π'} = ⊤ :=
    TauCeti.Place.algebra_adjoin_integralClosure_eq_top_of_isTotallyRamified K (RatFunc K)
      htot (z := π') hord
  exact TauCeti.Place.differentExponent_eq_sum_ord_sub_aut_of_algebra_adjoin_eq_top
    K (RatFunc K) (P' := Pinf) hadj

private lemma suzuki_infty_place_data {K F : Type*} [Field K] [Field F] [Algebra K F]
    [CharP K 2] {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2) {x y : F}
    (h : IsSuzukiCoordinates K q₀ x y) :
    let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
    let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
    have := h.finiteDimensional_adjoin_x
    have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
    ∃ Pinf : TauCeti.Place K F,
      Module.finrank (RatFunc K) F = q ∧
      Pinf.restrict K (RatFunc K) = TauCeti.Place.infty K ∧
      TauCeti.Place.IsTotallyRamified (RatFunc K) Pinf ∧
      Pinf.ord x = -(q : ℤ) ∧
      Pinf.ord (x * y ^ (2 * q₀) + (y ^ (2 * q₀) + x ^ (2 * q₀ + 1)) ^ (2 * q₀)) =
        -(q + 2 * q₀ + 1 : ℤ) ∧
      Pinf.degree = 1 ∧
      IsIntegrallyClosedIn K F := by
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  obtain ⟨hfin, hplace⟩ := suzuki_infty_totallyRamified hq₀ hq h
  obtain ⟨Pinf, hPinf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.infty K)
  dsimp only at hPinf
  obtain ⟨htot_inf, hordx, hordw⟩ := hplace Pinf hPinf
  have hPinf_deg : Pinf.degree = 1 := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) Pinf, hPinf,
      TauCeti.Place.degree_infty,
      TauCeti.Place.relativeDegree_eq_one_of_isTotallyRamified K (F := RatFunc K) htot_inf,
      mul_one]
  exact ⟨Pinf, hfin, hPinf, htot_inf, hordx, hordw, hPinf_deg,
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one Pinf hPinf_deg⟩

private theorem suzuki_genus_of_card_roots {K F : Type*} [Field K] [Field F] [Algebra K F]
    [CharP K 2] {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2)
    (hroots : Nat.card {c : K // c ^ q + c = 0} = q)
    {x y : F} (h : IsSuzukiCoordinates K q₀ x y) :
    TauCeti.genus K F = q₀ * (q - 1) := by
  classical
  have : ExpChar K 2 := inferInstance
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have : ExpChar F 2 := inferInstance
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have hqpow : q = 2 ^ (2 * r + 1) := by rw [hq, hq₀]; ring
  have h1_le : 1 ≤ q₀ := hq₀ ▸ Nat.one_le_two_pow
  have hq1 : 1 < q := by rw [hq]; nlinarith
  set w := x * y ^ (2 * q₀) + (y ^ (2 * q₀) + x ^ (2 * q₀ + 1)) ^ (2 * q₀)
  obtain ⟨Pinf, hfin, hPinf, htot_inf, hordx, hordw, hPinf_deg, hex⟩ :=
    suzuki_infty_place_data hq₀ hq h
  let V := additiveSubgroupRoots K (RatFunc K) 2 (2 * r + 1)
  have hVcard_nat : Nat.card V = q := by
    rw [natCard_additiveSubgroupRoots, ← hqpow]
    exact hroots
  have hVfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype V := Fintype.ofFinite V
  have hVcard : Fintype.card V = q := by rw [← Nat.card_eq_fintype_card, hVcard_nat]
  have hVpoly : V.additivePolynomial = X ^ q + X :=
    additivePolynomial_eq_X_pow_add_X V hq1 hVcard fun c ⟨a, ha, hca⟩ ↦ by
      rw [hca, hqpow, ← map_pow, ← map_add, ha, map_zero]
  set u : RatFunc K := RatFunc.X ^ q₀ * (RatFunc.X ^ q + RatFunc.X)
  have hy_eq : aeval y V.additivePolynomial = algebraMap (RatFunc K) F u := by
    rw [hVpoly, map_add, aeval_X_pow, aeval_X]
    simp only [u, map_mul, map_add, map_pow, TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact hq ▸ h.equation
  have hgen_y : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  have hV_alg : ∀ c ∈ V, IsAlgebraic K c := fun c ⟨a, _, hca⟩ ↦ hca ▸ isAlgebraic_algebraMap a
  have : IsGalois (RatFunc K) F := V.isGalois_of_aeval_additivePolynomial_eq hy_eq hgen_y
  have : Algebra.IsSeparable (RatFunc K) F := inferInstance
  have hdiff_ne : ∀ P' : TauCeti.Place K F, P' ≠ Pinf →
      TauCeti.Place.differentExponent K (RatFunc K) P' = 0 := by
    intro P' hne
    have hres_ne : P'.restrict K (RatFunc K) ≠ TauCeti.Place.infty K := fun hEq ↦
      hne (TauCeti.Place.eq_of_isTotallyRamified K (RatFunc K) htot_inf (hEq.trans hPinf.symm))
    have hu_int : u ∈ (P'.restrict K (RatFunc K)).integers := by
      rcases TauCeti.Place.eq_infty_or_exists_eq_ofPrime (P'.restrict K (RatFunc K)) with
        hinf | ⟨pP, hEq⟩
      · exact absurd hinf hres_ne
      · have hu_eq : u = algebraMap K[X] (RatFunc K) (X ^ q₀ * (X ^ q + X)) := by
          simp [u]
        rw [hEq, hu_eq]
        exact TauCeti.Place.algebraMap_mem_integers_ofPrime K (RatFunc K) pP _
    exact TauCeti.Place.differentExponent_eq_zero_of_aeval_additivePolynomial_eq_of_mem_integers
      K (RatFunc K) V hV_alg hgen_y hy_eq hu_int
  have hcop : Nat.Coprime q (q + 2 * q₀ + 1) := by
    rw [hq]
    have hodd : ¬ 2 ∣ (2 * q₀ ^ 2 + 2 * q₀ + 1) := by omega
    have h2pow : Nat.Coprime (2 ^ (2 * r + 1)) (2 * q₀ ^ 2 + 2 * q₀ + 1) :=
      Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
    simpa [hq₀, show 2 * (2 ^ r) ^ 2 = 2 ^ (2 * r + 1) by ring] using h2pow
  have hcast : (q : ℤ) + 2 * (q₀ : ℤ) + 1 = ((q + 2 * q₀ + 1 : ℕ) : ℤ) := by
    push_cast
    rfl
  have hcopZ : IsCoprime (-(q : ℤ)) (-(q + 2 * q₀ + 1 : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.mpr
      (by rw [Int.gcd_neg, Int.neg_gcd, hcast, Int.gcd_natCast_natCast]; exact hcop)
  obtain ⟨α, β, hbez⟩ := hcopZ
  set π : F := w ^ β * x ^ α
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hw0 : w ≠ 0 := by
    intro hw_eq0
    have hw_eq0' : x * y ^ (2 * q₀) + (y ^ (2 * q₀) + x ^ (2 * q₀ + 1)) ^ (2 * q₀) = 0 := hw_eq0
    rw [hw_eq0', Pinf.ord_zero] at hordw
    omega
  have hordπ : Pinf.ord π = 1 := by
    rw [Pinf.ord_mul (zpow_ne_zero β hw0) (zpow_ne_zero α hx0), Pinf.ord_zpow, Pinf.ord_zpow,
      hordw, hordx]
    linarith
  have hhilb := differentExponent_eq_sum_ord_sub_aut_of_ord_eq_one hF htot_inf hordπ
  have hterm : ∀ σ ∈ (Finset.univ : Finset (F ≃ₐ[RatFunc K] F)).erase 1,
      Pinf.ord (π - σ π) = (2 * q₀ + 2 : ℤ) := by
    intro σ hσ
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    obtain ⟨c, hcV, hσy⟩ := V.exists_mem_aut_apply_eq_add_of_aeval_additivePolynomial_eq hy_eq σ
    obtain ⟨a, _, rfl⟩ := hcV
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hσ1
      apply V.artinSchreierTranslationHom_injective hy_eq hgen_y
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      apply (algebraMap (RatFunc K) F).injective
      have htr := V.aut_apply_eq_add_artinSchreierTranslationHom hy_eq σ
      simp only [map_zero, add_zero] at hσy
      rw [hσy, left_eq_add] at htr
      rw [htr, map_one, toAdd_one, ZeroMemClass.coe_zero, map_zero]
    have h2q₀ : 2 * q₀ = 2 ^ (r + 1) := by rw [hq₀, pow_succ']
    set aF : F := algebraMap K F a
    have haF0 : aF ≠ 0 := (map_ne_zero (algebraMap K F)).mpr ha0
    have haF_alg : IsAlgebraic K aF := isAlgebraic_algebraMap a
    have hσy' : σ y = y + aF := by
      simpa [aF, IsScalarTower.algebraMap_apply K (RatFunc K) F] using hσy
    have hσx : σ x = x := by
      have hx_alg : x = algebraMap (RatFunc K) F RatFunc.X :=
        (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_x).symm
      rw [hx_alg]
      exact σ.commutes RatFunc.X
    obtain ⟨_, hw_form, _⟩ := suzuki_w_equation hq₀ hq (hq ▸ h.equation)
    set δ : F := aF ^ (2 * q₀) * x + aF ^ 2
    have hσw : σ w = w + δ := by
      have hw' : w = x * y ^ (2 * q₀) + y ^ 2 + x ^ (2 * q₀ + 2) := hw_form
      rw [hw', map_add, map_add, map_mul, map_pow, map_pow, map_pow, hσx, hσy', h2q₀,
        add_pow_expChar_pow, ← h2q₀,
        show (y + aF) ^ 2 = y ^ 2 + aF ^ 2 by
          linear_combination (y * aF) * (CharP.cast_eq_zero F 2)]
      dsimp [δ]
      ring
    have hord_δ1 : Pinf.ord (aF ^ (2 * q₀) * x) = -(q : ℤ) := by
      rw [Pinf.ord_mul (pow_ne_zero (2 * q₀) haF0) hx0,
        Pinf.ord_eq_zero_of_isAlgebraic (haF_alg.pow (2 * q₀)),
        zero_add, hordx]
    have hord_δ2 : Pinf.ord (aF ^ 2) = 0 :=
      Pinf.ord_eq_zero_of_isAlgebraic (haF_alg.pow 2)
    have hordδ : Pinf.ord δ = -(q : ℤ) := by
      rw [Pinf.ord_add_eq_min_of_ord_ne (mul_ne_zero (pow_ne_zero _ haF0) hx0)
        (pow_ne_zero 2 haF0) (by rw [hord_δ1, hord_δ2]; omega), hord_δ1, hord_δ2]
      omega
    have hδ0 : δ ≠ 0 := by
      intro hδ_eq0
      rw [hδ_eq0, Pinf.ord_zero] at hordδ
      omega
    have hval_lt : Pinf.valuation δ < Pinf.valuation w := by
      rw [Pinf.valuation_eq_exp_neg_ord hδ0, Pinf.valuation_eq_exp_neg_ord hw0,
        WithZero.exp_lt_exp, hordδ, hordw]
      omega
    have hβ_unit : Pinf.valuation (β : F) = 1 := by
      have hqF : (q : F) = 0 := (CharP.cast_eq_zero_iff F 2 q).mpr ⟨q₀ ^ 2, hq⟩
      have hbezF := congrArg (Int.cast (R := F)) hbez
      push_cast at hbezF
      rw [hqF] at hbezF
      have hβF : (β : F) ≠ 0 := by
        intro h0
        rw [h0] at hbezF
        simp at hbezF
      exact Pinf.valuation_eq_one_of_isAlgebraic (isAlgebraic_intCast β) hβF
    have hσπ : σ π = (w + δ) ^ β * x ^ α := by
      dsimp [π]
      rw [map_mul, map_zpow₀, map_zpow₀, hσw, hσx]
    have hdiff_eq : π - σ π = -(((w + δ) ^ β - w ^ β) * x ^ α) := by
      dsimp [π]
      rw [hσπ]
      ring
    have hval_diff : Pinf.valuation (π - σ π) =
        Pinf.valuation w ^ (β - 1) * Pinf.valuation δ * Pinf.valuation x ^ α := by
      rw [hdiff_eq, Valuation.map_neg, Pinf.valuation.map_mul,
        Pinf.valuation.map_add_zpow_sub_zpow hval_lt β hβ_unit, map_zpow₀]
    have hval_exp : Pinf.valuation (π - σ π) = WithZero.exp (-(2 * q₀ + 2 : ℤ)) := by
      rw [hval_diff, Pinf.valuation_eq_exp_neg_ord hw0, Pinf.valuation_eq_exp_neg_ord hδ0,
        Pinf.valuation_eq_exp_neg_ord hx0, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul,
        ← WithZero.exp_add, ← WithZero.exp_add]
      congr 1
      rw [hordw, hordδ, hordx]
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination -hbez
    have hdiff_ne0 : π - σ π ≠ 0 :=
      Pinf.valuation.ne_zero_iff.mp (by rw [hval_exp]; exact WithZero.exp_ne_zero)
    exact (Pinf.ord_eq_iff_valuation_eq_exp_neg hdiff_ne0).mpr hval_exp
  have hdiff_Pinf : (TauCeti.Place.differentExponent K (RatFunc K) Pinf : ℤ) =
      (q - 1 : ℤ) * (2 * q₀ + 2 : ℤ) := by
    rw [hhilb, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hdiv_diff : TauCeti.Divisor.different K F (TauCeti.IsFunctionField.ratFunc K) =
      Finsupp.single Pinf ((q - 1 : ℤ) * (2 * q₀ + 2 : ℤ)) := by
    ext P'
    rcases eq_or_ne P' Pinf with hEq | hne
    · subst hEq
      simp only [TauCeti.Divisor.coeff_different, hdiff_Pinf]
      change (q - 1 : ℤ) * (2 * q₀ + 2 : ℤ) =
        (Finsupp.single P' ((q - 1 : ℤ) * (2 * q₀ + 2 : ℤ))) P'
      rw [Finsupp.single_eq_same]
    · simp only [TauCeti.Divisor.coeff_different, hdiff_ne P' hne, Nat.cast_zero]
      change (0 : ℤ) = (Finsupp.single Pinf ((q - 1 : ℤ) * (2 * q₀ + 2 : ℤ))) P'
      rw [Finsupp.single_eq_of_ne hne]
  have hdeg_diff :
      TauCeti.Divisor.degree (TauCeti.Divisor.different K F (TauCeti.IsFunctionField.ratFunc K)) =
        (q - 1 : ℤ) * (2 * q₀ + 2 : ℤ) := by
    rw [hdiv_diff, TauCeti.Divisor.degree_single, hPinf_deg, Nat.cast_one, mul_one]
  have hhurw := TauCeti.hurwitz_genus_formula_ratFunc hex
  rw [hfin, hdeg_diff] at hhurw
  have hgenZ : (TauCeti.genus K F : ℤ) = (q₀ : ℤ) * (q - 1 : ℤ) := by linarith
  have hgenN : (TauCeti.genus K F : ℤ) = ((q₀ * (q - 1) : ℕ) : ℤ) := by
    rw [hgenZ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  exact Int.ofNat.inj hgenN

/-- The genus of the Suzuki function field `S_q : y ^ q + y = x ^ q₀ * (x ^ q + x)` in
characteristic `2` with `q₀ = 2 ^ r` and `q = 2 * q₀ ^ 2` is `q₀ * (q - 1)`. -/
theorem suzuki_genus_eq {K F : Type*} [Field K] [Field F] [Algebra K F] [CharP K 2]
    {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2)
    {x y : F} (h : IsSuzukiCoordinates K q₀ x y) :
    TauCeti.genus K F = q₀ * (q - 1) := by
  classical
  have : ExpChar K 2 := inferInstance
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField
  obtain ⟨_, _, _, _, _, _, _, hex⟩ := suzuki_infty_place_data hq₀ hq h
  have h1_le : 1 ≤ q₀ := hq₀ ▸ Nat.one_le_two_pow
  have hq1 : 1 < q := by rw [hq]; nlinarith
  have hq0K : (q : K) = 0 := (CharP.cast_eq_zero_iff K 2 q).mpr ⟨q₀ ^ 2, hq⟩
  have hsep : (X ^ q - X : K[X]).Separable := by
    rw [Polynomial.separable_def]
    exact ⟨0, -1, by simp [derivative_sub, derivative_X_pow, derivative_X, hq0K]⟩
  obtain ⟨F', k', _, _, hsplit, _, hcomp⟩ :=
    TauCeti.exists_finiteDimensional_normal_splits_constantCompositum_eq_top F (X ^ q - X : K[X])
  have : IsGalois K k' := IsGalois.of_separable_splitting_field hsep
  have : Algebra.IsSeparable K k' := inferInstance
  have hgen_ext : TauCeti.genus k' F' = TauCeti.genus K F :=
    TauCeti.genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp
  have : CharP k' 2 := charP_of_injective_algebraMap (algebraMap K k').injective 2
  have hx' : Transcendental k' (algebraMap F F' x) := by
    intro halg
    have hfin_adj : FiniteDimensional k' k'⟮algebraMap F F' x⟯ :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have hfin_K : FiniteDimensional K k'⟮algebraMap F F' x⟯ :=
      Module.Finite.trans k' k'⟮algebraMap F F' x⟯
    have halgK : IsAlgebraic K (⟨algebraMap F F' x,
        IntermediateField.subset_adjoin k' _ rfl⟩ : k'⟮algebraMap F F' x⟯) :=
      IsAlgebraic.of_finite K _
    exact h.transcendental_x ((isAlgebraic_algebraMap_iff (algebraMap F F').injective).mp
      (halgK.algHom (k'⟮algebraMap F F' x⟯.val.restrictScalars K)))
  have hcoord' : IsSuzukiCoordinates k' q₀ (algebraMap F F' x) (algebraMap F F' y) := by
    refine ⟨hx', ?_, ?_⟩
    · have hadj := TauCeti.adjoin_image_eq_top_of_constantCompositum_eq_top h.adjoin_eq_top hcomp
      rw [Set.image_pair] at hadj
      exact hadj
    · simpa only [map_add, map_pow, map_mul] using congrArg (algebraMap F F') h.equation
  have hq0k' : (q : k') = 0 := (CharP.cast_eq_zero_iff k' 2 q).mpr ⟨q₀ ^ 2, hq⟩
  have hsplit' : (X ^ q + X : k'[X]).Splits := by
    have hmap : (X ^ q - X : K[X]).map (algebraMap K k') = X ^ q + X := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
      rw [sub_eq_add_neg, CharTwo.neg_eq]
    rwa [hmap] at hsplit
  have hsep' : (X ^ q + X : k'[X]).Separable := by
    rw [Polynomial.separable_def]
    exact ⟨0, 1, by simp [derivative_add, derivative_X_pow, derivative_X, hq0k']⟩
  have hcard_roots : Nat.card {c : k' // c ^ q + c = 0} = q := by
    have hdeg_lt : (X : k'[X]).degree < (X ^ q : k'[X]).degree := by
      rw [degree_X_pow]
      exact degree_X_le.trans_lt (by exact_mod_cast hq1)
    let S := (X ^ q + X : k'[X]).roots.toFinset
    have hScard : S.card = q := by
      have hcard_r := splits_iff_card_roots.mp hsplit'
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep'), hcard_r,
        natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]
    have hne_poly : (X ^ q + X : k'[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun p : k'[X] ↦ p.natDegree) h0
      rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow, natDegree_zero] at this
      omega
    have heq_set : {c : k' // c ^ q + c = 0} ≃ S :=
      { toFun := fun c ↦ ⟨c.1, Multiset.mem_toFinset.mpr
          ((mem_roots hne_poly).mpr (by simp [c.2]))⟩
        invFun := fun c ↦ ⟨c.1, by
          have hc := Multiset.mem_toFinset.mp c.2
          rw [mem_roots hne_poly] at hc
          simpa using hc⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr heq_set, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
  rw [← hgen_ext]
  exact suzuki_genus_of_card_roots hq₀ hq hcard_roots hcoord'

private lemma suzuki_natCard_degree_one_places_eq_one_add_sum
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [CharP K 2]
    {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2)
    {x y : F} (h : IsSuzukiCoordinates K q₀ x y)
    (hfibre : ∀ a : K,
      let _ : Algebra (RatFunc K) F := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
      let _ : IsScalarTower K (RatFunc K) F :=
        TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
      have := h.finiteDimensional_adjoin_x
      have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
      Nat.card {P : TauCeti.Place K F //
        P.restrict K (RatFunc K) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
          TauCeti.Place.relativeDegree K (RatFunc K) P = 1} =
      Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)}) :
    Nat.card {P : TauCeti.Place K F // P.degree = 1} =
      1 + ∑ a : K, Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} := by
  classical
  have : ExpChar K 2 := inferInstance
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  obtain ⟨Pinf, _, hPinf, htot_inf, _, _, _, _⟩ := suzuki_infty_place_data hq₀ hq h
  have : ∀ o : Option K, Finite {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
    fun o ↦ finite_fibre_degOne (TauCeti.Place.ratFuncDegreeOneEquiv K o).1
  rw [Nat.card_congr (degreeOnePlacesEquivSigma K F), Nat.card_sigma]
  have hsum : ∀ o : Option K, Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} =
      Option.elim o 1 (fun a ↦ Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)}) := by
    rintro (_ | a)
    · rw [TauCeti.Place.ratFuncDegreeOneEquiv_none]
      exact natCard_fibre_of_isTotallyRamified hPinf htot_inf
    · rw [TauCeti.Place.ratFuncDegreeOneEquiv_some]
      exact hfibre a
  simp_rw [hsum, Fintype.sum_option, Option.elim_none, Option.elim_some]

private lemma suzuki_natCard_fibre_additive_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [CharP K 2]
    {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2)
    {x y : F} (h : IsSuzukiCoordinates K q₀ x y)
    (hchar : ∀ a : K,
      (∀ b : K, b ^ q + b ≠ a ^ q₀ * (a ^ q + a)) ∨
        Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} = q) :
    Nat.card {P : TauCeti.Place K F // P.degree = 1} =
      1 + ∑ a : K, Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} := by
  refine suzuki_natCard_degree_one_places_eq_one_add_sum hq₀ hq h fun a ↦ ?_
  have : ExpChar K 2 := inferInstance
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have h1_le : 1 ≤ q₀ := hq₀ ▸ Nat.one_le_two_pow
  have hq1 : 1 < q := by rw [hq]; nlinarith
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  obtain ⟨_, hfin, _, _, _, _, _, _⟩ := suzuki_infty_place_data hq₀ hq h
  have hy_eq : y ^ q + y =
      algebraMap (RatFunc K) F (RatFunc.X ^ q₀ * (RatFunc.X ^ q + RatFunc.X)) := by
    simp only [map_mul, map_add, map_pow, TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact hq ▸ h.equation
  have hmin : minpoly (RatFunc K) y =
      X ^ q + X - C (RatFunc.X ^ q₀ * (RatFunc.X ^ q + RatFunc.X)) :=
    minpoly_eq_X_pow_add_X_sub_C hq1 hgen hfin hy_eq
  let Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hX : RatFunc.X ∈ Q.integers :=
    TauCeti.Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)
  have hu : RatFunc.X ^ q₀ * (RatFunc.X ^ q + RatFunc.X) ∈ Q.integers :=
    mul_mem (pow_mem hX q₀) (add_mem (pow_mem hX q) hX)
  have hres : IsLocalRing.residue Q.integers
        ⟨RatFunc.X ^ q₀ * (RatFunc.X ^ q + RatFunc.X), hu⟩ =
      algebraMap K Q.ResidueField (a ^ q₀ * (a ^ q + a)) := by
    have hu_eq : (⟨RatFunc.X ^ q₀ * (RatFunc.X ^ q + RatFunc.X), hu⟩ : Q.integers) =
        ⟨RatFunc.X, hX⟩ ^ q₀ * (⟨RatFunc.X, hX⟩ ^ q + ⟨RatFunc.X, hX⟩) := Subtype.ext rfl
    rw [hu_eq, map_mul, map_add, map_pow, map_pow, residue_X_adicOfIrreducible_X_sub_C a,
      ← map_pow, ← map_pow, ← map_add, ← map_mul]
  rcases hchar a with hempty | hcard
  · have hE : IsEmpty {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} := ⟨fun b ↦ hempty b.1 b.2⟩
    have h0 : Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} = 0 := @Nat.card_of_isEmpty _ hE
    rw [h0]
    exact natCard_fibre_of_isEmpty_roots a hq1 hy_eq hu hres hE
  · rw [hcard]
    exact natCard_fibre_of_additive_kummer a hq1 hgen hmin hu hres hcard

/-- Over `𝔽_q` (`Fintype.card K = q` in characteristic `2` with `q₀ = 2 ^ r` and `q = 2 * q₀ ^ 2`),
the Suzuki function field `S_q : y ^ q + y = x ^ q₀ * (x ^ q + x)` has `q ^ 2 + 1` rational
places. -/
theorem suzuki_natCard_degree_one_places {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] [CharP K 2] {r q₀ q : ℕ} (hq₀ : q₀ = 2 ^ r) (hq : q = 2 * q₀ ^ 2)
    (hK : Fintype.card K = q) {x y : F} (h : IsSuzukiCoordinates K q₀ x y) :
    Nat.card {P : TauCeti.Place K F // P.degree = 1} = q ^ 2 + 1 := by
  have hroots_all : ∀ b : K, b ^ q + b = 0 := fun b ↦ by
    have hpow : b ^ q = b := by rw [← hK]; exact FiniteField.pow_card b
    rw [hpow]
    exact CharTwo.add_self_eq_zero b
  have hroots_card : ∀ a : K, Nat.card {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} = q :=
    fun a ↦ by
      have hrhs : a ^ q₀ * (a ^ q + a) = 0 := by rw [hroots_all a, mul_zero]
      have heq : {b : K // b ^ q + b = a ^ q₀ * (a ^ q + a)} ≃ K :=
        { toFun := Subtype.val
          invFun := fun b ↦ ⟨b, by rw [hrhs]; exact hroots_all b⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, hK]
  rw [suzuki_natCard_fibre_additive_eq hq₀ hq h (fun a ↦ Or.inr (hroots_card a))]
  simp_rw [hroots_card, Finset.sum_const, Finset.card_univ, hK, smul_eq_mul]
  ring

/-- Over `𝔽₁₆` (`Fintype.card K = 16` in characteristic `2`), the Suzuki function field `S_1`
(`q₀ = 1`, `q = 2`, equation `y ^ 2 + y = x * (x ^ 2 + x)`) has `25` rational places. -/
theorem suzuki_q_eq_two_over_gf16_natCard_degree_one_places
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [CharP K 2]
    (hK : Fintype.card K = 16) {x y : F} (h : IsSuzukiCoordinates K 1 x y) :
    Nat.card {P : TauCeti.Place K F // P.degree = 1} = 25 := by
  classical
  have : ExpChar K 2 := inferInstance
  let T : K →+ K :=
    { toFun := fun b ↦ b ^ 2 + b
      map_zero' := by simp
      map_add' := fun u v ↦ by
        rw [show (u + v) ^ 2 = (u + v) ^ (2 ^ 1) by simp, add_pow_expChar_pow]
        ring }
  have hker_eq : (T.ker : Set K) = {0, 1} := by
    ext b
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show b ^ 2 + b = b ^ 2 - b by rw [sub_eq_add_neg, CharTwo.neg_eq], sub_eq_zero]
    constructor
    · intro hb
      have hfac : b * (b - 1) = 0 := by linear_combination hb
      rcases mul_eq_zero.mp hfac with rfl | hb1
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp hb1)
    · rintro (rfl | rfl) <;> ring
  have hker_card : Nat.card T.ker = 2 := by
    change Nat.card (T.ker : Set K) = 2
    rw [Nat.card_coe_set_eq, hker_eq]
    exact Set.ncard_pair zero_ne_one
  have hrange_card : Nat.card T.range = 8 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := T)
      (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset K).image T)
      fun x _ ↦ Finset.mem_image_of_mem T (Finset.mem_univ x)
    have hfib_card : ∀ y ∈ (Finset.univ : Finset K).image T,
        (Finset.univ.filter fun x : K ↦ T x = y).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      have heq : (Finset.univ.filter fun x : K ↦ T x = T x₀) ≃ T.ker :=
        { toFun := fun x ↦ ⟨x.1 - x₀, by
            rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp x.2).2, sub_self]⟩
          invFun := fun k ↦ ⟨k.1 + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [map_add, AddMonoidHom.mem_ker.mp k.2, zero_add]⟩⟩
          left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
          right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 x₀) }
      rw [← Fintype.card_coe, Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hker_card]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hK] at hfib
    have himg : Nat.card T.range = ((Finset.univ : Finset K).image T).card := by
      have heq : T.range ≃ ((Finset.univ : Finset K).image T) :=
        { toFun := fun y ↦ ⟨y.1, by
            rcases y.2 with ⟨x, hx⟩
            rw [← hx]
            exact Finset.mem_image_of_mem T (Finset.mem_univ x)⟩
          invFun := fun y ↦ ⟨y.1, by
            rcases Finset.mem_image.mp y.2 with ⟨x, _, hx⟩
            exact ⟨x, hx⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  let Tr : K →+ K :=
    { toFun := fun c ↦ c + c ^ 2 + c ^ 4 + c ^ 8
      map_zero' := by simp
      map_add' := fun u v ↦ by
        rw [show (u + v) ^ 2 = (u + v) ^ (2 ^ 1) by simp,
          show (u + v) ^ 4 = (u + v) ^ (2 ^ 2) by simp,
          show (u + v) ^ 8 = (u + v) ^ (2 ^ 3) by simp,
          add_pow_expChar_pow, add_pow_expChar_pow, add_pow_expChar_pow]
        ring }
  have hpow16 : ∀ z : K, z ^ 16 = z := fun z ↦ by
    rw [← hK]
    exact FiniteField.pow_card z
  have hle_ker : T.range ≤ Tr.ker := by
    rintro _ ⟨b, rfl⟩
    simp only [AddMonoidHom.mem_ker, Tr, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h16 := hpow16 b
    have h1 : (b ^ 2 + b) ^ 2 = b ^ 4 + b ^ 2 := by
      rw [show (b ^ 2 + b) ^ 2 = (b ^ 2 + b) ^ (2 ^ 1) by simp, add_pow_expChar_pow]
      ring
    have h2 : (b ^ 2 + b) ^ 4 = b ^ 8 + b ^ 4 := by
      rw [show (b ^ 2 + b) ^ 4 = (b ^ 2 + b) ^ (2 ^ 2) by simp, add_pow_expChar_pow]
      ring
    have h3 : (b ^ 2 + b) ^ 8 = b ^ 16 + b ^ 8 := by
      rw [show (b ^ 2 + b) ^ 8 = (b ^ 2 + b) ^ (2 ^ 3) by simp, add_pow_expChar_pow]
      ring
    rw [h1, h2, h3, h16]
    have hc1 : b ^ 2 + b ^ 2 = 0 := CharTwo.add_self_eq_zero _
    have hc2 : b ^ 4 + b ^ 4 = 0 := CharTwo.add_self_eq_zero _
    have hc3 : b ^ 8 + b ^ 8 = 0 := CharTwo.add_self_eq_zero _
    have hc4 : b + b = 0 := CharTwo.add_self_eq_zero _
    linear_combination hc1 + hc2 + hc3 + hc4
  have hTr_ker_le : Nat.card Tr.ker ≤ 8 := by
    let PTr : K[X] := X + X ^ 2 + X ^ 4 + X ^ 8
    have hPTr_ne : PTr ≠ 0 := by
      intro h0
      have := congrArg (fun p : K[X] ↦ p.coeff 8) h0
      simp [PTr, coeff_X_of_ne_one (by decide : 8 ≠ 1)] at this
    have hsub : (Tr.ker : Set K) ⊆ PTr.roots.toFinset := by
      intro c hc
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPTr_ne]
      change Tr c = 0 at hc
      simpa [PTr, Tr] using hc
    have hle1 : Nat.card Tr.ker ≤ PTr.roots.toFinset.card := by
      change Nat.card (Tr.ker : Set K) ≤ PTr.roots.toFinset.card
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have hle2 : PTr.roots.toFinset.card ≤ 8 := by
      refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' PTr).trans ?_)
      have hdeg8 : PTr.natDegree ≤ 8 := by
        dsimp [PTr]
        compute_degree!
      exact hdeg8
    exact hle1.trans hle2
  have hrange_eq_ker : T.range = Tr.ker := by
    apply SetLike.coe_injective
    refine Set.eq_of_subset_of_ncard_le hle_ker ?_ (Set.toFinite _)
    change Nat.card (Tr.ker : Set K) ≤ Nat.card (T.range : Set K)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    change Nat.card Tr.ker ≤ Nat.card T.range
    rw [hrange_card]
    exact hTr_ker_le
  have hmem_range_iff : ∀ c : K, (∃ b : K, b ^ 2 + b = c) ↔ Tr c = 0 := by
    intro c
    change c ∈ T.range ↔ c ∈ Tr.ker
    rw [hrange_eq_ker]
  have hTr_suzuki : ∀ a : K, Tr (a * (a ^ 2 + a)) = 0 ↔ a ^ 4 + a ≠ 1 := by
    intro a
    set t : K := a + a ^ 4
    have ht4 : t ^ 4 = t := by
      dsimp [t]
      rw [show (a + a ^ 4) ^ 4 = (a + a ^ 4) ^ (2 ^ 2) by simp, add_pow_expChar_pow,
        ← pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num, show 4 * 4 = 16 by norm_num, hpow16 a,
        add_comm]
    have hTr_eq : Tr (a * (a ^ 2 + a)) = t ^ 3 + t ^ 2 + t := by
      have ha16 := hpow16 a
      have ha24 : a ^ 24 = a ^ 9 := by
        calc
          a ^ 24 = a ^ 16 * a ^ 8 := by ring
          _ = a * a ^ 8 := by rw [ha16]
          _ = a ^ 9 := by ring
      have hc1 : a * (a ^ 2 + a) = a ^ 3 + a ^ 2 := by ring
      have hc2 : (a ^ 3 + a ^ 2) ^ 2 = a ^ 6 + a ^ 4 := by
        rw [show (a ^ 3 + a ^ 2) ^ 2 = (a ^ 3 + a ^ 2) ^ (2 ^ 1) by simp, add_pow_expChar_pow]
        ring
      have hc4 : (a ^ 3 + a ^ 2) ^ 4 = a ^ 12 + a ^ 8 := by
        rw [show (a ^ 3 + a ^ 2) ^ 4 = (a ^ 3 + a ^ 2) ^ (2 ^ 2) by simp, add_pow_expChar_pow]
        ring
      have hc8 : (a ^ 3 + a ^ 2) ^ 8 = a ^ 9 + a := by
        rw [show (a ^ 3 + a ^ 2) ^ 8 = (a ^ 3 + a ^ 2) ^ (2 ^ 3) by simp, add_pow_expChar_pow]
        simp only [← pow_mul]
        rw [show (2 ^ 3 : ℕ) = 8 by norm_num, show 3 * 8 = 24 by norm_num,
          show 2 * 8 = 16 by norm_num, ha24, ha16]
      have ht2 : t ^ 2 = a ^ 2 + a ^ 8 := by
        dsimp [t]
        rw [show (a + a ^ 4) ^ 2 = (a + a ^ 4) ^ (2 ^ 1) by simp, add_pow_expChar_pow]
        ring
      have ht3 : t ^ 3 = a ^ 3 + a ^ 9 + a ^ 6 + a ^ 12 := by
        calc
          t ^ 3 = t * t ^ 2 := by ring
          _ = (a + a ^ 4) * (a ^ 2 + a ^ 8) := by rw [ht2]
          _ = a ^ 3 + a ^ 9 + a ^ 6 + a ^ 12 := by ring
      simp only [Tr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hc1, hc2, hc4, hc8]
      rw [ht3, ht2]
      dsimp [t]
      ring
    rw [hTr_eq]
    have hfac : (t + 1) * (t ^ 3 + t ^ 2 + t) = 0 := by
      have h1 : (t + 1) * (t ^ 3 + t ^ 2 + t) = t ^ 4 + t := by
        have ht3_twice : t ^ 3 + t ^ 3 = 0 := CharTwo.add_self_eq_zero _
        have ht2_twice : t ^ 2 + t ^ 2 = 0 := CharTwo.add_self_eq_zero _
        linear_combination ht3_twice + ht2_twice
      rw [h1, ht4]
      exact CharTwo.add_self_eq_zero t
    constructor
    · intro h0 h1
      have ht1 : t = 1 := by
        dsimp [t]
        rw [add_comm]
        exact h1
      rw [ht1] at h0
      have h11 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have hone0 : (1 : K) = 0 := by linear_combination h0 - h11
      exact one_ne_zero hone0
    · intro hne
      rcases mul_eq_zero.mp hfac with ht1 | h0
      · exfalso
        apply hne
        have ht1' : t = 1 := by
          rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq]
          exact ht1
        dsimp [t] at ht1'
        rw [add_comm] at ht1'
        exact ht1'
      · exact h0
  have hbad_card : (Finset.univ.filter fun a : K ↦ a ^ 4 + a = 1).card = 4 := by
    have hK4 : Nat.card K = (2 ^ 2) ^ 2 := by
      rw [Nat.card_eq_fintype_card, hK]
      norm_num
    have h4 := TauCeti.FiniteField.natCard_pow_add_self_eq (p := 2) (n := 2) hK4 (c := (1 : K))
      (by simp)
    have heq : {a : K // a ^ 4 + a = 1} ≃ (Finset.univ.filter fun a : K ↦ a ^ 4 + a = 1) :=
      { toFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
        invFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr heq, ← Nat.card_eq_fintype_card]
    simpa using h4
  have hfibre_card (a : K) :
      Nat.card {b : K // b ^ 2 + b = a ^ 1 * (a ^ 2 + a)} =
        if a ^ 4 + a = 1 then 0 else 2 := by
    simp only [pow_one]
    split_ifs with ha
    · have hempty : IsEmpty {b : K // b ^ 2 + b = a * (a ^ 2 + a)} :=
        ⟨fun ⟨b, hb⟩ ↦ absurd ha ((hTr_suzuki a).mp ((hmem_range_iff _).mp ⟨b, hb⟩))⟩
      exact @Nat.card_of_isEmpty _ hempty
    · obtain ⟨b₀, hb₀⟩ := (hmem_range_iff _).mpr ((hTr_suzuki a).mpr ha)
      have heq_ker : {b : K // b ^ 2 + b = a * (a ^ 2 + a)} ≃ T.ker :=
        { toFun := fun b ↦ ⟨b.1 - b₀, by
            simp only [AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [sub_eq_add_neg, CharTwo.neg_eq,
              show (b.1 + b₀) ^ 2 = (b.1 + b₀) ^ (2 ^ 1) by simp, add_pow_expChar_pow]
            have h1 : b.1 ^ 2 + b.1 = b₀ ^ 2 + b₀ := hb₀.symm ▸ b.2
            have h2 : b₀ ^ 2 + b₀ ^ 2 = 0 := CharTwo.add_self_eq_zero _
            have h3 : b₀ + b₀ = 0 := CharTwo.add_self_eq_zero _
            linear_combination h1 + h2 + h3⟩
          invFun := fun b ↦ ⟨b.1 + b₀, by
            have hb := b.2
            simp only [AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hb
            rw [show (b.1 + b₀) ^ 2 = (b.1 + b₀) ^ (2 ^ 1) by simp, add_pow_expChar_pow]
            linear_combination hb + hb₀⟩
          left_inv := fun b ↦ Subtype.ext (sub_add_cancel b.1 b₀)
          right_inv := fun b ↦ Subtype.ext (add_sub_cancel_right b.1 b₀) }
      rw [Nat.card_congr heq_ker, hker_card]
  have hchar : ∀ a : K,
      (∀ b : K, b ^ 2 + b ≠ a ^ 1 * (a ^ 2 + a)) ∨
        Nat.card {b : K // b ^ 2 + b = a ^ 1 * (a ^ 2 + a)} = 2 := by
    intro a
    by_cases ha : a ^ 4 + a = 1
    · left
      intro b hb
      rw [pow_one] at hb
      exact absurd ha ((hTr_suzuki a).mp ((hmem_range_iff _).mp ⟨b, hb⟩))
    · right
      simp only [hfibre_card a, ite_eq_right_iff]
      exact fun hEq ↦ absurd hEq ha
  rw [suzuki_natCard_fibre_additive_eq (r := 0) (q₀ := 1) (q := 2) rfl rfl h hchar]
  simp_rw [hfibre_card, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, zero_add]
  have hcomp_card : (Finset.univ.filter fun a : K ↦ ¬ a ^ 4 + a = 1).card = 12 := by
    have hpart := (Finset.univ : Finset K).card_filter_add_card_filter_not
      (fun a : K ↦ a ^ 4 + a = 1)
    have hbad' : (Finset.univ.filter fun a : K ↦ a ^ 4 + a = 1).card = 4 := by
      convert hbad_card
    rw [hbad', Finset.card_univ, hK] at hpart
    omega
  rw [hcomp_card]

/-- Over `𝔽_{8^4}` (`Fintype.card K = 4096` in characteristic `2`), the Suzuki function field
`S_8` (`q₀ = 2`, `q = 8 > 2`, equation `y ^ 8 + y = x ^ 2 * (x ^ 8 + x)`) has strictly more than
`8 ^ 2 + 1 = 65` rational places (in fact at least `513`, from the `64` values `a ∈ 𝔽_{64} ⊂ K`
each splitting into `8` affine rational places plus the place at infinity). -/
theorem suzuki_q_eq_eight_over_gf4096_natCard_degree_one_places_gt
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [CharP K 2]
    (hK : Fintype.card K = 4096) {x y : F} (h : IsSuzukiCoordinates K 2 x y) :
    65 < Nat.card {P : TauCeti.Place K F // P.degree = 1} := by
  classical
  have : ExpChar K 2 := inferInstance
  have hpow4096 : ∀ z : K, z ^ 4096 = z := fun z ↦ by
    rw [← hK]
    exact FiniteField.pow_card z
  have add_pow_8 (u v : K) : (u + v) ^ 8 = u ^ 8 + v ^ 8 := by
    rw [show (u + v) ^ 8 = (u + v) ^ (2 ^ 3) by norm_num, add_pow_expChar_pow]
    norm_num
  have add_pow_64 (u v : K) : (u + v) ^ 64 = u ^ 64 + v ^ 64 := by
    rw [show (u + v) ^ 64 = (u + v) ^ (2 ^ 6) by norm_num, add_pow_expChar_pow]
    norm_num
  have add_pow_512 (u v : K) : (u + v) ^ 512 = u ^ 512 + v ^ 512 := by
    rw [show (u + v) ^ 512 = (u + v) ^ (2 ^ 9) by norm_num, add_pow_expChar_pow]
    norm_num
  let T : K →+ K :=
    { toFun := fun b ↦ b ^ 8 + b
      map_zero' := by simp
      map_add' := fun u v ↦ by rw [add_pow_8]; ring }
  have hK8_card : Nat.card T.ker = 8 := by
    have hK_units : Fintype.card Kˣ = 4095 := by
      rw [Fintype.card_units, hK]
    have h7_dvd : 7 ∣ Fintype.card Kˣ := by rw [hK_units]; decide
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord_g : orderOf g = 4095 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hK_units]
    let ζ : Kˣ := g ^ 585
    have hord_ζ : orderOf ζ = 7 := by
      rw [orderOf_pow, hord_g]
      decide
    have hζ_mem : ∀ j : Fin 7, ((ζ ^ j.1 : Kˣ) : K) ∈ T.ker := fun j ↦ by
      rw [AddMonoidHom.mem_ker]
      change (((ζ ^ j.1 : Kˣ) : K) ^ 8 + ((ζ ^ j.1 : Kˣ) : K)) = 0
      have h7 : ζ ^ 7 = 1 := by rw [← hord_ζ, pow_orderOf_eq_one]
      have hpow8 : (ζ ^ j.1) ^ 8 = ζ ^ j.1 := by
        rw [← pow_mul, show j.1 * 8 = 7 * j.1 + j.1 by ring, pow_add, pow_mul, h7, one_pow,
          one_mul]
      have hpow8K : (((ζ ^ j.1 : Kˣ) : K)) ^ 8 = ((ζ ^ j.1 : Kˣ) : K) := by
        exact_mod_cast congrArg (Units.val : Kˣ → K) hpow8
      rw [hpow8K]
      exact CharTwo.add_self_eq_zero _
    have h8_le : 8 ≤ Nat.card T.ker := by
      let f : Option (Fin 7) → T.ker :=
        Option.elim' ⟨0, map_zero T⟩ (fun j ↦ ⟨((ζ ^ j.1 : Kˣ) : K), hζ_mem j⟩)
      have hf_inj : Function.Injective f := by
        rintro (_ | i) (_ | j) hij
        · rfl
        · exfalso
          have h0 : (0 : K) = ((ζ ^ j.1 : Kˣ) : K) := congrArg Subtype.val hij
          exact (ζ ^ j.1).ne_zero h0.symm
        · exfalso
          have h0 : ((ζ ^ i.1 : Kˣ) : K) = 0 := congrArg Subtype.val hij
          exact (ζ ^ i.1).ne_zero h0
        · congr 1
          have hval : (ζ ^ i.1 : Kˣ) = ζ ^ j.1 := Units.ext (congrArg Subtype.val hij)
          exact Fin.ext (pow_injOn_Iio_orderOf (by omega : i.1 < orderOf ζ)
            (by omega : j.1 < orderOf ζ) hval)
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
      exact hle
    have h8_ge : Nat.card T.ker ≤ 8 := by
      let PT : K[X] := X ^ 8 + X
      have hPT_ne : PT ≠ 0 := by
        intro h0
        have := congrArg (fun p : K[X] ↦ p.coeff 8) h0
        simp [PT, coeff_X_of_ne_one (by decide : 8 ≠ 1)] at this
      have hsub : (T.ker : Set K) ⊆ PT.roots.toFinset := by
        intro b hb
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPT_ne]
        simpa [PT, T] using hb
      have h1 : Nat.card T.ker ≤ PT.roots.toFinset.card := by
        change Nat.card (T.ker : Set K) ≤ PT.roots.toFinset.card
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      have h2 : PT.roots.toFinset.card ≤ 8 :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' PT).trans (by
          dsimp [PT]; compute_degree!))
      exact h1.trans h2
    omega
  have hrange_card : Nat.card T.range = 512 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := T)
      (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset K).image T)
      fun a _ ↦ Finset.mem_image_of_mem T (Finset.mem_univ a)
    have hfib_card : ∀ c ∈ (Finset.univ : Finset K).image T,
        (Finset.univ.filter fun b : K ↦ T b = c).card = 8 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨b₀, _, rfl⟩
      have heq : (Finset.univ.filter fun b : K ↦ T b = T b₀) ≃ T.ker :=
        { toFun := fun b ↦ ⟨b.1 - b₀, by
            rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp b.2).2, sub_self]⟩
          invFun := fun k ↦ ⟨k.1 + b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [map_add, AddMonoidHom.mem_ker.mp k.2, zero_add]⟩⟩
          left_inv := fun b ↦ Subtype.ext (sub_add_cancel b.1 b₀)
          right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 b₀) }
      rw [← Fintype.card_coe, Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hK8_card]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hK] at hfib
    have himg : Nat.card T.range = ((Finset.univ : Finset K).image T).card := by
      have heq : T.range ≃ ((Finset.univ : Finset K).image T) :=
        { toFun := fun c ↦ ⟨c.1, by
            rcases c.2 with ⟨b, hb⟩
            rw [← hb]
            exact Finset.mem_image_of_mem T (Finset.mem_univ b)⟩
          invFun := fun c ↦ ⟨c.1, by
            rcases Finset.mem_image.mp c.2 with ⟨b, _, hb⟩
            exact ⟨b, hb⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  let Tr : K →+ K :=
    { toFun := fun c ↦ c + c ^ 8 + c ^ 64 + c ^ 512
      map_zero' := by simp
      map_add' := fun u v ↦ by rw [add_pow_8, add_pow_64, add_pow_512]; ring }
  have hle_ker : T.range ≤ Tr.ker := by
    rintro _ ⟨b, rfl⟩
    simp only [AddMonoidHom.mem_ker, Tr, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h1 : (b ^ 8 + b) ^ 8 = b ^ 64 + b ^ 8 := by rw [add_pow_8, ← pow_mul]
    have h2 : (b ^ 8 + b) ^ 64 = b ^ 512 + b ^ 64 := by rw [add_pow_64, ← pow_mul]
    have h3 : (b ^ 8 + b) ^ 512 = b + b ^ 512 := by
      rw [add_pow_512, ← pow_mul, show 8 * 512 = 4096 by norm_num, hpow4096 b]
    rw [h1, h2, h3]
    have hc1 : b ^ 8 + b ^ 8 = 0 := CharTwo.add_self_eq_zero _
    have hc2 : b ^ 64 + b ^ 64 = 0 := CharTwo.add_self_eq_zero _
    have hc3 : b ^ 512 + b ^ 512 = 0 := CharTwo.add_self_eq_zero _
    have hc4 : b + b = 0 := CharTwo.add_self_eq_zero _
    linear_combination hc1 + hc2 + hc3 + hc4
  have hTr_ker_le : Nat.card Tr.ker ≤ 512 := by
    let PTr : K[X] := X + X ^ 8 + X ^ 64 + X ^ 512
    have hPTr_ne : PTr ≠ 0 := by
      intro h0
      have := congrArg (fun p : K[X] ↦ p.coeff 512) h0
      simp [PTr, coeff_X_of_ne_one (by decide : 512 ≠ 1)] at this
    have hsub : (Tr.ker : Set K) ⊆ PTr.roots.toFinset := by
      intro c hc
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPTr_ne]
      change Tr c = 0 at hc
      simpa [PTr, Tr] using hc
    have h1 : Nat.card Tr.ker ≤ PTr.roots.toFinset.card := by
      change Nat.card (Tr.ker : Set K) ≤ PTr.roots.toFinset.card
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have h2 : PTr.roots.toFinset.card ≤ 512 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' PTr).trans (by
        dsimp [PTr]; compute_degree!))
    exact h1.trans h2
  have hrange_eq_ker : T.range = Tr.ker := by
    apply SetLike.coe_injective
    refine Set.eq_of_subset_of_ncard_le hle_ker ?_ (Set.toFinite _)
    change Nat.card (Tr.ker : Set K) ≤ Nat.card (T.range : Set K)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    change Nat.card Tr.ker ≤ Nat.card T.range
    rw [hrange_card]
    exact hTr_ker_le
  have hmem_range_iff : ∀ c : K, (∃ b : K, b ^ 8 + b = c) ↔ Tr c = 0 := by
    intro c
    change c ∈ T.range ↔ c ∈ Tr.ker
    rw [hrange_eq_ker]
  let S64 : Finset K := Finset.univ.filter fun a : K ↦ a ^ 64 = a
  have hS64_card : 64 ≤ S64.card := by
    have hK_units : Fintype.card Kˣ = 4095 := by
      rw [Fintype.card_units, hK]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord_g : orderOf g = 4095 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hK_units]
    let ξ : Kˣ := g ^ 65
    have hord_ξ : orderOf ξ = 63 := by
      rw [orderOf_pow, hord_g]
      decide
    have hξ_mem : ∀ j : Fin 63, ((ξ ^ j.1 : Kˣ) : K) ∈ S64 := fun j ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h63 : ξ ^ 63 = 1 := by rw [← hord_ξ, pow_orderOf_eq_one]
      have hpow64 : (ξ ^ j.1) ^ 64 = ξ ^ j.1 := by
        rw [← pow_mul, show j.1 * 64 = 63 * j.1 + j.1 by ring, pow_add, pow_mul, h63, one_pow,
          one_mul]
      exact_mod_cast congrArg (Units.val : Kˣ → K) hpow64
    let f : Option (Fin 63) → S64 :=
      Option.elim' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        (fun j ↦ ⟨((ξ ^ j.1 : Kˣ) : K), hξ_mem j⟩)
    have hf_inj : Function.Injective f := by
      rintro (_ | i) (_ | j) hij
      · rfl
      · exfalso
        have h0 : (0 : K) = ((ξ ^ j.1 : Kˣ) : K) := congrArg Subtype.val hij
        exact (ξ ^ j.1).ne_zero h0.symm
      · exfalso
        have h0 : ((ξ ^ i.1 : Kˣ) : K) = 0 := congrArg Subtype.val hij
        exact (ξ ^ i.1).ne_zero h0
      · congr 1
        have hval : (ξ ^ i.1 : Kˣ) = ξ ^ j.1 := Units.ext (congrArg Subtype.val hij)
        exact Fin.ext (pow_injOn_Iio_orderOf (by omega : i.1 < orderOf ξ)
          (by omega : j.1 < orderOf ξ) hval)
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at hle
    exact hle
  have hfibre_card_S64 : ∀ a ∈ S64,
      Nat.card {b : K // b ^ 8 + b = a ^ 2 * (a ^ 8 + a)} = 8 := by
    intro a ha
    have ha64 : a ^ 64 = a := (Finset.mem_filter.mp ha).2
    set c : K := a ^ 2 * (a ^ 8 + a)
    have hc64 : c ^ 64 = c := by
      dsimp only [c]
      rw [mul_pow, add_pow_64, ← pow_mul, ← pow_mul, mul_comm 2 64, mul_comm 8 64,
        pow_mul, pow_mul, ha64]
    have hTrc : Tr c = 0 := by
      simp only [Tr, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hc512 : c ^ 512 = c ^ 8 := by
        rw [show (512 : ℕ) = 64 * 8 by norm_num, pow_mul, hc64]
      rw [hc64, hc512]
      have h1 : c + c = 0 := CharTwo.add_self_eq_zero c
      have h2 : c ^ 8 + c ^ 8 = 0 := CharTwo.add_self_eq_zero (c ^ 8)
      linear_combination h1 + h2
    obtain ⟨b₀, hb₀⟩ := (hmem_range_iff c).mpr hTrc
    have heq_ker : {b : K // b ^ 8 + b = c} ≃ T.ker :=
      { toFun := fun b ↦ ⟨b.1 - b₀, by
          simp only [AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [sub_eq_add_neg, CharTwo.neg_eq, add_pow_8]
          have h1 : b.1 ^ 8 + b.1 = b₀ ^ 8 + b₀ := hb₀.symm ▸ b.2
          have h2 : b₀ ^ 8 + b₀ ^ 8 = 0 := CharTwo.add_self_eq_zero _
          have h3 : b₀ + b₀ = 0 := CharTwo.add_self_eq_zero _
          linear_combination h1 + h2 + h3⟩
        invFun := fun b ↦ ⟨b.1 + b₀, by
          have hb := b.2
          simp only [AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hb
          rw [add_pow_8]
          linear_combination hb + hb₀⟩
        left_inv := fun b ↦ Subtype.ext (sub_add_cancel b.1 b₀)
        right_inv := fun b ↦ Subtype.ext (add_sub_cancel_right b.1 b₀) }
    rw [Nat.card_congr heq_ker, hK8_card]
  have hchar : ∀ a : K,
      (∀ b : K, b ^ 8 + b ≠ a ^ 2 * (a ^ 8 + a)) ∨
        Nat.card {b : K // b ^ 8 + b = a ^ 2 * (a ^ 8 + a)} = 8 := by
    intro a
    by_cases hTr0 : Tr (a ^ 2 * (a ^ 8 + a)) = 0
    · obtain ⟨b₀, hb₀⟩ := (hmem_range_iff _).mpr hTr0
      have heq_ker : {b : K // b ^ 8 + b = a ^ 2 * (a ^ 8 + a)} ≃ T.ker :=
        { toFun := fun b ↦ ⟨b.1 - b₀, by
            simp only [AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [sub_eq_add_neg, CharTwo.neg_eq, add_pow_8]
            have h1 : b.1 ^ 8 + b.1 = b₀ ^ 8 + b₀ := hb₀.symm ▸ b.2
            have h2 : b₀ ^ 8 + b₀ ^ 8 = 0 := CharTwo.add_self_eq_zero _
            have h3 : b₀ + b₀ = 0 := CharTwo.add_self_eq_zero _
            linear_combination h1 + h2 + h3⟩
          invFun := fun b ↦ ⟨b.1 + b₀, by
            have hb := b.2
            simp only [AddMonoidHom.mem_ker, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hb
            rw [add_pow_8]
            linear_combination hb + hb₀⟩
          left_inv := fun b ↦ Subtype.ext (sub_add_cancel b.1 b₀)
          right_inv := fun b ↦ Subtype.ext (add_sub_cancel_right b.1 b₀) }
      right
      rw [Nat.card_congr heq_ker, hK8_card]
    · left
      intro b hb
      exact hTr0 ((hmem_range_iff _).mp ⟨b, hb⟩)
  rw [suzuki_natCard_fibre_additive_eq (r := 1) (q₀ := 2) (q := 8) rfl rfl h hchar]
  have hsum_le : ∑ a ∈ S64, Nat.card {b : K // b ^ 8 + b = a ^ 2 * (a ^ 8 + a)} ≤
      ∑ a : K, Nat.card {b : K // b ^ 8 + b = a ^ 2 * (a ^ 8 + a)} :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hS64_sum :
      ∑ a ∈ S64, Nat.card {b : K // b ^ 8 + b = a ^ 2 * (a ^ 8 + a)} = S64.card * 8 := by
    rw [Finset.sum_congr rfl hfibre_card_S64, Finset.sum_const, smul_eq_mul]
  omega

end Papers.arxiv_2105_00178
