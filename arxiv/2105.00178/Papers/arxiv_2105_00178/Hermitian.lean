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
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2105_00178.CurveExtensions
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Hermitian Function Field `H_q : y ^ q + y = x ^ (q + 1)`

Existence, genus formula `2 * g = q * (q - 1)`, and rational place count `q ^ 3 + 1` over `𝔽_{q²}`
for the Hermitian function field (`arXiv:2105.00178v2`, Section 6), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2105_00178.exists_hermitianFunctionField`: existence of a function field with
  Hermitian coordinates over any field `K`.
- `Papers.arxiv_2105_00178.hermitian_genus_eq`: genus formula `2 * g = q * (q - 1)`.
- `Papers.arxiv_2105_00178.hermitian_natCard_degree_one_places`: rational place count
  `q ^ 3 + 1` over `𝔽_{q²}`.
- `Papers.arxiv_2105_00178.hermitian_H4_exists_place_six_le_dim_ten`: existence of a rational
  place `P_∞` on `H_4` (`g = 6`) with `6 ≤ ℓ(10 P_∞)` (`deg(10 P_∞) = 2g - 2`).

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`, Section 6,
  Hermitian function field bullet): `exists_hermitianFunctionField`, `hermitian_genus_eq`,
  `hermitian_natCard_degree_one_places`, `hermitian_H4_exists_place_six_le_dim_ten`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00178

open Polynomial
open scoped IntermediateField

universe u

/-- Existence of a Hermitian function field `H_q : y ^ q + y = x ^ (q + 1)` over any field `K`
for `1 < q`. -/
theorem exists_hermitianFunctionField (K : Type u) [Field K] {q : ℕ} (hq : 1 < q) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F),
      TauCeti.IsFunctionField K F ∧ ∃ x y : F, TauCeti.IsHermitianCoordinates K q x y := by
  obtain ⟨F, _, _, x, y, h⟩ := TauCeti.exists_isHermitianCoordinates K hq
  exact ⟨F, inferInstance, inferInstance, h.isFunctionField, x, y, h⟩

/-- The genus of the Hermitian function field `H_q : y ^ q + y = x ^ (q + 1)` in exponential
characteristic `p` with `q = p ^ r > 1` satisfies `2 * g = q * (q - 1)`. -/
theorem hermitian_genus_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    {x y : F} (h : TauCeti.IsHermitianCoordinates K q x y) :
    2 * TauCeti.genus K F = q * (q - 1) := by
  subst hq_pow
  exact h.two_mul_genus_eq hq (TauCeti.natCast_pow_expChar_eq_zero hq)

/-- Over `𝔽_{q²}` (`Fintype.card K = q ^ 2` with `q = p ^ r > 1`), the Hermitian function field
`H_q : y ^ q + y = x ^ (q + 1)` has `q ^ 3 + 1` rational places. -/
theorem hermitian_natCard_degree_one_places {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    (hK : Fintype.card K = q ^ 2) {x y : F} (h : TauCeti.IsHermitianCoordinates K q x y) :
    Nat.card {P : TauCeti.Place K F // P.degree = 1} = q ^ 3 + 1 := by
  classical
  subst hq_pow
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  have hfin_rat : Module.finrank (RatFunc K) F = p ^ r := by
    rw [← TauCeti.finrank_adjoin_algebraMap_X (k := K) (F := F),
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.finrank_adjoin_x hq
  have hmin : minpoly (RatFunc K) y = X ^ (p ^ r) + X - C (RatFunc.X ^ (p ^ r + 1)) :=
    minpoly_eq_X_pow_add_X_sub_C hq hgen hfin_rat <| by
      rw [map_pow, TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
      exact h.equation
  let V := additiveSubgroupRoots K (RatFunc K) p r
  have hVcard_nat : Nat.card V = p ^ r := by
    rw [natCard_additiveSubgroupRoots]
    exact TauCeti.FiniteField.natCard_pow_add_self_eq (Nat.card_eq_fintype_card.trans hK)
      (zero_pow (by omega))
  have hVfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype V := Fintype.ofFinite V
  have hVcard : Fintype.card V = p ^ r := by rw [← Nat.card_eq_fintype_card, hVcard_nat]
  have hVpoly : V.additivePolynomial = X ^ (p ^ r) + X :=
    additivePolynomial_eq_X_pow_add_X V hq hVcard fun c ⟨a, ha, hca⟩ ↦ by
      rw [hca, ← map_pow, ← map_add, ha, map_zero]
  have hy_eq : aeval y V.additivePolynomial =
      algebraMap (RatFunc K) F (RatFunc.X ^ (p ^ r + 1)) := by
    rw [hVpoly, map_add, aeval_X_pow, aeval_X, map_pow,
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  obtain ⟨Pinf, hPinf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.infty K)
  dsimp only at hPinf
  have htot_inf : TauCeti.Place.IsTotallyRamified (RatFunc K) Pinf := by
    refine TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      K (RatFunc K) V (fun c ⟨a, _, hca⟩ ↦ hca ▸ isAlgebraic_algebraMap a) hgen hy_eq ?_ ?_
    · rw [hPinf, TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
      omega
    · rw [hPinf, TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X, hVcard]
      simp
  have hfibre_fin (a : K) : Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} = p ^ r := by
    let Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)
    have hX : RatFunc.X ∈ Q.integers :=
      TauCeti.Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)
    have hu : (RatFunc.X : RatFunc K) ^ (p ^ r + 1) ∈ Q.integers := pow_mem hX (p ^ r + 1)
    have hres : IsLocalRing.residue Q.integers ⟨RatFunc.X ^ (p ^ r + 1), hu⟩ =
        algebraMap K Q.ResidueField (a ^ (p ^ r + 1)) := by
      have hpow :
          (⟨RatFunc.X ^ (p ^ r + 1), hu⟩ : Q.integers) = ⟨RatFunc.X, hX⟩ ^ (p ^ r + 1) :=
        Subtype.ext rfl
      rw [hpow, map_pow, residue_X_adicOfIrreducible_X_sub_C a, ← map_pow]
    have hfix : (a ^ (p ^ r + 1)) ^ (p ^ r) = a ^ (p ^ r + 1) := by
      have hpowK : a ^ ((p ^ r) ^ 2) = a := by
        rw [← hK]
        exact FiniteField.pow_card a
      calc
        (a ^ (p ^ r + 1)) ^ (p ^ r) = a ^ ((p ^ r) ^ 2 + p ^ r) := by ring
        _ = a ^ ((p ^ r) ^ 2) * a ^ (p ^ r) := pow_add a ((p ^ r) ^ 2) (p ^ r)
        _ = a * a ^ (p ^ r) := by rw [hpowK]
        _ = a ^ (p ^ r + 1) := by ring
    have hroots : Nat.card {b : K // b ^ (p ^ r) + b = a ^ (p ^ r + 1)} = p ^ r :=
      TauCeti.FiniteField.natCard_pow_add_self_eq (Nat.card_eq_fintype_card.trans hK) hfix
    exact natCard_fibre_of_additive_kummer a hq hgen hmin hu hres hroots
  have : ∀ o : Option K, Finite {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
    fun o ↦ finite_fibre_degOne (TauCeti.Place.ratFuncDegreeOneEquiv K o).1
  rw [Nat.card_congr (degreeOnePlacesEquivSigma K F), Nat.card_sigma]
  have hsum : ∀ o : Option K, Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} =
      Option.elim o 1 (fun _ ↦ p ^ r) := by
    rintro (_ | a)
    · rw [TauCeti.Place.ratFuncDegreeOneEquiv_none]
      exact natCard_fibre_of_isTotallyRamified hPinf htot_inf
    · rw [TauCeti.Place.ratFuncDegreeOneEquiv_some]
      exact hfibre_fin a
  simp_rw [hsum, Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_const,
    Finset.card_univ, hK, smul_eq_mul]
  ring

/-- On the Hermitian function field `H_4 : y ^ 4 + y = x ^ 5` over `𝔽_{16}` (`g = 6`), the unique
place `P_∞` lying over the place at infinity of `K(x)` is rational (`P_∞.degree = 1`) and
satisfies `ℓ(10 P_∞) ≥ 6` (in fact `10 P_∞` is canonical of degree `2g - 2 = 10`). -/
theorem hermitian_H4_exists_place_six_le_dim_ten
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [ExpChar K 2]
    (hK : Fintype.card K = 4 ^ 2) {x y : F} (h : TauCeti.IsHermitianCoordinates K 4 x y) :
    ∃ Pinf : TauCeti.Place K F, Pinf.degree = 1 ∧
      6 ≤ TauCeti.Divisor.dim ((10 : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) := by
  classical
  have hq : (1 : ℕ) < 4 := by decide
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  have hfin_rat : Module.finrank (RatFunc K) F = 4 := by
    rw [← TauCeti.finrank_adjoin_algebraMap_X (k := K) (F := F),
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.finrank_adjoin_x hq
  let V := additiveSubgroupRoots K (RatFunc K) 2 2
  have hVcard_nat : Nat.card V = 4 := by
    rw [natCard_additiveSubgroupRoots]
    exact TauCeti.FiniteField.natCard_pow_add_self_eq (Nat.card_eq_fintype_card.trans hK)
      (by norm_num)
  have hVfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype V := Fintype.ofFinite V
  have hVcard : Fintype.card V = 4 := by rw [← Nat.card_eq_fintype_card, hVcard_nat]
  have hVpoly : V.additivePolynomial = X ^ 4 + X :=
    additivePolynomial_eq_X_pow_add_X V hq hVcard fun c ⟨a, ha, hca⟩ ↦ by
      rw [hca, ← map_pow, ← map_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ha, map_zero]
  have hy_eq : aeval y V.additivePolynomial = algebraMap (RatFunc K) F (RatFunc.X ^ 5) := by
    rw [hVpoly, map_add, aeval_X_pow, aeval_X, map_pow,
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  obtain ⟨Pinf, hPinf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.infty K)
  dsimp only at hPinf
  have htot_inf : TauCeti.Place.IsTotallyRamified (RatFunc K) Pinf := by
    refine TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      K (RatFunc K) V (fun c ⟨a, _, hca⟩ ↦ hca ▸ isAlgebraic_algebraMap a) hgen hy_eq ?_ ?_
    · rw [hPinf, TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X]; omega
    · rw [hPinf, TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X, hVcard]
      simp only [Nat.cast_ofNat, Int.reduceNeg, mul_neg, mul_one, Int.gcd_neg]
      decide
  have hPinf_deg : Pinf.degree = 1 := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) Pinf, hPinf,
      TauCeti.Place.degree_infty,
      TauCeti.Place.relativeDegree_eq_one_of_isTotallyRamified K (F := RatFunc K) htot_inf, mul_one]
  have hram : TauCeti.Place.ramificationIdx (RatFunc K) Pinf = 4 := by
    have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite (RatFunc K) F
    rw [TauCeti.Place.isTotallyRamified_iff] at htot_inf
    exact htot_inf.trans hfin_rat
  have hx_alg : algebraMap (RatFunc K) F RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_x
  have hx0 : x ≠ 0 := by
    rw [← hx_alg]
    exact (map_ne_zero (algebraMap (RatFunc K) F)).mpr RatFunc.X_ne_zero
  have hPinf_ord_x : Pinf.ord x = -4 := by
    rw [← hx_alg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Pinf, hram, hPinf,
      TauCeti.Place.ord_infty, RatFunc.intDegree_X]
    norm_num
  have hPinf_ord_y : Pinf.ord y = -5 := by
    have hmul := h.mul_ord_y_eq hq (P := Pinf) (by omega)
    omega
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [Pinf.ord_zero] at hPinf_ord_y
    omega
  have hQ_ord_x : ∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord x := fun Q hQ ↦ by
    have hQres : Q.restrict K (RatFunc K) ≠ TauCeti.Place.infty K := fun heq ↦
      hQ (TauCeti.Place.eq_of_isTotallyRamified K (RatFunc K) htot_inf (heq.trans hPinf.symm))
    have hXint : RatFunc.X ∈ (Q.restrict K (RatFunc K)).integers := by
      by_contra hnot
      exact hQres (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
    rw [← hx_alg]
    exact Q.mem_integers_iff_ord_nonneg.mp
      ((TauCeti.Place.mem_integers_restrict_iff K (RatFunc K) Q RatFunc.X).mp hXint)
  have hQ_ord_y : ∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord y := fun Q hQ ↦ by
    by_contra hlt
    push Not at hlt
    have hne : Q.ord (y ^ 4) ≠ Q.ord y := by rw [Q.ord_pow]; omega
    have hsum := Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 4 hy0) hy0 hne
    rw [h.equation, Q.ord_pow, Q.ord_pow] at hsum
    simp only [Nat.cast_ofNat] at hsum
    rw [min_eq_left (by omega : (4 : ℤ) * Q.ord y ≤ Q.ord y)] at hsum
    have := hQ_ord_x Q hQ
    omega
  have hmem_of_ord : ∀ (m : ℤ) (g : F), g ≠ 0 → -m ≤ Pinf.ord g →
      (∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord g) →
      g ∈ TauCeti.riemannRochSpace (m • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) :=
    fun m g hg0 hinf hQ ↦
      (TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hg0).mpr ⟨hinf, hQ⟩
  have hdim_step : ∀ (a b : ℤ) (g : F), a < b → g ≠ 0 → Pinf.ord g = -b →
      (∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord g) →
      TauCeti.Divisor.dim (a • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) <
        TauCeti.Divisor.dim (b • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) := by
    intro a b g hab hg0 hord hQ
    have := TauCeti.finiteDimensional_riemannRochSpace hF
      (D := b • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf)
    rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (TauCeti.riemannRochSpace_mono (TauCeti.AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q ↦ by
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
        have hnn := TauCeti.AlgebraicGeometry.WeilDivisor.coeff_le_coeff
          (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg Pinf) Q
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero] at hnn
        nlinarith))
      fun hEq ↦ ?_)
    have hgin : g ∈ TauCeti.riemannRochSpace
        (a • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) :=
      hEq ▸ hmem_of_ord b g hg0 (by omega) hQ
    have hge := ((TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hg0).mp hgin).1
    omega
  have h0 :
      1 ≤ TauCeti.Divisor.dim ((0 : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) := by
    have hne : TauCeti.riemannRochSpace
        ((0 : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) ≠ ⊥ := by
      intro hbot
      have h1 : (1 : F) ∈ TauCeti.riemannRochSpace
          ((0 : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint Pinf) :=
        hmem_of_ord 0 1 one_ne_zero (by rw [Pinf.ord_one]; omega)
          fun Q _ ↦ by rw [Q.ord_one]
      rw [hbot, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    exact (TauCeti.Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mpr hne
  have h04 := hdim_step 0 4 x (by decide) hx0 hPinf_ord_x hQ_ord_x
  have h45 := hdim_step 4 5 y (by decide) hy0 hPinf_ord_y hQ_ord_y
  have h58 := hdim_step 5 8 (x ^ 2) (by decide) (pow_ne_zero 2 hx0)
    (by rw [Pinf.ord_pow, hPinf_ord_x]; norm_num)
    fun Q hQ ↦ by rw [Q.ord_pow]; have := hQ_ord_x Q hQ; omega
  have h89 := hdim_step 8 9 (x * y) (by decide) (mul_ne_zero hx0 hy0)
    (by rw [Pinf.ord_mul hx0 hy0, hPinf_ord_x, hPinf_ord_y]; norm_num)
    fun Q hQ ↦ by rw [Q.ord_mul hx0 hy0]; have := hQ_ord_x Q hQ; have := hQ_ord_y Q hQ; omega
  have h910 := hdim_step 9 10 (y ^ 2) (by decide) (pow_ne_zero 2 hy0)
    (by rw [Pinf.ord_pow, hPinf_ord_y]; norm_num)
    fun Q hQ ↦ by rw [Q.ord_pow]; have := hQ_ord_y Q hQ; omega
  exact ⟨Pinf, hPinf_deg, by omega⟩

end Papers.arxiv_2105_00178
