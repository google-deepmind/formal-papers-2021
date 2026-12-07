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
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Papers.arxiv_2105_00178.CurveExtensions
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.FieldTheory.ArtinSchreier.Additive
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Garcia–Stichtenoth Function Field `T_q : y ^ q + y = x ^ q / (x ^ (q - 1) + 1)`

Existence, irreducibility of the defining polynomial, genus formula `g = (q - 1) ^ 2`, rational
place count `q ^ 3 - q ^ 2 + 2 * q` over `𝔽_{q²}`, and the Riemann–Roch dimension `ℓ(15 P_∞) = 7`
for `T_4` over `𝔽_{16}` (`arXiv:2105.00178v2`, Section 6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00178.IsGarciaStichtenothCoordinates`,
  `Papers.arxiv_2105_00178.garciaStichtenothPoly`,
  `Papers.arxiv_2105_00178.irreducible_garciaStichtenothPoly`,
  `Papers.arxiv_2105_00178.GarciaStichtenothFunctionField`,
  `Papers.arxiv_2105_00178.exists_garciaStichtenothFunctionField`: defining equation,
  irreducibility, and concrete construction of `T_q`.
- `Papers.arxiv_2105_00178.garciaStichtenoth_genus_eq`: genus formula `g = (q - 1) ^ 2`.
- `Papers.arxiv_2105_00178.garciaStichtenoth_natCard_degree_one_places`: rational place count
  `q ^ 3 - q ^ 2 + 2 * q` over `𝔽_{q²}`.
- `Papers.arxiv_2105_00178.garciaStichtenoth_exists_place_dim_fifteen_eq_seven`: existence of a
  rational place `P_∞` on `T_4` over `𝔽_{16}` with `ℓ(15 P_∞) = 7`.

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`, Section 6,
  Garcia–Stichtenoth function field bullet and Table 1 Row 9): `IsGarciaStichtenothCoordinates`,
  `GarciaStichtenothFunctionField`, `garciaStichtenoth_genus_eq`,
  `garciaStichtenoth_natCard_degree_one_places`,
  `garciaStichtenoth_exists_place_dim_fifteen_eq_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00178

open Polynomial TauCeti.AlgebraicGeometry
open scoped IntermediateField

universe u

/-- **Garcia–Stichtenoth coordinates** with parameter `q`: `x` is transcendental over `K`, `x` and
`y` generate `F` over `K`, and `y ^ q + y = x ^ q / (x ^ (q - 1) + 1)`. -/
structure IsGarciaStichtenothCoordinates (K : Type*) {F : Type*} [Field K] [Field F]
    [Algebra K F] (q : ℕ) (x y : F) : Prop where
  /-- `x` is transcendental over `K`. -/
  transcendental_x : Transcendental K x
  /-- `x` and `y` generate `F` over `K`. -/
  adjoin_eq_top : K⟮x, y⟯ = ⊤
  /-- The Garcia–Stichtenoth equation `y ^ q + y = x ^ q / (x ^ (q - 1) + 1)`. -/
  equation : y ^ q + y = x ^ q / (x ^ (q - 1) + 1)

namespace IsGarciaStichtenothCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {q : ℕ} {x y : F}
variable (h : IsGarciaStichtenothCoordinates K q x y)
include h

/-- `y` generates `F` over `K(x)`. -/
theorem adjoin_adjoin_eq_top : K⟮x⟯⟮y⟯ = ⊤ :=
  IntermediateField.restrictScalars_injective K <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, h.adjoin_eq_top,
      IntermediateField.restrictScalars_top]

/-- `y` is integral over `K(x)` for `1 < q`. -/
theorem isIntegral_adjoin_x (hq : 1 < q) : IsIntegral K⟮x⟯ y := by
  set u : K⟮x⟯ := IntermediateField.AdjoinSimple.gen K x ^ q /
    (IntermediateField.AdjoinSimple.gen K x ^ (q - 1) + 1)
  have hmon : (X ^ q + X - C u : K⟮x⟯[X]).Monic := by
    rw [add_sub_assoc]
    exact monic_X_pow_add ((degree_X_sub_C_le u).trans_lt (by exact_mod_cast hq))
  refine ⟨X ^ q + X - C u, hmon, ?_⟩
  rw [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]
  simp only [u, map_div₀, map_add, map_pow, map_one, IntermediateField.AdjoinSimple.algebraMap_gen]
  exact sub_eq_zero.mpr h.equation

/-- `F` is finite-dimensional over `K(x)` for `1 < q`. -/
theorem finiteDimensional_adjoin_x (hq : 1 < q) : FiniteDimensional K⟮x⟯ F := by
  have := IntermediateField.adjoin.finiteDimensional (h.isIntegral_adjoin_x hq)
  rw [h.adjoin_adjoin_eq_top] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- A field with Garcia–Stichtenoth coordinates (`1 < q`) is an algebraic function field over
`K`. -/
theorem isFunctionField (hq : 1 < q) : TauCeti.IsFunctionField K F :=
  have := h.finiteDimensional_adjoin_x hq
  h.transcendental_x.isFunctionField_adjoin.finite_extension

end IsGarciaStichtenothCoordinates

/-- The defining polynomial `Y ^ q + Y - X ^ q / (X ^ (q - 1) + 1)` of the Garcia–Stichtenoth
function field over `RatFunc K`. -/
noncomputable def garciaStichtenothPoly (K : Type*) [Field K] (q : ℕ) : (RatFunc K)[X] :=
  X ^ q + X - C (RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1))

/-- Existence of a Garcia–Stichtenoth function field `T_q : y ^ q + y = x ^ q / (x ^ (q - 1) + 1)`
over any field `K` and any `1 < q`. -/
theorem exists_garciaStichtenothFunctionField (K : Type u) [Field K] {q : ℕ} (hq : 1 < q) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F),
      TauCeti.IsFunctionField K F ∧ ∃ x y : F, IsGarciaStichtenothCoordinates K q x y := by
  classical
  let L := AlgebraicClosure (RatFunc K)
  let a : L := algebraMap (RatFunc K) L RatFunc.X
  let f : (RatFunc K)[X] := garciaStichtenothPoly K q
  have hdeg : f.degree = q := by
    dsimp [f, garciaStichtenothPoly]
    rw [add_sub_assoc, degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast hq)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero L f
    (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
  let E := IntermediateField.adjoin K {a, b}
  let x : E := ⟨a, IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)⟩
  let y : E := ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)⟩
  have hcoord : IsGarciaStichtenothCoordinates K q x y := by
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
      dsimp only [f, garciaStichtenothPoly] at hb
      rw [aeval_def, eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C] at hb
      simp only [map_div₀, map_add, map_pow, map_one] at hb
      exact sub_eq_zero.mp hb
  exact ⟨E, inferInstance, inferInstance, hcoord.isFunctionField hq, x, y, hcoord⟩

private theorem garciaStichtenoth_roots_props {K : Type*} [Field K] [Fintype K]
    {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    (hK : Fintype.card K = q ^ 2) :
    (X ^ (q - 1) + 1 : K[X]).Separable ∧
      (X ^ (q - 1) + 1 : K[X]).Splits ∧
      Nat.card {α : K // α ^ (q - 1) + 1 = 0} = q - 1 := by
  classical
  have hq0 : (q : K) = 0 := hq_pow ▸ TauCeti.natCast_pow_expChar_eq_zero (hq_pow ▸ hq)
  have h1_le_q2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have h1_lt_q2 : 1 < q ^ 2 := by nlinarith
  have hsep : (X ^ (q - 1) + 1 : K[X]).Separable := by
    rw [Polynomial.separable_def']
    refine ⟨1, X, ?_⟩
    rw [derivative_add, derivative_X_pow, derivative_one, add_zero]
    have hq1 : ((q - 1 : ℕ) : K) = -1 := by
      rw [Nat.cast_sub (by omega), hq0, Nat.cast_one, zero_sub]
    rw [hq1, C_neg, C_1]
    have hpow : (X : K[X]) * (-1 * X ^ (q - 2)) = -X ^ (q - 1) := by
      rw [mul_left_comm, ← pow_succ', show (q - 2) + 1 = q - 1 by omega, neg_one_mul]
    linear_combination hpow
  have hdvd : (X ^ (q - 1) + 1 : K[X]) ∣ X ^ (q ^ 2) - X := by
    have hneg1 : (-1 : K) ^ (q + 1) = 1 := by
      rcases ‹ExpChar K p› with _ | hp_prime
      · have hq0' : q = 0 := by exact_mod_cast hq0
        omega
      · rcases eq_or_ne p 2 with rfl | hp2
        · have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          have hneg : (-1 : K) = 1 := by linear_combination -h2
          rw [hneg, one_pow]
        · have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
          have hq_odd : q % 2 = 1 := by
            rw [hq_pow, Nat.pow_mod, hp_odd, one_pow, Nat.one_mod]
          obtain ⟨m, hm⟩ : Even (q + 1) := by
            rw [even_iff_two_dvd]
            omega
          rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h1 : (X ^ (q - 1) - C (-1 : K) : K[X]) ∣
        ((X ^ (q - 1)) ^ (q + 1) - (C (-1 : K)) ^ (q + 1)) :=
      sub_dvd_pow_sub_pow (X ^ (q - 1)) (C (-1)) (q + 1)
    have h2 : (X ^ (q - 1) - C (-1 : K) : K[X]) = X ^ (q - 1) + 1 := by
      simp [sub_eq_add_neg]
    have h3 : ((X ^ (q - 1)) ^ (q + 1) - (C (-1 : K)) ^ (q + 1) : K[X]) =
        X ^ (q ^ 2 - 1) - 1 := by
      rw [← pow_mul, ← map_pow, hneg1, map_one,
        show (q - 1) * (q + 1) = q ^ 2 - 1 by
          zify [show 1 ≤ q by omega, h1_le_q2]
          ring]
    have h4 : (X ^ (q ^ 2 - 1) - 1 : K[X]) ∣ X ^ (q ^ 2) - X := by
      refine ⟨X, ?_⟩
      rw [sub_mul, one_mul, ← pow_succ, show (q ^ 2 - 1) + 1 = q ^ 2 by omega]
    rw [h2, h3] at h1
    exact h1.trans h4
  have hdegX : (-X : K[X]).degree < (X ^ (q ^ 2) : K[X]).degree := by
    rw [degree_neg, degree_X_pow]
    exact degree_X_le.trans_lt (by exact_mod_cast h1_lt_q2)
  have hsplit_all : (X ^ (q ^ 2) - X : K[X]).Splits := by
    have hprod : ∏ a : K, (X - C a) = X ^ (q ^ 2) - X := by
      set P₁ : K[X] := ∏ a : K, (X - C a)
      set P₂ : K[X] := X ^ (q ^ 2) - X
      have hmon₁ : P₁.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
      have hnat₁ : P₁.natDegree = q ^ 2 := by
        rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
        simp [hK]
      have hltX : (X : K[X]).degree < q ^ 2 :=
        degree_X_le.trans_lt (by exact_mod_cast h1_lt_q2)
      have hmon₂ : P₂.Monic := monic_X_pow_sub hltX
      have hnat₂ : P₂.natDegree = q ^ 2 := by
        dsimp [P₂]
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt hdegX, natDegree_X_pow]
      have hlt : (P₁ - P₂).degree < ((Finset.univ : Finset K).card : WithBot ℕ) := by
        rw [Finset.card_univ, hK]
        exact degree_sub_lt_of_monic_of_natDegree_eq hmon₁ hnat₁ hmon₂ hnat₂
      refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.univ : Finset K) (v := id)
        Function.injective_id.injOn hlt fun a _ ↦ ?_
      have h1 : P₁.eval a = 0 := by
        simp only [P₁, eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ a) (sub_self _)
      have h2 : P₂.eval a = 0 := by
        have ha : a ^ (q ^ 2) = a := by
          rw [← hK]
          exact FiniteField.pow_card a
        simp [P₂, ha]
      exact h1.trans h2.symm
    rw [← hprod]
    exact Splits.prod fun a _ ↦ Splits.X_sub_C a
  have hsplit : (X ^ (q - 1) + 1 : K[X]).Splits :=
    Splits.of_dvd hsplit_all (by
      intro h0
      have hdeg0 := congrArg (fun p : K[X] ↦ p.natDegree) h0
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt hdegX, natDegree_X_pow,
        natDegree_zero] at hdeg0
      omega) hdvd
  have hdeg_lt : (1 : K[X]).degree < (X ^ (q - 1) : K[X]).degree := by
    rw [degree_X_pow]
    exact degree_one_le.trans_lt (by exact_mod_cast (by omega : 1 ≤ q - 1))
  have hnat_deg : (X ^ (q - 1) + 1 : K[X]).natDegree = q - 1 := by
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]
  have hne0 : (X ^ (q - 1) + 1 : K[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hnat_deg
    omega
  have hcard : Nat.card {α : K // α ^ (q - 1) + 1 = 0} = q - 1 := by
    let S := (X ^ (q - 1) + 1 : K[X]).roots.toFinset
    have hScard : S.card = q - 1 := by
      have hcard_r := splits_iff_card_roots.mp hsplit
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard_r, hnat_deg]
    have heq : {α : K // α ^ (q - 1) + 1 = 0} ≃ S :=
      { toFun := fun α ↦ ⟨α.1, Multiset.mem_toFinset.mpr
          ((mem_roots hne0).mpr (by simpa using α.2))⟩
        invFun := fun α ↦ ⟨α.1, by
          have hα := (mem_roots hne0).mp (Multiset.mem_toFinset.mp α.2)
          simpa using hα⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
  exact ⟨hsep, hsplit, hcard⟩

private lemma garciaStichtenoth_den_props {K : Type*} [Field K] {q : ℕ} (hq : 1 < q) :
    (1 : K[X]).degree < (X ^ (q - 1) : K[X]).degree ∧ (X ^ (q - 1) + 1 : K[X]) ≠ 0 := by
  have hdeg_lt : (1 : K[X]).degree < (X ^ (q - 1) : K[X]).degree := by
    rw [degree_X_pow]
    exact degree_one_le.trans_lt (by exact_mod_cast (by omega : 1 ≤ q - 1))
  have hden_ne : (X ^ (q - 1) + 1 : K[X]) ≠ 0 := by
    intro h0
    have hdeg0 := congrArg (fun p : K[X] ↦ p.natDegree) h0
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow, natDegree_zero] at hdeg0
    omega
  exact ⟨hdeg_lt, hden_ne⟩

private lemma garciaStichtenoth_ord_inf {K : Type*} [Field K] {q : ℕ} (hq : 1 < q) :
    (TauCeti.Place.infty K).ord (RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1)) = -1 := by
  have hord_num : (TauCeti.Place.infty K).ord (RatFunc.X ^ q) = -(q : ℤ) := by
    rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
    ring
  have hord_xp : (TauCeti.Place.infty K).ord (RatFunc.X ^ (q - 1)) = -((q - 1 : ℕ) : ℤ) := by
    rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
    ring
  have hord_den : (TauCeti.Place.infty K).ord (RatFunc.X ^ (q - 1) + 1) = -((q - 1 : ℕ) : ℤ) := by
    rw [(TauCeti.Place.infty K).ord_add_eq_min_of_ord_ne (pow_ne_zero _ RatFunc.X_ne_zero)
      one_ne_zero (by rw [hord_xp, TauCeti.Place.ord_one]; omega), hord_xp,
      TauCeti.Place.ord_one]
    omega
  have hden_ne' : (RatFunc.X ^ (q - 1) + 1 : RatFunc K) ≠ 0 := by
    intro h0
    rw [h0, TauCeti.Place.ord_zero] at hord_den
    omega
  rw [(TauCeti.Place.infty K).ord_div (pow_ne_zero q RatFunc.X_ne_zero) hden_ne',
    hord_num, hord_den]
  omega

private lemma garciaStichtenoth_ord_root {K : Type*} [Field K] {q : ℕ} (hq : 1 < q)
    (hsep : (X ^ (q - 1) + 1 : K[X]).Separable) {α : K} (hα : α ^ (q - 1) + 1 = 0) :
    (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C α)).ord
      (RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1)) = -1 := by
  set Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C α)
  have hnum_ne : (X ^ q : K[X]) ≠ 0 := pow_ne_zero q X_ne_zero
  obtain ⟨_, hden_ne⟩ := garciaStichtenoth_den_props (K := K) hq
  have hu_eq : (RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (X ^ q) / algebraMap K[X] (RatFunc K) (X ^ (q - 1) + 1) := by
    simp
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_add] at hα
    exact one_ne_zero hα
  have hndvd : ¬ (X - C α ∣ (X ^ q : K[X])) := by
    intro hdvd
    have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
      (by simp : eval α (X - C α) = 0)
    simp only [eval_pow, eval_X, pow_eq_zero_iff (by omega : q ≠ 0)] at hev
    exact hα0 hev
  have hord1 : Q.ord (algebraMap K[X] (RatFunc K) (X ^ q)) = 0 := by
    rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap (irreducible_X_sub_C α),
      multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  have hdvd2 : X - C α ∣ (X ^ (q - 1) + 1 : K[X]) := by
    rw [dvd_iff_isRoot, IsRoot]
    simpa using hα
  have hord2 : Q.ord (algebraMap K[X] (RatFunc K) (X ^ (q - 1) + 1)) = 1 := by
    rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree
      (irreducible_X_sub_C α) hsep.squarefree]
    split_ifs
    · rfl
    · contradiction
  rw [hu_eq, Q.ord_div
    (by simpa using (RatFunc.algebraMap_injective K).ne hnum_ne)
    (by simpa using (RatFunc.algebraMap_injective K).ne hden_ne), hord1, hord2]
  ring

private theorem garciaStichtenoth_finrank_and_genus {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    (hK : Fintype.card K = q ^ 2) {x y : F} (h : IsGarciaStichtenothCoordinates K q x y) :
    let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
    Module.finrank (RatFunc K) F = q ∧ TauCeti.genus K F = (q - 1) ^ 2 := by
  classical
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x hq
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  obtain ⟨hsep, hsplit, hcard_roots⟩ := garciaStichtenoth_roots_props hq_pow hq hK
  let V := additiveSubgroupRoots K (RatFunc K) p r
  have hVcard_nat : Nat.card V = q := by
    rw [natCard_additiveSubgroupRoots, hq_pow]
    exact TauCeti.FiniteField.natCard_pow_add_self_eq
      ((Nat.card_eq_fintype_card (α := K)).trans (hK.trans (by rw [hq_pow])))
      (zero_pow (pow_ne_zero r (expChar_pos K p).ne'))
  have hVfin : Finite V := Nat.finite_of_card_ne_zero (by rw [hVcard_nat]; omega)
  let : Fintype V := Fintype.ofFinite V
  have hVcard : Fintype.card V = q := by rw [← Nat.card_eq_fintype_card, hVcard_nat]
  have hVpoly : V.additivePolynomial = X ^ q + X :=
    additivePolynomial_eq_X_pow_add_X V hq hVcard fun c ⟨a, ha, hca⟩ ↦ by
      rw [hca, hq_pow, ← map_pow, ← map_add, ha, map_zero]
  set u : RatFunc K := RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1)
  have hy_eq : aeval y V.additivePolynomial = algebraMap (RatFunc K) F u := by
    rw [hVpoly, map_add, aeval_X_pow, aeval_X, map_div₀, map_add, map_pow, map_pow, map_one,
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  have hV_alg : ∀ c ∈ V, IsAlgebraic K c := fun c ⟨a, _, hca⟩ ↦ hca ▸ isAlgebraic_algebraMap a
  let Sfin : Finset (TauCeti.Place K (RatFunc K)) :=
    (Finset.univ : Finset {α : K // α ^ (q - 1) + 1 = 0}).image
      fun α ↦ TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C α.1)
  let S : Finset (TauCeti.Place K (RatFunc K)) := insert (TauCeti.Place.infty K) Sfin
  have hinf_not_mem : TauCeti.Place.infty K ∉ Sfin := by
    simp only [Sfin, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro α hEq
    exact absurd hEq (TauCeti.Place.adicOfIrreducible_ne_infty _)
  have hSfin_card : Sfin.card = q - 1 := by
    rw [Finset.card_image_of_injective _ (fun α₁ α₂ hEq ↦
      Subtype.ext (TauCeti.Place.adicOfIrreducible_X_sub_C_injective hEq)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_roots]
  have hS_card : S.card = q := by
    rw [Finset.card_insert_of_notMem hinf_not_mem, hSfin_card]
    omega
  have hnum_ne : (X ^ q : K[X]) ≠ 0 := pow_ne_zero q X_ne_zero
  obtain ⟨_, hden_ne⟩ := garciaStichtenoth_den_props (K := K) hq
  have hu_eq : u = algebraMap K[X] (RatFunc K) (X ^ q) /
      algebraMap K[X] (RatFunc K) (X ^ (q - 1) + 1) := by
    simp [u]
  have hord_inf : (TauCeti.Place.infty K).ord u = -1 := garciaStichtenoth_ord_inf hq
  have hpole : ∀ P ∈ S, ∃ w : RatFunc K,
      P.ord (u - aeval w V.additivePolynomial) =
        -((fun _ : TauCeti.Place K (RatFunc K) ↦ 1) P : ℤ) ∧
      0 < (1 : ℕ) ∧ (Fintype.card V).Coprime 1 := by
    intro P hP
    refine ⟨0, ?_, Nat.one_pos, Nat.coprime_one_right _⟩
    rw [hVpoly, map_add, map_pow, aeval_X, zero_pow (by omega), add_zero, sub_zero]
    rcases Finset.mem_insert.mp hP with rfl | hPfin
    · exact hord_inf
    · obtain ⟨⟨α, hα⟩, _, rfl⟩ := Finset.mem_image.mp hPfin
      exact garciaStichtenoth_ord_root hq hsep hα
  have hreg : ∀ P ∉ S, ∃ w : RatFunc K, u - aeval w V.additivePolynomial ∈ P.integers := by
    intro P hPS
    refine ⟨0, ?_⟩
    rw [hVpoly, map_add, map_pow, aeval_X, zero_pow (by omega), add_zero, sub_zero,
      P.mem_integers_iff_ord_nonneg]
    have hP_ne_inf : P ≠ TauCeti.Place.infty K := fun hEq ↦
      hPS (hEq ▸ Finset.mem_insert_self _ _)
    rcases TauCeti.Place.eq_infty_or_exists_eq_ofPrime P with hinf | ⟨qP, rfl⟩
    · exact absurd hinf hP_ne_inf
    · set Q := TauCeti.Place.ofPrime K (RatFunc K) qP
      obtain ⟨q_poly, ⟨_, hq_irr, hspan⟩, -⟩ := qP.existsUnique_monic_irreducible_span
      have hQ_eq : Q = TauCeti.Place.adicOfIrreducible hq_irr := by
        rw [TauCeti.Place.adicOfIrreducible_def hq_irr]
        exact congrArg (TauCeti.Place.ofPrime K (RatFunc K))
          (IsDedekindDomain.HeightOneSpectrum.ext
            (hspan.trans
              (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq_irr).symm))
      have hord1 : 0 ≤ Q.ord (algebraMap K[X] (RatFunc K) (X ^ q)) :=
        Q.mem_integers_iff_ord_nonneg.mp
          (TauCeti.Place.algebraMap_mem_integers_ofPrime K (RatFunc K) qP _)
      have hndvd : ¬ (q_poly ∣ (X ^ (q - 1) + 1 : K[X])) := by
        intro hdvd
        have hq_splits : q_poly.Splits := Splits.of_dvd hsplit hden_ne hdvd
        have hq_deg0 : q_poly.degree ≠ 0 := fun hdeg0 ↦ by
          have hnat0 : q_poly.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr hdeg0.le
          have hC : q_poly = C (q_poly.coeff 0) := eq_C_of_natDegree_eq_zero hnat0
          have hc0 : q_poly.coeff 0 ≠ 0 := fun h0 ↦ hq_irr.ne_zero (by rw [hC, h0, map_zero])
          exact hq_irr.not_isUnit (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        obtain ⟨α, hα⟩ := hq_splits.exists_eval_eq_zero hq_deg0
        have hα_root : α ^ (q - 1) + 1 = 0 := by
          simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hα
        have hQ_eq' : Q = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C α) := by
          refine hQ_eq.trans ?_
          obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr hα
          rcases hq_irr.isUnit_or_isUnit hu with hX | ⟨u', rfl⟩
          · exact absurd hX (irreducible_X_sub_C α).not_isUnit
          · exact (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq_irr
              (irreducible_X_sub_C α)).mpr (Associated.symm ⟨u', hu.symm⟩)
        apply hPS
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨α, hα_root⟩, Finset.mem_univ _, ?_⟩)
        exact hQ_eq'.symm
      have hord2 : Q.ord (algebraMap K[X] (RatFunc K) (X ^ (q - 1) + 1)) = 0 := by
        rw [hQ_eq, TauCeti.Place.ord_adicOfIrreducible_algebraMap hq_irr,
          multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
      rw [hu_eq, Q.ord_div (by simpa using (RatFunc.algebraMap_injective K).ne hnum_ne)
        (by simpa using (RatFunc.algebraMap_injective K).ne hden_ne), hord2, sub_zero]
      exact hord1
  have hfin := TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole V
    (TauCeti.IsFunctionField.ratFunc K) hV_alg hgen hy_eq (TauCeti.Place.infty K)
    ⟨0, by
      rw [hVpoly, map_add, map_pow, aeval_X, zero_pow (by omega), add_zero, sub_zero, hord_inf]
      omega,
      by
        rw [hVpoly, map_add, map_pow, aeval_X, zero_pow (by omega), add_zero, sub_zero, hord_inf,
          hVcard]
        simp⟩
  have hhurw := TauCeti.two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles
    V (TauCeti.IsFunctionField.ratFunc K)
    ((TauCeti.Place.infty K).isIntegrallyClosedIn_of_degree_eq_one (TauCeti.Place.degree_infty K))
    hV_alg hgen hy_eq S (fun _ ↦ 1) ⟨TauCeti.Place.infty K, Finset.mem_insert_self _ _⟩
    hpole hreg
  have hdeg_sum : (∑ P ∈ S, ((1 : ℕ) + 1 : ℤ) * P.degree) = 2 * (q : ℤ) := by
    have hPdeg1 : ∀ P ∈ S, P.degree = 1 := by
      intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hPfin
      · exact TauCeti.Place.degree_infty K
      · obtain ⟨⟨α, _⟩, _, rfl⟩ := Finset.mem_image.mp hPfin
        exact TauCeti.Place.degree_adicOfIrreducible_X_sub_C α
    have hterm : ∀ P ∈ S, ((1 : ℕ) + 1 : ℤ) * P.degree = 2 := fun P hP ↦ by
      rw [hPdeg1 P hP]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS_card, nsmul_eq_mul]
    ring
  rw [hVcard, TauCeti.genus_ratFunc, hdeg_sum, Nat.cast_zero] at hhurw
  have hgenZ : (TauCeti.genus K F : ℤ) = ((q - 1 : ℤ) ^ 2) := by linarith
  have hgenN : (TauCeti.genus K F : ℤ) = (((q - 1) ^ 2 : ℕ) : ℤ) := by
    rw [hgenZ, sq, sq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  exact ⟨hfin.trans hVcard, Int.ofNat.inj hgenN⟩

/-- The genus of the Garcia–Stichtenoth function field
`T_q : y ^ q + y = x ^ q / (x ^ (q - 1) + 1)` over `𝔽_{q²}` (`Fintype.card K = q ^ 2` with
`q = p ^ r > 1`) is `(q - 1) ^ 2`. -/
theorem garciaStichtenoth_genus_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    (hK : Fintype.card K = q ^ 2) {x y : F} (h : IsGarciaStichtenothCoordinates K q x y) :
    TauCeti.genus K F = (q - 1) ^ 2 :=
  (garciaStichtenoth_finrank_and_genus hq_pow hq hK h).2

/-- Irreducibility of the Garcia–Stichtenoth polynomial `Y ^ q + Y - X ^ q / (X ^ (q - 1) + 1)`
over `RatFunc K` when `Fintype.card K = q ^ 2` with `q = p ^ r > 1`. -/
theorem irreducible_garciaStichtenothPoly (K : Type u) [Field K] [Fintype K]
    {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    (hK : Fintype.card K = q ^ 2) :
    Irreducible (garciaStichtenothPoly K q) := by
  obtain ⟨F, _, _, _, x, y, h⟩ := exists_garciaStichtenothFunctionField K hq
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x hq
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  obtain ⟨hfin, _⟩ := garciaStichtenoth_finrank_and_genus hq_pow hq hK h
  have hmin : minpoly (RatFunc K) y = garciaStichtenothPoly K q := by
    refine minpoly_eq_X_pow_add_X_sub_C hq hgen hfin ?_
    simp only [map_div₀, map_add, map_pow, map_one,
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  rw [← hmin]
  exact minpoly.irreducible (IsIntegral.of_finite (RatFunc K) y)

/-- The Garcia–Stichtenoth function field `T_q` over `K`, defined as
`AdjoinRoot (Y ^ q + Y - X ^ q / (X ^ (q - 1) + 1))` over `RatFunc K`. -/
@[expose] def GarciaStichtenothFunctionField (K : Type*) [Field K] (q : ℕ) : Type _ :=
  AdjoinRoot (garciaStichtenothPoly K q)

/-- Canonical `CommRing` structure on `GarciaStichtenothFunctionField K q`. -/
noncomputable instance instCommRingGarciaStichtenothFunctionField
    (K : Type*) [Field K] (q : ℕ) :
    CommRing (GarciaStichtenothFunctionField K q) :=
  inferInstanceAs (CommRing (AdjoinRoot (garciaStichtenothPoly K q)))

/-- Field structure on `GarciaStichtenothFunctionField K q` when `garciaStichtenothPoly K q` is
irreducible. -/
noncomputable instance instFieldGarciaStichtenothFunctionField
    (K : Type*) [Field K] (q : ℕ) [Fact (Irreducible (garciaStichtenothPoly K q))] :
    Field (GarciaStichtenothFunctionField K q) :=
  inferInstanceAs (Field (AdjoinRoot (garciaStichtenothPoly K q)))

/-- Canonical `RatFunc K`-algebra structure on `GarciaStichtenothFunctionField K q`. -/
noncomputable instance instAlgebraRatFuncGarciaStichtenothFunctionField
    (K : Type*) [Field K] (q : ℕ) :
    Algebra (RatFunc K) (GarciaStichtenothFunctionField K q) :=
  inferInstanceAs (Algebra (RatFunc K) (AdjoinRoot (garciaStichtenothPoly K q)))

/-- Canonical `K`-algebra structure on `GarciaStichtenothFunctionField K q`. -/
noncomputable instance instAlgebraGarciaStichtenothFunctionField
    (K : Type*) [Field K] (q : ℕ) :
    Algebra K (GarciaStichtenothFunctionField K q) :=
  Algebra.compHom (GarciaStichtenothFunctionField K q) (algebraMap K (RatFunc K))

/-- Scalar tower `K → RatFunc K → GarciaStichtenothFunctionField K q`. -/
noncomputable instance instIsScalarTowerGarciaStichtenothFunctionField
    (K : Type*) [Field K] (q : ℕ) :
    IsScalarTower K (RatFunc K) (GarciaStichtenothFunctionField K q) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical coordinates on `GarciaStichtenothFunctionField K q` satisfy
`IsGarciaStichtenothCoordinates`. -/
theorem isGarciaStichtenothCoordinates_garciaStichtenothFunctionField
    (K : Type*) [Field K] [Fintype K] {p r q : ℕ} [ExpChar K p]
    (hq_pow : q = p ^ r) (hq : 1 < q) (hK : Fintype.card K = q ^ 2) :
    let := (⟨irreducible_garciaStichtenothPoly K hq_pow hq hK⟩ :
      Fact (Irreducible (garciaStichtenothPoly K q)))
    IsGarciaStichtenothCoordinates K q
      (AdjoinRoot.of (garciaStichtenothPoly K q) RatFunc.X : GarciaStichtenothFunctionField K q)
      (AdjoinRoot.root (garciaStichtenothPoly K q) : GarciaStichtenothFunctionField K q) := by
  let := (⟨irreducible_garciaStichtenothPoly K hq_pow hq hK⟩ :
    Fact (Irreducible (garciaStichtenothPoly K q)))
  refine ⟨?_, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff
      (AdjoinRoot.of (garciaStichtenothPoly K q)).injective).mpr RatFunc.transcendental_X
  · refine adjoin_pair_adjoinRoot_eq_top
      (AdjoinRoot.root (garciaStichtenothPoly K q) : GarciaStichtenothFunctionField K q) fun w ↦ ?_
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective w
    exact ⟨P, adjoinRoot_mk_eq_eval₂ (garciaStichtenothPoly K q) P⟩
  · have hroot : ((X ^ q + X -
        C (RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1)) : (RatFunc K)[X])).eval₂
        (AdjoinRoot.of (garciaStichtenothPoly K q))
        (AdjoinRoot.root (garciaStichtenothPoly K q)) = 0 :=
      AdjoinRoot.eval₂_root (garciaStichtenothPoly K q)
    rw [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C] at hroot
    simp only [map_div₀, map_add, map_pow, map_one] at hroot
    exact sub_eq_zero.mp hroot

/-- Over `𝔽_{q²}` (`Fintype.card K = q ^ 2` with `q = p ^ r > 1`), the Garcia–Stichtenoth
function field `T_q : y ^ q + y = x ^ q / (x ^ (q - 1) + 1)` has `q ^ 3 - q ^ 2 + 2 * q`
rational places. -/
theorem garciaStichtenoth_natCard_degree_one_places
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K]
    {p r q : ℕ} [ExpChar K p] (hq_pow : q = p ^ r) (hq : 1 < q)
    (hK : Fintype.card K = q ^ 2) {x y : F} (h : IsGarciaStichtenothCoordinates K q x y) :
    Nat.card {P : TauCeti.Place K F // P.degree = 1} = q ^ 3 - q ^ 2 + 2 * q := by
  classical
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField hq
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x hq
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  obtain ⟨hsep, _, hcard_roots⟩ := garciaStichtenoth_roots_props hq_pow hq hK
  obtain ⟨hfin, _⟩ := garciaStichtenoth_finrank_and_genus hq_pow hq hK h
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  set u : RatFunc K := RatFunc.X ^ q / (RatFunc.X ^ (q - 1) + 1)
  have hmin : minpoly (RatFunc K) y = X ^ q + X - C u :=
    minpoly_eq_X_pow_add_X_sub_C hq hgen hfin <| by
      simp only [u, map_div₀, map_add, map_pow, map_one,
        TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
      exact h.equation
  let V := additiveSubgroupRoots K (RatFunc K) p r
  have hVcard_nat : Nat.card V = q := by
    rw [natCard_additiveSubgroupRoots, hq_pow]
    exact TauCeti.FiniteField.natCard_pow_add_self_eq
      ((Nat.card_eq_fintype_card (α := K)).trans (hK.trans (by rw [hq_pow])))
      (zero_pow (pow_ne_zero r (expChar_pos K p).ne'))
  have hVfin : Finite V := Nat.finite_of_card_ne_zero (by rw [hVcard_nat]; omega)
  let : Fintype V := Fintype.ofFinite V
  have hVcard : Fintype.card V = q := by rw [← Nat.card_eq_fintype_card, hVcard_nat]
  have hVpoly : V.additivePolynomial = X ^ q + X :=
    additivePolynomial_eq_X_pow_add_X V hq hVcard fun c ⟨a, ha, hca⟩ ↦ by
      rw [hca, hq_pow, ← map_pow, ← map_add, ha, map_zero]
  have hy_eq : aeval y V.additivePolynomial = algebraMap (RatFunc K) F u := by
    rw [hVpoly, map_add, aeval_X_pow, aeval_X]
    simp only [u, map_div₀, map_add, map_pow, map_one,
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  have hV_alg : ∀ c ∈ V, IsAlgebraic K c := fun c ⟨a, _, hca⟩ ↦ hca ▸ isAlgebraic_algebraMap a
  have hord_inf : (TauCeti.Place.infty K).ord u = -1 := garciaStichtenoth_ord_inf hq
  obtain ⟨Pinf, hPinf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.infty K)
  dsimp only at hPinf
  have htot_inf : TauCeti.Place.IsTotallyRamified (RatFunc K) Pinf := by
    refine TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      K (RatFunc K) V hV_alg hgen hy_eq ?_ ?_
    · rw [hPinf, hord_inf]
      omega
    · rw [hPinf, hord_inf]
      simp
  have hfibre_fin (a : K) : Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} =
      if a ^ (q - 1) + 1 = 0 then 1 else q := by
    let Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)
    split_ifs with ha
    · obtain ⟨Pa, hPa⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
        (TauCeti.IsFunctionField.ratFunc K) hF Q
      dsimp only at hPa
      have hordQ : Q.ord u = -1 := garciaStichtenoth_ord_root hq hsep ha
      have htot_a : TauCeti.Place.IsTotallyRamified (RatFunc K) Pa := by
        refine TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
          K (RatFunc K) V hV_alg hgen hy_eq ?_ ?_
        · rw [hPa, hordQ]
          omega
        · rw [hPa, hordQ]
          simp
      exact natCard_fibre_of_isTotallyRamified hPa htot_a
    · have hX : RatFunc.X ∈ Q.integers :=
        TauCeti.Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)
      have hnum_int : (RatFunc.X : RatFunc K) ^ q ∈ Q.integers := pow_mem hX q
      have hden_int : (RatFunc.X : RatFunc K) ^ (q - 1) + 1 ∈ Q.integers :=
        add_mem (pow_mem hX (q - 1)) Q.integers.one_mem
      have hres_den : IsLocalRing.residue Q.integers
            ⟨RatFunc.X ^ (q - 1) + 1, hden_int⟩ =
          algebraMap K Q.ResidueField (a ^ (q - 1) + 1) := by
        have hdeq : (⟨RatFunc.X ^ (q - 1) + 1, hden_int⟩ : Q.integers) =
            ⟨RatFunc.X, hX⟩ ^ (q - 1) + 1 := Subtype.ext rfl
        rw [hdeq, map_add, map_pow, map_one, residue_X_adicOfIrreducible_X_sub_C a,
          ← map_pow, ← map_one (algebraMap K Q.ResidueField), ← map_add]
      have hden_res_ne : IsLocalRing.residue Q.integers
          ⟨RatFunc.X ^ (q - 1) + 1, hden_int⟩ ≠ 0 := by
        rw [hres_den]
        exact (map_ne_zero (algebraMap K Q.ResidueField)).mpr ha
      have hu_int : u ∈ Q.integers := by
        rw [Q.mem_integers_iff, map_div₀]
        have hval_den : Q.valuation ((RatFunc.X : RatFunc K) ^ (q - 1) + 1) = 1 := by
          by_contra hne1
          have hlt1 : Q.valuation ((RatFunc.X : RatFunc K) ^ (q - 1) + 1) < 1 :=
            lt_of_le_of_ne (Q.mem_integers_iff.mp hden_int) hne1
          have hzero := (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one
            (f := ⟨RatFunc.X ^ (q - 1) + 1, hden_int⟩)).mpr hlt1
          exact hden_res_ne hzero
        rw [hval_den, div_one]
        exact Q.mem_integers_iff.mp hnum_int
      have hres : IsLocalRing.residue Q.integers ⟨u, hu_int⟩ =
          algebraMap K Q.ResidueField (a ^ q / (a ^ (q - 1) + 1)) := by
        rw [residue_div_eq Q hnum_int hden_int hu_int hden_res_ne, hres_den]
        have hneq : (⟨RatFunc.X ^ q, hnum_int⟩ : Q.integers) = ⟨RatFunc.X, hX⟩ ^ q :=
          Subtype.ext rfl
        rw [hneq, map_pow, residue_X_adicOfIrreducible_X_sub_C a, ← map_pow, ← map_div₀]
      have hfix : (a ^ q / (a ^ (q - 1) + 1)) ^ q = a ^ q / (a ^ (q - 1) + 1) := by
        have hpowK : ∀ z : K, z ^ (q ^ 2) = z := fun z ↦ by
          rw [← hK]
          exact FiniteField.pow_card z
        have hq0K : (q : K) = 0 :=
          hq_pow ▸ TauCeti.natCast_pow_expChar_eq_zero (hq_pow ▸ hq)
        rcases ‹ExpChar K p› with _ | _
        · have hq0' : q = 0 := by exact_mod_cast hq0K
          omega
        · have haq_sq : (a ^ q) ^ q = a := by
            rw [← pow_mul, ← sq, hpowK a]
          have haden_q : a ^ q * (a ^ (q - 1)) ^ q = a := by
            calc
              a ^ q * (a ^ (q - 1)) ^ q = a ^ q * (a ^ q) ^ (q - 1) := by
                rw [← pow_mul, ← pow_mul, mul_comm q (q - 1)]
              _ = (a ^ q) ^ q := by
                rw [mul_comm, pow_sub_one_mul (by omega : q ≠ 0)]
              _ = a := haq_sq
          have ha_q_pow : (a ^ (q - 1) + 1) ^ q = (a ^ (q - 1)) ^ q + 1 := by
            rw [hq_pow, add_pow_expChar_pow, one_pow, ← hq_pow]
          have hden_q_ne : (a ^ (q - 1)) ^ q + 1 ≠ 0 := by
            rw [← ha_q_pow]
            exact pow_ne_zero q ha
          rw [div_pow, ha_q_pow, haq_sq, div_eq_div_iff hden_q_ne ha]
          calc
            a * (a ^ (q - 1) + 1) = a * a ^ (q - 1) + a := by ring
            _ = a ^ q + a := by
              rw [mul_comm a (a ^ (q - 1)), pow_sub_one_mul (by omega : q ≠ 0)]
            _ = a ^ q + a ^ q * (a ^ (q - 1)) ^ q := by rw [haden_q]
            _ = a ^ q * ((a ^ (q - 1)) ^ q + 1) := by ring
      have hK' : Nat.card K = (p ^ r) ^ 2 := by rw [Nat.card_eq_fintype_card, hK, hq_pow]
      have hfix' : (a ^ (p ^ r) / (a ^ (p ^ r - 1) + 1)) ^ (p ^ r) =
          a ^ (p ^ r) / (a ^ (p ^ r - 1) + 1) := by
        simpa [← hq_pow] using hfix
      have hroots : Nat.card {b : K // b ^ q + b = a ^ q / (a ^ (q - 1) + 1)} = q := by
        simpa [← hq_pow] using TauCeti.FiniteField.natCard_pow_add_self_eq hK' hfix'
      exact natCard_fibre_of_additive_kummer a hq hgen hmin hu_int hres hroots
  have : ∀ o : Option K, Finite {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
    fun o ↦ finite_fibre_degOne (TauCeti.Place.ratFuncDegreeOneEquiv K o).1
  rw [Nat.card_congr (degreeOnePlacesEquivSigma K F), Nat.card_sigma]
  have hsum : ∀ o : Option K, Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} =
      Option.elim o 1 (fun a ↦ if a ^ (q - 1) + 1 = 0 then 1 else q) := by
    rintro (_ | a)
    · rw [TauCeti.Place.ratFuncDegreeOneEquiv_none]
      exact natCard_fibre_of_isTotallyRamified hPinf htot_inf
    · rw [TauCeti.Place.ratFuncDegreeOneEquiv_some]
      exact hfibre_fin a
  simp_rw [hsum, Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_ite,
    Finset.sum_const, smul_eq_mul]
  have hR_card : (Finset.univ.filter fun a : K ↦ a ^ (q - 1) + 1 = 0).card = q - 1 := by
    have heq : {α : K // α ^ (q - 1) + 1 = 0} ≃
        (Finset.univ.filter fun a : K ↦ a ^ (q - 1) + 1 = 0) :=
      { toFun := fun α ↦ ⟨α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩⟩
        invFun := fun α ↦ ⟨α.1, (Finset.mem_filter.mp α.2).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq, hcard_roots]
  have hcomp_card : (Finset.univ.filter fun a : K ↦ ¬ a ^ (q - 1) + 1 = 0).card =
      q ^ 2 - (q - 1) := by
    have hpart := (Finset.univ : Finset K).card_filter_add_card_filter_not
      (fun a : K ↦ a ^ (q - 1) + 1 = 0)
    have hR' : (Finset.univ.filter fun a : K ↦ a ^ (q - 1) + 1 = 0).card = q - 1 := by
      convert hR_card
    rw [hR', Finset.card_univ, hK] at hpart
    omega
  rw [hR_card, hcomp_card]
  have hq_le_q2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  have hq1_le_q2 : q - 1 ≤ q ^ 2 := (Nat.sub_le q 1).trans hq_le_q2
  have hq2_le_q3 : q ^ 2 ≤ q ^ 3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right (q ^ 2) (Nat.zero_lt_of_lt hq)
  zify [Nat.one_le_of_lt hq, hq1_le_q2, hq2_le_q3]
  ring

/-- For `T_4 : y ^ 4 + y = x ^ 4 / (x ^ 3 + 1)` over `𝔽_{16}` (`q = 4`, genus `g = 9`), the unique
place `P_∞` lying over the place at infinity of `K(x)` is rational (`P_∞.degree = 1`) and
satisfies `ℓ(15 P_∞) = 7`. -/
theorem garciaStichtenoth_exists_place_dim_fifteen_eq_seven
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [ExpChar K 2]
    (hK : Fintype.card K = 4 ^ 2) {x y : F} (h : IsGarciaStichtenothCoordinates K 4 x y) :
    ∃ Pinf : TauCeti.Place K F, Pinf.degree = 1 ∧
      TauCeti.Divisor.dim ((15 : ℤ) • WeilDivisor.ofPoint Pinf) = 7 := by
  classical
  have hq : (1 : ℕ) < 4 := by decide
  have hF : TauCeti.IsFunctionField K F := h.isFunctionField hq
  let := TauCeti.ratFuncAlgebraOfTranscendental h.transcendental_x
  let := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  have := h.finiteDimensional_adjoin_x hq
  have := TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  obtain ⟨hfin, hg⟩ := garciaStichtenoth_finrank_and_genus (p := 2) (r := 2) (q := 4) rfl hq hK h
  have hg9 : TauCeti.genus K F = 9 := by rw [hg]; norm_num
  have hgen : (RatFunc K)⟮y⟯ = ⊤ :=
    TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top h.transcendental_x
      (by rw [Set.pair_comm]; exact h.adjoin_eq_top)
  let V := additiveSubgroupRoots K (RatFunc K) 2 2
  have hVcard_nat : Nat.card V = 4 := by
    rw [natCard_additiveSubgroupRoots]
    exact TauCeti.FiniteField.natCard_pow_add_self_eq
      ((Nat.card_eq_fintype_card (α := K)).trans hK) (by norm_num)
  have hVfin : Finite V := Nat.finite_of_card_ne_zero (by rw [hVcard_nat]; omega)
  let : Fintype V := Fintype.ofFinite V
  have hVcard : Fintype.card V = 4 := by rw [← Nat.card_eq_fintype_card, hVcard_nat]
  have hVpoly : V.additivePolynomial = X ^ 4 + X :=
    additivePolynomial_eq_X_pow_add_X V hq hVcard fun c ⟨a, ha, hca⟩ ↦ by
      rw [hca, ← map_pow, ← map_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ha, map_zero]
  set u : RatFunc K := RatFunc.X ^ 4 / (RatFunc.X ^ 3 + 1)
  have hy_eq : aeval y V.additivePolynomial = algebraMap (RatFunc K) F u := by
    rw [hVpoly, map_add, aeval_X_pow, aeval_X]
    simp only [u, map_div₀, map_add, map_pow, map_one,
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X]
    exact h.equation
  have hV_alg : ∀ c ∈ V, IsAlgebraic K c := fun c ⟨a, _, hca⟩ ↦ hca ▸ isAlgebraic_algebraMap a
  have hord_inf : (TauCeti.Place.infty K).ord u = -1 := garciaStichtenoth_ord_inf hq
  obtain ⟨Pinf, hPinf⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.infty K)
  dsimp only at hPinf
  have htot_inf : TauCeti.Place.IsTotallyRamified (RatFunc K) Pinf := by
    refine TauCeti.Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      K (RatFunc K) V hV_alg hgen hy_eq ?_ ?_
    · rw [hPinf, hord_inf]
      omega
    · rw [hPinf, hord_inf]
      simp
  have hPinf_deg : Pinf.degree = 1 := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) Pinf, hPinf,
      TauCeti.Place.degree_infty,
      TauCeti.Place.relativeDegree_eq_one_of_isTotallyRamified K (F := RatFunc K) htot_inf, mul_one]
  have hram : TauCeti.Place.ramificationIdx (RatFunc K) Pinf = 4 := by
    have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite (RatFunc K) F
    rw [TauCeti.Place.isTotallyRamified_iff] at htot_inf
    exact htot_inf.trans hfin
  have hx_alg : algebraMap (RatFunc K) F RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X h.transcendental_x
  have hx0 : x ≠ 0 := by
    rw [← hx_alg]
    exact (map_ne_zero (algebraMap (RatFunc K) F)).mpr RatFunc.X_ne_zero
  have hx3_1_ne : x ^ 3 + 1 ≠ 0 := by
    have hpoly : (X ^ 3 + 1 : K[X]) ≠ 0 := by
      intro h0
      have hd := congrArg (fun p : K[X] ↦ p.natDegree) h0
      have hlt : (1 : K[X]).degree < (X ^ 3 : K[X]).degree := by
        rw [degree_X_pow]
        exact degree_one_le.trans_lt (by decide)
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow, natDegree_zero] at hd
      omega
    intro h0
    exact h.transcendental_x ⟨X ^ 3 + 1, hpoly, by
      simp [aeval_add, aeval_X_pow, map_one, h0]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    have heq := h.equation
    rw [zero_pow (by decide), add_zero] at heq
    rcases div_eq_zero_iff.mp heq.symm with hnum | hden
    · exact pow_ne_zero 4 hx0 hnum
    · exact hx3_1_ne hden
  have hPinf_ord_x : Pinf.ord x = -4 := by
    rw [← hx_alg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Pinf, hram, hPinf,
      TauCeti.Place.ord_infty, RatFunc.intDegree_X]
    norm_num
  have hPinf_ord_u : Pinf.ord (x ^ 4 / (x ^ 3 + 1)) = -4 := by
    have hu_alg : algebraMap (RatFunc K) F u = x ^ 4 / (x ^ 3 + 1) := by
      simp only [u, map_div₀, map_add, map_pow, map_one, hx_alg]
    rw [← hu_alg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Pinf, hram, hPinf, hord_inf]
    norm_num
  have hPinf_ord_y : Pinf.ord y = -1 := by
    have hy_lt : Pinf.ord y < 0 := by
      by_contra hge
      push Not at hge
      have hy_int : y ∈ Pinf.integers := Pinf.mem_integers_iff_ord_nonneg.mpr hge
      have hy4_int : y ^ 4 + y ∈ Pinf.integers := add_mem (pow_mem hy_int 4) hy_int
      have hord_ge := Pinf.mem_integers_iff_ord_nonneg.mp hy4_int
      rw [h.equation, hPinf_ord_u] at hord_ge
      omega
    have hlt4 : Pinf.ord (y ^ 4) ≠ Pinf.ord y := by
      rw [Pinf.ord_pow]
      omega
    have hsum := Pinf.ord_add_eq_min_of_ord_ne (pow_ne_zero 4 hy0) hy0 hlt4
    rw [h.equation, hPinf_ord_u, Pinf.ord_pow] at hsum
    simp only [Nat.cast_ofNat] at hsum
    rw [min_eq_left (by omega : (4 : ℤ) * Pinf.ord y ≤ Pinf.ord y)] at hsum
    omega
  have hQ_ord_x : ∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord x := by
    intro Q hQ
    have hQres : Q.restrict K (RatFunc K) ≠ TauCeti.Place.infty K := by
      intro heq
      exact hQ (TauCeti.Place.eq_of_isTotallyRamified K (RatFunc K) htot_inf (heq.trans hPinf.symm))
    have hXint : RatFunc.X ∈ (Q.restrict K (RatFunc K)).integers := by
      by_contra hnot
      exact hQres (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
    rw [← hx_alg]
    exact Q.mem_integers_iff_ord_nonneg.mp
      ((TauCeti.Place.mem_integers_restrict_iff K (RatFunc K) Q RatFunc.X).mp hXint)
  have hQ_ord_yx3 : ∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord (y * (x ^ 3 + 1)) := by
    intro Q hQ
    have hQx := hQ_ord_x Q hQ
    have hxint : x ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hQx
    have hx3_int : x ^ 3 + 1 ∈ Q.integers := add_mem (pow_mem hxint 3) Q.integers.one_mem
    have hQx3_ge : 0 ≤ Q.ord (x ^ 3 + 1) := Q.mem_integers_iff_ord_nonneg.mp hx3_int
    rw [Q.ord_mul hy0 hx3_1_ne]
    rcases eq_or_lt_of_le hQx3_ge with h0 | hpos
    · have hu_ord : 0 ≤ Q.ord (x ^ 4 / (x ^ 3 + 1)) := by
        rw [Q.ord_div (pow_ne_zero 4 hx0) hx3_1_ne, Q.ord_pow, ← h0]
        omega
      have hy_ge : 0 ≤ Q.ord y := by
        by_contra hlt
        push Not at hlt
        have hlt4 : Q.ord (y ^ 4) ≠ Q.ord y := by rw [Q.ord_pow]; omega
        have hsum := Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 4 hy0) hy0 hlt4
        rw [h.equation, Q.ord_pow] at hsum
        simp only [Nat.cast_ofNat, Nat.reduceSub] at hsum
        rw [min_eq_left (by omega : (4 : ℤ) * Q.ord y ≤ Q.ord y)] at hsum
        omega
      omega
    · have hQx0 : Q.ord x = 0 := by
        by_contra hne0
        have hxpos : 0 < Q.ord x := by omega
        have hne_ord : Q.ord (x ^ 3) ≠ Q.ord (1 : F) := by rw [Q.ord_pow, Q.ord_one]; omega
        have hsum := Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 3 hx0) one_ne_zero hne_ord
        rw [Q.ord_pow, Q.ord_one] at hsum
        simp only [Nat.cast_ofNat] at hsum
        rw [min_eq_right (by omega : (0 : ℤ) ≤ (3 : ℤ) * Q.ord x)] at hsum
        omega
      have hu_ord : Q.ord (x ^ 4 / (x ^ 3 + 1)) = -Q.ord (x ^ 3 + 1) := by
        rw [Q.ord_div (pow_ne_zero 4 hx0) hx3_1_ne, Q.ord_pow, hQx0]
        ring
      have hy_lt : Q.ord y < 0 := by
        by_contra hge
        push Not at hge
        have hy_int : y ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hge
        have hy4_int : y ^ 4 + y ∈ Q.integers := add_mem (pow_mem hy_int 4) hy_int
        have hord_ge := Q.mem_integers_iff_ord_nonneg.mp hy4_int
        rw [h.equation, hu_ord] at hord_ge
        omega
      have hlt4 : Q.ord (y ^ 4) ≠ Q.ord y := by rw [Q.ord_pow]; omega
      have hsum := Q.ord_add_eq_min_of_ord_ne (pow_ne_zero 4 hy0) hy0 hlt4
      rw [h.equation, hu_ord, Q.ord_pow] at hsum
      simp only [Nat.cast_ofNat] at hsum
      rw [min_eq_left (by omega : (4 : ℤ) * Q.ord y ≤ Q.ord y)] at hsum
      omega
  -- `f₁ = x ^ 4 ∈ L(16 P_∞) \ L(15 P_∞)`
  let f₁ : F := x ^ 4
  have hf₁0 : f₁ ≠ 0 := pow_ne_zero 4 hx0
  have hf₁_ord_inf : Pinf.ord f₁ = -16 := by
    dsimp [f₁]; rw [Pinf.ord_pow, hPinf_ord_x]; norm_num
  have hf₁_ord_Q : ∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord f₁ := fun Q hQ ↦ by
    dsimp [f₁]; rw [Q.ord_pow]; have := hQ_ord_x Q hQ; omega
  have hf₁_in16 : f₁ ∈ TauCeti.riemannRochSpace ((16 : ℤ) • WeilDivisor.ofPoint Pinf) :=
    (TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hf₁0).mpr ⟨by omega, hf₁_ord_Q⟩
  have hf₁_notin15 :
      f₁ ∉ TauCeti.riemannRochSpace ((15 : ℤ) • WeilDivisor.ofPoint Pinf) := by
    intro hm
    have hge := ((TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hf₁0).mp hm).1
    omega
  -- `f₂ = x * (y * (x ^ 3 + 1)) ∈ L(17 P_∞) \ L(16 P_∞)`
  let f₂ : F := x * (y * (x ^ 3 + 1))
  have hyx3_0 : y * (x ^ 3 + 1) ≠ 0 := mul_ne_zero hy0 hx3_1_ne
  have hf₂0 : f₂ ≠ 0 := mul_ne_zero hx0 hyx3_0
  have hf₂_ord_inf : Pinf.ord f₂ = -17 := by
    dsimp [f₂]
    have hPinf_x3 : Pinf.ord (x ^ 3 + 1) = -12 := by
      have hx3_alg : algebraMap (RatFunc K) F (RatFunc.X ^ 3 + 1) = x ^ 3 + 1 := by
        simp only [map_add, map_pow, map_one, hx_alg]
      have hne_rat : (TauCeti.Place.infty K).ord (RatFunc.X ^ 3 : RatFunc K) ≠
          (TauCeti.Place.infty K).ord (1 : RatFunc K) := by
        rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_infty, RatFunc.intDegree_X,
          TauCeti.Place.ord_one]
        norm_num
      have hsum_rat := (TauCeti.Place.infty K).ord_add_eq_min_of_ord_ne
        (pow_ne_zero 3 RatFunc.X_ne_zero) one_ne_zero hne_rat
      rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_one] at hsum_rat
      rw [TauCeti.Place.ord_infty, TauCeti.Place.ord_infty, RatFunc.intDegree_X] at hsum_rat
      simp only [Nat.cast_ofNat] at hsum_rat
      rw [min_eq_left (by norm_num : (3 : ℤ) * -1 ≤ 0)] at hsum_rat
      rw [← hx3_alg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Pinf, hram, hPinf,
        TauCeti.Place.ord_infty, hsum_rat]
      omega
    rw [Pinf.ord_mul hx0 hyx3_0, Pinf.ord_mul hy0 hx3_1_ne, hPinf_ord_x, hPinf_ord_y, hPinf_x3]
    norm_num
  have hf₂_ord_Q : ∀ Q : TauCeti.Place K F, Q ≠ Pinf → 0 ≤ Q.ord f₂ := fun Q hQ ↦ by
    dsimp [f₂]; rw [Q.ord_mul hx0 hyx3_0]; have := hQ_ord_x Q hQ; have := hQ_ord_yx3 Q hQ; omega
  have hf₂_in17 : f₂ ∈ TauCeti.riemannRochSpace ((17 : ℤ) • WeilDivisor.ofPoint Pinf) :=
    (TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hf₂0).mpr ⟨by omega, hf₂_ord_Q⟩
  have hf₂_notin16 :
      f₂ ∉ TauCeti.riemannRochSpace ((16 : ℤ) • WeilDivisor.ofPoint Pinf) := by
    intro hm
    have hge := ((TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff hf₂0).mp hm).1
    omega
  have :=
    TauCeti.finiteDimensional_riemannRochSpace hF (D := (16 : ℤ) • WeilDivisor.ofPoint Pinf)
  have :=
    TauCeti.finiteDimensional_riemannRochSpace hF (D := (17 : ℤ) • WeilDivisor.ofPoint Pinf)
  have hlt15_16 : TauCeti.Divisor.dim ((15 : ℤ) • WeilDivisor.ofPoint Pinf) <
      TauCeti.Divisor.dim ((16 : ℤ) • WeilDivisor.ofPoint Pinf) := by
    rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (TauCeti.riemannRochSpace_mono (by
        intro Q
        simp only [Finsupp.smul_apply, smul_eq_mul]
        have hnn : (0 : ℤ) ≤ (WeilDivisor.ofPoint Pinf).coeff Q := by
          rcases eq_or_ne Q Pinf with rfl | hQ
          · simp
          · simp [WeilDivisor.coeff_ofPoint_of_ne hQ]
        change (0 : ℤ) ≤ (WeilDivisor.ofPoint Pinf) Q at hnn
        nlinarith))
      fun h ↦ hf₁_notin15 (h ▸ hf₁_in16))
  have hlt16_17 : TauCeti.Divisor.dim ((16 : ℤ) • WeilDivisor.ofPoint Pinf) <
      TauCeti.Divisor.dim ((17 : ℤ) • WeilDivisor.ofPoint Pinf) := by
    rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (TauCeti.riemannRochSpace_mono (by
        intro Q
        simp only [Finsupp.smul_apply, smul_eq_mul]
        have hnn : (0 : ℤ) ≤ (WeilDivisor.ofPoint Pinf).coeff Q := by
          rcases eq_or_ne Q Pinf with rfl | hQ
          · simp
          · simp [WeilDivisor.coeff_ofPoint_of_ne hQ]
        change (0 : ℤ) ≤ (WeilDivisor.ofPoint Pinf) Q at hnn
        nlinarith))
      fun h ↦ hf₂_notin16 (h ▸ hf₂_in17))
  have hdeg15 : TauCeti.Divisor.degree ((15 : ℤ) • WeilDivisor.ofPoint Pinf) = 15 := by
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hPinf_deg]; norm_num
  have hdeg17 : TauCeti.Divisor.degree ((17 : ℤ) • WeilDivisor.ofPoint Pinf) = 17 := by
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, hPinf_deg]; norm_num
  have hic := Pinf.isIntegrallyClosedIn_of_degree_eq_one hPinf_deg
  have hge7 := TauCeti.Divisor.degree_add_one_sub_genus_le_dim hF
    ((15 : ℤ) • WeilDivisor.ofPoint Pinf)
  have heq9 := TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hF hic
    (by rw [hdeg17, hg9]; omega :
      2 * (TauCeti.genus K F : ℤ) - 1 ≤
        TauCeti.Divisor.degree ((17 : ℤ) • WeilDivisor.ofPoint Pinf))
  rw [hdeg15, hg9] at hge7
  rw [hdeg17, hg9] at heq9
  exact ⟨Pinf, hPinf_deg, by omega⟩

end Papers.arxiv_2105_00178
