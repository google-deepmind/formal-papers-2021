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
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Additive Function-Field Extensions for Curve Families

Shared Artin–Schreier and additive Kummer function-field results over `RatFunc K` used to compute
genera and rational place counts for the Hermitian, Suzuki, and Garcia–Stichtenoth curve families
in Section 6 of `arXiv:2105.00178v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00178.additiveSubgroupRoots`,
  `Papers.arxiv_2105_00178.additivePolynomial_eq_X_pow_add_X`,
  `Papers.arxiv_2105_00178.minpoly_eq_X_pow_add_X_sub_C`: additive root subgroups and minimal
  polynomials of Artin–Schreier extensions.
- `Papers.arxiv_2105_00178.degreeOnePlacesEquivSigma`,
  `Papers.arxiv_2105_00178.natCard_fibre_of_isTotallyRamified`,
  `Papers.arxiv_2105_00178.natCard_fibre_of_isEmpty_roots`,
  `Papers.arxiv_2105_00178.natCard_fibre_of_additive_kummer`: degree-1 place decomposition and
  fibre cardinality formulas over `RatFunc K`.

## Source correspondence

- Supporting machinery for Section 6 (`power-decoding-ag.tex`,
  `arXiv:2105.00178v2`) curve families `H_q`, `S_q`, and `T_q`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00178

open Polynomial
open scoped IntermediateField

/-- Additive subgroup of `F` formed by the images of roots of `a ^ (p ^ r) + a = 0` in `K`. -/
@[expose] def additiveSubgroupRoots (K F : Type*) [Field K] [Field F] [Algebra K F]
    (p r : ℕ) [ExpChar K p] : AddSubgroup F where
  carrier := {c : F | ∃ a : K, a ^ (p ^ r) + a = 0 ∧ c = algebraMap K F a}
  zero_mem' := ⟨0, by rw [zero_pow (pow_ne_zero r (expChar_pos K p).ne'), zero_add], by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, ?_, (map_add (algebraMap K F) a b).symm⟩
    rw [add_pow_expChar_pow]
    linear_combination ha + hb
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, ?_, (map_neg (algebraMap K F) a).symm⟩
    rw [TauCeti.neg_pow_expChar_pow]
    linear_combination -ha

/-- Cardinality of `additiveSubgroupRoots K F p r` equals the number of roots of `a ^ (p ^ r) + a`
in `K`. -/
theorem natCard_additiveSubgroupRoots (K F : Type*) [Field K] [Field F] [Algebra K F]
    (p r : ℕ) [ExpChar K p] :
    Nat.card (additiveSubgroupRoots K F p r) =
      Nat.card {a : K // a ^ (p ^ r) + a = 0} := by
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (fun x : additiveSubgroupRoots K F p r ↦
      ⟨x.2.choose, x.2.choose_spec.1⟩)
    ⟨?_, ?_⟩
  · intro x y h
    ext
    rw [x.2.choose_spec.2, y.2.choose_spec.2]
    exact congrArg (algebraMap K F) (congrArg Subtype.val h)
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap K F a, a, ha, rfl⟩, Subtype.ext ?_⟩
    exact (algebraMap K F).injective
      (Exists.choose_spec (⟨a, ha, rfl⟩ :
        ∃ a' : K, a' ^ (p ^ r) + a' = 0 ∧ algebraMap K F a = algebraMap K F a')).2.symm

/-- Difference of two monic polynomials of the same `natDegree = q` has degree strictly less
than `q`. -/
theorem degree_sub_lt_of_monic_of_natDegree_eq {R : Type*} [Ring R]
    {P₁ P₂ : R[X]} {q : ℕ} (hmon₁ : P₁.Monic) (hnat₁ : P₁.natDegree = q)
    (hmon₂ : P₂.Monic) (hnat₂ : P₂.natDegree = q) :
    (P₁ - P₂).degree < (q : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub]
  rcases eq_or_lt_of_le hm with heq | hlt
  · rw [← heq]
    have h1 : P₁.coeff q = 1 := by rw [← hnat₁, coeff_natDegree, hmon₁.leadingCoeff]
    have h2 : P₂.coeff q = 1 := by rw [← hnat₂, coeff_natDegree, hmon₂.leadingCoeff]
    rw [h1, h2, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hnat₁ ▸ hlt), coeff_eq_zero_of_natDegree_lt (hnat₂ ▸ hlt),
      sub_zero]

/-- If `V` has cardinality `q > 1` and every element of `V` satisfies `c ^ q + c = 0`, then its
additive polynomial is `X ^ q + X`. -/
theorem additivePolynomial_eq_X_pow_add_X {F : Type*} [Field F]
    (V : AddSubgroup F) [Fintype V] {q : ℕ} (hq : 1 < q) (hcard : Fintype.card V = q)
    (hroots : ∀ c ∈ V, (c : F) ^ q + (c : F) = 0) :
    V.additivePolynomial = X ^ q + X := by
  have hltX : (X : F[X]).degree < q := degree_X_le.trans_lt (by exact_mod_cast hq)
  have hmon1 : (X ^ q + X : F[X]).Monic := monic_X_pow_add hltX
  have hnat1 : (X ^ q + X : F[X]).natDegree = q := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hnat2 : V.additivePolynomial.natDegree = q := by
    rw [V.natDegree_additivePolynomial, hcard]
  have hlt :
      (V.additivePolynomial - (X ^ q + X)).degree < ((Finset.univ : Finset V).card : WithBot ℕ) :=
    by
      rw [Finset.card_univ, hcard]
      exact degree_sub_lt_of_monic_of_natDegree_eq V.monic_additivePolynomial hnat2 hmon1 hnat1
  refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.univ : Finset V) (v := ((↑) : V → F))
    Subtype.val_injective.injOn hlt fun c _ ↦ ?_
  have h1 : (X ^ q + X : F[X]).eval (c : F) = 0 := by
    simpa using hroots c c.2
  have h2 : V.additivePolynomial.eval (c : F) = 0 := by
    simpa [aeval_def] using V.aeval_additivePolynomial_algebraMap (A := F) c.2
  exact h2.trans h1.symm

/-- Product of `X - C (f i)` over `q` distinct roots of `T ^ q + T - c` equals `X ^ q + X - C c`. -/
theorem prod_X_sub_C_eq_X_pow_add_X_sub_C {R : Type*} [Field R]
    {q : ℕ} (hq : 1 < q) {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = q)
    (f : ι → R) (hf : Function.Injective f) (c : R) (hroots : ∀ i, f i ^ q + f i = c) :
    ∏ i : ι, (X - C (f i)) = X ^ q + X - C c := by
  set P₁ : R[X] := ∏ i : ι, (X - C (f i))
  set P₂ : R[X] := X ^ q + X - C c
  have hmon₁ : P₁.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (f i)
  have hnat₁ : P₁.natDegree = q := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (f i)]
    simp [hcard]
  have hltC : (X - C c : R[X]).degree < q :=
    (degree_X_sub_C_le c).trans_lt (by exact_mod_cast hq)
  have hmon₂ : P₂.Monic := by
    rw [show P₂ = X ^ q + (X - C c) by ring]
    exact monic_X_pow_add hltC
  have hnat₂ : P₂.natDegree = q := by
    rw [show P₂ = X ^ q + (X - C c) by ring,
      natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hlt : (P₁ - P₂).degree < ((Finset.univ : Finset ι).card : WithBot ℕ) := by
    rw [Finset.card_univ, hcard]
    exact degree_sub_lt_of_monic_of_natDegree_eq hmon₁ hnat₁ hmon₂ hnat₂
  refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.univ : Finset ι) (v := f) hf.injOn hlt
    fun i _ ↦ ?_
  have h1 : P₁.eval (f i) = 0 := by
    simp only [P₁, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have h2 : P₂.eval (f i) = 0 := by
    simp only [P₂, eval_sub, eval_add, eval_pow, eval_X, eval_C]
    exact sub_eq_zero.mpr (hroots i)
  exact h1.trans h2.symm

/-- Minimal polynomial of a generator `y` over `RatFunc K` of degree `q > 1` satisfying
`y ^ q + y = u`. -/
theorem minpoly_eq_X_pow_add_X_sub_C {K F : Type*} [Field K] [Field F]
    [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    {q : ℕ} (hq : 1 < q) {y : F} (hgen : (RatFunc K)⟮y⟯ = ⊤)
    (hfin : Module.finrank (RatFunc K) F = q) {u : RatFunc K}
    (hy : y ^ q + y = algebraMap (RatFunc K) F u) :
    minpoly (RatFunc K) y = X ^ q + X - C u := by
  have hint : IsIntegral (RatFunc K) y := IsIntegral.of_finite (RatFunc K) y
  have hltC : (X - C u : (RatFunc K)[X]).degree < q :=
    (degree_X_sub_C_le u).trans_lt (by exact_mod_cast hq)
  have hmon : (X ^ q + X - C u : (RatFunc K)[X]).Monic := by
    rw [add_sub_assoc]
    exact monic_X_pow_add hltC
  have hdeg : (X ^ q + X - C u : (RatFunc K)[X]).natDegree ≤ (minpoly (RatFunc K) y).natDegree := by
    rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]),
      natDegree_X_pow, ← IntermediateField.adjoin.finrank hint, hgen,
      IntermediateField.finrank_top', hfin]
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd (RatFunc K) y ?_) hdeg).symm
  simp [hy]

/-- Residue of `RatFunc.X` at the `(X - a)`-adic place equals `a`. -/
theorem residue_X_adicOfIrreducible_X_sub_C {K : Type*} [Field K] (a : K) :
    let Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)
    IsLocalRing.residue Q.integers
        ⟨RatFunc.X, TauCeti.Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)⟩ =
      algebraMap K Q.ResidueField a := by
  intro Q
  rw [TauCeti.Place.algebraMap_residueField, ← sub_eq_zero, ← map_sub,
    Q.residue_eq_zero_iff_valuation_lt_one]
  have hcoe : ((⟨RatFunc.X, TauCeti.Place.X_mem_integers_adicOfIrreducible
      (irreducible_X_sub_C a)⟩ - algebraMap K Q.integers a : Q.integers) : RatFunc K) =
      RatFunc.X - RatFunc.C a := by
    rw [AddSubgroupClass.coe_sub, TauCeti.Place.coe_algebraMap_constants, RatFunc.algebraMap_eq_C]
  have hord : Q.ord (RatFunc.X - RatFunc.C a) = 1 :=
    TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self a
  have hne : (RatFunc.X - RatFunc.C a : RatFunc K) ≠ 0 := by
    intro h
    rw [h, Q.ord_zero] at hord
    omega
  rw [hcoe, Q.valuation_lt_one_iff_ord_pos hne, hord]
  omega

/-- Residue of a quotient `num / den` of regular elements when the denominator has nonzero
residue. -/
theorem residue_div_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    (Q : TauCeti.Place K F) {num den : F} (hnum : num ∈ Q.integers) (hden : den ∈ Q.integers)
    (hdiv : num / den ∈ Q.integers)
    (hden_ne : IsLocalRing.residue Q.integers ⟨den, hden⟩ ≠ 0) :
    IsLocalRing.residue Q.integers ⟨num / den, hdiv⟩ =
      IsLocalRing.residue Q.integers ⟨num, hnum⟩ /
        IsLocalRing.residue Q.integers ⟨den, hden⟩ := by
  have hden0 : den ≠ 0 := by
    rintro rfl
    exact hden_ne (map_zero _)
  rw [eq_div_iff hden_ne, ← map_mul]
  congr 1
  exact Subtype.ext (div_mul_cancel₀ num hden0)

private theorem sigma_subtype_mk_eq {α : Type*} {β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} {x₁ x₂ : β} {h₁ : P a₁ x₁} {h₂ : P a₂ x₂}
    (ha : a₁ = a₂) (hx : x₁ = x₂) :
    (⟨a₁, ⟨x₁, h₁⟩⟩ : Σ a, {x // P a x}) = ⟨a₂, ⟨x₂, h₂⟩⟩ := by
  subst ha
  subst hx
  rfl

/-- Partition of degree-one places of `F / K` by their restriction to `RatFunc K` over
`Option K`. -/
noncomputable def degreeOnePlacesEquivSigma (K F : Type*) [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] :
    {P : TauCeti.Place K F // P.degree = 1} ≃
      Σ o : Option K, {P : TauCeti.Place K F //
        P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
          TauCeti.Place.relativeDegree K (RatFunc K) P = 1} where
  toFun P :=
    have hmul : (P.1.restrict K (RatFunc K)).degree *
        TauCeti.Place.relativeDegree K (RatFunc K) P.1 = 1 := by
      rw [← TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) P.1, P.2]
    have hq : (P.1.restrict K (RatFunc K)).degree = 1 := (mul_eq_one.mp hmul).1
    have hf : TauCeti.Place.relativeDegree K (RatFunc K) P.1 = 1 := (mul_eq_one.mp hmul).2
    let o := (TauCeti.Place.ratFuncDegreeOneEquiv K).symm ⟨P.1.restrict K (RatFunc K), hq⟩
    have ho : (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 = P.1.restrict K (RatFunc K) := by
      simp [o]
    ⟨o, ⟨P.1, ho.symm, hf⟩⟩
  invFun
    | ⟨o, P⟩ =>
      ⟨P.1, by
        rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) P.1, P.2.1,
          (TauCeti.Place.ratFuncDegreeOneEquiv K o).2, P.2.2, mul_one]⟩
  left_inv P := Subtype.ext rfl
  right_inv
    | ⟨o, ⟨P, hPQ, hrel⟩⟩ => by
      have hmul : (P.restrict K (RatFunc K)).degree *
          TauCeti.Place.relativeDegree K (RatFunc K) P = 1 := by
        rw [hPQ, (TauCeti.Place.ratFuncDegreeOneEquiv K o).2, hrel, mul_one]
      have hq : (P.restrict K (RatFunc K)).degree = 1 := (mul_eq_one.mp hmul).1
      have ho : (TauCeti.Place.ratFuncDegreeOneEquiv K).symm
          ⟨P.restrict K (RatFunc K), hq⟩ = o := by
        rw [Equiv.symm_apply_eq]
        exact Subtype.ext hPQ
      exact sigma_subtype_mk_eq (β := TauCeti.Place K F) (P := fun o P ↦
        P.restrict K (RatFunc K) = (TauCeti.Place.ratFuncDegreeOneEquiv K o).1 ∧
          TauCeti.Place.relativeDegree K (RatFunc K) P = 1) ho rfl

/-- Finiteness of the fibre of degree-one places over a place of `RatFunc K`. -/
theorem finite_fibre_degOne {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (Q : TauCeti.Place K (RatFunc K)) :
    Finite {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
  Finite.of_injective
    (fun P : {P : TauCeti.Place K F //
        P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} ↦
      (⟨P.1, P.2.1⟩ : {P : TauCeti.Place K F // P.restrict K (RatFunc K) = Q}))
    fun _ _ h ↦ Subtype.ext (congrArg
      (Subtype.val : {P : TauCeti.Place K F // P.restrict K (RatFunc K) = Q} → TauCeti.Place K F) h)

/-- A totally ramified fibre contributes `1` degree-one place. -/
theorem natCard_fibre_of_isTotallyRamified {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    {Q : TauCeti.Place K (RatFunc K)} {P₀ : TauCeti.Place K F}
    (hP₀ : P₀.restrict K (RatFunc K) = Q)
    (htot : TauCeti.Place.IsTotallyRamified (RatFunc K) P₀) :
    Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} = 1 := by
  have hrel : TauCeti.Place.relativeDegree K (RatFunc K) P₀ = 1 :=
    TauCeti.Place.relativeDegree_eq_one_of_isTotallyRamified K (F := RatFunc K) htot
  have : Unique {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
    { default := ⟨P₀, hP₀, hrel⟩
      uniq := fun ⟨P, hPQ, _⟩ ↦ Subtype.ext
        (TauCeti.Place.eq_of_isTotallyRamified K (RatFunc K) htot (hPQ.trans hP₀.symm)) }
  exact Nat.card_unique

/-- Kummer fibre count when `T ^ q + T - c` splits into `q` distinct linear factors over `K`. -/
theorem natCard_fibre_of_additive_kummer {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (a : K) {q : ℕ} (hq : 1 < q) {y : F}
    (hgen : (RatFunc K)⟮y⟯ = ⊤) {u : RatFunc K}
    (hmin : minpoly (RatFunc K) y = X ^ q + X - C u)
    (hu : u ∈ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).integers)
    {c : K}
    (hres : IsLocalRing.residue
        (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).integers ⟨u, hu⟩ =
      algebraMap K (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField c)
    (hcard : Nat.card {b : K // b ^ q + b = c} = q) :
    Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} = q := by
  classical
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite (RatFunc K) F
  let Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)
  let φ : Q.integers[X] := X ^ q + X - C ⟨u, hu⟩
  have hφmin : φ.map (algebraMap Q.integers (RatFunc K)) = minpoly (RatFunc K) y := by
    rw [hmin]
    simp [φ, ValuationSubring.algebraMap_apply]
  let ι := {b : K // b ^ q + b = c}
  have hfin_ι : Finite ι := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard]
    omega
  let : Fintype ι := Fintype.ofFinite ι
  have hcard_ι : Fintype.card ι = q := by rw [← Nat.card_eq_fintype_card, hcard]
  let f : ι → Q.ResidueField := fun b ↦ algebraMap K Q.ResidueField b.1
  have hf_inj : Function.Injective f := fun b₁ b₂ h ↦
    Subtype.ext ((algebraMap K Q.ResidueField).injective h)
  let γ : ι → Q.ResidueField[X] := fun b ↦ X - C (f b)
  have hprod : ∏ b : ι, γ b = φ.map (IsLocalRing.residue Q.integers) := by
    have hprod' := prod_X_sub_C_eq_X_pow_add_X_sub_C hq hcard_ι f hf_inj
      (algebraMap K Q.ResidueField c) fun b ↦ by
        simp only [f, ← map_pow, ← map_add, b.2]
    refine hprod'.trans ?_
    simp only [φ, Q, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hres]
  obtain ⟨e, he⟩ := TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
    (k' := K) (TauCeti.IsFunctionField.ratFunc K) Q hgen hφmin
    (fun b ↦ monic_X_sub_C (f b)) (fun b ↦ irreducible_X_sub_C (f b))
    (fun b₁ b₂ h ↦ hf_inj (by simpa [γ] using h)) hprod
  have heq : {P : TauCeti.Place K F // P.restrict K (RatFunc K) = Q} ≃
      {P : TauCeti.Place K F //
        P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
    { toFun := fun P ↦ ⟨P.1, P.2, by
        obtain ⟨b, rfl⟩ := e.surjective P
        rw [he b]
        exact natDegree_X_sub_C _⟩
      invFun := fun P ↦ ⟨P.1, P.2.1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_congr (e.trans heq), Nat.card_eq_fintype_card, hcard_ι]

private theorem residue_eq_of_place_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    {P Q : TauCeti.Place K F} (h : P = Q) {u : F} (huP : u ∈ P.integers) (huQ : u ∈ Q.integers)
    {c : K} (hres : IsLocalRing.residue Q.integers ⟨u, huQ⟩ = algebraMap K Q.ResidueField c) :
    IsLocalRing.residue P.integers ⟨u, huP⟩ = algebraMap K P.ResidueField c := by
  subst h
  exact hres

/-- Fibre count is `0` when `T ^ q + T - c` has no roots in `K`. -/
theorem natCard_fibre_of_isEmpty_roots {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (a : K) {q : ℕ} (hq : 1 < q) {y : F} {u : RatFunc K}
    (hy : y ^ q + y = algebraMap (RatFunc K) F u)
    (hu : u ∈ (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).integers)
    {c : K}
    (hres : IsLocalRing.residue
        (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).integers ⟨u, hu⟩ =
      algebraMap K (TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField c)
    (hempty : IsEmpty {b : K // b ^ q + b = c}) :
    Nat.card {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        TauCeti.Place.relativeDegree K (RatFunc K) P = 1} = 0 := by
  have : Algebra.IsIntegral (RatFunc K) F := Algebra.IsIntegral.of_finite (RatFunc K) F
  let Q := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hQdeg : Q.degree = 1 := TauCeti.Place.degree_adicOfIrreducible_X_sub_C a
  have hsub : IsEmpty {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} := by
    refine ⟨fun ⟨P, hPQ, hrel⟩ ↦ ?_⟩
    have hPdeg : P.degree = 1 := by
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) P, hPQ, hQdeg,
        hrel, mul_one]
    have huP : u ∈ (P.restrict K (RatFunc K)).integers := hPQ.symm ▸ hu
    have hyint : y ∈ P.integers := by
      have hpoly : aeval y (X ^ q + X : K[X]) ∈ P.integers := by
        simpa [hy] using (TauCeti.Place.mem_integers_restrict_iff K (RatFunc K) P u).mp huP
      refine P.mem_integers_of_aeval_mem_integers ?_ hpoly
      have hltX : (X : K[X]).degree < (X ^ q : K[X]).degree := by
        rw [degree_X_pow]
        exact degree_X_le.trans_lt (by exact_mod_cast hq)
      rw [natDegree_add_eq_left_of_degree_lt hltX, natDegree_X_pow]
      omega
    obtain ⟨b, hb⟩ := P.degree_eq_one_iff_algebraMap_surjective.mp hPdeg
      (IsLocalRing.residue P.integers ⟨y, hyint⟩)
    have heq_int : (⟨y, hyint⟩ : P.integers) ^ q + ⟨y, hyint⟩ =
        algebraMap (P.restrict K (RatFunc K)).integers P.integers ⟨u, huP⟩ := by
      apply Subtype.ext
      rw [Subring.coe_add, SubmonoidClass.coe_pow, TauCeti.Place.coe_algebraMap_integers]
      exact hy
    have heq_res := congrArg (IsLocalRing.residue P.integers) heq_int
    rw [map_add, map_pow, ← hb, ← map_pow, ← map_add] at heq_res
    have hresP := residue_eq_of_place_eq hPQ huP hu hres
    have hrhs : IsLocalRing.residue P.integers
          (algebraMap (P.restrict K (RatFunc K)).integers P.integers ⟨u, huP⟩) =
        algebraMap K P.ResidueField c := by
      have hcomm : IsLocalRing.residue P.integers
            (algebraMap (P.restrict K (RatFunc K)).integers P.integers ⟨u, huP⟩) =
          algebraMap (P.restrict K (RatFunc K)).ResidueField P.ResidueField
            (IsLocalRing.residue (P.restrict K (RatFunc K)).integers ⟨u, huP⟩) :=
        (IsLocalRing.ResidueField.algebraMap_residue
          (R := (P.restrict K (RatFunc K)).integers) (S := P.integers) ⟨u, huP⟩).symm
      rw [hcomm, hresP, ← IsScalarTower.algebraMap_apply K
        (P.restrict K (RatFunc K)).ResidueField P.ResidueField]
    rw [hrhs] at heq_res
    exact IsEmpty.false (α := {b : K // b ^ q + b = c})
      ⟨b, (algebraMap K P.ResidueField).injective heq_res⟩
  let : Fintype {P : TauCeti.Place K F //
      P.restrict K (RatFunc K) = Q ∧ TauCeti.Place.relativeDegree K (RatFunc K) P = 1} :=
    Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-- `AdjoinRoot.mk f P` equals `P.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f)`. -/
theorem adjoinRoot_mk_eq_eval₂ {R : Type*} [CommRing R] (f : R[X]) (P : R[X]) :
    AdjoinRoot.mk f P = P.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ hP₁ hP₂ =>
    rw [map_add, eval₂_add, hP₁, hP₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]

/-- An extension of `RatFunc K` generated by `y` over `RatFunc K` is generated over `K` by `X`
and `y`. -/
theorem adjoin_pair_adjoinRoot_eq_top {K F : Type*} [Field K] [Field F]
    [Algebra (RatFunc K) F] [Algebra K F] [IsScalarTower K (RatFunc K) F]
    (y : F)
    (hsurj : ∀ w : F, ∃ P : (RatFunc K)[X], w = P.eval₂ (algebraMap (RatFunc K) F) y) :
    K⟮algebraMap (RatFunc K) F RatFunc.X, y⟯ = ⊤ := by
  set x : F := algebraMap (RatFunc K) F RatFunc.X
  have hx_mem : x ∈ K⟮x, y⟯ := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have hy_mem : y ∈ K⟮x, y⟯ := IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
  have hpoly : ∀ p : K[X],
      algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p) ∈ K⟮x, y⟯ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add]
      exact add_mem hp₁ hp₂
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) F]
      exact mul_mem (K⟮x, y⟯.algebraMap_mem a) (pow_mem hx_mem n)
  have hrat : ∀ z : RatFunc K, algebraMap (RatFunc K) F z ∈ K⟮x, y⟯ := by
    intro z
    rw [← RatFunc.num_div_denom z, map_div₀]
    exact div_mem (hpoly z.num) (hpoly z.denom)
  rw [eq_top_iff]
  suffices hmem : ∀ w : F, w ∈ K⟮x, y⟯ from fun w _ ↦ hmem w
  intro w
  obtain ⟨P, rfl⟩ := hsurj w
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ hP₁ hP₂ =>
    rw [eval₂_add]
    exact add_mem hP₁ hP₂
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    exact mul_mem (hrat c) (pow_mem hy_mem n)

end Papers.arxiv_2105_00178
