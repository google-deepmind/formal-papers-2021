module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Le Ngoc Long, Lorenzo
   Robbiano, "Restricted Gr\"obner fans and re-embeddings of affine algebras", arXiv:2110.05385,
   https://arxiv.org/abs/2110.05385. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05385.Separating
public import TauCeti.Data.Finsupp.MonomialOrder.Weight
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.MonoidLocalization.Order
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear Programming Feasibility Characterization of $Z$-Separating Tuples

This module formalizes Section 3 (``, lines 605–900) of
Kreuzer, Long, and Robbiano, *Restricted Gröbner fans and re-embeddings of affine algebras*
(`arXiv:2110.05385v3`).

## Main declarations

- `ofNatFinsupp`, `dlogVar`, `dlogTuple`: Definition 3.1 (``), logarithmic
  differences $\mathrm{DLog}_z(f)$ and $\mathrm{DLog}_Z(F)$ in $\sigma \to_0 \mathbb{Z}$.
- `extendInt`: the unique additive extension of `m.toSyn : (σ →₀ ℕ) ≃+ m.syn` to
  `(σ →₀ ℤ) →+ Algebra.GrothendieckAddGroup m.syn`, with `extendInt_ofNat`, `extendInt_mono`,
  and `extendInt_strictMono`.
- `isTupleSeparating_iff_exists_extendInt_pos`, `isTupleSeparating_iff_exists_pos_weight`,
  `char_isTupleSeparating_tfae`: Proposition 3.3 (``), characterizing
  $Z$-separating tuples via positive extensions of monomial orders to $\mathbb{Z}^n$ and positive
  integer weight vectors.
- `IsStandardLPFFeasible`, `dlogLPFMatrix`, `dlogLPFRHS`, `commonDenomWeight`,
  `isTupleSeparating_iff_isStandardLPFFeasible`, `corollary3_5`: Definition 3.4 and
  Corollary 3.5 (``), reducing $Z$-separation to standard-form rational LPF
  together with common-denominator positive weight reconstruction.
- `example3_2_dlogTuple`, `example3_6_isTupleSeparating`, `example3_6_not_isTupleSeparating`:
  Examples 3.2 and 3.6 (``, ``).

## Source correspondence

- `main.tex` (``,
  lines 605–900):
  - Definition 3.1 (``): `dlogVar`, `dlogTuple`.
  - Example 3.2 (``): `example3_2_dlogTuple`.
  - Proposition 3.3 (``): `isTupleSeparating_iff_exists_extendInt_pos`,
    `isTupleSeparating_iff_exists_pos_weight`, `char_isTupleSeparating_tfae`.
  - Definition 3.4 & Corollary 3.5 (``): `IsStandardLPFFeasible`,
    `dlogLPFMatrix`, `dlogLPFRHS`, `commonDenomWeight`,
    `isTupleSeparating_iff_isStandardLPFFeasible`, `corollary3_5`.
  - Example 3.6 (``): `example3_6_isTupleSeparating`,
    `example3_6_not_isTupleSeparating`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### 1. Logarithmic differences $\mathrm{DLog}_z(f)$ and $\mathrm{DLog}_Z(F)$ -/

section DLog

/-- Canonical embedding of natural exponent vectors `σ →₀ ℕ` into integer exponent vectors
`σ →₀ ℤ`. -/
noncomputable def ofNatFinsupp {σ : Type u} (a : σ →₀ ℕ) : σ →₀ ℤ :=
  a.mapRange Int.ofNat (by simp)

@[simp] theorem ofNatFinsupp_apply {σ : Type u} (a : σ →₀ ℕ) (i : σ) :
    ofNatFinsupp a i = (a i : ℤ) := rfl
@[simp] theorem ofNatFinsupp_zero {σ : Type u} : ofNatFinsupp (0 : σ →₀ ℕ) = 0 := by ext i; simp
@[simp] theorem ofNatFinsupp_add {σ : Type u} (a b : σ →₀ ℕ) :
    ofNatFinsupp (a + b) = ofNatFinsupp a + ofNatFinsupp b := by ext i; simp

/-- The embedding `ofNatFinsupp` from `σ →₀ ℕ` into `σ →₀ ℤ` is injective. -/
theorem ofNatFinsupp_injective {σ : Type u} : Function.Injective (ofNatFinsupp (σ := σ)) := by
  intro a b h; ext i; exact Int.ofNat.inj (congrFun (congrArg DFunLike.coe h) i)

/-- Positive part of an integer exponent vector `v : σ →₀ ℤ` as a natural exponent vector. -/
noncomputable def intFinsuppPosNat {σ : Type u} (v : σ →₀ ℤ) : σ →₀ ℕ :=
  v.mapRange Int.toNat (by simp)

/-- Negative part of an integer exponent vector `v : σ →₀ ℤ` as a natural exponent vector. -/
noncomputable def intFinsuppNegNat {σ : Type u} (v : σ →₀ ℤ) : σ →₀ ℕ :=
  (-v).mapRange Int.toNat (by simp)

@[simp] theorem intFinsuppPosNat_apply {σ : Type u} (v : σ →₀ ℤ) (i : σ) :
    intFinsuppPosNat v i = (v i).toNat := rfl
@[simp] theorem intFinsuppNegNat_apply {σ : Type u} (v : σ →₀ ℤ) (i : σ) :
    intFinsuppNegNat v i = (-v i).toNat := rfl

/-- Every integer exponent vector `v : σ →₀ ℤ` decomposes as the difference of the embedded
positive and negative parts `intFinsuppPosNat v` and `intFinsuppNegNat v`. -/
theorem ofNatFinsupp_posNat_sub_negNat {σ : Type u} (v : σ →₀ ℤ) :
    ofNatFinsupp (intFinsuppPosNat v) - ofNatFinsupp (intFinsuppNegNat v) = v := by
  ext i; simp only [Finsupp.sub_apply, ofNatFinsupp_apply, intFinsuppPosNat_apply,
    intFinsuppNegNat_apply]; omega

/-- The set $\mathrm{DLog}_z(f)$ of logarithmic differences $\log(z) - \log(t)$ for
$t \in \mathrm{Supp}(f) \setminus \{z\}$. -/
noncomputable def dlogVar {σ : Type u} {R : Type v} [CommSemiring R]
    (z : σ) (f : MvPolynomial σ R) : Set (σ →₀ ℤ) := by
  classical
  exact {v | ∃ t ∈ f.support.erase (Finsupp.single z 1),
    v = ofNatFinsupp (Finsupp.single z 1) - ofNatFinsupp t}

/-- Membership characterization for `dlogVar`. -/
@[simp]
theorem mem_dlogVar_iff {σ : Type u} {R : Type v} [CommSemiring R]
    {z : σ} {f : MvPolynomial σ R} {v : σ →₀ ℤ} :
    v ∈ dlogVar z f ↔
      ∃ t ∈ f.support, t ≠ Finsupp.single z 1 ∧
        v = ofNatFinsupp (Finsupp.single z 1) - ofNatFinsupp t := by
  classical
  simp only [dlogVar, Set.mem_ofPred_eq, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨t, ⟨hne, ht⟩, hv⟩ ↦ ⟨t, ht, hne, hv⟩, fun ⟨t, ht, hne, hv⟩ ↦ ⟨t, ⟨hne, ht⟩, hv⟩⟩

/-- `dlogVar z f` is always a finite set. -/
theorem finite_dlogVar {σ : Type u} {R : Type v} [CommSemiring R]
    (z : σ) (f : MvPolynomial σ R) : (dlogVar z f).Finite := by
  refine (f.support.finite_toSet.image
    (fun t ↦ ofNatFinsupp (Finsupp.single z 1) - ofNatFinsupp t)).subset ?_
  rintro v hv; obtain ⟨t, ht, -, rfl⟩ := mem_dlogVar_iff.1 hv; exact ⟨t, ht, rfl⟩

/-- The set $\mathrm{DLog}_Z(F) = \bigcup_{z \in Z} \mathrm{DLog}_z(f_z)$ of logarithmic
differences of a tuple $F$ with respect to $Z$. -/
noncomputable def dlogTuple {σ : Type u} {R : Type v} [CommSemiring R]
    (Z : Finset σ) (f : Z → MvPolynomial σ R) : Set (σ →₀ ℤ) :=
  ⋃ z : Z, dlogVar z.1 (f z)

/-- Membership characterization for `dlogTuple`. -/
@[simp]
theorem mem_dlogTuple_iff {σ : Type u} {R : Type v} [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R} {v : σ →₀ ℤ} :
    v ∈ dlogTuple Z f ↔
      ∃ z : Z, ∃ t ∈ (f z).support, t ≠ Finsupp.single z.1 1 ∧
        v = ofNatFinsupp (Finsupp.single z.1 1) - ofNatFinsupp t := by
  simp [dlogTuple]

/-- `dlogTuple Z f` is always a finite set. -/
theorem finite_dlogTuple {σ : Type u} {R : Type v} [CommSemiring R]
    (Z : Finset σ) (f : Z → MvPolynomial σ R) : (dlogTuple Z f).Finite :=
  Set.finite_iUnion fun z ↦ finite_dlogVar z.1 (f z)

end DLog

/-! ### 2. Extension of a monomial order to $\sigma \to_0 \mathbb{Z}$ and Proposition 3.3 -/

section Prop3_3

private noncomputable def wellOrderOrder (α : Type u) : MonomialOrder.{u, u} α :=
  let r : α → α → Prop := fun a b ↦ WellOrderingRel b a
  have hsto : IsStrictTotalOrder α r :=
    { irrefl := fun a h ↦ irrefl_of WellOrderingRel a h
      trans := fun _ _ _ hab hbc ↦ trans_of WellOrderingRel hbc hab
      trichotomous := fun a b h1 h2 ↦
        (trichotomous_of WellOrderingRel b a).elim (fun h ↦ absurd h h1)
          fun h ↦ h.elim Eq.symm fun h ↦ absurd h h2 }
  let instLO : LinearOrder α := @linearOrderOfSTO α r hsto (Classical.decRel r)
  have instWF : @WellFoundedGT α instLO.toLT :=
    ⟨fun a ↦ (@IsWellOrder.wf α WellOrderingRel WellOrderingRel.isWellOrder).apply a⟩
  @MonomialOrder.lex α instLO instWF

private theorem grothendieck_posNat_sub_negNat_eq {σ : Type u} (m : MonomialOrder.{u, w} σ)
    {a b : σ →₀ ℕ} {v : σ →₀ ℤ} (hv : v = ofNatFinsupp a - ofNatFinsupp b) :
    Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppPosNat v)) -
        Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppNegNat v)) =
      Algebra.GrothendieckAddGroup.of (m.toSyn a) -
        Algebra.GrothendieckAddGroup.of (m.toSyn b) := by
  have hnat : intFinsuppPosNat v + b = intFinsuppNegNat v + a := by
    ext i; have hi := congrFun (congrArg DFunLike.coe hv) i
    simp only [Finsupp.add_apply, intFinsuppPosNat_apply, intFinsuppNegNat_apply,
      Finsupp.sub_apply, ofNatFinsupp_apply] at hi ⊢; omega
  have hsyn : Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppPosNat v)) +
        Algebra.GrothendieckAddGroup.of (m.toSyn b) =
      Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppNegNat v)) +
        Algebra.GrothendieckAddGroup.of (m.toSyn a) := by
    rw [← map_add, ← map_add, ← map_add, ← map_add, hnat]
  rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, hsyn, add_comm]

/-- The unique additive extension of `m.toSyn : (σ →₀ ℕ) ≃+ m.syn` to
`(σ →₀ ℤ) →+ Algebra.GrothendieckAddGroup m.syn`, sending `v` to
`of (m.toSyn v⁺) - of (m.toSyn v⁻)`. -/
noncomputable def extendInt {σ : Type u} (m : MonomialOrder.{u, w} σ) :
    (σ →₀ ℤ) →+ Algebra.GrothendieckAddGroup m.syn where
  toFun v :=
    Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppPosNat v)) -
      Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppNegNat v))
  map_zero' := by
    have h0 : (0 : σ →₀ ℤ) = ofNatFinsupp 0 - ofNatFinsupp 0 := by simp
    rw [grothendieck_posNat_sub_negNat_eq m h0, sub_self]
  map_add' u v := by
    have huv : u + v =
        ofNatFinsupp (intFinsuppPosNat u + intFinsuppPosNat v) -
          ofNatFinsupp (intFinsuppNegNat u + intFinsuppNegNat v) := by
      rw [ofNatFinsupp_add, ofNatFinsupp_add, add_sub_add_comm,
        ofNatFinsupp_posNat_sub_negNat, ofNatFinsupp_posNat_sub_negNat]
    rw [grothendieck_posNat_sub_negNat_eq m huv, map_add, map_add, map_add, map_add]
    abel

/-- `extendInt m` agrees with `Algebra.GrothendieckAddGroup.of ∘ m.toSyn` on natural exponent
vectors embedded via `ofNatFinsupp`. -/
@[simp]
theorem extendInt_ofNat {σ : Type u} (m : MonomialOrder.{u, w} σ) (a : σ →₀ ℕ) :
    extendInt m (ofNatFinsupp a) = Algebra.GrothendieckAddGroup.of (m.toSyn a) := by
  have ha : ofNatFinsupp a = ofNatFinsupp a - ofNatFinsupp 0 := by simp
  change Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppPosNat (ofNatFinsupp a))) -
    Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppNegNat (ofNatFinsupp a))) =
    Algebra.GrothendieckAddGroup.of (m.toSyn a)
  rw [grothendieck_posNat_sub_negNat_eq m ha, map_zero, map_zero, sub_zero]

/-- `extendInt m` evaluates differences `ofNatFinsupp a - ofNatFinsupp b` as
`of (m.toSyn a) - of (m.toSyn b)`. -/
theorem extendInt_sub_ofNat {σ : Type u} (m : MonomialOrder.{u, w} σ)
    (a b : σ →₀ ℕ) :
    extendInt m (ofNatFinsupp a - ofNatFinsupp b) =
      Algebra.GrothendieckAddGroup.of (m.toSyn a) -
        Algebra.GrothendieckAddGroup.of (m.toSyn b) := by
  rw [map_sub, extendInt_ofNat, extendInt_ofNat]

/-- Positivity of `extendInt m (ofNatFinsupp a - ofNatFinsupp b)` is equivalent to `b ≺[m] a`. -/
theorem zero_lt_extendInt_sub_iff {σ : Type u} (m : MonomialOrder.{u, w} σ)
    {a b : σ →₀ ℕ} :
    0 < extendInt m (ofNatFinsupp a - ofNatFinsupp b) ↔ b ≺[m] a := by
  rw [extendInt_sub_ofNat, sub_pos]
  exact (AddLocalization.mkOrderEmbedding (0 : (⊤ : AddSubmonoid m.syn))).lt_iff_lt

/-- Uniqueness of the additive extension `extendInt m` of `m.toSyn` to `σ →₀ ℤ`. -/
theorem extendInt_unique {σ : Type u} (m : MonomialOrder.{u, w} σ)
    (φ : (σ →₀ ℤ) →+ Algebra.GrothendieckAddGroup m.syn)
    (hφ : ∀ a : σ →₀ ℕ, φ (ofNatFinsupp a) = Algebra.GrothendieckAddGroup.of (m.toSyn a)) :
    φ = extendInt m := by
  refine AddMonoidHom.ext fun v ↦ ?_
  conv_lhs => rw [← ofNatFinsupp_posNat_sub_negNat v]
  rw [map_sub, hφ, hφ]; rfl

/-- `extendInt m` is injective. -/
theorem extendInt_injective {σ : Type u} (m : MonomialOrder.{u, w} σ) :
    Function.Injective (extendInt m) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have heq : Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppPosNat v)) =
      Algebra.GrothendieckAddGroup.of (m.toSyn (intFinsuppNegNat v)) :=
    sub_eq_zero.1 hv
  have hnat : intFinsuppPosNat v = intFinsuppNegNat v :=
    m.toSyn.injective (Algebra.GrothendieckAddGroup.of_injective heq)
  rw [← ofNatFinsupp_posNat_sub_negNat v, hnat, sub_self]

/-- `extendInt m` is monotone with respect to the coordinatewise order on `σ →₀ ℤ`. -/
theorem extendInt_mono {σ : Type u} (m : MonomialOrder.{u, w} σ) :
    Monotone (extendInt m) := by
  intro u v huv
  have hdiff : v - u = ofNatFinsupp (intFinsuppPosNat (v - u)) := by
    ext i; have hi : u i ≤ v i := huv i
    simp only [Finsupp.sub_apply, ofNatFinsupp_apply, intFinsuppPosNat_apply]; omega
  have hnonneg : 0 ≤ extendInt m (v - u) := by
    rw [hdiff, extendInt_ofNat, ← map_zero Algebra.GrothendieckAddGroup.of]
    exact (AddLocalization.mkOrderEmbedding (0 : (⊤ : AddSubmonoid m.syn))).monotone
      (m.zero_le _)
  rw [map_sub] at hnonneg
  exact sub_nonneg.1 hnonneg

/-- `extendInt m` is strictly monotone with respect to the coordinatewise order on `σ →₀ ℤ`. -/
theorem extendInt_strictMono {σ : Type u} (m : MonomialOrder.{u, w} σ) :
    StrictMono (extendInt m) :=
  (extendInt_mono m).strictMono_of_injective (extendInt_injective m)

private theorem sum_weight_mul_eq_sub_weight {σ : Type u} (u : σ → ℕ) (a b : σ →₀ ℕ)
    {v : σ →₀ ℤ} (hv : v = ofNatFinsupp a - ofNatFinsupp b) :
    ∑ i ∈ v.support, (u i : ℤ) * v i =
      (Finsupp.weight u a : ℤ) - (Finsupp.weight u b : ℤ) := by
  classical
  have hsupp : v.support ⊆ a.support ∪ b.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, hv, Finsupp.sub_apply, ofNatFinsupp_apply,
      ofNatFinsupp_apply] at hi
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra h0; push Not at h0; simp [h0.1, h0.2] at hi
  rw [Finset.sum_subset hsupp (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.1 hi])]
  have hwa : (Finsupp.weight u a : ℤ) = ∑ i ∈ a.support ∪ b.support, (u i : ℤ) * (a i : ℤ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset a Finset.subset_union_left
      (fun i c ↦ c • u i) (by simp), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [smul_eq_mul, mul_comm]
  have hwb : (Finsupp.weight u b : ℤ) = ∑ i ∈ a.support ∪ b.support, (u i : ℤ) * (b i : ℤ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset b Finset.subset_union_right
      (fun i c ↦ c • u i) (by simp), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [smul_eq_mul, mul_comm]
  rw [hwa, hwb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv, Finsupp.sub_apply, ofNatFinsupp_apply, ofNatFinsupp_apply]; ring

/-- A tuple `f` with `Finsupp.single z.1 1 ∈ (f z).support` for all `z : Z` is `Z`-separating if
and only if some monomial order `m` satisfies `0 < extendInt m v` for all `v ∈ dlogTuple Z f`. -/
theorem isTupleSeparating_iff_exists_extendInt_pos {σ : Type u} {R : Type v} [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R}
    (hf : ∀ z : Z, Finsupp.single z.1 1 ∈ (f z).support) :
    IsTupleSeparating Z f ↔
      ∃ m : MonomialOrder.{u, u} σ, ∀ v ∈ dlogTuple Z f, 0 < extendInt m v := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun v hv ↦ ?_⟩
    obtain ⟨z, t, ht, hne, rfl⟩ := mem_dlogTuple_iff.1 hv
    have hlt : t ≺[m] Finsupp.single z.1 1 :=
      lt_of_le_of_ne ((hm z).2 ▸ m.le_degree ht) (m.toSyn.injective.ne hne)
    exact (zero_lt_extendInt_sub_iff m).2 hlt
  · rintro ⟨m, hm⟩
    refine ⟨m, fun z ↦ ⟨fun h0 ↦ by simpa [h0] using hf z, m.toSyn.injective ?_⟩⟩
    refine le_antisymm (m.degree_le_iff.2 fun t ht ↦ ?_) (m.le_degree (hf z))
    by_cases htz : t = Finsupp.single z.1 1
    · rw [htz]
    · have hv : ofNatFinsupp (Finsupp.single z.1 1) - ofNatFinsupp t ∈ dlogTuple Z f :=
        mem_dlogTuple_iff.2 ⟨z, t, ht, htz, rfl⟩
      exact ((zero_lt_extendInt_sub_iff m).1 (hm _ hv)).le

/-- A tuple `f` with `Finsupp.single z.1 1 ∈ (f z).support` for all `z : Z` is `Z`-separating if
and only if there exists a strictly positive integer weight vector `u : σ → ℕ` such that
`0 < ∑ i ∈ v.support, (u i : ℤ) * v i` for all `v ∈ dlogTuple Z f`. -/
theorem isTupleSeparating_iff_exists_pos_weight {σ : Type u} {R : Type v} [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R}
    (hf : ∀ z : Z, Finsupp.single z.1 1 ∈ (f z).support) :
    IsTupleSeparating Z f ↔
      ∃ u : σ → ℕ, (∀ i, 0 < u i) ∧ ∀ v ∈ dlogTuple Z f, 0 < ∑ i ∈ v.support, (u i : ℤ) * v i := by
  constructor
  · intro hsep
    obtain ⟨m, hm⟩ := (isTupleSeparating_iff_exists_extendInt_pos hf).1 hsep
    have hfin : Finite {v : σ →₀ ℤ // v ∈ dlogTuple Z f} := (finite_dlogTuple Z f).to_subtype
    obtain ⟨u, hu, hlt⟩ := m.exists_pos_weight_lt
      (a := fun v : {v : σ →₀ ℤ // v ∈ dlogTuple Z f} ↦ intFinsuppNegNat v.1)
      (b := fun v : {v : σ →₀ ℤ // v ∈ dlogTuple Z f} ↦ intFinsuppPosNat v.1)
      fun v ↦ by
        have hv : 0 < extendInt m v.1 := hm v.1 v.2
        conv at hv => arg 2; rw [← ofNatFinsupp_posNat_sub_negNat v.1]
        exact (zero_lt_extendInt_sub_iff m).1 hv
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    have hvw := sum_weight_mul_eq_sub_weight u (intFinsuppPosNat v) (intFinsuppNegNat v)
      (ofNatFinsupp_posNat_sub_negNat v).symm
    have hltv := hlt ⟨v, hv⟩; dsimp only at hltv; omega
  · rintro ⟨u, -, hu⟩
    let m₀ : MonomialOrder.{u, u} σ := wellOrderOrder σ
    let m : MonomialOrder.{u, u} σ := m₀.weightRefinement u
    refine ⟨m, fun z ↦ ⟨fun h0 ↦ by simpa [h0] using hf z, m.toSyn.injective ?_⟩⟩
    refine le_antisymm (m.degree_le_iff.2 fun t ht ↦ ?_) (m.le_degree (hf z))
    by_cases htz : t = Finsupp.single z.1 1
    · rw [htz]
    · have hv : ofNatFinsupp (Finsupp.single z.1 1) - ofNatFinsupp t ∈ dlogTuple Z f :=
        mem_dlogTuple_iff.2 ⟨z, t, ht, htz, rfl⟩
      have hpos := hu _ hv
      rw [sum_weight_mul_eq_sub_weight u (Finsupp.single z.1 1) t rfl] at hpos
      exact (m₀.weightRefinement_lt_of_weight_lt u (by omega)).le

/-- Three-way equivalence characterizing when `f : Z → MvPolynomial σ R` (with
`Finsupp.single z.1 1 ∈ (f z).support` for all `z : Z`) is `Z`-separating: via existence of a
`Z`-separating monomial order, positivity of `extendInt m` on `dlogTuple Z f`, or existence of a
strictly positive integer weight vector having positive dot product with every element of
`dlogTuple Z f`. -/
theorem char_isTupleSeparating_tfae {σ : Type u} {R : Type v} [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R}
    (hf : ∀ z : Z, Finsupp.single z.1 1 ∈ (f z).support) :
    List.TFAE
      [ IsTupleSeparating Z f,
        ∃ m : MonomialOrder.{u, u} σ, ∀ v ∈ dlogTuple Z f, 0 < extendInt m v,
        ∃ u : σ → ℕ, (∀ i, 0 < u i) ∧
          ∀ v ∈ dlogTuple Z f, 0 < ∑ i ∈ v.support, (u i : ℤ) * v i ] := by
  tfae_have 1 ↔ 2 := isTupleSeparating_iff_exists_extendInt_pos hf
  tfae_have 1 ↔ 3 := isTupleSeparating_iff_exists_pos_weight hf
  tfae_finish

end Prop3_3

/-! ### 3. Rational Linear Programming Feasibility Characterization -/

section Corollary3_5

/-- A standard-form rational Linear Programming Feasibility (LPF) problem `A x ≤ b`, `x ≥ 0` over
`ℚ` is feasible if there exists `x : σ → ℚ` satisfying both systems. -/
def IsStandardLPFFeasible {ι σ : Type*} [Fintype σ] (A : Matrix ι σ ℚ) (b : ι → ℚ) : Prop :=
  ∃ x : σ → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i

@[simp]
theorem isStandardLPFFeasible_iff {ι σ : Type*} [Fintype σ]
    {A : Matrix ι σ ℚ} {b : ι → ℚ} :
    IsStandardLPFFeasible A b ↔
      ∃ x : σ → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, A i j * x j ≤ b i :=
  Iff.rfl

/-- Constraint matrix `A = (-v_{ij})` constructed from an enumeration `v : κ → σ →₀ ℤ` of
logarithmic difference vectors. -/
def dlogLPFMatrix {κ σ : Type*} (v : κ → σ →₀ ℤ) : Matrix κ σ ℚ :=
  Matrix.of fun i j ↦ -(v i j : ℚ)

/-- Right-hand side vector `b_i = ∑_j v_{ij} - 1` constructed from an enumeration
`v : κ → σ →₀ ℤ` of logarithmic difference vectors. -/
def dlogLPFRHS {κ σ : Type*} [Fintype σ] (v : κ → σ →₀ ℤ) : κ → ℚ :=
  fun i ↦ (∑ j, (v i j : ℚ)) - 1

private theorem lpf_row_le_iff {σ : Type*} [Fintype σ] (w : σ →₀ ℤ) (x : σ → ℚ) :
    ∑ j, (-(w j : ℚ)) * x j ≤ (∑ j, (w j : ℚ)) - 1 ↔
      (1 : ℚ) ≤ ∑ j, (x j + 1) * (w j : ℚ) := by
  have hsum : ∑ j, (x j + 1) * (w j : ℚ) + ∑ j, (-(w j : ℚ)) * x j = ∑ j, (w j : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  constructor <;> intro h <;> linarith

/-- Common-denominator positive integer weight vector `u_j = D * (x_j + 1)` where
`D = ∏ j, (x_j + 1).den` clears all denominators of `x_j + 1`. -/
def commonDenomWeight {σ : Type*} [Fintype σ] (x : σ → ℚ) : σ → ℕ :=
  let D : ℕ := ∏ j : σ, (x j + 1).den
  fun j ↦ (D / (x j + 1).den) * (x j + 1).num.toNat

/-- Every entry of `commonDenomWeight x` is strictly positive whenever `0 ≤ x j` for all `j`. -/
theorem commonDenomWeight_pos {σ : Type*} [Fintype σ] {x : σ → ℚ} (hx : ∀ j, 0 ≤ x j) (j : σ) :
    0 < commonDenomWeight x j := by
  dsimp only [commonDenomWeight]
  have hD_pos : 0 < ∏ k : σ, (x k + 1).den := Finset.prod_pos fun k _ ↦ Rat.den_pos _
  have hdvd : (x j + 1).den ∣ ∏ k : σ, (x k + 1).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hdiv_pos : 0 < (∏ k : σ, (x k + 1).den) / (x j + 1).den :=
    Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (Rat.den_pos _)
  have hnum_pos : 0 < (x j + 1).num := Rat.num_pos.2 (by linarith [hx j])
  exact Nat.mul_pos hdiv_pos (Int.lt_toNat.2 hnum_pos)

/-- Rational identity `(commonDenomWeight x j : ℚ) = D * (x_j + 1)` for `x_j ≥ 0`. -/
theorem commonDenomWeight_cast_rat {σ : Type*} [Fintype σ] {x : σ → ℚ} (hx : ∀ j, 0 ≤ x j) (j : σ) :
    (commonDenomWeight x j : ℚ) = (∏ k : σ, (x k + 1).den : ℕ) * (x j + 1) := by
  dsimp only [commonDenomWeight]
  set D : ℕ := ∏ k : σ, (x k + 1).den
  have hdvd : (x j + 1).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hden0 : ((x j + 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Rat.den_ne_zero _)
  have hnum_nonneg : 0 ≤ (x j + 1).num := Rat.num_nonneg.2 (by linarith [hx j])
  rw [Nat.cast_mul, ← Int.cast_natCast ((x j + 1).num.toNat), Int.ofNat_toNat,
    max_eq_left hnum_nonneg, Nat.cast_div hdvd hden0]
  conv_rhs => rw [← Rat.num_div_den (x j + 1)]
  field_simp [hden0]

/-- Any feasible rational LPF solution `x` yields positive inner products with
`commonDenomWeight x`. -/
theorem commonDenomWeight_dot_pos {κ σ : Type*} [Fintype σ]
    {v : κ → σ →₀ ℤ} {x : σ → ℚ} (hx0 : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, dlogLPFMatrix v i j * x j ≤ dlogLPFRHS v i) (i : κ) :
    0 < ∑ j ∈ (v i).support, (commonDenomWeight x j : ℤ) * v i j := by
  have hrow : (1 : ℚ) ≤ ∑ j, (x j + 1) * (v i j : ℚ) := (lpf_row_le_iff (v i) x).1 (hAx i)
  have hD_pos : (0 : ℚ) < (∏ k : σ, (x k + 1).den : ℕ) :=
    Nat.cast_pos.2 (Finset.prod_pos fun k _ ↦ Rat.den_pos _)
  have hmul : (0 : ℚ) < (∏ k : σ, (x k + 1).den : ℕ) * ∑ j, (x j + 1) * (v i j : ℚ) := by
    nlinarith
  have hsum_q : ((∑ j, (commonDenomWeight x j : ℤ) * v i j : ℤ) : ℚ) =
      (∏ k : σ, (x k + 1).den : ℕ) * ∑ j, (x j + 1) * (v i j : ℚ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, commonDenomWeight_cast_rat hx0 j]; ring
  rw [← hsum_q, Int.cast_pos] at hmul
  rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
    simp [Finsupp.notMem_support_iff.1 hj])]
  exact hmul

/-- Reconstructing a positive integer separating weight vector `u = commonDenomWeight x` from
any feasible rational LPF solution `x`. -/
theorem exists_pos_weight_of_isStandardLPFFeasible {κ σ : Type*} [Fintype σ]
    {v : κ → σ →₀ ℤ} (hfeas : IsStandardLPFFeasible (dlogLPFMatrix v) (dlogLPFRHS v)) :
    ∃ x : σ → ℚ, (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, dlogLPFMatrix v i j * x j ≤ dlogLPFRHS v i) ∧
      (∀ j, 0 < commonDenomWeight x j) ∧
      ∀ i, 0 < ∑ j ∈ (v i).support, (commonDenomWeight x j : ℤ) * v i j := by
  obtain ⟨x, hx0, hAx⟩ := hfeas
  exact ⟨x, hx0, hAx, commonDenomWeight_pos hx0, commonDenomWeight_dot_pos hx0 hAx⟩

/-- For a finite variable type `σ` and an enumeration `v` of `dlogTuple Z f` (with
`Finsupp.single z.1 1 ∈ (f z).support` for all `z : Z`), `f` is `Z`-separating if and only if
the standard-form rational LPF `(dlogLPFMatrix v, dlogLPFRHS v)` is feasible. -/
theorem isTupleSeparating_iff_isStandardLPFFeasible {σ R κ : Type*} [Fintype σ] [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R}
    (hf : ∀ z : Z, Finsupp.single z.1 1 ∈ (f z).support)
    {v : κ → σ →₀ ℤ} (hv : Set.range v = dlogTuple Z f) :
    IsTupleSeparating Z f ↔ IsStandardLPFFeasible (dlogLPFMatrix v) (dlogLPFRHS v) := by
  rw [isTupleSeparating_iff_exists_pos_weight hf]
  constructor
  · rintro ⟨u, hu_pos, hu_dot⟩
    refine ⟨fun j ↦ (u j : ℚ) - 1, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj : (1 : ℚ) ≤ (u j : ℚ) := Nat.one_le_cast.2 (hu_pos j); linarith
    · change ∑ j, (-(v i j : ℚ)) * ((u j : ℚ) - 1) ≤ (∑ j, (v i j : ℚ)) - 1
      rw [lpf_row_le_iff]
      have hpos_z : (1 : ℤ) ≤ ∑ j ∈ (v i).support, (u j : ℤ) * v i j :=
        hu_dot (v i) (hv ▸ ⟨i, rfl⟩)
      have hpos_q : (1 : ℚ) ≤ ((∑ j ∈ (v i).support, (u j : ℤ) * v i j : ℤ) : ℚ) := by
        exact_mod_cast hpos_z
      have heq : ((∑ j ∈ (v i).support, (u j : ℤ) * v i j : ℤ) : ℚ) =
          ∑ j, ((u j : ℚ) - 1 + 1) * (v i j : ℚ) := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
          simp [Finsupp.notMem_support_iff.1 hj]), Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Int.cast_mul, Int.cast_natCast, sub_add_cancel]
      linarith
  · intro hfeas
    obtain ⟨x, -, -, hu_pos, hu_dot⟩ := exists_pos_weight_of_isStandardLPFFeasible hfeas
    refine ⟨commonDenomWeight x, hu_pos, fun w hw ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hv ▸ hw; exact hu_dot i

/-- Equivalence between `Z`-separation and standard-form rational LPF feasibility, together with
explicit common-denominator reconstruction of a strictly positive separating weight vector `u`
from any rational LPF solution `x`. -/
theorem corollary3_5 {σ R κ : Type*} [Fintype σ] [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R}
    (hf : ∀ z : Z, Finsupp.single z.1 1 ∈ (f z).support)
    {v : κ → σ →₀ ℤ} (hv : Set.range v = dlogTuple Z f) :
    (IsTupleSeparating Z f ↔ IsStandardLPFFeasible (dlogLPFMatrix v) (dlogLPFRHS v)) ∧
      ∀ x : σ → ℚ, (∀ j, 0 ≤ x j) → (∀ i, ∑ j, dlogLPFMatrix v i j * x j ≤ dlogLPFRHS v i) →
        (∀ j, 0 < commonDenomWeight x j) ∧
          ∀ w ∈ dlogTuple Z f, 0 < ∑ j ∈ w.support, (commonDenomWeight x j : ℤ) * w j := by
  refine ⟨isTupleSeparating_iff_isStandardLPFFeasible hf hv, fun x hx0 hAx ↦ ?_⟩
  exact ⟨commonDenomWeight_pos hx0, fun w hw ↦ by
    obtain ⟨i, rfl⟩ := hv ▸ hw; exact commonDenomWeight_dot_pos hx0 hAx i⟩

end Corollary3_5

/-! ### 4. Concrete Logarithmic-Difference and LPF Examples -/

section Examples

/-- Construct an integer vector in `Fin 3 →₀ ℤ` from three coordinates `(a, b, c)`. -/
noncomputable def vec3 (a b c : ℤ) : Fin 3 →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp]
theorem vec3_apply (a b c : ℤ) (i : Fin 3) : vec3 a b c i = ![a, b, c] i :=
  rfl

private lemma ofNatFinsupp_single_sub_single_eq_vec3 (i j : Fin 3) (m n : ℕ) :
    ofNatFinsupp (Finsupp.single i m) - ofNatFinsupp (Finsupp.single j n) =
      vec3
        ((if i = 0 then (m : ℤ) else 0) - if j = 0 then (n : ℤ) else 0)
        ((if i = 1 then (m : ℤ) else 0) - if j = 1 then (n : ℤ) else 0)
        ((if i = 2 then (m : ℤ) else 0) - if j = 2 then (n : ℤ) else 0) := by
  ext k; fin_cases k <;> simp [Finsupp.single_apply]

private lemma support_monomial_add_of_notMem {d : Fin 3 →₀ ℕ} {c : ℚ} {p : MvPolynomial (Fin 3) ℚ}
    (hd : d ∉ p.support) (hc : c ≠ 0) :
    (monomial d c + p).support = insert d p.support := by
  ext e
  rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    Finset.mem_insert]
  by_cases hed : e = d
  · subst hed; simp [notMem_support_iff.1 hd, hc]
  · simp [hed, Ne.symm hed, mem_support_iff]

private lemma fin3_single_ne_of_ne {i j : Fin 3} {a b : ℕ} (hij : i ≠ j) (ha : a ≠ 0) :
    (Finsupp.single i a : Fin 3 →₀ ℕ) ≠ Finsupp.single j b := fun h ↦
  ha (by simpa [hij] using congrFun (congrArg DFunLike.coe h) i)

private lemma fin3_single_ne_of_val_ne {i : Fin 3} {a b : ℕ} (hab : a ≠ b) :
    (Finsupp.single i a : Fin 3 →₀ ℕ) ≠ Finsupp.single i b := fun h ↦
  hab (by simpa using congrFun (congrArg DFunLike.coe h) i)

private lemma support_monomial_sub_monomial {d₁ d₂ : Fin 3 →₀ ℕ} (h12 : d₁ ≠ d₂) :
    (monomial d₁ (1 : ℚ) - monomial d₂ 1).support = {d₁, d₂} := by
  rw [sub_eq_add_neg, ← map_neg, support_monomial_add_of_notMem] <;> simp [support_monomial, h12]

private lemma support_f1_toy :
    (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ).support =
      {Finsupp.single 0 2, Finsupp.single 0 1, Finsupp.single 1 1} := by
  have heq : (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ) =
      monomial (Finsupp.single 0 2) 1 +
        -(monomial (Finsupp.single 0 1) 1 + monomial (Finsupp.single 1 1) 1) := by
    rw [sub_sub, sub_eq_add_neg, X_pow_eq_monomial, X, X]
  have h12 : (Finsupp.single (0 : Fin 3) 1) ≠ Finsupp.single 1 1 :=
    fin3_single_ne_of_ne (by decide) (by decide)
  have htail : (-(monomial (Finsupp.single (0 : Fin 3) 1) (1 : ℚ) +
      monomial (Finsupp.single 1 1) 1)).support = {Finsupp.single 0 1, Finsupp.single 1 1} := by
    rw [support_neg, support_monomial_add_of_notMem] <;> simp [support_monomial, h12]
  have hnotmem : Finsupp.single (0 : Fin 3) 2 ∉
      (-(monomial (Finsupp.single (0 : Fin 3) 1) (1 : ℚ) +
        monomial (Finsupp.single 1 1) 1)).support := by
    rw [htail]; simp [fin3_single_ne_of_val_ne (by decide : (2 : ℕ) ≠ 1),
      fin3_single_ne_of_ne (a := 2) (b := 1) (by decide : (0 : Fin 3) ≠ 1) (by decide)]
  rw [heq, support_monomial_add_of_notMem (c := (1 : ℚ)) hnotmem one_ne_zero, htail]

private lemma support_f2_toy :
    (X 1 ^ 2 - X 2 : MvPolynomial (Fin 3) ℚ).support =
      {Finsupp.single 1 2, Finsupp.single 2 1} := by
  rw [X_pow_eq_monomial, X]
  exact support_monomial_sub_monomial (fin3_single_ne_of_ne (by decide) (by decide))

private lemma support_f2_smallex :
    (X 1 ^ 2 + X 0 ^ 8 - X 2 : MvPolynomial (Fin 3) ℚ).support =
      {Finsupp.single 1 2, Finsupp.single 0 8, Finsupp.single 2 1} := by
  have heq : (X 1 ^ 2 + X 0 ^ 8 - X 2 : MvPolynomial (Fin 3) ℚ) =
      monomial (Finsupp.single 1 2) 1 +
        (monomial (Finsupp.single 0 8) 1 - monomial (Finsupp.single 2 1) 1) := by
    rw [add_sub_assoc, X_pow_eq_monomial, X_pow_eq_monomial, X]
  have htail := support_monomial_sub_monomial
    (fin3_single_ne_of_ne (a := 8) (b := 1) (by decide : (0 : Fin 3) ≠ 2) (by decide))
  have hnotmem : Finsupp.single (1 : Fin 3) 2 ∉
      (monomial (Finsupp.single (0 : Fin 3) 8) (1 : ℚ) -
        monomial (Finsupp.single 2 1) 1).support := by
    rw [htail]
    simp [fin3_single_ne_of_ne (a := 2) (b := 8) (by decide : (1 : Fin 3) ≠ 0) (by decide),
      fin3_single_ne_of_ne (a := 2) (b := 1) (by decide : (1 : Fin 3) ≠ 2) (by decide)]
  rw [heq, support_monomial_add_of_notMem (c := (1 : ℚ)) hnotmem one_ne_zero, htail]

private lemma mem_support_f3_smallex (i : Fin 3) :
    Finsupp.single i 1 ∈ (X 1 * X 2 - X 0 - X 1 - X 2 : MvPolynomial (Fin 3) ℚ).support := by
  rw [mem_support_iff, coeff_sub, coeff_sub, coeff_sub, X, X, X,
    monomial_mul_monomial, mul_one, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  have h12 : (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1) ≠ Finsupp.single i 1 := fun h ↦ by
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    have h2 := congrFun (congrArg DFunLike.coe h) 2
    fin_cases i <;> simp at h1 h2
  simp only [h12, ↓reduceIte]
  fin_cases i <;> simp [fin3_single_ne_of_ne]

private lemma dlogVar_f1_toy :
    dlogVar (1 : Fin 3) (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ) =
      {vec3 (-2) 1 0, vec3 (-1) 1 0} := by
  ext v
  simp only [mem_dlogVar_iff, support_f1_toy, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl | rfl | rfl, hne, rfl⟩
    · left; simpa using ofNatFinsupp_single_sub_single_eq_vec3 1 0 1 2
    · right; simpa using ofNatFinsupp_single_sub_single_eq_vec3 1 0 1 1
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · refine ⟨Finsupp.single 0 2, Or.inl rfl, fin3_single_ne_of_ne (by decide) (by decide), ?_⟩
      simpa using (ofNatFinsupp_single_sub_single_eq_vec3 1 0 1 2).symm
    · refine ⟨Finsupp.single 0 1, Or.inr (Or.inl rfl),
        fin3_single_ne_of_ne (by decide) (by decide), ?_⟩
      simpa using (ofNatFinsupp_single_sub_single_eq_vec3 1 0 1 1).symm

private lemma dlogVar_f2_toy :
    dlogVar (2 : Fin 3) (X 1 ^ 2 - X 2 : MvPolynomial (Fin 3) ℚ) =
      {vec3 0 (-2) 1} := by
  ext v
  simp only [mem_dlogVar_iff, support_f2_toy, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl | rfl, hne, rfl⟩
    · simpa using ofNatFinsupp_single_sub_single_eq_vec3 2 1 1 2
    · exact absurd rfl hne
  · rintro rfl
    refine ⟨Finsupp.single 1 2, Or.inl rfl, fin3_single_ne_of_ne (by decide) (by decide), ?_⟩
    simpa using (ofNatFinsupp_single_sub_single_eq_vec3 2 1 1 2).symm

/-- For `P = ℚ[x, y, z]`, `Z = {1, 2}`, `f₁ = x^2 - x - y`, and `f₂ = y^2 - z`, the logarithmic
difference sets are `dlogVar 1 f₁ = {(-2, 1, 0), (-1, 1, 0)}`, `dlogVar 2 f₂ = {(0, -2, 1)}`, and
`dlogTuple Z F = {(-2, 1, 0), (-1, 1, 0), (0, -2, 1)}`. -/
theorem example3_2_dlogTuple :
    let Z : Finset (Fin 3) := {1, 2}
    let F : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 1 then X 0 ^ 2 - X 0 - X 1 else X 1 ^ 2 - X 2
    dlogVar (1 : Fin 3) (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ) =
        {vec3 (-2) 1 0, vec3 (-1) 1 0} ∧
      dlogVar (2 : Fin 3) (X 1 ^ 2 - X 2 : MvPolynomial (Fin 3) ℚ) =
        {vec3 0 (-2) 1} ∧
      dlogTuple Z F = {vec3 (-2) 1 0, vec3 (-1) 1 0, vec3 0 (-2) 1} := by
  intro Z F
  refine ⟨dlogVar_f1_toy, dlogVar_f2_toy, ?_⟩
  ext v
  simp only [dlogTuple, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨_ | _ | _ | i, hi⟩, hmem⟩, hv⟩
    · simp [Z] at hmem
    · change v ∈ dlogVar 1 (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ) at hv
      rw [dlogVar_f1_toy] at hv; rcases hv with rfl | rfl <;> simp
    · change v ∈ dlogVar 2 (if (2 : Fin 3) = 1 then _ else X 1 ^ 2 - X 2 :
        MvPolynomial (Fin 3) ℚ) at hv
      rw [ite_eq_right_iff.mpr (by decide), dlogVar_f2_toy] at hv; exact Or.inr (Or.inr hv)
    · omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨1, by simp [Z]⟩, ?_⟩
      change vec3 (-2) 1 0 ∈ dlogVar 1 (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ)
      rw [dlogVar_f1_toy]; exact Or.inl rfl
    · refine ⟨⟨1, by simp [Z]⟩, ?_⟩
      change vec3 (-1) 1 0 ∈ dlogVar 1 (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ)
      rw [dlogVar_f1_toy]; exact Or.inr rfl
    · refine ⟨⟨2, by simp [Z]⟩, ?_⟩
      change vec3 0 (-2) 1 ∈ dlogVar 2 (if (2 : Fin 3) = 1 then _ else X 1 ^ 2 - X 2 :
        MvPolynomial (Fin 3) ℚ)
      rw [ite_eq_right_iff.mpr (by decide), dlogVar_f2_toy]; rfl

private lemma dlogVar_f2_smallex :
    dlogVar (2 : Fin 3) (X 1 ^ 2 + X 0 ^ 8 - X 2 : MvPolynomial (Fin 3) ℚ) =
      {vec3 0 (-2) 1, vec3 (-8) 0 1} := by
  ext v
  simp only [mem_dlogVar_iff, support_f2_smallex, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl | rfl | rfl, hne, rfl⟩
    · left; simpa using ofNatFinsupp_single_sub_single_eq_vec3 2 1 1 2
    · right; simpa using ofNatFinsupp_single_sub_single_eq_vec3 2 0 1 8
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · refine ⟨Finsupp.single 1 2, Or.inl rfl, fin3_single_ne_of_ne (by decide) (by decide), ?_⟩
      simpa using (ofNatFinsupp_single_sub_single_eq_vec3 2 1 1 2).symm
    · refine ⟨Finsupp.single 0 8, Or.inr (Or.inl rfl),
        fin3_single_ne_of_ne (by decide) (by decide), ?_⟩
      simpa using (ofNatFinsupp_single_sub_single_eq_vec3 2 0 1 8).symm

/-- For `Z = {1, 2}` and `F = (x^2 - x - y, y^2 + x^8 - z)` in `ℚ[x, y, z]`, `dlogTuple Z F` is
enumerated by `v = ![(-1, 1, 0), (-2, 1, 0), (-8, 0, 1), (0, -2, 1)]`, `x = ![0, 2, 8]` solves the
standard-form LPF with `commonDenomWeight x = ![1, 3, 9]`, and `F` is `Z`-separating. -/
theorem example3_6_isTupleSeparating :
    let Z : Finset (Fin 3) := {1, 2}
    let F : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 1 then X 0 ^ 2 - X 0 - X 1 else X 1 ^ 2 + X 0 ^ 8 - X 2
    let v : Fin 4 → Fin 3 →₀ ℤ :=
      ![vec3 (-1) 1 0, vec3 (-2) 1 0, vec3 (-8) 0 1, vec3 0 (-2) 1]
    let x : Fin 3 → ℚ := ![0, 2, 8]
    Set.range v = dlogTuple Z F ∧
      (∀ j, 0 ≤ x j) ∧
      (∀ i, ∑ j, dlogLPFMatrix v i j * x j ≤ dlogLPFRHS v i) ∧
      commonDenomWeight x = ![1, 3, 9] ∧
      IsTupleSeparating Z F := by
  intro Z F v x
  have hrange : Set.range v = dlogTuple Z F := by
    ext w
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, v, dlogTuple, Set.mem_iUnion]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨⟨1, by simp [Z]⟩, ?_⟩
        change vec3 (-1) 1 0 ∈ dlogVar 1 (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ)
        rw [dlogVar_f1_toy]; exact Or.inr rfl
      · refine ⟨⟨1, by simp [Z]⟩, ?_⟩
        change vec3 (-2) 1 0 ∈ dlogVar 1 (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ)
        rw [dlogVar_f1_toy]; exact Or.inl rfl
      · refine ⟨⟨2, by simp [Z]⟩, ?_⟩
        change vec3 (-8) 0 1 ∈ dlogVar 2 (if (2 : Fin 3) = 1 then _ else X 1 ^ 2 + X 0 ^ 8 - X 2 :
          MvPolynomial (Fin 3) ℚ)
        rw [ite_eq_right_iff.mpr (by decide), dlogVar_f2_smallex]; exact Or.inr rfl
      · refine ⟨⟨2, by simp [Z]⟩, ?_⟩
        change vec3 0 (-2) 1 ∈ dlogVar 2 (if (2 : Fin 3) = 1 then _ else X 1 ^ 2 + X 0 ^ 8 - X 2 :
          MvPolynomial (Fin 3) ℚ)
        rw [ite_eq_right_iff.mpr (by decide), dlogVar_f2_smallex]; exact Or.inl rfl
    · rintro ⟨⟨⟨_ | _ | _ | i, hi⟩, hmem⟩, hw⟩
      · simp [Z] at hmem
      · change w ∈ dlogVar 1 (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ) at hw
        rw [dlogVar_f1_toy] at hw; rcases hw with rfl | rfl <;> simp
      · change w ∈ dlogVar 2 (if (2 : Fin 3) = 1 then _ else X 1 ^ 2 + X 0 ^ 8 - X 2 :
          MvPolynomial (Fin 3) ℚ) at hw
        rw [ite_eq_right_iff.mpr (by decide), dlogVar_f2_smallex] at hw
        rcases hw with rfl | rfl <;> simp
      · omega
  have hx0 : ∀ j, 0 ≤ x j := by intro j; fin_cases j <;> norm_num [x]
  have hAx : ∀ i, ∑ j, dlogLPFMatrix v i j * x j ≤ dlogLPFRHS v i := by
    intro i; fin_cases i <;>
      simp [dlogLPFMatrix, dlogLPFRHS, Fin.sum_univ_three, v, x] ; norm_num
  have hu_eq : commonDenomWeight x = ![1, 3, 9] := by
    ext j; fin_cases j <;> norm_num [commonDenomWeight, Fin.prod_univ_three, x]
  have hf_supp : ∀ z : Z, Finsupp.single z.1 1 ∈ (F z).support := by
    rintro ⟨⟨_ | _ | _ | i, hi⟩, hmem⟩
    · simp [Z] at hmem
    · change Finsupp.single 1 1 ∈ (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ).support
      rw [support_f1_toy]; simp
    · change Finsupp.single 2 1 ∈ (if (2 : Fin 3) = 1 then _ else X 1 ^ 2 + X 0 ^ 8 - X 2 :
        MvPolynomial (Fin 3) ℚ).support
      rw [ite_eq_right_iff.mpr (by decide), support_f2_smallex]; simp
    · omega
  refine ⟨hrange, hx0, hAx, hu_eq, ?_⟩
  exact (isTupleSeparating_iff_isStandardLPFFeasible hf_supp hrange).2 ⟨x, hx0, hAx⟩

/-- Extending `(x^2 - x - y, y^2 + x^8 - z)` with `f₃ = y z - x - y - z` and `Z' = {1, 2, 0}` in
`ℚ[x, y, z]` yields a non-`Z'`-separating tuple because `(-1, 1, 0)` and `(1, -1, 0)` in
`dlogTuple Z' F'` force incompatible strict inequalities `u₀ < u₁` and `u₁ < u₀`. -/
theorem example3_6_not_isTupleSeparating :
    let Z' : Finset (Fin 3) := {1, 2, 0}
    let F' : Z' → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 1 then X 0 ^ 2 - X 0 - X 1
      else if z.1 = 2 then X 1 ^ 2 + X 0 ^ 8 - X 2
      else X 1 * X 2 - X 0 - X 1 - X 2
    ¬ IsTupleSeparating Z' F' := by
  intro Z' F' hsep
  have hf_supp : ∀ z : Z', Finsupp.single z.1 1 ∈ (F' z).support := by
    rintro ⟨⟨_ | _ | _ | i, hi⟩, hmem⟩
    · change Finsupp.single 0 1 ∈ (if (0 : Fin 3) = 1 then _ else if (0 : Fin 3) = 2 then _
        else X 1 * X 2 - X 0 - X 1 - X 2 : MvPolynomial (Fin 3) ℚ).support
      rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
      exact mem_support_f3_smallex 0
    · change Finsupp.single 1 1 ∈ (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ).support
      rw [support_f1_toy]; simp
    · change Finsupp.single 2 1 ∈ (if (2 : Fin 3) = 1 then _ else if (2 : Fin 3) = 2 then _
        else X 1 * X 2 - X 0 - X 1 - X 2 : MvPolynomial (Fin 3) ℚ).support
      rw [ite_eq_right_iff.mpr (by decide)]
      simp only [↓reduceIte, support_f2_smallex, Finset.mem_insert, Finset.mem_singleton, or_true]
    · omega
  obtain ⟨u, -, hu⟩ := (isTupleSeparating_iff_exists_pos_weight hf_supp).1 hsep
  have hv1 : vec3 (-1) 1 0 ∈ dlogTuple Z' F' :=
    mem_dlogTuple_iff.2 ⟨⟨1, by simp [Z']⟩, Finsupp.single 0 1,
      by change Finsupp.single 0 1 ∈ (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ).support
         rw [support_f1_toy]; simp,
      fin3_single_ne_of_ne (by decide) (by decide),
      by simpa using (ofNatFinsupp_single_sub_single_eq_vec3 1 0 1 1).symm⟩
  have hv2 : vec3 1 (-1) 0 ∈ dlogTuple Z' F' :=
    mem_dlogTuple_iff.2 ⟨⟨0, by simp [Z']⟩, Finsupp.single 1 1,
      by change Finsupp.single 1 1 ∈ (if (0 : Fin 3) = 1 then _ else if (0 : Fin 3) = 2 then _
           else X 1 * X 2 - X 0 - X 1 - X 2 : MvPolynomial (Fin 3) ℚ).support
         rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
         exact mem_support_f3_smallex 1,
      fin3_single_ne_of_ne (by decide) (by decide),
      by simpa using (ofNatFinsupp_single_sub_single_eq_vec3 0 1 1 1).symm⟩
  have h1 := hu _ hv1
  have h2 := hu _ hv2
  rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
    simp [Finsupp.notMem_support_iff.1 hj]), Fin.sum_univ_three] at h1 h2
  simp [vec3_apply] at h1 h2
  omega

end Examples

end Papers.arxiv_2110_05385
