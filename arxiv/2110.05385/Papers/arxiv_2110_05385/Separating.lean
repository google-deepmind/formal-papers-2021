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

public import Papers.arxiv_2110_05385.Basic

/-!
# $Z$-Separating Polynomials, Tuples, and Ideals

This module formalizes Section 2 (``, lines 383–592) of Kreuzer,
Long, and Robbiano, *Restricted Gröbner fans and re-embeddings of affine algebras*
(`arXiv:2110.05385v3`).

## Main declarations

- `IsVarSeparating`, `IsTupleSeparatingOrder`, `IsTupleSeparating`, `IsCoherentlySeparating`,
  `IsIdealSeparatingOrder`, `IsIdealSeparating`, `sepOrders`: Definition 2.1 (``).
- `isVarSeparating_of_isTupleSeparating`, `isCoherentlySeparating_iff`,
  `exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder`,
  `eq_sepSet_of_isReducedGroebnerBasis_of_isIdealSeparatingOrder`,
  `isIdealSeparatingOrder_span_of_isTupleSeparatingOrder`,
  `mem_sepOrders_of_isEliminationOrder`: Proposition 2.2 (``).
- `example2_3_isVarSeparating`, `example2_3_not_isTupleSeparating`,
  `example2_4_isIdealSeparating`, `example2_4_not_isCoherentlySeparating`,
  `example2_5_not_isTupleSeparating`, `example2_5_isIdealSeparating`,
  `example2_6_not_isCoherentlySeparating`, `example2_6_isEliminationOrder_mem_sepOrders`:
  Examples 2.3–2.6 (``, ``).

## Source correspondence

- `main.tex` (``, lines 383–592):
  - Definition 2.1 (``): `IsVarSeparating`, `IsTupleSeparatingOrder`,
    `IsTupleSeparating`, `IsCoherentlySeparating`, `IsIdealSeparatingOrder`, `IsIdealSeparating`,
    `sepOrders`.
  - Proposition 2.2 (``):
    - (a): `isVarSeparating_of_isTupleSeparating`.
    - (b): `isCoherentlySeparating_iff`.
    - (c): `exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder`,
      `eq_sepSet_of_isReducedGroebnerBasis_of_isIdealSeparatingOrder`.
    - (d): `isIdealSeparatingOrder_span_of_isTupleSeparatingOrder`.
    - (e): `mem_sepOrders_of_isEliminationOrder`.
  - Examples 2.3–2.6: `example2_3_isVarSeparating`, `example2_3_not_isTupleSeparating`,
    `example2_4_isIdealSeparating`, `example2_4_not_isCoherentlySeparating`,
    `example2_5_not_isTupleSeparating`, `example2_5_isIdealSeparating`,
    `example2_6_not_isCoherentlySeparating`, `example2_6_isEliminationOrder_mem_sepOrders`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### 1. Definition 2.1: $Z$-separating polynomials, tuples, and ideals -/

section Definitions

variable {σ : Type u} {R : Type v} {K : Type*} [CommSemiring R] [Field K]

/-- A polynomial `f : MvPolynomial σ R` is `z`-separating if `X z` lies in `f.support` and
divides no other monomial in `f.support`. -/
def IsVarSeparating (z : σ) (f : MvPolynomial σ R) : Prop :=
  Finsupp.single z 1 ∈ f.support ∧
    ∀ c ∈ f.support, Finsupp.single z 1 ≤ c → c = Finsupp.single z 1

/-- Unfolding lemma for `IsVarSeparating`. -/
theorem isVarSeparating_iff {z : σ} {f : MvPolynomial σ R} :
    IsVarSeparating z f ↔
      Finsupp.single z 1 ∈ f.support ∧
        ∀ c ∈ f.support, Finsupp.single z 1 ≤ c → c = Finsupp.single z 1 :=
  Iff.rfl

/-- A monomial order `m` is `Z`-separating for `f : Z → MvPolynomial σ R` if each `f z` is
nonzero with `m`-leading exponent `Finsupp.single z.1 1`. -/
def IsTupleSeparatingOrder (Z : Finset σ) (f : Z → MvPolynomial σ R)
    (m : MonomialOrder.{u, w} σ) : Prop :=
  ∀ z : Z, f z ≠ 0 ∧ m.degree (f z) = Finsupp.single z.1 1

/-- Unfolding lemma for `IsTupleSeparatingOrder`. -/
theorem isTupleSeparatingOrder_iff {Z : Finset σ} {f : Z → MvPolynomial σ R}
    {m : MonomialOrder.{u, w} σ} :
    IsTupleSeparatingOrder Z f m ↔
      ∀ z : Z, f z ≠ 0 ∧ m.degree (f z) = Finsupp.single z.1 1 :=
  Iff.rfl

/-- A family `f : Z → MvPolynomial σ R` is a `Z`-separating tuple if there exists a
`Z`-separating monomial order `m` for `f`. -/
def IsTupleSeparating (Z : Finset σ) (f : Z → MvPolynomial σ R) : Prop :=
  ∃ m : MonomialOrder.{u, u} σ, IsTupleSeparatingOrder Z f m

/-- A family `f : Z → MvPolynomial σ K` is coherently `Z`-separating if there exists a
`Z`-separating monomial order `m` for `f` such that `{ (lc_m(f z))⁻¹ * f z | z ∈ Z }` is the
reduced `m`-Gröbner basis of `Ideal.span (Set.range f)`. -/
def IsCoherentlySeparating (Z : Finset σ) (f : Z → MvPolynomial σ K) : Prop :=
  ∃ m : MonomialOrder.{u, u} σ,
    IsTupleSeparatingOrder Z f m ∧
      m.IsReducedGroebnerBasis
        (Set.range fun z ↦ C (m.leadingCoeff (f z))⁻¹ * f z)
        (Ideal.span (Set.range f))

/-- A monomial order `m` is `Z`-separating for `I : Ideal (MvPolynomial σ R)` if the leading-term
ideal of `I` equals `⟨X z | z ∈ Z⟩`. -/
def IsIdealSeparatingOrder (Z : Finset σ) (I : Ideal (MvPolynomial σ R))
    (m : MonomialOrder.{u, w} σ) : Prop :=
  Ideal.span (m.leadingTerm '' (I : Set (MvPolynomial σ R))) =
    Ideal.span ((fun z : Z ↦ (X z.1 : MvPolynomial σ R)) '' Set.univ)

/-- An ideal `I` is `Z`-separating if there exists a `Z`-separating monomial order for `I`. -/
def IsIdealSeparating (Z : Finset σ) (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∃ m : MonomialOrder.{u, u} σ, IsIdealSeparatingOrder Z I m

/-- The set $\mathrm{Sep}_Z(I)$ of all `Z`-separating monomial orders for `I`. -/
def sepOrders (Z : Finset σ) (I : Ideal (MvPolynomial σ R)) : Set (MonomialOrder.{u, w} σ) :=
  {m | IsIdealSeparatingOrder Z I m}

/-- Membership in `sepOrders Z I`. -/
@[simp]
theorem mem_sepOrders_iff {Z : Finset σ} {I : Ideal (MvPolynomial σ R)}
    {m : MonomialOrder.{u, w} σ} :
    m ∈ sepOrders Z I ↔ IsIdealSeparatingOrder Z I m :=
  Iff.rfl

end Definitions

/-! ### 2. Proposition 2.2: Basic properties of $Z$-separating tuples and ideals -/

section Proposition2_2

private lemma sepPoly_eq {σ K : Type*} [Field K] (Z : Finset σ)
    (h : Z → MvPolynomial (ComplVars Z) K) (z : Z) :
    sepPoly Z h z = X z.1 - elimRename Z K (h z) :=
  rfl

private lemma sepSet_eq {σ K : Type*} [Field K] (Z : Finset σ)
    (h : Z → MvPolynomial (ComplVars Z) K) :
    sepSet Z h = Set.range (sepPoly Z h) :=
  rfl

private lemma support_C_mul_of_ne_zero {σ K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (p : MvPolynomial σ K) : (C a * p).support = p.support := by
  ext d; simp [mem_support_iff, ha]

private lemma degree_C_mul_of_ne_zero {σ K : Type*} [Field K] (m : MonomialOrder σ)
    {a : K} (ha : a ≠ 0) (p : MvPolynomial σ K) : m.degree (C a * p) = m.degree p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hsupp := support_C_mul_of_ne_zero ha p
    apply m.toSyn.injective
    refine le_antisymm (m.degree_le_iff.2 fun d hd ↦ m.le_degree (hsupp ▸ hd))
      (m.le_degree (hsupp.symm ▸ m.degree_mem_support hp0))

private noncomputable def wellOrderMonomialOrder (α : Type u) : MonomialOrder.{u, u} α :=
  let r : α → α → Prop := fun a b ↦ WellOrderingRel b a
  have hsto : IsStrictTotalOrder α r :=
    { irrefl := fun a h ↦ irrefl_of WellOrderingRel a h
      trans := fun _ _ _ hab hbc ↦ trans_of WellOrderingRel hbc hab
      trichotomous := fun a b h1 h2 ↦
        (trichotomous_of WellOrderingRel b a).elim (fun h ↦ absurd h h1)
          fun h ↦ h.elim Eq.symm fun h ↦ absurd h h2 }
  let instLO : LinearOrder α := @linearOrderOfSTO α r hsto (Classical.decRel r)
  have instWF : @WellFoundedGT α instLO.toLT :=
    WellFounded.intro fun a ↦ WellOrderingRel.isWellOrder.wf.apply a
  @MonomialOrder.lex α instLO instWF

/-- If `f` is a `Z`-separating tuple, then `f z` is `z.1`-separating for every `z : Z`. -/
theorem isVarSeparating_of_isTupleSeparating {σ : Type u} {R : Type v} [CommSemiring R]
    {Z : Finset σ} {f : Z → MvPolynomial σ R} (hf : IsTupleSeparating Z f) (z : Z) :
    IsVarSeparating z.1 (f z) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨hfz0, hdeg⟩ := hm z
  refine ⟨hdeg ▸ m.degree_mem_support hfz0, fun c hc hle ↦ m.toSyn.injective ?_⟩
  exact le_antisymm (hdeg ▸ m.le_degree hc) (m.toSyn_monotone hle)

/-- A tuple `f` is coherently `Z`-separating if and only if each `f z` is `z.1`-separating and
no variable `z₁ ∈ Z` divides any monomial in the support of `f z₂` for `z₁ ≠ z₂`. -/
theorem isCoherentlySeparating_iff {σ : Type u} {K : Type v} [Field K] {Z : Finset σ}
    {f : Z → MvPolynomial σ K} :
    IsCoherentlySeparating Z f ↔
      (∀ z : Z, IsVarSeparating z.1 (f z)) ∧
        ∀ z₁ z₂ : Z, z₁ ≠ z₂ → ∀ c ∈ (f z₂).support, ¬ Finsupp.single z₁.1 1 ≤ c := by
  classical
  constructor
  · rintro ⟨m, hord, hred⟩
    refine ⟨isVarSeparating_of_isTupleSeparating ⟨m, hord⟩, fun z₁ z₂ hne c hc hle ↦ ?_⟩
    let g : Z → MvPolynomial σ K := fun z ↦ C (m.leadingCoeff (f z))⁻¹ * f z
    have hlc_inv (z : Z) : (m.leadingCoeff (f z))⁻¹ ≠ 0 :=
      inv_ne_zero (m.leadingCoeff_ne_zero_iff.2 (hord z).1)
    have hdeg_g (z : Z) : m.degree (g z) = Finsupp.single z.1 1 := by
      rw [degree_C_mul_of_ne_zero m (hlc_inv z), (hord z).2]
    have hne_g : g z₁ ≠ g z₂ := fun heq ↦
      hne (Subtype.ext ((Finsupp.single_left_inj one_ne_zero).1
        (by rw [← hdeg_g z₁, ← hdeg_g z₂, heq])))
    exact hred.not_degree_le (g z₂) ⟨z₂, rfl⟩ c
      ((support_C_mul_of_ne_zero (hlc_inv z₂) _).symm ▸ hc)
      (g z₁) ⟨z₁, rfl⟩ hne_g (by rwa [hdeg_g z₁])
  · rintro ⟨hvar, hcross⟩
    let mZ : MonomialOrder.{u, u} Z := wellOrderMonomialOrder Z
    let mY : MonomialOrder.{u, u} (ComplVars Z) := wellOrderMonomialOrder (ComplVars Z)
    let m : MonomialOrder.{u, u} σ := blockElimOrder Z mZ mY
    have hdeg_f (z : Z) : m.degree (f z) = Finsupp.single z.1 1 := by
      apply m.toSyn.injective
      refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree (hvar z).1)
      by_cases hcz : Finsupp.single z.1 1 ≤ c
      · rw [(hvar z).2 c hc hcz]
      · have hcompl : ∀ w : Z, c w.1 = 0 := fun w ↦ by
          by_cases hwz : w = z
          · subst hwz; rw [Finsupp.single_le_iff] at hcz; omega
          · have hnot := hcross w z hwz c hc; rw [Finsupp.single_le_iff] at hnot; omega
        exact ((isEliminationOrder_blockElimOrder Z mZ mY).single_var_gt_of_compl z hcompl).le
    have hord : IsTupleSeparatingOrder Z f m := fun z ↦
      ⟨fun h0 ↦ by simpa [h0] using (hvar z).1, hdeg_f z⟩
    let g : Z → MvPolynomial σ K := fun z ↦ C (m.leadingCoeff (f z))⁻¹ * f z
    have hlc_inv (z : Z) : (m.leadingCoeff (f z))⁻¹ ≠ 0 :=
      inv_ne_zero (m.leadingCoeff_ne_zero_iff.2 (hord z).1)
    have hcoeff_g_self (z : Z) : (X z.1 - g z).coeff (Finsupp.single z.1 1) = 0 := by
      have hlc : m.leadingCoeff (f z) = (f z).coeff (Finsupp.single z.1 1) := by
        rw [MonomialOrder.leadingCoeff, hdeg_f z]
      rw [coeff_sub, X, coeff_monomial]
      simp only [↓reduceIte, g, coeff_C_mul, ← hlc]
      rw [inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.2 (hord z).1), sub_self]
    have hsub_compl (z : Z) : ∀ c ∈ (X z.1 - g z).support, ∀ w : Z, c w.1 = 0 := by
      intro c hc w
      rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hcX | hcg
      · have hc_eq := Finset.mem_singleton.1 (support_monomial_subset hcX); subst hc_eq
        exact absurd (hcoeff_g_self z) (mem_support_iff.1 hc)
      · have hcf : c ∈ (f z).support := support_C_mul_of_ne_zero (hlc_inv z) (f z) ▸ hcg
        by_cases hwz : w = z
        · subst hwz; by_contra hne0
          have hc_eq := (hvar w).2 c hcf (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne0))
          subst hc_eq; exact absurd (hcoeff_g_self w) (mem_support_iff.1 hc)
        · have hnot := hcross w z hwz c hcf; rw [Finsupp.single_le_iff] at hnot; omega
    choose h hh using fun z : Z ↦ (mem_range_elimRename_iff Z).2 (hsub_compl z)
    have hg_eq (z : Z) : g z = sepPoly Z h z := by rw [sepPoly_eq, hh z, sub_sub_cancel]
    have hdeg_sep (z : Z) : m.degree (sepPoly Z h z) = Finsupp.single z.1 1 := by
      rw [← hg_eq z, degree_C_mul_of_ne_zero m (hlc_inv z), hdeg_f z]
    have hspan_eq : Ideal.span (sepSet Z h) = Ideal.span (Set.range f) := by
      apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨z, rfl⟩; rw [← hg_eq z]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z, rfl⟩)
      · rw [Ideal.span_le]; rintro _ ⟨z, rfl⟩
        have hlc0 : m.leadingCoeff (f z) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 (hord z).1
        have heq : f z = C (m.leadingCoeff (f z)) * sepPoly Z h z := by
          rw [← hg_eq z]; dsimp only [g]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc0, map_one, one_mul]
        rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z, rfl⟩)
    have hrange : (Set.range fun z ↦ C (m.leadingCoeff (f z))⁻¹ * f z) = sepSet Z h := by
      ext p; simp only [Set.mem_range, sepSet_eq, g, hg_eq]
    refine ⟨m, hord, ?_⟩
    rw [hrange, ← hspan_eq]
    exact isReducedGroebnerBasis_sepSet Z hdeg_sep

/-- Injectivity of `sepSet Z` on `Z → MvPolynomial (ComplVars Z) K`. -/
theorem sepSet_injective {σ K : Type*} [Field K] (Z : Finset σ) :
    Function.Injective (sepSet Z (K := K)) := by
  classical
  intro h₁ h₂ heq
  funext z
  obtain ⟨w, hw⟩ : sepPoly Z h₁ z ∈ sepSet Z h₂ := heq ▸ ⟨z, rfl⟩
  rw [sepPoly_eq, sepPoly_eq] at hw
  have hwz : w = z := by
    by_contra hne
    have hsub : X w.1 - X z.1 = elimRename Z K (h₂ w - h₁ z) := by
      rw [map_sub]; linear_combination hw
    have hsupp : Finsupp.single w.1 1 ∈ (X w.1 - X z.1 : MvPolynomial σ K).support := by
      rw [mem_support_iff, coeff_sub, X, X, coeff_monomial, coeff_monomial]
      have hne' : z.1 ≠ w.1 := Subtype.coe_ne_coe.2 (Ne.symm hne)
      simp only [↓reduceIte, Finsupp.single_eq_single_iff, one_ne_zero, and_false, or_false,
        and_true, hne']
      norm_num
    have h0 := (mem_range_elimRename_iff Z).1 ⟨h₂ w - h₁ z, hsub.symm⟩
      (Finsupp.single w.1 1) hsupp w
    simp at h0
  cases hwz
  have hrel : elimRename Z K (h₁ z) = elimRename Z K (h₂ z) := by linear_combination hw
  exact elimRename_injective Z K hrel

/-- If `m` is a `Z`-separating monomial order for an ideal `I`, then the reduced `m`-Gröbner
basis of `I` has the form `sepSet Z h` for some `h : Z → MvPolynomial (ComplVars Z) K` and
`sepPoly Z h` is coherently `Z`-separating. -/
theorem exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder
    {σ : Type u} {K : Type v} [Field K] {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    {m : MonomialOrder.{u, u} σ} (hm : IsIdealSeparatingOrder Z I m) :
    ∃ h : Z → MvPolynomial (ComplVars Z) K,
      m.IsReducedGroebnerBasis (sepSet Z h) I ∧
      IsTupleSeparatingOrder Z (sepPoly Z h) m ∧
      IsCoherentlySeparating Z (sepPoly Z h) := by
  classical
  obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
  have hspanG : Ideal.span (m.leadingTerm '' G) =
      Ideal.span ((fun z : Z ↦ (X z.1 : MvPolynomial σ K)) '' Set.univ) :=
    hG.isGroebnerBasis.span_leadingTerm_image.symm.trans hm
  have hex_g (z : Z) : ∃ g ∈ G, m.degree g = Finsupp.single z.1 1 := by
    have hXz : (X z.1 : MvPolynomial σ K) ∈ Ideal.span (m.leadingTerm '' G) :=
      hspanG ▸ Ideal.subset_span ⟨z, Set.mem_univ z, rfl⟩
    have hsupp : Finsupp.single z.1 1 ∈ (X z.1 : MvPolynomial σ K).support := by
      rw [X, support_monomial]; simp
    obtain ⟨g, hg, _, hle⟩ := MonomialOrder.exists_degree_le_of_mem_span_leadingTerm hXz hsupp
    refine ⟨g, hg, ?_⟩
    have hd0 : m.degree g ≠ 0 := by
      intro hd0
      have h1 : (1 : MvPolynomial σ K) ∈ Ideal.span (m.leadingTerm '' G) := by
        have hlt1 : m.leadingTerm g = 1 := by
          simp [MonomialOrder.leadingTerm, hd0, (hG.monic g hg).leadingCoeff_eq_one]
        exact hlt1 ▸ Ideal.subset_span ⟨g, hg, rfl⟩
      have hmax : Ideal.span ((fun w : Z ↦ (X w.1 : MvPolynomial σ K)) '' Set.univ) ≤
          idealOfVars σ K := by
        rw [Ideal.span_le]; rintro _ ⟨w, _, rfl⟩; exact X_mem_idealOfVars w.1
      have hc0 := hmax (hspanG ▸ h1)
      rw [mem_idealOfVars_iff] at hc0; simp at hc0
    ext x
    by_cases hxz : x = z.1
    · rw [hxz]
      have h1 := hle z.1; rw [Finsupp.single_eq_same] at h1
      have hpos : (m.degree g) z.1 ≠ 0 := fun h0 ↦ hd0 (by
        ext y; by_cases hyz : y = z.1
        · rw [hyz]; exact h0
        · have hy := hle y; rw [Finsupp.single_eq_of_ne hyz] at hy
          change (m.degree g) y ≤ (0 : σ →₀ ℕ) y at hy
          rw [Finsupp.zero_apply] at hy; exact Nat.eq_zero_of_le_zero hy)
      rw [Finsupp.single_eq_same]; omega
    · have hy := hle x; rw [Finsupp.single_eq_of_ne hxz] at hy ⊢
      change (m.degree g) x ≤ (0 : σ →₀ ℕ) x at hy
      rw [Finsupp.zero_apply] at hy; exact Nat.eq_zero_of_le_zero hy
  choose g hgG hdeg_g using hex_g
  have himg_mon : ((fun z : Z ↦ (X z.1 : MvPolynomial σ K)) '' Set.univ) =
      (fun d ↦ monomial d (1 : K)) '' Set.range (fun z : Z ↦ Finsupp.single z.1 1) := by
    ext p; simp [X]
  have hG_eq_range : G = Set.range g := by
    apply Set.Subset.antisymm
    · intro p hp
      have hlt_mem : m.leadingTerm p ∈
          Ideal.span ((fun d ↦ monomial d (1 : K)) ''
            Set.range (fun z : Z ↦ Finsupp.single z.1 1)) := by
        rw [← himg_mon, ← hspanG]; exact Ideal.subset_span ⟨p, hp, rfl⟩
      have hsupp : m.degree p ∈ (m.leadingTerm p).support := by
        rw [m.support_leadingTerm' (hG.ne_zero p hp)]; exact Finset.mem_singleton_self _
      obtain ⟨_, ⟨z, rfl⟩, hle⟩ := mem_ideal_span_monomial_image.1 hlt_mem (m.degree p) hsupp
      dsimp only at hle; rw [← hdeg_g z] at hle
      exact ⟨z, hG.eq_of_degree_le hp (hgG z) hle⟩
    · rintro _ ⟨z, rfl⟩; exact hgG z
  have hcoeff_self (z : Z) : (X z.1 - g z).coeff (Finsupp.single z.1 1) = 0 := by
    rw [coeff_sub, X, coeff_monomial]
    simp only [↓reduceIte, ← hdeg_g z, (hG.monic (g z) (hgG z)).coeff_degree, sub_self]
  have hsub_compl (z : Z) : ∀ c ∈ (X z.1 - g z).support, ∀ w : Z, c w.1 = 0 := by
    intro c hc w
    rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hcX | hcg
    · have hc_eq := Finset.mem_singleton.1 (support_monomial_subset hcX); subst hc_eq
      exact absurd (hcoeff_self z) (mem_support_iff.1 hc)
    · by_cases hwz : w = z
      · subst hwz; by_contra hne0
        have hle1 : Finsupp.single w.1 1 ≤ c :=
          Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne0)
        have hc_eq := m.toSyn.injective
          (le_antisymm (hdeg_g w ▸ m.le_degree hcg) (m.toSyn_monotone hle1))
        subst hc_eq; exact absurd (hcoeff_self w) (mem_support_iff.1 hc)
      · by_contra hne0
        have hle1 : m.degree (g w) ≤ c :=
          hdeg_g w ▸ Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne0)
        have hgw_ne_gz : g w ≠ g z := fun heq ↦ by
          have h12 : Finsupp.single w.1 1 = Finsupp.single z.1 1 := by
            rw [← hdeg_g w, ← hdeg_g z, heq]
          exact hwz (Subtype.ext ((Finsupp.single_left_inj one_ne_zero).1 h12))
        exact hG.not_degree_le (g z) (hgG z) c hcg (g w) (hgG w) hgw_ne_gz hle1
  choose h hh using fun z : Z ↦ (mem_range_elimRename_iff Z).2 (hsub_compl z)
  have hg_sep (z : Z) : g z = sepPoly Z h z := by rw [sepPoly_eq, hh z, sub_sub_cancel]
  have hG_sep : G = sepSet Z h := by rw [hG_eq_range]; ext p; simp [sepSet_eq, hg_sep]
  have hred_sep : m.IsReducedGroebnerBasis (sepSet Z h) I := hG_sep ▸ hG
  have hord_sep : IsTupleSeparatingOrder Z (sepPoly Z h) m := fun z ↦
    ⟨by rw [← hg_sep z]; exact hG.ne_zero (g z) (hgG z), by rw [← hg_sep z]; exact hdeg_g z⟩
  have hmonic_sep (z : Z) : m.leadingCoeff (sepPoly Z h z) = 1 := by
    rw [← hg_sep z]; exact (hG.monic (g z) (hgG z)).leadingCoeff_eq_one
  have hcoh : IsCoherentlySeparating Z (sepPoly Z h) := by
    refine ⟨m, hord_sep, ?_⟩
    have hrange : (Set.range fun z ↦ C (m.leadingCoeff (sepPoly Z h z))⁻¹ * sepPoly Z h z) =
        sepSet Z h := by ext p; simp [sepSet_eq, hmonic_sep]
    change m.IsReducedGroebnerBasis _ (Ideal.span (sepSet Z h))
    rw [hrange, ← hred_sep.isGroebnerBasis.ideal_eq_span]; exact hred_sep
  exact ⟨h, hred_sep, hord_sep, hcoh⟩

/-- Any reduced `m`-Gröbner basis `G` of an ideal `I` for a `Z`-separating monomial order `m` has
the form `sepSet Z h` and `sepPoly Z h` is coherently `Z`-separating. -/
theorem eq_sepSet_of_isReducedGroebnerBasis_of_isIdealSeparatingOrder
    {σ : Type u} {K : Type v} [Field K] {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    {m : MonomialOrder.{u, u} σ} {G : Set (MvPolynomial σ K)}
    (hm : IsIdealSeparatingOrder Z I m) (hG : m.IsReducedGroebnerBasis G I) :
    ∃ h : Z → MvPolynomial (ComplVars Z) K,
      G = sepSet Z h ∧
      IsTupleSeparatingOrder Z (sepPoly Z h) m ∧
      IsCoherentlySeparating Z (sepPoly Z h) := by
  obtain ⟨h, hsep, hord, hcoh⟩ :=
    exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder hm
  exact ⟨h, hG.eq hsep, hord, hcoh⟩

private theorem isIdealSeparatingOrder_span_of_isTupleSeparatingOrder_aux
    {σ : Type u} {K : Type v} [Field K] {Z : Finset σ} {f : Z → MvPolynomial σ K}
    {m : MonomialOrder.{u, w} σ} (hm : IsTupleSeparatingOrder Z f m) :
    IsIdealSeparatingOrder Z (Ideal.span (Set.range f)) m := by
  classical
  have hgb : m.IsGroebnerBasis (Set.range f) (Ideal.span (Set.range f)) := by
    apply MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
    · rintro _ ⟨z, rfl⟩ _; exact m.isUnit_leadingCoeff.2 (hm z).1
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
      rw [(hm z₁).2, (hm z₂).2, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hx1 hx2
      split_ifs at hx1 hx2 with h1 h2
      · exact hne (congrArg f (Subtype.ext (h1.trans h2.symm)))
      · exact hx2 rfl
      · exact hx1 rfl
      · exact hx1 rfl
  rw [IsIdealSeparatingOrder, hgb.span_leadingTerm_image]
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [MonomialOrder.leadingTerm, (hm z).2, ← mul_one (m.leadingCoeff (f z)), ← C_mul_monomial]
    change C (m.leadingCoeff (f z)) * (X z.1 : MvPolynomial σ K) ∈
      Ideal.span ((fun z : Z ↦ (X z.1 : MvPolynomial σ K)) '' Set.univ)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z, Set.mem_univ z, rfl⟩)
  · rw [Ideal.span_le]; rintro _ ⟨z, _, rfl⟩
    have hlc0 : m.leadingCoeff (f z) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 (hm z).1
    have heq : (X z.1 : MvPolynomial σ K) =
        C (m.leadingCoeff (f z))⁻¹ * m.leadingTerm (f z) := by
      rw [MonomialOrder.leadingTerm, (hm z).2, C_mul_monomial, inv_mul_cancel₀ hlc0]; rfl
    change (X z.1 : MvPolynomial σ K) ∈ Ideal.span (m.leadingTerm '' Set.range f)
    rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f z, ⟨z, rfl⟩, rfl⟩)

/-- If `m` is a `Z`-separating monomial order for `f`, then `m` is a `Z`-separating monomial
order for `Ideal.span (Set.range f)` and the reduced `m`-Gröbner basis is `sepSet Z h` for a
unique `h : Z → MvPolynomial (ComplVars Z) K`. -/
theorem isIdealSeparatingOrder_span_of_isTupleSeparatingOrder
    {σ : Type u} {K : Type v} [Field K] {Z : Finset σ} {f : Z → MvPolynomial σ K}
    {m : MonomialOrder.{u, u} σ} (hm : IsTupleSeparatingOrder Z f m) :
    IsIdealSeparatingOrder Z (Ideal.span (Set.range f)) m ∧
      ∃! h : Z → MvPolynomial (ComplVars Z) K,
        m.IsReducedGroebnerBasis (sepSet Z h) (Ideal.span (Set.range f)) := by
  have hid := isIdealSeparatingOrder_span_of_isTupleSeparatingOrder_aux hm
  obtain ⟨h, hred, -, -⟩ := exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder hid
  exact ⟨hid, h, hred, fun h' hred' ↦ sepSet_injective Z (hred'.eq hred)⟩

private theorem mem_sepOrders_of_exists_sepSet {σ : Type u} {K : Type v} [Field K] {Z : Finset σ}
    {I : Ideal (MvPolynomial σ K)} (hex : ∃ h : Z → MvPolynomial (ComplVars Z) K,
      Ideal.span (sepSet Z h) = I)
    {m : MonomialOrder.{u, w} σ} (hm : IsEliminationOrder Z m) :
    m ∈ sepOrders Z I := by
  obtain ⟨h, hspan⟩ := hex
  have hord : IsTupleSeparatingOrder Z (sepPoly Z h) m := by
    intro z
    have hdeg : m.degree (sepPoly Z h z) = Finsupp.single z.1 1 :=
      hm.degree_X_sub_elimRename z (h z)
    refine ⟨fun h0 ↦ ?_, hdeg⟩
    rw [h0, m.degree_zero] at hdeg
    exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ℕ)) hdeg.symm
  have hid : IsIdealSeparatingOrder Z (Ideal.span (sepSet Z h)) m :=
    isIdealSeparatingOrder_span_of_isTupleSeparatingOrder_aux hord
  rwa [hspan] at hid

/-- If `I` is `Z`-separating and `m` is an elimination ordering for `Z`, then `m ∈ sepOrders Z I`.
-/
theorem mem_sepOrders_of_isEliminationOrder {σ : Type u} {K : Type v} [Field K] {Z : Finset σ}
    {I : Ideal (MvPolynomial σ K)} (hI : IsIdealSeparating Z I)
    {m : MonomialOrder.{u, w} σ} (hm : IsEliminationOrder Z m) :
    m ∈ sepOrders Z I := by
  obtain ⟨τ, hτ⟩ := hI
  obtain ⟨h, hred, -, -⟩ := exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder hτ
  exact mem_sepOrders_of_exists_sepSet ⟨h, hred.isGroebnerBasis.ideal_eq_span.symm⟩ hm

end Proposition2_2

/-! ### 3. Examples 2.3–2.6 -/

section Examples

private lemma single_fin3_ne {i j : Fin 3} (hij : i ≠ j) :
    (Finsupp.single i 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := fun h ↦
  hij ((Finsupp.single_left_inj one_ne_zero).1 h)

private lemma single_fin3_eq_false {i j : Fin 3} {a b : ℕ} (hij : i ≠ j) (ha : a ≠ 0) :
    (Finsupp.single i a : Fin 3 →₀ ℕ) ≠ Finsupp.single j b := fun h ↦
  ha (by simpa [hij] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) h)

private lemma coeff_X_sub_monomial_eq (d : Fin 3 →₀ ℕ) (i : Fin 3) (c : Fin 3 →₀ ℕ) :
    (X i - monomial d (1 : ℚ)).coeff c =
      (if c = Finsupp.single i 1 then (1 : ℚ) else 0) - if c = d then 1 else 0 := by
  rw [coeff_sub, X, coeff_monomial, coeff_monomial]; simp only [eq_comm]

private lemma single_mem_support_X_sub_monomial {d : Fin 3 →₀ ℕ} {i : Fin 3}
    (hne : Finsupp.single i 1 ≠ d) :
    Finsupp.single i 1 ∈ (X i - monomial d (1 : ℚ)).support := by
  rw [mem_support_iff, coeff_X_sub_monomial_eq]; simp [hne]

private lemma other_mem_support_X_sub_monomial {d : Fin 3 →₀ ℕ} {i : Fin 3}
    (hne : d ≠ Finsupp.single i 1) :
    d ∈ (X i - monomial d (1 : ℚ)).support := by
  rw [mem_support_iff, coeff_X_sub_monomial_eq]; simp [hne]

private lemma degree_X_sub_monomial_of_lt (m : MonomialOrder (Fin 3)) {d : Fin 3 →₀ ℕ} {i : Fin 3}
    (hlt : d ≺[m] Finsupp.single i 1) :
    m.degree (X i - monomial d (1 : ℚ)) = Finsupp.single i 1 := by
  have hne : Finsupp.single i 1 ≠ d := fun h ↦ hlt.ne (congrArg m.toSyn h.symm)
  apply m.toSyn.injective
  refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_)
    (m.le_degree (single_mem_support_X_sub_monomial hne))
  rw [mem_support_iff, coeff_X_sub_monomial_eq] at hc
  by_cases h1 : c = Finsupp.single i 1
  · rw [h1]
  · by_cases h2 : c = d
    · rw [h2]; exact hlt.le
    · simp [h1, h2] at hc

/-- In `ℚ[x, y, z]`, `X 0 - X 1 ^ 2` is `(0 : Fin 3)`-separating and `X 1 - X 0 * X 2` is
`(1 : Fin 3)`-separating. -/
theorem example2_3_isVarSeparating :
    IsVarSeparating (0 : Fin 3) (X 0 - X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ∧
      IsVarSeparating (1 : Fin 3) (X 1 - X 0 * X 2 : MvPolynomial (Fin 3) ℚ) := by
  have hmon1 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  have hmon2 : (X 0 * X 2 : MvPolynomial (Fin 3) ℚ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hne1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 2 :=
    single_fin3_eq_false (by decide) one_ne_zero
  have hne2 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := fun h ↦
    absurd (congrArg (fun a : Fin 3 →₀ ℕ ↦ a 1) h) (by simp)
  refine ⟨⟨hmon1 ▸ single_mem_support_X_sub_monomial hne1, fun c hc hle ↦ ?_⟩,
    ⟨hmon2 ▸ single_mem_support_X_sub_monomial hne2, fun c hc hle ↦ ?_⟩⟩
  · rw [hmon1, mem_support_iff, coeff_X_sub_monomial_eq] at hc
    by_cases h1 : c = Finsupp.single 0 1
    · exact h1
    · by_cases h2 : c = Finsupp.single 1 2
      · subst h2; have h0 := hle 0; simp at h0
      · simp [h1, h2] at hc
  · rw [hmon2, mem_support_iff, coeff_X_sub_monomial_eq] at hc
    by_cases h1 : c = Finsupp.single 1 1
    · exact h1
    · by_cases h2 : c = Finsupp.single 0 1 + Finsupp.single 2 1
      · subst h2; have h0 := hle 1; simp at h0
      · simp [h1, h2] at hc

/-- For `Z = {0, 1}` in `ℚ[x, y, z]`, the tuple `(x - y^2, y - x z)` is not `Z`-separating. -/
theorem example2_3_not_isTupleSeparating :
    let Z : Finset (Fin 3) := {0, 1}
    let f : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 0 then X 0 - X 1 ^ 2 else X 1 - X 0 * X 2
    ¬ IsTupleSeparating Z f := by
  intro Z f ⟨m, hm⟩
  let z₀ : Z := ⟨0, by simp [Z]⟩
  let z₁ : Z := ⟨1, by simp [Z]⟩
  have hmon1 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  have hmon2 : (X 0 * X 2 : MvPolynomial (Fin 3) ℚ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hsupp₀ : Finsupp.single (1 : Fin 3) 2 ∈ (f z₀).support := by
    have hval : f z₀ = X 0 - X 1 ^ 2 := rfl
    rw [hval, hmon1]
    exact other_mem_support_X_sub_monomial (single_fin3_eq_false (by decide) (by decide))
  have hsupp₁ : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ∈ (f z₁).support := by
    have hval : f z₁ = X 1 - X 0 * X 2 := by
      dsimp only [f, z₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [hval, hmon2]
    exact other_mem_support_X_sub_monomial fun h ↦
      absurd (congrArg (fun a : Fin 3 →₀ ℕ ↦ a 1) h) (by simp)
  have hle₁ : Finsupp.single (1 : Fin 3) 2 ≼[m] Finsupp.single 0 1 :=
    (hm z₀).2 ▸ m.le_degree hsupp₀
  have hle₂ : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≼[m] Finsupp.single 1 1 :=
    (hm z₁).2 ▸ m.le_degree hsupp₁
  have hdouble : 2 • (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) ≼[m]
      Finsupp.single 1 2 := by
    have h12 : (2 : ℕ) • Finsupp.single (1 : Fin 3) 1 = Finsupp.single 1 2 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    calc m.toSyn (2 • (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1))
        = 2 • m.toSyn (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) := map_nsmul _ _ _
      _ ≤ 2 • m.toSyn (Finsupp.single 1 1) := nsmul_le_nsmul_right hle₂ 2
      _ = m.toSyn (2 • Finsupp.single 1 1) := (map_nsmul _ _ _).symm
      _ = m.toSyn (Finsupp.single 1 2) := by rw [h12]
  have hmono : Finsupp.single (0 : Fin 3) 1 ≤
      2 • (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) := by
    intro i; fin_cases i <;> simp
  have heq : Finsupp.single (1 : Fin 3) 2 = Finsupp.single 0 1 :=
    m.toSyn.injective (le_antisymm hle₁ ((m.toSyn_monotone hmono).trans hdouble))
  exact absurd (congrArg (fun a : Fin 3 →₀ ℕ ↦ a 0) heq) (by simp)

private def weightMatrix24 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3, 5, 1], ![1, 0, 0], ![0, 1, 0]]

private lemma isUnit_det_weightMatrix24 : IsUnit weightMatrix24.det := by
  have hdet : weightMatrix24.det = 1 := by rw [Matrix.det_fin_three]; norm_num [weightMatrix24]
  rw [hdet]; exact isUnit_one

private lemma isGlobalMonomialOrder_weightMatrix24 :
    IsGlobalMonomialOrder (matrixMonomialLT weightMatrix24) := by
  rw [isGlobalMonomialOrder_matrixMonomialLT_iff isUnit_det_weightMatrix24]
  intro j; refine ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), ?_⟩
  fin_cases j <;> norm_num [weightMatrix24]

/-- For `Z = {0, 1}` and `F = (x - z^2, y - x z)` in `ℚ[x, y, z]`, the ideal `Ideal.span (range F)`
is `Z`-separating (witnessed by a matrix monomial order with first row `(3, 5, 1)`). -/
theorem example2_4_isIdealSeparating :
    let Z : Finset (Fin 3) := {0, 1}
    let f : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 0 then X 0 - X 2 ^ 2 else X 1 - X 0 * X 2
    IsIdealSeparating Z (Ideal.span (Set.range f)) := by
  intro Z f
  have : IsGlobalMonomialOrder (matrixMonomialLT weightMatrix24) :=
    isGlobalMonomialOrder_weightMatrix24
  let m : MonomialOrder (Fin 3) :=
    MonomialOrder.ofGlobalMonomialOrder (matrixMonomialLT weightMatrix24)
  have hlt1 : Finsupp.single (2 : Fin 3) 2 ≺[m] Finsupp.single 0 1 := by
    rw [MonomialOrder.ofGlobalMonomialOrder_lt_iff, matrixMonomialLT_iff_exists_row]
    refine ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), ?_⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, weightMatrix24]; norm_num
  have hlt2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≺[m] Finsupp.single 1 1 := by
    rw [MonomialOrder.ofGlobalMonomialOrder_lt_iff, matrixMonomialLT_iff_exists_row]
    refine ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), ?_⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, weightMatrix24]; norm_num
  have hord : IsTupleSeparatingOrder Z f m := by
    intro z; rcases z with ⟨i, hi⟩; fin_cases i
    · have hmon : (X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single 2 2) 1 := by
        rw [X_pow_eq_monomial]
      have hdeg := degree_X_sub_monomial_of_lt m hlt1
      rw [← hmon] at hdeg
      change f ⟨0, hi⟩ ≠ 0 ∧ m.degree (f ⟨0, hi⟩) = Finsupp.single (0 : Fin 3) 1
      have hval : f ⟨0, hi⟩ = X 0 - X 2 ^ 2 := rfl
      rw [hval]
      have hne0 : Finsupp.single (0 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
      refine ⟨fun h0 ↦ hne0 ?_, hdeg⟩
      rw [← hdeg, h0, m.degree_zero]
    · have hmon : (X 0 * X 2 : MvPolynomial (Fin 3) ℚ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
        rw [X, X, monomial_mul_monomial, mul_one]
      have hdeg := degree_X_sub_monomial_of_lt m hlt2
      rw [← hmon] at hdeg
      change f ⟨1, hi⟩ ≠ 0 ∧ m.degree (f ⟨1, hi⟩) = Finsupp.single (1 : Fin 3) 1
      have hval : f ⟨1, hi⟩ = X 1 - X 0 * X 2 := by
        dsimp only [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      rw [hval]
      have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
      refine ⟨fun h0 ↦ hne1 ?_, hdeg⟩
      rw [← hdeg, h0, m.degree_zero]
    · simp [Z] at hi
  exact ⟨m, (isIdealSeparatingOrder_span_of_isTupleSeparatingOrder hord).1⟩

/-- For `Z = {0, 1}`, the tuple `(x - z^2, y - x z)` in `ℚ[x, y, z]` is not coherently
`Z`-separating because `x` divides a monomial in the support of `y - x z`. -/
theorem example2_4_not_isCoherentlySeparating :
    let Z : Finset (Fin 3) := {0, 1}
    let f : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 0 then X 0 - X 2 ^ 2 else X 1 - X 0 * X 2
    ¬ IsCoherentlySeparating Z f := by
  intro Z f hcoh
  rw [isCoherentlySeparating_iff] at hcoh
  let z₀ : Z := ⟨0, by simp [Z]⟩
  let z₁ : Z := ⟨1, by simp [Z]⟩
  have hsupp : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ∈ (f z₁).support := by
    have hmon : (X 0 * X 2 : MvPolynomial (Fin 3) ℚ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    have hval : f z₁ = X 1 - X 0 * X 2 := by
      dsimp only [f, z₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [hval, hmon]
    exact other_mem_support_X_sub_monomial fun h ↦
      absurd (congrArg (fun a : Fin 3 →₀ ℕ ↦ a 1) h) (by simp)
  exact hcoh.2 z₀ z₁ (by decide) _ hsupp le_self_add

/-- For `Z = {0, 1}`, the tuple `(x + y - z^2, x - y + z^2)` in `ℚ[x, y, z]` is not
`Z`-separating. -/
theorem example2_5_not_isTupleSeparating :
    let Z : Finset (Fin 3) := {0, 1}
    let f : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 0 then X 0 + X 1 - X 2 ^ 2 else X 0 - X 1 + X 2 ^ 2
    ¬ IsTupleSeparating Z f := by
  intro Z f ⟨m, hm⟩
  let z₀ : Z := ⟨0, by simp [Z]⟩
  let z₁ : Z := ⟨1, by simp [Z]⟩
  have hmon : (X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single 2 2) 1 := by
    rw [X_pow_eq_monomial]
  have hsupp₀ : Finsupp.single (1 : Fin 3) 1 ∈ (f z₀).support := by
    have hval : f z₀ = X 0 + X 1 - X 2 ^ 2 := rfl
    rw [hval, hmon, mem_support_iff, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      X, X, coeff_monomial, coeff_monomial, coeff_monomial]
    have h01 : ¬ (Finsupp.single (0 : Fin 3) 1 = Finsupp.single (1 : Fin 3) 1) :=
      single_fin3_ne (by decide)
    have h21 : ¬ (Finsupp.single (2 : Fin 3) 2 = Finsupp.single (1 : Fin 3) 1) := fun h ↦
      absurd (congrArg (fun a : Fin 3 →₀ ℕ ↦ a 2) h) (by simp)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h21)]
    simp only [↓reduceIte]
    norm_num
  have hsupp₁ : Finsupp.single (0 : Fin 3) 1 ∈ (f z₁).support := by
    have hval : f z₁ = X 0 - X 1 + X 2 ^ 2 := by
      dsimp only [f, z₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [hval, hmon, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_sub, X, X, coeff_monomial, coeff_monomial, coeff_monomial]
    have h10 : ¬ (Finsupp.single (1 : Fin 3) 1 = Finsupp.single (0 : Fin 3) 1) :=
      single_fin3_ne (by decide)
    have h20 : ¬ (Finsupp.single (2 : Fin 3) 2 = Finsupp.single (0 : Fin 3) 1) := fun h ↦
      absurd (congrArg (fun a : Fin 3 →₀ ℕ ↦ a 2) h) (by simp)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h20)]
    simp only [↓reduceIte]
    norm_num
  have hle₁ : Finsupp.single (1 : Fin 3) 1 ≼[m] Finsupp.single 0 1 :=
    (hm z₀).2 ▸ m.le_degree hsupp₀
  have hle₂ : Finsupp.single (0 : Fin 3) 1 ≼[m] Finsupp.single 1 1 :=
    (hm z₁).2 ▸ m.le_degree hsupp₁
  exact single_fin3_ne (by decide : (0 : Fin 3) ≠ 1) (m.toSyn.injective (le_antisymm hle₂ hle₁))

/-- The ideal `⟨x + y - z^2, x - y + z^2⟩` in `ℚ[x, y, z]` is `Z`-separating for `Z = {0, 1}` via
the linear combinations `(2 x, 2 y - 2 z^2)` under `lex`. -/
theorem example2_5_isIdealSeparating :
    let Z : Finset (Fin 3) := {0, 1}
    let f : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
      if z.1 = 0 then X 0 + X 1 - X 2 ^ 2 else X 0 - X 1 + X 2 ^ 2
    IsIdealSeparating Z (Ideal.span (Set.range f)) := by
  intro Z f
  let g : Z → MvPolynomial (Fin 3) ℚ := fun z ↦
    if z.1 = 0 then 2 * X 0 else 2 * (X 1 - X 2 ^ 2)
  let m : MonomialOrder (Fin 3) := MonomialOrder.lex
  have hlt : Finsupp.single (2 : Fin 3) 2 ≺[m] Finsupp.single 1 1 := by
    rw [MonomialOrder.lex_lt_iff]; refine ⟨1, fun j hj ↦ ?_, by simp⟩; fin_cases j <;> simp_all
  have hord : IsTupleSeparatingOrder Z g m := by
    intro z; rcases z with ⟨i, hi⟩; fin_cases i
    · have hdeg : m.degree (2 * X 0 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 0 1 := by
        change m.degree (C (2 : ℚ) * X 0) = _
        rw [degree_C_mul_of_ne_zero m (by norm_num), m.degree_X]
      change g ⟨0, hi⟩ ≠ 0 ∧ m.degree (g ⟨0, hi⟩) = Finsupp.single (0 : Fin 3) 1
      have hval : g ⟨0, hi⟩ = 2 * X 0 := rfl
      rw [hval]
      have hne0 : Finsupp.single (0 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
      refine ⟨fun h0 ↦ hne0 ?_, hdeg⟩
      rw [← hdeg, h0, m.degree_zero]
    · have hmon : (X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single 2 2) 1 := by
        rw [X_pow_eq_monomial]
      have hdeg1 := degree_X_sub_monomial_of_lt m hlt
      rw [← hmon] at hdeg1
      have hdeg2 : m.degree (2 * (X 1 - X 2 ^ 2) : MvPolynomial (Fin 3) ℚ) =
          Finsupp.single 1 1 := by
        change m.degree (C (2 : ℚ) * (X 1 - X 2 ^ 2)) = _
        rw [degree_C_mul_of_ne_zero m (by norm_num), hdeg1]
      change g ⟨1, hi⟩ ≠ 0 ∧ m.degree (g ⟨1, hi⟩) = Finsupp.single (1 : Fin 3) 1
      have hval : g ⟨1, hi⟩ = 2 * (X 1 - X 2 ^ 2) := by
        dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      rw [hval]
      have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
      refine ⟨fun h0 ↦ hne1 ?_, hdeg2⟩
      rw [← hdeg2, h0, m.degree_zero]
    · simp [Z] at hi
  have hspan_eq : Ideal.span (Set.range g) = Ideal.span (Set.range f) := by
    let z₀ : Z := ⟨0, by simp [Z]⟩
    let z₁ : Z := ⟨1, by simp [Z]⟩
    have hc : C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 3) ℚ) = 1 := by
      change C (1 / 2 : ℚ) * C (2 : ℚ) = 1; rw [← map_mul]; norm_num
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩; fin_cases i
      · have heq : g ⟨0, hi⟩ = f z₀ + f z₁ := by dsimp [g, f, z₀, z₁]; ring
        exact heq ▸ Ideal.add_mem _ (Ideal.subset_span ⟨z₀, rfl⟩) (Ideal.subset_span ⟨z₁, rfl⟩)
      · have heq : g ⟨1, hi⟩ = f z₀ - f z₁ := by dsimp [g, f, z₀, z₁]; ring
        exact heq ▸ Ideal.sub_mem _ (Ideal.subset_span ⟨z₀, rfl⟩) (Ideal.subset_span ⟨z₁, rfl⟩)
      · simp [Z] at hi
    · rw [Ideal.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩; fin_cases i
      · have heq : f ⟨0, hi⟩ = C (1 / 2 : ℚ) * g z₀ + C (1 / 2 : ℚ) * g z₁ := by
          have hg0 : g z₀ = 2 * X 0 := rfl
          have hg1 : g z₁ = 2 * (X 1 - X 2 ^ 2) := by
            dsimp only [g, z₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
          have hf0 : f ⟨0, hi⟩ = X 0 + X 1 - X 2 ^ 2 := rfl
          rw [hf0, hg0, hg1]; linear_combination -(X 0 + X 1 - X 2 ^ 2) * hc
        exact heq ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z₀, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z₁, rfl⟩))
      · have heq : f ⟨1, hi⟩ = C (1 / 2 : ℚ) * g z₀ - C (1 / 2 : ℚ) * g z₁ := by
          have hg0 : g z₀ = 2 * X 0 := rfl
          have hg1 : g z₁ = 2 * (X 1 - X 2 ^ 2) := by
            dsimp only [g, z₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
          have hf1 : f ⟨1, hi⟩ = X 0 - X 1 + X 2 ^ 2 := by
            dsimp only [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
          rw [hf1, hg0, hg1]; linear_combination -(X 0 - X 1 + X 2 ^ 2) * hc
        exact heq ▸ Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z₀, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z₁, rfl⟩))
      · simp [Z] at hi
  refine ⟨m, ?_⟩
  rw [← hspan_eq]
  exact (isIdealSeparatingOrder_span_of_isTupleSeparatingOrder hord).1

/-- Distinguished variable set `Z = {1, 2}` (`{y, z}`) in `ℚ[x, y, z]`. -/
def ex26Z : Finset (Fin 3) := {1, 2}

/-- Generating tuple `(x^2 - x - y, y^2 - z)` in `ℚ[x, y, z]` indexed by `ex26Z`. -/
noncomputable def ex26F (z : ex26Z) : MvPolynomial (Fin 3) ℚ :=
  if z.1 = 1 then X 0 ^ 2 - X 0 - X 1 else X 1 ^ 2 - X 2

private lemma mem_ex26Z_iff (i : Fin 3) : i ∈ ex26Z ↔ i = 1 ∨ i = 2 := by
  simp [ex26Z]

/-- For `ex26Z = {1, 2}`, the tuple `ex26F = (x^2 - x - y, y^2 - z)` in `ℚ[x, y, z]` is not
coherently `ex26Z`-separating. -/
theorem example2_6_not_isCoherentlySeparating :
    ¬ IsCoherentlySeparating ex26Z ex26F := by
  intro hcoh
  rw [isCoherentlySeparating_iff] at hcoh
  let z₁ : ex26Z := ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩
  let z₂ : ex26Z := ⟨2, (mem_ex26Z_iff 2).2 (Or.inr rfl)⟩
  have hsupp : Finsupp.single (1 : Fin 3) 2 ∈ (ex26F z₂).support := by
    have hval : ex26F z₂ = -(X 2 - monomial (Finsupp.single 1 2) 1) := by
      have h1 : ex26F z₂ = X 1 ^ 2 - X 2 := by
        dsimp only [ex26F, z₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      rw [h1, X_pow_eq_monomial, neg_sub]
    rw [hval, support_neg]
    exact other_mem_support_X_sub_monomial (single_fin3_eq_false (by decide) (by decide))
  have hle12 : Finsupp.single (z₁.1) 1 ≤ Finsupp.single (1 : Fin 3) 2 :=
    Finsupp.single_le_iff.2 (by
      change 1 ≤ (Finsupp.single (1 : Fin 3) 2) 1
      rw [Finsupp.single_eq_same]
      norm_num)
  exact hcoh.2 z₁ z₂ (fun h ↦ absurd (congrArg Subtype.val h) (by decide)) _ hsupp hle12

private def ex26Y0 : ComplVars ex26Z := ⟨0, by simp [ex26Z]⟩

private noncomputable def ex26H1 : MvPolynomial (ComplVars ex26Z) ℚ := X ex26Y0 ^ 2 - X ex26Y0

private noncomputable def ex26H2 : MvPolynomial (ComplVars ex26Z) ℚ := ex26H1 ^ 2

private noncomputable def ex26H (z : ex26Z) : MvPolynomial (ComplVars ex26Z) ℚ :=
  if z.1 = 1 then ex26H1 else ex26H2

private lemma ex26_hsep1 :
    sepPoly ex26Z ex26H ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩ =
      -ex26F ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩ := by
  let z₁ : ex26Z := ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩
  have helim_X : elimRename ex26Z ℚ (X ex26Y0) = (X 0 : MvPolynomial (Fin 3) ℚ) :=
    rename_X Subtype.val ex26Y0
  have hh1 : ex26H z₁ = ex26H1 := by simp only [ex26H, z₁, ↓reduceIte]
  have hf1 : ex26F z₁ = X 0 ^ 2 - X 0 - X 1 := by simp only [ex26F, z₁, ↓reduceIte]
  rw [sepPoly_eq, hh1, hf1, ex26H1, map_sub, map_pow, helim_X]
  have hz1 : (X z₁.1 : MvPolynomial (Fin 3) ℚ) = X 1 := rfl
  rw [hz1, neg_sub, sub_sub_eq_add_sub, add_comm]

private lemma ex26_hsep2 :
    sepPoly ex26Z ex26H ⟨2, (mem_ex26Z_iff 2).2 (Or.inr rfl)⟩ =
      -ex26F ⟨2, (mem_ex26Z_iff 2).2 (Or.inr rfl)⟩ -
        (X 1 + X 0 ^ 2 - X 0) * ex26F ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩ := by
  let z₁ : ex26Z := ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩
  let z₂ : ex26Z := ⟨2, (mem_ex26Z_iff 2).2 (Or.inr rfl)⟩
  have helim_X : elimRename ex26Z ℚ (X ex26Y0) = (X 0 : MvPolynomial (Fin 3) ℚ) :=
    rename_X Subtype.val ex26Y0
  have hh2 : ex26H z₂ = ex26H2 := by
    dsimp only [ex26H, z₂]; rw [ite_eq_right_iff]; intro h; exact absurd h (by decide)
  have hf1 : ex26F z₁ = X 0 ^ 2 - X 0 - X 1 := by simp only [ex26F, z₁, ↓reduceIte]
  have hf2 : ex26F z₂ = X 1 ^ 2 - X 2 := by
    dsimp only [ex26F, z₂]; rw [ite_eq_right_iff]; intro h; exact absurd h (by decide)
  rw [sepPoly_eq, hh2, ex26H2, ex26H1, hf1, hf2, map_pow, map_sub, map_pow, helim_X]
  have hz2 : (X z₂.1 : MvPolynomial (Fin 3) ℚ) = X 2 := rfl
  rw [hz2, add_sub_assoc (X 1), add_comm (X 1), ← sq_sub_sq, neg_sub, sub_sub_sub_cancel_right]

private lemma ex26_span_eq :
    Ideal.span (sepSet ex26Z ex26H) = Ideal.span (Set.range ex26F) := by
  let z₁ : ex26Z := ⟨1, (mem_ex26Z_iff 1).2 (Or.inl rfl)⟩
  let z₂ : ex26Z := ⟨2, (mem_ex26Z_iff 2).2 (Or.inr rfl)⟩
  let I₁ : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (sepSet ex26Z ex26H)
  let I₂ : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (Set.range ex26F)
  change I₁ = I₂
  have hf1_mem : ex26F z₁ ∈ I₂ := Ideal.subset_span ⟨z₁, rfl⟩
  have hf2_mem : ex26F z₂ ∈ I₂ := Ideal.subset_span ⟨z₂, rfl⟩
  have hs1_mem : sepPoly ex26Z ex26H z₁ ∈ I₁ := Ideal.subset_span ⟨z₁, rfl⟩
  have hs2_mem : sepPoly ex26Z ex26H z₂ ∈ I₁ := Ideal.subset_span ⟨z₂, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩
    change sepPoly ex26Z ex26H ⟨i, hi⟩ ∈ I₂
    rcases (mem_ex26Z_iff i).1 hi with rfl | rfl
    · have h1 : sepPoly ex26Z ex26H ⟨1, hi⟩ = -ex26F z₁ := ex26_hsep1
      rw [h1]; exact neg_mem hf1_mem
    · have h2 : sepPoly ex26Z ex26H ⟨2, hi⟩ = -ex26F z₂ - (X 1 + X 0 ^ 2 - X 0) * ex26F z₁ :=
        ex26_hsep2
      rw [h2]; exact I₂.sub_mem (neg_mem hf2_mem) (I₂.mul_mem_left _ hf1_mem)
  · rw [Ideal.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩
    change ex26F ⟨i, hi⟩ ∈ I₁
    rcases (mem_ex26Z_iff i).1 hi with rfl | rfl
    · have h1 : ex26F ⟨1, hi⟩ = -sepPoly ex26Z ex26H z₁ := by rw [ex26_hsep1, neg_neg]
      rw [h1]; exact neg_mem hs1_mem
    · have h2 : ex26F ⟨2, hi⟩ =
          -sepPoly ex26Z ex26H z₂ + (X 1 + X 0 ^ 2 - X 0) * sepPoly ex26Z ex26H z₁ := by
        rw [ex26_hsep1, ex26_hsep2, neg_sub, sub_add, mul_neg, sub_neg_eq_add,
          sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, neg_neg]
      rw [h2]; exact I₁.add_mem (neg_mem hs2_mem) (I₁.mul_mem_left _ hs1_mem)

/-- Every elimination ordering for `ex26Z = {1, 2}` belongs to
`sepOrders ex26Z (Ideal.span (Set.range ex26F))`. -/
theorem example2_6_isEliminationOrder_mem_sepOrders :
    ∀ m : MonomialOrder (Fin 3),
      IsEliminationOrder ex26Z m → m ∈ sepOrders ex26Z (Ideal.span (Set.range ex26F)) :=
  fun m hm ↦
    mem_sepOrders_of_exists_sepSet (Z := ex26Z) (I := Ideal.span (Set.range ex26F)) (m := m)
      ⟨ex26H, ex26_span_eq⟩ hm

end Examples

end Papers.arxiv_2110_05385
