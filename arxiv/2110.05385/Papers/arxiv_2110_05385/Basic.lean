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

public import PaperLib.RingTheory.Groebner.BlockElimination
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import TauCeti.RingTheory.MvPolynomial.Ideal

import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# Foundational Carriers and Elimination Gröbner Bridges

This module establishes the shared polynomial-ring, variable-partition, restriction-order,
block-elimination, and separated-basis infrastructure used across the formalization of Kreuzer,
Long, and Robbiano, *Restricted Gröbner fans and re-embeddings of affine algebras*
(`arXiv:2110.05385v3`, Sections 2–7).

## Main declarations

- `mem_idealOfVars_iff`, `X_mem_idealOfVars`: helper characterizations for the canonical
  homogeneous maximal ideal `MvPolynomial.idealOfVars σ R` ($\mathfrak{M} = \langle X \rangle$)
  via `MvPolynomial.ker_constantCoeff`.
- `ComplVars`, `partitionEquiv`, `elimRename`, `elimIdeal`: the canonical partition
  $X = Z \sqcup Y$ for `Z : Finset σ`, the subring inclusion $\widehat{P} = K[Y] \hookrightarrow P$,
  and the elimination ideal $I \cap \widehat{P}$.
- `restrictOrder`, `IsEliminationOrder`, `blockElimOrder`: restriction of a monomial order along
  an injective variable embedding and construction of block elimination orders via
  `MonomialOrder.sumLex`.
- `sepSubstHom`, `sepPoly`, `sepSet`, `isReducedGroebnerBasis_sepSet`,
  `isReducedGroebnerBasis_sepSet_union`: canonical elimination substitution and reduced Gröbner
  basis characterization for ideals containing $\{z - h_z \mid z \in Z\}$.

## Source correspondence

- Standing notation in `main.tex` (``
  and ``, lines 387–398, 921–938):
  `MvPolynomial.idealOfVars`, `ComplVars`, `partitionEquiv`, `elimRename`, `elimIdeal`,
  `restrictOrder`, `IsEliminationOrder`, `blockElimOrder`, `isReducedGroebnerBasis_sepSet_union`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### 1. Homogeneous maximal ideal $\mathfrak{M} = \langle X \rangle$ (`idealOfVars`) -/

section IdealOfVars

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial belongs to `idealOfVars σ R` if and only if its constant term is zero. -/
theorem mem_idealOfVars_iff {f : MvPolynomial σ R} :
    f ∈ idealOfVars σ R ↔ f.constantCoeff = 0 := by
  rw [← ker_constantCoeff, RingHom.mem_ker]

/-- A polynomial belongs to `idealOfVars σ R` if and only if `0` is not in its support. -/
theorem zero_notMem_support_iff_mem_idealOfVars {f : MvPolynomial σ R} :
    (0 : σ →₀ ℕ) ∉ f.support ↔ f ∈ idealOfVars σ R := by
  rw [mem_idealOfVars_iff, notMem_support_iff]
  rfl

/-- Every indeterminate `X i` belongs to `idealOfVars σ R`. -/
theorem X_mem_idealOfVars (i : σ) : (X i : MvPolynomial σ R) ∈ idealOfVars σ R :=
  Ideal.subset_span ⟨i, rfl⟩

end IdealOfVars

/-! ### 2. Variable partition $X = Z \sqcup Y$ and elimination subring $\widehat{P} = K[Y]$ -/

section VariablePartition

variable {σ : Type*} (Z : Finset σ)

/-- The subtype of remaining indeterminates $Y = \sigma \setminus Z$. -/
abbrev ComplVars : Type _ := {x : σ // x ∉ Z}

/-- Coercion from `ComplVars Z` to `σ` is injective. -/
theorem complVars_val_injective : Function.Injective (Subtype.val : ComplVars Z → σ) :=
  Subtype.val_injective

/-- Canonical equivalence $Z \oplus Y \simeq \sigma$ splitting variables into `Z` and `ComplVars Z`.
-/
noncomputable def partitionEquiv : Z ⊕ ComplVars Z ≃ σ := by
  classical
  exact Equiv.Set.sumCompl (Z : Set σ)

/-- The canonical $R$-algebra inclusion $\widehat{P} = R[Y] \hookrightarrow P = R[X]$. -/
noncomputable def elimRename (R : Type*) [CommSemiring R] :
    MvPolynomial (ComplVars Z) R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.rename (Subtype.val : ComplVars Z → σ)

/-- The elimination subring inclusion `elimRename Z R` is injective. -/
theorem elimRename_injective (R : Type*) [CommSemiring R] :
    Function.Injective (elimRename Z R) :=
  MvPolynomial.rename_injective _ (complVars_val_injective Z)

/-- A polynomial in `MvPolynomial σ R` lies in the range of `elimRename Z R` if and only if no
monomial in its support involves any variable from `Z`. -/
theorem mem_range_elimRename_iff {R : Type*} [CommSemiring R] {f : MvPolynomial σ R} :
    f ∈ Set.range (elimRename Z R) ↔ ∀ c ∈ f.support, ∀ z : Z, c z.1 = 0 := by
  classical
  have hinj := complVars_val_injective Z
  constructor
  · rintro ⟨g, rfl⟩ c hc z
    rw [elimRename, support_rename_of_injective hinj, Finset.mem_image] at hc
    obtain ⟨a, _, rfl⟩ := hc
    have hnot : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
      rintro ⟨y, hy⟩
      exact y.2 (hy ▸ z.2)
    exact Finsupp.mapDomain_of_notMem_range a z.1 hnot
  · intro hsupp
    refine ⟨∑ c ∈ f.support, monomial (c.comapDomain (Subtype.val : ComplVars Z → σ) hinj.injOn)
      (f.coeff c), ?_⟩
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [elimRename, rename_monomial]
    refine congrArg (fun d ↦ monomial d (f.coeff c)) ?_
    ext x
    by_cases hx : x ∈ Z
    · have hnot : x ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
        rintro ⟨y, rfl⟩
        exact y.2 hx
      rw [Finsupp.mapDomain_of_notMem_range _ x hnot, hsupp c hc ⟨x, hx⟩]
    · have hx' : (⟨x, hx⟩ : ComplVars Z).1 = x := rfl
      rw [← hx', Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn
        (Set.mem_univ (⟨x, hx⟩ : ComplVars Z)), Finsupp.comapDomain_apply]

/-- The elimination ideal $I \cap \widehat{P}$ in $\widehat{P} = R[Y]$. -/
noncomputable def elimIdeal {R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial (ComplVars Z) R) :=
  I.comap (elimRename Z R : MvPolynomial (ComplVars Z) R →+* MvPolynomial σ R)

/-- Membership in `elimIdeal Z I` is membership of the renamed polynomial in `I`. -/
@[simp]
theorem mem_elimIdeal_iff {R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial σ R)}
    {g : MvPolynomial (ComplVars Z) R} :
    g ∈ elimIdeal Z I ↔ elimRename Z R g ∈ I :=
  Iff.rfl

end VariablePartition

/-! ### 3. Restriction of monomial orders and block elimination orders -/

section MonomialOrderRestriction

/-- Restrict a monomial order `m` on `σ` along an injective variable map `e : τ → σ`. -/
noncomputable def restrictOrder {σ τ : Type*} (m : MonomialOrder σ) {e : τ → σ}
    (he : Function.Injective e) : MonomialOrder τ := by
  let f : (τ →₀ ℕ) →+ m.syn :=
    m.toSyn.toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom e)
  exact
    { syn := AddMonoidHom.mrange f
      isOrderedAddMonoid_syn :=
        { add_le_add_left := fun a b h c ↦
            add_le_add_left (α := m.syn) h c.1 }
      toSyn :=
        { toFun := fun a ↦ ⟨f a, ⟨a, rfl⟩⟩
          invFun := fun x ↦ (m.toSyn.symm x.1).comapDomain e he.injOn
          left_inv := fun a ↦ by
            change Finsupp.comapDomain e
              (m.toSyn.symm (m.toSyn (Finsupp.mapDomain e a))) he.injOn = a
            rw [AddEquiv.symm_apply_apply, Finsupp.comapDomain_mapDomain e he a]
          right_inv := fun x ↦ by
            rcases x with ⟨_, ⟨a, rfl⟩⟩
            ext
            change m.toSyn (Finsupp.mapDomain e
              (Finsupp.comapDomain e
                (m.toSyn.symm (m.toSyn (Finsupp.mapDomain e a))) he.injOn)) =
              m.toSyn (Finsupp.mapDomain e a)
            rw [AddEquiv.symm_apply_apply, Finsupp.comapDomain_mapDomain e he a]
          map_add' := fun a b ↦ Subtype.ext (map_add f a b) }
      toSyn_monotone := fun a b hab ↦
        m.toSyn_monotone (Finsupp.mapDomain_mono hab) }

/-- Weak comparison in `restrictOrder m he` agrees with `m` after mapping exponents along `e`. -/
@[simp]
theorem restrictOrder_le_iff {σ τ : Type*} (m : MonomialOrder σ) {e : τ → σ}
    (he : Function.Injective e) {a b : τ →₀ ℕ} :
    a ≼[restrictOrder m he] b ↔ a.mapDomain e ≼[m] b.mapDomain e :=
  Iff.rfl

/-- Strict comparison in `restrictOrder m he` agrees with `m` after mapping exponents along `e`. -/
@[simp]
theorem restrictOrder_lt_iff {σ τ : Type*} (m : MonomialOrder σ) {e : τ → σ}
    (he : Function.Injective e) {a b : τ →₀ ℕ} :
    a ≺[restrictOrder m he] b ↔ a.mapDomain e ≺[m] b.mapDomain e :=
  Iff.rfl

/-- Leading exponent of `rename e g` under `m` is the image of the leading exponent of `g` under
`restrictOrder m he`. -/
theorem degree_rename_restrictOrder {σ τ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    {e : τ → σ} (he : Function.Injective e) (g : MvPolynomial τ R) :
    m.degree (rename e g) = ((restrictOrder m he).degree g).mapDomain e :=
  m.degree_rename (fun _ _ ↦ restrictOrder_le_iff m he) g

/-- Leading coefficient of `rename e g` under `m` equals that of `g` under `restrictOrder m he`. -/
theorem leadingCoeff_rename_restrictOrder {σ τ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    {e : τ → σ} (he : Function.Injective e) (g : MvPolynomial τ R) :
    m.leadingCoeff (rename e g) = (restrictOrder m he).leadingCoeff g :=
  m.leadingCoeff_rename (fun _ _ ↦ restrictOrder_le_iff m he) g

/-- Leading term of `rename e g` under `m` is `rename e` of the leading term of `g` under
`restrictOrder m he`. -/
theorem leadingTerm_rename_restrictOrder {σ τ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    {e : τ → σ} (he : Function.Injective e) (g : MvPolynomial τ R) :
    m.leadingTerm (rename e g) = rename e ((restrictOrder m he).leadingTerm g) :=
  m.leadingTerm_rename (fun _ _ ↦ restrictOrder_le_iff m he) g

/-- A monomial order `m` on `σ` is an elimination ordering for `Z : Finset σ` if every monomial
below a monomial supported outside `Z` is also supported outside `Z`. -/
def IsEliminationOrder {σ : Type*} (Z : Finset σ) (m : MonomialOrder σ) : Prop :=
  ∀ a b : σ →₀ ℕ, a ≼[m] b → (∀ z : Z, b z.1 = 0) → ∀ z : Z, a z.1 = 0

/-- Under an elimination ordering for `Z`, every variable `z ∈ Z` strictly dominates every
monomial supported outside `Z`. -/
theorem IsEliminationOrder.single_var_gt_of_compl {σ : Type*} {Z : Finset σ}
    {m : MonomialOrder σ} (hm : IsEliminationOrder Z m) (z : Z) {b : σ →₀ ℕ}
    (hb : ∀ w : Z, b w.1 = 0) : b ≺[m] Finsupp.single z.1 1 := by
  by_contra hle
  rw [not_lt] at hle
  have hz := hm (Finsupp.single z.1 1) b hle hb z
  simp at hz

/-- Under an elimination ordering for `Z`, `X z - elimRename Z R h` has leading exponent
`Finsupp.single z 1`. -/
theorem IsEliminationOrder.degree_X_sub_elimRename {σ R : Type*} [CommRing R] [Nontrivial R]
    {Z : Finset σ} {m : MonomialOrder σ} (hm : IsEliminationOrder Z m) (z : Z)
    (h : MvPolynomial (ComplVars Z) R) :
    m.degree (X z.1 - elimRename Z R h) = Finsupp.single z.1 1 := by
  classical
  have hsingle : (X z.1 : MvPolynomial σ R) = monomial (Finsupp.single z.1 1) 1 := rfl
  have hlt : ∀ b ∈ (elimRename Z R h).support, b ≺[m] Finsupp.single z.1 1 := fun b hb ↦
    hm.single_var_gt_of_compl z ((mem_range_elimRename_iff Z).1 ⟨h, rfl⟩ b hb)
  have hne : X z.1 - elimRename Z R h ≠ 0 := by
    intro h0
    have hcoeff : (X z.1 - elimRename Z R h).coeff (Finsupp.single z.1 1) = 0 := by simp [h0]
    rw [coeff_sub, hsingle, coeff_monomial] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have hnot : Finsupp.single z.1 1 ∉ (elimRename Z R h).support := fun hmem ↦
      (hlt _ hmem).ne rfl
    rw [notMem_support_iff.1 hnot, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun b hb ↦ ?_) (m.le_degree ?_))
  · rcases Finset.mem_union.1 (support_sub σ _ _ hb) with hb1 | hb2
    · rw [hsingle] at hb1
      rw [Finset.mem_singleton.1 (support_monomial_subset hb1)]
    · exact (hlt b hb2).le
  · rw [mem_support_iff, coeff_sub, hsingle, coeff_monomial]
    simp only [↓reduceIte]
    have hnot : Finsupp.single z.1 1 ∉ (elimRename Z R h).support := fun hmem ↦
      (hlt _ hmem).ne rfl
    rw [notMem_support_iff.1 hnot, sub_zero]
    exact one_ne_zero

/-- Block elimination monomial order on `σ` comparing `Z`-variables via `mZ` first and breaking
ties on `ComplVars Z` via `mY`. -/
noncomputable def blockElimOrder {σ : Type*} (Z : Finset σ) (mZ : MonomialOrder Z)
    (mY : MonomialOrder (ComplVars Z)) : MonomialOrder σ :=
  MonomialOrder.comapEquiv (mZ.sumLex mY) (partitionEquiv Z).symm

/-- `blockElimOrder Z mZ mY` is an elimination ordering for `Z`. -/
theorem isEliminationOrder_blockElimOrder {σ : Type*} (Z : Finset σ) (mZ : MonomialOrder Z)
    (mY : MonomialOrder (ComplVars Z)) :
    IsEliminationOrder Z (blockElimOrder Z mZ mY) := by
  intro a b hab hb z
  have hsub : ↑(b.mapDomain (partitionEquiv Z).symm).support ⊆
      Set.range (Sum.inr : ComplVars Z → Z ⊕ ComplVars Z) := by
    intro x hx
    rcases x with w | y
    · exfalso
      have h0 : (b.mapDomain (partitionEquiv Z).symm) (Sum.inl w) = 0 := by
        rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
        exact hb w
      exact Finsupp.mem_support_iff.1 hx h0
    · exact ⟨y, rfl⟩
  have ha := MonomialOrder.coe_support_subset_range_inr_of_sumLex_le
    ((MonomialOrder.comapEquiv_le_iff _ _).1 hab) hsub
  by_contra hne
  have hmem : Sum.inl z ∈ (a.mapDomain (partitionEquiv Z).symm).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
    exact hne
  obtain ⟨y, hy⟩ := ha hmem
  exact Sum.inr_ne_inl hy

/-- Restricting `blockElimOrder Z mZ mY` to `ComplVars Z` recovers `mY`. -/
theorem restrictOrder_blockElimOrder_le_iff {σ : Type*} (Z : Finset σ) (mZ : MonomialOrder Z)
    (mY : MonomialOrder (ComplVars Z)) (a b : ComplVars Z →₀ ℕ) :
    a ≼[restrictOrder (blockElimOrder Z mZ mY) (complVars_val_injective Z)] b ↔ a ≼[mY] b := by
  rw [restrictOrder_le_iff, blockElimOrder, MonomialOrder.comapEquiv_le_iff]
  have hmap (c : ComplVars Z →₀ ℕ) :
      (c.mapDomain (Subtype.val : ComplVars Z → σ)).mapDomain (partitionEquiv Z).symm =
        c.mapDomain Sum.inr := by
    ext x
    rcases x with z | y
    · rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      have hvalZ : (partitionEquiv Z) (Sum.inl z) = z.1 := rfl
      have hnot1 : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
        rintro ⟨y, hy⟩
        exact y.2 (hy ▸ z.2)
      have hnot2 : (Sum.inl z : Z ⊕ ComplVars Z) ∉ Set.range Sum.inr := by
        rintro ⟨_, h⟩
        exact Sum.inr_ne_inl h
      rw [hvalZ, Finsupp.mapDomain_of_notMem_range c z.1 hnot1,
        Finsupp.mapDomain_of_notMem_range c (Sum.inl z) hnot2]
    · rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      have hvalY : (partitionEquiv Z) (Sum.inr y) = y.1 := rfl
      rw [hvalY,
        Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) (complVars_val_injective Z).injOn
          (Set.mem_univ y),
        Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Sum.inr_injective.injOn
          (Set.mem_univ y)]
  rw [hmap a, hmap b, MonomialOrder.mapDomain_inr_sumLex_le_iff]

/-- The elimination theorem specialized to `blockElimOrder Z mZ mY`: if `G` is a Gröbner basis of
`I` with respect to `blockElimOrder Z mZ mY`, then `elimRename Z R ⁻¹' G` is an `mY`-Gröbner basis
of `elimIdeal Z I`. -/
theorem isGroebnerBasis_comap_blockElimOrder {σ R : Type*} [CommSemiring R] {Z : Finset σ}
    {mZ : MonomialOrder Z} {mY : MonomialOrder (ComplVars Z)} {G : Set (MvPolynomial σ R)}
    {I : Ideal (MvPolynomial σ R)}
    (hG : (blockElimOrder Z mZ mY).IsGroebnerBasis G I) :
    mY.IsGroebnerBasis (elimRename Z R ⁻¹' G) (elimIdeal Z I) := by
  have hinj := complVars_val_injective Z
  have h1 := hG.comap_rename
    (m' := restrictOrder (blockElimOrder Z mZ mY) hinj)
    (e := (Subtype.val : ComplVars Z → σ))
    (fun _ _ ↦ restrictOrder_le_iff _ _)
    (fun a b hab hb ↦ by
      intro x hx
      by_cases hxZ : x ∈ Z
      · have hb0 : ∀ z : Z, b z.1 = 0 := fun z ↦ by
          by_contra hne
          obtain ⟨y, hy⟩ := hb (Finsupp.mem_support_iff.2 hne)
          exact y.2 (hy ▸ z.2)
        exact absurd (isEliminationOrder_blockElimOrder Z mZ mY a b hab hb0 ⟨x, hxZ⟩)
          (Finsupp.mem_support_iff.1 hx)
      · exact ⟨⟨x, hxZ⟩, rfl⟩)
  refine @MonomialOrder.IsGroebnerBasis.mk (ComplVars Z) R mY ‹CommSemiring R› _ _ h1.subset ?_
  have heq : mY.leadingTerm (R := R) =
      (restrictOrder (blockElimOrder Z mZ mY) hinj).leadingTerm (R := R) := by
    ext p
    have hd : mY.degree p =
        (restrictOrder (blockElimOrder Z mZ mY) hinj).degree p := by
      apply mY.toSyn.injective
      refine le_antisymm ?_ ?_
      · rw [mY.degree_le_iff]
        intro c hc
        exact (restrictOrder_blockElimOrder_le_iff Z mZ mY _ _).1
          ((restrictOrder _ _).le_degree hc)
      · rw [← restrictOrder_blockElimOrder_le_iff Z mZ mY]
        rw [(restrictOrder _ _).degree_le_iff]
        intro c hc
        exact (restrictOrder_blockElimOrder_le_iff Z mZ mY _ _).2 (mY.le_degree hc)
    rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, hd, MonomialOrder.leadingCoeff,
      MonomialOrder.leadingCoeff, hd]
  simpa only [heq] using h1.span_leadingTerm_image

end MonomialOrderRestriction

/-! ### 4. Separated Gröbner bases `{z - h_z} ∪ G_Y` -/

section SeparatedBasis

variable {σ K : Type*} [Field K] (Z : Finset σ)

/-- The canonical $K$-algebra retraction $P \toₐ[K] \widehat{P}$ sending $z \mapsto h_z$ for
$z \in Z$ and $y \mapsto y$ for $y \in Y$. -/
noncomputable def sepSubstHom (h : Z → MvPolynomial (ComplVars Z) K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial (ComplVars Z) K := by
  classical
  exact MvPolynomial.aeval fun x ↦
    if hx : x ∈ Z then h ⟨x, hx⟩ else X ⟨x, hx⟩

/-- Evaluating `sepSubstHom Z h` on `X z` for `z : Z` yields `h z`. -/
@[simp]
theorem sepSubstHom_X_of_mem (h : Z → MvPolynomial (ComplVars Z) K) (z : Z) :
    sepSubstHom Z h (X z.1) = h z := by
  classical
  simp [sepSubstHom, z.2]

/-- Evaluating `sepSubstHom Z h` on `X y.1` for `y : ComplVars Z` yields `X y`. -/
@[simp]
theorem sepSubstHom_X_of_notMem (h : Z → MvPolynomial (ComplVars Z) K) (y : ComplVars Z) :
    sepSubstHom Z h (X y.1) = X y := by
  classical
  simp [sepSubstHom, y.2]

/-- `sepSubstHom Z h` is a left inverse to `elimRename Z K`. -/
@[simp]
theorem sepSubstHom_elimRename (h : Z → MvPolynomial (ComplVars Z) K)
    (g : MvPolynomial (ComplVars Z) K) :
    sepSubstHom Z h (elimRename Z K g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [elimRename]
  | add p q hp hq => simp [hp, hq]
  | mul_X p y hp =>
    rw [elimRename, map_mul, rename_X, map_mul, ← elimRename, hp, sepSubstHom_X_of_notMem]

/-- The separated polynomial $z - h_z$ in `MvPolynomial σ K` for `z : Z`. -/
noncomputable def sepPoly (h : Z → MvPolynomial (ComplVars Z) K) (z : Z) : MvPolynomial σ K :=
  X z.1 - elimRename Z K (h z)

/-- The set $\{z - h_z \mid z \in Z\}$ of separated polynomials. -/
noncomputable def sepSet (h : Z → MvPolynomial (ComplVars Z) K) : Set (MvPolynomial σ K) :=
  Set.range (sepPoly Z h)

/-- Every polynomial `f : MvPolynomial σ K` differs from `elimRename Z K (sepSubstHom Z h f)` by an
element of `Ideal.span (sepSet Z h)`. -/
theorem sub_elimRename_sepSubstHom_mem_span (h : Z → MvPolynomial (ComplVars Z) K)
    (f : MvPolynomial σ K) :
    f - elimRename Z K (sepSubstHom Z h f) ∈ Ideal.span (sepSet Z h) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [elimRename]
  | add p q hp hq =>
    have heq : (p + q) - elimRename Z K (sepSubstHom Z h (p + q)) =
        (p - elimRename Z K (sepSubstHom Z h p)) + (q - elimRename Z K (sepSubstHom Z h q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | mul_X p x hp =>
    by_cases hx : x ∈ Z
    · set z : Z := ⟨x, hx⟩
      have hX : sepSubstHom Z h (X x) = h z := sepSubstHom_X_of_mem Z h z
      have heq : p * X x - elimRename Z K (sepSubstHom Z h (p * X x)) =
          (p - elimRename Z K (sepSubstHom Z h p)) * X x +
            elimRename Z K (sepSubstHom Z h p) * sepPoly Z h z := by
        rw [map_mul, map_mul, hX, sepPoly]
        ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z, rfl⟩))
    · set y : ComplVars Z := ⟨x, hx⟩
      have hX : sepSubstHom Z h (X x) = X y := sepSubstHom_X_of_notMem Z h y
      have heq : p * X x - elimRename Z K (sepSubstHom Z h (p * X x)) =
          (p - elimRename Z K (sepSubstHom Z h p)) * X x := by
        rw [map_mul, map_mul, hX, elimRename, rename_X]
        ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ hp

/-- If `m` gives each `sepPoly Z h z` leading exponent `Finsupp.single z 1`, then `sepSet Z h` is
the reduced `m`-Gröbner basis of `Ideal.span (sepSet Z h)`. -/
theorem isReducedGroebnerBasis_sepSet {m : MonomialOrder σ}
    {h : Z → MvPolynomial (ComplVars Z) K}
    (hdeg : ∀ z : Z, m.degree (sepPoly Z h z) = Finsupp.single z.1 1) :
    m.IsReducedGroebnerBasis (sepSet Z h) (Ideal.span (sepSet Z h)) := by
  classical
  have hmonic : ∀ z : Z, m.Monic (sepPoly Z h z) := by
    intro z
    rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg z, sepPoly, coeff_sub, X,
      coeff_monomial]
    simp only [↓reduceIte]
    have h0 : (elimRename Z K (h z)).coeff (Finsupp.single z.1 1) = 0 := by
      by_contra hne
      have hz := (mem_range_elimRename_iff Z).1 ⟨h z, rfl⟩
        (Finsupp.single z.1 1) (mem_support_iff.2 hne) z
      simp at hz
    rw [h0, sub_zero]
  have hgb : m.IsGroebnerBasis (sepSet Z h) (Ideal.span (sepSet Z h)) := by
    apply MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
    · rintro _ ⟨z, rfl⟩ _
      rw [(hmonic z).leadingCoeff_eq_one]
      exact isUnit_one
    · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
      rw [hdeg z₁, hdeg z₂, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hx1 hx2
      split_ifs at hx1 hx2 with h1 h2
      · exact hne (congrArg (sepPoly Z h) (Subtype.ext (h1.trans h2.symm)))
      · exact hx2 rfl
      · exact hx1 rfl
      · exact hx1 rfl
  refine ⟨hgb, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hmonic z).ne_zero
  · rintro _ ⟨z, rfl⟩
    exact hmonic z
  · rintro _ ⟨z, rfl⟩ c hc _ ⟨w, rfl⟩ hne hle
    rw [hdeg w] at hle
    have hcw : 1 ≤ c w.1 := Finsupp.single_le_iff.1 hle
    rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hcX | hch
    · have hc_eq : c = Finsupp.single z.1 1 := Finset.mem_singleton.1 (support_monomial_subset hcX)
      rw [hc_eq, Finsupp.single_apply] at hcw
      split_ifs at hcw with hzw
      · exact hne (congrArg (sepPoly Z h) (Subtype.ext hzw.symm))
      · omega
    · have hc0 := (mem_range_elimRename_iff Z).1 ⟨h z, rfl⟩ c hch w
      omega

/-- Structure theorem for separated reduced Gröbner bases: if `I ⊆ idealOfVars σ K`,
`sepSet Z h ⊆ I`, `m.degree (sepPoly Z h z) = Finsupp.single z 1` for all `z : Z`, `GY` is a
reduced `(restrictOrder m (complVars_val_injective Z))`-Gröbner basis of `elimIdeal Z I`, and each
`h z` is reduced modulo `GY`, then `sepSet Z h ∪ elimRename Z K '' GY` is the reduced `m`-Gröbner
basis of `I`. -/
theorem isReducedGroebnerBasis_sepSet_union {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} (hIM : I ≤ idealOfVars σ K)
    {h : Z → MvPolynomial (ComplVars Z) K} (hsub : sepSet Z h ⊆ I)
    (hdeg : ∀ z : Z, m.degree (sepPoly Z h z) = Finsupp.single z.1 1)
    {GY : Set (MvPolynomial (ComplVars Z) K)}
    (hGY : (restrictOrder m (complVars_val_injective Z)).IsReducedGroebnerBasis GY (elimIdeal Z I))
    (hred : ∀ (z : Z) (c : ComplVars Z →₀ ℕ), c ∈ (h z).support → ∀ q' ∈ GY,
      ¬ (restrictOrder m (complVars_val_injective Z)).degree q' ≤ c) :
    m.IsReducedGroebnerBasis (sepSet Z h ∪ elimRename Z K '' GY) I := by
  classical
  have hinj := complVars_val_injective Z
  have hsepRed := isReducedGroebnerBasis_sepSet Z hdeg
  have hGsub : sepSet Z h ∪ elimRename Z K '' GY ⊆ I := by
    rintro g (hg | ⟨g', hg', rfl⟩)
    · exact hsub hg
    · exact hGY.isGroebnerBasis.subset hg'
  have hunit : ∀ g ∈ sepSet Z h ∪ elimRename Z K '' GY, g ≠ 0 → IsUnit (m.leadingCoeff g) := by
    intro g _ hg0
    exact m.isUnit_leadingCoeff.2 hg0
  have hgb : m.IsGroebnerBasis (sepSet Z h ∪ elimRename Z K '' GY) I := by
    rw [MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree hunit]
    refine ⟨hGsub, fun f hf hf0 ↦ ?_⟩
    by_cases hZ : ∃ z : Z, Finsupp.single z.1 1 ≤ m.degree f
    · obtain ⟨z, hz⟩ := hZ
      refine ⟨sepPoly Z h z, Or.inl ⟨z, rfl⟩, (hsepRed.ne_zero _ ⟨z, rfl⟩), ?_⟩
      rwa [hdeg z]
    · push Not at hZ
      have hd0 : ∀ z : Z, (m.degree f) z.1 = 0 := fun z ↦ by
        have hnot := hZ z
        rw [Finsupp.single_le_iff] at hnot
        omega
      let fY : MvPolynomial (ComplVars Z) K := sepSubstHom Z h f
      have hfY_mem : fY ∈ elimIdeal Z I := by
        rw [mem_elimIdeal_iff]
        have hdiff := Ideal.span_le.2 hsub (sub_elimRename_sepSubstHom_mem_span Z h f)
        have hsub2 := I.sub_mem hf hdiff
        rwa [sub_sub_cancel] at hsub2
      have hterm_le :
          ∀ a : σ →₀ ℕ, ∀ b ∈ (elimRename Z K (sepSubstHom Z h (monomial a 1))).support,
            b ≼[m] a := by
        intro a
        induction a using Finsupp.induction with
        | zero =>
          intro b hb
          have hb1 : b ∈ (1 : MvPolynomial σ K).support := by
            simpa [elimRename] using hb
          rw [support_one, Finset.mem_singleton] at hb1
          subst hb1
          exact le_rfl
        | single_add x k a' _ hk ih =>
          intro b hb
          have hmon : monomial (Finsupp.single x k + a') (1 : K) =
              (X x) ^ k * monomial a' 1 := by
            rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
          rw [hmon, map_mul, map_pow, map_mul, map_pow] at hb
          obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hb)
          have hb₂_le : b₂ ≼[m] a' := ih b₂ hb₂
          have hb₁_le : b₁ ≼[m] Finsupp.single x k := by
            by_cases hx : x ∈ Z
            · set z : Z := ⟨x, hx⟩
              have hX : sepSubstHom Z h (X x) = h z := sepSubstHom_X_of_mem Z h z
              rw [hX] at hb₁
              have hle1 : b₁ ≼[m] m.degree ((elimRename Z K (h z)) ^ k) := m.le_degree hb₁
              have hdeg_hz : m.degree (elimRename Z K (h z)) ≼[m] Finsupp.single z.1 1 := by
                by_cases hhz : elimRename Z K (h z) = 0
                · simp [hhz]
                · have hsupp := m.degree_mem_support hhz
                  have hlt_z : m.degree (elimRename Z K (h z)) ≺[m] Finsupp.single z.1 1 := by
                    by_contra hge
                    rw [not_lt] at hge
                    have hsep_deg : m.degree (X z.1 - elimRename Z K (h z)) =
                        Finsupp.single z.1 1 := hdeg z
                    have hle_sep : m.degree (elimRename Z K (h z)) ≼[m]
                        Finsupp.single z.1 1 := by
                      have heq_sub : elimRename Z K (h z) =
                          X z.1 - (X z.1 - elimRename Z K (h z)) := by ring
                      rw [heq_sub, sub_eq_add_neg]
                      refine m.degree_add_le.trans (max_le ?_ ?_)
                      · rw [m.degree_X]
                      · rw [m.degree_neg, hsep_deg]
                    have heq_deg : m.degree (elimRename Z K (h z)) = Finsupp.single z.1 1 :=
                      m.toSyn.injective (le_antisymm hle_sep hge)
                    have hz_supp : (m.degree (elimRename Z K (h z))) z.1 = 0 :=
                      (mem_range_elimRename_iff Z).1 ⟨h z, rfl⟩ _ hsupp z
                    rw [heq_deg, Finsupp.single_eq_same] at hz_supp
                    exact one_ne_zero hz_supp
                  exact hlt_z.le
              have hpow : m.degree ((elimRename Z K (h z)) ^ k) ≼[m]
                  k • Finsupp.single z.1 1 := by
                calc m.toSyn (m.degree ((elimRename Z K (h z)) ^ k))
                    ≤ m.toSyn (k • m.degree (elimRename Z K (h z))) := m.degree_pow_le k
                  _ = k • m.toSyn (m.degree (elimRename Z K (h z))) := map_nsmul _ _ _
                  _ ≤ k • m.toSyn (Finsupp.single z.1 1) := nsmul_le_nsmul_right hdeg_hz k
                  _ = m.toSyn (k • Finsupp.single z.1 1) := (map_nsmul _ _ _).symm
              rw [Finsupp.smul_single, smul_eq_mul, mul_one] at hpow
              exact hle1.trans hpow
            · set y : ComplVars Z := ⟨x, hx⟩
              have hX : sepSubstHom Z h (X x) = X y := sepSubstHom_X_of_notMem Z h y
              rw [hX, elimRename, rename_X, X_pow_eq_monomial, support_monomial] at hb₁
              split_ifs at hb₁ with h1
              · exact absurd h1 one_ne_zero
              · rw [Finset.mem_singleton] at hb₁
                subst hb₁
                exact le_rfl
          calc m.toSyn (b₁ + b₂) = m.toSyn b₁ + m.toSyn b₂ := map_add _ _ _
            _ ≤ m.toSyn (Finsupp.single x k) + m.toSyn a' := add_le_add hb₁_le hb₂_le
            _ = m.toSyn (Finsupp.single x k + a') := (map_add _ _ _).symm
      have hcoeff_eq : (elimRename Z K fY).coeff (m.degree f) = f.coeff (m.degree f) := by
        have hdecomp : f = monomial (m.degree f) (f.coeff (m.degree f)) +
            ∑ a ∈ f.support.erase (m.degree f), monomial a (f.coeff a) := by
          conv_lhs => rw [f.as_sum, ← Finset.add_sum_erase f.support _ (m.degree_mem_support hf0)]
        have hmon_eq :
            elimRename Z K (sepSubstHom Z h (monomial (m.degree f) (f.coeff (m.degree f)))) =
              monomial (m.degree f) (f.coeff (m.degree f)) := by
          let dY : ComplVars Z →₀ ℕ :=
            (m.degree f).comapDomain (Subtype.val : ComplVars Z → σ) hinj.injOn
          have hdY : dY.mapDomain (Subtype.val : ComplVars Z → σ) = m.degree f := by
            ext x
            by_cases hx : x ∈ Z
            · have hnot : x ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
                rintro ⟨y, rfl⟩
                exact y.2 hx
              rw [Finsupp.mapDomain_of_notMem_range dY x hnot, hd0 ⟨x, hx⟩]
            · have hx' : (⟨x, hx⟩ : ComplVars Z).1 = x := rfl
              rw [← hx', Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn
                (Set.mem_univ (⟨x, hx⟩ : ComplVars Z)), Finsupp.comapDomain_apply]
          rw [← hdY, ← rename_monomial]
          change elimRename Z K (sepSubstHom Z h (elimRename Z K (monomial dY (f.coeff _)))) = _
          rw [sepSubstHom_elimRename]
          rfl
        have hsum_coeff :
            (elimRename Z K (sepSubstHom Z h
              (∑ a ∈ f.support.erase (m.degree f), monomial a (f.coeff a)))).coeff
                (m.degree f) = 0 := by
          simp only [map_sum, coeff_sum]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          rw [Finset.mem_erase] at ha
          have ha_lt : a ≺[m] m.degree f :=
            lt_of_le_of_ne (m.le_degree ha.2) (m.toSyn.injective.ne ha.1)
          have hmon_split : monomial a (f.coeff a) = C (f.coeff a) * monomial a 1 := by
            rw [C_mul_monomial, mul_one]
          have hC_map : elimRename Z K (sepSubstHom Z h (C (f.coeff a))) = C (f.coeff a) := by
            simp [elimRename]
          rw [hmon_split, map_mul, map_mul, hC_map, coeff_C_mul]
          by_cases hmem : m.degree f ∈ (elimRename Z K (sepSubstHom Z h (monomial a 1))).support
          · exact absurd ((hterm_le a _ hmem).trans_lt ha_lt) (lt_irrefl _)
          · rw [notMem_support_iff.1 hmem, mul_zero]
        have hfY_expand : elimRename Z K fY =
            monomial (m.degree f) (f.coeff (m.degree f)) +
              elimRename Z K (sepSubstHom Z h
                (∑ a ∈ f.support.erase (m.degree f), monomial a (f.coeff a))) := by
          dsimp only [fY]
          conv_lhs => rw [hdecomp]
          simp only [map_add, hmon_eq]
        rw [hfY_expand]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsum_coeff, add_zero,
          coeff_monomial, ↓reduceIte]
      have hfY0 : fY ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hcoeff_eq
        simp only [AddMonoidAlgebra.coeff_zero] at hcoeff_eq
        exact m.leadingCoeff_ne_zero_iff.2 hf0 hcoeff_eq.symm
      have hdeg_fY : ((restrictOrder m hinj).degree fY).mapDomain (Subtype.val : ComplVars Z → σ) =
          m.degree f := by
        rw [← degree_rename_restrictOrder m hinj fY]
        apply m.toSyn.injective
        refine le_antisymm ?_ (m.le_degree (mem_support_iff.2 (by
          change (elimRename Z K fY).coeff (m.degree f) ≠ 0
          rw [hcoeff_eq]
          exact m.leadingCoeff_ne_zero_iff.2 hf0)))
        rw [m.degree_le_iff]
        intro b hb
        change b ∈ (elimRename Z K fY).support at hb
        have hf_sum : f = ∑ a ∈ f.support, monomial a (f.coeff a) := f.as_sum
        have hf_map : elimRename Z K fY =
            ∑ a ∈ f.support, elimRename Z K (sepSubstHom Z h (monomial a (f.coeff a))) := by
          dsimp only [fY]
          conv_lhs => rw [hf_sum]
          simp only [map_sum]
        rw [hf_map] at hb
        obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (support_sum hb)
        have hmon_split : monomial a (f.coeff a) = C (f.coeff a) * monomial a 1 := by
          rw [C_mul_monomial, mul_one]
        have hC_map : elimRename Z K (sepSubstHom Z h (C (f.coeff a))) = C (f.coeff a) := by
          simp [elimRename]
        rw [hmon_split, map_mul, map_mul, hC_map] at hba
        obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hba)
        have hb₁0 : b₁ = 0 := Finset.mem_singleton.1 (support_monomial_subset hb₁)
        subst hb₁0
        rw [zero_add]
        exact (hterm_le a b₂ hb₂).trans (m.le_degree ha)
      obtain ⟨gY, hgY_mem, hgY0, hgY_le⟩ :=
        hGY.isGroebnerBasis.exists_degree_le_degree hfY_mem hfY0
      refine ⟨elimRename Z K gY, Or.inr ⟨gY, hgY_mem, rfl⟩, ?_, ?_⟩
      · intro h0
        apply hgY0
        apply elimRename_injective Z K
        rwa [map_zero]
      · rw [elimRename, degree_rename_restrictOrder m hinj gY, ← hdeg_fY]
        exact Finsupp.mapDomain_mono hgY_le
  refine ⟨hgb, ?_, ?_, ?_⟩
  · rintro g (hg | ⟨g', hg', rfl⟩)
    · exact hsepRed.ne_zero g hg
    · intro h0
      apply hGY.ne_zero g' hg'
      apply elimRename_injective Z K
      rwa [map_zero]
  · rintro g (hg | ⟨g', hg', rfl⟩)
    · exact hsepRed.monic g hg
    · rw [MonomialOrder.Monic, elimRename, leadingCoeff_rename_restrictOrder m hinj g']
      exact (hGY.monic g' hg').leadingCoeff_eq_one
  · rintro g (hg | ⟨g', hg', rfl⟩) c hc q (hq | ⟨q', hq', rfl⟩) hne hle
    · exact hsepRed.not_degree_le g hg c hc q hq hne hle
    · obtain ⟨z, rfl⟩ := hg
      have hq_mem : elimRename Z K q' ∈ idealOfVars σ K :=
        hIM (hGY.isGroebnerBasis.subset hq')
      have hdeg_q : m.degree (elimRename Z K q') =
          ((restrictOrder m hinj).degree q').mapDomain (Subtype.val : ComplVars Z → σ) :=
        degree_rename_restrictOrder m hinj q'
      rw [hdeg_q] at hle
      rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hcX | hch
      · have hc_eq : c = Finsupp.single z.1 1 :=
          Finset.mem_singleton.1 (support_monomial_subset hcX)
        have hdeg_qY_ne0 : (restrictOrder m hinj).degree q' ≠ 0 := by
          intro hd0
          have hlc : m.leadingCoeff (elimRename Z K q') = 1 := by
            rw [elimRename, leadingCoeff_rename_restrictOrder m hinj q',
              (hGY.monic q' hq').leadingCoeff_eq_one]
          have hsupp_q : (elimRename Z K q').support ⊆ {0} := by
            intro d hd
            rw [Finset.mem_singleton]
            have hd_le := m.le_degree hd
            rw [hdeg_q, hd0, Finsupp.mapDomain_zero] at hd_le
            exact m.toSyn.injective (le_antisymm hd_le (by simp))
          have hq1 : elimRename Z K q' = 1 := by
            ext d
            by_cases hd0' : d = 0
            · subst hd0'
              rw [MonomialOrder.leadingCoeff, hdeg_q, hd0, Finsupp.mapDomain_zero] at hlc
              simp [hlc]
            · rw [notMem_support_iff.1 (fun hd ↦ hd0' (Finset.mem_singleton.1 (hsupp_q hd))),
                coeff_one]
              simp [Ne.symm hd0']
          rw [hq1, mem_idealOfVars_iff] at hq_mem
          simp at hq_mem
        obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 hdeg_qY_ne0
        have hle_y := hle y.1
        have hzy : z.1 ≠ y.1 := fun heq ↦ y.2 (heq ▸ z.2)
        rw [hc_eq, Finsupp.single_eq_of_ne hzy.symm,
          Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn
            (Set.mem_univ y)] at hle_y
        simp only [nonpos_iff_eq_zero] at hle_y
        exact hy hle_y
      · rw [elimRename, support_rename_of_injective hinj, Finset.mem_image] at hch
        obtain ⟨cY, hcY, rfl⟩ := hch
        refine hred z cY hcY q' hq' fun y ↦ ?_
        have hle_y := hle y.1
        rwa [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn (Set.mem_univ y),
          Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn
            (Set.mem_univ y)] at hle_y
    · obtain ⟨w, rfl⟩ := hq
      rw [hdeg w] at hle
      have hcw : 1 ≤ c w.1 := Finsupp.single_le_iff.1 hle
      have hc0 := (mem_range_elimRename_iff Z).1 ⟨g', rfl⟩ c hc w
      omega
    · have hne' : q' ≠ g' := fun h ↦ hne (congrArg (elimRename Z K) h)
      rw [elimRename, support_rename_of_injective hinj, Finset.mem_image] at hc
      obtain ⟨cY, hcY, rfl⟩ := hc
      rw [elimRename, degree_rename_restrictOrder m hinj q'] at hle
      refine hGY.not_degree_le g' hg' cY hcY q' hq' hne' fun y ↦ ?_
      have hle_y := hle y.1
      rwa [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn (Set.mem_univ y),
        Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj.injOn
          (Set.mem_univ y)] at hle_y

end SeparatedBasis

end Papers.arxiv_2110_05385
