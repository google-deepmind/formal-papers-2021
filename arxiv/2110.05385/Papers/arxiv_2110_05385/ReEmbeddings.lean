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
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# $Z$-Separating Term Orderings, Re-Embeddings, and the Affine Space Criterion

This module formalizes Section 4 (``, lines 913–1162) and
Section 6 (``, Remark 6.1, Example 6.6 ``, and
Proposition 6.7 ``, lines 1477–1727) of Kreuzer, Long, and Robbiano,
*Restricted Gröbner fans and re-embeddings of affine algebras* (`arXiv:2110.05385v3`).

## Main declarations

- `IsIdealSepTermOrder`, `IsIdealSep`, `sepTermOrders`: $Z$-separating term orderings for an
  ideal $I$ and the set $\mathrm{Sep}_Z(I)$ (Definition 4.1, ``).
- `char_isIdealSepTermOrder`, `char_isIdealSepTermOrder_coherently`: 4-way equivalence
  characterizing $Z$-separating term orderings for $I \subseteq \mathfrak{M}$ (Proposition 4.2,
  ``).
- `isIdealSepTermOrder_of_isEliminationOrder`: every elimination ordering for $Z$ is a
  $Z$-separating term ordering for $I$ (Remark 4.3).
- `sepReembedding`, `sepReembedding_indep`, `idealSepReembedding`,
  `idealSepReembedding_eq_sepReembedding`: the $Z$-separating re-embedding
  $\Phi : P / I \simeqₐ[K] \widehat{P} / (I \cap \widehat{P})$ (Definition 4.4,
  ``) and its independence of the chosen term ordering (Remark 4.5,
  ``).
- `linearPartMap`, `linearPart`, `linearPart_span`, `map_cotangentIdealOfVarsEquiv_eq_linearPart`:
  the linear part $\mathrm{Lin}_{\mathfrak{M}}(I)$ of $I$ at $\mathfrak{M}$ and its span formula
  on ideal generators in $\mathfrak{M}$ (Remark 6.1).
- `ex66Z`, `ex66I`, `ex66I_le_idealOfVars`, `example6_6_linearPart_eq_top`,
  `example6_6_finrank_linearPart`, `example6_6_card_lt_finrank_linearPart`,
  `example6_6_isIdealSep`, `example6_6_elimIdeal_eq`, `example6_6_reembedding`,
  `example6_6_not_isDomain`, `example6_6_optimal`: Example 6.6 (``), an
  optimal re-embedding with $\dim_{\mathbb{Q}}(\mathrm{Lin}_{\mathfrak{M}}(I)) = 2 > 1 = |Z|$.
- `affineSpaceCriterion`, `affineSpaceReembedding`, `example2_6_affineSpaceCriterion`: affine space
  re-embedding criterion for regular localizations $P_{\mathfrak{M}} / I_{\mathfrak{M}}$
  (Proposition 6.7, ``) and non-vacuity on Example 2.6.

## Source correspondence

- `main.tex`:
  - Definition 4.1 (``): `IsIdealSepTermOrder`, `IsIdealSep`, `sepTermOrders`.
  - Proposition 4.2 (``): `char_isIdealSepTermOrder`,
    `char_isIdealSepTermOrder_coherently`.
  - Remark 4.3: `isIdealSepTermOrder_of_isEliminationOrder`.
  - Definition 4.4 (``): `sepReembeddingHom`, `sepReembeddingInvHom`,
    `sepReembedding`, `idealSepReembedding`.
  - Remark 4.5 (``): `sepReembedding_indep`,
    `idealSepReembedding_eq_sepReembedding`.
  - Remark 6.1 (``): `linearPartMap`, `linearPart`, `linearPart_span`,
    `cotangentIdealOfVarsEquiv`, `map_cotangentIdealOfVarsEquiv_eq_linearPart`.
  - Example 6.6 (``): `ex66Z`, `ex66I`, `ex66I_le_idealOfVars`,
    `example6_6_linearPart_eq_top`, `example6_6_finrank_linearPart`,
    `example6_6_card_lt_finrank_linearPart`, `example6_6_isIdealSep`, `example6_6_elimIdeal_eq`,
    `example6_6_reembedding`, `example6_6_not_isDomain`, `example6_6_optimal`.
  - Proposition 6.7 (``): `affineSpaceCriterion`,
    `affineSpaceReembedding`, `example2_6_affineSpaceCriterion`.

## Formalization Notes

- Proposition 4.2(d) (`main.tex`, lines 975–979): literal condition (d) states only that
  $F = (f_1, \dots, f_s)$ is a coherently $Z$-separating tuple (which by Definition 2.1(c)
  quantifies existentially over *some* term ordering $\tau$) without specifying that the given
  term ordering $\sigma$ satisfies $\mathrm{LT}_\sigma(f_i) = z_i$. Both `char_isIdealSepTermOrder`
  and `char_isIdealSepTermOrder_coherently` include `IsTupleSeparatingOrder Z f m`, and
  `Papers.arxiv_2110_05385.Errata` provides an explicit counterexample in $\mathbb{Q}[x, y]$ to
  `(d) → (a)` when $\mathrm{LT}_\sigma(f_i) = z_i$ is omitted.
-/

@[expose] public section

universe u v w

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### 1. $Z$-Separating Term Orderings and Their 4-Way Characterization -/

section Characterization
variable {σ : Type u} {R : Type v} {K : Type*} [CommSemiring R] [Field K]

/-- A monomial order `m` is a `Z`-separating term ordering for `I` if some tuple `f` of nonzero
elements of `I` has `m` as a `Z`-separating monomial order for `Ideal.span (Set.range f)`. -/
def IsIdealSepTermOrder (Z : Finset σ) (I : Ideal (MvPolynomial σ R))
    (m : MonomialOrder.{u, w} σ) : Prop :=
  ∃ f : Z → MvPolynomial σ R,
    (∀ z : Z, f z ∈ I ∧ f z ≠ 0) ∧ IsIdealSeparatingOrder Z (Ideal.span (Set.range f)) m

/-- Unfolding lemma for `IsIdealSepTermOrder`. -/
theorem isIdealSepTermOrder_iff {Z : Finset σ} {I : Ideal (MvPolynomial σ R)}
    {m : MonomialOrder.{u, w} σ} : IsIdealSepTermOrder Z I m ↔
      ∃ f : Z → MvPolynomial σ R,
        (∀ z : Z, f z ∈ I ∧ f z ≠ 0) ∧
          IsIdealSeparatingOrder Z (Ideal.span (Set.range f)) m := Iff.rfl

/-- An ideal `I` is `Z`-separating if there exists a `Z`-separating term ordering for `I`. -/
def IsIdealSep (Z : Finset σ) (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∃ m : MonomialOrder.{u, u} σ, IsIdealSepTermOrder Z I m

/-- The set of all `Z`-separating term orderings for `I`. -/
def sepTermOrders (Z : Finset σ) (I : Ideal (MvPolynomial σ R)) : Set (MonomialOrder.{u, w} σ) :=
  {m | IsIdealSepTermOrder Z I m}

/-- Membership in `sepTermOrders`. -/
@[simp] theorem mem_sepTermOrders_iff {Z : Finset σ} {I : Ideal (MvPolynomial σ R)}
    {m : MonomialOrder.{u, w} σ} : m ∈ sepTermOrders Z I ↔ IsIdealSepTermOrder Z I m := Iff.rfl

private theorem sepSet_eq {Z : Finset σ} (h : Z → MvPolynomial (ComplVars Z) K) :
    sepSet Z h = Set.range (sepPoly Z h) := rfl
private theorem sepPoly_eq {Z : Finset σ} (h : Z → MvPolynomial (ComplVars Z) K) (z : Z) :
    sepPoly Z h z = X z.1 - elimRename Z K (h z) := rfl
private theorem elimRename_eq (Z : Finset σ) (K : Type*) [CommSemiring K] :
    elimRename Z K = MvPolynomial.rename (Subtype.val : ComplVars Z → σ) := rfl

/-- If `IsIdealSeparatingOrder Z I m` holds, then `m` is a `Z`-separating term ordering for `I`. -/
theorem IsIdealSeparatingOrder.isIdealSepTermOrder {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    {m : MonomialOrder.{u, u} σ} (hm : IsIdealSeparatingOrder Z I m) :
    IsIdealSepTermOrder Z I m := by
  obtain ⟨h, hred, htup, -⟩ := exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder hm
  refine ⟨sepPoly Z h, fun z ↦ ⟨hred.isGroebnerBasis.subset ⟨z, rfl⟩, (htup z).1⟩, ?_⟩
  have hspan : Ideal.span (Set.range (sepPoly Z h)) = I := by
    rw [← sepSet_eq h]; exact hred.isGroebnerBasis.ideal_eq_span.symm
  rwa [hspan]

/-- If `IsIdealSeparating Z I` holds, then `IsIdealSep Z I` holds. -/
theorem IsIdealSeparating.isIdealSep {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsIdealSeparating Z I) : IsIdealSep Z I := let ⟨m, hm⟩ := hI; ⟨m, hm.isIdealSepTermOrder⟩

private lemma degree_remainder_le {Z : Finset σ} {mY : MonomialOrder.{u, u} (ComplVars Z)}
    {GY : Set (MvPolynomial (ComplVars Z) K)}
    (hGY_nz : ∀ b ∈ GY, b ≠ (0 : MvPolynomial (ComplVars Z) K))
    {p r : MvPolynomial (ComplVars Z) K} (hrem : mY.IsRemainder p GY r) :
    mY.toSyn (mY.degree r) ≤ mY.toSyn (mY.degree p) := by
  classical
  by_cases hr : r = 0
  · simp [hr]
  · by_cases hp : p = 0
    · rw [hp, mY.isRemainder_zero_left_iff] at hrem; exact absurd hrem hr
    · obtain ⟨g, hg, hdeg_g⟩ := hrem.exists_linearCombination
      have hmem : mY.degree r ∈ (p - Finsupp.linearCombination (MvPolynomial (ComplVars Z) K)
          (fun b : GY ↦ (b : MvPolynomial (ComplVars Z) K)) g).support := by
        rw [show p - Finsupp.linearCombination (MvPolynomial (ComplVars Z) K)
            (fun b : GY ↦ (b : MvPolynomial (ComplVars Z) K)) g = r by rw [hg]; ring]
        exact mY.degree_mem_support hr
      rcases Finset.mem_union.1 (support_sub _ _ _ hmem) with hs1 | hs2
      · exact mY.le_degree hs1
      · obtain ⟨b, hb, hmem_b⟩ := Finset.mem_biUnion.1 (support_sum hs2)
        rw [Finsupp.mem_support_iff] at hb
        simp only [LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul] at hmem_b
        obtain ⟨d₁, hd₁, d₂, hd₂, hd_eq⟩ := Finset.mem_add.1 (support_mul _ _ hmem_b)
        rw [← hd_eq, map_add, add_comm]; have hwb := hdeg_g b
        rw [mY.toWithBotSyn_withBotDegree_add_le_iff (hGY_nz b b.2) hb hp] at hwb
        exact (add_le_add (mY.le_degree hd₂) (mY.le_degree hd₁)).trans hwb

/-- Four-way equivalence characterizing `Z`-separating term orderings `m` for an ideal
`I ≤ idealOfVars σ K`: via `IsIdealSepTermOrder Z I m`, existence of a `Z`-separating tuple in
`I` for `m`, existence of a coherently `Z`-separating tuple in `I` for `m`, and decomposition of
the reduced `m`-Gröbner basis of `I` as `sepSet Z h ∪ elimRename Z K '' GY`. -/
theorem char_isIdealSepTermOrder {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) (m : MonomialOrder.{u, u} σ) :
    List.TFAE
      [ IsIdealSepTermOrder Z I m,
        ∃ f : Z → MvPolynomial σ K, (∀ z : Z, f z ∈ I) ∧ IsTupleSeparatingOrder Z f m,
        ∃ f : Z → MvPolynomial σ K, (∀ z : Z, f z ∈ I) ∧
          (∀ z : Z, f z ≠ 0 ∧ m.degree (f z) = Finsupp.single z.1 1) ∧ IsCoherentlySeparating Z f,
        ∃ (h : Z → MvPolynomial (ComplVars Z) K) (GY : Set (MvPolynomial (ComplVars Z) K)),
          IsTupleSeparatingOrder Z (sepPoly Z h) m ∧
          (restrictOrder m (complVars_val_injective Z)).IsReducedGroebnerBasis GY
            (elimIdeal Z I) ∧
          m.IsReducedGroebnerBasis (sepSet Z h ∪ elimRename Z K '' GY) I ] := by
  classical
  tfae_have 1 → 3 := by
    rintro ⟨f, hfI, hspan⟩
    obtain ⟨h, hred, htup, hcoh⟩ :=
      exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder hspan
    exact ⟨sepPoly Z h, fun z ↦ (Ideal.span_le.2 (Set.range_subset_iff.2 fun w ↦ (hfI w).1))
      (hred.isGroebnerBasis.subset ⟨z, rfl⟩), htup, hcoh⟩
  tfae_have 3 → 2 := fun ⟨f, hfI, htup, _⟩ ↦ ⟨f, hfI, htup⟩
  tfae_have 2 → 4 := by
    rintro ⟨f, hfI, htup⟩; have hinj := complVars_val_injective Z
    obtain ⟨mY, hmY⟩ : ∃ mY, mY = restrictOrder m hinj := ⟨_, rfl⟩
    obtain ⟨GY, hGY⟩ := mY.exists_isReducedGroebnerBasis (elimIdeal Z I)
    obtain ⟨h₀, hred₀, htup₀, _⟩ := exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder
      (isIdealSeparatingOrder_span_of_isTupleSeparatingOrder htup).1
    have hsub₀ (z : Z) : sepPoly Z h₀ z ∈ I :=
      (Ideal.span_le.2 (Set.range_subset_iff.2 hfI)) (hred₀.isGroebnerBasis.subset ⟨z, rfl⟩)
    choose h hh using fun z : Z ↦ mY.exists_isRemainder
      (fun q hq _ ↦ mY.isUnit_leadingCoeff.2 (hGY.ne_zero q hq)) (h₀ z)
    have hdiff_elim (z : Z) : h₀ z - h z ∈ elimIdeal Z I := by
      obtain ⟨g, hg, _⟩ := (hh z).exists_linearCombination
      rw [show h₀ z - h z = Finsupp.linearCombination (MvPolynomial (ComplVars Z) K)
          (fun b : GY ↦ (b : MvPolynomial (ComplVars Z) K)) g by rw [hg]; ring]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      simp only [LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hGY.isGroebnerBasis.subset b.2)
    have hsep_sub : sepSet Z h ⊆ I := by
      rintro _ ⟨z, rfl⟩
      rw [show sepPoly Z h z = sepPoly Z h₀ z + elimRename Z K (h₀ z - h z) by
        simp only [sepPoly_eq, map_sub]; ring]
      exact I.add_mem (hsub₀ z) (hdiff_elim z)
    have hdeg_hz (z : Z) : m.degree (sepPoly Z h z) = Finsupp.single z.1 1 := by
      have h0_coeff (p : MvPolynomial (ComplVars Z) K) :
          (elimRename Z K p).coeff (Finsupp.single z.1 1) = 0 := by
        by_contra hne
        have hz := (mem_range_elimRename_iff Z).1 ⟨p, rfl⟩
          (Finsupp.single z.1 1) (mem_support_iff.2 hne) z
        simp at hz
      have hcoeff_z : (sepPoly Z h z).coeff (Finsupp.single z.1 1) = 1 := by
        simp [sepPoly_eq, X, coeff_monomial, h0_coeff]
      have hlt_h0 : m.toSyn ((mY.degree (h₀ z)).mapDomain Subtype.val) <
          m.toSyn (Finsupp.single z.1 1) := by
        by_cases hh₀ : h₀ z = 0
        · rw [hh₀, MonomialOrder.degree_zero, Finsupp.mapDomain_zero]
          exact lt_of_le_of_ne (m.toSyn_monotone zero_le) fun h0 ↦
            Finsupp.single_ne_zero.2 (one_ne_zero (α := ℕ)) (m.toSyn.injective h0.symm)
        · have hren_ne : elimRename Z K (h₀ z) ≠ 0 := fun h0_ren ↦
            hh₀ (elimRename_injective Z K (h0_ren.trans (map_zero _).symm))
          rw [hmY, ← degree_rename_restrictOrder m hinj (h₀ z)]
          have hmem_supp : m.degree (elimRename Z K (h₀ z)) ∈ (sepPoly Z h₀ z).support := by
            rw [mem_support_iff, sepPoly_eq, coeff_sub]
            have h0X : (X z.1 : MvPolynomial σ K).coeff
                (m.degree (elimRename Z K (h₀ z))) = 0 := by
              rw [X, coeff_monomial]; split_ifs with heq
              · have hz := (mem_range_elimRename_iff Z).1 ⟨h₀ z, rfl⟩
                  (Finsupp.single z.1 1) (heq ▸ m.degree_mem_support hren_ne) z
                simp at hz
              · rfl
            rw [h0X, zero_sub, neg_ne_zero]; exact m.leadingCoeff_ne_zero_iff.2 hren_ne
          have hle_sep := m.le_degree hmem_supp; rw [(htup₀ z).2] at hle_sep
          refine lt_of_le_of_ne hle_sep fun heq ↦ ?_
          have hz := (mem_range_elimRename_iff Z).1 ⟨h₀ z, rfl⟩
            (m.degree (elimRename Z K (h₀ z))) (m.degree_mem_support hren_ne) z
          rw [elimRename_eq, m.toSyn.injective heq, Finsupp.single_eq_same] at hz
          exact one_ne_zero hz
      have hle_deg_h : m.toSyn ((mY.degree (h z)).mapDomain Subtype.val) ≤
          m.toSyn ((mY.degree (h₀ z)).mapDomain Subtype.val) := by
        rw [hmY]
        exact (restrictOrder_le_iff m hinj).1 (hmY ▸ degree_remainder_le hGY.ne_zero (hh z))
      have hnz : sepPoly Z h z ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff_z
      apply m.toSyn.injective; refine le_antisymm ?_
        (m.le_degree (mem_support_iff.2 (by rw [hcoeff_z]; exact one_ne_zero)))
      have hc := m.degree_mem_support hnz; rw [sepPoly_eq] at hc ⊢
      rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hcX | hch
      · rw [X] at hcX
        exact le_of_eq (congrArg m.toSyn (Finset.mem_singleton.1 (support_monomial_subset hcX)))
      · by_cases hhz : h z = 0
        · simp [hhz] at hch
        · have hle_c := m.le_degree hch
          rw [elimRename_eq] at hle_c
          rw [degree_rename_restrictOrder m hinj (h z), ← hmY] at hle_c
          exact (hle_c.trans hle_deg_h).trans hlt_h0.le
    have htup_h : IsTupleSeparatingOrder Z (sepPoly Z h) m := fun z ↦
      ⟨fun h0 ↦ by
        have hdeg := hdeg_hz z; rw [h0, m.degree_zero] at hdeg
        exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ℕ)) hdeg.symm, hdeg_hz z⟩
    subst hmY
    exact ⟨h, GY, htup_h, hGY, isReducedGroebnerBasis_sepSet_union Z hIM hsep_sub hdeg_hz hGY
      fun z c hc q' hq' ↦ (hh z).not_degree_le hc hq' (hGY.ne_zero q' hq')⟩
  tfae_have 4 → 1 := fun ⟨h, _, htup_h, _, hred_union⟩ ↦
    ⟨sepPoly Z h, fun z ↦ ⟨hred_union.isGroebnerBasis.subset (Or.inl ⟨z, rfl⟩), (htup_h z).1⟩,
      (isIdealSeparatingOrder_span_of_isTupleSeparatingOrder htup_h).1⟩
  tfae_finish

/-- Characterization of `IsIdealSepTermOrder Z I m` for `I ≤ idealOfVars σ K` via a coherently
`Z`-separating tuple `f` with `IsTupleSeparatingOrder Z f m` and the reduced `(restrictOrder m _)`-
Gröbner basis `GY` of `elimIdeal Z I` forming the reduced `m`-Gröbner basis of `I`. -/
theorem char_isIdealSepTermOrder_coherently {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) (m : MonomialOrder.{u, u} σ) :
    IsIdealSepTermOrder Z I m ↔
      ∃ (f : Z → MvPolynomial σ K) (GY : Set (MvPolynomial (ComplVars Z) K)),
        IsCoherentlySeparating Z f ∧
        IsTupleSeparatingOrder Z f m ∧
        (restrictOrder m (complVars_val_injective Z)).IsReducedGroebnerBasis GY
          (elimIdeal Z I) ∧
        m.IsReducedGroebnerBasis (Set.range f ∪ elimRename Z K '' GY) I := by
  constructor
  · intro hm
    obtain ⟨h, GY, htup, hGY, hred⟩ := ((char_isIdealSepTermOrder hIM m).out 1 4).mp hm
    have hid := (isIdealSeparatingOrder_span_of_isTupleSeparatingOrder htup).1
    have hred_sep := isReducedGroebnerBasis_sepSet Z fun z ↦ (htup z).2
    obtain ⟨h', h_eq, -, hcoh⟩ :=
      eq_sepSet_of_isReducedGroebnerBasis_of_isIdealSeparatingOrder hid hred_sep
    have hh' : h = h' := sepSet_injective Z h_eq
    subst hh'
    exact ⟨sepPoly Z h, GY, hcoh, htup, hGY, hred⟩
  · rintro ⟨f, _, _, htup, _, hred⟩
    have hex : ∃ f : Z → MvPolynomial σ K, (∀ z : Z, f z ∈ I) ∧ IsTupleSeparatingOrder Z f m :=
      ⟨f, fun z ↦ hred.isGroebnerBasis.subset (Or.inl ⟨z, rfl⟩), htup⟩
    exact ((char_isIdealSepTermOrder hIM m).out 2 1).mp hex

/-- If `I ≤ idealOfVars σ K` is `Z`-separating, then every elimination ordering for `Z` is a
`Z`-separating term ordering for `I`. -/
theorem isIdealSepTermOrder_of_isEliminationOrder {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) (hI : IsIdealSep Z I) {m : MonomialOrder.{u, u} σ}
    (hm : IsEliminationOrder Z m) : IsIdealSepTermOrder Z I m := by
  obtain ⟨m₀, hm₀⟩ := hI
  obtain ⟨h, _, _, _, hred⟩ := ((char_isIdealSepTermOrder hIM m₀).out 1 4).mp hm₀
  have hex : ∃ f : Z → MvPolynomial σ K, (∀ z : Z, f z ∈ I) ∧ IsTupleSeparatingOrder Z f m := by
    refine ⟨sepPoly Z h, fun z ↦ hred.isGroebnerBasis.subset (Or.inl ⟨z, rfl⟩), fun z ↦ ?_⟩
    have hdeg := hm.degree_X_sub_elimRename z (h z); refine ⟨fun h0 ↦ ?_, hdeg⟩
    change X z.1 - elimRename Z K (h z) = 0 at h0; rw [h0, m.degree_zero] at hdeg
    exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ℕ)) hdeg.symm
  exact ((char_isIdealSepTermOrder hIM m).out 2 1).mp hex

end Characterization

/-! ### 2. $Z$-Separating Re-Embeddings and Independence of Term Ordering -/

section ReEmbedding
variable {σ : Type u} {K : Type v} [Field K] {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}

/-- If `sepSet Z h ⊆ I` and `f ∈ I`, then `sepSubstHom Z h f` lies in `elimIdeal Z I`. -/
theorem sepSubstHom_mem_elimIdeal_of_mem {h : Z → MvPolynomial (ComplVars Z) K}
    (hI : sepSet Z h ⊆ I) {f : MvPolynomial σ K} (hf : f ∈ I) :
    sepSubstHom Z h f ∈ elimIdeal Z I := by
  rw [mem_elimIdeal_iff, ← sub_sub_cancel f (elimRename Z K (sepSubstHom Z h f))]
  exact I.sub_mem hf (Ideal.span_le.2 hI (sub_elimRename_sepSubstHom_mem_span Z h f))

/-- The forward $K$-algebra homomorphism $P / I \toₐ[K] \widehat{P} / (I \cap \widehat{P})$. -/
noncomputable def sepReembeddingHom {h : Z → MvPolynomial (ComplVars Z) K} (hI : sepSet Z h ⊆ I) :
    (MvPolynomial σ K ⧸ I) →ₐ[K] (MvPolynomial (ComplVars Z) K ⧸ elimIdeal Z I) :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K (elimIdeal Z I)).comp (sepSubstHom Z h))
    fun _ hf ↦ (Ideal.Quotient.eq_zero_iff_mem).2 (sepSubstHom_mem_elimIdeal_of_mem hI hf)

/-- The inverse $K$-algebra homomorphism $\widehat{P} / (I \cap \widehat{P}) \toₐ[K] P / I$. -/
noncomputable def sepReembeddingInvHom (Z : Finset σ) (I : Ideal (MvPolynomial σ K)) :
    (MvPolynomial (ComplVars Z) K ⧸ elimIdeal Z I) →ₐ[K] (MvPolynomial σ K ⧸ I) :=
  Ideal.Quotient.liftₐ (elimIdeal Z I) ((Ideal.Quotient.mkₐ K I).comp (elimRename Z K))
    fun _ hg ↦ (Ideal.Quotient.eq_zero_iff_mem).2 hg

/-- The $Z$-separating re-embedding
$\Phi : P / I \simeqₐ[K] \widehat{P} / (I \cap \widehat{P})$ associated to `sepSet Z h ⊆ I`. -/
noncomputable def sepReembedding {h : Z → MvPolynomial (ComplVars Z) K} (hI : sepSet Z h ⊆ I) :
    (MvPolynomial σ K ⧸ I) ≃ₐ[K] (MvPolynomial (ComplVars Z) K ⧸ elimIdeal Z I) := by
  refine AlgEquiv.ofAlgHom (sepReembeddingHom hI) (sepReembeddingInvHom Z I)
    (AlgHom.ext fun g ↦ ?_) (AlgHom.ext fun f ↦ ?_)
  · obtain ⟨g₀, rfl⟩ := Ideal.Quotient.mk_surjective (I := elimIdeal Z I) g
    exact congrArg (Ideal.Quotient.mk _) (sepSubstHom_elimRename Z h g₀)
  · obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) f
    refine (Ideal.Quotient.eq).2 (I.neg_mem_iff.1 ?_)
    rw [neg_sub]; exact Ideal.span_le.2 hI (sub_elimRename_sepSubstHom_mem_span Z h f₀)

/-- Evaluation of `sepReembedding` on a quotient class. -/
@[simp] theorem sepReembedding_mk {h : Z → MvPolynomial (ComplVars Z) K} (hI : sepSet Z h ⊆ I)
    (f : MvPolynomial σ K) :
    sepReembedding hI (Ideal.Quotient.mk I f) = Ideal.Quotient.mk _ (sepSubstHom Z h f) := rfl

/-- Evaluation of `(sepReembedding hI).symm` on a quotient class. -/
@[simp] theorem sepReembedding_symm_mk {h : Z → MvPolynomial (ComplVars Z) K} (hI : sepSet Z h ⊆ I)
    (g : MvPolynomial (ComplVars Z) K) :
    (sepReembedding hI).symm (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk I (elimRename Z K g) := rfl

/-- The $Z$-separating re-embedding is independent of the choice of `h` with `sepSet Z h ⊆ I`. -/
theorem sepReembedding_indep {h₁ h₂ : Z → MvPolynomial (ComplVars Z) K}
    (hI₁ : sepSet Z h₁ ⊆ I) (hI₂ : sepSet Z h₂ ⊆ I) : sepReembedding hI₁ = sepReembedding hI₂ := by
  classical
  ext f; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) f
  simp only [sepReembedding_mk]; rw [Ideal.Quotient.eq]
  change elimRename Z K (sepSubstHom Z h₁ f - sepSubstHom Z h₂ f) ∈ I; rw [map_sub]
  induction f using MvPolynomial.induction_on with
  | C a => simp [elimRename_eq]
  | add p q hp hq => simpa only [map_add, add_sub_add_comm] using I.add_mem hp hq
  | mul_X p x hp =>
    by_cases hx : x ∈ Z
    · let z : Z := ⟨x, hx⟩
      have h12 : elimRename Z K (h₁ z) - elimRename Z K (h₂ z) ∈ I := by
        rw [show elimRename Z K (h₁ z) - elimRename Z K (h₂ z) =
            sepPoly Z h₂ z - sepPoly Z h₁ z by simp only [sepPoly_eq]; ring]
        exact I.sub_mem (hI₂ ⟨z, rfl⟩) (hI₁ ⟨z, rfl⟩)
      have hid : elimRename Z K (sepSubstHom Z h₁ (p * X x)) -
          elimRename Z K (sepSubstHom Z h₂ (p * X x)) =
        (elimRename Z K (sepSubstHom Z h₁ p) - elimRename Z K (sepSubstHom Z h₂ p)) *
          elimRename Z K (h₁ z) + elimRename Z K (sepSubstHom Z h₂ p) *
          (elimRename Z K (h₁ z) - elimRename Z K (h₂ z)) := by
        simp only [map_mul]
        rw [sepSubstHom_X_of_mem Z h₁ ⟨x, hx⟩, sepSubstHom_X_of_mem Z h₂ ⟨x, hx⟩]; ring
      rw [hid]; exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ h12)
    · simpa only [map_mul, sepSubstHom_X_of_notMem Z h₁ ⟨x, hx⟩,
        sepSubstHom_X_of_notMem Z h₂ ⟨x, hx⟩, ← sub_mul] using I.mul_mem_right _ hp

/-- Any `Z`-separating ideal `I ≤ idealOfVars σ K` contains a separated generating family
`sepSet Z h`. -/
theorem exists_sepSet_subset_of_isIdealSep (hIM : I ≤ idealOfVars σ K) (hsep : IsIdealSep Z I) :
    ∃ h : Z → MvPolynomial (ComplVars Z) K, sepSet Z h ⊆ I := by
  obtain ⟨m, hm⟩ := hsep
  obtain ⟨h, _, _, _, hred⟩ := ((char_isIdealSepTermOrder hIM m).out 1 4).mp hm
  exact ⟨h, fun _ hg ↦ hred.isGroebnerBasis.subset (Or.inl hg)⟩

/-- Canonical `Z`-separating re-embedding $\Phi : P / I \simeqₐ[K] \widehat{P} / (I \cap
\widehat{P})$ associated directly to `I ≤ idealOfVars σ K` and `IsIdealSep Z I`. -/
noncomputable def idealSepReembedding (hIM : I ≤ idealOfVars σ K) (hsep : IsIdealSep Z I) :
    (MvPolynomial σ K ⧸ I) ≃ₐ[K] (MvPolynomial (ComplVars Z) K ⧸ elimIdeal Z I) :=
  sepReembedding (Classical.choose_spec (exists_sepSet_subset_of_isIdealSep hIM hsep))

/-- `idealSepReembedding hIM hsep` agrees with `sepReembedding hI` for every `h` satisfying
`sepSet Z h ⊆ I` (and in particular for the reduced Gröbner basis of any `Z`-separating term
ordering of `I`). -/
theorem idealSepReembedding_eq_sepReembedding (hIM : I ≤ idealOfVars σ K)
    (hsep : IsIdealSep Z I) {h : Z → MvPolynomial (ComplVars Z) K} (hI : sepSet Z h ⊆ I) :
    idealSepReembedding hIM hsep = sepReembedding hI :=
  sepReembedding_indep _ hI

end ReEmbedding

/-! ### 3. Linear Part $\mathrm{Lin}_{\mathfrak{M}}(I)$ and Cotangent Spaces -/

/-- The $K$-linear map extracting the degree-1 coefficients $(f_1)$ of a polynomial. -/
noncomputable def linearPartMap (σ K : Type*) [CommSemiring K] :
    MvPolynomial σ K →ₗ[K] (σ → K) where
  toFun f i := f.coeff (Finsupp.single i 1)
  map_add' f g := by ext i; simp
  map_smul' a f := by ext i; simp

/-- Coefficient formula for `linearPartMap`. -/
@[simp] theorem linearPartMap_apply {σ K : Type*} [CommSemiring K] (f : MvPolynomial σ K) (i : σ) :
    linearPartMap σ K f i = f.coeff (Finsupp.single i 1) := rfl

section LinearPartSemiring
variable {σ : Type u} {K : Type v} [CommSemiring K]

/-- The linear part $\mathrm{Lin}_{\mathfrak{M}}(I)$ of an ideal $I \subseteq \mathfrak{M}$,
realized as the $K$-subspace of degree-1 coefficient vectors. -/
noncomputable def linearPart (I : Ideal (MvPolynomial σ K)) : Submodule K (σ → K) :=
  Submodule.map (linearPartMap σ K) (I.restrictScalars K)

/-- Membership in `linearPart I` via degree-1 coefficient vectors of elements of `I`. -/
theorem mem_linearPart_iff {I : Ideal (MvPolynomial σ K)} {v : σ → K} :
    v ∈ linearPart I ↔ ∃ f ∈ I, linearPartMap σ K f = v := Submodule.mem_map

/-- Evaluating `linearPartMap σ K` on `∑ i, C (v i) * X i` recovers `v`. -/
theorem linearPartMap_sum_C_mul_X [Fintype σ] (v : σ → K) :
    linearPartMap σ K (∑ i : σ, C (v i) * X i) = v := by
  classical
  ext j
  simp only [linearPartMap_apply, coeff_sum, coeff_C_mul, X, coeff_monomial,
    Finsupp.single_eq_single_iff, one_ne_zero, and_false, or_false, and_true]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp

/-- When `σ` is finite, `linearPartMap σ K` maps `idealOfVars σ K` surjectively onto `σ → K`. -/
theorem linearPart_idealOfVars [Finite σ] : linearPart (idealOfVars σ K) = ⊤ := by
  cases nonempty_fintype σ; rw [eq_top_iff]; intro v _
  exact ⟨∑ i : σ, C (v i) * X i, Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (X_mem_idealOfVars i), linearPartMap_sum_C_mul_X v⟩

end LinearPartSemiring

section LinearPartRing
variable {σ : Type u} {R : Type v} [CommRing R]

/-- For `f ∈ idealOfVars σ R`, `linearPartMap σ R f = 0` iff `f ∈ idealOfVars σ R ^ 2`. -/
theorem linearPartMap_eq_zero_iff_mem_sq {f : MvPolynomial σ R} (hf : f ∈ idealOfVars σ R) :
    linearPartMap σ R f = 0 ↔ f ∈ idealOfVars σ R ^ 2 := by
  classical
  constructor
  · intro hlin; rw [f.as_sum]; refine Ideal.sum_mem _ fun c hc ↦ ?_
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show c ≠ 0 by
      rintro rfl; exact (zero_notMem_support_iff_mem_idealOfVars.2 hf) hc)
    have hci : 1 ≤ c i := Nat.one_le_iff_ne_zero.2 hi
    by_cases hci2 : 2 ≤ c i
    · rw [show monomial c (f.coeff c) =
          (monomial (c - Finsupp.single i 2) (f.coeff c) * X i) * X i by
        simp only [X, monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hci2)], pow_two]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (X_mem_idealOfVars i))
        (X_mem_idealOfVars i)
    · obtain ⟨j, hj⟩ : ∃ j, j ≠ i ∧ c j ≠ 0 := by
        by_contra! hall; refine mem_support_iff.1 hc (?_ : f.coeff c = 0)
        rw [show c = Finsupp.single i 1 by
          ext x; by_cases hxi : x = i <;> simp [hxi, show c i = 1 by omega, hall x]]
        exact congrFun hlin i
      have hle_ij : Finsupp.single i 1 + Finsupp.single j 1 ≤ c := fun x ↦ by
        simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hj.1.symm
        · subst h1; omega
        · subst h3; omega
        · simp
      rw [show monomial c (f.coeff c) =
          (monomial (c - (Finsupp.single i 1 + Finsupp.single j 1)) (f.coeff c) * X i) * X j by
        simp only [X, monomial_mul_monomial, mul_one, add_assoc, tsub_add_cancel_of_le hle_ij],
        pow_two]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (X_mem_idealOfVars i))
        (X_mem_idealOfVars j)
  · intro hsq; rw [pow_two] at hsq
    refine Submodule.mul_induction_on hsq (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ by simp [ha, hb])
    ext i; rw [linearPartMap_apply, Pi.zero_apply, coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_; rw [Finset.mem_antidiagonal] at hpq
    have hpi : pq.1 i + pq.2 i = 1 := by simpa using congrArg (fun d : σ →₀ ℕ ↦ d i) hpq
    by_cases hp1 : pq.1 i = 0
    · have hp1_zero : pq.1 = 0 := Finsupp.ext fun x ↦ if hxi : x = i then hxi ▸ hp1 else by
        have hx := congrArg (fun d : σ →₀ ℕ ↦ d x) hpq
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hxi] at hx
        exact Nat.eq_zero_of_add_eq_zero_right hx
      have ha0 : a.coeff 0 = 0 := mem_idealOfVars_iff.1 ha; rw [hp1_zero, ha0, zero_mul]
    · have hp2_zero : pq.2 = 0 := Finsupp.ext fun x ↦
        if hxi : x = i then hxi ▸ (show pq.2 i = 0 by omega) else by
          have hx := congrArg (fun d : σ →₀ ℕ ↦ d x) hpq
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hxi] at hx
          exact Nat.eq_zero_of_add_eq_zero_left hx
      have hb0 : b.coeff 0 = 0 := mem_idealOfVars_iff.1 hb; rw [hp2_zero, hb0, mul_zero]

/-- For any generating set `s ⊆ idealOfVars σ R`, the linear part of `Ideal.span s` is spanned
over `R` by the linear parts of the generators in `s`. -/
theorem linearPart_span {s : Set (MvPolynomial σ R)} (hs : s ⊆ idealOfVars σ R) :
    linearPart (Ideal.span s) = Submodule.span R (linearPartMap σ R '' s) := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine (Submodule.span_induction (p := fun f _ ↦ f ∈ idealOfVars σ R ∧
        linearPartMap σ R f ∈ Submodule.span R (linearPartMap σ R '' s))
      (fun x hx ↦ ⟨hs hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩)
      ⟨(idealOfVars σ R).zero_mem, by simp⟩
      (fun x y _ _ hx hy ↦ ⟨(idealOfVars σ R).add_mem hx.1 hy.1, by
        rw [map_add]; exact add_mem hx.2 hy.2⟩)
      (fun p x _ hx ↦ ⟨(idealOfVars σ R).mul_mem_left p hx.1, ?_⟩) hf).2
    have hp0 : p - C (constantCoeff p) ∈ idealOfVars σ R := by
      rw [mem_idealOfVars_iff]; simp
    have hvan : linearPartMap σ R ((p - C (constantCoeff p)) * x) = 0 :=
      (linearPartMap_eq_zero_iff_mem_sq ((idealOfVars σ R).mul_mem_left _ hx.1)).2
        (pow_two (idealOfVars σ R) ▸ Ideal.mul_mem_mul hp0 hx.1)
    have hsplit : p • x = constantCoeff p • x + (p - C (constantCoeff p)) * x := by
      rw [smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap]; ring
    rw [hsplit, map_add, map_smul, hvan, add_zero]
    exact Submodule.smul_mem _ (constantCoeff p) hx.2
  · exact Submodule.span_le.2 (Set.image_subset_iff.2 fun x hx ↦ ⟨x, Ideal.subset_span hx, rfl⟩)

end LinearPartRing

/-- The localization of `MvPolynomial σ K` at its homogeneous maximal ideal `idealOfVars σ K`. -/
noncomputable abbrev HomogLoc (σ : Type u) (K : Type v) [Field K] :=
  Localization.AtPrime (idealOfVars σ K)

section LinearPartField
variable (σ : Type u) (K : Type v) [Field K]

/-- For finite `σ` and a field `K`, `(idealOfVars σ K).Cotangent ≃ₗ[K] (σ → K)`. -/
noncomputable def cotangentIdealOfVarsEquiv [Fintype σ] :
    (idealOfVars σ K).Cotangent ≃ₗ[K] (σ → K) := by
  let M := idealOfVars σ K
  let φ : M.restrictScalars K →ₗ[K] (σ → K) :=
    (linearPartMap σ K).comp (M.restrictScalars K).subtype
  have hvanish : ∀ x y : M, φ (x * y) = 0 := fun x y ↦
    (linearPartMap_eq_zero_iff_mem_sq (M.mul_mem_left _ y.2)).2
      (pow_two M ▸ Ideal.mul_mem_mul x.2 y.2)
  let inv : (σ → K) →ₗ[K] M.Cotangent :=
    { toFun := fun v ↦ M.toCotangent ⟨∑ i : σ, C (v i) * X i,
        Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (X_mem_idealOfVars i)⟩
      map_add' := fun v w ↦ by
        rw [← map_add]; refine congrArg M.toCotangent (Subtype.ext ?_)
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul (MvPolynomial σ K) a
          (M.toCotangent ⟨∑ i : σ, C (v i) * X i, _⟩), ← map_smul]
        refine congrArg M.toCotangent (Subtype.ext ?_); simp [map_mul, mul_assoc, Finset.mul_sum] }
  refine LinearEquiv.ofLinearMap (Ideal.Cotangent.lift φ hvanish) inv
    (LinearMap.ext fun v ↦ linearPartMap_sum_C_mul_X v) (LinearMap.ext fun q ↦ ?_)
  obtain ⟨⟨f, hf⟩, rfl⟩ := M.toCotangent_surjective q
  change M.toCotangent ⟨∑ i : σ, C (f.coeff (Finsupp.single i 1)) * X i, _⟩ = M.toCotangent ⟨f, hf⟩
  rw [Ideal.toCotangent_eq, ← linearPartMap_eq_zero_iff_mem_sq (M.sub_mem
    (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (X_mem_idealOfVars i)) hf),
    map_sub, linearPartMap_sum_C_mul_X]; exact sub_self _

variable {σ K}

/-- Under `cotangentIdealOfVarsEquiv`, the image of `I ≤ idealOfVars σ K` corresponds
to `linearPart I`. -/
theorem map_cotangentIdealOfVarsEquiv_eq_linearPart [Fintype σ]
    {I : Ideal (MvPolynomial σ K)} (hIM : I ≤ idealOfVars σ K) :
    ((Submodule.comap (idealOfVars σ K).subtype I).restrictScalars K |>.map
      ((idealOfVars σ K).toCotangent.restrictScalars K)).map
        (cotangentIdealOfVarsEquiv σ K).toLinearMap = linearPart I := by
  ext v
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_comap,
    Submodule.coe_subtype, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
    mem_linearPart_iff]
  exact ⟨fun ⟨_, ⟨⟨f, _⟩, hfI, rfl⟩, h⟩ ↦ ⟨f, hfI, h⟩,
    fun ⟨f, hfI, h⟩ ↦ ⟨_, ⟨⟨f, hIM hfI⟩, hfI, rfl⟩, h⟩⟩

/-- Approximation of a localized element `x / s` in `𝔪 / 𝔪 ^ 2` by `(constantCoeff s)⁻¹ * x`. -/
theorem localization_C_inv_mul_sub_mem_sq
    {x : MvPolynomial σ K} (hx : x ∈ idealOfVars σ K)
    (s : (idealOfVars σ K).primeCompl)
    {z : HomogLoc σ K} (hxs : IsLocalization.mk' (HomogLoc σ K) x s = z) :
    algebraMap (MvPolynomial σ K) (HomogLoc σ K)
      (C (constantCoeff (s : MvPolynomial σ K))⁻¹ * x) - z ∈
        (IsLocalRing.maximalIdeal (HomogLoc σ K)) ^ 2 := by
  have hmax : IsLocalRing.maximalIdeal (HomogLoc σ K) =
      Ideal.map (algebraMap (MvPolynomial σ K) (HomogLoc σ K)) (idealOfVars σ K) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal (idealOfVars σ K) (HomogLoc σ K)).symm
  let c := constantCoeff (s : MvPolynomial σ K)
  have hc0 : c ≠ 0 := fun h0 ↦ s.2 (mem_idealOfVars_iff.2 h0)
  have hs_sub : (s : MvPolynomial σ K) - C c ∈ idealOfVars σ K := by
    rw [mem_idealOfVars_iff]; simp [c]
  have hmul_s : algebraMap (MvPolynomial σ K) (HomogLoc σ K) s *
      (algebraMap (MvPolynomial σ K) (HomogLoc σ K) (C c⁻¹ * x) - z) ∈
        (IsLocalRing.maximalIdeal (HomogLoc σ K)) ^ 2 := by
    have hs_z : algebraMap (MvPolynomial σ K) (HomogLoc σ K) s * z =
        algebraMap (MvPolynomial σ K) (HomogLoc σ K) x := by rw [← hxs, IsLocalization.mk'_spec']
    have hdiff : algebraMap (MvPolynomial σ K) (HomogLoc σ K) s *
        (algebraMap (MvPolynomial σ K) (HomogLoc σ K) (C c⁻¹ * x) - z) =
          algebraMap (MvPolynomial σ K) (HomogLoc σ K)
            (((s : MvPolynomial σ K) - C c) * (C c⁻¹ * x)) := by
      rw [mul_sub, hs_z]; simp only [← map_mul, ← map_sub]; congr 1
      calc (s : MvPolynomial σ K) * (C c⁻¹ * x) - x
          = ((s : MvPolynomial σ K) - C c) * (C c⁻¹ * x) + ((C c * C c⁻¹) * x - x) := by ring
        _ = ((s : MvPolynomial σ K) - C c) * (C c⁻¹ * x) := by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, sub_self, add_zero]
    rw [hdiff, hmax, ← Ideal.map_pow, pow_two]
    exact Ideal.mem_map_of_mem (algebraMap (MvPolynomial σ K) (HomogLoc σ K))
      (Ideal.mul_mem_mul hs_sub (Ideal.mul_mem_left (idealOfVars σ K) (C c⁻¹) hx))
  have hunit : IsUnit (algebraMap (MvPolynomial σ K) (HomogLoc σ K) s.1) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (HomogLoc σ K) (idealOfVars σ K) s.1).2 s.2
  exact (Ideal.unit_mul_mem_iff_mem _ hunit).1 hmul_s

variable (σ K)

/-- Localization at `idealOfVars σ K` induces `(idealOfVars σ K).Cotangent ≃ₗ[K]
IsLocalRing.CotangentSpace (HomogLoc σ K)`. -/
noncomputable def cotangentLocalizationEquiv :
    (idealOfVars σ K).Cotangent ≃ₗ[K] IsLocalRing.CotangentSpace (HomogLoc σ K) := by
  let M := idealOfVars σ K; let ι₀ := algebraMap (MvPolynomial σ K) (HomogLoc σ K)
  have hmax : IsLocalRing.maximalIdeal (HomogLoc σ K) = Ideal.map ι₀ M :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal M (HomogLoc σ K)).symm
  let ψ := Ideal.mapCotangent M (IsLocalRing.maximalIdeal (HomogLoc σ K))
    (IsScalarTower.toAlgHom K (MvPolynomial σ K) (HomogLoc σ K))
    (by rw [hmax]; exact Ideal.le_comap_map)
  refine LinearEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨⟨f, hfM⟩, rfl⟩ := M.toCotangent_surjective x
    simp only [ψ, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hx
    have hx' : ι₀ f ∈ (IsLocalRing.maximalIdeal (HomogLoc σ K)) ^ 2 := hx
    rw [hmax, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff M.primeCompl] at hx'
    obtain ⟨⟨g, s⟩, hgs⟩ := hx'
    have hgs' : ι₀ (f * s) = ι₀ g := by simpa [ι₀, RingHom.map_mul] using hgs
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M.primeCompl (HomogLoc σ K)).1 hgs'
    let us : M.primeCompl := u * s; let c := constantCoeff (us : MvPolynomial σ K)
    have hc_ne : c ≠ 0 := fun h0 ↦ us.2 (mem_idealOfVars_iff.2 h0)
    have hprod : (us : MvPolynomial σ K) * f ∈ M ^ 2 := by
      rw [show (us : MvPolynomial σ K) * f = (u : MvPolynomial σ K) * g by
        change ((u : MvPolynomial σ K) * s) * f = _; linear_combination hu]
      exact Ideal.mul_mem_left _ _ g.2
    have hcf : C c * f ∈ M ^ 2 := by
      have hus_sub : (us : MvPolynomial σ K) - C c ∈ M := by
        rw [mem_idealOfVars_iff]; simp [c]
      rw [show C c * f = (us : MvPolynomial σ K) * f - ((us : MvPolynomial σ K) - C c) * f by ring,
        pow_two]; rw [pow_two] at hprod
      exact Ideal.sub_mem _ hprod (Ideal.mul_mem_mul hus_sub hfM)
    have hres : C c⁻¹ * (C c * f) ∈ M ^ 2 := Ideal.mul_mem_left _ (C c⁻¹) hcf
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hres
    exact (Ideal.toCotangent_eq_zero M ⟨f, hfM⟩).2 hres
  · intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := (IsLocalRing.maximalIdeal (HomogLoc σ K)).toCotangent_surjective y
    rw [hmax] at hz; obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective M.primeCompl z
    have hxM : x ∈ M := by
      have hx_mem : IsLocalization.mk' (HomogLoc σ K) x s ∈ M.map ι₀ := by
        rw [← hxs] at hz; exact hz
      obtain ⟨⟨m, t⟩, hmt⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl _).1 hx_mem
      have hmt' : ι₀ (x * t) = ι₀ (m * s) := by
        have h1 := congrArg (ι₀ s * ·) hmt; dsimp only at h1
        rw [← mul_assoc, IsLocalization.mk'_spec', ← map_mul, ← map_mul,
          mul_comm (s : MvPolynomial σ K) (m : MvPolynomial σ K)] at h1; exact h1
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M.primeCompl (HomogLoc σ K)).1 hmt'
      exact ((isPrime_idealOfVars σ K).mem_or_mem
        ((show ((u : MvPolynomial σ K) * t) * x = ((u : MvPolynomial σ K) * s) * m by
          linear_combination hu) ▸ M.mul_mem_left _ m.2)).resolve_left
            (M.primeCompl.mul_mem u.2 t.2)
    let c := constantCoeff (s : MvPolynomial σ K)
    refine ⟨M.toCotangent ⟨C c⁻¹ * x, M.mul_mem_left (C c⁻¹) hxM⟩, ?_⟩
    simp only [ψ, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq]
    exact localization_C_inv_mul_sub_mem_sq hxM s hxs

variable {σ K}

/-- Under `cotangentLocalizationEquiv`, the image of `I ≤ idealOfVars σ K` corresponds to
the image of `I_M` in `CotangentSpace (HomogLoc σ K)`. -/
theorem map_cotangentLocalizationEquiv_eq
    {I : Ideal (MvPolynomial σ K)} (hIM : I ≤ idealOfVars σ K) :
    ((Submodule.comap (idealOfVars σ K).subtype I).restrictScalars K |>.map
      ((idealOfVars σ K).toCotangent.restrictScalars K)).map
        (cotangentLocalizationEquiv σ K).toLinearMap =
      ((Submodule.comap (IsLocalRing.maximalIdeal (HomogLoc σ K)).subtype
          (Ideal.map (algebraMap (MvPolynomial σ K) (HomogLoc σ K)) I)).restrictScalars K).map
        ((IsLocalRing.maximalIdeal (HomogLoc σ K)).toCotangent.restrictScalars K) := by
  let M := idealOfVars σ K; let ι₀ := algebraMap (MvPolynomial σ K) (HomogLoc σ K)
  dsimp only [cotangentLocalizationEquiv]; apply le_antisymm
  · rintro _ ⟨_, ⟨⟨f, hfM⟩, hfI, rfl⟩, rfl⟩
    refine ⟨⟨ι₀ f, ?_⟩, Ideal.mem_map_of_mem ι₀ hfI, rfl⟩
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (HomogLoc σ K)]
    exact Ideal.mem_map_of_mem ι₀ hfM
  · rintro _ ⟨⟨z, hzM⟩, hzI, rfl⟩
    obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl _).1 hzI
    have hxs' : IsLocalization.mk' (HomogLoc σ K) x.1 s = z := by
      rw [IsLocalization.mk'_eq_iff_eq_mul]; exact hxs.symm
    let c := constantCoeff (s : MvPolynomial σ K)
    have hxI : C c⁻¹ * x.1 ∈ I := I.mul_mem_left (C c⁻¹) x.2
    refine ⟨M.toCotangent ⟨C c⁻¹ * x.1, hIM hxI⟩, ⟨⟨C c⁻¹ * x.1, hIM hxI⟩, hxI, rfl⟩, ?_⟩
    simp only [LinearEquiv.coe_coe]
    exact (Ideal.toCotangent_eq (IsLocalRing.maximalIdeal (HomogLoc σ K))).2
      (localization_C_inv_mul_sub_mem_sq (hIM x.2) s hxs')

end LinearPartField

/-! ### 4. Affine Space Criterion -/

section AffineSpaceCriterion
variable {σ : Type u} {K : Type v} [Field K]

private lemma finrank_residueField_idealOfVars_eq
    {W : Type*} [AddCommGroup W] [Module (IsLocalRing.ResidueField (HomogLoc σ K)) W]
    [Module K W] [IsScalarTower K (IsLocalRing.ResidueField (HomogLoc σ K)) W] :
    Module.finrank (IsLocalRing.ResidueField (HomogLoc σ K)) W = Module.finrank K W := by
  let M := idealOfVars σ K
  let φM : (MvPolynomial σ K ⧸ M) →+* K := Ideal.Quotient.lift M
    (constantCoeff : MvPolynomial σ K →+* K) fun _ hf ↦ mem_idealOfVars_iff.1 hf
  let _ : Algebra (MvPolynomial σ K) K := RingHom.toAlgebra constantCoeff
  let eMAlg : (MvPolynomial σ K ⧸ M) ≃ₐ[MvPolynomial σ K] K :=
    { RingEquiv.ofBijective φM ⟨(RingHom.injective_iff_ker_eq_bot _).2 (eq_bot_iff.2 fun x hx ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) x
        exact (Ideal.Quotient.eq_zero_iff_mem).2 (mem_idealOfVars_iff.2 hx)),
      fun r ↦ ⟨Ideal.Quotient.mk M (C r), by simp [φM]⟩⟩ with
      commutes' := fun _ ↦ rfl }
  let eRing := ((IsLocalization.AtPrime.equivQuotMaximalIdeal M (HomogLoc σ K)).symm.trans
    eMAlg).toRingEquiv
  let eAlg : IsLocalRing.ResidueField (HomogLoc σ K) ≃ₐ[K] K :=
    { eRing with
      commutes' := fun c ↦ by
        have hc : algebraMap K (IsLocalRing.ResidueField (HomogLoc σ K)) c =
            (IsLocalization.AtPrime.equivQuotMaximalIdeal M (HomogLoc σ K))
              (Ideal.Quotient.mk M (C c)) := by
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K)
            (IsLocalRing.ResidueField (HomogLoc σ K))]
          exact ((IsLocalization.AtPrime.equivQuotMaximalIdeal M (HomogLoc σ K)).commutes
            (C c)).symm
        rw [hc]; change eMAlg ((IsLocalization.AtPrime.equivQuotMaximalIdeal M (HomogLoc σ K)).symm
          (IsLocalization.AtPrime.equivQuotMaximalIdeal M (HomogLoc σ K)
            (Ideal.Quotient.mk M (C c)))) = c
        rw [AlgEquiv.symm_apply_apply]; change φM (Ideal.Quotient.mk M (C c)) = c; simp [φM] }
  rw [← Module.finrank_mul_finrank K (IsLocalRing.ResidueField (HomogLoc σ K)) W,
    eAlg.toLinearEquiv.finrank_eq, Module.finrank_self, one_mul]

private lemma finrank_compHom_of_ringEquiv {R S M : Type*} [Field R] [Field S]
    [AddCommGroup M] [Module S M] (e : R ≃+* S) :
    @Module.finrank R M _ _ (Module.compHom M e.toRingHom) = Module.finrank S M := by
  let _ : Module R M := Module.compHom M e.toRingHom; let B := Module.Free.chooseBasis S M
  let B' : Module.Basis _ R M := Module.Basis.mk
    (linearIndependent_iff.2 fun l hl ↦ Finsupp.ext fun i ↦ e.injective <| by
      have h0 := linearIndependent_iff.1 B.linearIndependent
        ⟨l.support, fun j ↦ e (l j), fun j ↦ by simp [e.map_eq_zero_iff]⟩ hl
      simpa using DFunLike.congr_fun h0 i)
    (fun x _ ↦ by
      rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← show e.symm (B.repr x i) • B i = B.repr x i • B i by
        change e (e.symm (B.repr x i)) • B i = B.repr x i • B i; rw [e.apply_symm_apply]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [Module.finrank_eq_nat_card_basis B', Module.finrank_eq_nat_card_basis B]

private lemma ringKrullDim_quotient_localization_le
    {R : Type*} [CommRing R] (P_M : Type*) [CommRing P_M] [Algebra R P_M]
    (M : Ideal R) [M.IsPrime] [IsLocalization.AtPrime P_M M] (I_M : Ideal P_M) :
    ringKrullDim (P_M ⧸ I_M) ≤ ringKrullDim (R ⧸ I_M.comap (algebraMap R P_M)) := by
  have hle (q : PrimeSpectrum (P_M ⧸ I_M)) : I_M.comap (algebraMap R P_M) ≤
      (q.asIdeal.comap (Ideal.Quotient.mk I_M)).comap (algebraMap R P_M) :=
    Ideal.comap_mono (Ideal.mk_ker.symm.trans_le (Ideal.comap_mono bot_le))
  let f : PrimeSpectrum (P_M ⧸ I_M) → PrimeSpectrum (R ⧸ I_M.comap (algebraMap R P_M)) :=
    fun q ↦ ⟨((q.asIdeal.comap (Ideal.Quotient.mk I_M)).comap (algebraMap R P_M)).map
      (Ideal.Quotient.mk (I_M.comap (algebraMap R P_M))),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le (hle q))⟩
  rw [ringKrullDim, ringKrullDim]; refine Order.krullDim_le_of_strictMono f fun q₁ q₂ hlt ↦ ?_
  have hlt1 : q₁.asIdeal.comap (Ideal.Quotient.mk I_M) <
      q₂.asIdeal.comap (Ideal.Quotient.mk I_M) :=
    lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne <| PrimeSpectrum.ext <| by
      ext x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; exact SetLike.ext_iff.1 heq y
  refine lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hlt1.le)) fun heq ↦ hlt1.ne ?_
  have hc1 := congrArg (Ideal.comap (Ideal.Quotient.mk (I_M.comap (algebraMap R P_M))))
    (congrArg PrimeSpectrum.asIdeal heq)
  dsimp only [f] at hc1
  rw [Ideal.comap_map_of_surjective' (Ideal.Quotient.mk (I_M.comap (algebraMap R P_M)))
      Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_of_le_left (hle q₁),
    Ideal.comap_map_of_surjective' (Ideal.Quotient.mk (I_M.comap (algebraMap R P_M)))
      Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_of_le_left (hle q₂)] at hc1
  exact congrArg Subtype.val ((IsLocalization.AtPrime.orderIsoOfPrime P_M M).injective
    (a₁ := ⟨q₁.asIdeal.comap (Ideal.Quotient.mk I_M), q₁.2.comap _⟩)
    (a₂ := ⟨q₂.asIdeal.comap (Ideal.Quotient.mk I_M), q₂.2.comap _⟩) (Subtype.ext hc1))

variable [Fintype σ]

/-- Affine space re-embedding criterion: for `I ≤ idealOfVars σ K` and `Z : Finset σ`, if
`I` is `Z`-separating, `P_M ⧸ I_M` is a regular local ring
(`P_M = Localization.AtPrime (idealOfVars σ K)`), and `Module.finrank K (linearPart I) =
Z.card`, then `Z.card + ringKrullDim (P_M ⧸ I_M) = Fintype.card σ`, `elimIdeal Z I = ⊥`, and
`(MvPolynomial σ K ⧸ I) ≃ₐ[K] MvPolynomial (ComplVars Z) K`. -/
theorem affineSpaceCriterion {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) (hsep : IsIdealSep Z I)
    (hreg : IsRegularLocalRing (Localization.AtPrime (idealOfVars σ K) ⧸
      Ideal.map (algebraMap (MvPolynomial σ K)
        (Localization.AtPrime (idealOfVars σ K))) I))
    (hfinrank : Module.finrank K (linearPart I) = Z.card) :
    let P_M := Localization.AtPrime (idealOfVars σ K)
    let I_M := Ideal.map (algebraMap (MvPolynomial σ K) P_M) I
    (Z.card : WithBot ℕ∞) + ringKrullDim (P_M ⧸ I_M) = Fintype.card σ ∧
      elimIdeal Z I = ⊥ ∧
      Nonempty ((MvPolynomial σ K ⧸ I) ≃ₐ[K] MvPolynomial (ComplVars Z) K) := by
  classical
  set M := idealOfVars σ K; set P_M := HomogLoc σ K
  set I_M := Ideal.map (algebraMap (MvPolynomial σ K) P_M) I
  have _ : IsLocalRing (P_M ⧸ I_M) := hreg.toIsLocalRing
  have _ : IsDomain (P_M ⧸ I_M) := @TauCeti.IsRegularLocalRing.isDomain (P_M ⧸ I_M) _ hreg
  set 𝔪 := IsLocalRing.maximalIdeal P_M; set 𝔪' := IsLocalRing.maximalIdeal (P_M ⧸ I_M)
  let π : P_M →+* P_M ⧸ I_M := Ideal.Quotient.mk I_M
  have hI_le_𝔪 : I_M ≤ 𝔪 :=
    IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  have h𝔪'_eq : 𝔪' = 𝔪.map π := (@IsLocalRing.map_maximalIdeal_of_surjective P_M (P_M ⧸ I_M)
    _ _ _ _ π (Ideal.Quotient.mk_surjective (I := I_M))).symm
  have hcomap_eq : 𝔪'.comap π = RingHom.ker π ⊔ 𝔪 := by
    rw [h𝔪'_eq, Ideal.comap_map_of_surjective' π
      (Ideal.Quotient.mk_surjective (I := I_M)), Ideal.mk_ker, sup_comm]
  let φ : 𝔪.Cotangent →ₗ[P_M] 𝔪'.Cotangent := Ideal.mapCotangent 𝔪 𝔪'
    (Algebra.ofId P_M (P_M ⧸ I_M)) (le_of_le_of_eq le_sup_right hcomap_eq.symm)
  have hφ_ker : LinearMap.ker φ = (Submodule.comap 𝔪.subtype I_M).map 𝔪.toCotangent := by
    rw [Ideal.mapCotangent_ker_of_surjective (Ideal.Quotient.mk_surjective (I := I_M)) hcomap_eq,
      show RingHom.ker (algebraMap P_M (P_M ⧸ I_M)) = I_M from Ideal.mk_ker, inf_of_le_left hI_le_𝔪]
  let e_res : IsLocalRing.ResidueField P_M ≃+* IsLocalRing.ResidueField (P_M ⧸ I_M) :=
    (DoubleQuot.quotQuotEquivQuotOfLE hI_le_𝔪).symm.trans (Ideal.quotEquivOfEq h𝔪'_eq.symm)
  let _ : Module (IsLocalRing.ResidueField P_M) (IsLocalRing.CotangentSpace (P_M ⧸ I_M)) :=
    Module.compHom (IsLocalRing.CotangentSpace (P_M ⧸ I_M)) e_res.toRingHom
  let φ_lin : IsLocalRing.CotangentSpace P_M →ₗ[IsLocalRing.ResidueField P_M]
      IsLocalRing.CotangentSpace (P_M ⧸ I_M) :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := 𝔪) r; exact φ.map_smul a x }
  have hker_res : Module.finrank (IsLocalRing.ResidueField P_M) (LinearMap.ker φ_lin) = Z.card := by
    let _ : Module K (LinearMap.ker φ_lin) :=
      Module.compHom (LinearMap.ker φ_lin) (algebraMap K (IsLocalRing.ResidueField P_M))
    have _ : IsScalarTower K (IsLocalRing.ResidueField P_M) (LinearMap.ker φ_lin) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let toKer : LinearMap.ker φ_lin →ₗ[K]
        ((Submodule.comap 𝔪.subtype I_M).restrictScalars K).map
          (𝔪.toCotangent.restrictScalars K) :=
      { toFun := fun x ↦ ⟨x.1, by
          have hx : x.1 ∈ LinearMap.ker φ := x.2
          rw [hφ_ker] at hx; obtain ⟨y, hy, hxy⟩ := hx; exact ⟨y, hy, hxy⟩⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun a x ↦ Subtype.ext <| by
          change (algebraMap K (IsLocalRing.ResidueField P_M) a • x.1 : 𝔪.Cotangent) = a • x.1
          rw [IsScalarTower.algebraMap_apply K P_M (IsLocalRing.ResidueField P_M),
            algebraMap_smul, algebraMap_smul] }
    let e_ker := LinearEquiv.ofBijective toKer
      ⟨fun x₁ x₂ h ↦ Subtype.ext (congrArg
        (Subtype.val : ((Submodule.comap 𝔪.subtype I_M).restrictScalars K).map
          (𝔪.toCotangent.restrictScalars K) → 𝔪.Cotangent) h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨z, hz, hzy⟩ := hy; refine ⟨⟨𝔪.toCotangent z, ?_⟩, Subtype.ext hzy⟩
        change 𝔪.toCotangent z ∈ LinearMap.ker φ; rw [hφ_ker]; exact ⟨z, hz, rfl⟩⟩
    rw [finrank_residueField_idealOfVars_eq, e_ker.finrank_eq,
      ← map_cotangentLocalizationEquiv_eq hIM, LinearEquiv.finrank_map_eq]
    rw [← map_cotangentIdealOfVarsEquiv_eq_linearPart hIM, LinearEquiv.finrank_map_eq] at hfinrank
    exact hfinrank
  have hcot_PM : Module.finrank (IsLocalRing.ResidueField P_M)
      (IsLocalRing.CotangentSpace P_M) = Fintype.card σ := by
    have _ : IsScalarTower K (IsLocalRing.ResidueField (HomogLoc σ K))
        (IsLocalRing.CotangentSpace (HomogLoc σ K)) :=
      ⟨fun a b x ↦ by
        rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_apply K (HomogLoc σ K)
          (IsLocalRing.ResidueField (HomogLoc σ K)), algebraMap_smul, algebraMap_smul]⟩
    rw [finrank_residueField_idealOfVars_eq (W := IsLocalRing.CotangentSpace (HomogLoc σ K)),
      ← (cotangentLocalizationEquiv σ K).finrank_eq,
      (cotangentIdealOfVarsEquiv σ K).finrank_eq, Module.finrank_pi]
  have hcot_quot : Module.finrank (IsLocalRing.ResidueField (P_M ⧸ I_M))
      (IsLocalRing.CotangentSpace (P_M ⧸ I_M)) + Z.card = Fintype.card σ := by
    have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ_lin)
    rwa [LinearEquiv.finrank_eq (φ_lin.quotKerEquivOfSurjective
      (show Function.Surjective ⇑φ_lin from Ideal.mapCotangent_surjective_of_comap_eq
        (Ideal.Quotient.mk_surjective (I := I_M)) hcomap_eq)),
      hker_res, hcot_PM, finrank_compHom_of_ringEquiv e_res] at hsum
  have hdim_quot : ringKrullDim (P_M ⧸ I_M) = Module.finrank
      (IsLocalRing.ResidueField (P_M ⧸ I_M)) (IsLocalRing.CotangentSpace (P_M ⧸ I_M)) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace (P_M ⧸ I_M)).mp hreg).symm
  obtain ⟨m, hm⟩ := hsep
  obtain ⟨h, _, _, _, hred_union⟩ := ((char_isIdealSepTermOrder hIM m).out 1 4).mp hm
  have hsep_sub : sepSet Z h ⊆ I := fun _ hg ↦ hred_union.isGroebnerBasis.subset (Or.inl hg)
  set J := I_M.comap (algebraMap (MvPolynomial σ K) P_M); have hIJ : I ≤ J := Ideal.le_comap_map
  have hcard_split : Z.card + Fintype.card (ComplVars Z) = Fintype.card σ := by
    rw [← Fintype.card_coe Z, ← Fintype.card_sum, Fintype.card_congr (partitionEquiv Z)]
  have hdim_Y_card : ringKrullDim (P_M ⧸ I_M) = Fintype.card (ComplVars Z) := by
    rw [hdim_quot]; exact_mod_cast (by omega : Module.finrank _ _ = Fintype.card (ComplVars Z))
  have helimJ_bot : elimIdeal Z J = ⊥ := by
    by_contra hne; obtain ⟨g, hgJ, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hdim_PY : ringKrullDim (MvPolynomial (ComplVars Z) K) = Fintype.card (ComplVars Z) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add, Nat.card_eq_fintype_card]
    have hbad : (Fintype.card (ComplVars Z) : WithBot ℕ∞) + 1 ≤ Fintype.card (ComplVars Z) := by
      conv_lhs => rw [← hdim_Y_card]
      conv_rhs => rw [← hdim_PY]
      exact (add_le_add_left ((ringKrullDim_quotient_localization_le P_M M I_M).trans
        (ringKrullDim_eq_of_ringEquiv (sepReembedding (hsep_sub.trans hIJ)).toRingEquiv).le)
        1).trans ((add_le_add_left (ringKrullDim_le_of_surjective _
          (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).2 hgJ))) 1).trans
          (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hg0)))
    norm_cast at hbad; omega
  have hb := eq_bot_iff.2 ((Ideal.comap_mono hIJ).trans (eq_bot_iff.1 helimJ_bot))
  exact ⟨by rw [hdim_quot, ← Nat.cast_add, add_comm, hcot_quot], hb,
    ⟨(sepReembedding hsep_sub).trans ((Ideal.quotientEquivAlgOfEq K hb).trans
      { toRingEquiv := RingEquiv.quotientBot _, commutes' := fun _ ↦ rfl })⟩⟩

/-- Canonical $K$-algebra re-embedding $(P / I) \simeqₐ[K] \widehat{P}$ into a polynomial ring
induced by `idealSepReembedding` when the hypotheses of `affineSpaceCriterion` hold. -/
noncomputable def affineSpaceReembedding {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) (hsep : IsIdealSep Z I)
    (hreg : IsRegularLocalRing (Localization.AtPrime (idealOfVars σ K) ⧸
      Ideal.map (algebraMap (MvPolynomial σ K)
        (Localization.AtPrime (idealOfVars σ K))) I))
    (hfinrank : Module.finrank K (linearPart I) = Z.card) :
    (MvPolynomial σ K ⧸ I) ≃ₐ[K] MvPolynomial (ComplVars Z) K :=
  (idealSepReembedding hIM hsep).trans
    ((Ideal.quotientEquivAlgOfEq K (affineSpaceCriterion hIM hsep hreg hfinrank).2.1).trans
      { toRingEquiv := RingEquiv.quotientBot _, commutes' := fun _ ↦ rfl })

end AffineSpaceCriterion

/-! ### 5. Joint Non-Vacuity of `affineSpaceCriterion` on `ex26Z` and `ex26F` -/

section ExampleAffineSpace

/-- Joint non-vacuity of `affineSpaceCriterion` on the smooth rational curve
$I = \langle x^2 - x - y, y^2 - z \rangle \subseteq \mathbb{Q}[x, y, z]$ with $Z = \{y, z\}$:
all four hypotheses (`I ≤ idealOfVars`, `IsIdealSep`, `IsRegularLocalRing (P_M ⧸ I_M)`, and
`finrank ℚ (linearPart I) = 2`) hold simultaneously, yielding Krull dimension `1`,
`elimIdeal ex26Z I = ⊥`, and `(ℚ[x, y, z] ⧸ I) ≃ₐ[ℚ] ℚ[ComplVars ex26Z]`. -/
theorem example2_6_affineSpaceCriterion :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span (Set.range ex26F)
    let P_M := Localization.AtPrime (idealOfVars (Fin 3) ℚ)
    let I_M := Ideal.map (algebraMap (MvPolynomial (Fin 3) ℚ) P_M) I
    I ≤ idealOfVars (Fin 3) ℚ ∧
      IsIdealSep ex26Z I ∧
      IsRegularLocalRing (P_M ⧸ I_M) ∧
      Module.finrank ℚ (linearPart I) = ex26Z.card ∧
      (ex26Z.card : WithBot ℕ∞) + ringKrullDim (P_M ⧸ I_M) = 3 ∧
      elimIdeal ex26Z I = ⊥ ∧
      Nonempty ((MvPolynomial (Fin 3) ℚ ⧸ I) ≃ₐ[ℚ] MvPolynomial (ComplVars ex26Z) ℚ) := by
  intro I P_M I_M
  let z₁ : ex26Z := ⟨1, by decide⟩
  let z₂ : ex26Z := ⟨2, by decide⟩
  have hf1 : ex26F z₁ = X 0 ^ 2 - X 0 - X 1 := rfl
  have hf2 : ex26F z₂ = X 1 ^ 2 - X 2 := by
    change (if z₂.1 = 1 then X 0 ^ 2 - X 0 - X 1 else X 1 ^ 2 - X 2) = _
    exact ite_eq_right_iff.2 fun h ↦ absurd h (by decide)
  have hrange : Set.range ex26F = {ex26F z₁, ex26F z₂} := by
    ext p; constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have h12 : i = 1 ∨ i = 2 := by revert hi; fin_cases i <;> decide
      rcases h12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨z₁, rfl⟩
      · exact ⟨z₂, rfl⟩
  have hf1M : ex26F z₁ ∈ idealOfVars (Fin 3) ℚ := by
    rw [hf1, mem_idealOfVars_iff]
    change constantCoeff (X 0 ^ 2 - X 0 - X 1 : MvPolynomial (Fin 3) ℚ) = 0; simp
  have hf2M : ex26F z₂ ∈ idealOfVars (Fin 3) ℚ := by
    rw [hf2, mem_idealOfVars_iff]
    change constantCoeff (X 1 ^ 2 - X 2 : MvPolynomial (Fin 3) ℚ) = 0; simp
  have hgenM : Set.range ex26F ⊆ idealOfVars (Fin 3) ℚ := by
    rw [hrange]; rintro p (rfl | rfl) <;> assumption
  have hIM : I ≤ idealOfVars (Fin 3) ℚ := Ideal.span_le.2 hgenM
  have hsep : IsIdealSep ex26Z I := by
    let m := blockElimOrder ex26Z MonomialOrder.lex MonomialOrder.lex
    exact ⟨m, (example2_6_isEliminationOrder_mem_sepOrders m
      (isEliminationOrder_blockElimOrder ex26Z _ _)).isIdealSepTermOrder⟩
  -- Identify I = ker φ for the polynomial parametrization (t, t^2 - t, (t^2 - t)^2)
  let φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ 2 - Polynomial.X,
      (Polynomial.X ^ 2 - Polynomial.X) ^ 2]
  let ψ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ := Polynomial.aeval (X 0)
  have hf1_mem : ex26F z₁ ∈ I := Ideal.subset_span ⟨z₁, rfl⟩
  have hf2_mem : ex26F z₂ ∈ I := Ideal.subset_span ⟨z₂, rfl⟩
  have hsub_mem : ∀ p : MvPolynomial (Fin 3) ℚ, p - ψ (φ p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ, ψ]
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
    | mul_X p i hp =>
      have hXi : X i - ψ (φ (X i)) ∈ I := by
        fin_cases i
        · simp [φ, ψ]
        · change (X 1 : MvPolynomial (Fin 3) ℚ) - ψ (φ (X 1)) ∈ I
          have heq : (X 1 : MvPolynomial (Fin 3) ℚ) - ψ (φ (X 1)) = -ex26F z₁ := by
            simp only [φ, ψ, hf1, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
              map_sub, map_pow, Polynomial.aeval_X]; ring
          rw [heq]; exact I.neg_mem hf1_mem
        · change (X 2 : MvPolynomial (Fin 3) ℚ) - ψ (φ (X 2)) ∈ I
          have heq : (X 2 : MvPolynomial (Fin 3) ℚ) - ψ (φ (X 2)) =
              -ex26F z₂ - (X 1 + X 0 ^ 2 - X 0) * ex26F z₁ := by
            simp only [φ, ψ, hf1, hf2, aeval_X, Matrix.cons_val, map_sub, map_pow,
              Polynomial.aeval_X]; ring
          rw [heq]; exact I.sub_mem (I.neg_mem hf2_mem) (I.mul_mem_left _ hf1_mem)
      have hid : p * X i - ψ (φ (p * X i)) =
          (p - ψ (φ p)) * X i + ψ (φ p) * (X i - ψ (φ (X i))) := by
        simp only [map_mul]; ring
      rw [hid]; exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ hXi)
  have hI_ker : I = RingHom.ker φ.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le, hrange]
      rintro p (rfl | rfl)
      · change φ (ex26F z₁) = 0; rw [hf1]; simp [φ]
      · change φ (ex26F z₂) = 0; rw [hf2]; simp [φ]
    · intro p hp
      have hp0 : φ p = 0 := hp
      have hm := hsub_mem p
      rwa [hp0, map_zero, sub_zero] at hm
  have hI_prime : I.IsPrime := hI_ker ▸ RingHom.ker_isPrime φ.toRingHom
  have hX0_notMem : (X 0 : MvPolynomial (Fin 3) ℚ) ∉ I := by
    rw [hI_ker]; intro h0
    have hX : φ (X 0) = 0 := h0
    simp only [φ, aeval_X, Matrix.cons_val_zero] at hX
    exact Polynomial.X_ne_zero hX
  let M := idealOfVars (Fin 3) ℚ
  let ι := algebraMap (MvPolynomial (Fin 3) ℚ) P_M
  have hdisj : Disjoint (M.primeCompl : Set (MvPolynomial (Fin 3) ℚ)) (I : Set _) :=
    Set.disjoint_left.2 fun s hs hsI ↦ hs (hIM hsI)
  have _ : I_M.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl P_M I hI_prime hdisj
  have _ : IsDomain (P_M ⧸ I_M) := Ideal.Quotient.isDomain I_M
  let π : P_M →+* P_M ⧸ I_M := Ideal.Quotient.mk I_M
  have _ : IsLocalRing (P_M ⧸ I_M) := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing P_M := IsLocalization.isNoetherianRing M.primeCompl P_M inferInstance
  have hπX0_ne : π (ι (X 0)) ≠ 0 := by
    intro h0
    have hmem : ι (X 0) ∈ I_M := (Ideal.Quotient.eq_zero_iff_mem).1 h0
    obtain ⟨⟨⟨y, hy⟩, s⟩, hys⟩ :=
      (IsLocalization.mem_map_algebraMap_iff M.primeCompl P_M).1 hmem
    have hys' : ι y = ι (X 0 * s.1) := by simpa [ι, map_mul] using hys.symm
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M.primeCompl P_M).1 hys'
    have hprod : ((u.1 * s.1) * X 0 : MvPolynomial (Fin 3) ℚ) ∈ I := by
      have heq : (u.1 * s.1) * X 0 = u.1 * y := by linear_combination -hu
      rw [heq]; exact I.mul_mem_left _ hy
    exact (hI_prime.mem_or_mem hprod).elim
      (fun hus ↦ (M.primeCompl.mul_mem u.2 s.2) (hIM hus)) hX0_notMem
  have hpoly_sub_eval : ∀ q : Polynomial ℚ, ∃ r : Polynomial ℚ,
      q - Polynomial.C (q.eval 0) = Polynomial.X * r := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      obtain ⟨r₁, hr₁⟩ := hp₁
      obtain ⟨r₂, hr₂⟩ := hp₂
      refine ⟨r₁ + r₂, ?_⟩
      rw [Polynomial.eval_add, map_add, mul_add]
      linear_combination hr₁ + hr₂
    | monomial n a =>
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ n =>
        refine ⟨Polynomial.monomial n a, ?_⟩
        rw [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero n), mul_zero, map_zero, sub_zero,
          ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']
        ring
  have hM_le : M ≤ I ⊔ Ideal.span {X 0} := by
    intro f hfM
    have hψ_mem : ψ (φ f) ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ)} := by
      have hc0 : constantCoeff (ψ (φ f)) = 0 := by
        have hdiffM : f - ψ (φ f) ∈ M := hIM (hsub_mem f)
        have h1 : constantCoeff f = 0 := mem_idealOfVars_iff.1 hfM
        have h2 : constantCoeff (f - ψ (φ f)) = 0 := mem_idealOfVars_iff.1 hdiffM
        rw [map_sub, h1, zero_sub, neg_eq_zero] at h2; exact h2
      have hev0 : (φ f).eval 0 = 0 := by
        have hc_eq : constantCoeff (ψ (φ f)) = (φ f).eval 0 := by
          induction (φ f) using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n a => cases n <;> simp [ψ, Polynomial.eval_monomial]
        linarith
      obtain ⟨r, hr⟩ := hpoly_sub_eval (φ f)
      rw [hev0, map_zero, sub_zero] at hr
      have hψ_eq : ψ (φ f) = ψ r * X 0 := by
        conv_lhs => rw [hr]
        simp [ψ, map_mul, mul_comm]
      rw [hψ_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [show f = (f - ψ (φ f)) + ψ (φ f) by ring]
    exact Submodule.add_mem_sup (hsub_mem f) hψ_mem
  have hmax_eq : IsLocalRing.maximalIdeal (P_M ⧸ I_M) = Ideal.span {π (ι (X 0))} := by
    have h1 : IsLocalRing.maximalIdeal (P_M ⧸ I_M) = (IsLocalRing.maximalIdeal P_M).map π :=
      (IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).symm
    have h2 : IsLocalRing.maximalIdeal P_M = M.map ι :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal M P_M).symm
    rw [h1, h2, Ideal.map_map]
    apply le_antisymm
    · refine (Ideal.map_mono hM_le).trans ?_
      rw [Ideal.map_sup]
      refine sup_le ?_ ?_
      · rw [← Ideal.map_map, Ideal.map_le_iff_le_comap]
        intro z hz
        rw [Ideal.mem_comap]
        change Ideal.Quotient.mk I_M z ∈ _
        rw [(Ideal.Quotient.eq_zero_iff_mem).2 hz]
        exact Ideal.zero_mem _
      · rw [Ideal.map_span, Set.image_singleton]
        exact le_rfl
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem (π.comp ι) (X_mem_idealOfVars 0)
  have hreg : IsRegularLocalRing (P_M ⧸ I_M) :=
    TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
      (mem_nonZeroDivisors_of_ne_zero hπX0_ne) hmax_eq
  -- Compute finrank ℚ (linearPart I) = 2 = ex26Z.card
  have hfinrank : Module.finrank ℚ (linearPart I) = ex26Z.card := by
    let v₁ : Fin 3 → ℚ := linearPartMap (Fin 3) ℚ (ex26F z₁)
    let v₂ : Fin 3 → ℚ := linearPartMap (Fin 3) ℚ (ex26F z₂)
    have hv1_0 : v₁ 0 = -1 := by
      change (ex26F z₁).coeff (Finsupp.single 0 1) = -1
      rw [hf1, X_pow_eq_monomial]; simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
    have hv1_2 : v₁ 2 = 0 := by
      change (ex26F z₁).coeff (Finsupp.single 2 1) = 0
      rw [hf1, X_pow_eq_monomial]; simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
    have hv2_0 : v₂ 0 = 0 := by
      change (ex26F z₂).coeff (Finsupp.single 0 1) = 0
      rw [hf2, X_pow_eq_monomial]; simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
    have hv2_2 : v₂ 2 = -1 := by
      change (ex26F z₂).coeff (Finsupp.single 2 1) = -1
      rw [hf2, X_pow_eq_monomial]; simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
    have hlin_eq : linearPart I = Submodule.span ℚ {v₁, v₂} := by
      rw [linearPart_span hgenM, hrange, Set.image_pair]
    have hv1_mem : v₁ ∈ linearPart I := hlin_eq ▸ Submodule.subset_span (Or.inl rfl)
    have hv2_mem : v₂ ∈ linearPart I := hlin_eq ▸ Submodule.subset_span (Or.inr rfl)
    let L : (Fin 2 → ℚ) →ₗ[ℚ] linearPart I :=
      { toFun := fun c ↦ ⟨c 0 • v₁ + c 1 • v₂,
          add_mem (Submodule.smul_mem _ _ hv1_mem) (Submodule.smul_mem _ _ hv2_mem)⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun r a ↦ Subtype.ext (by simp [smul_add, mul_smul]) }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hc' : c 0 • v₁ + c 1 • v₂ = 0 := congrArg Subtype.val hc
      have hc0 := congrFun hc' 0
      have hc2 := congrFun hc' 2
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        hv1_0, hv1_2, hv2_0, hv2_2] at hc0 hc2
      have h0 : c 0 = 0 := by linarith
      have h1 : c 1 = 0 := by linarith
      ext i; fin_cases i <;> assumption
    have hLsurj : Function.Surjective L := by
      rintro ⟨w, hw⟩
      have hw' : w ∈ Submodule.span ℚ {v₁, v₂} := hlin_eq ▸ hw
      have hsub : Submodule.span ℚ {v₁, v₂} ≤ LinearMap.range ((linearPart I).subtype.comp L) := by
        rw [Submodule.span_le]
        rintro u (rfl | rfl)
        · exact ⟨![1, 0], by simp [L]⟩
        · exact ⟨![0, 1], by simp [L]⟩
      obtain ⟨c, hc⟩ := hsub hw'
      exact ⟨c, Subtype.ext hc⟩
    have hcard : ex26Z.card = 2 := by decide
    rw [hcard, ← (LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩).finrank_eq, Module.finrank_fin_fun]
  obtain ⟨hdim, helim, hnonempty⟩ := affineSpaceCriterion hIM hsep hreg hfinrank
  exact ⟨hIM, hsep, hreg, hfinrank, by simpa using hdim, helim, hnonempty⟩

end ExampleAffineSpace

/-! ### 6. Example 6.6 (``): Optimal Re-Embedding with `s < dim` -/

section ExampleOptBiggerThanS

/-- Variable subset `Z = {0}` (`{x}`) in `ℚ[x, y]`. -/
def ex66Z : Finset (Fin 2) := {0}

/-- The ideal `I = ⟨x - y^2, y - x⟩` in `ℚ[x, y]`. -/
noncomputable def ex66I : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 - X 1 ^ 2, X 1 - X 0}

/-- The ideal `ex66I` lies inside the homogeneous maximal ideal `idealOfVars (Fin 2) ℚ`. -/
theorem ex66I_le_idealOfVars : ex66I ≤ idealOfVars (Fin 2) ℚ := by
  refine Ideal.span_le.2 ?_
  rintro p (rfl | rfl) <;> rw [SetLike.mem_coe, mem_idealOfVars_iff] <;> simp

/-- The linear part `linearPart ex66I` equals `⊤` (all of `Fin 2 → ℚ`). -/
theorem example6_6_linearPart_eq_top : linearPart ex66I = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let v₁ : Fin 2 → ℚ := linearPartMap (Fin 2) ℚ (X 0 - X 1 ^ 2)
  let v₂ : Fin 2 → ℚ := linearPartMap (Fin 2) ℚ (X 1 - X 0)
  have hv1_mem : v₁ ∈ linearPart ex66I :=
    ⟨X 0 - X 1 ^ 2, Ideal.subset_span (Or.inl rfl), rfl⟩
  have hv2_mem : v₂ ∈ linearPart ex66I :=
    ⟨X 1 - X 0, Ideal.subset_span (Or.inr rfl), rfl⟩
  have hv1_0 : v₁ 0 = 1 := by
    change (X 0 - X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 1
    rw [X_pow_eq_monomial]; simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
  have hv1_1 : v₁ 1 = 0 := by
    change (X 0 - X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 1) = 0
    rw [X_pow_eq_monomial]; simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
  have hv2_0 : v₂ 0 = -1 := by
    change (X 1 - X 0 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = -1
    simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
  have hv2_1 : v₂ 1 = 1 := by
    change (X 1 - X 0 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 1) = 1
    simp [X, coeff_monomial, Finsupp.single_eq_single_iff]
  have hmem : (w 0 + w 1) • v₁ + w 1 • v₂ ∈ linearPart ex66I :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv1_mem) (Submodule.smul_mem _ _ hv2_mem)
  have heq : (w 0 + w 1) • v₁ + w 1 • v₂ = w := by
    ext i; fin_cases i <;> simp [hv1_0, hv1_1, hv2_0, hv2_1]
  exact heq ▸ hmem

/-- The dimension of `linearPart ex66I` over `ℚ` equals `2`. -/
theorem example6_6_finrank_linearPart : Module.finrank ℚ (linearPart ex66I) = 2 := by
  rw [example6_6_linearPart_eq_top, finrank_top, Module.finrank_fin_fun]

/-- The strict inequality `ex66Z.card < Module.finrank ℚ (linearPart ex66I)` (`1 < 2`). -/
theorem example6_6_card_lt_finrank_linearPart :
    ex66Z.card < Module.finrank ℚ (linearPart ex66I) := by
  rw [example6_6_finrank_linearPart]; decide

/-- `ex66I` is `ex66Z`-separating (witnessed by `X 0 - X 1 ∈ ex66I` and `blockElimOrder`). -/
theorem example6_6_isIdealSep : IsIdealSep ex66Z ex66I := by
  let m : MonomialOrder.{0, 0} (Fin 2) :=
    blockElimOrder ex66Z MonomialOrder.lex MonomialOrder.lex
  have hm : IsEliminationOrder ex66Z m :=
    isEliminationOrder_blockElimOrder ex66Z MonomialOrder.lex MonomialOrder.lex
  let y₁ : ComplVars ex66Z := ⟨1, by decide⟩
  let h : ex66Z → MvPolynomial (ComplVars ex66Z) ℚ := fun _ ↦ X y₁
  refine ⟨m, ((char_isIdealSepTermOrder ex66I_le_idealOfVars m).out 2 1).mp ?_⟩
  refine ⟨sepPoly ex66Z h, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hz0 : z.1 = 0 := Finset.mem_singleton.1 z.2
    have helim : elimRename ex66Z ℚ (X y₁) = (X 1 : MvPolynomial (Fin 2) ℚ) :=
      rename_X Subtype.val y₁
    have hsep : sepPoly ex66Z h z = -(X 1 - X 0) := by
      change X z.1 - elimRename ex66Z ℚ (X y₁) = _
      rw [hz0, helim, neg_sub]
    rw [hsep]
    exact ex66I.neg_mem (Ideal.subset_span (Or.inr rfl))
  · have hdeg := hm.degree_X_sub_elimRename z (h z)
    refine ⟨fun h0 ↦ ?_, hdeg⟩
    change X z.1 - elimRename ex66Z ℚ (h z) = 0 at h0
    rw [h0, m.degree_zero] at hdeg
    exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ℕ)) hdeg.symm

/-- The elimination ideal `elimIdeal ex66Z ex66I` equals `⟨y - y^2⟩`. -/
theorem example6_6_elimIdeal_eq :
    elimIdeal ex66Z ex66I =
      Ideal.span {X ⟨1, by decide⟩ - X ⟨1, by decide⟩ ^ 2} := by
  let y₁ : ComplVars ex66Z := ⟨1, by decide⟩
  apply le_antisymm
  · intro g hg
    have hgI : elimRename ex66Z ℚ g ∈ ex66I := (mem_elimIdeal_iff ex66Z).1 hg
    let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (ComplVars ex66Z) ℚ :=
      MvPolynomial.aeval (fun _ : Fin 2 ↦ (X y₁ : MvPolynomial (ComplVars ex66Z) ℚ))
    have hker : ex66I ≤ Ideal.comap ψ.toRingHom (Ideal.span {X y₁ - X y₁ ^ 2}) := by
      rw [ex66I, Ideal.span_le]
      rintro p (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        change ψ (X 0 - X 1 ^ 2) ∈ Ideal.span {X y₁ - X y₁ ^ 2}
        simp only [map_sub, map_pow, ψ, aeval_X]
        exact Ideal.subset_span rfl
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        change ψ (X 1 - X 0) ∈ Ideal.span {X y₁ - X y₁ ^ 2}
        simp only [map_sub, ψ, aeval_X, sub_self]
        exact Ideal.zero_mem _
    have hcomp : ψ.comp (elimRename ex66Z ℚ) =
        AlgHom.id ℚ (MvPolynomial (ComplVars ex66Z) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro y
      have hy : y = y₁ := by
        rcases y with ⟨i, hi⟩
        have hi1 : i = 1 := by
          fin_cases i
          · exact absurd (Finset.mem_singleton_self 0) hi
          · rfl
        exact Subtype.ext hi1
      rw [AlgHom.comp_apply, elimRename_eq, rename_X, AlgHom.id_apply]
      simp [ψ, hy]
    have hψg : ψ (elimRename ex66Z ℚ g) = g := DFunLike.congr_fun hcomp g
    rw [← hψg]
    exact hker hgI
  · rw [Ideal.span_singleton_le_iff_mem, mem_elimIdeal_iff]
    have hren : elimRename ex66Z ℚ (X y₁ - X y₁ ^ 2) =
        (X 0 - X 1 ^ 2) + (X 1 - X 0 : MvPolynomial (Fin 2) ℚ) := by
      have helim : elimRename ex66Z ℚ (X y₁) = (X 1 : MvPolynomial (Fin 2) ℚ) :=
        rename_X Subtype.val y₁
      rw [map_sub, map_pow, helim]
      ring
    rw [hren]
    exact ex66I.add_mem (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))

/-- Explicit $Z$-separating re-embedding
$\Phi : \mathbb{Q}[x, y] / \langle x - y^2, y - x \rangle \simeqₐ[\mathbb{Q}]
\mathbb{Q}[y] / \langle y - y^2 \rangle$. -/
noncomputable def example6_6_reembedding :
    (MvPolynomial (Fin 2) ℚ ⧸ ex66I) ≃ₐ[ℚ]
      (MvPolynomial (ComplVars ex66Z) ℚ ⧸
        (Ideal.span {X ⟨1, by decide⟩ - X ⟨1, by decide⟩ ^ 2} :
          Ideal (MvPolynomial (ComplVars ex66Z) ℚ))) :=
  (idealSepReembedding ex66I_le_idealOfVars example6_6_isIdealSep).trans
    (Ideal.quotientEquivAlgOfEq ℚ example6_6_elimIdeal_eq)

private lemma ex66_quot_nontrivial :
    Nontrivial (MvPolynomial (Fin 2) ℚ ⧸ ex66I) := by
  let y₁ : ComplVars ex66Z := ⟨1, by decide⟩
  let J : Ideal (MvPolynomial (ComplVars ex66Z) ℚ) := Ideal.span {X y₁ - X y₁ ^ 2}
  let ev1 : MvPolynomial (ComplVars ex66Z) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ ↦ 1)
  have hker : J ≤ RingHom.ker ev1.toRingHom := by
    rw [Ideal.span_le]
    rintro p rfl
    change ev1 (X y₁ - X y₁ ^ 2) = 0
    simp [ev1]
  have h1_notMem : (1 : MvPolynomial (ComplVars ex66Z) ℚ) ∉ J := by
    intro h1
    have h0 := hker h1
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at h0
    exact one_ne_zero h0
  have _ : Nontrivial (MvPolynomial (ComplVars ex66Z) ℚ ⧸ J) :=
    (Ideal.Quotient.nontrivial_iff).2 fun htop ↦ h1_notMem (htop ▸ Submodule.mem_top)
  exact example6_6_reembedding.toEquiv.nontrivial

/-- Neither `ℚ[y] / ⟨y - y^2⟩` nor `ℚ[x, y] / ex66I` is an integral domain. -/
theorem example6_6_not_isDomain :
    ¬ IsDomain (MvPolynomial (ComplVars ex66Z) ℚ ⧸
      (Ideal.span {X ⟨1, by decide⟩ - X ⟨1, by decide⟩ ^ 2} :
        Ideal (MvPolynomial (ComplVars ex66Z) ℚ))) ∧
      ¬ IsDomain (MvPolynomial (Fin 2) ℚ ⧸ ex66I) := by
  let y₁ : ComplVars ex66Z := ⟨1, by decide⟩
  let J : Ideal (MvPolynomial (ComplVars ex66Z) ℚ) := Ideal.span {X y₁ - X y₁ ^ 2}
  let ev0 : MvPolynomial (ComplVars ex66Z) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ ↦ 0)
  let ev1 : MvPolynomial (ComplVars ex66Z) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ ↦ 1)
  have hker0 : J ≤ RingHom.ker ev0.toRingHom := by
    rw [Ideal.span_le]; rintro p rfl; change ev0 (X y₁ - X y₁ ^ 2) = 0; simp [ev0]
  have hker1 : J ≤ RingHom.ker ev1.toRingHom := by
    rw [Ideal.span_le]; rintro p rfl; change ev1 (X y₁ - X y₁ ^ 2) = 0; simp [ev1]
  let a : MvPolynomial (ComplVars ex66Z) ℚ ⧸ J := Ideal.Quotient.mk J (X y₁)
  let b : MvPolynomial (ComplVars ex66Z) ℚ ⧸ J := Ideal.Quotient.mk J (1 - X y₁)
  have ha : a ≠ 0 := by
    intro h0
    have hmem := hker1 ((Ideal.Quotient.eq_zero_iff_mem).1 h0)
    simp [ev1] at hmem
  have hb : b ≠ 0 := by
    intro h0
    have hmem := hker0 ((Ideal.Quotient.eq_zero_iff_mem).1 h0)
    simp [ev0] at hmem
  have hab : a * b = 0 := by
    change Ideal.Quotient.mk J (X y₁) * Ideal.Quotient.mk J (1 - X y₁) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      show (X y₁ : MvPolynomial (ComplVars ex66Z) ℚ) * (1 - X y₁) = X y₁ - X y₁ ^ 2 by ring]
    exact Ideal.subset_span rfl
  have hnotR : ¬ IsDomain (MvPolynomial (ComplVars ex66Z) ℚ ⧸ J) := fun _ ↦
    (mul_eq_zero.1 hab).elim ha hb
  exact ⟨hnotR, fun _ ↦ hnotR ((example6_6_reembedding.toMulEquiv.isDomain_iff).mp inferInstance)⟩

/-- Optimality of `example6_6_reembedding`: `ℚ[x, y] / ex66I` cannot be isomorphic to any
0-dimensional quotient `MvPolynomial τ ℚ ⧸ I'` (with `IsEmpty τ`) or to `ℚ`. -/
theorem example6_6_optimal :
    (∀ {τ : Type*} [IsEmpty τ] (I' : Ideal (MvPolynomial τ ℚ)),
      IsEmpty ((MvPolynomial (Fin 2) ℚ ⧸ ex66I) ≃ₐ[ℚ] (MvPolynomial τ ℚ ⧸ I'))) ∧
      IsEmpty ((MvPolynomial (Fin 2) ℚ ⧸ ex66I) ≃ₐ[ℚ] ℚ) := by
  have hnt := ex66_quot_nontrivial
  have hnotDom := example6_6_not_isDomain.2
  refine ⟨fun {τ} _ I' ↦ ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · by_cases h1 : (1 : MvPolynomial τ ℚ) ∈ I'
    · have htop : I' = ⊤ := (Ideal.eq_top_iff_one I').2 h1
      obtain ⟨x, y, hxy⟩ := hnt
      obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (I := I') (e x)
      obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective (I := I') (e y)
      have heq : e x = e y := by
        rw [← hx₀, ← hy₀]
        exact Ideal.Quotient.eq.2 (htop ▸ Submodule.mem_top)
      exact hxy (e.injective heq)
    · have hbot : I' = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        by_contra hp0
        rw [MvPolynomial.eq_C_of_isEmpty p] at hp hp0
        have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp0 (by simp [hc])
        have h1' : (1 : MvPolynomial τ ℚ) ∈ I' := by
          have heq : (1 : MvPolynomial τ ℚ) = C (p.coeff 0)⁻¹ * C (p.coeff 0) := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
          rw [heq]
          exact I'.mul_mem_left _ hp
        exact h1 h1'
      have _ : I'.IsPrime := hbot ▸
        ⟨bot_ne_top, fun hab ↦ mul_eq_zero.1 (Ideal.mem_bot.1 hab)⟩
      have _ : IsDomain (MvPolynomial τ ℚ ⧸ I') := Ideal.Quotient.isDomain I'
      exact hnotDom ((e.toMulEquiv.isDomain_iff).mpr inferInstance)
  · exact hnotDom ((e.toMulEquiv.isDomain_iff).mpr inferInstance)

end ExampleOptBiggerThanS

end Papers.arxiv_2110_05385
