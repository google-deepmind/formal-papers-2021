module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald S. Passman, "On the counterexamples
   to the unit conjecture for group rings", arXiv:2108.06570, https://arxiv.org/abs/2108.06570.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.GroupTheory.Coset.Basic

/-!
# Finite-Index Subgroup Matrix Embeddings and Trivariate Laurent Specializations

This module develops the group-ring unit predicates, the general right-multiplication matrix
embedding for arbitrary finite-index subgroups, and the trivariate Laurent polynomial
specialization homomorphisms used in Passman's analysis of the Gardam and Murray counterexamples
to Kaplansky's unit conjecture (`arXiv:2108.06570v2`), proved under standard Lean axioms.

1. **Trivial and nontrivial units in group rings**: predicates `IsTrivialGroupRingUnit` and
   `IsNontrivialGroupRingUnit` on `MonoidAlgebra R G`, support criteria, invariance under left and
   right multiplication by group basis elements, and pushforward along injective group
   homomorphisms.
2. **Right-coset transversals and right-multiplication matrix embeddings**: for any group `G`, any
   subgroup `H : Subgroup G` (normal or not), any semiring `R`, and any finite right-coset
   transversal `rep : ι → G` satisfying `IsRightCosetTransversal H rep`, left `R[H]`-linear
   coordinate extraction `rightCosetCoord` and the injective covariant ring homomorphism
   `subgroupMatrixRingHom : MonoidAlgebra R G →+* Matrix ι ι (MonoidAlgebra R H)` (together with
   its `R`-algebra enhancement `subgroupMatrixAlgHom` over commutative base semirings, inverse
   closedness `isUnit_subgroupMatrixRingHom_iff`, and the general existence theorem
   `exists_injective_ringHom_matrix_of_finiteIndex` for arbitrary `[H.FiniteIndex]`).
3. **Laurent polynomial rings and specialization homomorphisms**: trivariate, bivariate, and
   univariate Laurent polynomial rings `Laurent3 R`, `Laurent2 R`, and `Laurent1 R`, monomial
   units over integral domains and prime fields `ZMod d`, Passman's `z ↦ 1` specialization
   `evalZOneAlgHom : Laurent3 R →ₐ[R] Laurent2 R` and `x ↦ -1, y ↦ -1, z ↦ z` specialization
   `evalXYNegOneAlgHom : Laurent3 R →ₐ[R] Laurent1 R`, and the joint specialization criterion
   `eq_one_of_isUnit_of_evalZOne_of_evalXYNegOne` forcing a unit of `Laurent3 R` with trivial
   specializations to equal `1`.

## Main declarations

- `Papers.arxiv_2108_06570.IsTrivialGroupRingUnit`,
  `Papers.arxiv_2108_06570.IsNontrivialGroupRingUnit`,
  `Papers.arxiv_2108_06570.isNontrivialGroupRingUnit_of_ne_coeff_ne_zero`,
  `Papers.arxiv_2108_06570.IsNontrivialGroupRingUnit.single_one_mul`,
  `Papers.arxiv_2108_06570.IsNontrivialGroupRingUnit.mul_single_one`,
  `Papers.arxiv_2108_06570.IsNontrivialGroupRingUnit.mapDomain`: trivial and nontrivial group
  ring units and their invariance under group translations and injective group homomorphisms.
- `Papers.arxiv_2108_06570.IsRightCosetTransversal`,
  `Papers.arxiv_2108_06570.rightCosetEquiv`,
  `Papers.arxiv_2108_06570.rightCosetCoord`,
  `Papers.arxiv_2108_06570.subgroupMatrixRingHom`,
  `Papers.arxiv_2108_06570.subgroupMatrixAlgHom`,
  `Papers.arxiv_2108_06570.subgroupMatrixRingHom_injective`,
  `Papers.arxiv_2108_06570.isUnit_subgroupMatrixRingHom_iff`,
  `Papers.arxiv_2108_06570.exists_injective_ringHom_matrix_of_finiteIndex`: right-coset
  coordinate decompositions and faithful matrix embeddings for finite-index subgroups.
- `Papers.arxiv_2108_06570.Laurent3`, `Papers.arxiv_2108_06570.Laurent2`,
  `Papers.arxiv_2108_06570.Laurent1`, `Papers.arxiv_2108_06570.laurentMonomial`,
  `Papers.arxiv_2108_06570.laurentX`, `Papers.arxiv_2108_06570.laurentY`,
  `Papers.arxiv_2108_06570.laurentZ`, `Papers.arxiv_2108_06570.isUnit_laurent3_iff`,
  `Papers.arxiv_2108_06570.evalZOneAlgHom`, `Papers.arxiv_2108_06570.evalXYNegOneAlgHom`,
  `Papers.arxiv_2108_06570.eq_one_of_isUnit_of_evalZOne_of_evalXYNegOne`: trivariate Laurent
  monomials, unit classification, and specialization homomorphisms.

## Source correspondence

All references are to D. S. Passman, *On the Counterexamples to the Unit Conjecture for Group
Rings*, `arXiv:2108.06570v2` (`main.tex`):
- Lines 65–66 and 174–176: `IsTrivialGroupRingUnit`, `IsNontrivialGroupRingUnit`, group-translation
  invariance, and injective homomorphism pushforward `IsNontrivialGroupRingUnit.mapDomain`.
- Lines 68–79: `IsRightCosetTransversal`, `rightCosetCoord`, `subgroupMatrixRingHom`,
  `subgroupMatrixAlgHom`, `subgroupMatrixRingHom_injective`,
  `exists_injective_ringHom_matrix_of_finiteIndex`, and `subgroupMatrixLaurent3RingHom`.
- Lines 78 and 123–142: `Laurent3`, `Laurent2`, `Laurent1`, `isUnit_laurent3_iff`,
  `evalZOneAlgHom`, `evalXYNegOneAlgHom`, and `eq_one_of_isUnit_of_evalZOne_of_evalXYNegOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06570

/-! ### 1. Trivial and nontrivial units in group rings -/

section GroupRingUnits

variable {R G G' : Type*} [Semiring R] [Group G] [Group G']

/-- An element `u` of a group ring `R[G]` is a trivial unit if `u` is a unit of `R[G]` and equals a
scalar multiple `MonoidAlgebra.single g r` of a single group element `g ∈ G`. -/
def IsTrivialGroupRingUnit (u : MonoidAlgebra R G) : Prop :=
  IsUnit u ∧ ∃ (r : R) (g : G), u = MonoidAlgebra.single g r

/-- Definitional expansion of `IsTrivialGroupRingUnit`. -/
theorem isTrivialGroupRingUnit_def (u : MonoidAlgebra R G) :
    IsTrivialGroupRingUnit u = (IsUnit u ∧ ∃ (r : R) (g : G), u = MonoidAlgebra.single g r) := by
  rfl

/-- Logical characterization of `IsTrivialGroupRingUnit`. -/
@[simp, grind =]
theorem isTrivialGroupRingUnit_iff (u : MonoidAlgebra R G) :
    IsTrivialGroupRingUnit u ↔ IsUnit u ∧ ∃ (r : R) (g : G), u = MonoidAlgebra.single g r := by
  rfl

/-- Over a nontrivial coefficient semiring, trivial units of `R[G]` are precisely monomials
`MonoidAlgebra.single g r` with `r : Rˣ` and `g : G`. -/
theorem isTrivialGroupRingUnit_iff_exists_units [Nontrivial R] (u : MonoidAlgebra R G) :
    IsTrivialGroupRingUnit u ↔ ∃ (r : Rˣ) (g : G), u = MonoidAlgebra.single g (r : R) := by
  refine ⟨fun ⟨hu, r, g, h⟩ ↦ ?_, fun ⟨r, g, h⟩ ↦ ?_⟩
  · subst h
    obtain ⟨-, s, rfl⟩ := (MonoidAlgebra.isUnit_single_iff g r).mp hu
    exact ⟨s, g, rfl⟩
  · subst h
    exact ⟨(MonoidAlgebra.isUnit_single_iff g (r : R)).mpr ⟨Group.isUnit g, r.isUnit⟩,
      (r : R), g, rfl⟩

/-- An element `u` of a group ring `R[G]` is a nontrivial unit if `u` is a unit of `R[G]` and is
not of the form `MonoidAlgebra.single g r` for any `r : R` and `g : G`. -/
def IsNontrivialGroupRingUnit (u : MonoidAlgebra R G) : Prop :=
  IsUnit u ∧ ¬ ∃ (r : R) (g : G), u = MonoidAlgebra.single g r

/-- Definitional expansion of `IsNontrivialGroupRingUnit`. -/
theorem isNontrivialGroupRingUnit_def (u : MonoidAlgebra R G) :
    IsNontrivialGroupRingUnit u =
      (IsUnit u ∧ ¬ ∃ (r : R) (g : G), u = MonoidAlgebra.single g r) := by
  rfl

/-- Logical characterization of `IsNontrivialGroupRingUnit`. -/
@[simp, grind =]
theorem isNontrivialGroupRingUnit_iff (u : MonoidAlgebra R G) :
    IsNontrivialGroupRingUnit u ↔
      IsUnit u ∧ ¬ ∃ (r : R) (g : G), u = MonoidAlgebra.single g r := by
  rfl

/-- A nontrivial unit of `R[G]` is never a trivial unit. -/
theorem not_isTrivialGroupRingUnit_of_isNontrivialGroupRingUnit {u : MonoidAlgebra R G}
    (hu : IsNontrivialGroupRingUnit u) : ¬ IsTrivialGroupRingUnit u := by
  exact fun h ↦ hu.2 h.2

/-- Being a nontrivial unit of `R[G]` is equivalent to being a unit that is not a trivial unit. -/
theorem isNontrivialGroupRingUnit_iff_isUnit_and_not_isTrivialGroupRingUnit
    (u : MonoidAlgebra R G) :
    IsNontrivialGroupRingUnit u ↔ IsUnit u ∧ ¬ IsTrivialGroupRingUnit u := by
  exact ⟨fun h ↦ ⟨h.1, not_isTrivialGroupRingUnit_of_isNontrivialGroupRingUnit h⟩,
    fun ⟨hu, hnt⟩ ↦ ⟨hu, fun hex ↦ hnt ⟨hu, hex⟩⟩⟩

/-- Any unit of `R[G]` with nonzero coefficients at two distinct group elements is a nontrivial
unit. -/
theorem isNontrivialGroupRingUnit_of_ne_coeff_ne_zero {u : MonoidAlgebra R G} (hu : IsUnit u)
    {g₁ g₂ : G} (hne : g₁ ≠ g₂) (h₁ : u.coeff g₁ ≠ 0) (h₂ : u.coeff g₂ ≠ 0) :
    IsNontrivialGroupRingUnit u := by
  classical
  refine ⟨hu, ?_⟩
  rintro ⟨r, g, rfl⟩
  by_cases hg : g = g₁
  · subst hg
    exact h₂ (by simp [hne.symm])
  · exact h₁ (by simp [hg])

/-- Any unit of `R[G]` whose support has cardinality strictly greater than `1` is a nontrivial
unit. -/
theorem isNontrivialGroupRingUnit_of_one_lt_card_support {u : MonoidAlgebra R G} (hu : IsUnit u)
    (hcard : 1 < u.coeff.support.card) : IsNontrivialGroupRingUnit u := by
  obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact isNontrivialGroupRingUnit_of_ne_coeff_ne_zero hu hne
    (Finsupp.mem_support_iff.mp hg₁) (Finsupp.mem_support_iff.mp hg₂)

/-- Left multiplication by a group basis element `MonoidAlgebra.single g 1` preserves nontrivial
units of `R[G]`. -/
theorem IsNontrivialGroupRingUnit.single_one_mul {u : MonoidAlgebra R G}
    (hu : IsNontrivialGroupRingUnit u) (g : G) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.single g 1 * u) := by
  have hg : IsUnit (MonoidAlgebra.single g (1 : R)) :=
    isUnit_iff_exists.mpr ⟨MonoidAlgebra.single g⁻¹ 1,
      by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def],
      by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]⟩
  refine ⟨hg.mul hu.1, ?_⟩
  rintro ⟨r, h, heq⟩
  refine hu.2 ⟨r, g⁻¹ * h, ?_⟩
  have hmul := congrArg (MonoidAlgebra.single g⁻¹ (1 : R) * ·) heq
  simpa [← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using hmul

/-- Right multiplication by a group basis element `MonoidAlgebra.single g 1` preserves nontrivial
units of `R[G]`. -/
theorem IsNontrivialGroupRingUnit.mul_single_one {u : MonoidAlgebra R G}
    (hu : IsNontrivialGroupRingUnit u) (g : G) :
    IsNontrivialGroupRingUnit (u * MonoidAlgebra.single g 1) := by
  have hg : IsUnit (MonoidAlgebra.single g (1 : R)) :=
    isUnit_iff_exists.mpr ⟨MonoidAlgebra.single g⁻¹ 1,
      by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def],
      by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]⟩
  refine ⟨hu.1.mul hg, ?_⟩
  rintro ⟨r, h, heq⟩
  refine hu.2 ⟨r, h * g⁻¹, ?_⟩
  have hmul := congrArg (· * MonoidAlgebra.single g⁻¹ (1 : R)) heq
  simpa [mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using hmul

/-- Left multiplication by `MonoidAlgebra.single g 1` preserves and reflects nontrivial units. -/
theorem isNontrivialGroupRingUnit_single_one_mul_iff (g : G) (u : MonoidAlgebra R G) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.single g 1 * u) ↔ IsNontrivialGroupRingUnit u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.single_one_mul g⟩
  simpa [← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using
    h.single_one_mul g⁻¹

/-- Right multiplication by `MonoidAlgebra.single g 1` preserves and reflects nontrivial units. -/
theorem isNontrivialGroupRingUnit_mul_single_one_iff (g : G) (u : MonoidAlgebra R G) :
    IsNontrivialGroupRingUnit (u * MonoidAlgebra.single g 1) ↔ IsNontrivialGroupRingUnit u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_single_one g⟩
  simpa [mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using
    h.mul_single_one g⁻¹

/-- An injective group homomorphism pushes nontrivial units of `R[G]` forward to nontrivial units
of `R[G']`. -/
theorem IsNontrivialGroupRingUnit.mapDomain {σ : G →* G'} (hσ : Function.Injective σ)
    {u : MonoidAlgebra R G} (hu : IsNontrivialGroupRingUnit u) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.mapDomain σ u) := by
  classical
  refine ⟨hu.1.map (MonoidAlgebra.mapDomainRingHom R σ), ?_⟩
  rintro ⟨r, h', heq⟩
  by_cases hu0 : u = 0
  · exact hu.2 ⟨0, 1, by simp [hu0]⟩
  · have hex : ∃ g₀ : G, u.coeff g₀ ≠ 0 := by
      by_contra! hall
      exact hu0 (by ext g; simpa using hall g)
    obtain ⟨g₀, hg₀⟩ := hex
    have coeff_σ : ∀ g : G, (MonoidAlgebra.mapDomain σ u).coeff (σ g) = u.coeff g := fun g ↦ by
      rw [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hσ]
    have hσg₀ : σ g₀ = h' := by
      by_contra hne
      apply hg₀
      rw [← coeff_σ g₀, heq]
      simp [hne]
    refine hu.2 ⟨u.coeff g₀, g₀, ?_⟩
    ext g
    by_cases hgg₀ : g = g₀
    · subst hgg₀
      simp
    · have hσne : σ g ≠ h' := fun h ↦ hgg₀ (hσ (h.trans hσg₀.symm))
      have hzero : u.coeff g = 0 := by
        rw [← coeff_σ g, heq]
        simp [hσne]
      simp [hgg₀, hzero]

/-- Bundled `mapDomainRingHom` form of injective pushforward of nontrivial group-ring units. -/
theorem IsNontrivialGroupRingUnit.mapDomainRingHom {σ : G →* G'} (hσ : Function.Injective σ)
    {u : MonoidAlgebra R G} (hu : IsNontrivialGroupRingUnit u) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.mapDomainRingHom R σ u) := by
  exact hu.mapDomain hσ

/-- Bundled `mapDomainAlgHom` form of injective pushforward of nontrivial group-ring units over a
commutative base semiring. -/
theorem IsNontrivialGroupRingUnit.mapDomainAlgHom {K : Type*} [CommSemiring K]
    {σ : G →* G'} (hσ : Function.Injective σ) {u : MonoidAlgebra K G}
    (hu : IsNontrivialGroupRingUnit u) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.mapDomainAlgHom K K σ u) := by
  exact hu.mapDomain hσ

end GroupRingUnits

/-! ### 2. Right-coset transversals and right-multiplication matrix embeddings -/

section SubgroupMatrixEmbedding

variable {R G ι : Type*} [Semiring R] [Group G] {H : Subgroup G} {rep : ι → G}

/-- An indexed family `rep : ι → G` is a right-coset transversal of a subgroup `H ≤ G` if the
multiplication map `(h, i) ↦ (h : G) * rep i` from `H × ι` to `G` is bijective. No normality
assumption on `H` is required. -/
def IsRightCosetTransversal (H : Subgroup G) (rep : ι → G) : Prop :=
  Function.Bijective (fun p : H × ι ↦ (p.1 : G) * rep p.2)

/-- Definitional expansion of `IsRightCosetTransversal`. -/
theorem isRightCosetTransversal_def (H : Subgroup G) (rep : ι → G) :
    IsRightCosetTransversal H rep = Function.Bijective (fun p : H × ι ↦ (p.1 : G) * rep p.2) := by
  rfl

/-- Reindexing a right-coset transversal along an equivalence of index types preserves
`IsRightCosetTransversal`. -/
theorem IsRightCosetTransversal.comp_equiv {ι' : Type*} (hrep : IsRightCosetTransversal H rep)
    (e : ι' ≃ ι) : IsRightCosetTransversal H (rep ∘ e) := by
  change Function.Bijective ((fun p : H × ι ↦ (p.1 : G) * rep p.2) ∘
    Equiv.prodCongr (Equiv.refl H) e)
  exact hrep.comp (Equiv.prodCongr (Equiv.refl H) e).bijective

/-- The bijection `H × ι ≃ G` induced by a right-coset transversal `rep : ι → G`. -/
noncomputable def rightCosetEquiv (hrep : IsRightCosetTransversal H rep) : H × ι ≃ G :=
  Equiv.ofBijective (fun p : H × ι ↦ (p.1 : G) * rep p.2) hrep

/-- Forward evaluation of `rightCosetEquiv`. -/
@[simp, grind =]
theorem rightCosetEquiv_apply (hrep : IsRightCosetTransversal H rep) (p : H × ι) :
    rightCosetEquiv hrep p = (p.1 : G) * rep p.2 := by
  rfl

/-- Inverse evaluation of `rightCosetEquiv` on `(h : G) * rep j`. -/
@[simp]
theorem rightCosetEquiv_symm_mul_rep (hrep : IsRightCosetTransversal H rep) (h : H) (j : ι) :
    (rightCosetEquiv hrep).symm ((h : G) * rep j) = (h, j) := by
  exact (rightCosetEquiv hrep).symm_apply_apply (h, j)

/-- Distinct coset indices or subgroup elements yield distinct products `(h : G) * rep j`. -/
theorem mul_rep_inj_iff (hrep : IsRightCosetTransversal H rep) {h₁ h₂ : H} {j₁ j₂ : ι} :
    (h₁ : G) * rep j₁ = (h₂ : G) * rep j₂ ↔ h₁ = h₂ ∧ j₁ = j₂ := by
  rw [← rightCosetEquiv_apply hrep (h₁, j₁), ← rightCosetEquiv_apply hrep (h₂, j₂),
    (rightCosetEquiv hrep).injective.eq_iff, Prod.mk.injEq]

/-- The `j`-th left `R[H]`-coordinate of `x ∈ R[G]` with respect to the right-coset basis
`rep : ι → G`, pulling back the coefficients along `h ↦ (h : G) * rep j`. -/
noncomputable def rightCosetCoord (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) (j : ι) : MonoidAlgebra R H :=
  MonoidAlgebra.comapDomain (fun h : H ↦ rightCosetEquiv hrep (h, j))
    ((rightCosetEquiv hrep).injective.comp (Prod.mk_left_injective j)) x

/-- Definitional expansion of `rightCosetCoord`. -/
theorem rightCosetCoord_def (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) (j : ι) :
    rightCosetCoord hrep x j =
      MonoidAlgebra.comapDomain (fun h : H ↦ rightCosetEquiv hrep (h, j))
        ((rightCosetEquiv hrep).injective.comp (Prod.mk_left_injective j)) x := by
  rfl

/-- Coefficient evaluation of `rightCosetCoord`. -/
@[simp, grind =]
theorem coeff_rightCosetCoord (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) (j : ι) (h : H) :
    (rightCosetCoord hrep x j).coeff h = x.coeff ((h : G) * rep j) := by
  simp [rightCosetCoord, Finsupp.comapDomain_apply]

@[simp]
theorem rightCosetCoord_zero (hrep : IsRightCosetTransversal H rep) (j : ι) :
    rightCosetCoord hrep (0 : MonoidAlgebra R G) j = 0 := by
  ext h
  simp

@[simp]
theorem rightCosetCoord_add (hrep : IsRightCosetTransversal H rep)
    (x y : MonoidAlgebra R G) (j : ι) :
    rightCosetCoord hrep (x + y) j = rightCosetCoord hrep x j + rightCosetCoord hrep y j := by
  ext h
  simp

theorem rightCosetCoord_sum {α : Type*} (hrep : IsRightCosetTransversal H rep) (s : Finset α)
    (f : α → MonoidAlgebra R G) (j : ι) :
    rightCosetCoord hrep (∑ a ∈ s, f a) j = ∑ a ∈ s, rightCosetCoord hrep (f a) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem rightCosetCoord_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    (hrep : IsRightCosetTransversal H rep) (s : S)
    (x : MonoidAlgebra R G) (j : ι) :
    rightCosetCoord hrep (s • x) j = s • rightCosetCoord hrep x j := by
  ext h
  simp

/-- Coordinate evaluation on a single coset monomial `MonoidAlgebra.single ((h : G) * rep k) r`. -/
theorem rightCosetCoord_single_mul_rep [DecidableEq ι] (hrep : IsRightCosetTransversal H rep)
    (h : H) (k : ι) (r : R) (j : ι) :
    rightCosetCoord hrep (MonoidAlgebra.single ((h : G) * rep k) r) j =
      if j = k then MonoidAlgebra.single h r else 0 := by
  classical
  ext h'
  rw [coeff_rightCosetCoord]
  by_cases hjk : j = k
  · subst hjk
    simp [Finsupp.single_apply]
  · have hne : (h : G) * rep k ≠ (h' : G) * rep j := by
      rw [ne_eq, mul_rep_inj_iff hrep]
      exact fun ⟨_, hk⟩ ↦ hjk hk.symm
    simp [hjk, hne]

/-- Coefficient of `mapDomain H.subtype a * single (rep j) 1` at `(h : G) * rep k`. -/
theorem coeff_mapDomain_subtype_mul_single_rep [DecidableEq ι]
    (hrep : IsRightCosetTransversal H rep) (a : MonoidAlgebra R H) (j k : ι) (h : H) :
    (MonoidAlgebra.mapDomain H.subtype a * MonoidAlgebra.single (rep j) 1).coeff
      ((h : G) * rep k) = if j = k then a.coeff h else 0 := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
    split_ifs <;> simp
  | single h' r =>
    rw [MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, MonoidAlgebra.single_mul_single,
      mul_one]
    by_cases hjk : j = k
    · subst hjk
      simp [Finsupp.single_apply]
    · have hne : (h' : G) * rep j ≠ (h : G) * rep k := by
        rw [ne_eq, mul_rep_inj_iff hrep]
        exact fun ⟨_, hk⟩ ↦ hjk hk
      simp [hjk, hne]

/-- Left `R[H]`-linearity of `rightCosetCoord`: multiplying on the left by `mapDomain H.subtype a`
multiplies every right-coset coordinate on the left by `a`. -/
theorem rightCosetCoord_mapDomain_subtype_mul (hrep : IsRightCosetTransversal H rep)
    (a : MonoidAlgebra R H) (x : MonoidAlgebra R G) (j : ι) :
    rightCosetCoord hrep (MonoidAlgebra.mapDomain H.subtype a * x) j =
      a * rightCosetCoord hrep x j := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, add_mul, rightCosetCoord_add, ha, hb, add_mul]
  | single h₁ r₁ =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add, rightCosetCoord_add, rightCosetCoord_add, mul_add, hx, hy]
    | single g r₂ =>
      obtain ⟨⟨h₂, k⟩, rfl⟩ := hrep.2 g
      change rightCosetCoord hrep
        (MonoidAlgebra.mapDomain H.subtype (MonoidAlgebra.single h₁ r₁) *
          MonoidAlgebra.single ((h₂ : G) * rep k) r₂) j =
        MonoidAlgebra.single h₁ r₁ *
          rightCosetCoord hrep (MonoidAlgebra.single ((h₂ : G) * rep k) r₂) j
      rw [MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, MonoidAlgebra.single_mul_single,
        ← mul_assoc, ← Subgroup.coe_mul, rightCosetCoord_single_mul_rep,
        rightCosetCoord_single_mul_rep]
      split_ifs
      · rw [MonoidAlgebra.single_mul_single]
      · rw [mul_zero]

omit [Group G] in
private theorem coeff_finset_sum {α : Type*} (s : Finset α) (f : α → MonoidAlgebra R G) (g : G) :
    (∑ a ∈ s, f a).coeff g = ∑ a ∈ s, (f a).coeff g := by
  simp

section FiniteTransversal

variable [Fintype ι]

/-- Every element `x ∈ R[G]` expands uniquely as a left `R[H]`-linear combination of the right-coset
basis elements `MonoidAlgebra.single (rep j) 1`. -/
theorem sum_mapDomain_mul_single_rightCosetCoord (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) :
    (∑ j : ι, MonoidAlgebra.mapDomain H.subtype (rightCosetCoord hrep x j) *
      MonoidAlgebra.single (rep j) 1) = x := by
  classical
  ext g
  obtain ⟨⟨h, k⟩, rfl⟩ := hrep.2 g
  change (∑ j : ι, MonoidAlgebra.mapDomain H.subtype (rightCosetCoord hrep x j) *
    MonoidAlgebra.single (rep j) 1).coeff ((h : G) * rep k) = x.coeff ((h : G) * rep k)
  rw [coeff_finset_sum]
  simp_rw [coeff_mapDomain_subtype_mul_single_rep hrep]
  simp

/-- Extracting the `k`-th right-coset coordinate of a left `R[H]`-linear combination recovers the
`k`-th coefficient `c k`. -/
theorem rightCosetCoord_sum_mapDomain_mul_single (hrep : IsRightCosetTransversal H rep)
    (c : ι → MonoidAlgebra R H) (k : ι) :
    rightCosetCoord hrep
      (∑ j : ι, MonoidAlgebra.mapDomain H.subtype (c j) * MonoidAlgebra.single (rep j) 1) k =
      c k := by
  classical
  ext h
  rw [coeff_rightCosetCoord, coeff_finset_sum]
  simp_rw [coeff_mapDomain_subtype_mul_single_rep hrep]
  simp

/-- Uniqueness of left `R[H]`-coordinates with respect to a right-coset transversal. -/
theorem eq_of_sum_mapDomain_mul_single_eq (hrep : IsRightCosetTransversal H rep)
    {c c' : ι → MonoidAlgebra R H}
    (h : (∑ j : ι, MonoidAlgebra.mapDomain H.subtype (c j) * MonoidAlgebra.single (rep j) 1) =
      ∑ j : ι, MonoidAlgebra.mapDomain H.subtype (c' j) * MonoidAlgebra.single (rep j) 1) :
    c = c' := by
  funext k
  have hk := congrArg (fun x ↦ rightCosetCoord hrep x k) h
  rwa [rightCosetCoord_sum_mapDomain_mul_single, rightCosetCoord_sum_mapDomain_mul_single] at hk

variable [DecidableEq ι]

variable (R) in
/-- The covariant right-multiplication matrix ring homomorphism
`R[G] →+* Matrix ι ι R[H]` associated to a finite right-coset transversal `rep : ι → G` of an
arbitrary subgroup `H ≤ G` (normal or not) over an arbitrary semiring `R`. -/
noncomputable def subgroupMatrixRingHom (hrep : IsRightCosetTransversal H rep) :
    MonoidAlgebra R G →+* Matrix ι ι (MonoidAlgebra R H) where
  toFun x := Matrix.of fun i j ↦ rightCosetCoord hrep (MonoidAlgebra.single (rep i) 1 * x) j
  map_one' := by
    refine Matrix.ext fun i j ↦ ?_
    have h1 : MonoidAlgebra.single (rep i) (1 : R) =
        MonoidAlgebra.single (((1 : H) : G) * rep i) 1 := by simp
    rw [Matrix.of_apply, mul_one, h1, rightCosetCoord_single_mul_rep, Matrix.one_apply,
      ← MonoidAlgebra.one_def]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  map_mul' x y := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have hexp : MonoidAlgebra.single (rep i) (1 : R) * (x * y) =
        ∑ j : ι, MonoidAlgebra.mapDomain H.subtype
          (rightCosetCoord hrep (MonoidAlgebra.single (rep i) 1 * x) j) *
            (MonoidAlgebra.single (rep j) 1 * y) := by
      calc
        MonoidAlgebra.single (rep i) (1 : R) * (x * y) =
            (MonoidAlgebra.single (rep i) 1 * x) * y := (mul_assoc _ _ _).symm
        _ = (∑ j : ι, MonoidAlgebra.mapDomain H.subtype
              (rightCosetCoord hrep (MonoidAlgebra.single (rep i) 1 * x) j) *
                MonoidAlgebra.single (rep j) 1) * y := by
            rw [sum_mapDomain_mul_single_rightCosetCoord hrep]
        _ = ∑ j : ι, MonoidAlgebra.mapDomain H.subtype
              (rightCosetCoord hrep (MonoidAlgebra.single (rep i) 1 * x) j) *
                (MonoidAlgebra.single (rep j) 1 * y) := by
            simp only [Finset.sum_mul, mul_assoc]
    rw [hexp, rightCosetCoord_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rightCosetCoord_mapDomain_subtype_mul]
  map_zero' := by
    refine Matrix.ext fun i j ↦ ?_
    simp
  map_add' x y := by
    refine Matrix.ext fun i j ↦ ?_
    simp [mul_add]

/-- Entrywise evaluation of `subgroupMatrixRingHom`. -/
@[simp, grind =]
theorem subgroupMatrixRingHom_apply (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) (i j : ι) :
    subgroupMatrixRingHom R hrep x i j =
      rightCosetCoord hrep (MonoidAlgebra.single (rep i) 1 * x) j := by
  rfl

/-- Right multiplication of the `i`-th coset basis element by `x` expands along the `i`-th row of
`subgroupMatrixRingHom R hrep x`. -/
theorem single_rep_mul_eq_sum_subgroupMatrixRingHom (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) (i : ι) :
    MonoidAlgebra.single (rep i) 1 * x =
      ∑ j : ι, MonoidAlgebra.mapDomain H.subtype (subgroupMatrixRingHom R hrep x i j) *
        MonoidAlgebra.single (rep j) 1 := by
  exact (sum_mapDomain_mul_single_rightCosetCoord hrep (MonoidAlgebra.single (rep i) 1 * x)).symm

/-- Row-wise characterization of the matrix `subgroupMatrixRingHom R hrep x`. -/
theorem subgroupMatrixRingHom_eq_iff (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) (M : Matrix ι ι (MonoidAlgebra R H)) :
    subgroupMatrixRingHom R hrep x = M ↔
      ∀ i : ι, MonoidAlgebra.single (rep i) 1 * x =
        ∑ j : ι, MonoidAlgebra.mapDomain H.subtype (M i j) * MonoidAlgebra.single (rep j) 1 := by
  refine ⟨fun h i ↦ h ▸ single_rep_mul_eq_sum_subgroupMatrixRingHom hrep x i, fun h ↦ ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  have hi := eq_of_sum_mapDomain_mul_single_eq hrep
    ((single_rep_mul_eq_sum_subgroupMatrixRingHom hrep x i).symm.trans (h i))
  exact congrFun hi j

/-- At a coset representative equal to `1`, the corresponding row of
`subgroupMatrixRingHom R hrep x` is directly the right-coset coordinate vector of `x`. -/
theorem subgroupMatrixRingHom_apply_of_rep_eq_one (hrep : IsRightCosetTransversal H rep)
    {i₀ : ι} (h1 : rep i₀ = 1) (x : MonoidAlgebra R G) (j : ι) :
    subgroupMatrixRingHom R hrep x i₀ j = rightCosetCoord hrep x j := by
  rw [subgroupMatrixRingHom_apply, h1, ← MonoidAlgebra.one_def, one_mul]

/-- Explicit matrix entries of `subgroupMatrixRingHom R hrep (MonoidAlgebra.single g r)` when
right multiplication by `g` sends `rep i` into the right coset `(φ i : G) * rep (π i)`. -/
theorem subgroupMatrixRingHom_single_of_rep_mul_eq (hrep : IsRightCosetTransversal H rep)
    {g : G} {φ : ι → H} {π : ι → ι} (h : ∀ i : ι, rep i * g = (φ i : G) * rep (π i))
    (r : R) (i j : ι) :
    subgroupMatrixRingHom R hrep (MonoidAlgebra.single g r) i j =
      if j = π i then MonoidAlgebra.single (φ i) r else 0 := by
  rw [subgroupMatrixRingHom_apply, MonoidAlgebra.single_mul_single, one_mul, h i,
    rightCosetCoord_single_mul_rep]

/-- When right multiplication by `g` preserves every right coset via
`rep i * g = (φ i : G) * rep i`, `subgroupMatrixRingHom R hrep (MonoidAlgebra.single g r)` is the
diagonal matrix with `(i, i)` entry `MonoidAlgebra.single (φ i) r`. -/
theorem subgroupMatrixRingHom_single_eq_diagonal (hrep : IsRightCosetTransversal H rep)
    {g : G} {φ : ι → H} (h : ∀ i : ι, rep i * g = (φ i : G) * rep i) (r : R) :
    subgroupMatrixRingHom R hrep (MonoidAlgebra.single g r) =
      Matrix.diagonal (fun i ↦ MonoidAlgebra.single (φ i) r) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [subgroupMatrixRingHom_single_of_rep_mul_eq hrep h r i j, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- When the transversal index type `ι` is nonempty, `subgroupMatrixRingHom R hrep` is injective
for every semiring `R`. -/
theorem subgroupMatrixRingHom_injective [Nonempty ι] (hrep : IsRightCosetTransversal H rep) :
    Function.Injective (subgroupMatrixRingHom R hrep) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro x y hxy
  have hmul : MonoidAlgebra.single (rep i₀) (1 : R) * x =
      MonoidAlgebra.single (rep i₀) (1 : R) * y := by
    rw [single_rep_mul_eq_sum_subgroupMatrixRingHom hrep x i₀,
      single_rep_mul_eq_sum_subgroupMatrixRingHom hrep y i₀, hxy]
  have hcancel := congrArg (MonoidAlgebra.single (rep i₀)⁻¹ (1 : R) * ·) hmul
  simpa [← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using hcancel

/-- The matrix embedding `subgroupMatrixRingHom R hrep` is inverse-closed: `x` is a unit in `R[G]`
if and only if its matrix `subgroupMatrixRingHom R hrep x` is a unit in `Matrix ι ι R[H]`. -/
@[simp]
theorem isUnit_subgroupMatrixRingHom_iff [Nonempty ι] (hrep : IsRightCosetTransversal H rep)
    (x : MonoidAlgebra R G) :
    IsUnit (subgroupMatrixRingHom R hrep x) ↔ IsUnit x := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.map (subgroupMatrixRingHom R hrep)⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨u, huM⟩ := hu
  let N : Matrix ι ι (MonoidAlgebra R H) := ↑u⁻¹
  have hMN : subgroupMatrixRingHom R hrep x * N = 1 := by
    rw [← huM]
    exact u.val_inv
  have hNM : N * subgroupMatrixRingHom R hrep x = 1 := by
    rw [← huM]
    exact u.inv_val
  let y : MonoidAlgebra R G :=
    MonoidAlgebra.single (rep i₀)⁻¹ 1 *
      ∑ j : ι, MonoidAlgebra.mapDomain H.subtype (N i₀ j) * MonoidAlgebra.single (rep j) 1
  have hyx : y * x = 1 := by
    calc
      y * x = MonoidAlgebra.single (rep i₀)⁻¹ 1 *
          ∑ j : ι, MonoidAlgebra.mapDomain H.subtype (N i₀ j) *
            (MonoidAlgebra.single (rep j) 1 * x) := by
          simp only [y, mul_assoc, Finset.sum_mul]
      _ = MonoidAlgebra.single (rep i₀)⁻¹ 1 *
          ∑ j : ι, MonoidAlgebra.mapDomain H.subtype (N i₀ j) *
            ∑ k : ι, MonoidAlgebra.mapDomain H.subtype (subgroupMatrixRingHom R hrep x j k) *
              MonoidAlgebra.single (rep k) 1 := by
          refine congrArg (MonoidAlgebra.single (rep i₀)⁻¹ 1 * ·)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [single_rep_mul_eq_sum_subgroupMatrixRingHom hrep x j]
      _ = MonoidAlgebra.single (rep i₀)⁻¹ 1 *
          ∑ k : ι, MonoidAlgebra.mapDomain H.subtype ((N * subgroupMatrixRingHom R hrep x) i₀ k) *
            MonoidAlgebra.single (rep k) 1 := by
          congr 1
          simp_rw [Finset.mul_sum, ← mul_assoc, ← MonoidAlgebra.mapDomain_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, Matrix.mul_apply]
          congr 1
          exact (map_sum (MonoidAlgebra.mapDomainRingHom R H.subtype) _ _).symm
      _ = 1 := by
          rw [hNM]
          have hsum : (∑ k : ι, MonoidAlgebra.mapDomain H.subtype
              ((1 : Matrix ι ι (MonoidAlgebra R H)) i₀ k) * MonoidAlgebra.single (rep k) 1) =
              MonoidAlgebra.single (rep i₀) 1 := by
            rw [Finset.sum_eq_single i₀]
            · simp only [Matrix.one_apply, ↓reduceIte, MonoidAlgebra.mapDomain_one, one_mul]
            · intro k _ hk
              simp [Ne.symm hk]
            · intro hi₀
              exact False.elim (hi₀ (Finset.mem_univ i₀))
          rw [hsum, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]
  have hMyN : subgroupMatrixRingHom R hrep y = N := by
    calc
      subgroupMatrixRingHom R hrep y =
          subgroupMatrixRingHom R hrep y * (subgroupMatrixRingHom R hrep x * N) := by
          rw [hMN, mul_one]
      _ = (subgroupMatrixRingHom R hrep y * subgroupMatrixRingHom R hrep x) * N :=
          (mul_assoc _ _ _).symm
      _ = N := by
          rw [← map_mul, hyx, map_one, one_mul]
  have hxy : x * y = 1 := by
    apply subgroupMatrixRingHom_injective hrep
    rw [map_mul, hMyN, hMN, map_one]
  exact isUnit_iff_exists.mpr ⟨y, hxy, hyx⟩

/-- Over a commutative base semiring `K`, `subgroupMatrixRingHom` upgrades to a `K`-algebra
homomorphism `K[G] →ₐ[K] Matrix ι ι K[H]` without any commutativity or normality assumption on
`H`. -/
noncomputable def subgroupMatrixAlgHom (K : Type*) [CommSemiring K]
    (hrep : IsRightCosetTransversal H rep) :
    MonoidAlgebra K G →ₐ[K] Matrix ι ι (MonoidAlgebra K H) where
  toRingHom := subgroupMatrixRingHom K hrep
  commutes' k := by
    change subgroupMatrixRingHom K hrep (algebraMap K (MonoidAlgebra K G) k) =
      algebraMap K (Matrix ι ι (MonoidAlgebra K H)) k
    refine Matrix.ext fun i j ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      ← map_one (subgroupMatrixRingHom K hrep), subgroupMatrixRingHom_apply,
      subgroupMatrixRingHom_apply, mul_smul_comm, rightCosetCoord_smul]

/-- Coercion of `subgroupMatrixAlgHom` to a function agrees with `subgroupMatrixRingHom`. -/
@[simp]
theorem coe_subgroupMatrixAlgHom {K : Type*} [CommSemiring K]
    (hrep : IsRightCosetTransversal H rep) :
    ⇑(subgroupMatrixAlgHom K hrep) = subgroupMatrixRingHom K hrep := by
  rfl

/-- Injectivity of `subgroupMatrixAlgHom` for any nonempty transversal index type. -/
theorem subgroupMatrixAlgHom_injective {K : Type*} [CommSemiring K] [Nonempty ι]
    (hrep : IsRightCosetTransversal H rep) :
    Function.Injective (subgroupMatrixAlgHom K hrep) := by
  exact subgroupMatrixRingHom_injective hrep

end FiniteTransversal

/-- For every subgroup `H ≤ G`, the inverses `(q.out : G)⁻¹` of the chosen left-coset
representatives `q : G ⧸ H` form a canonical right-coset transversal of `H` in `G`. -/
theorem isRightCosetTransversal_out_inv (H : Subgroup G) :
    IsRightCosetTransversal H (fun q : G ⧸ H ↦ (q.out : G)⁻¹) := by
  let e : H × (G ⧸ H) ≃ G :=
    ((Equiv.prodComm H (G ⧸ H)).trans (Equiv.prodCongr (Equiv.refl (G ⧸ H)) (Equiv.inv H))).trans
      (Subgroup.groupEquivQuotientProdSubgroup.symm.trans (Equiv.inv G))
  have heq : (fun p : H × (G ⧸ H) ↦ (p.1 : G) * (p.2.out : G)⁻¹) = ⇑e := by
    funext ⟨h, q⟩
    simp [e]
  rw [isRightCosetTransversal_def, heq]
  exact e.bijective

variable (R) in
/-- For every group `G`, semiring `R`, and finite-index subgroup `H ≤ G` (normal or not), the group
ring `R[G]` embeds via an injective ring homomorphism into the `H.index × H.index` matrix ring over
`R[H]`. -/
theorem exists_injective_ringHom_matrix_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] :
    ∃ φ : MonoidAlgebra R G →+* Matrix (Fin H.index) (Fin H.index) (MonoidAlgebra R H),
      Function.Injective φ := by
  classical
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hcard : Fintype.card (G ⧸ H) = H.index :=
    (Nat.card_eq_fintype_card (α := G ⧸ H)).symm.trans H.index_eq_card.symm
  let e : Fin H.index ≃ (G ⧸ H) := (Fintype.equivFinOfCardEq hcard).symm
  have hrep : IsRightCosetTransversal H (fun i : Fin H.index ↦ ((e i).out : G)⁻¹) :=
    (isRightCosetTransversal_out_inv H).comp_equiv e
  have _ : Nonempty (Fin H.index) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  exact ⟨subgroupMatrixRingHom R hrep, subgroupMatrixRingHom_injective hrep⟩

/-- `K`-algebra form of the general finite-index subgroup matrix embedding over any commutative
semiring `K`. -/
theorem exists_injective_algHom_matrix_of_finiteIndex (K : Type*) [CommSemiring K]
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ φ : MonoidAlgebra K G →ₐ[K] Matrix (Fin H.index) (Fin H.index) (MonoidAlgebra K H),
      Function.Injective φ := by
  classical
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hcard : Fintype.card (G ⧸ H) = H.index :=
    (Nat.card_eq_fintype_card (α := G ⧸ H)).symm.trans H.index_eq_card.symm
  let e : Fin H.index ≃ (G ⧸ H) := (Fintype.equivFinOfCardEq hcard).symm
  have hrep : IsRightCosetTransversal H (fun i : Fin H.index ↦ ((e i).out : G)⁻¹) :=
    (isRightCosetTransversal_out_inv H).comp_equiv e
  have _ : Nonempty (Fin H.index) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  exact ⟨subgroupMatrixAlgHom K hrep, subgroupMatrixAlgHom_injective hrep⟩

end SubgroupMatrixEmbedding

/-! ### 3. Trivariate, bivariate, and univariate Laurent polynomial infrastructure -/

section LaurentInfrastructure

/-- Trivariate Laurent polynomial ring `R[x^{±1}, y^{±1}, z^{±1}]` modeled on `ℤ × ℤ × ℤ`. -/
abbrev Laurent3 (R : Type*) [Semiring R] := AddMonoidAlgebra R (ℤ × ℤ × ℤ)

/-- Bivariate Laurent polynomial ring `R[x^{±1}, y^{±1}]` modeled on `ℤ × ℤ`. -/
abbrev Laurent2 (R : Type*) [Semiring R] := AddMonoidAlgebra R (ℤ × ℤ)

/-- Univariate Laurent polynomial ring `R[z^{±1}]` modeled on `ℤ`. -/
abbrev Laurent1 (R : Type*) [Semiring R] := AddMonoidAlgebra R ℤ

/-- Monic Laurent monomial `x^i y^j z^k` in `Laurent3 R`. -/
noncomputable def laurentMonomial (R : Type*) [Semiring R] (i j k : ℤ) : Laurent3 R :=
  AddMonoidAlgebra.single (i, j, k) 1

/-- Definitional expansion of `laurentMonomial`. -/
theorem laurentMonomial_def (R : Type*) [Semiring R] (i j k : ℤ) :
    laurentMonomial R i j k = AddMonoidAlgebra.single (i, j, k) 1 := by
  rfl

@[simp]
theorem laurentMonomial_zero_zero_zero (R : Type*) [Semiring R] :
    laurentMonomial R 0 0 0 = 1 := by
  exact AddMonoidAlgebra.one_def.symm

@[simp]
theorem laurentMonomial_mul (R : Type*) [Semiring R] (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    laurentMonomial R i₁ j₁ k₁ * laurentMonomial R i₂ j₂ k₂ =
      laurentMonomial R (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := by
  simp [laurentMonomial, AddMonoidAlgebra.single_mul_single]

/-- Exponents add under multiplication of monic trivariate Laurent monomials. -/
theorem laurentMonomial_add (R : Type*) [Semiring R] (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    laurentMonomial R (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) =
      laurentMonomial R i₁ j₁ k₁ * laurentMonomial R i₂ j₂ k₂ := by
  exact (laurentMonomial_mul R i₁ j₁ k₁ i₂ j₂ k₂).symm

/-- Scalar multiple of `laurentMonomial` as a single `AddMonoidAlgebra` term. -/
theorem smul_laurentMonomial {R : Type*} [Semiring R] (r : R) (i j k : ℤ) :
    r • laurentMonomial R i j k = AddMonoidAlgebra.single (i, j, k) r := by
  simp [laurentMonomial]

/-- Coordinate generator `x = x^1 y^0 z^0` in `Laurent3 R`. -/
noncomputable def laurentX (R : Type*) [Semiring R] : Laurent3 R := laurentMonomial R 1 0 0

/-- Inverse coordinate generator `x⁻¹ = x^{-1} y^0 z^0` in `Laurent3 R`. -/
noncomputable def laurentXInv (R : Type*) [Semiring R] : Laurent3 R := laurentMonomial R (-1) 0 0

/-- Coordinate generator `y = x^0 y^1 z^0` in `Laurent3 R`. -/
noncomputable def laurentY (R : Type*) [Semiring R] : Laurent3 R := laurentMonomial R 0 1 0

/-- Inverse coordinate generator `y⁻¹ = x^0 y^{-1} z^0` in `Laurent3 R`. -/
noncomputable def laurentYInv (R : Type*) [Semiring R] : Laurent3 R := laurentMonomial R 0 (-1) 0

/-- Coordinate generator `z = x^0 y^0 z^1` in `Laurent3 R`. -/
noncomputable def laurentZ (R : Type*) [Semiring R] : Laurent3 R := laurentMonomial R 0 0 1

/-- Inverse coordinate generator `z⁻¹ = x^0 y^0 z^{-1}` in `Laurent3 R`. -/
noncomputable def laurentZInv (R : Type*) [Semiring R] : Laurent3 R := laurentMonomial R 0 0 (-1)

theorem laurentX_def (R : Type*) [Semiring R] : laurentX R = laurentMonomial R 1 0 0 := by rfl
theorem laurentXInv_def (R : Type*) [Semiring R] : laurentXInv R = laurentMonomial R (-1) 0 0 := by
  rfl
theorem laurentY_def (R : Type*) [Semiring R] : laurentY R = laurentMonomial R 0 1 0 := by rfl
theorem laurentYInv_def (R : Type*) [Semiring R] : laurentYInv R = laurentMonomial R 0 (-1) 0 := by
  rfl
theorem laurentZ_def (R : Type*) [Semiring R] : laurentZ R = laurentMonomial R 0 0 1 := by rfl
theorem laurentZInv_def (R : Type*) [Semiring R] : laurentZInv R = laurentMonomial R 0 0 (-1) := by
  rfl

@[simp]
theorem laurentX_mul_laurentXInv (R : Type*) [Semiring R] :
    laurentX R * laurentXInv R = 1 := by
  simp [laurentX_def, laurentXInv_def]

@[simp]
theorem laurentXInv_mul_laurentX (R : Type*) [Semiring R] :
    laurentXInv R * laurentX R = 1 := by
  simp [laurentX_def, laurentXInv_def]

@[simp]
theorem laurentY_mul_laurentYInv (R : Type*) [Semiring R] :
    laurentY R * laurentYInv R = 1 := by
  simp [laurentY_def, laurentYInv_def]

@[simp]
theorem laurentYInv_mul_laurentY (R : Type*) [Semiring R] :
    laurentYInv R * laurentY R = 1 := by
  simp [laurentY_def, laurentYInv_def]

@[simp]
theorem laurentZ_mul_laurentZInv (R : Type*) [Semiring R] :
    laurentZ R * laurentZInv R = 1 := by
  simp [laurentZ_def, laurentZInv_def]

@[simp]
theorem laurentZInv_mul_laurentZ (R : Type*) [Semiring R] :
    laurentZInv R * laurentZ R = 1 := by
  simp [laurentZ_def, laurentZInv_def]

/-- Monic monomial `x^i y^j z^k` packaged as a unit of `Laurent3 R`. -/
noncomputable def laurentMonomialUnit (R : Type*) [Semiring R] (i j k : ℤ) : (Laurent3 R)ˣ where
  val := laurentMonomial R i j k
  inv := laurentMonomial R (-i) (-j) (-k)
  val_inv := by simp
  inv_val := by simp

@[simp]
theorem val_laurentMonomialUnit (R : Type*) [Semiring R] (i j k : ℤ) :
    ((laurentMonomialUnit R i j k : (Laurent3 R)ˣ) : Laurent3 R) = laurentMonomial R i j k := by
  rfl

@[simp]
theorem val_inv_laurentMonomialUnit (R : Type*) [Semiring R] (i j k : ℤ) :
    (((laurentMonomialUnit R i j k)⁻¹ : (Laurent3 R)ˣ) : Laurent3 R) =
      laurentMonomial R (-i) (-j) (-k) := by
  rfl

/-- Unit `x` in `(Laurent3 R)ˣ`. -/
noncomputable def laurentUnitX (R : Type*) [Semiring R] : (Laurent3 R)ˣ :=
  laurentMonomialUnit R 1 0 0

/-- Unit `y` in `(Laurent3 R)ˣ`. -/
noncomputable def laurentUnitY (R : Type*) [Semiring R] : (Laurent3 R)ˣ :=
  laurentMonomialUnit R 0 1 0

/-- Unit `z` in `(Laurent3 R)ˣ`. -/
noncomputable def laurentUnitZ (R : Type*) [Semiring R] : (Laurent3 R)ˣ :=
  laurentMonomialUnit R 0 0 1

@[simp]
theorem val_laurentUnitX (R : Type*) [Semiring R] :
    ((laurentUnitX R : (Laurent3 R)ˣ) : Laurent3 R) = laurentX R := by
  rfl

@[simp]
theorem val_laurentUnitY (R : Type*) [Semiring R] :
    ((laurentUnitY R : (Laurent3 R)ˣ) : Laurent3 R) = laurentY R := by
  rfl

@[simp]
theorem val_laurentUnitZ (R : Type*) [Semiring R] :
    ((laurentUnitZ R : (Laurent3 R)ˣ) : Laurent3 R) = laurentZ R := by
  rfl

/-- Integer powers of `laurentUnitX` evaluate to `laurentMonomial R i 0 0`. -/
theorem val_zpow_laurentUnitX (R : Type*) [Semiring R] (i : ℤ) :
    ((laurentUnitX R ^ i : (Laurent3 R)ˣ) : Laurent3 R) = laurentMonomial R i 0 0 := by
  let φ : Multiplicative ℤ →* (Laurent3 R)ˣ :=
    { toFun := fun m ↦ laurentMonomialUnit R m.toAdd 0 0
      map_one' := Units.ext (by rfl)
      map_mul' := fun m₁ m₂ ↦ Units.ext (by simp [toAdd_mul]) }
  have hφ : φ (Multiplicative.ofAdd 1) ^ i = φ (Multiplicative.ofAdd i) := by
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  exact congrArg Units.val hφ

/-- Integer powers of `laurentUnitY` evaluate to `laurentMonomial R 0 j 0`. -/
theorem val_zpow_laurentUnitY (R : Type*) [Semiring R] (j : ℤ) :
    ((laurentUnitY R ^ j : (Laurent3 R)ˣ) : Laurent3 R) = laurentMonomial R 0 j 0 := by
  let φ : Multiplicative ℤ →* (Laurent3 R)ˣ :=
    { toFun := fun m ↦ laurentMonomialUnit R 0 m.toAdd 0
      map_one' := Units.ext (by rfl)
      map_mul' := fun m₁ m₂ ↦ Units.ext (by simp [toAdd_mul]) }
  have hφ : φ (Multiplicative.ofAdd 1) ^ j = φ (Multiplicative.ofAdd j) := by
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  exact congrArg Units.val hφ

/-- Integer powers of `laurentUnitZ` evaluate to `laurentMonomial R 0 0 k`. -/
theorem val_zpow_laurentUnitZ (R : Type*) [Semiring R] (k : ℤ) :
    ((laurentUnitZ R ^ k : (Laurent3 R)ˣ) : Laurent3 R) = laurentMonomial R 0 0 k := by
  let φ : Multiplicative ℤ →* (Laurent3 R)ˣ :=
    { toFun := fun m ↦ laurentMonomialUnit R 0 0 m.toAdd
      map_one' := Units.ext (by rfl)
      map_mul' := fun m₁ m₂ ↦ Units.ext (by simp [toAdd_mul]) }
  have hφ : φ (Multiplicative.ofAdd 1) ^ k = φ (Multiplicative.ofAdd k) := by
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  exact congrArg Units.val hφ

/-- Factorization `x^i y^j z^k = x^i * y^j * z^k` in `Laurent3 R`. -/
theorem laurentMonomial_eq_zpow_mul (R : Type*) [Semiring R] (i j k : ℤ) :
    laurentMonomial R i j k =
      ((laurentUnitX R ^ i : (Laurent3 R)ˣ) : Laurent3 R) *
        ((laurentUnitY R ^ j : (Laurent3 R)ˣ) : Laurent3 R) *
        ((laurentUnitZ R ^ k : (Laurent3 R)ˣ) : Laurent3 R) := by
  rw [val_zpow_laurentUnitX, val_zpow_laurentUnitY, val_zpow_laurentUnitZ]
  simp

/-- Ring isomorphism `R[H] ≃+* Laurent3 R` induced by a multiplicative isomorphism
`H ≃* Multiplicative (ℤ × ℤ × ℤ)`. -/
noncomputable def laurent3RingEquiv (R : Type*) [Semiring R] {H : Type*} [Group H]
    (e : H ≃* Multiplicative (ℤ × ℤ × ℤ)) : MonoidAlgebra R H ≃+* Laurent3 R :=
  (MonoidAlgebra.mapDomainRingEquiv R e).trans
    (AddMonoidAlgebra.toMultiplicative R (ℤ × ℤ × ℤ)).symm

@[simp]
theorem laurent3RingEquiv_single (R : Type*) [Semiring R] {H : Type*} [Group H]
    (e : H ≃* Multiplicative (ℤ × ℤ × ℤ)) (h : H) (r : R) :
    laurent3RingEquiv R e (MonoidAlgebra.single h r) =
      AddMonoidAlgebra.single (e h).toAdd r := by
  change (AddMonoidAlgebra.toMultiplicative R (ℤ × ℤ × ℤ)).symm
    (MonoidAlgebra.mapDomainRingEquiv R e (MonoidAlgebra.single h r)) = _
  rw [MonoidAlgebra.mapDomainRingEquiv_single]
  have he : e h = Multiplicative.ofAdd (e h).toAdd := rfl
  conv_lhs => rw [he]
  rw [← AddMonoidAlgebra.toMultiplicative_single, RingEquiv.symm_apply_apply]

/-- Composite injective matrix embedding `R[G] →+* Matrix ι ι (Laurent3 R)` for a subgroup `H ≤ G`
equipped with a right-coset transversal `rep : ι → G` and a free-abelian basis isomorphism
`e : H ≃* Multiplicative (ℤ × ℤ × ℤ)`. -/
noncomputable def subgroupMatrixLaurent3RingHom (R : Type*) [Semiring R] {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] {H : Subgroup G} {rep : ι → G}
    (hrep : IsRightCosetTransversal H rep) (e : H ≃* Multiplicative (ℤ × ℤ × ℤ)) :
    MonoidAlgebra R G →+* Matrix ι ι (Laurent3 R) :=
  (laurent3RingEquiv R e).toRingHom.mapMatrix.comp (subgroupMatrixRingHom R hrep)

/-- Injectivity of `subgroupMatrixLaurent3RingHom` for any nonempty transversal index type. -/
theorem subgroupMatrixLaurent3RingHom_injective {R G ι : Type*} [Semiring R] [Group G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Subgroup G} {rep : ι → G}
    (hrep : IsRightCosetTransversal H rep) (e : H ≃* Multiplicative (ℤ × ℤ × ℤ)) :
    Function.Injective (subgroupMatrixLaurent3RingHom R hrep e) := by
  exact (RingEquiv.mapMatrix (laurent3RingEquiv R e)).injective.comp
    (subgroupMatrixRingHom_injective hrep)

/-- Inverse-closedness of `subgroupMatrixLaurent3RingHom`. -/
@[simp]
theorem isUnit_subgroupMatrixLaurent3RingHom_iff {R G ι : Type*} [Semiring R] [Group G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Subgroup G} {rep : ι → G}
    (hrep : IsRightCosetTransversal H rep) (e : H ≃* Multiplicative (ℤ × ℤ × ℤ))
    (x : MonoidAlgebra R G) :
    IsUnit (subgroupMatrixLaurent3RingHom R hrep e x) ↔ IsUnit x := by
  let E : Matrix ι ι (MonoidAlgebra R H) ≃+* Matrix ι ι (Laurent3 R) :=
    RingEquiv.mapMatrix (laurent3RingEquiv R e)
  change IsUnit (E (subgroupMatrixRingHom R hrep x)) ↔ IsUnit x
  refine ⟨fun h ↦ ?_, fun h ↦ ((isUnit_subgroupMatrixRingHom_iff hrep x).mpr h).map E⟩
  have h' : IsUnit (E.symm (E (subgroupMatrixRingHom R hrep x))) := h.map E.symm
  rw [RingEquiv.symm_apply_apply] at h'
  exact (isUnit_subgroupMatrixRingHom_iff hrep x).mp h'

/-- Over an integral domain `R`, the units of `Laurent3 R` are precisely the nonzero scalar
multiples `(r : R) • laurentMonomial R i j k` of Laurent monomials. -/
theorem isUnit_laurent3_iff {R : Type*} [CommRing R] [IsDomain R] (f : Laurent3 R) :
    IsUnit f ↔ ∃ (r : Rˣ) (i j k : ℤ), f = (r : R) • laurentMonomial R i j k := by
  rw [AddMonoidAlgebra.isUnit_iff_exists_single]
  refine ⟨fun ⟨⟨i, j, k⟩, _, _, ⟨r, rfl⟩, hf⟩ ↦ ⟨r, i, j, k, by rw [smul_laurentMonomial, hf]⟩,
    fun ⟨r, i, j, k, hf⟩ ↦
      ⟨(i, j, k), (r : R), ⟨⟨(i, j, k), -(i, j, k), add_neg_cancel _, neg_add_cancel _⟩, rfl⟩,
        r.isUnit, by rwa [← smul_laurentMonomial]⟩⟩

/-- Prime-field specialization of `isUnit_laurent3_iff` over `ZMod d` for prime `d`. -/
theorem isUnit_laurent3_zmod_iff (d : ℕ) [Fact d.Prime] (f : Laurent3 (ZMod d)) :
    IsUnit f ↔
      ∃ (r : (ZMod d)ˣ) (i j k : ℤ), f = (r : ZMod d) • laurentMonomial (ZMod d) i j k := by
  exact isUnit_laurent3_iff f

/-- Projection `(i, j, k) ↦ (i, j)` as an additive monoid homomorphism `ℤ × ℤ × ℤ →+ ℤ × ℤ`. -/
private def projXYAddMonoidHom : ℤ × ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Passman's specialization homomorphism `Laurent3 R →ₐ[R] Laurent2 R` sending `x ↦ x`, `y ↦ y`,
and `z ↦ 1`. -/
noncomputable def evalZOneAlgHom (R : Type*) [CommRing R] : Laurent3 R →ₐ[R] Laurent2 R :=
  AddMonoidAlgebra.mapDomainAlgHom R R projXYAddMonoidHom

@[simp]
theorem evalZOneAlgHom_single {R : Type*} [CommRing R] (i j k : ℤ) (r : R) :
    evalZOneAlgHom R (AddMonoidAlgebra.single (i, j, k) r) =
      AddMonoidAlgebra.single (i, j) r := by
  simp [evalZOneAlgHom, projXYAddMonoidHom]

@[simp]
theorem evalZOneAlgHom_laurentMonomial {R : Type*} [CommRing R] (i j k : ℤ) :
    evalZOneAlgHom R (laurentMonomial R i j k) = AddMonoidAlgebra.single (i, j) 1 := by
  simp [laurentMonomial]

@[simp]
theorem evalZOneAlgHom_laurentX (R : Type*) [CommRing R] :
    evalZOneAlgHom R (laurentX R) = AddMonoidAlgebra.single (1, 0) 1 := by
  simp [laurentX_def]

@[simp]
theorem evalZOneAlgHom_laurentXInv (R : Type*) [CommRing R] :
    evalZOneAlgHom R (laurentXInv R) = AddMonoidAlgebra.single (-1, 0) 1 := by
  simp [laurentXInv_def]

@[simp]
theorem evalZOneAlgHom_laurentY (R : Type*) [CommRing R] :
    evalZOneAlgHom R (laurentY R) = AddMonoidAlgebra.single (0, 1) 1 := by
  simp [laurentY_def]

@[simp]
theorem evalZOneAlgHom_laurentYInv (R : Type*) [CommRing R] :
    evalZOneAlgHom R (laurentYInv R) = AddMonoidAlgebra.single (0, -1) 1 := by
  simp [laurentYInv_def]

@[simp]
theorem evalZOneAlgHom_laurentZ (R : Type*) [CommRing R] :
    evalZOneAlgHom R (laurentZ R) = 1 := by
  simp [laurentZ_def, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

@[simp]
theorem evalZOneAlgHom_laurentZInv (R : Type*) [CommRing R] :
    evalZOneAlgHom R (laurentZInv R) = 1 := by
  simp [laurentZInv_def, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

/-- Multiplicative character `Multiplicative (ℤ × ℤ × ℤ) →* Laurent1 R` sending `(i, j, k)` to
`(-1)^{i + j} z^k`. -/
private noncomputable def evalXYNegOneChar (R : Type*) [CommRing R] :
    Multiplicative (ℤ × ℤ × ℤ) →* Laurent1 R where
  toFun p :=
    AddMonoidAlgebra.single p.toAdd.2.2 (((-1 : Rˣ) ^ (p.toAdd.1 + p.toAdd.2.1) : Rˣ) : R)
  map_one' := by
    simp [AddMonoidAlgebra.one_def]
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.single_mul_single]
    rw [add_add_add_comm, zpow_add, Units.val_mul]

/-- Passman's specialization homomorphism `Laurent3 R →ₐ[R] Laurent1 R` sending `x ↦ -1`,
`y ↦ -1`, and `z ↦ z`. -/
noncomputable def evalXYNegOneAlgHom (R : Type*) [CommRing R] : Laurent3 R →ₐ[R] Laurent1 R :=
  AddMonoidAlgebra.lift R (Laurent1 R) (ℤ × ℤ × ℤ) (evalXYNegOneChar R)

@[simp]
theorem evalXYNegOneAlgHom_single {R : Type*} [CommRing R] (i j k : ℤ) (r : R) :
    evalXYNegOneAlgHom R (AddMonoidAlgebra.single (i, j, k) r) =
      AddMonoidAlgebra.single k (r * (((-1 : Rˣ) ^ (i + j) : Rˣ) : R)) := by
  simp [evalXYNegOneAlgHom, evalXYNegOneChar, smul_eq_mul]

@[simp]
theorem evalXYNegOneAlgHom_laurentMonomial {R : Type*} [CommRing R] (i j k : ℤ) :
    evalXYNegOneAlgHom R (laurentMonomial R i j k) =
      AddMonoidAlgebra.single k (((-1 : Rˣ) ^ (i + j) : Rˣ) : R) := by
  simp [laurentMonomial]

@[simp]
theorem evalXYNegOneAlgHom_laurentX (R : Type*) [CommRing R] :
    evalXYNegOneAlgHom R (laurentX R) = -1 := by
  rw [laurentX_def, evalXYNegOneAlgHom_laurentMonomial]
  simp [AddMonoidAlgebra.one_def]

@[simp]
theorem evalXYNegOneAlgHom_laurentXInv (R : Type*) [CommRing R] :
    evalXYNegOneAlgHom R (laurentXInv R) = -1 := by
  have hneg : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := inv_eq_of_mul_eq_one_right (by ext; simp)
  rw [laurentXInv_def, evalXYNegOneAlgHom_laurentMonomial, add_zero, zpow_neg_one, hneg]
  simp [AddMonoidAlgebra.one_def]

@[simp]
theorem evalXYNegOneAlgHom_laurentY (R : Type*) [CommRing R] :
    evalXYNegOneAlgHom R (laurentY R) = -1 := by
  rw [laurentY_def, evalXYNegOneAlgHom_laurentMonomial]
  simp [AddMonoidAlgebra.one_def]

@[simp]
theorem evalXYNegOneAlgHom_laurentYInv (R : Type*) [CommRing R] :
    evalXYNegOneAlgHom R (laurentYInv R) = -1 := by
  have hneg : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := inv_eq_of_mul_eq_one_right (by ext; simp)
  rw [laurentYInv_def, evalXYNegOneAlgHom_laurentMonomial, zero_add, zpow_neg_one, hneg]
  simp [AddMonoidAlgebra.one_def]

@[simp]
theorem evalXYNegOneAlgHom_laurentZ (R : Type*) [CommRing R] :
    evalXYNegOneAlgHom R (laurentZ R) = AddMonoidAlgebra.single 1 1 := by
  simp [laurentZ_def]

@[simp]
theorem evalXYNegOneAlgHom_laurentZInv (R : Type*) [CommRing R] :
    evalXYNegOneAlgHom R (laurentZInv R) = AddMonoidAlgebra.single (-1) 1 := by
  simp [laurentZInv_def]

/-- Over a nontrivial coefficient semiring, a monomial in `Laurent2 R` equals `1` if and only if
both exponents vanish and its coefficient equals `1`. -/
theorem single_eq_one_laurent2_iff {R : Type*} [Semiring R] [Nontrivial R] (i j : ℤ) (r : R) :
    (AddMonoidAlgebra.single (i, j) r : Laurent2 R) = 1 ↔ i = 0 ∧ j = 0 ∧ r = 1 := by
  rw [AddMonoidAlgebra.one_def, ← Prod.mk_zero_zero, AddMonoidAlgebra.single_inj]
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj, hr⟩ ↦ Or.inl ⟨Prod.ext hi hj, hr⟩⟩
  rcases h with ⟨hp, hr⟩ | ⟨_, h10⟩
  · exact ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hr⟩
  · exact False.elim (one_ne_zero h10)

/-- Over a nontrivial coefficient semiring, a monomial in `Laurent1 R` equals `1` if and only if
its exponent vanishes and its coefficient equals `1`. -/
theorem single_eq_one_laurent1_iff {R : Type*} [Semiring R] [Nontrivial R] (k : ℤ) (r : R) :
    (AddMonoidAlgebra.single k r : Laurent1 R) = 1 ↔ k = 0 ∧ r = 1 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_inj]
  refine ⟨fun h ↦ ?_, fun ⟨hk, hr⟩ ↦ Or.inl ⟨hk, hr⟩⟩
  rcases h with ⟨hk, hr⟩ | ⟨_, h10⟩
  · exact ⟨hk, hr⟩
  · exact False.elim (one_ne_zero h10)

/-- Over an integral domain `R`, any unit of `Laurent3 R` mapped to `1` by both `evalZOneAlgHom R`
and `evalXYNegOneAlgHom R` is equal to `1`. -/
theorem eq_one_of_isUnit_of_evalZOne_of_evalXYNegOne {R : Type*} [CommRing R] [IsDomain R]
    {f : Laurent3 R} (hf : IsUnit f) (hz : evalZOneAlgHom R f = 1)
    (hxy : evalXYNegOneAlgHom R f = 1) : f = 1 := by
  obtain ⟨r, i, j, k, rfl⟩ := (isUnit_laurent3_iff f).mp hf
  rw [smul_laurentMonomial, evalZOneAlgHom_single, single_eq_one_laurent2_iff] at hz
  obtain ⟨rfl, rfl, hr⟩ := hz
  rw [smul_laurentMonomial, hr, evalXYNegOneAlgHom_single, one_mul, add_zero, zpow_zero,
    Units.val_one, single_eq_one_laurent1_iff] at hxy
  rw [hr, hxy.1, one_smul, laurentMonomial_zero_zero_zero]

end LaurentInfrastructure

end Papers.arxiv_2108_06570
