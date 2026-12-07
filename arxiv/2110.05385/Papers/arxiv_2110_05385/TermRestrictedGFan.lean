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

public import Papers.arxiv_2110_05385.RestrictedGFan
public import PaperLib.RingTheory.Groebner.Schreyer.Buchberger

/-!
# $T$-Restricted Gröbner Fans and $T$-Separating Module Re-Embeddings

This module formalizes Section 7 (``, lines 1732–2030) of Martin Kreuzer,
Le Ngoc Long, and Lorenzo Robbiano, *Restricted Gröbner fans and re-embeddings of affine algebras*
(`arXiv:2110.05385v3`), generalizing $Z$-restricted Gröbner fans from sets of indeterminates $Z$
to finite sets of non-unit terms $T \subseteq \mathbb{T}^n \setminus \{1\}$.

## Main declarations

- `IsCoherentlyTermSeparating`, `IsTermSeparatingOrder`, `MarkedReducedGB`,
  `termRestrictedGroebnerFan`: Definition 7.2 (``) of coherently $T$-separating
  polynomial families, $T$-separating monomial orders, marked reduced Gröbner bases, and the
  $T$-restricted Gröbner fan $\mathrm{GFan}_T(I)$.
- `markedReducedGB_eq_markedBasis`, `termRestrictedGroebnerFan_eq_restrictedGroebnerFan`:
  specialization $\mathrm{GFan}_T(I) = \mathrm{GFan}_Z(I)$ when $T$ consists of the linear
  monomials of $Z$ (lines 1811–1814).
- `termSupportVars`, `termOrderIdeal`, `termOrderIdeal_isLowerSet`: the support variables
  $Z = \mathrm{Supp}(T)$ and the order ideal $\mathcal{O}_T \subseteq \mathbb{T}(Z)$ of
  Proposition 7.4(a).
- `TermRestrictedModule`, `termModuleToPoly`, `termModuleToPoly_injective`,
  `mem_range_termModuleToPoly_iff`: the free $K[Y]$-module $M = \bigoplus_{u \in \mathcal{O}_T}
  u \cdot K[Y]$ and its canonical $K[Y]$-linear embedding into $P = K[X]$.
- `termModuleOrder`, `isModuleMonomialOrder_termModuleOrder`: the induced $K[Y]$-module
  monomial order $\sigma_M$ on $M$.
- `termNormalRemainder`, `isModuleGroebnerBasis_termRestricted`,
  `termSeparatingModuleReembedding`: Proposition 7.4(b) (repaired via normal remainders
  $\mathrm{NF}_F(x^u g)$ modulo $F = \{g \in G \mid \mathrm{LT}_\sigma(g) \in T\}$ for
  $u \in \mathbb{T}(Z)$ and $g \in G \setminus F$) and Proposition 7.4(c), the $K[Y]$-module
  re-embedding isomorphism $P / I \simeq_{K[Y]} M / (I \cap M)$.
- `easyT`, `easyG`, `easyI`, `easyV₁`, `easyV₂`, `isReducedGroebnerBasis_easyG`,
  `comap_easyI_eq_span`, `range_inter_easyI_eq_span`, `example7_5_moduleReembedding`:
  formalization of Example 7.5 (``).

## Source correspondence

- `main.tex`:
  - Definition 7.2 (``) & lines 1811–1817: `IsCoherentlyTermSeparating`,
    `IsTermSeparatingOrder`, `MarkedReducedGB`, `termRestrictedGroebnerFan`,
    `markedReducedGB_eq_markedBasis`, `termRestrictedGroebnerFan_eq_restrictedGroebnerFan`,
    `exists_coherentlyTermSeparating_of_mem_termRestrictedGroebnerFan`.
  - Proposition 7.4 (lines 1851–1920): `termOrderIdeal_isLowerSet`, `termModuleToPoly_injective`,
    `mem_range_termModuleToPoly_iff`, `termNormalRemainder`,
    `isModuleGroebnerBasis_termRestricted`, `termSeparatingModuleReembedding`.
  - Example 7.5 (``, lines 1932–1955): `mem_termOrderIdeal_easyT_iff`,
    `isReducedGroebnerBasis_easyG`, `comap_easyI_eq_span`, `range_inter_easyI_eq_span`,
    `example7_5_moduleReembedding`.

## Formalization Notes

- Proposition 7.4(b) (`main.tex`, lines 1863–1875): the literal un-normalized set
  $H = \{u g_i \mid u \in \mathbb{T}(Z),\; i > s,\; \mathrm{Supp}(u g_i) \subseteq M\}$ can omit
  required module Gröbner basis generators when multiplying $g_i$ by $u \in \mathbb{T}(Z)$ creates
  tail monomials divisible by $T$ whose $F$-reduction lands in $I \cap M$ (explicit counterexample
  in `Papers.arxiv_2110_05385.Errata`). Replacing $u g_i$ by its normal remainder modulo
  $F = \{g \in G \mid \mathrm{LT}_\sigma(g) \in T\}$ (`termNormalRemainder m F`) yields a valid
  $\sigma_M$-Gröbner basis of $I \cap M$ (`isModuleGroebnerBasis_termRestricted`) while agreeing
  with $u g_i$ whenever $\mathrm{Supp}(u g_i) \subseteq M$ (`termNormalRemainder_of_mem_range`).
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### 1. Coherently $T$-Separating Families and $T$-Restricted Gröbner Fans -/

section TermSeparatingDefs

/-- A family `f : T → MvPolynomial σ R` indexed by a finite set of non-unit terms `T` is
coherently $T$-separating if there exists a monomial order `m` on `σ` such that each `f t` is
nonzero with leading exponent `t.1`, and no monomial in the support of `f t₂` is divisible by
`t₁.1` for `t₁ ≠ t₂`. -/
def IsCoherentlyTermSeparating.{u, v, w} {σ : Type u} {R : Type v} [CommSemiring R]
    (T : Finset (σ →₀ ℕ)) (f : T → MvPolynomial σ R) : Prop :=
  (∀ t ∈ T, t ≠ 0) ∧
    ∃ m : MonomialOrder.{u, w} σ,
      (∀ t : T, f t ≠ 0 ∧ m.degree (f t) = t.1) ∧
      ∀ t₁ t₂ : T, t₁ ≠ t₂ → ∀ c ∈ (f t₂).support, ¬ t₁.1 ≤ c

/-- Definitional characterization of `IsCoherentlyTermSeparating`. -/
@[simp]
theorem isCoherentlyTermSeparating_iff.{u, v, w} {σ : Type u} {R : Type v} [CommSemiring R]
    {T : Finset (σ →₀ ℕ)} {f : T → MvPolynomial σ R} :
    IsCoherentlyTermSeparating.{u, v, w} T f ↔
      (∀ t ∈ T, t ≠ 0) ∧
      ∃ m : MonomialOrder.{u, w} σ,
        (∀ t : T, f t ≠ 0 ∧ m.degree (f t) = t.1) ∧
        ∀ t₁ t₂ : T, t₁ ≠ t₂ → ∀ c ∈ (f t₂).support, ¬ t₁.1 ≤ c :=
  Iff.rfl

/-- A monomial order `m` on `σ` is a $T$-separating monomial order for an ideal `I` if `T`
consists of non-unit terms and there exists a coherently $T$-separating family
`f : T → MvPolynomial σ R` of elements of `I` witnessed by `m`. -/
def IsTermSeparatingOrder.{u, v, w} {σ : Type u} {R : Type v} [CommSemiring R]
    (T : Finset (σ →₀ ℕ)) (I : Ideal (MvPolynomial σ R)) (m : MonomialOrder.{u, w} σ) :
    Prop :=
  (∀ t ∈ T, t ≠ 0) ∧
    ∃ f : T → MvPolynomial σ R,
      (∀ t : T, f t ∈ I ∧ f t ≠ 0 ∧ m.degree (f t) = t.1) ∧
      ∀ t₁ t₂ : T, t₁ ≠ t₂ → ∀ c ∈ (f t₂).support, ¬ t₁.1 ≤ c

/-- Definitional characterization of `IsTermSeparatingOrder`. -/
@[simp]
theorem isTermSeparatingOrder_iff.{u, v, w} {σ : Type u} {R : Type v} [CommSemiring R]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ R)} {m : MonomialOrder.{u, w} σ} :
    IsTermSeparatingOrder.{u, v, w} T I m ↔
      (∀ t ∈ T, t ≠ 0) ∧
        ∃ f : T → MvPolynomial σ R,
          (∀ t : T, f t ∈ I ∧ f t ≠ 0 ∧ m.degree (f t) = t.1) ∧
          ∀ t₁ t₂ : T, t₁ ≠ t₂ → ∀ c ∈ (f t₂).support, ¬ t₁.1 ≤ c :=
  Iff.rfl

/-- A $T$-separating monomial order for `I` provides a coherently $T$-separating family inside
`I`. -/
theorem IsTermSeparatingOrder.exists_coherentlyTermSeparating.{u, v, w}
    {σ : Type u} {R : Type v} [CommSemiring R]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ R)} {m : MonomialOrder.{u, w} σ}
    (hm : IsTermSeparatingOrder.{u, v, w} T I m) :
    ∃ f : T → MvPolynomial σ R,
      (∀ t : T, f t ∈ I) ∧ IsCoherentlyTermSeparating.{u, v, w} T f := by
  obtain ⟨hT, f, hfI, hsep⟩ := hm
  exact ⟨f, fun t ↦ (hfI t).1, hT, m, fun t ↦ ⟨(hfI t).2.1, (hfI t).2.2⟩, hsep⟩

/-- The marked reduced Gröbner basis of `I` with respect to `m`, consisting of pairs
`(m.degree g, g)` for `g` in the reduced `m`-Gröbner basis `G` of `I`. -/
def MarkedReducedGB.{u, v, w} {σ : Type u} {K : Type v} [Field K] (m : MonomialOrder.{u, w} σ)
    (I : Ideal (MvPolynomial σ K)) : Set ((σ →₀ ℕ) × MvPolynomial σ K) :=
  {p | ∃ G, m.IsReducedGroebnerBasis G I ∧ ∃ g ∈ G, p = (m.degree g, g)}

/-- If `G` is the reduced `m`-Gröbner basis of `I`, then `MarkedReducedGB m I` coincides with
`markedBasis m G`. -/
theorem markedReducedGB_eq_markedBasis.{u, v, w} {σ : Type u} {K : Type v} [Field K]
    {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)} {G : Set (MvPolynomial σ K)}
    (hG : m.IsReducedGroebnerBasis G I) :
    MarkedReducedGB m I = markedBasis m G := by
  ext p
  rw [mem_markedBasis_iff]
  exact ⟨fun ⟨H, hH, g, hgH, hpeq⟩ ↦ by subst hpeq; exact ⟨hH.eq hG ▸ hgH, rfl⟩,
    fun ⟨hp2, hp1⟩ ↦ ⟨G, hG, p.2, hp2, Prod.ext hp1.symm rfl⟩⟩

/-- The $T$-restricted Gröbner fan $\mathrm{GFan}_T(I)$: the set of all marked reduced Gröbner
bases of `I` whose leading monomials contain `T` (where `T` consists of non-unit terms). -/
def termRestrictedGroebnerFan.{u, v, w} {σ : Type u} {K : Type v} [Field K]
    (T : Finset (σ →₀ ℕ)) (I : Ideal (MvPolynomial σ K)) :
    Set (Set ((σ →₀ ℕ) × MvPolynomial σ K)) :=
  {MBar | (∀ t ∈ T, t ≠ 0) ∧ ∃ m : MonomialOrder.{u, w} σ, MBar = MarkedReducedGB m I ∧
    (T : Set (σ →₀ ℕ)) ⊆ Prod.fst '' MBar}

/-- When `T` consists of the linear variable monomials `{Finsupp.single z 1 | z ∈ Z}`, the
$T$-restricted Gröbner fan `termRestrictedGroebnerFan.{u, v, u} T I` coincides with
`restrictedGroebnerFan Z I`. -/
theorem termRestrictedGroebnerFan_eq_restrictedGroebnerFan.{u, v}
    {σ : Type u} {K : Type v} [Field K] {Z : Finset σ} {T : Finset (σ →₀ ℕ)}
    (hT : (T : Set (σ →₀ ℕ)) = (fun z ↦ Finsupp.single z 1) '' (Z : Set σ))
    (I : Ideal (MvPolynomial σ K)) :
    termRestrictedGroebnerFan.{u, v, u} T I = restrictedGroebnerFan Z I := by
  have hTne : ∀ t ∈ T, t ≠ 0 := by
    intro t ht
    have ht' : t ∈ (T : Set (σ →₀ ℕ)) := ht
    rw [hT] at ht'
    obtain ⟨z, _, rfl⟩ := ht'
    exact Finsupp.single_ne_zero.2 one_ne_zero
  ext B
  constructor
  · rintro ⟨_, m, rfl, hsub⟩
    obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
    rw [markedReducedGB_eq_markedBasis hG] at hsub ⊢
    refine ⟨⟨m, G, hG, rfl⟩, fun z ↦ ?_⟩
    have ht : Finsupp.single z.1 1 ∈ (T : Set (σ →₀ ℕ)) := by
      rw [hT]; exact ⟨z.1, z.2, rfl⟩
    obtain ⟨⟨d, g⟩, hmem, hfst⟩ := hsub ht
    dsimp only at hfst
    subst hfst
    exact ⟨g, hmem⟩
  · rintro ⟨⟨m, G, hG, rfl⟩, hZ⟩
    refine ⟨hTne, m, (markedReducedGB_eq_markedBasis hG).symm, ?_⟩
    rw [hT]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := hZ ⟨z, hz⟩
    exact ⟨(Finsupp.single z 1, g), hg, rfl⟩

/-- Every element of `termRestrictedGroebnerFan T I` extracts a coherently $T$-separating family
in `I`. -/
theorem exists_coherentlyTermSeparating_of_mem_termRestrictedGroebnerFan.{u, v, w}
    {σ : Type u} {K : Type v} [Field K]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ K)}
    {MBar : Set ((σ →₀ ℕ) × MvPolynomial σ K)}
    (hMBar : MBar ∈ termRestrictedGroebnerFan.{u, v, w} T I) :
    ∃ f : T → MvPolynomial σ K,
      (∀ t : T, f t ∈ I) ∧ IsCoherentlyTermSeparating.{u, v, w} T f := by
  classical
  obtain ⟨hT, m, rfl, hsub⟩ := hMBar
  obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
  have hex : ∀ t : T, ∃ g ∈ G, m.degree g = t.1 := by
    intro t
    obtain ⟨p, ⟨H, hH, g, hgH, rfl⟩, hdeg⟩ := hsub t.2
    rw [hH.eq hG] at hgH
    exact ⟨g, hgH, hdeg⟩
  choose g hgG hgdeg using hex
  refine ⟨g, fun t ↦ hG.isGroebnerBasis.subset (hgG t), hT, m,
    fun t ↦ ⟨hG.ne_zero _ (hgG t), hgdeg t⟩, fun t₁ t₂ hne c hc hle ↦ ?_⟩
  have hgne : g t₁ ≠ g t₂ := fun h ↦ hne (Subtype.ext ((hgdeg t₁).symm.trans
    ((congrArg m.degree h).trans (hgdeg t₂))))
  exact hG.not_degree_le (g t₂) (hgG t₂) c hc (g t₁) (hgG t₁) hgne ((hgdeg t₁).symm ▸ hle)

end TermSeparatingDefs

/-! ### 2. Support Variables $Z$, Order Ideal $\mathcal{O}_T$, and Free $K[Y]$-Module $M$ -/

/-- Canonical $K[Y]$-algebra structure on $K[X]$ via `elimRename Z K`. -/
@[instance_reducible]
noncomputable def complVarsAlgebra {σ K : Type*} [CommSemiring K] {Z : Finset σ} :
    Algebra (MvPolynomial (ComplVars Z) K) (MvPolynomial σ K) :=
  (elimRename Z K).toRingHom.toAlgebra

section TermOrderIdealAndModule

attribute [local instance] complVarsAlgebra

/-- Scalar multiplication on `MvPolynomial σ K` over `MvPolynomial (ComplVars Z) K` multiplies via
`elimRename Z K`. -/
theorem elimRename_smul_def {σ K : Type*} [CommSemiring K] (Z : Finset σ)
    (p : MvPolynomial (ComplVars Z) K) (f : MvPolynomial σ K) :
    p • f = elimRename Z K p * f :=
  rfl

/-- The finite set $Z = \mathrm{Supp}(T)$ of variables dividing at least one term in `T`. -/
noncomputable def termSupportVars {σ : Type*} (T : Finset (σ →₀ ℕ)) : Finset σ :=
  by classical exact T.biUnion Finsupp.support

/-- Membership in `termSupportVars T` iff the variable occurs in the support of some `t ∈ T`. -/
@[simp]
theorem mem_termSupportVars_iff {σ : Type*} {T : Finset (σ →₀ ℕ)} {x : σ} :
    x ∈ termSupportVars T ↔ ∃ t ∈ T, x ∈ t.support := by
  classical
  simp [termSupportVars]

/-- Every variable in the support of a term `t ∈ T` belongs to `termSupportVars T`. -/
theorem mem_termSupportVars_of_mem_support {σ : Type*} {T : Finset (σ →₀ ℕ)}
    {t : σ →₀ ℕ} (ht : t ∈ T) {x : σ} (hx : x ∈ t.support) :
    x ∈ termSupportVars T :=
  mem_termSupportVars_iff.2 ⟨t, ht, hx⟩

/-- A term `t ∈ T` has zero exponent at every variable in `ComplVars (termSupportVars T)`. -/
theorem apply_complVars_eq_zero_of_mem {σ : Type*} {T : Finset (σ →₀ ℕ)}
    {t : σ →₀ ℕ} (ht : t ∈ T) (y : ComplVars (termSupportVars T)) :
    t y.1 = 0 := by
  by_contra hne
  exact y.2 (mem_termSupportVars_of_mem_support ht (Finsupp.mem_support_iff.2 hne))

/-- The order ideal $\mathcal{O}_T \subseteq \mathbb{T}(Z)$ of monomials in the variables
`Z = termSupportVars T` not divisible by any term in `T`. -/
def termOrderIdeal {σ : Type*} (T : Finset (σ →₀ ℕ)) :
    Set (termSupportVars T →₀ ℕ) :=
  {u | ∀ t ∈ T, ¬ t ≤ u.mapDomain Subtype.val}

/-- The set `termOrderIdeal T` is a lower set (order ideal) in `termSupportVars T →₀ ℕ`. -/
theorem termOrderIdeal_isLowerSet {σ : Type*} (T : Finset (σ →₀ ℕ)) :
    IsLowerSet (termOrderIdeal T) := by
  intro u v hvu hu t ht hle
  exact hu t ht (hle.trans (Finsupp.mapDomain_mono hvu))

/-- Canonical `Z`-part of an exponent `c : σ →₀ ℕ`. -/
noncomputable def zPart {σ : Type*} (Z : Finset σ) (c : σ →₀ ℕ) : Z →₀ ℕ :=
  c.comapDomain (Subtype.val : Z → σ) Subtype.val_injective.injOn

/-- Canonical `ComplVars Z`-part of an exponent `c : σ →₀ ℕ`. -/
noncomputable def yPart {σ : Type*} (Z : Finset σ) (c : σ →₀ ℕ) : ComplVars Z →₀ ℕ :=
  c.comapDomain (Subtype.val : ComplVars Z → σ) Subtype.val_injective.injOn

/-- Recombining `zPart Z c` and `yPart Z c` recovers `c`. -/
theorem zPart_add_yPart {σ : Type*} (Z : Finset σ) (c : σ →₀ ℕ) :
    (zPart Z c).mapDomain Subtype.val + (yPart Z c).mapDomain Subtype.val = c := by
  ext x
  simp only [Finsupp.add_apply, zPart, yPart]
  by_cases hx : x ∈ Z
  · have hnot : x ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
      rintro ⟨y, rfl⟩
      exact y.2 hx
    have hx' : (⟨x, hx⟩ : Z).1 = x := rfl
    rw [Finsupp.mapDomain_of_notMem_range _ x hnot, add_zero, ← hx',
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Subtype.val_injective.injOn
        (Set.mem_univ (⟨x, hx⟩ : Z)), Finsupp.comapDomain_apply]
  · have hnot : x ∉ Set.range (Subtype.val : Z → σ) := by
      rintro ⟨z, rfl⟩
      exact hx z.2
    have hx' : (⟨x, hx⟩ : ComplVars Z).1 = x := rfl
    rw [Finsupp.mapDomain_of_notMem_range _ x hnot, zero_add, ← hx',
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Subtype.val_injective.injOn
        (Set.mem_univ (⟨x, hx⟩ : ComplVars Z)), Finsupp.comapDomain_apply]

/-- Uniqueness of the `(Z, Y)` exponent decomposition. -/
theorem eq_of_mapDomain_add_eq {σ : Type*} (Z : Finset σ) {u₁ u₂ : Z →₀ ℕ}
    {d₁ d₂ : ComplVars Z →₀ ℕ}
    (h : u₁.mapDomain Subtype.val + d₁.mapDomain Subtype.val =
      u₂.mapDomain Subtype.val + d₂.mapDomain Subtype.val) :
    u₁ = u₂ ∧ d₁ = d₂ := by
  refine ⟨?_, ?_⟩
  · ext z
    have hz := congrArg (fun f : σ →₀ ℕ ↦ f z.1) h
    have hnot : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
      rintro ⟨y, hy⟩
      exact y.2 (hy ▸ z.2)
    simpa only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ z.1 hnot, add_zero,
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Subtype.val_injective.injOn
        (Set.mem_univ z)] using hz
  · ext y
    have hy := congrArg (fun f : σ →₀ ℕ ↦ f y.1) h
    have hnot : y.1 ∉ Set.range (Subtype.val : Z → σ) := by
      rintro ⟨z, hz⟩
      exact y.2 (hz ▸ z.2)
    simpa only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ y.1 hnot, zero_add,
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Subtype.val_injective.injOn
        (Set.mem_univ y)] using hy

/-- Divisibility by `t ∈ T` depends only on `zPart (termSupportVars T) c`. -/
theorem term_le_iff_le_zPart {σ : Type*} {T : Finset (σ →₀ ℕ)} {t : σ →₀ ℕ}
    (ht : t ∈ T) (c : σ →₀ ℕ) :
    t ≤ c ↔ t ≤ (zPart (termSupportVars T) c).mapDomain Subtype.val := by
  refine ⟨fun h x ↦ ?_, fun h ↦ h.trans ?_⟩
  · by_cases hx : x ∈ t.support
    · let z : termSupportVars T := ⟨x, mem_termSupportVars_of_mem_support ht hx⟩
      have hzx : z.1 = x := rfl
      rw [← hzx, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
        Subtype.val_injective.injOn (Set.mem_univ z), zPart, Finsupp.comapDomain_apply]
      exact h z.1
    · rw [Finsupp.notMem_support_iff.1 hx]
      exact Nat.zero_le _
  · conv_rhs => rw [← zPart_add_yPart (termSupportVars T) c]
    exact le_self_add

/-- An exponent `c : σ →₀ ℕ` is not divisible by any `t ∈ T` iff `zPart (termSupportVars T) c`
lies in `termOrderIdeal T`. -/
theorem forall_not_le_iff_zPart_mem {σ : Type*} (T : Finset (σ →₀ ℕ))
    (c : σ →₀ ℕ) :
    (∀ t ∈ T, ¬ t ≤ c) ↔ zPart (termSupportVars T) c ∈ termOrderIdeal T := by
  simp only [termOrderIdeal, Set.mem_ofPred_eq]
  exact forall₂_congr fun t ht ↦ (term_le_iff_le_zPart ht c).not

/-- The free $K[Y]$-module $M = \bigoplus_{u \in \mathcal{O}_T} u \cdot K[Y]$ indexed by
`termOrderIdeal T`. -/
noncomputable abbrev TermRestrictedModule {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] : Type _ :=
  termOrderIdeal T →₀ MvPolynomial (ComplVars (termSupportVars T)) K

private theorem elimRename_X {σ : Type*} (Z : Finset σ) (R : Type*) [CommSemiring R]
    (y : ComplVars Z) :
    elimRename Z R (X y) = X y.1 :=
  rename_X _ y

private theorem elimRename_monomial {σ : Type*} (Z : Finset σ) (R : Type*) [CommSemiring R]
    (d : ComplVars Z →₀ ℕ) (r : R) :
    elimRename Z R (monomial d r) = monomial (d.mapDomain Subtype.val) r :=
  rename_monomial _ d r

private theorem support_elimRename {σ : Type*} [DecidableEq σ] (Z : Finset σ) (R : Type*)
    [CommSemiring R] (p : MvPolynomial (ComplVars Z) R) :
    (elimRename Z R p).support = p.support.image (Finsupp.mapDomain Subtype.val) :=
  support_rename_of_injective Subtype.val_injective

private theorem coeff_elimRename_mapDomain {σ : Type*} (Z : Finset σ) (R : Type*)
    [CommSemiring R] (p : MvPolynomial (ComplVars Z) R) (d : ComplVars Z →₀ ℕ) :
    (elimRename Z R p).coeff (d.mapDomain Subtype.val) = p.coeff d :=
  coeff_rename_mapDomain _ Subtype.val_injective p d

/-- Canonical $K[Y]$-linear embedding `termModuleToPoly : TermRestrictedModule T K →ₗ[K[Y]] P`
mapping `Finsupp.single u p ↦ monomial (u.1.mapDomain Subtype.val) 1 * elimRename Z K p`. -/
noncomputable def termModuleToPoly {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] :
    TermRestrictedModule T K →ₗ[MvPolynomial (ComplVars (termSupportVars T)) K]
      MvPolynomial σ K :=
  Finsupp.linearCombination (MvPolynomial (ComplVars (termSupportVars T)) K)
    fun u : termOrderIdeal T ↦ monomial (u.1.mapDomain Subtype.val) 1

/-- Application of `termModuleToPoly` on a basis vector `Finsupp.single u p`. -/
@[simp]
theorem termModuleToPoly_single {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] (u : termOrderIdeal T)
    (p : MvPolynomial (ComplVars (termSupportVars T)) K) :
    termModuleToPoly T K (Finsupp.single u p) =
      monomial (u.1.mapDomain Subtype.val) 1 * elimRename (termSupportVars T) K p := by
  simp [termModuleToPoly, elimRename_smul_def, mul_comm]

/-- Expansion of `termModuleToPoly T K v` as a finite sum over `v.support`. -/
theorem termModuleToPoly_apply_eq_sum {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] (v : TermRestrictedModule T K) :
    termModuleToPoly T K v =
      ∑ u' ∈ v.support,
        monomial (u'.1.mapDomain Subtype.val) 1 * elimRename (termSupportVars T) K (v u') := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun u' _ ↦ termModuleToPoly_single T K u' (v u')

/-- Coefficient extraction formula for `termModuleToPoly T K v` at mixed exponent
`u.1.mapDomain Subtype.val + d.mapDomain Subtype.val`. -/
theorem coeff_termModuleToPoly_add {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] (v : TermRestrictedModule T K) (u : termOrderIdeal T)
    (d : ComplVars (termSupportVars T) →₀ ℕ) :
    (termModuleToPoly T K v).coeff
        (u.1.mapDomain Subtype.val + d.mapDomain Subtype.val) =
      (v u).coeff d := by
  classical
  let Z := termSupportVars T
  rw [termModuleToPoly_apply_eq_sum, coeff_sum]
  have hterm (u' : termOrderIdeal T) :
      (monomial (u'.1.mapDomain Subtype.val) 1 * elimRename Z K (v u')).coeff
        (u.1.mapDomain Subtype.val + d.mapDomain Subtype.val) =
      if u' = u then (v u).coeff d else 0 := by
    rw [coeff_monomial_mul', one_mul]
    split_ifs with hle heq heq'
    · subst heq
      rw [add_tsub_cancel_left, coeff_elimRename_mapDomain]
    · by_cases hmem : (u.1.mapDomain Subtype.val + d.mapDomain Subtype.val -
          u'.1.mapDomain Subtype.val) ∈ (elimRename Z K (v u')).support
      · rw [support_elimRename, Finset.mem_image] at hmem
        obtain ⟨d', _, hd'⟩ := hmem
        have hsum : u'.1.mapDomain Subtype.val + d'.mapDomain Subtype.val =
            u.1.mapDomain Subtype.val + d.mapDomain Subtype.val := by
          rw [hd', add_tsub_cancel_of_le hle]
        exact absurd (Subtype.ext (eq_of_mapDomain_add_eq Z hsum).1) heq
      · exact notMem_support_iff.1 hmem
    · exact absurd (heq' ▸ le_self_add) hle
    · rfl
  rw [Finset.sum_congr rfl fun u' _ ↦ hterm u']
  by_cases hu : u ∈ v.support
  · rw [Finset.sum_eq_single u (fun _ _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd h hne)
      (fun h ↦ absurd hu h), ite_eq_left_iff.2 fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero fun _ hmem ↦
      ite_eq_right_iff.2 fun h ↦ absurd h (ne_of_mem_of_not_mem hmem hu),
      Finsupp.notMem_support_iff.1 hu]
    simp

/-- The $K[Y]$-linear embedding `termModuleToPoly T K` is injective. -/
theorem termModuleToPoly_injective {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] :
    Function.Injective (termModuleToPoly T K) := by
  intro v₁ v₂ hv
  ext u d
  have h := congrArg (fun p : MvPolynomial σ K ↦
    p.coeff (u.1.mapDomain Subtype.val + d.mapDomain Subtype.val)) hv
  rwa [coeff_termModuleToPoly_add, coeff_termModuleToPoly_add] at h

/-- Characterization of the image of `termModuleToPoly T K` as the polynomials whose support
contains no exponent divisible by any `t ∈ T`. -/
theorem mem_range_termModuleToPoly_iff {σ : Type*} (T : Finset (σ →₀ ℕ))
    (K : Type*) [CommSemiring K] {f : MvPolynomial σ K} :
    f ∈ LinearMap.range (termModuleToPoly T K) ↔ ∀ c ∈ f.support, ∀ t ∈ T, ¬ t ≤ c := by
  classical
  let Z := termSupportVars T
  constructor
  · rintro ⟨v, rfl⟩ c hc
    rw [forall_not_le_iff_zPart_mem]
    have hcoeff : (termModuleToPoly T K v).coeff
        ((zPart Z c).mapDomain Subtype.val + (yPart Z c).mapDomain Subtype.val) ≠ 0 := by
      rw [zPart_add_yPart]
      exact mem_support_iff.1 hc
    by_contra hz
    have hmem : ∀ u : termOrderIdeal T, u.1 ≠ zPart Z c := fun u h ↦ hz (h ▸ u.2)
    rw [termModuleToPoly_apply_eq_sum, coeff_sum] at hcoeff
    refine hcoeff (Finset.sum_eq_zero fun u' _ ↦ ?_)
    rw [coeff_monomial_mul', one_mul]
    split_ifs with hle
    · refine notMem_support_iff.1 fun hs ↦ ?_
      rw [support_elimRename, Finset.mem_image] at hs
      obtain ⟨d', _, hd'⟩ := hs
      have hsum : u'.1.mapDomain Subtype.val + d'.mapDomain Subtype.val =
          (zPart Z c).mapDomain Subtype.val + (yPart Z c).mapDomain Subtype.val := by
        rw [hd', add_tsub_cancel_of_le hle]
      exact hmem u' (eq_of_mapDomain_add_eq Z hsum).1
    · rfl
  · intro hsupp
    let v : TermRestrictedModule T K :=
      ∑ c ∈ f.support.attach,
        Finsupp.single ⟨zPart Z c.1, (forall_not_le_iff_zPart_mem T c.1).1 (hsupp c.1 c.2)⟩
          (monomial (yPart Z c.1) (f.coeff c.1))
    refine ⟨v, ?_⟩
    simp only [v, map_sum, termModuleToPoly_single, elimRename_monomial,
      monomial_mul_monomial, one_mul]
    rw [Finset.sum_congr rfl (fun x _ ↦ by rw [zPart_add_yPart]),
      Finset.sum_attach f.support (fun c ↦ monomial c (f.coeff c))]
    exact f.as_sum.symm

end TermOrderIdealAndModule

/-! ### 3. Induced Module Monomial Order $\sigma_M$ -/

section TermModuleMonomialOrder

/-- Exponent embedding `(cY, u) ↦ m.toSyn (u.1.mapDomain Subtype.val + cY.mapDomain Subtype.val)`
from `(ComplVars Z →₀ ℕ) × termOrderIdeal T` into `m.syn`. -/
noncomputable def termModuleSynMap {σ : Type*} (T : Finset (σ →₀ ℕ))
    (m : MonomialOrder σ)
    (p : (ComplVars (termSupportVars T) →₀ ℕ) × termOrderIdeal T) : m.syn :=
  m.toSyn (p.2.1.mapDomain Subtype.val + p.1.mapDomain Subtype.val)

/-- `termModuleSynMap T m` is injective by uniqueness of the `(Z, Y)` exponent split. -/
theorem termModuleSynMap_injective {σ : Type*} (T : Finset (σ →₀ ℕ))
    (m : MonomialOrder σ) :
    Function.Injective (termModuleSynMap T m) := by
  intro ⟨c₁, u₁⟩ ⟨c₂, u₂⟩ h
  have h' := eq_of_mapDomain_add_eq (termSupportVars T) (m.toSyn.injective h)
  exact Prod.ext h'.2 (Subtype.ext h'.1)

/-- The value monoid subtype in `m.syn` for the induced module monomial order on
`TermRestrictedModule T K`. -/
noncomputable abbrev TermModuleOrderSyn {σ : Type*} (T : Finset (σ →₀ ℕ))
    (m : MonomialOrder σ) : Type _ :=
  Set.range (termModuleSynMap T m)

/-- The induced $K[Y]$-module monomial order $\sigma_M$ on `TermRestrictedModule T K`. -/
noncomputable def termModuleOrder {σ : Type*} (T : Finset (σ →₀ ℕ))
    (m : MonomialOrder σ) :
    ((ComplVars (termSupportVars T) →₀ ℕ) × termOrderIdeal T) ≃ TermModuleOrderSyn T m :=
  Equiv.ofInjective (termModuleSynMap T m) (termModuleSynMap_injective T m)

/-- Underlying `m.syn` value of `termModuleOrder T m p`. -/
@[simp]
theorem coe_termModuleOrder_apply {σ : Type*} (T : Finset (σ →₀ ℕ))
    (m : MonomialOrder σ)
    (p : (ComplVars (termSupportVars T) →₀ ℕ) × termOrderIdeal T) :
    ((termModuleOrder T m p : TermModuleOrderSyn T m) : m.syn) =
      m.toSyn (p.2.1.mapDomain Subtype.val + p.1.mapDomain Subtype.val) :=
  rfl

/-- `termModuleOrder T m` is a module monomial order in the sense of
`MonomialOrder.IsModuleMonomialOrder`. -/
theorem isModuleMonomialOrder_termModuleOrder {σ : Type*} (T : Finset (σ →₀ ℕ))
    (m : MonomialOrder σ) :
    MonomialOrder.IsModuleMonomialOrder (termModuleOrder T m) := by
  refine ⟨fun p γ ↦ ?_, fun p₁ p₂ γ h ↦ ?_⟩
  · change m.toSyn (p.2.1.mapDomain Subtype.val + p.1.mapDomain Subtype.val) ≤
      m.toSyn (p.2.1.mapDomain Subtype.val + (p.1 + γ).mapDomain Subtype.val)
    rw [Finsupp.mapDomain_add, ← add_assoc]
    exact m.toSyn_monotone le_self_add
  · change m.toSyn (p₁.2.1.mapDomain Subtype.val + (p₁.1 + γ).mapDomain Subtype.val) ≤
      m.toSyn (p₂.2.1.mapDomain Subtype.val + (p₂.1 + γ).mapDomain Subtype.val)
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, ← add_assoc, ← add_assoc, map_add, map_add]
    conv_rhs => rw [map_add, map_add]
    have h12 : m.toSyn (p₁.2.1.mapDomain Subtype.val) + m.toSyn (p₁.1.mapDomain Subtype.val) ≤
        m.toSyn (p₂.2.1.mapDomain Subtype.val) + m.toSyn (p₂.1.mapDomain Subtype.val) := by
      rw [← map_add, ← map_add]
      exact h
    gcongr

/-- Compatibility of `moduleDegree (termModuleOrder T m)` with `m.degree ∘ termModuleToPoly T K`. -/
theorem moduleDegree_termModuleOrder_eq_degree {σ K : Type*} [CommSemiring K]
    (T : Finset (σ →₀ ℕ)) (m : MonomialOrder σ) {v : TermRestrictedModule T K} (hv : v ≠ 0) :
    (MonomialOrder.moduleDegree (termModuleOrder T m) hv).2.1.mapDomain Subtype.val +
      (MonomialOrder.moduleDegree (termModuleOrder T m) hv).1.mapDomain Subtype.val =
      m.degree (termModuleToPoly T K v) := by
  let Z := termSupportVars T
  let f := termModuleToPoly T K v
  have hf : f ≠ 0 := fun h0 ↦ hv (termModuleToPoly_injective T K (h0.trans (map_zero _).symm))
  let p := MonomialOrder.moduleDegree (termModuleOrder T m) hv
  have hp_mem : p ∈ MonomialOrder.moduleSupport v :=
    MonomialOrder.moduleDegree_mem_moduleSupport (μ := termModuleOrder T m) hv
  have hc_mem : p.2.1.mapDomain Subtype.val + p.1.mapDomain Subtype.val ∈ f.support := by
    rw [mem_support_iff, coeff_termModuleToPoly_add]
    exact MonomialOrder.mem_moduleSupport_iff.1 hp_mem
  apply m.toSyn.injective
  refine le_antisymm (m.le_degree hc_mem) ?_
  have hd_mem := m.degree_mem_support hf
  have hdz : zPart Z (m.degree f) ∈ termOrderIdeal T :=
    (forall_not_le_iff_zPart_mem T (m.degree f)).1
      ((mem_range_termModuleToPoly_iff T K).1 ⟨v, rfl⟩ (m.degree f) hd_mem)
  let q : (ComplVars Z →₀ ℕ) × termOrderIdeal T :=
    (yPart Z (m.degree f), ⟨zPart Z (m.degree f), hdz⟩)
  have hq_mem : q ∈ MonomialOrder.moduleSupport v := by
    rw [MonomialOrder.mem_moduleSupport_iff, MonomialOrder.moduleCoeff_def]
    have hcoeff := coeff_termModuleToPoly_add T K v q.2 q.1
    change f.coeff ((zPart Z (m.degree f)).mapDomain Subtype.val +
      (yPart Z (m.degree f)).mapDomain Subtype.val) = (v q.2).coeff q.1 at hcoeff
    rw [zPart_add_yPart] at hcoeff
    rw [← hcoeff]
    exact mem_support_iff.1 hd_mem
  have hle := MonomialOrder.le_apply_moduleDegree (μ := termModuleOrder T m) hv hq_mem
  change m.toSyn ((zPart Z (m.degree f)).mapDomain Subtype.val +
    (yPart Z (m.degree f)).mapDomain Subtype.val) ≤
    m.toSyn (p.2.1.mapDomain Subtype.val + p.1.mapDomain Subtype.val) at hle
  rwa [zPart_add_yPart] at hle

end TermModuleMonomialOrder

/-! ### 4. $T$-Separating Module Gröbner Bases and Module Re-Embeddings -/

section Proposition7_4

attribute [local instance] complVarsAlgebra

/-- Normal remainder of `p` modulo a polynomial set `F` over a field `K` with respect to `m`,
chosen to equal `p` on the nose whenever no monomial in `p.support` is divisible by the `m`-degree
of a nonzero element of `F`. -/
noncomputable def termNormalRemainder {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (F : Set (MvPolynomial σ K)) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  @ite _ (∀ c ∈ p.support, ∀ f ∈ F, f ≠ 0 → ¬ m.degree f ≤ c) (Classical.propDecidable _) p
    (Classical.choose (m.exists_isRemainder (B := F)
      (fun _ _ h0 ↦ m.isUnit_leadingCoeff.2 h0) p))

/-- `termNormalRemainder m F p` is always a valid `m.IsRemainder` of `p` modulo `F`. -/
theorem isRemainder_termNormalRemainder {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (F : Set (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    m.IsRemainder p F (termNormalRemainder m F p) := by
  classical
  rw [termNormalRemainder]
  split_ifs with hp
  · rw [m.isRemainder_iff]
    exact ⟨⟨0, by simp, fun _ ↦ by simp⟩, hp⟩
  · exact Classical.choose_spec
      (m.exists_isRemainder (B := F) (fun _ _ h0 ↦ m.isUnit_leadingCoeff.2 h0) p)

/-- If no monomial in `p.support` is divisible by the leading monomial of a nonzero element of `F`,
then `termNormalRemainder m F p = p`. -/
theorem termNormalRemainder_eq_self_of_forall_not_le {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ K)) {p : MvPolynomial σ K}
    (hp : ∀ c ∈ p.support, ∀ f ∈ F, f ≠ 0 → ¬ m.degree f ≤ c) :
    termNormalRemainder m F p = p := by
  rw [termNormalRemainder]
  split_ifs
  rfl

/-- When `m.degree '' F = T` and `0 ∉ F`, every polynomial already in
`LinearMap.range (termModuleToPoly T K)` is fixed by `termNormalRemainder m F`. -/
theorem termNormalRemainder_of_mem_range {σ K : Type*} [Field K]
    {T : Finset (σ →₀ ℕ)} (m : MonomialOrder σ) {F : Set (MvPolynomial σ K)}
    (hFdeg : m.degree '' F = (T : Set (σ →₀ ℕ))) {r : MvPolynomial σ K}
    (hr : r ∈ LinearMap.range (termModuleToPoly T K)) :
    termNormalRemainder m F r = r := by
  refine termNormalRemainder_eq_self_of_forall_not_le m F fun c hc f hf _ ↦ ?_
  have ht : m.degree f ∈ T := Finset.mem_coe.1 (hFdeg ▸ ⟨f, hf, rfl⟩)
  exact (mem_range_termModuleToPoly_iff T K).1 hr c hc (m.degree f) ht

/-- When `m.degree '' F = T` and every element of `F` is nonzero, `termNormalRemainder m F p` lies
in `LinearMap.range (termModuleToPoly T K)`. -/
theorem termNormalRemainder_mem_range_termModuleToPoly {σ K : Type*} [Field K]
    {T : Finset (σ →₀ ℕ)} (m : MonomialOrder σ) {F : Set (MvPolynomial σ K)}
    (hF0 : ∀ f ∈ F, f ≠ 0) (hFdeg : m.degree '' F = (T : Set (σ →₀ ℕ)))
    (p : MvPolynomial σ K) :
    termNormalRemainder m F p ∈ LinearMap.range (termModuleToPoly T K) := by
  rw [mem_range_termModuleToPoly_iff]
  intro c hc t ht
  obtain ⟨f, hf, rfl⟩ := hFdeg.symm ▸ (Finset.mem_coe.2 ht : t ∈ (T : Set (σ →₀ ℕ)))
  exact (m.isRemainder_iff.1 (isRemainder_termNormalRemainder m F p)).2 c hc f hf (hF0 f hf)

/-- For every `p`, `p - termNormalRemainder m F p` belongs to `Ideal.span F`. -/
theorem sub_termNormalRemainder_mem_span {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    p - termNormalRemainder m F p ∈ Ideal.span F := by
  obtain ⟨⟨cF, hp_eq, _⟩, _⟩ := m.isRemainder_iff.1 (isRemainder_termNormalRemainder m F p)
  rw [show p - termNormalRemainder m F p = Finsupp.linearCombination _ Subtype.val cF by
    linear_combination hp_eq]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span b.2)

/-- When `F` is a Gröbner basis of `Ideal.span F`, `termNormalRemainder m F p` coincides with the
canonical normal form `hF.normalForm`. -/
theorem termNormalRemainder_eq_normalForm {σ K : Type*} [Field K]
    {m : MonomialOrder σ} {F : Set (MvPolynomial σ K)}
    (hF : m.IsGroebnerBasis F (Ideal.span F)) (p : MvPolynomial σ K) :
    termNormalRemainder m F p =
      hF.normalForm (fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg) p :=
  (hF.isRemainder_iff_eq_normalForm (fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg)).1
    (isRemainder_termNormalRemainder m F p)

/-- Let `G` be the reduced `m`-Gröbner basis of `I` containing the $T$-separating part
`F := {g ∈ G | m.degree g ∈ T}` with `(T : Set (σ →₀ ℕ)) ⊆ m.degree '' G`. Then the preimage in
`TermRestrictedModule T K` of `{termNormalRemainder m F (x^u g) | u ∈ 𝕋(Z), g ∈ G \ F}` is a
`MonomialOrder.IsModuleGroebnerBasis` of the submodule corresponding to `I ∩ M` with respect to
`termModuleOrder T m`. -/
theorem isModuleGroebnerBasis_termRestricted {σ K : Type*} [Field K]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} (hG : m.IsReducedGroebnerBasis G I)
    (hTsub : (T : Set (σ →₀ ℕ)) ⊆ m.degree '' G) :
    let F := {g ∈ G | m.degree g ∈ T}
    MonomialOrder.IsModuleGroebnerBasis (termModuleOrder T m)
      {v : TermRestrictedModule T K | ∃ u : termSupportVars T →₀ ℕ, ∃ g ∈ G \ F,
        termModuleToPoly T K v =
          termNormalRemainder m F (monomial (u.mapDomain Subtype.val) 1 * g)}
      (Submodule.comap (termModuleToPoly T K)
        (I.restrictScalars (MvPolynomial (ComplVars (termSupportVars T)) K))) := by
  classical
  let Z := termSupportVars T
  let F := {g ∈ G | m.degree g ∈ T}
  have hF0 : ∀ f ∈ F, f ≠ 0 := fun f hf ↦ hG.ne_zero f hf.1
  have hFdeg : m.degree '' F = (T : Set (σ →₀ ℕ)) := by
    ext t
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact hf.2
    · obtain ⟨g, hgG, rfl⟩ := hTsub ht
      exact ⟨g, ⟨hgG, ht⟩, rfl⟩
  have hFsubI : Ideal.span F ≤ I :=
    Ideal.span_le.2 fun f hf ↦ hG.isGroebnerBasis.subset hf.1
  rw [MonomialOrder.isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd
    (fun v _ hv ↦ isUnit_iff_ne_zero.2 (MonomialOrder.moduleLeadingCoeff_ne_zero_iff.2 hv))]
  refine ⟨?_, fun w hw hw0 ↦ ?_⟩
  · rintro v ⟨u, g, ⟨hgG, _⟩, hv⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, hv]
    have hqI : monomial (u.mapDomain Subtype.val) 1 * g ∈ I :=
      I.mul_mem_left _ (hG.isGroebnerBasis.subset hgG)
    have hdiff : monomial (u.mapDomain Subtype.val) 1 * g -
        termNormalRemainder m F (monomial (u.mapDomain Subtype.val) 1 * g) ∈ I :=
      hFsubI (sub_termNormalRemainder_mem_span m F _)
    have hres := I.sub_mem hqI hdiff
    rwa [sub_sub_cancel] at hres
  · let f := termModuleToPoly T K w
    have hf0 : f ≠ 0 := fun h0 ↦ hw0 (termModuleToPoly_injective T K (h0.trans (map_zero _).symm))
    obtain ⟨g, hgG, hg0, hgf⟩ := hG.isGroebnerBasis.exists_degree_le_degree hw hf0
    have hgNotF : g ∉ F := by
      intro hgF
      exact (mem_range_termModuleToPoly_iff T K).1 ⟨w, rfl⟩ (m.degree f)
        (m.degree_mem_support hf0) (m.degree g) hgF.2 hgf
    let pw := MonomialOrder.moduleDegree (termModuleOrder T m) hw0
    have hpw_eq : pw.2.1.mapDomain Subtype.val + pw.1.mapDomain Subtype.val = m.degree f :=
      moduleDegree_termModuleOrder_eq_degree T m hw0
    let ug : Z →₀ ℕ := zPart Z (m.degree g)
    let cYg : ComplVars Z →₀ ℕ := yPart Z (m.degree g)
    have hg_split : ug.mapDomain Subtype.val + cYg.mapDomain Subtype.val = m.degree g :=
      zPart_add_yPart Z (m.degree g)
    have hug_le : ug ≤ pw.2.1 := by
      intro z
      have hle := hgf z.1
      have hnot : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
        rintro ⟨y, hy⟩
        exact y.2 (hy ▸ z.2)
      rw [← hg_split, ← hpw_eq] at hle
      change (ug.mapDomain Subtype.val + cYg.mapDomain Subtype.val) z.1 ≤
        ((pw.2.1 : Z →₀ ℕ).mapDomain Subtype.val + pw.1.mapDomain Subtype.val) z.1 at hle
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_of_notMem_range _ z.1 hnot,
        Finsupp.mapDomain_of_notMem_range _ z.1 hnot, add_zero, add_zero,
        Finsupp.mapDomain_apply' Set.univ ug (Set.subset_univ _) Subtype.val_injective.injOn
          (Set.mem_univ z),
        Finsupp.mapDomain_apply' Set.univ (pw.2.1 : Z →₀ ℕ) (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ z)] at hle
      exact hle
    have hcYg_le : cYg ≤ pw.1 := by
      intro y
      have hle := hgf y.1
      have hnot : y.1 ∉ Set.range (Subtype.val : Z → σ) := by
        rintro ⟨z, hz⟩
        exact y.2 (hz ▸ z.2)
      rw [← hg_split, ← hpw_eq] at hle
      change (ug.mapDomain Subtype.val + cYg.mapDomain Subtype.val) y.1 ≤
        ((pw.2.1 : Z →₀ ℕ).mapDomain Subtype.val + pw.1.mapDomain Subtype.val) y.1 at hle
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_of_notMem_range _ y.1 hnot,
        Finsupp.mapDomain_of_notMem_range _ y.1 hnot, zero_add, zero_add,
        Finsupp.mapDomain_apply' Set.univ cYg (Set.subset_univ _) Subtype.val_injective.injOn
          (Set.mem_univ y),
        Finsupp.mapDomain_apply' Set.univ (pw.1 : ComplVars Z →₀ ℕ) (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ y)] at hle
      exact hle
    let δ : Z →₀ ℕ := pw.2.1 - ug
    have hδ_add : δ + ug = pw.2.1 := tsub_add_cancel_of_le hug_le
    let q := monomial (δ.mapDomain Subtype.val) 1 * g
    have hq0 : q ≠ 0 := mul_ne_zero (mt monomial_eq_zero.1 one_ne_zero) hg0
    have hq_deg : m.degree q = pw.2.1.mapDomain Subtype.val + cYg.mapDomain Subtype.val := by
      rw [m.degree_mul (mt monomial_eq_zero.1 one_ne_zero) hg0, m.degree_monomial,
        ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero, ← hg_split, ← add_assoc,
        ← Finsupp.mapDomain_add, hδ_add]
    let r := termNormalRemainder m F q
    obtain ⟨v, hv⟩ := termNormalRemainder_mem_range_termModuleToPoly m hF0 hFdeg q
    have hq_not_dvd : ∀ b : F, ¬ m.degree b.1 ≤ m.degree q := by
      intro b hle
      have hmemT : m.degree b.1 ∈ T := b.2.2
      have hz_eq : zPart Z (m.degree q) = pw.2.1 :=
        (eq_of_mapDomain_add_eq Z ((zPart_add_yPart Z (m.degree q)).trans hq_deg)).1
      exact pw.2.2 (m.degree b.1) hmemT (hz_eq ▸ (term_le_iff_le_zPart hmemT (m.degree q)).1 hle)
    obtain ⟨⟨cF, hq_eq, hdeg_bound⟩, _⟩ :=
      m.isRemainder_iff.1 (isRemainder_termNormalRemainder m F q)
    have hlin_le : m.toSyn (m.degree (Finsupp.linearCombination _ Subtype.val cF)) ≤
        m.toSyn (m.degree q) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine m.degree_sum_le.trans (Finset.sup_le fun b hb ↦ ?_)
      have hb0 : b.1 ≠ 0 := hF0 b.1 b.2
      have hcb0 : cF b ≠ 0 := Finsupp.mem_support_iff.1 hb
      have hbd := (m.toWithBotSyn_withBotDegree_add_le_iff hb0 hcb0 hq0).1 (hdeg_bound b)
      rw [smul_eq_mul]
      exact m.toSyn_degree_mul_le.trans ((add_comm _ _).trans_le hbd)
    have hr_coeff : r.coeff (m.degree q) = q.coeff (m.degree q) := by
      have hlin_c : (Finsupp.linearCombination _ Subtype.val cF).coeff (m.degree q) = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hb0 : b.1 ≠ 0 := hF0 b.1 b.2
        have hcb0 : cF b ≠ 0 := Finsupp.mem_support_iff.1 hb
        have hbd := (m.toWithBotSyn_withBotDegree_add_le_iff hb0 hcb0 hq0).1 (hdeg_bound b)
        have hlt : m.toSyn (m.degree (cF b * b.1)) < m.toSyn (m.degree q) := by
          refine lt_of_le_of_ne (m.toSyn_degree_mul_le.trans ((add_comm _ _).trans_le hbd)) ?_
          intro heq
          have hle_deg : m.degree b.1 ≤ m.degree q := by
            rw [← m.toSyn.injective heq, m.degree_mul hcb0 hb0]
            exact le_add_left le_rfl
          exact hq_not_dvd b hle_deg
        rw [smul_eq_mul]
        exact m.coeff_eq_zero_of_lt hlt
      have hq_c := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (m.degree q)) hq_eq
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hlin_c, zero_add] at hq_c
      exact hq_c.symm
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hr_coeff
      exact m.coeff_degree_ne_zero_iff.2 hq0 hr_coeff.symm
    have hr_deg : m.degree r = m.degree q := by
      have hr_sub : r = q - Finsupp.linearCombination _ Subtype.val cF := by
        rw [hq_eq, add_sub_cancel_left]
      apply m.toSyn.injective
      refine le_antisymm ?_ (m.le_degree (mem_support_iff.2 (by
        rw [hr_coeff]
        exact m.coeff_degree_ne_zero_iff.2 hq0)))
      rw [hr_sub]
      exact m.degree_sub_le.trans (max_le le_rfl hlin_le)
    have hv0 : v ≠ 0 := fun h0 ↦ hr0 (hv.symm.trans (by rw [h0, map_zero]))
    have hsplit_v := (moduleDegree_termModuleOrder_eq_degree T m hv0).trans
      ((congrArg m.degree hv).trans (hr_deg.trans hq_deg))
    have hpair := eq_of_mapDomain_add_eq Z hsplit_v
    exact ⟨v, ⟨δ, g, ⟨hgG, hgNotF⟩, hv⟩, hv0, Subtype.ext hpair.1, hpair.2 ▸ hcYg_le⟩

/-- The $T$-separating module re-embedding isomorphism of $K[Y]$-modules
$$\Phi_T : P / I \xrightarrow{\;\cong\;} M / (I \cap M)$$
induced by normal remainder modulo `F = {g ∈ G | m.degree g ∈ T}`. -/
noncomputable def termSeparatingModuleReembedding {σ K : Type*} [Field K]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} (hG : m.IsReducedGroebnerBasis G I)
    (hTsub : (T : Set (σ →₀ ℕ)) ⊆ m.degree '' G) :
    (MvPolynomial σ K ⧸ I) ≃ₗ[MvPolynomial (ComplVars (termSupportVars T)) K]
      (TermRestrictedModule T K ⧸
        Submodule.comap (termModuleToPoly T K)
          (I.restrictScalars (MvPolynomial (ComplVars (termSupportVars T)) K))) := by
  let Z := termSupportVars T
  let F := {g ∈ G | m.degree g ∈ T}
  have hF0 : ∀ f ∈ F, f ≠ 0 := fun f hf ↦ hG.ne_zero f hf.1
  have hFdeg : m.degree '' F = (T : Set (σ →₀ ℕ)) := by
    ext t
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact hf.2
    · obtain ⟨g, hgG, rfl⟩ := hTsub ht
      exact ⟨g, ⟨hgG, ht⟩, rfl⟩
  have hFsubI : Ideal.span F ≤ I :=
    Ideal.span_le.2 fun f hf ↦ hG.isGroebnerBasis.subset hf.1
  let IY := I.restrictScalars (MvPolynomial (ComplVars Z) K)
  let J := Submodule.comap (termModuleToPoly T K) IY
  let ψ : (TermRestrictedModule T K ⧸ J) →ₗ[MvPolynomial (ComplVars Z) K]
      (MvPolynomial σ K ⧸ IY) :=
    Submodule.mapQ J IY (termModuleToPoly T K) le_rfl
  refine (LinearEquiv.ofBijective ψ ⟨?_, ?_⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro y hy
    refine Submodule.Quotient.induction_on J y (fun v hv ↦ ?_) hy
    simp only [ψ, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hv ⊢
    exact hv
  · intro x
    refine Submodule.Quotient.induction_on IY x fun p ↦ ?_
    obtain ⟨v, hv⟩ := termNormalRemainder_mem_range_termModuleToPoly m hF0 hFdeg p
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    simp only [ψ, Submodule.mapQ_apply]
    rw [Submodule.Quotient.eq]
    change termModuleToPoly T K v - p ∈ I
    rw [hv]
    simpa using I.neg_mem (hFsubI (sub_termNormalRemainder_mem_span m F p))

/-- Inverse of `termSeparatingModuleReembedding` on a module quotient class `[v]`. -/
@[simp]
theorem termSeparatingModuleReembedding_symm_mk {σ K : Type*} [Field K]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} (hG : m.IsReducedGroebnerBasis G I)
    (hTsub : (T : Set (σ →₀ ℕ)) ⊆ m.degree '' G) (v : TermRestrictedModule T K) :
    (termSeparatingModuleReembedding hG hTsub).symm (Submodule.Quotient.mk v) =
      Ideal.Quotient.mk I (termModuleToPoly T K v) :=
  rfl

/-- Evaluation of `termSeparatingModuleReembedding` on `[p]` via `termNormalRemainder`. -/
theorem termSeparatingModuleReembedding_mk_of_termNormalRemainder {σ K : Type*} [Field K]
    {T : Finset (σ →₀ ℕ)} {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} (hG : m.IsReducedGroebnerBasis G I)
    (hTsub : (T : Set (σ →₀ ℕ)) ⊆ m.degree '' G)
    {p : MvPolynomial σ K} {v : TermRestrictedModule T K}
    (hv : termModuleToPoly T K v = termNormalRemainder m {g ∈ G | m.degree g ∈ T} p) :
    termSeparatingModuleReembedding hG hTsub (Ideal.Quotient.mk I p) =
      Submodule.Quotient.mk v := by
  apply (termSeparatingModuleReembedding hG hTsub).symm.injective
  rw [LinearEquiv.symm_apply_apply, termSeparatingModuleReembedding_symm_mk, Ideal.Quotient.eq, hv]
  have hFsubI : Ideal.span {g ∈ G | m.degree g ∈ T} ≤ I :=
    Ideal.span_le.2 fun f hf ↦ hG.isGroebnerBasis.subset hf.1
  exact hFsubI (sub_termNormalRemainder_mem_span m _ p)

end Proposition7_4

/-! ### 5. Concrete $T$-Restricted Gröbner Fan in $\mathbb{Q}[x, y]$ for $T = \{x^3\}$ -/

section Example7_5

attribute [local instance] complVarsAlgebra

/-- The singleton term set $T = \{x^3\}$ in $P = \mathbb{Q}[x, y]$. -/
noncomputable def easyT : Finset ((Fin 2) →₀ ℕ) := {Finsupp.single 0 3}

/-- First Gröbner basis generator $g_1 = x^3 - x \in \mathbb{Q}[x, y]$. -/
noncomputable def easyG₁ : MvPolynomial (Fin 2) ℚ := X 0 ^ 3 - X 0

/-- Second Gröbner basis generator $g_2 = xy \in \mathbb{Q}[x, y]$. -/
noncomputable def easyG₂ : MvPolynomial (Fin 2) ℚ := X 0 * X 1

/-- The reduced Gröbner basis $G = \{x^3 - x, xy\}$ in $\mathbb{Q}[x, y]$. -/
noncomputable def easyG : Set (MvPolynomial (Fin 2) ℚ) := {easyG₁, easyG₂}

/-- The ideal $I = \langle x^3 - x, xy \rangle \subseteq \mathbb{Q}[x, y]$. -/
noncomputable def easyI : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span easyG

/-- For `easyT = {x^3}`, $Z = \mathrm{Supp}(T) = \{x\}$ (`{0}`). -/
@[simp]
theorem termSupportVars_easyT : termSupportVars easyT = {0} := by
  ext i
  fin_cases i <;> simp [mem_termSupportVars_iff, easyT]

/-- For `easyT = {x^3}`, $\mathcal{O}_T = \{1, x, x^2\}$ consists of powers of $x$ with exponent
`< 3`. -/
theorem mem_termOrderIdeal_easyT_iff (u : termSupportVars easyT →₀ ℕ) :
    u ∈ termOrderIdeal easyT ↔ u ⟨0, by simp⟩ < 3 := by
  let z₀ : termSupportVars easyT := ⟨0, by simp⟩
  have h0 : z₀.1 = 0 := rfl
  constructor
  · intro hu
    have hnot := hu (Finsupp.single 0 3) (Finset.mem_singleton_self _)
    rw [Finsupp.single_le_iff, not_le, ← h0,
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Subtype.val_injective.injOn
        (Set.mem_univ z₀)] at hnot
    exact hnot
  · intro hlt t ht
    rw [Finset.mem_singleton.1 ht, Finsupp.single_le_iff, not_le, ← h0,
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) Subtype.val_injective.injOn
        (Set.mem_univ z₀)]
    exact hlt

/-- Leading monomial and monicity of `easyG₁ = x^3 - x` for any monomial order `m`. -/
theorem degree_easyG₁ (m : MonomialOrder (Fin 2)) :
    m.degree easyG₁ = Finsupp.single 0 3 ∧ m.Monic easyG₁ := by
  have h1 : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 3 = monomial (Finsupp.single 0 3) 1 := by
    rw [X_pow_eq_monomial]
  have h0 : (X 0 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 3 := by
    intro h
    have := congrArg (fun d : (Fin 2) →₀ ℕ ↦ d 0) h
    simp at this
  have hlt : Finsupp.single (0 : Fin 2) 1 ≺[m] Finsupp.single 0 3 :=
    lt_of_le_of_ne (m.toSyn_monotone (Finsupp.single_mono (by decide)))
      (m.toSyn.injective.ne hne01)
  have hcoeff3 : easyG₁.coeff (Finsupp.single 0 3) = 1 := by
    rw [easyG₁, coeff_sub, h1, h0, coeff_monomial, coeff_monomial,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h,
      ite_eq_right_iff.2 fun h ↦ absurd h hne01, sub_zero]
  have hdeg : m.degree easyG₁ = Finsupp.single 0 3 := by
    apply m.toSyn.injective
    refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree (mem_support_iff.2 (by
      rw [hcoeff3]
      exact one_ne_zero)))
    rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc₁ | hc₂
    · rw [h1] at hc₁
      rw [Finset.mem_singleton.1 (support_monomial_subset hc₁)]
    · rw [h0] at hc₂
      rw [Finset.mem_singleton.1 (support_monomial_subset hc₂)]
      exact hlt.le
  refine ⟨hdeg, ?_⟩
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff3]

/-- Leading monomial and monicity of `easyG₂ = xy` for any monomial order `m`. -/
theorem degree_easyG₂ (m : MonomialOrder (Fin 2)) :
    m.degree easyG₂ = Finsupp.single 0 1 + Finsupp.single 1 1 ∧ m.Monic easyG₂ := by
  have heq : easyG₂ = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℚ) := by
    rw [easyG₂, X, X, monomial_mul_monomial, mul_one]
  refine ⟨?_, ?_⟩
  · rw [heq, m.degree_monomial, ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero]
  · rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, heq, m.degree_monomial,
      ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero, coeff_monomial,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h]

/-- For every monomial order `m`, `easyG = {x^3 - x, xy}` is the reduced `m`-Gröbner basis of
`easyI`, and hence belongs to `termRestrictedGroebnerFan easyT easyI`. -/
theorem isReducedGroebnerBasis_easyG.{w} (m : MonomialOrder.{0, w} (Fin 2)) :
    m.IsReducedGroebnerBasis easyG easyI ∧
      MarkedReducedGB m easyI ∈ termRestrictedGroebnerFan.{0, 0, w} easyT easyI := by
  obtain ⟨hd₁, hm₁⟩ := degree_easyG₁ m
  obtain ⟨hd₂, hm₂⟩ := degree_easyG₂ m
  have hlcm : (Finsupp.single (0 : Fin 2) 3) ⊔ (Finsupp.single 0 1 + Finsupp.single 1 1) =
      Finsupp.single 0 3 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hs₁ : (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1) - Finsupp.single 0 3 =
      Finsupp.single 1 1 := add_tsub_cancel_left _ _
  have hs₂ : (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1) -
      (Finsupp.single 0 1 + Finsupp.single 1 1) = Finsupp.single 0 2 := by
    ext i
    fin_cases i <;> simp
  have hx : monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) = X 1 := rfl
  have hx2 : monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ) = X 0 ^ 2 := by
    rw [X_pow_eq_monomial]
  have hsp12 : m.sPolynomial easyG₁ easyG₂ = (-1 : MvPolynomial (Fin 2) ℚ) • easyG₂ := by
    rw [m.sPolynomial_def, hm₁.leadingCoeff_eq_one, hm₂.leadingCoeff_eq_one, hd₁, hd₂,
      hlcm, hs₁, hs₂]
    change monomial (Finsupp.single 1 1) 1 * (X 0 ^ 3 - X 0) -
      monomial (Finsupp.single 0 2) 1 * (X 0 * X 1) = (-1) • (X 0 * X 1)
    rw [hx, hx2, smul_eq_mul]
    ring
  have hsp21 : m.sPolynomial easyG₂ easyG₁ = (1 : MvPolynomial (Fin 2) ℚ) • easyG₂ := by
    rw [m.sPolynomial_def, hm₁.leadingCoeff_eq_one, hm₂.leadingCoeff_eq_one, hd₁, hd₂,
      sup_comm, hlcm, hs₁, hs₂]
    change monomial (Finsupp.single 0 2) 1 * (X 0 * X 1) -
      monomial (Finsupp.single 1 1) 1 * (X 0 ^ 3 - X 0) = (1) • (X 0 * X 1)
    rw [hx, hx2, smul_eq_mul]
    ring
  have hgb : m.IsGroebnerBasis easyG easyI := by
    refine m.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
      (fun g _ hg ↦ m.isUnit_leadingCoeff.2 hg) fun g₁ hg₁ g₂ hg₂ ↦ ?_
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · rw [m.sPolynomial_self]
      exact m.isRemainder_zero_left_iff.2 rfl
    · rw [hsp12, m.isRemainder_iff]
      refine ⟨⟨Finsupp.single ⟨easyG₂, Or.inr rfl⟩ (-1), by simp, fun b ↦ ?_⟩, by simp⟩
      rw [Finsupp.single_apply]
      split_ifs with hb
      · subst hb
        simp
      · simp
    · rw [hsp21, m.isRemainder_iff]
      refine ⟨⟨Finsupp.single ⟨easyG₂, Or.inr rfl⟩ 1, by simp, fun b ↦ ?_⟩, by simp⟩
      rw [Finsupp.single_apply]
      split_ifs with hb
      · subst hb
        simp
      · simp
    · rw [m.sPolynomial_self]
      exact m.isRemainder_zero_left_iff.2 rfl
  have hred : m.IsReducedGroebnerBasis easyG easyI := by
    refine ⟨hgb, ?_, ?_, ?_⟩
    · rintro g (rfl | rfl)
      · exact hm₁.ne_zero
      · exact hm₂.ne_zero
    · rintro g (rfl | rfl)
      · exact hm₁
      · exact hm₂
    · rintro g (rfl | rfl) c hc q (rfl | rfl) hne hle
      · exact absurd rfl hne
      · rw [hd₂] at hle
        have h1 : 1 ≤ c 1 := (hle 1).trans' (by simp)
        rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc₁ | hc₂
        · have hc₁' : c ∈ (monomial (Finsupp.single (0 : Fin 2) 3) (1 : ℚ)).support := by
            simpa [X_pow_eq_monomial] using hc₁
          simp [Finset.mem_singleton.1 (support_monomial_subset hc₁')] at h1
        · have hc₂' : c ∈ (monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ)).support := hc₂
          simp [Finset.mem_singleton.1 (support_monomial_subset hc₂')] at h1
      · rw [hd₁] at hle
        have h3 : 3 ≤ c 0 := (hle 0).trans' (by simp)
        have hc' : c ∈ (monomial (Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single 1 1) (1 : ℚ)).support := by
          have : easyG₂ = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) 1 := by
            rw [easyG₂, X, X, monomial_mul_monomial, mul_one]
          rwa [← this]
        simp [Finset.mem_singleton.1 (support_monomial_subset hc')] at h3
      · exact absurd rfl hne
  refine ⟨hred, ?_, m, rfl, ?_⟩
  · intro t ht
    rw [easyT, Finset.mem_singleton] at ht
    subst ht
    exact Finsupp.single_ne_zero.2 (by decide)
  · simp only [easyT, Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_image]
    exact ⟨(Finsupp.single 0 3, easyG₁),
      ⟨easyG, hred, easyG₁, Or.inl rfl, hd₁.symm ▸ rfl⟩, rfl⟩

/-- First $\mathbb{Q}[y]$-module generator in `TermRestrictedModule easyT ℚ`, mapping to
`easyG₂ = xy`. -/
noncomputable def easyV₁ : TermRestrictedModule easyT ℚ :=
  MonomialOrder.moduleMonomial
    (Finsupp.single (⟨1, by simp⟩ : ComplVars (termSupportVars easyT)) 1,
      ⟨Finsupp.single ⟨0, by simp⟩ 1, (mem_termOrderIdeal_easyT_iff _).2 (by simp)⟩)
    (1 : ℚ)

/-- Second $\mathbb{Q}[y]$-module generator in `TermRestrictedModule easyT ℚ`, mapping to
`X 0 * easyG₂ = x^2 y`. -/
noncomputable def easyV₂ : TermRestrictedModule easyT ℚ :=
  MonomialOrder.moduleMonomial
    (Finsupp.single (⟨1, by simp⟩ : ComplVars (termSupportVars easyT)) 1,
      ⟨Finsupp.single ⟨0, by simp⟩ 2, (mem_termOrderIdeal_easyT_iff _).2 (by simp)⟩)
    (1 : ℚ)

/-- Under `termModuleToPoly easyT ℚ`, `easyV₁` maps to `easyG₂ = xy`. -/
@[simp]
theorem termModuleToPoly_easyV₁ : termModuleToPoly easyT ℚ easyV₁ = easyG₂ := by
  rw [easyV₁, MonomialOrder.moduleMonomial_def, termModuleToPoly_single, elimRename_monomial,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, monomial_mul_monomial, one_mul]
  rw [easyG₂, X, X, monomial_mul_monomial, mul_one]

/-- Under `termModuleToPoly easyT ℚ`, `easyV₂` maps to `X 0 * easyG₂ = x^2 y`. -/
@[simp]
theorem termModuleToPoly_easyV₂ : termModuleToPoly easyT ℚ easyV₂ = X 0 * easyG₂ := by
  rw [easyV₂, MonomialOrder.moduleMonomial_def, termModuleToPoly_single, elimRename_monomial,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, monomial_mul_monomial, one_mul, easyG₂,
    X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
  refine congrArg (fun d ↦ monomial d (1 : ℚ)) ?_
  ext i
  fin_cases i <;> simp

/-- For `easyT = {x^3}` and `easyI = ⟨x^3 - x, xy⟩`, the preimage of `easyI` in
`TermRestrictedModule easyT ℚ` is spanned over $\mathbb{Q}[y]$ by `{easyV₁, easyV₂}`. -/
theorem comap_easyI_eq_span :
    Submodule.comap (termModuleToPoly easyT ℚ)
        (easyI.restrictScalars (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ)) =
      Submodule.span (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ)
        {easyV₁, easyV₂} := by
  have hz₀_mem : (0 : Fin 2) ∈ termSupportVars easyT := by simp
  have hy₀_mem : (1 : Fin 2) ∉ termSupportVars easyT := by simp
  let z₀ : termSupportVars easyT := ⟨0, hz₀_mem⟩
  let y₀ : ComplVars (termSupportVars easyT) := ⟨1, hy₀_mem⟩
  have hred := (isReducedGroebnerBasis_easyG MonomialOrder.lex).1
  have hu₁ : Finsupp.single z₀ 1 ∈ termOrderIdeal easyT :=
    (mem_termOrderIdeal_easyT_iff _).2 (by simp [z₀])
  have hu₂ : Finsupp.single z₀ 2 ∈ termOrderIdeal easyT :=
    (mem_termOrderIdeal_easyT_iff _).2 (by simp [z₀])
  let p₀ : (ComplVars (termSupportVars easyT) →₀ ℕ) × termOrderIdeal easyT :=
    (Finsupp.single y₀ 1, ⟨Finsupp.single z₀ 1, hu₁⟩)
  let p₁ : (ComplVars (termSupportVars easyT) →₀ ℕ) × termOrderIdeal easyT :=
    (Finsupp.single y₀ 1, ⟨Finsupp.single z₀ 2, hu₂⟩)
  let M_sub := Submodule.comap (termModuleToPoly easyT ℚ)
    (easyI.restrictScalars (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ))
  have hv₁_mem : easyV₁ ∈ M_sub := by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, termModuleToPoly_easyV₁]
    exact Ideal.subset_span (Or.inr rfl)
  have hv₂_mem : easyV₂ ∈ M_sub := by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, termModuleToPoly_easyV₂]
    exact easyI.mul_mem_left _ (Ideal.subset_span (Or.inr rfl))
  have hmgb : MonomialOrder.IsModuleGroebnerBasis (termModuleOrder easyT MonomialOrder.lex)
      {easyV₁, easyV₂} M_sub := by
    rw [MonomialOrder.isModuleGroebnerBasis_iff_forall_exists_moduleDegree_dvd
      (fun v _ hv ↦ isUnit_iff_ne_zero.2 (MonomialOrder.moduleLeadingCoeff_ne_zero_iff.2 hv))]
    refine ⟨by rintro v (rfl | rfl) <;> assumption, fun w hw hw0 ↦ ?_⟩
    let f := termModuleToPoly easyT ℚ w
    have hf0 : f ≠ 0 :=
      fun h0 ↦ hw0 (termModuleToPoly_injective easyT ℚ (h0.trans (map_zero _).symm))
    obtain ⟨g, hgG, hg0, hgf⟩ := hred.isGroebnerBasis.exists_degree_le_degree hw hf0
    have hnot3 : ¬ Finsupp.single (0 : Fin 2) 3 ≤ MonomialOrder.lex.degree f :=
      (mem_range_termModuleToPoly_iff easyT ℚ).1 ⟨w, rfl⟩ _
        (MonomialOrder.lex.degree_mem_support hf0) (Finsupp.single 0 3)
        (Finset.mem_singleton_self _)
    have hd₂ : MonomialOrder.lex.degree easyG₂ ≤ MonomialOrder.lex.degree f := by
      rcases hgG with rfl | rfl
      · exfalso
        rw [(degree_easyG₁ MonomialOrder.lex).1] at hgf
        exact hnot3 hgf
      · exact hgf
    rw [(degree_easyG₂ MonomialOrder.lex).1] at hd₂
    let pw := MonomialOrder.moduleDegree (termModuleOrder easyT MonomialOrder.lex) hw0
    have hpw := moduleDegree_termModuleOrder_eq_degree easyT MonomialOrder.lex hw0
    have hdeg0_lt : (MonomialOrder.lex.degree f) 0 < 3 := by
      rwa [Finsupp.single_le_iff, not_le] at hnot3
    have hdeg0_ge : 1 ≤ (MonomialOrder.lex.degree f) 0 := (hd₂ 0).trans' (by simp)
    have hdeg1_ge : 1 ≤ (MonomialOrder.lex.degree f) 1 := (hd₂ 1).trans' (by simp)
    have hpw0 : pw.2.1 z₀ = (MonomialOrder.lex.degree f) 0 := by
      have h := congrArg (fun d : (Fin 2) →₀ ℕ ↦ d 0) hpw
      have hnot : (0 : Fin 2) ∉
          Set.range (Subtype.val : ComplVars (termSupportVars easyT) → Fin 2) := by
        rintro ⟨y, hy⟩
        exact y.2 (hy ▸ z₀.2)
      dsimp only [pw, f] at h ⊢
      have h0eq : (0 : Fin 2) = z₀.1 := rfl
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ (0 : Fin 2) hnot, add_zero,
        h0eq, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ z₀)] at h
      exact h
    have hpw1 : pw.1 y₀ = (MonomialOrder.lex.degree f) 1 := by
      have h := congrArg (fun d : (Fin 2) →₀ ℕ ↦ d 1) hpw
      have hnot : (1 : Fin 2) ∉ Set.range (Subtype.val : termSupportVars easyT → Fin 2) := by
        rintro ⟨z, hz⟩
        exact hy₀_mem (hz ▸ z.2)
      dsimp only [pw, f] at h ⊢
      have h1eq : (1 : Fin 2) = y₀.1 := rfl
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ (1 : Fin 2) hnot, zero_add,
        h1eq, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ y₀)] at h
      exact h
    have hy_le : Finsupp.single y₀ 1 ≤ pw.1 :=
      Finsupp.single_le_iff.2 (hpw1 ▸ hdeg1_ge)
    have hv₁0 : easyV₁ ≠ 0 :=
      mt (MonomialOrder.moduleMonomial_eq_zero_iff (p := p₀)).1 one_ne_zero
    have hv₂0 : easyV₂ ≠ 0 :=
      mt (MonomialOrder.moduleMonomial_eq_zero_iff (p := p₁)).1 one_ne_zero
    have hcases : pw.2.1 z₀ = 1 ∨ pw.2.1 z₀ = 2 := by omega
    rcases hcases with h1 | h2
    · have hpw_u : pw.2 = p₀.2 := by
        apply Subtype.ext
        ext z
        have hz : z = z₀ := Subtype.ext (Finset.mem_singleton.1 (termSupportVars_easyT ▸ z.2))
        subst hz
        simp [p₀, h1]
      exact ⟨easyV₁, Or.inl rfl, hv₁0,
        (MonomialOrder.moduleDegree_moduleMonomial (μ := termModuleOrder easyT MonomialOrder.lex)
          p₀ (one_ne_zero : (1 : ℚ) ≠ 0)).symm ▸ hpw_u.symm,
        (MonomialOrder.moduleDegree_moduleMonomial (μ := termModuleOrder easyT MonomialOrder.lex)
          p₀ (one_ne_zero : (1 : ℚ) ≠ 0)).symm ▸ hy_le⟩
    · have hpw_u : pw.2 = p₁.2 := by
        apply Subtype.ext
        ext z
        have hz : z = z₀ := Subtype.ext (Finset.mem_singleton.1 (termSupportVars_easyT ▸ z.2))
        subst hz
        simp [p₁, h2]
      exact ⟨easyV₂, Or.inr rfl, hv₂0,
        (MonomialOrder.moduleDegree_moduleMonomial (μ := termModuleOrder easyT MonomialOrder.lex)
          p₁ (one_ne_zero : (1 : ℚ) ≠ 0)).symm ▸ hpw_u.symm,
        (MonomialOrder.moduleDegree_moduleMonomial (μ := termModuleOrder easyT MonomialOrder.lex)
          p₁ (one_ne_zero : (1 : ℚ) ≠ 0)).symm ▸ hy_le⟩
  exact hmgb.submodule_eq_span (isModuleMonomialOrder_termModuleOrder easyT MonomialOrder.lex)

/-- For `easyT = {x^3}` and `easyI = ⟨x^3 - x, xy⟩`, $\{xy, x^2 y\}$ spans $I \cap M$ as a
$\mathbb{Q}[y]$-submodule of $M$. -/
theorem range_inter_easyI_eq_span :
    LinearMap.range (termModuleToPoly easyT ℚ) ⊓
        easyI.restrictScalars (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ) =
      Submodule.span (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ)
        {easyG₂, X 0 * easyG₂} := by
  calc LinearMap.range (termModuleToPoly easyT ℚ) ⊓ easyI.restrictScalars _
      = (Submodule.comap (termModuleToPoly easyT ℚ)
            (easyI.restrictScalars (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ))).map
          (termModuleToPoly easyT ℚ) := (Submodule.map_comap_eq _ _).symm
    _ = Submodule.span _ (termModuleToPoly easyT ℚ '' {easyV₁, easyV₂}) := by
        rw [comap_easyI_eq_span, Submodule.map_span]
    _ = Submodule.span _ {easyG₂, X 0 * easyG₂} := by
        rw [Set.image_pair, termModuleToPoly_easyV₁, termModuleToPoly_easyV₂]

/-- Example 7.5(c): the $T$-separating module re-embedding for `easyT = {x^3}` and
`easyI = ⟨x^3 - x, xy⟩`, giving the $\mathbb{Q}[y]$-linear isomorphism
$P / I \simeq_{\mathbb{Q}[y]} M / (\mathbb{Q}[y] \cdot v_1 + \mathbb{Q}[y] \cdot v_2)$
where `easyV₁`, `easyV₂` correspond to $xy$ and $x^2 y$. -/
noncomputable def example7_5_moduleReembedding :
    (MvPolynomial (Fin 2) ℚ ⧸ easyI) ≃ₗ[MvPolynomial (ComplVars (termSupportVars easyT)) ℚ]
      (TermRestrictedModule easyT ℚ ⧸
        Submodule.span (MvPolynomial (ComplVars (termSupportVars easyT)) ℚ)
          {easyV₁, easyV₂}) :=
  (termSeparatingModuleReembedding (isReducedGroebnerBasis_easyG MonomialOrder.lex).1
      (by
        simp only [easyT, Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_image]
        exact ⟨easyG₁, Or.inl rfl, (degree_easyG₁ MonomialOrder.lex).1⟩)).trans
    (Submodule.quotEquivOfEq _ _ comap_easyI_eq_span)

/-- Inverse of `example7_5_moduleReembedding` on a quotient class `[v]`. -/
@[simp]
theorem example7_5_moduleReembedding_symm_mk (v : TermRestrictedModule easyT ℚ) :
    example7_5_moduleReembedding.symm (Submodule.Quotient.mk v) =
      Ideal.Quotient.mk easyI (termModuleToPoly easyT ℚ v) :=
  rfl

end Example7_5

end Papers.arxiv_2110_05385
