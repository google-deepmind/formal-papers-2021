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

public import Papers.arxiv_2110_05385.ReEmbeddings
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# $Z$-Restricted Gröbner Fans

This module formalizes Section 5 (``, lines 1175–1462) of
Kreuzer, Long, and Robbiano, *Restricted Gröbner fans and re-embeddings of affine algebras*
(`arXiv:2110.05385v3`).

## Main declarations

- `markedBasis`, `groebnerFan`, `restrictedGroebnerFan`: the marked reduced $\sigma$-Gröbner
  basis, the Gröbner fan $\mathrm{GFan}(I)$, and the $Z$-restricted Gröbner fan
  $\mathrm{GFan}_Z(I)$ (Definition 5.1, ``).
- `mem_restrictedGroebnerFan_iff`: characterization of $\mathrm{GFan}_Z(I)$ via $Z$-separating
  term orderings for $I \subseteq \mathfrak{M}$.
- `gfanProj`: the $Z$-restricted GFan projection
  $\Gamma_Z : \mathrm{GFan}_Z(I) \to \mathrm{GFan}(I \cap \widehat{P})$ (Definition 5.3).
- `lemma5_4_eq_of_isReducedGroebnerBasis_eq_degree`, `lemma5_4_eq_of_image_degree_eq`,
  `eq_of_markedBasis_eq`: Lemma 5.4 (``), showing two reduced Gröbner bases of
  $I$ with matching leading terms are equal.
- `theorem5_5_bijOn_gfanProj`: Theorem 5.5 (``, Structure of Restricted
  Gröbner Fans), proving that $\Gamma_Z : \mathrm{GFan}_Z(I) \to \mathrm{GFan}(I \cap \widehat{P})$
  is bijective whenever $I \subseteq \mathfrak{M}$ and $\mathrm{GFan}_Z(I) \ne \emptyset$.
- `corollary5_6_exists_isEliminationOrder_isReducedGroebnerBasis`: Corollary 5.6, proving that every
  $Z$-separating reduced Gröbner basis of $I \subseteq \mathfrak{M}$ is also the reduced Gröbner
  basis of $I$ for some $Z$-elimination monomial order.
- `example5_2_restrictedGroebnerFan`: Example 5.2, computing the singleton $Z$-restricted Gröbner
  fan of $\langle x + y - z^2, x - y + z^2, z - y^2 \rangle \subseteq \mathbb{Q}[x, y, z]$ for
  $Z = \{x, y\}$.

## Source correspondence

- `main.tex`:
  - Definition 5.1 (``): `markedBasis`, `groebnerFan`, `restrictedGroebnerFan`,
    `mem_restrictedGroebnerFan_iff`.
  - Example 5.2 (lines 1228–1238): `example5_2_restrictedGroebnerFan`.
  - Definition 5.3 ($\Gamma_Z$): `gfanProj`, `gfanProj_markedBasis_eq`, `gfanProj_mapsTo`.
  - Lemma 5.4 (``): `lemma5_4_eq_of_isReducedGroebnerBasis_eq_degree`,
    `lemma5_4_eq_of_image_degree_eq`, `eq_of_markedBasis_eq`.
  - Theorem 5.5 (``): `theorem5_5_bijOn_gfanProj`.
  - Corollary 5.6: `corollary5_6_exists_isEliminationOrder_isReducedGroebnerBasis`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### 1. Marked Reduced Gröbner Bases and $Z$-Restricted Gröbner Fans -/

section Definitions

variable {σ : Type u} {R : Type v} {K : Type*} [CommSemiring R] [Field K]

/-- Given a monomial order `m` on `σ` and a set `G : Set (MvPolynomial σ R)`, the marked set
`{ (m.degree g, g) | g ∈ G }`. When `G` is the reduced `m`-Gröbner basis of an ideal `I`, this is
the marked reduced `m`-Gröbner basis $\overline{G}$ of `I`. -/
noncomputable def markedBasis (m : MonomialOrder.{u, w} σ) (G : Set (MvPolynomial σ R)) :
    Set ((σ →₀ ℕ) × MvPolynomial σ R) :=
  (fun g ↦ (m.degree g, g)) '' G

/-- Membership in `markedBasis m G`. -/
@[simp]
theorem mem_markedBasis_iff {m : MonomialOrder.{u, w} σ} {G : Set (MvPolynomial σ R)}
    {p : (σ →₀ ℕ) × MvPolynomial σ R} :
    p ∈ markedBasis m G ↔ p.2 ∈ G ∧ m.degree p.2 = p.1 := by
  simp only [markedBasis, Set.mem_image]
  exact ⟨fun ⟨g, hg, heq⟩ ↦ ⟨heq ▸ hg, by cases heq; rfl⟩,
    fun ⟨hp2, hp1⟩ ↦ ⟨p.2, hp2, Prod.ext hp1 rfl⟩⟩

/-- The Gröbner fan $\mathrm{GFan}(I)$ of an ideal `I : Ideal (MvPolynomial σ K)`, defined as the
set of all marked reduced `m`-Gröbner bases of `I` as `m` varies over monomial orders on `σ`. -/
def groebnerFan (I : Ideal (MvPolynomial σ K)) :
    Set (Set ((σ →₀ ℕ) × MvPolynomial σ K)) :=
  {B | ∃ (m : MonomialOrder.{u, u} σ) (G : Set (MvPolynomial σ K)),
    m.IsReducedGroebnerBasis G I ∧ B = markedBasis m G}

/-- The $Z$-restricted Gröbner fan $\mathrm{GFan}_Z(I)$ of an ideal `I`, consisting of all marked
reduced Gröbner bases $\overline{G} \in \mathrm{GFan}(I)$ such that every variable $z \in Z$ occurs
as the leading monomial of some element of $G$. -/
def restrictedGroebnerFan (Z : Finset σ) (I : Ideal (MvPolynomial σ K)) :
    Set (Set ((σ →₀ ℕ) × MvPolynomial σ K)) :=
  {B ∈ groebnerFan I | ∀ z : Z, ∃ g : MvPolynomial σ K, (Finsupp.single z.1 1, g) ∈ B}

/-- Unfolding lemma for `restrictedGroebnerFan Z I`. -/
theorem mem_restrictedGroebnerFan_iff_def {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    {B : Set ((σ →₀ ℕ) × MvPolynomial σ K)} :
    B ∈ restrictedGroebnerFan Z I ↔
      B ∈ groebnerFan I ∧ ∀ z : Z, ∃ g : MvPolynomial σ K, (Finsupp.single z.1 1, g) ∈ B :=
  Iff.rfl

end Definitions

section GFanProj

variable {σ : Type u}

/-- The $Z$-restricted Gröbner fan projection
$\Gamma_Z : \mathrm{GFan}_Z(I) \to \mathrm{GFan}(I \cap \widehat{P})$, extracting the marked
pairs `(d, g₀)` over $\widehat{P} = K[Y]$ whose embedded image `(d.mapDomain Subtype.val,
elimRename Z K g₀)` lies in `B`. -/
noncomputable def gfanProj (Z : Finset σ) (K : Type*) [Field K]
    (B : Set ((σ →₀ ℕ) × MvPolynomial σ K)) :
    Set ((ComplVars Z →₀ ℕ) × MvPolynomial (ComplVars Z) K) :=
  {p | (p.1.mapDomain (Subtype.val : ComplVars Z → σ), elimRename Z K p.2) ∈ B}

/-- Membership in `gfanProj Z K B`. -/
@[simp]
theorem mem_gfanProj_iff {Z : Finset σ} {K : Type*} [Field K]
    {B : Set ((σ →₀ ℕ) × MvPolynomial σ K)}
    {p : (ComplVars Z →₀ ℕ) × MvPolynomial (ComplVars Z) K} :
    p ∈ gfanProj Z K B ↔
      (p.1.mapDomain (Subtype.val : ComplVars Z → σ), elimRename Z K p.2) ∈ B :=
  Iff.rfl

end GFanProj

/-! ### 2. Characterization of $\mathrm{GFan}_Z(I)$ and Uniqueness of Reduced Gröbner Bases -/

section Lemma5_4

variable {σ : Type u} {K : Type*} [Field K]

private noncomputable def wellOrderMonomialOrderRF (α : Type u) : MonomialOrder.{u, u} α :=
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

/-- Characterization of $\mathrm{GFan}_Z(I)$: for $I \subseteq \mathfrak{M}$, a marked set `B`
belongs to `restrictedGroebnerFan Z I` if and only if there exist a $Z$-separating term ordering
`m` for `I` and a reduced `m`-Gröbner basis `G` of `I` with `B = markedBasis m G`. -/
theorem mem_restrictedGroebnerFan_iff {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) {B : Set ((σ →₀ ℕ) × MvPolynomial σ K)} :
    B ∈ restrictedGroebnerFan Z I ↔
      ∃ (m : MonomialOrder.{u, u} σ) (G : Set (MvPolynomial σ K)),
        IsIdealSepTermOrder Z I m ∧ m.IsReducedGroebnerBasis G I ∧ B = markedBasis m G := by
  constructor
  · rintro ⟨⟨m, G, hG, rfl⟩, hZ⟩
    choose g hg using hZ
    have hgG (z : Z) : g z ∈ G ∧ m.degree (g z) = Finsupp.single z.1 1 :=
      mem_markedBasis_iff.1 (hg z)
    have htfae := char_isIdealSepTermOrder (Z := Z) hIM m
    have h21 : (∃ f : Z → MvPolynomial σ K, (∀ z : Z, f z ∈ I) ∧ IsTupleSeparatingOrder Z f m) →
        IsIdealSepTermOrder Z I m := (htfae.out 2 1).1
    refine ⟨m, G, h21 ⟨g, fun z ↦ hG.isGroebnerBasis.subset (hgG z).1, fun z ↦
      ⟨hG.ne_zero _ (hgG z).1, (hgG z).2⟩⟩, hG, rfl⟩
  · rintro ⟨m, G, hm, hG, rfl⟩
    refine ⟨⟨m, G, hG, rfl⟩, fun z ↦ ?_⟩
    obtain ⟨h, GY, htup, _, hred⟩ := ((char_isIdealSepTermOrder (Z := Z) hIM m).out 1 4).1 hm
    have hGeq : G = sepSet Z h ∪ elimRename Z K '' GY := hG.eq hred
    refine ⟨sepPoly Z h z, mem_markedBasis_iff.2 ⟨?_, (htup z).2⟩⟩
    rw [hGeq]
    exact Or.inl ⟨z, rfl⟩

/-- Let `G₁` be the reduced `m₁`-Gröbner basis of `I` and `G₂` be the reduced `m₂`-Gröbner basis
of `I`. If there is a bijection `e : G₁ ≃ G₂` such that `m₁.degree g.1 = m₂.degree (e g).1` for
every `g : G₁`, then `G₁ = G₂` and `(e g).1 = g.1`. -/
theorem lemma5_4_eq_of_isReducedGroebnerBasis_eq_degree
    {I : Ideal (MvPolynomial σ K)} {m₁ m₂ : MonomialOrder.{u, u} σ}
    {G₁ G₂ : Set (MvPolynomial σ K)}
    (hG₁ : m₁.IsReducedGroebnerBasis G₁ I) (hG₂ : m₂.IsReducedGroebnerBasis G₂ I)
    (e : G₁ ≃ G₂) (hdeg : ∀ g : G₁, m₁.degree g.1 = m₂.degree (e g).1) :
    G₁ = G₂ ∧ ∀ g : G₁, (e g : MvPolynomial σ K) = g.1 := by
  classical
  have heq_elem : ∀ g : G₁, (e g : MvPolynomial σ K) = g.1 := by
    intro g
    by_contra hne
    set f : MvPolynomial σ K := g.1 - (e g).1
    have hf0 : f ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hfI : f ∈ I := I.sub_mem (hG₁.isGroebnerBasis.subset g.2)
      (hG₂.isGroebnerBasis.subset (e g).2)
    have hcoeff_deg : f.coeff (m₁.degree g.1) = 0 := by
      rw [coeff_sub, (hG₁.monic g.1 g.2).coeff_degree, hdeg g,
        (hG₂.monic (e g).1 (e g).2).coeff_degree, sub_self]
    have hdeg_f_ne : m₁.degree f ≠ m₁.degree g.1 := fun heq ↦
      m₁.leadingCoeff_ne_zero_iff.2 hf0 (by rw [MonomialOrder.leadingCoeff, heq, hcoeff_deg])
    have hsupp := m₁.degree_mem_support hf0
    rcases Finset.mem_union.1 (support_sub σ _ _ hsupp) with hs1 | hs2
    · obtain ⟨g', hg', _, hle⟩ := hG₁.isGroebnerBasis.exists_degree_le_degree hfI hf0
      have hg'_ne : g' ≠ g.1 := fun heq ↦ hdeg_f_ne (m₁.toSyn.injective (le_antisymm
        (m₁.le_degree hs1) (heq ▸ m₁.toSyn_monotone hle)))
      exact hG₁.not_degree_le g.1 g.2 (m₁.degree f) hs1 g' hg' hg'_ne hle
    · obtain ⟨g', hg', _, hle⟩ := hG₁.isGroebnerBasis.exists_degree_le_degree hfI hf0
      let k : G₁ := ⟨g', hg'⟩
      by_cases hkg : k = g
      · have hg'_eq : g' = g.1 := congrArg Subtype.val hkg
        have hle' : m₁.degree g.1 ≤ m₁.degree f := hg'_eq ▸ hle
        have hlt_eg : m₁.degree f ≺[m₂] m₂.degree (e g).1 :=
          lt_of_le_of_ne (m₂.le_degree hs2) (m₂.toSyn.injective.ne (hdeg g ▸ hdeg_f_ne))
        have hle_eg : m₂.degree (e g).1 ≼[m₂] m₁.degree f :=
          m₂.toSyn_monotone (by rw [← hdeg g]; exact hle')
        exact absurd hlt_eg (not_lt.2 hle_eg)
      · have hk_ne : e k ≠ e g := fun heq ↦ hkg (e.injective heq)
        have hle2 : m₂.degree (e k).1 ≤ m₁.degree f := by
          rw [← hdeg k]
          exact hle
        exact hG₂.not_degree_le (e g).1 (e g).2 (m₁.degree f) hs2 (e k).1 (e k).2
          (Subtype.coe_ne_coe.2 hk_ne) hle2
  refine ⟨?_, heq_elem⟩
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hmem : (e ⟨p, hp⟩ : MvPolynomial σ K) ∈ G₂ := (e ⟨p, hp⟩).2
    rwa [heq_elem ⟨p, hp⟩] at hmem
  · obtain ⟨g, hg⟩ := e.surjective ⟨p, hp⟩
    have hp_eq : p = g.1 := (congrArg Subtype.val hg).symm.trans (heq_elem g)
    exact hp_eq ▸ g.2

/-- Two reduced Gröbner bases `G₁` and `G₂` of `I` (with respect to `m₁` and `m₂`) having the same
set of leading monomials `m₁.degree '' G₁ = m₂.degree '' G₂` are equal. -/
theorem lemma5_4_eq_of_image_degree_eq
    {I : Ideal (MvPolynomial σ K)} {m₁ m₂ : MonomialOrder.{u, u} σ}
    {G₁ G₂ : Set (MvPolynomial σ K)}
    (hG₁ : m₁.IsReducedGroebnerBasis G₁ I) (hG₂ : m₂.IsReducedGroebnerBasis G₂ I)
    (hdeg : m₁.degree '' G₁ = m₂.degree '' G₂) :
    G₁ = G₂ := by
  let e₁ := Equiv.Set.imageOfInjOn m₁.degree G₁ hG₁.isMinimalGroebnerBasis.injOn_degree
  let e₂ := Equiv.Set.imageOfInjOn m₂.degree G₂ hG₂.isMinimalGroebnerBasis.injOn_degree
  let c : (m₁.degree '' G₁) ≃ (m₂.degree '' G₂) :=
    { toFun := fun x ↦ ⟨x.1, hdeg ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hdeg.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : G₁ ≃ G₂ := (e₁.trans c).trans e₂.symm
  refine (lemma5_4_eq_of_isReducedGroebnerBasis_eq_degree hG₁ hG₂ e fun g ↦ ?_).1
  have he2 : (e₂ (e g)).1 = m₁.degree g.1 := by
    change (e₂ (e₂.symm (c (e₁ g)))).1 = m₁.degree g.1
    rw [Equiv.apply_symm_apply]
    rfl
  exact he2.symm

/-- Two polynomial sets `G₁` and `G₂` with `markedBasis m₁ G₁ = markedBasis m₂ G₂` are equal. -/
theorem eq_of_markedBasis_eq
    {R : Type v} [CommSemiring R] {m₁ m₂ : MonomialOrder.{u, w} σ}
    {G₁ G₂ : Set (MvPolynomial σ R)}
    (hmark : markedBasis m₁ G₁ = markedBasis m₂ G₂) :
    G₁ = G₂ := by
  have h1 : Prod.snd '' markedBasis m₁ G₁ = G₁ := by
    ext p; simp [markedBasis]
  have h2 : Prod.snd '' markedBasis m₂ G₂ = G₂ := by
    ext p; simp [markedBasis]
  rw [← h1, ← h2, hmark]

end Lemma5_4

/-! ### 3. Structure of Restricted Gröbner Fans and Elimination Lift -/

section Theorem5_5

variable {σ : Type u} {K : Type*} [Field K]

private lemma elimRename_def (Z : Finset σ)
    (g : MvPolynomial (ComplVars Z) K) :
    elimRename Z K g = MvPolynomial.rename (Subtype.val : ComplVars Z → σ) g :=
  rfl

private lemma sepPoly_def (Z : Finset σ) (h : Z → MvPolynomial (ComplVars Z) K) (z : Z) :
    sepPoly Z h z = X z.1 - elimRename Z K (h z) :=
  rfl

/-- For a $Z$-separating term ordering `m` of $I \subseteq \mathfrak{M}$ with reduced
`m`-Gröbner basis `G` of `I` and reduced `(restrictOrder m _)`-Gröbner basis `GY` of
`elimIdeal Z I`, the projection `gfanProj Z K (markedBasis m G)` equals
`markedBasis (restrictOrder m _) GY`. -/
theorem gfanProj_markedBasis_eq {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) {m : MonomialOrder.{u, u} σ}
    (hm : IsIdealSepTermOrder Z I m) {G : Set (MvPolynomial σ K)}
    (hG : m.IsReducedGroebnerBasis G I) {GY : Set (MvPolynomial (ComplVars Z) K)}
    (hGY : (restrictOrder m (complVars_val_injective Z)).IsReducedGroebnerBasis GY
      (elimIdeal Z I)) :
    gfanProj Z K (markedBasis m G) =
      markedBasis (restrictOrder m (complVars_val_injective Z)) GY := by
  have hinj := complVars_val_injective Z
  obtain ⟨h, GY', htup, hGY', hred⟩ := ((char_isIdealSepTermOrder (Z := Z) hIM m).out 1 4).1 hm
  have hGY_eq : GY' = GY := hGY'.eq hGY
  subst GY'
  have hG_eq : G = sepSet Z h ∪ elimRename Z K '' GY := hG.eq hred
  ext ⟨dY, gY⟩
  simp only [mem_gfanProj_iff, mem_markedBasis_iff]
  constructor
  · rintro ⟨hg_mem, hdeg_eq⟩
    rw [hG_eq] at hg_mem
    rcases hg_mem with ⟨z, hz⟩ | ⟨g', hg', hg_ren⟩
    · exfalso
      have hnot : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
        rintro ⟨y, hy⟩
        exact y.2 (hy ▸ z.2)
      have h0 : (dY.mapDomain (Subtype.val : ComplVars Z → σ)) z.1 = 0 :=
        Finsupp.mapDomain_of_notMem_range dY z.1 hnot
      rw [← hdeg_eq, ← hz, (htup z).2, Finsupp.single_eq_same] at h0
      exact one_ne_zero h0
    · obtain rfl := elimRename_injective Z K hg_ren
      refine ⟨hg', Finsupp.mapDomain_injective hinj ?_⟩
      rw [← degree_rename_restrictOrder m hinj g', ← elimRename_def, hdeg_eq]
  · rintro ⟨hgY, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hG_eq]
      exact Or.inr ⟨gY, hgY, rfl⟩
    · rw [elimRename_def, degree_rename_restrictOrder m hinj gY]

/-- Well-definedness of the $Z$-restricted GFan projection: `gfanProj Z K` maps
`restrictedGroebnerFan Z I` into `groebnerFan (elimIdeal Z I)`. -/
theorem gfanProj_mapsTo {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) :
    Set.MapsTo (gfanProj Z K) (restrictedGroebnerFan Z I) (groebnerFan (elimIdeal Z I)) := by
  intro B hB
  obtain ⟨m, G, hm, hG, rfl⟩ := (mem_restrictedGroebnerFan_iff hIM).1 hB
  obtain ⟨GY, hGY⟩ :=
    (restrictOrder m (complVars_val_injective Z)).exists_isReducedGroebnerBasis (elimIdeal Z I)
  exact ⟨restrictOrder m (complVars_val_injective Z), GY, hGY,
    gfanProj_markedBasis_eq hIM hm hG hGY⟩

private lemma degree_eq_of_le_iff {τ : Type*} {m₁ m₂ : MonomialOrder τ}
    (hle : ∀ a b : τ →₀ ℕ, a ≼[m₁] b ↔ a ≼[m₂] b) (p : MvPolynomial τ K) :
    m₁.degree p = m₂.degree p := by
  refine m₂.degree_eq_of_forall_lt m₁ p fun a ha hne ↦ ?_
  have hlt2 : a ≺[m₂] m₂.degree p :=
    lt_of_le_of_ne (m₂.le_degree ha) (m₂.toSyn.injective.ne hne)
  exact lt_of_not_ge fun hge ↦ not_lt.2 ((hle _ _).1 hge) hlt2

private lemma markedBasis_eq_of_le_iff {τ : Type*} {m₁ m₂ : MonomialOrder τ}
    (hle : ∀ a b : τ →₀ ℕ, a ≼[m₁] b ↔ a ≼[m₂] b) (G : Set (MvPolynomial τ K)) :
    markedBasis m₁ G = markedBasis m₂ G := by
  ext ⟨d, g⟩
  simp [mem_markedBasis_iff, degree_eq_of_le_iff (K := K) hle]

private lemma isReducedGroebnerBasis_of_le_iff {τ : Type*} {m₁ m₂ : MonomialOrder τ}
    (hle : ∀ a b : τ →₀ ℕ, a ≼[m₁] b ↔ a ≼[m₂] b)
    {G : Set (MvPolynomial τ K)} {J : Ideal (MvPolynomial τ K)}
    (hG : m₂.IsReducedGroebnerBasis G J) :
    m₁.IsReducedGroebnerBasis G J := by
  have hdeg : ∀ p : MvPolynomial τ K, m₁.degree p = m₂.degree p := degree_eq_of_le_iff hle
  have hlt (p : MvPolynomial τ K) : m₁.leadingTerm p = m₂.leadingTerm p :=
    m₂.leadingTerm_eq_of_degree_eq m₁ (hdeg p)
  have hlc (p : MvPolynomial τ K) : m₁.leadingCoeff p = m₂.leadingCoeff p :=
    m₂.leadingCoeff_eq_of_degree_eq m₁ (hdeg p)
  refine ⟨MonomialOrder.IsGroebnerBasis.mk hG.isGroebnerBasis.subset ?_, hG.ne_zero,
    fun g hg ↦ ?_, fun g hg c hc q hq hne ↦ ?_⟩
  · have h1 : m₁.leadingTerm '' (J : Set (MvPolynomial τ K)) = m₂.leadingTerm '' J :=
      Set.image_congr fun p _ ↦ hlt p
    have h2 : m₁.leadingTerm '' G = m₂.leadingTerm '' G :=
      Set.image_congr fun p _ ↦ hlt p
    rw [h1, h2]
    exact hG.isGroebnerBasis.span_leadingTerm_image
  · change m₁.leadingCoeff g = 1
    rw [hlc g]
    exact (hG.monic g hg).leadingCoeff_eq_one
  · rw [hdeg q]
    exact hG.not_degree_le g hg c hc q hq hne

/-- For any ideal $I \subseteq \mathfrak{M}$ with $\mathrm{GFan}_Z(I) \ne \emptyset$, the
$Z$-restricted Gröbner fan projection $\Gamma_Z : \mathrm{GFan}_Z(I) \to
\mathrm{GFan}(I \cap \widehat{P})$ is bijective. -/
theorem theorem5_5_bijOn_gfanProj {Z : Finset σ} {I : Ideal (MvPolynomial σ K)}
    (hIM : I ≤ idealOfVars σ K) (hne : (restrictedGroebnerFan Z I).Nonempty) :
    Set.BijOn (gfanProj Z K) (restrictedGroebnerFan Z I) (groebnerFan (elimIdeal Z I)) := by
  classical
  refine ⟨gfanProj_mapsTo hIM, ?_, ?_⟩
  · -- Injectivity of $\Gamma_Z$
    intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨m₁, G₁, hm₁, hG₁, rfl⟩ := (mem_restrictedGroebnerFan_iff hIM).1 hB₁
    obtain ⟨m₂, G₂, hm₂, hG₂, rfl⟩ := (mem_restrictedGroebnerFan_iff hIM).1 hB₂
    obtain ⟨h₁, GY₁, htup₁, hGY₁, hred₁⟩ :=
      ((char_isIdealSepTermOrder (Z := Z) hIM m₁).out 1 4).1 hm₁
    obtain ⟨h₂, GY₂, htup₂, hGY₂, hred₂⟩ :=
      ((char_isIdealSepTermOrder (Z := Z) hIM m₂).out 1 4).1 hm₂
    have hproj1 := gfanProj_markedBasis_eq hIM hm₁ hG₁ hGY₁
    have hproj2 := gfanProj_markedBasis_eq hIM hm₂ hG₂ hGY₂
    have hmark_Y : markedBasis (restrictOrder m₁ (complVars_val_injective Z)) GY₁ =
        markedBasis (restrictOrder m₂ (complVars_val_injective Z)) GY₂ := by
      rw [← hproj1, ← hproj2, heq]
    have hGY_eq : GY₁ = GY₂ := eq_of_markedBasis_eq hmark_Y
    subst GY₂
    have hG₁_eq : G₁ = sepSet Z h₁ ∪ elimRename Z K '' GY₁ := hG₁.eq hred₁
    have hG₂_eq : G₂ = sepSet Z h₂ ∪ elimRename Z K '' GY₁ := hG₂.eq hred₂
    have hh_eq : h₁ = h₂ := by
      funext z
      have hdiff_elim : h₂ z - h₁ z ∈ elimIdeal Z I := by
        rw [mem_elimIdeal_iff, map_sub]
        have h1_mem : sepPoly Z h₁ z ∈ I :=
          hred₁.isGroebnerBasis.subset (Or.inl ⟨z, rfl⟩)
        have h2_mem : sepPoly Z h₂ z ∈ I :=
          hred₂.isGroebnerBasis.subset (Or.inl ⟨z, rfl⟩)
        have heq_diff : elimRename Z K (h₂ z) - elimRename Z K (h₁ z) =
            sepPoly Z h₁ z - sepPoly Z h₂ z := by
          simp only [sepPoly_def]; ring
        rw [heq_diff]
        exact I.sub_mem h1_mem h2_mem
      have hinj := complVars_val_injective Z
      set mY₁ := restrictOrder m₁ hinj
      set mY₂ := restrictOrder m₂ hinj
      have hstd₁ : h₁ z ∈ restrictSupport K (mY₁.standardMonomials (elimIdeal Z I)) := by
        rw [mem_restrictSupport_iff]
        intro c hc
        rw [hGY₁.isGroebnerBasis.mem_standardMonomials_iff]
        intro q hq _ hle
        have hq_mem : elimRename Z K q ∈ G₁ := by
          rw [hG₁_eq]; exact Or.inr ⟨q, hq, rfl⟩
        have hz_mem : sepPoly Z h₁ z ∈ G₁ := by
          rw [hG₁_eq]; exact Or.inl ⟨z, rfl⟩
        have hne_qg : elimRename Z K q ≠ sepPoly Z h₁ z := fun heq_p ↦ by
          have hz0 := (mem_range_elimRename_iff Z).1 ⟨q, heq_p⟩ (Finsupp.single z.1 1)
            (by rw [← (htup₁ z).2]; exact m₁.degree_mem_support (htup₁ z).1) z
          simp at hz0
        have hc_mem : c.mapDomain (Subtype.val : ComplVars Z → σ) ∈ (sepPoly Z h₁ z).support := by
          rw [sepPoly_def, mem_support_iff, coeff_sub]
          have h0X : (X z.1 : MvPolynomial σ K).coeff
              (c.mapDomain (Subtype.val : ComplVars Z → σ)) = 0 := by
            rw [X, coeff_monomial]
            split_ifs with heq_c
            · have hnot : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
                rintro ⟨y, hy⟩; exact y.2 (hy ▸ z.2)
              have h0 := Finsupp.mapDomain_of_notMem_range c z.1 hnot
              rw [← heq_c, Finsupp.single_eq_same] at h0
              exact absurd h0 one_ne_zero
            · rfl
          rw [h0X, zero_sub, neg_ne_zero, elimRename_def, coeff_rename_mapDomain _ hinj]
          exact mem_support_iff.1 hc
        have hdeg_q : m₁.degree (elimRename Z K q) ≤ c.mapDomain Subtype.val := by
          rw [elimRename_def, degree_rename_restrictOrder m₁ hinj q]
          exact Finsupp.mapDomain_mono hle
        exact hG₁.not_degree_le _ hz_mem _ hc_mem _ hq_mem hne_qg hdeg_q
      have hstd₂ : h₂ z ∈ restrictSupport K (mY₁.standardMonomials (elimIdeal Z I)) := by
        rw [mem_restrictSupport_iff]
        intro c hc
        rw [hGY₁.isGroebnerBasis.mem_standardMonomials_iff]
        intro q hq _ hle
        have hq_mem : elimRename Z K q ∈ G₂ := by
          rw [hG₂_eq]; exact Or.inr ⟨q, hq, rfl⟩
        have hz_mem : sepPoly Z h₂ z ∈ G₂ := by
          rw [hG₂_eq]; exact Or.inl ⟨z, rfl⟩
        have hne_qg : elimRename Z K q ≠ sepPoly Z h₂ z := fun heq_p ↦ by
          have hz0 := (mem_range_elimRename_iff Z).1 ⟨q, heq_p⟩ (Finsupp.single z.1 1)
            (by rw [← (htup₂ z).2]; exact m₂.degree_mem_support (htup₂ z).1) z
          simp at hz0
        have hc_mem : c.mapDomain (Subtype.val : ComplVars Z → σ) ∈ (sepPoly Z h₂ z).support := by
          rw [sepPoly_def, mem_support_iff, coeff_sub]
          have h0X : (X z.1 : MvPolynomial σ K).coeff
              (c.mapDomain (Subtype.val : ComplVars Z → σ)) = 0 := by
            rw [X, coeff_monomial]
            split_ifs with heq_c
            · have hnot : z.1 ∉ Set.range (Subtype.val : ComplVars Z → σ) := by
                rintro ⟨y, hy⟩; exact y.2 (hy ▸ z.2)
              have h0 := Finsupp.mapDomain_of_notMem_range c z.1 hnot
              rw [← heq_c, Finsupp.single_eq_same] at h0
              exact absurd h0 one_ne_zero
            · rfl
          rw [h0X, zero_sub, neg_ne_zero, elimRename_def, coeff_rename_mapDomain _ hinj]
          exact mem_support_iff.1 hc
        have hdeg_q2 : mY₂.degree q = mY₁.degree q := by
          have hmem_m1 : (mY₁.degree q, q) ∈ markedBasis mY₁ GY₁ :=
            mem_markedBasis_iff.2 ⟨hq, rfl⟩
          rw [hmark_Y] at hmem_m1
          exact (mem_markedBasis_iff.1 hmem_m1).2
        have hdeg_q : m₂.degree (elimRename Z K q) ≤ c.mapDomain Subtype.val := by
          rw [elimRename_def, degree_rename_restrictOrder m₂ hinj q]
          change (mY₂.degree q).mapDomain Subtype.val ≤ _
          rw [hdeg_q2]
          exact Finsupp.mapDomain_mono hle
        exact hG₂.not_degree_le _ hz_mem _ hc_mem _ hq_mem hne_qg hdeg_q
      exact (MonomialOrder.eq_of_sub_mem_of_mem_restrictSupport hstd₂ hstd₁ hdiff_elim).symm
    subst h₂
    have hG_eq : G₁ = G₂ := by rw [hG₁_eq, hG₂_eq]
    subst G₂
    subst G₁
    ext ⟨d, g⟩
    simp only [mem_markedBasis_iff]
    refine ⟨fun ⟨hg, hd⟩ ↦ ⟨hg, ?_⟩, fun ⟨hg, hd⟩ ↦ ⟨hg, ?_⟩⟩
    · rcases hg with ⟨z, rfl⟩ | ⟨g', hg', rfl⟩
      · rw [← hd, (htup₁ z).2, (htup₂ z).2]
      · rw [← hd, elimRename_def, degree_rename_restrictOrder m₁ (complVars_val_injective Z) g',
          degree_rename_restrictOrder m₂ (complVars_val_injective Z) g']
        congr 1
        have hmem_m1 : ((restrictOrder m₁ (complVars_val_injective Z)).degree g', g') ∈
            markedBasis (restrictOrder m₁ (complVars_val_injective Z)) GY₁ :=
          mem_markedBasis_iff.2 ⟨hg', rfl⟩
        rw [hmark_Y] at hmem_m1
        have hdeg_g' : (restrictOrder m₂ (complVars_val_injective Z)).degree g' =
            (restrictOrder m₁ (complVars_val_injective Z)).degree g' :=
          (mem_markedBasis_iff.1 hmem_m1).2
        exact hdeg_g'
    · rcases hg with ⟨z, rfl⟩ | ⟨g', hg', rfl⟩
      · rw [← hd, (htup₁ z).2, (htup₂ z).2]
      · rw [← hd, elimRename_def, degree_rename_restrictOrder m₁ (complVars_val_injective Z) g',
          degree_rename_restrictOrder m₂ (complVars_val_injective Z) g']
        congr 1
        have hmem_m1 : ((restrictOrder m₁ (complVars_val_injective Z)).degree g', g') ∈
            markedBasis (restrictOrder m₁ (complVars_val_injective Z)) GY₁ :=
          mem_markedBasis_iff.2 ⟨hg', rfl⟩
        rw [hmark_Y] at hmem_m1
        have hdeg_g' : (restrictOrder m₂ (complVars_val_injective Z)).degree g' =
            (restrictOrder m₁ (complVars_val_injective Z)).degree g' :=
          (mem_markedBasis_iff.1 hmem_m1).2
        exact hdeg_g'.symm
  · -- Surjectivity of $\Gamma_Z$
    rintro _ ⟨mY, GY, hGY, rfl⟩
    obtain ⟨B₀, hB₀⟩ := hne
    obtain ⟨m₀, _, hm₀, _, -⟩ := (mem_restrictedGroebnerFan_iff hIM).1 hB₀
    obtain ⟨h₀, _, _, _, hred₀⟩ :=
      ((char_isIdealSepTermOrder (Z := Z) hIM m₀).out 1 4).1 hm₀
    have hsub₀ : ∀ z : Z, sepPoly Z h₀ z ∈ I := fun z ↦
      hred₀.isGroebnerBasis.subset (Or.inl ⟨z, rfl⟩)
    choose h hh using fun z : Z ↦
      hGY.isGroebnerBasis.exists_mem_restrictSupport_sub_mem
        (fun q _ hq0 ↦ mY.isUnit_leadingCoeff.2 hq0) (h₀ z)
    have hsep_sub : sepSet Z h ⊆ I := by
      rintro _ ⟨z, rfl⟩
      have heq : sepPoly Z h z = sepPoly Z h₀ z + elimRename Z K (h₀ z - h z) := by
        simp only [sepPoly_def, map_sub]; ring
      rw [heq]
      exact I.add_mem (hsub₀ z) (hh z).2
    let mZ : MonomialOrder.{u, u} Z := wellOrderMonomialOrderRF Z
    let m : MonomialOrder.{u, u} σ := blockElimOrder Z mZ mY
    have helim : IsEliminationOrder Z m := isEliminationOrder_blockElimOrder Z mZ mY
    have hdeg_sep : ∀ z : Z, m.degree (sepPoly Z h z) = Finsupp.single z.1 1 := fun z ↦
      helim.degree_X_sub_elimRename z (h z)
    have hne_sep : ∀ z : Z, sepPoly Z h z ≠ 0 := fun z h0 ↦ by
      have hd := hdeg_sep z
      rw [h0, m.degree_zero] at hd
      exact absurd (congrArg (fun a : σ →₀ ℕ ↦ a z.1) hd) (by simp)
    have htup : IsTupleSeparatingOrder Z (sepPoly Z h) m := fun z ↦ ⟨hne_sep z, hdeg_sep z⟩
    have h21 : (∃ f : Z → MvPolynomial σ K, (∀ z : Z, f z ∈ I) ∧ IsTupleSeparatingOrder Z f m) →
        IsIdealSepTermOrder Z I m := ((char_isIdealSepTermOrder (Z := Z) hIM m).out 2 1).1
    have hm : IsIdealSepTermOrder Z I m := h21 ⟨sepPoly Z h, fun z ↦ hsep_sub ⟨z, rfl⟩, htup⟩
    have hle_iff := restrictOrder_blockElimOrder_le_iff Z mZ mY
    have hGY_res : (restrictOrder m (complVars_val_injective Z)).IsReducedGroebnerBasis GY
        (elimIdeal Z I) :=
      isReducedGroebnerBasis_of_le_iff hle_iff hGY
    have hred_prop : ∀ (z : Z) (c : ComplVars Z →₀ ℕ), c ∈ (h z).support → ∀ q' ∈ GY,
        ¬ (restrictOrder m (complVars_val_injective Z)).degree q' ≤ c := by
      intro z c hc q' hq' hle
      rw [degree_eq_of_le_iff hle_iff] at hle
      exact (hGY.isGroebnerBasis.mem_standardMonomials_iff.1
        ((mem_restrictSupport_iff K).1 (hh z).1 hc) q' hq' (hGY.ne_zero q' hq')) hle
    have hG : m.IsReducedGroebnerBasis (sepSet Z h ∪ elimRename Z K '' GY) I :=
      isReducedGroebnerBasis_sepSet_union Z hIM hsep_sub hdeg_sep hGY_res hred_prop
    refine ⟨markedBasis m (sepSet Z h ∪ elimRename Z K '' GY),
      (mem_restrictedGroebnerFan_iff hIM).2 ⟨m, _, hm, hG, rfl⟩, ?_⟩
    rw [gfanProj_markedBasis_eq hIM hm hG hGY_res, markedBasis_eq_of_le_iff hle_iff]

/-- For $I \subseteq \mathfrak{M}$, if `m` is a $Z$-separating term ordering for `I` and `G` is the
reduced `m`-Gröbner basis of `I`, then there exists a $Z$-elimination monomial order `τ` such that
`G` is also the reduced `τ`-Gröbner basis of `I`. -/
theorem corollary5_6_exists_isEliminationOrder_isReducedGroebnerBasis
    {Z : Finset σ} {I : Ideal (MvPolynomial σ K)} (hIM : I ≤ idealOfVars σ K)
    {m : MonomialOrder.{u, u} σ} (hm : IsIdealSepTermOrder Z I m)
    {G : Set (MvPolynomial σ K)} (hG : m.IsReducedGroebnerBasis G I) :
    ∃ τ : MonomialOrder.{u, u} σ,
      IsEliminationOrder Z τ ∧ τ.IsReducedGroebnerBasis G I := by
  let mZ : MonomialOrder.{u, u} Z := wellOrderMonomialOrderRF Z
  let mY : MonomialOrder.{u, u} (ComplVars Z) := restrictOrder m (complVars_val_injective Z)
  let τ : MonomialOrder.{u, u} σ := blockElimOrder Z mZ mY
  have helim : IsEliminationOrder Z τ := isEliminationOrder_blockElimOrder Z mZ mY
  have hτ_sep : IsIdealSepTermOrder Z I τ :=
    isIdealSepTermOrder_of_isEliminationOrder hIM ⟨m, hm⟩ helim
  obtain ⟨G', hG'⟩ := τ.exists_isReducedGroebnerBasis I
  have hB : markedBasis m G ∈ restrictedGroebnerFan Z I :=
    (mem_restrictedGroebnerFan_iff hIM).2 ⟨m, G, hm, hG, rfl⟩
  have hB' : markedBasis τ G' ∈ restrictedGroebnerFan Z I :=
    (mem_restrictedGroebnerFan_iff hIM).2 ⟨τ, G', hτ_sep, hG', rfl⟩
  obtain ⟨GY, hGY⟩ := mY.exists_isReducedGroebnerBasis (elimIdeal Z I)
  have hle_iff := restrictOrder_blockElimOrder_le_iff Z mZ mY
  have hGY_τ : (restrictOrder τ (complVars_val_injective Z)).IsReducedGroebnerBasis GY
      (elimIdeal Z I) :=
    isReducedGroebnerBasis_of_le_iff hle_iff hGY
  have hproj_eq : gfanProj Z K (markedBasis τ G') = gfanProj Z K (markedBasis m G) := by
    rw [gfanProj_markedBasis_eq hIM hτ_sep hG' hGY_τ, gfanProj_markedBasis_eq hIM hm hG hGY,
      markedBasis_eq_of_le_iff hle_iff]
  have hmark_eq : markedBasis τ G' = markedBasis m G :=
    (theorem5_5_bijOn_gfanProj hIM ⟨markedBasis m G, hB⟩).injOn hB' hB hproj_eq
  have hG_eq : G' = G := eq_of_markedBasis_eq hmark_eq
  exact ⟨τ, helim, hG_eq ▸ hG'⟩

end Theorem5_5

/-! ### 4. Concrete $Z$-Restricted Gröbner Fan in $\mathbb{Q}[x, y, z]$ -/

section Example5_2

/-- For $P = \mathbb{Q}[x, y, z]$ (`Fin 3`), $Z = \{0, 1\}$, and
$I = \langle x + y - z^2, x - y + z^2, z - y^2 \rangle$, the $Z$-restricted Gröbner fan
`restrictedGroebnerFan Z I` consists of the single marked reduced Gröbner basis
`{(x, x), (y, y - z^2), (z^4, z^4 - z)}`. -/
theorem example5_2_restrictedGroebnerFan :
    let Z : Finset (Fin 3) := {0, 1}
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {X 0 + X 1 - X 2 ^ 2, X 0 - X 1 + X 2 ^ 2, X 2 - X 1 ^ 2}
    restrictedGroebnerFan Z I =
      { {(Finsupp.single 0 1, X 0),
         (Finsupp.single 1 1, X 1 - X 2 ^ 2),
         (Finsupp.single 2 4, X 2 ^ 4 - X 2)} } := by
  intro Z I
  let f₁ : MvPolynomial (Fin 3) ℚ := X 0 + X 1 - X 2 ^ 2
  let f₂ : MvPolynomial (Fin 3) ℚ := X 0 - X 1 + X 2 ^ 2
  let f₃ : MvPolynomial (Fin 3) ℚ := X 2 - X 1 ^ 2
  let g₁ : MvPolynomial (Fin 3) ℚ := X 0
  let g₂ : MvPolynomial (Fin 3) ℚ := X 1 - X 2 ^ 2
  let g₃ : MvPolynomial (Fin 3) ℚ := X 2 ^ 4 - X 2
  let G : Set (MvPolynomial (Fin 3) ℚ) := {g₁, g₂, g₃}
  have hspan : I = Ideal.span G := by
    have hc : C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 3) ℚ) = 1 := by
      change C (1 / 2 : ℚ) * C (2 : ℚ) = 1; rw [← map_mul]; norm_num
    have hf1I : f₁ ∈ I := Ideal.subset_span (Or.inl rfl)
    have hf2I : f₂ ∈ I := Ideal.subset_span (Or.inr (Or.inl rfl))
    have hf3I : f₃ ∈ I := Ideal.subset_span (Or.inr (Or.inr rfl))
    have hg1I : g₁ ∈ I := by
      have heq : g₁ = C (1 / 2 : ℚ) * f₁ + C (1 / 2 : ℚ) * f₂ := by
        dsimp [g₁, f₁, f₂]; linear_combination -X 0 * hc
      rw [heq]; exact I.add_mem (I.mul_mem_left _ hf1I) (I.mul_mem_left _ hf2I)
    have hg2I : g₂ ∈ I := by
      have heq : g₂ = C (1 / 2 : ℚ) * f₁ - C (1 / 2 : ℚ) * f₂ := by
        dsimp [g₂, f₁, f₂]; linear_combination -(X 1 - X 2 ^ 2) * hc
      rw [heq]; exact I.sub_mem (I.mul_mem_left _ hf1I) (I.mul_mem_left _ hf2I)
    have hg3I : g₃ ∈ I := by
      have heq : g₃ = -f₃ - (X 1 + X 2 ^ 2) * g₂ := by dsimp [g₃, f₃, g₂]; ring
      rw [heq]; exact I.sub_mem (neg_mem hf3I) (I.mul_mem_left _ hg2I)
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro p (rfl | rfl | rfl)
      · change f₁ ∈ Ideal.span G
        have heq : f₁ = g₁ + g₂ := by dsimp [f₁, g₁, g₂]; ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.subset_span (Or.inl rfl))
          (Ideal.subset_span (Or.inr (Or.inl rfl)))
      · change f₂ ∈ Ideal.span G
        have heq : f₂ = g₁ - g₂ := by dsimp [f₂, g₁, g₂]; ring
        rw [heq]
        exact Ideal.sub_mem _ (Ideal.subset_span (Or.inl rfl))
          (Ideal.subset_span (Or.inr (Or.inl rfl)))
      · change f₃ ∈ Ideal.span G
        have heq : f₃ = -g₃ - (X 1 + X 2 ^ 2) * g₂ := by dsimp [f₃, g₂, g₃]; ring
        rw [heq]
        exact Ideal.sub_mem _ (neg_mem (Ideal.subset_span (Or.inr (Or.inr rfl))))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr (Or.inl rfl))))
    · rw [Ideal.span_le]
      rintro p (rfl | rfl | rfl) <;> assumption
  have hIM : I ≤ idealOfVars (Fin 3) ℚ := by
    rw [hspan, Ideal.span_le]
    rintro p (rfl | rfl | rfl) <;>
      · rw [SetLike.mem_coe, mem_idealOfVars_iff]
        simp [g₁, g₂, g₃]
  let m : MonomialOrder (Fin 3) := MonomialOrder.lex
  have hd1 : m.degree g₁ = Finsupp.single 0 1 ∧ m.Monic g₁ := ⟨m.degree_X, m.monic_X⟩
  have hd2 : m.degree g₂ = Finsupp.single 1 1 ∧ m.Monic g₂ := by
    have hg2 : g₂ = monomial (Finsupp.single 1 1) 1 - monomial (Finsupp.single 2 2) 1 := by
      dsimp [g₂]; rw [X_pow_eq_monomial]; rfl
    have hlt : Finsupp.single (2 : Fin 3) 2 ≺[m] Finsupp.single 1 1 := by
      rw [MonomialOrder.lex_lt_iff]
      refine ⟨1, fun j hj ↦ ?_, by simp⟩
      fin_cases j <;> simp_all
    have hne : (Finsupp.single (1 : Fin 3) 1) ≠ Finsupp.single 2 2 :=
      fun h ↦ hlt.ne (congrArg m.toSyn h.symm)
    have hcoeff : g₂.coeff (Finsupp.single 1 1) = 1 := by
      rw [hg2, coeff_sub, coeff_monomial, coeff_monomial,
        ite_eq_left_iff.2 fun h ↦ absurd rfl h,
        ite_eq_right_iff.2 fun h ↦ absurd h.symm hne, sub_zero]
    have hdeg : m.degree g₂ = Finsupp.single 1 1 := by
      apply m.toSyn.injective
      refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_)
        (m.le_degree (mem_support_iff.2 (hcoeff ▸ one_ne_zero)))
      rw [hg2] at hc
      rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2
      · rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]
      · rw [Finset.mem_singleton.1 (support_monomial_subset hc2)]; exact hlt.le
    exact ⟨hdeg, by rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff]⟩
  have hd3 : m.degree g₃ = Finsupp.single 2 4 ∧ m.Monic g₃ := by
    have hg3 : g₃ = monomial (Finsupp.single 2 4) 1 - monomial (Finsupp.single 2 1) 1 := by
      dsimp [g₃]; rw [X_pow_eq_monomial]; rfl
    have hne : (Finsupp.single (2 : Fin 3) 4) ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 2) h; simp at this
    have hlt : Finsupp.single (2 : Fin 3) 1 ≺[m] Finsupp.single 2 4 :=
      lt_of_le_of_ne (m.toSyn_monotone (Finsupp.single_mono (by decide)))
        (m.toSyn.injective.ne hne.symm)
    have hcoeff : g₃.coeff (Finsupp.single 2 4) = 1 := by
      rw [hg3, coeff_sub, coeff_monomial, coeff_monomial,
        ite_eq_left_iff.2 fun h ↦ absurd rfl h,
        ite_eq_right_iff.2 fun h ↦ absurd h.symm hne, sub_zero]
    have hdeg : m.degree g₃ = Finsupp.single 2 4 := by
      apply m.toSyn.injective
      refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_)
        (m.le_degree (mem_support_iff.2 (hcoeff ▸ one_ne_zero)))
      rw [hg3] at hc
      rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2
      · rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]
      · rw [Finset.mem_singleton.1 (support_monomial_subset hc2)]; exact hlt.le
    exact ⟨hdeg, by rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff]⟩
  have hG_red : m.IsReducedGroebnerBasis G I := by
    have hgb : m.IsGroebnerBasis G I := by
      rw [hspan]
      refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
        (fun g _ hg ↦ m.isUnit_leadingCoeff.2 hg) ?_
      rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hne <;>
        try exact absurd rfl hne
      all_goals
        simp only [hd1.1, hd2.1, hd3.1, Finset.disjoint_left, Finsupp.mem_support_iff]
        intro i hi1 hi2
        fin_cases i <;> simp at hi1 hi2
    refine ⟨hgb, ?_, ?_, ?_⟩
    · rintro g (rfl | rfl | rfl)
      · exact hd1.2.ne_zero
      · exact hd2.2.ne_zero
      · exact hd3.2.ne_zero
    · rintro g (rfl | rfl | rfl)
      · exact hd1.2
      · exact hd2.2
      · exact hd3.2
    · rintro g (rfl | rfl | rfl) c hc q (rfl | rfl | rfl) hne hle <;>
        try exact absurd rfl hne
      · have hc' : c = Finsupp.single 0 1 := Finset.mem_singleton.1 (support_monomial_subset hc)
        rw [hd2.1, hc'] at hle; have h1 := hle 1; simp at h1
      · have hc' : c = Finsupp.single 0 1 := Finset.mem_singleton.1 (support_monomial_subset hc)
        rw [hd3.1, hc'] at hle; have h2 := hle 2; simp at h2
      · have hg2 : g₂ = monomial (Finsupp.single 1 1) 1 - monomial (Finsupp.single 2 2) 1 := by
          dsimp [g₂]; rw [X_pow_eq_monomial]; rfl
        rw [hg2] at hc; rw [hd1.1] at hle; have h0 := hle 0
        rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2 <;>
          simp [Finset.mem_singleton.1 (support_monomial_subset ‹_›)] at h0
      · have hg2 : g₂ = monomial (Finsupp.single 1 1) 1 - monomial (Finsupp.single 2 2) 1 := by
          dsimp [g₂]; rw [X_pow_eq_monomial]; rfl
        rw [hg2] at hc; rw [hd3.1] at hle; have h2 := hle 2
        rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2 <;>
          simp [Finset.mem_singleton.1 (support_monomial_subset ‹_›)] at h2
      · have hg3 : g₃ = monomial (Finsupp.single 2 4) 1 - monomial (Finsupp.single 2 1) 1 := by
          dsimp [g₃]; rw [X_pow_eq_monomial]; rfl
        rw [hg3] at hc; rw [hd1.1] at hle; have h0 := hle 0
        rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2 <;>
          simp [Finset.mem_singleton.1 (support_monomial_subset ‹_›)] at h0
      · have hg3 : g₃ = monomial (Finsupp.single 2 4) 1 - monomial (Finsupp.single 2 1) 1 := by
          dsimp [g₃]; rw [X_pow_eq_monomial]; rfl
        rw [hg3] at hc; rw [hd2.1] at hle; have h1 := hle 1
        rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2 <;>
          simp [Finset.mem_singleton.1 (support_monomial_subset ‹_›)] at h1
  have hmarkG : markedBasis m G =
      {(Finsupp.single 0 1, g₁), (Finsupp.single 1 1, g₂), (Finsupp.single 2 4, g₃)} := by
    ext ⟨d, p⟩
    simp only [mem_markedBasis_iff, G, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl, rfl⟩
      · exact Or.inl ⟨hd1.1, rfl⟩
      · exact Or.inr (Or.inl ⟨hd2.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨hd3.1, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, hd1.1⟩
      · exact ⟨Or.inr (Or.inl rfl), hd2.1⟩
      · exact ⟨Or.inr (Or.inr rfl), hd3.1⟩
  have hmem_fan : markedBasis m G ∈ restrictedGroebnerFan Z I := by
    refine ⟨⟨m, G, hG_red, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have h01 : i = 0 ∨ i = 1 := by simpa [Z] using hi
    rcases h01 with rfl | rfl
    · exact ⟨g₁, by rw [hmarkG]; exact Or.inl rfl⟩
    · exact ⟨g₂, by rw [hmarkG]; exact Or.inr (Or.inl rfl)⟩
  -- Every monomial order on the 1-element set `ComplVars Z` induces the same order
  let y₀ : ComplVars Z := ⟨2, by decide⟩
  have hy_eq : ∀ y : ComplVars Z, y = y₀ := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    fin_cases i
    · exfalso; exact hi (by decide)
    · exfalso; exact hi (by decide)
    · rfl
  have hord_unique : ∀ (μ₁ μ₂ : MonomialOrder (ComplVars Z)) (a b : ComplVars Z →₀ ℕ),
      a ≼[μ₁] b ↔ a ≼[μ₂] b := by
    have hchar : ∀ (μ : MonomialOrder (ComplVars Z)) (a b : ComplVars Z →₀ ℕ),
        a ≼[μ] b ↔ a y₀ ≤ b y₀ := by
      intro μ a b
      constructor
      · intro hle
        by_contra hnot
        have hlt_nat : b y₀ < a y₀ := Nat.lt_of_not_le hnot
        have hba : b ≤ a := fun y ↦ by rw [hy_eq y]; exact hlt_nat.le
        have hne : b ≠ a := fun h ↦ hlt_nat.ne (congrArg (· y₀) h)
        exact absurd (lt_of_le_of_ne (μ.toSyn_monotone hba) (μ.toSyn.injective.ne hne))
          (not_lt.2 hle)
      · intro hle
        exact μ.toSyn_monotone fun y ↦ by rw [hy_eq y]; exact hle
    intro μ₁ μ₂ a b
    rw [hchar μ₁, hchar μ₂]
  have hbij := theorem5_5_bijOn_gfanProj hIM ⟨markedBasis m G, hmem_fan⟩
  rw [← hmarkG]
  ext B
  rw [Set.mem_singleton_iff]
  refine ⟨fun hB ↦ ?_, fun h ↦ h ▸ hmem_fan⟩
  obtain ⟨μ₁, GY₁, hGY₁, hproj₁⟩ := hbij.mapsTo hB
  obtain ⟨μ₂, GY₂, hGY₂, hproj₂⟩ := hbij.mapsTo hmem_fan
  have hGY₂' : μ₁.IsReducedGroebnerBasis GY₂ (elimIdeal Z I) :=
    isReducedGroebnerBasis_of_le_iff (hord_unique μ₁ μ₂) hGY₂
  have hGY_eq : GY₁ = GY₂ := hGY₁.eq hGY₂'
  subst GY₂
  have hproj_eq : gfanProj Z ℚ B = gfanProj Z ℚ (markedBasis m G) := by
    rw [hproj₁, hproj₂, markedBasis_eq_of_le_iff (hord_unique μ₁ μ₂)]
  exact hbij.injOn hB hmem_fan hproj_eq

end Example5_2

end Papers.arxiv_2110_05385
