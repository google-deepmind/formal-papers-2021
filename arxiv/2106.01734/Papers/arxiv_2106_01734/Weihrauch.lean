module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bauer, "Instance reducibility and
   Weihrauch degrees", arXiv:2106.01734 (v5), https://arxiv.org/abs/2106.01734, DOI:
   https://doi.org/10.46298/lmcs-18(3:20)2022. Original paper copyright (c) 2022 Andrej Bauer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Weihrauch.Multifunction
public import Papers.arxiv_2106_01734.RealizabilityPred

/-!
# Extended and Ordinary Weihrauch Degrees in Realizability Models

This file formalizes Sections 3.4–3.5 of Andrej Bauer, *Instance reducibility and Weihrauch degrees*
(`arXiv:2106.01734v5`, `realizability.tex`), under standard Lean axioms:
* Section 3.4 (``): extended Weihrauch predicates `f : A → 𝒫(𝒫(A))`,
  their supports, extended Weihrauch reducibility `ExtWeihrauchLe` (`≤_W`), quotient poset
  `ExtWeihrauchDegree`, the preorder equivalence and degree `OrderIso` with instance reductions on
  assemblies (``), and modest and `¬¬`-dense extended
  Weihrauch predicates.
* Section 3.5 (``): ordinary Weihrauch predicates `U ⊆ A × A`, bridge
  to canonical `Weihrauch.Multifunction A A`, ordinary Weihrauch reducibility `OrdWeihrauchLe`
  (`≤_w`), quotient poset `OrdWeihrauchDegree`, the preorder equivalence between ordinary Weihrauch
  predicates and `¬¬`-dense modest extended Weihrauch predicates
  (``), order embedding of `OrdWeihrauchDegree` into
  `ExtWeihrauchDegree`, and binary sublattice (`⊓`, `⊔`) closure of `¬¬`-dense modest degrees.

## Main declarations

* `ExtWeihrauchPred`, `ExtWeihrauchPred.support`, `ExtWeihrauchLe`, `ExtWeihrauchEquiv`,
  `ExtWeihrauchDegree`: extended Weihrauch predicates, reducibility, and degrees.
* `AsmPred.toExtWeihrauch`, `ExtWeihrauchPred.toAsmPred`, `rzInstanceLe_iff_extWeihrauchLe`,
  `asmPredPreorderEquivExtWeihrauch`, `asmInstanceDegreeOrderIsoExtWeihrauch`,
  `ExtWeihrauchDegree.instHeytingAlgebra`: essential smallness of assembly instance degrees via
  extended Weihrauch degrees and transported Heyting algebra structure.
* `ExtWeihrauchPred.IsModest`, `ExtWeihrauchPred.IsNotNotDense`,
  `AsmPred.toExtWeihrauch_apply_of_realizes_of_isModest`: modest and `¬¬`-dense extended Weihrauch
  predicates and assembly transfers.
* `OrdWeihrauchPred`, `OrdWeihrauchPred.equivMultifunction`, `OrdWeihrauchLe`, `OrdWeihrauchEquiv`,
  `OrdWeihrauchDegree`, `OrdWeihrauchPred.toExtWeihrauch`, `ExtWeihrauchPred.toOrdWeihrauch`,
  `ordEquivDenseModestExt`, `ordPreorderEquivDenseModestExt`,
  `OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding`, `ExtWeihrauchDegree.range_ordEmbedding_inf`,
  `ExtWeihrauchDegree.range_ordEmbedding_sup`: ordinary Weihrauch degrees, `Weihrauch.Multifunction`
  bridge, equivalence with `¬¬`-dense modest extended Weihrauch predicates, and sublattice closure.

## Source correspondence

* Section 3.4 (`realizability.tex`, ``):
  - Definition 3.7 (``, lines 288–308): `ExtWeihrauchPred`,
    `ExtWeihrauchPred.support`, `ExtWeihrauchLe`, `extWeihrauchLe_iff_rzTruthImp`,
    `extWeihrauchLe_iff_dom`, `ExtWeihrauchEquiv`, `ExtWeihrauchDegree`.
  - Proposition 3.8 (``, lines 310–356):
    `AsmPred.toExtWeihrauch`, `ExtWeihrauchPred.toAsmPred`,
    `ExtWeihrauchPred.toExtWeihrauch_toAsmPred`, `AsmPred.toAsmPred_toExtWeihrauch_equiv`,
    `rzInstanceLe_iff_extWeihrauchLe`, `asmPredPreorderEquivExtWeihrauch`,
    `asmInstanceDegreeOrderIsoExtWeihrauch`.
  - Modest and `¬¬`-dense extended Weihrauch predicates (lines 359–370):
    `AsmPred.toExtWeihrauch_apply_of_realizes_of_isModest`,
    `AsmPred.toExtWeihrauch_apply_of_not_exists_realizes`, `ExtWeihrauchPred.IsModest`,
    `ExtWeihrauchPred.IsNotNotDense`.
* Section 3.5 (`realizability.tex`, ``):
  - Ordinary Weihrauch predicates and reductions (lines 377–388): `OrdWeihrauchPred`,
    `OrdWeihrauchPred.support`, `OrdWeihrauchPred.fiber`, `OrdWeihrauchPred.equivMultifunction`,
    `OrdWeihrauchLe`, `OrdWeihrauchEquiv`, `OrdWeihrauchDegree`.
  - Proposition 3.9 (``, lines 390–419) and sublattice closure:
    `OrdWeihrauchPred.toExtWeihrauch`, `ExtWeihrauchPred.toOrdWeihrauch`,
    `ExtWeihrauchPred.uniqueDenseFiber`, `ordEquivDenseModestExt`,
    `ordWeihrauchLe_iff_extWeihrauchLe`, `ordPreorderEquivDenseModestExt`,
    `OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding`, `ExtWeihrauchDegree.range_ordEmbedding_inf`,
    `ExtWeihrauchDegree.range_ordEmbedding_sup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

open Realizability PartialCombinatoryAlgebra

universe u v w

section HelperLemmas

variable {A : Type u} [PartialCombinatoryAlgebra A]

private abbrev sm := @Part.mem_some A

private lemma ev_app {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp a b) :
    c ∈ (PCATerm.app t₁ t₂).eval e := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma ev_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {e : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval e) (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp₂ f a b) :
    c ∈ (PCATerm.app (.app t₀ t₁) t₂).eval e :=
  let ⟨_, hm, hmc⟩ := mem_papp₂_iff.mp hc; ev_app (ev_app hf ha hm) hb hmc

private lemma mem_papp_of_etaExpand₂ {ℓ s f u w : A} (hf : f ∈ papp (etaExpand₂ ℓ) s)
    (hw : w ∈ papp₂ ℓ s u) : w ∈ papp f u := by
  have hm := mem_papp₂_etaExpand₂ hw; rwa [papp₂_def, Part.eq_some_iff.mpr hf, Part.bind_some] at hm

/-- Product of two modest assemblies is modest. -/
theorem isModest_prodAsm {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (hS : S.IsModest) (hT : T.IsModest) : (S.prodAsm T).IsModest := by
  rintro r ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨⟨a₁, ha₁, hx₁⟩, ⟨b₁, hb₁, hy₁⟩⟩ ⟨⟨a₂, ha₂, hx₂⟩, ⟨b₂, hb₂, hy₂⟩⟩
  obtain rfl : a₁ = a₂ := Part.mem_unique ha₁ ha₂
  obtain rfl : b₁ = b₂ := Part.mem_unique hb₁ hb₂
  exact Prod.ext (hS hx₁ hx₂) (hT hy₁ hy₂)

/-- Disjoint sum of two modest assemblies over a nontrivial PCA is modest. -/
theorem isModest_sumAsm [Nontrivial A] {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (hS : S.IsModest) (hT : T.IsModest) : (S.sumAsm T).IsModest := by
  rintro r (x₁ | y₁) (x₂ | y₂) h₁ h₂
  · rcases h₁ with ⟨_, a₁, ha₁, hx₁⟩; rcases h₂ with ⟨_, a₂, ha₂, hx₂⟩
    obtain rfl : a₁ = a₂ := Part.mem_unique ha₁ ha₂
    exact congrArg Sum.inl (hS hx₁ hx₂)
  · rcases h₁ with ⟨h0, _⟩; rcases h₂ with ⟨h1, _⟩
    have heq : (numeral 0 : A) = numeral 1 := Part.some_injective (h0.symm.trans h1)
    exact absurd (numeral_injective heq) (by omega)
  · rcases h₁ with ⟨h1, _⟩; rcases h₂ with ⟨h0, _⟩
    have heq : (numeral 1 : A) = numeral 0 := Part.some_injective (h1.symm.trans h0)
    exact absurd (numeral_injective heq) (by omega)
  · rcases h₁ with ⟨_, b₁, hb₁, hy₁⟩; rcases h₂ with ⟨_, b₂, hb₂, hy₂⟩
    obtain rfl : b₁ = b₂ := Part.mem_unique hb₁ hb₂
    exact congrArg Sum.inr (hT hy₁ hy₂)

end HelperLemmas

/-! ### Section 3.4: Extended Weihrauch predicates, reductions, and degrees -/

/-- An *extended Weihrauch predicate* over `A`, assigning a family of subsets `f r : Set (Set A)` to
each realizer `r : A`. -/
@[ext] structure ExtWeihrauchPred (A : Type u) : Type u where
  /-- Underlying map `A → Set (Set A)`. -/
  toFun : A → Set (Set A)

namespace ExtWeihrauchPred

variable {A : Type u}

/-- Coercion allowing `f : ExtWeihrauchPred A` to be applied directly to `r : A`. -/
instance instCoeFun : CoeFun (ExtWeihrauchPred A) (fun _ ↦ A → Set (Set A)) := ⟨toFun⟩

theorem mk_apply (f : A → Set (Set A)) (r : A) : (ExtWeihrauchPred.mk f) r = f r := rfl

/-- Canonical bijection between `ExtWeihrauchPred A` and `A → Set (Set A)`. -/
def equivFun (A : Type u) : ExtWeihrauchPred A ≃ (A → Set (Set A)) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Support `‖f‖ = { r : A | (f r).Nonempty }` of an extended Weihrauch predicate `f`. -/
@[expose] def support (f : ExtWeihrauchPred A) : Set A := { r : A | (f r).Nonempty }

theorem support_def (f : ExtWeihrauchPred A) : f.support = { r : A | (f r).Nonempty } := rfl

@[simp, grind =] theorem mem_support_iff {f : ExtWeihrauchPred A} {r : A} :
    r ∈ f.support ↔ (f r).Nonempty := Iff.rfl

/-- An extended Weihrauch predicate `f` is *modest* when `f r` has at most one element for every
`r : A`. -/
@[expose] def IsModest (f : ExtWeihrauchPred A) : Prop := ∀ r : A, (f r).Subsingleton

@[simp, grind =] theorem isModest_iff {f : ExtWeihrauchPred A} :
    f.IsModest ↔ ∀ r : A, (f r).Subsingleton := Iff.rfl

/-- An extended Weihrauch predicate `f` is *`¬¬`-dense* when `θ.Nonempty` holds for every `r : A`
and `θ ∈ f r`. -/
@[expose] def IsNotNotDense (f : ExtWeihrauchPred A) : Prop := ∀ (r : A), ∀ θ ∈ f r, θ.Nonempty

@[simp, grind =] theorem isNotNotDense_iff {f : ExtWeihrauchPred A} :
    f.IsNotNotDense ↔ ∀ (r : A), ∀ θ ∈ f r, θ.Nonempty := Iff.rfl

end ExtWeihrauchPred

section ExtendedReducibility

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Extended Weihrauch reducibility `f ≤_W g` relative to `A'`: there exist `ℓ₁, ℓ₂ ∈ A'` such that
for every `r ∈ f.support`, `ℓ₁ · r` is defined in `g.support` and every `θ ∈ f r` admits
`ξ ∈ g (ℓ₁ · r)` reduced to `θ` via `ℓ₂ · r`. -/
@[expose] def ExtWeihrauchLe (A' : ElementarySubPCA A) (f g : ExtWeihrauchPred A) : Prop :=
  ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ r ∈ f.support, ∃ t ∈ papp ℓ₁ r, t ∈ g.support ∧
    ∀ θ ∈ f r, ∃ ξ ∈ g t, ∀ s ∈ ξ, ∃ w ∈ papp₂ ℓ₂ r s, w ∈ θ

@[simp, grind =] theorem extWeihrauchLe_iff {f g : ExtWeihrauchPred A} :
    ExtWeihrauchLe A' f g ↔ ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ r ∈ f.support, ∃ t ∈ papp ℓ₁ r,
      t ∈ g.support ∧ ∀ θ ∈ f r, ∃ ξ ∈ g t, ∀ s ∈ ξ, ∃ w ∈ papp₂ ℓ₂ r s, w ∈ θ := Iff.rfl

/-- Equivalence of `ExtWeihrauchLe` with the `rzTruthImp` realizer formulation
`∃ q ∈ papp ℓ₂ r, q ∈ rzTruthImp ξ θ`. -/
theorem extWeihrauchLe_iff_rzTruthImp {f g : ExtWeihrauchPred A} :
    ExtWeihrauchLe A' f g ↔ ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ r ∈ f.support, ∃ t ∈ papp ℓ₁ r,
      t ∈ g.support ∧ ∀ θ ∈ f r, ∃ ξ ∈ g t, ∃ q ∈ papp ℓ₂ r, q ∈ rzTruthImp ξ θ := by
  constructor
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, etaExpand₂ ℓ₂, etaExpand₂_mem hℓ₂, fun r hr ↦ ?_⟩
    obtain ⟨t, ht, htg, hθ⟩ := h r hr
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ r)
    refine ⟨t, ht, htg, fun θ hθf ↦ ?_⟩
    obtain ⟨ξ, hξ, hback⟩ := hθ θ hθf
    exact ⟨ξ, hξ, q, hq, mem_rzTruthImp_iff.mpr fun s hs ↦
      let ⟨w, hw, hwθ⟩ := hback s hs; ⟨w, mem_papp_of_etaExpand₂ hq hw, hwθ⟩⟩
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun r hr ↦ ?_⟩
    obtain ⟨t, ht, htg, hθ⟩ := h r hr
    refine ⟨t, ht, htg, fun θ hθf ↦ ?_⟩
    obtain ⟨ξ, hξ, q, hq, hqimp⟩ := hθ θ hθf
    exact ⟨ξ, hξ, fun s hs ↦
      let ⟨w, hw, hwθ⟩ := mem_rzTruthImp_iff.mp hqimp s hs
      ⟨w, mem_papp₂_iff.mpr ⟨q, hq, hw⟩, hwθ⟩⟩

/-- Equivalence of `ExtWeihrauchLe` with explicit `Part.Dom` definedness clauses. -/
theorem extWeihrauchLe_iff_dom {f g : ExtWeihrauchPred A} :
    ExtWeihrauchLe A' f g ↔ ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ r ∈ f.support,
      ∃ hdom : (papp ℓ₁ r).Dom, (papp ℓ₁ r).get hdom ∈ g.support ∧
        ∀ θ ∈ f r, ∃ ξ ∈ g ((papp ℓ₁ r).get hdom),
          ∀ s ∈ ξ, ∃ hs : (papp₂ ℓ₂ r s).Dom, (papp₂ ℓ₂ r s).get hs ∈ θ := by
  constructor
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun r hr ↦ ?_⟩
    obtain ⟨t, ht, htg, hθ⟩ := h r hr
    let hdom : (papp ℓ₁ r).Dom := Part.dom_iff_mem.mpr ⟨t, ht⟩
    have hget : (papp ℓ₁ r).get hdom = t := Part.get_eq_of_mem ht hdom
    refine ⟨hdom, hget ▸ htg, fun θ hθf ↦ ?_⟩
    rw [hget]
    obtain ⟨ξ, hξ, hb⟩ := hθ θ hθf
    refine ⟨ξ, hξ, fun s hs ↦ ?_⟩
    obtain ⟨w, hw, hwθ⟩ := hb s hs
    let hsd : (papp₂ ℓ₂ r s).Dom := Part.dom_iff_mem.mpr ⟨w, hw⟩
    exact ⟨hsd, (Part.get_eq_of_mem hw hsd).symm ▸ hwθ⟩
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun r hr ↦ ?_⟩
    obtain ⟨hdom, htg, hθ⟩ := h r hr
    exact ⟨(papp ℓ₁ r).get hdom, Part.get_mem hdom, htg, fun θ hθf ↦
      let ⟨ξ, hξ, hb⟩ := hθ θ hθf
      ⟨ξ, hξ, fun s hs ↦ let ⟨hsd, hwθ⟩ := hb s hs; ⟨_, Part.get_mem hsd, hwθ⟩⟩⟩

/-- Reflexivity of `ExtWeihrauchLe A'`. -/
theorem ExtWeihrauchLe.refl (A' : ElementarySubPCA A) (f : ExtWeihrauchPred A) :
    ExtWeihrauchLe A' f f :=
  ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun r hr ↦
    ⟨r, by simp, hr, fun θ hθ ↦ ⟨θ, hθ, fun s hs ↦ ⟨s, by simp, hs⟩⟩⟩⟩

/-- Transitivity of `ExtWeihrauchLe A'`. -/
theorem ExtWeihrauchLe.trans {f g h : ExtWeihrauchPred A}
    (hfg : ExtWeihrauchLe A' f g) (hgh : ExtWeihrauchLe A' g h) : ExtWeihrauchLe A' f h := by
  rcases hfg with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h₁⟩; rcases hgh with ⟨m₁, hm₁, m₂, hm₂, h₂⟩
  refine ⟨bCombApp₂ m₁ ℓ₁, bCombApp₂_mem hm₁ hℓ₁,
    abst₂ (.app (.app (.const ℓ₂) (.var 0))
      (.app (.app (.const m₂) (.app (.const ℓ₁) (.var 0))) (.var 1))),
    abst₂_mem ⟨⟨hℓ₂, trivial⟩, ⟨hm₂, hℓ₁, trivial⟩, trivial⟩, fun r hr ↦ ?_⟩
  obtain ⟨t, ht, htg, hθ⟩ := h₁ r hr
  obtain ⟨u, hu, huh, hξ⟩ := h₂ t htg
  refine ⟨u, mem_papp_bCombApp₂ ht hu, huh, fun θ hθf ↦ ?_⟩
  obtain ⟨ξ, hξg, hb₁⟩ := hθ θ hθf
  obtain ⟨ζ, hζh, hb₂⟩ := hξ ξ hξg
  refine ⟨ζ, hζh, fun s hs ↦ ?_⟩
  obtain ⟨p, hp, hpξ⟩ := hb₂ s hs
  obtain ⟨w, hw, hwθ⟩ := hb₁ p hpξ
  exact ⟨w, mem_papp₂_abst₂
    (ev_app₂ (sm ℓ₂) (sm r) (ev_app₂ (sm m₂) (ev_app (sm ℓ₁) (sm r) ht) (sm s) hp) hw), hwθ⟩

/-- Enlarging `A₁' ≤ A₂'` preserves `ExtWeihrauchLe`. -/
theorem ExtWeihrauchLe.mono_subPCA {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {f g : ExtWeihrauchPred A} (h : ExtWeihrauchLe A₁' f g) : ExtWeihrauchLe A₂' f g :=
  let ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hred⟩ := h; ⟨ℓ₁, hA hℓ₁, ℓ₂, hA hℓ₂, hred⟩

/-- Downward closure of `ExtWeihrauchPred.IsNotNotDense` along `ExtWeihrauchLe A'`. -/
theorem ExtWeihrauchLe.isNotNotDense {f g : ExtWeihrauchPred A}
    (hfg : ExtWeihrauchLe A' f g) (hg : g.IsNotNotDense) : f.IsNotNotDense := by
  rintro r θ hθ
  rcases hfg with ⟨_, _, _, _, h⟩
  obtain ⟨t, _, _, hback⟩ := h r ⟨θ, hθ⟩
  obtain ⟨ξ, hξ, hs⟩ := hback θ hθ
  obtain ⟨s, hsξ⟩ := hg t ξ hξ
  obtain ⟨w, _, hw⟩ := hs s hsξ
  exact ⟨w, hw⟩

/-- Mutual extended Weihrauch reducibility `f ≡_W g` relative to `A'`. -/
@[expose] def ExtWeihrauchEquiv (A' : ElementarySubPCA A) (f g : ExtWeihrauchPred A) : Prop :=
  ExtWeihrauchLe A' f g ∧ ExtWeihrauchLe A' g f

@[simp, grind =] theorem extWeihrauchEquiv_iff {f g : ExtWeihrauchPred A} :
    ExtWeihrauchEquiv A' f g ↔ ExtWeihrauchLe A' f g ∧ ExtWeihrauchLe A' g f := Iff.rfl

/-- Reflexivity of `ExtWeihrauchEquiv A'`. -/
theorem ExtWeihrauchEquiv.refl (A' : ElementarySubPCA A) (f : ExtWeihrauchPred A) :
    ExtWeihrauchEquiv A' f f := ⟨.refl A' f, .refl A' f⟩

/-- Symmetry of `ExtWeihrauchEquiv A'`. -/
theorem ExtWeihrauchEquiv.symm {f g : ExtWeihrauchPred A} (h : ExtWeihrauchEquiv A' f g) :
    ExtWeihrauchEquiv A' g f := ⟨h.2, h.1⟩

/-- Transitivity of `ExtWeihrauchEquiv A'`. -/
theorem ExtWeihrauchEquiv.trans {f g h : ExtWeihrauchPred A}
    (hfg : ExtWeihrauchEquiv A' f g) (hgh : ExtWeihrauchEquiv A' g h) :
    ExtWeihrauchEquiv A' f h := ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- Setoid of extended Weihrauch predicates modulo `ExtWeihrauchEquiv A'`. -/
@[expose] def extWeihrauchSetoid (A' : ElementarySubPCA A) : Setoid (ExtWeihrauchPred A) where
  r := ExtWeihrauchEquiv A'
  iseqv := ⟨ExtWeihrauchEquiv.refl A', ExtWeihrauchEquiv.symm, ExtWeihrauchEquiv.trans⟩

end ExtendedReducibility

/-- Quotient poset of *extended Weihrauch degrees* over `(A, A')`. -/
@[expose] def ExtWeihrauchDegree {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type u := Quotient (extWeihrauchSetoid A')

namespace ExtWeihrauchDegree

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Equivalence class of `f : ExtWeihrauchPred A` in `ExtWeihrauchDegree A'`. -/
@[expose] def mk (f : ExtWeihrauchPred A) : ExtWeihrauchDegree A' :=
  Quotient.mk (extWeihrauchSetoid A') f

@[simp, grind =] theorem mk_eq_mk_iff {f g : ExtWeihrauchPred A} :
    mk (A' := A') f = mk (A' := A') g ↔ ExtWeihrauchEquiv A' f g :=
  Quotient.eq (r := extWeihrauchSetoid A')

/-- Quotient induction principle for `ExtWeihrauchDegree A'`. -/
@[elab_as_elim] theorem ind {motive : ExtWeihrauchDegree A' → Prop}
    (h : ∀ f : ExtWeihrauchPred A, motive (mk f)) (d : ExtWeihrauchDegree A') : motive d :=
  Quotient.ind h d

/-- Partial order on `ExtWeihrauchDegree A'` induced by `ExtWeihrauchLe A'`. -/
instance instPartialOrder : PartialOrder (ExtWeihrauchDegree A') where
  le := Quotient.lift₂ (ExtWeihrauchLe A') fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl := ind (ExtWeihrauchLe.refl A')
  le_trans d₁ d₂ d₃ := Quotient.inductionOn₃ d₁ d₂ d₃ fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm d₁ d₂ := Quotient.inductionOn₂ d₁ d₂ fun _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr ⟨h₁, h₂⟩

@[simp, grind =] theorem mk_le_mk_iff {f g : ExtWeihrauchPred A} :
    mk (A' := A') f ≤ mk (A' := A') g ↔ ExtWeihrauchLe A' f g := Iff.rfl

/-- `¬¬`-density lifted to `ExtWeihrauchDegree A'`. -/
@[expose] def IsNotNotDense (d : ExtWeihrauchDegree A') : Prop :=
  Quotient.lift ExtWeihrauchPred.IsNotNotDense
    (fun (f g : ExtWeihrauchPred A) (h : ExtWeihrauchEquiv A' f g) ↦
      propext ⟨fun hf ↦ h.2.isNotNotDense hf, fun hg ↦ h.1.isNotNotDense hg⟩) d

@[simp, grind =] theorem isNotNotDense_mk {f : ExtWeihrauchPred A} :
    IsNotNotDense (mk (A' := A') f) ↔ f.IsNotNotDense := Iff.rfl

end ExtWeihrauchDegree

/-! ### Equivalence with instance reductions in assemblies -/

section EquivalenceWithAssemblies

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Extended Weihrauch predicate `f_{(φ, S)}` associated to `P : AsmPred.{u, v} A`, mapping `r : A`
to `{ θ : Set A | ∃ x : P.asm.carrier, P.asm.Realizes r x ∧ θ = P.pred x }`. -/
@[expose] def AsmPred.toExtWeihrauch (P : AsmPred.{u, v} A) : ExtWeihrauchPred A :=
  ⟨fun r ↦ { θ : Set A | ∃ x : P.asm.carrier, P.asm.Realizes r x ∧ θ = P.pred x }⟩

@[simp, grind =] theorem AsmPred.mem_toExtWeihrauch_iff {P : AsmPred.{u, v} A} {r : A}
    {θ : Set A} :
    θ ∈ P.toExtWeihrauch r ↔ ∃ x : P.asm.carrier, P.asm.Realizes r x ∧ θ = P.pred x := Iff.rfl

@[grind =] theorem AsmPred.mem_support_toExtWeihrauch_iff {P : AsmPred.{u, v} A} {r : A} :
    r ∈ P.toExtWeihrauch.support ↔ ∃ x : P.asm.carrier, P.asm.Realizes r x :=
  ⟨fun ⟨_, x, hrx, _⟩ ↦ ⟨x, hrx⟩, fun ⟨x, hrx⟩ ↦ ⟨P.pred x, x, hrx, rfl⟩⟩

/-- Monotonicity of `AsmPred.toExtWeihrauch`: `RzInstanceLe` witnesses `ExtWeihrauchLe` with the
same combinators `ℓ₁, ℓ₂`. -/
theorem AsmPred.toExtWeihrauch_mono {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    (h : RzInstanceLe A' P Q) : ExtWeihrauchLe A' P.toExtWeihrauch Q.toExtWeihrauch := by
  rcases h with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hred⟩
  refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun r hr ↦ ?_⟩
  obtain ⟨x₀, hrx₀⟩ := AsmPred.mem_support_toExtWeihrauch_iff.mp hr
  obtain ⟨y₀, ⟨t, ht, hty₀⟩, _⟩ := hred x₀ r hrx₀
  refine ⟨t, ht, AsmPred.mem_support_toExtWeihrauch_iff.mpr ⟨y₀, hty₀⟩, ?_⟩
  rintro _ ⟨x, hrx, rfl⟩
  obtain ⟨y, ⟨t', ht', hty⟩, hback⟩ := hred x r hrx
  obtain rfl : t' = t := Part.mem_unique ht' ht
  exact ⟨Q.pred y, ⟨y, hty, rfl⟩, hback⟩

/-- Partitioned assembly `S_f` associated to `f : ExtWeihrauchPred A`, with carrier
`{ (r, θ) : A × Set A // θ ∈ f r }` and `s ⊩ (r, θ) ↔ s = r`. -/
@[expose] def ExtWeihrauchPred.toAsm (f : ExtWeihrauchPred A) : Assembly.{u, u} A where
  carrier := { p : A × Set A // p.2 ∈ f p.1 }
  Realizes s p := s = p.1.1
  exists_realizer p := ⟨p.1.1, rfl⟩

/-- `f.toAsm` is always a partitioned assembly. -/
theorem ExtWeihrauchPred.isPartitioned_toAsm (f : ExtWeihrauchPred A) : f.toAsm.IsPartitioned :=
  fun _ _ _ hr hs ↦ hr.trans hs.symm

/-- Bundled realizability predicate `(S_f, φ_f)` associated to `f : ExtWeihrauchPred A`. -/
@[expose] def ExtWeihrauchPred.toAsmPred (f : ExtWeihrauchPred A) : AsmPred.{u, u} A :=
  ⟨f.toAsm, ⟨fun p ↦ p.1.2⟩⟩

@[simp, grind =] theorem ExtWeihrauchPred.toAsmPred_apply (f : ExtWeihrauchPred A)
    (p : f.toAsm.carrier) : f.toAsmPred p = p.1.2 := rfl

/-- Monotonicity of `ExtWeihrauchPred.toAsmPred`: `ExtWeihrauchLe` witnesses `RzInstanceLe` with the
same combinators `ℓ₁, ℓ₂`. -/
theorem ExtWeihrauchPred.toAsmPred_mono {f g : ExtWeihrauchPred A}
    (h : ExtWeihrauchLe A' f g) : RzInstanceLe A' f.toAsmPred g.toAsmPred := by
  rcases h with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hred⟩
  refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, ?_⟩
  rintro ⟨⟨r, θ⟩, hθ⟩ s hs
  change s = r at hs; subst hs
  obtain ⟨t, ht, _, hθg⟩ := hred s ⟨θ, hθ⟩
  obtain ⟨ξ, hξ, hback⟩ := hθg θ hθ
  exact ⟨⟨(t, ξ), hξ⟩, ⟨t, ht, rfl⟩, hback⟩

/-- Exact left-inverse identity `(f.toAsmPred).toExtWeihrauch = f` for every `f`. -/
@[simp, grind =] theorem ExtWeihrauchPred.toExtWeihrauch_toAsmPred (f : ExtWeihrauchPred A) :
    f.toAsmPred.toExtWeihrauch = f := by
  ext r θ
  exact ⟨fun ⟨⟨⟨_, _⟩, hmem⟩, rfl, rfl⟩ ↦ hmem, fun hmem ↦ ⟨⟨(r, θ), hmem⟩, rfl, rfl⟩⟩

/-- Mutual instance reducibility `((P.toExtWeihrauch).toAsmPred) ≡_I P` for any
`P : AsmPred.{u, v} A`, witnessed in both directions by `ℓ₁ = iComb` and `ℓ₂ = falseComb`. -/
theorem AsmPred.toAsmPred_toExtWeihrauch_equiv (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) :
    RzInstanceEquiv A' P.toExtWeihrauch.toAsmPred P := by
  refine ⟨⟨iComb, iComb_mem A', falseComb, falseComb_mem A', ?_⟩,
    ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', ?_⟩⟩
  · rintro ⟨⟨r, θ⟩, ⟨x, hrx, hθ⟩⟩ s hs
    change s = r at hs; dsimp at hθ; subst hs
    exact ⟨x, ⟨s, by simp, hrx⟩, fun p hp ↦ ⟨p, by simp, by change p ∈ θ; rw [hθ]; exact hp⟩⟩
  · intro x r hrx
    exact ⟨⟨(r, P.pred x), ⟨x, hrx, rfl⟩⟩, ⟨r, by simp, rfl⟩, fun p hp ↦ ⟨p, by simp, hp⟩⟩

/-- Across arbitrary carrier universes `v` and `w`, `RzInstanceLe A' P Q` is equivalent to
`ExtWeihrauchLe A' P.toExtWeihrauch Q.toExtWeihrauch`. -/
@[grind =] theorem rzInstanceLe_iff_extWeihrauchLe
    {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RzInstanceLe A' P Q ↔ ExtWeihrauchLe A' P.toExtWeihrauch Q.toExtWeihrauch :=
  ⟨AsmPred.toExtWeihrauch_mono, fun h ↦
    (P.toAsmPred_toExtWeihrauch_equiv A').2.trans
      ((ExtWeihrauchPred.toAsmPred_mono h).trans (Q.toAsmPred_toExtWeihrauch_equiv A').1)⟩

/-- Wrapper equipping `AsmPred.{u, v} A` with `Preorder` from `RzInstanceLe A'`. -/
structure AsmPredCarrier (A' : ElementarySubPCA A) : Type (max u (v + 1)) where
  /-- Underlying bundled realizability predicate. -/
  ofPred ::
  /-- Extract the underlying `AsmPred`. -/
  toPred : AsmPred.{u, v} A

/-- Preorder instance on `AsmPredCarrier A'` induced by `RzInstanceLe A'`. -/
instance instPreorderAsmPredCarrier : Preorder (AsmPredCarrier.{u, v} A') where
  le P Q := RzInstanceLe A' P.toPred Q.toPred
  le_refl P := RzInstanceLe.refl A' P.toPred
  le_trans _ _ _ := RzInstanceLe.trans

/-- Wrapper equipping `ExtWeihrauchPred A` with `Preorder` from `ExtWeihrauchLe A'`. -/
structure ExtWeihrauchCarrier (A' : ElementarySubPCA A) : Type u where
  /-- Underlying extended Weihrauch predicate. -/
  ofPred ::
  /-- Extract the underlying `ExtWeihrauchPred`. -/
  toPred : ExtWeihrauchPred A

/-- Preorder instance on `ExtWeihrauchCarrier A'` induced by `ExtWeihrauchLe A'`. -/
instance instPreorderExtWeihrauchCarrier : Preorder (ExtWeihrauchCarrier A') where
  le f g := ExtWeihrauchLe A' f.toPred g.toPred
  le_refl f := ExtWeihrauchLe.refl A' f.toPred
  le_trans _ _ _ := ExtWeihrauchLe.trans

/-- Equivalence of preorders between instance reductions in `Asm(A, A')`
(`AsmPredCarrier.{u, u} A'`) and extended Weihrauch reductions (`ExtWeihrauchCarrier A'`). -/
def asmPredPreorderEquivExtWeihrauch (A' : ElementarySubPCA A) :
    PreorderEquiv (AsmPredCarrier.{u, u} A') (ExtWeihrauchCarrier A') where
  toFun P := ⟨P.toPred.toExtWeihrauch⟩
  invFun f := ⟨f.toPred.toAsmPred⟩
  monotone_toFun _ _ := AsmPred.toExtWeihrauch_mono
  monotone_invFun _ _ := ExtWeihrauchPred.toAsmPred_mono
  left_inv P := P.toPred.toAsmPred_toExtWeihrauch_equiv A'
  right_inv f := by
    change ExtWeihrauchLe A' f.toPred.toAsmPred.toExtWeihrauch f.toPred ∧
      ExtWeihrauchLe A' f.toPred f.toPred.toAsmPred.toExtWeihrauch
    rw [ExtWeihrauchPred.toExtWeihrauch_toAsmPred]
    exact ⟨.refl A' _, .refl A' _⟩

/-- Order isomorphism `AsmInstanceDegree.{u, max u v} A' ≃o ExtWeihrauchDegree A'` witnessing
essential smallness of assembly instance degrees across every universe `max u v`. -/
def asmInstanceDegreeOrderIsoExtWeihrauch (A' : ElementarySubPCA A) :
    AsmInstanceDegree.{u, max u v} A' ≃o ExtWeihrauchDegree A' where
  toFun := Quotient.lift (fun P : AsmPred.{u, max u v} A ↦ ExtWeihrauchDegree.mk P.toExtWeihrauch)
    fun _ _ h ↦ ExtWeihrauchDegree.mk_eq_mk_iff.mpr
      ⟨AsmPred.toExtWeihrauch_mono h.1, AsmPred.toExtWeihrauch_mono h.2⟩
  invFun := Quotient.lift
    (fun f : ExtWeihrauchPred A ↦ AsmInstanceDegree.mk
      ⟨⟨ULift.{v} f.toAsm.carrier, fun s p ↦ f.toAsm.Realizes s p.down,
        fun p ↦ f.toAsm.exists_realizer p.down⟩, ⟨fun p ↦ f.toAsmPred p.down⟩⟩)
    fun f g h ↦ AsmInstanceDegree.mk_eq_mk_iff.mpr <| by
      have hf : RzInstanceEquiv A'
          ⟨⟨ULift.{v} f.toAsm.carrier, fun s p ↦ f.toAsm.Realizes s p.down,
            fun p ↦ f.toAsm.exists_realizer p.down⟩, ⟨fun p ↦ f.toAsmPred p.down⟩⟩
          f.toAsmPred :=
        ⟨⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
            fun p s hs ↦ ⟨p.down, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩,
         ⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
            fun p s hs ↦ ⟨⟨p⟩, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩⟩
      have hg : RzInstanceEquiv A'
          ⟨⟨ULift.{v} g.toAsm.carrier, fun s p ↦ g.toAsm.Realizes s p.down,
            fun p ↦ g.toAsm.exists_realizer p.down⟩, ⟨fun p ↦ g.toAsmPred p.down⟩⟩
          g.toAsmPred :=
        ⟨⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
            fun p s hs ↦ ⟨p.down, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩,
         ⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
            fun p s hs ↦ ⟨⟨p⟩, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩⟩
      exact hf.trans ⟨(ExtWeihrauchPred.toAsmPred_mono h.1).trans hg.2,
        (hg.1.trans (ExtWeihrauchPred.toAsmPred_mono h.2))⟩
  left_inv := AsmInstanceDegree.ind fun P ↦ AsmInstanceDegree.mk_eq_mk_iff.mpr <| by
    refine RzInstanceEquiv.trans ?_ (P.toAsmPred_toExtWeihrauch_equiv A')
    exact ⟨⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
        fun p s hs ↦ ⟨p.down, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩,
     ⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
        fun p s hs ↦ ⟨⟨p⟩, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩⟩
  right_inv := ExtWeihrauchDegree.ind fun f ↦ ExtWeihrauchDegree.mk_eq_mk_iff.mpr <| by
    have heq : (AsmPred.mk
        ⟨ULift.{v} f.toAsm.carrier, fun s p ↦ f.toAsm.Realizes s p.down,
          fun p ↦ f.toAsm.exists_realizer p.down⟩
        ⟨fun p ↦ f.toAsmPred p.down⟩).toExtWeihrauch = f := by
      ext r θ
      exact ⟨fun ⟨⟨⟨⟨_, _⟩, hmem⟩⟩, rfl, rfl⟩ ↦ hmem, fun hmem ↦ ⟨⟨⟨(r, θ), hmem⟩⟩, rfl, rfl⟩⟩
    rw [heq]; exact .refl A' f
  map_rel_iff' := @fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun _ _ ↦
    rzInstanceLe_iff_extWeihrauchLe.symm

@[simp, grind =] theorem asmInstanceDegreeOrderIsoExtWeihrauch_apply_mk
    (P : AsmPred.{u, max u v} A) :
    asmInstanceDegreeOrderIsoExtWeihrauch A' (AsmInstanceDegree.mk P) =
      ExtWeihrauchDegree.mk P.toExtWeihrauch := by rfl

@[simp, grind =] theorem asmInstanceDegreeOrderIsoExtWeihrauch_symm_apply_u
    (f : ExtWeihrauchPred A) :
    (asmInstanceDegreeOrderIsoExtWeihrauch.{u, u} A').symm (ExtWeihrauchDegree.mk f) =
      AsmInstanceDegree.mk f.toAsmPred :=
  AsmInstanceDegree.mk_eq_mk_iff.mpr
    ⟨⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
        fun p s hs ↦ ⟨p.down, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩,
     ⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
        fun p s hs ↦ ⟨⟨p⟩, ⟨s, by simp, hs⟩, fun q hq ↦ ⟨q, by simp, hq⟩⟩⟩⟩

/-- Order isomorphism `ExtWeihrauchDegree A' ≃o AsmInstanceDegree.{u, u} A'`. -/
def extWeihrauchOrderIsoAsmInstanceDegree (A' : ElementarySubPCA A) :
    ExtWeihrauchDegree A' ≃o AsmInstanceDegree.{u, u} A' :=
  (asmInstanceDegreeOrderIsoExtWeihrauch.{u, u} A').symm

/-- Over a modest assembly `P.asm`, `P.toExtWeihrauch r` equals `{P x}` whenever `r` realizes
`x`. -/
theorem AsmPred.toExtWeihrauch_apply_of_realizes_of_isModest {P : AsmPred.{u, v} A}
    (hmod : P.asm.IsModest) {r : A} {x : P.asm.carrier} (hrx : P.asm.Realizes r x) :
    P.toExtWeihrauch r = {P.pred x} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hry, hθ⟩ ↦ Set.mem_singleton_iff.mpr (hmod hry hrx ▸ hθ),
    fun hθ ↦ ⟨x, hrx, Set.mem_singleton_iff.mp hθ⟩⟩

/-- When `r` realizes no element of `P.asm`, `P.toExtWeihrauch r = ∅`. -/
theorem AsmPred.toExtWeihrauch_apply_of_not_exists_realizes {P : AsmPred.{u, v} A} {r : A}
    (hn : ¬ ∃ x : P.asm.carrier, P.asm.Realizes r x) : P.toExtWeihrauch r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hrx, _⟩ ↦ hn ⟨x, hrx⟩

/-- Every realizability predicate on a modest assembly maps to a modest extended Weihrauch
predicate. -/
theorem AsmPred.isModest_toExtWeihrauch {P : AsmPred.{u, v} A} (hmod : P.asm.IsModest) :
    P.toExtWeihrauch.IsModest :=
  fun _ _ ⟨_, hx, hθ₁⟩ _ ⟨_, hy, hθ₂⟩ ↦ hθ₁.trans (hmod hx hy ▸ hθ₂.symm)

/-- `f.toAsm` is a modest assembly if and only if `f` is a modest extended Weihrauch predicate. -/
@[grind =] theorem ExtWeihrauchPred.isModest_toAsm_iff {f : ExtWeihrauchPred A} :
    f.toAsm.IsModest ↔ f.IsModest :=
  ⟨fun h r θ₁ h₁ θ₂ h₂ ↦ congrArg (fun p : f.toAsm.carrier ↦ p.1.2)
      (h (r := r) (x := ⟨(r, θ₁), h₁⟩) (y := ⟨(r, θ₂), h₂⟩) rfl rfl),
   fun h _ ⟨⟨_, θ₁⟩, h₁⟩ ⟨⟨_, θ₂⟩, h₂⟩ hr₁ hr₂ ↦ by
      subst hr₁; cases hr₂
      exact Subtype.ext (Prod.ext rfl (h _ h₁ h₂))⟩

/-- `P.toExtWeihrauch` is `¬¬`-dense iff `P` is `¬¬`-dense relative to `A'`. -/
theorem AsmPred.isNotNotDense_toExtWeihrauch_iff (A' : ElementarySubPCA A) {P : AsmPred.{u, v} A} :
    P.toExtWeihrauch.IsNotNotDense ↔ P.IsNotNotDense A' := by
  rw [ExtWeihrauchPred.isNotNotDense_iff, AsmPred.isNotNotDense_iff_forall_nonempty]
  exact ⟨fun h x ↦ let ⟨r, hrx⟩ := P.asm.exists_realizer x; h r (P.pred x) ⟨x, hrx, rfl⟩,
    fun h _ _ ⟨x, _, hθ⟩ ↦ hθ ▸ h x⟩

/-- `f.toAsmPred` is `¬¬`-dense relative to `A'` iff `f` is `¬¬`-dense. -/
@[grind =] theorem ExtWeihrauchPred.isNotNotDense_toAsmPred_iff {f : ExtWeihrauchPred A} :
    f.toAsmPred.IsNotNotDense A' ↔ f.IsNotNotDense := by
  rw [AsmPred.isNotNotDense_iff_forall_nonempty, ExtWeihrauchPred.isNotNotDense_iff]
  exact ⟨fun h r θ hθ ↦ h ⟨(r, θ), hθ⟩, fun h ⟨⟨r, θ⟩, hθ⟩ ↦ h r θ hθ⟩

end EquivalenceWithAssemblies

namespace ExtWeihrauchDegree

section HeytingAlgebra

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Canonical `HeytingAlgebra` instance on `ExtWeihrauchDegree A'`, transported along
`extWeihrauchOrderIsoAsmInstanceDegree A'` from `AsmInstanceDegree.{u, u} A'`. -/
instance instHeytingAlgebra : HeytingAlgebra (ExtWeihrauchDegree A') where
  bot := (extWeihrauchOrderIsoAsmInstanceDegree A').symm ⊥
  top := (extWeihrauchOrderIsoAsmInstanceDegree A').symm ⊤
  sup a b := (extWeihrauchOrderIsoAsmInstanceDegree A').symm
    (extWeihrauchOrderIsoAsmInstanceDegree A' a ⊔ extWeihrauchOrderIsoAsmInstanceDegree A' b)
  inf a b := (extWeihrauchOrderIsoAsmInstanceDegree A').symm
    (extWeihrauchOrderIsoAsmInstanceDegree A' a ⊓ extWeihrauchOrderIsoAsmInstanceDegree A' b)
  himp a b := (extWeihrauchOrderIsoAsmInstanceDegree A').symm
    (extWeihrauchOrderIsoAsmInstanceDegree A' a ⇨ extWeihrauchOrderIsoAsmInstanceDegree A' b)
  compl a := (extWeihrauchOrderIsoAsmInstanceDegree A').symm
    (extWeihrauchOrderIsoAsmInstanceDegree A' a)ᶜ
  bot_le _ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by simp)
  le_top _ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by simp)
  le_sup_left _ _ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by simp)
  le_sup_right _ _ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by simp)
  sup_le _ _ _ h₁ h₂ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by
    simp [(extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mpr h₁,
      (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mpr h₂])
  inf_le_left _ _ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by simp)
  inf_le_right _ _ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by simp)
  le_inf _ _ _ h₁ h₂ := (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mp (by
    simp [(extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mpr h₁,
      (extWeihrauchOrderIsoAsmInstanceDegree A').map_rel_iff.mpr h₂])
  le_himp_iff a b c := by
    let e := extWeihrauchOrderIsoAsmInstanceDegree A'
    change a ≤ e.symm (e b ⇨ e c) ↔ e.symm (e a ⊓ e b) ≤ c
    rw [e.le_symm_apply, e.symm_apply_le, le_himp_iff]
  himp_bot _ := by simp [himp_bot]

/-- Nontriviality `(⊥ : ExtWeihrauchDegree A') ≠ ⊤` of extended Weihrauch degrees. -/
instance instNontrivial : Nontrivial (ExtWeihrauchDegree A') :=
  ⟨⟨⊥, ⊤, fun h ↦ AsmInstanceDegree.bot_lt_top.ne
    ((asmInstanceDegreeOrderIsoExtWeihrauch.{u, u} A').injective (by
      have h' := congrArg (extWeihrauchOrderIsoAsmInstanceDegree A') h
      simp [extWeihrauchOrderIsoAsmInstanceDegree] at h'))⟩⟩

end HeytingAlgebra

end ExtWeihrauchDegree

/-! ### Section 3.5: Ordinary Weihrauch degrees and sublattice embedding -/

/-- An *(ordinary) Weihrauch predicate* over `A`, given by a binary relation `U ⊆ A × A`. -/
@[ext] structure OrdWeihrauchPred (A : Type u) : Type u where
  /-- Underlying relation `Set (A × A)`. -/
  rel : Set (A × A)

section OrdWeihrauchPure

variable {A : Type u}

namespace OrdWeihrauchPred

/-- Support `‖U‖ = { r : A | ∃ s : A, (r, s) ∈ U.rel }` of an ordinary Weihrauch predicate. -/
@[expose] def support (U : OrdWeihrauchPred A) : Set A := { r : A | ∃ s : A, (r, s) ∈ U.rel }

@[simp, grind =] theorem mem_support_iff {U : OrdWeihrauchPred A} {r : A} :
    r ∈ U.support ↔ ∃ s : A, (r, s) ∈ U.rel := Iff.rfl

/-- Multi-valued fiber `U[r] = { s : A | (r, s) ∈ U.rel }`. -/
@[expose] def fiber (U : OrdWeihrauchPred A) (r : A) : Set A := { s : A | (r, s) ∈ U.rel }

@[simp, grind =] theorem mem_fiber_iff {U : OrdWeihrauchPred A} {r s : A} :
    s ∈ U.fiber r ↔ (r, s) ∈ U.rel := Iff.rfl

@[simp, grind =] theorem fiber_nonempty_iff {U : OrdWeihrauchPred A} {r : A} :
    (U.fiber r).Nonempty ↔ r ∈ U.support := Iff.rfl

/-- Canonical equivalence between `OrdWeihrauchPred A` and `Weihrauch.Multifunction A A`,
sending `U` to `r ↦ U[r]` with `dom = U.support`. -/
def equivMultifunction (A : Type u) : OrdWeihrauchPred A ≃ Weihrauch.Multifunction A A where
  toFun U := ⟨U.fiber⟩
  invFun M := ⟨{ p : A × A | p.2 ∈ M p.1 }⟩
  left_inv U := by ext ⟨r, s⟩; rfl
  right_inv M := by ext r s; rfl

@[simp, grind =] theorem equivMultifunction_apply (U : OrdWeihrauchPred A) (r : A) :
    equivMultifunction A U r = U.fiber r := by rfl

@[simp, grind =] theorem equivMultifunction_dom (U : OrdWeihrauchPred A) :
    (equivMultifunction A U).dom = U.support := by rfl

/-- Conversion `U ↦ Û` embedding an ordinary Weihrauch predicate `U` as the extended Weihrauch
predicate mapping `r ∈ U.support` to `{U[r]}` and `r ∉ U.support` to `∅`. -/
@[expose] def toExtWeihrauch (U : OrdWeihrauchPred A) : ExtWeihrauchPred A :=
  ⟨fun r ↦ { θ : Set A | r ∈ U.support ∧ θ = U.fiber r }⟩

@[simp, grind =] theorem mem_toExtWeihrauch_iff {U : OrdWeihrauchPred A} {r : A} {θ : Set A} :
    θ ∈ U.toExtWeihrauch r ↔ r ∈ U.support ∧ θ = U.fiber r := Iff.rfl

/-- For `r ∈ U.support`, `U.toExtWeihrauch r = {U.fiber r}`. -/
theorem toExtWeihrauch_apply_of_mem_support {U : OrdWeihrauchPred A} {r : A}
    (hr : r ∈ U.support) : U.toExtWeihrauch r = {U.fiber r} :=
  Set.ext fun _ ↦ ⟨fun h ↦ Set.mem_singleton_iff.mpr h.2, fun h ↦ ⟨hr, Set.mem_singleton_iff.mp h⟩⟩

/-- For `r ∉ U.support`, `U.toExtWeihrauch r = ∅`. -/
theorem toExtWeihrauch_apply_of_notMem_support {U : OrdWeihrauchPred A} {r : A}
    (hr : r ∉ U.support) : U.toExtWeihrauch r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hr h.1

@[simp, grind =] theorem support_toExtWeihrauch (U : OrdWeihrauchPred A) :
    U.toExtWeihrauch.support = U.support :=
  Set.ext fun r ↦ ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ⟨U.fiber r, hr, rfl⟩⟩

/-- Every `U.toExtWeihrauch` is `¬¬`-dense. -/
theorem isNotNotDense_toExtWeihrauch (U : OrdWeihrauchPred A) :
    U.toExtWeihrauch.IsNotNotDense :=
  fun _ _ ⟨⟨s, hs⟩, hθ⟩ ↦ hθ ▸ ⟨s, hs⟩

/-- Every `U.toExtWeihrauch` is modest. -/
theorem isModest_toExtWeihrauch (U : OrdWeihrauchPred A) :
    U.toExtWeihrauch.IsModest :=
  fun _ _ h₁ _ h₂ ↦ h₁.2.trans h₂.2.symm

end OrdWeihrauchPred

/-- Unique inhabited-fiber assignment `u : f.support → { θ : Set A // θ.Nonempty }` of a
`¬¬`-dense modest extended Weihrauch predicate `f`, satisfying `f r = {(u ⟨r, hr⟩).1}`. -/
noncomputable def ExtWeihrauchPred.uniqueDenseFiber {f : ExtWeihrauchPred A}
    (hd : f.IsNotNotDense) (r : f.support) : { θ : Set A // θ.Nonempty } :=
  ⟨r.2.choose, hd r.1 r.2.choose r.2.choose_spec⟩

/-- For a `¬¬`-dense modest `f` and `r : f.support`, `f r.1` is the singleton
`{(f.uniqueDenseFiber hd r).1}` and no other map `f.support → { θ : Set A // θ.Nonempty }` has this
property. -/
theorem ExtWeihrauchPred.apply_eq_singleton_uniqueDenseFiber {f : ExtWeihrauchPred A}
    (hd : f.IsNotNotDense) (hm : f.IsModest) :
    (∀ r : f.support, f r.1 = {(f.uniqueDenseFiber hd r).1}) ∧
      ∀ v : f.support → { θ : Set A // θ.Nonempty },
        (∀ r : f.support, f r.1 = {(v r).1}) → v = f.uniqueDenseFiber hd := by
  refine ⟨fun r ↦ Set.ext fun θ ↦ ⟨fun hθ ↦ Set.mem_singleton_iff.mpr (hm r.1 hθ r.2.choose_spec),
      fun hθ ↦ Set.mem_singleton_iff.mp hθ ▸ r.2.choose_spec⟩, fun v hv ↦ funext fun r ↦ ?_⟩
  apply Subtype.ext
  have hmem : (f.uniqueDenseFiber hd r).1 ∈ f r.1 := r.2.choose_spec
  rw [hv r, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- Extraction `f ↦ U_f = { (r, s) | ∃ θ ∈ f r, s ∈ θ }` from `ExtWeihrauchPred A` to
`OrdWeihrauchPred A`. -/
@[expose] def ExtWeihrauchPred.toOrdWeihrauch (f : ExtWeihrauchPred A) : OrdWeihrauchPred A :=
  ⟨{ p : A × A | ∃ θ ∈ f p.1, p.2 ∈ θ }⟩

@[simp, grind =] theorem ExtWeihrauchPred.mem_toOrdWeihrauch_iff {f : ExtWeihrauchPred A}
    {r s : A} : (r, s) ∈ f.toOrdWeihrauch.rel ↔ ∃ θ ∈ f r, s ∈ θ := Iff.rfl

/-- Exact left-inverse identity `(U.toExtWeihrauch).toOrdWeihrauch = U`. -/
@[simp, grind =] theorem OrdWeihrauchPred.toOrdWeihrauch_toExtWeihrauch (U : OrdWeihrauchPred A) :
    U.toExtWeihrauch.toOrdWeihrauch = U := by
  ext ⟨r, s⟩
  refine ⟨?_, fun hs ↦ ⟨U.fiber r, ⟨⟨s, hs⟩, rfl⟩, hs⟩⟩
  rintro ⟨θ, ⟨_, hθ⟩, hs⟩
  rw [hθ] at hs
  exact hs

/-- Exact right-inverse identity `(f.toOrdWeihrauch).toExtWeihrauch = f` on `¬¬`-dense modest
`f`. -/
theorem ExtWeihrauchPred.toExtWeihrauch_toOrdWeihrauch {f : ExtWeihrauchPred A}
    (hd : f.IsNotNotDense) (hm : f.IsModest) : f.toOrdWeihrauch.toExtWeihrauch = f := by
  ext r θ
  constructor
  · rintro ⟨⟨s₀, θ₀, hθ₀, _⟩, rfl⟩
    have heq : f.toOrdWeihrauch.fiber r = θ₀ :=
      Set.ext fun s ↦ ⟨fun ⟨θ', hθ', hs⟩ ↦ hm r hθ' hθ₀ ▸ hs, fun hs ↦ ⟨θ₀, hθ₀, hs⟩⟩
    exact heq ▸ hθ₀
  · intro hθ
    obtain ⟨s₀, hs₀⟩ := hd r θ hθ
    refine ⟨⟨s₀, θ, hθ, hs₀⟩, Set.ext fun s ↦ ?_⟩
    exact ⟨fun hs ↦ ⟨θ, hθ, hs⟩, fun ⟨θ', hθ', hs⟩ ↦ hm r hθ' hθ ▸ hs⟩

/-- Bijection between `OrdWeihrauchPred A` and `¬¬`-dense modest extended Weihrauch predicates. -/
def ordEquivDenseModestExt (A : Type u) :
    OrdWeihrauchPred A ≃ { f : ExtWeihrauchPred A // f.IsNotNotDense ∧ f.IsModest } where
  toFun U := ⟨U.toExtWeihrauch, U.isNotNotDense_toExtWeihrauch, U.isModest_toExtWeihrauch⟩
  invFun f := f.1.toOrdWeihrauch
  left_inv := OrdWeihrauchPred.toOrdWeihrauch_toExtWeihrauch
  right_inv f := Subtype.ext (f.1.toExtWeihrauch_toOrdWeihrauch f.2.1 f.2.2)

end OrdWeihrauchPure

section OrdinaryReducibility

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Ordinary Weihrauch reducibility `U ≤_w V` relative to `A'`: there exist `ℓ₁, ℓ₂ ∈ A'` sending
each `r ∈ U.support` into `V.support` via `ℓ₁ · r` and mapping every `s ∈ V[ℓ₁ · r]` into `U[r]`
via `ℓ₂ · r · s`. -/
@[expose] def OrdWeihrauchLe (A' : ElementarySubPCA A) (U V : OrdWeihrauchPred A) : Prop :=
  ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ r ∈ U.support, ∃ t ∈ papp ℓ₁ r, t ∈ V.support ∧
    ∀ s ∈ V.fiber t, ∃ w ∈ papp₂ ℓ₂ r s, w ∈ U.fiber r

@[simp, grind =] theorem ordWeihrauchLe_iff {U V : OrdWeihrauchPred A} :
    OrdWeihrauchLe A' U V ↔ ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ r ∈ U.support, ∃ t ∈ papp ℓ₁ r,
      t ∈ V.support ∧ ∀ s ∈ V.fiber t, ∃ w ∈ papp₂ ℓ₂ r s, w ∈ U.fiber r := Iff.rfl

/-- Reflexivity of `OrdWeihrauchLe A'`. -/
theorem OrdWeihrauchLe.refl (A' : ElementarySubPCA A) (U : OrdWeihrauchPred A) :
    OrdWeihrauchLe A' U U :=
  ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun r hr ↦
    ⟨r, by simp, hr, fun s hs ↦ ⟨s, by simp, hs⟩⟩⟩

/-- Transitivity of `OrdWeihrauchLe A'`. -/
theorem OrdWeihrauchLe.trans {U V W : OrdWeihrauchPred A}
    (hUV : OrdWeihrauchLe A' U V) (hVW : OrdWeihrauchLe A' V W) : OrdWeihrauchLe A' U W := by
  rcases hUV with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h₁⟩; rcases hVW with ⟨m₁, hm₁, m₂, hm₂, h₂⟩
  refine ⟨bCombApp₂ m₁ ℓ₁, bCombApp₂_mem hm₁ hℓ₁,
    abst₂ (.app (.app (.const ℓ₂) (.var 0))
      (.app (.app (.const m₂) (.app (.const ℓ₁) (.var 0))) (.var 1))),
    abst₂_mem ⟨⟨hℓ₂, trivial⟩, ⟨hm₂, hℓ₁, trivial⟩, trivial⟩, fun r hr ↦ ?_⟩
  obtain ⟨t, ht, htv, hb₁⟩ := h₁ r hr
  obtain ⟨u, hu, huw, hb₂⟩ := h₂ t htv
  refine ⟨u, mem_papp_bCombApp₂ ht hu, huw, fun s hs ↦ ?_⟩
  obtain ⟨p, hp, hpv⟩ := hb₂ s hs
  obtain ⟨w, hw, hwu⟩ := hb₁ p hpv
  exact ⟨w, mem_papp₂_abst₂
    (ev_app₂ (sm ℓ₂) (sm r) (ev_app₂ (sm m₂) (ev_app (sm ℓ₁) (sm r) ht) (sm s) hp) hw), hwu⟩

/-- Symmetrization `U ≡_w V` of `OrdWeihrauchLe A'`. -/
@[expose] def OrdWeihrauchEquiv (A' : ElementarySubPCA A) (U V : OrdWeihrauchPred A) : Prop :=
  OrdWeihrauchLe A' U V ∧ OrdWeihrauchLe A' V U

/-- Setoid on `OrdWeihrauchPred A` modulo `OrdWeihrauchEquiv A'`. -/
@[expose] def ordWeihrauchSetoid (A' : ElementarySubPCA A) : Setoid (OrdWeihrauchPred A) where
  r := OrdWeihrauchEquiv A'
  iseqv := ⟨fun U ↦ ⟨.refl A' U, .refl A' U⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Quotient poset of *(ordinary) Weihrauch degrees* over `(A, A')`. -/
@[expose] def OrdWeihrauchDegree (A' : ElementarySubPCA A) : Type u :=
  Quotient (ordWeihrauchSetoid A')

namespace OrdWeihrauchDegree

/-- Equivalence class of `U : OrdWeihrauchPred A` in `OrdWeihrauchDegree A'`. -/
@[expose] def mk (U : OrdWeihrauchPred A) : OrdWeihrauchDegree A' :=
  Quotient.mk (ordWeihrauchSetoid A') U

@[simp, grind =] theorem mk_eq_mk_iff {U V : OrdWeihrauchPred A} :
    mk (A' := A') U = mk (A' := A') V ↔ OrdWeihrauchEquiv A' U V :=
  Quotient.eq (r := ordWeihrauchSetoid A')

/-- Partial order on `OrdWeihrauchDegree A'` induced by `OrdWeihrauchLe A'`. -/
instance instPartialOrder : PartialOrder (OrdWeihrauchDegree A') where
  le := Quotient.lift₂ (OrdWeihrauchLe A') fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl := Quotient.ind (OrdWeihrauchLe.refl A')
  le_trans d₁ d₂ d₃ := Quotient.inductionOn₃ d₁ d₂ d₃ fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm d₁ d₂ := Quotient.inductionOn₂ d₁ d₂ fun _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr ⟨h₁, h₂⟩

@[simp, grind =] theorem mk_le_mk_iff {U V : OrdWeihrauchPred A} :
    mk (A' := A') U ≤ mk (A' := A') V ↔ OrdWeihrauchLe A' U V := Iff.rfl

end OrdWeihrauchDegree

/-- `OrdWeihrauchPred.toExtWeihrauch` both preserves and reflects Weihrauch reducibility, witnessed
by the identical combinators `ℓ₁, ℓ₂`. -/
@[grind =] theorem ordWeihrauchLe_iff_extWeihrauchLe {U V : OrdWeihrauchPred A} :
    OrdWeihrauchLe A' U V ↔ ExtWeihrauchLe A' U.toExtWeihrauch V.toExtWeihrauch := by
  constructor
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun r hr ↦ ?_⟩
    rw [OrdWeihrauchPred.support_toExtWeihrauch] at hr
    obtain ⟨t, ht, htv, hb⟩ := h r hr
    refine ⟨t, ht, OrdWeihrauchPred.support_toExtWeihrauch V ▸ htv, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact ⟨V.fiber t, ⟨htv, rfl⟩, hb⟩
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun r hr ↦ ?_⟩
    obtain ⟨t, ht, htv, hb⟩ := h r (OrdWeihrauchPred.support_toExtWeihrauch U ▸ hr)
    rw [OrdWeihrauchPred.support_toExtWeihrauch] at htv
    obtain ⟨_, ⟨_, rfl⟩, hs⟩ := hb (U.fiber r) ⟨hr, rfl⟩
    exact ⟨t, ht, htv, hs⟩

/-- Preorder wrapper for `OrdWeihrauchPred A` ordered by `OrdWeihrauchLe A'`. -/
structure OrdWeihrauchCarrier (A' : ElementarySubPCA A) : Type u where
  /-- Construct an `OrdWeihrauchCarrier` from `OrdWeihrauchPred A`. -/
  ofPred ::
  /-- Extract the underlying `OrdWeihrauchPred A`. -/
  toPred : OrdWeihrauchPred A

/-- Preorder instance on `OrdWeihrauchCarrier A'` from `OrdWeihrauchLe A'`. -/
instance instPreorderOrdWeihrauchCarrier : Preorder (OrdWeihrauchCarrier A') where
  le U V := OrdWeihrauchLe A' U.toPred V.toPred
  le_refl U := OrdWeihrauchLe.refl A' U.toPred
  le_trans _ _ _ := OrdWeihrauchLe.trans

/-- Preorder wrapper for `¬¬`-dense modest extended Weihrauch predicates. -/
structure DenseModestExtCarrier (A' : ElementarySubPCA A) : Type u where
  /-- Construct a `DenseModestExtCarrier` from a `¬¬`-dense modest `ExtWeihrauchPred A`. -/
  ofPred ::
  /-- Underlying `ExtWeihrauchPred A`. -/
  toPred : ExtWeihrauchPred A
  /-- `¬¬`-density of `toPred`. -/
  isNotNotDense : toPred.IsNotNotDense
  /-- Modesty of `toPred`. -/
  isModest : toPred.IsModest

/-- Preorder instance on `DenseModestExtCarrier A'` restricted from `ExtWeihrauchLe A'`. -/
instance instPreorderDenseModestExtCarrier : Preorder (DenseModestExtCarrier A') where
  le f g := ExtWeihrauchLe A' f.toPred g.toPred
  le_refl f := ExtWeihrauchLe.refl A' f.toPred
  le_trans _ _ _ := ExtWeihrauchLe.trans

/-- Equivalence of preorders between ordinary Weihrauch reductions and extended Weihrauch
reductions on `¬¬`-dense modest extended Weihrauch predicates. -/
def ordPreorderEquivDenseModestExt (A' : ElementarySubPCA A) :
    PreorderEquiv (OrdWeihrauchCarrier A') (DenseModestExtCarrier A') where
  toFun U := ⟨U.toPred.toExtWeihrauch, U.toPred.isNotNotDense_toExtWeihrauch,
    U.toPred.isModest_toExtWeihrauch⟩
  invFun f := ⟨f.toPred.toOrdWeihrauch⟩
  monotone_toFun _ _ h := ordWeihrauchLe_iff_extWeihrauchLe.mp h
  monotone_invFun f g h := by
    change OrdWeihrauchLe A' f.toPred.toOrdWeihrauch g.toPred.toOrdWeihrauch
    rw [ordWeihrauchLe_iff_extWeihrauchLe,
      f.toPred.toExtWeihrauch_toOrdWeihrauch f.isNotNotDense f.isModest,
      g.toPred.toExtWeihrauch_toOrdWeihrauch g.isNotNotDense g.isModest]
    exact h
  left_inv U := by
    change OrdWeihrauchLe A' U.toPred.toExtWeihrauch.toOrdWeihrauch U.toPred ∧
      OrdWeihrauchLe A' U.toPred U.toPred.toExtWeihrauch.toOrdWeihrauch
    rw [OrdWeihrauchPred.toOrdWeihrauch_toExtWeihrauch]
    exact ⟨.refl A' _, .refl A' _⟩
  right_inv f := by
    change ExtWeihrauchLe A' f.toPred.toOrdWeihrauch.toExtWeihrauch f.toPred ∧
      ExtWeihrauchLe A' f.toPred f.toPred.toOrdWeihrauch.toExtWeihrauch
    rw [f.toPred.toExtWeihrauch_toOrdWeihrauch f.isNotNotDense f.isModest]
    exact ⟨.refl A' _, .refl A' _⟩

/-- Order embedding of `OrdWeihrauchDegree A'` into `ExtWeihrauchDegree A'`. -/
def OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding (A' : ElementarySubPCA A) :
    OrdWeihrauchDegree A' ↪o ExtWeihrauchDegree A' where
  toFun := Quotient.lift (fun U : OrdWeihrauchPred A ↦ ExtWeihrauchDegree.mk U.toExtWeihrauch)
    fun _ _ h ↦ ExtWeihrauchDegree.mk_eq_mk_iff.mpr
      ⟨ordWeihrauchLe_iff_extWeihrauchLe.mp h.1, ordWeihrauchLe_iff_extWeihrauchLe.mp h.2⟩
  inj' d₁ d₂ := Quotient.inductionOn₂ d₁ d₂ fun _ _ h ↦
    OrdWeihrauchDegree.mk_eq_mk_iff.mpr <| by
      have h' := ExtWeihrauchDegree.mk_eq_mk_iff.mp h
      exact ⟨ordWeihrauchLe_iff_extWeihrauchLe.mpr h'.1, ordWeihrauchLe_iff_extWeihrauchLe.mpr h'.2⟩
  map_rel_iff' := @fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun _ _ ↦
    ordWeihrauchLe_iff_extWeihrauchLe.symm

@[simp, grind =] theorem OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding_mk
    (U : OrdWeihrauchPred A) :
    toExtWeihrauchOrderEmbedding A' (OrdWeihrauchDegree.mk U) =
      ExtWeihrauchDegree.mk U.toExtWeihrauch := by rfl

/-- Characterization of the image of `OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding` as the
extended Weihrauch degrees admitting a `¬¬`-dense modest representative. -/
theorem ExtWeihrauchDegree.mem_range_ordEmbedding_iff {d : ExtWeihrauchDegree A'} :
    d ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A') ↔
      ∃ f : ExtWeihrauchPred A, ExtWeihrauchDegree.mk f = d ∧ f.IsNotNotDense ∧ f.IsModest := by
  constructor
  · rintro ⟨u, rfl⟩
    refine Quotient.inductionOn u fun U ↦ ⟨U.toExtWeihrauch, rfl,
      U.isNotNotDense_toExtWeihrauch, U.isModest_toExtWeihrauch⟩
  · rintro ⟨f, rfl, hd, hm⟩
    exact ⟨OrdWeihrauchDegree.mk f.toOrdWeihrauch,
      congrArg ExtWeihrauchDegree.mk (f.toExtWeihrauch_toOrdWeihrauch hd hm)⟩

/-- Closure of the image of ordinary Weihrauch degrees in `ExtWeihrauchDegree A'` under binary
infima `⊓`. -/
theorem ExtWeihrauchDegree.range_ordEmbedding_inf {d₁ d₂ : ExtWeihrauchDegree A'}
    (h₁ : d₁ ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A'))
    (h₂ : d₂ ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A')) :
    d₁ ⊓ d₂ ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A') := by
  obtain ⟨f₁, rfl, hd₁, hm₁⟩ := mem_range_ordEmbedding_iff.mp h₁
  obtain ⟨f₂, rfl, hd₂, hm₂⟩ := mem_range_ordEmbedding_iff.mp h₂
  let P := f₁.toAsmPred.iinf f₂.toAsmPred
  have hPmod : P.asm.IsModest := isModest_prodAsm
    (ExtWeihrauchPred.isModest_toAsm_iff.mpr hm₁) (ExtWeihrauchPred.isModest_toAsm_iff.mpr hm₂)
  have hPdense : P.IsNotNotDense A' := AsmPred.isNotNotDense_iff_forall_nonempty.mpr fun ⟨x₁, x₂⟩ ↦
    let ⟨u, hu⟩ := hd₁ x₁.1.1 x₁.1.2 x₁.2
    ⟨pair (numeral 0) u, RzPred.pair_zero_mem_orPred _
      ((RzPred.reindex_apply (S := f₁.toAsmPred.asm.prodAsm f₂.toAsmPred.asm) Prod.fst
        f₁.toAsmPred.pred (x₁, x₂)).symm ▸ hu)⟩
  refine mem_range_ordEmbedding_iff.mpr ⟨P.toExtWeihrauch, ?_,
    (AsmPred.isNotNotDense_toExtWeihrauch_iff A').mpr hPdense,
    AsmPred.isModest_toExtWeihrauch hPmod⟩
  let e := extWeihrauchOrderIsoAsmInstanceDegree A'
  apply e.injective
  change e (ExtWeihrauchDegree.mk P.toExtWeihrauch) =
    e (e.symm (e (ExtWeihrauchDegree.mk f₁) ⊓ e (ExtWeihrauchDegree.mk f₂)))
  rw [e.apply_symm_apply]
  simp only [e, extWeihrauchOrderIsoAsmInstanceDegree,
    asmInstanceDegreeOrderIsoExtWeihrauch_symm_apply_u, ← AsmInstanceDegree.mk_iinf]
  exact AsmInstanceDegree.mk_eq_mk_iff.mpr (P.toAsmPred_toExtWeihrauch_equiv A')

/-- Over a nontrivial PCA `A`, the image of ordinary Weihrauch degrees in `ExtWeihrauchDegree A'`
is closed under binary suprema `⊔`. -/
theorem ExtWeihrauchDegree.range_ordEmbedding_sup [Nontrivial A] {d₁ d₂ : ExtWeihrauchDegree A'}
    (h₁ : d₁ ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A'))
    (h₂ : d₂ ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A')) :
    d₁ ⊔ d₂ ∈ Set.range (OrdWeihrauchDegree.toExtWeihrauchOrderEmbedding A') := by
  obtain ⟨f₁, rfl, hd₁, hm₁⟩ := mem_range_ordEmbedding_iff.mp h₁
  obtain ⟨f₂, rfl, hd₂, hm₂⟩ := mem_range_ordEmbedding_iff.mp h₂
  let P := f₁.toAsmPred.isup f₂.toAsmPred
  have hPmod : P.asm.IsModest := isModest_sumAsm
    (ExtWeihrauchPred.isModest_toAsm_iff.mpr hm₁) (ExtWeihrauchPred.isModest_toAsm_iff.mpr hm₂)
  have hPdense : P.IsNotNotDense A' := AsmPred.isNotNotDense_iff_forall_nonempty.mpr <| by
    rintro (x₁ | x₂)
    · exact hd₁ x₁.1.1 x₁.1.2 x₁.2
    · exact hd₂ x₂.1.1 x₂.1.2 x₂.2
  refine mem_range_ordEmbedding_iff.mpr ⟨P.toExtWeihrauch, ?_,
    (AsmPred.isNotNotDense_toExtWeihrauch_iff A').mpr hPdense,
    AsmPred.isModest_toExtWeihrauch hPmod⟩
  let e := extWeihrauchOrderIsoAsmInstanceDegree A'
  apply e.injective
  change e (ExtWeihrauchDegree.mk P.toExtWeihrauch) =
    e (e.symm (e (ExtWeihrauchDegree.mk f₁) ⊔ e (ExtWeihrauchDegree.mk f₂)))
  rw [e.apply_symm_apply]
  simp only [e, extWeihrauchOrderIsoAsmInstanceDegree,
    asmInstanceDegreeOrderIsoExtWeihrauch_symm_apply_u, ← AsmInstanceDegree.mk_isup]
  exact AsmInstanceDegree.mk_eq_mk_iff.mpr (P.toAsmPred_toExtWeihrauch_equiv A')

end OrdinaryReducibility

end Papers.arxiv_2106_01734

end
