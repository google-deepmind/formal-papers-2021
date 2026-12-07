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

public import PaperLib.Computability.Realizability.Logic
public import PaperLib.Computability.Realizability.Projectivity
public import Papers.arxiv_2106_01734.TruthAndDensity

/-!
# Realizability Models, Logic Clauses, and Partitioned Assembly Covers

This file formalizes Sections 3.1–3.2 and Proposition 3.3 (opening of Section 3.3) of Andrej Bauer,
*Instance reducibility and Weihrauch degrees* (`arXiv:2106.01734v5`, `realizability.tex`), under
standard Lean axioms:
* Section 3.1 (``, ``, ``): existence
  predicates and multi-valued representations of assemblies, full-subcategory embedding
  `Asm(A, A') ↪ RT(A, A')`, natural-number assembly `N` vs `∇ℕ`, and cartesian closure of
  `Asm(A, A')` with explicit evaluation and currying combinators.
* Section 3.2 (``): realizability logic connectives, negation and
  double negation, binary and unary quantifiers, equality predicate, and Heyting algebra /
  quantifier Galois adjunctions on `RzPredQuot`.
* Section 3.3 opening (`` and cover `∇(𝒫(A)) → Ω`): external and
  internal projectivity of partitioned assemblies in `RT(A, A')`, canonical partitioned assembly
  covers, reduction of every extensional realizability-topos predicate (`RTPred`) to an
  instance-equivalent predicate on a partitioned assembly, and the explicit cover
  `∇(𝒫(A)) → Ω` (`nablaOmegaCoverHom`).

## Main declarations

* `natAsm_realizes_iff_eq_numeral`, `tracks_kComb_natToNablaHom`, `nablaNat_to_natAsm_is_const`:
  natural-number assembly `N` vs `∇ℕ` and constancy of tracked maps `∇ℕ → N`.
* `tracks_fst_snd_prodAsm`, `tracks_pairComb_curryProd`, `expAsm_carrier_iff_tracksInPCA`,
  `prodLift_and_curryEquiv_apply`, `rzEvalComb`, `tracks_rzEvalComb_evalHom`, `rzCurryComb`,
  `tracks_rzCurryComb_curryHom`: cartesian closed structure of `Asm(A, A')`.
* `not_mem_bot_and_mem_top_pred`, `mem_and_or_imp_clauses`, `mem_notPred_and_notNotPred_clauses`,
  `notNotPred_apply_of_nonempty`, `mem_quantifier_clauses`, `mem_eqPred_clause`,
  `rzPredQuot_heyting_and_quantifiers`: realizability logic clauses and Heyting/quantifier laws.
* `partitioned_asm_projective_and_cover`, `RTPred`, `RTInstanceLe`, `RTInstanceEquiv`,
  `RTPred.ofRzPred`, `RTPred.toPartCoverRzPred`, `RTPred.partCover_rtInstanceEquiv`,
  `nablaOmegaCoverHom`, `isCover_nablaOmegaCoverHom`: projectivity of partitioned assemblies,
  partitioned covers of `RT(A, A')` objects, reduction of topos predicates to assemblies, and the
  canonical cover `∇(𝒫(A)) → Ω`.

## Source correspondence

* Section 3.1 (`realizability.tex`, ``):
  - Existence predicate, multi-valued representation, modesty, partitionedness, and full embedding
    `Asm(A, A') ↪ RT(A, A')` (lines 54–66): `asm_existence_and_multiRep`,
    `asmToRTFunctor_fullyFaithful`.
  - Example 3.1 (``, lines 68–75): `natAsm_realizes_iff_eq_numeral`,
    `tracks_kComb_natToNablaHom`, `nablaNat_to_natAsm_is_const`.
  - Example 3.2 (``, lines 77–103): `tracks_fst_snd_prodAsm`,
    `tracks_pairComb_curryProd`, `expAsm_carrier_iff_tracksInPCA`,
    `prodLift_and_curryEquiv_apply`, `rzEvalComb`, `tracks_rzEvalComb_evalHom`, `rzCurryComb`,
    `tracks_rzCurryComb_curryHom`.
* Section 3.2 (`realizability.tex`, ``, lines 106–175):
  `not_mem_bot_and_mem_top_pred`, `mem_and_or_imp_clauses`, `mem_notPred_and_notNotPred_clauses`,
  `notNotPred_apply_of_nonempty`, `mem_quantifier_clauses`, `mem_eqPred_clause`,
  `rzPredQuot_heyting_and_quantifiers`.
* Section 3.3 (`realizability.tex`, ``, lines 179–190, 215):
  Proposition 3.3 (``: `partitioned_asm_projective_and_cover`),
  reduction of topos instance degrees to assemblies (`RTPred`, `RTInstanceLe`, `RTInstanceEquiv`,
  `RTPred.partCover_rtInstanceEquiv`), and cover `∇(𝒫(A)) → Ω` (`nablaOmegaCoverHom`,
  `isCover_nablaOmegaCoverHom`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

open Realizability PartialCombinatoryAlgebra

universe u v w z

section TermHelpers

variable {A : Type u} [PartialCombinatoryAlgebra A]

private abbrev sm := @Part.mem_some A

private lemma ev_app {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp a b) :
    c ∈ (PCATerm.app t₁ t₂).eval e := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma ev_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {e : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval e) (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp₂ f a b) :
    c ∈ (PCATerm.app (.app t₀ t₁) t₂).eval e :=
  let ⟨_, hm, hmc⟩ := mem_papp₂_iff.mp hc; ev_app (ev_app hf ha hm) hb hmc

private lemma ev_pair {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) :
    pair a b ∈ (PCATerm.app (.app (.const pairComb) t₁) t₂).eval e := ev_app₂ (sm _) ha hb (by simp)

end TermHelpers

/-! ### Section 3.1: Assemblies, `N` vs `∇ℕ`, and cartesian closure -/

section OverviewModels

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}

/-- Transposed formulations of an assembly `S` via its inhabited existence predicate
`S.existencePred` and partial multi-valued representation `S.multiRep`, together with the
singleton/single-valuedness characterizations of modest and partitioned assemblies. -/
theorem asm_existence_and_multiRep (S : Assembly.{u, v} A) :
    (∀ x : S.carrier, (S.existencePred x).Nonempty) ∧
      (∀ (r : A) (u : Set S.carrier), u ∈ S.multiRep r → u.Nonempty) ∧
      (S.IsModest ↔ ∀ (r : A) (u : Set S.carrier), u ∈ S.multiRep r → u.Subsingleton) ∧
      (S.IsPartitioned ↔ ∀ x : S.carrier, ∃ r : A, S.existencePred x = {r}) :=
  ⟨S.existencePred_nonempty, fun _ _ hu ↦ S.multiRep_nonempty_of_mem hu,
    S.isModest_iff_forall_subsingleton_multiRep,
    S.isPartitioned_iff_forall_exists_singleton_existencePred⟩

/-- The canonical embedding `AsmCat.toRTFunctor A' : AsmCat A' ⥤ RTObj A'` of assemblies into the
relative realizability category `RT(A, A')` is full and faithful. -/
noncomputable def asmToRTFunctor_fullyFaithful (A' : ElementarySubPCA A) :
    (AsmCat.toRTFunctor.{u, v} A').FullyFaithful :=
  AsmCat.toRTFunctorFullyFaithful A'

/-- In the natural-number assembly `N = Assembly.natAsm A`, `r` realizes `n` iff `r = numeral n`,
whereas in `∇ℕ` every element of `A` realizes `n`. -/
theorem natAsm_realizes_iff_eq_numeral (r : A) (n : ℕ) :
    ((Assembly.natAsm A).Realizes r n ↔ r = numeral n) ∧ (Assembly.nabla A ℕ).Realizes r n :=
  ⟨Assembly.realizes_natAsm_iff, Assembly.realizes_nabla r n⟩

/-- The combinator `kComb` tracks the identity map `N → ∇ℕ` (`Assembly.natToNablaHom A'`). -/
theorem tracks_kComb_natToNablaHom (A' : ElementarySubPCA A) :
    Assembly.Tracks A' kComb (Assembly.natToNablaHom A') ∧
      ∀ n : ℕ, Assembly.natToNablaHom A' n = n :=
  ⟨Assembly.tracks_kComb_natToNabla A', Assembly.natToNablaHom_apply⟩

/-- Over a nontrivial PCA `A`, every tracked assembly morphism `f : ∇ℕ → N` is constant. -/
theorem nablaNat_to_natAsm_is_const [Nontrivial A]
    (f : AssemblyHom A' (Assembly.nabla A ℕ) (Assembly.natAsm A)) : ∃ c : ℕ, ∀ m : ℕ, f m = c :=
  Assembly.exists_const_of_nablaNat_to_natAsm f

/-- Product projections `S × T → S` and `S × T → T` are tracked by `fstComb` and `sndComb`. -/
theorem tracks_fst_snd_prodAsm (A' : ElementarySubPCA A)
    (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    Assembly.Tracks A' fstComb (Assembly.fstHom A' S T) ∧
      Assembly.Tracks A' sndComb (Assembly.sndHom A' S T) :=
  ⟨⟨fstComb_mem A', fun _ _ hp ↦ hp.1⟩, ⟨sndComb_mem A', fun _ _ hp ↦ hp.2⟩⟩

/-- Curried pairing `S → (S × T)^T` is tracked by `pairComb`. -/
theorem tracks_pairComb_curryProd (A' : ElementarySubPCA A)
    (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    Assembly.Tracks A' pairComb (Assembly.curryHom (AssemblyHom.id A' (S.prodAsm T))) := by
  refine ⟨pairComb_mem A', fun x s hs ↦ ?_⟩
  have hu : abst₃App₁ (.app (.app (.var 2) (.var 0)) (.var 1)) s ∈ papp pairComb s := by
    simp [pairComb_def]
  refine ⟨_, hu, fun y t ht ↦ ⟨pair s t, ?_, Assembly.realizes_prodAsm_pair hs ht⟩⟩
  have hp : pair s t ∈ papp₂ pairComb s t := by simp
  rwa [papp₂_def, Part.eq_some_iff.mpr hu, Part.bind_some] at hp

/-- The carrier of the exponential assembly `T^S` (`S.expAsm T`) consists precisely of functions
`|S| → |T|` tracked by arbitrary elements of `A` (not restricted to `A'`). -/
theorem expAsm_carrier_iff_tracksInPCA {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (g : S.carrier → T.carrier) :
    (∃ f : (S.expAsm T).carrier, f.1 = g) ↔ ∃ r : A, Assembly.TracksInPCA r g :=
  ⟨fun ⟨⟨_, hr⟩, hfg⟩ ↦ hfg ▸ hr, fun hr ↦ ⟨⟨g, hr⟩, rfl⟩⟩

/-- Product projection laws and currying evaluation for `Asm(A, A')`. -/
theorem prodLift_and_curryEquiv_apply {U : Assembly.{u, z} A} (f : AssemblyHom A' U S)
    (g : AssemblyHom A' U T) (h : AssemblyHom A' (U.prodAsm S) T) (u : U.carrier) (x : S.carrier) :
    (Assembly.fstHom A' S T).comp (Assembly.prodLift f g) = f ∧
      (Assembly.sndHom A' S T).comp (Assembly.prodLift f g) = g ∧
      (Assembly.curryEquiv A' U S T h u).1 x = h (u, x) := ⟨by ext; rfl, by ext; rfl, rfl⟩

/-- Explicit evaluation combinator `[a] (fst · a) · (snd · a)` in `A`. -/
@[expose] def rzEvalComb : A :=
  abst₁ (.app (.app (.const fstComb) (.var 0)) (.app (.const sndComb) (.var 0)))

@[simp] theorem rzEvalComb_mem (A' : ElementarySubPCA A) : (rzEvalComb : A) ∈ A' :=
  abst₁_mem ⟨⟨fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩

/-- Evaluation `T^S × S → T` (`Assembly.evalHom`) is tracked by `rzEvalComb`. -/
theorem tracks_rzEvalComb_evalHom (A' : ElementarySubPCA A)
    (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    Assembly.Tracks A' rzEvalComb (Assembly.evalHom A' S T) :=
  ⟨rzEvalComb_mem A', fun ⟨_, _⟩ p ⟨⟨_, hrf_m, hrf⟩, ⟨_, hs_m, hs⟩⟩ ↦
    let ⟨t, ht, htf⟩ := hrf hs
    ⟨t, mem_papp_abst₁ (ev_app (ev_app (sm _) (sm p) hrf_m) (ev_app (sm _) (sm p) hs_m) ht), htf⟩⟩

/-- Explicit uniform currying combinator `[a, b, c] a · ⟨b, c⟩` in `A`. -/
@[expose] def rzCurryComb : A :=
  abst₃ (.app (.var 0) (.app (.app (.const pairComb) (.var 1)) (.var 2)))

@[simp] theorem rzCurryComb_mem (A' : ElementarySubPCA A) : (rzCurryComb : A) ∈ A' :=
  abst₃_mem ⟨trivial, ⟨pairComb_mem A', trivial⟩, trivial⟩

/-- If `r ∈ A'` tracks `h : U × S → T`, then `rzCurryComb · r` is defined and tracks
`curryHom h`. -/
theorem tracks_rzCurryComb_curryHom {U : Assembly.{u, z} A} {S : Assembly.{u, v} A}
    {T : Assembly.{u, w} A} {h : AssemblyHom A' (U.prodAsm S) T} {r : A}
    (hr : Assembly.Tracks A' r h) :
    ∃ c ∈ papp rzCurryComb r, Assembly.Tracks A' c (Assembly.curryHom h) := by
  let term : PCATerm A 3 := .app (.var 0) (.app (.app (.const pairComb) (.var 1)) (.var 2))
  refine ⟨abst₃App₁ term r, by simp [rzCurryComb, term],
    A'.papp_mem (rzCurryComb_mem A') hr.1 (by simp [rzCurryComb, term]), fun _ q hq ↦
      ⟨abst₃App₂ term r q, by simp [term], fun _ s hs ↦ ?_⟩⟩
  obtain ⟨t, ht, htu⟩ := hr.realizes (Assembly.realizes_prodAsm_pair hq hs)
  exact ⟨t, mem_papp_abst₃App₂ (ev_app (sm r) (ev_pair (sm q) (sm s)) ht), htu⟩

end OverviewModels

/-! ### Section 3.2: Realizability logic clauses and Heyting/quantifier structure -/

section RealizabilityLogicClauses

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}

/-- Clauses (1)–(2) of realizability logic: `bot` has no realizers and `top` is realized by all
elements of `A`. -/
theorem not_mem_bot_and_mem_top_pred (S : Assembly.{u, v} A) (x : S.carrier) (r : A) :
    r ∉ RzPred.bot S x ∧ r ∈ RzPred.top S x := ⟨by simp, by simp⟩

/-- Clauses (3)–(5) of realizability logic characterizing conjunction, tagged disjunction, and
implication of realizability predicates. -/
theorem mem_and_or_imp_clauses (φ ψ : RzPred S) (x : S.carrier) (r : A) :
    (r ∈ φ.andPred ψ x ↔ (∃ u ∈ papp fstComb r, u ∈ φ x) ∧ (∃ v ∈ papp sndComb r, v ∈ ψ x)) ∧
    (r ∈ φ.orPred ψ x ↔
      (papp fstComb r = Part.some (numeral 0) ∧ ∃ u ∈ papp sndComb r, u ∈ φ x) ∨
      (papp fstComb r = Part.some (numeral 1) ∧ ∃ v ∈ papp sndComb r, v ∈ ψ x)) ∧
    ((φ.impPred ψ) x = { q : A | ∀ p : A, p ∈ φ x → (papp q p).Dom ∧
      ∀ w ∈ papp q p, w ∈ ψ x }) := by
  refine ⟨RzPred.mem_andPred_iff, RzPred.mem_orPred_iff, Set.ext fun q ↦ ?_⟩
  rw [RzPred.impPred_apply, mem_rzTruthImp_iff]
  exact ⟨fun h p hp ↦ let ⟨w, hw, hwψ⟩ := h p hp
      ⟨Part.dom_iff_mem.mpr ⟨w, hw⟩, fun _ hw' ↦ Part.mem_unique hw' hw ▸ hwψ⟩,
    fun h p hp ↦ let ⟨w, hw⟩ := Part.dom_iff_mem.mp (h p hp).1; ⟨w, hw, (h p hp).2 w hw⟩⟩

/-- Clauses (6)–(7) of realizability logic characterizing `¬ φ` and `¬¬ φ`. -/
theorem mem_notPred_and_notNotPred_clauses (φ : RzPred S) (x : S.carrier) (r : A) :
    (r ∈ φ.notPred x ↔ ¬ ∃ s : A, s ∈ φ x) ∧ (r ∈ φ.notNotPred x ↔ ∃ s : A, s ∈ φ x) :=
  ⟨RzPred.mem_notPred_iff_not_nonempty, RzPred.mem_notNotPred_iff⟩

/-- Whenever `φ x` is nonempty, `(¬¬ φ) x` equals `Set.univ`. -/
theorem notNotPred_apply_of_nonempty {φ : RzPred S} {x : S.carrier} (hx : (φ x).Nonempty) :
    φ.notNotPred x = Set.univ := by ext r; simp [RzPred.mem_notNotPred_iff, hx]

/-- Clauses (8)–(11) of realizability logic characterizing binary and unary `∀` and `∃`. -/
theorem mem_quantifier_clauses (ρ : RzPred (S.prodAsm T)) (φ : RzPred S) (y : T.carrier) (r : A) :
    (r ∈ ρ.forallPred y ↔ ∀ (s t : A) (x : S.carrier),
      S.Realizes s x → T.Realizes t y → ∃ w ∈ papp₂ r s t, w ∈ ρ (x, y)) ∧
    (r ∈ ρ.existsPred y ↔ ∀ t : A, T.Realizes t y → ∃ u ∈ papp r t, ∃ x : S.carrier,
      (∃ v₁ ∈ papp fstComb u, S.Realizes v₁ x) ∧ (∃ v₂ ∈ papp sndComb u, v₂ ∈ ρ (x, y))) ∧
    (r ∈ φ.forallUnary ↔ ∀ (s : A) (x : S.carrier), S.Realizes s x → ∃ w ∈ papp r s, w ∈ φ x) ∧
    (r ∈ φ.existsUnary ↔ ∃ x : S.carrier,
      (∃ u ∈ papp fstComb r, S.Realizes u x) ∧ (∃ v ∈ papp sndComb r, v ∈ φ x)) :=
  ⟨RzPred.mem_forallPred_iff, RzPred.mem_existsPred_iff,
    RzPred.mem_forallUnary_iff, RzPred.mem_existsUnary_iff⟩

/-- Clause (12) of realizability logic characterizing equality `=_S`. -/
theorem mem_eqPred_clause (S : Assembly.{u, v} A) (x y : S.carrier) (r : A) :
    r ∈ RzPred.eqPred S (x, y) ↔ x = y := RzPred.mem_eqPred_iff

/-- Quotient Heyting algebra laws and projection-quantifier Galois connections on `RzPredQuot`. -/
theorem rzPredQuot_heyting_and_quantifiers (A' : ElementarySubPCA A)
    (φ ψ : RzPred S) (T : Assembly.{u, w} A) :
    RzPredQuot.mk A' (RzPred.bot S) = ⊥ ∧ RzPredQuot.mk A' (RzPred.top S) = ⊤ ∧
      RzPredQuot.mk A' (φ.andPred ψ) = RzPredQuot.mk A' φ ⊓ RzPredQuot.mk A' ψ ∧
      RzPredQuot.mk A' (φ.orPred ψ) = RzPredQuot.mk A' φ ⊔ RzPredQuot.mk A' ψ ∧
      RzPredQuot.mk A' (φ.impPred ψ) = RzPredQuot.mk A' φ ⇨ RzPredQuot.mk A' ψ ∧
      GaloisConnection (RzPredQuot.reindexHom (Assembly.sndHom A' S T))
        (RzPredQuot.forallQuot A' S T) ∧
      GaloisConnection (RzPredQuot.existsQuot A' S T)
        (RzPredQuot.reindexHom (Assembly.sndHom A' S T)) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    RzPredQuot.gc_reindexHom_forallQuot, RzPredQuot.gc_existsQuot_reindexHom⟩

end RealizabilityLogicClauses

/-! ### Section 3.3 opening: Partitioned assembly projectivity and covers in `RT(A, A')` -/

section PartitionedCoversAndToposPredicates

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Every partitioned assembly `P` is externally projective (`CategoryTheory.Projective`) and
internally projective (`(-)^{ι(P)}` preserves covers and admits local parametrized lifts) in
`RTObj A'`, and every object `X : RTObj.{u, v} A'` is covered by the partitioned assembly
`X.partCoverAsm` via `X.partCoverHom`. -/
theorem partitioned_asm_projective_and_cover
    {P : Assembly.{u, max u v} A} (hP : P.IsPartitioned) (X : RTObj.{u, v} A') :
    CategoryTheory.Projective (P.toRTObj A') ∧
      (∀ {U : RTObj.{u, w} A'} {V : RTObj.{u, z} A'} {e : RTHom A' U V},
        e.IsCover → (RTObj.expPartitionedMap hP e).IsCover) ∧
      X.partCoverAsm.IsPartitioned ∧ X.partCoverHom.IsCover :=
  ⟨hP.projective_toRTObj, fun he ↦ RTObj.isCover_expPartitionedMap hP he,
    X.isPartitioned_partCoverAsm, X.isCover_partCoverHom⟩

/-- An extensional realizability predicate on an object `X : RTObj.{u, v} A'` of the relative
realizability category `RT(A, A')`, consisting of a family `pred : X.carrier → Set A` closed under
`X.eqRel` via a realizer in `A'`. -/
structure RTPred (X : RTObj.{u, v} A') : Type (max u v) where
  /-- Underlying witness assignment on `X.carrier`. -/
  pred : X.carrier → Set A
  /-- Extensionality with respect to `X.eqRel` tracked by an element of `A'`. -/
  exists_extensional : ∃ r ∈ A', ∀ (x x' : X.carrier) (q a : A),
    q ∈ X.eqRel x x' → a ∈ pred x → ∃ b ∈ papp₂ r q a, b ∈ pred x'

/-- Instance reducibility between extensional predicates on objects `X` and `Y` of `RT(A, A')`. -/
@[expose] def RTInstanceLe (A' : ElementarySubPCA A)
    {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} (Φ : RTPred X) (Ψ : RTPred Y) : Prop :=
  ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ (x : X.carrier) (s : A), s ∈ X.extent x →
    ∃ y : Y.carrier, (∃ t ∈ papp ℓ₁ s, t ∈ Y.extent y) ∧
      ∀ p ∈ Ψ.pred y, ∃ w ∈ papp₂ ℓ₂ s p, w ∈ Φ.pred x

/-- Mutual instance reducibility between extensional predicates in `RT(A, A')`. -/
@[expose] def RTInstanceEquiv (A' : ElementarySubPCA A)
    {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} (Φ : RTPred X) (Ψ : RTPred Y) : Prop :=
  RTInstanceLe A' Φ Ψ ∧ RTInstanceLe A' Ψ Φ

/-- Every realizability predicate `φ : RzPred S` on an assembly `S` is automatically extensional on
`S.toRTObj A'` (since equality in `S.toRTObj A'` forces carrier equality). -/
@[expose] def RTPred.ofRzPred (A' : ElementarySubPCA A) {S : Assembly.{u, v} A}
    (φ : RzPred S) : RTPred (S.toRTObj A') where
  pred := φ
  exists_extensional := ⟨falseComb, falseComb_mem A', fun _ _ _ a hq ha ↦
    ⟨a, by simp, (Assembly.mem_eqRel_toRTObj_iff.mp hq).1 ▸ ha⟩⟩

/-- Canonical pullback of `Φ : RTPred X` along `X.partCoverHom` to a realizability predicate on the
partitioned assembly `X.partCoverAsm`. -/
@[expose] def RTPred.toPartCoverRzPred {X : RTObj.{u, v} A'} (Φ : RTPred X) :
    RzPred X.partCoverAsm :=
  ⟨fun xp ↦ Φ.pred xp.1.1⟩

/-- Every extensional predicate `Φ : RTPred X` on any object `X` of `RT(A, A')` is
instance-equivalent to the assembly predicate `Φ.toPartCoverRzPred` on the partitioned assembly
`X.partCoverAsm`. -/
theorem RTPred.partCover_rtInstanceEquiv {X : RTObj.{u, v} A'} (Φ : RTPred X) :
    RTInstanceEquiv A' Φ (RTPred.ofRzPred A' Φ.toPartCoverRzPred) :=
  ⟨⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun x s hs ↦
      ⟨⟨(x, s), hs⟩, ⟨s, by simp, Assembly.mem_extent_toRTObj_iff.mpr rfl⟩,
        fun p hp ↦ ⟨p, by simp, hp⟩⟩⟩,
   ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun xp s hs ↦ by
      have hseq : s = xp.1.2 := Assembly.mem_extent_toRTObj_iff.mp hs
      exact ⟨xp.1.1, ⟨s, by simp, hseq ▸ xp.2⟩, fun p hp ↦ ⟨p, by simp, hp⟩⟩⟩⟩

private def nablaOmegaCoverFuncRel (A' : ElementarySubPCA A) :
    RTFuncRel ((Assembly.nabla A (ULift.{v} (Set A))).toRTObj A') (omegaRTObj.{u, v} A') where
  rel θ P := (omegaRTObj.{u, v} A').eqRel θ P
  exists_strict_left := ⟨iComb, iComb_mem A', fun θ _ u _ ↦
    ⟨u, by simp, Assembly.mem_extent_toRTObj_iff.mpr (Assembly.realizes_nabla u θ)⟩⟩
  exists_strict_right := ⟨(omegaRTObj.{u, v} A').extentRightComb,
    (omegaRTObj.{u, v} A').extentRightComb_mem,
    fun _ _ _ hu ↦ (omegaRTObj.{u, v} A').extent_right_of_eqRel hu⟩
  exists_extensional := ⟨abst₃ (.app (.app (.const (omegaRTObj.{u, v} A').transComb) (.var 2))
      (.var 1)),
    abst₃_mem ⟨⟨(omegaRTObj.{u, v} A').transComb_mem, trivial⟩, trivial⟩,
    fun _ _ _ _ p q u hp hq hu ↦ by
      obtain ⟨rfl, _⟩ := Assembly.mem_eqRel_toRTObj_iff.mp hp
      obtain ⟨d, hd, hd_mem⟩ := (omegaRTObj.{u, v} A').trans_eqRel hu hq
      exact ⟨d, mem_papp₃_abst₃ (ev_app₂ (sm _) (sm u) (sm q) hd), hd_mem⟩⟩
  exists_singleValued := ⟨abst₂ (.app (.app (.const (omegaRTObj.{u, v} A').transComb)
      (.app (.const (omegaRTObj.{u, v} A').symmComb) (.var 0))) (.var 1)),
    abst₂_mem ⟨⟨(omegaRTObj.{u, v} A').transComb_mem,
      (omegaRTObj.{u, v} A').symmComb_mem, trivial⟩, trivial⟩,
    fun _ _ _ u v hu hv ↦ by
      obtain ⟨u', hu', hu'_mem⟩ := (omegaRTObj.{u, v} A').symm_eqRel hu
      obtain ⟨d, hd, hd_mem⟩ := (omegaRTObj.{u, v} A').trans_eqRel hu'_mem hv
      exact ⟨d, mem_papp₂_abst₂ (ev_app₂ (sm _) (ev_app (sm _) (sm u) hu') (sm v) hd), hd_mem⟩⟩
  exists_total := ⟨kApp (pair iComb iComb),
    A'.kApp_mem (pair_mem (iComb_mem A') (iComb_mem A')),
    fun θ _ _ ↦ ⟨θ, pair iComb iComb, by simp,
      ⟨iComb, by simp, fun a ha ↦ ⟨a, by simp, ha⟩⟩,
      ⟨iComb, by simp, fun a ha ↦ ⟨a, by simp, ha⟩⟩⟩⟩

/-- Canonical morphism `∇(𝒫(A)) → Ω` in `RT(A, A')` covering `omegaRTObj`. -/
def nablaOmegaCoverHom (A' : ElementarySubPCA A) :
    RTHom A' ((Assembly.nabla A (ULift.{v} (Set A))).toRTObj A') (omegaRTObj.{u, v} A') :=
  RTHom.mk (nablaOmegaCoverFuncRel A')

private lemma nablaOmegaCoverHom_def (A' : ElementarySubPCA A) :
    nablaOmegaCoverHom.{u, v} A' = RTHom.mk (nablaOmegaCoverFuncRel A') := rfl

/-- The canonical morphism `nablaOmegaCoverHom A' : ∇(𝒫(A)) → Ω` is a cover in `RT(A, A')`. -/
theorem isCover_nablaOmegaCoverHom (A' : ElementarySubPCA A) :
    (nablaOmegaCoverHom.{u, v} A').IsCover := by
  rw [nablaOmegaCoverHom_def, RTHom.isCover_mk_iff, RTFuncRel.isCover_iff]
  exact ⟨iComb, iComb_mem A', fun P q hq ↦ ⟨P, q, by simp, hq⟩⟩

end PartitionedCoversAndToposPredicates

end Papers.arxiv_2106_01734

end
