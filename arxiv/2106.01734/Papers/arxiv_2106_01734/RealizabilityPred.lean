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

public import Papers.arxiv_2106_01734.RealizabilityModel

/-!
# Instance Degrees in Assemblies

This file formalizes Section 3.3 of Andrej Bauer, *Instance reducibility and Weihrauch degrees*
(`arXiv:2106.01734v5`, `realizability.tex`), under standard Lean axioms. Given bundled realizability
predicates `P = (S, φ)` and `Q = (T, ψ)` on assemblies over a partial combinatory algebra `A`, we
establish the equivalence between the single-realizer realizability interpretation of
`∀ x : S, ∃ y : T, ψ(y) → φ(x)` and the two-realizer reduction `RzInstanceLe A' P Q`, construct the
quotient poset `AsmInstanceDegree.{u, v} A'`, lift Excluded Middle `rzLemAsmPred` along
`∇(𝒫(A)) → Ω`, prove the `¬¬`-density characterizations, and equip `AsmInstanceDegree.{u, u} A'`
with its explicit Heyting algebra structure and assembly-indexed coproduct suprema.

## Main declarations

* `AsmPred`, `RzInstanceLeLogic`, `RzInstanceLe`, `rzInstanceLeLogic_iff_rzInstanceLe`,
  `RzInstanceEquiv`, `AsmInstanceDegree`, `AsmPred.pullback`: bundled realizability predicates,
  single- vs two-realizer instance reducibility, quotient degrees, and tracked pullbacks.
* `rzLemPred`, `rzLemAsmPred`, `AsmPred.IsNotNotDense`,
  `AsmPred.isNotNotDense_iff_forall_nonempty`, `rzInstanceLe_rzLemAsmPred_iff_forall_nonempty`,
  `AsmInstanceDegree.lem`, `AsmInstanceDegree.IsNotNotDense`, `AsmInstanceDegree.le_lem_iff`:
  realizability Excluded Middle on `∇(𝒫(A))` and characterizations of `¬¬`-dense degrees.
* `AsmPred.ibot`, `AsmPred.itop`, `AsmPred.trueUnit`, `AsmPred.isup`, `AsmPred.iinf`,
  `AsmPred.rzHeytingFormula`, `AsmPred.rzHeytingAsm`, `AsmPred.rzHeyting`,
  `AsmPred.iinf_rzInstanceLe_iff_le_rzHeyting`, `AsmInstanceDegree.instHeytingAlgebra`:
  bottom, top, binary joins and meets, explicit Heyting implication `S ⇒_I T`, and quotient
  `HeytingAlgebra` instance.
* `rzSigmaSupAsmPred`, `le_rzSigmaSupAsmPred`, `rzSigmaSupAsmPred_le_iff`: assembly-indexed
  coproduct suprema `(∐_{i ∈ I} S_i, (i, x) ↦ φ_i(x))`.

## Source correspondence

* Section 3.3 (`realizability.tex`, ``):
  - Topos-to-assembly bridge and Proposition 3.4 (``, lines 190–211):
    `AsmPred`, `AsmPred.toRTPred`, `rtInstanceLe_toRTPred_iff`, `exists_asmPred_rtInstanceEquiv`,
    `RzInstanceLeLogic`, `RzInstanceLe`, `rzInstanceLeLogic_iff_rzInstanceLe`, `RzInstanceEquiv`,
    `AsmInstanceDegree`.
  - Realizability Excluded Middle and Propositions 3.5–3.6 (``,
    lines 215–248): `rzLemPred`, `rzLemPred_empty`, `rzLemPred_of_nonempty`, `rzLemAsmPred`,
    `AsmPred.IsNotNotDense`, `AsmPred.isNotNotDense_iff_forall_nonempty`,
    `rzInstanceLe_rzLemAsmPred_iff_forall_nonempty`, `rzInstanceLe_rzLemAsmPred_iff_isNotNotDense`,
    `AsmInstanceDegree.lem`, `AsmInstanceDegree.le_lem_iff`.
  - Heyting implication and assembly-indexed coproduct suprema (lines 250–281): `AsmPred.ibot`,
    `AsmPred.itop`, `AsmPred.trueUnit`, `AsmPred.isup`, `AsmPred.iinf`, `AsmPred.rzHeytingAsm`,
    `AsmPred.rzHeyting`, `AsmPred.iinf_rzInstanceLe_iff_le_rzHeyting`,
    `AsmInstanceDegree.instHeytingAlgebra`, `rzSigmaSupAsmPred`, `le_rzSigmaSupAsmPred`,
    `rzSigmaSupAsmPred_le_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

open Realizability PartialCombinatoryAlgebra

universe u v w z

section CombinatorHelpers

variable {A : Type u} [PartialCombinatoryAlgebra A]

private abbrev sm := @Part.mem_some A

private lemma ev_app {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp a b) :
    c ∈ (PCATerm.app t₁ t₂).eval e := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma ev_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {e : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval e) (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ papp₂ f a b) :
    c ∈ (PCATerm.app (.app t₀ t₁) t₂).eval e :=
  let ⟨_, hm, hmc⟩ := mem_papp₂_iff.mp hc; ev_app (ev_app hf ha hm) hb hmc

private lemma ev_app₃ {n : ℕ} {t₀ t₁ t₂ t₃ : PCATerm A n} {e : Fin n → A} {f a b c d : A}
    (hf : f ∈ t₀.eval e) (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) (hc : c ∈ t₃.eval e)
    (hd : d ∈ papp₃ f a b c) : d ∈ (PCATerm.app (.app (.app t₀ t₁) t₂) t₃).eval e :=
  let ⟨_, hm, hmd⟩ := mem_papp₃_iff.mp hd; ev_app (ev_app₂ hf ha hb hm) hc hmd

private lemma ev_pair {n : ℕ} {t₁ t₂ : PCATerm A n} {e : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval e) (hb : b ∈ t₂.eval e) :
    pair a b ∈ (PCATerm.app (.app (.const pairComb) t₁) t₂).eval e := ev_app₂ (sm _) ha hb (by simp)

private lemma mem_papp_of_etaExpand₂ {ℓ s f u w : A} (hf : f ∈ papp (etaExpand₂ ℓ) s)
    (hw : w ∈ papp₂ ℓ s u) : w ∈ papp f u := by
  have hm := mem_papp₂_etaExpand₂ hw; rwa [papp₂_def, Part.eq_some_iff.mpr hf, Part.bind_some] at hm

private def pairTag (k : ℕ) : A :=
  abst₁ (.app (.app (.const pairComb) (.const (numeral k))) (.var 0))

private lemma pairTag_mem (A' : ElementarySubPCA A) (k : ℕ) : (pairTag k : A) ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', numeral_mem A' k⟩, trivial⟩

private lemma mem_papp_pairTag (k : ℕ) (u : A) : pair (numeral k) u ∈ papp (pairTag k) u :=
  mem_papp_abst₁ (ev_pair (sm _) (sm u))

private def caseTagTerm : PCATerm A 3 :=
  .app (.app (.app (.app (.const branchZeroComb) (.app (.const fstComb) (.var 2)))
    (.app (.const kComb) (.var 0))) (.app (.const kComb) (.var 1))) (.app (.const sndComb) (.var 2))

private def caseTagComb : A := abst₃ caseTagTerm

private lemma caseTagComb_mem (A' : ElementarySubPCA A) : (caseTagComb : A) ∈ A' :=
  abst₃_mem ⟨⟨⟨⟨branchZeroComb_mem A', fstComb_mem A', trivial⟩, A'.kComb_mem, trivial⟩,
    A'.kComb_mem, trivial⟩, sndComb_mem A', trivial⟩

private def caseTag (f g : A) : A := abst₃App₂ caseTagTerm f g

private lemma mem_papp₂_caseTagComb (f g : A) : caseTag f g ∈ papp₂ caseTagComb f g :=
  Part.eq_some_iff.mp (papp₂_abst₃ caseTagTerm f g)

private lemma caseTag_mem {A' : ElementarySubPCA A} {f g : A} (hf : f ∈ A') (hg : g ∈ A') :
    caseTag f g ∈ A' := A'.papp₂_mem (caseTagComb_mem A') hf hg (mem_papp₂_caseTagComb f g)

private lemma mem_papp_caseTag_of_branch {k : ℕ} {f g s u b w : A}
    (hk : papp fstComb s = Part.some (numeral k)) (hu : u ∈ papp sndComb s)
    (hb : b ∈ papp₃ branchZeroComb (numeral k) (kApp f) (kApp g)) (hw : w ∈ papp b u) :
    w ∈ papp (caseTag f g) s :=
  mem_papp_abst₃App₂ <| ev_app (ev_app₃ (sm _) (ev_app (sm _) (sm s) (Part.eq_some_iff.mp hk))
    (ev_app (sm _) (sm f) (Part.eq_some_iff.mp (papp_kComb f)))
    (ev_app (sm _) (sm g) (Part.eq_some_iff.mp (papp_kComb g))) hb) (ev_app (sm _) (sm s) hu) hw

private lemma mem_papp_caseTag_zero {f g s u w : A} (h0 : papp fstComb s = Part.some (numeral 0))
    (hu : u ∈ papp sndComb s) (hw : w ∈ papp f u) : w ∈ papp (caseTag f g) s :=
  mem_papp_caseTag_of_branch h0 hu (mem_papp₃_branchZeroComb_zero (by simp)) hw

private lemma mem_papp_caseTag_one {f g s v w : A} (h1 : papp fstComb s = Part.some (numeral 1))
    (hv : v ∈ papp sndComb s) (hw : w ∈ papp g v) : w ∈ papp (caseTag f g) s :=
  mem_papp_caseTag_of_branch h1 hv (mem_papp₃_branchZeroComb_succ (n := 0) (by simp)) hw

private def swapOrComb : A := caseTag (pairTag 1) (pairTag 0)

private lemma swapOrComb_mem (A' : ElementarySubPCA A) : (swapOrComb : A) ∈ A' :=
  caseTag_mem (pairTag_mem A' 1) (pairTag_mem A' 0)

private lemma mem_papp_swapOrComb {S₁ : Assembly.{u, v} A} {S₂ : Assembly.{u, w} A}
    {φ₁ ψ₁ : RzPred S₁} {φ₂ ψ₂ : RzPred S₂} {x₁ : S₁.carrier} {x₂ : S₂.carrier} {w : A}
    (hφ : φ₁ x₁ = φ₂ x₂) (hψ : ψ₁ x₁ = ψ₂ x₂) (hw : w ∈ (φ₁.orPred ψ₁) x₁) :
    ∃ w' ∈ papp swapOrComb w, w' ∈ (ψ₂.orPred φ₂) x₂ := by
  rcases RzPred.mem_orPred_iff.mp hw with ⟨h0, u, hu, huφ⟩ | ⟨h1, v, hv, hvψ⟩
  · exact ⟨pair (numeral 1) u, mem_papp_caseTag_zero h0 hu (mem_papp_pairTag 1 u),
      RzPred.pair_one_mem_orPred ψ₂ (hφ ▸ huφ)⟩
  · exact ⟨pair (numeral 0) v, mem_papp_caseTag_one h1 hv (mem_papp_pairTag 0 v),
      RzPred.pair_zero_mem_orPred φ₂ (hψ ▸ hvψ)⟩

end CombinatorHelpers

/-! ### Bundled realizability predicates, instance reducibility, and degrees -/

/-- A bundled realizability predicate `(S, φ)` over a partial combinatory algebra `A`. -/
structure AsmPred.{u', v'} (A : Type u') [PartialCombinatoryAlgebra A] :
    Type (max u' (v' + 1)) where
  /-- Underlying assembly `S`. -/
  asm : Assembly.{u', v'} A
  /-- Realizability predicate `φ : |S| → Set A` on `asm`. -/
  pred : RzPred asm

namespace AsmPred

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Coercion allowing a bundled `AsmPred` `P` to be applied directly to `x : P.asm.carrier`. -/
instance instCoeFun : CoeFun (AsmPred.{u, v} A) (fun P ↦ P.asm.carrier → Set A) := ⟨fun P ↦ P.pred⟩

@[simp, grind =] theorem mk_apply (S : Assembly.{u, v} A) (φ : RzPred S) (x : S.carrier) :
    (AsmPred.mk S φ) x = φ x := by rfl

/-- Embedding of `P : AsmPred.{u, v} A` as an extensional predicate on `P.asm.toRTObj A'`. -/
@[expose] def toRTPred (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) :
    RTPred (P.asm.toRTObj A') :=
  RTPred.ofRzPred A' P.pred

end AsmPred

section InstanceReducibility

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Single-realizer realizability interpretation of `∀ x : S, ∃ y : T, ψ(y) → φ(x)` in `A'`. -/
@[expose] def RzInstanceLeLogic (A' : ElementarySubPCA A)
    (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : Prop :=
  ∃ r ∈ A', ∀ (x : P.asm.carrier) (s : A), P.asm.Realizes s x → ∃ u ∈ papp r s, ∃ y : Q.asm.carrier,
    (∃ t ∈ papp fstComb u, Q.asm.Realizes t y) ∧
    (∃ q ∈ papp sndComb u, q ∈ rzTruthImp (Q.pred y) (P.pred x))

@[simp, grind =] theorem rzInstanceLeLogic_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RzInstanceLeLogic A' P Q ↔ ∃ r ∈ A', ∀ (x : P.asm.carrier) (s : A), P.asm.Realizes s x →
      ∃ u ∈ papp r s, ∃ y : Q.asm.carrier, (∃ t ∈ papp fstComb u, Q.asm.Realizes t y) ∧
        (∃ q ∈ papp sndComb u, q ∈ rzTruthImp (Q.pred y) (P.pred x)) := Iff.rfl

/-- `RzInstanceLeLogic A' P Q` coincides with existence of an `A'`-realizer in `forallUnary` of the
nested `existsUnary` implication formula. -/
theorem rzInstanceLeLogic_iff_forallUnary {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RzInstanceLeLogic A' P Q ↔ ∃ r ∈ A', r ∈ RzPred.forallUnary (S := P.asm)
      ⟨fun x ↦ RzPred.existsUnary (S := Q.asm) ⟨fun y ↦ rzTruthImp (Q.pred y) (P.pred x)⟩⟩ := by
  rw [rzInstanceLeLogic_iff]; simp only [RzPred.mem_forallUnary_iff, RzPred.mem_existsUnary_iff]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun s x ↦ h x s⟩, fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun x s ↦ h s x⟩⟩

/-- Two-realizer instance reducibility `(S, φ) ≤_I (T, ψ)` in assemblies relative to `A'`. -/
@[expose] def RzInstanceLe (A' : ElementarySubPCA A)
    (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : Prop :=
  ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ (x : P.asm.carrier) (s : A), P.asm.Realizes s x →
    ∃ y : Q.asm.carrier, (∃ t ∈ papp ℓ₁ s, Q.asm.Realizes t y) ∧
      ∀ p ∈ Q.pred y, ∃ w ∈ papp₂ ℓ₂ s p, w ∈ P.pred x

@[simp, grind =] theorem rzInstanceLe_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RzInstanceLe A' P Q ↔ ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A', ∀ (x : P.asm.carrier) (s : A),
      P.asm.Realizes s x → ∃ y : Q.asm.carrier, (∃ t ∈ papp ℓ₁ s, Q.asm.Realizes t y) ∧
        ∀ p ∈ Q.pred y, ∃ w ∈ papp₂ ℓ₂ s p, w ∈ P.pred x := Iff.rfl

/-- Topos-level `RTInstanceLe` restricts on assembly objects directly to `RzInstanceLe`. -/
@[simp, grind =] theorem rtInstanceLe_toRTPred_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RTInstanceLe A' (P.toRTPred A') (Q.toRTPred A') ↔ RzInstanceLe A' P Q :=
  ⟨fun ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩ ↦ ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun x s hs ↦
      let ⟨y, ⟨t, ht, hty⟩, hb⟩ := h x s (Assembly.mem_extent_toRTObj_iff.mpr hs)
      ⟨y, ⟨t, ht, Assembly.mem_extent_toRTObj_iff.mp hty⟩, hb⟩⟩,
   fun ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩ ↦ ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, fun x s hs ↦
      let ⟨y, ⟨t, ht, hty⟩, hb⟩ := h x s (Assembly.mem_extent_toRTObj_iff.mp hs)
      ⟨y, ⟨t, ht, Assembly.mem_extent_toRTObj_iff.mpr hty⟩, hb⟩⟩⟩

/-- Every extensional predicate on an object `X` of `RT(A, A')` is `RTInstanceEquiv` to a bundled
realizability predicate on a partitioned assembly. -/
theorem exists_asmPred_rtInstanceEquiv {X : RTObj.{u, v} A'} (Φ : RTPred X) :
    ∃ P : AsmPred.{u, max u v} A, P.asm.IsPartitioned ∧ RTInstanceEquiv A' Φ (P.toRTPred A') :=
  ⟨⟨X.partCoverAsm, Φ.toPartCoverRzPred⟩, X.isPartitioned_partCoverAsm, Φ.partCover_rtInstanceEquiv⟩

/-- Equivalence between the single-realizer logical interpretation `RzInstanceLeLogic A' P Q` and
the two-realizer description `RzInstanceLe A' P Q`, via `ℓ₁ = [a] fst · (r · a)`,
`ℓ₂ = [a] snd · (r · a)` and `r = [a] ⟨ℓ₁ · a, η(ℓ₂) · a⟩`. -/
theorem rzInstanceLeLogic_iff_rzInstanceLe {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RzInstanceLeLogic A' P Q ↔ RzInstanceLe A' P Q := by
  constructor
  · rintro ⟨r, hr, h⟩; refine ⟨abst₁ (.app (.const fstComb) (.app (.const r) (.var 0))),
      abst₁_mem ⟨fstComb_mem A', hr, trivial⟩, abst₁ (.app (.const sndComb)
        (.app (.const r) (.var 0))), abst₁_mem ⟨sndComb_mem A', hr, trivial⟩, fun x s hs ↦ ?_⟩
    obtain ⟨u, hu, y, ⟨t, ht, hty⟩, ⟨q, hq, hqimp⟩⟩ := h x s hs
    refine ⟨y, ⟨t, mem_papp_abst₁ (ev_app (sm _) (ev_app (sm _) (sm s) hu) ht), hty⟩, fun p hp ↦ ?_⟩
    obtain ⟨w, hw, hwP⟩ := mem_rzTruthImp_iff.mp hqimp p hp
    exact ⟨w, mem_papp₂_iff.mpr
      ⟨q, mem_papp_abst₁ (ev_app (sm _) (ev_app (sm _) (sm s) hu) hq), hw⟩, hwP⟩
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h⟩
    refine ⟨abst₁ (.app (.app (.const pairComb) (.app (.const ℓ₁) (.var 0)))
        (.app (.const (etaExpand₂ ℓ₂)) (.var 0))),
      abst₁_mem ⟨⟨pairComb_mem A', hℓ₁, trivial⟩, etaExpand₂_mem hℓ₂, trivial⟩, fun x s hs ↦ ?_⟩
    obtain ⟨y, ⟨t, ht, hty⟩, hback⟩ := h x s hs
    obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ s)
    refine ⟨pair t q, mem_papp_abst₁ (ev_pair (ev_app (sm _) (sm s) ht) (ev_app (sm _) (sm s) hq)),
      y, ⟨t, by simp, hty⟩, ⟨q, by simp, mem_rzTruthImp_iff.mpr fun p hp ↦ ?_⟩⟩
    obtain ⟨w, hw, hwP⟩ := hback p hp; exact ⟨w, mem_papp_of_etaExpand₂ hq hw, hwP⟩

/-- Reflexivity of `RzInstanceLe A'`. -/
theorem RzInstanceLe.refl (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) : RzInstanceLe A' P P :=
  ⟨iComb, iComb_mem A', falseComb, falseComb_mem A',
    fun x s hs ↦ ⟨x, ⟨s, by simp, hs⟩, fun p hp ↦ ⟨p, by simp, hp⟩⟩⟩

/-- Transitivity of `RzInstanceLe A'`. -/
theorem RzInstanceLe.trans {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} {R : AsmPred.{u, z} A}
    (hPQ : RzInstanceLe A' P Q) (hQR : RzInstanceLe A' Q R) : RzInstanceLe A' P R := by
  rcases hPQ with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h₁⟩; rcases hQR with ⟨m₁, hm₁, m₂, hm₂, h₂⟩
  refine ⟨bCombApp₂ m₁ ℓ₁, bCombApp₂_mem hm₁ hℓ₁, abst₂ (.app (.app (.const ℓ₂) (.var 0))
      (.app (.app (.const m₂) (.app (.const ℓ₁) (.var 0))) (.var 1))),
    abst₂_mem ⟨⟨hℓ₂, trivial⟩, ⟨hm₂, hℓ₁, trivial⟩, trivial⟩, fun x s hs ↦ ?_⟩
  obtain ⟨y, ⟨t, ht, hty⟩, hb₁⟩ := h₁ x s hs; obtain ⟨z, ⟨u, hu, huz⟩, hb₂⟩ := h₂ y t hty
  refine ⟨z, ⟨u, mem_papp_bCombApp₂ ht hu, huz⟩, fun q hq ↦ ?_⟩
  obtain ⟨p, hp, hpQ⟩ := hb₂ q hq; obtain ⟨w, hw, hwP⟩ := hb₁ p hpQ
  exact ⟨w, mem_papp₂_abst₂
    (ev_app₂ (sm ℓ₂) (sm s) (ev_app₂ (sm m₂) (ev_app (sm ℓ₁) (sm s) ht) (sm q) hp) hw), hwP⟩

/-- Enlarging the elementary sub-PCA `A₁' ≤ A₂'` preserves `RzInstanceLe`. -/
theorem RzInstanceLe.mono_subPCA {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} (h : RzInstanceLe A₁' P Q) :
    RzInstanceLe A₂' P Q := let ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hred⟩ := h; ⟨ℓ₁, hA hℓ₁, ℓ₂, hA hℓ₂, hred⟩

/-- Mutual instance reducibility between bundled realizability predicates. -/
@[expose] def RzInstanceEquiv (A' : ElementarySubPCA A)
    (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : Prop :=
  RzInstanceLe A' P Q ∧ RzInstanceLe A' Q P

@[simp, grind =] theorem rzInstanceEquiv_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} :
    RzInstanceEquiv A' P Q ↔ RzInstanceLe A' P Q ∧ RzInstanceLe A' Q P := Iff.rfl

/-- Reflexivity of `RzInstanceEquiv A'`. -/
theorem RzInstanceEquiv.refl (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) :
    RzInstanceEquiv A' P P := ⟨.refl A' P, .refl A' P⟩

/-- Symmetry of `RzInstanceEquiv A'`. -/
theorem RzInstanceEquiv.symm {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    (h : RzInstanceEquiv A' P Q) : RzInstanceEquiv A' Q P := ⟨h.2, h.1⟩

/-- Transitivity of `RzInstanceEquiv A'`. -/
theorem RzInstanceEquiv.trans {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} {R : AsmPred.{u, z} A}
    (hPQ : RzInstanceEquiv A' P Q) (hQR : RzInstanceEquiv A' Q R) : RzInstanceEquiv A' P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- Enlarging the elementary sub-PCA preserves `RzInstanceEquiv`. -/
theorem RzInstanceEquiv.mono_subPCA {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} (h : RzInstanceEquiv A₁' P Q) :
    RzInstanceEquiv A₂' P Q := ⟨h.1.mono_subPCA hA, h.2.mono_subPCA hA⟩

/-- Setoid of bundled realizability predicates modulo `RzInstanceEquiv A'`. -/
@[expose] def asmPredSetoid (A' : ElementarySubPCA A) : Setoid (AsmPred.{u, v} A) where
  r := RzInstanceEquiv A'
  iseqv := ⟨RzInstanceEquiv.refl A', RzInstanceEquiv.symm, RzInstanceEquiv.trans⟩

theorem asmPredSetoid_r {P Q : AsmPred.{u, v} A} :
    (asmPredSetoid A').r P Q ↔ RzInstanceEquiv A' P Q := Iff.rfl

end InstanceReducibility

/-- Quotient poset of instance degrees of realizability predicates on assemblies in `Asm(A, A')`. -/
@[expose] def AsmInstanceDegree.{u', v'} {A : Type u'} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type (max u' (v' + 1)) := Quotient (asmPredSetoid.{u', v'} A')

section DegreeAndPullback

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

namespace AsmInstanceDegree

/-- Equivalence class (instance degree) of a bundled realizability predicate `P`. -/
@[expose] def mk (P : AsmPred.{u, v} A) : AsmInstanceDegree.{u, v} A' :=
  Quotient.mk (asmPredSetoid A') P

@[simp, grind =] theorem mk_eq_mk_iff {P Q : AsmPred.{u, v} A} :
    mk (A' := A') P = mk (A' := A') Q ↔ RzInstanceEquiv A' P Q :=
  Quotient.eq (r := asmPredSetoid A')

/-- Quotient induction principle for `AsmInstanceDegree`. -/
@[elab_as_elim] theorem ind {motive : AsmInstanceDegree.{u, v} A' → Prop}
    (h : ∀ P : AsmPred.{u, v} A, motive (mk P)) (d : AsmInstanceDegree.{u, v} A') : motive d :=
  Quotient.ind h d

/-- Partial order on `AsmInstanceDegree.{u, v} A'` induced by `RzInstanceLe A'`. -/
instance instPartialOrder : PartialOrder (AsmInstanceDegree.{u, v} A') where
  le := Quotient.lift₂ (RzInstanceLe A') fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl := ind (RzInstanceLe.refl A')
  le_trans d₁ d₂ d₃ := Quotient.inductionOn₃ d₁ d₂ d₃ fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm d₁ d₂ := Quotient.inductionOn₂ d₁ d₂ fun _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr ⟨h₁, h₂⟩

@[simp, grind =] theorem mk_le_mk_iff {P Q : AsmPred.{u, v} A} :
    mk (A' := A') P ≤ mk (A' := A') Q ↔ RzInstanceLe A' P Q := Iff.rfl

end AsmInstanceDegree

/-- A tracked morphism `f : P.asm → Q.asm` satisfying `Q (f x) ⊆ P x` induces
`RzInstanceLe A' P Q`. -/
theorem AsmPred.le_of_hom {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    (f : AssemblyHom A' P.asm Q.asm) (hf : ∀ x, Q.pred (f x) ⊆ P.pred x) : RzInstanceLe A' P Q :=
  ⟨f.tracker, f.tracker_mem, falseComb, falseComb_mem A', fun x s hs ↦
    let ⟨t, ht, htf⟩ := f.tracker_realizes hs
    ⟨f x, ⟨t, ht, htf⟩, fun p hp ↦ ⟨p, by simp, hf x hp⟩⟩⟩

/-- Pullback `(S, φ ∘ f)` of `Q : AsmPred.{u, w} A` along `f : AssemblyHom A' S Q.asm`. -/
@[expose] def AsmPred.pullback {S : Assembly.{u, v} A}
    (Q : AsmPred.{u, w} A) (f : AssemblyHom A' S Q.asm) : AsmPred.{u, v} A := ⟨S, Q.pred.reindex f⟩

@[simp, grind =] theorem AsmPred.pullback_apply {S : Assembly.{u, v} A}
    (Q : AsmPred.{u, w} A) (f : AssemblyHom A' S Q.asm) (x : S.carrier) :
    (Q.pullback f) x = Q (f x) := by simp [AsmPred.pullback]

/-- Pulling back `Q` along any tracked morphism `f` satisfies `RzInstanceLe A' (Q.pullback f) Q`. -/
theorem AsmPred.pullback_le {S : Assembly.{u, v} A}
    (Q : AsmPred.{u, w} A) (f : AssemblyHom A' S Q.asm) : RzInstanceLe A' (Q.pullback f) Q :=
  AsmPred.le_of_hom f fun x _ hp ↦ (RzPred.reindex_apply (S := S) f Q.pred x).symm ▸ hp

/-- If `f` admits a tracked section `g`, then `RzInstanceLe A' Q (Q.pullback f)`. -/
theorem AsmPred.le_pullback_of_rightInverse {S : Assembly.{u, v} A} {Q : AsmPred.{u, w} A}
    {f : AssemblyHom A' S Q.asm} {g : AssemblyHom A' Q.asm S}
    (hgf : Function.RightInverse g f) : RzInstanceLe A' Q (Q.pullback f) :=
  AsmPred.le_of_hom g fun y _ hp ↦ by
    have hp' : _ ∈ Q.pred (f (g y)) := RzPred.reindex_apply (S := S) f Q.pred (g y) ▸ hp
    rwa [hgf y] at hp'

/-- Pulling back along a split tracked epimorphism preserves `RzInstanceEquiv`. -/
theorem AsmPred.pullback_equiv_of_rightInverse {S : Assembly.{u, v} A} {Q : AsmPred.{u, w} A}
    {f : AssemblyHom A' S Q.asm} {g : AssemblyHom A' Q.asm S}
    (hgf : Function.RightInverse g f) : RzInstanceEquiv A' (Q.pullback f) Q :=
  ⟨Q.pullback_le f, Q.le_pullback_of_rightInverse hgf⟩

end DegreeAndPullback

/-! ### Excluded middle on `∇(𝒫(A))` and `¬¬`-dense realizability predicates -/

section ExcludedMiddlePred

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Realizability Excluded Middle `LEM(θ) = {⟨n̄, r⟩ | (n = 1 ∧ r ∈ θ) ∨ (n = 0 ∧ θ = ∅)}`. -/
@[expose] def rzLemPred (θ : Set A) : Set A :=
  { q : A | ∃ (n : ℕ) (r : A), q = pair (numeral n) r ∧ ((n = 1 ∧ r ∈ θ) ∨ (n = 0 ∧ θ = ∅)) }

@[simp, grind =] theorem mem_rzLemPred_iff {θ : Set A} {q : A} : q ∈ rzLemPred θ ↔
    ∃ (n : ℕ) (r : A), q = pair (numeral n) r ∧ ((n = 1 ∧ r ∈ θ) ∨ (n = 0 ∧ θ = ∅)) := Iff.rfl

/-- At `θ = ∅`, `rzLemPred ∅` consists of all pairs `⟨0̄, r⟩` for `r : A`. -/
theorem rzLemPred_empty :
    rzLemPred (∅ : Set A) = { q : A | ∃ r : A, q = pair (numeral 0) r } :=
  Set.ext fun _ ↦ ⟨fun ⟨_, r, hq, h⟩ ↦ ⟨r, h.elim (fun h1 ↦ False.elim h1.2) (fun h0 ↦ h0.1 ▸ hq)⟩,
    fun ⟨r, hq⟩ ↦ ⟨0, r, hq, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- When `θ` is nonempty, `rzLemPred θ` consists of all pairs `⟨1̄, r⟩` with `r ∈ θ`. -/
theorem rzLemPred_of_nonempty {θ : Set A} (hθ : θ.Nonempty) :
    rzLemPred θ = { q : A | ∃ r ∈ θ, q = pair (numeral 1) r } :=
  Set.ext fun _ ↦ ⟨fun ⟨_, r, hq, h⟩ ↦ h.elim (fun ⟨hn, hr⟩ ↦ ⟨r, hr, hn ▸ hq⟩)
      (fun ⟨_, he⟩ ↦ False.elim (hθ.ne_empty he)), fun ⟨r, hr, hq⟩ ↦ ⟨1, r, hq, Or.inl ⟨rfl, hr⟩⟩⟩

/-- `rzLemPred θ` is nonempty for every truth value `θ : Set A`. -/
theorem rzLemPred_nonempty (θ : Set A) : (rzLemPred θ).Nonempty :=
  θ.eq_empty_or_nonempty.elim (fun h ↦ h ▸ ⟨_, 0, kComb, rfl, Or.inr ⟨rfl, rfl⟩⟩)
    fun ⟨r, hr⟩ ↦ ⟨_, 1, r, rfl, Or.inl ⟨rfl, hr⟩⟩

end ExcludedMiddlePred

/-- Bundled realizability Excluded Middle predicate `(∇(𝒫(A)), LEM)`. -/
@[expose] def rzLemAsmPred (A : Type u) [PartialCombinatoryAlgebra A] : AsmPred.{u, u} A :=
  ⟨Assembly.nabla A (Set A), ⟨rzLemPred⟩⟩

section ExcludedMiddleAndDensity

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

@[simp, grind =] theorem rzLemAsmPred_apply (θ : Set A) : (rzLemAsmPred A) θ = rzLemPred θ := by rfl

/-- Uniform `¬¬`-density of a bundled realizability predicate `P` relative to `A'`. -/
@[expose] def AsmPred.IsNotNotDense (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) : Prop :=
  P.pred.IsNotNotDense A'

@[simp, grind =] theorem AsmPred.isNotNotDense_def {P : AsmPred.{u, v} A} :
    P.IsNotNotDense A' ↔ P.pred.IsNotNotDense A' := Iff.rfl

/-- A realizability predicate `P` is `¬¬`-dense relative to `A'` iff `(P.pred x).Nonempty` for all
`x : P.asm.carrier`. -/
theorem AsmPred.isNotNotDense_iff_forall_nonempty {P : AsmPred.{u, v} A} :
    P.IsNotNotDense A' ↔ ∀ x : P.asm.carrier, (P.pred x).Nonempty :=
  RzPred.isNotNotDense_iff_forall_nonempty

/-- Downward propagation of pointwise nonemptiness along `RzInstanceLe A'`. -/
theorem RzInstanceLe.forall_nonempty {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    (hPQ : RzInstanceLe A' P Q) (hQ : ∀ y : Q.asm.carrier, (Q.pred y).Nonempty)
    (x : P.asm.carrier) : (P.pred x).Nonempty :=
  let ⟨_, _, _, _, hred⟩ := hPQ; let ⟨s, hs⟩ := P.asm.exists_realizer x
  let ⟨y, _, hback⟩ := hred x s hs; let ⟨p, hp⟩ := hQ y; let ⟨w, _, hw⟩ := hback p hp; ⟨w, hw⟩

/-- A realizability predicate `P` is instance-reducible to `rzLemAsmPred A` iff `P.pred x` is
nonempty for every `x : P.asm.carrier`, witnessed in the reverse direction by `ℓ₁ = k · k` and
`ℓ₂ = k · snd`. -/
theorem rzInstanceLe_rzLemAsmPred_iff_forall_nonempty {P : AsmPred.{u, v} A} :
    RzInstanceLe A' P (rzLemAsmPred A) ↔ ∀ x : P.asm.carrier, (P.pred x).Nonempty := by
  refine ⟨fun h ↦ h.forall_nonempty rzLemPred_nonempty, fun hne ↦
    ⟨kApp kComb, A'.kApp_mem A'.kComb_mem, kApp sndComb, A'.kApp_mem (sndComb_mem A'),
      fun x _ _ ↦ ⟨P.pred x, ⟨kComb, by simp, trivial⟩, fun q hq ↦ ?_⟩⟩⟩
  change q ∈ rzLemPred (P.pred x) at hq; rw [rzLemPred_of_nonempty (hne x)] at hq
  rcases hq with ⟨r, hr, rfl⟩; exact ⟨r, by simp [papp₂_def], hr⟩

/-- `P` is instance-reducible to `rzLemAsmPred A` iff `P` is `¬¬`-dense. -/
theorem rzInstanceLe_rzLemAsmPred_iff_isNotNotDense {P : AsmPred.{u, v} A} :
    RzInstanceLe A' P (rzLemAsmPred A) ↔ P.IsNotNotDense A' :=
  rzInstanceLe_rzLemAsmPred_iff_forall_nonempty.trans AsmPred.isNotNotDense_iff_forall_nonempty.symm

/-- Invariance of `AsmPred.IsNotNotDense` under `RzInstanceEquiv`. -/
theorem RzInstanceEquiv.isNotNotDense_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    (h : RzInstanceEquiv A' P Q) : P.IsNotNotDense A' ↔ Q.IsNotNotDense A' := by
  rw [AsmPred.isNotNotDense_iff_forall_nonempty, AsmPred.isNotNotDense_iff_forall_nonempty]
  exact ⟨h.2.forall_nonempty, h.1.forall_nonempty⟩

namespace AsmInstanceDegree

/-- Instance degree of Excluded Middle `[rzLemAsmPred A]` in `AsmInstanceDegree.{u, u} A'`. -/
@[expose] def lem (A' : ElementarySubPCA A) : AsmInstanceDegree.{u, u} A' := mk (rzLemAsmPred A)

theorem lem_def (A' : ElementarySubPCA A) : lem A' = mk (rzLemAsmPred A) := rfl

/-- `¬¬`-density lifted to `AsmInstanceDegree.{u, v} A'`. -/
@[expose] def IsNotNotDense : AsmInstanceDegree.{u, v} A' → Prop :=
  Quotient.lift (fun P ↦ P.IsNotNotDense A') fun _ _ h ↦ propext h.isNotNotDense_iff

@[simp, grind =] theorem isNotNotDense_mk (P : AsmPred.{u, v} A) :
    IsNotNotDense (mk (A' := A') P) ↔ P.IsNotNotDense A' := Iff.rfl

/-- An assembly instance degree lies below `lem A'` iff it is `¬¬`-dense. -/
theorem le_lem_iff {d : AsmInstanceDegree.{u, u} A'} : d ≤ lem A' ↔ d.IsNotNotDense :=
  ind (fun _ ↦ rzInstanceLe_rzLemAsmPred_iff_isNotNotDense) d

end AsmInstanceDegree

end ExcludedMiddleAndDensity

/-! ### Lattice operations, Heyting implication, and assembly-indexed suprema -/

namespace AsmPred

section LatticeAndHeyting

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Bottom realizability predicate `(0, ⊥)` on `Assembly.emptyAsm`. -/
@[expose] def ibot : AsmPred.{u, v} A := ⟨Assembly.emptyAsm.{u, v} A, RzPred.bot _⟩

/-- `ibot` is instance-reducible to every bundled realizability predicate. -/
theorem ibot_le (A' : ElementarySubPCA A) (P : AsmPred.{u, w} A) :
    RzInstanceLe A' (ibot.{u, v} (A := A)) P :=
  ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun x ↦ PEmpty.elim x⟩

/-- Top realizability predicate `(1, ⊥)` on `Assembly.unitAsm`. -/
@[expose] def itop : AsmPred.{u, v} A := ⟨Assembly.unitAsm.{u, v} A, RzPred.bot _⟩

@[simp, grind =] theorem itop_apply (x : PUnit.{v + 1}) : (itop.{u, v} (A := A)) x = ∅ :=
  RzPred.bot_apply (S := Assembly.unitAsm.{u, v} A) x

/-- Every bundled realizability predicate is instance-reducible to `itop`. -/
theorem le_itop (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) :
    RzInstanceLe A' P (itop.{u, w} (A := A)) :=
  ⟨iComb, iComb_mem A', falseComb, falseComb_mem A', fun _ s _ ↦
    ⟨PUnit.unit, ⟨s, by simp, trivial⟩, fun p hp ↦ False.elim
      (Set.notMem_empty p (RzPred.bot_apply (S := Assembly.unitAsm.{u, w} A) PUnit.unit ▸ hp))⟩⟩

/-- `itop` reduces to `P` relative to `A'` iff `P` has an `A'`-realized counterexample `y` with
`P.pred y = ∅`. -/
theorem itop_le_iff_exists_empty {P : AsmPred.{u, w} A} :
    RzInstanceLe A' (itop.{u, v} (A := A)) P ↔
      ∃ y : P.asm.carrier, (∃ r ∈ A', P.asm.Realizes r y) ∧ P.pred y = ∅ := by
  constructor
  · rintro ⟨ℓ₁, hℓ₁, _, _, hred⟩; obtain ⟨y, ⟨t, ht, hty⟩, hback⟩ := hred PUnit.unit kComb trivial
    refine ⟨y, ⟨t, A'.papp_mem hℓ₁ A'.kComb_mem ht, hty⟩, Set.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ let ⟨w, _, hw⟩ := hback p hp; Set.notMem_empty w
        (RzPred.bot_apply (S := Assembly.unitAsm.{u, v} A) PUnit.unit ▸ hw)⟩
  · rintro ⟨y, ⟨r, hr, hry⟩, hy⟩; exact ⟨kApp r, A'.kApp_mem hr, falseComb, falseComb_mem A',
      fun _ _ _ ↦ ⟨y, ⟨r, by simp, hry⟩, fun _ hp ↦ False.elim (by rwa [hy] at hp)⟩⟩

/-- Truth-unit realizability predicate `(1, ⊤)` on `Assembly.unitAsm`. -/
@[expose] def trueUnit : AsmPred.{u, v} A := ⟨Assembly.unitAsm.{u, v} A, RzPred.top _⟩

@[simp, grind =] theorem trueUnit_apply (x : PUnit.{v + 1}) :
    (trueUnit.{u, v} (A := A)) x = Set.univ := RzPred.top_apply (S := Assembly.unitAsm.{u, v} A) x

/-- `P` reduces to `trueUnit` relative to `A'` iff `∀ x : S, P(x)` has a realizer in `A'`. -/
theorem le_trueUnit_iff {P : AsmPred.{u, v} A} :
    RzInstanceLe A' P (trueUnit.{u, w} (A := A)) ↔ ∃ r ∈ A', r ∈ RzPred.forallUnary P.pred := by
  constructor
  · rintro ⟨_, _, ℓ₂, hℓ₂, hred⟩
    refine ⟨abst₁ (.app (.app (.const ℓ₂) (.var 0)) (.const kComb)),
      abst₁_mem ⟨⟨hℓ₂, trivial⟩, A'.kComb_mem⟩, RzPred.mem_forallUnary_iff.mpr fun s x hs ↦ ?_⟩
    obtain ⟨u, _, hback⟩ := hred x s hs; obtain ⟨w, hw, hwP⟩ := hback kComb
      ((RzPred.top_apply (S := Assembly.unitAsm.{u, w} A) u).symm ▸ Set.mem_univ kComb)
    exact ⟨w, mem_papp_abst₁ (ev_app₂ (sm ℓ₂) (sm s) (sm kComb) hw), hwP⟩
  · rintro ⟨r, hr, hrall⟩
    refine ⟨iComb, iComb_mem A', abst₂ (.app (.const r) (.var 0)), abst₂_mem ⟨hr, trivial⟩,
      fun x s hs ↦ ⟨PUnit.unit, ⟨s, by simp, trivial⟩, fun _ _ ↦ ?_⟩⟩
    obtain ⟨w, hw, hwP⟩ := RzPred.mem_forallUnary_iff.mp hrall s x hs
    exact ⟨w, mem_papp₂_abst₂ (ev_app (sm r) (sm s) hw), hwP⟩

/-- Binary supremum `P ⊔ Q` on `P.asm.sumAsm Q.asm`. -/
@[expose] def isup (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : AsmPred.{u, max v w} A :=
  ⟨P.asm.sumAsm Q.asm, ⟨Sum.elim P.pred Q.pred⟩⟩

@[simp, grind =] theorem isup_apply_inl (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A)
    (x : P.asm.carrier) : (P.isup Q) (Sum.inl x) = P x := by rfl

@[simp, grind =] theorem isup_apply_inr (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A)
    (y : Q.asm.carrier) : (P.isup Q) (Sum.inr y) = Q y := by rfl

/-- Left upper-bound law for `AsmPred.isup`. -/
theorem le_isup_left (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) :
    RzInstanceLe A' P (P.isup Q) := le_of_hom (Assembly.inlHom A' P.asm Q.asm) fun _ _ h ↦ h

/-- Right upper-bound law for `AsmPred.isup`. -/
theorem le_isup_right (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) :
    RzInstanceLe A' Q (P.isup Q) := le_of_hom (Assembly.inrHom A' P.asm Q.asm) fun _ _ h ↦ h

/-- Least-upper-bound elimination rule for `AsmPred.isup`. -/
theorem isup_le {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} {R : AsmPred.{u, z} A}
    (hPR : RzInstanceLe A' P R) (hQR : RzInstanceLe A' Q R) : RzInstanceLe A' (P.isup Q) R := by
  rcases hPR with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h₁⟩; rcases hQR with ⟨m₁, hm₁, m₂, hm₂, h₂⟩
  refine ⟨caseTag ℓ₁ m₁, caseTag_mem hℓ₁ hm₁, caseTag ℓ₂ m₂, caseTag_mem hℓ₂ hm₂, ?_⟩
  rintro (x | x') s hs
  · rcases hs with ⟨h0, a, ha, hax⟩; obtain ⟨y, ⟨t, ht, hty⟩, hb⟩ := h₁ x a hax
    exact ⟨y, ⟨t, mem_papp_caseTag_zero h0 ha ht, hty⟩, fun p hp ↦
      let ⟨w, hw, hwP⟩ := hb p hp; let ⟨m, hm, hmw⟩ := mem_papp₂_iff.mp hw
      ⟨w, mem_papp₂_iff.mpr ⟨m, mem_papp_caseTag_zero h0 ha hm, hmw⟩, hwP⟩⟩
  · rcases hs with ⟨h1, b, hb, hbx⟩; obtain ⟨y, ⟨t, ht, hty⟩, hb'⟩ := h₂ x' b hbx
    exact ⟨y, ⟨t, mem_papp_caseTag_one h1 hb ht, hty⟩, fun p hp ↦
      let ⟨w, hw, hwQ⟩ := hb' p hp; let ⟨m, hm, hmw⟩ := mem_papp₂_iff.mp hw
      ⟨w, mem_papp₂_iff.mpr ⟨m, mem_papp_caseTag_one h1 hb hm, hmw⟩, hwQ⟩⟩

/-- Universal property of `AsmPred.isup`. -/
theorem isup_le_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} {R : AsmPred.{u, z} A} :
    RzInstanceLe A' (P.isup Q) R ↔ RzInstanceLe A' P R ∧ RzInstanceLe A' Q R :=
  ⟨fun h ↦ ⟨(le_isup_left A' P Q).trans h, (le_isup_right A' P Q).trans h⟩, fun h ↦ isup_le h.1 h.2⟩

/-- Binary infimum `P ⊓ Q` on `P.asm.prodAsm Q.asm` with `orPred` of reindexed projections. -/
@[expose] def iinf (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : AsmPred.{u, max v w} A :=
  ⟨P.asm.prodAsm Q.asm, (P.pred.reindex (S := P.asm.prodAsm Q.asm) Prod.fst).orPred
    (Q.pred.reindex (S := P.asm.prodAsm Q.asm) Prod.snd)⟩

@[simp, grind =] theorem iinf_apply (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A)
    (xy : P.asm.carrier × Q.asm.carrier) : (P.iinf Q) xy =
      ((P.pred.reindex (S := P.asm.prodAsm Q.asm) Prod.fst).orPred
        (Q.pred.reindex (S := P.asm.prodAsm Q.asm) Prod.snd)) xy := by rfl

/-- Left lower-bound law for `AsmPred.iinf`. -/
theorem iinf_le_left (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) :
    RzInstanceLe A' (P.iinf Q) P :=
  ⟨fstComb, fstComb_mem A', kApp (pairTag 0), A'.kApp_mem (pairTag_mem A' 0),
    fun xy _ ⟨⟨a, ha, hax⟩, _⟩ ↦ ⟨xy.1, ⟨a, ha, hax⟩, fun p hp ↦ ⟨pair (numeral 0) p,
      mem_papp₂_iff.mpr ⟨pairTag 0, by simp, mem_papp_pairTag 0 p⟩, RzPred.pair_zero_mem_orPred _
        ((RzPred.reindex_apply (S := P.asm.prodAsm Q.asm) Prod.fst P.pred xy).symm ▸ hp)⟩⟩⟩

/-- Right lower-bound law for `AsmPred.iinf`. -/
theorem iinf_le_right (A' : ElementarySubPCA A) (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) :
    RzInstanceLe A' (P.iinf Q) Q :=
  ⟨sndComb, sndComb_mem A', kApp (pairTag 1), A'.kApp_mem (pairTag_mem A' 1),
    fun xy _ ⟨_, ⟨b, hb, hby⟩⟩ ↦ ⟨xy.2, ⟨b, hb, hby⟩, fun q hq ↦ ⟨pair (numeral 1) q,
      mem_papp₂_iff.mpr ⟨pairTag 1, by simp, mem_papp_pairTag 1 q⟩, RzPred.pair_one_mem_orPred _
        ((RzPred.reindex_apply (S := P.asm.prodAsm Q.asm) Prod.snd Q.pred xy).symm ▸ hq)⟩⟩⟩

/-- Greatest-lower-bound introduction rule for `AsmPred.iinf`. -/
theorem le_iinf {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} {R : AsmPred.{u, z} A}
    (hRP : RzInstanceLe A' R P) (hRQ : RzInstanceLe A' R Q) : RzInstanceLe A' R (P.iinf Q) := by
  rcases hRP with ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h₁⟩; rcases hRQ with ⟨m₁, hm₁, m₂, hm₂, h₂⟩
  let tCase : PCATerm A 1 := .app (.app (.const caseTagComb)
    (.app (.const (etaExpand₂ ℓ₂)) (.var 0))) (.app (.const (etaExpand₂ m₂)) (.var 0))
  refine ⟨abst₁ (.app (.app (.const pairComb) (.app (.const ℓ₁) (.var 0)))
      (.app (.const m₁) (.var 0))), abst₁_mem ⟨⟨pairComb_mem A', hℓ₁, trivial⟩, hm₁, trivial⟩,
    abst₁ tCase, abst₁_mem ⟨⟨caseTagComb_mem A', etaExpand₂_mem hℓ₂, trivial⟩,
      etaExpand₂_mem hm₂, trivial⟩, fun z s hs ↦ ?_⟩
  obtain ⟨x, ⟨t₁, ht₁, hx⟩, hb₁⟩ := h₁ z s hs; obtain ⟨y, ⟨t₂, ht₂, hy⟩, hb₂⟩ := h₂ z s hs
  obtain ⟨f, hf⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ ℓ₂ s)
  obtain ⟨g, hg⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ m₂ s)
  have hfg : caseTag f g ∈ papp (abst₁ tCase) s := mem_papp_abst₁
    (ev_app₂ (sm _) (ev_app (sm _) (sm s) hf) (ev_app (sm _) (sm s) hg) (mem_papp₂_caseTagComb f g))
  refine ⟨(x, y), ⟨pair t₁ t₂, mem_papp_abst₁ (ev_pair (ev_app (sm _) (sm s) ht₁)
    (ev_app (sm _) (sm s) ht₂)), Assembly.realizes_prodAsm_pair hx hy⟩, fun p hp ↦ ?_⟩
  rcases RzPred.mem_orPred_iff.mp hp with ⟨h0, u, hu, huP⟩ | ⟨h1, v, hv, hvQ⟩
  · obtain ⟨w, hw, hwR⟩ := hb₁ u
      (RzPred.reindex_apply (S := P.asm.prodAsm Q.asm) Prod.fst P.pred (x, y) ▸ huP)
    exact ⟨w, mem_papp₂_iff.mpr ⟨_, hfg, mem_papp_caseTag_zero h0 hu
      (mem_papp_of_etaExpand₂ hf hw)⟩, hwR⟩
  · obtain ⟨w, hw, hwR⟩ := hb₂ v
      (RzPred.reindex_apply (S := P.asm.prodAsm Q.asm) Prod.snd Q.pred (x, y) ▸ hvQ)
    exact ⟨w, mem_papp₂_iff.mpr ⟨_, hfg, mem_papp_caseTag_one h1 hv
      (mem_papp_of_etaExpand₂ hg hw)⟩, hwR⟩

/-- Universal property of `AsmPred.iinf`. -/
theorem le_iinf_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A} {R : AsmPred.{u, z} A} :
    RzInstanceLe A' R (P.iinf Q) ↔ RzInstanceLe A' R P ∧ RzInstanceLe A' R Q :=
  ⟨fun h ↦ ⟨h.trans (iinf_le_left A' P Q), h.trans (iinf_le_right A' P Q)⟩, fun h ↦ le_iinf h.1 h.2⟩

/-- Realizer set of `∀ x : S, ∃ y : T, ψ(y) → φ(x) ∨ θ` parametrizing `rzHeytingAsm P Q`. -/
@[expose] def rzHeytingFormula (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) (θ : Set A) : Set A :=
  RzPred.forallUnary (S := P.asm) ⟨fun x ↦ RzPred.existsUnary (S := Q.asm)
    ⟨fun y ↦ rzTruthImp (Q.pred y) ((P.pred.orPred ⟨fun _ ↦ θ⟩) x)⟩⟩

@[simp, grind =] theorem mem_rzHeytingFormula_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    {θ : Set A} {r : A} : r ∈ rzHeytingFormula P Q θ ↔
      ∀ (s : A) (x : P.asm.carrier), P.asm.Realizes s x →
        ∃ u ∈ papp r s, ∃ y : Q.asm.carrier, (∃ t ∈ papp fstComb u, Q.asm.Realizes t y) ∧
        (∃ q ∈ papp sndComb u, q ∈ rzTruthImp (Q.pred y) ((P.pred.orPred ⟨fun _ ↦ θ⟩) x)) := by
  simp only [rzHeytingFormula, RzPred.mem_forallUnary_iff, RzPred.mem_existsUnary_iff]

/-- Partitioned assembly `S ⇒_I T` underlying `P.rzHeyting Q`, with `s ⊩ (r, θ) ↔ s = r`. -/
@[expose] def rzHeytingAsm (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : Assembly.{u, u} A where
  carrier := { p : A × Set A // p.1 ∈ rzHeytingFormula P Q p.2 }
  Realizes s p := s = p.1.1
  exists_realizer p := ⟨p.1.1, rfl⟩

@[simp, grind =] theorem realizes_rzHeytingAsm_iff {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    {s : A} {p : (rzHeytingAsm P Q).carrier} :
    (rzHeytingAsm P Q).Realizes s p ↔ s = p.1.1 := Iff.rfl

/-- `rzHeytingAsm P Q` is a partitioned assembly. -/
theorem isPartitioned_rzHeytingAsm (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) :
    (rzHeytingAsm P Q).IsPartitioned := fun _ _ _ hr hs ↦ hr.trans hs.symm

/-- Heyting implication `P ⇒_I Q` on `rzHeytingAsm P Q` evaluating `(r, θ) ↦ θ`. -/
@[expose] def rzHeyting (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : AsmPred.{u, u} A :=
  ⟨rzHeytingAsm P Q, ⟨fun p ↦ p.1.2⟩⟩

@[simp, grind =] theorem rzHeyting_apply (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A)
    (p : (rzHeytingAsm P Q).carrier) : (P.rzHeyting Q) p = p.1.2 := by rfl

/-- Residuation law `RzInstanceLe A' (R.iinf P) Q ↔ RzInstanceLe A' R (P.rzHeyting Q)`. -/
theorem iinf_rzInstanceLe_iff_le_rzHeyting {P : AsmPred.{u, v} A} {Q : AsmPred.{u, w} A}
    {R : AsmPred.{u, z} A} : RzInstanceLe A' (R.iinf P) Q ↔ RzInstanceLe A' R (P.rzHeyting Q) := by
  constructor
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hred⟩
    let tQ : PCATerm A 3 := .app (.const swapOrComb)
      (.app (.app (.const ℓ₂) (.app (.app (.const pairComb) (.var 0)) (.var 1))) (.var 2))
    have htQ : abst₃ tQ ∈ A' :=
      abst₃_mem ⟨swapOrComb_mem A', ⟨hℓ₂, ⟨pairComb_mem A', trivial⟩, trivial⟩, trivial⟩
    let tM : PCATerm A 2 := .app (.app (.const pairComb) (.app (.const ℓ₁)
      (.app (.app (.const pairComb) (.var 0)) (.var 1))))
      (.app (.app (.const (abst₃ tQ)) (.var 0)) (.var 1))
    refine ⟨abst₂ tM, abst₂_mem ⟨⟨pairComb_mem A', hℓ₁, ⟨pairComb_mem A', trivial⟩, trivial⟩,
        ⟨htQ, trivial⟩, trivial⟩, falseComb, falseComb_mem A', fun z sz hsz ↦ ?_⟩
    have hrz : abst₂App₁ tM sz ∈ rzHeytingFormula P Q (R.pred z) :=
      mem_rzHeytingFormula_iff.mpr fun sx x hsx ↦ by
        obtain ⟨y, ⟨t, ht, hty⟩, hback⟩ := hred (z, x) (pair sz sx)
          (Assembly.realizes_prodAsm_pair hsz hsx)
        let qzx := abst₃App₂ tQ sz sx
        refine ⟨pair t qzx, mem_papp_abst₂App₁ (ev_pair (ev_app (sm ℓ₁) (ev_pair (sm sz) (sm sx))
            ht) (ev_app₂ (sm (abst₃ tQ)) (sm sz) (sm sx) (by simp [qzx]))),
          y, ⟨t, by simp, hty⟩, ⟨qzx, by simp, mem_rzTruthImp_iff.mpr fun q hq ↦ ?_⟩⟩
        obtain ⟨w, hw, hwOr⟩ := hback q hq
        obtain ⟨w', hw', hw'P⟩ := mem_papp_swapOrComb (φ₂ := ⟨fun _ ↦ R.pred z⟩) (ψ₂ := P.pred)
          (x₂ := x) (RzPred.reindex_apply (S := R.asm.prodAsm P.asm) Prod.fst R.pred (z, x))
          (RzPred.reindex_apply (S := R.asm.prodAsm P.asm) Prod.snd P.pred (z, x)) hwOr
        exact ⟨w', mem_papp_abst₃App₂
          (ev_app (sm _) (ev_app₂ (sm ℓ₂) (ev_pair (sm sz) (sm sx)) (sm q) hw) hw'), hw'P⟩
    exact ⟨⟨(abst₂App₁ tM sz, R.pred z), hrz⟩, ⟨abst₂App₁ tM sz, by simp, rfl⟩,
      fun p hp ↦ ⟨p, by simp, hp⟩⟩
  · rintro ⟨m₁, hm₁, m₂, hm₂, hred⟩
    let tU (n : ℕ) [NeZero n] : PCATerm A n :=
      .app (.app (.const m₁) (.app (.const fstComb) (.var 0))) (.app (.const sndComb) (.var 0))
    let tG : PCATerm A 2 := .app (.app (.const bComb) (.const (pairTag 0)))
      (.app (.const (etaExpand₂ m₂)) (.app (.const fstComb) (.var 0)))
    refine ⟨abst₁ (.app (.const fstComb) (tU 1)),
        abst₁_mem ⟨fstComb_mem A', ⟨hm₁, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      abst₂ (.app (.app (.app (.const caseTagComb) (.const (pairTag 1))) tG)
        (.app (.app (.const sndComb) (tU 2)) (.var 1))),
        abst₂_mem ⟨⟨⟨caseTagComb_mem A', pairTag_mem A' 1⟩, ⟨bComb_mem A', pairTag_mem A' 0⟩,
          etaExpand₂_mem hm₂, fstComb_mem A', trivial⟩,
          ⟨sndComb_mem A', ⟨hm₁, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩, trivial⟩, ?_⟩
    rintro ⟨z, x⟩ pzx ⟨⟨sz, hsz_m, hsz⟩, ⟨sx, hsx_m, hsx⟩⟩
    obtain ⟨⟨⟨rz, θ⟩, hrz⟩, ⟨t₀, ht₀, rfl⟩, hback⟩ := hred z sz hsz
    obtain ⟨u, hu, y, ⟨t, ht, hty⟩, ⟨qzx, hqzx, hqimp⟩⟩ := mem_rzHeytingFormula_iff.mp hrz sx x hsx
    refine ⟨y, ⟨t, mem_papp_abst₁ (ev_app (sm _) (ev_app (ev_app (sm m₁)
      (ev_app (sm _) (sm pzx) hsz_m) ht₀) (ev_app (sm _) (sm pzx) hsx_m) hu) ht), hty⟩,
      fun q hq ↦ ?_⟩
    obtain ⟨d, hd, hdOr⟩ := mem_rzTruthImp_iff.mp hqimp q hq
    obtain ⟨gm, hgm⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ m₂ sz)
    have hcase : caseTag (pairTag 1) (bCombApp₂ (pairTag 0) gm) ∈
        (PCATerm.app (.app (.const caseTagComb) (.const (pairTag 1))) tG).eval ![pzx, q] :=
      ev_app₂ (sm _) (sm _) (ev_app₂ (sm _) (sm _)
        (ev_app (sm _) (ev_app (sm _) (sm pzx) hsz_m) hgm) (by simp)) (mem_papp₂_caseTagComb _ _)
    have hd_ev : d ∈ (PCATerm.app (.app (.const sndComb) (tU 2)) (.var 1)).eval ![pzx, q] :=
      ev_app (ev_app (sm _) (ev_app (ev_app (sm m₁) (ev_app (sm _) (sm pzx) hsz_m) ht₀)
        (ev_app (sm _) (sm pzx) hsx_m) hu) hqzx) (sm q) hd
    rcases RzPred.mem_orPred_iff.mp hdOr with ⟨h0, ux, hux, huxP⟩ | ⟨h1, v, hv, hvθ⟩
    · exact ⟨pair (numeral 1) ux, mem_papp₂_abst₂ (ev_app hcase hd_ev
          (mem_papp_caseTag_zero h0 hux (mem_papp_pairTag 1 ux))), RzPred.pair_one_mem_orPred _
          ((RzPred.reindex_apply (S := R.asm.prodAsm P.asm) Prod.snd P.pred (z, x)).symm ▸ huxP)⟩
    · obtain ⟨wz, hwz, hwzR⟩ := hback v hvθ
      exact ⟨pair (numeral 0) wz, mem_papp₂_abst₂ (ev_app hcase hd_ev (mem_papp_caseTag_one h1 hv
          (mem_papp_bCombApp₂ (mem_papp_of_etaExpand₂ hgm hwz) (mem_papp_pairTag 0 wz)))),
        RzPred.pair_zero_mem_orPred _
          ((RzPred.reindex_apply (S := R.asm.prodAsm P.asm) Prod.fst R.pred (z, x)).symm ▸ hwzR)⟩

/-- Modus ponens `(P.rzHeyting Q) ⊓ P ≤_I Q` for `rzHeyting`. -/
theorem rzHeyting_iinf_le (A' : ElementarySubPCA A)
    (P : AsmPred.{u, v} A) (Q : AsmPred.{u, w} A) : RzInstanceLe A' ((P.rzHeyting Q).iinf P) Q :=
  iinf_rzInstanceLe_iff_le_rzHeyting.mpr (.refl A' _)

/-- Congruence of `AsmPred.isup` under `RzInstanceEquiv`. -/
theorem RzInstanceEquiv_isup {P₁ P₂ : AsmPred.{u, v} A} {Q₁ Q₂ : AsmPred.{u, w} A}
    (hP : RzInstanceEquiv A' P₁ P₂) (hQ : RzInstanceEquiv A' Q₁ Q₂) :
    RzInstanceEquiv A' (P₁.isup Q₁) (P₂.isup Q₂) :=
  ⟨isup_le (hP.1.trans (le_isup_left A' P₂ Q₂)) (hQ.1.trans (le_isup_right A' P₂ Q₂)),
   isup_le (hP.2.trans (le_isup_left A' P₁ Q₁)) (hQ.2.trans (le_isup_right A' P₁ Q₁))⟩

/-- Congruence of `AsmPred.iinf` under `RzInstanceEquiv`. -/
theorem RzInstanceEquiv_iinf {P₁ P₂ : AsmPred.{u, v} A} {Q₁ Q₂ : AsmPred.{u, w} A}
    (hP : RzInstanceEquiv A' P₁ P₂) (hQ : RzInstanceEquiv A' Q₁ Q₂) :
    RzInstanceEquiv A' (P₁.iinf Q₁) (P₂.iinf Q₂) :=
  ⟨le_iinf ((iinf_le_left A' P₁ Q₁).trans hP.1) ((iinf_le_right A' P₁ Q₁).trans hQ.1),
   le_iinf ((iinf_le_left A' P₂ Q₂).trans hP.2) ((iinf_le_right A' P₂ Q₂).trans hQ.2)⟩

/-- Congruence of `AsmPred.rzHeyting` under `RzInstanceEquiv`. -/
theorem RzInstanceEquiv_rzHeyting {P₁ P₂ : AsmPred.{u, v} A} {Q₁ Q₂ : AsmPred.{u, w} A}
    (hP : RzInstanceEquiv A' P₁ P₂) (hQ : RzInstanceEquiv A' Q₁ Q₂) :
    RzInstanceEquiv A' (P₁.rzHeyting Q₁) (P₂.rzHeyting Q₂) :=
  ⟨iinf_rzInstanceLe_iff_le_rzHeyting.mp <|
      (le_iinf (iinf_le_left A' _ _) ((iinf_le_right A' _ _).trans hP.2)).trans
        ((rzHeyting_iinf_le A' P₁ Q₁).trans hQ.1),
   iinf_rzInstanceLe_iff_le_rzHeyting.mp <|
      (le_iinf (iinf_le_left A' _ _) ((iinf_le_right A' _ _).trans hP.1)).trans
        ((rzHeyting_iinf_le A' P₂ Q₂).trans hQ.2)⟩

end LatticeAndHeyting

end AsmPred

namespace AsmInstanceDegree

section HeytingAlgebra

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Canonical `HeytingAlgebra` instance on `AsmInstanceDegree.{u, u} A'`. -/
instance instHeytingAlgebra : HeytingAlgebra (AsmInstanceDegree.{u, u} A') :=
  { instPartialOrder with
    bot := mk (AsmPred.ibot.{u, u} (A := A)), top := mk (AsmPred.itop.{u, u} (A := A))
    sup := Quotient.lift₂ (fun P Q ↦ mk (P.isup Q)) fun _ _ _ _ hP hQ ↦
      mk_eq_mk_iff.mpr (AsmPred.RzInstanceEquiv_isup hP hQ)
    inf := Quotient.lift₂ (fun P Q ↦ mk (P.iinf Q)) fun _ _ _ _ hP hQ ↦
      mk_eq_mk_iff.mpr (AsmPred.RzInstanceEquiv_iinf hP hQ)
    himp := Quotient.lift₂ (fun P Q ↦ mk (P.rzHeyting Q)) fun _ _ _ _ hP hQ ↦
      mk_eq_mk_iff.mpr (AsmPred.RzInstanceEquiv_rzHeyting hP hQ)
    compl := Quotient.lift (fun P ↦ mk (P.rzHeyting (AsmPred.ibot.{u, u} (A := A)))) fun _ _ hP ↦
      mk_eq_mk_iff.mpr (AsmPred.RzInstanceEquiv_rzHeyting hP (.refl A' _))
    bot_le := ind fun P ↦ mk_le_mk_iff.mpr (AsmPred.ibot_le A' P)
    le_top := ind fun P ↦ mk_le_mk_iff.mpr (AsmPred.le_itop A' P)
    le_sup_left := fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun P Q ↦ AsmPred.le_isup_left A' P Q
    le_sup_right := fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun P Q ↦ AsmPred.le_isup_right A' P Q
    sup_le := fun d₁ d₂ d₃ ↦ Quotient.inductionOn₃ d₁ d₂ d₃ fun _ _ _ ↦ AsmPred.isup_le
    inf_le_left := fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun P Q ↦ AsmPred.iinf_le_left A' P Q
    inf_le_right := fun d₁ d₂ ↦ Quotient.inductionOn₂ d₁ d₂ fun P Q ↦ AsmPred.iinf_le_right A' P Q
    le_inf := fun d₁ d₂ d₃ ↦ Quotient.inductionOn₃ d₁ d₂ d₃ fun _ _ _ ↦ AsmPred.le_iinf
    le_himp_iff := fun d₁ d₂ d₃ ↦ Quotient.inductionOn₃ d₁ d₂ d₃ fun _ _ _ ↦
      AsmPred.iinf_rzInstanceLe_iff_le_rzHeyting.symm
    himp_bot := ind fun _ ↦ rfl }

@[simp, grind =] theorem mk_ibot :
    mk (A' := A') (AsmPred.ibot.{u, u}) = (⊥ : AsmInstanceDegree.{u, u} A') := rfl
@[simp, grind =] theorem mk_itop :
    mk (A' := A') (AsmPred.itop.{u, u}) = (⊤ : AsmInstanceDegree.{u, u} A') := rfl
@[simp, grind =] theorem mk_isup (P Q : AsmPred.{u, u} A) :
    mk (A' := A') (P.isup Q) = mk P ⊔ mk Q := rfl
@[simp, grind =] theorem mk_iinf (P Q : AsmPred.{u, u} A) :
    mk (A' := A') (P.iinf Q) = mk P ⊓ mk Q := rfl
@[simp, grind =] theorem mk_rzHeyting (P Q : AsmPred.{u, u} A) :
    mk (A' := A') (P.rzHeyting Q) = mk P ⇨ mk Q := rfl

/-- Strict inequality `⊥ < ⊤` in `AsmInstanceDegree.{u, u} A'`. -/
theorem bot_lt_top : (⊥ : AsmInstanceDegree.{u, u} A') < ⊤ :=
  lt_of_le_of_ne bot_le fun h ↦ PEmpty.elim (AsmPred.itop_le_iff_exists_empty.mp
    ((mk_le_mk_iff (A' := A')).mp (le_of_eq h.symm))).choose

/-- `AsmInstanceDegree.{u, u} A'` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial (AsmInstanceDegree.{u, u} A') := ⟨⟨⊥, ⊤, bot_lt_top.ne⟩⟩

end HeytingAlgebra

end AsmInstanceDegree

section SigmaSupremum

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Assembly-indexed coproduct supremum `(∐_{i ∈ I} S_i, (i, x) ↦ φ_i(x))`. -/
@[expose] def rzSigmaSupAsmPred (I : Assembly.{u, v} A) (S : I.carrier → Assembly.{u, w} A)
    (φ : ∀ i : I.carrier, RzPred (S i)) : AsmPred.{u, max v w} A :=
  ⟨I.sigmaAsm S, ⟨fun p ↦ φ p.1 p.2⟩⟩

@[simp, grind =] theorem rzSigmaSupAsmPred_apply (I : Assembly.{u, v} A)
    (S : I.carrier → Assembly.{u, w} A) (φ : ∀ i : I.carrier, RzPred (S i))
    (p : Σ i : I.carrier, (S i).carrier) : rzSigmaSupAsmPred I S φ p = φ p.1 p.2 := by rfl

/-- For any `A'`-realized index `i ∈ |I|`, `(S i, φ i)` reduces to `rzSigmaSupAsmPred I S φ`. -/
theorem le_rzSigmaSupAsmPred {I : Assembly.{u, v} A} (S : I.carrier → Assembly.{u, w} A)
    (φ : ∀ i : I.carrier, RzPred (S i)) {i : I.carrier} {rᵢ : A}
    (hmem : rᵢ ∈ A') (hi : I.Realizes rᵢ i) :
    RzInstanceLe A' ⟨S i, φ i⟩ (rzSigmaSupAsmPred I S φ) :=
  AsmPred.le_of_hom (Assembly.sigmaMkHom S hmem hi) fun _ _ h ↦ h

/-- Curried characterization of reductions out of `rzSigmaSupAsmPred I S φ`, receiving realizers
for both `i ∈ |I|` and `x ∈ |S_i|`. -/
theorem rzSigmaSupAsmPred_le_iff {I : Assembly.{u, v} A} {S : I.carrier → Assembly.{u, w} A}
    {φ : ∀ i : I.carrier, RzPred (S i)} {R : AsmPred.{u, z} A} :
    RzInstanceLe A' (rzSigmaSupAsmPred I S φ) R ↔ ∃ ℓ₁ ∈ A', ∃ ℓ₂ ∈ A',
      ∀ (i : I.carrier) (rᵢ : A), I.Realizes rᵢ i → ∀ (x : (S i).carrier) (s : A),
        (S i).Realizes s x → ∃ y : R.asm.carrier, (∃ t ∈ papp₂ ℓ₁ rᵢ s, R.asm.Realizes t y) ∧
          ∀ p ∈ R.pred y, ∃ w ∈ papp₃ ℓ₂ rᵢ s p, w ∈ φ i x := by
  constructor
  · rintro ⟨m₁, hm₁, m₂, hm₂, hred⟩
    refine ⟨abst₂ (.app (.const m₁) (.app (.app (.const pairComb) (.var 0)) (.var 1))),
        abst₂_mem ⟨hm₁, ⟨pairComb_mem A', trivial⟩, trivial⟩,
      abst₃ (.app (.app (.const m₂) (.app (.app (.const pairComb) (.var 0)) (.var 1))) (.var 2)),
        abst₃_mem ⟨⟨hm₂, ⟨pairComb_mem A', trivial⟩, trivial⟩, trivial⟩, fun i rᵢ hi x s hs ↦ ?_⟩
    obtain ⟨y, ⟨t, ht, hty⟩, hb⟩ := hred ⟨i, x⟩ (pair rᵢ s) (Assembly.realizes_sigmaAsm_pair hi hs)
    refine ⟨y, ⟨t, mem_papp₂_abst₂ (ev_app (sm m₁) (ev_pair (sm rᵢ) (sm s)) ht), hty⟩,
      fun p hp ↦ let ⟨w, hw, hwφ⟩ := hb p hp
        ⟨w, mem_papp₃_abst₃ (ev_app₂ (sm m₂) (ev_pair (sm rᵢ) (sm s)) (sm p) hw), hwφ⟩⟩
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hcur⟩
    refine ⟨abst₁ (.app (.app (.const ℓ₁) (.app (.const fstComb) (.var 0)))
        (.app (.const sndComb) (.var 0))),
        abst₁_mem ⟨⟨hℓ₁, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      abst₂ (.app (.app (.app (.const ℓ₂) (.app (.const fstComb) (.var 0)))
        (.app (.const sndComb) (.var 0))) (.var 1)),
        abst₂_mem ⟨⟨⟨hℓ₂, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩, trivial⟩, ?_⟩
    rintro ⟨i, x⟩ u ⟨⟨rᵢ, hrᵢ, hi⟩, ⟨s, hs_m, hs⟩⟩
    obtain ⟨y, ⟨t, ht, hty⟩, hb⟩ := hcur i rᵢ hi x s hs
    refine ⟨y, ⟨t, mem_papp_abst₁ (ev_app₂ (sm ℓ₁) (ev_app (sm _) (sm u) hrᵢ)
      (ev_app (sm _) (sm u) hs_m) ht), hty⟩, fun p hp ↦ let ⟨w, hw, hwφ⟩ := hb p hp
        ⟨w, mem_papp₂_abst₂ (ev_app₃ (sm ℓ₂) (ev_app (sm _) (sm u) hrᵢ)
          (ev_app (sm _) (sm u) hs_m) (sm p) hw), hwφ⟩⟩

/-- When every index of `I` has a realizer in `A'`, any upper bound of `rzSigmaSupAsmPred I S φ`
bounds each `(S i, φ i)`. -/
theorem forall_le_of_rzSigmaSupAsmPred_le {I : Assembly.{u, v} A}
    {S : I.carrier → Assembly.{u, w} A} {φ : ∀ i : I.carrier, RzPred (S i)} {R : AsmPred.{u, z} A}
    (hI : ∀ i : I.carrier, ∃ rᵢ ∈ A', I.Realizes rᵢ i)
    (h : RzInstanceLe A' (rzSigmaSupAsmPred I S φ) R) (i : I.carrier) :
    RzInstanceLe A' ⟨S i, φ i⟩ R :=
  let ⟨_, hmem, hi⟩ := hI i; (le_rzSigmaSupAsmPred S φ hmem hi).trans h

/-- Over `∇ X`, every summand `(S i, φ i)` reduces unconditionally to `rzSigmaSupAsmPred`. -/
theorem le_rzSigmaSupAsmPred_nabla {X : Type v} (S : X → Assembly.{u, w} A)
    (φ : ∀ i : X, RzPred (S i)) (i : X) :
    RzInstanceLe A' ⟨S i, φ i⟩ (rzSigmaSupAsmPred (Assembly.nabla A X) S φ) :=
  le_rzSigmaSupAsmPred S φ A'.kComb_mem (Assembly.realizes_nabla kComb i)

/-- Over `A' = ⊤`, every summand `(S i, φ i)` reduces unconditionally to `rzSigmaSupAsmPred`. -/
theorem le_rzSigmaSupAsmPred_top {I : Assembly.{u, v} A} (S : I.carrier → Assembly.{u, w} A)
    (φ : ∀ i : I.carrier, RzPred (S i)) (i : I.carrier) :
    RzInstanceLe (⊤ : ElementarySubPCA A) ⟨S i, φ i⟩ (rzSigmaSupAsmPred I S φ) :=
  let ⟨_, hi⟩ := I.exists_realizer i; le_rzSigmaSupAsmPred S φ trivial hi

end SigmaSupremum

end Papers.arxiv_2106_01734

end
