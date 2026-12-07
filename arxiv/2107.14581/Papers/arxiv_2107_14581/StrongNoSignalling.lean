module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt Wilson and Giulio Chiribella, "Causality in Higher Order Process Theories",
arXiv:2107.14581 (v2), https://arxiv.org/abs/2107.14581 (DOI: 10.4204/EPTCS.343.12; EPTCS 343,
2021, pp. 265-300). Original paper copyright (c) 2021 Matt Wilson and Giulio Chiribella,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2107_14581.Causality
public import Papers.arxiv_2107_14581.HOPT
public import Papers.arxiv_2107_14581.NoSignalling
public import Papers.arxiv_2107_14581.Toolbox
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# Stronger No-Signalling, Effect Factorization, and Tight-HOPT Corollaries

Lean 4 formalization (under standard Lean axioms) of Section 6 ("A stronger no-signalling
property"), Appendix J ("Wires with no-signalling states"), the tight higher-order process theory
corollaries stated in Section 1, and Erratum 5 of Matt Wilson and Giulio Chiribella, *Causality in
Higher Order Process Theories* (`arXiv:2107.14581v2`).

## Main declarations

* `Papers.arxiv_2107_14581.HasNoSignallingStates`: an object `Y` has no-signalling states if for
  every `X` and every bipartite state `m : 𝟙_ C ⟶ Y ⊗ X`, there exists a marginal state
  `m' : 𝟙_ C ⟶ X` independent of the discarding effect `Π : Y ⟶ 𝟙_ C`.
* `Papers.arxiv_2107_14581.hasNoSignallingStates_of_isCausalObj`,
  `Papers.arxiv_2107_14581.HasNoSignallingStates.of_iso`,
  `Papers.arxiv_2107_14581.HasNoSignallingStates.marginal_eq`: basic properties of objects with
  no-signalling states, including causal objects, isomorphism invariance, and supermap marginal
  invariance.
* `Papers.arxiv_2107_14581.alphaMap`, `Papers.arxiv_2107_14581.isIso_alphaMap`,
  `Papers.arxiv_2107_14581.alphaMap_csmcEps`,
  `Papers.arxiv_2107_14581.alphaMap_csmcEps_eq_compManip`,
  `Papers.arxiv_2107_14581.exists_state_effect_ihom`: the canonical morphism
  `A ⊗ (A' ⟶[C] 𝟙_ C) ⟶ ((A ⟶[C] A') ⟶[C] 𝟙_ C)`, its invertibility under double-dual
  equivalence hypotheses, its unconditional evaluation identities, and the factorization of every
  effect on `A ⟶[C] A'` into state insertion followed by discarding `A'`.
* `Papers.arxiv_2107_14581.hasNoSignallingStates_ihom`,
  `Papers.arxiv_2107_14581.supermap_marginal_eq`: internal-hom wires `A ⟶[C] A'` between causal
  double-dual-equivalent objects have no-signalling states and invariant `X`-marginals under
  arbitrary supermaps and effects.
* `Papers.arxiv_2107_14581.tight_nonSignalling_sigDotBox`,
  `Papers.arxiv_2107_14581.tight_hasNoSignallingStates_ihom`,
  `Papers.arxiv_2107_14581.tight_supermap_marginal_eq`: specialization of the non-signalling and
  stronger no-signalling theorems to (essentially) tight higher-order process theories.
* `Papers.arxiv_2107_14581.appendixJ_literal_counterexample`,
  `Papers.arxiv_2107_14581.hasNoSignallingStates_ihom_of_hasEnoughStates`: counterexample in
  `DiscreteZObj` refuting the unguarded enough-states restatement in Appendix J when effects are
  uninhabited, together with the sharp repaired theorem adding `Nonempty (A ⟶ 𝟙_ C)` and
  `Nonempty (A' ⟶ 𝟙_ C)`.

## Source correspondence

* Section 1 (tight-HOPT summary bullets, L181–188): `tight_nonSignalling_sigDotBox`,
  `IsTightCSMC.nonSignalling_sigDotBox`, `tight_hasNoSignallingStates_ihom`,
  `IsTightCSMC.hasNoSignallingStates_ihom`, `tight_supermap_marginal_eq`,
  `IsTightCSMC.supermap_marginal_eq`.
* Section 6 (Definition 17, Theorem 9, and supermap marginal equation, L641–663):
  `HasNoSignallingStates` (`figs/ignore1.tikz`), `hasNoSignallingStates_ihom`,
  `supermap_marginal_eq` (`figs/ignore_demo_2.tikz`).
* Appendix J (L903–962): `alphaMap` (`figs/ignoredefine.tikz`), `isIso_alphaMap`,
  `alphaMap_csmcEps` and `alphaMap_csmcEps_eq_compManip` (`figs/ignoridentity_a.tikz`,
  `figs/ignoremovearrow_a.tikz`, `figs/ignorederive1_a.tikz`–`figs/ignorederive3_b.tikz`),
  `exists_state_effect_ihom` (`figs/ignorederive4_a.tikz`–`figs/ignorederive5_a.tikz`), and
  `hasNoSignallingStates_ihom` (`figs/ignore_derive_6_a.tikz`).

## Formalization Notes

5. **Appendix J enough-states restatement of Theorem 9 (Appendix J, L903–910)**: While Theorem 9
   in Section 6 assumes `A` and `A'` are causal (`IsCausalObj A` and `IsCausalObj A'`), the
   restatement in Appendix J replaces causality with `HasEnoughStates A` and `HasEnoughStates A'`
   (relying on the Section 4.1 claim that enough states implies causality in a deterministic
   theory). In `DiscreteZObj` (which is deterministic, `*`-autonomous, and has no correlations with
   single-state objects, so `⊗` preserves double-dual equivalence), `A = ⟨1⟩` and `A' = ⟨2⟩`
   satisfy `HasEnoughStates` and `IsDoubleDualEquiv`, yet `A ⟶[DiscreteZObj] A'` (of grade `1`)
   fails `HasNoSignallingStates` against `X = ⟨-1⟩`: a joint state
   `𝟙_ DiscreteZObj ⟶ (A ⟶[DiscreteZObj] A') ⊗ X` exists since `(2 - 1) + (-1) = 0`, whereas
   `𝟙_ DiscreteZObj ⟶ X` is empty. Adding `Nonempty (A ⟶ 𝟙_ C)` and `Nonempty (A' ⟶ 𝟙_ C)` restores
   `IsCausalObj A` and `IsCausalObj A'` and yields `HasNoSignallingStates (A ⟶[C] A')`.
-/

public section

namespace Papers.arxiv_2107_14581

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory SymmetricCategory

universe v u

/-! ### Section 6: Objects with No-Signalling States -/

section NoSignallingStatesDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `Y` in a monoidal category `C` has *no-signalling states* if for every object `X` and
every bipartite state `m : 𝟙_ C ⟶ Y ⊗ X`, there exists a marginal state `m' : 𝟙_ C ⟶ X` such that
discarding `Y` via any effect `e : Y ⟶ 𝟙_ C` yields `m'`. -/
def HasNoSignallingStates (Y : C) : Prop :=
  ∀ (X : C) (m : 𝟙_ C ⟶ Y ⊗ X),
    ∃ m' : 𝟙_ C ⟶ X, ∀ e : Y ⟶ 𝟙_ C, m ≫ (e ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m'

/-- Definition of `HasNoSignallingStates`. -/
theorem hasNoSignallingStates_def (Y : C) :
    HasNoSignallingStates Y =
      ∀ (X : C) (m : 𝟙_ C ⟶ Y ⊗ X),
        ∃ m' : 𝟙_ C ⟶ X, ∀ e : Y ⟶ 𝟙_ C, m ≫ (e ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m' := by
  rfl

/-- Characterization of `HasNoSignallingStates`. -/
@[simp]
theorem hasNoSignallingStates_iff (Y : C) :
    HasNoSignallingStates Y ↔
      ∀ (X : C) (m : 𝟙_ C ⟶ Y ⊗ X),
        ∃ m' : 𝟙_ C ⟶ X, ∀ e : Y ⟶ 𝟙_ C, m ≫ (e ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m' :=
  Iff.rfl

/-- Every causal object `Y` has no-signalling states, witnessed by the marginal induced by its
unique discarding effect. -/
theorem hasNoSignallingStates_of_isCausalObj {Y : C} (hY : IsCausalObj Y) :
    HasNoSignallingStates Y := by
  obtain ⟨uY⟩ := (isCausalObj_iff Y).mp hY
  refine (hasNoSignallingStates_iff Y).mpr fun X m ↦
    ⟨m ≫ (uY.default ⊗ₘ 𝟙 X) ≫ (λ_ X).hom, fun e ↦ ?_⟩
  rw [uY.uniq e]

/-- `HasNoSignallingStates` is invariant under monoidal-category isomorphism. -/
theorem HasNoSignallingStates.of_iso {Y Y' : C} (hY : HasNoSignallingStates Y) (i : Y ≅ Y') :
    HasNoSignallingStates Y' := by
  rw [hasNoSignallingStates_iff] at hY ⊢
  intro X m
  obtain ⟨m', hm'⟩ := hY X (m ≫ (i.inv ⊗ₘ 𝟙 X))
  refine ⟨m', fun e ↦ ?_⟩
  have hSpec := hm' (i.hom ≫ e)
  rw [Category.assoc, ← Category.assoc (i.inv ⊗ₘ 𝟙 X), tensorHom_comp_tensorHom,
    Iso.inv_hom_id_assoc, Category.id_comp] at hSpec
  exact hSpec

/-- If `W` has no-signalling states, then applying any two processes `S : W ⟶ Y` and `T : W ⟶ Z`
followed by effects `e : Y ⟶ 𝟙_ C` and `k : Z ⟶ 𝟙_ C` on the `W` factor of a bipartite state
`m : 𝟙_ C ⟶ W ⊗ X` produces the same marginal state on `X`. -/
theorem HasNoSignallingStates.marginal_eq {W X Y Z : C} (hW : HasNoSignallingStates W)
    (m : 𝟙_ C ⟶ W ⊗ X) (S : W ⟶ Y) (T : W ⟶ Z) (e : Y ⟶ 𝟙_ C) (k : Z ⟶ 𝟙_ C) :
    m ≫ ((S ≫ e) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m ≫ ((T ≫ k) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom := by
  obtain ⟨m', hm'⟩ := (hasNoSignallingStates_iff W).mp hW X m
  exact (hm' (S ≫ e)).trans (hm' (T ≫ k)).symm

/-- When `Y` admits at least one effect `Y ⟶ 𝟙_ C`, `HasNoSignallingStates Y` is equivalent to all
effects inducing equal `X`-marginals on every bipartite state `m : 𝟙_ C ⟶ Y ⊗ X`. -/
theorem hasNoSignallingStates_iff_marginal_eq_of_nonempty_effect {Y : C}
    (hEff : Nonempty (Y ⟶ 𝟙_ C)) :
    HasNoSignallingStates Y ↔
      ∀ (X : C) (m : 𝟙_ C ⟶ Y ⊗ X) (e₁ e₂ : Y ⟶ 𝟙_ C),
        m ≫ (e₁ ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m ≫ (e₂ ⊗ₘ 𝟙 X) ≫ (λ_ X).hom := by
  obtain ⟨e₀⟩ := hEff
  rw [hasNoSignallingStates_iff]
  constructor
  · intro hNS X m e₁ e₂
    obtain ⟨m', hm'⟩ := hNS X m
    exact (hm' e₁).trans (hm' e₂).symm
  · intro hEq X m
    exact ⟨m ≫ (e₀ ⊗ₘ 𝟙 X) ≫ (λ_ X).hom, fun e ↦ hEq X m e e₀⟩

end NoSignallingStatesDef

/-! ### Appendix J: Canonical Effect-Factorization Morphism `α_{A,A'}` -/

section EffectFactorization

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

omit [SymmetricCategory C] in
private lemma isIso_pre_app {X Y : C} (f : X ⟶ Y) [IsIso f] (Z : C) :
    IsIso ((MonoidalClosed.pre f).app Z) := by
  refine ⟨⟨(MonoidalClosed.pre (inv f)).app Z, ?_, ?_⟩⟩
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

private lemma isDoubleDualEquiv_dual_aux {B : C} (hB : IsDoubleDualEquiv B) :
    IsDoubleDualEquiv (B ⟶[C] 𝟙_ C) := by
  have hIsoB : IsIso (TauCeti.doubleDualMap B) := (isDoubleDualEquiv_iff B).mp hB
  let p : (((B ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) ⟶ (B ⟶[C] 𝟙_ C) :=
    (MonoidalClosed.pre (TauCeti.doubleDualMap B)).app (𝟙_ C)
  have hIsoP : IsIso p := isIso_pre_app (TauCeti.doubleDualMap B) (𝟙_ C)
  have hLeft : TauCeti.doubleDualMap (B ⟶[C] 𝟙_ C) ≫ p = 𝟙 (B ⟶[C] 𝟙_ C) :=
    TauCeti.doubleDualMap_comp_pre_doubleDualMap B
  have hRight :
      p ≫ TauCeti.doubleDualMap (B ⟶[C] 𝟙_ C) =
        𝟙 (((B ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) := by
    rw [← cancel_mono p, Category.assoc, hLeft, Category.comp_id, Category.id_comp]
  exact (isDoubleDualEquiv_iff _).mpr ⟨⟨p, hLeft, hRight⟩⟩

@[reassoc]
private lemma whiskerRight_pre_comp_csmcEps {X Y : C} (f : X ⟶ Y) (Z : C) :
    ((MonoidalClosed.pre f).app Z ▷ X) ≫ csmcEps X Z =
      ((Y ⟶[C] Z) ◁ f) ≫ csmcEps Y Z := by
  rw [csmcEps_def, csmcEps_def, braiding_naturality_left_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    braiding_naturality_right_assoc]

@[reassoc]
private lemma whiskerRight_ihom_map_comp_csmcEps (A : C) {B B' : C} (g : B ⟶ B') :
    ((ihom A).map g ▷ A) ≫ csmcEps A B' = csmcEps A B ≫ g := by
  rw [csmcEps_def, csmcEps_def, braiding_naturality_left_assoc, ihom.ev_naturality,
    Category.assoc]

@[reassoc]
private lemma whiskerRight_curry'_comp_csmcEps {A B : C} (f : A ⟶ B) :
    (MonoidalClosed.curry' f ▷ A) ≫ csmcEps A B = (λ_ A).hom ≫ f := by
  rw [csmcEps_def, braiding_naturality_left_assoc,
    MonoidalClosed.whiskerLeft_curry'_ihom_ev_app, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Canonical morphism `α_{A,A'} : A ⊗ (A' ⟶[C] 𝟙_ C) ⟶ ((A ⟶[C] A') ⟶[C] 𝟙_ C)` turning a
state-and-effect pair into a higher-order effect on `A ⟶[C] A'`. -/
def alphaMap (A A' : C) : (A ⊗ (A' ⟶[C] 𝟙_ C)) ⟶ ((A ⟶[C] A') ⟶[C] 𝟙_ C) :=
  TauCeti.doubleDualMap (A ⊗ (A' ⟶[C] 𝟙_ C)) ≫
    (MonoidalClosed.pre (staticCurry A (A' ⟶[C] 𝟙_ C) (𝟙_ C))).app (𝟙_ C) ≫
    (MonoidalClosed.pre ((ihom A).map (TauCeti.doubleDualMap A'))).app (𝟙_ C)

/-- Definition of `alphaMap`. -/
theorem alphaMap_def (A A' : C) :
    alphaMap A A' =
      TauCeti.doubleDualMap (A ⊗ (A' ⟶[C] 𝟙_ C)) ≫
        (MonoidalClosed.pre (staticCurry A (A' ⟶[C] 𝟙_ C) (𝟙_ C))).app (𝟙_ C) ≫
        (MonoidalClosed.pre ((ihom A).map (TauCeti.doubleDualMap A'))).app (𝟙_ C) := by
  rfl

/-- If `⊗` preserves equivalence with double duals and `A` and `A'` are canonically equivalent to
their double duals, then `alphaMap A A'` is an isomorphism. -/
theorem isIso_alphaMap
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {A A' : C} (hdA : IsDoubleDualEquiv A) (hdA' : IsDoubleDualEquiv A') :
    IsIso (alphaMap A A') := by
  have hdDualA' : IsDoubleDualEquiv (A' ⟶[C] 𝟙_ C) := isDoubleDualEquiv_dual_aux hdA'
  have hdTensor : IsDoubleDualEquiv (A ⊗ (A' ⟶[C] 𝟙_ C)) :=
    (preservesDoubleDualEquiv_iff _).mp hTensor A (A' ⟶[C] 𝟙_ C) hdA hdDualA'
  have hIso1 : IsIso (TauCeti.doubleDualMap (A ⊗ (A' ⟶[C] 𝟙_ C))) :=
    (isDoubleDualEquiv_iff _).mp hdTensor
  have hIso2 : IsIso ((MonoidalClosed.pre (staticCurry A (A' ⟶[C] 𝟙_ C) (𝟙_ C))).app (𝟙_ C)) :=
    isIso_pre_app (staticCurry A (A' ⟶[C] 𝟙_ C) (𝟙_ C)) (𝟙_ C)
  have hIsoA' : IsIso (TauCeti.doubleDualMap A') := (isDoubleDualEquiv_iff A').mp hdA'
  have hIso3 : IsIso ((MonoidalClosed.pre ((ihom A).map (TauCeti.doubleDualMap A'))).app (𝟙_ C)) :=
    isIso_pre_app ((ihom A).map (TauCeti.doubleDualMap A')) (𝟙_ C)
  rw [alphaMap_def]
  infer_instance

/-- Unconditional dynamic evaluation identity for `alphaMap A A'`: inserting `alphaMap A A'`
against `A ⟶[C] A'` evaluates `A ⟶[C] A'` on `A` and then evaluates `A' ⟶[C] 𝟙_ C` on the
resulting `A'` wire. -/
@[reassoc]
theorem alphaMap_csmcEps (A A' : C) :
    (alphaMap A A' ▷ (A ⟶[C] A')) ≫ csmcEps (A ⟶[C] A') (𝟙_ C) =
      (β_ (A ⊗ (A' ⟶[C] 𝟙_ C)) (A ⟶[C] A')).hom ≫
        (α_ (A ⟶[C] A') A (A' ⟶[C] 𝟙_ C)).inv ≫
        (csmcEps A A' ▷ (A' ⟶[C] 𝟙_ C)) ≫
        (β_ A' (A' ⟶[C] 𝟙_ C)).hom ≫
        csmcEps A' (𝟙_ C) := by
  rw [alphaMap_def, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    whiskerRight_pre_comp_csmcEps, ← whisker_exchange_assoc,
    whiskerRight_pre_comp_csmcEps, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, doubleDualMap_csmcEps,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    braiding_naturality_right_assoc, comp_whiskerRight_assoc,
    staticCurry_spec, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, whiskerRight_ihom_map_comp_csmcEps,
    comp_whiskerRight_assoc, doubleDualMap_csmcEps]

omit [MonoidalClosed C] in
@[reassoc]
private lemma alphaMap_braiding_coherence (U V W : C) :
    (β_ (U ⊗ V) W).hom ≫ (α_ W U V).inv ≫ (β_ (W ⊗ U) V).hom =
      (α_ U V W).hom ≫ (β_ U (V ⊗ W)).hom ≫ (α_ V W U).hom := by
  rw [braiding_tensor_left_hom U V W]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [braiding_naturality_left (β_ U W).hom V, braiding_tensor_left_hom U W V]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc U (β_ V W).hom (β_ W V).hom,
    symmetry V W, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    braiding_tensor_right_hom U V W]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Sequential-composition supermap form of the evaluation identity for `alphaMap A A'`: inserting
`alphaMap A A'` into `csmcEps (A ⟶[C] A') (𝟙_ C)` equals routing `(A' ⟶[C] 𝟙_ C) ⊗ (A ⟶[C] A')`
through `compManip A A' (𝟙_ C)` and evaluating the resulting `A ⟶[C] 𝟙_ C` on `A`. -/
@[reassoc]
theorem alphaMap_csmcEps_eq_compManip (A A' : C) :
    (alphaMap A A' ▷ (A ⟶[C] A')) ≫ csmcEps (A ⟶[C] A') (𝟙_ C) =
      (α_ A (A' ⟶[C] 𝟙_ C) (A ⟶[C] A')).hom ≫
        (β_ A ((A' ⟶[C] 𝟙_ C) ⊗ (A ⟶[C] A'))).hom ≫
        ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip A A' (𝟙_ C) ▷ A) ≫
        csmcEps A (𝟙_ C) := by
  have hComp :
      ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip A A' (𝟙_ C) ▷ A) ≫
          csmcEps A (𝟙_ C) =
        (α_ (A' ⟶[C] 𝟙_ C) (A ⟶[C] A') A).hom ≫
          ((A' ⟶[C] 𝟙_ C) ◁ csmcEps A A') ≫ csmcEps A' (𝟙_ C) := by
    rw [csmcEps_def, csmcEps_def, csmcEps_def]
    exact (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip_spec A A' (𝟙_ C)
  rw [alphaMap_csmcEps, braiding_naturality_left_assoc (csmcEps A A'),
    alphaMap_braiding_coherence_assoc]
  exact (congrArg (fun k ↦ (α_ A (A' ⟶[C] 𝟙_ C) (A ⟶[C] A')).hom ≫
    (β_ A ((A' ⟶[C] 𝟙_ C) ⊗ (A ⟶[C] A'))).hom ≫ k) hComp).symm

omit [SymmetricCategory C] in
private lemma singleState_dual_of_isCausalObj {A' : C} (hA' : IsCausalObj A') :
    Nonempty (Unique (𝟙_ C ⟶ (A' ⟶[C] 𝟙_ C))) := by
  obtain ⟨uA'⟩ := (isCausalObj_iff A').mp hA'
  exact ⟨@Equiv.unique _ _ uA' (MonoidalClosed.curryHomEquiv' (X := A') (Y := 𝟙_ C)).symm⟩

private lemma alphaMap_product_state_eval {A A' : C} (ρ : 𝟙_ C ⟶ A) (πA' : A' ⟶ 𝟙_ C) :
    (λ_ (A ⟶[C] A')).inv ≫
        ((((λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ MonoidalClosed.curry' πA')) ≫
          alphaMap A A') ▷ (A ⟶[C] A')) ≫
        csmcEps (A ⟶[C] A') (𝟙_ C) =
      (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) ≫ csmcEps A A' ≫ πA' := by
  let eHat : 𝟙_ C ⟶ (A' ⟶[C] 𝟙_ C) := MonoidalClosed.curry' πA'
  change (λ_ (A ⟶[C] A')).inv ≫
      ((((λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ eHat)) ≫ alphaMap A A') ▷ (A ⟶[C] A')) ≫
      csmcEps (A ⟶[C] A') (𝟙_ C) =
    (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) ≫ csmcEps A A' ≫ πA'
  rw [comp_whiskerRight_assoc, alphaMap_csmcEps, braiding_naturality_left_assoc]
  have hBraidingUnit :
      (λ_ (A ⟶[C] A')).inv ≫ (β_ (𝟙_ C) (A ⟶[C] A')).hom = (ρ_ (A ⟶[C] A')).inv := by
    rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (λ_ (A ⟶[C] A')).inv, hBraidingUnit, tensorHom_def ρ eHat,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc (csmcEps A A') eHat]
  have hTail :
      (A' ◁ eHat) ≫ (β_ A' (A' ⟶[C] 𝟙_ C)).hom ≫ csmcEps A' (𝟙_ C) = (ρ_ A').hom ≫ πA' := by
    rw [braiding_naturality_right_assoc, whiskerRight_curry'_comp_csmcEps,
      braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hTail, rightUnitor_naturality_assoc (csmcEps A A')]
  have hMid :
      (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ (λ_ (𝟙_ C)).inv) ≫
          (α_ (A ⟶[C] A') (𝟙_ C) (𝟙_ C)).inv ≫
          (((A ⟶[C] A') ◁ ρ) ▷ 𝟙_ C) ≫ (ρ_ ((A ⟶[C] A') ⊗ A)).hom =
        (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) := by
    rw [rightUnitor_naturality]
    have hCoh :
        (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ (λ_ (𝟙_ C)).inv) ≫
            (α_ (A ⟶[C] A') (𝟙_ C) (𝟙_ C)).inv ≫
            (ρ_ ((A ⟶[C] A') ⊗ 𝟙_ C)).hom = (ρ_ (A ⟶[C] A')).inv := by
      monoidal_coherence
    rw [reassoc_of% hCoh]
  rw [reassoc_of% hMid]

/-- **State-effect factorization on internal homs**: in a closed symmetric monoidal category with no
correlations with single-state objects, if `⊗` preserves double-dual equivalence, `A'` is causal,
and `A` and `A'` are canonically equivalent to their double duals, then every effect
`e : (A ⟶[C] A') ⟶ 𝟙_ C` factors as inserting some state `ρ : 𝟙_ C ⟶ A` and discarding `A'` via
`πA' : A' ⟶ 𝟙_ C`. -/
theorem exists_state_effect_ihom
    (hNoCorr : HasNoCorrelationsWithSingleState C)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {A A' : C} (hA' : IsCausalObj A')
    (hdA : IsDoubleDualEquiv A) (hdA' : IsDoubleDualEquiv A')
    (πA' : A' ⟶ 𝟙_ C) (e : (A ⟶[C] A') ⟶ 𝟙_ C) :
    ∃ ρ : 𝟙_ C ⟶ A,
      e = (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) ≫ csmcEps A A' ≫ πA' := by
  have hIsoα : IsIso (alphaMap A A') := isIso_alphaMap hTensor hdA hdA'
  obtain ⟨uDual⟩ := singleState_dual_of_isCausalObj hA'
  let s : 𝟙_ C ⟶ A ⊗ (A' ⟶[C] 𝟙_ C) := MonoidalClosed.curry' e ≫ inv (alphaMap A A')
  obtain ⟨ρ, eHat, hs⟩ :=
    (hasNoCorrelationsWithSingleState_iff C).mp hNoCorr A (A' ⟶[C] 𝟙_ C) ⟨uDual⟩ s
  rw [(uDual.uniq eHat).trans (uDual.uniq (MonoidalClosed.curry' πA')).symm] at hs
  refine ⟨ρ, ?_⟩
  have he :
      e = (λ_ (A ⟶[C] A')).inv ≫
          (MonoidalClosed.curry' e ▷ (A ⟶[C] A')) ≫ csmcEps (A ⟶[C] A') (𝟙_ C) := by
    rw [whiskerRight_curry'_comp_csmcEps, Iso.inv_hom_id_assoc]
  have hsα :
      ((λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ MonoidalClosed.curry' πA')) ≫ alphaMap A A' =
        MonoidalClosed.curry' e := by
    rw [← hs]; simp [s]
  rw [he, ← hsα]
  exact alphaMap_product_state_eval ρ πA'

end EffectFactorization

/-! ### Section 6: Stronger No-Signalling Theorem and Supermap Marginal Invariance -/

section StrongerNoSignalling

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

private lemma state_insert_discard_marginal {A A' X : C}
    (m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) (ρ : 𝟙_ C ⟶ A) (πA' : A' ⟶ 𝟙_ C) :
    m ≫ (((ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) ≫ csmcEps A A' ≫ πA') ⊗ₘ 𝟙 X) ≫
        (λ_ X).hom =
      ρ ≫ sigDotBox m ≫ (πA' ⊗ₘ 𝟙 X) ≫ (λ_ X).hom := by
  have hEval :
      (ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) ≫ csmcEps A A' =
        (λ_ (A ⟶[C] A')).inv ≫ (ρ ▷ (A ⟶[C] A')) ≫ (ihom.ev A).app A' := by
    rw [csmcEps_def, braiding_naturality_right_assoc, braiding_tensorUnit_right,
      ← Category.assoc (ρ_ (A ⟶[C] A')).inv, Iso.inv_hom_id_assoc]
  have hCore :
      m ≫ (((λ_ (A ⟶[C] A')).inv ≫ (ρ ▷ (A ⟶[C] A')) ≫ (ihom.ev A).app A') ▷ X) =
        ρ ≫ sigDotBox m := by
    rw [sigDotBox_def, comp_whiskerRight, comp_whiskerRight]
    have hUnitInv :
        ((λ_ (A ⟶[C] A')).inv ▷ X) =
          (λ_ ((A ⟶[C] A') ⊗ X)).inv ≫ (α_ (𝟙_ C) (A ⟶[C] A') X).inv := by
      monoidal_coherence
    rw [← Category.assoc m, ← Category.assoc (m ≫ _), hUnitInv,
      ← Category.assoc m, leftUnitor_inv_naturality m]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc ρ m,
      ← Category.assoc (λ_ (𝟙_ C)).inv, unitors_inv_equal, ← rightUnitor_inv_naturality ρ]
    simp only [Category.assoc]
  have hLhs :
      (((ρ_ (A ⟶[C] A')).inv ≫ ((A ⟶[C] A') ◁ ρ) ≫ csmcEps A A' ≫ πA') ⊗ₘ 𝟙 X) =
        (((λ_ (A ⟶[C] A')).inv ≫ (ρ ▷ (A ⟶[C] A')) ≫ (ihom.ev A).app A') ▷ X) ≫
          (πA' ⊗ₘ 𝟙 X) := by
    rw [tensorHom_id, tensorHom_id, ← comp_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% hEval]
  rw [hLhs]; simp only [Category.assoc]; rw [reassoc_of% hCore]

/-- In a deterministic closed symmetric monoidal category with no correlations with single-state
objects, if `⊗` preserves equivalence with double duals and `A` and `A'` are causal and canonically
equivalent to their double duals, then the internal hom object `A ⟶[C] A'` has no-signalling
states. -/
theorem hasNoSignallingStates_ihom
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {A A' : C} (hA : IsCausalObj A) (hA' : IsCausalObj A')
    (hdA : IsDoubleDualEquiv A) (hdA' : IsDoubleDualEquiv A') :
    HasNoSignallingStates (A ⟶[C] A') := by
  obtain ⟨uDet⟩ := (isDeterministic_iff C).mp hDet
  obtain ⟨uA'⟩ := (isCausalObj_iff A').mp hA'
  rw [hasNoSignallingStates_iff]
  intro X m
  obtain ⟨πA, m', hNS⟩ :=
    (isNonSignalling_iff _).mp (nonSignalling_sigDotBox hDet hNoCorr hA hA' m) uA'.default
  refine ⟨m', fun e ↦ ?_⟩
  obtain ⟨ρ, he⟩ := exists_state_effect_ihom hNoCorr hTensor hA' hdA hdA' uA'.default e
  have hScalar : ρ ≫ πA = 𝟙 (𝟙_ C) := (uDet.uniq _).trans (uDet.uniq _).symm
  rw [he, state_insert_discard_marginal, hNS, ← Category.assoc, hScalar, Category.id_comp]

/-- **Supermap marginal invariance**: under the hypotheses of `hasNoSignallingStates_ihom`, applying
any two supermaps `S : (A ⟶[C] A') ⟶ Y` and `T : (A ⟶[C] A') ⟶ Z` followed by arbitrary discarding
effects `e : Y ⟶ 𝟙_ C` and `k : Z ⟶ 𝟙_ C` to a bipartite state `m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X` yields
identical marginal states on `X`. -/
theorem supermap_marginal_eq
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {A A' X Y Z : C} (hA : IsCausalObj A) (hA' : IsCausalObj A')
    (hdA : IsDoubleDualEquiv A) (hdA' : IsDoubleDualEquiv A')
    (m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) (S : (A ⟶[C] A') ⟶ Y) (T : (A ⟶[C] A') ⟶ Z)
    (e : Y ⟶ 𝟙_ C) (k : Z ⟶ 𝟙_ C) :
    m ≫ ((S ≫ e) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m ≫ ((T ≫ k) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom :=
  (hasNoSignallingStates_ihom hDet hNoCorr hTensor hA hA' hdA hdA').marginal_eq m S T e k

end StrongerNoSignalling

/-! ### Section 1: Tight-HOPT Corollaries -/

section TightCorollaries

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

private lemma preservesDoubleDualEquiv_of_isStarAutonomous (hSA : IsStarAutonomous C) :
    PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y) :=
  (preservesDoubleDualEquiv_iff _).mpr fun X Y _ _ ↦
    (isDoubleDualEquiv_iff _).mpr ((isStarAutonomous_iff C).mp hSA (X ⊗ Y))

/-- **Essentially tight HOPT non-signalling corollary**: if `(C, P)` is an essentially tight closed
symmetric monoidal category whose first-order objects in `P` are causal and `C` has no correlations
with single-state objects, then for every `A, A'` in `P`, every `X : C`, and every bipartite state
`f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X`, `sigDotBox f` is non-signalling from `A` to `X`. -/
theorem tight_nonSignalling_sigDotBox
    {P : ObjectProperty C} (hTight : IsEssentiallyTightCSMC P)
    (hCausal : ∀ B : C, P B → IsCausalObj B) (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A A' X : C} (hPA : P A) (hPA' : P A') (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) :
    IsNonSignalling (sigDotBox f) :=
  nonSignalling_sigDotBox
    (isDeterministic_of_isEssentiallyTightCSMC_causal hTight hCausal)
    hNoCorr (hCausal A hPA) (hCausal A' hPA') f

/-- **Tight HOPT non-signalling corollary**: specialization of `tight_nonSignalling_sigDotBox` to a
strictly tight closed symmetric monoidal category `IsTightCSMC P`. -/
theorem IsTightCSMC.nonSignalling_sigDotBox
    {P : ObjectProperty C} (hTight : IsTightCSMC P)
    (hCausal : ∀ B : C, P B → IsCausalObj B) (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A A' X : C} (hPA : P A) (hPA' : P A') (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) :
    IsNonSignalling (sigDotBox f) :=
  tight_nonSignalling_sigDotBox hTight.isEssentiallyTightCSMC hCausal hNoCorr hPA hPA' f

/-- **Essentially tight `*`-autonomous HOPT stronger no-signalling corollary**: if `(C, P)` is
essentially tight with causal first-order objects in `P`, `C` is `*`-autonomous, and `C` has no
correlations with single-state objects, then `A ⟶[C] A'` has no-signalling states for all `A, A'`
in `P`. -/
theorem tight_hasNoSignallingStates_ihom
    {P : ObjectProperty C} (hTight : IsEssentiallyTightCSMC P)
    (hCausal : ∀ B : C, P B → IsCausalObj B) (hSA : IsStarAutonomous C)
    (hNoCorr : HasNoCorrelationsWithSingleState C) {A A' : C} (hPA : P A) (hPA' : P A') :
    HasNoSignallingStates (A ⟶[C] A') :=
  hasNoSignallingStates_ihom
    (isDeterministic_of_isEssentiallyTightCSMC_causal hTight hCausal)
    hNoCorr (preservesDoubleDualEquiv_of_isStarAutonomous hSA)
    (hCausal A hPA) (hCausal A' hPA')
    ((isDoubleDualEquiv_iff A).mpr ((isStarAutonomous_iff C).mp hSA A))
    ((isDoubleDualEquiv_iff A').mpr ((isStarAutonomous_iff C).mp hSA A'))

/-- **Tight `*`-autonomous HOPT stronger no-signalling corollary**: specialization of
`tight_hasNoSignallingStates_ihom` to `IsTightCSMC P`. -/
theorem IsTightCSMC.hasNoSignallingStates_ihom
    {P : ObjectProperty C} (hTight : IsTightCSMC P)
    (hCausal : ∀ B : C, P B → IsCausalObj B) (hSA : IsStarAutonomous C)
    (hNoCorr : HasNoCorrelationsWithSingleState C) {A A' : C} (hPA : P A) (hPA' : P A') :
    HasNoSignallingStates (A ⟶[C] A') :=
  tight_hasNoSignallingStates_ihom hTight.isEssentiallyTightCSMC hCausal hSA hNoCorr hPA hPA'

/-- **Essentially tight `*`-autonomous HOPT supermap marginal invariance**: under the hypotheses of
`tight_hasNoSignallingStates_ihom`, the `X`-marginal of any state `m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X` is
independent of the choice of supermap and discarding effect on `A ⟶[C] A'`. -/
theorem tight_supermap_marginal_eq
    {P : ObjectProperty C} (hTight : IsEssentiallyTightCSMC P)
    (hCausal : ∀ B : C, P B → IsCausalObj B) (hSA : IsStarAutonomous C)
    (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A A' X Y Z : C} (hPA : P A) (hPA' : P A') (m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X)
    (S : (A ⟶[C] A') ⟶ Y) (T : (A ⟶[C] A') ⟶ Z) (e : Y ⟶ 𝟙_ C) (k : Z ⟶ 𝟙_ C) :
    m ≫ ((S ≫ e) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m ≫ ((T ≫ k) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom :=
  (tight_hasNoSignallingStates_ihom hTight hCausal hSA hNoCorr hPA hPA').marginal_eq m S T e k

/-- **Tight `*`-autonomous HOPT supermap marginal invariance**: specialization of
`tight_supermap_marginal_eq` to `IsTightCSMC P`. -/
theorem IsTightCSMC.supermap_marginal_eq
    {P : ObjectProperty C} (hTight : IsTightCSMC P)
    (hCausal : ∀ B : C, P B → IsCausalObj B) (hSA : IsStarAutonomous C)
    (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A A' X Y Z : C} (hPA : P A) (hPA' : P A') (m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X)
    (S : (A ⟶[C] A') ⟶ Y) (T : (A ⟶[C] A') ⟶ Z) (e : Y ⟶ 𝟙_ C) (k : Z ⟶ 𝟙_ C) :
    m ≫ ((S ≫ e) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m ≫ ((T ≫ k) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom :=
  tight_supermap_marginal_eq hTight.isEssentiallyTightCSMC hCausal hSA hNoCorr hPA hPA' m S T e k

end TightCorollaries

/-! ### Appendix J & Erratum 5: Enough-States Counterexample and Sharp Repair -/

section AppendixJErratum

/-- In `DiscreteZObj`, the monoidal product preserves equivalence with double duals because
`DiscreteZObj` is `*`-autonomous. -/
theorem discreteZ_preservesDoubleDualEquiv :
    PreservesDoubleDualEquiv (fun X Y : DiscreteZObj ↦ X ⊗ Y) :=
  preservesDoubleDualEquiv_of_isStarAutonomous discreteZ_isStarAutonomous

/-- In `DiscreteZObj`, the internal hom `(⟨1⟩ : DiscreteZObj) ⟶[DiscreteZObj] (⟨2⟩ : DiscreteZObj)`
does not have no-signalling states: its tensor product with `⟨-1⟩` admits a state from `𝟙_`, while
`𝟙_ DiscreteZObj ⟶ ⟨-1⟩` is empty. -/
theorem discreteZ_not_hasNoSignallingStates_ihom :
    ¬ HasNoSignallingStates ((⟨1⟩ : DiscreteZObj) ⟶[DiscreteZObj] (⟨2⟩ : DiscreteZObj)) := by
  intro hNS
  let A : DiscreteZObj := ⟨1⟩
  let A' : DiscreteZObj := ⟨2⟩
  let X : DiscreteZObj := ⟨-1⟩
  have hJointEq : 𝟙_ DiscreteZObj = (A ⟶[DiscreteZObj] A') ⊗ X := by ext; simp [A, A', X]
  obtain ⟨m', _⟩ := (hasNoSignallingStates_iff _).mp hNS X (eqToHom hJointEq)
  have hOneZero : (⟨1⟩ ⊗ X : DiscreteZObj) = ⟨0⟩ := by ext; simp [X]
  let bad : (⟨1⟩ : DiscreteZObj) ⟶ ⟨0⟩ :=
    (ρ_ (⟨1⟩ : DiscreteZObj)).inv ≫ ((⟨1⟩ : DiscreteZObj) ◁ m') ≫ eqToHom hOneZero
  exact discreteZ_hom_one_zero_isEmpty.elim bad

/-- **Counterexample to the unguarded enough-states no-signalling claim**: `DiscreteZObj` is
deterministic, has no correlations with single-state objects, and its tensor product preserves
double-dual equivalence; `⟨1⟩` and `⟨2⟩` each have enough states and are canonically equivalent to
their double duals; yet `(⟨1⟩ : DiscreteZObj) ⟶[DiscreteZObj] (⟨2⟩ : DiscreteZObj)` fails
`HasNoSignallingStates`. -/
theorem appendixJ_literal_counterexample :
    IsDeterministic DiscreteZObj ∧
      HasNoCorrelationsWithSingleState DiscreteZObj ∧
      PreservesDoubleDualEquiv (fun X Y : DiscreteZObj ↦ X ⊗ Y) ∧
      HasEnoughStates (⟨1⟩ : DiscreteZObj) ∧
      HasEnoughStates (⟨2⟩ : DiscreteZObj) ∧
      IsDoubleDualEquiv (⟨1⟩ : DiscreteZObj) ∧
      IsDoubleDualEquiv (⟨2⟩ : DiscreteZObj) ∧
      ¬ HasNoSignallingStates ((⟨1⟩ : DiscreteZObj) ⟶[DiscreteZObj] (⟨2⟩ : DiscreteZObj)) :=
  ⟨discreteZ_isDeterministic, discreteZ_hasNoCorrelationsWithSingleState,
    discreteZ_preservesDoubleDualEquiv, discreteZ_hasEnoughStates ⟨1⟩,
    discreteZ_hasEnoughStates ⟨2⟩,
    (isDoubleDualEquiv_iff _).mpr
      ((isStarAutonomous_iff DiscreteZObj).mp discreteZ_isStarAutonomous ⟨1⟩),
    (isDoubleDualEquiv_iff _).mpr
      ((isStarAutonomous_iff DiscreteZObj).mp discreteZ_isStarAutonomous ⟨2⟩),
    discreteZ_not_hasNoSignallingStates_ihom⟩

/-- **Sharp repaired enough-states no-signalling theorem**: in a deterministic closed symmetric
monoidal category with no correlations with single-state objects whose tensor product preserves
double-dual equivalence, if `A` and `A'` each have enough states, each admit at least one effect to
`𝟙_ C`, and are canonically equivalent to their double duals, then `A ⟶[C] A'` has no-signalling
states. -/
theorem hasNoSignallingStates_ihom_of_hasEnoughStates
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {A A' : C} (hStatesA : HasEnoughStates A) (hStatesA' : HasEnoughStates A')
    (hEffA : Nonempty (A ⟶ 𝟙_ C)) (hEffA' : Nonempty (A' ⟶ 𝟙_ C))
    (hdA : IsDoubleDualEquiv A) (hdA' : IsDoubleDualEquiv A') :
    HasNoSignallingStates (A ⟶[C] A') :=
  hasNoSignallingStates_ihom hDet hNoCorr hTensor
    (isCausalObj_of_hasEnoughStates hDet hStatesA hEffA)
    (isCausalObj_of_hasEnoughStates hDet hStatesA' hEffA')
    hdA hdA'

/-- **Supermap marginal invariance under enough states and inhabited effects**: corollary of
`hasNoSignallingStates_ihom_of_hasEnoughStates`. -/
theorem supermap_marginal_eq_of_hasEnoughStates
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {A A' X Y Z : C} (hStatesA : HasEnoughStates A) (hStatesA' : HasEnoughStates A')
    (hEffA : Nonempty (A ⟶ 𝟙_ C)) (hEffA' : Nonempty (A' ⟶ 𝟙_ C))
    (hdA : IsDoubleDualEquiv A) (hdA' : IsDoubleDualEquiv A')
    (m : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) (S : (A ⟶[C] A') ⟶ Y) (T : (A ⟶[C] A') ⟶ Z)
    (e : Y ⟶ 𝟙_ C) (k : Z ⟶ 𝟙_ C) :
    m ≫ ((S ≫ e) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = m ≫ ((T ≫ k) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom :=
  (hasNoSignallingStates_ihom_of_hasEnoughStates hDet hNoCorr hTensor hStatesA hStatesA'
    hEffA hEffA' hdA hdA').marginal_eq m S T e k

end AppendixJErratum

end Papers.arxiv_2107_14581
