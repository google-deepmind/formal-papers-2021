module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, "First-Order Modal
   $\xi$-Calculus: On the Aspects of Application and Bisimulation", arXiv:2110.07689 (v4),
   https://arxiv.org/abs/2110.07689. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07689.Bisimulation
public import PaperLib.Logic.Modal.Saturation
import Mathlib.Data.Fintype.Pi

/-!
# Hennessy–Milner Theorem and Infinite-Branching Counterexample for $\mathrm{FOMC}$

This module formalizes the converse of bisimulation invariance (the Hennessy–Milner theorem)
for image-finite genealogical Kripke models, together with the infinite-branching counterexample
showing that image-finiteness cannot be dropped, from Section 4 of Xinyu Wang, *First-Order Modal
$\xi$-Calculus: On the Aspects of Application and Bisimulation* (`arXiv:2110.07689v4`):

- **Modal equivalence (`ModalEquiv`, `ExpandedModalEquiv`)**: equivalence of pointed genealogical
  Kripke models with respect to all $\mathrm{FOMC}$-sentences, and with respect to restricted
  sentences over an expanded constant alphabet $\mathrm{FOMC}'$.
- **Language expansion $\mathrm{FOMC}'$ (`expandLeft`, `expandRight`)**: diagram-style expansion of
  two genealogical Kripke models $\mathcal{M}$ and $\mathcal{N}$ by fresh constant symbols naming
  their children along maps $h : N_{\mathcal{N}} \to N_{\mathcal{M}}$ and
  $g : N_{\mathcal{M}} \to N_{\mathcal{N}}$, together with semantic bridges eliminating fresh
  constants via existential and universal model-variable quantification.
- **Hennessy–Milner expansion lemma (`hennessyMilner_expansion`)**: construction of child-matching
  functions $g : N_{\mathcal{M}} \to N_{\mathcal{N}}$ and $h : N_{\mathcal{N}} \to N_{\mathcal{M}}$
  preserving $n$-step reachability and $\mathrm{FOMC}'$-equivalence.
- **Hennessy–Milner theorem (`hennessyMilner`, `bisimilar_iff_modalEquiv_of_isImageFinite`,
  `PointedKripkeModel.bisimilar_iff_modalEquiv_of_isImageFinite`)**: on image-finite genealogical
  Kripke models, modal equivalence coincides with bisimilarity.
- **Infinite-branching counterexample (`infBranchLeftModel`, `infBranchRightModel`,
  `exists_modalEquiv_not_bisimilar`)**: lifting the infinitely branching tree counterexample
  shows that modal equivalence does not imply bisimilarity without image-finiteness.

## Main declarations

- `Papers.arxiv_2110_07689.ModalEquiv`,
  `Papers.arxiv_2110_07689.ExpandedModalEquiv`: $\mathrm{FOMC}$- and
  $\mathrm{FOMC}'$-equivalence between pointed genealogical Kripke models.
- `Papers.arxiv_2110_07689.expandLeft`, `Papers.arxiv_2110_07689.expandRight`: expanded
  genealogical Kripke models over $C \oplus N_{\mathcal{M}} \oplus N_{\mathcal{N}}$.
- `Papers.arxiv_2110_07689.models_existsList_forallList_eraseExpandedConsts_left`,
  `Papers.arxiv_2110_07689.models_existsList_forallList_eraseExpandedConsts_right`: quantifier
  elimination bridges between $\mathrm{FOMC}'$ and $\mathrm{FOMC}$.
- `Papers.arxiv_2110_07689.hennessyMilner_expansion`: Hennessy–Milner expansion lemma.
- `Papers.arxiv_2110_07689.hennessyMilner`,
  `Papers.arxiv_2110_07689.bisimilar_iff_modalEquiv_of_isImageFinite`,
  `Papers.arxiv_2110_07689.PointedKripkeModel.bisimilar_iff_modalEquiv_of_isImageFinite`:
  Hennessy–Milner theorem for image-finite models.
- `Papers.arxiv_2110_07689.infBranchLeftModel`,
  `Papers.arxiv_2110_07689.infBranchRightModel`,
  `Papers.arxiv_2110_07689.modalEquiv_infBranchLeftModel_infBranchRightModel`,
  `Papers.arxiv_2110_07689.not_bisimilar_infBranchLeftModel_infBranchRightModel`,
  `Papers.arxiv_2110_07689.exists_modalEquiv_not_bisimilar`: sharpness counterexample without
  image-finiteness.

## Source correspondence

- `main.tex` (Section 4, Language Expansion $\mathrm{FOMC}'$):
  `ModalEquiv`, `ExpandedModalEquiv`, `expandLeft`, `expandRight`,
  `models_existsList_forallList_eraseExpandedConsts_left`,
  `models_existsList_forallList_eraseExpandedConsts_right`.
- `main.tex`: `hennessyMilner_expansion`.
- `main.tex`: `hennessyMilner`,
  `bisimilar_iff_modalEquiv_of_isImageFinite`,
  `PointedKripkeModel.bisimilar_iff_modalEquiv_of_isImageFinite`.
- `main.tex` (Section 4, Remark on Image-Finiteness):
  `infBranchLeftModel`, `infBranchRightModel`,
  `modalEquiv_infBranchLeftModel_infBranchRightModel`,
  `not_bisimilar_infBranchLeftModel_infBranchRightModel`,
  `exists_modalEquiv_not_bisimilar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_07689

universe u v w w' w₁ w₂ w₃

section ModalEquivalence

variable {P : Type u} {C : Type v}

/-- Two pointed genealogical Kripke models $(\mathcal{M}, s)$ and $(\mathcal{N}, t)$ are modally
equivalent (`ModalEquiv M s N t`) if they satisfy the exact same $\mathrm{FOMC}$-sentences. -/
def ModalEquiv (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) : Prop :=
  ∀ φ : Formula P C, φ.IsSentence → (Models M s φ ↔ Models N t φ)

/-- Definitional expansion of `ModalEquiv`. -/
lemma modalEquiv_def (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) :
    ModalEquiv M s N t =
      (∀ φ : Formula P C, φ.IsSentence → (Models M s φ ↔ Models N t φ)) := rfl

/-- Unfolding characterization of `ModalEquiv`. -/
@[simp, grind =]
theorem modalEquiv_iff {M : KripkeModel.{u, v, w₁} P C} {s : M.World}
    {N : KripkeModel.{u, v, w₂} P C} {t : N.World} :
    ModalEquiv M s N t ↔ ∀ φ : Formula P C, φ.IsSentence → (Models M s φ ↔ Models N t φ) :=
  Iff.rfl

/-- Reflexivity of `ModalEquiv`. -/
theorem ModalEquiv.refl (M : KripkeModel.{u, v, w} P C) (s : M.World) :
    ModalEquiv M s M s :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `ModalEquiv`. -/
theorem ModalEquiv.symm {M : KripkeModel.{u, v, w₁} P C} {s : M.World}
    {N : KripkeModel.{u, v, w₂} P C} {t : N.World}
    (h : ModalEquiv M s N t) : ModalEquiv N t M s :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of `ModalEquiv`. -/
theorem ModalEquiv.trans {M₁ : KripkeModel.{u, v, w₁} P C} {s₁ : M₁.World}
    {M₂ : KripkeModel.{u, v, w₂} P C} {s₂ : M₂.World}
    {M₃ : KripkeModel.{u, v, w₃} P C} {s₃ : M₃.World}
    (h₁₂ : ModalEquiv M₁ s₁ M₂ s₂) (h₂₃ : ModalEquiv M₂ s₂ M₃ s₃) :
    ModalEquiv M₁ s₁ M₃ s₃ :=
  fun φ hφ ↦ (h₁₂ φ hφ).trans (h₂₃ φ hφ)

/-- Expanded-language modal equivalence (`ExpandedModalEquiv`) over `C ⊕ A`: two pointed models
satisfy the exact same restricted sentences `Formula.IsExpandedSentence`. -/
def ExpandedModalEquiv {A : Type w'}
    (M : KripkeModel.{u, max v w', w₁} P (C ⊕ A)) (s : M.World)
    (N : KripkeModel.{u, max v w', w₂} P (C ⊕ A)) (t : N.World) : Prop :=
  ∀ φ : Formula P (C ⊕ A), φ.IsExpandedSentence → (Models M s φ ↔ Models N t φ)

/-- Definitional expansion of `ExpandedModalEquiv`. -/
lemma expandedModalEquiv_def {A : Type w'}
    (M : KripkeModel.{u, max v w', w₁} P (C ⊕ A)) (s : M.World)
    (N : KripkeModel.{u, max v w', w₂} P (C ⊕ A)) (t : N.World) :
    ExpandedModalEquiv M s N t =
      (∀ φ : Formula P (C ⊕ A), φ.IsExpandedSentence → (Models M s φ ↔ Models N t φ)) := rfl

/-- Unfolding characterization of `ExpandedModalEquiv`. -/
@[simp, grind =]
theorem expandedModalEquiv_iff {A : Type w'}
    {M : KripkeModel.{u, max v w', w₁} P (C ⊕ A)} {s : M.World}
    {N : KripkeModel.{u, max v w', w₂} P (C ⊕ A)} {t : N.World} :
    ExpandedModalEquiv M s N t ↔
      ∀ φ : Formula P (C ⊕ A), φ.IsExpandedSentence → (Models M s φ ↔ Models N t φ) :=
  Iff.rfl

/-- Reflexivity of `ExpandedModalEquiv`. -/
theorem ExpandedModalEquiv.refl {A : Type w'}
    (M : KripkeModel.{u, max v w', w} P (C ⊕ A)) (s : M.World) :
    ExpandedModalEquiv M s M s :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `ExpandedModalEquiv`. -/
theorem ExpandedModalEquiv.symm {A : Type w'}
    {M : KripkeModel.{u, max v w', w₁} P (C ⊕ A)} {s : M.World}
    {N : KripkeModel.{u, max v w', w₂} P (C ⊕ A)} {t : N.World}
    (h : ExpandedModalEquiv M s N t) : ExpandedModalEquiv N t M s :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of `ExpandedModalEquiv`. -/
theorem ExpandedModalEquiv.trans {A : Type w'}
    {M₁ : KripkeModel.{u, max v w', w₁} P (C ⊕ A)} {s₁ : M₁.World}
    {M₂ : KripkeModel.{u, max v w', w₂} P (C ⊕ A)} {s₂ : M₂.World}
    {M₃ : KripkeModel.{u, max v w', w₃} P (C ⊕ A)} {s₃ : M₃.World}
    (h₁₂ : ExpandedModalEquiv M₁ s₁ M₂ s₂) (h₂₃ : ExpandedModalEquiv M₂ s₂ M₃ s₃) :
    ExpandedModalEquiv M₁ s₁ M₃ s₃ :=
  fun φ hφ ↦ (h₁₂ φ hφ).trans (h₂₃ φ hφ)

end ModalEquivalence

section LanguageExpansion

variable {P : Type u} {C : Type v}

/-- Expand a genealogical Kripke model over `C ⊕ A` by interpreting each fresh constant `.inr a`
as `some (mapA a)` while lifting child models along `Sum.inl`. -/
abbrev expandModel (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (mapA : A → M.Child) : KripkeModel.{u, max v w', w} P (C ⊕ A) :=
  KripkeModel.mk' M.nonempty M.rel M.val M.Child M.childWorld
    (fun idx ↦ (M.child idx).liftConst A)
    (fun s c ↦ match c with
      | .inl c₀ => M.assign s c₀
      | .inr a => some (mapA a))
    M.trans

/-- Left expanded genealogical Kripke model over `C ⊕ M.Child ⊕ N.Child`, interpreting each left
child constant `.inr (.inl idx)` as `idx` and each right child constant `.inr (.inr idx')` via
`h idx'`, while lifting child models along `Sum.inl`. -/
abbrev expandLeft (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) :
    KripkeModel.{u, max v (max w₁ w₂), w₁} P (C ⊕ M.Child ⊕ N.Child) :=
  expandModel M (M.Child ⊕ N.Child) (Sum.elim id h)

/-- Right expanded genealogical Kripke model over `C ⊕ M.Child ⊕ N.Child`, interpreting each left
child constant `.inr (.inl idx)` via `g idx` and each right child constant `.inr (.inr idx')` as
`idx'`, while lifting child models along `Sum.inl`. -/
abbrev expandRight (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) :
    KripkeModel.{u, max v (max w₁ w₂), w₂} P (C ⊕ M.Child ⊕ N.Child) :=
  expandModel N (M.Child ⊕ N.Child) (Sum.elim g id)

/-- Accessibility relation of `expandLeft M N h`. -/
theorem rel_expandLeft (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) : (expandLeft M N h).rel = M.rel := rfl

/-- Valuation of `expandLeft M N h`. -/
theorem val_expandLeft (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) : (expandLeft M N h).val = M.val := rfl

/-- Child-state tracking map of `expandLeft M N h`. -/
theorem trans_expandLeft (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) : (expandLeft M N h).trans = M.trans := rfl

/-- Child model `idx` of `expandLeft M N h`. -/
theorem childModel_expandLeft (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) (idx : M.Child) :
    (expandLeft M N h).childModel idx = (M.childModel idx).liftConst (M.Child ⊕ N.Child) := rfl

/-- Base-constant assignment in `expandLeft M N h`. -/
theorem assign_expandLeft_inl (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) (s : M.World) (c₀ : C) :
    (expandLeft M N h).assign s (.inl c₀) = M.assign s c₀ := rfl

/-- Left child-constant assignment in `expandLeft M N h`. -/
theorem assign_expandLeft_inr_inl (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) (s : M.World) (idx : M.Child) :
    (expandLeft M N h).assign s (.inr (.inl idx)) = some idx := rfl

/-- Right child-constant assignment in `expandLeft M N h`. -/
theorem assign_expandLeft_inr_inr (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) (s : M.World) (idx' : N.Child) :
    (expandLeft M N h).assign s (.inr (.inr idx')) = some (h idx') := rfl

/-- Accessibility relation of `expandRight M N g`. -/
theorem rel_expandRight (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) : (expandRight M N g).rel = N.rel := rfl

/-- Valuation of `expandRight M N g`. -/
theorem val_expandRight (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) : (expandRight M N g).val = N.val := rfl

/-- Child-state tracking map of `expandRight M N g`. -/
theorem trans_expandRight (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) : (expandRight M N g).trans = N.trans := rfl

/-- Child model `idx'` of `expandRight M N g`. -/
theorem childModel_expandRight (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) (idx' : N.Child) :
    (expandRight M N g).childModel idx' = (N.childModel idx').liftConst (M.Child ⊕ N.Child) := rfl

/-- Base-constant assignment in `expandRight M N g`. -/
theorem assign_expandRight_inl (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) (t : N.World) (c₀ : C) :
    (expandRight M N g).assign t (.inl c₀) = N.assign t c₀ := rfl

/-- Left child-constant assignment in `expandRight M N g`. -/
theorem assign_expandRight_inr_inl (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) (t : N.World) (idx : M.Child) :
    (expandRight M N g).assign t (.inr (.inl idx)) = some (g idx) := rfl

/-- Right child-constant assignment in `expandRight M N g`. -/
theorem assign_expandRight_inr_inr (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) (t : N.World) (idx' : N.Child) :
    (expandRight M N g).assign t (.inr (.inr idx')) = some idx' := rfl

private def eraseConsts {A : Type w'} (varMap : A → ℕ) : Formula P (C ⊕ A) → Formula P C
  | .fvar X => .fvar X
  | .top => .top
  | .prop p => .prop p
  | .queryVar φ x =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ x
      | none => .top
  | .queryConst φ (.inl c) =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryConst φ₀ c
      | none => .top
  | .queryConst φ (.inr a) =>
      match φ.toBaseFormula? with
      | some φ₀ => .queryVar φ₀ (varMap a)
      | none => .top
  | .neg φ => .neg (eraseConsts varMap φ)
  | .and φ ψ => .and (eraseConsts varMap φ) (eraseConsts varMap ψ)
  | .box φ => .box (eraseConsts varMap φ)
  | .all x φ => .all x (eraseConsts varMap φ)
  | .xi X φ =>
      match φ.toBaseFormula? with
      | some φ₀ => .xi X φ₀
      | none => .top

private lemma eraseConsts_sumElim {A₁ A₂ : Type*} (xMap : A₁ → ℕ) (yMap : A₂ → ℕ)
    (φ : Formula P (C ⊕ A₁ ⊕ A₂)) :
    eraseConsts (Sum.elim xMap yMap) φ = Formula.eraseExpandedConsts xMap yMap φ := by
  induction φ with
  | fvar _ | top | prop _ => rfl
  | queryVar ψ x =>
    rw [Formula.eraseExpandedConsts_queryVar_eq]
    cases h : ψ.toBaseFormula? <;> simp [eraseConsts, h]
  | queryConst ψ c =>
    rcases c with c | a₁ | a₂
    · rw [Formula.eraseExpandedConsts_queryConst_inl_eq]
      cases h : ψ.toBaseFormula? <;> simp [eraseConsts, h]
    · rw [Formula.eraseExpandedConsts_queryConst_inr_inl_eq]
      cases h : ψ.toBaseFormula? <;> simp [eraseConsts, h]
    · rw [Formula.eraseExpandedConsts_queryConst_inr_inr_eq]
      cases h : ψ.toBaseFormula? <;> simp [eraseConsts, h]
  | neg ψ ih =>
    simp [eraseConsts, ih]
  | and ψ χ ih₁ ih₂ =>
    simp [eraseConsts, ih₁, ih₂]
  | box ψ ih =>
    simp [eraseConsts, ih]
  | all x ψ ih =>
    simp [eraseConsts, ih]
  | xi X ψ =>
    rw [Formula.eraseExpandedConsts_xi_eq]
    cases h : ψ.toBaseFormula? <;> simp [eraseConsts, h]

private lemma formulaEnvOK_update_xi {j : FormulaEnv P C} (hj : FormulaEnvOK j)
    {X : ℕ} {ψ : Formula P C} (hxi : (Formula.xi X ψ).IsEvaluable) :
    FormulaEnvOK (updateFormulaEnv j X ψ) ∧
      ∀ Y ∈ ψ.freeFormulaVars, (updateFormulaEnv j X ψ Y).isSome := by
  obtain ⟨hfm, hff⟩ := hxi.xi_closed X ψ (.refl _)
  have hevψ : ψ.IsEvaluable := hxi.of_isSubformula (.xi X (.refl _))
  have h0 : ψ.unguardedFVarCount = 0 :=
    Formula.unguardedFVarCount_eq_zero_of_freeFormulaVarsAux_empty hff
  have hsub : ∀ Y ∈ ψ.freeFormulaVars, Y = X := fun Y hY ↦
    Finset.mem_singleton.mp (Formula.freeFormulaVars_subset_singleton_of_xi hff hY)
  refine ⟨fun Y χ hY ↦ ?_, fun Y hY ↦ ?_⟩
  · by_cases hYX : Y = X
    · subst hYX
      simp only [updateFormulaEnv_self, Option.some.injEq] at hY
      subst hY
      exact ⟨hevψ, hfm, h0, hsub⟩
    · rw [updateFormulaEnv_of_ne j hYX] at hY
      exact hj Y χ hY
  · rw [hsub Y hY]
    simp

private lemma isEvaluable_of_mapConst_inl {A : Type w'} {φ₀ : Formula P C}
    (h : (φ₀.mapConst (Sum.inl : C → C ⊕ A)).IsEvaluable) : φ₀.IsEvaluable := by
  rw [← Formula.checkSubformulas_eq_true_iff] at h ⊢
  simpa using h

private lemma eval_liftConst_empty (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (j₀ : FormulaEnv P C) (ψ₀ : Formula P C) :
    eval (M.liftConst A) (emptyModelEnv (M.liftConst A))
      (fun X ↦ (j₀ X).map (Formula.mapConst Sum.inl)) (ψ₀.mapConst Sum.inl) =
      eval M (emptyModelEnv M) j₀ ψ₀ := by
  have heq := eval_mapConst_inl M A (emptyModelEnv M) j₀ ψ₀
  have hempty : (fun y ↦ (emptyModelEnv M y).map (M.2.liftChild A)) =
      emptyModelEnv (M.liftConst A) := by
    ext y; rfl
  rwa [hempty] at heq

private lemma eval_liftConst_empty_all (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (φ : Formula P C) :
    eval (M.liftConst A) (emptyModelEnv (M.liftConst A))
      (emptyFormulaEnv P (C ⊕ A)) (φ.mapConst Sum.inl) =
      eval M (emptyModelEnv M) (emptyFormulaEnv P C) φ := by
  have heq := eval_liftConst_empty M A (emptyFormulaEnv P C) φ
  have hj : (fun X ↦ (emptyFormulaEnv P C X).map
      (Formula.mapConst (Sum.inl : C → C ⊕ A))) = emptyFormulaEnv P (C ⊕ A) := by
    ext X; rfl
  rwa [hj] at heq

private lemma eval_expandModel_mapConst_inl
    (M : KripkeModel.{u, v, w} P C) (A : Type w') (mapA : A → M.Child)
    (i₁ : ModelEnv (expandModel M A mapA)) (i₀ : ModelEnv M) (hi : ∀ x, i₁ x = i₀ x)
    (j₀ : FormulaEnv P C) (hj₀ : FormulaEnvOK j₀) (ψ₀ : Formula P C) (hev : ψ₀.IsEvaluable)
    (hdom : ∀ X ∈ ψ₀.freeFormulaVars, (j₀ X).isSome) :
    eval (expandModel M A mapA) i₁
      (fun X ↦ (j₀ X).map (Formula.mapConst (Sum.inl : C → C ⊕ A)))
      (ψ₀.mapConst Sum.inl) = eval M i₀ j₀ ψ₀ := by
  have hkey : ∀ (k : ℕ × ℕ) (ψ₀ : Formula P C),
      k = (ψ₀.unguardedFVarCount, ψ₀.size) →
      ∀ (i₁ : ModelEnv (expandModel M A mapA)) (i₀ : ModelEnv M),
        (∀ x, i₁ x = i₀ x) → ∀ (j₀ : FormulaEnv P C),
        FormulaEnvOK j₀ → ψ₀.IsEvaluable →
        (∀ X ∈ ψ₀.freeFormulaVars, (j₀ X).isSome) →
        eval (expandModel M A mapA) i₁
          (fun X ↦ (j₀ X).map (Formula.mapConst (Sum.inl : C → C ⊕ A)))
          (ψ₀.mapConst Sum.inl) = eval M i₀ j₀ ψ₀ := by
    intro k
    induction k using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
    | h k ih =>
      rintro ψ₀ rfl i₁ i₀ hi j₀ hj₀ hev hdom
      cases ψ₀ with
      | fvar X =>
        have hsome : (j₀ X).isSome := hdom X (by simp [Formula.freeFormulaVars_def])
        rcases Option.isSome_iff_exists.mp hsome with ⟨χ, hχ⟩
        obtain ⟨hevχ, _, h0, hsub⟩ := hj₀ X χ hχ
        have hlt : χ.unguardedFVarCount < 1 := by omega
        have hlt' : (χ.mapConst (Sum.inl : C → C ⊕ A)).unguardedFVarCount < 1 := by
          simpa using hlt
        rw [Formula.mapConst_fvar, eval_fvar_of_lt _ i₁ _ (by simp [hχ]) hlt',
          eval_fvar_of_lt _ i₀ j₀ hχ hlt]
        exact ih (χ.unguardedFVarCount, χ.size) (Prod.Lex.left _ _ hlt)
          χ rfl i₁ i₀ hi j₀ hj₀ hevχ (fun Y hY ↦ by rw [hsub Y hY]; exact hsome)
      | top => simp
      | prop p => simp
      | queryVar χ x =>
        rw [Formula.mapConst_queryVar]
        cases hx : i₁ x with
        | none =>
          rw [eval_queryVar_of_none _ i₁ _ _ hx,
            eval_queryVar_of_none _ i₀ j₀ _ (hi x ▸ hx)]
        | some idx =>
          rw [eval_queryVar_of_eq _ i₁ _ _ hx, eval_queryVar_of_eq _ i₀ j₀ _ (hi x ▸ hx)]
          simp only [eval_liftConst_empty (M.childModel idx) A j₀ χ]
      | queryConst χ c =>
        rw [Formula.mapConst_queryConst, eval_queryConst, eval_queryConst]
        ext s
        refine exists_congr fun idx ↦ and_congr_right fun _ ↦ ?_
        change M.trans s idx ∈ eval ((M.childModel idx).liftConst A) (emptyModelEnv _) _ _ ↔ _
        rw [eval_liftConst_empty (M.childModel idx) A j₀ χ]
      | neg χ =>
        rw [Formula.mapConst_neg, eval_neg, eval_neg]
        rw [ih (χ.unguardedFVarCount, χ.size) (prodLex_of_le_of_lt le_rfl (by simp))
          χ rfl i₁ i₀ hi j₀ hj₀ (hev.of_isSubformula (.neg (.refl _))) hdom]
      | and χ₁ χ₂ =>
        rw [Formula.mapConst_and, eval_and, eval_and]
        have hdom₁ : ∀ X ∈ χ₁.freeFormulaVars, (j₀ X).isSome := fun X hX ↦ by
          apply hdom X
          rw [Formula.freeFormulaVars_def] at hX ⊢
          simp [hX]
        have hdom₂ : ∀ X ∈ χ₂.freeFormulaVars, (j₀ X).isSome := fun X hX ↦ by
          apply hdom X
          rw [Formula.freeFormulaVars_def] at hX ⊢
          simp [hX]
        rw [ih (χ₁.unguardedFVarCount, χ₁.size)
            (prodLex_of_le_of_lt (by simp) (by simp))
            χ₁ rfl i₁ i₀ hi j₀ hj₀ (hev.of_isSubformula (.and_left (.refl _))) hdom₁,
          ih (χ₂.unguardedFVarCount, χ₂.size)
            (prodLex_of_le_of_lt (by simp) (by simp))
            χ₂ rfl i₁ i₀ hi j₀ hj₀ (hev.of_isSubformula (.and_right (.refl _))) hdom₂]
      | box χ =>
        rw [Formula.mapConst_box, eval_box, eval_box]
        rw [ih (χ.unguardedFVarCount, χ.size) (prodLex_of_le_of_lt le_rfl (by simp))
          χ rfl i₁ i₀ hi j₀ hj₀ (hev.of_isSubformula (.box (.refl _))) hdom]
      | all x χ =>
        rw [Formula.mapConst_all, eval_all, eval_all]
        ext s
        refine forall_congr' fun idx ↦ ?_
        have hdom' : ∀ X ∈ χ.freeFormulaVars, (j₀ X).isSome := fun X hX ↦ by
          apply hdom X
          rw [Formula.freeFormulaVars_def] at hX ⊢
          exact hX
        have hi' : ∀ y, updateModelEnv i₁ x idx y = updateModelEnv i₀ x idx y := by
          intro y
          by_cases hyx : y = x
          · subst hyx
            rw [updateModelEnv_self, updateModelEnv_self]
          · rw [updateModelEnv_of_ne _ hyx, updateModelEnv_of_ne _ hyx, hi y]
        rw [ih (χ.unguardedFVarCount, χ.size) (prodLex_of_le_of_lt le_rfl (by simp))
          χ rfl (updateModelEnv i₁ x idx) (updateModelEnv i₀ x idx) hi'
          j₀ hj₀ (hev.of_isSubformula (.all x (.refl _))) hdom']
      | xi X χ =>
        rw [Formula.mapConst_xi, eval_xi, eval_xi]
        obtain ⟨hj', hdom'⟩ := formulaEnvOK_update_xi hj₀ hev
        have hfun : updateFormulaEnv
            (fun Y ↦ (j₀ Y).map (Formula.mapConst (Sum.inl : C → C ⊕ A)))
            X (χ.mapConst Sum.inl) =
            fun Y ↦ (updateFormulaEnv j₀ X χ Y).map (Formula.mapConst Sum.inl) := by
          ext Y
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp [hYX]
        rw [hfun]
        exact ih (χ.unguardedFVarCount, χ.size) (prodLex_of_le_of_lt le_rfl (by simp))
          χ rfl i₁ i₀ hi (updateFormulaEnv j₀ X χ) hj'
          (hev.of_isSubformula (.xi X (.refl _))) hdom'
  exact hkey (ψ₀.unguardedFVarCount, ψ₀.size) ψ₀ rfl i₁ i₀ hi j₀ hj₀ hev hdom

private lemma eval_expandModel_eraseConsts
    (M : KripkeModel.{u, v, w} P C) (A : Type w')
    (mapA : A → M.Child) (varMap : A → ℕ)
    (φ : Formula P (C ⊕ A))
    (hres : φ.IsRestrictedConst) (hev : φ.IsEvaluable)
    (i₁ : ModelEnv (expandModel M A mapA)) (i₀ : ModelEnv M)
    (j₀ : FormulaEnv P C) (hj₀ : FormulaEnvOK j₀)
    (hdom : ∀ X ∈ φ.freeFormulaVars, (j₀ X).isSome)
    (hfresh : ∀ x ∈ φ.allModelVars, ∀ a : A, varMap a ≠ x)
    (hi_agree : ∀ x ∈ φ.allModelVars, i₁ x = i₀ x)
    (hi_varMap : ∀ a : A, i₀ (varMap a) = some (mapA a)) :
    eval (expandModel M A mapA) i₁
      (fun X ↦ (j₀ X).map (Formula.mapConst (Sum.inl : C → C ⊕ A))) φ =
      eval M i₀ j₀ (eraseConsts varMap φ) := by
  induction φ generalizing i₁ i₀ with
  | fvar X =>
    have hsome : (j₀ X).isSome := hdom X (by simp [Formula.freeFormulaVars_def])
    rcases Option.isSome_iff_exists.mp hsome with ⟨χ₀, hχ₀⟩
    obtain ⟨hevχ, hfmχ, h0, hsub⟩ := hj₀ X χ₀ hχ₀
    have hlt : χ₀.unguardedFVarCount < 1 := by omega
    have hlt' : (χ₀.mapConst (Sum.inl : C → C ⊕ A)).unguardedFVarCount < 1 := by
      simpa using hlt
    simp only [eraseConsts]
    rw [eval_fvar_of_lt _ i₁ _ (by simp [hχ₀]) hlt', eval_fvar_of_lt _ i₀ j₀ hχ₀ hlt]
    rw [eval_expandModel_mapConst_inl M A mapA i₁ i₁ (fun _ ↦ rfl) j₀ hj₀ χ₀ hevχ
      (fun Y hY ↦ by rw [hsub Y hY]; exact hsome)]
    exact eval_congr_modelEnv M χ₀ hevχ i₁ i₀ j₀ hj₀ (fun x hx ↦ by simp [hfmχ] at hx)
  | top => simp [eraseConsts]
  | prop p => simp [eraseConsts]
  | queryVar ψ x =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hψ_eq := Formula.eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀
    have hx_eq : i₁ x = i₀ x := hi_agree x (by simp)
    subst hψ_eq
    simp only [eraseConsts, Formula.toBaseFormula?_mapConst_inl]
    cases hx : i₁ x with
    | none =>
      rw [eval_queryVar_of_none _ i₁ _ _ hx, eval_queryVar_of_none _ i₀ j₀ _ (hx_eq ▸ hx)]
    | some idx =>
      rw [eval_queryVar_of_eq _ i₁ _ _ hx, eval_queryVar_of_eq _ i₀ j₀ _ (hx_eq ▸ hx)]
      simp only [eval_liftConst_empty (M.childModel idx) A j₀ ψ₀]
  | queryConst ψ c =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hψ_eq := Formula.eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀
    subst hψ_eq
    rcases c with c₀ | a
    · simp only [eraseConsts, Formula.toBaseFormula?_mapConst_inl]
      rw [eval_queryConst, eval_queryConst]
      ext s
      refine exists_congr fun idx ↦ and_congr_right fun _ ↦ ?_
      change M.trans s idx ∈ eval ((M.childModel idx).liftConst A) (emptyModelEnv _) _ _ ↔ _
      rw [eval_liftConst_empty (M.childModel idx) A j₀ ψ₀]
    · simp only [eraseConsts, Formula.toBaseFormula?_mapConst_inl]
      rw [eval_queryConst, eval_queryVar_of_eq _ i₀ j₀ _ (hi_varMap a)]
      ext s
      change (∃ idx, some (mapA a) = some idx ∧
        M.trans s idx ∈ eval ((M.childModel idx).liftConst A) (emptyModelEnv _) _ _) ↔ _
      simp only [Option.some.injEq, exists_eq_left']
      rw [eval_liftConst_empty (M.childModel (mapA a)) A j₀ ψ₀]
      rfl
  | neg ψ ih =>
    simp only [eraseConsts, eval_neg]
    rw [ih hres (hev.of_isSubformula (.neg (.refl _))) i₁ i₀ hdom hfresh hi_agree hi_varMap]
  | and ψ χ ih₁ ih₂ =>
    simp only [eraseConsts, eval_and]
    have hdom₁ : ∀ X ∈ ψ.freeFormulaVars, (j₀ X).isSome := fun X hX ↦ by
      apply hdom X
      rw [Formula.freeFormulaVars_def] at hX ⊢
      simp [hX]
    have hdom₂ : ∀ X ∈ χ.freeFormulaVars, (j₀ X).isSome := fun X hX ↦ by
      apply hdom X
      rw [Formula.freeFormulaVars_def] at hX ⊢
      simp [hX]
    have hfresh₁ : ∀ x ∈ ψ.allModelVars, ∀ a : A, varMap a ≠ x :=
      fun x hx ↦ hfresh x (by simp [hx])
    have hfresh₂ : ∀ x ∈ χ.allModelVars, ∀ a : A, varMap a ≠ x :=
      fun x hx ↦ hfresh x (by simp [hx])
    have hi₁ : ∀ x ∈ ψ.allModelVars, i₁ x = i₀ x := fun x hx ↦ hi_agree x (by simp [hx])
    have hi₂ : ∀ x ∈ χ.allModelVars, i₁ x = i₀ x := fun x hx ↦ hi_agree x (by simp [hx])
    rw [ih₁ hres.1 (hev.of_isSubformula (.and_left (.refl _))) i₁ i₀ hdom₁ hfresh₁ hi₁ hi_varMap,
      ih₂ hres.2 (hev.of_isSubformula (.and_right (.refl _))) i₁ i₀ hdom₂ hfresh₂ hi₂ hi_varMap]
  | box ψ ih =>
    simp only [eraseConsts, eval_box]
    rw [ih hres (hev.of_isSubformula (.box (.refl _))) i₁ i₀ hdom hfresh hi_agree hi_varMap]
  | all x ψ ih =>
    simp only [eraseConsts, eval_all]
    ext s
    refine forall_congr' fun idx ↦ ?_
    have hfresh' : ∀ y ∈ ψ.allModelVars, ∀ a : A, varMap a ≠ y :=
      fun y hy ↦ hfresh y (by simp [hy])
    have hi_agree' : ∀ y ∈ ψ.allModelVars,
        updateModelEnv i₁ x idx y = updateModelEnv i₀ x idx y := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        rw [updateModelEnv_self, updateModelEnv_self]
      · rw [updateModelEnv_of_ne _ hyx, updateModelEnv_of_ne _ hyx, hi_agree y (by simp [hy])]
    have hi_varMap' : ∀ a : A, updateModelEnv i₀ x idx (varMap a) = some (mapA a) := by
      intro a
      have hne : varMap a ≠ x := hfresh x (by simp) a
      rw [updateModelEnv_of_ne _ hne, hi_varMap a]
    have hdom' : ∀ X ∈ ψ.freeFormulaVars, (j₀ X).isSome := fun X hX ↦ by
      apply hdom X
      rw [Formula.freeFormulaVars_def] at hX ⊢
      exact hX
    rw [ih hres (hev.of_isSubformula (.all x (.refl _)))
      (updateModelEnv i₁ x idx) (updateModelEnv i₀ x idx)
      hdom' hfresh' hi_agree' hi_varMap']
  | xi X ψ =>
    rcases Option.isSome_iff_exists.mp hres with ⟨ψ₀, hψ₀⟩
    have hψ_eq := Formula.eq_mapConst_inl_of_toBaseFormula?_eq_some hψ₀
    subst hψ_eq
    simp only [eraseConsts, Formula.toBaseFormula?_mapConst_inl]
    obtain ⟨hfm, hff⟩ := hev.xi_closed X (ψ₀.mapConst Sum.inl) (.refl _)
    have hff₀ : (Formula.xi X ψ₀).freeFormulaVars = ∅ := by
      have hmap : ((Formula.xi X ψ₀).mapConst (Sum.inl : C → C ⊕ A)).freeFormulaVars =
          (Formula.xi X ψ₀).freeFormulaVars :=
        Formula.freeFormulaVars_mapConst Sum.inl (Formula.xi X ψ₀)
      rw [← hmap]
      exact hff
    have hfm₀ : ψ₀.freeModelVars = ∅ := by
      have hmap : ((Formula.xi X ψ₀).mapConst (Sum.inl : C → C ⊕ A)).freeModelVars =
          (Formula.xi X ψ₀).freeModelVars :=
        Formula.freeModelVars_mapConst Sum.inl (Formula.xi X ψ₀)
      exact hmap ▸ hfm
    have hevxi₀ : (Formula.xi X ψ₀).IsEvaluable := isEvaluable_of_mapConst_inl hev
    change eval (expandModel M A mapA) i₁
      (fun Y ↦ (j₀ Y).map (Formula.mapConst (Sum.inl : C → C ⊕ A)))
      ((Formula.xi X ψ₀).mapConst Sum.inl) = eval M i₀ j₀ (Formula.xi X ψ₀)
    rw [eval_expandModel_mapConst_inl M A mapA i₁ i₁ (fun _ ↦ rfl) j₀ hj₀ (Formula.xi X ψ₀) hevxi₀
      (fun Y hY ↦ by simp [hff₀] at hY)]
    exact eval_congr_modelEnv M (Formula.xi X ψ₀) hevxi₀ i₁ i₀ j₀ hj₀
      (fun x hx ↦ by simp [hfm₀] at hx)

/-- Semantic bridge for `expandLeft`: on restricted evaluable formulas whose bound/queried model
variables avoid the fresh constant images `xMap` and `yMap`, evaluation in `expandLeft M N h`
coincides with evaluation of `Formula.eraseExpandedConsts xMap yMap φ` in `M` whenever the
model environments agree on `φ.allModelVars` and map `xMap a₁ ↦ a₁` and `yMap a₂ ↦ h a₂`. -/
theorem eval_expandLeft_eraseExpandedConsts
    (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (h : N.Child → M.Child) (xMap : M.Child → ℕ) (yMap : N.Child → ℕ)
    (φ : Formula P (C ⊕ M.Child ⊕ N.Child))
    (hres : φ.IsRestrictedConst) (hev : φ.IsEvaluable)
    (i₁ : ModelEnv (expandLeft M N h)) (i₀ : ModelEnv M)
    (j₀ : FormulaEnv P C) (hj₀ : FormulaEnvOK j₀)
    (hdom : ∀ X ∈ φ.freeFormulaVars, (j₀ X).isSome)
    (hfresh : ∀ x ∈ φ.allModelVars, (∀ a₁, xMap a₁ ≠ x) ∧ (∀ a₂, yMap a₂ ≠ x))
    (hi_agree : ∀ x ∈ φ.allModelVars, i₁ x = i₀ x)
    (hi_xMap : ∀ a₁ : M.Child, i₀ (xMap a₁) = some a₁)
    (hi_yMap : ∀ a₂ : N.Child, i₀ (yMap a₂) = some (h a₂)) :
    eval (expandLeft M N h) i₁
      (fun X ↦ (j₀ X).map (Formula.mapConst (Sum.inl : C → C ⊕ M.Child ⊕ N.Child))) φ =
      eval M i₀ j₀ (Formula.eraseExpandedConsts xMap yMap φ) := by
  rw [← eraseConsts_sumElim xMap yMap φ]
  refine eval_expandModel_eraseConsts M (M.Child ⊕ N.Child) (Sum.elim id h)
    (Sum.elim xMap yMap) φ hres hev i₁ i₀ j₀ hj₀ hdom ?_ hi_agree ?_
  · rintro x hx (a₁ | a₂)
    · exact (hfresh x hx).1 a₁
    · exact (hfresh x hx).2 a₂
  · rintro (a₁ | a₂)
    · exact hi_xMap a₁
    · exact hi_yMap a₂

/-- Semantic bridge for `expandRight`: symmetric counterpart of
`eval_expandLeft_eraseExpandedConsts` relating evaluation in `expandRight M N g` to evaluation of
`Formula.eraseExpandedConsts xMap yMap φ` in `N`. -/
theorem eval_expandRight_eraseExpandedConsts
    (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (g : M.Child → N.Child) (xMap : M.Child → ℕ) (yMap : N.Child → ℕ)
    (φ : Formula P (C ⊕ M.Child ⊕ N.Child))
    (hres : φ.IsRestrictedConst) (hev : φ.IsEvaluable)
    (i₁ : ModelEnv (expandRight M N g)) (i₀ : ModelEnv N)
    (j₀ : FormulaEnv P C) (hj₀ : FormulaEnvOK j₀)
    (hdom : ∀ X ∈ φ.freeFormulaVars, (j₀ X).isSome)
    (hfresh : ∀ x ∈ φ.allModelVars, (∀ a₁, xMap a₁ ≠ x) ∧ (∀ a₂, yMap a₂ ≠ x))
    (hi_agree : ∀ x ∈ φ.allModelVars, i₁ x = i₀ x)
    (hi_xMap : ∀ a₁ : M.Child, i₀ (xMap a₁) = some (g a₁))
    (hi_yMap : ∀ a₂ : N.Child, i₀ (yMap a₂) = some a₂) :
    eval (expandRight M N g) i₁
      (fun X ↦ (j₀ X).map (Formula.mapConst (Sum.inl : C → C ⊕ M.Child ⊕ N.Child))) φ =
      eval N i₀ j₀ (Formula.eraseExpandedConsts xMap yMap φ) := by
  rw [← eraseConsts_sumElim xMap yMap φ]
  refine eval_expandModel_eraseConsts N (M.Child ⊕ N.Child) (Sum.elim g id)
    (Sum.elim xMap yMap) φ hres hev i₁ i₀ j₀ hj₀ hdom ?_ hi_agree ?_
  · rintro x hx (a₁ | a₂)
    · exact (hfresh x hx).1 a₁
    · exact (hfresh x hx).2 a₂
  · rintro (a₁ | a₂)
    · exact hi_xMap a₁
    · exact hi_yMap a₂

/-- Left quantifier-elimination bridge: if `expandLeft M N h, s ⊨ φ` for every map
`h : N.Child → M.Child`, then `M, s ⊨ ∃ \vec{x}. ∀ \vec{y}. eraseExpandedConsts xMap yMap φ`. -/
theorem models_existsList_forallList_eraseExpandedConsts_left
    (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C)
    (xMap : M.Child → ℕ) (yMap : N.Child → ℕ)
    (hx_inj : Function.Injective xMap) (hxy_disj : ∀ a₁ a₂, xMap a₁ ≠ yMap a₂)
    (l₁ : List M.Child) (hl₁ : ∀ a₁, a₁ ∈ l₁)
    (l₂ : List N.Child) (hl₂ : ∀ a₂, a₂ ∈ l₂)
    {φ : Formula P (C ⊕ M.Child ⊕ N.Child)} (hφ : φ.IsExpandedSentence)
    (hx_fresh : ∀ a₁, φ.freshModelVarBound ≤ xMap a₁)
    (hy_fresh : ∀ a₂, φ.freshModelVarBound ≤ yMap a₂)
    (hmodels : ∀ h : N.Child → M.Child, Models (expandLeft M N h) s φ) :
    Models M s (Formula.existsList (l₁.map xMap)
      (Formula.forallList (l₂.map yMap) (Formula.eraseExpandedConsts xMap yMap φ))) := by
  classical
  simp only [models_def, eval_existsList, eval_forallList, Set.mem_ofPred_eq]
  let σ₁ : {z : ℕ // z ∈ l₁.map xMap} → M.Child :=
    fun ⟨_, hz⟩ ↦ (List.mem_map.mp hz).choose
  have hσ₁ : ∀ a₁ : M.Child,
      σ₁ ⟨xMap a₁, List.mem_map_of_mem (hl₁ a₁)⟩ = a₁ := fun a₁ ↦ by
    have hmem : xMap a₁ ∈ l₁.map xMap := List.mem_map_of_mem (hl₁ a₁)
    exact hx_inj (List.mem_map.mp hmem).choose_spec.2
  refine ⟨σ₁, fun σ₂ ↦ ?_⟩
  let h : N.Child → M.Child := fun a₂ ↦ σ₂ ⟨yMap a₂, List.mem_map_of_mem (hl₂ a₂)⟩
  let i₀ : ModelEnv M :=
    overrideModelEnv (overrideModelEnv (emptyModelEnv M) (l₁.map xMap) σ₁) (l₂.map yMap) σ₂
  have hfresh : ∀ x ∈ φ.allModelVars, (∀ a₁, xMap a₁ ≠ x) ∧ (∀ a₂, yMap a₂ ≠ x) := by
    intro x hx
    have hlt := Formula.lt_freshModelVarBound hx
    exact ⟨fun a₁ heq ↦ by have := hx_fresh a₁; omega,
      fun a₂ heq ↦ by have := hy_fresh a₂; omega⟩
  have hi_agree : ∀ x ∈ φ.allModelVars,
      emptyModelEnv (expandLeft M N h) x = i₀ x := by
    intro x hx
    have hx₁ : x ∉ l₁.map xMap := by
      rw [List.mem_map]
      rintro ⟨a₁, -, heq⟩
      exact (hfresh x hx).1 a₁ heq
    have hx₂ : x ∉ l₂.map yMap := by
      rw [List.mem_map]
      rintro ⟨a₂, -, heq⟩
      exact (hfresh x hx).2 a₂ heq
    dsimp only [i₀]
    rw [overrideModelEnv_of_notMem _ σ₂ hx₂, overrideModelEnv_of_notMem _ σ₁ hx₁]
    rfl
  have hi_xMap : ∀ a₁ : M.Child, i₀ (xMap a₁) = some a₁ := by
    intro a₁
    have hx₂ : xMap a₁ ∉ l₂.map yMap := by
      rw [List.mem_map]
      rintro ⟨a₂, -, heq⟩
      exact hxy_disj a₁ a₂ heq.symm
    have hx₁ : xMap a₁ ∈ l₁.map xMap := List.mem_map_of_mem (hl₁ a₁)
    dsimp only [i₀]
    rw [overrideModelEnv_of_notMem _ σ₂ hx₂, overrideModelEnv_of_mem _ σ₁ hx₁, hσ₁]
  have hi_yMap : ∀ a₂ : N.Child, i₀ (yMap a₂) = some (h a₂) := by
    intro a₂
    have hx₂ : yMap a₂ ∈ l₂.map yMap := List.mem_map_of_mem (hl₂ a₂)
    dsimp only [i₀]
    rw [overrideModelEnv_of_mem _ σ₂ hx₂]
  have heq := eval_expandLeft_eraseExpandedConsts M N h xMap yMap φ hφ.2 hφ.1.isEvaluable
    (emptyModelEnv (expandLeft M N h)) i₀ (emptyFormulaEnv P C) formulaEnvOK_empty
    (fun X hX ↦ by simp [hφ.1.no_freeFormulaVars] at hX)
    hfresh hi_agree hi_xMap hi_yMap
  have hj_empty : (fun X ↦ (emptyFormulaEnv P C X).map
      (Formula.mapConst (Sum.inl : C → C ⊕ M.Child ⊕ N.Child))) =
      emptyFormulaEnv P (C ⊕ M.Child ⊕ N.Child) := by
    ext X; rfl
  rw [hj_empty] at heq
  rw [← heq]
  exact hmodels h

/-- Right quantifier-elimination bridge: if
`N, t ⊨ ∃ \vec{x}. ∀ \vec{y}. eraseExpandedConsts xMap yMap φ`,
then there exists `g : M.Child → N.Child` such that `expandRight M N g, t ⊨ φ`. -/
theorem models_existsList_forallList_eraseExpandedConsts_right
    (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World)
    (xMap : M.Child → ℕ) (yMap : N.Child → ℕ)
    (hy_inj : Function.Injective yMap) (hxy_disj : ∀ a₁ a₂, xMap a₁ ≠ yMap a₂)
    (l₁ : List M.Child) (hl₁ : ∀ a₁, a₁ ∈ l₁)
    (l₂ : List N.Child) (hl₂ : ∀ a₂, a₂ ∈ l₂)
    {φ : Formula P (C ⊕ M.Child ⊕ N.Child)} (hφ : φ.IsExpandedSentence)
    (hx_fresh : ∀ a₁, φ.freshModelVarBound ≤ xMap a₁)
    (hy_fresh : ∀ a₂, φ.freshModelVarBound ≤ yMap a₂)
    (hmodels : Models N t (Formula.existsList (l₁.map xMap)
      (Formula.forallList (l₂.map yMap) (Formula.eraseExpandedConsts xMap yMap φ)))) :
    ∃ g : M.Child → N.Child, Models (expandRight M N g) t φ := by
  classical
  simp only [models_def, eval_existsList, eval_forallList, Set.mem_ofPred_eq] at hmodels
  rcases hmodels with ⟨σ₁, hσ₁⟩
  let g : M.Child → N.Child := fun a₁ ↦ σ₁ ⟨xMap a₁, List.mem_map_of_mem (hl₁ a₁)⟩
  let σ₂ : {z : ℕ // z ∈ l₂.map yMap} → N.Child :=
    fun ⟨_, hz⟩ ↦ (List.mem_map.mp hz).choose
  have hσ₂ : ∀ a₂ : N.Child,
      σ₂ ⟨yMap a₂, List.mem_map_of_mem (hl₂ a₂)⟩ = a₂ := fun a₂ ↦ by
    have hmem : yMap a₂ ∈ l₂.map yMap := List.mem_map_of_mem (hl₂ a₂)
    exact hy_inj (List.mem_map.mp hmem).choose_spec.2
  let i₀ : ModelEnv N :=
    overrideModelEnv (overrideModelEnv (emptyModelEnv N) (l₁.map xMap) σ₁) (l₂.map yMap) σ₂
  have hfresh : ∀ x ∈ φ.allModelVars, (∀ a₁, xMap a₁ ≠ x) ∧ (∀ a₂, yMap a₂ ≠ x) := by
    intro x hx
    have hlt := Formula.lt_freshModelVarBound hx
    exact ⟨fun a₁ heq ↦ by have := hx_fresh a₁; omega,
      fun a₂ heq ↦ by have := hy_fresh a₂; omega⟩
  have hi_agree : ∀ x ∈ φ.allModelVars,
      emptyModelEnv (expandRight M N g) x = i₀ x := by
    intro x hx
    have hx₁ : x ∉ l₁.map xMap := by
      rw [List.mem_map]
      rintro ⟨a₁, -, heq⟩
      exact (hfresh x hx).1 a₁ heq
    have hx₂ : x ∉ l₂.map yMap := by
      rw [List.mem_map]
      rintro ⟨a₂, -, heq⟩
      exact (hfresh x hx).2 a₂ heq
    dsimp only [i₀]
    rw [overrideModelEnv_of_notMem _ σ₂ hx₂, overrideModelEnv_of_notMem _ σ₁ hx₁]
    rfl
  have hi_xMap : ∀ a₁ : M.Child, i₀ (xMap a₁) = some (g a₁) := by
    intro a₁
    have hx₂ : xMap a₁ ∉ l₂.map yMap := by
      rw [List.mem_map]
      rintro ⟨a₂, -, heq⟩
      exact hxy_disj a₁ a₂ heq.symm
    have hx₁ : xMap a₁ ∈ l₁.map xMap := List.mem_map_of_mem (hl₁ a₁)
    dsimp only [i₀]
    rw [overrideModelEnv_of_notMem _ σ₂ hx₂, overrideModelEnv_of_mem _ σ₁ hx₁]
  have hi_yMap : ∀ a₂ : N.Child, i₀ (yMap a₂) = some a₂ := by
    intro a₂
    have hx₂ : yMap a₂ ∈ l₂.map yMap := List.mem_map_of_mem (hl₂ a₂)
    dsimp only [i₀]
    rw [overrideModelEnv_of_mem _ σ₂ hx₂, hσ₂]
  have heq := eval_expandRight_eraseExpandedConsts M N g xMap yMap φ hφ.2 hφ.1.isEvaluable
    (emptyModelEnv (expandRight M N g)) i₀ (emptyFormulaEnv P C) formulaEnvOK_empty
    (fun X hX ↦ by simp [hφ.1.no_freeFormulaVars] at hX)
    hfresh hi_agree hi_xMap hi_yMap
  have hj_empty : (fun X ↦ (emptyFormulaEnv P C X).map
      (Formula.mapConst (Sum.inl : C → C ⊕ M.Child ⊕ N.Child))) =
      emptyFormulaEnv P (C ⊕ M.Child ⊕ N.Child) := by
    ext X; rfl
  rw [hj_empty] at heq
  refine ⟨g, ?_⟩
  rw [models_def, heq]
  exact hσ₁ σ₂

end LanguageExpansion

section HennessyMilnerExpansion

variable {P : Type u} {C : Type v}

private lemma exists_fresh_const_maps
    (M : KripkeModel.{u, v, w₁} P C) (N : KripkeModel.{u, v, w₂} P C)
    (hM : IsImageFinite M.model) (hN : IsImageFinite N.model) (B : ℕ) :
    ∃ (xMap : M.Child → ℕ) (yMap : N.Child → ℕ) (l₁ : List M.Child) (l₂ : List N.Child),
      Function.Injective xMap ∧ Function.Injective yMap ∧
      (∀ a₁ a₂, xMap a₁ ≠ yMap a₂) ∧
      (∀ a₁, a₁ ∈ l₁) ∧ (∀ a₂, a₂ ∈ l₂) ∧
      (∀ a₁, B ≤ xMap a₁) ∧ (∀ a₂, B ≤ yMap a₂) := by
  classical
  have _ : Finite M.Child := hM.child_finite
  have _ : Finite N.Child := hN.child_finite
  let _ : Fintype M.Child := Fintype.ofFinite M.Child
  let _ : Fintype N.Child := Fintype.ofFinite N.Child
  let e₁ := Fintype.equivFin M.Child
  let e₂ := Fintype.equivFin N.Child
  refine ⟨fun a₁ ↦ B + (e₁ a₁).val, fun a₂ ↦ B + Fintype.card M.Child + (e₂ a₂).val,
    (Finset.univ : Finset M.Child).toList, (Finset.univ : Finset N.Child).toList,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₁' h
    dsimp only at h
    exact e₁.injective (Fin.ext (by omega))
  · intro a₂ a₂' h
    dsimp only at h
    exact e₂.injective (Fin.ext (by omega))
  · intro a₁ a₂
    dsimp only
    have hlt : (e₁ a₁).val < Fintype.card M.Child := (e₁ a₁).isLt
    omega
  · intro a₁
    exact Finset.mem_toList.mpr (Finset.mem_univ a₁)
  · intro a₂
    exact Finset.mem_toList.mpr (Finset.mem_univ a₂)
  · intro a₁
    dsimp only
    omega
  · intro a₂
    dsimp only
    omega

private lemma exists_expanded_separator
    {A : Type w'}
    {M : KripkeModel.{u, max v w', w₁} P (C ⊕ A)} {u : M.World}
    {N : KripkeModel.{u, max v w', w₂} P (C ⊕ A)} {v : N.World}
    (hne : ¬ ExpandedModalEquiv M u N v) :
    ∃ φ : Formula P (C ⊕ A), φ.IsExpandedSentence ∧ Models M u φ ∧ ¬ Models N v φ := by
  rw [expandedModalEquiv_iff] at hne
  push Not at hne
  obtain ⟨φ₀, hφ₀, hnot⟩ := hne
  rcases hnot with ⟨hMu, hNv⟩ | ⟨hMu, hNv⟩
  · exact ⟨φ₀, hφ₀, hMu, hNv⟩
  · exact ⟨φ₀.neg, hφ₀.neg, by simpa [models_def] using hMu, by simpa [models_def] using hNv⟩

/-- Hennessy–Milner expansion lemma: for any modally equivalent pointed image-finite genealogical
Kripke models $(\mathcal{M}, s)$ and $(\mathcal{N}, t)$, there exist child-matching maps
$g : N_{\mathcal{M}} \to N_{\mathcal{N}}$ and $h : N_{\mathcal{N}} \to N_{\mathcal{M}}$ such that
every $n$-step reachable world from $s$ in $\mathcal{M}$ has an $\mathrm{FOMC}'$-equivalent
$n$-step reachable counterpart from $t$ in $\mathcal{N}$, and vice versa. -/
theorem hennessyMilner_expansion
    (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World)
    (hM : IsImageFinite M.model) (hN : IsImageFinite N.model)
    (heq : ModalEquiv M s N t) :
    ∃ (g : M.Child → N.Child) (h : N.Child → M.Child),
      (∀ (n : ℕ) (u : M.World), RelIter M.rel n s u →
        ∃ v : N.World, RelIter N.rel n t v ∧
          ExpandedModalEquiv (expandLeft M N h) u (expandRight M N g) v) ∧
      (∀ (m : ℕ) (v : N.World), RelIter N.rel m t v →
        ∃ u : M.World, RelIter M.rel m s u ∧
          ExpandedModalEquiv (expandLeft M N h) u (expandRight M N g) v) := by
  classical
  by_contra hnot
  push Not at hnot
  have hpair : ∀ (g : M.Child → N.Child) (h : N.Child → M.Child),
      ∃ θ : Formula P (C ⊕ M.Child ⊕ N.Child),
        θ.IsExpandedSentence ∧
        Models (expandLeft M N h) s θ ∧
        ¬ Models (expandRight M N g) t θ := by
    intro g h
    by_cases hforth : ∀ (n : ℕ) (u : M.World), RelIter M.rel n s u →
        ∃ v : N.World, RelIter N.rel n t v ∧
          ExpandedModalEquiv (expandLeft M N h) u (expandRight M N g) v
    · obtain ⟨m, v, htv, hno⟩ := hnot g h hforth
      choose ψ hψ_exp hψ_N hψ_M using
        fun u : {u : M.World // RelIter M.rel m s u} ↦
          exists_expanded_separator
            (fun heq_uv ↦ hno u.1 u.2 heq_uv.symm)
      let uList : List M.World := (hM.relIter_finite m s).toFinset.toList
      let L : List (Formula P (C ⊕ M.Child ⊕ N.Child)) :=
        uList.attach.map fun ⟨u, hu⟩ ↦
          ψ ⟨u, (hM.relIter_finite m s).mem_toFinset.mp (Finset.mem_toList.mp hu)⟩
      refine ⟨((Formula.conjList L).diaPow m).neg, ?_, ?_, ?_⟩
      · refine Formula.IsExpandedSentence.neg (Formula.IsExpandedSentence.diaPow ?_)
        refine Formula.IsExpandedSentence.conjList fun χ hχ ↦ ?_
        rcases List.mem_map.mp hχ with ⟨⟨u, hu⟩, _, rfl⟩
        exact hψ_exp _
      · simp only [models_def, eval_neg, eval_diaPow, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_exists, not_and]
        intro u hsu hconj
        have hu_mem : u ∈ uList :=
          Finset.mem_toList.mpr ((hM.relIter_finite m s).mem_toFinset.mpr hsu)
        have hψ_mem : ψ ⟨u, hsu⟩ ∈ L :=
          List.mem_map_of_mem (List.mem_attach uList ⟨u, hu_mem⟩)
        rw [eval_conjList, Set.mem_ofPred_eq] at hconj
        exact hψ_M ⟨u, hsu⟩ (hconj _ hψ_mem)
      · simp only [models_def, eval_neg, eval_diaPow, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_not]
        refine ⟨v, htv, ?_⟩
        rw [eval_conjList, Set.mem_ofPred_eq]
        intro χ hχ
        rcases List.mem_map.mp hχ with ⟨⟨u, hu⟩, _, rfl⟩
        exact hψ_N _
    · push Not at hforth
      obtain ⟨n, u, hsu, hno⟩ := hforth
      choose φ hφ_exp hφ_M hφ_N using
        fun v : {v : N.World // RelIter N.rel n t v} ↦
          exists_expanded_separator (hno v.1 v.2)
      let vList : List N.World := (hN.relIter_finite n t).toFinset.toList
      let L : List (Formula P (C ⊕ M.Child ⊕ N.Child)) :=
        vList.attach.map fun ⟨v, hv⟩ ↦
          φ ⟨v, (hN.relIter_finite n t).mem_toFinset.mp (Finset.mem_toList.mp hv)⟩
      refine ⟨(Formula.conjList L).diaPow n, ?_, ?_, ?_⟩
      · refine Formula.IsExpandedSentence.diaPow ?_
        refine Formula.IsExpandedSentence.conjList fun χ hχ ↦ ?_
        rcases List.mem_map.mp hχ with ⟨⟨v, hv⟩, _, rfl⟩
        exact hφ_exp _
      · rw [models_def, eval_diaPow, Set.mem_ofPred_eq]
        refine ⟨u, hsu, ?_⟩
        rw [eval_conjList, Set.mem_ofPred_eq]
        intro χ hχ
        rcases List.mem_map.mp hχ with ⟨⟨v, hv⟩, _, rfl⟩
        exact hφ_M _
      · rw [models_def, eval_diaPow, Set.mem_ofPred_eq]
        rintro ⟨v, htv, hconj⟩
        have hv_mem : v ∈ vList :=
          Finset.mem_toList.mpr ((hN.relIter_finite n t).mem_toFinset.mpr htv)
        have hφ_mem : φ ⟨v, htv⟩ ∈ L :=
          List.mem_map_of_mem (List.mem_attach vList ⟨v, hv_mem⟩)
        rw [eval_conjList, Set.mem_ofPred_eq] at hconj
        exact hφ_N ⟨v, htv⟩ (hconj _ hφ_mem)
  choose θ hθ_exp hθ_M hθ_N using hpair
  let _ : Finite M.Child := hM.child_finite
  let _ : Finite N.Child := hN.child_finite
  let _ : Fintype (M.Child → N.Child) := Fintype.ofFinite _
  let _ : Fintype (N.Child → M.Child) := Fintype.ofFinite _
  let gList : List (M.Child → N.Child) := (Finset.univ : Finset (M.Child → N.Child)).toList
  let hList : List (N.Child → M.Child) := (Finset.univ : Finset (N.Child → M.Child)).toList
  let Φ : Formula P (C ⊕ M.Child ⊕ N.Child) :=
    Formula.disjList (hList.map fun h ↦ Formula.conjList (gList.map fun g ↦ θ g h))
  have hΦ_exp : Φ.IsExpandedSentence := by
    refine Formula.IsExpandedSentence.disjList fun χ hχ ↦ ?_
    rcases List.mem_map.mp hχ with ⟨h, _, rfl⟩
    refine Formula.IsExpandedSentence.conjList fun χ' hχ' ↦ ?_
    rcases List.mem_map.mp hχ' with ⟨g, _, rfl⟩
    exact hθ_exp g h
  have hΦ_M : ∀ h : N.Child → M.Child, Models (expandLeft M N h) s Φ := by
    intro h
    rw [models_def, eval_disjList, Set.mem_ofPred_eq]
    refine ⟨Formula.conjList (gList.map fun g ↦ θ g h),
      List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ h)), ?_⟩
    rw [eval_conjList, Set.mem_ofPred_eq]
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨g, _, rfl⟩
    exact hθ_M g h
  have hΦ_N : ∀ g : M.Child → N.Child, ¬ Models (expandRight M N g) t Φ := by
    intro g hg
    rw [models_def, eval_disjList, Set.mem_ofPred_eq] at hg
    rcases hg with ⟨χ, hχ, hconj⟩
    rcases List.mem_map.mp hχ with ⟨h, _, rfl⟩
    rw [eval_conjList, Set.mem_ofPred_eq] at hconj
    exact hθ_N g h (hconj (θ g h)
      (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ g))))
  obtain ⟨xMap, yMap, l₁, l₂, hx_inj, hy_inj, hxy_disj, hl₁, hl₂, hx_fresh, hy_fresh⟩ :=
    exists_fresh_const_maps M N hM hN Φ.freshModelVarBound
  let Ψ : Formula P C :=
    Formula.existsList (l₁.map xMap)
      (Formula.forallList (l₂.map yMap) (Formula.eraseExpandedConsts xMap yMap Φ))
  have hΨ_sen : Ψ.IsSentence :=
    Formula.isSentence_existsList_forallList_eraseExpandedConsts
      xMap yMap l₁ l₂ hl₁ hl₂ hΦ_exp
  have hΨ_M : Models M s Ψ :=
    models_existsList_forallList_eraseExpandedConsts_left
      M s N xMap yMap hx_inj hxy_disj l₁ hl₁ l₂ hl₂ hΦ_exp hx_fresh hy_fresh hΦ_M
  have hΨ_N : Models N t Ψ := (heq Ψ hΨ_sen).mp hΨ_M
  obtain ⟨g, hg⟩ := models_existsList_forallList_eraseExpandedConsts_right
    M N t xMap yMap hy_inj hxy_disj l₁ hl₁ l₂ hl₂ hΦ_exp hx_fresh hy_fresh hΨ_N
  exact hΦ_N g hg

end HennessyMilnerExpansion

section HennessyMilnerTheorem

variable {P : Type u} {C : Type v}

private lemma exists_succ_expandedModalEquiv
    {A : Type w'}
    {M : KripkeModel.{u, max v w', w₁} P (C ⊕ A)}
    {N : KripkeModel.{u, max v w', w₂} P (C ⊕ A)}
    (hN : ∀ v : N.World, Set.Finite {v' : N.World | N.rel v v'})
    {u u' : M.World} {v : N.World}
    (huv : ExpandedModalEquiv M u N v) (huu' : M.rel u u') :
    ∃ v' : N.World, N.rel v v' ∧ ExpandedModalEquiv M u' N v' := by
  classical
  by_contra hno
  push Not at hno
  choose φ hφ_exp hφ_M hφ_N using
    fun v' : {v' : N.World // N.rel v v'} ↦ exists_expanded_separator (hno v'.1 v'.2)
  let vList : List N.World := (hN v).toFinset.toList
  let L : List (Formula P (C ⊕ A)) :=
    vList.attach.map fun ⟨v', hv'⟩ ↦
      φ ⟨v', (hN v).mem_toFinset.mp (Finset.mem_toList.mp hv')⟩
  have hdia_exp : (Formula.conjList L).dia.IsExpandedSentence := by
    refine Formula.IsExpandedSentence.dia (Formula.IsExpandedSentence.conjList fun χ hχ ↦ ?_)
    rcases List.mem_map.mp hχ with ⟨⟨v', hv'⟩, _, rfl⟩
    exact hφ_exp _
  have hdia_M : Models M u (Formula.conjList L).dia := by
    simp only [models_def, eval_dia, eval_conjList, Set.mem_ofPred_eq]
    refine ⟨u', huu', fun χ hχ ↦ ?_⟩
    rcases List.mem_map.mp hχ with ⟨⟨v', hv'⟩, _, rfl⟩
    exact hφ_M _
  have hdia_N : Models N v (Formula.conjList L).dia := (huv _ hdia_exp).mp hdia_M
  simp only [models_def, eval_dia, eval_conjList, Set.mem_ofPred_eq] at hdia_N
  rcases hdia_N with ⟨v', hvv', hconj⟩
  have hv'_mem : v' ∈ vList := Finset.mem_toList.mpr ((hN v).mem_toFinset.mpr hvv')
  have hφ_mem : φ ⟨v', hvv'⟩ ∈ L :=
    List.mem_map_of_mem (List.mem_attach vList ⟨v', hv'_mem⟩)
  exact hφ_N ⟨v', hvv'⟩ (hconj _ hφ_mem)

private lemma models_expandLeft_prop (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (h : N.Child → M.Child) (u : M.World) (p : P) :
    Models (expandLeft M N h) u (.prop p) ↔ M.val p u := by
  rw [models_def, eval_prop]
  rfl

private lemma models_expandRight_prop (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (g : M.Child → N.Child) (v : N.World) (p : P) :
    Models (expandRight M N g) v (.prop p) ↔ N.val p v := by
  rw [models_def, eval_prop]
  rfl

private lemma models_expandLeft_queryConst_inr_inl (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (h : N.Child → M.Child)
    (u : M.World) (idx : M.Child) (φ : Formula P C) :
    Models (expandLeft M N h) u ((φ.mapConst Sum.inl).queryConst (.inr (.inl idx))) ↔
      Models (M.childModel idx) (M.trans u idx) φ := by
  rw [models_def, eval_queryConst]
  change (∃ idx₀, some idx = some idx₀ ∧
    M.trans u idx₀ ∈ eval ((M.childModel idx₀).liftConst (M.Child ⊕ N.Child))
      (emptyModelEnv _) (emptyFormulaEnv _ _) (φ.mapConst Sum.inl)) ↔ _
  simp only [Option.some.injEq, exists_eq_left']
  rw [eval_liftConst_empty_all (M.childModel idx), models_def]

private lemma models_expandLeft_queryConst_inr_inr (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (h : N.Child → M.Child)
    (u : M.World) (idx' : N.Child) (φ : Formula P C) :
    Models (expandLeft M N h) u ((φ.mapConst Sum.inl).queryConst (.inr (.inr idx'))) ↔
      Models (M.childModel (h idx')) (M.trans u (h idx')) φ := by
  rw [models_def, eval_queryConst]
  change (∃ idx₀, some (h idx') = some idx₀ ∧
    M.trans u idx₀ ∈ eval ((M.childModel idx₀).liftConst (M.Child ⊕ N.Child))
      (emptyModelEnv _) (emptyFormulaEnv _ _) (φ.mapConst Sum.inl)) ↔ _
  simp only [Option.some.injEq, exists_eq_left']
  rw [eval_liftConst_empty_all (M.childModel (h idx')), models_def]

private lemma models_expandLeft_queryConst_inl (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (h : N.Child → M.Child)
    (u : M.World) (c : C) (φ : Formula P C) :
    Models (expandLeft M N h) u ((φ.mapConst Sum.inl).queryConst (.inl c)) ↔
      ∃ idx, M.assign u c = some idx ∧ Models (M.childModel idx) (M.trans u idx) φ := by
  rw [models_def, eval_queryConst]
  change (∃ idx, M.assign u c = some idx ∧
    M.trans u idx ∈ eval ((M.childModel idx).liftConst (M.Child ⊕ N.Child))
      (emptyModelEnv _) (emptyFormulaEnv _ _) (φ.mapConst Sum.inl)) ↔ _
  refine exists_congr fun idx ↦ and_congr_right fun _ ↦ ?_
  rw [eval_liftConst_empty_all (M.childModel idx), models_def]

private lemma models_expandRight_queryConst_inr_inl (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (g : M.Child → N.Child)
    (v : N.World) (idx : M.Child) (φ : Formula P C) :
    Models (expandRight M N g) v ((φ.mapConst Sum.inl).queryConst (.inr (.inl idx))) ↔
      Models (N.childModel (g idx)) (N.trans v (g idx)) φ := by
  rw [models_def, eval_queryConst]
  change (∃ idx₀, some (g idx) = some idx₀ ∧
    N.trans v idx₀ ∈ eval ((N.childModel idx₀).liftConst (M.Child ⊕ N.Child))
      (emptyModelEnv _) (emptyFormulaEnv _ _) (φ.mapConst Sum.inl)) ↔ _
  simp only [Option.some.injEq, exists_eq_left']
  rw [eval_liftConst_empty_all (N.childModel (g idx)), models_def]

private lemma models_expandRight_queryConst_inr_inr (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (g : M.Child → N.Child)
    (v : N.World) (idx' : N.Child) (φ : Formula P C) :
    Models (expandRight M N g) v ((φ.mapConst Sum.inl).queryConst (.inr (.inr idx'))) ↔
      Models (N.childModel idx') (N.trans v idx') φ := by
  rw [models_def, eval_queryConst]
  change (∃ idx₀, some idx' = some idx₀ ∧
    N.trans v idx₀ ∈ eval ((N.childModel idx₀).liftConst (M.Child ⊕ N.Child))
      (emptyModelEnv _) (emptyFormulaEnv _ _) (φ.mapConst Sum.inl)) ↔ _
  simp only [Option.some.injEq, exists_eq_left']
  rw [eval_liftConst_empty_all (N.childModel idx'), models_def]

private lemma models_expandRight_queryConst_inl (M : KripkeModel.{u, v, w₁} P C)
    (N : KripkeModel.{u, v, w₂} P C) (g : M.Child → N.Child)
    (v : N.World) (c : C) (φ : Formula P C) :
    Models (expandRight M N g) v ((φ.mapConst Sum.inl).queryConst (.inl c)) ↔
      ∃ idx', N.assign v c = some idx' ∧ Models (N.childModel idx') (N.trans v idx') φ := by
  rw [models_def, eval_queryConst]
  change (∃ idx', N.assign v c = some idx' ∧
    N.trans v idx' ∈ eval ((N.childModel idx').liftConst (M.Child ⊕ N.Child))
      (emptyModelEnv _) (emptyFormulaEnv _ _) (φ.mapConst Sum.inl)) ↔ _
  refine exists_congr fun idx' ↦ and_congr_right fun _ ↦ ?_
  rw [eval_liftConst_empty_all (N.childModel idx'), models_def]

/-- Hennessy–Milner theorem: if $(\mathcal{M}, s)$ and $(\mathcal{N}, t)$ are
image-finite genealogical Kripke models satisfying the exact same $\mathrm{FOMC}$-sentences, then
$(\mathcal{M}, s)$ and $(\mathcal{N}, t)$ are bisimilar. -/
theorem hennessyMilner
    {M : KripkeModel.{u, v, w₁} P C} {s : M.World}
    {N : KripkeModel.{u, v, w₂} P C} {t : N.World}
    (hM : IsImageFinite M.model) (hN : IsImageFinite N.model)
    (heq : ModalEquiv M s N t) :
    Bisimilar M s N t := by
  induction M using wellFounded_childRel.induction generalizing N t with
  | h M ih =>
    obtain ⟨g, h, hforth, hback⟩ := hennessyMilner_expansion M s N t hM hN heq
    let Z : M.World → N.World → Prop :=
      fun u v ↦ ExpandedModalEquiv (expandLeft M N h) u (expandRight M N g) v
    let f : M.World → N.World → M.Child → N.Child → Prop :=
      fun _ _ idx₁ idx₂ ↦ g idx₁ = idx₂ ∨ h idx₂ = idx₁
    have hroot : Z s t := by
      obtain ⟨v, htv, huv⟩ := hforth 0 s (relIter_zero M.rel s s |>.mpr rfl)
      rw [relIter_zero] at htv
      subst htv
      exact huv
    have hval : ∀ u v, Z u v → ∀ p : P, M.val p u ↔ N.val p v := by
      intro u v huv p
      have hexp : (Formula.prop p : Formula P (C ⊕ M.Child ⊕ N.Child)).IsExpandedSentence :=
        ⟨Formula.isSentence_prop p, trivial⟩
      rw [← models_expandLeft_prop M N h u p, ← models_expandRight_prop M N g v p]
      exact huv (.prop p) hexp
    have hcf : ∀ u v, Z u v → ∀ idx₁ : M.Child, ∃ idx₂ : N.Child, f u v idx₁ idx₂ :=
      fun _ _ _ idx₁ ↦ ⟨g idx₁, Or.inl rfl⟩
    have hcb : ∀ u v, Z u v → ∀ idx₂ : N.Child, ∃ idx₁ : M.Child, f u v idx₁ idx₂ :=
      fun _ _ _ idx₂ ↦ ⟨h idx₂, Or.inr rfl⟩
    have hcbisim : ∀ u v, Z u v → ∀ idx₁ idx₂, f u v idx₁ idx₂ →
        Bisimilar (M.childModel idx₁) (M.trans u idx₁)
          (N.childModel idx₂) (N.trans v idx₂) := by
      intro u v huv idx₁ idx₂ hf
      refine ih (M.childModel idx₁) (childRel_childModel M idx₁)
        (hM.child_model idx₁) (hN.child_model idx₂) (modalEquiv_iff.mpr fun φ hφ ↦ ?_)
      rcases hf with rfl | rfl
      · let ψ : Formula P (C ⊕ M.Child ⊕ N.Child) :=
          (φ.mapConst Sum.inl).queryConst (.inr (.inl idx₁))
        have hψ : ψ.IsExpandedSentence :=
          Formula.IsSentence.queryFreshConst hφ (.inl idx₁ : M.Child ⊕ N.Child)
        have hψ_eq := huv ψ hψ
        rwa [models_expandLeft_queryConst_inr_inl, models_expandRight_queryConst_inr_inl] at hψ_eq
      · let ψ : Formula P (C ⊕ M.Child ⊕ N.Child) :=
          (φ.mapConst Sum.inl).queryConst (.inr (.inr idx₂))
        have hψ : ψ.IsExpandedSentence :=
          Formula.IsSentence.queryFreshConst hφ (.inr idx₂ : M.Child ⊕ N.Child)
        have hψ_eq := huv ψ hψ
        rwa [models_expandLeft_queryConst_inr_inr, models_expandRight_queryConst_inr_inr] at hψ_eq
    have hass : ∀ u v, Z u v → ∀ c : C,
        (M.assign u c = none ∧ N.assign v c = none) ∨
        (∃ idx₁ idx₂, M.assign u c = some idx₁ ∧ N.assign v c = some idx₂ ∧
          Bisimilar (M.childModel idx₁) (M.trans u idx₁)
            (N.childModel idx₂) (N.trans v idx₂)) := by
      intro u v huv c
      have htop_sen : (Formula.top : Formula P C).IsSentence := Formula.isSentence_top
      let ψ_top : Formula P (C ⊕ M.Child ⊕ N.Child) :=
        ((Formula.top : Formula P C).mapConst
          (Sum.inl : C → C ⊕ M.Child ⊕ N.Child)).queryConst (.inl c)
      have hψ_top : ψ_top.IsExpandedSentence :=
        ⟨htop_sen.mapConst.queryConst (.inl c : C ⊕ M.Child ⊕ N.Child), by simp [ψ_top]⟩
      have hsome_iff : (M.assign u c).isSome ↔ (N.assign v c).isSome := by
        have h_eq := huv ψ_top hψ_top
        rw [models_expandLeft_queryConst_inl, models_expandRight_queryConst_inl] at h_eq
        simpa [models_def, Option.isSome_iff_exists] using h_eq
      cases hMu : M.assign u c with
      | none =>
        cases hNv : N.assign v c with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some idx₂ =>
          exfalso
          simp [hMu, hNv] at hsome_iff
      | some idx₁ =>
        cases hNv : N.assign v c with
        | none =>
          exfalso
          simp [hMu, hNv] at hsome_iff
        | some idx₂ =>
          refine Or.inr ⟨idx₁, idx₂, rfl, rfl,
            ih (M.childModel idx₁) (childRel_childModel M idx₁)
              (hM.child_model idx₁) (hN.child_model idx₂) (modalEquiv_iff.mpr fun φ hφ ↦ ?_)⟩
          let ψ : Formula P (C ⊕ M.Child ⊕ N.Child) :=
            (φ.mapConst Sum.inl).queryConst (.inl c)
          have hψ : ψ.IsExpandedSentence :=
            ⟨hφ.mapConst.queryConst (.inl c : C ⊕ M.Child ⊕ N.Child), by simp [ψ]⟩
          have hψ_eq := huv ψ hψ
          rw [models_expandLeft_queryConst_inl, models_expandRight_queryConst_inl] at hψ_eq
          simpa [hMu, hNv] using hψ_eq
    have hrf : ∀ u v, Z u v → ∀ u', M.rel u u' →
        ∃ v', N.rel v v' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂ := by
      intro u v huv u' huu'
      obtain ⟨v', hvv', hu'v'⟩ :=
        exists_succ_expandedModalEquiv (fun w ↦ hN.rel_finite w) huv huu'
      exact ⟨v', hvv', hu'v', fun _ _ hf ↦ hf⟩
    have hrb : ∀ u v, Z u v → ∀ v', N.rel v v' →
        ∃ u', M.rel u u' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂ := by
      intro u v huv v' hvv'
      obtain ⟨u', huu', hu'v'⟩ :=
        exists_succ_expandedModalEquiv (fun w ↦ hM.rel_finite w) huv.symm hvv'
      exact ⟨u', huu', hu'v'.symm, fun _ _ hf ↦ hf⟩
    exact (bisimilar_iff M s N t).mpr ⟨⟨Z, f, hroot, hval, hcf, hcb, hcbisim, hass, hrf, hrb⟩⟩

/-- On image-finite genealogical Kripke models, bisimilarity coincides with modal equivalence. -/
theorem bisimilar_iff_modalEquiv_of_isImageFinite
    {M : KripkeModel.{u, v, w₁} P C} {s : M.World}
    {N : KripkeModel.{u, v, w₂} P C} {t : N.World}
    (hM : IsImageFinite M.model) (hN : IsImageFinite N.model) :
    Bisimilar M s N t ↔ ModalEquiv M s N t :=
  ⟨fun hbis _ hφ ↦ bisimulation_invariance hbis hφ, hennessyMilner hM hN⟩

/-- Pointed-model form of the Hennessy–Milner theorem: on image-finite pointed genealogical
Kripke models, bisimilarity coincides with modal equivalence. -/
theorem PointedKripkeModel.bisimilar_iff_modalEquiv_of_isImageFinite
    {M₁ : PointedKripkeModel.{u, v, w₁} P C}
    {M₂ : PointedKripkeModel.{u, v, w₂} P C}
    (hM₁ : IsImageFinite M₁.model.model) (hM₂ : IsImageFinite M₂.model.model) :
    Bisimilar M₁.model M₁.world M₂.model M₂.world ↔
      ModalEquiv M₁.model M₁.world M₂.model M₂.world :=
  Papers.arxiv_2110_07689.bisimilar_iff_modalEquiv_of_isImageFinite hM₁ hM₂

/-- The two-level `exampleOneWorldModel` with one child and local constant assignment is
image-finite. -/
theorem isImageFinite_exampleOneWorldModel : IsImageFinite exampleOneWorldModel.model :=
  .mk (fun _ ↦ Set.toFinite _) inferInstance fun _ ↦
    .mk (fun _ ↦ Set.toFinite _) inferInstance fun i ↦ PEmpty.elim i

/-- The two-level `exampleTwoWorldCycleModel` with two children and world-dependent local
constant assignment is image-finite. -/
theorem isImageFinite_exampleTwoWorldCycleModel : IsImageFinite exampleTwoWorldCycleModel.model :=
  .mk (fun _ ↦ Set.toFinite _) inferInstance fun _ ↦
    .mk (fun _ ↦ Set.toFinite _) inferInstance fun i ↦ PEmpty.elim i

/-- Concrete intended-domain specialization of `hennessyMilner`: recovering bisimilarity between
`exampleOneWorldModel` and `exampleTwoWorldCycleModel` from their modal equivalence. -/
theorem hennessyMilner_exampleOneWorld_twoWorldCycle :
    Bisimilar exampleOneWorldModel () exampleTwoWorldCycleModel false :=
  hennessyMilner isImageFinite_exampleOneWorldModel isImageFinite_exampleTwoWorldCycleModel
    (fun _ hφ ↦ example_oneWorld_models_iff_twoWorldCycle hφ)

end HennessyMilnerTheorem

section InfiniteBranchingCounterexample

/-- Childless genealogical Kripke model over `InfBranchWorld` with designated nonemptiness witness
`InfBranchWorld.leftRoot`, accessibility `InfBranchWorld.rel`, and empty propositional valuation. -/
def infBranchLeftModel {P : Type u} {C : Type v} : KripkeModel.{u, v, 0} P C :=
  KripkeModel.mk' ⟨.leftRoot⟩ (fun w v ↦ (w, v) ∈ InfBranchWorld.rel) (fun _ _ ↦ False)
    PEmpty.{1} PEmpty.elim (fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i)

/-- Childless genealogical Kripke model over `InfBranchWorld` with designated nonemptiness
witness `InfBranchWorld.rightRoot`, accessibility `InfBranchWorld.rel`, and empty valuation. -/
def infBranchRightModel {P : Type u} {C : Type v} : KripkeModel.{u, v, 0} P C :=
  KripkeModel.mk' ⟨.rightRoot⟩ (fun w v ↦ (w, v) ∈ InfBranchWorld.rel) (fun _ _ ↦ False)
    PEmpty.{1} PEmpty.elim (fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i)

private def toModalFormula {P : Type u} {C : Type v}
    (j : FormulaEnv P C) (φ : Formula P C) : ModalFormula P :=
  match φ with
  | .fvar X =>
    match j X with
    | none => .bot
    | some ψ =>
      if ψ.unguardedFVarCount < 1 then
        toModalFormula j ψ
      else .bot
  | .top => .top
  | .prop p => .var p
  | .queryVar _ _ => .bot
  | .queryConst _ _ => .bot
  | .neg ψ => .neg (toModalFormula j ψ)
  | .and ψ χ => .and (toModalFormula j ψ) (toModalFormula j χ)
  | .box ψ => .box (toModalFormula j ψ)
  | .all _ _ => .top
  | .xi X ψ => toModalFormula (updateFormulaEnv j X ψ) ψ
termination_by (φ.unguardedFVarCount, φ.size)
decreasing_by
  · exact Prod.Lex.left _ _ ‹_›
  · exact prodLex_of_le_of_lt le_rfl (by simp)
  · exact prodLex_of_le_of_lt (by simp) (by simp)
  · exact prodLex_of_le_of_lt (by simp) (by simp)
  · exact prodLex_of_le_of_lt le_rfl (by simp)
  · exact prodLex_of_le_of_lt le_rfl (by simp)

private lemma eval_childless_iff_satisfies {P : Type u} {C : Type v}
    (M : KripkeModel.{u, v, 0} P C)
    (hW : M.World = InfBranchWorld)
    (hrel : ∀ u v : M.World, M.rel u v ↔ (cast hW u, cast hW v) ∈ InfBranchWorld.rel)
    (hval : ∀ p : P, ∀ u : M.World, ¬ M.val p u)
    (hChild : IsEmpty M.Child)
    (i : ModelEnv M) (j : FormulaEnv P C) (φ : Formula P C)
    (hok : EvalOK M i j φ) (w : M.World) :
    w ∈ eval M i j φ ↔
      (toModalFormula j φ).Satisfies InfBranchWorld.rel (fun _ : P ↦ ∅) (cast hW w) := by
  have hkey : ∀ (k : ℕ × ℕ) (φ : Formula P C),
      k = (φ.unguardedFVarCount, φ.size) →
      ∀ (i : ModelEnv M) (j : FormulaEnv P C),
        EvalOK M i j φ → ∀ w : M.World,
          w ∈ eval M i j φ ↔
            (toModalFormula j φ).Satisfies InfBranchWorld.rel (fun _ : P ↦ ∅) (cast hW w) := by
    intro k
    induction k using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
    | h k ih =>
      rintro φ rfl i j hok w
      cases φ with
      | fvar X =>
        obtain ⟨ψ, hj, h0, hokψ⟩ := hok.fvar
        have hlt : ψ.unguardedFVarCount < 1 := by omega
        rw [eval_fvar_of_lt M i j hj hlt, toModalFormula]
        simp only [hj, hlt, ↓reduceIte]
        exact ih (ψ.unguardedFVarCount, ψ.size) (Prod.Lex.left _ _ hlt) ψ rfl i j hokψ w
      | top =>
        rw [toModalFormula]
        simp
      | prop p =>
        rw [toModalFormula]
        simp [hval p w]
      | queryVar ψ x =>
        rw [toModalFormula]
        cases hx : i x with
        | none =>
          rw [eval_queryVar_of_none M i j ψ hx]
          simp
        | some idx =>
          exact hChild.elim idx
      | queryConst ψ c =>
        rw [eval_queryConst, toModalFormula]
        simp only [Set.mem_ofPred_eq, ModalFormula.satisfies_bot, iff_false, not_exists, not_and]
        intro idx
        exact hChild.elim idx
      | neg ψ =>
        rw [eval_neg, toModalFormula, Set.mem_compl_iff, ModalFormula.satisfies_neg]
        exact not_congr (ih (ψ.unguardedFVarCount, ψ.size)
          (prodLex_of_le_of_lt le_rfl (by simp)) ψ rfl i j hok.neg w)
      | and ψ χ =>
        rw [eval_and, toModalFormula, Set.mem_inter_iff, ModalFormula.satisfies_and]
        exact and_congr
          (ih (ψ.unguardedFVarCount, ψ.size)
            (prodLex_of_le_of_lt (by simp) (by simp)) ψ rfl i j hok.and_left w)
          (ih (χ.unguardedFVarCount, χ.size)
            (prodLex_of_le_of_lt (by simp) (by simp)) χ rfl i j hok.and_right w)
      | box ψ =>
        rw [eval_box, toModalFormula, Set.mem_ofPred_eq, ModalFormula.satisfies_box]
        constructor
        · intro hw v' hv'
          let v : M.World := cast hW.symm v'
          have hvw : cast hW v = v' := cast_cast hW.symm hW v'
          have hwv : M.rel w v := (hrel w v).mpr (hvw ▸ hv')
          have hmem := (ih (ψ.unguardedFVarCount, ψ.size)
            (prodLex_of_le_of_lt le_rfl (by simp)) ψ rfl i j hok.box v).mp (hw v hwv)
          rwa [hvw] at hmem
        · intro hw v hwv
          exact (ih (ψ.unguardedFVarCount, ψ.size)
            (prodLex_of_le_of_lt le_rfl (by simp)) ψ rfl i j hok.box v).mpr
            (hw (cast hW v) ((hrel w v).mp hwv))
      | all x ψ =>
        rw [toModalFormula]
        simp only [eval_all, Set.mem_ofPred_eq, ModalFormula.satisfies_top, iff_true]
        intro idx
        exact hChild.elim idx
      | xi X ψ =>
        rw [eval_xi, toModalFormula]
        exact ih (ψ.unguardedFVarCount, ψ.size)
          (prodLex_of_le_of_lt le_rfl (by simp)) ψ rfl i (updateFormulaEnv j X ψ) hok.xi w
  exact hkey (φ.unguardedFVarCount, φ.size) φ rfl i j hok w

/-- `infBranchLeftModel` at `leftRoot` and `infBranchRightModel` at `rightRoot` satisfy the exact
same $\mathrm{FOMC}$-sentences. -/
theorem modalEquiv_infBranchLeftModel_infBranchRightModel {P : Type u} {C : Type v} :
    ModalEquiv (infBranchLeftModel (P := P) (C := C)) .leftRoot
      (infBranchRightModel (P := P) (C := C)) .rightRoot := by
  intro φ hφ
  have hL : Models (infBranchLeftModel (P := P) (C := C)) .leftRoot φ ↔
      (toModalFormula (emptyFormulaEnv P C) φ).Satisfies
        InfBranchWorld.rel (fun _ : P ↦ ∅) .leftRoot :=
    eval_childless_iff_satisfies (infBranchLeftModel (P := P) (C := C)) rfl
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) ⟨PEmpty.elim⟩
      (emptyModelEnv _) (emptyFormulaEnv P C) φ hφ.evalOK .leftRoot
  have hR : Models (infBranchRightModel (P := P) (C := C)) .rightRoot φ ↔
      (toModalFormula (emptyFormulaEnv P C) φ).Satisfies
        InfBranchWorld.rel (fun _ : P ↦ ∅) .rightRoot :=
    eval_childless_iff_satisfies (infBranchRightModel (P := P) (C := C)) rfl
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) ⟨PEmpty.elim⟩
      (emptyModelEnv _) (emptyFormulaEnv P C) φ hφ.evalOK .rightRoot
  rw [hL, hR]
  exact InfBranchWorld.modalEquiv_leftRoot_rightRoot P (toModalFormula (emptyFormulaEnv P C) φ)

/-- `infBranchLeftModel` at `leftRoot` and `infBranchRightModel` at `rightRoot` are not
bisimilar, because `infBranchRightModel` has an infinite path from `rightRoot` that cannot be
matched from `leftRoot`. -/
theorem not_bisimilar_infBranchLeftModel_infBranchRightModel {P : Type u} {C : Type v} :
    ¬ Bisimilar (infBranchLeftModel (P := P) (C := C)) .leftRoot
      (infBranchRightModel (P := P) (C := C)) .rightRoot := by
  intro hbis
  obtain ⟨w⟩ := (bisimilar_iff _ _ _ _).mp hbis
  let B : SetRel InfBranchWorld InfBranchWorld := {p | w.Z p.1 p.2}
  have hB : InfBranchWorld.rel.IsBisimulation (fun _ : P ↦ ∅) B := by
    rw [SetRel.isBisimulation_iff]
    intro u v huv
    refine ⟨fun _ ↦ Iff.rfl, fun u' huu' ↦ ?_, fun v' hvv' ↦ ?_⟩
    · obtain ⟨v', hvv', hu'v', _⟩ := w.rel_forth u v huv u' huu'
      exact ⟨v', hvv', hu'v'⟩
    · obtain ⟨u', huu', hu'v', _⟩ := w.rel_back u v huv v' hvv'
      exact ⟨u', huu', hu'v'⟩
  exact InfBranchWorld.not_bisimilar_leftRoot_rightRoot P
    (SetRel.bisimilar_iff.mpr ⟨B, hB, w.root⟩)

/-- Converse bisimulation invariance fails without image-finiteness: for any propositional
alphabet `P` and constant alphabet `C`, there exist two pointed genealogical Kripke models that
are modally equivalent yet not bisimilar. -/
theorem exists_modalEquiv_not_bisimilar (P : Type u) (C : Type v) :
    ∃ (M N : KripkeModel.{u, v, 0} P C) (s : M.World) (t : N.World),
      ModalEquiv M s N t ∧ ¬ Bisimilar M s N t :=
  ⟨infBranchLeftModel, infBranchRightModel, .leftRoot, .rightRoot,
    modalEquiv_infBranchLeftModel_infBranchRightModel,
    not_bisimilar_infBranchLeftModel_infBranchRightModel⟩

end InfiniteBranchingCounterexample

end Papers.arxiv_2110_07689
