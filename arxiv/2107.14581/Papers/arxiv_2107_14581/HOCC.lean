module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt Wilson and Giulio Chiribella, "Causality in Higher Order Process Theories",
arXiv:2107.14581 (v2), https://arxiv.org/abs/2107.14581 (DOI: 10.4204/EPTCS.343.12; EPTCS 343,
2021, pp. 265-300). Original paper copyright (c) 2021 Matt Wilson and Giulio Chiribella,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Papers.arxiv_2107_14581.Causality
public import Papers.arxiv_2107_14581.HOPT
public import Papers.arxiv_2107_14581.Toolbox

/-!
# Higher-Order Causal Categories Have No Correlations with Single-State Objects

Lean 4 formalization (under standard Lean axioms) of Section 4.2 Theorem 3 and Appendix F of Matt
Wilson and Giulio Chiribella, *Causality in Higher Order Process Theories* (`arXiv:2107.14581v2`),
over Kissinger and Uijlen's `Caus` construction built on a precausal category.

## Main declarations & source correspondence
- `dualEffects`, `biDualStates`, `biDualStates_map`: normalising dual effects `S*` and bidual
  state closures `S**` (Appendix F).
- `PrecausalCategory`, `IsFirstOrderCausal`, `IsFlatStateSet`: ambient `k`-linear `*`-autonomous
  precausal categories and flat state sets (Appendix F).
- `Caus`, `causHOPT`, `Caus.firstOrder`: higher-order causal category `Caus k C` equipped with
  symmetric monoidal closed and `HigherOrderProcessTheory` structures (Section 4.2).
- `caus_isDeterministic`, `caus_isStarAutonomous`, `caus_preservesDoubleDualEquiv_tensor`,
  `Caus.singleState_eq_smul_coDiscard` (`figs/tdof0.tikz`),
  `caus_causal_process_mem_dualEffects_prodRaw` (`figs/tdof1.tikz`–`figs/tdof3.tikz`),
  `causal_dual_factor`, `caus_hasNoCorrelationsWithSingleState` (`figs/tdof4.tikz`, Section 4.2
  Theorem 3 & Appendix F).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2107_14581

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory SymmetricCategory

universe w v u

section BidualClosure
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Dual effect set `S*` of effects `π : A ⟶ 𝟙_ C` normalising every state in `S`. -/
def dualEffects {A : C} (S : Set (𝟙_ C ⟶ A)) : Set (A ⟶ 𝟙_ C) := { π | ∀ ρ ∈ S, ρ ≫ π = 𝟙 (𝟙_ C) }
theorem dualEffects_def {A : C} (S : Set (𝟙_ C ⟶ A)) :
    dualEffects S = { π | ∀ ρ ∈ S, ρ ≫ π = 𝟙 (𝟙_ C) } := by rfl
@[simp] theorem mem_dualEffects_iff {A : C} {S : Set (𝟙_ C ⟶ A)} {π : A ⟶ 𝟙_ C} :
    π ∈ dualEffects S ↔ ∀ ρ ∈ S, ρ ≫ π = 𝟙 (𝟙_ C) := Iff.rfl

/-- Bidual state closure `S**` of states `ρ : 𝟙_ C ⟶ A` normalised by all `π ∈ dualEffects S`. -/
def biDualStates {A : C} (S : Set (𝟙_ C ⟶ A)) : Set (𝟙_ C ⟶ A) :=
  { ρ | ∀ π ∈ dualEffects S, ρ ≫ π = 𝟙 (𝟙_ C) }
theorem biDualStates_def {A : C} (S : Set (𝟙_ C ⟶ A)) :
    biDualStates S = { ρ | ∀ π ∈ dualEffects S, ρ ≫ π = 𝟙 (𝟙_ C) } := by rfl
@[simp] theorem mem_biDualStates_iff {A : C} {S : Set (𝟙_ C ⟶ A)} {ρ : 𝟙_ C ⟶ A} :
    ρ ∈ biDualStates S ↔ ∀ π ∈ dualEffects S, ρ ≫ π = 𝟙 (𝟙_ C) := Iff.rfl
theorem subset_biDualStates {A : C} (S : Set (𝟙_ C ⟶ A)) : S ⊆ biDualStates S :=
  fun _ hρ _ hπ ↦ hπ _ hρ
theorem dualEffects_anti {A : C} {S T : Set (𝟙_ C ⟶ A)} (hST : S ⊆ T) :
    dualEffects T ⊆ dualEffects S := fun _ hπ _ hρ ↦ hπ _ (hST hρ)
theorem biDualStates_mono {A : C} {S T : Set (𝟙_ C ⟶ A)} (hST : S ⊆ T) :
    biDualStates S ⊆ biDualStates T := fun _ hρ _ hπ ↦ hρ _ (dualEffects_anti hST hπ)
@[simp] theorem dualEffects_biDualStates {A : C} (S : Set (𝟙_ C ⟶ A)) :
    dualEffects (biDualStates S) = dualEffects S :=
  Set.Subset.antisymm (dualEffects_anti (subset_biDualStates S)) fun π hπ _ hρ ↦ hρ π hπ
@[simp] theorem biDualStates_idem {A : C} (S : Set (𝟙_ C ⟶ A)) :
    biDualStates (biDualStates S) = biDualStates S := by
  ext ρ; simp only [mem_biDualStates_iff, dualEffects_biDualStates]
/-- Pushforward of bidual closure along `f : A ⟶ B`. -/
theorem biDualStates_map {A B : C} {S₁ : Set (𝟙_ C ⟶ A)} {S₂ : Set (𝟙_ C ⟶ B)}
    (f : A ⟶ B) (hf : ∀ ρ ∈ S₁, ρ ≫ f ∈ biDualStates S₂) :
    ∀ ρ ∈ biDualStates S₁, ρ ≫ f ∈ biDualStates S₂ := fun ρ hρ π hπ ↦ by
  rw [Category.assoc]; exact hρ (f ≫ π) fun σ hσ ↦ by rw [← Category.assoc]; exact hf σ hσ π hπ
@[simp] theorem dualEffects_singleton_id :
    dualEffects ({𝟙 (𝟙_ C)} : Set (𝟙_ C ⟶ 𝟙_ C)) = {𝟙 (𝟙_ C)} := by ext; simp
@[simp] theorem biDualStates_singleton_id :
    biDualStates ({𝟙 (𝟙_ C)} : Set (𝟙_ C ⟶ 𝟙_ C)) = {𝟙 (𝟙_ C)} := by ext; simp
end BidualClosure

/-- A precausal category over a field `k`, modelling the ambient raw-material category underlying
Kissinger and Uijlen's `Caus` construction (LMCS 2019, Section 3.2; Appendix F). -/
class PrecausalCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] where
  /-- Ambient `*`-autonomy with respect to `𝟙_ C`. -/
  isStarAutonomous : IsStarAutonomous C
  /-- Every scalar `𝟙_ C ⟶ 𝟙_ C` is a `k`-multiple of `𝟙 (𝟙_ C)`. -/
  unit_hom_eq_smul : ∀ s : 𝟙_ C ⟶ 𝟙_ C, ∃ r : k, s = r • 𝟙 (𝟙_ C)
  /-- Canonical discarding effect on `A`. -/
  discard (A : C) : A ⟶ 𝟙_ C
  /-- Canonical unnormalised maximally mixed state (`coDiscard`) on `A`. -/
  coDiscard (A : C) : 𝟙_ C ⟶ A
  /-- Nonzero dimension scalar `coDiscard A ≫ discard A` of `A`. -/
  dimScalar (A : C) : k
  /-- Every object has nonzero dimension scalar. -/
  dimScalar_ne_zero (A : C) : dimScalar A ≠ 0
  /-- Composing `coDiscard A` with `discard A` yields `dimScalar A • 𝟙 (𝟙_ C)`. -/
  coDiscard_comp_discard (A : C) : coDiscard A ≫ discard A = dimScalar A • 𝟙 (𝟙_ C)
  /-- Discarding on `𝟙_ C` is the identity. -/
  discard_unit : discard (𝟙_ C) = 𝟙 (𝟙_ C)
  /-- `coDiscard` on `𝟙_ C` is the identity. -/
  coDiscard_unit : coDiscard (𝟙_ C) = 𝟙 (𝟙_ C)
  /-- Compatibility of `discard` with tensor products. -/
  discard_tensor (A B : C) : discard (A ⊗ B) = (discard A ⊗ₘ discard B) ≫ (λ_ (𝟙_ C)).hom
  /-- Compatibility of `coDiscard` with tensor products. -/
  coDiscard_tensor (A B : C) : coDiscard (A ⊗ B) = (λ_ (𝟙_ C)).inv ≫ (coDiscard A ⊗ₘ coDiscard B)
  /-- Compatibility of `discard` with internal homs via evaluation on `coDiscard A`. -/
  discard_ihom (A B : C) : discard (A ⟶[C] B) =
    (ρ_ (A ⟶[C] B)).inv ≫ ((A ⟶[C] B) ◁ coDiscard A) ≫ csmcEps A B ≫ discard B
  /-- Compatibility of `coDiscard` with internal homs via `staticState`. -/
  coDiscard_ihom (A B : C) : coDiscard (A ⟶[C] B) =
    (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState (discard A ≫ coDiscard B)
  /-- Local tomography: product effects `f ⊗ₘ e` separate bipartite states `𝟙_ C ⟶ A ⊗ B`. -/
  productEffects_separate {A B : C} (u : 𝟙_ C ⟶ A ⊗ B) :
    (∀ (f : A ⟶ 𝟙_ C) (e : B ⟶ 𝟙_ C), u ≫ (f ⊗ₘ e) = 0) → u = 0

open PrecausalCategory

section MonoidalHelpers
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
private theorem smul_tensorHom {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (r : k) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]
private theorem tensorHom_smul {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (r : k) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]
private theorem tensorHom_whiskerLeft {W X V Y Z : C} (f : W ⟶ X) (g : V ⟶ Y) (h : Y ⟶ Z) :
    (f ⊗ₘ g) ≫ (X ◁ h) = f ⊗ₘ (g ≫ h) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
private theorem tensorHom_whiskerRight {W X Y V Z : C} (f : W ⟶ X) (h : X ⟶ Y) (g : V ⟶ Z) :
    (f ⊗ₘ g) ≫ (h ▷ Z) = (f ≫ h) ⊗ₘ g := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
@[reassoc] private theorem state_rightUnitor_inv_whiskerLeft {M A : C} (s : 𝟙_ C ⟶ M)
    (σ : 𝟙_ C ⟶ A) : s ≫ (ρ_ M).inv ≫ (M ◁ σ) = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ σ) := by
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def, show (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv by
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, Iso.inv_hom_id, unitors_equal, Iso.inv_hom_id]]
@[reassoc] private theorem state_leftUnitor_inv_whiskerRight {A M : C} (σ : 𝟙_ C ⟶ A)
    (s : 𝟙_ C ⟶ M) : s ≫ (λ_ M).inv ≫ (σ ▷ M) = (λ_ (𝟙_ C)).inv ≫ (σ ⊗ₘ s) := by
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def']
private theorem leftUnitor_inv_braiding_unit [BraidedCategory C] :
    (λ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = (λ_ (𝟙_ C)).inv := by
  rw [← cancel_mono (λ_ (𝟙_ C)).hom, Category.assoc, braiding_leftUnitor, ← unitors_equal,
    Iso.inv_hom_id]
private theorem curry'_eval [SymmetricCategory C] [MonoidalClosed C] {A B : C} (f : A ⟶ B)
    (ρ : 𝟙_ C ⟶ A) : (λ_ (𝟙_ C)).inv ≫ (MonoidalClosed.curry' f ⊗ₘ ρ) ≫ csmcEps A B = ρ ≫ f := by
  let H := HigherOrderProcessTheory.ofMonoidalClosed (C := C)
  change (λ_ (𝟙_ C)).inv ≫ (H.staticState f ⊗ₘ ρ) ≫ csmcEps A B = ρ ≫ f
  rw [show csmcEps A B = H.eps A B by
      rw [csmcEps_def, HigherOrderProcessTheory.ofMonoidalClosed_eps],
    tensorHom_def', Category.assoc, H.staticState_spec, ← Category.assoc,
    show (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ ρ) = ρ ≫ (λ_ A).inv by
      rw [← cancel_mono (λ_ A).hom, Category.assoc, Category.assoc, leftUnitor_naturality,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id],
    Category.assoc, Iso.inv_hom_id_assoc]
end MonoidalHelpers

section WithPrecausal
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PrecausalCategory k C]

private theorem coDiscard_ihom_eq_curry' (A B : C) : coDiscard (k := k) (A ⟶[C] B) =
    MonoidalClosed.curry' (discard (k := k) A ≫ coDiscard (k := k) B) := coDiscard_ihom A B
theorem discard_dual (A : C) : discard (k := k) (A ⟶[C] 𝟙_ C) =
    (ρ_ (A ⟶[C] 𝟙_ C)).inv ≫ ((A ⟶[C] 𝟙_ C) ◁ coDiscard (k := k) A) ≫ csmcEps A (𝟙_ C) := by
  rw [discard_ihom, discard_unit, Category.comp_id]

variable (k) in
/-- A morphism `f : A ⟶ B` is *first-order causal* if it preserves `PrecausalCategory.discard`. -/
def IsFirstOrderCausal {A B : C} (f : A ⟶ B) : Prop :=
  f ≫ discard (k := k) B = discard (k := k) A
theorem isFirstOrderCausal_def {A B : C} (f : A ⟶ B) :
    IsFirstOrderCausal k f = (f ≫ discard (k := k) B = discard (k := k) A) := by rfl
@[simp] theorem isFirstOrderCausal_iff {A B : C} (f : A ⟶ B) :
    IsFirstOrderCausal k f ↔ f ≫ discard (k := k) B = discard (k := k) A := Iff.rfl
theorem IsFirstOrderCausal.id (A : C) : IsFirstOrderCausal k (𝟙 A) := by simp
theorem IsFirstOrderCausal.comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsFirstOrderCausal k f) (hg : IsFirstOrderCausal k g) :
    IsFirstOrderCausal k (f ≫ g) := by
  rw [isFirstOrderCausal_iff] at hf hg ⊢; rw [Category.assoc, hg, hf]

/-- A state set `S` is *flat* if `S` contains a nonzero multiple of `coDiscard A` and
`dualEffects S` contains a nonzero multiple of `discard A`. -/
def IsFlatStateSet {A : C} (S : Set (𝟙_ C ⟶ A)) : Prop :=
  (∃ α : k, α ≠ 0 ∧ α • coDiscard (k := k) A ∈ S) ∧
    (∃ μ : k, μ ≠ 0 ∧ μ • discard (k := k) A ∈ dualEffects S)
theorem isFlatStateSet_def {A : C} (S : Set (𝟙_ C ⟶ A)) : IsFlatStateSet (k := k) S =
    ((∃ α : k, α ≠ 0 ∧ α • coDiscard (k := k) A ∈ S) ∧
      (∃ μ : k, μ ≠ 0 ∧ μ • discard (k := k) A ∈ dualEffects S)) := by rfl
@[simp] theorem isFlatStateSet_iff {A : C} (S : Set (𝟙_ C ⟶ A)) : IsFlatStateSet (k := k) S ↔
    (∃ α : k, α ≠ 0 ∧ α • coDiscard (k := k) A ∈ S) ∧
      (∃ μ : k, μ ≠ 0 ∧ μ • discard (k := k) A ∈ dualEffects S) := Iff.rfl
end WithPrecausal

/-- Objects of the higher-order causal category `Caus k C` over a precausal category `C`. -/
@[ext] structure Caus (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [PrecausalCategory k C] where
  /-- Underlying object in `C`. -/
  carrier : C
  /-- Distinguished bidual-closed flat set of states on `carrier`. -/
  states : Set (𝟙_ C ⟶ carrier)
  /-- Bidual closure `biDualStates states = states`. -/
  isClosed : biDualStates states = states
  /-- Flatness of `states`. -/
  isFlat : IsFlatStateSet (k := k) states

namespace Caus
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PrecausalCategory k C]

/-- Morphisms in `Caus k C`: morphisms in `C` mapping `X.states` into `Y.states`. -/
@[ext] structure Hom (X Y : Caus k C) where
  /-- Underlying morphism in `C`. -/
  hom : X.carrier ⟶ Y.carrier
  /-- State preservation under post-composition. -/
  maps_states : ∀ ρ ∈ X.states, ρ ≫ hom ∈ Y.states

instance instCategory : Category (Caus k C) where
  Hom := Hom
  id X := ⟨𝟙 X.carrier, fun _ hρ ↦ by rwa [Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun ρ hρ ↦ by
    rw [← Category.assoc]; exact g.maps_states _ (f.maps_states ρ hρ)⟩

/-- Underlying `C`-morphism of an arrow in `Caus k C`. -/
@[expose] def homVal {X Y : Caus k C} (f : X ⟶ Y) : X.carrier ⟶ Y.carrier := f.hom
theorem hom_maps_states {X Y : Caus k C} (f : X ⟶ Y) {ρ : 𝟙_ C ⟶ X.carrier}
    (hρ : ρ ∈ X.states) : ρ ≫ homVal f ∈ Y.states := f.maps_states ρ hρ
/-- Constructs a morphism in `Caus k C` from a state-preserving morphism in `C`. -/
@[expose] def homMk {X Y : Caus k C} (hom : X.carrier ⟶ Y.carrier)
    (maps_states : ∀ ρ ∈ X.states, ρ ≫ hom ∈ Y.states) : X ⟶ Y := ⟨hom, maps_states⟩
@[ext] theorem hom_ext {X Y : Caus k C} {f g : X ⟶ Y} (h : homVal f = homVal g) : f = g := Hom.ext h
@[simp] theorem homVal_homMk {X Y : Caus k C} (hom : X.carrier ⟶ Y.carrier)
    (h : ∀ ρ ∈ X.states, ρ ≫ hom ∈ Y.states) : homVal (homMk hom h) = hom := rfl
@[simp] theorem homVal_id (X : Caus k C) : homVal (𝟙 X) = 𝟙 X.carrier := rfl
@[simp] theorem homVal_comp {X Y Z : Caus k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homVal (f ≫ g) = homVal f ≫ homVal g := rfl
theorem unit_isFlat : IsFlatStateSet (k := k) ({𝟙 (𝟙_ C)} : Set (𝟙_ C ⟶ 𝟙_ C)) :=
  ⟨⟨1, one_ne_zero, by simp [coDiscard_unit]⟩, ⟨1, one_ne_zero, by simp [discard_unit]⟩⟩

/-- Raw product states `(λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY)` prior to bidual closure. -/
def prodRaw (X Y : Caus k C) : Set (𝟙_ C ⟶ X.carrier ⊗ Y.carrier) :=
  { s | ∃ ρX ∈ X.states, ∃ ρY ∈ Y.states, s = (λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY) }
theorem prodRaw_def (X Y : Caus k C) : prodRaw X Y =
    { s | ∃ ρX ∈ X.states, ∃ ρY ∈ Y.states, s = (λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY) } := by rfl
@[simp] theorem mem_prodRaw_iff {X Y : Caus k C} {s : 𝟙_ C ⟶ X.carrier ⊗ Y.carrier} :
    s ∈ prodRaw X Y ↔ ∃ ρX ∈ X.states, ∃ ρY ∈ Y.states, s = (λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY) := Iff.rfl

theorem tensor_isFlat (X Y : Caus k C) : IsFlatStateSet (k := k) (biDualStates (prodRaw X Y)) := by
  obtain ⟨⟨αX, hαX, hαX_mem⟩, ⟨μX, hμX, hμX_mem⟩⟩ := X.isFlat
  obtain ⟨⟨αY, hαY, hαY_mem⟩, ⟨μY, hμY, hμY_mem⟩⟩ := Y.isFlat
  refine ⟨⟨αX * αY, mul_ne_zero hαX hαY, subset_biDualStates _ ⟨_, hαX_mem, _, hαY_mem,
    by simp only [coDiscard_tensor, smul_tensorHom, tensorHom_smul, Linear.comp_smul, smul_smul,
      mul_comm αY αX]⟩⟩, ⟨μX * μY, mul_ne_zero hμX hμY, ?_⟩⟩
  rw [dualEffects_biDualStates]; rintro _ ⟨ρX, hρX, ρY, hρY, rfl⟩
  rw [← show ((μX • discard (k := k) X.carrier) ⊗ₘ (μY • discard (k := k) Y.carrier)) ≫
        (λ_ (𝟙_ C)).hom = (μX * μY) • discard (k := k) (X.carrier ⊗ Y.carrier) by
      simp only [discard_tensor, smul_tensorHom, tensorHom_smul, Linear.smul_comp, smul_smul,
        mul_comm μY μX],
    Category.assoc, ← Category.assoc (ρX ⊗ₘ ρY), tensorHom_comp_tensorHom, hμX_mem ρX hρX,
    hμY_mem ρY hρY, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

private theorem assoc_hom_maps_states (X Y Z : Caus k C)
    {w : 𝟙_ C ⟶ X.carrier ⊗ Y.carrier} (hw : w ∈ biDualStates (prodRaw X Y))
    {ρZ : 𝟙_ C ⟶ Z.carrier} (hZ : ρZ ∈ Z.states) :
    ((λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ ρZ)) ≫ (α_ X.carrier Y.carrier Z.carrier).hom ∈
      biDualStates (prodRaw X ⟨Y.carrier ⊗ Z.carrier, biDualStates (prodRaw Y Z),
        biDualStates_idem _, tensor_isFlat Y Z⟩) := by
  let G := (ρ_ (X.carrier ⊗ Y.carrier)).inv ≫ ((X.carrier ⊗ Y.carrier) ◁ ρZ) ≫
    (α_ X.carrier Y.carrier Z.carrier).hom
  rw [show ((λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ ρZ)) ≫ (α_ X.carrier Y.carrier Z.carrier).hom = w ≫ G by
    dsimp only [G]; rw [state_rightUnitor_inv_whiskerLeft_assoc, Category.assoc]]
  refine biDualStates_map G (fun _ hs ↦ ?_) w hw; rcases hs with ⟨ρX, hX, ρY, hY, rfl⟩
  have hcoh : ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by monoidal_coherence
  rw [show ((λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY)) ≫ G =
      (λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ρY ⊗ₘ ρZ))) by
    dsimp only [G]; rw [state_rightUnitor_inv_whiskerLeft_assoc,
      ← show ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((ρX ⊗ₘ ρY) ⊗ₘ ρZ) =
          (((λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY)) ⊗ₘ ρZ) by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
      Category.assoc, associator_naturality, reassoc_of% hcoh, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]]
  exact subset_biDualStates _ ⟨ρX, hX, _, subset_biDualStates _ ⟨ρY, hY, ρZ, hZ, rfl⟩, rfl⟩

private theorem assoc_inv_maps_states (X Y Z : Caus k C)
    {ρX : 𝟙_ C ⟶ X.carrier} (hX : ρX ∈ X.states)
    {w : 𝟙_ C ⟶ Y.carrier ⊗ Z.carrier} (hw : w ∈ biDualStates (prodRaw Y Z)) :
    ((λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ w)) ≫ (α_ X.carrier Y.carrier Z.carrier).inv ∈
      biDualStates (prodRaw ⟨X.carrier ⊗ Y.carrier, biDualStates (prodRaw X Y),
        biDualStates_idem _, tensor_isFlat X Y⟩ Z) := by
  let H := (λ_ (Y.carrier ⊗ Z.carrier)).inv ≫ (ρX ▷ (Y.carrier ⊗ Z.carrier)) ≫
    (α_ X.carrier Y.carrier Z.carrier).inv
  rw [show ((λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ w)) ≫ (α_ X.carrier Y.carrier Z.carrier).inv = w ≫ H by
    dsimp only [H]; rw [state_leftUnitor_inv_whiskerRight_assoc, Category.assoc]]
  refine biDualStates_map H (fun _ hs ↦ ?_) w hw; rcases hs with ⟨ρY, hY, ρZ, hZ, rfl⟩
  have hcoh : ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) := by monoidal_coherence
  rw [show ((λ_ (𝟙_ C)).inv ≫ (ρY ⊗ₘ ρZ)) ≫ H =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ ρY)) ⊗ₘ ρZ) by
    dsimp only [H]; rw [state_leftUnitor_inv_whiskerRight_assoc,
      ← show (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (ρX ⊗ₘ (ρY ⊗ₘ ρZ)) =
          (ρX ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ρY ⊗ₘ ρZ))) by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
      Category.assoc, associator_inv_naturality, reassoc_of% hcoh, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]]
  exact subset_biDualStates _ ⟨_, subset_biDualStates _ ⟨ρX, hX, ρY, hY, rfl⟩, ρZ, hZ, rfl⟩

instance instMonoidalCategory : MonoidalCategory (Caus k C) where
  tensorObj X Y :=
    ⟨X.carrier ⊗ Y.carrier, biDualStates (prodRaw X Y), biDualStates_idem _, tensor_isFlat X Y⟩
  whiskerLeft X _ _ g := ⟨X.carrier ◁ g.hom, biDualStates_map _ fun _ hs ↦ by
    rcases hs with ⟨ρX, hX, ρY, hY, rfl⟩; rw [Category.assoc, tensorHom_whiskerLeft]
    exact subset_biDualStates _ ⟨ρX, hX, _, g.maps_states ρY hY, rfl⟩⟩
  whiskerRight f Y := ⟨f.hom ▷ Y.carrier, biDualStates_map _ fun _ hs ↦ by
    rcases hs with ⟨ρX, hX, ρY, hY, rfl⟩; rw [Category.assoc, tensorHom_whiskerRight]
    exact subset_biDualStates _ ⟨_, f.maps_states ρX hX, ρY, hY, rfl⟩⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, biDualStates_map _ fun _ hs ↦ by
    rcases hs with ⟨ρX, hX, ρY, hY, rfl⟩; rw [Category.assoc, tensorHom_comp_tensorHom]
    exact subset_biDualStates _ ⟨_, f.maps_states ρX hX, _, g.maps_states ρY hY, rfl⟩⟩
  tensorUnit := ⟨𝟙_ C, {𝟙 (𝟙_ C)}, biDualStates_singleton_id, unit_isFlat⟩
  associator X Y Z :=
    { hom := ⟨(α_ X.carrier Y.carrier Z.carrier).hom, biDualStates_map _ fun _ hs ↦ by
        rcases hs with ⟨wXY, hw, ρZ, hZ, rfl⟩; exact assoc_hom_maps_states X Y Z hw hZ⟩
      inv := ⟨(α_ X.carrier Y.carrier Z.carrier).inv, biDualStates_map _ fun _ hs ↦ by
        rcases hs with ⟨ρX, hX, wYZ, hw, rfl⟩; exact assoc_inv_maps_states X Y Z hX hw⟩
      hom_inv_id := by ext; exact (α_ X.carrier Y.carrier Z.carrier).hom_inv_id
      inv_hom_id := by ext; exact (α_ X.carrier Y.carrier Z.carrier).inv_hom_id }
  leftUnitor X :=
    { hom := ⟨(λ_ X.carrier).hom, fun ρ hρ ↦ X.isClosed ▸
        biDualStates_map (S₂ := X.states) (λ_ X.carrier).hom (fun _ hs ↦ by
          rcases hs with ⟨_, rfl, ρX, hX, rfl⟩
          rw [Category.assoc, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
          exact X.isClosed.symm ▸ hX) ρ hρ⟩
      inv := ⟨(λ_ X.carrier).inv, fun ρX hX ↦ by
        rw [show ρX ≫ (λ_ X.carrier).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ ρX) by
          rw [id_tensorHom, ← cancel_mono (λ_ X.carrier).hom, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, leftUnitor_naturality, Iso.inv_hom_id_assoc]]
        exact subset_biDualStates _ ⟨𝟙 (𝟙_ C), rfl, ρX, hX, rfl⟩⟩
      hom_inv_id := by ext; exact (λ_ X.carrier).hom_inv_id
      inv_hom_id := by ext; exact (λ_ X.carrier).inv_hom_id }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.carrier).hom, fun ρ hρ ↦ X.isClosed ▸
        biDualStates_map (S₂ := X.states) (ρ_ X.carrier).hom (fun _ hs ↦ by
          rcases hs with ⟨ρX, hX, _, rfl, rfl⟩
          rw [Category.assoc, tensorHom_id, rightUnitor_naturality, ← unitors_equal,
            Iso.inv_hom_id_assoc]; exact X.isClosed.symm ▸ hX) ρ hρ⟩
      inv := ⟨(ρ_ X.carrier).inv, fun ρX hX ↦ by
        rw [show ρX ≫ (ρ_ X.carrier).inv = (λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ 𝟙 (𝟙_ C)) by
          rw [tensorHom_id, ← cancel_mono (ρ_ X.carrier).hom, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, rightUnitor_naturality, ← unitors_equal,
            Iso.inv_hom_id_assoc]]
        exact subset_biDualStates _ ⟨ρX, hX, 𝟙 (𝟙_ C), rfl, rfl⟩⟩
      hom_inv_id := by ext; exact (ρ_ X.carrier).hom_inv_id
      inv_hom_id := by ext; exact (ρ_ X.carrier).inv_hom_id }
  tensorHom_def f g := by ext; exact tensorHom_def f.hom g.hom
  id_tensorHom_id X Y := by ext; exact id_tensorHom_id X.carrier Y.carrier
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by ext; exact tensorHom_comp_tensorHom f₁.hom f₂.hom _ _
  whiskerLeft_id X Y := by ext; exact whiskerLeft_id X.carrier Y.carrier
  id_whiskerRight X Y := by ext; exact id_whiskerRight X.carrier Y.carrier
  associator_naturality f₁ f₂ f₃ := by ext; exact associator_naturality f₁.hom f₂.hom f₃.hom
  leftUnitor_naturality f := by ext; exact leftUnitor_naturality f.hom
  rightUnitor_naturality f := by ext; exact rightUnitor_naturality f.hom
  pentagon W X Y Z := by ext; exact pentagon W.carrier X.carrier Y.carrier Z.carrier
  triangle X Y := by ext; exact triangle X.carrier Y.carrier

instance instSymmetricCategory : SymmetricCategory (Caus k C) where
  braiding X Y :=
    { hom := ⟨(β_ X.carrier Y.carrier).hom, biDualStates_map _ fun _ hs ↦ by
        rcases hs with ⟨ρX, hX, ρY, hY, rfl⟩
        rw [Category.assoc, braiding_naturality, ← Category.assoc, leftUnitor_inv_braiding_unit]
        exact subset_biDualStates _ ⟨ρY, hY, ρX, hX, rfl⟩⟩
      inv := ⟨(β_ X.carrier Y.carrier).inv, biDualStates_map _ fun _ hs ↦ by
        rcases hs with ⟨ρY, hY, ρX, hX, rfl⟩
        rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, Category.assoc,
          braiding_naturality, ← Category.assoc, leftUnitor_inv_braiding_unit]
        exact subset_biDualStates _ ⟨ρX, hX, ρY, hY, rfl⟩⟩
      hom_inv_id := by ext; exact (β_ X.carrier Y.carrier).hom_inv_id
      inv_hom_id := by ext; exact (β_ X.carrier Y.carrier).inv_hom_id }
  braiding_naturality_right X _ _ f := by ext; exact braiding_naturality_right X.carrier f.hom
  braiding_naturality_left f Y := by ext; exact braiding_naturality_left f.hom Y.carrier
  hexagon_forward X Y Z := by ext; exact hexagon_forward X.carrier Y.carrier Z.carrier
  hexagon_reverse X Y Z := by ext; exact hexagon_reverse X.carrier Y.carrier Z.carrier
  symmetry X Y := by ext; exact symmetry X.carrier Y.carrier

@[simp] theorem tensorUnit_carrier : (𝟙_ (Caus k C)).carrier = 𝟙_ C := rfl
@[simp] theorem tensorUnit_states : (𝟙_ (Caus k C)).states = {𝟙 (𝟙_ C)} := rfl
@[simp] theorem tensorObj_carrier (X Y : Caus k C) : (X ⊗ Y).carrier = X.carrier ⊗ Y.carrier := rfl
@[simp] theorem tensorObj_states (X Y : Caus k C) :
    (X ⊗ Y).states = biDualStates (prodRaw X Y) := rfl

/-- Bijection between categorical states `𝟙_ (Caus k C) ⟶ X` and elements of `X.states`. -/
@[expose] def stateEquiv (X : Caus k C) : (𝟙_ (Caus k C) ⟶ X) ≃ X.states where
  toFun f := ⟨f.hom, by simpa using f.maps_states (𝟙 (𝟙_ C)) rfl⟩
  invFun s := ⟨s.1, fun ρ hρ ↦ by rw [Set.mem_singleton_iff.mp hρ, Category.id_comp]; exact s.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl
@[simp] theorem stateEquiv_apply_coe {X : Caus k C} (f : 𝟙_ (Caus k C) ⟶ X) :
    ((stateEquiv X f : X.states) : 𝟙_ C ⟶ X.carrier) = homVal f := rfl
@[simp] theorem homVal_stateEquiv_symm {X : Caus k C} (s : X.states) :
    homVal ((stateEquiv X).symm s) = s.1 := rfl

/-- Internal-hom state set on `X.carrier ⟶[C] Y.carrier` via evaluation with `csmcEps`. -/
def ihomStates (X Y : Caus k C) : Set (𝟙_ C ⟶ (X.carrier ⟶[C] Y.carrier)) :=
  { s | ∀ ρ ∈ X.states, (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ ρ) ≫ csmcEps X.carrier Y.carrier ∈ Y.states }
theorem ihomStates_def (X Y : Caus k C) : ihomStates X Y =
    { s | ∀ ρ ∈ X.states,
      (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ ρ) ≫ csmcEps X.carrier Y.carrier ∈ Y.states } := by rfl
@[simp] theorem mem_ihomStates_iff {X Y : Caus k C} {s : 𝟙_ C ⟶ (X.carrier ⟶[C] Y.carrier)} :
    s ∈ ihomStates X Y ↔
      ∀ ρ ∈ X.states, (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ ρ) ≫ csmcEps X.carrier Y.carrier ∈ Y.states :=
  Iff.rfl

theorem ihom_isClosed (X Y : Caus k C) : biDualStates (ihomStates X Y) = ihomStates X Y := by
  refine Set.Subset.antisymm (fun s hs ρ hρ ↦ ?_) (subset_biDualStates _)
  rw [← Y.isClosed, mem_biDualStates_iff]; intro πY hπY
  let E : (X.carrier ⟶[C] Y.carrier) ⟶ 𝟙_ C :=
    (ρ_ _).inv ≫ (_ ◁ ρ) ≫ csmcEps X.carrier Y.carrier ≫ πY
  have hsE := hs E fun t ht ↦ by
    dsimp only [E]; rw [state_rightUnitor_inv_whiskerLeft_assoc]
    simpa only [Category.assoc] using hπY _ (ht ρ hρ)
  dsimp only [E] at hsE; rw [state_rightUnitor_inv_whiskerLeft_assoc] at hsE
  simpa only [Category.assoc] using hsE

theorem ihom_isFlat (X Y : Caus k C) : IsFlatStateSet (k := k) (ihomStates X Y) := by
  obtain ⟨⟨αX, hαX, hαX_mem⟩, ⟨μX, hμX, hμX_mem⟩⟩ := X.isFlat
  obtain ⟨⟨αY, hαY, hαY_mem⟩, ⟨μY, hμY, hμY_mem⟩⟩ := Y.isFlat
  refine ⟨⟨μX * αY, mul_ne_zero hμX hαY, fun ρ hρ ↦ ?_⟩,
    ⟨αX * μY, mul_ne_zero hαX hμY, fun s hs ↦ ?_⟩⟩
  · rw [coDiscard_ihom_eq_curry', smul_tensorHom, Linear.smul_comp, Linear.comp_smul, curry'_eval,
      show (μX * αY) • (ρ ≫ discard (k := k) X.carrier ≫ coDiscard (k := k) Y.carrier) =
        αY • ((ρ ≫ (μX • discard (k := k) X.carrier)) ≫ coDiscard (k := k) Y.carrier) by
        simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, mul_comm μX αY, Category.assoc],
      hμX_mem ρ hρ, Category.id_comp]; exact hαY_mem
  · rw [← show (ρ_ (X.carrier ⟶[C] Y.carrier)).inv ≫
          ((X.carrier ⟶[C] Y.carrier) ◁ (αX • coDiscard (k := k) X.carrier)) ≫
          csmcEps X.carrier Y.carrier ≫ (μY • discard (k := k) Y.carrier) =
        (αX * μY) • discard (k := k) (X.carrier ⟶[C] Y.carrier) by
        simp only [discard_ihom, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul, smul_smul, mul_comm μY αX],
      state_rightUnitor_inv_whiskerLeft_assoc]
    simpa only [Category.assoc] using hμY_mem _ (hs _ hαX_mem)

private theorem eval_curry_eq {X Z Y : Caus k C} (f : (X.carrier ⊗ Z.carrier) ⟶ Y.carrier)
    (σ : 𝟙_ C ⟶ Z.carrier) (ρ : 𝟙_ C ⟶ X.carrier) :
    (λ_ (𝟙_ C)).inv ≫ ((σ ≫ MonoidalClosed.curry f) ⊗ₘ ρ) ≫ csmcEps X.carrier Y.carrier =
      ((λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ σ)) ≫ f := by
  rw [csmcEps_def, ← Category.assoc ((σ ≫ _) ⊗ₘ ρ), braiding_naturality,
    Category.assoc (β_ _ _).hom, ← Category.assoc (λ_ _).inv, leftUnitor_inv_braiding_unit,
    ← tensorHom_whiskerLeft, Category.assoc, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

instance instMonoidalClosed : MonoidalClosed (Caus k C) where
  closed X :=
    { rightAdj :=
        { obj := fun Y ↦
            ⟨X.carrier ⟶[C] Y.carrier, ihomStates X Y, ihom_isClosed X Y, ihom_isFlat X Y⟩
          map := fun {Y₁ Y₂} g ↦ ⟨(ihom X.carrier).map g.hom, fun s hs ↦ by
            rw [mem_ihomStates_iff] at hs ⊢; intro ρ hρ
            rw [show (λ_ (𝟙_ C)).inv ≫ ((s ≫ (ihom X.carrier).map g.hom) ⊗ₘ ρ) ≫
                  csmcEps X.carrier Y₂.carrier =
                ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ ρ) ≫ csmcEps X.carrier Y₁.carrier) ≫ g.hom by
              rw [csmcEps_def, csmcEps_def, ← tensorHom_whiskerRight, Category.assoc,
                Category.assoc, braiding_naturality_left_assoc ((ihom X.carrier).map g.hom) _,
                ihom.ev_naturality, Category.assoc, Category.assoc]]
            exact g.maps_states _ (hs ρ hρ)⟩
          map_id := fun Y ↦ by ext; exact (ihom X.carrier).map_id Y.carrier
          map_comp := fun f g ↦ by ext; exact (ihom X.carrier).map_comp f.hom g.hom }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Z Y ↦
            { toFun := fun f ↦ ⟨MonoidalClosed.curry f.hom, fun σ hσ ↦ by
                rw [mem_ihomStates_iff]; intro ρ hρ; rw [eval_curry_eq]
                exact f.maps_states _ (subset_biDualStates _ ⟨ρ, hρ, σ, hσ, rfl⟩)⟩
              invFun := fun g ↦ ⟨MonoidalClosed.uncurry g.hom, fun w hw ↦
                Y.isClosed ▸ biDualStates_map (S₁ := prodRaw X Z) (S₂ := Y.states)
                  (MonoidalClosed.uncurry g.hom) (fun _ hs ↦ by
                    rcases hs with ⟨ρ, hρ, σ, hσ, rfl⟩; rw [← eval_curry_eq, curry_uncurry]
                    exact Y.isClosed.symm ▸ (mem_ihomStates_iff.mp (g.maps_states σ hσ)) ρ hρ) w hw⟩
              left_inv := fun f ↦ by ext; exact uncurry_curry f.hom
              right_inv := fun g ↦ by ext; exact curry_uncurry g.hom }
          homEquiv_naturality_left_symm := fun f g ↦ by ext; exact uncurry_natural_left f.hom g.hom
          homEquiv_naturality_right := fun f g ↦ by ext; exact curry_natural_right f.hom g.hom } }

@[simp] theorem ihom_carrier (X Y : Caus k C) :
    (X ⟶[Caus k C] Y).carrier = (X.carrier ⟶[C] Y.carrier) := by rfl
@[simp] theorem ihom_states (X Y : Caus k C) :
    (X ⟶[Caus k C] Y).states = ihomStates X Y := by rfl

private theorem uniform_norm (A : C) :
    ((dimScalar (k := k) A)⁻¹ • coDiscard (k := k) A) ≫ discard (k := k) A = 𝟙 (𝟙_ C) := by
  rw [Linear.smul_comp, coDiscard_comp_discard, smul_smul,
    inv_mul_cancel₀ (dimScalar_ne_zero (k := k) A), one_smul]
theorem firstOrder_isClosed (A : C) :
    biDualStates { ρ : 𝟙_ C ⟶ A | ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) } =
      { ρ : 𝟙_ C ⟶ A | ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) } :=
  Set.Subset.antisymm (fun _ hρ ↦ hρ (discard (k := k) A) fun _ hσ ↦ hσ) (subset_biDualStates _)
theorem firstOrder_isFlat (A : C) : IsFlatStateSet (k := k)
    { ρ : 𝟙_ C ⟶ A | ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) } :=
  ⟨⟨_, inv_ne_zero (dimScalar_ne_zero (k := k) A), uniform_norm A⟩,
    ⟨1, one_ne_zero, fun _ hρ ↦ by simpa using hρ⟩⟩

/-- Canonical first-order causal object in `Caus k C` associated to `A : C`. -/
@[expose] def firstOrder (A : C) : Caus k C :=
  ⟨A, { ρ | ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) }, firstOrder_isClosed A, firstOrder_isFlat A⟩
@[simp] theorem firstOrder_carrier (A : C) : (firstOrder (k := k) A).carrier = A := rfl
@[simp] theorem mem_firstOrder_states_iff {A : C} {ρ : 𝟙_ C ⟶ A} :
    ρ ∈ (firstOrder (k := k) A).states ↔ ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) := Iff.rfl
/-- Equivalence between categorical states of `firstOrder A` and `discard`-normalised states. -/
def firstOrderStateEquiv (A : C) : (𝟙_ (Caus k C) ⟶ firstOrder (k := k) A) ≃
    { ρ : 𝟙_ C ⟶ A // ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) } := stateEquiv (firstOrder (k := k) A)
/-- Equivalence between effects `firstOrder A ⟶ 𝟙_ (Caus k C)` and state-normalising effects. -/
def firstOrderEffectEquiv (A : C) : (firstOrder (k := k) A ⟶ 𝟙_ (Caus k C)) ≃
    { e : A ⟶ 𝟙_ C // ∀ ρ : 𝟙_ C ⟶ A, ρ ≫ discard (k := k) A = 𝟙 (𝟙_ C) → ρ ≫ e = 𝟙 (𝟙_ C) } where
  toFun f := ⟨f.hom, fun ρ hρ ↦ Set.mem_singleton_iff.mp (f.maps_states ρ hρ)⟩
  invFun e := ⟨e.1, fun ρ hρ ↦ Set.mem_singleton_iff.mpr (e.2 ρ hρ)⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl
/-- Normalised maximally mixed state `(dimScalar A)⁻¹ • coDiscard A` on `firstOrder A`. -/
noncomputable def firstOrderUniformState (A : C) : 𝟙_ (Caus k C) ⟶ firstOrder (k := k) A :=
  (firstOrderStateEquiv (k := k) A).symm ⟨_, uniform_norm A⟩
/-- Canonical discarding effect on `firstOrder A` in `Caus k C`. -/
@[expose] def firstOrderDiscard (A : C) : firstOrder (k := k) A ⟶ 𝟙_ (Caus k C) :=
  ⟨discard (k := k) A, fun _ hρ ↦ hρ⟩
/-- First-order causal morphisms in `C` lift to morphisms between `firstOrder` objects. -/
@[expose] def firstOrderHom {A B : C} (f : A ⟶ B) (hf : IsFirstOrderCausal k f) :
    firstOrder (k := k) A ⟶ firstOrder (k := k) B :=
  ⟨f, fun ρ hρ ↦ by
    dsimp only [firstOrder] at ρ hρ ⊢; change (ρ ≫ f) ≫ _ = 𝟙 (𝟙_ C)
    rw [Category.assoc, (isFirstOrderCausal_iff f).mp hf, hρ]⟩

/-- Whenever states separate effects on `A`, `firstOrder A` is a causal object in `Caus k C`. -/
theorem isCausalObj_firstOrder (A : C)
    (hSep : ∀ e₁ e₂ : A ⟶ 𝟙_ C, (∀ ρ : 𝟙_ C ⟶ A, ρ ≫ e₁ = ρ ≫ e₂) → e₁ = e₂) :
    IsCausalObj (firstOrder (k := k) A) := by
  rw [isCausalObj_iff]; refine ⟨{ default := firstOrderDiscard (k := k) A, uniq := fun e ↦ ?_ }⟩
  ext; let eC : A ⟶ 𝟙_ C := (firstOrderEffectEquiv (k := k) A e).1
  have heC := (firstOrderEffectEquiv (k := k) A e).2
  change eC = discard (k := k) A; apply hSep; intro ρ
  obtain ⟨r, hr⟩ := unit_hom_eq_smul (k := k) (ρ ≫ discard (k := k) A)
  by_cases hr0 : r = 0
  · rw [hr0, zero_smul] at hr; let u : 𝟙_ C ⟶ A := homVal (firstOrderUniformState (k := k) A)
    have hu : u ≫ discard (k := k) A = 𝟙 (𝟙_ C) :=
      ((firstOrderStateEquiv (k := k) A) (firstOrderUniformState (k := k) A)).2
    have hsum : (u + ρ) ≫ eC = 𝟙 (𝟙_ C) := heC _ (by rw [Preadditive.add_comp, hu, hr, add_zero])
    rw [Preadditive.add_comp, heC u hu] at hsum
    exact (by simpa using congrArg (-𝟙 (𝟙_ C) + ·) hsum : ρ ≫ eC = 0).trans hr.symm
  · have he : (r⁻¹ • ρ) ≫ eC = 𝟙 (𝟙_ C) := heC _ (by
      rw [Linear.smul_comp, hr, smul_smul, inv_mul_cancel₀ hr0, one_smul])
    rw [Linear.smul_comp] at he
    rw [show ρ ≫ eC = (r * r⁻¹) • (ρ ≫ eC) by rw [mul_inv_cancel₀ hr0, one_smul],
      mul_smul, he, ← hr]
end Caus

section Theorem3AndAppendixF
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PrecausalCategory k C]

variable (k C) in
/-- Canonical `HigherOrderProcessTheory` structure on `Caus k C`. -/
noncomputable def causHOPT : HigherOrderProcessTheory (Caus k C) :=
  HigherOrderProcessTheory.ofMonoidalClosed

/-- `Caus k C` is deterministic: `𝟙 (𝟙_ (Caus k C))` is its unique scalar. -/
theorem caus_isDeterministic : IsDeterministic (Caus k C) := by
  rw [isDeterministic_iff]; refine ⟨{ default := 𝟙 (𝟙_ (Caus k C)), uniq := fun f ↦ ?_ }⟩; ext
  have hf : 𝟙 (𝟙_ C) ≫ f.hom = 𝟙 (𝟙_ C) := Set.mem_singleton_iff.mp (f.maps_states (𝟙 (𝟙_ C)) rfl)
  change (f.hom : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 (𝟙_ C); rwa [Category.id_comp] at hf

/-- `Caus k C` is `*`-autonomous with global dualising object `𝟙_ (Caus k C)`. -/
theorem caus_isStarAutonomous : IsStarAutonomous (Caus k C) := by
  rw [isStarAutonomous_iff]; intro X
  have : IsIso (TauCeti.doubleDualMap X.carrier) :=
    (isStarAutonomous_iff C).mp (PrecausalCategory.isStarAutonomous k) X.carrier
  have hdHom : (Caus.homVal (TauCeti.doubleDualMap X) :
      X.carrier ⟶ ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)) = TauCeti.doubleDualMap X.carrier := by
    let g : ((X ⟶[Caus k C] 𝟙_ (Caus k C)) ⊗ X) ⟶ 𝟙_ (Caus k C) :=
      (β_ (X ⟶[Caus k C] 𝟙_ (Caus k C)) X).hom ≫ (ihom.ev X).app (𝟙_ (Caus k C))
    have hdX : TauCeti.doubleDualMap X = MonoidalClosed.curry g := by
      rw [← MonoidalClosed.curry_uncurry (TauCeti.doubleDualMap X), TauCeti.uncurry_doubleDualMap]
    have hgHom : (Caus.homVal g : ((X.carrier ⟶[C] 𝟙_ C) ⊗ X.carrier) ⟶ 𝟙_ C) =
        (β_ (X.carrier ⟶[C] 𝟙_ C) X.carrier).hom ≫ (ihom.ev X.carrier).app (𝟙_ C) :=
      congrArg ((β_ (X.carrier ⟶[C] 𝟙_ C) X.carrier).hom ≫ ·)
        (MonoidalClosed.uncurry_id_eq_ev X.carrier (𝟙_ C))
    have hCur : (Caus.homVal (MonoidalClosed.curry g) :
        X.carrier ⟶ ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)) =
        (ihom.coev (X.carrier ⟶[C] 𝟙_ C)).app X.carrier ≫ (ihom (X.carrier ⟶[C] 𝟙_ C)).map
          ((β_ (X.carrier ⟶[C] 𝟙_ C) X.carrier).hom ≫ (ihom.ev X.carrier).app (𝟙_ C)) := by
      rw [MonoidalClosed.curry_eq g]
      exact congrArg₂ CategoryStruct.comp
        (MonoidalClosed.curry_id_eq_coev (X.carrier ⟶[C] 𝟙_ C) X.carrier)
        (congrArg (ihom (X.carrier ⟶[C] 𝟙_ C)).map hgHom)
    rw [congrArg Caus.homVal hdX, hCur, ← MonoidalClosed.curry_eq,
      ← TauCeti.uncurry_doubleDualMap, MonoidalClosed.curry_uncurry]
  let dInvC : ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) ⟶ X.carrier := inv (TauCeti.doubleDualMap X.carrier)
  have hdInv_maps : ∀ Φ ∈ ((X ⟶[Caus k C] 𝟙_ (Caus k C)) ⟶[Caus k C] 𝟙_ (Caus k C)).states,
      Φ ≫ dInvC ∈ X.states := by
    intro Φ hΦ; let ΦC : 𝟙_ C ⟶ ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) := Φ
    have hΦ' : ∀ s ∈ (X ⟶[Caus k C] 𝟙_ (Caus k C)).states,
        (λ_ (𝟙_ C)).inv ≫ (ΦC ⊗ₘ s) ≫ csmcEps (X.carrier ⟶[C] 𝟙_ C) (𝟙_ C) ∈ {𝟙 (𝟙_ C)} := hΦ
    rw [← X.isClosed, mem_biDualStates_iff]; intro π hπ
    let sπ : 𝟙_ C ⟶ (X.carrier ⟶[C] 𝟙_ C) := MonoidalClosed.curry' π
    have hsπ : sπ ∈ (X ⟶[Caus k C] 𝟙_ (Caus k C)).states := fun ρ hρ ↦ by
      change (λ_ (𝟙_ C)).inv ≫ (sπ ⊗ₘ ρ) ≫ csmcEps X.carrier (𝟙_ C) ∈ {𝟙 (𝟙_ C)}
      rw [Set.mem_singleton_iff, curry'_eval]; exact hπ ρ hρ
    have hPair : (λ_ (𝟙_ C)).inv ≫ (((ΦC ≫ dInvC) ≫ TauCeti.doubleDualMap X.carrier) ⊗ₘ sπ) ≫
        csmcEps (X.carrier ⟶[C] 𝟙_ C) (𝟙_ C) = (ΦC ≫ dInvC) ≫ π := by
      rw [csmcEps_def, ← Category.assoc _ (β_ _ _).hom, braiding_naturality,
        Category.assoc (β_ (𝟙_ C) (𝟙_ C)).hom, ← Category.assoc (λ_ (𝟙_ C)).inv,
        leftUnitor_inv_braiding_unit, ← tensorHom_whiskerLeft, Category.assoc, Category.assoc,
        TauCeti.whiskerLeft_doubleDualMap_comp_ev, ← csmcEps_def, curry'_eval, ← Category.assoc]
    change (ΦC ≫ dInvC) ≫ π = 𝟙 (𝟙_ C)
    rw [← hPair, ← show ΦC = (ΦC ≫ dInvC) ≫ TauCeti.doubleDualMap X.carrier by simp [dInvC]]
    exact Set.mem_singleton_iff.mp (hΦ' sπ hsπ)
  refine ⟨⟨Caus.homMk dInvC hdInv_maps, ?_, ?_⟩⟩
  · ext; change (Caus.homVal (TauCeti.doubleDualMap X) :
      X.carrier ⟶ ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)) ≫ dInvC = 𝟙 X.carrier
    rw [hdHom]; exact IsIso.hom_inv_id (TauCeti.doubleDualMap X.carrier)
  · ext; change dInvC ≫ (Caus.homVal (TauCeti.doubleDualMap X) :
      X.carrier ⟶ ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)) = 𝟙 ((X.carrier ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)
    rw [hdHom]; exact IsIso.inv_hom_id (TauCeti.doubleDualMap X.carrier)

theorem caus_hasInjectiveDualisation : HasInjectiveDualisation (Caus k C) :=
  hasInjectiveDualisation_of_isStarAutonomous caus_isStarAutonomous
theorem caus_isDoubleDualEquiv (X : Caus k C) : IsDoubleDualEquiv X := by
  rw [isDoubleDualEquiv_iff]; exact (isStarAutonomous_iff (Caus k C)).mp caus_isStarAutonomous X
theorem caus_preservesDoubleDualEquiv_tensor :
    PreservesDoubleDualEquiv (fun X Y : Caus k C ↦ X ⊗ Y) := by
  rw [preservesDoubleDualEquiv_iff]; intro X Y _ _; exact caus_isDoubleDualEquiv (X ⊗ Y)

/-- **Appendix F (`figs/tdof0.tikz`)**: Every state of a single-state object `Y : Caus k C` equals
`α • coDiscard Y.carrier` for some nonzero `α : k`. -/
theorem Caus.singleState_eq_smul_coDiscard (Y : Caus k C)
    (hY : Nonempty (Unique (𝟙_ (Caus k C) ⟶ Y))) :
    ∃ α : k, α ≠ 0 ∧ α • coDiscard (k := k) Y.carrier ∈ Y.states ∧
      ∀ σ ∈ Y.states, σ = α • coDiscard (k := k) Y.carrier := by
  obtain ⟨uY⟩ := hY; obtain ⟨α, hα, hα_mem⟩ := Y.isFlat.1; refine ⟨α, hα, hα_mem, fun σ hσ ↦ ?_⟩
  simpa using congrArg Caus.homVal (@Subsingleton.elim _ (@Unique.instSubsingleton _ uY)
    ((Caus.stateEquiv Y).symm ⟨σ, hσ⟩) ((Caus.stateEquiv Y).symm ⟨_, hα_mem⟩))

/-- **Appendix F (`figs/tdof2.tikz`–`figs/tdof3.tikz`)**: Every first-order causal
`Ψ : X.carrier ⟶ (Y.carrier ⟶[C] 𝟙_ C)` induces an effect in `dualEffects (Caus.prodRaw X Y)`. -/
theorem caus_causal_process_mem_dualEffects_prodRaw {X Y : Caus k C} {α μ : k} (hα : α ≠ 0)
    (hY_uniq : ∀ σ ∈ Y.states, σ = α • coDiscard (k := k) Y.carrier)
    (hμ_mem : μ • discard (k := k) X.carrier ∈ dualEffects X.states)
    {Ψ : X.carrier ⟶ (Y.carrier ⟶[C] 𝟙_ C)} (hΨ : IsFirstOrderCausal k Ψ) :
    (μ * α⁻¹) • ((Ψ ▷ Y.carrier) ≫ csmcEps Y.carrier (𝟙_ C)) ∈ dualEffects (Caus.prodRaw X Y) := by
  rintro _ ⟨ρX, hρX, σY, hσY, rfl⟩
  rw [hY_uniq σY hσY, tensorHom_smul, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp,
    smul_smul, inv_mul_cancel_right₀ hα μ,
    show ((λ_ (𝟙_ C)).inv ≫ (ρX ⊗ₘ coDiscard (k := k) Y.carrier)) ≫
        ((Ψ ▷ Y.carrier) ≫ csmcEps Y.carrier (𝟙_ C)) = ρX ≫ discard (k := k) X.carrier by
      rw [Category.assoc, ← Category.assoc (ρX ⊗ₘ _), tensorHom_whiskerRight,
        ← state_rightUnitor_inv_whiskerLeft_assoc (ρX ≫ Ψ), Category.assoc,
        ← discard_dual (k := k) Y.carrier, (isFirstOrderCausal_iff Ψ).mp hΨ], ← Linear.comp_smul]
  exact hμ_mem ρX hρX

/-- **Appendix F (`figs/tdof4.tikz`)**: In any precausal category, a bipartite state
`u : 𝟙_ C ⟶ A ⊗ B` normalising every first-order causal morphism
`Ψ : A ⟶ (B ⟶[C] 𝟙_ C)` factors as `(λ_ (𝟙_ C)).inv ≫ (ρ₀ ⊗ₘ coDiscard B)`. -/
theorem causal_dual_factor {A B : C} (u : 𝟙_ C ⟶ A ⊗ B)
    (h : ∀ Ψ : A ⟶ (B ⟶[C] 𝟙_ C),
      Ψ ≫ discard (k := k) (B ⟶[C] 𝟙_ C) = discard (k := k) A →
      u ≫ (Ψ ▷ B) ≫ csmcEps B (𝟙_ C) = 𝟙 (𝟙_ C)) :
    ∃ ρ₀ : 𝟙_ C ⟶ A, u = (λ_ (𝟙_ C)).inv ≫ (ρ₀ ⊗ₘ coDiscard (k := k) B) := by
  have hCoDual :
      coDiscard (k := k) (B ⟶[C] 𝟙_ C) ≫ discard (k := k) (B ⟶[C] 𝟙_ C) =
        dimScalar (k := k) B • 𝟙 (𝟙_ C) := by
    rw [coDiscard_ihom_eq_curry', discard_dual, coDiscard_unit, Category.comp_id,
      state_rightUnitor_inv_whiskerLeft_assoc, curry'_eval, coDiscard_comp_discard]
  let Ψ₀ : A ⟶ (B ⟶[C] 𝟙_ C) :=
    (dimScalar (k := k) B)⁻¹ • (discard (k := k) A ≫ coDiscard (k := k) (B ⟶[C] 𝟙_ C))
  have hΨ₀ : Ψ₀ ≫ discard (k := k) (B ⟶[C] 𝟙_ C) = discard (k := k) A := by
    rw [Linear.smul_comp, Category.assoc, hCoDual, Linear.comp_smul, smul_smul,
      inv_mul_cancel₀ (dimScalar_ne_zero (k := k) B), one_smul, Category.comp_id]
  let ρ₀ : 𝟙_ C ⟶ A := (dimScalar (k := k) B)⁻¹ • (u ≫ (A ◁ discard (k := k) B) ≫ (ρ_ A).hom)
  refine ⟨ρ₀, sub_eq_zero.mp (productEffects_separate (k := k) _ fun f e ↦ ?_)⟩
  rw [← cancel_mono (λ_ (𝟙_ C)).hom]
  simp only [Limits.zero_comp, Category.assoc, Preadditive.sub_comp, sub_eq_zero]
  obtain ⟨c', hc'⟩ := unit_hom_eq_smul (k := k) (coDiscard (k := k) B ≫ e)
  let e₀ : B ⟶ 𝟙_ C := e - ((dimScalar (k := k) B)⁻¹ * c') • discard (k := k) B
  have he₀ : coDiscard (k := k) B ≫ e₀ = 0 := by
    rw [Preadditive.comp_sub, Linear.comp_smul, hc', coDiscard_comp_discard, smul_smul,
      mul_right_comm, inv_mul_cancel₀ (dimScalar_ne_zero (k := k) B), one_mul, sub_self]
  let δ : A ⟶ (B ⟶[C] 𝟙_ C) := f ≫ MonoidalClosed.curry' e₀
  have hδ : δ ≫ discard (k := k) (B ⟶[C] 𝟙_ C) = 0 := by
    rw [discard_dual, Category.assoc, state_rightUnitor_inv_whiskerLeft_assoc,
      curry'_eval, he₀, Limits.comp_zero]
  have hΨδ : (Ψ₀ + δ) ≫ discard (k := k) (B ⟶[C] 𝟙_ C) = discard (k := k) A := by
    rw [Preadditive.add_comp, hΨ₀, hδ, add_zero]
  have hDiff : u ≫ (δ ▷ B) ≫ csmcEps B (𝟙_ C) = 0 := by
    have h1 := h (Ψ₀ + δ) hΨδ
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      h Ψ₀ hΨ₀] at h1
    simpa using congrArg (-𝟙 (𝟙_ C) + ·) h1
  have hδEval : (δ ▷ B) ≫ csmcEps B (𝟙_ C) = (f ⊗ₘ e₀) ≫ (λ_ (𝟙_ C)).hom := by
    have hSpec : (MonoidalClosed.curry' e₀ ▷ B) ≫ csmcEps B (𝟙_ C) = (λ_ B).hom ≫ e₀ := by
      have h0 := (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState_spec e₀
      rwa [HigherOrderProcessTheory.ofMonoidalClosed_staticState,
        HigherOrderProcessTheory.ofMonoidalClosed_eps, ← csmcEps_def] at h0
    rw [comp_whiskerRight_assoc, hSpec, ← leftUnitor_naturality, tensorHom_def_assoc]
  have hfSub :
      f ⊗ₘ e₀ = f ⊗ₘ e - ((dimScalar (k := k) B)⁻¹ * c') • (f ⊗ₘ discard (k := k) B) := by
    rw [eq_sub_iff_add_eq, tensorHom_def, tensorHom_def, tensorHom_def, ← Linear.comp_smul,
      ← MonoidalLinear.whiskerLeft_smul, ← Preadditive.comp_add,
      ← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel]
  rw [hδEval, hfSub, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, sub_eq_zero] at hDiff
  have hRhs :
      ((λ_ (𝟙_ C)).inv ≫ (ρ₀ ⊗ₘ coDiscard (k := k) B)) ≫ (f ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom =
        ((dimScalar (k := k) B)⁻¹ * c') • (u ≫ (f ⊗ₘ discard (k := k) B) ≫ (λ_ (𝟙_ C)).hom) := by
    rw [Category.assoc, ← Category.assoc (ρ₀ ⊗ₘ _), tensorHom_comp_tensorHom, hc', tensorHom_smul,
      Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, tensorHom_id, unitors_equal,
      rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, ← rightUnitor_naturality,
      ← unitors_equal, tensorHom_def'_assoc, smul_smul, mul_comm c']
  simpa only [Category.assoc] using hDiff.trans hRhs.symm

/-- **Theorem 3 & Appendix F (`figs/tdof0.tikz`–`figs/tdof4.tikz`)**: Every higher-order causal
category `Caus k C` has no correlations with single-state objects. -/
theorem caus_hasNoCorrelationsWithSingleState : HasNoCorrelationsWithSingleState (Caus k C) := by
  rw [hasNoCorrelationsWithSingleState_iff]; intro X Y hY w
  obtain ⟨α, hα, hα_mem, hY_uniq⟩ := Caus.singleState_eq_smul_coDiscard Y hY
  obtain ⟨μ, hμ, hμ_mem⟩ := X.isFlat.2
  have hw_bidual : Caus.homVal w ∈ biDualStates (Caus.prodRaw X Y) :=
    ((Caus.stateEquiv (X ⊗ Y)) w).2
  obtain ⟨ρ₀, hρ₀⟩ := causal_dual_factor (k := k) ((μ * α⁻¹) • Caus.homVal w) fun Ψ hΨ ↦ by
    rw [Linear.smul_comp, ← Linear.comp_smul]
    exact hw_bidual _ (caus_causal_process_mem_dualEffects_prodRaw hα hY_uniq hμ_mem hΨ)
  let ρ' : 𝟙_ C ⟶ X.carrier := μ⁻¹ • ρ₀
  let πYC : 𝟙_ C ⟶ Y.carrier := α • coDiscard (k := k) Y.carrier
  have hw_decomp : (Caus.homVal w : 𝟙_ C ⟶ X.carrier ⊗ Y.carrier) =
      (λ_ (𝟙_ C)).inv ≫ (ρ' ⊗ₘ πYC) := by
    rw [show (Caus.homVal w : 𝟙_ C ⟶ X.carrier ⊗ Y.carrier) =
        (α * μ⁻¹) • ((μ * α⁻¹) • Caus.homVal w) by
      rw [← mul_smul, mul_assoc, inv_mul_cancel_left₀ hμ α⁻¹, mul_inv_cancel₀ hα, one_smul], hρ₀]
    simp only [ρ', πYC, smul_tensorHom, tensorHom_smul, Linear.comp_smul, smul_smul]
  obtain ⟨ν, _, hν_mem⟩ := Y.isFlat.2
  let eYC : Y.carrier ⟶ 𝟙_ C := ν • discard (k := k) Y.carrier
  let projX : 𝟙_ (Caus k C) ⟶ X := w ≫ (X ◁ Caus.homMk eYC fun σ hσ ↦ hν_mem σ hσ) ≫ (ρ_ X).hom
  have hprojX : (Caus.homVal projX : 𝟙_ C ⟶ X.carrier) = ρ' := by
    change Caus.homVal w ≫ (X.carrier ◁ eYC) ≫ (ρ_ X.carrier).hom = ρ'
    rw [hw_decomp, Category.assoc, ← Category.assoc (ρ' ⊗ₘ _), tensorHom_whiskerLeft,
      hν_mem _ hα_mem, tensorHom_id, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  refine ⟨projX, (Caus.stateEquiv Y).symm ⟨πYC, hα_mem⟩, ?_⟩; ext
  change (Caus.homVal w : 𝟙_ C ⟶ X.carrier ⊗ Y.carrier) =
    (λ_ (𝟙_ C)).inv ≫ (Caus.homVal projX ⊗ₘ πYC)
  rw [hprojX, hw_decomp]

/-- **Section 4.2, Theorem 3**: Every higher-order causal category `Caus k C` is a deterministic,
`*`-autonomous higher-order process theory with no correlations with single-state objects. -/
theorem caus_hopt_and_noCorrelations :
    Nonempty (HigherOrderProcessTheory (Caus k C)) ∧ IsDeterministic (Caus k C) ∧
      IsStarAutonomous (Caus k C) ∧ HasNoCorrelationsWithSingleState (Caus k C) :=
  ⟨⟨causHOPT k C⟩, caus_isDeterministic, caus_isStarAutonomous,
    caus_hasNoCorrelationsWithSingleState⟩

end Theorem3AndAppendixF
end Papers.arxiv_2107_14581
