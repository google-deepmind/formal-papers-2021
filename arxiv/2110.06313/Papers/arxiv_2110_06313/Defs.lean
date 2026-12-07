module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_06313.NodeTree
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

/-!
# Filesystem Commands, Command Sequences, Semantics, and Consequence

This module formalizes Sections 2.3–2.5 (``) of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`), building on `Papers.arxiv_2110_06313.NodeTree`:
1. **Commands and categories**: triplets `⟨n, t, x⟩`, categories (structural, transient, up,
   down), and single-command execution `Command.apply`.
2. **Command sequences and semantics**: left-to-right execution on `CommandSeq` (`FreeMonoid`) and
   `CommandWord` (`WithZero` adjoining the breaking command `0` for `ε`), semantic extension `⊑`,
   equivalence `≡`, non-breaking sequences, semantic consequence `⊨`, and refluence.
3. **Properties of semantic consequence**: all parts of Proposition ``, proving
   part (d) under `[Finite N]` and part (f) for nonempty `Δ` (both unconditional statements fail
   at the missing boundaries; see `Papers/arxiv_2110_06313/Errata.lean`).

## Main declarations

* `Command`, `Command.IsStructural`, `Command.IsTransient`, `Command.IsUp`, `Command.IsDown`,
  `Command.apply`, `CommandSeq`, `CommandWord`, `evalSeq`, `evalWord`.
* `SemExtends`, `SemEquiv`, `NonBreaking`, `Models`, `ModelsSet`, `Refluent`.
* `models_of_mem`, `models_mono`, `models_trans`, `models_of_finite_subset`,
  `models_iff_exists_finite_subset`, `models_mul_left`, `models_precondition`.

## Source correspondence

* Section 2.3–2.5 (Filesystem commands, categories, sequences): `Command`, `Command.apply`,
  `Command.IsStructural`, `Command.IsTransient`, `Command.IsUp`, `Command.IsDown`, `CommandSeq`,
  `CommandWord`, `evalSeq`, `evalWord`, `SemExtends`, `SemEquiv`, `NonBreaking`, `Models`,
  `Refluent`.
* Proposition ``: `models_of_mem`, `models_mono`, `models_trans`,
  `models_of_finite_subset`, `models_iff_exists_finite_subset`, `models_mul_left`,
  `models_precondition`.

## Formalization Notes

1. Proposition ``(d) claims compactness of `Δ ⊨ α` without assuming `N` is
   finite; we prove the unconditional backward implication (`models_of_finite_subset`) and the full
   equivalence under `[Finite N]` (`models_iff_exists_finite_subset`).
2. Proposition ``(f) requires `Δ.Nonempty` (otherwise `∅ ⊨ λ` while
   `∅ ⊭ γλ`). See `Papers.arxiv_2110_06313.Errata` for compiling counterexamples.
-/

namespace Papers.arxiv_2110_06313

section ExposedData

@[expose] public section

universe u v w z

/-- A filesystem command `⟨n, t, x⟩` acting at node `n` with precondition type `t` and
replacement value `x`. -/
@[ext]
structure Command (N : Type u) (D : Type v) (F : Type w) (E : Type z) :
    Type (max u v w z) where
  /-- Target node of the command. -/
  node : N
  /-- Required type at `node` prior to execution. -/
  inType : ValueType
  /-- Replacement value written at `node`. -/
  outVal : FsValue D F E
  deriving DecidableEq

/-- Finite command sequences `Ω*` modeled as the free monoid over `Command N D F E`. -/
abbrev CommandSeq (N : Type u) (D : Type v) (F : Type w) (E : Type z) :=
  FreeMonoid (Command N D F E)

/-- Command sequences extended with the absorbing breaking command `ε` (`0` in `WithZero`). -/
abbrev CommandWord (N : Type u) (D : Type v) (F : Type w) (E : Type z) :=
  WithZero (CommandSeq N D F E)

end

end ExposedData

public section

universe u v w z

section CommandsAndSemantics

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Output type `tp(x)` of a command `⟨n, t, x⟩`. -/
def Command.outType (σ : Command N D F E) : ValueType :=
  σ.outVal.tp

@[simp]
theorem Command.outType_def (σ : Command N D F E) :
    σ.outType = σ.outVal.tp := by
  unfold Command.outType; rfl

/-- Type signature `tp(σ) = (n, t, tp(x))` of a command `σ = ⟨n, t, x⟩`. -/
def Command.cmdType (σ : Command N D F E) : N × ValueType × ValueType :=
  (σ.node, σ.inType, σ.outType)

@[simp]
theorem Command.cmdType_def (σ : Command N D F E) :
    σ.cmdType = (σ.node, σ.inType, σ.outType) := by
  unfold Command.cmdType; rfl

/-- A command is structural if it changes the value type (`inType ≠ outType`). -/
def Command.IsStructural (σ : Command N D F E) : Prop :=
  σ.inType ≠ σ.outType

theorem Command.isStructural_def (σ : Command N D F E) :
    σ.IsStructural = (σ.inType ≠ σ.outType) := by
  unfold Command.IsStructural; rfl

@[simp]
theorem Command.isStructural_iff {σ : Command N D F E} :
    σ.IsStructural ↔ σ.inType ≠ σ.outType := by
  unfold Command.IsStructural; rfl

/-- A command is transient if it retains the value type (`inType = outType`). -/
def Command.IsTransient (σ : Command N D F E) : Prop :=
  σ.inType = σ.outType

theorem Command.isTransient_def (σ : Command N D F E) :
    σ.IsTransient = (σ.inType = σ.outType) := by
  unfold Command.IsTransient; rfl

@[simp]
theorem Command.isTransient_iff {σ : Command N D F E} :
    σ.IsTransient ↔ σ.inType = σ.outType := by
  unfold Command.IsTransient; rfl

/-- An up command strictly upgrades the value type (`E → F`, `E → D`, or `F → D`). -/
def Command.IsUp (σ : Command N D F E) : Prop :=
  σ.inType < σ.outType

theorem Command.isUp_def (σ : Command N D F E) :
    σ.IsUp = (σ.inType < σ.outType) := by
  unfold Command.IsUp; rfl

@[simp]
theorem Command.isUp_iff {σ : Command N D F E} :
    σ.IsUp ↔ σ.inType < σ.outType := by
  unfold Command.IsUp; rfl

/-- A down command strictly downgrades the value type (`D → F`, `D → E`, or `F → E`). -/
def Command.IsDown (σ : Command N D F E) : Prop :=
  σ.outType < σ.inType

theorem Command.isDown_def (σ : Command N D F E) :
    σ.IsDown = (σ.outType < σ.inType) := by
  unfold Command.IsDown; rfl

@[simp]
theorem Command.isDown_iff {σ : Command N D F E} :
    σ.IsDown ↔ σ.outType < σ.inType := by
  unfold Command.IsDown; rfl

theorem Command.isStructural_iff_isUp_or_isDown {σ : Command N D F E} :
    σ.IsStructural ↔ σ.IsUp ∨ σ.IsDown := by
  simp only [Command.isStructural_iff, Command.isUp_iff, Command.isDown_iff]
  exact ne_iff_lt_or_gt

theorem Command.not_isUp_and_isDown (σ : Command N D F E) :
    ¬ (σ.IsUp ∧ σ.IsDown) :=
  fun h ↦ lt_asymm h.1 h.2

/-- Apply a single command `σ` to filesystem `Φ`, returning `none` (`⊥`) if the precondition
fails or the update breaks the tree property. -/
noncomputable def Command.apply (T : NodeStructure N) (σ : Command N D F E)
    (Φ : Filesystem T D F E) : Option (Filesystem T D F E) := by
  classical
  exact if h : (Φ σ.node).tp = σ.inType ∧ T.IsTree (Function.update Φ σ.node σ.outVal) then
    some (Φ.update σ.node σ.outVal h.2)
  else
    none

theorem Command.apply_eq_some_iff {T : NodeStructure N} {σ : Command N D F E}
    {Φ ψ : Filesystem T D F E} :
    σ.apply T Φ = some ψ ↔
      (Φ σ.node).tp = σ.inType ∧
      (let _ := Classical.decEq N
       T.IsTree (Function.update Φ σ.node σ.outVal)) ∧
      ψ σ.node = σ.outVal ∧
      (∀ m, m ≠ σ.node → ψ m = Φ m) := by
  classical
  unfold Command.apply
  split_ifs with h
  · constructor
    · intro heq
      obtain rfl := Option.some.inj heq
      refine ⟨h.1, h.2, by simp, fun m hm ↦ by simp [hm]⟩
    · rintro ⟨_, _, hself, hother⟩
      congr 1
      ext m
      by_cases hm : m = σ.node
      · subst hm; simp [hself]
      · simp [hm, hother m hm]
  · constructor
    · intro hc; cases hc
    · rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ h

theorem Command.apply_ne_none_iff {T : NodeStructure N} {σ : Command N D F E}
    {Φ : Filesystem T D F E} :
    σ.apply T Φ ≠ none ↔
      (Φ σ.node).tp = σ.inType ∧
      (let _ := Classical.decEq N
       T.IsTree (Function.update Φ σ.node σ.outVal)) := by
  classical
  unfold Command.apply
  split_ifs with h <;> simp [h]

theorem Command.apply_eq_none_iff {T : NodeStructure N} {σ : Command N D F E}
    {Φ : Filesystem T D F E} :
    σ.apply T Φ = none ↔
      ¬ ((Φ σ.node).tp = σ.inType ∧
         (let _ := Classical.decEq N
          T.IsTree (Function.update Φ σ.node σ.outVal))) := by
  rw [← not_not (a := σ.apply T Φ = none), ← ne_eq, Command.apply_ne_none_iff]

theorem Command.apply_val_self {T : NodeStructure N} {σ : Command N D F E}
    {Φ ψ : Filesystem T D F E} (h : σ.apply T Φ = some ψ) :
    ψ σ.node = σ.outVal :=
  (Command.apply_eq_some_iff.mp h).2.2.1

theorem Command.apply_val_of_ne {T : NodeStructure N} {σ : Command N D F E}
    {Φ ψ : Filesystem T D F E} (h : σ.apply T Φ = some ψ) {m : N} (hm : m ≠ σ.node) :
    ψ m = Φ m :=
  (Command.apply_eq_some_iff.mp h).2.2.2 m hm

/-- Left-to-right execution of a finite command sequence `α : CommandSeq N D F E` on `Φ`. -/
noncomputable def evalSeq (T : NodeStructure N) (α : CommandSeq N D F E)
    (Φ : Filesystem T D F E) : Option (Filesystem T D F E) :=
  α.toList.foldlM (fun ψ σ ↦ σ.apply T ψ) Φ

@[simp]
theorem evalSeq_one (T : NodeStructure N) (Φ : Filesystem T D F E) :
    evalSeq T 1 Φ = some Φ := by
  simp [evalSeq]

@[simp]
theorem evalSeq_of (T : NodeStructure N) (σ : Command N D F E) (Φ : Filesystem T D F E) :
    evalSeq T (FreeMonoid.of σ) Φ = σ.apply T Φ := by
  simp [evalSeq]

theorem evalSeq_mul (T : NodeStructure N) (α β : CommandSeq N D F E) (Φ : Filesystem T D F E) :
    evalSeq T (α * β) Φ = (evalSeq T α Φ).bind (evalSeq T β) := by
  unfold evalSeq
  simp only [FreeMonoid.toList_mul, List.foldlM_append]
  rfl

@[simp]
theorem evalSeq_ofList (T : NodeStructure N) (l : List (Command N D F E))
    (Φ : Filesystem T D F E) :
    evalSeq T (FreeMonoid.ofList l) Φ = l.foldlM (fun ψ σ ↦ σ.apply T ψ) Φ := by
  simp [evalSeq]

theorem evalSeq_of_mul (T : NodeStructure N) (σ : Command N D F E) (α : CommandSeq N D F E)
    (Φ : Filesystem T D F E) :
    evalSeq T (FreeMonoid.of σ * α) Φ = (σ.apply T Φ).bind (evalSeq T α) := by
  rw [evalSeq_mul, evalSeq_of]

theorem evalSeq_mul_of (T : NodeStructure N) (α : CommandSeq N D F E) (σ : Command N D F E)
    (Φ : Filesystem T D F E) :
    evalSeq T (α * FreeMonoid.of σ) Φ = (evalSeq T α Φ).bind (σ.apply T) := by
  rw [evalSeq_mul]
  exact congrArg ((evalSeq T α Φ).bind) (funext (evalSeq_of T σ))

/-- Execution of an extended command word `w : CommandWord N D F E` (mapping `0` / `ε` to
`none`). -/
noncomputable def evalWord (T : NodeStructure N) (w : CommandWord N D F E)
    (Φ : Filesystem T D F E) : Option (Filesystem T D F E) :=
  match w with
  | 0 => none
  | (α : CommandSeq N D F E) => evalSeq T α Φ

@[simp]
theorem evalWord_zero (T : NodeStructure N) (Φ : Filesystem T D F E) :
    evalWord T 0 Φ = none := by
  unfold evalWord; rfl

@[simp]
theorem evalWord_one (T : NodeStructure N) (Φ : Filesystem T D F E) :
    evalWord T 1 Φ = some Φ := by
  change evalSeq T 1 Φ = some Φ
  exact evalSeq_one T Φ

@[simp]
theorem evalWord_coe (T : NodeStructure N) (α : CommandSeq N D F E) (Φ : Filesystem T D F E) :
    evalWord T (α : CommandWord N D F E) Φ = evalSeq T α Φ := by
  unfold evalWord; rfl

theorem evalWord_mul (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E)
    (Φ : Filesystem T D F E) :
    evalWord T (w₁ * w₂) Φ = (evalWord T w₁ Φ).bind (evalWord T w₂) := by
  induction w₁ using WithZero.recZeroCoe with
  | zero =>
    rw [zero_mul, evalWord_zero]
    rfl
  | coe α =>
    induction w₂ using WithZero.recZeroCoe with
    | zero =>
      rw [mul_zero, evalWord_zero, evalWord_coe]
      cases evalSeq T α Φ <;> rfl
    | coe β =>
      rw [← WithZero.coe_mul, evalWord_coe, evalWord_coe, evalSeq_mul]
      rfl

/-- Semantic extension `w₁ ⊑ w₂`: `w₂` agrees with `w₁` on every filesystem that `w₁` does not
break. -/
def SemExtends (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) : Prop :=
  ∀ Φ : Filesystem T D F E, evalWord T w₁ Φ ≠ none → evalWord T w₁ Φ = evalWord T w₂ Φ

theorem semExtends_def (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    SemExtends T w₁ w₂ =
      (∀ Φ : Filesystem T D F E, evalWord T w₁ Φ ≠ none → evalWord T w₁ Φ = evalWord T w₂ Φ) := by
  unfold SemExtends; rfl

theorem SemExtends.refl (T : NodeStructure N) (w : CommandWord N D F E) :
    SemExtends T w w :=
  fun _ _ ↦ rfl

theorem SemExtends.trans {T : NodeStructure N} {w₁ w₂ w₃ : CommandWord N D F E}
    (h₁₂ : SemExtends T w₁ w₂) (h₂₃ : SemExtends T w₂ w₃) :
    SemExtends T w₁ w₃ := by
  intro Φ hΦ
  have eq₁ := h₁₂ Φ hΦ
  have hΦ₂ : evalWord T w₂ Φ ≠ none := eq₁ ▸ hΦ
  exact eq₁.trans (h₂₃ Φ hΦ₂)

theorem SemExtends.zero_left (T : NodeStructure N) (w : CommandWord N D F E) :
    SemExtends T 0 w := by
  intro Φ h
  rw [evalWord_zero] at h
  exact absurd rfl h

/-- Semantic equivalence `w₁ ≡ w₂`: `w₁` and `w₂` produce identical results on all
filesystems. -/
def SemEquiv (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) : Prop :=
  ∀ Φ : Filesystem T D F E, evalWord T w₁ Φ = evalWord T w₂ Φ

theorem semEquiv_def (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    SemEquiv T w₁ w₂ = (∀ Φ : Filesystem T D F E, evalWord T w₁ Φ = evalWord T w₂ Φ) := by
  unfold SemEquiv; rfl

theorem semEquiv_iff_semExtends (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    SemEquiv T w₁ w₂ ↔ SemExtends T w₁ w₂ ∧ SemExtends T w₂ w₁ := by
  constructor
  · intro h
    exact ⟨fun Φ _ ↦ h Φ, fun Φ _ ↦ (h Φ).symm⟩
  · rintro ⟨h₁₂, h₂₁⟩ Φ
    by_cases h1 : evalWord T w₁ Φ = none
    · by_cases h2 : evalWord T w₂ Φ = none
      · rw [h1, h2]
      · exact (h₂₁ Φ h2).symm
    · exact h₁₂ Φ h1

theorem SemEquiv.refl (T : NodeStructure N) (w : CommandWord N D F E) :
    SemEquiv T w w :=
  fun _ ↦ rfl

theorem SemEquiv.symm {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : SemEquiv T w₁ w₂) : SemEquiv T w₂ w₁ :=
  fun Φ ↦ (h Φ).symm

theorem SemEquiv.trans {T : NodeStructure N} {w₁ w₂ w₃ : CommandWord N D F E}
    (h₁₂ : SemEquiv T w₁ w₂) (h₂₃ : SemEquiv T w₂ w₃) : SemEquiv T w₁ w₃ :=
  fun Φ ↦ (h₁₂ Φ).trans (h₂₃ Φ)

theorem SemEquiv.mul_congr {T : NodeStructure N} {u₁ u₂ v₁ v₂ : CommandWord N D F E}
    (hu : SemEquiv T u₁ u₂) (hv : SemEquiv T v₁ v₂) :
    SemEquiv T (u₁ * v₁) (u₂ * v₂) := by
  intro Φ
  rw [evalWord_mul, evalWord_mul, hu Φ]
  cases evalWord T u₂ Φ with
  | none => rfl
  | some ψ => exact hv ψ

theorem SemExtends.mul_congr {T : NodeStructure N} {u₁ u₂ v₁ v₂ : CommandWord N D F E}
    (hu : SemExtends T u₁ u₂) (hv : SemExtends T v₁ v₂) :
    SemExtends T (u₁ * v₁) (u₂ * v₂) := by
  intro Φ hΦ
  rw [evalWord_mul] at hΦ
  have hu₁ : evalWord T u₁ Φ ≠ none := by
    intro hnone
    rw [hnone] at hΦ
    exact hΦ rfl
  obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.mp hu₁
  have hv₁ : evalWord T v₁ ψ ≠ none := by
    rw [hψ] at hΦ
    exact hΦ
  have hψ₂ : evalWord T u₂ Φ = some ψ := (hu Φ hu₁).symm.trans hψ
  rw [evalWord_mul, evalWord_mul, hψ, hψ₂]
  exact hv ψ hv₁

/-- A command word `w` is non-breaking if it is not semantically equivalent to `0` (`ε`),
i.e., it succeeds on at least one filesystem. -/
def NonBreaking (T : NodeStructure N) (w : CommandWord N D F E) : Prop :=
  ¬ SemEquiv T w 0

theorem nonBreaking_def (T : NodeStructure N) (w : CommandWord N D F E) :
    NonBreaking T w = ¬ SemEquiv T w 0 := by
  unfold NonBreaking; rfl

theorem nonBreaking_iff (T : NodeStructure N) (w : CommandWord N D F E) :
    NonBreaking T w ↔ ∃ Φ : Filesystem T D F E, evalWord T w Φ ≠ none := by
  simp only [nonBreaking_def, semEquiv_def, evalWord_zero, not_forall]

/-- Semantic consequence `Δ ⊨ w`: every filesystem not broken by any `δ ∈ Δ` is not broken by
`w`. -/
def Models (T : NodeStructure N) (Δ : Set (CommandWord N D F E))
    (w : CommandWord N D F E) : Prop :=
  ∀ Φ : Filesystem T D F E, (∀ δ ∈ Δ, evalWord T δ Φ ≠ none) → evalWord T w Φ ≠ none

theorem models_def (T : NodeStructure N) (Δ : Set (CommandWord N D F E))
    (w : CommandWord N D F E) :
    Models T Δ w =
      (∀ Φ : Filesystem T D F E, (∀ δ ∈ Δ, evalWord T δ Φ ≠ none) → evalWord T w Φ ≠ none) := by
  unfold Models; rfl

/-- Set-level semantic consequence `Δ ⊨ Δ'`. -/
def ModelsSet (T : NodeStructure N) (Δ Δ' : Set (CommandWord N D F E)) : Prop :=
  ∀ δ' ∈ Δ', Models T Δ δ'

theorem modelsSet_def (T : NodeStructure N) (Δ Δ' : Set (CommandWord N D F E)) :
    ModelsSet T Δ Δ' = ∀ δ' ∈ Δ', Models T Δ δ' := by
  unfold ModelsSet; rfl

/-- Two command words are refluent (`{w₁, w₂} ⊭ ε`) when there is a filesystem neither breaks. -/
def Refluent (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) : Prop :=
  ¬ Models T {w₁, w₂} 0

theorem refluent_def (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    Refluent T w₁ w₂ = ¬ Models T {w₁, w₂} 0 := by
  unfold Refluent; rfl

theorem refluent_iff (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    Refluent T w₁ w₂ ↔
      ∃ Φ : Filesystem T D F E, evalWord T w₁ Φ ≠ none ∧ evalWord T w₂ Φ ≠ none := by
  rw [refluent_def, models_def]
  simp only [evalWord_zero, ne_eq, not_true_eq_false, imp_false, not_forall, not_not,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨Φ, fun h1 ↦ hΦ ⟨w₁, Or.inl rfl, h1⟩, fun h2 ↦ hΦ ⟨w₂, Or.inr rfl, h2⟩⟩
  · rintro ⟨Φ, h1, h2⟩
    refine ⟨Φ, ?_⟩
    rintro ⟨δ, rfl | rfl, hδ⟩ <;> contradiction

theorem Refluent.symm {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : Refluent T w₁ w₂) : Refluent T w₂ w₁ := by
  rw [refluent_iff] at h ⊢
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, h2, h1⟩

theorem nonBreaking_iff_not_models_zero (T : NodeStructure N) (w : CommandWord N D F E) :
    NonBreaking T w ↔ ¬ Models T {w} 0 := by
  rw [nonBreaking_iff, models_def]
  simp

theorem semExtends_imp_models {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : SemExtends T w₁ w₂) : Models T {w₁} w₂ := by
  intro Φ hΦ
  have h1 := hΦ w₁ rfl
  rw [← h Φ h1]
  exact h1

end CommandsAndSemantics

section PropModels

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Type-level execution of a single command on a type map `N → ValueType`. -/
private noncomputable def Command.applyTp (T : NodeStructure N) (σ : Command N D F E)
    (τ : N → ValueType) : Option (N → ValueType) := by
  classical
  exact if h : τ σ.node = σ.inType ∧ T.IsTreeTp (Function.update τ σ.node σ.outType) then
    some (Function.update τ σ.node σ.outType)
  else
    none

private noncomputable def evalSeqTp (T : NodeStructure N) (α : CommandSeq N D F E)
    (τ : N → ValueType) : Option (N → ValueType) :=
  α.toList.foldlM (fun ρ σ ↦ σ.applyTp T ρ) τ

private noncomputable def evalWordTp (T : NodeStructure N) (w : CommandWord N D F E)
    (τ : N → ValueType) : Option (N → ValueType) :=
  match w with
  | 0 => none
  | (α : CommandSeq N D F E) => evalSeqTp T α τ

private theorem apply_map_tp (T : NodeStructure N) (σ : Command N D F E)
    (Φ : Filesystem T D F E) :
    (σ.apply T Φ).map (fun ψ n ↦ (ψ n).tp) = σ.applyTp T (fun n ↦ (Φ n).tp) := by
  classical
  have hupdate : (fun n ↦ (Function.update Φ σ.node σ.outVal n).tp) =
      Function.update (fun n ↦ (Φ n).tp) σ.node σ.outType := by
    ext n
    by_cases h : n = σ.node
    · subst h; simp [Function.update_self, Command.outType]
    · simp [Function.update_of_ne h]
  unfold Command.apply Command.applyTp
  have htree : T.IsTree (Function.update Φ σ.node σ.outVal) ↔
      T.IsTreeTp (Function.update (fun n ↦ (Φ n).tp) σ.node σ.outType) := by
    rw [NodeStructure.isTree_iff_isTreeTp, hupdate]
  split_ifs with h1 h2 h2
  · simp only [Option.map_some, Option.some.injEq]
    ext n
    by_cases hn : n = σ.node
    · subst hn; simp [Function.update_self, Command.outType]
    · simp [hn]
  · exact absurd ⟨h1.1, htree.mp h1.2⟩ h2
  · exact absurd ⟨h2.1, htree.mpr h2.2⟩ h1
  · rfl

private theorem evalSeq_map_tp (T : NodeStructure N) (α : CommandSeq N D F E)
    (Φ : Filesystem T D F E) :
    (evalSeq T α Φ).map (fun ψ n ↦ (ψ n).tp) = evalSeqTp T α (fun n ↦ (Φ n).tp) := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one => simp [evalSeqTp]
  | of_mul σ α ih =>
    rw [evalSeq_of_mul]
    have hmul : evalSeqTp T (FreeMonoid.of σ * α) (fun n ↦ (Φ n).tp) =
        (σ.applyTp T (fun n ↦ (Φ n).tp)).bind (evalSeqTp T α) := by
      unfold evalSeqTp
      simp only [FreeMonoid.toList_of_mul, List.foldlM_cons]
      rfl
    rw [hmul, ← apply_map_tp]
    cases hσ : σ.apply T Φ with
    | none => simp
    | some ψ => simp [ih ψ]

private theorem evalWord_ne_none_iff_tp (T : NodeStructure N) (w : CommandWord N D F E)
    (Φ : Filesystem T D F E) :
    evalWord T w Φ ≠ none ↔ evalWordTp T w (fun n ↦ (Φ n).tp) ≠ none := by
  induction w using WithZero.recZeroCoe with
  | zero =>
    simp [evalWord_zero, evalWordTp]
  | coe α =>
    rw [evalWord_coe]
    unfold evalWordTp
    have h := evalSeq_map_tp T α Φ
    cases h1 : evalSeq T α Φ <;> cases h2 : evalSeqTp T α (fun n ↦ (Φ n).tp) <;>
      simp_all

/-- Proposition `` (a): if `α ∈ Δ` then `Δ ⊨ α`. -/
theorem models_of_mem {T : NodeStructure N} {Δ : Set (CommandWord N D F E)}
    {w : CommandWord N D F E} (hw : w ∈ Δ) :
    Models T Δ w :=
  fun _ hΦ ↦ hΦ w hw

/-- Proposition `` (b): monotonicity of `⊨`. -/
theorem models_mono {T : NodeStructure N} {Δ Δ' : Set (CommandWord N D F E)}
    {w : CommandWord N D F E} (h : Models T Δ w) (hsub : Δ ⊆ Δ') :
    Models T Δ' w :=
  fun Φ hΦ ↦ h Φ fun δ hδ ↦ hΦ δ (hsub hδ)

/-- Proposition `` (c): cut / transitivity of `⊨`. -/
theorem models_trans {T : NodeStructure N} {Δ Δ' : Set (CommandWord N D F E)}
    {w : CommandWord N D F E} (h₁ : ModelsSet T Δ Δ') (h₂ : Models T Δ' w) :
    Models T Δ w :=
  fun Φ hΦ ↦ h₂ Φ fun δ' hδ' ↦ h₁ δ' hδ' Φ hΦ

/-- Proposition `` (d), backward direction (unconditional). -/
theorem models_of_finite_subset {T : NodeStructure N} {Δ Δ' : Set (CommandWord N D F E)}
    {w : CommandWord N D F E} (hsub : Δ' ⊆ Δ) (hfin : Δ'.Finite) (h : Models T Δ' w) :
    Models T Δ w :=
  let _ := hfin
  models_mono h hsub

/-- Proposition `` (d), repaired under `[Finite N]`: `Δ ⊨ w` iff `Δ' ⊨ w`
for some finite subset `Δ' ⊆ Δ` (see `Errata` for a counterexample when `N` is infinite). -/
theorem models_iff_exists_finite_subset [Finite N] [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {Δ : Set (CommandWord N D F E)} {w : CommandWord N D F E} :
    Models T Δ w ↔ ∃ Δ' ⊆ Δ, Δ'.Finite ∧ Models T Δ' w := by
  constructor
  · intro h
    classical
    have instFinN : Fintype N := Fintype.ofFinite N
    let badTps : Finset (N → ValueType) :=
      Finset.univ.filter fun τ ↦ T.IsTreeTp τ ∧ evalWordTp T w τ = none
    have hchoose : ∀ τ ∈ badTps, ∃ δ ∈ Δ, evalWordTp T δ τ = none := by
      intro τ hτ
      simp only [badTps, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      have hΦtp : (fun n ↦ (FsValue.defaultOfType (D := D) (F := F) (E := E) (τ n)).tp) = τ := by
        ext n; exact FsValue.tp_defaultOfType (τ n)
      let Φ : Filesystem T D F E :=
        { toFun := fun n ↦ FsValue.defaultOfType (τ n)
          isTree := (T.isTree_iff_isTreeTp _).mpr (by rw [hΦtp]; exact hτ.1) }
      by_contra hall
      push Not at hall
      have hok : ∀ δ ∈ Δ, evalWord T δ Φ ≠ none := by
        intro δ hδ
        rw [evalWord_ne_none_iff_tp, hΦtp]
        exact hall δ hδ
      have hw := h Φ hok
      rw [evalWord_ne_none_iff_tp, hΦtp] at hw
      exact hw hτ.2
    let f : ∀ τ ∈ badTps, CommandWord N D F E := fun τ hτ ↦ (hchoose τ hτ).choose
    let Δ' : Set (CommandWord N D F E) := ↑(badTps.attach.image (fun x ↦ f x.1 x.2))
    refine ⟨Δ', ?_, Finset.finite_toSet _, ?_⟩
    · intro δ hδ
      simp only [Δ', Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hδ
      obtain ⟨τ, hτ, rfl⟩ := hδ
      exact (hchoose τ hτ).choose_spec.1
    · intro Φ hΦ
      rw [evalWord_ne_none_iff_tp]
      intro hnone
      have hmem : (fun n ↦ (Φ n).tp) ∈ badTps := by
        simp only [badTps, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(T.isTree_iff_isTreeTp Φ).mp Φ.isTree, hnone⟩
      have hfmem : f (fun n ↦ (Φ n).tp) hmem ∈ Δ' := by
        simp only [Δ', Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact ⟨_, hmem, rfl⟩
      have hδok := hΦ (f (fun n ↦ (Φ n).tp) hmem) hfmem
      rw [evalWord_ne_none_iff_tp] at hδok
      exact hδok (hchoose (fun n ↦ (Φ n).tp) hmem).choose_spec.2
  · rintro ⟨Δ', hsub, hfin, h⟩
    exact models_of_finite_subset hsub hfin h

/-- Proposition `` (e): `α * β ⊨ α`. -/
theorem models_mul_left (T : NodeStructure N) (u v : CommandWord N D F E) :
    Models T {u * v} u := by
  intro Φ hΦ
  have h := hΦ (u * v) rfl
  rw [evalWord_mul] at h
  intro hu
  rw [hu] at h
  exact h rfl

/-- Proposition `` (f): preconditioning `Δ ⊨ α → {γ * δ | δ ∈ Δ} ⊨ γ * α`
(valid whenever `Δ` is nonempty; see `Errata` for `Δ = ∅`). -/
theorem models_precondition {T : NodeStructure N} {Δ : Set (CommandWord N D F E)}
    {w γ : CommandWord N D F E} (hne : Δ.Nonempty) (h : Models T Δ w) :
    Models T ((fun δ ↦ γ * δ) '' Δ) (γ * w) := by
  intro Φ hΦ
  rw [evalWord_mul]
  by_cases hγ : evalWord T γ Φ = none
  · obtain ⟨δ₀, hδ₀⟩ := hne
    have hbad := hΦ (γ * δ₀) ⟨δ₀, hδ₀, rfl⟩
    rw [evalWord_mul, hγ] at hbad
    exact absurd rfl hbad
  · obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.mp hγ
    rw [hψ, Option.bind_some]
    apply h ψ
    intro δ hδ
    have hgood := hΦ (γ * δ) ⟨δ, hδ, rfl⟩
    rw [evalWord_mul, hψ, Option.bind_some] at hgood
    exact hgood

end PropModels

end

end Papers.arxiv_2110_06313
