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
public import «Papers».arxiv_2110_06313.Defs
public import «Papers».arxiv_2110_06313.Rewriting
public import «Papers».arxiv_2110_06313.SimpleSeqBasics
public import «Papers».arxiv_2110_06313.OrderChains
public import «Papers».arxiv_2110_06313.SimpleSets
public import «Papers».arxiv_2110_06313.StructuralTheorem
public import «Papers».arxiv_2110_06313.Completeness
public import «Papers».arxiv_2110_06313.RewritingTheorem
public import «Papers».arxiv_2110_06313.UpdateDetection
public import «Papers».arxiv_2110_06313.Refluent
public import «Papers».arxiv_2110_06313.RefluentReduction
public import «Papers».arxiv_2110_06313.ReconcilerBasics
public import «Papers».arxiv_2110_06313.Reconciliation

import Mathlib.Data.List.Perm.Basic

/-!
# End-to-End Synchronization Pipeline (Figure ``)

Formalizes the complete two-stage synchronization architecture of Figure ``
(`reconciliation-v2.tex`, lines 182–249) together with the conflict classification of Section 8
(`reconciliation-v2.tex`, lines 1668–1679) under standard Lean axioms:
1. **Stage-2 reconciliation pipeline (`sync_process_pipeline`)**: reconciles canonical simple
   sequences `α, β`, verifies `IsReconciler` and `HonorsOrder`, preserves local edits, propagates
   reconcilers, preserves untouched nodes, and partitions rejected commands into Type-1 (`capTp`)
   and Type-2 (`minusTp \ R`) conflicts.
2. **State-based two-stage pipeline (`sync_process_state_based`,
   `sync_process_state_based_exists`)**: runs Stage-1 difference detection
   (`updateDetector` / `exists_updateSeq`) on diverged states `(Φ, Φ₁)` and `(Φ, Φ₂)` followed by
   Stage-2 reconciliation (`reconcilerAlgo` / `reconcilerSeq`), including quadratic step bounds for
   both stages.
3. **Operation-based two-stage pipeline (`sync_process_op_based`)**: runs Stage-1 sequence
   simplification (`simplifySeqAlgo`) on raw operation traces `(α₀, β₀)` followed by Stage-2
   reconciliation (`reconcilerAlgo`), preserving quadratic complexity and untouched-node
   invariance relative to the initial traces `α₀, β₀`.
4. **End-to-end 4-node instantiation (`fourNode_sync_process_example`)**: exercises both the
   state-based and operation-based two-stage pipelines on `fourNodeTree`.

## Main declarations

* `IsRejectedConflict`, `isRejectedConflict_iff`, `IsSyncStage2`, `isSyncStage2_iff`.
* `sync_process_pipeline`.
* `sync_process_state_based`, `sync_process_state_based_exists`.
* `sync_process_op_based`.
* `fourNode_sync_process_example`.

## Source correspondence

* Figure `` (`reconciliation-v2.tex`, lines 182–249):
  `sync_process_pipeline`, `sync_process_state_based`, `sync_process_state_based_exists`,
  `sync_process_op_based`.
* Section 8 conflict discussion (`reconciliation-v2.tex`, lines 1668–1679): `IsRejectedConflict`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section PipelineHelpers

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem models_pair_evalSeq' {T : NodeStructure N} {α β γ : CommandSeq N D F E}
    (hm : Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
      (↑γ : CommandWord N D F E))
    {Φ : Filesystem T D F E} (hα : evalSeq T α Φ ≠ none) (hβ : evalSeq T β Φ ≠ none) :
    evalSeq T γ Φ ≠ none := by
  simpa [evalWord_coe] using (models_def _ _ _).mp hm Φ fun δ hδ ↦ by
    rcases show δ = ↑α ∨ δ = ↑β by simpa using hδ with rfl | rfl <;> simpa [evalWord_coe]

private theorem evalSeq_val_of_not_mem_nodes_sp {T : NodeStructure N}
    {α : CommandSeq N D F E} {Φ ψ : Filesystem T D F E} (heval : evalSeq T α Φ = some ψ)
    {n : N} (hnot : n ∉ α.toList.map Command.node) : ψ n = Φ n := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one => rw [evalSeq_one, Option.some.injEq] at heval; subst heval; rfl
  | of_mul σ α' ih =>
    rw [evalSeq_of_mul] at heval
    cases happ : σ.apply T Φ with | none => simp [happ] at heval | some Φ' =>
    rw [happ, Option.bind_some] at heval
    rw [FreeMonoid.toList_of_mul, List.map_cons, List.mem_cons, not_or] at hnot
    exact (ih heval hnot.2).trans (Command.apply_val_of_ne happ hnot.1)

private theorem evalSeq_val_of_mem_of_simple_sp {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α) {Φ ψ : Filesystem T D F E}
    (heval : evalSeq T α Φ = some ψ) {σ : Command N D F E} (hσ : σ ∈ α.toList) :
    ψ σ.node = σ.outVal := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one => simp at hσ
  | of_mul τ α' ih =>
    rw [evalSeq_of_mul] at heval
    cases happ : τ.apply T Φ with | none => simp [happ] at heval | some Φ' =>
    rw [happ, Option.bind_some] at heval; obtain ⟨hdisj, hsim'⟩ := Simple.of_mul.mp hsim
    rw [FreeMonoid.toList_of_mul, List.mem_cons] at hσ
    exact hσ.elim (fun h ↦ h ▸ (evalSeq_val_of_not_mem_nodes_sp heval
      (by simpa [List.mem_map] using hdisj)).trans (Command.apply_val_self happ)) (ih hsim' heval)

private theorem simple_mul_of_disjointNodes_sp {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β) (hdisj : DisjointNodes α β) : Simple (α * β) := by
  rw [simple_iff, FreeMonoid.toList_mul, List.map_append, List.nodup_append]
  exact ⟨simple_iff.mp hsimα, simple_iff.mp hsimβ, fun _ h1 _ h2 hnm ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp h1; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp h2
    exact (disjointNodes_iff.mp hdisj) σ hσ τ hτ hnm⟩

private def wordNodes (w : CommandWord N D F E) : Set N :=
  WithZero.recZeroCoe ∅ (fun α ↦ { n | n ∈ α.toList.map Command.node }) w

private theorem extStep_nodes_subset {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : ExtStep T w₁ w₂) : wordNodes w₂ ⊆ wordNodes w₁ := by
  have zero_sub (p q : CommandWord N D F E) :
      wordNodes (p * 0 * q) ⊆ wordNodes w₁ := by
    simp [wordNodes]
  cases h with
  | of_eqStep heq =>
    cases heq with
    | swap p q =>
      cases p using WithZero.cases_on with
      | zero => simp [wordNodes]
      | coe p₀ =>
        cases q using WithZero.cases_on with
        | zero => simp [wordNodes]
        | coe q₀ =>
          intro n hn
          simp only [wordNodes, pairW, ← WithZero.coe_mul,
            WithZero.recZeroCoe_coe, Set.mem_ofPred_eq, FreeMonoid.toList_mul, List.map_append,
            List.mem_append, FreeMonoid.toList_of, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
          tauto
    | break_same p q _ _ => exact zero_sub p q
    | break_diff p q _ _ _ => exact zero_sub p q
    | zero_mul p q _ => exact zero_sub p q
    | mul_zero p q _ => exact zero_sub p q
  | contract p q _ _ =>
    cases p using WithZero.cases_on with
    | zero => simp [wordNodes]
    | coe p₀ =>
      cases q using WithZero.cases_on with
      | zero => simp [wordNodes]
      | coe q₀ =>
        intro n hn
        simp only [wordNodes, pairW, singleW, ← WithZero.coe_mul,
          WithZero.recZeroCoe_coe, Set.mem_ofPred_eq, FreeMonoid.toList_mul, List.map_append,
          List.mem_append, FreeMonoid.toList_of, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
        tauto

private theorem wordNodes_subset_of_wxle {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (hwx : Wxle T w₁ w₂) : wordNodes w₂ ⊆ wordNodes w₁ := by
  rw [wxle_def] at hwx
  induction hwx with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact (extStep_nodes_subset hstep).trans ih

private theorem nodes_subset_of_wxle {T : NodeStructure N} {α₀ α : CommandSeq N D F E}
    (hwx : Wxle T (↑α₀ : CommandWord N D F E) ↑α) :
    ∀ n ∈ α.toList.map Command.node, n ∈ α₀.toList.map Command.node :=
  fun _ hn ↦ wordNodes_subset_of_wxle hwx hn

end PipelineHelpers

section SyncPipeline

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Conflict classification (`reconciliation-v2.tex`, Section 8, lines 1668–1679) for a command
`τ ∈ β` excluded from `β' = reconcilerSeq T β α`: either a Type-1 command-type conflict
(`τ ∈ capTp β α`) with matching `(node, inType, outType)` in `α`, or a Type-2 structural conflict
(`τ ∈ minusTp β α`). -/
def IsRejectedConflict (T : NodeStructure N) (α β β' : CommandSeq N D F E)
    (τ : Command N D F E) : Prop :=
  (τ ∈ capTp β α ∧ ∃ σ ∈ α.toList, σ.cmdType = τ.cmdType ∧ σ.node = τ.node ∧
    ((σ ≠ τ ∧ σ.outVal ≠ τ.outVal) ∨
     (σ = τ ∧ σ.IsStructural ∧ SemEquiv T (↑(α * FreeMonoid.of τ) : CommandWord N D F E) 0) ∨
     (σ = τ ∧ σ.IsTransient))) ∨
  (τ ∈ minusTp β α ∧
    ((∃ σ ∈ minusTp α β, σ.node = τ.node ∧ σ.cmdType ≠ τ.cmdType) ∨
     (DisjointNodes α (FreeMonoid.of τ) ∧
       SemEquiv T (↑(α * FreeMonoid.of τ) : CommandWord N D F E) 0 ∧
       SemEquiv T (↑(α * β' * FreeMonoid.of τ) : CommandWord N D F E) 0)))

@[simp]
theorem isRejectedConflict_iff {T : NodeStructure N} {α β β' : CommandSeq N D F E}
    {τ : Command N D F E} :
    IsRejectedConflict T α β β' τ ↔
      (τ ∈ capTp β α ∧ ∃ σ ∈ α.toList, σ.cmdType = τ.cmdType ∧ σ.node = τ.node ∧
        ((σ ≠ τ ∧ σ.outVal ≠ τ.outVal) ∨
         (σ = τ ∧ σ.IsStructural ∧
           SemEquiv T (↑(α * FreeMonoid.of τ) : CommandWord N D F E) 0) ∨
         (σ = τ ∧ σ.IsTransient))) ∨
      (τ ∈ minusTp β α ∧
        ((∃ σ ∈ minusTp α β, σ.node = τ.node ∧ σ.cmdType ≠ τ.cmdType) ∨
         (DisjointNodes α (FreeMonoid.of τ) ∧
           SemEquiv T (↑(α * FreeMonoid.of τ) : CommandWord N D F E) 0 ∧
           SemEquiv T (↑(α * β' * FreeMonoid.of τ) : CommandWord N D F E) 0))) := by
  unfold IsRejectedConflict; rfl

/-- Stage-2 reconciliation outcome of Figure `` for canonical simple
sequences `α, β` (`evalSeq T α Φ = some Φ₁`, `evalSeq T β Φ = some Φ₂`), reconcilers `β', α'`, and
merged filesystems `Φ₁', Φ₂'`: asserts refluence, `IsReconciler`/`Simple`/`HonorsOrder`,
successful execution on `Φ₁, Φ₂`, preservation of local edits, propagation of both reconcilers,
invariance on untouched nodes, and Type-1/Type-2 conflict classification (`IsRejectedConflict`). -/
def IsSyncStage2 (T : NodeStructure N) (Φ Φ₁ Φ₂ : Filesystem T D F E)
    (α β β' α' : CommandSeq N D F E) (Φ₁' Φ₂' : Filesystem T D F E) : Prop :=
  Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ∧
  IsReconciler T α β β' ∧ IsReconciler T β α α' ∧
  Simple β' ∧ HonorsOrder T β' ∧ Simple α' ∧ HonorsOrder T α' ∧
  evalSeq T β' Φ₁ = some Φ₁' ∧ evalSeq T α' Φ₂ = some Φ₂' ∧
  (∀ σ ∈ α.toList, Φ₁' σ.node = Φ₁ σ.node) ∧
  (∀ τ ∈ β.toList, Φ₂' τ.node = Φ₂ τ.node) ∧
  (∀ τ ∈ β'.toList, Φ₁' τ.node = τ.outVal ∧ Φ₂' τ.node = τ.outVal) ∧
  (∀ σ ∈ α'.toList, Φ₂' σ.node = σ.outVal ∧ Φ₁' σ.node = σ.outVal) ∧
  (∀ n, n ∉ α.toList.map Command.node → n ∉ β.toList.map Command.node →
    Φ₁' n = Φ n ∧ Φ₂' n = Φ n) ∧
  (∀ τ ∈ β.toList, τ ∉ β'.toList → IsRejectedConflict T α β β' τ)

@[simp]
theorem isSyncStage2_iff {T : NodeStructure N} {Φ Φ₁ Φ₂ : Filesystem T D F E}
    {α β β' α' : CommandSeq N D F E} {Φ₁' Φ₂' : Filesystem T D F E} :
    IsSyncStage2 T Φ Φ₁ Φ₂ α β β' α' Φ₁' Φ₂' ↔
      Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ∧
      IsReconciler T α β β' ∧ IsReconciler T β α α' ∧
      Simple β' ∧ HonorsOrder T β' ∧ Simple α' ∧ HonorsOrder T α' ∧
      evalSeq T β' Φ₁ = some Φ₁' ∧ evalSeq T α' Φ₂ = some Φ₂' ∧
      (∀ σ ∈ α.toList, Φ₁' σ.node = Φ₁ σ.node) ∧
      (∀ τ ∈ β.toList, Φ₂' τ.node = Φ₂ τ.node) ∧
      (∀ τ ∈ β'.toList, Φ₁' τ.node = τ.outVal ∧ Φ₂' τ.node = τ.outVal) ∧
      (∀ σ ∈ α'.toList, Φ₂' σ.node = σ.outVal ∧ Φ₁' σ.node = σ.outVal) ∧
      (∀ n, n ∉ α.toList.map Command.node → n ∉ β.toList.map Command.node →
        Φ₁' n = Φ n ∧ Φ₂' n = Φ n) ∧
      (∀ τ ∈ β.toList, τ ∉ β'.toList → IsRejectedConflict T α β β' τ) := by
  unfold IsSyncStage2; rfl

/-- Figure `` (Stage-2 reconciliation): given canonical simple sequences
`α, β` with `evalSeq T α Φ = some Φ₁` and `evalSeq T β Φ = some Φ₂`, reconciles them via
`β' = reconcilerSeq T β α` and `α' = reconcilerSeq T α β`, establishing `IsSyncStage2`. -/
theorem sync_process_pipeline {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β) {Φ Φ₁ Φ₂ : Filesystem T D F E}
    (h1 : evalSeq T α Φ = some Φ₁) (h2 : evalSeq T β Φ = some Φ₂) :
    ∃ Φ₁' Φ₂' : Filesystem T D F E,
      IsSyncStage2 T Φ Φ₁ Φ₂ α β (reconcilerSeq T β α) (reconcilerSeq T α β) Φ₁' Φ₂' := by
  have href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) :=
    (refluent_iff _ _ _).mpr ⟨Φ, by simp [evalWord_coe, h1], by simp [evalWord_coe, h2]⟩
  have hrec₁ := reconcilerSeq_isReconciler hsimα hsimβ href
  have hrec₂ := reconcilerSeq_isReconciler hsimβ hsimα href.symm
  have hdisj₁ : DisjointNodes α (reconcilerSeq T β α) :=
    disjointNodes_of_subset_reconcilerSet hsimβ fun τ hτ ↦ mem_reconcilerSeq_iff.mp hτ
  have hdisj₂ : DisjointNodes β (reconcilerSeq T α β) :=
    disjointNodes_of_subset_reconcilerSet hsimα fun σ hσ ↦ mem_reconcilerSeq_iff.mp hσ
  have hnzα : ¬ Wequiv T (↑α : CommandWord N D F E) 0 := fun h0 ↦ by
    have hs := (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0) Φ
    simp [evalWord_coe, evalWord_zero, h1] at hs
  have hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0 := fun h0 ↦ by
    have hs := (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0) Φ
    simp [evalWord_coe, evalWord_zero, h2] at hs
  have hhonα := struct_thm_a hsimα hnzα
  have hhonβ := struct_thm_a hsimβ hnzβ
  obtain ⟨Φ₁', h1'⟩ := Option.ne_none_iff_exists'.mp
    (models_pair_evalSeq' (isReconciler_iff.mp hrec₁).2.1 (Φ := Φ) (by simp [h1]) (by simp [h2]))
  obtain ⟨Φ₂', h2'⟩ := Option.ne_none_iff_exists'.mp
    (models_pair_evalSeq' (isReconciler_iff.mp hrec₂).2.1 (Φ := Φ) (by simp [h2]) (by simp [h1]))
  have hb' : evalSeq T (reconcilerSeq T β α) Φ₁ = some Φ₁' := by
    rw [evalSeq_mul, h1, Option.bind_some] at h1'; exact h1'
  have ha' : evalSeq T (reconcilerSeq T α β) Φ₂ = some Φ₂' := by
    rw [evalSeq_mul, h2, Option.bind_some] at h2'; exact h2'
  have hsim_ab' := simple_mul_of_disjointNodes_sp hsimα (Simple.reconcilerSeq hsimβ) hdisj₁
  have hsim_ba' := simple_mul_of_disjointNodes_sp hsimβ (Simple.reconcilerSeq hsimα) hdisj₂
  have not_nodes {A B B' : CommandSeq N D F E} (hB' : ∀ x ∈ B'.toList, x ∈ B.toList) {n : N}
      (hnA : n ∉ A.toList.map Command.node) (hnB : n ∉ B.toList.map Command.node) :
      n ∉ (A * B').toList.map Command.node := fun hm ↦ by
    rw [FreeMonoid.toList_mul, List.map_append, List.mem_append] at hm
    exact hm.elim hnA fun hm' ↦ hnB <|
      let ⟨τ, hτ, hτn⟩ := List.mem_map.mp hm'; List.mem_map.mpr ⟨τ, hB' τ hτ, hτn⟩
  refine ⟨Φ₁', Φ₂', isSyncStage2_iff.mpr ⟨href, hrec₁, hrec₂, Simple.reconcilerSeq hsimβ,
    HonorsOrder.reconcilerSeq hhonβ, Simple.reconcilerSeq hsimα, HonorsOrder.reconcilerSeq hhonα,
    hb', ha', fun σ hσ ↦ preserves_left_of_disjointNodes hdisj₁ h1 h1' hσ,
    fun τ hτ ↦ preserves_left_of_disjointNodes hdisj₂ h2 h2' hτ,
    fun τ hτ ↦ ⟨evalSeq_val_of_mem_of_simple_sp hsim_ab' h1'
      (by rw [FreeMonoid.toList_mul]; exact List.mem_append_right _ hτ),
      (preserves_left_of_disjointNodes hdisj₂ h2 h2' ((isReconciler_iff.mp hrec₁).1 τ hτ)).trans
        (evalSeq_val_of_mem_of_simple_sp hsimβ h2 ((isReconciler_iff.mp hrec₁).1 τ hτ))⟩,
    fun σ hσ ↦ ⟨evalSeq_val_of_mem_of_simple_sp hsim_ba' h2'
      (by rw [FreeMonoid.toList_mul]; exact List.mem_append_right _ hσ),
      (preserves_left_of_disjointNodes hdisj₁ h1 h1' ((isReconciler_iff.mp hrec₂).1 σ hσ)).trans
        (evalSeq_val_of_mem_of_simple_sp hsimα h1 ((isReconciler_iff.mp hrec₂).1 σ hσ))⟩,
    fun n hnα hnβ ↦ ⟨evalSeq_val_of_not_mem_nodes_sp h1'
        (not_nodes (isReconciler_iff.mp hrec₁).1 hnα hnβ),
      evalSeq_val_of_not_mem_nodes_sp h2' (not_nodes (isReconciler_iff.mp hrec₂).1 hnβ hnα)⟩,
    fun τ hτ hnot ↦ isRejectedConflict_iff.mpr ?_⟩⟩
  by_cases hcap : τ ∈ capTp β α
  · obtain ⟨_, σ, hσ, htp⟩ := mem_capTp_iff.mp hcap
    have htp' := htp; simp only [Command.cmdType_def, Prod.mk.injEq] at htp'
    refine Or.inl ⟨hcap, σ, hσ, htp.symm, htp'.1.symm, ?_⟩
    by_cases hne : σ ≠ τ
    · exact Or.inl ⟨hne, fun hout ↦ hne (Command.ext htp'.1.symm htp'.2.1.symm hout)⟩
    · rw [not_ne_iff] at hne
      by_cases hstr : σ.IsStructural
      · refine Or.inr (Or.inl ⟨hne, hstr, (semEquiv_def _ _ _).mpr fun Ψ ↦ ?_⟩)
        rw [evalWord_zero, evalWord_coe, evalSeq_mul]
        cases hΨα : evalSeq T α Ψ with
        | none => rfl
        | some ψ₁ =>
          rw [Option.bind_some, evalSeq_of]
          refine Command.apply_eq_none_iff.mpr fun ⟨hpre, _⟩ ↦ ?_
          have hval := evalSeq_val_of_mem_of_simple_sp hsimα hΨα hσ
          have htp_eq : σ.outType = σ.inType := by
            rw [Command.outType_def, ← hval, hne, hpre, ← hne]
          exact Command.isStructural_iff.mp hstr htp_eq.symm
      · have htr : σ.IsTransient := Command.isTransient_iff.mpr
          (by_contra fun hne_tp ↦ hstr (Command.isStructural_iff.mpr hne_tp))
        exact Or.inr (Or.inr ⟨hne, htr⟩)
  · have hτm : τ ∈ minusTp β α := mem_minusTp_iff.mpr ⟨hτ, hcap⟩
    refine Or.inr ⟨hτm, ?_⟩
    by_cases hnode : ∃ σ ∈ minusTp α β, σ.node = τ.node
    · obtain ⟨σ, hσm, hsn⟩ := hnode
      exact Or.inl ⟨σ, hσm, hsn, fun htp ↦ (mem_minusTp_iff.mp hσm).2
        (mem_capTp_iff.mpr ⟨(mem_minusTp_iff.mp hσm).1, τ, hτ, htp⟩)⟩
    · have hdisjτ : DisjointNodes α (FreeMonoid.of τ) :=
        disjointNodes_iff.mpr fun σ hσ ω hω hsn ↦ by
          obtain rfl : ω = τ := by simpa using hω
          by_cases hσc : σ ∈ capTp α β
          · obtain ⟨_, τ', hτ'β, htp⟩ := mem_capTp_iff.mp hσc
            have htp' := htp; simp only [Command.cmdType_def, Prod.mk.injEq] at htp'
            exact hcap (mem_capTp_iff.mpr ⟨hτ, σ, hσ,
              (hsimβ.eq_of_mem_of_node_eq hτ'β hτ (htp'.1.symm.trans hsn) ▸ htp).symm⟩)
          · exact hnode ⟨σ, mem_minusTp_iff.mpr ⟨hσ, hσc⟩, hsn⟩
      have hnot_set : τ ∉ reconcilerSet T β α := fun hr ↦ hnot (mem_reconcilerSeq_iff.mpr hr)
      have hnot_tr : ¬ (τ ∈ α.toList ∧ τ.IsTransient) := fun ⟨hτα, _⟩ ↦
        (disjointNodes_iff.mp hdisjτ) τ hτα τ (by simp) rfl
      have hsem1 := (strong_optimality_of_reconcilerSeq hsimα hsimβ href (β'' := FreeMonoid.of τ)
        (fun x hx ↦ by simp only [FreeMonoid.toList_of, List.mem_singleton] at hx; exact hx ▸ hτ)
        ⟨τ, by simp, hnot_set, hnot_tr⟩).resolve_left fun ⟨Ψ, ψ₁, ψ', ha, haτ, σ, hσ, hneq⟩ ↦
          hneq (preserves_left_of_disjointNodes hdisjτ ha haτ hσ)
      have hdisj_bτ : DisjointNodes α (reconcilerSeq T β α * FreeMonoid.of τ) :=
        disjointNodes_iff.mpr fun σ hσ ω hω ↦ by
          rw [FreeMonoid.toList_mul, List.mem_append] at hω
          exact hω.elim ((disjointNodes_iff.mp hdisj₁) σ hσ _)
            ((disjointNodes_iff.mp hdisjτ) σ hσ _)
      have hsem2 := (strong_optimality_of_reconcilerSeq hsimα hsimβ href
        (β'' := reconcilerSeq T β α * FreeMonoid.of τ)
        (fun x hx ↦ by
          rw [FreeMonoid.toList_mul, List.mem_append] at hx
          exact hx.elim ((isReconciler_iff.mp hrec₁).1 x) fun hx' ↦ by
            simp only [FreeMonoid.toList_of, List.mem_singleton] at hx'; exact hx' ▸ hτ)
        ⟨τ, by simp, hnot_set, hnot_tr⟩).resolve_left fun ⟨Ψ, ψ₁, ψ', ha, haτ, σ, hσ, hneq⟩ ↦
          hneq (preserves_left_of_disjointNodes hdisj_bτ ha haτ hσ)
      exact Or.inr ⟨hdisjτ, hsem1, by simpa [mul_assoc] using hsem2⟩

/-- Figure `` (state-based two-stage algorithmic pipeline): runs Stage-1
difference detection `updateDetector` on `(Φ, Φ₁)` and `(Φ, Φ₂)` with finite node supersets
`S₁, S₂` (`Nodup`), then Stage-2 reconciliation `reconcilerAlgo`, delivering both quadratic step
bounds, `IsSyncStage2`, and invariance on all nodes outside `S₁ ∪ S₂`. -/
theorem sync_process_state_based [DecidableEq N] [DecidableEq D] [DecidableEq F] [DecidableEq E]
    (T : NodeStructure N) [DecidableRel T.lt] {Φ Φ₁ Φ₂ : Filesystem T D F E}
    {S₁ S₂ : List N} (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup)
    (hagree₁ : ∀ n, n ∉ S₁ → Φ n = Φ₁ n) (hagree₂ : ∀ n, n ∉ S₂ → Φ n = Φ₂ n) :
    let det₁ := updateDetector S₁ Φ Φ₁
    let det₂ := updateDetector S₂ Φ Φ₂
    let α := det₁.1
    let β := det₂.1
    let rec₁ := reconcilerAlgo T β α
    let rec₂ := reconcilerAlgo T α β
    let β' := FreeMonoid.ofList rec₁.1
    let α' := FreeMonoid.ofList rec₂.1
    Simple α ∧ HonorsOrder T α ∧ evalSeq T α Φ = some Φ₁ ∧
    det₁.2 ≤ 3 * α.toList.length ^ 2 ∧
    Simple β ∧ HonorsOrder T β ∧ evalSeq T β Φ = some Φ₂ ∧
    det₂.2 ≤ 3 * β.toList.length ^ 2 ∧
    β' = reconcilerSeq T β α ∧ α' = reconcilerSeq T α β ∧
    rec₁.2 ≤ (α.toList.length + β.toList.length) ^ 2 ∧
    rec₂.2 ≤ (β.toList.length + α.toList.length) ^ 2 ∧
    ∃ Φ₁' Φ₂' : Filesystem T D F E,
      IsSyncStage2 T Φ Φ₁ Φ₂ α β β' α' Φ₁' Φ₂' ∧
      (∀ n, n ∉ S₁ → n ∉ S₂ → Φ₁' n = Φ n ∧ Φ₂' n = Φ n) := by
  intro det₁ det₂ α β rec₁ rec₂ β' α'
  have hdet₁ := updateDetector_correct hnd₁ hagree₁
  have hdet₂ := updateDetector_correct hnd₂ hagree₂
  have hrec₁_spec := reconcilerAlgo_spec T β α
  have hrec₂_spec := reconcilerAlgo_spec T α β
  have hβ'_eq : β' = reconcilerSeq T β α := by
    dsimp [β', rec₁]; rw [hrec₁_spec.1, reconcilerSeq_def]
  have hα'_eq : α' = reconcilerSeq T α β := by
    dsimp [α', rec₂]; rw [hrec₂_spec.1, reconcilerSeq_def]
  obtain ⟨Φ₁', Φ₂', hpipe⟩ :=
    sync_process_pipeline hdet₁.1 hdet₂.1 hdet₁.2.2.2.1 hdet₂.2.2.2.1
  have hnotα : ∀ n, n ∉ S₁ → n ∉ α.toList.map Command.node := fun n hnS hm ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hm
    obtain ⟨m, hmS, _, hm_eq⟩ := mem_diffCommandsList_iff.mp (hdet₁.2.2.1.mem_iff.mp hσ)
    subst hm_eq; exact hnS (List.mem_toFinset.mp hmS)
  have hnotβ : ∀ n, n ∉ S₂ → n ∉ β.toList.map Command.node := fun n hnS hm ↦ by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hm
    obtain ⟨m, hmS, _, hm_eq⟩ := mem_diffCommandsList_iff.mp (hdet₂.2.2.1.mem_iff.mp hτ)
    subst hm_eq; exact hnS (List.mem_toFinset.mp hmS)
  have hinv := (isSyncStage2_iff.mp hpipe).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hβ'_eq, ← hα'_eq] at hpipe
  exact ⟨hdet₁.1, hdet₁.2.1, hdet₁.2.2.2.1, hdet₁.2.2.2.2,
    hdet₂.1, hdet₂.2.1, hdet₂.2.2.2.1, hdet₂.2.2.2.2,
    hβ'_eq, hα'_eq, hrec₁_spec.2.2, hrec₂_spec.2.2,
    Φ₁', Φ₂', hpipe, fun n hn₁ hn₂ ↦ hinv n (hnotα n hn₁) (hnotβ n hn₂)⟩

/-- Figure `` (existential state-based two-stage pipeline without value
decidability): given diverged states `Φ₁, Φ₂` agreeing with `Φ` outside finite sets `S₁, S₂`,
there exist canonical sequences `α, β` and reconcilers `β', α'` completing synchronization. -/
theorem sync_process_state_based_exists {T : NodeStructure N} (S₁ S₂ : Finset N)
    {Φ Φ₁ Φ₂ : Filesystem T D F E}
    (hagree₁ : ∀ n, n ∉ S₁ → Φ n = Φ₁ n) (hagree₂ : ∀ n, n ∉ S₂ → Φ n = Φ₂ n) :
    ∃ α β : CommandSeq N D F E,
      Simple α ∧ HonorsOrder T α ∧ evalSeq T α Φ = some Φ₁ ∧
      Simple β ∧ HonorsOrder T β ∧ evalSeq T β Φ = some Φ₂ ∧
      let β' := reconcilerSeq T β α
      let α' := reconcilerSeq T α β
      Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ∧
      IsReconciler T α β β' ∧ IsReconciler T β α α' ∧
      ∃ Φ₁' Φ₂' : Filesystem T D F E,
        evalSeq T β' Φ₁ = some Φ₁' ∧ evalSeq T α' Φ₂ = some Φ₂' ∧
        (∀ σ ∈ α.toList, Φ₁' σ.node = Φ₁ σ.node) ∧
        (∀ τ ∈ β.toList, Φ₂' τ.node = Φ₂ τ.node) ∧
        (∀ n, n ∉ S₁ → n ∉ S₂ → Φ₁' n = Φ n ∧ Φ₂' n = Φ n) := by
  obtain ⟨α, hsimα, hhonα, hpermα, hevalα⟩ := exists_updateSeq S₁ hagree₁
  obtain ⟨β, hsimβ, hhonβ, hpermβ, hevalβ⟩ := exists_updateSeq S₂ hagree₂
  obtain ⟨Φ₁', Φ₂', hpipe⟩ := sync_process_pipeline hsimα hsimβ hevalα hevalβ
  obtain ⟨href, hri₁, hri₂, _, _, _, _, h1', h2', hp1, hp2, _, _, hinv, _⟩ :=
    isSyncStage2_iff.mp hpipe
  have hnotα : ∀ n, n ∉ S₁ → n ∉ α.toList.map Command.node := fun n hnS hm ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hm
    obtain ⟨m, hmS, _, hm_eq⟩ := mem_diffCommandsList_iff.mp (hpermα.mem_iff.mp hσ)
    exact hnS (hm_eq ▸ hmS)
  have hnotβ : ∀ n, n ∉ S₂ → n ∉ β.toList.map Command.node := fun n hnS hm ↦ by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hm
    obtain ⟨m, hmS, _, hm_eq⟩ := mem_diffCommandsList_iff.mp (hpermβ.mem_iff.mp hτ)
    exact hnS (hm_eq ▸ hmS)
  exact ⟨α, β, hsimα, hhonα, hevalα, hsimβ, hhonβ, hevalβ, href, hri₁, hri₂, Φ₁', Φ₂', h1', h2',
    hp1, hp2, fun n hn₁ hn₂ ↦ hinv n (hnotα n hn₁) (hnotβ n hn₂)⟩

/-- Figure `` (operation-based two-stage algorithmic pipeline): runs Stage-1
simplification `simplifySeqAlgo` on raw operation traces `α₀, β₀` (`evalSeq T α₀ Φ = some Φ₁`,
`evalSeq T β₀ Φ = some Φ₂`), then Stage-2 reconciliation `reconcilerAlgo`, delivering both quadratic
step bounds, `IsSyncStage2`, and invariance on nodes untouched by `α₀` and `β₀`. -/
theorem sync_process_op_based [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    {α₀ β₀ : CommandSeq N D F E} {Φ Φ₁ Φ₂ : Filesystem T D F E}
    (h1₀ : evalSeq T α₀ Φ = some Φ₁) (h2₀ : evalSeq T β₀ Φ = some Φ₂) :
    ∃ α β : CommandSeq N D F E,
      (simplifySeqAlgo T α₀).1 = some α ∧ (simplifySeqAlgo T β₀).1 = some β ∧
      Simple α ∧ Simple β ∧
      Wxle T (↑α₀ : CommandWord N D F E) ↑α ∧ Wxle T (↑β₀ : CommandWord N D F E) ↑β ∧
      evalSeq T α Φ = some Φ₁ ∧ evalSeq T β Φ = some Φ₂ ∧
      (simplifySeqAlgo T α₀).2 ≤ 3 * α₀.toList.length ^ 2 ∧
      (simplifySeqAlgo T β₀).2 ≤ 3 * β₀.toList.length ^ 2 ∧
      let rec₁ := reconcilerAlgo T β α
      let rec₂ := reconcilerAlgo T α β
      let β' := FreeMonoid.ofList rec₁.1
      let α' := FreeMonoid.ofList rec₂.1
      β' = reconcilerSeq T β α ∧ α' = reconcilerSeq T α β ∧
      rec₁.2 ≤ (α.toList.length + β.toList.length) ^ 2 ∧
      rec₂.2 ≤ (β.toList.length + α.toList.length) ^ 2 ∧
      ∃ Φ₁' Φ₂' : Filesystem T D F E,
        IsSyncStage2 T Φ Φ₁ Φ₂ α β β' α' Φ₁' Φ₂' ∧
        (∀ n, n ∉ α₀.toList.map Command.node → n ∉ β₀.toList.map Command.node →
          Φ₁' n = Φ n ∧ Φ₂' n = Φ n) := by
  obtain ⟨α, hα_algo, hsimα, hwxα, hevalα, hstepsα⟩ := simplifySeqAlgo_of_evalSeq T h1₀
  obtain ⟨β, hβ_algo, hsimβ, hwxβ, hevalβ, hstepsβ⟩ := simplifySeqAlgo_of_evalSeq T h2₀
  have hrec₁_spec := reconcilerAlgo_spec T β α
  have hrec₂_spec := reconcilerAlgo_spec T α β
  have hβ'_eq : FreeMonoid.ofList (reconcilerAlgo T β α).1 = reconcilerSeq T β α := by
    rw [hrec₁_spec.1, reconcilerSeq_def]
  have hα'_eq : FreeMonoid.ofList (reconcilerAlgo T α β).1 = reconcilerSeq T α β := by
    rw [hrec₂_spec.1, reconcilerSeq_def]
  obtain ⟨Φ₁', Φ₂', hpipe⟩ := sync_process_pipeline hsimα hsimβ hevalα hevalβ
  have hinv := (isSyncStage2_iff.mp hpipe).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hβ'_eq, ← hα'_eq] at hpipe
  exact ⟨α, β, hα_algo, hβ_algo, hsimα, hsimβ, hwxα, hwxβ, hevalα, hevalβ, hstepsα, hstepsβ,
    hβ'_eq, hα'_eq, hrec₁_spec.2.2, hrec₂_spec.2.2, Φ₁', Φ₂', hpipe,
    fun n hnα hnβ ↦ hinv n (fun hm ↦ hnα (nodes_subset_of_wxle hwxα n hm))
      (fun hm ↦ hnβ (nodes_subset_of_wxle hwxβ n hm))⟩

end SyncPipeline

section PipelineExample

@[elab_as_elim]
private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  exacts [h0, h1, h2, h3, absurd hk (by omega)]

/-- Decidability of strict ancestry `fourNodeTree.lt`. -/
local instance instDecidableRelFourNodeTreeLt' : DecidableRel fourNodeTree.lt := fun a b ↦
  decidable_of_iff _ (fourNodeTree_lt_iff a b).symm

/-- End-to-end Figure `` instantiation on `fourNodeTree` exercising both
the state-based pipeline (`updateDetector` + `reconcilerAlgo`) and the operation-based pipeline
(`simplifySeqAlgo` + `reconcilerAlgo` from non-simple raw traces `α₀, β₀`). -/
theorem fourNode_sync_process_example :
    let T := fourNodeTree
    let Φ₀ : Filesystem T String String Unit :=
      ⟨fun | 0 => .dir "root" | 1 => .dir "sub" | 2 => .empty () | 3 => .file "old.txt",
        fourNode_isTree _ rfl (.inl rfl)⟩
    let Φ₁ : Filesystem T String String Unit :=
      ⟨fun | 0 => .dir "alpha_root" | 1 => .file "merged_1" | 2 => .empty () | 3 => .empty (),
        fourNode_isTree _ rfl (.inr rfl)⟩
    let Φ₂ : Filesystem T String String Unit :=
      ⟨fun | 0 => .dir "beta_root" | 1 => .dir "sub" | 2 => .file "new2.txt"
           | 3 => .file "beta3.txt",
        fourNode_isTree _ rfl (.inl rfl)⟩
    let σ₀ : Command (Fin 4) String String Unit := ⟨0, .dir, .dir "alpha_root"⟩
    let σ₃ : Command (Fin 4) String String Unit := ⟨3, .file, .empty ()⟩
    let σ₁ : Command (Fin 4) String String Unit := ⟨1, .dir, .file "merged_1"⟩
    let τ₀ : Command (Fin 4) String String Unit := ⟨0, .dir, .dir "beta_root"⟩
    let τ₂ : Command (Fin 4) String String Unit := ⟨2, .empty, .file "new2.txt"⟩
    let τ₃ : Command (Fin 4) String String Unit := ⟨3, .file, .file "beta3.txt"⟩
    let α₀ : CommandSeq (Fin 4) String String Unit :=
      FreeMonoid.ofList [⟨0, .dir, .dir "tmp0"⟩, σ₀, σ₃, σ₁]
    let β₀ : CommandSeq (Fin 4) String String Unit :=
      FreeMonoid.ofList [⟨2, .empty, .empty ()⟩, τ₀, τ₂, τ₃]
    let det₁ := updateDetector [0, 1, 2, 3] Φ₀ Φ₁
    let det₂ := updateDetector [0, 1, 2, 3] Φ₀ Φ₂
    let rec₁ := reconcilerAlgo T det₂.1 det₁.1
    let rec₂ := reconcilerAlgo T det₁.1 det₂.1
    Simple det₁.1 ∧ Simple det₂.1 ∧
    det₁.2 ≤ 3 * det₁.1.toList.length ^ 2 ∧ det₂.2 ≤ 3 * det₂.1.toList.length ^ 2 ∧
    rec₁.2 ≤ (det₁.1.toList.length + det₂.1.toList.length) ^ 2 ∧
    rec₁.1 = [τ₂] ∧ rec₂.1 = [] ∧
    (∃ Φ₁' Φ₂' : Filesystem T String String Unit,
      evalSeq T (FreeMonoid.ofList rec₁.1) Φ₁ = some Φ₁' ∧
      evalSeq T (FreeMonoid.ofList rec₂.1) Φ₂ = some Φ₂' ∧
      Φ₁' 0 = .dir "alpha_root" ∧ Φ₁' 1 = .file "merged_1" ∧
      Φ₁' 2 = .file "new2.txt" ∧ Φ₁' 3 = .empty () ∧
      Φ₂' 0 = .dir "beta_root" ∧ Φ₂' 1 = .dir "sub" ∧
      Φ₂' 2 = .file "new2.txt" ∧ Φ₂' 3 = .file "beta3.txt") ∧
    (∃ α β : CommandSeq (Fin 4) String String Unit,
      (simplifySeqAlgo T α₀).1 = some α ∧ (simplifySeqAlgo T β₀).1 = some β ∧
      Simple α ∧ Simple β ∧ Wxle T (↑α₀ : CommandWord (Fin 4) String String Unit) ↑α ∧
      Wxle T (↑β₀ : CommandWord (Fin 4) String String Unit) ↑β ∧
      (simplifySeqAlgo T α₀).2 ≤ 3 * α₀.toList.length ^ 2 ∧
      (simplifySeqAlgo T β₀).2 ≤ 3 * β₀.toList.length ^ 2 ∧
      ∃ Φ₁'' Φ₂'' : Filesystem T String String Unit,
        evalSeq T (FreeMonoid.ofList (reconcilerAlgo T β α).1) Φ₁ = some Φ₁'' ∧
        evalSeq T (FreeMonoid.ofList (reconcilerAlgo T α β).1) Φ₂ = some Φ₂'' ∧
        (∀ σ ∈ α.toList, Φ₁'' σ.node = Φ₁ σ.node) ∧
        (∀ τ ∈ β.toList, Φ₂'' τ.node = Φ₂ τ.node)) := by
  intro T Φ₀ Φ₁ Φ₂ σ₀ σ₃ σ₁ τ₀ τ₂ τ₃ α₀ β₀ det₁ det₂ rec₁ rec₂
  have hnd : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  have hagree₁ : ∀ n : Fin 4, n ∉ ([0, 1, 2, 3] : List (Fin 4)) → Φ₀ n = Φ₁ n := fun n hn ↦ by
    cases n using fin4_cases <;> simp at hn
  have hagree₂ : ∀ n : Fin 4, n ∉ ([0, 1, 2, 3] : List (Fin 4)) → Φ₀ n = Φ₂ n := fun n hn ↦ by
    cases n using fin4_cases <;> simp at hn
  have hst := sync_process_state_based T hnd hnd hagree₁ hagree₂
  have hdet₁ := updateDetector_correct hnd hagree₁
  have hdet₂ := updateDetector_correct hnd hagree₂
  have hmem₁ : ∀ σ, σ ∈ det₁.1.toList ↔ σ = σ₀ ∨ σ = σ₁ ∨ σ = σ₃ := fun σ ↦ by
    rw [hdet₁.2.2.1.mem_iff, mem_diffCommandsList_iff]
    constructor
    · rintro ⟨n, _, hne, rfl⟩
      cases n using fin4_cases
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact absurd rfl hne
      · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
      · exact ⟨3, by decide, by decide, rfl⟩
  have hmem₂ : ∀ τ, τ ∈ det₂.1.toList ↔ τ = τ₀ ∨ τ = τ₂ ∨ τ = τ₃ := fun τ ↦ by
    rw [hdet₂.2.2.1.mem_iff, mem_diffCommandsList_iff]
    constructor
    · rintro ⟨n, _, hne, rfl⟩
      cases n using fin4_cases
      · exact .inl rfl
      · exact absurd rfl hne
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide, rfl⟩
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨3, by decide, by decide, rfl⟩
  have hle_eq {a b : Fin 4} :
      T.le a b ↔ a = b ∨ (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 3) := by
    rw [T.le_iff_eq_or_lt, fourNodeTree_lt_iff]
  have hτ₀_not : τ₀ ∉ reconcilerSet T det₂.1 det₁.1 := fun h ↦
    (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp h).1).2
      (mem_capTp_iff.mpr ⟨(hmem₂ τ₀).mpr (.inl rfl), σ₀, (hmem₁ σ₀).mpr (.inl rfl),
        by simp [σ₀, τ₀]⟩)
  have hτ₂_in : τ₂ ∈ reconcilerSet T det₂.1 det₁.1 := by
    refine mem_reconcilerSet_iff.mpr ⟨mem_minusTp_iff_forall_cmdType.mpr
      ⟨(hmem₂ τ₂).mpr (.inr (.inl rfl)), fun σ hσ ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · rcases (hmem₁ σ).mp hσ with rfl | rfl | rfl
      · simp [σ₀, τ₂]
      · simp [σ₁, τ₂]
      · simp [σ₃, τ₂]
    · rcases (hmem₁ σ).mp (mem_minusTp_iff.mp hσ).1 with rfl | rfl | rfl
      · exact indep_iff.mpr ⟨by decide, Or.inr (Or.inr ⟨(fourNodeTree_lt_iff 0 2).mpr
          (.inl ⟨rfl, by decide⟩), Or.inl ⟨rfl, by simp [σ₀]⟩⟩)⟩
      · exact indep_iff.mpr ⟨by decide, Or.inl (T.indepNodes_iff.mpr
          ⟨by rw [hle_eq]; decide, by rw [hle_eq]; decide⟩)⟩
      · exact indep_iff.mpr ⟨by decide, Or.inl (T.indepNodes_iff.mpr
          ⟨by rw [hle_eq]; decide, by rw [hle_eq]; decide⟩)⟩
  have hτ₃_not : τ₃ ∉ reconcilerSet T det₂.1 det₁.1 := fun h ↦ by
    have hσ₃ : σ₃ ∈ minusTp det₁.1 det₂.1 := mem_minusTp_iff_forall_cmdType.mpr
      ⟨(hmem₁ σ₃).mpr (.inr (.inr rfl)), fun τ hτ ↦ by
        rcases (hmem₂ τ).mp hτ with rfl | rfl | rfl
        · simp [σ₃, τ₀]
        · simp [σ₃, τ₂]
        · simp [σ₃, τ₃]⟩
    exact ((mem_reconcilerSet_iff.mp h).2 σ₃ hσ₃).ne_node rfl
  have hrec₁_perm : rec₁.1.Perm [τ₂] := by
    have hnd_det₂ : det₂.1.toList.Nodup := hdet₂.1.nodup_commands
    have hperm_det₂ : det₂.1.toList.Perm [τ₀, τ₂, τ₃] :=
      (List.perm_ext_iff_of_nodup hnd_det₂ (by decide)).mpr fun τ ↦ by simp [hmem₂]
    have hf := hperm_det₂.filter fun τ ↦
      let _ := Classical.propDecidable; decide (τ ∈ reconcilerSet T det₂.1 det₁.1)
    have hrec_eq : rec₁.1 = reconcilerList T det₂.1 det₁.1 := (reconcilerAlgo_spec T _ _).1
    rw [hrec_eq, reconcilerList_def]
    simp only [List.filter_cons, List.filter_nil, hτ₀_not, hτ₂_in, hτ₃_not] at hf
    simpa using hf
  have hrec₁_eq : rec₁.1 = [τ₂] := List.perm_singleton.mp hrec₁_perm
  have hσ₀_not : σ₀ ∉ reconcilerSet T det₁.1 det₂.1 := fun h ↦
    (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp h).1).2
      (mem_capTp_iff.mpr ⟨(hmem₁ σ₀).mpr (.inl rfl), τ₀, (hmem₂ τ₀).mpr (.inl rfl),
        by simp [σ₀, τ₀]⟩)
  have hτ₃_min : τ₃ ∈ minusTp det₂.1 det₁.1 := mem_minusTp_iff_forall_cmdType.mpr
    ⟨(hmem₂ τ₃).mpr (.inr (.inr rfl)), fun σ hσ ↦ by
      rcases (hmem₁ σ).mp hσ with rfl | rfl | rfl
      · simp [σ₀, τ₃]
      · simp [σ₁, τ₃]
      · simp [σ₃, τ₃]⟩
  have hσ₁_not : σ₁ ∉ reconcilerSet T det₁.1 det₂.1 := fun h ↦ by
    have hind := indep_iff.mp ((mem_reconcilerSet_iff.mp h).2 τ₃ hτ₃_min)
    rcases hind.2 with hi | ⟨_, hl⟩ | ⟨hlt, _⟩
    · exact (T.indepNodes_iff.mp hi).1
        (T.le_of_lt ((fourNodeTree_lt_iff 1 3).mpr (.inr ⟨rfl, rfl⟩)))
    · rcases hl with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [Command.outType_def] at h2; dsimp [σ₁] at h2; cases h2
      · cases h1
    · exact T.lt_asymm hlt ((fourNodeTree_lt_iff 1 3).mpr (.inr ⟨rfl, rfl⟩))
  have hσ₃_not : σ₃ ∉ reconcilerSet T det₁.1 det₂.1 := fun h ↦
    ((mem_reconcilerSet_iff.mp h).2 τ₃ hτ₃_min).ne_node rfl
  have hrec₂_eq : rec₂.1 = [] := by
    have hrec_eq : rec₂.1 = reconcilerList T det₁.1 det₂.1 := (reconcilerAlgo_spec T _ _).1
    rw [hrec_eq, reconcilerList_def]
    rw [List.filter_eq_nil_iff]
    intro σ hσ
    simp only [@decide_eq_true_eq _ (Classical.propDecidable _)]
    rcases (hmem₁ σ).mp hσ with rfl | rfl | rfl
    exacts [hσ₀_not, hσ₁_not, hσ₃_not]
  have step {Φ : Filesystem T String String Unit} {σ : Command (Fin 4) String String Unit}
      (h1 : (Φ σ.node).tp = σ.inType) (h2 : T.IsTree (Function.update Φ σ.node σ.outVal)) :
      σ.apply T Φ = some (Φ.update σ.node σ.outVal h2) :=
    Command.apply_eq_some_iff.mpr ⟨h1, by convert h2, by simp, fun m hm ↦ by simp [hm]⟩
  let Ψ₁ := Φ₀.update 0 (.dir "tmp0") (fourNode_isTree _ (by simp [Φ₀]) (.inl (by simp [Φ₀])))
  let Ψ₂ := Ψ₁.update 0 (.dir "alpha_root")
    (fourNode_isTree _ (by simp [Ψ₁, Φ₀]) (.inl (by simp [Ψ₁, Φ₀])))
  let Ψ₃ := Ψ₂.update 3 (.empty ()) (fourNode_isTree _ (by simp [Ψ₂, Ψ₁, Φ₀]) (.inr (by simp)))
  let Ψ₄ := Ψ₃.update 1 (.file "merged_1")
    (fourNode_isTree _ (by simp [Ψ₃, Ψ₂, Ψ₁, Φ₀]) (.inr (by simp [Ψ₃])))
  have hΨ₄ : Ψ₄ = Φ₁ := by ext n; cases n using fin4_cases <;> simp [Ψ₄, Ψ₃, Ψ₂, Ψ₁, Φ₀, Φ₁]
  have heα₀ : evalSeq T α₀ Φ₀ = some Φ₁ := by
    have h_tmp : (⟨0, .dir, .dir "tmp0"⟩ : Command (Fin 4) String String Unit).apply T Φ₀ =
        some Ψ₁ := step (by simp [Φ₀]) _
    have hs0 : σ₀.apply T Ψ₁ = some Ψ₂ := step (by simp [Ψ₁, Φ₀, σ₀]) _
    have hs3 : σ₃.apply T Ψ₂ = some Ψ₃ := step (by simp [Ψ₂, Ψ₁, Φ₀, σ₃]) _
    have hs1 : σ₁.apply T Ψ₃ = some Ψ₄ := step (by simp [Ψ₃, Ψ₂, Ψ₁, Φ₀, σ₁]) _
    dsimp [α₀]
    rw [evalSeq_of_mul, h_tmp, Option.bind_some, evalSeq_of_mul, hs0, Option.bind_some,
      evalSeq_of_mul, hs3, Option.bind_some, evalSeq_of_mul, hs1, Option.bind_some,
      evalSeq_one, hΨ₄]
  let Ω₁ := Φ₀.update 2 (.empty ()) (fourNode_isTree _ (by simp [Φ₀]) (.inl (by simp [Φ₀])))
  let Ω₂ := Ω₁.update 0 (.dir "beta_root")
    (fourNode_isTree _ (by simp [Ω₁, Φ₀]) (.inl (by simp [Ω₁, Φ₀])))
  let Ω₃ := Ω₂.update 2 (.file "new2.txt")
    (fourNode_isTree _ (by simp [Ω₂, Ω₁, Φ₀]) (.inl (by simp [Ω₂, Ω₁, Φ₀])))
  let Ω₄ := Ω₃.update 3 (.file "beta3.txt")
    (fourNode_isTree _ (by simp [Ω₃, Ω₂, Ω₁]) (.inl (by simp [Ω₃, Ω₂, Ω₁, Φ₀])))
  have hΩ₄ : Ω₄ = Φ₂ := by ext n; cases n using fin4_cases <;> simp [Ω₄, Ω₃, Ω₂, Ω₁, Φ₀, Φ₂]
  have heβ₀ : evalSeq T β₀ Φ₀ = some Φ₂ := by
    have h_tmp : (⟨2, .empty, .empty ()⟩ : Command (Fin 4) String String Unit).apply T Φ₀ =
        some Ω₁ := step (by simp [Φ₀]) _
    have ht0 : τ₀.apply T Ω₁ = some Ω₂ := step (by simp [Ω₁, Φ₀, τ₀]) _
    have ht2 : τ₂.apply T Ω₂ = some Ω₃ := step (by simp [Ω₂, Ω₁, Φ₀, τ₂]) _
    have ht3 : τ₃.apply T Ω₃ = some Ω₄ := step (by simp [Ω₃, Ω₂, Ω₁, Φ₀, τ₃]) _
    dsimp [β₀]
    rw [evalSeq_of_mul, h_tmp, Option.bind_some, evalSeq_of_mul, ht0, Option.bind_some,
      evalSeq_of_mul, ht2, Option.bind_some, evalSeq_of_mul, ht3, Option.bind_some,
      evalSeq_one, hΩ₄]
  let Φ₁' := Φ₁.update 2 (.file "new2.txt")
    (fourNode_isTree _ (by simp [Φ₁]) (.inr (by simp [Φ₁])))
  have h1'_eval : evalSeq T (FreeMonoid.ofList rec₁.1) Φ₁ = some Φ₁' := by
    rw [hrec₁_eq]
    have hτ₂_app : τ₂.apply T Φ₁ = some Φ₁' := step (by simp [Φ₁, τ₂]) _
    rw [show FreeMonoid.ofList [τ₂] = FreeMonoid.of τ₂ * 1 from rfl, evalSeq_of_mul,
      hτ₂_app, Option.bind_some, evalSeq_one]
  have h2'_eval : evalSeq T (FreeMonoid.ofList rec₂.1) Φ₂ = some Φ₂ := by
    rw [hrec₂_eq]; simp
  obtain ⟨α, β, hαa, hβa, hαs, hβs, hwxα, hwxβ, _, _, hsα, hsβ, _, _, _, _,
    Φ₁'', Φ₂'', hs2, _⟩ := sync_process_op_based T heα₀ heβ₀
  obtain ⟨_, _, _, _, _, _, _, h1'', h2'', hp1'', hp2'', _⟩ := isSyncStage2_iff.mp hs2
  refine ⟨hst.1, hst.2.2.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2.2.2.1,
    hst.2.2.2.2.2.2.2.2.2.2.1, hrec₁_eq, hrec₂_eq,
    ⟨Φ₁', Φ₂, h1'_eval, h2'_eval, by simp [Φ₁', Φ₁], by simp [Φ₁', Φ₁], by simp [Φ₁'],
      by simp [Φ₁', Φ₁], by simp [Φ₂], by simp [Φ₂], by simp [Φ₂], by simp [Φ₂]⟩,
    ⟨α, β, hαa, hβa, hαs, hβs, hwxα, hwxβ, hsα, hsβ, Φ₁'', Φ₂'', h1'', h2'', hp1'', hp2''⟩⟩

end PipelineExample

end

end Papers.arxiv_2110_06313
