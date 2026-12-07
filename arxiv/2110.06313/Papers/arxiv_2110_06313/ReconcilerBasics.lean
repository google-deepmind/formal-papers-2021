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
public import «Papers».arxiv_2110_06313.Refluent
public import «Papers».arxiv_2110_06313.RefluentReduction

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Semantic Reconcilers and Node-Disjoint Confluence

Formalizes Section 8 (``) definitions, Theorem ``,
and the reconciler set and quadratic algorithm for *Algebra of Data Reconciliation*
(`arXiv:2110.06313v3`) under standard Lean axioms (see `Papers.arxiv_2110_06313.Reconciliation`
for Theorems ``, ``, and ``):
1. `DisjointNodes`, semantic `IsReconciler` (non-override + `{α, β} ⊨ α * β'`), and `Confluent`.
2. Theorem `` (`confluent_iff_seqIndep_of_disjointNodes`).
3. `minusTp`, `reconcilerSet`, `reconcilerList`, `reconcilerSeq`, and quadratic `reconcilerAlgo`.

## Main declarations

* `DisjointNodes`, `disjointNodes_def`, `disjointNodes_iff`, `DisjointNodes.symm`.
* `IsReconciler`, `isReconciler_def`, `isReconciler_iff`, `preserves_left_of_disjointNodes`,
  `IsReconciler.of_disjointNodes`, `IsReconciler.preserves_left`.
* `Confluent`, `confluent_def`, `confluent_iff`, `confluent_iff_seqIndep_of_disjointNodes`.
* `minusTp`, `reconcilerSet`, `reconcilerList`, `reconcilerSeq`, `reconcilerAlgo`,
  `reconcilerAlgo_spec`.

## Source correspondence

* Section 8 definitions (`reconciler`, `confluent`, `reconciliation-v2.tex`, lines 1535–1547;
  also §3.1, lines 579–587): `IsReconciler`, `Confluent`.
* Theorem `` (`reconciliation-v2.tex`, lines 1549–1554):
  `confluent_iff_seqIndep_of_disjointNodes`.
* `\mintp{\alpha}{\beta}`, `\R{\beta}{\alpha}` (`reconciliation-v2.tex`, lines 1593–1608,
  1658–1664): `minusTp`, `reconcilerSet`, `reconcilerList`, `reconcilerSeq`, `reconcilerAlgo`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section SharedHelpers

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem not_wequiv_zero_of_evalSeq_ne_none {T : NodeStructure N}
    {α : CommandSeq N D F E} {Φ : Filesystem T D F E} (h : evalSeq T α Φ ≠ none) :
    ¬ Wequiv T (↑α : CommandWord N D F E) 0 := fun h0 ↦
  h (by simpa [evalWord_coe, evalWord_zero] using (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0) Φ)

private theorem models_pair_evalSeq {T : NodeStructure N} {α β γ : CommandSeq N D F E}
    (hm : Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
      (↑γ : CommandWord N D F E))
    {Φ : Filesystem T D F E} (hα : evalSeq T α Φ ≠ none) (hβ : evalSeq T β Φ ≠ none) :
    evalSeq T γ Φ ≠ none := by
  simpa [evalWord_coe] using (models_def _ _ _).mp hm Φ fun δ hδ ↦ by
    rcases show δ = ↑α ∨ δ = ↑β by simpa using hδ with rfl | rfl <;> simpa [evalWord_coe]

private theorem wequiv_evalSeq {T : NodeStructure N} {α β : CommandSeq N D F E}
    (h : Wequiv T (↑α : CommandWord N D F E) ↑β) (Φ : Filesystem T D F E) :
    evalSeq T α Φ = evalSeq T β Φ := by
  simpa [evalWord_coe] using (semEquiv_def _ _ _).mp (Wequiv.semEquiv h) Φ

private theorem evalSeq_ofList_cons {T : NodeStructure N} (σ : Command N D F E)
    (r : List (Command N D F E)) (Φ : Filesystem T D F E) :
    evalSeq T (FreeMonoid.ofList (σ :: r)) Φ =
      (σ.apply T Φ).bind (evalSeq T (FreeMonoid.ofList r)) := by
  rw [show FreeMonoid.ofList (σ :: r) = FreeMonoid.of σ * FreeMonoid.ofList r from
      freeMonoid_eq_of_toList_eq (by simp), evalSeq_of_mul]

private theorem evalSeq_val_of_not_mem_nodes'' {T : NodeStructure N}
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

private theorem evalSeq_val_of_mem_of_simple'' {T : NodeStructure N}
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
    exact hσ.elim (fun h ↦ h ▸ (evalSeq_val_of_not_mem_nodes'' heval
      (by simpa [List.mem_map] using hdisj)).trans (Command.apply_val_self happ)) (ih hsim' heval)

private theorem evalSeq_ne_none_of_agree_tp_all {T : NodeStructure N}
    {γ : CommandSeq N D F E} {Φ₁ Φ₂ : Filesystem T D F E}
    (hag : ∀ k : N, (Φ₁ k).tp = (Φ₂ k).tp) :
    evalSeq T γ Φ₁ ≠ none ↔ evalSeq T γ Φ₂ ≠ none := by
  classical
  induction γ using FreeMonoid.inductionOn' generalizing Φ₁ Φ₂ with
  | one => simp
  | of_mul σ δ ih =>
    rw [evalSeq_of_mul, evalSeq_of_mul]
    have htree : T.IsTree (Function.update Φ₁ σ.node σ.outVal) ↔
        T.IsTree (Function.update Φ₂ σ.node σ.outVal) := by
      have uf (Ψ : Filesystem T D F E) : (fun m ↦ (Function.update Ψ σ.node σ.outVal m).tp) =
          Function.update (fun m ↦ (Ψ m).tp) σ.node σ.outType :=
        funext fun m ↦ if hm : m = σ.node then by simp [hm] else by simp [hm]
      rw [T.isTree_iff_isTreeTp, T.isTree_iff_isTreeTp, uf Φ₁, uf Φ₂, funext hag]
    cases h1 : σ.apply T Φ₁ with
    | none =>
      rw [Command.apply_eq_none_iff] at h1
      have h2 : σ.apply T Φ₂ = none := Command.apply_eq_none_iff.mpr
        fun ⟨ha, hb⟩ ↦ h1 ⟨(hag σ.node).trans ha, htree.mpr hb⟩
      simp [h2]
    | some Ψ₁ =>
      obtain ⟨hpre, ht1, hs1, ho1⟩ := Command.apply_eq_some_iff.mp h1
      obtain ⟨Ψ₂, h2⟩ := Option.ne_none_iff_exists'.mp <|
        Command.apply_ne_none_iff.mpr ⟨(hag σ.node).symm.trans hpre, htree.mp ht1⟩
      obtain ⟨_, _, hs2, ho2⟩ := Command.apply_eq_some_iff.mp h2
      rw [h2, Option.bind_some, Option.bind_some]
      exact ih fun k ↦ if hk : k = σ.node then by subst hk; rw [hs1, hs2]
        else by rw [ho1 k hk, ho2 k hk, hag k]

private theorem simple_evalSeq_of_subset {T : NodeStructure N}
    {α γ : CommandSeq N D F E} (hsim : Simple α) (hsub : ∀ τ ∈ γ.toList, τ ∈ α.toList)
    {Φ : Filesystem T D F E} (heval : evalSeq T γ Φ ≠ none) :
    ∃ γ' : CommandSeq N D F E,
      Simple γ' ∧ (∀ τ, τ ∈ γ'.toList ↔ τ ∈ γ.toList) ∧ evalSeq T γ' Φ ≠ none := by
  classical
  have h_drop (σ : Command N D F E) (hσ : σ ∈ α.toList) :
      ∀ (r : List (Command N D F E)) (M : Filesystem T D F E),
        (∀ τ ∈ r, τ ∈ α.toList) → (M σ.node).tp = σ.outType →
        evalSeq T (FreeMonoid.ofList r) M ≠ none →
        evalSeq T (FreeMonoid.ofList (r.filter fun x ↦ decide (x ≠ σ))) M ≠ none := by
    intro r; induction r with | nil => exact fun _ _ _ h ↦ h | cons ρ r' ih =>
    intro M hrsub hMtp hrm; rw [evalSeq_ofList_cons] at hrm
    cases hρ : ρ.apply T M with | none => simp [hρ] at hrm | some M' =>
    rw [hρ, Option.bind_some] at hrm
    obtain ⟨_, _, hM'_self, hM'_other⟩ := Command.apply_eq_some_iff.mp hρ
    by_cases hρσ : ρ = σ
    · subst hρσ
      have hag : ∀ n, (M' n).tp = (M n).tp := fun n ↦
        if hn : n = ρ.node then by subst hn; rw [hM'_self, ← Command.outType_def, hMtp]
        else congrArg FsValue.tp (hM'_other n hn)
      simpa [List.filter_cons] using ih M (fun x hx ↦ hrsub x (List.mem_cons_of_mem ρ hx)) hMtp
        ((evalSeq_ne_none_of_agree_tp_all hag).mp hrm)
    · have hne : ρ.node ≠ σ.node := fun h ↦ hρσ (hsim.eq_of_mem_of_node_eq (hrsub ρ (by simp)) hσ h)
      have he_f := ih M' (fun x hx ↦ hrsub x (List.mem_cons_of_mem ρ hx))
        (by rw [hM'_other σ.node hne.symm, hMtp]) hrm
      have hf : ((ρ :: r').filter fun x ↦ decide (x ≠ σ)) =
          ρ :: (r'.filter fun x ↦ decide (x ≠ σ)) := by simp [hρσ]
      rw [hf, evalSeq_ofList_cons, hρ, Option.bind_some]; exact he_f
  have hmain : ∀ (k : ℕ) (l : List (Command N D F E)) (Ψ : Filesystem T D F E),
      l.length = k → (∀ τ ∈ l, τ ∈ α.toList) → evalSeq T (FreeMonoid.ofList l) Ψ ≠ none →
      ∃ δ : CommandSeq N D F E,
        Simple δ ∧ (∀ τ, τ ∈ δ.toList ↔ τ ∈ l) ∧ evalSeq T δ Ψ ≠ none := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro l Ψ hlen hlsub he; cases l with
    | nil => exact ⟨1, Simple.one, fun τ ↦ by simp, by simp⟩
    | cons σ t =>
      rw [evalSeq_ofList_cons] at he
      cases happ : σ.apply T Ψ with | none => simp [happ] at he | some Ψ' =>
      rw [happ, Option.bind_some] at he
      have hf := h_drop σ (hlsub σ (by simp)) t Ψ' (fun x hx ↦ hlsub x (List.mem_cons_of_mem σ hx))
        (by rw [Command.apply_val_self happ, Command.outType_def]) he
      obtain ⟨δ, hsimδ, hmemδ, heδ⟩ := ih _
        (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [← hlen]; simp)) _ Ψ' rfl
        (fun x hx ↦ hlsub x (List.mem_cons_of_mem σ (List.mem_filter.mp hx).1)) hf
      refine ⟨FreeMonoid.of σ * δ, Simple.of_mul.mpr ⟨fun ω hω heqn ↦ ?_, hsimδ⟩, fun τ ↦ ?_, ?_⟩
      · have hωf := (hmemδ ω).mp hω
        rw [List.mem_filter, decide_eq_true_eq] at hωf
        exact hωf.2 (hsim.eq_of_mem_of_node_eq
          (hlsub ω (List.mem_cons_of_mem σ hωf.1)) (hlsub σ (by simp)) heqn)
      · simp only [FreeMonoid.toList_of_mul, List.mem_cons, hmemδ, List.mem_filter,
          decide_eq_true_eq]
        tauto
      · rw [evalSeq_of_mul, happ, Option.bind_some]; exact heδ
  exact hmain γ.toList.length γ.toList Φ rfl hsub (by simpa [FreeMonoid.ofList_toList] using heval)

private theorem isUp_leader_chain' {T : NodeStructure N} {β : CommandSeq N D F E}
    {x : Command N D F E} (hx : x ∈ β.toList) (hxu : x.IsUp) :
    ∃ x₀, IsLeader T β x₀ ∧ x₀.IsUp ∧ T.le x₀.node x.node ∧
      (x₀ = x ∨ Relation.TransGen (OrderRel T) x₀ x) := by
  classical
  have hnodup : ∀ {l : List (Command N D F E)}, OrderChain T l → l.Nodup := by
    intro l hc; induction l with | nil => exact .nil | cons a r ih =>
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih (orderChain_iff.mpr (orderChain_iff.mp hc).tail)⟩
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ha
    have hsplit : ((a :: r₁) ++ a :: r₂).IsChain (OrderRel T) := by simpa using hc
    exact OrderRel.no_cycle a ((orderChain_iff.mpr
      (List.isChain_split.mp hsplit).1).transGen_of_ends (by simp) rfl List.getLast?_concat)
  have hstep : ∀ k, (∃ x₀, IsLeader T β x₀ ∧ (x₀ = x ∨ Relation.TransGen (OrderRel T) x₀ x)) ∨
      ∃ l : List (Command N D F E), l.length = k + 1 ∧
        (∀ ω ∈ l, ω ∈ β.toList) ∧ OrderChain T l ∧ l.getLast? = some x := by
    intro k; induction k with
    | zero => exact Or.inr ⟨[x], rfl, fun ω hω ↦ by simp_all, OrderChain.singleton T x, rfl⟩
    | succ k ih =>
      rcases ih with hex | ⟨l, hlen, hlmem, hlchain, hlast⟩
      · exact Or.inl hex
      · rcases l with _ | ⟨a, l'⟩
        · simp at hlen
        · by_cases hla : IsLeader T β a
          · rcases l' with _ | _
            · exact Or.inl ⟨a, hla, Or.inl (by simpa using hlast)⟩
            · exact Or.inl ⟨a, hla, Or.inr (hlchain.transGen_of_ends (by simp) rfl hlast)⟩
          · rw [isLeader_iff] at hla; push Not at hla
            obtain ⟨ρ, hρm, hord⟩ := hla (hlmem a (by simp))
            exact Or.inr ⟨ρ :: a :: l', by simp [hlen],
              fun ω hω ↦ (List.mem_cons.mp hω).elim (fun h ↦ h ▸ hρm) (hlmem ω),
              hlchain.cons_cons hord, by simpa using hlast⟩
  rcases hstep β.toList.length with ⟨x₀, hl, hrel⟩ | ⟨l, hlen, hlmem, hlchain, _⟩
  · rcases hrel with rfl | htr
    · exact ⟨x₀, hl, hxu, T.le_refl _, Or.inl rfl⟩
    · exact (transGen_orderRel_dir htr).elim
        (fun ⟨_, hxd, _⟩ ↦ absurd ⟨hxu, hxd⟩ (Command.not_isUp_and_isDown x))
        fun ⟨hau, _, hlt'⟩ ↦ ⟨x₀, hl, hau, T.le_of_lt hlt', Or.inr htr⟩
  · have hcard := Finset.card_le_card (s := l.toFinset) (t := β.toList.toFinset) fun y hy ↦
      List.mem_toFinset.mpr (hlmem y (List.mem_toFinset.mp hy))
    rw [List.toFinset_card_of_nodup (hnodup hlchain), hlen] at hcard
    have := List.toFinset_card_le β.toList; omega

private theorem orderChain_mem_right_of_append {T : NodeStructure N}
    {A B : CommandSeq N D F E} {m : List (Command N D F E)} {b : Command N D F E}
    (hhonAB : HonorsOrder T (A * B)) (hcm : OrderChain T m)
    (hm : ∀ ω ∈ m, ω ∈ (A * B).toList) (hhead : m.head? = some b) (hb : b ∈ B.toList) :
    ∀ ω ∈ m, ω ∈ B.toList := by
  rw [honorsOrder_iff, FreeMonoid.toList_mul, List.pairwise_append] at hhonAB
  induction m generalizing b with | nil => simp at hhead | cons x r ih =>
  intro ω hω; simp only [List.head?_cons, Option.some.injEq] at hhead; subst x
  rcases List.mem_cons.mp hω with rfl | hωr
  · exact hb
  · cases r with | nil => simp at hωr | cons y r' =>
    rw [orderChain_iff, List.isChain_cons_cons] at hcm
    have hym := hm y (by simp); rw [FreeMonoid.toList_mul, List.mem_append] at hym
    exact ih (orderChain_iff.mpr hcm.2) (fun z hz ↦ hm z (List.mem_cons_of_mem b hz)) rfl
      (hym.elim (fun hyA ↦ absurd hcm.1 (hhonAB.2.2 y hyA b hb)) id) ω hωr

end SharedHelpers

section ReconcilerDefs

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Two command sequences `α` and `β` act on disjoint sets of nodes. -/
def DisjointNodes (α β : CommandSeq N D F E) : Prop :=
  ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node

theorem disjointNodes_def (α β : CommandSeq N D F E) :
    DisjointNodes α β = (∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node) := by
  unfold DisjointNodes; rfl

@[simp]
theorem disjointNodes_iff {α β : CommandSeq N D F E} :
    DisjointNodes α β ↔ ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, σ.node ≠ τ.node := by
  unfold DisjointNodes; rfl

theorem DisjointNodes.symm {α β : CommandSeq N D F E} (h : DisjointNodes α β) :
    DisjointNodes β α := fun τ hτ σ hσ ↦ (h σ hσ τ hτ).symm

/-- `β'` is a reconciler for `α` over `β` if it consists of commands from `β`,
`{α, β} ⊨ α * β'`, and `β'` never overrides any local change made by `α` when both `α` and `β`
succeed. -/
def IsReconciler (T : NodeStructure N) (α β β' : CommandSeq N D F E) : Prop :=
  (∀ τ ∈ β'.toList, τ ∈ β.toList) ∧
    Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
      (↑(α * β') : CommandWord N D F E) ∧
    (∀ Φ ψ₁ ψ' : Filesystem T D F E,
      evalSeq T α Φ = some ψ₁ → evalSeq T β Φ ≠ none →
      evalSeq T (α * β') Φ = some ψ' → ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node)

theorem isReconciler_def (T : NodeStructure N) (α β β' : CommandSeq N D F E) :
    IsReconciler T α β β' =
      ((∀ τ ∈ β'.toList, τ ∈ β.toList) ∧
        Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
          (↑(α * β') : CommandWord N D F E) ∧
        (∀ Φ ψ₁ ψ' : Filesystem T D F E,
          evalSeq T α Φ = some ψ₁ → evalSeq T β Φ ≠ none →
          evalSeq T (α * β') Φ = some ψ' → ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node)) := by
  unfold IsReconciler; rfl

@[simp]
theorem isReconciler_iff {T : NodeStructure N} {α β β' : CommandSeq N D F E} :
    IsReconciler T α β β' ↔
      (∀ τ ∈ β'.toList, τ ∈ β.toList) ∧
        Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
          (↑(α * β') : CommandWord N D F E) ∧
        (∀ Φ ψ₁ ψ' : Filesystem T D F E,
          evalSeq T α Φ = some ψ₁ → evalSeq T β Φ ≠ none →
          evalSeq T (α * β') Φ = some ψ' → ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node) := by
  unfold IsReconciler; rfl

/-- Executing a node-disjoint suffix `β'` after `α` preserves every local change made by `α`. -/
theorem preserves_left_of_disjointNodes {T : NodeStructure N} {α β' : CommandSeq N D F E}
    (hdisj : DisjointNodes α β') {Φ ψ₁ ψ' : Filesystem T D F E}
    (h1 : evalSeq T α Φ = some ψ₁) (h2 : evalSeq T (α * β') Φ = some ψ')
    {σ : Command N D F E} (hσ : σ ∈ α.toList) : ψ' σ.node = ψ₁ σ.node := by
  rw [evalSeq_mul, h1, Option.bind_some] at h2
  exact evalSeq_val_of_not_mem_nodes'' h2 fun hm ↦
    let ⟨τ, hτ, hτn⟩ := List.mem_map.mp hm; hdisj σ hσ τ hτ hτn.symm

/-- Construct a semantic reconciler from subset, node-disjointness, and applicability. -/
theorem IsReconciler.of_disjointNodes {T : NodeStructure N} {α β β' : CommandSeq N D F E}
    (hsub : ∀ τ ∈ β'.toList, τ ∈ β.toList) (hdisj : DisjointNodes α β')
    (hmod : Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
      (↑(α * β') : CommandWord N D F E)) : IsReconciler T α β β' :=
  ⟨hsub, hmod, fun _ _ _ h1 _ h3 _ hσ ↦ preserves_left_of_disjointNodes hdisj h1 h3 hσ⟩

/-- Any reconciler `β'` preserves every local change made by `α` whenever both `α` and `β`
succeed on `Φ`. -/
theorem IsReconciler.preserves_left {T : NodeStructure N} {α β β' : CommandSeq N D F E}
    (hrec : IsReconciler T α β β') {Φ ψ₁ ψ' : Filesystem T D F E}
    (h1 : evalSeq T α Φ = some ψ₁) (h2 : evalSeq T β Φ ≠ none)
    (h3 : evalSeq T (α * β') Φ = some ψ')
    {σ : Command N D F E} (hσ : σ ∈ α.toList) : ψ' σ.node = ψ₁ σ.node :=
  hrec.2.2 Φ ψ₁ ψ' h1 h2 h3 σ hσ

/-- Two sequences `α, β` are confluent if they are refluent and admit reconcilers `β', α'`
producing identical results whenever both `α` and `β` succeed. -/
def Confluent (T : NodeStructure N) (α β : CommandSeq N D F E) : Prop :=
  Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ∧
    ∃ β' α' : CommandSeq N D F E, IsReconciler T α β β' ∧ IsReconciler T β α α' ∧
      ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
        evalSeq T (α * β') Φ = evalSeq T (β * α') Φ

theorem confluent_def (T : NodeStructure N) (α β : CommandSeq N D F E) :
    Confluent T α β = (Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ∧
      ∃ β' α' : CommandSeq N D F E, IsReconciler T α β β' ∧ IsReconciler T β α α' ∧
        ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
          evalSeq T (α * β') Φ = evalSeq T (β * α') Φ) := by
  unfold Confluent; rfl

@[simp]
theorem confluent_iff {T : NodeStructure N} {α β : CommandSeq N D F E} :
    Confluent T α β ↔ Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) ∧
      ∃ β' α' : CommandSeq N D F E, IsReconciler T α β β' ∧ IsReconciler T β α α' ∧
        ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
          evalSeq T (α * β') Φ = evalSeq T (β * α') Φ := by
  unfold Confluent; rfl

end ReconcilerDefs

section ConfluentDisjoint

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem simple_mul_of_disjointNodes {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β) (hdisj : DisjointNodes α β) : Simple (α * β) := by
  rw [simple_iff, FreeMonoid.toList_mul, List.map_append, List.nodup_append]
  exact ⟨simple_iff.mp hsimα, simple_iff.mp hsimβ, fun _ h1 _ h2 hnm ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp h1; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp h2
    exact hdisj σ hσ τ hτ hnm⟩

private theorem wequiv_comm_of_seqIndep_of_disjointNodes {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (hdisj : DisjointNodes α β) (hind : SeqIndep T α β)
    (hnzα : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0) :
    ¬ Wequiv T (↑(α * β) : CommandWord N D F E) 0 ∧
      Wequiv T (↑(α * β) : CommandWord N D F E) (↑(β * α) : CommandWord N D F E) := by
  rw [seqIndep_iff] at hind
  have hsim_ab := simple_mul_of_disjointNodes hsimα hsimβ hdisj
  have hhon_ab : HonorsOrder T (α * β) := by
    rw [honorsOrder_iff, FreeMonoid.toList_mul, List.pairwise_append]
    exact ⟨honorsOrder_iff.mp (struct_thm_a hsimα hnzα),
      honorsOrder_iff.mp (struct_thm_a hsimβ hnzβ),
      fun σ hσ τ hτ hord ↦ not_indep_of_orderRel hord (hind σ hσ τ hτ).symm⟩
  have hhon_ba : HonorsOrder T (β * α) := by
    rw [honorsOrder_iff, FreeMonoid.toList_mul, List.pairwise_append]
    exact ⟨honorsOrder_iff.mp (struct_thm_a hsimβ hnzβ),
      honorsOrder_iff.mp (struct_thm_a hsimα hnzα),
      fun τ hτ σ hσ hord ↦ not_indep_of_orderRel hord (hind σ hσ τ hτ)⟩
  have hset_ab : IsSimpleSet T { ω | ω ∈ (α * β).toList } := by
    refine isSimpleSet_iff.mpr
      ⟨fun _ _ ha hb hn ↦ hsim_ab.eq_of_mem_of_node_eq ha hb hn, fun a b ha hb hab ↦ ?_⟩
    simp only [FreeMonoid.toList_mul, List.mem_append, Set.mem_ofPred_eq] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ((isSimpleSet_iff.mp (struct_thm_c hsimα hnzα)).2 ha hb hab).imp id
        fun ⟨l, hl, hc, he⟩ ↦ ⟨l, fun ω hω ↦ List.mem_append_left _ (hl ω hω), hc, he⟩
    · exact Or.inl (hind a ha b hb)
    · exact Or.inl (hind b hb a ha).symm
    · exact ((isSimpleSet_iff.mp (struct_thm_c hsimβ hnzβ)).2 ha hb hab).imp id
        fun ⟨l, hl, hc, he⟩ ↦ ⟨l, fun ω hω ↦ List.mem_append_right _ (hl ω hω), hc, he⟩
  have hnz_ab := struct_thm_d hset_ab hsim_ab hhon_ab
  exact ⟨hnz_ab, wequiv_of_perm_of_honorsOrder hsim_ab hnz_ab
    (by rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]; exact List.perm_append_comm) hhon_ba⟩

private theorem evalSeq_mul_ne_none_of_seqIndep_of_disjointNodes {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (hdisj : DisjointNodes α β) (hind : SeqIndep T α β) {Φ : Filesystem T D F E}
    (heα : evalSeq T α Φ ≠ none) (heβ : evalSeq T β Φ ≠ none) :
    evalSeq T (α * β) Φ ≠ none := by
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none heα
  have hnzβ := not_wequiv_zero_of_evalSeq_ne_none heβ
  have hcα := (nonBreaking_evalSeq_iff hsimα hnzα Φ).mp heα
  have hcβ := (nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp heβ
  have hnz_ab := (wequiv_comm_of_seqIndep_of_disjointNodes hsimα hsimβ hdisj hind hnzα hnzβ).1
  refine (nonBreaking_evalSeq_iff (simple_mul_of_disjointNodes hsimα hsimβ hdisj) hnz_ab Φ).mpr
    (nonBreakingCond_iff.mpr fun ω hω ↦ ?_)
  have lift {γ : CommandSeq N D F E} (hsub : ∀ x ∈ γ.toList, x ∈ (α * β).toList)
      (hc : NonBreakingCond T γ Φ) (hωγ : ω ∈ γ.toList) :
      (Φ ω.node).tp = ω.inType ∧
        (IsLeader T (α * β) ω → ω.inType = .empty ∧ (ω.outType = .file ∨ ω.outType = .dir) →
          ∀ a, T.lt a ω.node → (Φ a).tp = .dir) ∧
        (ω.inType = .dir ∧ (ω.outType = .file ∨ ω.outType = .empty) →
          ∀ b, T.lt ω.node b → b ∉ (α * β).toList.map Command.node → (Φ b).tp = .empty) := by
    obtain ⟨h1, h2, h3⟩ := (nonBreakingCond_iff.mp hc) ω hωγ
    exact ⟨h1, fun hl hty a hlt ↦ h2 (isLeader_iff.mpr ⟨hωγ, fun x hx ↦
        (isLeader_iff.mp hl).2 x (hsub x hx)⟩) hty a hlt,
      fun hty b hlt hb ↦ h3 hty b hlt fun hm ↦ hb <|
        let ⟨x, hx, hxn⟩ := List.mem_map.mp hm; List.mem_map.mpr ⟨x, hsub x hx, hxn⟩⟩
  rw [FreeMonoid.toList_mul, List.mem_append] at hω
  exact hω.elim (lift (fun _ h ↦ by rw [FreeMonoid.toList_mul]; exact List.mem_append_left _ h) hcα)
    (lift (fun _ h ↦ by rw [FreeMonoid.toList_mul]; exact List.mem_append_right _ h) hcβ)

private theorem seqIndepCmd_of_dir_or_empty_of_disjointNodes {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (hdisj : DisjointNodes α β) {Φ : Filesystem T D F E}
    (heα : evalSeq T α Φ ≠ none) (heβ : evalSeq T β Φ ≠ none)
    {σ : Command N D F E} (hσ : σ ∈ α.toList)
    (hde : (σ.inType = .dir ∧ σ.outType = .dir) ∨ (σ.inType = .empty ∧ σ.outType = .empty)) :
    SeqIndepCmd T β σ := by
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none heα
  have hnzβ := not_wequiv_zero_of_evalSeq_ne_none heβ
  have hcα := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimα hnzα Φ).mp heα)
  have hcβ := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp heβ)
  rw [seqIndepCmd_iff]; intro τ hτ
  have hne : τ.node ≠ σ.node := (hdisj σ hσ τ hτ).symm
  by_cases hle1 : T.le τ.node σ.node
  · have hlt : T.lt τ.node σ.node := (T.le_iff_eq_or_lt.mp hle1).elim (absurd · hne) id
    rcases hde with ⟨hσi, _⟩ | hσe
    · have hΦσ : (Φ σ.node).tp = .dir := by rw [(hcα σ hσ).1, hσi]
      have hτi : τ.inType = .dir := by
        rw [← (hcβ τ hτ).1]; exact Φ.isTree.tp_eq_dir_of_lt hlt (by rw [hΦσ]; decide)
      cases hτo : τ.outType with
      | dir => exact indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inl ⟨hτi, hτo⟩⟩)⟩
      | file | empty =>
        have hnot : σ.node ∉ β.toList.map Command.node := fun hm ↦
          let ⟨ω, hω, hωn⟩ := List.mem_map.mp hm; hdisj σ hσ ω hω hωn.symm
        have hΦe := (hcβ τ hτ).2.2 ⟨hτi, by rw [hτo]; simp⟩ σ.node hlt hnot
        rw [hΦσ] at hΦe; cases hΦe
    · exact indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inr hσe⟩)⟩
  · by_cases hle2 : T.le σ.node τ.node
    · have hlt : T.lt σ.node τ.node := (T.le_iff_eq_or_lt.mp hle2).elim (absurd ·.symm hne) id
      rcases hde with hσd | ⟨hσi, _⟩
      · exact indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inl hσd⟩)⟩
      · have hΦσ : (Φ σ.node).tp = .empty := by rw [(hcα σ hσ).1, hσi]
        have hτi : τ.inType = .empty := by
          rw [← (hcβ τ hτ).1]; exact Φ.isTree.tp_eq_empty_of_lt hlt (by rw [hΦσ]; decide)
        cases hτo : τ.outType with
        | empty => exact indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inr ⟨hτi, hτo⟩⟩)⟩
        | file | dir =>
          exfalso
          have hnot : ∀ ω ∈ β.toList, ω.node ≠ σ.node := fun ω hω e ↦ hdisj σ hσ ω hω e.symm
          obtain ⟨τ₀, hlead, h0u, h0le, hrel⟩ :=
            isUp_leader_chain' hτ (by rw [Command.isUp_iff, hτi, hτo]; decide)
          rcases T.comparable_of_le_of_le (T.le_of_lt hlt) h0le with hle | hle
          · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt_στ₀
            · exact hnot τ₀ (isLeader_iff.mp hlead).1 heq.symm
            · have h0i : τ₀.inType = .empty := by
                rw [← (hcβ τ₀ (isLeader_iff.mp hlead).1).1]
                exact Φ.isTree.tp_eq_empty_of_lt hlt_στ₀ (by rw [hΦσ]; decide)
              have h0o : τ₀.outType = .file ∨ τ₀.outType = .dir := by
                rw [Command.isUp_iff, h0i] at h0u
                cases ho : τ₀.outType <;> rw [ho] at h0u <;> simp_all
              have hΦd := (hcβ τ₀ (isLeader_iff.mp hlead).1).2.1 hlead ⟨h0i, h0o⟩ σ.node hlt_στ₀
              rw [hΦσ] at hΦd; cases hΦd
          · rcases hrel with rfl | htr
            · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt hle)
            · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt_τ₀σ
              · exact hnot τ₀ (isLeader_iff.mp hlead).1 heq
              · obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimβ hnzβ
                  (isLeader_iff.mp hlead).1 hτ (transGen_orderRel_prop htr).1
                  (transGen_orderRel_prop htr).2.2.2.2.1
                obtain ⟨ω, hω, hωn, _⟩ := hmid σ.node (Or.inl ⟨hlt_τ₀σ, hlt⟩)
                exact hnot ω hω hωn
    · exact indep_iff.mpr ⟨hne, Or.inl (T.indepNodes_iff.mpr ⟨hle1, hle2⟩)⟩

private theorem mem_reconciler_of_structural_or_file [Nontrivial F] {T : NodeStructure N}
    {α β β' α' : CommandSeq N D F E} (hsimα : Simple α)
    (hrec₁ : IsReconciler T α β β') (hrec₂ : IsReconciler T β α α')
    (heq : ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
      evalSeq T (α * β') Φ = evalSeq T (β * α') Φ)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    {σ : Command N D F E} (hσ : σ ∈ α.toList) (hnotβ : σ.node ∉ β.toList.map Command.node)
    (hkind : σ.IsStructural ∨ (σ.inType = .file ∧ σ.outType = .file)) : σ ∈ α'.toList := by
  by_contra hnot_α'
  have hnα' : σ.node ∉ α'.toList.map Command.node := fun hm ↦
    let ⟨ρ, hρ, hρn⟩ := List.mem_map.mp hm
    hnot_α' (hsimα.eq_of_mem_of_node_eq (hrec₂.1 ρ hρ) hσ hρn ▸ hρ)
  have hnβ' : σ.node ∉ β'.toList.map Command.node := fun hm ↦
    let ⟨τ, hτ, hτn⟩ := List.mem_map.mp hm; hnotβ (List.mem_map.mpr ⟨τ, hrec₁.1 τ hτ, hτn⟩)
  have val_at_fs : ∀ (Φ : Filesystem T D F E),
      evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none → Φ σ.node = σ.outVal := by
    intro Φ hΦα hΦβ
    obtain ⟨ψ₁, hψ₁⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hrec₁.2.1 hΦα hΦβ)
    have hψ₂ : evalSeq T (β * α') Φ = some ψ₁ := (heq Φ hΦα hΦβ).symm.trans hψ₁
    rw [evalSeq_mul] at hψ₁ hψ₂
    cases h1 : evalSeq T α Φ with | none => simp [h1] at hΦα | some ψα =>
    cases h2 : evalSeq T β Φ with | none => simp [h2] at hΦβ | some ψβ =>
    rw [h1, Option.bind_some] at hψ₁; rw [h2, Option.bind_some] at hψ₂
    have hv1 := (evalSeq_val_of_not_mem_nodes'' hψ₁ hnβ').trans
      (evalSeq_val_of_mem_of_simple'' hsimα h1 hσ)
    have hv2 := (evalSeq_val_of_not_mem_nodes'' hψ₂ hnα').trans
      (evalSeq_val_of_not_mem_nodes'' h2 hnotβ)
    exact hv2.symm.trans hv1
  obtain ⟨Φ, hΦα, hΦβ⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦα hΦβ
  have hΦ_eq := val_at_fs Φ hΦα hΦβ
  rcases hkind with hstr | ⟨_, hfo⟩
  · have hnzα := not_wequiv_zero_of_evalSeq_ne_none hΦα
    have hΦtp := (nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimα hnzα Φ).mp hΦα) σ hσ).1
    rw [hΦ_eq, ← Command.outType_def] at hΦtp
    exact Command.isStructural_iff.mp hstr hΦtp.symm
  · cases hout : σ.outVal with
    | dir _ => rw [Command.outType_def, hout] at hfo; cases hfo
    | empty _ => rw [Command.outType_def, hout] at hfo; cases hfo
    | file f =>
      obtain ⟨f', hf'⟩ := exists_ne f; classical
      have htp_eq : (FsValue.file f' : FsValue D F E).tp = (Φ σ.node).tp := by
        rw [hΦ_eq, hout]; rfl
      let Φ' := Φ.update σ.node (.file f') (T.isTree_update_of_tp_eq htp_eq)
      have hag : ∀ k : N, (Φ' k).tp = (Φ k).tp := fun k ↦
        if hk : k = σ.node then by subst hk; simp [Φ', htp_eq] else by simp [Φ', hk]
      have hΦ'_eq := val_at_fs Φ' ((evalSeq_ne_none_of_agree_tp_all hag).mpr hΦα)
        ((evalSeq_ne_none_of_agree_tp_all hag).mpr hΦβ)
      simp only [Φ', Filesystem.update_apply, ↓reduceIte, hout, FsValue.file.injEq] at hΦ'_eq
      exact hf' hΦ'_eq

private theorem seqIndep_of_factors_cover {T : NodeStructure N}
    {γ₁ γ₂ δ₁ δ₂ : CommandSeq N D F E} (hsim₁ : Simple γ₁) (hsim₂ : Simple γ₂)
    (hdisj : DisjointNodes γ₁ γ₂)
    (hsim₁' : Simple δ₁) (hsub₁ : ∀ x ∈ δ₁.toList, x ∈ γ₁.toList)
    (hsim₂' : Simple δ₂) (hsub₂ : ∀ y ∈ δ₂.toList, y ∈ γ₂.toList)
    (hstr₁ : ∀ σ ∈ γ₁.toList, σ.IsStructural → σ ∈ δ₁.toList)
    (hstr₂ : ∀ τ ∈ γ₂.toList, τ.IsStructural → τ ∈ δ₂.toList)
    (hfile₁ : ∀ σ ∈ γ₁.toList, σ.inType = .file ∧ σ.outType = .file → σ ∈ δ₁.toList)
    (hfile₂ : ∀ τ ∈ γ₂.toList, τ.inType = .file ∧ τ.outType = .file → τ ∈ δ₂.toList)
    {Φ : Filesystem T D F E} (he₁ : evalSeq T γ₁ Φ ≠ none) (he₂ : evalSeq T γ₂ Φ ≠ none)
    (he₁₂ : evalSeq T (γ₁ * δ₂) Φ ≠ none) (he₂₁ : evalSeq T (γ₂ * δ₁) Φ ≠ none) :
    SeqIndep T γ₁ γ₂ := by
  have hdisj₁₂ : DisjointNodes γ₁ δ₂ := fun σ hσ τ hτ ↦ hdisj σ hσ τ (hsub₂ τ hτ)
  have hdisj₂₁ : DisjointNodes γ₂ δ₁ := fun τ hτ σ hσ ↦ (hdisj σ (hsub₁ σ hσ) τ hτ).symm
  have hsim₁₂ := simple_mul_of_disjointNodes hsim₁ hsim₂' hdisj₁₂
  have hsim₂₁ := simple_mul_of_disjointNodes hsim₂ hsim₁' hdisj₂₁
  have hnz₁₂ := not_wequiv_zero_of_evalSeq_ne_none he₁₂
  have hnz₂₁ := not_wequiv_zero_of_evalSeq_ne_none he₂₁
  have hhon₁₂ := struct_thm_a hsim₁₂ hnz₁₂; have hhon₂₁ := struct_thm_a hsim₂₁ hnz₂₁
  have kind_or (x : Command N D F E) :
      ((x.inType = .dir ∧ x.outType = .dir) ∨ (x.inType = .empty ∧ x.outType = .empty)) ∨
        (x.IsStructural ∨ (x.inType = .file ∧ x.outType = .file)) := by
    by_cases hstr : x.IsStructural
    · exact Or.inr (Or.inl hstr)
    · have htr : x.inType = x.outType := by_contra fun h ↦ hstr (Command.isStructural_iff.mpr h)
      rw [← htr]; cases x.inType <;> simp
  rw [seqIndep_iff]; intro σ hσ τ hτ
  rcases kind_or σ with hde | hsf₁
  · exact ((seqIndepCmd_iff.mp
      (seqIndepCmd_of_dir_or_empty_of_disjointNodes hsim₁ hsim₂ hdisj he₁ he₂ hσ hde)) τ hτ).symm
  · rcases kind_or τ with hde | hsf₂
    · exact (seqIndepCmd_iff.mp (seqIndepCmd_of_dir_or_empty_of_disjointNodes hsim₂ hsim₁
        hdisj.symm he₂ he₁ hτ hde)) σ hσ
    · have hσ' := hsf₁.elim (hstr₁ σ hσ) (hfile₁ σ hσ)
      have hτ' := hsf₂.elim (hstr₂ τ hτ) (hfile₂ τ hτ)
      by_contra hnind
      obtain ⟨l, hl2, hlmem, hlchain, hends⟩ := exists_orderChain_of_not_indep hsim₁₂ hnz₁₂
        (by rw [FreeMonoid.toList_mul]; exact List.mem_append_left _ hσ)
        (by rw [FreeMonoid.toList_mul]; exact List.mem_append_right _ hτ')
        (hdisj σ hσ τ hτ) hnind
      have hl21 : ∀ ω ∈ l, ω ∈ (γ₂ * δ₁).toList := fun ω hω ↦ by
        have hm := hlmem ω hω; rw [FreeMonoid.toList_mul, List.mem_append] at hm ⊢
        exact hm.elim (fun h1 ↦ Or.inr (hstr₁ ω h1 (hlchain.isStructural_of_mem hl2 hω)))
          (fun h2 ↦ Or.inl (hsub₂ ω h2))
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · exact hdisj₂₁ τ hτ τ
          (orderChain_mem_right_of_append hhon₂₁ hlchain hl21 hh hσ' τ (List.mem_of_getLast? hl))
          rfl
      · exact hdisj₁₂ σ hσ σ
          (orderChain_mem_right_of_append hhon₁₂ hlchain hlmem hh hτ' σ (List.mem_of_getLast? hl))
          rfl

private theorem seqIndep_of_reconciler_factors [Nontrivial F] {T : NodeStructure N}
    {α β β' α' γ₁ γ₂ : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (hrec₁ : IsReconciler T α β β') (hrec₂ : IsReconciler T β α α')
    (heq : ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
      evalSeq T (α * β') Φ = evalSeq T (β * α') Φ)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hsim₁ : Simple γ₁) (hsim₂ : Simple γ₂) (hdisj : DisjointNodes γ₁ γ₂)
    (hsub₁ : ∀ x ∈ γ₁.toList, x ∈ α.toList) (hsub₂ : ∀ y ∈ γ₂.toList, y ∈ β.toList)
    (hsubα' : ∀ x ∈ α'.toList, x ∈ γ₁.toList) (hsubβ' : ∀ y ∈ β'.toList, y ∈ γ₂.toList)
    (hnotβ : ∀ σ ∈ γ₁.toList, σ.node ∉ β.toList.map Command.node)
    (hnotα : ∀ τ ∈ γ₂.toList, τ.node ∉ α.toList.map Command.node)
    {Φ₀ ψ₁ ψ₂ : Filesystem T D F E}
    (he₁ : evalSeq T γ₁ Φ₀ = some ψ₁) (he₂ : evalSeq T γ₂ Φ₀ = some ψ₂)
    (he₁' : evalSeq T β' ψ₁ ≠ none) (he₂' : evalSeq T α' ψ₂ ≠ none) :
    SeqIndep T γ₁ γ₂ := by
  obtain ⟨α'', hsimα'', hsubα'', heα''⟩ := simple_evalSeq_of_subset hsim₁ hsubα' he₂'
  obtain ⟨β'', hsimβ'', hsubβ'', heβ''⟩ := simple_evalSeq_of_subset hsim₂ hsubβ' he₁'
  exact seqIndep_of_factors_cover hsim₁ hsim₂ hdisj
    hsimα'' (fun x hx ↦ hsubα' x ((hsubα'' x).mp hx))
    hsimβ'' (fun y hy ↦ hsubβ' y ((hsubβ'' y).mp hy))
    (fun σ hσ hs ↦ (hsubα'' σ).mpr <| mem_reconciler_of_structural_or_file hsimα
      hrec₁ hrec₂ heq href (hsub₁ σ hσ) (hnotβ σ hσ) (Or.inl hs))
    (fun τ hτ hs ↦ (hsubβ'' τ).mpr <| mem_reconciler_of_structural_or_file hsimβ
      hrec₂ hrec₁ (fun Ψ hΨβ hΨα ↦ (heq Ψ hΨα hΨβ).symm) href.symm
      (hsub₂ τ hτ) (hnotα τ hτ) (Or.inl hs))
    (fun σ hσ hf ↦ (hsubα'' σ).mpr <| mem_reconciler_of_structural_or_file hsimα
      hrec₁ hrec₂ heq href (hsub₁ σ hσ) (hnotβ σ hσ) (Or.inr hf))
    (fun τ hτ hf ↦ (hsubβ'' τ).mpr <| mem_reconciler_of_structural_or_file hsimβ
      hrec₂ hrec₁ (fun Ψ hΨβ hΨα ↦ (heq Ψ hΨα hΨβ).symm) href.symm
      (hsub₂ τ hτ) (hnotα τ hτ) (Or.inr hf))
    (Φ := Φ₀) (by simp [he₁]) (by simp [he₂])
    (by rw [evalSeq_mul, he₁, Option.bind_some]; exact heβ'')
    (by rw [evalSeq_mul, he₂, Option.bind_some]; exact heα'')

/-- Theorem ``: two node-disjoint non-breaking simple sequences `α` and `β`
under `[Nonempty D] [Nonempty E] [Nontrivial F]` are confluent iff `SeqIndep T α β`, in which case
`β` and `α` are reconcilers with `{α, β} ⊨ α * β ≡ β * α`. -/
theorem confluent_iff_seqIndep_of_disjointNodes [Nonempty D] [Nonempty E] [Nontrivial F]
    {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β) (hdisj : DisjointNodes α β)
    (hnbα : NonBreaking T (↑α : CommandWord N D F E))
    (hnbβ : NonBreaking T (↑β : CommandWord N D F E)) :
    (Confluent T α β ↔ SeqIndep T α β) ∧
      (SeqIndep T α β →
        IsReconciler T α β β ∧ IsReconciler T β α α ∧
          Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
            (↑(α * β) : CommandWord N D F E) ∧
          Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
            (↑(β * α) : CommandWord N D F E) ∧
          Wequiv T (↑(α * β) : CommandWord N D F E) (↑(β * α) : CommandWord N D F E) ∧
          ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
            evalSeq T (α * β) Φ = evalSeq T (β * α) Φ) := by
  have hnzα := (nonBreaking_coe_iff_not_wequiv_zero hsimα).mp hnbα
  have hnzβ := (nonBreaking_coe_iff_not_wequiv_zero hsimβ).mp hnbβ
  have himpl : SeqIndep T α β →
      IsReconciler T α β β ∧ IsReconciler T β α α ∧
        Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
          (↑(α * β) : CommandWord N D F E) ∧
        Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
          (↑(β * α) : CommandWord N D F E) ∧
        Wequiv T (↑(α * β) : CommandWord N D F E) (↑(β * α) : CommandWord N D F E) ∧
        ∀ Φ : Filesystem T D F E, evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none →
          evalSeq T (α * β) Φ = evalSeq T (β * α) Φ := by
    intro hind
    have hweq := (wequiv_comm_of_seqIndep_of_disjointNodes hsimα hsimβ hdisj hind hnzα hnzβ).2
    have hm_ab : Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
        (↑(α * β) : CommandWord N D F E) := (models_def _ _ _).mpr fun Ψ hΨ ↦ by
      rw [evalWord_coe]; exact evalSeq_mul_ne_none_of_seqIndep_of_disjointNodes hsimα hsimβ hdisj
        hind (by simpa [evalWord_coe] using hΨ ↑α (by simp))
        (by simpa [evalWord_coe] using hΨ ↑β (by simp))
    have hm_ba : Models T {(↑α : CommandWord N D F E), (↑β : CommandWord N D F E)}
        (↑(β * α) : CommandWord N D F E) := (models_def _ _ _).mpr fun Ψ hΨ ↦ by
      rw [evalWord_coe]; exact evalSeq_mul_ne_none_of_seqIndep_of_disjointNodes hsimβ hsimα
        hdisj.symm hind.symm (by simpa [evalWord_coe] using hΨ ↑β (by simp))
        (by simpa [evalWord_coe] using hΨ ↑α (by simp))
    have hm_ba' : Models T {(↑β : CommandWord N D F E), (↑α : CommandWord N D F E)}
        (↑(β * α) : CommandWord N D F E) :=
      (models_def _ _ _).mpr fun Ψ hΨ ↦ (models_def _ _ _).mp hm_ba Ψ fun δ hδ ↦ by
        rcases hδ with rfl | rfl <;> exact hΨ _ (by simp)
    exact ⟨IsReconciler.of_disjointNodes (fun _ h ↦ h) hdisj hm_ab,
      IsReconciler.of_disjointNodes (fun _ h ↦ h) hdisj.symm hm_ba',
      hm_ab, hm_ba, hweq, fun Ψ _ _ ↦ wequiv_evalSeq hweq Ψ⟩
  refine ⟨⟨?_, ?_⟩, himpl⟩
  · rintro ⟨href, β', α', hrec₁, hrec₂, heq⟩
    obtain ⟨Φ, hΦα, hΦβ⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦα hΦβ
    have hm1 := models_pair_evalSeq hrec₁.2.1 hΦα hΦβ
    have hm2 := models_pair_evalSeq hrec₂.2.1 hΦβ hΦα
    rw [evalSeq_mul] at hm1 hm2
    cases h1 : evalSeq T α Φ with | none => simp [h1] at hΦα | some ψα =>
    cases h2 : evalSeq T β Φ with | none => simp [h2] at hΦβ | some ψβ =>
    rw [h1, Option.bind_some] at hm1; rw [h2, Option.bind_some] at hm2
    exact seqIndep_of_reconciler_factors hsimα hsimβ hrec₁ hrec₂ heq href hsimα hsimβ hdisj
      (fun _ h ↦ h) (fun _ h ↦ h) hrec₂.1 hrec₁.1
      (fun σ hσ hm ↦ let ⟨τ, hτ, hτn⟩ := List.mem_map.mp hm; hdisj σ hσ τ hτ hτn.symm)
      (fun τ hτ hm ↦ let ⟨σ, hσ, hσn⟩ := List.mem_map.mp hm; hdisj σ hσ τ hτ hσn)
      h1 h2 hm1 hm2
  · intro hind
    obtain ⟨hrec₁, hrec₂, _, _, hweq, heq⟩ := himpl hind
    have hnz_ab := (wequiv_comm_of_seqIndep_of_disjointNodes hsimα hsimβ hdisj hind hnzα hnzβ).1
    obtain ⟨Φ, hΦ⟩ := (nonBreaking_iff T _).mp ((nonBreaking_coe_iff_not_wequiv_zero
      (simple_mul_of_disjointNodes hsimα hsimβ hdisj)).mpr hnz_ab)
    rw [evalWord_coe] at hΦ
    have hΦ_ba : evalSeq T (β * α) Φ ≠ none := by rw [← wequiv_evalSeq hweq Φ]; exact hΦ
    refine ⟨(refluent_iff _ _ _).mpr ⟨Φ,
      fun h ↦ by simp only [evalWord_coe] at h; simp [evalSeq_mul, h] at hΦ,
      fun h ↦ by simp only [evalWord_coe] at h; simp [evalSeq_mul, h] at hΦ_ba⟩,
      β, α, hrec₁, hrec₂, heq⟩

end ConfluentDisjoint

section ReconcilerSetAndAlgorithm

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Type-mismatch complement `\mintp{\alpha}{\beta}`: commands of `α` not in `capTp α β`. -/
def minusTp (α β : CommandSeq N D F E) : Set (Command N D F E) :=
  { σ | σ ∈ α.toList ∧ σ ∉ capTp α β }

theorem minusTp_def (α β : CommandSeq N D F E) :
    minusTp α β = { σ | σ ∈ α.toList ∧ σ ∉ capTp α β } := by unfold minusTp; rfl

@[simp]
theorem mem_minusTp_iff {α β : CommandSeq N D F E} {σ : Command N D F E} :
    σ ∈ minusTp α β ↔ σ ∈ α.toList ∧ σ ∉ capTp α β := by unfold minusTp; rfl

theorem mem_minusTp_iff_forall_cmdType {α β : CommandSeq N D F E} {σ : Command N D F E} :
    σ ∈ minusTp α β ↔ σ ∈ α.toList ∧ ∀ τ ∈ β.toList, σ.cmdType ≠ τ.cmdType := by
  simp only [mem_minusTp_iff, mem_capTp_iff, not_and, not_exists]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- The maximal reconciler command set `\R{\beta}{\alpha}` for `α` over `β`. -/
def reconcilerSet (T : NodeStructure N) (β α : CommandSeq N D F E) : Set (Command N D F E) :=
  { τ | τ ∈ minusTp β α ∧ ∀ σ ∈ minusTp α β, Indep T τ σ }

theorem reconcilerSet_def (T : NodeStructure N) (β α : CommandSeq N D F E) :
    reconcilerSet T β α = { τ | τ ∈ minusTp β α ∧ ∀ σ ∈ minusTp α β, Indep T τ σ } := by
  unfold reconcilerSet; rfl

@[simp]
theorem mem_reconcilerSet_iff {T : NodeStructure N} {β α : CommandSeq N D F E}
    {τ : Command N D F E} :
    τ ∈ reconcilerSet T β α ↔ τ ∈ minusTp β α ∧ ∀ σ ∈ minusTp α β, Indep T τ σ := by
  unfold reconcilerSet; rfl

/-- Ordered list of commands in `reconcilerSet T β α`, preserving the relative order of `β`. -/
noncomputable def reconcilerList (T : NodeStructure N) (β α : CommandSeq N D F E) :
    List (Command N D F E) :=
  let _ := Classical.propDecidable; β.toList.filter fun τ ↦ decide (τ ∈ reconcilerSet T β α)

theorem reconcilerList_def (T : NodeStructure N) (β α : CommandSeq N D F E) :
    reconcilerList T β α = let _ := Classical.propDecidable
      β.toList.filter fun τ ↦ decide (τ ∈ reconcilerSet T β α) := by unfold reconcilerList; rfl

@[simp]
theorem mem_reconcilerList_iff {T : NodeStructure N} {β α : CommandSeq N D F E}
    {τ : Command N D F E} : τ ∈ reconcilerList T β α ↔ τ ∈ reconcilerSet T β α := by
  unfold reconcilerList
  rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _), and_iff_right_iff_imp]
  exact fun h ↦ (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp h).1).1

theorem reconcilerList_sublist (T : NodeStructure N) (β α : CommandSeq N D F E) :
    (reconcilerList T β α).Sublist β.toList := by unfold reconcilerList; exact List.filter_sublist

/-- Canonical reconciler command sequence `\R{\beta}{\alpha}` ordered as in `β`. -/
noncomputable def reconcilerSeq (T : NodeStructure N) (β α : CommandSeq N D F E) :
    CommandSeq N D F E := FreeMonoid.ofList (reconcilerList T β α)

theorem reconcilerSeq_def (T : NodeStructure N) (β α : CommandSeq N D F E) :
    reconcilerSeq T β α = FreeMonoid.ofList (reconcilerList T β α) := by unfold reconcilerSeq; rfl

@[simp]
theorem toList_reconcilerSeq (T : NodeStructure N) (β α : CommandSeq N D F E) :
    (reconcilerSeq T β α).toList = reconcilerList T β α := by
  unfold reconcilerSeq; exact FreeMonoid.toList_ofList _

theorem mem_reconcilerSeq_iff {T : NodeStructure N} {β α : CommandSeq N D F E}
    {τ : Command N D F E} : τ ∈ (reconcilerSeq T β α).toList ↔ τ ∈ reconcilerSet T β α := by
  simp

theorem Simple.reconcilerSeq {T : NodeStructure N} {β α : CommandSeq N D F E} (hsim : Simple β) :
    Simple (reconcilerSeq T β α) :=
  Simple.sublist (by simpa using reconcilerList_sublist T β α) hsim

theorem HonorsOrder.reconcilerSeq {T : NodeStructure N} {β α : CommandSeq N D F E}
    (hhon : HonorsOrder T β) : HonorsOrder T (reconcilerSeq T β α) :=
  HonorsOrder.sublist (by simpa using reconcilerList_sublist T β α) hhon

theorem disjointNodes_of_subset_reconcilerSet {T : NodeStructure N}
    {α β β' : CommandSeq N D F E} (hsimβ : Simple β)
    (hsub : ∀ τ ∈ β'.toList, τ ∈ reconcilerSet T β α) : DisjointNodes α β' := by
  intro σ hσ τ hτ heq
  obtain ⟨hτmin, hτind⟩ := mem_reconcilerSet_iff.mp (hsub τ hτ)
  by_cases hσcap : σ ∈ capTp α β
  · obtain ⟨_, τ', hτ'β, htp⟩ := mem_capTp_iff.mp hσcap
    have hτ'n : τ'.node = τ.node := by
      have : σ.node = τ'.node := by simpa [Command.cmdType_def] using congrArg Prod.fst htp
      exact this.symm.trans heq
    have hτ'eq := hsimβ.eq_of_mem_of_node_eq hτ'β (mem_minusTp_iff.mp hτmin).1 hτ'n
    exact (mem_minusTp_iff.mp hτmin).2
      (mem_capTp_iff.mpr ⟨(mem_minusTp_iff.mp hτmin).1, σ, hσ, hτ'eq ▸ htp.symm⟩)
  · exact (hτind σ (mem_minusTp_iff.mpr ⟨hσ, hσcap⟩)).ne_node heq.symm

private def indepBool [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (τ σ : Command N D F E) : Bool :=
  decide (τ.node ≠ σ.node) &&
    ((decide (τ.node ≠ σ.node) && !decide (T.lt τ.node σ.node) && !decide (T.lt σ.node τ.node)) ||
      (decide (T.lt τ.node σ.node) && ((decide (τ.inType = .dir) && decide (τ.outType = .dir)) ||
        (decide (σ.inType = .empty) && decide (σ.outType = .empty)))) ||
      (decide (T.lt σ.node τ.node) && ((decide (σ.inType = .dir) && decide (σ.outType = .dir)) ||
        (decide (τ.inType = .empty) && decide (τ.outType = .empty)))))

private theorem indepBool_eq_true [DecidableEq N] {T : NodeStructure N} [DecidableRel T.lt]
    (τ σ : Command N D F E) : indepBool (T := T) τ σ = true ↔ Indep T τ σ := by
  unfold indepBool; rw [indep_iff]
  have hinc : (τ.node ≠ σ.node ∧ ¬ T.lt τ.node σ.node ∧ ¬ T.lt σ.node τ.node) ↔
      T.IndepNodes τ.node σ.node := by
    rw [T.indepNodes_iff, T.le_iff_eq_or_lt, T.le_iff_eq_or_lt]; tauto
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq]; rw [← hinc]; tauto

/-- Computable quadratic-time reconciler construction returning `(reconcilerList, steps)`. -/
def reconcilerAlgo [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    (β α : CommandSeq N D F E) : List (Command N D F E) × ℕ :=
  let cmdEq (σ τ : Command N D F E) : Bool :=
    decide (σ.node = τ.node ∧ σ.inType = τ.inType ∧ σ.outType = τ.outType)
  let αMin := α.toList.filter fun σ ↦ !β.toList.any (cmdEq σ)
  let βMin := β.toList.filter fun τ ↦ !α.toList.any (cmdEq τ)
  let res := βMin.filter fun τ ↦ αMin.all fun σ ↦ indepBool (T := T) τ σ
  (res, α.toList.length * β.toList.length + β.toList.length * α.toList.length +
    βMin.length * αMin.length)

theorem reconcilerAlgo_spec [DecidableEq N] (T : NodeStructure N) [DecidableRel T.lt]
    (β α : CommandSeq N D F E) :
    (reconcilerAlgo T β α).1 = reconcilerList T β α ∧
      (reconcilerAlgo T β α).2 ≤ 3 * α.toList.length * β.toList.length ∧
      (reconcilerAlgo T β α).2 ≤ (α.toList.length + β.toList.length) ^ 2 := by
  unfold reconcilerAlgo reconcilerList; dsimp only
  have hcmd (σ τ : Command N D F E) :
      decide (σ.node = τ.node ∧ σ.inType = τ.inType ∧ σ.outType = τ.outType) = true ↔
        σ.cmdType = τ.cmdType := by simp [Command.cmdType_def, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filter_filter]
    refine List.filter_congr fun τ hτ ↦ ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.all_eq_true,
      List.mem_filter, List.any_eq_true, not_exists, not_and, hcmd, indepBool_eq_true,
      @decide_eq_true_eq _ (Classical.propDecidable _), mem_reconcilerSet_iff,
      mem_minusTp_iff_forall_cmdType]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hτ, h2⟩, fun σ ⟨hs1, hs2⟩ ↦ h1 σ ⟨hs1, hs2⟩⟩,
      fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨fun σ ⟨hs1, hs2⟩ ↦ h1 σ ⟨hs1, hs2⟩, h2⟩⟩
  · refine le_trans (Nat.add_le_add_left
        (Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)) _) ?_
    rw [Nat.mul_comm β.toList.length α.toList.length, Nat.mul_assoc]; omega
  · refine le_trans (Nat.add_le_add_left
        (Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)) _) ?_
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm β.toList.length α.toList.length]
    rcases Nat.le_total α.toList.length β.toList.length with h | h
    · have := Nat.mul_le_mul_right β.toList.length h; omega
    · have := Nat.mul_le_mul_left α.toList.length h; omega

end ReconcilerSetAndAlgorithm

end

end Papers.arxiv_2110_06313
