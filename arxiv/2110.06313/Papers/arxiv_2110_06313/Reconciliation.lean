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
public import «Papers».arxiv_2110_06313.ReconcilerBasics

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Optimal Reconciler, General Confluence, and Strong Optimality

Formalizes the main reconciliation theorems of Section 8 (``) and Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms (see `Papers.arxiv_2110_06313.ReconcilerBasics` for `IsReconciler`, `Confluent`,
Theorem ``, `minusTp`, `reconcilerSet`, `reconcilerSeq`, and `reconcilerAlgo`,
and `Papers.arxiv_2110_06313.SyncPipeline` for Figure ``):
1. Theorem `` (`reconcilerSeq_isReconciler`,
   `subset_reconcilerSet_of_isReconciler`) and `wequiv_of_perm_reconcilerSet`.
2. Theorem `` (`confluent_iff_capTp_eq_and_indep`).
3. Theorem `` (`strong_optimality_of_reconcilerSeq`,
   `informal_reconciliation`) and a 4-node `String` filesystem instantiation
   (`fourNode_reconciliation_example`).

## Source correspondence

* Theorem ``: `reconcilerSeq_isReconciler`,
  `subset_reconcilerSet_of_isReconciler`, `subset_reconcilerSet_of_isReconciler_of_disjointNodes`,
  `subset_reconcilerSet_of_isReconciler_of_not_mem_capTp`.
* Theorem ``: `confluent_iff_capTp_eq_and_indep`.
* Theorem ``:
  `strong_optimality_of_reconcilerSeq`, `informal_reconciliation`.

## Formalization Notes

Under the semantic non-override definition of `IsReconciler`, an identical transient command
`σ ∈ α.toList ∩ β.toList` (`σ.IsTransient`) lies in `capTp β α` (hence outside
`reconcilerSet T β α`), yet executing `σ` after `α` leaves `α`'s output unchanged (`IsReconciler`
holds for `[σ]`, without overriding `α` or breaking every filesystem). See
`Papers.arxiv_2110_06313.Errata` (`errata5_reconciler_identical_transient_counterexample`) and
`README.md#formalization-notes` for the counterexample and the sharp repaired statements in
`subset_reconcilerSet_of_isReconciler`, `strong_optimality_of_reconcilerSeq`, and
`informal_reconciliation`.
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

private theorem simple_mul_of_disjointNodes {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β) (hdisj : DisjointNodes α β) : Simple (α * β) := by
  rw [simple_iff, FreeMonoid.toList_mul, List.map_append, List.nodup_append]
  exact ⟨simple_iff.mp hsimα, simple_iff.mp hsimβ, fun _ h1 _ h2 hnm ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp h1; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp h2
    exact disjointNodes_iff.mp hdisj σ hσ τ hτ hnm⟩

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
  have hdisj' := disjointNodes_iff.mp hdisj
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none heα
  have hnzβ := not_wequiv_zero_of_evalSeq_ne_none heβ
  have hcα := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimα hnzα Φ).mp heα)
  have hcβ := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp heβ)
  rw [seqIndepCmd_iff]; intro τ hτ
  have hne : τ.node ≠ σ.node := (hdisj' σ hσ τ hτ).symm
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
          let ⟨ω, hω, hωn⟩ := List.mem_map.mp hm; hdisj' σ hσ ω hω hωn.symm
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
          have hnot : ∀ ω ∈ β.toList, ω.node ≠ σ.node := fun ω hω e ↦ hdisj' σ hσ ω hω e.symm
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
  obtain ⟨hsub₁, hm₁, _⟩ := isReconciler_iff.mp hrec₁
  obtain ⟨hsub₂, _, _⟩ := isReconciler_iff.mp hrec₂
  by_contra hnot_α'
  have hnα' : σ.node ∉ α'.toList.map Command.node := fun hm ↦
    let ⟨ρ, hρ, hρn⟩ := List.mem_map.mp hm
    hnot_α' (hsimα.eq_of_mem_of_node_eq (hsub₂ ρ hρ) hσ hρn ▸ hρ)
  have hnβ' : σ.node ∉ β'.toList.map Command.node := fun hm ↦
    let ⟨τ, hτ, hτn⟩ := List.mem_map.mp hm; hnotβ (List.mem_map.mpr ⟨τ, hsub₁ τ hτ, hτn⟩)
  have val_at_fs : ∀ (Φ : Filesystem T D F E),
      evalSeq T α Φ ≠ none → evalSeq T β Φ ≠ none → Φ σ.node = σ.outVal := by
    intro Φ hΦα hΦβ
    obtain ⟨ψ₁, hψ₁⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hm₁ hΦα hΦβ)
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
  have hdisj' := disjointNodes_iff.mp hdisj
  have hdisj₁₂ : DisjointNodes γ₁ δ₂ := disjointNodes_iff.mpr fun σ hσ τ hτ ↦
    hdisj' σ hσ τ (hsub₂ τ hτ)
  have hdisj₂₁ : DisjointNodes γ₂ δ₁ := disjointNodes_iff.mpr fun τ hτ σ hσ ↦
    (hdisj' σ (hsub₁ σ hσ) τ hτ).symm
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
        (hdisj' σ hσ τ hτ) hnind
      have hl21 : ∀ ω ∈ l, ω ∈ (γ₂ * δ₁).toList := fun ω hω ↦ by
        have hm := hlmem ω hω; rw [FreeMonoid.toList_mul, List.mem_append] at hm ⊢
        exact hm.elim (fun h1 ↦ Or.inr (hstr₁ ω h1 (hlchain.isStructural_of_mem hl2 hω)))
          (fun h2 ↦ Or.inl (hsub₂ ω h2))
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · exact (disjointNodes_iff.mp hdisj₂₁) τ hτ τ
          (orderChain_mem_right_of_append hhon₂₁ hlchain hl21 hh hσ' τ (List.mem_of_getLast? hl))
          rfl
      · exact (disjointNodes_iff.mp hdisj₁₂) σ hσ σ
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

end SharedHelpers

section MainReconciliationTheorems

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem orderChain_cross_of_append {T : NodeStructure N}
    {A B : CommandSeq N D F E} {l : List (Command N D F E)} {σ τ : Command N D F E}
    (hhon : HonorsOrder T (A * B)) (hdisj : DisjointNodes A B) (hchain : OrderChain T l)
    (hlmem : ∀ ω ∈ l, ω ∈ (A * B).toList)
    (hends : (l.head? = some σ ∧ l.getLast? = some τ) ∨
      (l.head? = some τ ∧ l.getLast? = some σ))
    (hσ : σ ∈ A.toList) (hτ : τ ∈ B.toList) :
    ∃ σ' ∈ A.toList, ∃ τ' ∈ B.toList, OrderRel T σ' τ' := by
  have hdisj' := disjointNodes_iff.mp hdisj
  rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
  · have walk : ∀ {m : List (Command N D F E)} {a : Command N D F E}, OrderChain T m →
        (∀ ω ∈ m, ω ∈ (A * B).toList) → m.head? = some a → a ∈ A.toList →
        m.getLast? = some τ → ∃ σ' ∈ A.toList, ∃ τ' ∈ B.toList, OrderRel T σ' τ' := by
      intro m; induction m with | nil => intro _ _ _ hh; simp at hh | cons x r ih =>
      intro a hcm hm hh ha hl_m; simp only [List.head?_cons, Option.some.injEq] at hh; subst x
      cases r with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl_m
        exact absurd (congrArg Command.node hl_m) (hdisj' a ha τ hτ)
      | cons y r' =>
        rw [orderChain_iff, List.isChain_cons_cons] at hcm
        have hym := hm y (by simp); rw [FreeMonoid.toList_mul, List.mem_append] at hym
        exact hym.elim (fun hyA ↦ ih (orderChain_iff.mpr hcm.2)
          (fun z hz ↦ hm z (List.mem_cons_of_mem a hz)) rfl hyA (by simpa using hl_m))
          (fun hyB ↦ ⟨a, ha, y, hyB, hcm.1⟩)
    exact walk hchain hlmem hh hσ hl
  · exact absurd rfl (hdisj' σ hσ σ
      (orderChain_mem_right_of_append hhon hchain hlmem hh hτ σ (List.mem_of_getLast? hl)))

private theorem subset_reconcilerSet_of_disjoint_eval {T : NodeStructure N}
    {α β β' : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hsub : ∀ τ ∈ β'.toList, τ ∈ β.toList) (hdisj : DisjointNodes α β')
    {Φ : Filesystem T D F E} (heval : evalSeq T (α * β') Φ ≠ none) :
    ∀ τ ∈ β'.toList, τ ∈ reconcilerSet T β α := by
  have hdisj' := disjointNodes_iff.mp hdisj
  rw [evalSeq_mul] at heval
  cases hα : evalSeq T α Φ with | none => simp [hα] at heval | some ψα =>
  rw [hα, Option.bind_some] at heval
  obtain ⟨β'', hsimβ'', hmemβ'', heβ''⟩ := simple_evalSeq_of_subset hsimβ hsub heval
  obtain ⟨α₁, α₂, _, _, hwα, _, _, hma2, _, _, _, hsa2, _, _, _, _, _, _, _⟩ :=
    reduction_wequiv_of_refluent hsimα hsimβ href
  have hsemα := wequiv_evalSeq hwα Φ
  rw [hα, evalSeq_mul] at hsemα
  cases h1 : evalSeq T α₁ Φ with | none => simp [h1] at hsemα | some ψ₀ =>
  rw [h1, Option.bind_some] at hsemα
  have he_α₂β'' : evalSeq T (α₂ * β'') ψ₀ ≠ none := by
    rw [evalSeq_mul, ← hsemα, Option.bind_some]; exact heβ''
  have hdisj₂ : DisjointNodes α₂ β'' := disjointNodes_iff.mpr fun σ hσ τ hτ ↦
    hdisj' σ ((hma2 σ).mp hσ).1 τ ((hmemβ'' τ).mp hτ)
  have hsim₂ := simple_mul_of_disjointNodes hsa2 hsimβ'' hdisj₂
  have hhon₂ := struct_thm_a hsim₂ (not_wequiv_zero_of_evalSeq_ne_none he_α₂β'')
  intro τ hτ
  refine mem_reconcilerSet_iff.mpr ⟨mem_minusTp_iff.mpr ⟨hsub τ hτ, fun hcap ↦ ?_⟩, fun σ hσ ↦ ?_⟩
  · obtain ⟨_, σ, hσα, htp⟩ := mem_capTp_iff.mp hcap
    simp only [Command.cmdType_def, Prod.mk.injEq] at htp
    exact hdisj' σ hσα τ hτ htp.1.symm
  · have hσα₂ : σ ∈ α₂.toList := (hma2 σ).mpr (mem_minusTp_iff.mp hσ)
    have hτβ'' : τ ∈ β''.toList := (hmemβ'' τ).mpr hτ
    by_contra hnind
    obtain ⟨l, _, hlmem, hlchain, hends⟩ := exists_orderChain_of_not_indep hsim₂
      (not_wequiv_zero_of_evalSeq_ne_none he_α₂β'')
      (by rw [FreeMonoid.toList_mul]; exact List.mem_append_left _ hσα₂)
      (by rw [FreeMonoid.toList_mul]; exact List.mem_append_right _ hτβ'')
      ((disjointNodes_iff.mp hdisj₂) σ hσα₂ τ hτβ'') (fun h ↦ hnind h.symm)
    obtain ⟨σ', hσ', τ', hτ', hord⟩ :=
      orderChain_cross_of_append hhon₂ hdisj₂ hlchain hlmem hends hσα₂ hτβ''
    obtain ⟨σ'', hσ'', hn, hi, ho⟩ := exists_cmdType_eq_of_orderRel_of_refluent hsimα hsimβ href
      ((hma2 σ').mp hσ').1 (hsub τ' ((hmemβ'' τ').mp hτ')) hord
    exact ((hma2 σ').mp hσ').2 (mem_capTp_iff.mpr ⟨((hma2 σ').mp hσ').1, σ'', hσ'',
      by simp only [Command.cmdType_def, hn, hi, ho]⟩)

private theorem evalSeq_first_inType_and_last_outVal {T : NodeStructure N}
    {l : List (Command N D F E)} {τ : Command N D F E}
    (huniq : ∀ ω ∈ l, ω.node = τ.node → ω = τ) (hτ : τ ∈ l)
    {Φ ψ : Filesystem T D F E} (heval : evalSeq T (FreeMonoid.ofList l) Φ = some ψ) :
    (Φ τ.node).tp = τ.inType ∧ ψ τ.node = τ.outVal := by
  induction l generalizing Φ with
  | nil => simp at hτ
  | cons a r ih =>
    rw [evalSeq_ofList_cons] at heval
    cases ha : a.apply T Φ with | none => simp [ha] at heval | some Φ' =>
    rw [ha, Option.bind_some] at heval
    by_cases hna : a.node = τ.node
    · have haτ : a = τ := huniq a (by simp) hna
      subst a
      obtain ⟨hpre, _, hself, _⟩ := Command.apply_eq_some_iff.mp ha
      refine ⟨hpre, ?_⟩
      by_cases hτr : τ ∈ r
      · exact (ih (fun ω hω ↦ huniq ω (List.mem_cons_of_mem τ hω)) hτr heval).2
      · have hnot : τ.node ∉ r.map Command.node := fun hm ↦
          let ⟨ω, hω, hωn⟩ := List.mem_map.mp hm
          hτr (huniq ω (List.mem_cons_of_mem τ hω) hωn ▸ hω)
        exact (evalSeq_val_of_not_mem_nodes'' heval hnot).trans hself
    · have hτr : τ ∈ r := (List.mem_cons.mp hτ).elim (fun h ↦ absurd (congrArg Command.node h)
        (Ne.symm hna)) id
      have ih' := ih (fun ω hω ↦ huniq ω (List.mem_cons_of_mem a hω)) hτr heval
      exact ⟨(Command.apply_val_of_ne ha (Ne.symm hna)).symm ▸ ih'.1, ih'.2⟩

private theorem shared_node_eq_transient_of_preserves {T : NodeStructure N}
    {α β δ : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hsub : ∀ τ ∈ δ.toList, τ ∈ β.toList) {Φ ψ₁ ψ' : Filesystem T D F E}
    (h1 : evalSeq T α Φ = some ψ₁) (h2 : evalSeq T (α * δ) Φ = some ψ')
    (hpres : ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node)
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ δ.toList) (hnode : σ.node = τ.node) :
    τ = σ ∧ σ.IsTransient := by
  obtain ⟨Φ₀, hΦ₀α, hΦ₀β⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦ₀α hΦ₀β
  obtain ⟨ψ₀α, hψ₀α⟩ := Option.ne_none_iff_exists'.mp hΦ₀α
  obtain ⟨ψ₀β, hψ₀β⟩ := Option.ne_none_iff_exists'.mp hΦ₀β
  have huniqα : ∀ ω ∈ α.toList, ω.node = σ.node → ω = σ :=
    fun ω hω hn ↦ hsimα.eq_of_mem_of_node_eq hω hσ hn
  have huniqβ : ∀ ω ∈ β.toList, ω.node = τ.node → ω = τ :=
    fun ω hω hn ↦ hsimβ.eq_of_mem_of_node_eq hω (hsub τ hτ) hn
  have huniqδ : ∀ ω ∈ δ.toList, ω.node = τ.node → ω = τ :=
    fun ω hω hn ↦ hsimβ.eq_of_mem_of_node_eq (hsub ω hω) (hsub τ hτ) hn
  have hinα := (evalSeq_first_inType_and_last_outVal huniqα hσ
    (by simpa [FreeMonoid.ofList_toList] using hψ₀α)).1
  have hinβ := (evalSeq_first_inType_and_last_outVal huniqβ (hsub τ hτ)
    (by simpa [FreeMonoid.ofList_toList] using hψ₀β)).1
  have hin_eq : σ.inType = τ.inType := by rw [← hinα, hnode, hinβ]
  rw [evalSeq_mul, h1, Option.bind_some] at h2
  obtain ⟨htp_ψ₁, hout_ψ'⟩ := evalSeq_first_inType_and_last_outVal huniqδ hτ
    (by simpa [FreeMonoid.ofList_toList] using h2)
  have hψ₁σ := evalSeq_val_of_mem_of_simple'' hsimα h1 hσ
  have hout_eq : τ.outVal = σ.outVal :=
    hout_ψ'.symm.trans ((congrArg ψ' hnode.symm).trans ((hpres σ hσ).trans hψ₁σ))
  have hσ_tr : σ.IsTransient := Command.isTransient_iff.mpr <| by
    rw [hin_eq, ← htp_ψ₁, ← hnode, hψ₁σ, Command.outType_def]
  exact ⟨Command.ext hnode.symm hin_eq.symm hout_eq, hσ_tr⟩

private theorem drop_transient_evalSeq {T : NodeStructure N}
    {α β δ : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (hsub : ∀ τ ∈ δ.toList, τ ∈ β.toList) {p : Command N D F E → Bool}
    (hp : ∀ τ, p τ = false → τ ∈ α.toList ∧ τ.IsTransient)
    {Φ ψ₁ ψ' : Filesystem T D F E}
    (h1 : evalSeq T α Φ = some ψ₁) (h2 : evalSeq T (α * δ) Φ = some ψ') :
    evalSeq T (α * FreeMonoid.ofList (δ.toList.filter p)) Φ = some ψ' := by
  classical
  have hloop : ∀ (l : List (Command N D F E)) (M : Filesystem T D F E),
      (∀ ω ∈ l, ω ∈ β.toList) → (∀ ω ∈ l, p ω = false → M ω.node = ω.outVal) →
      evalSeq T (FreeMonoid.ofList l) M = some ψ' →
      evalSeq T (FreeMonoid.ofList (l.filter p)) M = some ψ' := by
    intro l; induction l with
    | nil => exact fun _ _ _ h ↦ h
    | cons τ r ih =>
      intro M hrsub hM hr
      rw [evalSeq_ofList_cons] at hr
      cases hτ : τ.apply T M with | none => simp [hτ] at hr | some M' =>
      rw [hτ, Option.bind_some] at hr
      cases hpτ : p τ
      · have hMeq : M' = M := Filesystem.ext (funext fun x ↦
          if hx : x = τ.node then by
            subst hx
            exact (Command.apply_val_self hτ).trans (hM τ (by simp) hpτ).symm
          else Command.apply_val_of_ne hτ hx)
        rw [hMeq] at hr
        simpa [List.filter_cons, hpτ] using ih M (fun ω hω ↦ hrsub ω (List.mem_cons_of_mem τ hω))
          (fun ω hω hωp ↦ hM ω (List.mem_cons_of_mem τ hω) hωp) hr
      · have ih' := ih M' (fun ω hω ↦ hrsub ω (List.mem_cons_of_mem τ hω))
          (fun ω hω hωp ↦ by
            have hne : ω.node ≠ τ.node := fun h ↦ by
              have heq := hsimβ.eq_of_mem_of_node_eq
                (hrsub ω (List.mem_cons_of_mem τ hω)) (hrsub τ (by simp)) h
              subst heq; rw [hpτ] at hωp; cases hωp
            exact (Command.apply_val_of_ne hτ hne).trans
              (hM ω (List.mem_cons_of_mem τ hω) hωp)) hr
        rw [show (τ :: r).filter p = τ :: r.filter p by simp [hpτ],
          evalSeq_ofList_cons, hτ, Option.bind_some]
        exact ih'
  rw [evalSeq_mul, h1, Option.bind_some] at h2 ⊢
  refine hloop δ.toList ψ₁ hsub (fun ω _ hωp ↦ ?_) (by simpa [FreeMonoid.ofList_toList] using h2)
  exact evalSeq_val_of_mem_of_simple'' hsimα h1 (hp ω hωp).1

private theorem subset_reconcilerSet_of_eval_preserves {T : NodeStructure N}
    {α β δ : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hsub : ∀ τ ∈ δ.toList, τ ∈ β.toList) {Φ ψ₁ ψ' : Filesystem T D F E}
    (h1 : evalSeq T α Φ = some ψ₁) (h2 : evalSeq T (α * δ) Φ = some ψ')
    (hpres : ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node) :
    ∀ τ ∈ δ.toList, τ ∈ reconcilerSet T β α ∨ (τ ∈ α.toList ∧ τ.IsTransient) := by
  classical
  let p : Command N D F E → Bool := fun τ ↦ !decide (τ ∈ α.toList ∧ τ.IsTransient)
  let δ' := FreeMonoid.ofList (δ.toList.filter p)
  have hδ' : δ'.toList = δ.toList.filter p := FreeMonoid.toList_ofList _
  have hsub' : ∀ τ ∈ δ'.toList, τ ∈ β.toList := fun τ hτ ↦ by
    rw [hδ', List.mem_filter] at hτ
    exact hsub τ hτ.1
  have hp_false : ∀ τ, p τ = false → τ ∈ α.toList ∧ τ.IsTransient := fun τ hτ ↦ by
    simpa [p, Bool.not_eq_true', decide_eq_false_iff_not] using hτ
  have hdisj' : DisjointNodes α δ' := disjointNodes_iff.mpr fun σ hσ τ hτ hnode ↦ by
    rw [hδ', List.mem_filter] at hτ
    obtain ⟨hτσ, htr⟩ := shared_node_eq_transient_of_preserves hsimα hsimβ href hsub h1 h2 hpres
      hσ hτ.1 hnode
    have hnot : p τ = true := hτ.2
    simp only [p, hτσ, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
    exact hnot ⟨hσ, htr⟩
  have heval' : evalSeq T (α * δ') Φ ≠ none := by
    rw [show δ' = FreeMonoid.ofList (δ.toList.filter p) from rfl,
      drop_transient_evalSeq hsimα hsimβ hsub hp_false h1 h2]
    simp
  have hrec' := subset_reconcilerSet_of_disjoint_eval hsimα hsimβ href hsub' hdisj' heval'
  intro τ hτ
  by_cases htr : τ ∈ α.toList ∧ τ.IsTransient
  · exact Or.inr htr
  · exact Or.inl <| hrec' τ (by
      rw [hδ', List.mem_filter]
      exact ⟨hτ, by simp only [p, Bool.not_eq_true', decide_eq_false_iff_not]; exact htr⟩)

/-- Theorem `` (a): for refluent simple sequences `α, β`, `reconcilerSeq T β α`
is a reconciler for `α` over `β`. -/
theorem reconcilerSeq_isReconciler {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    IsReconciler T α β (reconcilerSeq T β α) := by
  let β' := reconcilerSeq T β α
  have hsub' : ∀ τ ∈ β'.toList, τ ∈ β.toList := fun τ hτ ↦
    (reconcilerList_sublist T β α).mem (by simpa [β'] using hτ)
  have hdisj' : DisjointNodes α β' :=
    disjointNodes_of_subset_reconcilerSet hsimβ fun τ hτ ↦ mem_reconcilerSeq_iff.mp hτ
  refine IsReconciler.of_disjointNodes hsub' hdisj' ((models_def _ _ _).mpr fun Φ hΦ ↦ ?_)
  have hΦα : evalSeq T α Φ ≠ none := by simpa [evalWord_coe] using hΦ ↑α (by simp)
  have hΦβ : evalSeq T β Φ ≠ none := by simpa [evalWord_coe] using hΦ ↑β (by simp)
  obtain ⟨α₁, α₂, β₁, β₂, hwα, hwβ, hma1, hma2, hmb1, hmb2, hsa1, hsa2, hsb1, hsb2,
    _, _, _, _, href₂⟩ := reduction_wequiv_of_refluent hsimα hsimβ href
  have hsemα := wequiv_evalSeq hwα Φ; have hsemβ := wequiv_evalSeq hwβ Φ
  rw [evalSeq_mul] at hsemα hsemβ
  rw [hsemα] at hΦα; rw [hsemβ] at hΦβ
  cases h1 : evalSeq T α₁ Φ with | none => simp [h1] at hΦα | some ψα =>
  cases h2 : evalSeq T β₁ Φ with | none => simp [h2] at hΦβ | some ψβ =>
  rw [h1, Option.bind_some] at hΦα; rw [h2, Option.bind_some] at hΦβ
  have hag : ∀ k : N, (ψα k).tp = (ψβ k).tp := fun k ↦ by
    by_cases hk : k ∈ α₁.toList.map Command.node
    · obtain ⟨σ, hσ₁, hσn⟩ := List.mem_map.mp hk
      obtain ⟨hσα, τ, hτβ, htp⟩ := mem_capTp_iff.mp ((hma1 σ).mp hσ₁)
      have hτ₁ := (hmb1 τ).mpr (mem_capTp_iff.mpr ⟨hτβ, σ, hσα, htp.symm⟩)
      simp only [Command.cmdType_def, Prod.mk.injEq] at htp
      rw [← hσn, evalSeq_val_of_mem_of_simple'' hsa1 h1 hσ₁, htp.1,
        evalSeq_val_of_mem_of_simple'' hsb1 h2 hτ₁, ← Command.outType_def,
        ← Command.outType_def, htp.2.2]
    · rw [evalSeq_val_of_not_mem_nodes'' h1 hk, evalSeq_val_of_not_mem_nodes'' h2 fun hk' ↦ hk <| by
        obtain ⟨τ, hτ₁, hτn⟩ := List.mem_map.mp hk'
        obtain ⟨hτβ, σ, hσα, htp⟩ := mem_capTp_iff.mp ((hmb1 τ).mp hτ₁)
        have htp' := htp; simp only [Command.cmdType_def, Prod.mk.injEq] at htp'
        exact List.mem_map.mpr
          ⟨σ, (hma1 σ).mpr (mem_capTp_iff.mpr ⟨hσα, τ, hτβ, htp.symm⟩), htp'.1.symm.trans hτn⟩]
  have hβ₂_ψα : evalSeq T β₂ ψα ≠ none := (evalSeq_ne_none_of_agree_tp_all hag).mpr hΦβ
  classical
  let β'' := FreeMonoid.ofList (β₂.toList.filter fun τ ↦ !decide (τ ∈ reconcilerSet T β α))
  have hsub'' : β''.toList.Sublist β₂.toList := by simp [β'']
  have hsimβ' := Simple.reconcilerSeq (T := T) (α := α) hsimβ
  have hsimβ'' := Simple.sublist hsub'' hsb2
  have hnzβ₂ := not_wequiv_zero_of_evalSeq_ne_none hβ₂_ψα
  have hhonβ' := HonorsOrder.reconcilerSeq (T := T) (α := α)
    (struct_thm_a hsimβ (not_wequiv_zero_of_evalSeq_ne_none
      (by simpa [evalWord_coe] using hΦ ↑β (by simp))))
  have hhonβ'' := HonorsOrder.sublist hsub'' (struct_thm_a hsb2 hnzβ₂)
  have hnodup : (β' * β'').toList.Nodup := by
    rw [FreeMonoid.toList_mul, List.nodup_append]
    refine ⟨hsimβ'.nodup_commands, hsimβ''.nodup_commands, fun a ha _ hb heq ↦ ?_⟩
    rw [← heq] at hb
    simp only [β'', List.mem_filter, Bool.not_eq_true',
      @decide_eq_false_iff_not _ (Classical.propDecidable _)] at hb
    exact hb.2 (mem_reconcilerSeq_iff.mp ha)
  have hperm : β₂.toList.Perm (β' * β'').toList := by
    rw [List.perm_ext_iff_of_nodup hsb2.nodup_commands hnodup]
    intro τ; rw [FreeMonoid.toList_mul, List.mem_append, mem_reconcilerSeq_iff]
    simp only [β'', List.mem_filter, Bool.not_eq_true',
      @decide_eq_false_iff_not _ (Classical.propDecidable _), hmb2]
    exact ⟨fun ⟨hτβ, hτn⟩ ↦ if hr : τ ∈ reconcilerSet T β α then .inl hr else .inr ⟨⟨hτβ, hτn⟩, hr⟩,
      (·.elim (fun hr ↦ mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp hr).1) And.left)⟩
  have hhon_cat : HonorsOrder T (β' * β'') := by
    rw [honorsOrder_iff, FreeMonoid.toList_mul, List.pairwise_append]
    refine ⟨honorsOrder_iff.mp hhonβ', honorsOrder_iff.mp hhonβ'', fun τ₂ hτ₂ τ₁ hτ₁ hord ↦ ?_⟩
    have hτ₁_mem : τ₁ ∈ β₂.toList := hsub''.mem hτ₁
    have hτ₂_mem : τ₂ ∈ β₂.toList := (hmb2 τ₂).mpr
      (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp (mem_reconcilerSeq_iff.mp hτ₂)).1)
    have hind₂ : SeqIndepCmd T α₂ τ₂ := seqIndepCmd_iff.mpr fun σ hσ ↦
      ((mem_reconcilerSet_iff.mp (mem_reconcilerSeq_iff.mp hτ₂)).2 σ
        (mem_minusTp_iff.mpr ((hma2 σ).mp hσ))).symm
    have hind₁ := orderRel_seqIndepCmd_left hsa2 hsb2 href₂ hτ₁_mem hτ₂_mem hord hind₂
    simp only [β'', List.mem_filter, Bool.not_eq_true',
      @decide_eq_false_iff_not _ (Classical.propDecidable _)] at hτ₁
    exact hτ₁.2 (mem_reconcilerSet_iff.mpr ⟨mem_minusTp_iff.mpr ((hmb2 τ₁).mp hτ₁_mem),
      fun σ hσ ↦ (seqIndepCmd_iff.mp hind₁ σ ((hma2 σ).mpr (mem_minusTp_iff.mp hσ))).symm⟩)
  have hβ'β''_ok : evalSeq T (β' * β'') ψα ≠ none := by
    rw [wequiv_evalSeq (struct_thm_b hsb2 hnzβ₂ hperm hhon_cat) ψα]; exact hβ₂_ψα
  have hβ'_ok : evalSeq T β' ψα ≠ none := fun h ↦ hβ'β''_ok (by simp [evalSeq_mul, h])
  have hind_2' : SeqIndep T α₂ β' := seqIndep_iff.mpr fun σ hσ τ hτ ↦
    ((mem_reconcilerSet_iff.mp (mem_reconcilerSeq_iff.mp hτ)).2 σ
      (mem_minusTp_iff.mpr ((hma2 σ).mp hσ))).symm
  have hα₂β' := evalSeq_mul_ne_none_of_seqIndep_of_disjointNodes hsa2 hsimβ'
    (disjointNodes_iff.mpr fun σ hσ τ hτ ↦
      (disjointNodes_iff.mp hdisj') σ ((hma2 σ).mp hσ).1 τ hτ) hind_2' hΦα hβ'_ok
  have hs : Wequiv T (↑(α * β') : CommandWord N D F E) ↑((α₁ * α₂) * β') := by
    simpa [WithZero.coe_mul] using hwα.mul_congr (Wequiv.refl T (↑β' : CommandWord N D F E))
  rw [evalWord_coe, wequiv_evalSeq hs Φ, evalSeq_mul, evalSeq_mul, h1, Option.bind_some,
    ← evalSeq_mul]
  exact hα₂β'

/-- Theorem `` (b) under semantic non-override: any command of a reconciler
`β'` for `α` over `β` either lies in `reconcilerSet T β α` or is an identical transient command
`τ ∈ α.toList` (`τ.IsTransient`). -/
theorem subset_reconcilerSet_of_isReconciler {T : NodeStructure N}
    {α β β' : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hrec : IsReconciler T α β β') :
    ∀ τ ∈ β'.toList, τ ∈ reconcilerSet T β α ∨ (τ ∈ α.toList ∧ τ.IsTransient) := by
  obtain ⟨hsub, hm, _⟩ := isReconciler_iff.mp hrec
  obtain ⟨Φ, hΦα, hΦβ⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦα hΦβ
  obtain ⟨ψ₁, h1⟩ := Option.ne_none_iff_exists'.mp hΦα
  obtain ⟨ψ', h2⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hm hΦα hΦβ)
  exact subset_reconcilerSet_of_eval_preserves hsimα hsimβ href hsub h1 h2
    fun σ hσ ↦ hrec.preserves_left h1 hΦβ h2 hσ

/-- Under node-disjointness with `α`, every command of a reconciler `β'` lies in
`reconcilerSet T β α`. -/
theorem subset_reconcilerSet_of_isReconciler_of_disjointNodes {T : NodeStructure N}
    {α β β' : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hrec : IsReconciler T α β β') (hdisj : DisjointNodes α β') :
    ∀ τ ∈ β'.toList, τ ∈ reconcilerSet T β α := fun τ hτ ↦
  (subset_reconcilerSet_of_isReconciler hsimα hsimβ href hrec τ hτ).resolve_right
    fun ⟨hτα, _⟩ ↦ (disjointNodes_iff.mp hdisj) τ hτα τ hτ rfl

/-- Any reconciler `β'` avoiding `capTp β α` has every command inside `reconcilerSet T β α`. -/
theorem subset_reconcilerSet_of_isReconciler_of_not_mem_capTp {T : NodeStructure N}
    {α β β' : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hrec : IsReconciler T α β β') (hncap : ∀ τ ∈ β'.toList, τ ∉ capTp β α) :
    ∀ τ ∈ β'.toList, τ ∈ reconcilerSet T β α := fun τ hτ ↦
  (subset_reconcilerSet_of_isReconciler hsimα hsimβ href hrec τ hτ).resolve_right
    fun ⟨hτα, _⟩ ↦ hncap τ hτ
      (mem_capTp_iff.mpr ⟨(isReconciler_iff.mp hrec).1 τ hτ, τ, hτα, rfl⟩)

/-- Any simple `≪`-honoring sequence with command set `reconcilerSet T β α` is `Wequiv` to
`reconcilerSeq T β α`. -/
theorem wequiv_of_perm_reconcilerSet {T : NodeStructure N} {α β β' : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hsim' : Simple β') (hhon' : HonorsOrder T β')
    (hmem : ∀ τ, τ ∈ β'.toList ↔ τ ∈ reconcilerSet T β α) :
    Wequiv T (↑β' : CommandWord N D F E) (↑(reconcilerSeq T β α) : CommandWord N D F E) := by
  obtain ⟨Φ, hΦα, hΦβ⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦα hΦβ
  have hm := models_pair_evalSeq
    (isReconciler_iff.mp (reconcilerSeq_isReconciler hsimα hsimβ href)).2.1 hΦα hΦβ
  rw [evalSeq_mul] at hm
  cases h1 : evalSeq T α Φ with | none => simp [h1] at hm | some ψα =>
  rw [h1, Option.bind_some] at hm
  have hperm := (List.perm_ext_iff_of_nodup
    (Simple.reconcilerSeq hsimβ).nodup_commands hsim'.nodup_commands).mpr
    fun τ ↦ by rw [mem_reconcilerSeq_iff, hmem]
  exact struct_thm_b (Simple.reconcilerSeq hsimβ) (not_wequiv_zero_of_evalSeq_ne_none hm)
    hperm hhon'

/-- Theorem ``: refluent simple sequences `α` and `β` under `[Nontrivial F]`
are confluent iff `capTp α β = capTp β α` and `minusTp α β ∥ minusTp β α`. -/
theorem confluent_iff_capTp_eq_and_indep [Nontrivial F]
    {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    Confluent T α β ↔
      capTp α β = capTp β α ∧ ∀ σ ∈ minusTp α β, ∀ τ ∈ minusTp β α, Indep T σ τ := by
  obtain ⟨α₁, α₂, β₁, β₂, hwα, hwβ, hma1, hma2, hmb1, hmb2, hsa1, hsa2, hsb1, hsb2,
    hha1, hha2, hhb1, hhb2, href₂⟩ := reduction_wequiv_of_refluent hsimα hsimβ href
  obtain ⟨Φ₀, hΦ₀α, hΦ₀β⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦ₀α hΦ₀β
  have he_α₁₂ : evalSeq T (α₁ * α₂) Φ₀ ≠ none := by rw [← wequiv_evalSeq hwα Φ₀]; exact hΦ₀α
  have he_α₁ : evalSeq T α₁ Φ₀ ≠ none := fun h ↦ by simp [evalSeq_mul, h] at he_α₁₂
  have wequiv_cap (hcap : capTp α β = capTp β α) :
      Wequiv T (↑α₁ : CommandWord N D F E) (↑β₁ : CommandWord N D F E) :=
    (struct_thm_b hsa1 (not_wequiv_zero_of_evalSeq_ne_none he_α₁)
      ((List.perm_ext_iff_of_nodup hsa1.nodup_commands hsb1.nodup_commands).mpr
        fun σ ↦ by rw [hma1, hmb1, hcap]) hhb1).symm
  constructor
  · intro hconf
    obtain ⟨_, β', α', hrec₁, hrec₂, heq⟩ := confluent_iff.mp hconf
    classical
    have cap_sub : ∀ {γ δ γ' δ' : CommandSeq N D F E}, Simple γ → Simple δ →
        Refluent T (↑γ : CommandWord N D F E) (↑δ : CommandWord N D F E) →
        IsReconciler T γ δ δ' → IsReconciler T δ γ γ' →
        (∀ Ψ, evalSeq T γ Ψ ≠ none → evalSeq T δ Ψ ≠ none →
          evalSeq T (γ * δ') Ψ = evalSeq T (δ * γ') Ψ) → capTp γ δ ⊆ capTp δ γ := by
      intro γ δ γ' δ' hsg hsd href' hr₁ hr₂ heq' σ hσ
      obtain ⟨hr₁_sub, hr₁_mod, _⟩ := isReconciler_iff.mp hr₁
      obtain ⟨hr₂_sub, hr₂_mod, _⟩ := isReconciler_iff.mp hr₂
      obtain ⟨hσγ, τ, hτδ, htp⟩ := mem_capTp_iff.mp hσ
      have htp' := htp; simp only [Command.cmdType_def, Prod.mk.injEq] at htp'
      by_cases hx : ∃ x ∈ δ'.toList, x.node = σ.node
      · obtain ⟨x, hx, hxn⟩ := hx
        obtain ⟨Ψ, hΨγ, hΨδ⟩ := (refluent_iff _ _ _).mp href'; rw [evalWord_coe] at hΨγ hΨδ
        obtain ⟨ψ₁, h1⟩ := Option.ne_none_iff_exists'.mp hΨγ
        obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hr₁_mod hΨγ hΨδ)
        obtain ⟨rfl, _⟩ := shared_node_eq_transient_of_preserves hsg hsd href' hr₁_sub h1 hψ
          (fun _ ha ↦ hr₁.preserves_left h1 hΨδ hψ ha) hσγ hx hxn.symm
        exact mem_capTp_iff.mpr ⟨hr₁_sub x hx, x, hσγ, rfl⟩
      · by_cases hy : ∃ y ∈ γ'.toList, y.node = τ.node
        · obtain ⟨y, hy, hyn⟩ := hy
          obtain ⟨Ψ, hΨγ, hΨδ⟩ := (refluent_iff _ _ _).mp href'; rw [evalWord_coe] at hΨγ hΨδ
          obtain ⟨ψ₂, h2⟩ := Option.ne_none_iff_exists'.mp hΨδ
          obtain ⟨ψ', hψ'⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hr₂_mod hΨδ hΨγ)
          obtain ⟨hyt, _⟩ := shared_node_eq_transient_of_preserves hsd hsg href'.symm hr₂_sub h2 hψ'
            (fun _ hb ↦ hr₂.preserves_left h2 hΨγ hψ' hb) hτδ hy hyn.symm
          have hσy : σ = y := hsg.eq_of_mem_of_node_eq hσγ (hr₂_sub y hy) (htp'.1.trans hyn.symm)
          exact mem_capTp_iff.mpr ⟨(hσy.trans hyt) ▸ hτδ, σ, hσγ, rfl⟩
        · have hnδ' : σ.node ∉ δ'.toList.map Command.node := fun hm ↦
            let ⟨x, hx', hxn⟩ := List.mem_map.mp hm; hx ⟨x, hx', hxn⟩
          have hnγ' : σ.node ∉ γ'.toList.map Command.node := fun hm ↦
            let ⟨y, hy', hyn⟩ := List.mem_map.mp hm; hy ⟨y, hy', hyn.trans htp'.1⟩
          obtain ⟨Ψ, hΨγ, hΨδ⟩ := (refluent_iff _ _ _).mp href'; rw [evalWord_coe] at hΨγ hΨδ
          obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hr₁_mod hΨγ hΨδ)
          have hψ' : evalSeq T (δ * γ') Ψ = some ψ := (heq' Ψ hΨγ hΨδ).symm.trans hψ
          rw [evalSeq_mul] at hψ hψ'
          cases h1 : evalSeq T γ Ψ with | none => simp [h1] at hΨγ | some ψ₁ =>
          cases h2 : evalSeq T δ Ψ with | none => simp [h2] at hΨδ | some ψ₂ =>
          rw [h1, Option.bind_some] at hψ; rw [h2, Option.bind_some] at hψ'
          have hv1 := (evalSeq_val_of_not_mem_nodes'' hψ hnδ').trans
            (evalSeq_val_of_mem_of_simple'' hsg h1 hσγ)
          have hv2 := (evalSeq_val_of_not_mem_nodes'' hψ' hnγ').trans
            (htp'.1 ▸ evalSeq_val_of_mem_of_simple'' hsd h2 hτδ)
          exact mem_capTp_iff.mpr ⟨(Command.ext htp'.1 htp'.2.1 (hv1.symm.trans hv2)) ▸ hτδ,
            σ, hσγ, rfl⟩
    have hcap : capTp α β = capTp β α := Set.Subset.antisymm
      (cap_sub hsimα hsimβ href hrec₁ hrec₂ heq)
      (cap_sub hsimβ hsimα href.symm hrec₂ hrec₁ fun Ψ h1 h2 ↦ (heq Ψ h2 h1).symm)
    obtain ⟨hrec₁_sub, hrec₁_mod, _⟩ := isReconciler_iff.mp hrec₁
    obtain ⟨hrec₂_sub, hrec₂_mod, _⟩ := isReconciler_iff.mp hrec₂
    let pβ : Command N D F E → Bool := fun τ ↦ !decide (τ ∈ α.toList ∧ τ.IsTransient)
    let pα : Command N D F E → Bool := fun σ ↦ !decide (σ ∈ β.toList ∧ σ.IsTransient)
    let β'_c := FreeMonoid.ofList (β'.toList.filter pβ)
    let α'_c := FreeMonoid.ofList (α'.toList.filter pα)
    have hβ'_c : β'_c.toList = β'.toList.filter pβ := FreeMonoid.toList_ofList _
    have hα'_c : α'_c.toList = α'.toList.filter pα := FreeMonoid.toList_ofList _
    have hpβ_false : ∀ τ, pβ τ = false → τ ∈ α.toList ∧ τ.IsTransient := fun τ hτ ↦ by
      simpa [pβ, Bool.not_eq_true', decide_eq_false_iff_not] using hτ
    have hpα_false : ∀ σ, pα σ = false → σ ∈ β.toList ∧ σ.IsTransient := fun σ hσ ↦ by
      simpa [pα, Bool.not_eq_true', decide_eq_false_iff_not] using hσ
    have hsubβ'_c : ∀ τ ∈ β'_c.toList, τ ∈ β.toList := fun τ hτ ↦ by
      rw [hβ'_c, List.mem_filter] at hτ; exact hrec₁_sub τ hτ.1
    have hsubα'_c : ∀ σ ∈ α'_c.toList, σ ∈ α.toList := fun σ hσ ↦ by
      rw [hα'_c, List.mem_filter] at hσ; exact hrec₂_sub σ hσ.1
    have hdisjβ'_c : DisjointNodes α β'_c := disjointNodes_iff.mpr fun σ hσ τ hτ hn ↦ by
      rw [hβ'_c, List.mem_filter] at hτ
      obtain ⟨ψ₁, h1⟩ := Option.ne_none_iff_exists'.mp hΦ₀α
      obtain ⟨ψ', h2⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hrec₁_mod hΦ₀α hΦ₀β)
      obtain ⟨hτσ, htr⟩ := shared_node_eq_transient_of_preserves hsimα hsimβ href hrec₁_sub h1 h2
        (fun _ ha ↦ hrec₁.preserves_left h1 hΦ₀β h2 ha) hσ hτ.1 hn
      have hnot : pβ τ = true := hτ.2
      simp only [pβ, hτσ, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
      exact hnot ⟨hσ, htr⟩
    have hdisjα'_c : DisjointNodes β α'_c := disjointNodes_iff.mpr fun τ hτ σ hσ hn ↦ by
      rw [hα'_c, List.mem_filter] at hσ
      obtain ⟨ψ₂, h2⟩ := Option.ne_none_iff_exists'.mp hΦ₀β
      obtain ⟨ψ', h1⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hrec₂_mod hΦ₀β hΦ₀α)
      obtain ⟨hστ, htr⟩ := shared_node_eq_transient_of_preserves hsimβ hsimα href.symm hrec₂_sub h2
        h1 (fun _ hb ↦ hrec₂.preserves_left h2 hΦ₀α h1 hb) hτ hσ.1 hn
      have hnot : pα σ = true := hσ.2
      simp only [pα, hστ, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
      exact hnot ⟨hτ, htr⟩
    have heqβ'_c : ∀ Ψ, evalSeq T α Ψ ≠ none → evalSeq T β Ψ ≠ none →
        evalSeq T (α * β'_c) Ψ = evalSeq T (α * β') Ψ := fun Ψ hΨα hΨβ ↦ by
      obtain ⟨ψ₁, h1⟩ := Option.ne_none_iff_exists'.mp hΨα
      obtain ⟨ψ', h2⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hrec₁_mod hΨα hΨβ)
      exact (drop_transient_evalSeq hsimα hsimβ hrec₁_sub hpβ_false h1 h2).trans h2.symm
    have heqα'_c : ∀ Ψ, evalSeq T α Ψ ≠ none → evalSeq T β Ψ ≠ none →
        evalSeq T (β * α'_c) Ψ = evalSeq T (β * α') Ψ := fun Ψ hΨα hΨβ ↦ by
      obtain ⟨ψ₂, h2⟩ := Option.ne_none_iff_exists'.mp hΨβ
      obtain ⟨ψ', h1⟩ := Option.ne_none_iff_exists'.mp (models_pair_evalSeq hrec₂_mod hΨβ hΨα)
      exact (drop_transient_evalSeq hsimβ hsimα hrec₂_sub hpα_false h2 h1).trans h1.symm
    have hrec₁_c : IsReconciler T α β β'_c := IsReconciler.of_disjointNodes hsubβ'_c hdisjβ'_c
      ((models_def _ _ _).mpr fun Ψ hΨ ↦ by
        have hΨα : evalSeq T α Ψ ≠ none := by simpa [evalWord_coe] using hΨ ↑α (by simp)
        have hΨβ : evalSeq T β Ψ ≠ none := by simpa [evalWord_coe] using hΨ ↑β (by simp)
        rw [evalWord_coe, heqβ'_c Ψ hΨα hΨβ]
        exact models_pair_evalSeq hrec₁_mod hΨα hΨβ)
    have hrec₂_c : IsReconciler T β α α'_c := IsReconciler.of_disjointNodes hsubα'_c hdisjα'_c
      ((models_def _ _ _).mpr fun Ψ hΨ ↦ by
        have hΨα : evalSeq T α Ψ ≠ none := by simpa [evalWord_coe] using hΨ ↑α (by simp)
        have hΨβ : evalSeq T β Ψ ≠ none := by simpa [evalWord_coe] using hΨ ↑β (by simp)
        rw [evalWord_coe, heqα'_c Ψ hΨα hΨβ]
        exact models_pair_evalSeq hrec₂_mod hΨβ hΨα)
    have heq_c : ∀ Ψ, evalSeq T α Ψ ≠ none → evalSeq T β Ψ ≠ none →
        evalSeq T (α * β'_c) Ψ = evalSeq T (β * α'_c) Ψ := fun Ψ hΨα hΨβ ↦
      (heqβ'_c Ψ hΨα hΨβ).trans ((heq Ψ hΨα hΨβ).trans (heqα'_c Ψ hΨα hΨβ).symm)
    have hsubβ'_c_set := subset_reconcilerSet_of_isReconciler_of_disjointNodes
      hsimα hsimβ href hrec₁_c hdisjβ'_c
    have hsubα'_c_set := subset_reconcilerSet_of_isReconciler_of_disjointNodes
      hsimβ hsimα href.symm hrec₂_c hdisjα'_c
    have hweq_1 := wequiv_cap hcap
    have hs1 := wequiv_evalSeq hwα Φ₀; have hs2 := wequiv_evalSeq hwβ Φ₀
    have hs12 := wequiv_evalSeq hweq_1 Φ₀
    rw [evalSeq_mul] at hs1 hs2
    cases ha1 : evalSeq T α₁ Φ₀ with | none => simp [ha1] at he_α₁ | some ψ₀ =>
    have hb1 : evalSeq T β₁ Φ₀ = some ψ₀ := by rw [← hs12, ha1]
    rw [ha1, Option.bind_some] at hs1; rw [hb1, Option.bind_some] at hs2
    have hα₂_ok : evalSeq T α₂ ψ₀ ≠ none := by rw [← hs1]; exact hΦ₀α
    have hβ₂_ok : evalSeq T β₂ ψ₀ ≠ none := by rw [← hs2]; exact hΦ₀β
    have hαβ' := models_pair_evalSeq (isReconciler_iff.mp hrec₁_c).2.1 hΦ₀α hΦ₀β
    have hβα' := models_pair_evalSeq (isReconciler_iff.mp hrec₂_c).2.1 hΦ₀β hΦ₀α
    have hdisj₂ : DisjointNodes α₂ β₂ := disjointNodes_iff.mpr fun σ hσ τ hτ heq_n ↦ by
      have hnα' : σ.node ∉ α'_c.toList.map Command.node := fun hm ↦
        let ⟨x, hx, hxn⟩ := List.mem_map.mp hm
        (disjointNodes_iff.mp hdisjα'_c) τ ((hmb2 τ).mp hτ).1 x hx (heq_n.symm.trans hxn.symm)
      have hnβ' : τ.node ∉ β'_c.toList.map Command.node := fun hm ↦
        let ⟨x, hx, hxn⟩ := List.mem_map.mp hm
        (disjointNodes_iff.mp hdisjβ'_c) σ ((hma2 σ).mp hσ).1 x hx (heq_n.trans hxn.symm)
      obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.mp hαβ'
      have hψ' : evalSeq T (β * α'_c) Φ₀ = some ψ := (heq_c Φ₀ hΦ₀α hΦ₀β).symm.trans hψ
      rw [evalSeq_mul] at hψ hψ'
      cases h1 : evalSeq T α Φ₀ with | none => simp [h1] at hΦ₀α | some ψα =>
      cases h2 : evalSeq T β Φ₀ with | none => simp [h2] at hΦ₀β | some ψβ =>
      rw [h1, Option.bind_some] at hψ; rw [h2, Option.bind_some] at hψ'
      have hout_eq := ((evalSeq_val_of_not_mem_nodes'' hψ (heq_n ▸ hnβ')).trans
        (evalSeq_val_of_mem_of_simple'' hsimα h1 ((hma2 σ).mp hσ).1)).symm.trans
        ((evalSeq_val_of_not_mem_nodes'' hψ' hnα').trans
          (heq_n ▸ evalSeq_val_of_mem_of_simple'' hsimβ h2 ((hmb2 τ).mp hτ).1))
      have hin_eq : σ.inType = τ.inType := by
        rw [← (nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsa2
          (not_wequiv_zero_of_evalSeq_ne_none hα₂_ok) ψ₀).mp hα₂_ok) σ hσ).1, heq_n,
          (nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsb2
            (not_wequiv_zero_of_evalSeq_ne_none hβ₂_ok) ψ₀).mp hβ₂_ok) τ hτ).1]
      exact ((hma2 σ).mp hσ).2 (mem_capTp_iff.mpr ⟨((hma2 σ).mp hσ).1, τ, ((hmb2 τ).mp hτ).1,
        by simp only [Command.cmdType_def, heq_n, hin_eq, Command.outType_def, hout_eq]⟩)
    have not_mem_other : ∀ {γ δ γ₁ γ₂ δ₁ δ₂ : CommandSeq N D F E}, Simple γ →
        Simple γ₁ → Simple γ₂ → (∀ x, x ∈ γ₁.toList ↔ x ∈ capTp γ δ) →
        (∀ x, x ∈ γ₂.toList ↔ x ∈ γ.toList ∧ x ∉ capTp γ δ) →
        (∀ y, y ∈ δ₁.toList ↔ y ∈ capTp δ γ) →
        (∀ y, y ∈ δ₂.toList ↔ y ∈ δ.toList ∧ y ∉ capTp δ γ) →
        DisjointNodes γ₂ δ₂ → ∀ σ ∈ γ₂.toList, σ.node ∉ δ.toList.map Command.node := by
      classical
      intro γ δ γ₁ γ₂ δ₁ δ₂ hsg hs1 hs2 hm1 hm2 dn1 dn2 hd σ hσ hm
      obtain ⟨τ, hτ, hτn⟩ := List.mem_map.mp hm
      by_cases hτ1 : τ ∈ δ₁.toList
      · obtain ⟨_, σ', hσ'γ, htp⟩ := mem_capTp_iff.mp ((dn1 τ).mp hτ1)
        have hσ'₁ := (hm1 σ').mpr (mem_capTp_iff.mpr ⟨hσ'γ, τ, hτ, htp.symm⟩)
        have hperm : γ.toList.Perm (γ₁ * γ₂).toList := (List.perm_ext_iff_of_nodup
          hsg.nodup_commands (by rw [FreeMonoid.toList_mul, List.nodup_append]; exact
            ⟨hs1.nodup_commands, hs2.nodup_commands, fun x hx _ hy e ↦
              ((hm2 x).mp (e ▸ hy)).2 ((hm1 x).mp hx)⟩)).mpr fun x ↦ by
          rw [FreeMonoid.toList_mul, List.mem_append, hm1, hm2]
          exact ⟨fun hx ↦ if hc : x ∈ capTp γ δ then .inl hc else .inr ⟨hx, hc⟩,
            (·.elim (fun hc ↦ (mem_capTp_iff.mp hc).1) And.left)⟩
        have hcat := hsg.perm hperm
        rw [simple_iff, FreeMonoid.toList_mul, List.map_append, List.nodup_append] at hcat
        simp only [Command.cmdType_def, Prod.mk.injEq] at htp
        exact hcat.2.2 _ (List.mem_map_of_mem hσ'₁) _ (List.mem_map_of_mem hσ)
          (htp.1.symm.trans hτn) |> False.elim
      · exact (disjointNodes_iff.mp hd) σ hσ τ
          ((dn2 τ).mpr ⟨hτ, fun hc ↦ hτ1 ((dn1 τ).mpr hc)⟩) hτn.symm
    have hnotβ := not_mem_other hsimα hsa1 hsa2 hma1 hma2 hmb1 hmb2 hdisj₂
    have hnotα := not_mem_other hsimβ hsb1 hsb2 hmb1 hmb2 hma1 hma2 hdisj₂.symm
    rw [evalSeq_mul, hs1] at hαβ'; rw [evalSeq_mul, hs2] at hβα'
    cases h_a2 : evalSeq T α₂ ψ₀ with | none => simp [h_a2] at hα₂_ok | some ψα =>
    cases h_b2 : evalSeq T β₂ ψ₀ with | none => simp [h_b2] at hβ₂_ok | some ψβ =>
    rw [h_a2, Option.bind_some] at hαβ'; rw [h_b2, Option.bind_some] at hβα'
    have hind₂ := seqIndep_of_reconciler_factors hsimα hsimβ hrec₁_c hrec₂_c heq_c href hsa2 hsb2
      hdisj₂ (fun x hx ↦ ((hma2 x).mp hx).1) (fun y hy ↦ ((hmb2 y).mp hy).1)
      (fun x hx ↦ (hma2 x).mpr (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp
        (hsubα'_c_set x hx)).1))
      (fun y hy ↦ (hmb2 y).mpr (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp
        (hsubβ'_c_set y hy)).1))
      hnotβ hnotα h_a2 h_b2 hαβ' hβα'
    exact ⟨hcap, fun σ hσ τ hτ ↦ seqIndep_iff.mp hind₂ σ ((hma2 σ).mpr (mem_minusTp_iff.mp hσ))
      τ ((hmb2 τ).mpr (mem_minusTp_iff.mp hτ))⟩
  · rintro ⟨hcap, hind⟩
    have hweq_1 := wequiv_cap hcap
    have hind₂ : SeqIndep T α₂ β₂ := seqIndep_iff.mpr fun σ hσ τ hτ ↦
      hind σ (mem_minusTp_iff.mpr ((hma2 σ).mp hσ)) τ (mem_minusTp_iff.mpr ((hmb2 τ).mp hτ))
    have hdisj₂ : DisjointNodes α₂ β₂ := disjointNodes_iff.mpr fun σ hσ τ hτ ↦
      (seqIndep_iff.mp hind₂ σ hσ τ hτ).ne_node
    obtain ⟨ψ₀, hα₂, hβ₂⟩ := (refluent_iff _ _ _).mp href₂; rw [evalWord_coe] at hα₂ hβ₂
    have hweq_2 := (wequiv_comm_of_seqIndep_of_disjointNodes hsa2 hsb2 hdisj₂ hind₂
      (not_wequiv_zero_of_evalSeq_ne_none hα₂) (not_wequiv_zero_of_evalSeq_ne_none hβ₂)).2
    have hw_all : Wequiv T (↑(α * β₂) : CommandWord N D F E) ↑(β * α₂) := by
      have hwL := (hwα.mul_congr (Wequiv.refl T (↑β₂ : CommandWord N D F E))).trans
        (by simpa [mul_assoc] using (Wequiv.refl T (↑α₁ : CommandWord N D F E)).mul_congr hweq_2)
      have hwR := (hwβ.mul_congr (Wequiv.refl T (↑α₂ : CommandWord N D F E))).trans (by
        simpa [mul_assoc] using hweq_1.symm.mul_congr
          (Wequiv.refl T (↑(β₂ * α₂) : CommandWord N D F E)))
      simpa [WithZero.coe_mul] using hwL.trans hwR.symm
    have mk_rec : ∀ {γ δ δ₂ : CommandSeq N D F E}, Simple γ → Simple δ →
        Refluent T (↑γ : CommandWord N D F E) (↑δ : CommandWord N D F E) →
        Simple δ₂ → HonorsOrder T δ₂ → (∀ y, y ∈ δ₂.toList ↔ y ∈ δ.toList ∧ y ∉ capTp δ γ) →
        (∀ y ∈ δ₂.toList, y ∈ reconcilerSet T δ γ) → IsReconciler T γ δ δ₂ := by
      intro γ δ δ₂ hsg hsd href' hs2 hh2 hm2 hsub
      have hw_r := wequiv_of_perm_reconcilerSet hsg hsd href' hs2 hh2 fun y ↦ ⟨fun hy ↦ hsub y hy,
        fun hy ↦ (hm2 y).mpr (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp hy).1)⟩
      refine IsReconciler.of_disjointNodes (fun y hy ↦ ((hm2 y).mp hy).1)
        (disjointNodes_of_subset_reconcilerSet hsd hsub) ((models_def _ _ _).mpr fun Φ hΦ ↦ ?_)
      have hs : Wequiv T (↑(γ * δ₂) : CommandWord N D F E) ↑(γ * reconcilerSeq T δ γ) := by
        simpa [WithZero.coe_mul] using (Wequiv.refl T (↑γ : CommandWord N D F E)).mul_congr hw_r
      rw [evalWord_coe, wequiv_evalSeq hs Φ, ← evalWord_coe]
      exact (models_def _ _ _).mp
        (isReconciler_iff.mp (reconcilerSeq_isReconciler hsg hsd href')).2.1 Φ hΦ
    refine confluent_iff.mpr ⟨href, β₂, α₂,
      mk_rec hsimα hsimβ href hsb2 hhb2 hmb2 (fun τ hτ ↦ mem_reconcilerSet_iff.mpr
        ⟨mem_minusTp_iff.mpr ((hmb2 τ).mp hτ),
          fun σ hσ ↦ (seqIndep_iff.mp hind₂ σ ((hma2 σ).mpr (mem_minusTp_iff.mp hσ)) τ hτ).symm⟩),
      mk_rec hsimβ hsimα href.symm hsa2 hha2 hma2 (fun σ hσ ↦ mem_reconcilerSet_iff.mpr
        ⟨mem_minusTp_iff.mpr ((hma2 σ).mp hσ),
          fun τ hτ ↦ seqIndep_iff.mp hind₂ σ hσ τ ((hmb2 τ).mpr (mem_minusTp_iff.mp hτ))⟩),
      fun Ψ _ _ ↦ wequiv_evalSeq hw_all Ψ⟩

end MainReconciliationTheorems

section InformalTheorem2

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Strong optimality of `reconcilerSeq T β α`: any sequence `β''` of commands from `β` containing
a command outside `reconcilerSet T β α` (other than an identical transient command in `α`) either
overrides some local change made by `α` or makes `α * β''` break every filesystem (`≡ 0`). -/
theorem strong_optimality_of_reconcilerSeq {T : NodeStructure N}
    {α β β'' : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    (hsub : ∀ τ ∈ β''.toList, τ ∈ β.toList)
    (hex : ∃ τ ∈ β''.toList, τ ∉ reconcilerSet T β α ∧ ¬ (τ ∈ α.toList ∧ τ.IsTransient)) :
    (∃ Φ ψ₁ ψ' : Filesystem T D F E,
        evalSeq T α Φ = some ψ₁ ∧ evalSeq T (α * β'') Φ = some ψ' ∧
        ∃ σ ∈ α.toList, ψ' σ.node ≠ ψ₁ σ.node) ∨
      SemEquiv T (↑(α * β'') : CommandWord N D F E) 0 := by
  by_contra h; push Not at h
  obtain ⟨hpres, hnb⟩ := h
  obtain ⟨Φ, hΦ⟩ := (nonBreaking_iff T (↑(α * β'') : CommandWord N D F E)).mp
    ((nonBreaking_def _ _).mpr hnb)
  rw [evalWord_coe] at hΦ
  obtain ⟨ψ', h2⟩ := Option.ne_none_iff_exists'.mp hΦ
  have hΦα : evalSeq T α Φ ≠ none := fun hnone ↦ by simp [evalSeq_mul, hnone] at h2
  obtain ⟨ψ₁, h1⟩ := Option.ne_none_iff_exists'.mp hΦα
  have hpres' : ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node := hpres Φ ψ₁ ψ' h1 h2
  obtain ⟨τ, hτ, hnot, hntran⟩ := hex
  rcases subset_reconcilerSet_of_eval_preserves hsimα hsimβ href hsub h1 h2 hpres' τ hτ with
    hm | htr
  · exact hnot hm
  · exact hntran htr

/-- Theorem ``: for refluent simple sequences `α, β`, `reconcilerSeq T β α`
is the unique (up to `≡ʷ` among `≪`-honoring simple sequences) maximal reconciler (modulo
identical transient commands `τ ∈ α ∩ β`), preserves all local changes of `α`, and is strongly
optimal. -/
theorem informal_reconciliation {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    let β' := reconcilerSeq T β α
    IsReconciler T α β β' ∧ Simple β' ∧ HonorsOrder T β' ∧
      (∀ Φ ψ₁ ψ', evalSeq T α Φ = some ψ₁ → evalSeq T (α * β') Φ = some ψ' →
        ∀ σ ∈ α.toList, ψ' σ.node = ψ₁ σ.node) ∧
      (∀ δ : CommandSeq N D F E, IsReconciler T α β δ →
        ∀ τ ∈ δ.toList, τ ∈ β'.toList ∨ (τ ∈ α.toList ∧ τ.IsTransient)) ∧
      (∀ δ : CommandSeq N D F E, Simple δ → HonorsOrder T δ →
        (∀ τ, τ ∈ δ.toList ↔ τ ∈ β'.toList) →
        Wequiv T (↑δ : CommandWord N D F E) (↑β' : CommandWord N D F E)) ∧
      (∀ β'' : CommandSeq N D F E, (∀ τ ∈ β''.toList, τ ∈ β.toList) →
        (∃ τ ∈ β''.toList, τ ∉ β'.toList ∧ ¬ (τ ∈ α.toList ∧ τ.IsTransient)) →
        (∃ Φ ψ₁ ψ' : Filesystem T D F E,
            evalSeq T α Φ = some ψ₁ ∧ evalSeq T (α * β'') Φ = some ψ' ∧
            ∃ σ ∈ α.toList, ψ' σ.node ≠ ψ₁ σ.node) ∨
          SemEquiv T (↑(α * β'') : CommandWord N D F E) 0) := by
  have hrec := reconcilerSeq_isReconciler hsimα hsimβ href
  obtain ⟨Φ₀, _, hΦ₀β⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hΦ₀β
  have hhonβ := struct_thm_a hsimβ (not_wequiv_zero_of_evalSeq_ne_none hΦ₀β)
  have hdisj : DisjointNodes α (reconcilerSeq T β α) :=
    disjointNodes_of_subset_reconcilerSet hsimβ fun τ hτ ↦ mem_reconcilerSeq_iff.mp hτ
  refine ⟨hrec, Simple.reconcilerSeq hsimβ, HonorsOrder.reconcilerSeq hhonβ,
    fun Φ ψ₁ ψ' h1 h2 σ hσ ↦ preserves_left_of_disjointNodes hdisj h1 h2 hσ,
    fun δ hδ τ hτ ↦ (subset_reconcilerSet_of_isReconciler hsimα hsimβ href hδ τ hτ).imp
      mem_reconcilerSeq_iff.mpr id,
    fun δ hsimδ hhonδ hmem ↦ wequiv_of_perm_reconcilerSet hsimα hsimβ href hsimδ hhonδ
      (fun τ ↦ (hmem τ).trans mem_reconcilerSeq_iff),
    fun β'' hsub ⟨τ, hτ, hnot, hntran⟩ ↦ strong_optimality_of_reconcilerSeq hsimα hsimβ href hsub
      ⟨τ, hτ, fun hm ↦ hnot (mem_reconcilerSeq_iff.mpr hm), hntran⟩⟩

end InformalTheorem2

section DomainInstantiations

@[elab_as_elim]
private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  exacts [h0, h1, h2, h3, absurd hk (by omega)]

/-- Concrete 4-node filesystem tree (`0 → 1 → 3`, `0 → 2`) on `Fin 4`. -/
def fourNodeTree : NodeStructure (Fin 4) where
  parent
    | 0 => none
    | 1 => some 0
    | 2 => some 0
    | 3 => some 1
  wf := Subrelation.wf (r := InvImage (· < ·) Fin.val) (fun {p c} h ↦ by
    revert h; cases c using fin4_cases with
    | h0 => exact fun h ↦ by cases h
    | h1 | h2 | h3 => exact fun h ↦ by cases h; dsimp [InvImage]; decide)
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private theorem fourNodeTree_parent_eq (n : Fin 4) : fourNodeTree.parent n =
    match n with | 0 => none | 1 => some 0 | 2 => some 0 | 3 => some 1 := rfl

theorem fourNodeTree_lt_iff (a b : Fin 4) :
    fourNodeTree.lt a b ↔ (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 3) := by
  constructor
  · intro h; rw [fourNodeTree.lt_def] at h
    induction h using Relation.TransGen.head_induction_on with
    | single hp =>
      rw [fourNodeTree.parentRel_iff, fourNodeTree_parent_eq] at hp
      revert hp; cases b using fin4_cases with
      | h0 => exact fun h ↦ by cases h
      | h1 | h2 => exact fun h ↦ by cases h; exact .inl ⟨rfl, by decide⟩
      | h3 => exact fun h ↦ by cases h; exact .inr ⟨rfl, rfl⟩
    | @head x y hxy _ ih =>
      rw [fourNodeTree.parentRel_iff, fourNodeTree_parent_eq] at hxy
      revert hxy; cases y using fin4_cases with
      | h0 => exact fun h ↦ by cases h
      | h1 => exact fun h ↦ by cases h; rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      | h2 | h3 => exact fun h ↦ by cases h; rcases ih with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  · have pr {p c : Fin 4} (h : fourNodeTree.parent c = some p) : fourNodeTree.lt p c := by
      rw [fourNodeTree.lt_def]; exact Relation.TransGen.single (fourNodeTree.parentRel_iff.mpr h)
    rintro (⟨rfl, hb⟩ | ⟨rfl, rfl⟩)
    · revert hb; cases b using fin4_cases with
      | h0 => exact fun h ↦ absurd rfl h
      | h1 | h2 => exact fun _ ↦ pr (by simp [fourNodeTree_parent_eq])
      | h3 =>
        exact fun _ ↦ fourNodeTree.lt_trans (b := 1)
          (pr (by simp [fourNodeTree_parent_eq])) (pr (by simp [fourNodeTree_parent_eq]))
    · exact pr (by simp [fourNodeTree_parent_eq])

/-- Decidability of strict ancestry `fourNodeTree.lt`. -/
local instance instDecidableRelFourNodeTreeLt : DecidableRel fourNodeTree.lt := fun a b ↦
  decidable_of_iff _ (fourNodeTree_lt_iff a b).symm

theorem fourNode_isTree (f : Fin 4 → FsValue String String Unit)
    (h0 : (f 0).tp = .dir) (h1 : (f 1).tp = .dir ∨ (f 3).tp = .empty) :
    fourNodeTree.IsTree f := by
  refine NodeStructure.IsTree.of_finite fun m p hmp hm ↦ ?_
  rw [fourNodeTree_parent_eq] at hmp
  revert hmp hm; cases m using fin4_cases with
  | h0 => exact fun h _ ↦ by cases h
  | h1 | h2 => exact fun h _ ↦ by cases h; exact h0
  | h3 => exact fun h hm ↦ by cases h; exact h1.elim id (fun he ↦ absurd he hm)

/-- Non-degenerate 4-node `String` filesystem instantiation exhibiting `Refluent`, a `capTp`
content conflict at `0`, a propagable command in `reconcilerSeq` at `2`, a Type-2 conflict at `3`,
explicit quadratic `reconcilerAlgo` output, and `¬ Confluent`. -/
theorem fourNode_reconciliation_example :
    let T := fourNodeTree
    let Φ₀ : Filesystem T String String Unit :=
      ⟨fun | 0 => .dir "root" | 1 => .dir "sub" | 2 => .empty () | 3 => .file "old.txt",
        fourNode_isTree _ rfl (.inl rfl)⟩
    let σ₀ : Command (Fin 4) String String Unit := ⟨0, .dir, .dir "alpha_root"⟩
    let σ₃ : Command (Fin 4) String String Unit := ⟨3, .file, .empty ()⟩
    let σ₁ : Command (Fin 4) String String Unit := ⟨1, .dir, .file "merged_1"⟩
    let τ₀ : Command (Fin 4) String String Unit := ⟨0, .dir, .dir "beta_root"⟩
    let τ₂ : Command (Fin 4) String String Unit := ⟨2, .empty, .file "new2.txt"⟩
    let τ₃ : Command (Fin 4) String String Unit := ⟨3, .file, .file "beta3.txt"⟩
    let α : CommandSeq (Fin 4) String String Unit := FreeMonoid.ofList [σ₀, σ₃, σ₁]
    let β : CommandSeq (Fin 4) String String Unit := FreeMonoid.ofList [τ₀, τ₂, τ₃]
    Simple α ∧ Simple β ∧ Refluent T (↑α : CommandWord (Fin 4) String String Unit) ↑β ∧
      (reconcilerAlgo T β α).1 = [τ₂] ∧ reconcilerList T β α = [τ₂] ∧
      IsReconciler T α β (reconcilerSeq T β α) ∧
      (∃ Φ₁' : Filesystem T String String Unit,
        evalSeq T (α * reconcilerSeq T β α) Φ₀ = some Φ₁' ∧
        Φ₁' 0 = .dir "alpha_root" ∧ Φ₁' 1 = .file "merged_1" ∧
        Φ₁' 2 = .file "new2.txt" ∧ Φ₁' 3 = .empty ()) ∧
      ¬ Confluent T α β := by
  intro T Φ₀ σ₀ σ₃ σ₁ τ₀ τ₂ τ₃ α β
  have hsimα : Simple α := by simp [simple_iff, α, σ₀, σ₃, σ₁]
  have hsimβ : Simple β := by simp [simple_iff, β, τ₀, τ₂, τ₃]
  have hle_eq {a b : Fin 4} :
      T.le a b ↔ a = b ∨ (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 3) := by
    rw [T.le_iff_eq_or_lt, fourNodeTree_lt_iff]
  have hτ₀_not : τ₀ ∉ reconcilerSet T β α := fun h ↦
    (mem_minusTp_iff.mp (mem_reconcilerSet_iff.mp h).1).2
      (mem_capTp_iff.mpr ⟨by simp [β], σ₀, by simp [α], by simp [σ₀, τ₀]⟩)
  have hτ₂_in : τ₂ ∈ reconcilerSet T β α := by
    refine mem_reconcilerSet_iff.mpr ⟨mem_minusTp_iff_forall_cmdType.mpr ⟨by simp [β], ?_⟩, ?_⟩
    · intro σ hσ; rcases by simpa [α] using hσ with rfl | rfl | rfl
      · simp [σ₀, τ₂]
      · simp [σ₃, τ₂]
      · simp [σ₁, τ₂]
    · intro σ hσ
      rcases by simpa [α] using (mem_minusTp_iff.mp hσ).1 with rfl | rfl | rfl
      · exact indep_iff.mpr ⟨by decide, Or.inr (Or.inr ⟨(fourNodeTree_lt_iff 0 2).mpr
          (.inl ⟨rfl, by decide⟩), Or.inl ⟨rfl, by simp [σ₀]⟩⟩)⟩
      · exact indep_iff.mpr ⟨by decide, Or.inl (T.indepNodes_iff.mpr
          ⟨by rw [hle_eq]; decide, by rw [hle_eq]; decide⟩)⟩
      · exact indep_iff.mpr ⟨by decide, Or.inl (T.indepNodes_iff.mpr
          ⟨by rw [hle_eq]; decide, by rw [hle_eq]; decide⟩)⟩
  have hτ₃_not : τ₃ ∉ reconcilerSet T β α := fun h ↦ by
    have hσ₃ : σ₃ ∈ minusTp α β := mem_minusTp_iff_forall_cmdType.mpr ⟨by simp [α], fun τ hτ ↦ by
      rcases by simpa [β] using hτ with rfl | rfl | rfl
      · simp [σ₃, τ₀]
      · simp [σ₃, τ₂]
      · simp [σ₃, τ₃]⟩
    exact ((mem_reconcilerSet_iff.mp h).2 σ₃ hσ₃).ne_node rfl
  have hrecL : reconcilerList T β α = [τ₂] := by
    rw [reconcilerList_def]
    have hβL : β.toList = [τ₀, τ₂, τ₃] := FreeMonoid.toList_ofList _
    rw [hβL]
    simp only [List.filter_cons, List.filter_nil, hτ₀_not, hτ₂_in, hτ₃_not]
    simp
  have halgo : (reconcilerAlgo T β α).1 = [τ₂] := (reconcilerAlgo_spec T β α).1.trans hrecL
  have step {Φ : Filesystem T String String Unit} {σ : Command (Fin 4) String String Unit}
      (h1 : (Φ σ.node).tp = σ.inType) (h2 : T.IsTree (Function.update Φ σ.node σ.outVal)) :
      σ.apply T Φ = some (Φ.update σ.node σ.outVal h2) :=
    Command.apply_eq_some_iff.mpr ⟨h1, by convert h2, by simp, fun m hm ↦ by simp [hm]⟩
  let Φα₁ := Φ₀.update 0 (.dir "alpha_root")
    (fourNode_isTree _ (by simp [Φ₀]) (.inl (by simp [Φ₀])))
  let Φα₂ := Φα₁.update 3 (.empty ()) (fourNode_isTree _ (by simp [Φα₁, Φ₀]) (.inr (by simp)))
  let Φα₃ := Φα₂.update 1 (.file "merged_1")
    (fourNode_isTree _ (by simp [Φα₂, Φα₁, Φ₀]) (.inr (by simp [Φα₂])))
  have ha₁ : σ₀.apply T Φ₀ = some Φα₁ := step (by simp [Φ₀, σ₀]) _
  have ha₂ : σ₃.apply T Φα₁ = some Φα₂ := step (by simp [Φα₁, Φ₀, σ₃]) _
  have ha₃ : σ₁.apply T Φα₂ = some Φα₃ := step (by simp [Φα₂, Φα₁, Φ₀, σ₁]) _
  have heα : evalSeq T α Φ₀ = some Φα₃ := by
    dsimp [α]; rw [evalSeq_of_mul, ha₁, Option.bind_some, evalSeq_of_mul, ha₂, Option.bind_some,
      evalSeq_of_mul, ha₃, Option.bind_some, evalSeq_one]
  let Φβ₁ := Φ₀.update 0 (.dir "beta_root")
    (fourNode_isTree _ (by simp [Φ₀]) (.inl (by simp [Φ₀])))
  let Φβ₂ := Φβ₁.update 2 (.file "new2.txt")
    (fourNode_isTree _ (by simp [Φβ₁]) (.inl (by simp [Φβ₁, Φ₀])))
  let Φβ₃ := Φβ₂.update 3 (.file "beta3.txt")
    (fourNode_isTree _ (by simp [Φβ₂, Φβ₁]) (.inl (by simp [Φβ₂, Φβ₁, Φ₀])))
  have hb₁ : τ₀.apply T Φ₀ = some Φβ₁ := step (by simp [Φ₀, τ₀]) _
  have hb₂ : τ₂.apply T Φβ₁ = some Φβ₂ := step (by simp [Φβ₁, Φ₀, τ₂]) _
  have hb₃ : τ₃.apply T Φβ₂ = some Φβ₃ := step (by simp [Φβ₂, Φβ₁, Φ₀, τ₃]) _
  have heβ : evalSeq T β Φ₀ = some Φβ₃ := by
    dsimp [β]; rw [evalSeq_of_mul, hb₁, Option.bind_some, evalSeq_of_mul, hb₂, Option.bind_some,
      evalSeq_of_mul, hb₃, Option.bind_some, evalSeq_one]
  have href : Refluent T (↑α : CommandWord (Fin 4) String String Unit) ↑β :=
    (refluent_iff _ _ _).mpr ⟨Φ₀, by simp [evalWord_coe, heα], by simp [evalWord_coe, heβ]⟩
  have hnconf : ¬ Confluent T α β := fun hc ↦ by
    have : Nontrivial String := ⟨⟨"a", "b", by decide⟩⟩
    have hσ₀ : σ₀ ∈ capTp α β :=
      mem_capTp_iff.mpr ⟨by simp [α], τ₀, by simp [β], by simp [σ₀, τ₀]⟩
    have hm := (mem_capTp_iff.mp
      (((confluent_iff_capTp_eq_and_indep hsimα hsimβ href).mp hc).1 ▸ hσ₀)).1
    simp [β, σ₀, τ₀, τ₂, τ₃] at hm
  let Φ₁' := Φα₃.update 2 (.file "new2.txt")
    (fourNode_isTree _ (by simp [Φα₃, Φα₂, Φα₁, Φ₀]) (.inr (by simp [Φα₃, Φα₂])))
  have h₁' : τ₂.apply T Φα₃ = some Φ₁' := step (by simp [Φα₃, Φα₂, Φα₁, Φ₀, τ₂]) _
  refine ⟨hsimα, hsimβ, href, halgo, hrecL, reconcilerSeq_isReconciler hsimα hsimβ href,
    ⟨Φ₁', ?_, by simp [Φ₁', Φα₃, Φα₂, Φα₁], by simp [Φ₁', Φα₃],
      by simp [Φ₁'], by simp [Φ₁', Φα₃, Φα₂]⟩, hnconf⟩
  rw [evalSeq_mul, heα, Option.bind_some, reconcilerSeq_def, hrecL,
    show FreeMonoid.ofList [τ₂] = FreeMonoid.of τ₂ * 1 from rfl, evalSeq_of_mul, h₁',
    Option.bind_some, evalSeq_one]

end DomainInstantiations

end

end Papers.arxiv_2110_06313
