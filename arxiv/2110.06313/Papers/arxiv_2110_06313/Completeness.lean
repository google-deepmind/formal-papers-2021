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

import Mathlib.Data.Finset.Card

/-!
# Non-Breaking Filesystems and Semantic Completeness for Simple Sequences

This module formalizes the second half of Section 5 (``, lines
1121–1232) of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms,
building on `NodeTree`, `Defs`, `Rewriting`, `SimpleSeqBasics`, and `OrderChains`:
1. **Non-breaking filesystem characterization (Theorem ``)**: `NonBreakingCond`
   and `nonBreaking_evalSeq_iff`, characterizing when a non-breaking simple sequence `α` succeeds
   on a filesystem `Φ`.
2. **Type-agreement invariance (Corollary ``)**:
   `evalSeq_ne_none_iff_of_agree_tp`, showing that `evalSeq T α Φ₁ ≠ none ↔ evalSeq T α Φ₂ ≠ none`
   whenever `Φ₁` and `Φ₂` agree in value type on nodes of `α` and on nodes comparable to
   structural commands of `α`.
3. **Semantic completeness for simple sequences (Theorem ``)**:
   part (a) (`wequiv_zero_of_semEquiv_zero_of_simple`, `SemEquiv T (↑α) 0 → Wequiv T (↑α) 0` under
   `[Nonempty D] [Nonempty F] [Nonempty E]`) and part (b) (`wequiv_of_semEquiv_of_simple`,
   `SemEquiv T (↑α) (↑β) → Wequiv T (↑α) (↑β)` under `[Nontrivial D] [Nontrivial F]
   [Nontrivial E]`).
4. **Single-element data-type counterexample**: `simple_completeness_subsingleton_counterexample`,
   showing that part (b) fails when `E := Unit` (`Subsingleton Unit`).

## Main declarations

* `NonBreakingCond`, `nonBreakingCond_def`, `nonBreakingCond_iff`, `nonBreaking_evalSeq_iff`.
* `evalSeq_ne_none_iff_of_agree_tp`.
* `wequiv_zero_of_semEquiv_zero_of_simple`, `wequiv_of_semEquiv_of_simple`.
* `simple_completeness_subsingleton_counterexample`.

## Source correspondence

* Theorem ``: `NonBreakingCond`, `nonBreaking_evalSeq_iff`.
* Corollary ``: `evalSeq_ne_none_iff_of_agree_tp`.
* Theorem `` (a) and (b): `wequiv_zero_of_semEquiv_zero_of_simple`,
  `wequiv_of_semEquiv_of_simple`.
* Single-element empty-type counterexample (lines 1223–1231):
  `simple_completeness_subsingleton_counterexample`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section NonBreakingCharacterization

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Non-breaking condition for a simple sequence `α` on a filesystem `Φ` (Theorem
``): for every command `σ ∈ α.toList`,
(a) `(Φ σ.node).tp = σ.inType`,
(b) if `σ` is a leader of `α` with `σ.inType = .empty` and `σ.outType ∈ {.file, .dir}`, every
    strict ancestor `a` of `σ.node` is a directory, and
(c) if `σ.inType = .dir` and `σ.outType ∈ {.file, .empty}`, every strict descendant `b` of
    `σ.node` not appearing as a target node in `α` is empty. -/
def NonBreakingCond (T : NodeStructure N) (α : CommandSeq N D F E)
    (Φ : Filesystem T D F E) : Prop :=
  ∀ σ ∈ α.toList,
    (Φ σ.node).tp = σ.inType ∧
    (IsLeader T α σ → σ.inType = .empty ∧ (σ.outType = .file ∨ σ.outType = .dir) →
      ∀ a, T.lt a σ.node → (Φ a).tp = .dir) ∧
    (σ.inType = .dir ∧ (σ.outType = .file ∨ σ.outType = .empty) →
      ∀ b, T.lt σ.node b → b ∉ α.toList.map Command.node → (Φ b).tp = .empty)

/-- Definitional equality expanding `NonBreakingCond`. -/
theorem nonBreakingCond_def (T : NodeStructure N) (α : CommandSeq N D F E)
    (Φ : Filesystem T D F E) :
    NonBreakingCond T α Φ =
      (∀ σ ∈ α.toList,
        (Φ σ.node).tp = σ.inType ∧
        (IsLeader T α σ → σ.inType = .empty ∧ (σ.outType = .file ∨ σ.outType = .dir) →
          ∀ a, T.lt a σ.node → (Φ a).tp = .dir) ∧
        (σ.inType = .dir ∧ (σ.outType = .file ∨ σ.outType = .empty) →
          ∀ b, T.lt σ.node b → b ∉ α.toList.map Command.node → (Φ b).tp = .empty)) := by
  unfold NonBreakingCond; rfl

@[simp]
theorem nonBreakingCond_iff {T : NodeStructure N} {α : CommandSeq N D F E}
    {Φ : Filesystem T D F E} :
    NonBreakingCond T α Φ ↔
      ∀ σ ∈ α.toList,
        (Φ σ.node).tp = σ.inType ∧
        (IsLeader T α σ → σ.inType = .empty ∧ (σ.outType = .file ∨ σ.outType = .dir) →
          ∀ a, T.lt a σ.node → (Φ a).tp = .dir) ∧
        (σ.inType = .dir ∧ (σ.outType = .file ∨ σ.outType = .empty) →
          ∀ b, T.lt σ.node b → b ∉ α.toList.map Command.node → (Φ b).tp = .empty) := by
  unfold NonBreakingCond; rfl

private theorem isTree_update_iff {T : NodeStructure N} (Φ : Filesystem T D F E) (n : N)
    (x : FsValue D F E) [DecidableEq N] :
    T.IsTree (Function.update Φ n x) ↔
      (x.tp ≠ .empty → ∀ p, T.parent n = some p → (Φ p).tp = .dir) ∧
      (x.tp ≠ .dir → ∀ c, T.parent c = some n → (Φ c).tp = .empty) := by
  have hup : (fun m ↦ (Function.update Φ n x m).tp) =
      Function.update (fun m ↦ (Φ m).tp) n x.tp := by
    ext m
    by_cases hm : m = n
    · subst hm; simp [Function.update_self]
    · simp [Function.update_of_ne hm]
  rw [T.isTree_iff_isTreeTp, hup]
  exact T.isTreeTp_update_iff ((T.isTree_iff_isTreeTp Φ).mp Φ.isTree) n x.tp

private theorem isLeader_iff_of_perm {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hperm : α.toList.Perm β.toList) (σ : Command N D F E) :
    IsLeader T α σ ↔ IsLeader T β σ := by
  simp only [isLeader_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hperm.mem_iff.mp h1, fun τ hτ ↦ h2 τ (hperm.mem_iff.mpr hτ)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hperm.mem_iff.mpr h1, fun τ hτ ↦ h2 τ (hperm.mem_iff.mp hτ)⟩⟩

private theorem nonBreakingCond_iff_of_perm {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hperm : α.toList.Perm β.toList) (Φ : Filesystem T D F E) :
    NonBreakingCond T α Φ ↔ NonBreakingCond T β Φ := by
  have hmap : (α.toList.map Command.node).Perm (β.toList.map Command.node) :=
    hperm.map Command.node
  have haux : ∀ {γ δ : CommandSeq N D F E}, γ.toList.Perm δ.toList →
      (γ.toList.map Command.node).Perm (δ.toList.map Command.node) →
      NonBreakingCond T γ Φ → NonBreakingCond T δ Φ := by
    intro γ δ hp hmp hcond σ hσ
    obtain ⟨ha, hb, hc⟩ := hcond σ (hp.mem_iff.mpr hσ)
    exact ⟨ha, fun hl hty a hlt ↦ hb ((isLeader_iff_of_perm hp σ).mpr hl) hty a hlt,
      fun hty b hlt hb_not ↦ hc hty b hlt fun hb_in ↦ hb_not (hmp.mem_iff.mp hb_in)⟩
  exact ⟨haux hperm hmap, haux hperm.symm hmap.symm⟩

private theorem not_wequiv_zero_tail_of_of_mul {T : NodeStructure N}
    {τ : Command N D F E} {α' : CommandSeq N D F E}
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α') : CommandWord N D F E) 0) :
    ¬ Wequiv T (↑α' : CommandWord N D F E) 0 := by
  intro h0
  apply hnz
  have h1 : (↑(FreeMonoid.of τ * α') : CommandWord N D F E) =
      (↑(FreeMonoid.of τ) : CommandWord N D F E) * (↑α' : CommandWord N D F E) :=
    WithZero.coe_mul _ _
  rw [h1]
  simpa using (Wequiv.refl T (↑(FreeMonoid.of τ) : CommandWord N D F E)).mul_congr h0

private theorem no_orderChain_ending_at_leader {T : NodeStructure N}
    {α : CommandSeq N D F E} {σ : Command N D F E} (hlead : IsLeader T α σ)
    {l : List (Command N D F E)} (hchain : OrderChain T l) (hl2 : 2 ≤ l.length)
    (hlmem : ∀ ω ∈ l, ω ∈ α.toList) (hlast : l.getLast? = some σ) : False := by
  obtain ⟨l_pre, rfl⟩ := list_split_last hlast
  cases l_pre using List.reverseRecOn with
  | nil => simp at hl2
  | append_singleton l_init prev =>
    rw [orderChain_iff] at hchain
    have hsplit : (l_init ++ prev :: σ :: []).IsChain (OrderRel T) := by simpa using hchain
    have hrel := (List.isChain_append_cons_cons.mp hsplit).2.1
    exact (isLeader_iff.mp hlead).2 prev (hlmem prev (by simp)) hrel

private theorem apply_ne_none_of_isLeader_of_nonBreakingCond {T : NodeStructure N}
    {τ : Command N D F E} {α' : CommandSeq N D F E}
    (hsim : Simple (FreeMonoid.of τ * α'))
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α') : CommandWord N D F E) 0)
    (hlead : IsLeader T (FreeMonoid.of τ * α') τ)
    {Φ : Filesystem T D F E} (hcond : NonBreakingCond T (FreeMonoid.of τ * α') Φ) :
    τ.apply T Φ ≠ none := by
  classical
  have hτ_mem : τ ∈ (FreeMonoid.of τ * α').toList := by
    rw [FreeMonoid.toList_of_mul]; exact List.mem_cons_self ..
  obtain ⟨hτ_in, hτ_up, hτ_down⟩ := hcond τ hτ_mem
  rw [Command.apply_ne_none_iff]
  refine ⟨hτ_in, (isTree_update_iff Φ _ _).mpr ⟨?_, ?_⟩⟩
  · intro hτo_ne p hp
    rw [← Command.outType_def] at hτo_ne
    by_cases hτi_e : τ.inType = .empty
    · have hτo_or : τ.outType = .file ∨ τ.outType = .dir := by
        cases h : τ.outType with
        | empty => exact absurd h hτo_ne
        | file => exact Or.inl rfl
        | dir => exact Or.inr rfl
      exact hτ_up hlead ⟨hτi_e, hτo_or⟩ p (T.lt_of_parent hp)
    · exact Φ.isTree.parent_tp_eq_dir hp (by rwa [hτ_in])
  · intro hτo_ndir c hc
    rw [← Command.outType_def] at hτo_ndir
    by_cases hτi_d : τ.inType = .dir
    · have hτo_or : τ.outType = .file ∨ τ.outType = .empty := by
        cases h : τ.outType with
        | dir => exact absurd h hτo_ndir
        | file => exact Or.inl rfl
        | empty => exact Or.inr rfl
      by_cases hc_mem : c ∈ (FreeMonoid.of τ * α').toList.map Command.node
      · obtain ⟨σ, hσ_mem, hσ_node⟩ := List.mem_map.mp hc_mem
        have hlt_τσ : T.lt τ.node σ.node := by rw [hσ_node]; exact T.lt_of_parent hc
        have hne : τ.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_τσ)
        have hind : Indep T τ σ := by
          by_contra hnind
          obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
            exists_orderChain_of_not_indep hsim hnz hτ_mem hσ_mem hne hnind
          rcases hlends with ⟨hh, hl⟩ | ⟨hh, hl⟩
          · have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
            rcases transGen_orderRel_dir htr with ⟨_, _, hlt_στ⟩ | ⟨hτu, _, _⟩
            · exact T.lt_asymm hlt_τσ hlt_στ
            · rw [Command.isUp_iff, hτi_d] at hτu
              rcases hτo_or with h | h <;> rw [h] at hτu <;> exact absurd hτu (by decide)
          · exact no_orderChain_ending_at_leader hlead hlchain hl2 hlmem hl
        rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, hτod⟩ | ⟨hσie, _⟩⟩ | ⟨hlt', _⟩
        · exact absurd (T.le_of_lt hlt_τσ) (T.indepNodes_iff.mp hinc).1
        · exact absurd hτod hτo_ndir
        · rw [← hσ_node, (hcond σ hσ_mem).1, hσie]
        · exact absurd hlt' (T.lt_asymm hlt_τσ)
      · exact hτ_down ⟨hτi_d, hτo_or⟩ c (T.lt_of_parent hc) hc_mem
    · exact Φ.isTree.tp_eq_empty_of_lt (T.lt_of_parent hc) (by rwa [hτ_in])

private theorem orderRel_of_isLeader_tail {T : NodeStructure N}
    {τ σ : Command N D F E} {α' : CommandSeq N D F E}
    (hσ_mem : σ ∈ (FreeMonoid.of τ * α').toList)
    (hnot_all : ¬ IsLeader T (FreeMonoid.of τ * α') σ)
    (hlead_α' : IsLeader T α' σ) :
    OrderRel T τ σ := by
  rw [isLeader_iff] at hnot_all hlead_α'
  push Not at hnot_all
  obtain ⟨x, hx_mem, hord_x⟩ := hnot_all hσ_mem
  rw [FreeMonoid.toList_of_mul, List.mem_cons] at hx_mem
  rcases hx_mem with rfl | hx_α'
  · exact hord_x
  · exact absurd hord_x (hlead_α'.2 x hx_α')

private theorem nonBreakingCond_tail_of_apply {T : NodeStructure N}
    {τ : Command N D F E} {α' : CommandSeq N D F E}
    (hsim : Simple (FreeMonoid.of τ * α'))
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α') : CommandWord N D F E) 0)
    (hlead : IsLeader T (FreeMonoid.of τ * α') τ)
    {Φ ψ : Filesystem T D F E}
    (hcond : NonBreakingCond T (FreeMonoid.of τ * α') Φ)
    (happ : τ.apply T Φ = some ψ) :
    NonBreakingCond T α' ψ := by
  have hτ_mem : τ ∈ (FreeMonoid.of τ * α').toList := by
    rw [FreeMonoid.toList_of_mul]; exact List.mem_cons_self ..
  obtain ⟨hτ_in, hτ_up, _⟩ := hcond τ hτ_mem
  obtain ⟨_, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp happ
  intro σ hσ_α'
  have hσ_mem : σ ∈ (FreeMonoid.of τ * α').toList := by
    rw [FreeMonoid.toList_of_mul]; exact List.mem_cons_of_mem τ hσ_α'
  have hσ_ne_τ : σ.node ≠ τ.node := (Simple.of_mul.mp hsim).1 σ hσ_α'
  obtain ⟨hσ_in, hσ_up, hσ_down⟩ := hcond σ hσ_mem
  refine ⟨by rw [hψ_other σ.node hσ_ne_τ, hσ_in], ?_, ?_⟩
  · intro hlead_α' ⟨hσie, hσoe⟩ a hlt_aσ
    by_cases ha_eq : a = τ.node
    · subst ha_eq
      have hlt_τσ : T.lt τ.node σ.node := hlt_aσ
      by_cases hlead_all : IsLeader T (FreeMonoid.of τ * α') σ
      · by_cases hind : Indep T τ σ
        · rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, hτod⟩ | ⟨_, hσoe_e⟩⟩ | ⟨hlt', _⟩
          · exact absurd (T.le_of_lt hlt_τσ) (T.indepNodes_iff.mp hinc).1
          · rw [hψ_self, ← Command.outType_def, hτod]
          · rcases hσoe with h | h <;> rw [h] at hσoe_e <;> cases hσoe_e
          · exact absurd hlt' (T.lt_asymm hlt_τσ)
        · obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
            exists_orderChain_of_not_indep hsim hnz hτ_mem hσ_mem hσ_ne_τ.symm hind
          rcases hlends with ⟨_, hl⟩ | ⟨hh, hl⟩
          · exact False.elim (no_orderChain_ending_at_leader hlead_all hlchain hl2 hlmem hl)
          · have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
            rcases transGen_orderRel_dir htr with ⟨hσd, _, _⟩ | ⟨_, _, hlt_στ⟩
            · rw [Command.isDown_iff, hσie] at hσd
              cases hσd
            · exact absurd hlt_στ (T.lt_asymm hlt_τσ)
      · have hord := orderRel_of_isLeader_tail hσ_mem hlead_all hlead_α'
        rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨_, _, hτod, _, _⟩
        · rw [hσie] at h1; cases h1
        · rw [hψ_self, ← Command.outType_def, hτod]
    · rw [hψ_other a ha_eq]
      by_cases hlead_all : IsLeader T (FreeMonoid.of τ * α') σ
      · exact hσ_up hlead_all ⟨hσie, hσoe⟩ a hlt_aσ
      · have hord := orderRel_of_isLeader_tail hσ_mem hlead_all hlead_α'
        rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨hp, hτi_or, hτod, _, _⟩
        · rw [hσie] at h1; cases h1
        · have hle_aτ : T.le a τ.node := T.le_parent_of_lt hlt_aσ hp
          rcases T.le_iff_eq_or_lt.mp hle_aτ with rfl | hlt_aτ
          · exact absurd rfl ha_eq
          · rcases hτi_or with hτie | hτif
            · exact hτ_up hlead ⟨hτie, Or.inr hτod⟩ a hlt_aτ
            · exact Φ.isTree.tp_eq_dir_of_lt hlt_aτ (by rw [hτ_in, hτif]; decide)
  · intro ⟨hσid, hσod⟩ b hlt_σb hb_not
    by_cases hb_eq : b = τ.node
    · subst hb_eq
      have hlt_στ : T.lt σ.node τ.node := hlt_σb
      by_cases hind : Indep T σ τ
      · rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, hσod_d⟩ | ⟨_, hτoe⟩⟩ | ⟨hlt', _⟩
        · exact absurd (T.le_of_lt hlt_στ) (T.indepNodes_iff.mp hinc).1
        · rcases hσod with h | h <;> rw [h] at hσod_d <;> cases hσod_d
        · rw [hψ_self, ← Command.outType_def, hτoe]
        · exact absurd hlt' (T.lt_asymm hlt_στ)
      · obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
          exists_orderChain_of_not_indep hsim hnz hσ_mem hτ_mem hσ_ne_τ hind
        rcases hlends with ⟨_, hl⟩ | ⟨hh, hl⟩
        · exact False.elim (no_orderChain_ending_at_leader hlead hlchain hl2 hlmem hl)
        · have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
          obtain ⟨x, hτx, _⟩ := Relation.TransGen.head'_iff.mp htr
          rcases orderRel_iff.mp hτx with ⟨_, _, hτoe, _, _⟩ | ⟨_, hτi_or, hτod, _, _⟩
          · rw [hψ_self, ← Command.outType_def, hτoe]
          · have hτu : τ.IsUp := by
              rw [Command.isUp_iff, hτod]
              rcases hτi_or with h | h <;> rw [h] <;> decide
            have hσd : σ.IsDown := by
              rw [Command.isDown_iff, hσid]
              rcases hσod with h | h <;> rw [h] <;> decide
            rcases transGen_orderRel_dir htr with ⟨hτd, _, _⟩ | ⟨_, hσu, _⟩
            · exact absurd ⟨hτu, hτd⟩ (Command.not_isUp_and_isDown τ)
            · exact absurd ⟨hσu, hσd⟩ (Command.not_isUp_and_isDown σ)
    · rw [hψ_other b hb_eq]
      apply hσ_down ⟨hσid, hσod⟩ b hlt_σb
      rw [FreeMonoid.toList_of_mul, List.map_cons, List.mem_cons, not_or]
      exact ⟨hb_eq, hb_not⟩

private theorem nonBreakingCond_cons_of_apply {T : NodeStructure N}
    {τ : Command N D F E} {α' : CommandSeq N D F E}
    (hsim : Simple (FreeMonoid.of τ * α'))
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α') : CommandWord N D F E) 0)
    (_hlead : IsLeader T (FreeMonoid.of τ * α') τ)
    {Φ ψ : Filesystem T D F E}
    (happ : τ.apply T Φ = some ψ)
    (hcond' : NonBreakingCond T α' ψ) :
    NonBreakingCond T (FreeMonoid.of τ * α') Φ := by
  have hτ_mem : τ ∈ (FreeMonoid.of τ * α').toList := by
    rw [FreeMonoid.toList_of_mul]; exact List.mem_cons_self ..
  obtain ⟨hΦ_τ, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp happ
  intro σ hσ_mem
  rw [FreeMonoid.toList_of_mul, List.mem_cons] at hσ_mem
  rcases hσ_mem with hσ_eq | hσ_α'
  · rw [hσ_eq]
    refine ⟨hΦ_τ, ?_, ?_⟩
    · intro _ ⟨_, hτoe⟩ a hlt_aτ
      have ha_ne : a ≠ τ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_aτ)
      rw [← hψ_other a ha_ne]
      apply ψ.isTree.tp_eq_dir_of_lt hlt_aτ
      rw [hψ_self, ← Command.outType_def]
      rcases hτoe with h | h <;> rw [h] <;> decide
    · intro ⟨_, hτoe⟩ b hlt_τb _
      have hb_ne : b ≠ τ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_τb)
      rw [← hψ_other b hb_ne]
      apply ψ.isTree.tp_eq_empty_of_lt hlt_τb
      rw [hψ_self, ← Command.outType_def]
      rcases hτoe with h | h <;> rw [h] <;> decide
  · have hσ_ne_τ : σ.node ≠ τ.node := (Simple.of_mul.mp hsim).1 σ hσ_α'
    have hσ_all : σ ∈ (FreeMonoid.of τ * α').toList := by
      rw [FreeMonoid.toList_of_mul]; exact List.mem_cons_of_mem τ hσ_α'
    obtain ⟨hσ_in, hσ_up, hσ_down⟩ := hcond' σ hσ_α'
    refine ⟨by rw [← hψ_other σ.node hσ_ne_τ, hσ_in], ?_, ?_⟩
    · intro hlead_all ⟨hσie, hσoe⟩ a hlt_aσ
      have hlead_α' : IsLeader T α' σ := isLeader_iff.mpr
        ⟨hσ_α', fun x hx ↦ (isLeader_iff.mp hlead_all).2 x
          (by rw [FreeMonoid.toList_of_mul]; exact List.mem_cons_of_mem τ hx)⟩
      have hψa : (ψ a).tp = .dir := hσ_up hlead_α' ⟨hσie, hσoe⟩ a hlt_aσ
      by_cases ha_eq : a = τ.node
      · rw [ha_eq] at hlt_aσ ⊢
        have hlt_τσ : T.lt τ.node σ.node := hlt_aσ
        have hind : Indep T τ σ := by
          by_contra hnind
          obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
            exists_orderChain_of_not_indep hsim hnz hτ_mem hσ_all hσ_ne_τ.symm hnind
          rcases hlends with ⟨_, hl⟩ | ⟨hh, hl⟩
          · exact False.elim (no_orderChain_ending_at_leader hlead_all hlchain hl2 hlmem hl)
          · have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
            rcases transGen_orderRel_dir htr with ⟨hσd, _, _⟩ | ⟨_, _, hlt_στ⟩
            · rw [Command.isDown_iff, hσie] at hσd
              cases hσd
            · exact T.lt_asymm hlt_τσ hlt_στ
        rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨hτid, _⟩ | ⟨_, hσoe_e⟩⟩ | ⟨hlt', _⟩
        · exact absurd (T.le_of_lt hlt_τσ) (T.indepNodes_iff.mp hinc).1
        · rw [hΦ_τ, hτid]
        · rcases hσoe with h | h <;> rw [h] at hσoe_e <;> cases hσoe_e
        · exact absurd hlt' (T.lt_asymm hlt_τσ)
      · rwa [hψ_other a ha_eq] at hψa
    · intro ⟨hσid, hσod⟩ b hlt_σb hb_not
      rw [FreeMonoid.toList_of_mul, List.map_cons, List.mem_cons, not_or] at hb_not
      rw [← hψ_other b hb_not.1]
      exact hσ_down ⟨hσid, hσod⟩ b hlt_σb hb_not.2

/-- Theorem ``: for a non-breaking simple sequence `α` (`Simple α` and
`¬ Wequiv T (↑α) 0`) and a filesystem `Φ : Filesystem T D F E`, `evalSeq T α Φ ≠ none` iff
`NonBreakingCond T α Φ` holds. -/
theorem nonBreaking_evalSeq_iff {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (Φ : Filesystem T D F E) :
    evalSeq T α Φ ≠ none ↔ NonBreakingCond T α Φ := by
  suffices hmain : ∀ (k : ℕ) (α : CommandSeq N D F E) (Φ : Filesystem T D F E),
      α.toList.length = k → Simple α → ¬ Wequiv T (↑α : CommandWord N D F E) 0 →
      (evalSeq T α Φ ≠ none ↔ NonBreakingCond T α Φ) from
    hmain α.toList.length α Φ rfl hsim hnz
  intro k
  induction k with
  | zero =>
    intro α Φ hlen _ _
    have hnil : α.toList = [] := List.eq_nil_of_length_eq_zero hlen
    have hone : α = 1 :=
      freeMonoid_eq_of_toList_eq (by simpa using hnil : α.toList = (1 : CommandSeq N D F E).toList)
    subst hone
    simp
  | succ k ih =>
    intro α Φ hlen hsim hnz
    have hα_ne : α ≠ 1 := fun h1 ↦ by
      rw [h1, FreeMonoid.toList_one, List.length_nil] at hlen
      exact Nat.succ_ne_zero k hlen.symm
    obtain ⟨τ, hlead⟩ := exists_isLeader_of_ne_one (T := T) hα_ne
    obtain ⟨l₁, l₂, ha_eq⟩ := List.append_of_mem (isLeader_iff.mp hlead).1
    have hα_of : α = FreeMonoid.ofList (l₁ ++ τ :: l₂) :=
      freeMonoid_eq_of_toList_eq (by simpa using ha_eq)
    let α' : CommandSeq N D F E := FreeMonoid.ofList (l₁ ++ l₂)
    let β : CommandSeq N D F E := FreeMonoid.of τ * α'
    have hβ_list : β.toList = τ :: (l₁ ++ l₂) := by
      rw [FreeMonoid.toList_of_mul]
    have hperm : α.toList.Perm β.toList := by
      rw [ha_eq, hβ_list]
      exact (List.perm_cons_append_cons τ List.Perm.rfl).symm
    have hweq : Wequiv T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) := by
      have hβ_of : β = FreeMonoid.ofList (τ :: l₁ ++ l₂) :=
        freeMonoid_eq_of_toList_eq (by simpa using hβ_list)
      rw [hα_of, hβ_of]
      exact wequiv_cons_of_isLeader (hα_of ▸ hsim) (hα_of ▸ hlead) (hα_of ▸ hnz)
    have hsem : evalSeq T α Φ = evalSeq T β Φ := by
      have hs := (semEquiv_def _ _ _).mp (Wequiv.semEquiv hweq) Φ
      simpa only [evalWord_coe] using hs
    have hsimβ : Simple β := hsim.perm hperm
    have hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0 := fun h0 ↦ hnz (hweq.trans h0)
    have hleadβ : IsLeader T β τ := (isLeader_iff_of_perm hperm τ).mp hlead
    have hcond_iff : NonBreakingCond T α Φ ↔ NonBreakingCond T β Φ :=
      nonBreakingCond_iff_of_perm hperm Φ
    have hlen' : α'.toList.length = k := by
      rw [ha_eq, List.length_append, List.length_cons] at hlen
      simp only [α', List.length_append]
      omega
    have hsimα' : Simple α' := Simple.of_erase_middle (hα_of ▸ hsim)
    have hnzα' : ¬ Wequiv T (↑α' : CommandWord N D F E) 0 :=
      not_wequiv_zero_tail_of_of_mul hnzβ
    rw [hsem, hcond_iff]
    constructor
    · intro heval
      rw [evalSeq_of_mul] at heval
      cases happ : τ.apply T Φ with
      | none => rw [happ] at heval; exact absurd rfl heval
      | some ψ =>
        rw [happ, Option.bind_some] at heval
        have hcond' := (ih α' ψ hlen' hsimα' hnzα').mp heval
        exact nonBreakingCond_cons_of_apply hsimβ hnzβ hleadβ happ hcond'
    · intro hcond
      have hτ_ok := apply_ne_none_of_isLeader_of_nonBreakingCond hsimβ hnzβ hleadβ hcond
      obtain ⟨ψ, happ⟩ := Option.ne_none_iff_exists'.mp hτ_ok
      have hcond' := nonBreakingCond_tail_of_apply hsimβ hnzβ hleadβ hcond happ
      rw [evalSeq_of_mul, happ, Option.bind_some]
      exact (ih α' ψ hlen' hsimα' hnzα').mpr hcond'

/-- Corollary ``: if `α` is a simple sequence and filesystems `Φ₁, Φ₂`
agree in value type on every node in `α` and on every node comparable (`T.le n σ.node ∨
T.le σ.node n`) to the node of a structural command `σ ∈ α.toList`, then `α` succeeds on `Φ₁` iff
it succeeds on `Φ₂`. -/
theorem evalSeq_ne_none_iff_of_agree_tp {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (Φ₁ Φ₂ : Filesystem T D F E)
    (hagree : ∀ n : N,
      (n ∈ α.toList.map Command.node ∨
        ∃ σ ∈ α.toList, σ.IsStructural ∧ (T.le n σ.node ∨ T.le σ.node n)) →
      (Φ₁ n).tp = (Φ₂ n).tp) :
    evalSeq T α Φ₁ ≠ none ↔ evalSeq T α Φ₂ ≠ none := by
  by_cases h0 : Wequiv T (↑α : CommandWord N D F E) 0
  · have hsem := (semEquiv_def _ _ _).mp (Wequiv.semEquiv h0)
    have h1 : evalSeq T α Φ₁ = none := by
      simpa only [evalWord_coe, evalWord_zero] using hsem Φ₁
    have h2 : evalSeq T α Φ₂ = none := by
      simpa only [evalWord_coe, evalWord_zero] using hsem Φ₂
    simp [h1, h2]
  · have haux : ∀ (Ψ₁ Ψ₂ : Filesystem T D F E),
        (∀ n : N,
          (n ∈ α.toList.map Command.node ∨
            ∃ σ ∈ α.toList, σ.IsStructural ∧ (T.le n σ.node ∨ T.le σ.node n)) →
          (Ψ₁ n).tp = (Ψ₂ n).tp) →
        NonBreakingCond T α Ψ₁ → NonBreakingCond T α Ψ₂ := by
      intro Ψ₁ Ψ₂ hag hcond σ hσ
      obtain ⟨ha, hb, hc⟩ := hcond σ hσ
      have hnode_eq : (Ψ₁ σ.node).tp = (Ψ₂ σ.node).tp :=
        hag σ.node (Or.inl (List.mem_map_of_mem hσ))
      refine ⟨hnode_eq ▸ ha, ?_, ?_⟩
      · intro hlead ⟨hσie, hσoe⟩ a hlt_aσ
        have hstr : σ.IsStructural := by
          rw [Command.isStructural_iff, hσie]
          rcases hσoe with h | h <;> rw [h] <;> decide
        have ha_eq : (Ψ₁ a).tp = (Ψ₂ a).tp :=
          hag a (Or.inr ⟨σ, hσ, hstr, Or.inl (T.le_of_lt hlt_aσ)⟩)
        rw [← ha_eq]
        exact hb hlead ⟨hσie, hσoe⟩ a hlt_aσ
      · intro ⟨hσid, hσod⟩ b hlt_σb hb_not
        have hstr : σ.IsStructural := by
          rw [Command.isStructural_iff, hσid]
          rcases hσod with h | h <;> rw [h] <;> decide
        have hb_eq : (Ψ₁ b).tp = (Ψ₂ b).tp :=
          hag b (Or.inr ⟨σ, hσ, hstr, Or.inr (T.le_of_lt hlt_σb)⟩)
        rw [← hb_eq]
        exact hc ⟨hσid, hσod⟩ b hlt_σb hb_not
    rw [nonBreaking_evalSeq_iff hsim h0 Φ₁, nonBreaking_evalSeq_iff hsim h0 Φ₂]
    exact ⟨haux Φ₁ Φ₂ hagree, haux Φ₂ Φ₁ fun n hn ↦ (hagree n hn).symm⟩

end NonBreakingCharacterization

section SimpleCompleteness

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- A leader `σ` of `α` that is not a no-op empty command `⟨n, .empty, .empty _⟩`. -/
private def ActiveLeader (T : NodeStructure N) (α : CommandSeq N D F E)
    (σ : Command N D F E) : Prop :=
  IsLeader T α σ ∧ ¬ (σ.inType = .empty ∧ σ.outType = .empty)

private theorem activeLeader_lt_inType_dir {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ₁ σ₂ : Command N D F E} (ha₁ : ActiveLeader T α σ₁) (ha₂ : ActiveLeader T α σ₂)
    (hlt : T.lt σ₁.node σ₂.node) :
    σ₁.inType = .dir := by
  by_contra hne_dir
  have hne : σ₁.node ≠ σ₂.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt)
  have hnind : ¬ Indep T σ₁ σ₂ := by
    intro hind
    rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, _⟩ | h2⟩ | ⟨hlt', _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
    · exact hne_dir h1
    · exact ha₂.2 h2
    · exact T.lt_asymm hlt hlt'
  obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
    exists_orderChain_of_not_indep hsim hnz (isLeader_iff.mp ha₁.1).1
      (isLeader_iff.mp ha₂.1).1 hne hnind
  rcases hlends with ⟨_, hl⟩ | ⟨_, hl⟩
  · exact no_orderChain_ending_at_leader ha₂.1 hlchain hl2 hlmem hl
  · exact no_orderChain_ending_at_leader ha₁.1 hlchain hl2 hlmem hl

private noncomputable def witnessFsFn [Nonempty D] [Nonempty F] [Nonempty E]
    (T : NodeStructure N) (α : CommandSeq N D F E) (k : N) : FsValue D F E := by
  classical
  exact if ∃ σ, ActiveLeader T α σ ∧ T.lt k σ.node then
    FsValue.defaultOfType .dir
  else if h : ∃ σ, ActiveLeader T α σ ∧ σ.node = k then
    FsValue.defaultOfType (Classical.choose h).inType
  else
    FsValue.defaultOfType .empty

private noncomputable def witnessFs [Nonempty D] [Nonempty F] [Nonempty E]
    (T : NodeStructure N) (α : CommandSeq N D F E) : Filesystem T D F E where
  toFun := witnessFsFn T α
  isTree := by
    classical
    refine NodeStructure.IsTree.of_finite_le_support (fun m p hmp hm ↦ ?_)
      (α.toList.map Command.node).toFinset fun x hx ↦ ?_
    · change (witnessFsFn T α m).tp ≠ .empty at hm
      by_cases h1 : ∃ σ, ActiveLeader T α σ ∧ T.lt m σ.node
      · obtain ⟨σ, hact, hlt⟩ := h1
        have hp : ∃ σ, ActiveLeader T α σ ∧ T.lt p σ.node :=
          ⟨σ, hact, T.lt_trans (T.lt_of_parent hmp) hlt⟩
        unfold witnessFsFn
        simp only [hp, ↓reduceIte, FsValue.tp_defaultOfType]
      · by_cases h2 : ∃ σ, ActiveLeader T α σ ∧ σ.node = m
        · obtain ⟨hact, hnode⟩ := Classical.choose_spec h2
          have hp : ∃ σ, ActiveLeader T α σ ∧ T.lt p σ.node := by
            refine ⟨Classical.choose h2, hact, ?_⟩
            rw [hnode]
            exact T.lt_of_parent hmp
          unfold witnessFsFn
          simp only [hp, ↓reduceIte, FsValue.tp_defaultOfType]
        · unfold witnessFsFn at hm
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte, FsValue.tp_defaultOfType] at hm
          exact absurd rfl hm
    · unfold witnessFsFn at hx
      split_ifs at hx with h1 h2
      · obtain ⟨σ, hact, hlt⟩ := h1
        exact ⟨σ.node, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨σ, (isLeader_iff.mp hact.1).1, rfl⟩), T.le_of_lt hlt⟩
      · obtain ⟨hact, hnode⟩ := Classical.choose_spec h2
        refine ⟨(Classical.choose h2).node, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨Classical.choose h2, (isLeader_iff.mp hact.1).1, rfl⟩), ?_⟩
        rw [hnode]; exact T.le_refl x
      · simp only [FsValue.tp_defaultOfType] at hx; exact absurd rfl hx

private theorem witnessFs_tp_of_lt_activeLeader [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α : CommandSeq N D F E} {σ : Command N D F E}
    (ha : ActiveLeader T α σ) {a : N} (hlt : T.lt a σ.node) :
    (witnessFs T α a).tp = .dir := by
  classical
  change (witnessFsFn T α a).tp = .dir
  unfold witnessFsFn
  have hex : ∃ τ, ActiveLeader T α τ ∧ T.lt a τ.node := ⟨σ, ha, hlt⟩
  simp [hex]

private theorem witnessFs_tp_of_activeLeader [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ : Command N D F E} (ha : ActiveLeader T α σ) :
    (witnessFs T α σ.node).tp = σ.inType := by
  classical
  change (witnessFsFn T α σ.node).tp = σ.inType
  unfold witnessFsFn
  split_ifs with h1 h2
  · obtain ⟨τ, hact_τ, hlt⟩ := h1
    simp only [FsValue.tp_defaultOfType]
    exact (activeLeader_lt_inType_dir hsim hnz ha hact_τ hlt).symm
  · obtain ⟨hact_c, hnode_c⟩ := Classical.choose_spec h2
    have heq : Classical.choose h2 = σ :=
      hsim.eq_of_mem_of_node_eq (isLeader_iff.mp hact_c.1).1 (isLeader_iff.mp ha.1).1 hnode_c
    simp only [FsValue.tp_defaultOfType, heq]
  · exact absurd ⟨σ, ha, rfl⟩ h2

private theorem nodup_of_orderChain {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : OrderChain T l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ih (orderChain_iff.mpr (orderChain_iff.mp hchain).tail)⟩
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ha
    have hsplit : ((a :: r₁) ++ a :: r₂).IsChain (OrderRel T) := by simpa using hchain
    have hpref : OrderChain T (a :: r₁ ++ [a]) := by
      rw [orderChain_iff]
      simpa using (List.isChain_split.mp hsplit).1
    have hlast : (a :: r₁ ++ [a]).getLast? = some a := List.getLast?_concat
    exact OrderRel.no_cycle a (hpref.transGen_of_ends (by simp) rfl hlast)

private theorem exists_activeLeader_chain {T : NodeStructure N} {α : CommandSeq N D F E}
    {τ : Command N D F E} (hτ : τ ∈ α.toList) (hnlead : ¬ IsLeader T α τ) :
    ∃ σ, ActiveLeader T α σ ∧ Relation.TransGen (OrderRel T) σ τ := by
  classical
  have hstep : ∀ (k : ℕ),
      (∃ σ, ActiveLeader T α σ ∧ Relation.TransGen (OrderRel T) σ τ) ∨
        ∃ l : List (Command N D F E), l.length = k + 1 ∧
          (∀ ω ∈ l, ω ∈ α.toList) ∧ OrderChain T l ∧ l.getLast? = some τ := by
    intro k
    induction k with
    | zero =>
      refine Or.inr ⟨[τ], rfl, fun ω hω ↦ ?_, OrderChain.singleton T τ, rfl⟩
      simp only [List.mem_singleton] at hω; subst hω; exact hτ
    | succ k ih =>
      rcases ih with hex | ⟨l, hlen, hlmem, hlchain, hlast⟩
      · exact Or.inl hex
      · cases l with
        | nil => simp at hlen
        | cons a l' =>
          by_cases hlead_a : IsLeader T α a
          · have hk_pos : 1 ≤ k := by
              by_contra hk0
              have hk_eq : k = 0 := by omega
              subst hk_eq
              cases l' with
              | cons _ _ => simp at hlen
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                exact hnlead hlead_a
            have htr : Relation.TransGen (OrderRel T) a τ :=
              hlchain.transGen_of_ends (by omega) rfl hlast
            have hstr : a.IsStructural := (transGen_orderRel_prop htr).2.1
            have hact : ActiveLeader T α a := ⟨hlead_a, fun ⟨he1, he2⟩ ↦
              Command.isStructural_iff.mp hstr (he1.trans he2.symm)⟩
            exact Or.inl ⟨a, hact, htr⟩
          · rw [isLeader_iff] at hlead_a
            push Not at hlead_a
            obtain ⟨ρ, hρ_mem, hord⟩ := hlead_a (hlmem a (by simp))
            refine Or.inr ⟨ρ :: a :: l', by simp [hlen], fun ω hω ↦ ?_,
              hlchain.cons_cons hord, ?_⟩
            · rcases List.mem_cons.mp hω with rfl | hω'
              · exact hρ_mem
              · exact hlmem ω hω'
            · simpa using hlast
  rcases hstep α.toList.length with hex | ⟨l, hlen, hlmem, hlchain, _⟩
  · exact hex
  · exfalso
    have hcard := Finset.card_le_card (s := l.toFinset) (t := α.toList.toFinset) fun x hx ↦
      List.mem_toFinset.mpr (hlmem x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup (nodup_of_orderChain hlchain), hlen] at hcard
    have hle := List.toFinset_card_le α.toList
    omega

private theorem witnessFs_nonBreakingCond [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0) :
    NonBreakingCond T α (witnessFs T α) := by
  classical
  intro τ hτ
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlead : IsLeader T α τ
    · by_cases hemp : τ.inType = .empty ∧ τ.outType = .empty
      · change (witnessFsFn T α τ.node).tp = τ.inType
        unfold witnessFsFn
        split_ifs with h1 h2
        · exfalso
          obtain ⟨σ, hact_σ, hlt⟩ := h1
          have hne : τ.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt)
          have hnind : ¬ Indep T τ σ := by
            intro hind
            rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨h1, _⟩ | h2⟩ | ⟨hlt', _⟩
            · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
            · rw [hemp.1] at h1; cases h1
            · exact hact_σ.2 h2
            · exact T.lt_asymm hlt hlt'
          obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ :=
            exists_orderChain_of_not_indep hsim hnz hτ (isLeader_iff.mp hact_σ.1).1 hne hnind
          rcases hlends with ⟨_, hl⟩ | ⟨hh, hl⟩
          · exact no_orderChain_ending_at_leader hact_σ.1 hlchain hl2 hlmem hl
          · have htr := OrderChain.transGen_of_ends hlchain hl2 hh hl
            rcases transGen_orderRel_dir htr with ⟨_, hτd, _⟩ | ⟨_, _, hlt_στ⟩
            · rw [Command.isDown_iff, hemp.1] at hτd
              cases hτd
            · exact T.lt_asymm hlt hlt_στ
        · obtain ⟨hact_c, hnode_c⟩ := Classical.choose_spec h2
          have heq : Classical.choose h2 = τ :=
            hsim.eq_of_mem_of_node_eq (isLeader_iff.mp hact_c.1).1 hτ hnode_c
          rw [heq] at hact_c
          exact absurd hemp hact_c.2
        · simp [hemp.1]
      · exact witnessFs_tp_of_activeLeader hsim hnz ⟨hlead, hemp⟩
    · obtain ⟨σ, hact_σ, htr⟩ := exists_activeLeader_chain hτ hlead
      obtain ⟨y, _, hyτ⟩ := Relation.TransGen.tail'_iff.mp htr
      rcases transGen_orderRel_dir htr with ⟨_, hτd, hlt_τσ⟩ | ⟨hσu, hτu, hlt_στ⟩
      · have hτid : τ.inType = .dir := by
          rcases orderRel_iff.mp hyτ with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h2, h3⟩
          · exact h1
          · exfalso
            have hup : τ.IsUp := by
              rw [Command.isUp_iff, h2]
              rcases h3 with h | h <;> rw [h] <;> decide
            exact Command.not_isUp_and_isDown τ ⟨hup, hτd⟩
        rw [hτid]
        exact witnessFs_tp_of_lt_activeLeader hact_σ hlt_τσ
      · have hτie : τ.inType = .empty := by
          rcases orderRel_iff.mp hyτ with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h3, _⟩
          · exfalso
            have hdown : τ.IsDown := by
              rw [Command.isDown_iff, h1]
              rcases h2 with h | h <;> rw [h] <;> decide
            exact Command.not_isUp_and_isDown τ ⟨hτu, hdown⟩
          · exact h3
        rw [hτie]
        change (witnessFsFn T α τ.node).tp = .empty
        unfold witnessFsFn
        split_ifs with h1 h2
        · exfalso
          obtain ⟨ρ, hact_ρ, hlt_τρ⟩ := h1
          have hdir := activeLeader_lt_inType_dir hsim hnz hact_σ hact_ρ (T.lt_trans hlt_στ hlt_τρ)
          rw [Command.isUp_iff, hdir] at hσu
          cases h : σ.outType <;> rw [h] at hσu <;> exact absurd hσu (by decide)
        · exfalso
          obtain ⟨hact_c, hnode_c⟩ := Classical.choose_spec h2
          have heq : Classical.choose h2 = τ :=
            hsim.eq_of_mem_of_node_eq (isLeader_iff.mp hact_c.1).1 hτ hnode_c
          rw [heq] at hact_c
          exact hlead hact_c.1
        · simp only [FsValue.tp_defaultOfType]
  · intro hlead ⟨hτie, hτoe⟩ a hlt_aτ
    have hemp : ¬ (τ.inType = .empty ∧ τ.outType = .empty) := fun ⟨_, h⟩ ↦ by
      rcases hτoe with h' | h' <;> rw [h'] at h <;> cases h
    exact witnessFs_tp_of_lt_activeLeader ⟨hlead, hemp⟩ hlt_aτ
  · intro ⟨hτid, hτod⟩ b hlt_τb hb_not
    change (witnessFsFn T α b).tp = .empty
    unfold witnessFsFn
    split_ifs with h1 h2
    · exfalso
      obtain ⟨σ, hact_σ, hlt_bσ⟩ := h1
      have hlt_τσ : T.lt τ.node σ.node := T.lt_trans hlt_τb hlt_bσ
      have hne : τ.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_τσ)
      have hnind : ¬ Indep T τ σ := by
        intro hind
        rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨_, h1⟩ | h2⟩ | ⟨hlt', _⟩
        · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_τσ)
        · rcases hτod with h | h <;> rw [h] at h1 <;> cases h1
        · exact hact_σ.2 h2
        · exact T.lt_asymm hlt_τσ hlt'
      obtain ⟨_, _, hmid, _⟩ :=
        structural_chain_of_not_indep hsim hnz hτ (isLeader_iff.mp hact_σ.1).1 hne hnind
      obtain ⟨ω, hω_mem, hω_node, _⟩ := hmid b (Or.inl ⟨hlt_τb, hlt_bσ⟩)
      exact hb_not (List.mem_map.mpr ⟨ω, hω_mem, hω_node⟩)
    · exfalso
      obtain ⟨hact_c, hnode_c⟩ := Classical.choose_spec h2
      exact hb_not (List.mem_map.mpr ⟨Classical.choose h2, (isLeader_iff.mp hact_c.1).1, hnode_c⟩)
    · simp only [FsValue.tp_defaultOfType]

/-- Theorem `` (a): under `[Nonempty D] [Nonempty F] [Nonempty E]`,
any simple sequence `α` semantically equivalent to `0` (`ε`) rewrites to `0` (`Wequiv T (↑α) 0`). -/
theorem wequiv_zero_of_semEquiv_zero_of_simple [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α : CommandSeq N D F E} (hsim : Simple α)
    (hsem : SemEquiv T (↑α : CommandWord N D F E) 0) :
    Wequiv T (↑α : CommandWord N D F E) 0 := by
  by_contra hnz
  let Φ := witnessFs T α
  have hcond : NonBreakingCond T α Φ := witnessFs_nonBreakingCond hsim hnz
  have hne : evalSeq T α Φ ≠ none := (nonBreaking_evalSeq_iff hsim hnz Φ).mpr hcond
  have h0 : evalSeq T α Φ = none := by
    simpa only [evalWord_coe, evalWord_zero] using (semEquiv_def _ _ _).mp hsem Φ
  exact hne h0

private theorem evalSeq_val_of_not_mem_nodes {T : NodeStructure N}
    {α : CommandSeq N D F E} {Φ ψ : Filesystem T D F E}
    (heval : evalSeq T α Φ = some ψ) {n : N}
    (hnot : n ∉ α.toList.map Command.node) :
    ψ n = Φ n := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one =>
    rw [evalSeq_one, Option.some.injEq] at heval
    subst heval; rfl
  | of_mul σ α' ih =>
    rw [evalSeq_of_mul] at heval
    cases happ : σ.apply T Φ with
    | none => rw [happ] at heval; cases heval
    | some Φ' =>
      rw [happ, Option.bind_some] at heval
      rw [FreeMonoid.toList_of_mul, List.map_cons, List.mem_cons, not_or] at hnot
      have h1 := ih heval hnot.2
      have h2 := Command.apply_val_of_ne happ hnot.1
      exact h1.trans h2

private theorem evalSeq_val_of_mem_of_simple {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α) {Φ ψ : Filesystem T D F E}
    (heval : evalSeq T α Φ = some ψ) {σ : Command N D F E} (hσ : σ ∈ α.toList) :
    ψ σ.node = σ.outVal := by
  induction α using FreeMonoid.inductionOn' generalizing Φ with
  | one => simp at hσ
  | of_mul τ α' ih =>
    rw [evalSeq_of_mul] at heval
    cases happ : τ.apply T Φ with
    | none => rw [happ] at heval; cases heval
    | some Φ' =>
      rw [happ, Option.bind_some] at heval
      obtain ⟨hdisj, hsim'⟩ := Simple.of_mul.mp hsim
      rw [FreeMonoid.toList_of_mul, List.mem_cons] at hσ
      rcases hσ with rfl | hσ'
      · have hnot : σ.node ∉ α'.toList.map Command.node := by
          simp only [List.mem_map, not_exists, not_and]
          exact fun x hx hnode ↦ hdisj x hx hnode
        exact (evalSeq_val_of_not_mem_nodes heval hnot).trans (Command.apply_val_self happ)
      · exact ih hsim' heval hσ'

private theorem mem_of_mem_of_semEquiv_of_simple [Nontrivial D] [Nontrivial F] [Nontrivial E]
    {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (hnzα : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0)
    (hsem : SemEquiv T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    {Φ : Filesystem T D F E} (hevalα : evalSeq T α Φ ≠ none)
    {σ : Command N D F E} (hσ : σ ∈ β.toList) :
    σ ∈ α.toList := by
  classical
  have hsem_fn := (semEquiv_def _ _ _).mp hsem
  have hevalβ : evalSeq T β Φ ≠ none := by
    have hs := hsem_fn Φ
    simp only [evalWord_coe] at hs
    rwa [← hs]
  obtain ⟨ψα, hψα⟩ := Option.ne_none_iff_exists'.mp hevalα
  obtain ⟨ψβ, hψβ⟩ := Option.ne_none_iff_exists'.mp hevalβ
  have hψ_eq : ψα = ψβ := by
    have hs := hsem_fn Φ
    simp only [evalWord_coe, hψα, hψβ, Option.some.injEq] at hs
    exact hs
  by_cases hnode_in : σ.node ∈ α.toList.map Command.node
  · obtain ⟨τ, hτ_mem, hτ_node⟩ := List.mem_map.mp hnode_in
    have hτ_in : (Φ τ.node).tp = τ.inType :=
      ((nonBreaking_evalSeq_iff hsimα hnzα Φ).mp hevalα τ hτ_mem).1
    have hσ_in : (Φ σ.node).tp = σ.inType :=
      ((nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp hevalβ σ hσ).1
    have hin_eq : τ.inType = σ.inType := by rw [← hτ_in, hτ_node, hσ_in]
    have hτ_out : ψα τ.node = τ.outVal := evalSeq_val_of_mem_of_simple hsimα hψα hτ_mem
    have hσ_out : ψβ σ.node = σ.outVal := evalSeq_val_of_mem_of_simple hsimβ hψβ hσ
    have hout_eq : τ.outVal = σ.outVal := by rw [← hτ_out, hτ_node, hψ_eq, hσ_out]
    have heq_cmd : τ = σ := Command.ext hτ_node hin_eq hout_eq
    rwa [← heq_cmd]
  · exfalso
    have h1 : ψα σ.node = Φ σ.node := evalSeq_val_of_not_mem_nodes hψα hnode_in
    have h2 : ψβ σ.node = σ.outVal := evalSeq_val_of_mem_of_simple hsimβ hψβ hσ
    have hΦ_eq : Φ σ.node = σ.outVal := by rw [← h1, hψ_eq, h2]
    obtain ⟨y, hy_ne, hy_tp⟩ := exists_ne_of_same_tp (Φ σ.node)
    let Φ' : Filesystem T D F E :=
      Φ.update σ.node y (T.isTree_update_of_tp_eq hy_tp)
    have hag : ∀ n : N,
        (n ∈ α.toList.map Command.node ∨
          ∃ ω ∈ α.toList, ω.IsStructural ∧ (T.le n ω.node ∨ T.le ω.node n)) →
        (Φ n).tp = (Φ' n).tp := by
      intro n _
      by_cases hn : n = σ.node
      · subst hn; simp [Φ', hy_tp]
      · simp [Φ', hn]
    have hevalα' : evalSeq T α Φ' ≠ none :=
      (evalSeq_ne_none_iff_of_agree_tp hsimα Φ Φ' hag).mp hevalα
    have hevalβ' : evalSeq T β Φ' ≠ none := by
      have hs := hsem_fn Φ'
      simp only [evalWord_coe] at hs
      rwa [← hs]
    obtain ⟨ψα', hψα'⟩ := Option.ne_none_iff_exists'.mp hevalα'
    obtain ⟨ψβ', hψβ'⟩ := Option.ne_none_iff_exists'.mp hevalβ'
    have hψ'_eq : ψα' = ψβ' := by
      have hs := hsem_fn Φ'
      simp only [evalWord_coe, hψα', hψβ', Option.some.injEq] at hs
      exact hs
    have h1' : ψα' σ.node = Φ' σ.node := evalSeq_val_of_not_mem_nodes hψα' hnode_in
    have h2' : ψβ' σ.node = σ.outVal := evalSeq_val_of_mem_of_simple hsimβ hψβ' hσ
    have hy_eq : y = Φ σ.node := by
      calc y = Φ' σ.node := by simp [Φ']
        _ = ψα' σ.node := h1'.symm
        _ = ψβ' σ.node := by rw [hψ'_eq]
        _ = σ.outVal := h2'
        _ = Φ σ.node := hΦ_eq.symm
    exact hy_ne hy_eq

/-- Theorem `` (b): under `[Nontrivial D] [Nontrivial F]
[Nontrivial E]`, any two semantically equivalent simple sequences `α, β` are syntactically
equivalent (`Wequiv T (↑α) (↑β)`). -/
theorem wequiv_of_semEquiv_of_simple [Nontrivial D] [Nontrivial F] [Nontrivial E]
    {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (hsem : SemEquiv T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    Wequiv T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) := by
  by_cases h0α : Wequiv T (↑α : CommandWord N D F E) 0
  · have hsemβ0 : SemEquiv T (↑β : CommandWord N D F E) 0 :=
      hsem.symm.trans (Wequiv.semEquiv h0α)
    exact h0α.trans (wequiv_zero_of_semEquiv_zero_of_simple hsimβ hsemβ0).symm
  · have h0β : ¬ Wequiv T (↑β : CommandWord N D F E) 0 := fun h0 ↦
      h0α (wequiv_zero_of_semEquiv_zero_of_simple hsimα (hsem.trans (Wequiv.semEquiv h0)))
    have hnsemα : ¬ SemEquiv T (↑α : CommandWord N D F E) 0 := fun hs ↦
      h0α (wequiv_zero_of_semEquiv_zero_of_simple hsimα hs)
    rw [← nonBreaking_def, nonBreaking_iff] at hnsemα
    obtain ⟨Φ, hΦ⟩ := hnsemα
    rw [evalWord_coe] at hΦ
    have hβ_eval : evalSeq T β Φ ≠ none := by
      have hs := (semEquiv_def _ _ _).mp hsem Φ
      simp only [evalWord_coe] at hs
      rwa [← hs]
    have hmem_iff : ∀ σ, σ ∈ α.toList ↔ σ ∈ β.toList := fun σ ↦
      ⟨mem_of_mem_of_semEquiv_of_simple hsimβ hsimα h0β h0α hsem.symm hβ_eval,
        mem_of_mem_of_semEquiv_of_simple hsimα hsimβ h0α h0β hsem hΦ⟩
    have hperm : α.toList.Perm β.toList :=
      (List.perm_ext_iff_of_nodup hsimα.nodup_commands hsimβ.nodup_commands).mpr hmem_iff
    have hhonβ : HonorsOrder T β := by
      by_contra hnhon
      exact h0β (wequiv_zero_of_not_honorsOrder hsimβ hnhon)
    exact wequiv_of_perm_of_honorsOrder hsimα h0α hperm hhonβ

private def twoNodeParent : Bool → Option Bool
  | false => none
  | true => some false

private theorem twoNodeParent_wf : WellFounded (fun p c : Bool ↦ twoNodeParent c = some p) := by
  refine ⟨fun c ↦ ?_⟩
  cases c with
  | false => exact Acc.intro false fun p hp ↦ by simp [twoNodeParent] at hp
  | true =>
    refine Acc.intro true fun p hp ↦ ?_
    simp only [twoNodeParent, Option.some.injEq] at hp
    subst hp
    exact Acc.intro false fun q hq ↦ by simp [twoNodeParent] at hq

private def twoNodeTree : NodeStructure Bool where
  parent := twoNodeParent
  wf := twoNodeParent_wf

private theorem not_eqStep_from_single {T : NodeStructure N}
    {w₁ w₂ : CommandWord N D F E} (h : EqStep T w₁ w₂) (σ : Command N D F E) :
    w₁ ≠ singleW σ := by
  cases h with
  | swap p q _ | break_same p q _ _ | break_diff p q _ _ _ =>
    intro hu
    induction p using WithZero.recZeroCoe with
    | zero => rw [zero_mul, zero_mul] at hu; exact WithZero.coe_ne_zero hu.symm
    | coe p' =>
      induction q using WithZero.recZeroCoe with
      | zero => rw [mul_zero] at hu; exact WithZero.coe_ne_zero hu.symm
      | coe q' =>
        rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at hu
        have hlen := congrArg (List.length ∘ FreeMonoid.toList) hu
        simp only [Function.comp_apply, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.length_append, List.length_cons, List.length_nil] at hlen
        omega
  | zero_mul _ _ _ =>
    rw [zero_mul, mul_zero, zero_mul]
    exact WithZero.coe_ne_zero.symm
  | mul_zero _ _ _ =>
    rw [mul_zero, mul_zero, zero_mul]
    exact WithZero.coe_ne_zero.symm

/-- Concrete counterexample to Theorem ``(b) when a data type has
only one element (`E := Unit`, `Subsingleton Unit`): on the two-node tree `twoNodeTree`
(`parent true = some false`, `parent false = none`), the simple sequences
`α = FreeMonoid.of ⟨true, .empty, .empty ()⟩ * FreeMonoid.of ⟨false, .dir, .empty ()⟩` and
`β = FreeMonoid.of ⟨false, .dir, .empty ()⟩` are semantically equivalent
(`SemEquiv twoNodeTree (↑α) (↑β)`), yet `¬ Wequiv twoNodeTree (↑α) (↑β)`. -/
theorem simple_completeness_subsingleton_counterexample :
    Subsingleton Unit ∧
      ∃ T : NodeStructure Bool,
        let α : CommandSeq Bool Bool Bool Unit :=
          FreeMonoid.of ⟨true, .empty, .empty ()⟩ * FreeMonoid.of ⟨false, .dir, .empty ()⟩
        let β : CommandSeq Bool Bool Bool Unit :=
          FreeMonoid.of ⟨false, .dir, .empty ()⟩
        Simple α ∧ Simple β ∧
          SemEquiv T (↑α : CommandWord Bool Bool Bool Unit)
            (↑β : CommandWord Bool Bool Bool Unit) ∧
          ¬ Wequiv T (↑α : CommandWord Bool Bool Bool Unit)
            (↑β : CommandWord Bool Bool Bool Unit) := by
  refine ⟨inferInstance, twoNodeTree, ?_⟩
  dsimp only
  let σ₁ : Command Bool Bool Bool Unit := ⟨true, .empty, .empty ()⟩
  let σ₂ : Command Bool Bool Bool Unit := ⟨false, .dir, .empty ()⟩
  let α : CommandSeq Bool Bool Bool Unit := FreeMonoid.of σ₁ * FreeMonoid.of σ₂
  let β : CommandSeq Bool Bool Bool Unit := FreeMonoid.of σ₂
  refine ⟨?_, Simple.of σ₂, ?_, ?_⟩
  · rw [Simple.of_mul]
    refine ⟨fun τ hτ ↦ ?_, Simple.of σ₂⟩
    simp only [FreeMonoid.toList_of, List.mem_singleton] at hτ
    subst hτ
    decide
  · rw [semEquiv_def]
    intro Φ
    simp only [evalWord_coe, evalSeq_of_mul, evalSeq_of]
    by_cases htrue : Φ true = .empty ()
    · have hσ₁ : σ₁.apply twoNodeTree Φ = some Φ := by
        rw [Command.apply_eq_some_iff]
        refine ⟨by simp [σ₁, htrue], ?_, by simp [σ₁, htrue], fun m hm ↦ ?_⟩
        · dsimp only
          let _ := Classical.decEq Bool
          have hupd : Function.update Φ σ₁.node σ₁.outVal = Φ := by
            ext m
            by_cases hm : m = true
            · subst hm; simp [σ₁, htrue]
            · simp [σ₁, hm]
          rw [hupd]
          exact Φ.isTree
        · simp [σ₁] at hm; simp [hm]
      rw [hσ₁, Option.bind_some]
    · have htp_ne : (Φ true).tp ≠ .empty := by
        intro htp
        cases hval : Φ true with
        | dir _ => rw [hval] at htp; cases htp
        | file _ => rw [hval] at htp; cases htp
        | empty u => cases u; exact htrue hval
      have hσ₁_none : σ₁.apply twoNodeTree Φ = none := by
        rw [Command.apply_eq_none_iff]
        exact fun ⟨h1, _⟩ ↦ htp_ne (by simpa [σ₁] using h1)
      have hσ₂_none : σ₂.apply twoNodeTree Φ = none := by
        rw [Command.apply_eq_none_iff]
        rintro ⟨_, htree⟩
        dsimp only at htree
        let _ := Classical.decEq Bool
        have ht_true := NodeStructure.IsTree.parent_tp_eq_dir htree
          (show twoNodeTree.parent true = some false from rfl)
          (by simpa [σ₂] using htp_ne)
        simp [σ₂] at ht_true
      rw [hσ₁_none, hσ₂_none]
      rfl
  · intro hweq
    have hweq' : Wequiv twoNodeTree (↑β : CommandWord Bool Bool Bool Unit)
        (↑α : CommandWord Bool Bool Bool Unit) := hweq.symm
    rw [wequiv_def] at hweq'
    rcases hweq' with h12 | ⟨h10, _⟩
    · rcases Relation.ReflTransGen.cases_head h12 with heq | ⟨_, hstep, _⟩
      · have hlist := congrArg FreeMonoid.toList (WithZero.coe_inj.mp heq)
        simp [α, β] at hlist
      · exact not_eqStep_from_single hstep σ₂ rfl
    · rcases Relation.ReflTransGen.cases_head h10 with heq | ⟨_, hstep, _⟩
      · exact WithZero.coe_ne_zero heq
      · exact not_eqStep_from_single hstep σ₂ rfl

end SimpleCompleteness

end

end Papers.arxiv_2110_06313
