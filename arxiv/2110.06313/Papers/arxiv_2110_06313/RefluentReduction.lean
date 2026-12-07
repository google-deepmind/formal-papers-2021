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
public import «Papers».arxiv_2110_06313.StructuralTheorem
public import «Papers».arxiv_2110_06313.Refluent

import «Papers».arxiv_2110_06313.OrderChains
import «Papers».arxiv_2110_06313.Completeness
import Mathlib.Data.Finset.Card

/-!
# Reduction and Converse Theorems for Refluent Sequences

Formalizes the remainder of Section 7 (``) of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms, building on `Refluent`:
Lemma `` (`refluent_of_mul_left_of_seqIndep`), Lemma ``
(`exists_cmdType_eq_of_orderRel_of_refluent`), `\captp{\alpha}{\beta}` (`capTp`, `capTpList`),
Theorem `` (`reduction_wequiv_of_refluent`, `reduction_of_refluent`), and
Theorem `` (`refluent_mul_left_iff`).

## Main declarations

* `nonBreaking_coe_iff_not_wequiv_zero`, `refluent_of_mul_left_of_seqIndep`.
* `exists_cmdType_eq_of_orderRel_of_refluent`, `capTp`, `capTp_def`, `mem_capTp_iff`, `capTpList`,
  `capTpList_def`, `mem_capTpList_iff`, `capTpList_sublist`, `Simple.capTpList`,
  `HonorsOrder.capTpList`.
* `reduction_wequiv_of_refluent`, `reduction_of_refluent`, `refluent_mul_left_iff`.

## Source correspondence

* Lemmas ``, ``: `refluent_of_mul_left_of_seqIndep`,
  `exists_cmdType_eq_of_orderRel_of_refluent`.
* `\captp{\alpha}{\beta}`: `capTp`, `capTp_def`, `mem_capTp_iff`, `capTpList`.
* Theorem ``: `reduction_wequiv_of_refluent`, `reduction_of_refluent`.
* Theorem ``: `refluent_mul_left_iff`.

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

private theorem not_wequiv_zero_tail_of_of_mul {T : NodeStructure N}
    {τ : Command N D F E} {α : CommandSeq N D F E}
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0) :
    ¬ Wequiv T (↑α : CommandWord N D F E) 0 := fun h0 ↦ hnz <| by
  rw [WithZero.coe_mul]
  simpa using (Wequiv.refl T (↑(FreeMonoid.of τ) : CommandWord N D F E)).mul_congr h0

private theorem nodup_of_orderChain' {T : NodeStructure N}
    {l : List (Command N D F E)} (hchain : OrderChain T l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    refine List.nodup_cons.mpr
      ⟨fun ha ↦ ?_, ih (orderChain_iff.mpr (orderChain_iff.mp hchain).tail)⟩
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ha
    have hpref : OrderChain T (a :: r₁ ++ [a]) :=
      orderChain_iff.mpr (List.isChain_split.mp (by simpa using orderChain_iff.mp hchain)).1
    exact OrderRel.no_cycle a (hpref.transGen_of_ends (by simp) rfl List.getLast?_concat)

private theorem exists_leader_chain_of_mem {T : NodeStructure N} {α : CommandSeq N D F E}
    {τ : Command N D F E} (hτ : τ ∈ α.toList) :
    ∃ σ, IsLeader T α σ ∧ (σ = τ ∨ Relation.TransGen (OrderRel T) σ τ) := by
  classical
  by_cases hlead : IsLeader T α τ
  · exact ⟨τ, hlead, Or.inl rfl⟩
  · have hstep : ∀ k : ℕ, (∃ σ, IsLeader T α σ ∧ Relation.TransGen (OrderRel T) σ τ) ∨
        ∃ l : List (Command N D F E), l.length = k + 1 ∧
          (∀ ω ∈ l, ω ∈ α.toList) ∧ OrderChain T l ∧ l.getLast? = some τ := by
      intro k; induction k with
      | zero => exact Or.inr ⟨[τ], rfl, fun ω hω ↦ by simp_all, OrderChain.singleton T τ, rfl⟩
      | succ k ih =>
        rcases ih with hex | ⟨l, hlen, hlmem, hlchain, hlast⟩
        · exact Or.inl hex
        · cases l with | nil => simp at hlen | cons a l' =>
          by_cases hlead_a : IsLeader T α a
          · cases l' with
            | nil => exact absurd (Option.some.inj hlast ▸ hlead_a) hlead
            | cons _ _ => exact Or.inl ⟨a, hlead_a, hlchain.transGen_of_ends (by simp) rfl hlast⟩
          · rw [isLeader_iff] at hlead_a; push Not at hlead_a
            obtain ⟨ρ, hρ_mem, hord⟩ := hlead_a (hlmem a (by simp))
            exact Or.inr ⟨ρ :: a :: l', by simp [hlen],
              fun ω hω ↦ (List.mem_cons.mp hω).elim (fun h ↦ h ▸ hρ_mem) (hlmem ω),
              hlchain.cons_cons hord, by simpa using hlast⟩
    rcases hstep α.toList.length with ⟨σ, hσ, htr⟩ | ⟨l, hlen, hlmem, hlchain, _⟩
    · exact ⟨σ, hσ, Or.inr htr⟩
    · have hcard := Finset.card_le_card (s := l.toFinset) (t := α.toList.toFinset) fun x hx ↦
        List.mem_toFinset.mpr (hlmem x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup (nodup_of_orderChain' hlchain), hlen] at hcard
      have hle := List.toFinset_card_le α.toList; omega

private theorem ancestor_dir_of_isLeader_isUp {T : NodeStructure N} {α : CommandSeq N D F E}
    {Φ : Filesystem T D F E} (hcond : NonBreakingCond T α Φ)
    {σ : Command N D F E} (hlead : IsLeader T α σ) (hup : σ.IsUp) {a : N} (hlt : T.lt a σ.node) :
    (Φ a).tp = .dir := by
  obtain ⟨hσ_in, hσ_up, _⟩ := (nonBreakingCond_iff.mp hcond) σ (isLeader_iff.mp hlead).1
  rw [Command.isUp_iff] at hup
  cases hin : σ.inType with
  | empty => exact hσ_up hlead ⟨hin, by rw [hin] at hup; cases ho : σ.outType <;> simp_all⟩ a hlt
  | file => exact Φ.isTree.tp_eq_dir_of_lt hlt (by rw [hσ_in, hin]; decide)
  | dir =>
    rw [hin] at hup; cases ho : σ.outType <;> rw [ho] at hup <;> exact absurd hup (by decide)

private theorem isUp_leader_chain {T : NodeStructure N} {α : CommandSeq N D F E}
    {ω : Command N D F E} (hω : ω ∈ α.toList) (hup : ω.IsUp) :
    ∃ ω₀, IsLeader T α ω₀ ∧ ω₀.IsUp ∧ T.le ω₀.node ω.node ∧
      (ω₀ = ω ∨ Relation.TransGen (OrderRel T) ω₀ ω) := by
  obtain ⟨ω₀, hlead, hrel⟩ := exists_leader_chain_of_mem (T := T) hω
  rcases hrel with rfl | htr
  · exact ⟨_, hlead, hup, T.le_refl _, Or.inl rfl⟩
  · exact (transGen_orderRel_dir htr).elim
      (fun ⟨_, hωd, _⟩ ↦ absurd ⟨hup, hωd⟩ (Command.not_isUp_and_isDown ω))
      fun ⟨h0u, _, hlt⟩ ↦ ⟨ω₀, hlead, h0u, T.le_of_lt hlt, Or.inr htr⟩

private theorem orderRel_of_parent_of_not_indep {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ α.toList)
    (hpar : T.parent σ.node = some τ.node ∨ T.parent τ.node = some σ.node)
    (hnind : ¬ Indep T σ τ) : OrderRel T σ τ ∨ OrderRel T τ σ := by
  have hne : σ.node ≠ τ.node := hpar.elim (fun hp e ↦ T.lt_irrefl _ (e ▸ T.lt_of_parent hp))
    fun hp e ↦ T.lt_irrefl _ (e ▸ T.lt_of_parent hp)
  obtain ⟨l, hl2, _, hchain, hends⟩ := exists_orderChain_of_not_indep hsim hnz hσ hτ hne hnind
  have len_two : ∀ {a b : Command N D F E}, l.head? = some a → l.getLast? = some b →
      (T.parent a.node = some b.node ∨ T.parent b.node = some a.node) → OrderRel T a b := by
    intro a b hh hl hab
    rcases l with _ | ⟨x, _ | ⟨y, l''⟩⟩ <;> simp at hl2
    simp only [List.head?_cons, Option.some.injEq] at hh; subst x
    rw [orderChain_iff, List.isChain_cons_cons] at hchain
    cases l'' with
    | nil => exact (by simpa using hl : y = b) ▸ hchain.1
    | cons _ _ =>
      exfalso
      have htr := (orderChain_iff.mpr hchain.2).transGen_of_ends (by simp) rfl (by simpa using hl)
      rcases hchain.1.same_direction with ⟨_, hyd, hp1⟩ | ⟨_, hyu, hp1⟩
      · exact (transGen_orderRel_dir htr).elim (fun ⟨_, _, hlt⟩ ↦ hab.elim
          (fun hp2 ↦ T.lt_irrefl y.node (Option.some.inj (hp1.symm.trans hp2) ▸ hlt))
          (fun hp2 ↦ T.lt_asymm (T.lt_trans hlt (T.lt_of_parent hp1)) (T.lt_of_parent hp2)))
          fun ⟨hyu, _, _⟩ ↦ Command.not_isUp_and_isDown y ⟨hyu, hyd⟩
      · exact (transGen_orderRel_dir htr).elim
          (fun ⟨hyd, _, _⟩ ↦ Command.not_isUp_and_isDown y ⟨hyu, hyd⟩)
          fun ⟨_, _, hlt⟩ ↦ hab.elim
            (fun hp2 ↦ T.lt_asymm (T.lt_trans (T.lt_of_parent hp1) hlt) (T.lt_of_parent hp2))
            fun hp2 ↦ T.lt_irrefl _
              (T.lt_of_lt_of_le (T.lt_of_parent hp1) (T.le_parent_of_lt hlt hp2))
  exact hends.elim (fun ⟨h1, h2⟩ ↦ Or.inl (len_two h1 h2 hpar))
    (fun ⟨h1, h2⟩ ↦ Or.inr (len_two h1 h2 hpar.symm))

private theorem evalSeq_val_of_not_mem_nodes' {T : NodeStructure N}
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

private theorem evalSeq_val_of_mem_of_simple' {T : NodeStructure N}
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
    exact hσ.elim (fun h ↦ h ▸ (evalSeq_val_of_not_mem_nodes' heval
      (by simpa [List.mem_map] using hdisj)).trans (Command.apply_val_self happ)) (ih hsim' heval)

end SharedHelpers

section NonBreakingAndPrepending

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- For a simple sequence `α` under `[Nonempty D] [Nonempty F] [Nonempty E]`, semantic
non-breaking (`NonBreaking T ↑α`) is equivalent to syntactic non-breaking (`¬ Wequiv T ↑α 0`). -/
theorem nonBreaking_coe_iff_not_wequiv_zero [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {α : CommandSeq N D F E} (hsim : Simple α) :
    NonBreaking T (↑α : CommandWord N D F E) ↔ ¬ Wequiv T (↑α : CommandWord N D F E) 0 := by
  rw [nonBreaking_def]
  exact ⟨fun hnb hweq ↦ hnb (Wequiv.semEquiv hweq),
    fun hnz hsem ↦ hnz (wequiv_zero_of_semEquiv_zero_of_simple hsim hsem)⟩

private theorem evalSeq_ne_none_of_seqIndepCmd_agree {T : NodeStructure N}
    {γ : CommandSeq N D F E} (hsim : Simple γ) (hnz : ¬ Wequiv T (↑γ : CommandWord N D F E) 0)
    {τ : Command N D F E} (hind : SeqIndepCmd T γ τ) {Φ Φ₁ : Filesystem T D F E}
    (heval : evalSeq T γ Φ ≠ none)
    (h_dd : τ.inType = .dir → τ.outType = .dir → (Φ₁ τ.node).tp = .dir)
    (h_ee : τ.inType = .empty → τ.outType = .empty → (Φ₁ τ.node).tp = .empty)
    (h_above : ∀ k, T.lt k τ.node →
      (Φ₁ k).tp = (Φ k).tp ∨ (¬ (τ.inType = .empty ∧ τ.outType = .empty) ∧ (Φ₁ k).tp = .dir))
    (h_below : ∀ k, T.lt τ.node k →
      (Φ₁ k).tp = (Φ k).tp ∨ (¬ (τ.inType = .dir ∧ τ.outType = .dir) ∧ (Φ₁ k).tp = .empty))
    (h_other : ∀ k, k ≠ τ.node → ¬ T.lt k τ.node → ¬ T.lt τ.node k → (Φ₁ k).tp = (Φ k).tp) :
    evalSeq T γ Φ₁ ≠ none := by
  have hcond := (nonBreaking_evalSeq_iff hsim hnz Φ).mp heval
  have hc := nonBreakingCond_iff.mp hcond; rw [seqIndepCmd_iff] at hind; classical
  have not_dir_up : ∀ {a : Command N D F E}, a.IsUp → a.inType ≠ .dir := fun {a} hu hd ↦ by
    rw [Command.isUp_iff, hd] at hu
    cases ho : a.outType <;> rw [ho] at hu <;> exact absurd hu (by decide)
  have dir_out_ne : ∀ {a : Command N D F E}, a.IsStructural → a.inType = .dir →
      a.outType = .file ∨ a.outType = .empty := fun {a} hs hi ↦ match ho : a.outType with
    | .dir => absurd (hi.trans ho.symm) (Command.isStructural_iff.mp hs)
    | .file => .inl rfl | .empty => .inr rfl
  have tp_dir_above : ∀ k ω, ω ∈ γ.toList → ω.IsStructural → T.lt k ω.node →
      (∀ ω₀, IsLeader T γ ω₀ → ω₀.IsUp → ¬ T.le ω₀.node k) → (Φ k).tp = .dir := by
    intro k ω hω hstr hlt hno
    by_cases hωe : ω.inType = .empty
    · have hω_up : ω.IsUp := by
        rw [Command.isUp_iff, hωe]; cases ho : ω.outType <;> first
          | exact absurd (hωe.trans ho.symm) (Command.isStructural_iff.mp hstr) | decide
      obtain ⟨ω₀, hlead₀, h0u, h0le, _⟩ := isUp_leader_chain hω hω_up
      exact (T.comparable_of_le_of_le (T.le_of_lt hlt) h0le).elim
        (fun hle ↦ (T.le_iff_eq_or_lt.mp hle).elim
          (fun h ↦ absurd (h ▸ T.le_refl _) (hno ω₀ hlead₀ h0u))
          (ancestor_dir_of_isLeader_isUp hcond hlead₀ h0u))
        (absurd · (hno ω₀ hlead₀ h0u))
    · exact Φ.isTree.tp_eq_dir_of_lt hlt (by rw [(hc ω hω).1]; exact hωe)
  have indep_lt_r : ∀ {ω}, ω ∈ γ.toList → T.lt ω.node τ.node →
      (ω.inType = .dir ∧ ω.outType = .dir) ∨ (τ.inType = .empty ∧ τ.outType = .empty) :=
    fun hω hlt ↦ (indep_iff.mp (hind _ hω)).2.elim
      (fun hi ↦ absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp hi).1)
      (·.elim (·.2) fun ⟨h, _⟩ ↦ absurd h (T.lt_asymm hlt))
  have indep_lt_l : ∀ {ω}, ω ∈ γ.toList → T.lt τ.node ω.node →
      (τ.inType = .dir ∧ τ.outType = .dir) ∨ (ω.inType = .empty ∧ ω.outType = .empty) :=
    fun hω hlt ↦ (indep_iff.mp (hind _ hω)).2.elim
      (fun hi ↦ absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp hi).2)
      (·.elim (fun ⟨h, _⟩ ↦ absurd h (T.lt_asymm hlt)) (·.2))
  have bad_r : ∀ {ω}, ω ∈ γ.toList → ω.IsStructural → T.lt ω.node τ.node →
      ¬ (τ.inType = .empty ∧ τ.outType = .empty) → False := fun hω hs hlt hn ↦
    (indep_lt_r hω hlt).elim (fun ⟨h1, h2⟩ ↦ Command.isStructural_iff.mp hs (h1.trans h2.symm)) hn
  have bad_l : ∀ {ω}, ω ∈ γ.toList → ω.IsStructural → T.lt τ.node ω.node →
      ¬ (τ.inType = .dir ∧ τ.outType = .dir) → False := fun hω hs hlt hn ↦
    (indep_lt_l hω hlt).elim hn fun ⟨h1, h2⟩ ↦ Command.isStructural_iff.mp hs (h1.trans h2.symm)
  refine (evalSeq_ne_none_iff_of_agree_tp hsim Φ Φ₁ fun k hk ↦ ?_).mp heval
  by_cases hkn : k = τ.node
  · subst hkn; rcases hk with hmem | ⟨ω, hω, hstr, hle⟩
    · obtain ⟨ω, hω, hωn⟩ := List.mem_map.mp hmem; exact absurd hωn (hind ω hω).ne_node
    · have hω_ne : ω.node ≠ τ.node := (hind ω hω).ne_node
      rcases hle with hle | hle
      · have hlt : T.lt τ.node ω.node := (T.le_iff_eq_or_lt.mp hle).elim (absurd ·.symm hω_ne) id
        rcases indep_lt_l hω hlt with ⟨h1, h2⟩ | h2
        · rw [h_dd h1 h2]; refine tp_dir_above τ.node ω hω hstr hlt fun ω₀ hlead₀ h0u h0le ↦ ?_
          exact (T.le_iff_eq_or_lt.mp h0le).elim
            (fun h ↦ (hind ω₀ (isLeader_iff.mp hlead₀).1).ne_node h)
            fun h0τ ↦ (indep_lt_r (isLeader_iff.mp hlead₀).1 h0τ).elim
              (fun ⟨h1', _⟩ ↦ not_dir_up h0u h1') fun h2' ↦ absurd (h1.symm.trans h2'.1) (by decide)
        · exact absurd (h2.1.trans h2.2.symm) (Command.isStructural_iff.mp hstr)
      · have hlt : T.lt ω.node τ.node := (T.le_iff_eq_or_lt.mp hle).elim (absurd · hω_ne) id
        rcases indep_lt_r hω hlt with h1 | ⟨h1, h2⟩
        · exact absurd (h1.1.trans h1.2.symm) (Command.isStructural_iff.mp hstr)
        · rw [h_ee h1 h2]; exact if hωd : ω.inType = .dir then
            (hc ω hω).2.2 ⟨hωd, dir_out_ne hstr hωd⟩ τ.node hlt
              fun hm ↦ let ⟨γ', hγ', hγ'n⟩ := List.mem_map.mp hm; (hind γ' hγ').ne_node hγ'n
          else Φ.isTree.tp_eq_empty_of_lt hlt (by rw [(hc ω hω).1]; exact hωd)
  · by_cases hlt_kτ : T.lt k τ.node
    · exact (h_above k hlt_kτ).elim (·.symm) fun ⟨hn_ee, hdir⟩ ↦ by
        rw [hdir]; rcases hk with hmem | ⟨ω, hω, hstr, hle⟩
        · obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hmem
          exact (indep_lt_r hω hlt_kτ).elim (fun ⟨h1, _⟩ ↦ by rw [(hc ω hω).1, h1]) (absurd · hn_ee)
        · rcases hle with hle | hle
          · exact (T.le_iff_eq_or_lt.mp hle).elim
              (fun h ↦ False.elim (bad_r hω hstr (h ▸ hlt_kτ) hn_ee))
              fun hlt_kω ↦ tp_dir_above k ω hω hstr hlt_kω fun ω₀ hlead₀ h0u h0le ↦
                (indep_lt_r (isLeader_iff.mp hlead₀).1 (T.lt_of_le_of_lt h0le hlt_kτ)).elim
                  (fun ⟨h1, _⟩ ↦ not_dir_up h0u h1) hn_ee
          · exact False.elim (bad_r hω hstr (T.lt_of_le_of_lt hle hlt_kτ) hn_ee)
    · by_cases hlt_τk : T.lt τ.node k
      · exact (h_below k hlt_τk).elim (·.symm) fun ⟨hn_dd, hemp⟩ ↦ by
          rw [hemp]; rcases hk with hmem | ⟨ω, hω, hstr, hle⟩
          · obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hmem
            exact (indep_lt_l hω hlt_τk).elim (absurd · hn_dd) fun ⟨h2, _⟩ ↦ by rw [(hc ω hω).1, h2]
          · rcases hle with hle | hle
            · exact False.elim (bad_l hω hstr (T.lt_of_lt_of_le hlt_τk hle) hn_dd)
            · rcases T.le_iff_eq_or_lt.mp hle with rfl | hlt_ωk
              · exact False.elim (bad_l hω hstr hlt_τk hn_dd)
              · exact if hωd : ω.inType = .dir then
                  if hk_mem : k ∈ γ.toList.map Command.node then
                    let ⟨ω', hω', hω'n⟩ := List.mem_map.mp hk_mem
                    (indep_lt_l hω' (hω'n ▸ hlt_τk)).elim (absurd · hn_dd)
                      fun ⟨h2, _⟩ ↦ by rw [← hω'n, (hc ω' hω').1, h2]
                  else (hc ω hω).2.2 ⟨hωd, dir_out_ne hstr hωd⟩ k hlt_ωk hk_mem
                else Φ.isTree.tp_eq_empty_of_lt hlt_ωk (by rw [(hc ω hω).1]; exact hωd)
      · exact (h_other k hkn hlt_kτ hlt_τk).symm

private theorem mem_below_inType_empty_of_up_head {T : NodeStructure N}
    {τ : Command N D F E} {α : CommandSeq N D F E} (hsim : Simple (FreeMonoid.of τ * α))
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0)
    (hτi : τ.inType = .empty ∨ τ.inType = .file) (hτo : τ.outType = .dir)
    {ω : Command N D F E} (hω : ω ∈ α.toList) :
    (T.lt τ.node ω.node → ω.inType = .empty) ∧ (ω.IsStructural → ¬ T.lt ω.node τ.node) := by
  have hτ_ne : ∀ γ ∈ α.toList, γ.node ≠ τ.node := (Simple.of_mul.mp hsim).1
  have hhon := struct_thm_a hsim hnz
  have hτ_ndir : τ.inType ≠ .dir := fun h ↦ by rcases hτi with h' | h' <;> cases h'.symm.trans h
  have hτ_up : τ.IsUp := by rw [Command.isUp_iff, hτo]; rcases hτi with h | h <;> rw [h] <;> decide
  refine ⟨fun hlt ↦ ?_, fun hstr hlt_ωτ ↦ ?_⟩
  · by_cases hind : Indep T τ ω
    · exact (indep_iff.mp hind).2.elim (fun h ↦ absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp h).1)
        (·.elim (fun ⟨_, h⟩ ↦ h.elim (absurd ·.1 hτ_ndir) (·.1)) (absurd ·.1 (T.lt_asymm hlt)))
    · obtain ⟨l, hl2, _, hchain, hends⟩ :=
        exists_orderChain_of_not_indep hsim hnz (by simp) (by simp [hω]) (hτ_ne ω hω).symm hind
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · obtain ⟨l_pre, rfl⟩ := list_split_last hl
        cases l_pre using List.reverseRecOn with | nil => simp at hl2 | append_singleton l_init x =>
        have hrel := (List.isChain_append_cons_cons.mp (show (l_init ++ x :: ω :: []).IsChain
          (OrderRel T) by simpa using orderChain_iff.mp hchain)).2.1
        rcases transGen_orderRel_dir (hchain.transGen_of_ends hl2 hh List.getLast?_concat) with
          ⟨hτd, _, _⟩ | ⟨_, hωu, _⟩
        · exact absurd ⟨hτ_up, hτd⟩ (Command.not_isUp_and_isDown τ)
        · exact hrel.same_direction.elim
            (fun ⟨_, hωd, _⟩ ↦ absurd ⟨hωu, hωd⟩ (Command.not_isUp_and_isDown ω))
            fun ⟨_, _, hp⟩ ↦ (orderRel_iff.mp hrel).elim
              (fun ⟨hp', _⟩ ↦ absurd (T.lt_of_parent hp') (T.lt_asymm (T.lt_of_parent hp)))
              (·.2.2.2.1)
      · exact (transGen_orderRel_dir (hchain.transGen_of_ends hl2 hh hl)).elim
          (fun ⟨_, hτd, _⟩ ↦ absurd ⟨hτ_up, hτd⟩ (Command.not_isUp_and_isDown τ))
          fun ⟨_, _, hlt'⟩ ↦ absurd hlt' (T.lt_asymm hlt)
  · by_cases hind : Indep T ω τ
    · exact (indep_iff.mp hind).2.elim (fun h ↦ (T.indepNodes_iff.mp h).1 (T.le_of_lt hlt_ωτ))
        (·.elim (fun ⟨_, h⟩ ↦ h.elim
          (fun h1 ↦ Command.isStructural_iff.mp hstr (h1.1.trans h1.2.symm))
          fun ⟨_, h2⟩ ↦ absurd (hτo.symm.trans h2) (by decide)) (T.lt_asymm hlt_ωτ ·.1))
    · obtain ⟨l, hl2, hlmem, hchain, hends⟩ :=
        exists_orderChain_of_not_indep hsim hnz (by simp [hω]) (by simp) (hτ_ne ω hω) hind
      have hhon_l := honorsOrder_iff.mp hhon
      rw [FreeMonoid.toList_of_mul, List.pairwise_cons] at hhon_l
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · obtain ⟨l_pre, rfl⟩ := list_split_last hl
        cases l_pre using List.reverseRecOn with | nil => simp at hl2 | append_singleton l_init p =>
        have hrel := (List.isChain_append_cons_cons.mp (show (l_init ++ p :: τ :: []).IsChain
          (OrderRel T) by simpa using orderChain_iff.mp hchain)).2.1
        have hm' := hlmem p (by simp); rw [FreeMonoid.toList_of_mul, List.mem_cons] at hm'
        exact hhon_l.1 p
          (hm'.elim (fun h ↦ absurd (congrArg Command.node h) hrel.ne_node) id) hrel
      · exact (transGen_orderRel_dir (hchain.transGen_of_ends hl2 hh hl)).elim
          (fun ⟨hτd, _, _⟩ ↦ Command.not_isUp_and_isDown τ ⟨hτ_up, hτd⟩)
          fun ⟨_, _, hlt'⟩ ↦ T.lt_asymm hlt_ωτ hlt'

private theorem evalSeq_ne_none_up_tail_agree {T : NodeStructure N}
    {τ : Command N D F E} {α : CommandSeq N D F E} (hsim : Simple (FreeMonoid.of τ * α))
    (hnz : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0)
    (hτi : τ.inType = .empty ∨ τ.inType = .file) (hτo : τ.outType = .dir)
    {Φ Ψ : Filesystem T D F E} (heval : evalSeq T α Φ ≠ none)
    (h_agree : ∀ k, ¬ T.lt τ.node k → (Ψ k).tp = (Φ k).tp)
    (h_below : ∀ k, T.lt τ.node k → (Ψ k).tp = .empty) : evalSeq T α Ψ ≠ none := by
  have hsimα := (Simple.of_mul.mp hsim).2; have hτ_ne := (Simple.of_mul.mp hsim).1
  have hcondα := (nonBreaking_evalSeq_iff hsimα (not_wequiv_zero_tail_of_of_mul hnz) Φ).mp heval
  have hτ_ndir : τ.inType ≠ .dir := fun h ↦ by rcases hτi with h' | h' <;> cases h'.symm.trans h
  have mb := fun {ω} (hω : ω ∈ α.toList) ↦ mem_below_inType_empty_of_up_head hsim hnz hτi hτo hω
  have c1 := fun {ω} (hω : ω ∈ α.toList) ↦ ((nonBreakingCond_iff.mp hcondα) ω hω).1
  refine (evalSeq_ne_none_iff_of_agree_tp hsimα Φ Ψ fun k hk ↦ ?_).mp heval
  by_cases hlt_τk : T.lt τ.node k
  · rw [h_below k hlt_τk]; rcases hk with hmem | ⟨ω, hω, hstr, hle⟩
    · obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hmem; rw [c1 hω]; exact (mb hω).1 hlt_τk
    · rcases hle with hle | hle
      · have hτω := T.lt_of_lt_of_le hlt_τk hle; have hωe := (mb hω).1 hτω
        have hnind : ¬ Indep T τ ω := fun hind ↦ (indep_iff.mp hind).2.elim
          (fun h ↦ (T.indepNodes_iff.mp h).1 (T.le_of_lt hτω))
          (·.elim (fun ⟨_, h⟩ ↦ h.elim (hτ_ndir ·.1)
            fun ⟨_, h2⟩ ↦ Command.isStructural_iff.mp hstr (hωe.trans h2.symm))
            (T.lt_asymm hτω ·.1))
        rcases T.le_iff_eq_or_lt.mp hle with rfl | hlt_kω
        · rw [c1 hω, hωe]
        · obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsim hnz
            (by simp) (by simp [hω]) (hτ_ne ω hω).symm hnind
          obtain ⟨γ, hγ, hγn, _⟩ := hmid k (Or.inl ⟨hlt_τk, hlt_kω⟩)
          rw [FreeMonoid.toList_of_mul, List.mem_cons] at hγ
          have hγ_α : γ ∈ α.toList :=
            hγ.elim (fun h ↦ absurd (h ▸ hγn) fun h' ↦ T.lt_irrefl _ (h' ▸ hlt_τk)) id
          rw [← hγn, c1 hγ_α]; exact (mb hγ_α).1 (hγn ▸ hlt_τk)
      · obtain heq | hlt_τω := T.le_iff_eq_or_lt.mp <|
          (T.comparable_of_le_of_le hle (T.le_of_lt hlt_τk)).resolve_left fun h ↦
            (T.le_iff_eq_or_lt.mp h).elim (hτ_ne ω hω) ((mb hω).2 hstr)
        · exact absurd heq.symm (hτ_ne ω hω)
        · have hωe := (mb hω).1 hlt_τω
          exact (T.le_iff_eq_or_lt.mp hle).elim (fun heq' ↦ by rw [← heq', c1 hω, hωe])
            fun hlt_ωk ↦ Φ.isTree.tp_eq_empty_of_lt hlt_ωk (by rw [c1 hω, hωe]; decide)
  · exact (h_agree k hlt_τk).symm

private noncomputable def mkIndepModFsFn [Nonempty D] [Nonempty E] (T : NodeStructure N)
    (τ : Command N D F E) (v : FsValue D F E) (Φ : Filesystem T D F E) (k : N) : FsValue D F E :=
  let _ := Classical.propDecidable
  if k = τ.node then v
  else if T.lt k τ.node ∧ ¬ (τ.inType = .empty ∧ τ.outType = .empty) then
    .dir (Classical.arbitrary D)
  else if T.lt τ.node k ∧ ¬ (τ.inType = .dir ∧ τ.outType = .dir) then
    .empty (Classical.arbitrary E)
  else Φ k

private theorem mkIndepModFsFn_self [Nonempty D] [Nonempty E] (T : NodeStructure N)
    (τ : Command N D F E) (v : FsValue D F E) (Φ : Filesystem T D F E) :
    mkIndepModFsFn T τ v Φ τ.node = v := by unfold mkIndepModFsFn; split_ifs <;> simp_all

private theorem mkIndepModFsFn_ne [Nonempty D] [Nonempty E] (T : NodeStructure N)
    (τ : Command N D F E) (v w : FsValue D F E) (Φ : Filesystem T D F E) {k : N}
    (hk : k ≠ τ.node) : mkIndepModFsFn T τ v Φ k = mkIndepModFsFn T τ w Φ k := by
  unfold mkIndepModFsFn; split_ifs <;> simp_all

private theorem mkIndepModFsFn_above_dir [Nonempty D] [Nonempty E] {T : NodeStructure N}
    {τ : Command N D F E} {v : FsValue D F E} {Φ : Filesystem T D F E} {k : N}
    (hlt : T.lt k τ.node) (h : ¬ (τ.inType = .empty ∧ τ.outType = .empty)) :
    (mkIndepModFsFn T τ v Φ k).tp = .dir := by
  unfold mkIndepModFsFn; split_ifs <;> simp_all [T.lt_irrefl]

private theorem mkIndepModFsFn_below_empty [Nonempty D] [Nonempty E] {T : NodeStructure N}
    {τ : Command N D F E} {v : FsValue D F E} {Φ : Filesystem T D F E} {k : N}
    (hlt : T.lt τ.node k) (h : ¬ (τ.inType = .dir ∧ τ.outType = .dir)) :
    (mkIndepModFsFn T τ v Φ k).tp = .empty := by
  unfold mkIndepModFsFn; split_ifs with h1 h2 h3
  exacts [absurd hlt (h1 ▸ T.lt_irrefl _), absurd h2.1 (T.lt_asymm hlt), rfl, absurd ⟨hlt, h⟩ h3]

private theorem mkIndepModFsFn_eq_of_not [Nonempty D] [Nonempty E] {T : NodeStructure N}
    {τ : Command N D F E} {v : FsValue D F E} {Φ : Filesystem T D F E} {k : N}
    (h1 : k ≠ τ.node) (h2 : ¬ (T.lt k τ.node ∧ ¬ (τ.inType = .empty ∧ τ.outType = .empty)))
    (h3 : ¬ (T.lt τ.node k ∧ ¬ (τ.inType = .dir ∧ τ.outType = .dir))) :
    mkIndepModFsFn T τ v Φ k = Φ k := by unfold mkIndepModFsFn; split_ifs <;> simp_all

private noncomputable def mkIndepModFs [Nonempty D] [Nonempty E] (T : NodeStructure N)
    (τ : Command N D F E) (v : FsValue D F E) (Φ : Filesystem T D F E)
    (h_ee : τ.inType = .empty → τ.outType = .empty → v.tp ≠ .empty → False)
    (h_dd : τ.inType = .dir → τ.outType = .dir → v.tp = .dir) : Filesystem T D F E where
  toFun := mkIndepModFsFn T τ v Φ
  isTree := by
    classical
    refine NodeStructure.IsTree.of_eventually_empty_le_subset (Φ₀ := Φ)
      (fun m p hmp hm ↦ ?_) {τ.node} fun x hx ↦ ?_
    · have hpm := T.lt_of_parent hmp
      change (mkIndepModFsFn T τ v Φ m).tp ≠ .empty at hm
      change (mkIndepModFsFn T τ v Φ p).tp = .dir
      exact if hm_eq : m = τ.node then by
        subst hm_eq; rw [mkIndepModFsFn_self] at hm
        exact mkIndepModFsFn_above_dir hpm fun ⟨h1, h2⟩ ↦ h_ee h1 h2 hm
      else if hm_ab : T.lt m τ.node ∧ ¬ (τ.inType = .empty ∧ τ.outType = .empty) then
        mkIndepModFsFn_above_dir (T.lt_trans hpm hm_ab.1) hm_ab.2
      else if hm_be : T.lt τ.node m ∧ ¬ (τ.inType = .dir ∧ τ.outType = .dir) then
        absurd (mkIndepModFsFn_below_empty hm_be.1 hm_be.2) hm
      else if hp_eq : p = τ.node then by
        subst hp_eq; rw [mkIndepModFsFn_self]
        exact if hdd : τ.inType = .dir ∧ τ.outType = .dir then h_dd hdd.1 hdd.2
          else absurd ⟨hpm, hdd⟩ hm_be
      else if hp_ab : T.lt p τ.node ∧ ¬ (τ.inType = .empty ∧ τ.outType = .empty) then
        mkIndepModFsFn_above_dir hp_ab.1 hp_ab.2
      else if hp_be : T.lt τ.node p ∧ ¬ (τ.inType = .dir ∧ τ.outType = .dir) then
        absurd ⟨T.lt_trans hp_be.1 hpm, hp_be.2⟩ hm_be
      else by
        rw [mkIndepModFsFn_eq_of_not hm_eq hm_ab hm_be] at hm
        rw [mkIndepModFsFn_eq_of_not hp_eq hp_ab hp_be]
        exact Φ.isTree.parent_tp_eq_dir hmp hm
    · unfold mkIndepModFsFn at hx
      split_ifs at hx with h1 h2 h3
      · exact Or.inr ⟨τ.node, by simp, h1 ▸ T.le_refl _⟩
      · exact Or.inr ⟨τ.node, by simp, T.le_of_lt h2.1⟩
      · exact absurd rfl hx
      · exact Or.inl hx

private noncomputable def mkUpModFsFn [Nonempty E] (T : NodeStructure N) (n : N)
    (v : FsValue D F E) (Φ : Filesystem T D F E) (k : N) : FsValue D F E :=
  let _ := Classical.propDecidable
  if k = n then v else if T.lt n k then .empty (Classical.arbitrary E) else Φ k

private theorem mkUpModFsFn_self [Nonempty E] (T : NodeStructure N) (n : N)
    (v : FsValue D F E) (Φ : Filesystem T D F E) :
    mkUpModFsFn T n v Φ n = v := by unfold mkUpModFsFn; split_ifs <;> simp_all

private theorem mkUpModFsFn_below [Nonempty E] {T : NodeStructure N} {n k : N}
    (v : FsValue D F E) (Φ : Filesystem T D F E) (hlt : T.lt n k) :
    mkUpModFsFn T n v Φ k = .empty (Classical.arbitrary E) := by
  unfold mkUpModFsFn; split_ifs <;> simp_all [T.lt_irrefl]

private theorem mkUpModFsFn_not_below [Nonempty E] {T : NodeStructure N} {n k : N}
    (v : FsValue D F E) (Φ : Filesystem T D F E) (hne : k ≠ n) (hn : ¬ T.lt n k) :
    mkUpModFsFn T n v Φ k = Φ k := by unfold mkUpModFsFn; split_ifs <;> simp_all

private noncomputable def mkUpModFs [Nonempty E] (T : NodeStructure N) (n : N)
    (v : FsValue D F E) (Φ : Filesystem T D F E) (hdir : (Φ n).tp = .dir) :
    Filesystem T D F E where
  toFun := mkUpModFsFn T n v Φ
  isTree := by
    refine NodeStructure.IsTree.of_eventually_empty_subset (Φ₀ := Φ)
      (fun m p hmp hm ↦ ?_) {n} fun x hx ↦ ?_
    · have hpm := T.lt_of_parent hmp
      change (mkUpModFsFn T n v Φ m).tp ≠ .empty at hm; change (mkUpModFsFn T n v Φ p).tp = .dir
      by_cases hm_eq : m = n
      · subst hm_eq
        rw [mkUpModFsFn_not_below v Φ (fun h ↦ T.lt_irrefl _ (h ▸ hpm)) (T.lt_asymm hpm)]
        exact Φ.isTree.parent_tp_eq_dir hmp (by rw [hdir]; decide)
      · by_cases hm_be : T.lt n m
        · rw [mkUpModFsFn_below v Φ hm_be] at hm; exact absurd rfl hm
        · rw [mkUpModFsFn_not_below v Φ hm_eq hm_be] at hm
          rw [mkUpModFsFn_not_below v Φ (fun (h : p = n) ↦ hm_be (h ▸ hpm))
            (fun h ↦ hm_be (T.lt_trans h hpm))]
          exact Φ.isTree.parent_tp_eq_dir hmp hm
    · unfold mkUpModFsFn at hx
      split_ifs at hx with h1 h2
      · exact Or.inr (by simp [h1])
      · exact absurd rfl hx
      · exact Or.inl hx

private theorem refluent_mul_left_order_aux [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {τ : Command N D F E} {α β : CommandSeq N D F E}
    (hsimα : Simple (FreeMonoid.of τ * α)) (hsimβ : Simple β)
    (hnzα : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0)
    (h_other : (SeqIndepCmd T β τ ∧ ¬ Wequiv T (↑β : CommandWord N D F E) 0) ∨
      (Simple (FreeMonoid.of τ * β) ∧
        ¬ Wequiv T (↑(FreeMonoid.of τ * β) : CommandWord N D F E) 0))
    {Φ : Filesystem T D F E} (hevalα : evalSeq T α Φ ≠ none) (hevalβ : evalSeq T β Φ ≠ none)
    {σ : Command N D F E} (hσ : σ ∈ α.toList) (hτσ : OrderRel T τ σ) :
    ∃ Φ', τ.apply T Φ' ≠ none ∧ ((τ.apply T Φ').bind (evalSeq T α)) ≠ none ∧
      (SeqIndepCmd T β τ → evalSeq T β Φ' ≠ none) ∧
      (∃ Ψ', τ.apply T Φ' = some Ψ' ∧ evalSeq T β Ψ' ≠ none) := by
  classical
  have hsimα' := (Simple.of_mul.mp hsimα).2; have hnzα' := not_wequiv_zero_tail_of_of_mul hnzα
  have hτ_ne_α : ∀ ω ∈ α.toList, ω.node ≠ τ.node := (Simple.of_mul.mp hsimα).1
  have hcα := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimα' hnzα' Φ).mp hevalα)
  have hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0 :=
    h_other.elim And.right (fun ⟨_, h⟩ ↦ not_wequiv_zero_tail_of_of_mul h)
  obtain ⟨vτ, hvτ⟩ := exists_fsValue_of_tp (D := D) (F := F) (E := E) τ.inType
  rcases orderRel_iff.mp hτσ with ⟨hp, hτi, hτo, hσi, hσo⟩ | ⟨hp, hτi, hτo, hσi, hσo⟩
  · have hτ_not_α : τ.node ∉ α.toList.map Command.node :=
      fun hm ↦ let ⟨ω, hω, hωn⟩ := List.mem_map.mp hm; hτ_ne_α ω hω hωn
    have hΦτe : (Φ τ.node).tp = .empty :=
      (hcα σ hσ).2.2 ⟨hσi, hσo⟩ τ.node (T.lt_of_parent hp) hτ_not_α
    have hΦσd : (Φ σ.node).tp = .dir := by rw [(hcα σ hσ).1, hσi]
    have htree_in : T.IsTree (Function.update Φ τ.node vτ) := by
      rw [T.isTree_iff_isTreeTp, show (fun m ↦ (Function.update Φ τ.node vτ m).tp) =
          Function.update (fun m ↦ (Φ m).tp) τ.node vτ.tp from
            funext fun m ↦ if hm : m = τ.node then by simp [hm] else by simp [hm],
        T.isTreeTp_update_iff ((T.isTree_iff_isTreeTp Φ).mp Φ.isTree)]
      exact ⟨fun _ _ hp' ↦ Option.some.inj (hp'.symm.trans hp) ▸ hΦσd,
        fun _ _ hc ↦ Φ.isTree.tp_eq_empty_of_lt (T.lt_of_parent hc) (by rw [hΦτe]; decide)⟩
    let Φ' : Filesystem T D F E := Φ.update τ.node vτ htree_in
    have htree_out : T.IsTree (Function.update Φ τ.node τ.outVal) :=
      T.isTree_update_of_tp_eq (by rw [← Command.outType_def, hτo, hΦτe])
    let Ψ' : Filesystem T D F E := Φ.update τ.node τ.outVal htree_out
    have happ : τ.apply T Φ' = some Ψ' := by
      rw [Command.apply_eq_some_iff]
      refine ⟨by simp [Φ', hvτ], ?_, by simp [Ψ'], fun m hm ↦ by simp [Φ', Ψ', hm]⟩
      convert htree_out using 1; ext m; by_cases hm : m = τ.node <;> simp [hm, Φ']
    have hΨ_tp : ∀ k : N, (Ψ' k).tp = (Φ k).tp := fun k ↦
      if hk : k = τ.node then by subst hk; simp [Ψ', ← Command.outType_def, hτo, hΦτe]
      else by simp [Ψ', hk]
    refine ⟨Φ', by simp [happ], by rw [happ, Option.bind_some]; exact
        (evalSeq_ne_none_iff_of_agree_tp hsimα' Φ Ψ' fun k _ ↦ (hΨ_tp k).symm).mp hevalα,
      fun hindβ ↦ evalSeq_ne_none_of_seqIndepCmd_agree hsimβ hnzβ hindβ hevalβ
        (fun _ h2 ↦ by rw [hτo] at h2; cases h2)
        (fun h1 _ ↦ by rcases hτi with h | h <;> rw [h] at h1 <;> cases h1)
        (fun k hk ↦ Or.inl (by simp [Φ', show k ≠ τ.node from fun h ↦ T.lt_irrefl _ (h ▸ hk)]))
        (fun k hk ↦ Or.inl (by simp [Φ', show k ≠ τ.node from fun h ↦ T.lt_irrefl _ (h ▸ hk)]))
        (fun k h1 _ _ ↦ by simp [Φ', h1]),
      ⟨Ψ', happ, (evalSeq_ne_none_iff_of_agree_tp hsimβ Φ Ψ' fun k _ ↦ (hΨ_tp k).symm).mp hevalβ⟩⟩
  · have hdir : (Φ τ.node).tp = .dir := by
      have hσ_up : σ.IsUp := by
        rw [Command.isUp_iff, hσi]; rcases hσo with h | h <;> rw [h] <;> decide
      obtain ⟨ω₀, hlead₀, _, _, hrel⟩ := isUp_leader_chain hσ hσ_up
      rcases hrel with rfl | htr
      · exact (hcα _ hσ).2.1 hlead₀ ⟨hσi, hσo⟩ τ.node (T.lt_of_parent hp)
      · have hlt_ωσ : T.lt ω₀.node σ.node := (transGen_orderRel_dir htr).elim
          (fun ⟨_, hσd, _⟩ ↦ absurd ⟨hσ_up, hσd⟩ (Command.not_isUp_and_isDown σ)) (·.2.2)
        rcases T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt_ωσ hp) with heq | hlt_ωτ
        · exact absurd heq (hτ_ne_α ω₀ (isLeader_iff.mp hlead₀).1)
        · obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimα' hnzα'
            (isLeader_iff.mp hlead₀).1 hσ (transGen_orderRel_prop htr).1
            (transGen_orderRel_prop htr).2.2.2.2.1
          obtain ⟨γ, hγ, hγn, _⟩ := hmid τ.node (Or.inl ⟨hlt_ωτ, T.lt_of_parent hp⟩)
          exact absurd hγn (hτ_ne_α γ hγ)
    let Φ' := mkUpModFs T τ.node vτ Φ hdir; let Ψ' := mkUpModFs T τ.node τ.outVal Φ hdir
    have hne_eq : ∀ k, k ≠ τ.node →
        mkUpModFsFn T τ.node τ.outVal Φ k = mkUpModFsFn T τ.node vτ Φ k := fun k hk ↦
      if hlt : T.lt τ.node k then (mkUpModFsFn_below _ Φ hlt).trans (mkUpModFsFn_below _ Φ hlt).symm
      else (mkUpModFsFn_not_below _ Φ hk hlt).trans (mkUpModFsFn_not_below _ Φ hk hlt).symm
    have happ : τ.apply T Φ' = some Ψ' := by
      rw [Command.apply_eq_some_iff]
      refine ⟨by change (mkUpModFsFn _ _ _ _ _).tp = _; rw [mkUpModFsFn_self, hvτ], ?_,
        mkUpModFsFn_self T τ.node τ.outVal Φ, hne_eq⟩
      have hupd : Function.update Φ' τ.node τ.outVal = Ψ' := by
        ext m; change Function.update (mkUpModFsFn T τ.node vτ Φ) τ.node τ.outVal m =
          mkUpModFsFn T τ.node τ.outVal Φ m
        exact if hm : m = τ.node then by subst hm; simp [mkUpModFsFn_self]
          else by rw [Function.update_of_ne hm, (hne_eq m hm).symm]
      dsimp only; rw [hupd]; exact Ψ'.isTree
    have hΨ_agree : ∀ k, ¬ T.lt τ.node k → (Ψ' k).tp = (Φ k).tp := fun k hk ↦
      if hkn : k = τ.node then by
        subst hkn; change (mkUpModFsFn _ _ _ _ _).tp = _
        rw [mkUpModFsFn_self, ← Command.outType_def, hτo, hdir]
      else by change (mkUpModFsFn _ _ _ _ _).tp = _; rw [mkUpModFsFn_not_below _ Φ hkn hk]
    have hΨ_below : ∀ k, T.lt τ.node k → (Ψ' k).tp = .empty := fun k hk ↦ by
      change (mkUpModFsFn T τ.node τ.outVal Φ k).tp = .empty; rw [mkUpModFsFn_below _ Φ hk]; rfl
    have hτ_ndir : ¬ (τ.inType = .dir ∧ τ.outType = .dir) :=
      fun ⟨h1, _⟩ ↦ by rcases hτi with h | h <;> rw [h] at h1 <;> cases h1
    have β_agree : ∀ (M : Filesystem T D F E), SeqIndepCmd T β τ →
        (∀ k, ¬ T.lt τ.node k → k ≠ τ.node → (M k).tp = (Φ k).tp) →
        (∀ k, T.lt τ.node k → (M k).tp = .empty) → evalSeq T β M ≠ none := fun M hb ha hc ↦
      evalSeq_ne_none_of_seqIndepCmd_agree hsimβ hnzβ hb hevalβ
        (fun h1 _ ↦ absurd ⟨h1, hτo⟩ hτ_ndir) (fun _ h2 ↦ by rw [hτo] at h2; cases h2)
        (fun k hk ↦ Or.inl (ha k (T.lt_asymm hk) fun e ↦ T.lt_irrefl _ (e ▸ hk)))
        (fun k hk ↦ Or.inr ⟨hτ_ndir, hc k hk⟩) (fun k h1 _ h3 ↦ ha k h3 h1)
    refine ⟨Φ', by simp [happ], by rw [happ, Option.bind_some]; exact
        evalSeq_ne_none_up_tail_agree hsimα hnzα hτi hτo hevalα hΨ_agree hΨ_below,
      fun hindβ ↦ β_agree Φ' hindβ (fun k hk hne ↦ by
          change (mkUpModFsFn _ _ _ _ _).tp = _; rw [mkUpModFsFn_not_below _ Φ hne hk])
        (fun k hk ↦ by change (mkUpModFsFn _ _ _ _ _).tp = _; rw [mkUpModFsFn_below _ Φ hk]; rfl),
      ⟨Ψ', happ, h_other.elim (fun ⟨hb, _⟩ ↦ β_agree Ψ' hb (fun k hk _ ↦ hΨ_agree k hk) hΨ_below)
        fun ⟨hsβ, hnzβ'⟩ ↦
          evalSeq_ne_none_up_tail_agree hsβ hnzβ' hτi hτo hevalβ hΨ_agree hΨ_below⟩⟩

private theorem refluent_mul_left_single_aux [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {τ : Command N D F E} {α β : CommandSeq N D F E}
    (hsimα : Simple (FreeMonoid.of τ * α)) (hsimβ : Simple β)
    (hnzα : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0)
    (h_other : (SeqIndepCmd T β τ ∧ ¬ Wequiv T (↑β : CommandWord N D F E) 0) ∨
      (Simple (FreeMonoid.of τ * β) ∧
        ¬ Wequiv T (↑(FreeMonoid.of τ * β) : CommandWord N D F E) 0))
    {Φ : Filesystem T D F E} (hevalα : evalSeq T α Φ ≠ none) (hevalβ : evalSeq T β Φ ≠ none) :
    ∃ Φ', τ.apply T Φ' ≠ none ∧ ((τ.apply T Φ').bind (evalSeq T α)) ≠ none ∧
      (SeqIndepCmd T β τ → evalSeq T β Φ' ≠ none) ∧
      (∃ Ψ', τ.apply T Φ' = some Ψ' ∧ evalSeq T β Ψ' ≠ none) := by
  classical
  have hsimα' : Simple α := (Simple.of_mul.mp hsimα).2
  have hnzα' := not_wequiv_zero_tail_of_of_mul hnzα
  have hnzβ : ¬ Wequiv T (↑β : CommandWord N D F E) 0 :=
    h_other.elim And.right (fun ⟨_, h⟩ ↦ not_wequiv_zero_tail_of_of_mul h)
  obtain ⟨vτ, hvτ⟩ := exists_fsValue_of_tp (D := D) (F := F) (E := E) τ.inType
  rcases orderRel_or_seqIndep_of_not_wequiv_zero_of_mul hsimα hnzα with hindα | ⟨σ, hσ, hτσ⟩
  · have mkIndep_ok (hindβ : SeqIndepCmd T β τ) :
        ∃ Φ', τ.apply T Φ' ≠ none ∧ ((τ.apply T Φ').bind (evalSeq T α)) ≠ none ∧
          (SeqIndepCmd T β τ → evalSeq T β Φ' ≠ none) ∧
          (∃ Ψ', τ.apply T Φ' = some Ψ' ∧ evalSeq T β Ψ' ≠ none) := by
      let Φ' := mkIndepModFs T τ vτ Φ (fun h1 _ hne ↦ hne (hvτ.trans h1)) (fun h1 _ ↦ hvτ.trans h1)
      let Ψ' := mkIndepModFs T τ τ.outVal Φ
        (fun _ h2 hne ↦ hne ((Command.outType_def τ).symm.trans h2))
        (fun _ h2 ↦ (Command.outType_def τ).symm.trans h2)
      have happ : τ.apply T Φ' = some Ψ' := by
        rw [Command.apply_eq_some_iff]
        refine ⟨by change (mkIndepModFsFn _ _ _ _ _).tp = _; rw [mkIndepModFsFn_self, hvτ], ?_,
          mkIndepModFsFn_self _ _ _ _, fun m hm ↦ mkIndepModFsFn_ne _ _ _ _ _ hm⟩
        have hupd : Function.update Φ' τ.node τ.outVal = Ψ' := by
          ext m; change Function.update (mkIndepModFsFn T τ vτ Φ) τ.node τ.outVal m =
            mkIndepModFsFn T τ τ.outVal Φ m
          exact if hm : m = τ.node then by subst hm; simp [mkIndepModFsFn_self]
            else by rw [Function.update_of_ne hm, mkIndepModFsFn_ne _ _ _ _ _ hm]
        dsimp only; rw [hupd]; exact Ψ'.isTree
      have mk_agree {γ : CommandSeq N D F E} (w : FsValue D F E) {h1 h2} (hsγ : Simple γ)
          (hnzγ : ¬ Wequiv T (↑γ : CommandWord N D F E) 0) (hiγ : SeqIndepCmd T γ τ)
          (heγ : evalSeq T γ Φ ≠ none) (hdd : τ.inType = .dir → τ.outType = .dir → w.tp = .dir)
          (hee : τ.inType = .empty → τ.outType = .empty → w.tp = .empty) :
          evalSeq T γ (mkIndepModFs T τ w Φ h1 h2) ≠ none :=
        evalSeq_ne_none_of_seqIndepCmd_agree hsγ hnzγ hiγ heγ
          (fun a b ↦ (congrArg FsValue.tp (mkIndepModFsFn_self T τ w Φ)).trans (hdd a b))
          (fun a b ↦ (congrArg FsValue.tp (mkIndepModFsFn_self T τ w Φ)).trans (hee a b))
          (fun k hk ↦ if h : τ.inType = .empty ∧ τ.outType = .empty then
              Or.inl (congrArg FsValue.tp <| mkIndepModFsFn_eq_of_not
                (fun e ↦ T.lt_irrefl _ (e ▸ hk)) (fun ⟨_, hn⟩ ↦ hn h)
                (fun ⟨hl, _⟩ ↦ T.lt_asymm hk hl))
            else Or.inr ⟨h, mkIndepModFsFn_above_dir hk h⟩)
          (fun k hk ↦ if h : τ.inType = .dir ∧ τ.outType = .dir then
              Or.inl (congrArg FsValue.tp <| mkIndepModFsFn_eq_of_not
                (fun e ↦ T.lt_irrefl _ (e ▸ hk)) (fun ⟨hl, _⟩ ↦ T.lt_asymm hk hl)
                (fun ⟨_, hn⟩ ↦ hn h))
            else Or.inr ⟨h, mkIndepModFsFn_below_empty hk h⟩)
          (fun k hne h3 h4 ↦ congrArg FsValue.tp <|
            mkIndepModFsFn_eq_of_not hne (fun ⟨hl, _⟩ ↦ h3 hl) (fun ⟨hl, _⟩ ↦ h4 hl))
      refine ⟨Φ', by simp [happ], (by
          rw [happ, Option.bind_some]
          exact mk_agree τ.outVal hsimα' hnzα' hindα hevalα
            (fun _ hb ↦ by rw [← Command.outType_def, hb])
            (fun _ hb ↦ by rw [← Command.outType_def, hb])),
        fun _ ↦ mk_agree vτ hsimβ hnzβ hindβ hevalβ
          (fun ha _ ↦ hvτ.trans ha) (fun ha _ ↦ hvτ.trans ha),
        ⟨Ψ', happ, mk_agree τ.outVal hsimβ hnzβ hindβ hevalβ
          (fun _ hb ↦ by rw [← Command.outType_def, hb])
          (fun _ hb ↦ by rw [← Command.outType_def, hb])⟩⟩
    rcases h_other with ⟨hindβ, _⟩ | ⟨hsimβ_cons, hnzβ_cons⟩
    · exact mkIndep_ok hindβ
    · rcases orderRel_or_seqIndep_of_not_wequiv_zero_of_mul hsimβ_cons hnzβ_cons with
        hindβ | ⟨σ', hσ', hτσ'⟩
      · exact mkIndep_ok hindβ
      · obtain ⟨Φ', hτ, hβ_bind, _, Ψ', happ, hα_Ψ'⟩ := refluent_mul_left_order_aux
          hsimβ_cons hsimα' hnzβ_cons (Or.inl ⟨hindα, hnzα'⟩) hevalβ hevalα hσ' hτσ'
        exact ⟨Φ', hτ, by rw [happ, Option.bind_some]; exact hα_Ψ',
          fun hindβ ↦ absurd (seqIndepCmd_iff.mp hindβ σ' hσ').symm (not_indep_of_orderRel hτσ'),
          ⟨Ψ', happ, by rw [happ, Option.bind_some] at hβ_bind; exact hβ_bind⟩⟩
  · exact refluent_mul_left_order_aux hsimα hsimβ hnzα h_other hevalα hevalβ hσ hτσ

/-- Lemma ``: if `τ α` and `β` are non-breaking simple sequences, `β ∥ τ`, and
`α` and `β` are refluent, then `τ α` and `β` are refluent. -/
theorem refluent_of_mul_left_of_seqIndep [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {τ : Command N D F E} {α β : CommandSeq N D F E}
    (hsimα : Simple (FreeMonoid.of τ * α)) (hsimβ : Simple β)
    (hnbα : NonBreaking T (↑(FreeMonoid.of τ * α) : CommandWord N D F E))
    (hnbβ : NonBreaking T (↑β : CommandWord N D F E)) (hind : SeqIndepCmd T β τ)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    Refluent T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) (↑β : CommandWord N D F E) := by
  have hnzα := (nonBreaking_coe_iff_not_wequiv_zero hsimα).mp hnbα
  have hnzβ := (nonBreaking_coe_iff_not_wequiv_zero hsimβ).mp hnbβ
  rw [refluent_iff] at href ⊢; obtain ⟨Φ, hevalα, hevalβ⟩ := href
  rw [evalWord_coe] at hevalα hevalβ
  obtain ⟨Φ', _, hα', hβ', _⟩ :=
    refluent_mul_left_single_aux hsimα hsimβ hnzα (Or.inl ⟨hind, hnzβ⟩) hevalα hevalβ
  exact ⟨Φ', by simpa only [evalWord_coe, evalSeq_of_mul] using hα',
    by simpa only [evalWord_coe] using hβ' hind⟩

end NonBreakingAndPrepending

section ReductionAndConverse

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Lemma ``: if `α, β` are refluent simple sequences, `σ ∈ α`, `τ ∈ β`, and
`OrderRel T σ τ`, then `β` contains a command `σ'` sharing `σ`'s node, input type, and output
type. -/
theorem exists_cmdType_eq_of_orderRel_of_refluent {T : NodeStructure N}
    {α β : CommandSeq N D F E} (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E))
    {σ τ : Command N D F E} (hσ : σ ∈ α.toList) (hτ : τ ∈ β.toList)
    (hord : OrderRel T σ τ) :
    ∃ σ' ∈ β.toList, σ'.node = σ.node ∧ σ'.inType = σ.inType ∧ σ'.outType = σ.outType := by
  rw [refluent_iff] at href; obtain ⟨Φ, hevalα, hevalβ⟩ := href; rw [evalWord_coe] at hevalα hevalβ
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none hevalα
  have hnzβ := not_wequiv_zero_of_evalSeq_ne_none hevalβ
  have hcα := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimα hnzα Φ).mp hevalα)
  have hcβ := nonBreakingCond_iff.mp ((nonBreaking_evalSeq_iff hsimβ hnzβ Φ).mp hevalβ)
  have hnode_mem : σ.node ∈ β.toList.map Command.node := by
    by_contra hnot
    rcases orderRel_iff.mp hord with ⟨hp, hσi, _, hτi, hτo⟩ | ⟨hp, hσi, _, hτi, hτo⟩
    · have hΦ_emp := (hcβ τ hτ).2.2 ⟨hτi, hτo⟩ σ.node (T.lt_of_parent hp) hnot
      rw [(hcα σ hσ).1] at hΦ_emp; rcases hσi with h | h <;> rw [h] at hΦ_emp <;> cases hΦ_emp
    · have hΦ_ndir : (Φ σ.node).tp ≠ .dir := by
        rw [(hcα σ hσ).1]; rcases hσi with h | h <;> rw [h] <;> decide
      have hτ_up : τ.IsUp := by
        rw [Command.isUp_iff, hτi]; rcases hτo with h | h <;> rw [h] <;> decide
      obtain ⟨τ₀, hlead₀, _, _, hrel⟩ := isUp_leader_chain hτ hτ_up
      rcases hrel with rfl | htr
      · exact hΦ_ndir ((hcβ _ hτ).2.1 hlead₀ ⟨hτi, hτo⟩ σ.node (T.lt_of_parent hp))
      · have hlt_τ₀τ : T.lt τ₀.node τ.node := (transGen_orderRel_dir htr).elim
          (fun ⟨_, hτd, _⟩ ↦ absurd ⟨hτ_up, hτd⟩ (Command.not_isUp_and_isDown τ)) (·.2.2)
        rcases T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt_τ₀τ hp) with heq | hlt_τ₀σ
        · exact hnot (List.mem_map.mpr ⟨τ₀, (isLeader_iff.mp hlead₀).1, heq⟩)
        · obtain ⟨_, _, hmid, _⟩ := structural_chain_of_not_indep hsimβ hnzβ
            (isLeader_iff.mp hlead₀).1 hτ (transGen_orderRel_prop htr).1
            (transGen_orderRel_prop htr).2.2.2.2.1
          obtain ⟨γ, hγ, hγn, _⟩ := hmid σ.node (Or.inl ⟨hlt_τ₀σ, T.lt_of_parent hp⟩)
          exact hnot (List.mem_map.mpr ⟨γ, hγ, hγn⟩)
  obtain ⟨σ', hσ'_mem, hσ'_node⟩ := List.mem_map.mp hnode_mem
  have hσ'_in : σ'.inType = σ.inType := by rw [← (hcβ σ' hσ'_mem).1, hσ'_node, (hcα σ hσ).1]
  have hnind : ¬ Indep T σ' τ := fun hind ↦ by
    rcases orderRel_iff.mp hord with ⟨hp, hσi, _, _, hτo⟩ | ⟨hp, hσi, _, _, hτo⟩
    · have hlt : T.lt τ.node σ'.node := hσ'_node ▸ T.lt_of_parent hp
      exact (indep_iff.mp hind).2.elim (fun h ↦ (T.indepNodes_iff.mp h).2 (T.le_of_lt hlt))
        (·.elim (fun ⟨h', _⟩ ↦ T.lt_asymm hlt h') fun ⟨_, h⟩ ↦ h.elim
          (fun ⟨_, h1⟩ ↦ by rcases hτo with h' | h' <;> cases h'.symm.trans h1)
          fun ⟨h2, _⟩ ↦ by rw [← hσ'_in, h2] at hσi; rcases hσi with h' | h' <;> cases h')
    · have hlt : T.lt σ'.node τ.node := hσ'_node ▸ T.lt_of_parent hp
      exact (indep_iff.mp hind).2.elim (fun h ↦ (T.indepNodes_iff.mp h).1 (T.le_of_lt hlt))
        (·.elim (fun ⟨_, h⟩ ↦ h.elim
          (fun ⟨h1, _⟩ ↦ by rw [← hσ'_in, h1] at hσi; rcases hσi with h' | h' <;> cases h')
          fun ⟨_, h2⟩ ↦ by rcases hτo with h' | h' <;> cases h'.symm.trans h2)
          fun ⟨h', _⟩ ↦ T.lt_asymm hlt h')
  have hpar : T.parent σ'.node = some τ.node ∨ T.parent τ.node = some σ'.node :=
    hord.same_direction.elim (fun x ↦ Or.inl (hσ'_node ▸ x.2.2)) (fun x ↦ Or.inr (hσ'_node ▸ x.2.2))
  suffices hσ'_out : σ'.outType = σ.outType from ⟨σ', hσ'_mem, hσ'_node, hσ'_in, hσ'_out⟩
  rcases orderRel_of_parent_of_not_indep hsimβ hnzβ hσ'_mem hτ hpar hnind with h | h
  · rcases orderRel_iff.mp hord with ⟨hp, _, hσo, _, _⟩ | ⟨hp, _, hσo, _, _⟩ <;>
      rcases orderRel_iff.mp h with ⟨hp', _, h2, _, _⟩ | ⟨hp', _, h2, _, _⟩
    · exact h2.trans hσo.symm
    · exact absurd (hσ'_node ▸ T.lt_of_parent hp') (T.lt_asymm (T.lt_of_parent hp))
    · exact absurd (hσ'_node ▸ T.lt_of_parent hp') (T.lt_asymm (T.lt_of_parent hp))
    · exact h2.trans hσo.symm
  · rcases orderRel_iff.mp hord with ⟨hp, _, _, _, hτo⟩ | ⟨hp, hσi, _, _, _⟩ <;>
      rcases orderRel_iff.mp h with ⟨hp', _, h2, h1, _⟩ | ⟨hp', _, h2, _, _⟩
    · exact absurd (hσ'_node ▸ T.lt_of_parent hp') (T.lt_asymm (T.lt_of_parent hp))
    · rcases hτo with ho | ho <;> cases ho.symm.trans h2
    · rw [← hσ'_in, h1] at hσi; rcases hσi with hi | hi <;> cases hi
    · exact absurd (hσ'_node ▸ T.lt_of_parent hp') (T.lt_asymm (T.lt_of_parent hp))

/-- Type-matching intersection `\captp{\alpha}{\beta}`: the set of commands `σ ∈ α` sharing node,
input type, and output type (`Command.cmdType`) with some command in `β`. -/
def capTp (α β : CommandSeq N D F E) : Set (Command N D F E) :=
  { σ | σ ∈ α.toList ∧ ∃ τ ∈ β.toList, σ.cmdType = τ.cmdType }

/-- Definitional equality expanding `capTp`. -/
theorem capTp_def (α β : CommandSeq N D F E) :
    capTp α β = { σ | σ ∈ α.toList ∧ ∃ τ ∈ β.toList, σ.cmdType = τ.cmdType } := by unfold capTp; rfl

@[simp]
theorem mem_capTp_iff {α β : CommandSeq N D F E} {σ : Command N D F E} :
    σ ∈ capTp α β ↔ σ ∈ α.toList ∧ ∃ τ ∈ β.toList, σ.cmdType = τ.cmdType := by unfold capTp; rfl

/-- Ordered sublist of commands of `α` belonging to `capTp α β`, preserving the relative order in
`α.toList`. -/
noncomputable def capTpList (α β : CommandSeq N D F E) : List (Command N D F E) :=
  let _ := Classical.propDecidable
  α.toList.filter fun σ ↦ decide (∃ τ ∈ β.toList, σ.cmdType = τ.cmdType)

/-- Definitional equality expanding `capTpList`. -/
theorem capTpList_def (α β : CommandSeq N D F E) : capTpList α β =
    let _ := Classical.propDecidable
    α.toList.filter fun σ ↦ decide (∃ τ ∈ β.toList, σ.cmdType = τ.cmdType) := by
  unfold capTpList; rfl

@[simp]
theorem mem_capTpList_iff {α β : CommandSeq N D F E} {σ : Command N D F E} :
    σ ∈ capTpList α β ↔ σ ∈ capTp α β := by
  unfold capTpList
  rw [List.mem_filter, mem_capTp_iff, @decide_eq_true_eq _ (Classical.propDecidable _)]

theorem capTpList_sublist (α β : CommandSeq N D F E) :
    (capTpList α β).Sublist α.toList := by unfold capTpList; exact List.filter_sublist

theorem Simple.capTpList {α β : CommandSeq N D F E} (hsim : Simple α) :
    Simple (FreeMonoid.ofList (capTpList α β)) :=
  Simple.sublist (by simpa using capTpList_sublist α β) hsim

theorem HonorsOrder.capTpList {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hhon : HonorsOrder T α) : HonorsOrder T (FreeMonoid.ofList (capTpList α β)) :=
  HonorsOrder.sublist (by simpa using capTpList_sublist α β) hhon

private noncomputable def capTpCompList (α β : CommandSeq N D F E) : List (Command N D F E) :=
  let _ := Classical.propDecidable
  α.toList.filter fun σ ↦ !decide (∃ τ ∈ β.toList, σ.cmdType = τ.cmdType)

private theorem orderRel_of_cmdType_eq {T : NodeStructure N}
    {τ σ σ' : Command N D F E} (hord : OrderRel T τ σ) (htp : σ.cmdType = σ'.cmdType) :
    OrderRel T τ σ' := by
  simp only [Command.cmdType_def, Prod.mk.injEq] at htp; rcases htp with ⟨hn, hi, ho⟩
  rw [orderRel_iff] at hord ⊢
  exact hord.elim (fun ⟨hp, h1, h2, h3, h4⟩ ↦ Or.inl ⟨hn ▸ hp, h1, h2, hi ▸ h3, ho ▸ h4⟩)
    fun ⟨hp, h1, h2, h3, h4⟩ ↦ Or.inr ⟨hn ▸ hp, h1, h2, hi ▸ h3, ho ▸ h4⟩

private theorem capTp_split_wequiv {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    let α₁ : CommandSeq N D F E := FreeMonoid.ofList (capTpList α β)
    let α₂ : CommandSeq N D F E := FreeMonoid.ofList (capTpCompList α β)
    Wequiv T (↑α : CommandWord N D F E) (↑(α₁ * α₂) : CommandWord N D F E) ∧
      (∀ σ, σ ∈ α₁.toList ↔ σ ∈ capTp α β) ∧
      (∀ σ, σ ∈ α₂.toList ↔ σ ∈ α.toList ∧ σ ∉ capTp α β) ∧
      Simple α₁ ∧ Simple α₂ ∧ HonorsOrder T α₁ ∧ HonorsOrder T α₂ := by
  obtain ⟨Φ, hevalα, _⟩ := (refluent_iff _ _ _).mp href; rw [evalWord_coe] at hevalα
  have hnzα := not_wequiv_zero_of_evalSeq_ne_none hevalα; have hhonα := struct_thm_a hsimα hnzα
  let α₁ : CommandSeq N D F E := FreeMonoid.ofList (capTpList α β)
  let α₂ : CommandSeq N D F E := FreeMonoid.ofList (capTpCompList α β)
  have hsub₁ : α₁.toList.Sublist α.toList := by simpa [α₁] using capTpList_sublist α β
  have hsub₂ : α₂.toList.Sublist α.toList := by
    simp only [α₂]; unfold capTpCompList; exact List.filter_sublist
  have hsim₁ := Simple.sublist hsub₁ hsimα; have hsim₂ := Simple.sublist hsub₂ hsimα
  have hhon₁ := HonorsOrder.sublist hsub₁ hhonα; have hhon₂ := HonorsOrder.sublist hsub₂ hhonα
  have hmem₁ : ∀ σ, σ ∈ α₁.toList ↔ σ ∈ capTp α β := fun σ ↦ by simp [α₁]
  have hmem₂ : ∀ σ, σ ∈ α₂.toList ↔ σ ∈ α.toList ∧ σ ∉ capTp α β := fun σ ↦ by
    simp only [α₂]; unfold capTpCompList
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, mem_capTp_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h3⟩ ↦ h2 h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩⟩
  have hnodup_cat : (α₁ * α₂).toList.Nodup := by
    rw [FreeMonoid.toList_mul, List.nodup_append]
    exact ⟨hsim₁.nodup_commands, hsim₂.nodup_commands,
      fun a ha₁ _ hb₂ hab ↦ ((hmem₂ a).mp (hab ▸ hb₂)).2 ((hmem₁ a).mp ha₁)⟩
  have hperm : α.toList.Perm (α₁ * α₂).toList := by
    rw [List.perm_ext_iff_of_nodup hsimα.nodup_commands hnodup_cat]
    intro σ; rw [FreeMonoid.toList_mul, List.mem_append, hmem₁, hmem₂]
    exact ⟨fun h ↦ by by_cases hc : σ ∈ capTp α β <;> [exact .inl hc; exact .inr ⟨h, hc⟩],
      (·.elim (fun h1 ↦ (mem_capTp_iff.mp h1).1) And.left)⟩
  have hhon_cat : HonorsOrder T (α₁ * α₂) := by
    rw [honorsOrder_iff, FreeMonoid.toList_mul, List.pairwise_append]
    refine ⟨honorsOrder_iff.mp hhon₁, honorsOrder_iff.mp hhon₂, fun σ hσ τ hτ hord ↦ ?_⟩
    obtain ⟨hτ_α, hτ_not⟩ := (hmem₂ τ).mp hτ
    obtain ⟨_, σ', hσ'_mem, htp⟩ := mem_capTp_iff.mp ((hmem₁ σ).mp hσ)
    obtain ⟨τ', hτ'_mem, hn, hi, ho⟩ := exists_cmdType_eq_of_orderRel_of_refluent
      hsimα hsimβ href hτ_α hσ'_mem (orderRel_of_cmdType_eq hord htp)
    exact hτ_not (mem_capTp_iff.mpr ⟨hτ_α, τ', hτ'_mem,
      by simp only [Command.cmdType_def, hn, hi, ho]⟩)
  exact ⟨(struct_thm_b hsimα hnzα hperm hhon_cat).symm, hmem₁, hmem₂, hsim₁, hsim₂, hhon₁, hhon₂⟩

/-- Theorem `` (`Wequiv` and `HonorsOrder` form): any refluent simple
sequences `α, β` rewrite via `≡ʷ` to `α₁ * α₂` and `β₁ * β₂`, where `α₁` consists of `capTp α β`,
`β₁` consists of `capTp β α`, all four factors are simple and honor `≪`, and `α₂, β₂` are
refluent. -/
theorem reduction_wequiv_of_refluent {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    ∃ α₁ α₂ β₁ β₂ : CommandSeq N D F E,
      Wequiv T (↑α : CommandWord N D F E) (↑(α₁ * α₂) : CommandWord N D F E) ∧
      Wequiv T (↑β : CommandWord N D F E) (↑(β₁ * β₂) : CommandWord N D F E) ∧
      (∀ σ, σ ∈ α₁.toList ↔ σ ∈ capTp α β) ∧
      (∀ σ, σ ∈ α₂.toList ↔ σ ∈ α.toList ∧ σ ∉ capTp α β) ∧
      (∀ τ, τ ∈ β₁.toList ↔ τ ∈ capTp β α) ∧
      (∀ τ, τ ∈ β₂.toList ↔ τ ∈ β.toList ∧ τ ∉ capTp β α) ∧
      Simple α₁ ∧ Simple α₂ ∧ Simple β₁ ∧ Simple β₂ ∧
      HonorsOrder T α₁ ∧ HonorsOrder T α₂ ∧ HonorsOrder T β₁ ∧ HonorsOrder T β₂ ∧
      Refluent T (↑α₂ : CommandWord N D F E) (↑β₂ : CommandWord N D F E) := by
  obtain ⟨hwα, hma1, hma2, hsa1, hsa2, hha1, hha2⟩ := capTp_split_wequiv hsimα hsimβ href
  obtain ⟨hwβ, hmb1, hmb2, hsb1, hsb2, hhb1, hhb2⟩ := capTp_split_wequiv hsimβ hsimα href.symm
  refine ⟨_, _, _, _, hwα, hwβ, hma1, hma2, hmb1, hmb2, hsa1, hsa2, hsb1, hsb2,
    hha1, hha2, hhb1, hhb2, ?_⟩
  obtain ⟨Φ, hevalα, hevalβ⟩ := (refluent_iff _ _ _).mp href
  have hsemα := (semEquiv_def _ _ _).mp (Wequiv.semEquiv hwα) Φ
  have hsemβ := (semEquiv_def _ _ _).mp (Wequiv.semEquiv hwβ) Φ
  simp only [evalWord_coe, evalSeq_mul] at hsemα hsemβ hevalα hevalβ; rw [hsemα] at hevalα
  rw [hsemβ] at hevalβ
  cases h1 : evalSeq T (FreeMonoid.ofList (capTpList α β)) Φ with
  | none => simp [h1] at hevalα | some ψα =>
  cases h2 : evalSeq T (FreeMonoid.ofList (capTpList β α)) Φ with
  | none => simp [h2] at hevalβ | some ψβ =>
  rw [h1, Option.bind_some] at hevalα; rw [h2, Option.bind_some] at hevalβ
  have hag : ∀ k : N, (ψα k).tp = (ψβ k).tp := fun k ↦ by
    by_cases hk : k ∈ (FreeMonoid.ofList (capTpList α β)).toList.map Command.node
    · obtain ⟨σ, hσ₁, hσn⟩ := List.mem_map.mp hk
      obtain ⟨hσα, τ, hτβ, htp⟩ := mem_capTp_iff.mp ((hma1 σ).mp hσ₁)
      have hτ₁ := (hmb1 τ).mpr (mem_capTp_iff.mpr ⟨hτβ, σ, hσα, htp.symm⟩)
      simp only [Command.cmdType_def, Prod.mk.injEq] at htp
      rw [← hσn, evalSeq_val_of_mem_of_simple' hsa1 h1 hσ₁, htp.1,
        evalSeq_val_of_mem_of_simple' hsb1 h2 hτ₁, ← Command.outType_def,
        ← Command.outType_def, htp.2.2]
    · rw [evalSeq_val_of_not_mem_nodes' h1 hk, evalSeq_val_of_not_mem_nodes' h2 <| by
          intro hk'; apply hk; obtain ⟨τ, hτ₁, hτn⟩ := List.mem_map.mp hk'
          obtain ⟨hτβ, σ, hσα, htp⟩ := mem_capTp_iff.mp ((hmb1 τ).mp hτ₁)
          have htp' := htp; simp only [Command.cmdType_def, Prod.mk.injEq] at htp'
          exact List.mem_map.mpr
            ⟨σ, (hma1 σ).mpr (mem_capTp_iff.mpr ⟨hσα, τ, hτβ, htp.symm⟩), htp'.1.symm.trans hτn⟩]
  exact (refluent_iff _ _ _).mpr ⟨ψα, by simpa only [evalWord_coe] using hevalα,
    by simpa only [evalWord_coe] using
      (evalSeq_ne_none_iff_of_agree_tp hsb2 ψβ ψα fun k _ ↦ (hag k).symm).mp hevalβ⟩

/-- Theorem ``: any refluent simple sequences `α, β` satisfy `α ≡ α₁ α₂` and
`β ≡ β₁ β₂` where `α₁` consists of `capTp α β`, `α₂` consists of the complement in `α`, `β₁`
consists of `capTp β α`, `β₂` consists of the complement in `β`, all four factors are simple, and
`α₂, β₂` are refluent. -/
theorem reduction_of_refluent {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsimα : Simple α) (hsimβ : Simple β)
    (href : Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E)) :
    ∃ α₁ α₂ β₁ β₂ : CommandSeq N D F E,
      SemEquiv T (↑α : CommandWord N D F E) (↑(α₁ * α₂) : CommandWord N D F E) ∧
      SemEquiv T (↑β : CommandWord N D F E) (↑(β₁ * β₂) : CommandWord N D F E) ∧
      (∀ σ, σ ∈ α₁.toList ↔ σ ∈ capTp α β) ∧
      (∀ σ, σ ∈ α₂.toList ↔ σ ∈ α.toList ∧ σ ∉ capTp α β) ∧
      (∀ τ, τ ∈ β₁.toList ↔ τ ∈ capTp β α) ∧
      (∀ τ, τ ∈ β₂.toList ↔ τ ∈ β.toList ∧ τ ∉ capTp β α) ∧
      Simple α₁ ∧ Simple α₂ ∧ Simple β₁ ∧ Simple β₂ ∧
      Refluent T (↑α₂ : CommandWord N D F E) (↑β₂ : CommandWord N D F E) := by
  obtain ⟨α₁, α₂, β₁, β₂, hwα, hwβ, hma1, hma2, hmb1, hmb2, hsa1, hsa2, hsb1, hsb2,
    _, _, _, _, href₂⟩ := reduction_wequiv_of_refluent hsimα hsimβ href
  exact ⟨α₁, α₂, β₁, β₂, Wequiv.semEquiv hwα, Wequiv.semEquiv hwβ, hma1, hma2, hmb1, hmb2,
    hsa1, hsa2, hsb1, hsb2, href₂⟩

/-- Theorem ``: if `γ α` and `γ β` are non-breaking simple sequences, then
`γ α` and `γ β` are refluent iff `α` and `β` are refluent. -/
theorem refluent_mul_left_iff [Nonempty D] [Nonempty F] [Nonempty E]
    {T : NodeStructure N} {γ α β : CommandSeq N D F E}
    (hsimα : Simple (γ * α)) (hsimβ : Simple (γ * β))
    (hnbα : NonBreaking T (↑(γ * α) : CommandWord N D F E))
    (hnbβ : NonBreaking T (↑(γ * β) : CommandWord N D F E)) :
    Refluent T (↑(γ * α) : CommandWord N D F E) (↑(γ * β) : CommandWord N D F E) ↔
      Refluent T (↑α : CommandWord N D F E) (↑β : CommandWord N D F E) := by
  constructor
  · intro href; rw [refluent_iff] at href ⊢; obtain ⟨Φ, hevalα, hevalβ⟩ := href
    simp only [evalWord_coe, evalSeq_mul] at hevalα hevalβ
    cases hγ : evalSeq T γ Φ with | none => simp [hγ] at hevalα | some ψ =>
    rw [hγ, Option.bind_some] at hevalα hevalβ
    exact ⟨ψ, by simpa only [evalWord_coe] using hevalα, by simpa only [evalWord_coe] using hevalβ⟩
  · induction γ using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul τ γ' ih =>
      intro href; simp only [mul_assoc] at hsimα hsimβ hnbα hnbβ ⊢
      have hnzα := (nonBreaking_coe_iff_not_wequiv_zero hsimα).mp hnbα
      have hnzβ := (nonBreaking_coe_iff_not_wequiv_zero hsimβ).mp hnbβ
      have href' := ih (Simple.of_mul.mp hsimα).2 (Simple.of_mul.mp hsimβ).2
        ((nonBreaking_coe_iff_not_wequiv_zero (Simple.of_mul.mp hsimα).2).mpr
          (not_wequiv_zero_tail_of_of_mul hnzα))
        ((nonBreaking_coe_iff_not_wequiv_zero (Simple.of_mul.mp hsimβ).2).mpr
          (not_wequiv_zero_tail_of_of_mul hnzβ)) href
      rw [refluent_iff] at href' ⊢; obtain ⟨Φ, hevalα', hevalβ'⟩ := href'
      rw [evalWord_coe] at hevalα' hevalβ'
      obtain ⟨Φ', _, hα_ok, _, Ψ', happ, hβ_ok⟩ := refluent_mul_left_single_aux
        hsimα (Simple.of_mul.mp hsimβ).2 hnzα (Or.inr ⟨hsimβ, hnzβ⟩) hevalα' hevalβ'
      exact ⟨Φ', by simpa only [evalWord_coe, evalSeq_of_mul] using hα_ok,
        by simpa only [evalWord_coe, evalSeq_of_mul, happ, Option.bind_some] using hβ_ok⟩

end ReductionAndConverse

end

end Papers.arxiv_2110_06313
