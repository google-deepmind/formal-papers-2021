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
public import «Papers».arxiv_2110_06313.RewritingContraction
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA3Right
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB3Right

/-!
# Rewriting Theorem to Simple Sequences

This module formalizes Theorem `` of *Algebra of Data Reconciliation*
(`arXiv:2110.06313v3`) under standard Lean axioms: every finite command sequence either rewrites
to the breaking command `0` (`≡ʷ 0`) or simplifies and contracts (`≤ʷ`) to a simple command
sequence.

## Main declarations

* `wequiv_zero_of_contract_pair`, `exists_simple_wxle`.

## Source correspondence

* Theorem ``: `wequiv_zero_of_contract_pair`, `exists_simple_wxle`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingTheorem

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Contraction preservation step for Theorem ``: if `σ` and `τ` act on
the same node with `σ.outType = τ.inType` and `pre ++ [⟨σ.node, σ.inType, τ.outVal⟩] ++ post`
rewrites to `0`, then `pre ++ [σ, τ] ++ post` also rewrites to `0`. -/
theorem wequiv_zero_of_contract_pair {T : NodeStructure N}
    {σ τ : Command N D F E} (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType)
    {pre post : List (Command N D F E)}
    (h0 : Wequiv T (listW (pre ++ [⟨σ.node, σ.inType, τ.outVal⟩] ++ post)) 0) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  by_cases hA : σ.inType = .dir ∧ τ.outType = .dir
  · exact wequiv_zero_of_contract_caseA hnode htp hA.1 hA.2 h0
  · by_cases hB : σ.inType = .empty ∧ τ.outType = .empty
    · exact wequiv_zero_of_contract_caseB hnode htp hB.1 hB.2 h0
    · exact wequiv_zero_of_contract_pair_direct hnode htp (Or.inl hA) (Or.inl hB) h0

private theorem exists_first_dup_node {l : List (Command N D F E)}
    (hnsim : ¬ Simple (FreeMonoid.ofList l)) :
    ∃ (pre mid post : List (Command N D F E)) (τ σ : Command N D F E),
      l = pre ++ τ :: mid ++ σ :: post ∧
      τ.node = σ.node ∧
      Simple (FreeMonoid.ofList (pre ++ τ :: mid)) ∧
      Simple (FreeMonoid.ofList (mid ++ [σ])) := by
  induction l with
  | nil => exact absurd Simple.one hnsim
  | cons x xs ih =>
    by_cases hxs : Simple (FreeMonoid.ofList xs)
    · rw [simple_ofList_iff, List.map_cons, List.nodup_cons] at hnsim
      have hmem_map : x.node ∈ xs.map Command.node :=
        by_contra fun hnot ↦ hnsim ⟨hnot, simple_ofList_iff.mp hxs⟩
      obtain ⟨σ, hσ_mem, hσ_node⟩ := List.mem_map.mp hmem_map
      obtain ⟨mid, post, rfl⟩ := List.append_of_mem hσ_mem
      have hs_xm : Simple (FreeMonoid.ofList (x :: mid)) := by
        rw [simple_ofList_iff, List.map_cons, List.nodup_cons]
        have hnd := simple_ofList_iff.mp hxs
        rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
        exact ⟨fun hx_m ↦
          hnd.2.2 x.node hx_m σ.node (List.mem_cons_self ..) hσ_node.symm, hnd.1⟩
      have hs_ms : Simple (FreeMonoid.ofList (mid ++ [σ])) :=
        Simple.sublist (by simp) hxs
      exact ⟨[], mid, post, x, σ, rfl, hσ_node.symm, hs_xm, hs_ms⟩
    · obtain ⟨pre, mid, post, τ, σ, rfl, hnode, hs1, hs2⟩ := ih hxs
      by_cases hx_in : x.node ∈ ((pre ++ τ :: mid).map Command.node)
      · obtain ⟨σ', hσ'_mem, hσ'_node⟩ := List.mem_map.mp hx_in
        obtain ⟨mid', rest', heq⟩ := List.append_of_mem hσ'_mem
        have heq_full : pre ++ τ :: mid ++ σ :: post = mid' ++ σ' :: (rest' ++ σ :: post) := by
          have ha : pre ++ τ :: mid ++ σ :: post = (pre ++ τ :: mid) ++ σ :: post := by simp
          rw [ha, heq]; simp
        have hnd := simple_ofList_iff.mp hs1
        rw [heq, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
        refine ⟨[], mid', rest' ++ σ :: post, x, σ', by simp [heq_full], hσ'_node.symm, ?_, ?_⟩
        · rw [simple_ofList_iff]
          simp only [List.nil_append, List.map_cons, List.nodup_cons]
          exact ⟨fun hx_m' ↦
            hnd.2.2 x.node hx_m' σ'.node (List.mem_cons_self ..) hσ'_node.symm, hnd.1⟩
        · rw [simple_ofList_iff, List.map_append, List.nodup_append]
          refine ⟨hnd.1, by simp, fun a ha b hb hab ↦ ?_⟩
          simp only [List.mem_map, List.mem_singleton] at hb
          rcases hb with ⟨z, rfl, rfl⟩
          exact hnd.2.2 a ha z.node (List.mem_cons_self ..) hab
      · refine ⟨x :: pre, mid, post, τ, σ, rfl, hnode, ?_, hs2⟩
        rw [simple_ofList_iff] at hs1 ⊢
        simpa using List.nodup_cons.mpr ⟨hx_in, hs1⟩

/-- If `τ.node = σ.node`, `τ ≪ τ'`, and `σ' ≪ σ` with `τ', σ' ∈ l_mid` while `l_mid ++ [σ]` is
simple, then `l_mid ++ [σ] ≡ʷ 0`. -/
theorem wequiv_zero_of_orderRel_neighbors_same_node {T : NodeStructure N}
    {l_mid : List (Command N D F E)} {τ τ' σ' σ : Command N D F E}
    (hnode : τ.node = σ.node) (hτ'_mem : τ' ∈ l_mid) (hσ'_mem : σ' ∈ l_mid)
    (hord_ττ' : OrderRel T τ τ') (hord_σ'σ : OrderRel T σ' σ)
    (hs_right : Simple (FreeMonoid.ofList (l_mid ++ [σ]))) :
    Wequiv T (listW (l_mid ++ [σ])) 0 := by
  by_contra hnz_r
  have hs_mid : Simple (FreeMonoid.ofList l_mid) := Simple.of_append_left hs_right
  have hτ'_ne_σ : τ'.node ≠ σ.node :=
    Simple.disjoint_nodes_of_append hs_right hτ'_mem (List.mem_singleton.mpr rfl)
  have hτ'_ne_σ' : τ'.node ≠ σ'.node := fun h ↦ by
    obtain rfl := hs_mid.eq_of_mem_of_node_eq hτ'_mem hσ'_mem h
    rcases hord_ττ'.same_direction with ⟨_, hτ'd, hp1⟩ | ⟨_, hτ'u, hp1⟩
    · rcases hord_σ'σ.same_direction with ⟨hσ'd, _, hp2⟩ | ⟨hσ'u, _, hp2⟩
      · exact T.lt_irrefl _ (T.lt_trans (T.lt_of_parent (hnode ▸ hp1)) (T.lt_of_parent hp2))
      · exact Command.not_isUp_and_isDown τ' ⟨hσ'u, hτ'd⟩
    · rcases hord_σ'σ.same_direction with ⟨hσ'd, _, hp2⟩ | ⟨hσ'u, _, hp2⟩
      · exact Command.not_isUp_and_isDown τ' ⟨hτ'u, hσ'd⟩
      · exact T.lt_irrefl _ (T.lt_trans (T.lt_of_parent hp2) (T.lt_of_parent (hnode ▸ hp1)))
  have hmid_σ :
      (T.lt τ'.node σ.node ∧ T.lt σ.node σ'.node) ∨
        (T.lt σ'.node σ.node ∧ T.lt σ.node τ'.node) → False := by
    intro hk
    have hnind : ¬ Indep T τ' σ' := by
      intro hind
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (indep_iff.mp hind).2 with hinc | ⟨_, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ | ⟨hlt', _⟩
        · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (T.lt_trans h1 h2))
        · exact Command.isStructural_iff.mp hord_ττ'.isStructural_right (a1.trans a2.symm)
        · exact Command.isStructural_iff.mp hord_σ'σ.isStructural_left (a1.trans a2.symm)
        · exact T.lt_asymm (T.lt_trans h1 h2) hlt'
      · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩
        · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (T.lt_trans h1 h2))
        · exact T.lt_asymm (T.lt_trans h1 h2) hlt'
        · exact Command.isStructural_iff.mp hord_σ'σ.isStructural_left (a1.trans a2.symm)
        · exact Command.isStructural_iff.mp hord_ττ'.isStructural_right (a1.trans a2.symm)
    have hnz_mid : ¬ Wequiv T (listW l_mid) 0 := fun h0 ↦
      hnz_r (wequiv_zero_of_subword [] l_mid [σ] h0)
    obtain ⟨_, _, hcov, _⟩ :=
      structural_chain_of_not_indep hs_mid hnz_mid hτ'_mem hσ'_mem hτ'_ne_σ' hnind
    obtain ⟨ω, hω_mem, hω_node, _⟩ := hcov σ.node hk
    exact Simple.disjoint_nodes_of_append hs_right hω_mem (List.mem_singleton.mpr rfl) hω_node
  rcases hord_ττ'.same_direction with ⟨_, _, hp1⟩ | ⟨_, hτ'u, hp1⟩
  · rcases hord_σ'σ.same_direction with ⟨_, _, hp2⟩ | ⟨_, _, hp2⟩
    · exact hmid_σ (Or.inl ⟨T.lt_of_parent (hnode ▸ hp1), T.lt_of_parent hp2⟩)
    · have hp1' : T.parent σ.node = some τ'.node := hnode ▸ hp1
      rw [hp1', Option.some.injEq] at hp2; exact hτ'_ne_σ' hp2
  · have hp1' : T.parent τ'.node = some σ.node := hnode ▸ hp1
    have hnind_τ'σ : ¬ Indep T τ' σ := by
      intro hind
      rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩
      · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (T.lt_of_parent hp1'))
      · exact T.lt_asymm (T.lt_of_parent hp1') hlt'
      · exact Command.isStructural_iff.mp hord_σ'σ.isStructural_right (a1.trans a2.symm)
      · exact Command.isStructural_iff.mp hord_ττ'.isStructural_right (a1.trans a2.symm)
    obtain ⟨l, hl2, _, hlchain, hlends⟩ := exists_orderChain_of_not_indep hs_right hnz_r
      (List.mem_append_left [σ] hτ'_mem) (by simp) hτ'_ne_σ hnind_τ'σ
    have hσd : σ.IsDown := by
      rcases hord_σ'σ.same_direction with ⟨_, hsd, _⟩ | ⟨_, _, hp2'⟩
      · exact hsd
      · exact absurd ⟨T.lt_of_parent hp2', T.lt_of_parent hp1'⟩ (fun h ↦ hmid_σ (Or.inr h))
    rcases hlends with ⟨hh, hl⟩ | ⟨hh, hl⟩
    · rcases transGen_orderRel_dir (hlchain.transGen_of_ends hl2 hh hl) with
        ⟨hτ'd, _, _⟩ | ⟨_, hσu, _⟩
      · exact Command.not_isUp_and_isDown τ' ⟨hτ'u, hτ'd⟩
      · exact Command.not_isUp_and_isDown σ ⟨hσu, hσd⟩
    · rcases transGen_orderRel_dir (hlchain.transGen_of_ends hl2 hh hl) with
        ⟨_, hτ'd, _⟩ | ⟨hσu, _, _⟩
      · exact Command.not_isUp_and_isDown τ' ⟨hτ'u, hτ'd⟩
      · exact Command.not_isUp_and_isDown σ ⟨hσu, hσd⟩

private theorem simplify_same_node_segment {T : NodeStructure N} :
    ∀ (k : ℕ) (mid : List (Command N D F E)) (τ σ : Command N D F E),
      mid.length = k →
      τ.node = σ.node →
      Simple (FreeMonoid.ofList (τ :: mid)) →
      Simple (FreeMonoid.ofList (mid ++ [σ])) →
      Wequiv T (listW (τ :: mid ++ [σ])) 0 ∨
        (τ.outType = σ.inType ∧
          ∃ mid₁ mid₂ : List (Command N D F E),
            mid = mid₁ ++ mid₂ ∧
            Wequiv T (listW (τ :: mid ++ [σ])) (listW (mid₁ ++ [τ, σ] ++ mid₂))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro mid τ σ hlen hnode hs_left hs_right
    cases mid with
    | nil =>
      by_cases htp : τ.outType = σ.inType
      · exact Or.inr ⟨htp, [], [], rfl, Wequiv.refl T _⟩
      · exact Or.inl (Wequiv.break_same hnode htp)
    | cons τ' mid' =>
      have hτ_ne_τ' : τ.node ≠ τ'.node := by
        have hs : Simple (FreeMonoid.ofList ([τ] ++ (τ' :: mid'))) := by simpa using hs_left
        exact Simple.disjoint_nodes_of_append hs (by simp) (by simp)
      by_cases hind : Indep T τ τ'
      · have hswap : Wequiv T (listW (τ :: (τ' :: mid') ++ [σ]))
            (listW (τ' :: τ :: mid' ++ [σ])) := by
          have heq₁ : τ :: (τ' :: mid') ++ [σ] = [] ++ [τ, τ'] ++ (mid' ++ [σ]) := by simp
          have heq₂ : τ' :: τ :: mid' ++ [σ] = [] ++ [τ', τ] ++ (mid' ++ [σ]) := by simp
          rw [heq₁, heq₂]
          exact wequiv_ofList_congr_mid [] [τ, τ'] [τ', τ] (mid' ++ [σ]) (Wequiv.swap hind)
        have hs_l' : Simple (FreeMonoid.ofList (τ :: mid')) :=
          Simple.sublist (List.Sublist.cons_cons τ (List.sublist_cons_self τ' mid')) hs_left
        have hs_r' : Simple (FreeMonoid.ofList (mid' ++ [σ])) :=
          Simple.sublist (by simp) hs_right
        rcases ih mid'.length (by simp at hlen; omega) mid' τ σ rfl hnode hs_l' hs_r' with
          h0 | ⟨htp, mid₁', mid₂', heq_m', hweq⟩
        · refine Or.inl (hswap.trans ?_)
          have heq₃ : τ' :: τ :: mid' ++ [σ] = [τ'] ++ (τ :: mid' ++ [σ]) ++ [] := by simp
          rw [heq₃]
          exact wequiv_zero_of_subword [τ'] (τ :: mid' ++ [σ]) [] h0
        · refine Or.inr ⟨htp, τ' :: mid₁', mid₂', by simp [heq_m'], hswap.trans ?_⟩
          have heq₃ : τ' :: τ :: mid' ++ [σ] = [τ'] ++ (τ :: mid' ++ [σ]) ++ [] := by simp
          have heq₄ : (τ' :: mid₁') ++ [τ, σ] ++ mid₂' =
              [τ'] ++ (mid₁' ++ [τ, σ] ++ mid₂') ++ [] := by simp
          rw [heq₃, heq₄]
          exact wequiv_ofList_congr_mid [τ'] (τ :: mid' ++ [σ])
            (mid₁' ++ [τ, σ] ++ mid₂') [] hweq
      · by_cases hord_ττ' : OrderRel T τ τ'
        · cases mid' using List.reverseRecOn with
          | nil =>
            by_cases hind' : Indep T τ' σ
            · have hswap : Wequiv T (listW (τ :: [τ'] ++ [σ])) (listW [τ, σ, τ']) := by
                have heq₁ : τ :: [τ'] ++ [σ] = [τ] ++ [τ', σ] ++ [] := by simp
                have heq₂ : [τ, σ, τ'] = [τ] ++ [σ, τ'] ++ [] := by simp
                rw [heq₁, heq₂]
                exact wequiv_ofList_congr_mid [τ] [τ', σ] [σ, τ'] [] (Wequiv.swap hind')
              by_cases htp : τ.outType = σ.inType
              · exact Or.inr ⟨htp, [], [τ'], rfl, by simpa using hswap⟩
              · refine Or.inl (hswap.trans ?_)
                exact wequiv_zero_of_subword [] [τ, σ] [τ'] (Wequiv.break_same hnode htp)
            · by_cases hord_τ'σ : OrderRel T τ' σ
              · exfalso
                rcases transGen_orderRel_dir
                    ((Relation.TransGen.single hord_ττ').tail hord_τ'σ) with
                  ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ <;> exact T.lt_irrefl _ (hnode ▸ hlt)
              · left
                have heq₁ : τ :: [τ'] ++ [σ] = [τ] ++ [τ', σ] ++ [] := by simp
                rw [heq₁]
                exact wequiv_zero_of_subword [τ] [τ', σ] []
                  (Wequiv.break_diff (hnode ▸ hτ_ne_τ'.symm) hord_τ'σ hind')
          | append_singleton mid'' σ' =>
            have hσ'_ne_σ : σ'.node ≠ σ.node := by
              have hs : Simple (FreeMonoid.ofList ((τ' :: mid'' ++ [σ']) ++ [σ])) := by
                simpa using hs_right
              exact Simple.disjoint_nodes_of_append hs (by simp) (by simp)
            by_cases hind' : Indep T σ' σ
            · have hswap : Wequiv T (listW (τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ]))
                  (listW ((τ :: (τ' :: mid'') ++ [σ]) ++ [σ'])) := by
                have heq₁ : τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ] =
                    (τ :: τ' :: mid'') ++ [σ', σ] ++ [] := by simp [List.append_assoc]
                have heq₂ : (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] =
                    (τ :: τ' :: mid'') ++ [σ, σ'] ++ [] := by simp [List.append_assoc]
                rw [heq₁, heq₂]
                exact wequiv_ofList_congr_mid (τ :: τ' :: mid'') [σ', σ] [σ, σ'] []
                  (Wequiv.swap hind')
              have hs_l' : Simple (FreeMonoid.ofList (τ :: τ' :: mid'')) :=
                Simple.sublist (by simp) hs_left
              have hs_r' : Simple (FreeMonoid.ofList ((τ' :: mid'') ++ [σ])) :=
                Simple.sublist (by simp) hs_right
              have hlen_lt : (τ' :: mid'').length < k := by
                simp only [List.length_cons, List.length_append] at hlen ⊢
                omega
              rcases ih (τ' :: mid'').length hlen_lt (τ' :: mid'') τ σ rfl
                hnode hs_l' hs_r' with h0 | ⟨htp, mid₁', mid₂', heq_m, hweq⟩
              · refine Or.inl (hswap.trans ?_)
                have heq₃ : (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] =
                    [] ++ (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] := by simp
                rw [heq₃]
                exact wequiv_zero_of_subword [] (τ :: (τ' :: mid'') ++ [σ]) [σ'] h0
              · refine Or.inr ⟨htp, mid₁', mid₂' ++ [σ'],
                  by rw [← List.cons_append, heq_m, List.append_assoc], hswap.trans ?_⟩
                have heq₃ : (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] =
                    [] ++ (τ :: (τ' :: mid'') ++ [σ]) ++ [σ'] := by simp
                have heq₄ : mid₁' ++ [τ, σ] ++ (mid₂' ++ [σ']) =
                    [] ++ (mid₁' ++ [τ, σ] ++ mid₂') ++ [σ'] := by simp [List.append_assoc]
                rw [heq₃, heq₄]
                exact wequiv_ofList_congr_mid [] (τ :: (τ' :: mid'') ++ [σ])
                  (mid₁' ++ [τ, σ] ++ mid₂') [σ'] hweq
            · by_cases hord_σ'σ : OrderRel T σ' σ
              · left
                have h0_r := wequiv_zero_of_orderRel_neighbors_same_node hnode
                  (List.mem_cons_self ..) (by simp) hord_ττ' hord_σ'σ hs_right
                have heq₃ : τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ] =
                    [τ] ++ ((τ' :: (mid'' ++ [σ'])) ++ [σ]) ++ [] := by simp [List.append_assoc]
                rw [heq₃]
                exact wequiv_zero_of_subword [τ] ((τ' :: (mid'' ++ [σ'])) ++ [σ]) [] h0_r
              · left
                have heq₁ : τ :: (τ' :: (mid'' ++ [σ'])) ++ [σ] =
                    (τ :: τ' :: mid'') ++ [σ', σ] ++ [] := by simp [List.append_assoc]
                rw [heq₁]
                exact wequiv_zero_of_subword (τ :: τ' :: mid'') [σ', σ] []
                  (Wequiv.break_diff hσ'_ne_σ hord_σ'σ hind')
        · left
          have heq₁ : τ :: (τ' :: mid') ++ [σ] = [] ++ [τ, τ'] ++ (mid' ++ [σ]) := by simp
          rw [heq₁]
          exact wequiv_zero_of_subword [] [τ, τ'] (mid' ++ [σ])
            (Wequiv.break_diff hτ_ne_τ' hord_ττ' hind)

/-- Theorem ``: every command sequence `α` either rewrites to `0` (`α ≡ʷ 0`)
or simplifies/contracts (`α ≤ʷ α'`) to a simple sequence `α'`. -/
theorem exists_simple_wxle {T : NodeStructure N} (α : CommandSeq N D F E) :
    Wequiv T (↑α : CommandWord N D F E) 0 ∨
      ∃ α' : CommandSeq N D F E, Simple α' ∧
        Wxle T (↑α : CommandWord N D F E) (↑α' : CommandWord N D F E) := by
  suffices hmain : ∀ (n : ℕ) (α : CommandSeq N D F E), α.toList.length = n →
      Wequiv T (wordOf α) 0 ∨
        ∃ α' : CommandSeq N D F E, Simple α' ∧ Wxle T (wordOf α) (wordOf α') from
    hmain α.toList.length α rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hlen
    by_cases hsim : Simple α
    · exact Or.inr ⟨α, hsim, Wxle.refl T _⟩
    · have hnsim_l : ¬ Simple (FreeMonoid.ofList α.toList) := by simpa using hsim
      obtain ⟨pre, mid, post, τ, σ, heq, hnode, hs_l, hs_r⟩ := exists_first_dup_node hnsim_l
      have hα_eq : α = FreeMonoid.ofList (pre ++ (τ :: mid ++ [σ]) ++ post) :=
        freeMonoid_eq_of_toList_eq (by simpa [List.append_assoc] using heq)
      have hs_mid_l : Simple (FreeMonoid.ofList (τ :: mid)) := by
        simpa using Simple.of_append_right hs_l
      rcases simplify_same_node_segment mid.length mid τ σ rfl hnode hs_mid_l hs_r with
        h0 | ⟨htp, mid₁, mid₂, hmid_eq, hweq⟩
      · exact Or.inl (hα_eq ▸ wequiv_zero_of_subword pre (τ :: mid ++ [σ]) post h0)
      · let α₁ : CommandSeq N D F E :=
          FreeMonoid.ofList (pre ++ (mid₁ ++ [τ, σ] ++ mid₂) ++ post)
        let ω : Command N D F E := ⟨τ.node, τ.inType, σ.outVal⟩
        let α₂ : CommandSeq N D F E :=
          FreeMonoid.ofList (pre ++ (mid₁ ++ [ω] ++ mid₂) ++ post)
        have hweq₁ : Wequiv T (wordOf α) (wordOf α₁) :=
          hα_eq ▸ wequiv_ofList_congr_mid pre (τ :: mid ++ [σ])
            (mid₁ ++ [τ, σ] ++ mid₂) post hweq
        by_cases hz₁ : Wequiv T (wordOf α₁) 0
        · exact Or.inl (hweq₁.trans hz₁)
        · have hwx₁ : Wxle T (wordOf α) (wordOf α₁) :=
            Wxle.of_wequiv_of_not_zero hweq₁ (fun hz ↦ hz₁ (hweq₁.symm.trans hz))
          have hwx₂ : Wxle T (wordOf α₁) (wordOf α₂) := by
            have ha1 : α₁ = FreeMonoid.ofList ((pre ++ mid₁) ++ [τ, σ] ++ (mid₂ ++ post)) :=
              freeMonoid_eq_of_toList_eq (by simp [α₁, List.append_assoc])
            have ha2 : α₂ = FreeMonoid.ofList ((pre ++ mid₁) ++ [ω] ++ (mid₂ ++ post)) :=
              freeMonoid_eq_of_toList_eq (by simp [α₂, List.append_assoc])
            rw [ha1, ha2]
            exact wxle_ofList_congr_mid (pre ++ mid₁) [τ, σ] [ω] (mid₂ ++ post)
              (Wxle.contract hnode htp)
          have hlen₂ : α₂.toList.length < n := by
            simp only [heq, hmid_eq, α₂, List.length_append, List.length_cons,
              List.length_nil] at hlen ⊢
            omega
          rcases ih α₂.toList.length hlen₂ α₂ rfl with hz₂ | ⟨α', hsim', hwx₃⟩
          · left
            have hz₂' : Wequiv T (listW ((pre ++ mid₁) ++ [ω] ++ (mid₂ ++ post))) 0 := by
              have ha2 : α₂ = FreeMonoid.ofList ((pre ++ mid₁) ++ [ω] ++ (mid₂ ++ post)) :=
                freeMonoid_eq_of_toList_eq (by simp [α₂, List.append_assoc])
              rwa [ha2] at hz₂
            have hz₁' : Wequiv T (wordOf α₁) 0 := by
              have ha1 : α₁ = FreeMonoid.ofList ((pre ++ mid₁) ++ [τ, σ] ++ (mid₂ ++ post)) :=
                freeMonoid_eq_of_toList_eq (by simp [α₁, List.append_assoc])
              rw [ha1]; exact wequiv_zero_of_contract_pair hnode htp hz₂'
            exact absurd hz₁' hz₁
          · exact Or.inr ⟨α', hsim', (hwx₁.trans hwx₂).trans hwx₃⟩

end RewritingTheorem

end

end Papers.arxiv_2110_06313
