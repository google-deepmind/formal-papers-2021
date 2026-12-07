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

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Command Pair Rules, Syntactic Rewriting, and Functional Completeness

This module formalizes Section 4 (``) of *Algebra of Data Reconciliation*
(`arXiv:2110.06313v3`), covering:
1. **Command pairs on the same node**: Proposition `` characterizing when
   two commands on a common node contract (`⊑`) or break (`≡ 0`).
2. **Ordering (`OrderRel`) and independence (`Indep`)**: binary relations `σ ≪ τ` and `σ ∥ τ` on
   commands at distinct nodes, acyclicity of `≪`, Proposition ``,
   Proposition ``, and Proposition ``.
3. **Syntactic rewriting (`Wxle`, `Wequiv`)**: single-step rewriting `EqStep` and `ExtStep`,
   reflexive-transitive / symmetric closures `Wequiv` (`≡ʷ`) and `Wxle` (`≤ʷ`), semantic soundness,
   congruence under concatenation, and Proposition ``.
4. **Functional completeness**: Theorem `` constructing a duplicate-free
   command sequence transforming `Φ₀` into `Φ₁` whenever `Φ₀` and `Φ₁` differ on finitely many
   nodes.

## Main declarations

* `command_pairs_same_node_extends`, `command_pairs_same_node_zero`,
  `command_pairs_same_node_nonBreaking`, `command_pairs_1`.
* `OrderRel`, `Indep`, `OrderRel.no_cycle`, `command_pairs_2_indep`, `command_pairs_2_not_indep`,
  `remark_R1`, `prop_rules_same_node`, `prop_rules_diff_nodes`.
* `EqStep`, `ExtStep`, `Wequiv`, `Wxle`, `Wequiv.semEquiv`, `Wxle.semExtends`,
  `remark_R1_rewrite`.
* `diffCommandsList`, `functional_completeness`.

## Source correspondence

* Proposition ``: `command_pairs_same_node_extends`,
  `command_pairs_same_node_zero`, `command_pairs_same_node_nonBreaking`, `command_pairs_1`.
* Section 4 definitions (`≪`, `∥`): `OrderRel`, `Indep`, `OrderRel.no_cycle`.
* Proposition ``: `command_pairs_2_indep`, `command_pairs_2_not_indep`.
* Proposition ``: `remark_R1`.
* Proposition ``: `prop_rules_same_node`, `prop_rules_diff_nodes`.
* Section 4.1 (`≤ʷ`, `≡ʷ`) and Proposition ``: `EqStep`, `ExtStep`, `Wequiv`,
  `Wxle`, `remark_R1_rewrite`.
* Theorem ``: `functional_completeness`.

## Formalization Notes

Proposition `` states "exactly one of (a) `στ ⊑ ω` or (b) `στ ≡ ε` holds",
whereas `ε ⊑ ω` holds vacuously whenever `στ ≡ ε`; the underlying type dichotomy
`σ.outType = τ.inType ∨ σ.outType ≠ τ.inType` is strict, and when `σ.outType = τ.inType` and `σ`
executes on some filesystem (which holds for every command under `[Nonempty D] [Nonempty F]
[Nonempty E]`), `στ` is non-breaking (`¬ SemEquiv T (↑(of σ * of τ)) 0`).
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section WitnessHelpers

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Singleton command word `↑(FreeMonoid.of σ)` in `CommandWord N D F E`. -/
abbrev singleW (σ : Command N D F E) : CommandWord N D F E :=
  ((FreeMonoid.of σ : CommandSeq N D F E) : CommandWord N D F E)

/-- Two-command word `↑(FreeMonoid.of σ * FreeMonoid.of τ)` in `CommandWord N D F E`. -/
abbrev pairW (σ τ : Command N D F E) : CommandWord N D F E :=
  ((FreeMonoid.of σ * FreeMonoid.of τ : CommandSeq N D F E) : CommandWord N D F E)

private theorem evalWord_coe_of (T : NodeStructure N) (σ : Command N D F E)
    (Φ : Filesystem T D F E) :
    evalWord T (singleW σ) Φ = σ.apply T Φ := by
  rw [evalWord_coe, evalSeq_of]

private theorem evalWord_coe_pair (T : NodeStructure N) (σ τ : Command N D F E)
    (Φ : Filesystem T D F E) :
    evalWord T (pairW σ τ) Φ = (σ.apply T Φ).bind (τ.apply T) := by
  rw [evalWord_coe, evalSeq_of_mul]
  cases σ.apply T Φ <;> simp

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

private noncomputable def mkSingleFsFn (T : NodeStructure N) (n : N) (v : FsValue D F E)
    (d₀ : D) (e₀ : E) (k : N) : FsValue D F E := by
  classical
  exact if T.lt k n then .dir d₀ else if k = n then v else .empty e₀

private noncomputable def mkSingleFs (T : NodeStructure N) (n : N) (v : FsValue D F E)
    (d₀ : D) (e₀ : E) : Filesystem T D F E where
  toFun := mkSingleFsFn T n v d₀ e₀
  isTree := by
    classical
    refine NodeStructure.IsTree.of_finite_le_support (fun m p hmp hm ↦ ?_) {n} fun x hx ↦ ?_
    · dsimp [mkSingleFsFn] at hm ⊢
      have hpm : T.lt p m := T.lt_of_parent hmp
      split_ifs at hm with hmn hmen
      · simp [T.lt_trans hpm hmn]
      · subst hmen; simp [hpm]
      · exact absurd rfl hm
    · refine ⟨n, Finset.mem_singleton_self n, ?_⟩
      dsimp [mkSingleFsFn] at hx
      split_ifs at hx with hxn hxeq
      · exact T.le_of_lt hxn
      · exact hxeq ▸ T.le_refl n
      · exact absurd rfl hx

private theorem mkSingleFs_lt {T : NodeStructure N} {n k : N} (h : T.lt k n) (v : FsValue D F E)
    (d₀ : D) (e₀ : E) : mkSingleFs T n v d₀ e₀ k = .dir d₀ := by
  change mkSingleFsFn T n v d₀ e₀ k = .dir d₀; unfold mkSingleFsFn; simp [h]

private theorem mkSingleFs_self (T : NodeStructure N) (n : N) (v : FsValue D F E)
    (d₀ : D) (e₀ : E) : mkSingleFs T n v d₀ e₀ n = v := by
  change mkSingleFsFn T n v d₀ e₀ n = v; unfold mkSingleFsFn; simp [T.lt_irrefl n]

private theorem mkSingleFs_other {T : NodeStructure N} {n k : N} (h1 : ¬ T.lt k n) (h2 : k ≠ n)
    (v : FsValue D F E) (d₀ : D) (e₀ : E) : mkSingleFs T n v d₀ e₀ k = .empty e₀ := by
  change mkSingleFsFn T n v d₀ e₀ k = .empty e₀; unfold mkSingleFsFn; simp [h1, h2]

private noncomputable def mkIncompFsFn (T : NodeStructure N) (a b : N) (va vb : FsValue D F E)
    (d₀ : D) (e₀ : E) (k : N) : FsValue D F E := by
  classical
  exact if T.lt k a ∨ T.lt k b then .dir d₀
    else if k = a then va else if k = b then vb else .empty e₀

private noncomputable def mkIncompFs {T : NodeStructure N} {a b : N} (_hab : T.IndepNodes a b)
    (va vb : FsValue D F E) (d₀ : D) (e₀ : E) : Filesystem T D F E where
  toFun := mkIncompFsFn T a b va vb d₀ e₀
  isTree := by
    classical
    refine NodeStructure.IsTree.of_finite_le_support (fun m p hmp hm ↦ ?_) {a, b} fun x hx ↦ ?_
    · dsimp [mkIncompFsFn] at hm ⊢
      have hpm : T.lt p m := T.lt_of_parent hmp
      split_ifs at hm with hlt hma hmb
      · rcases hlt with hma | hmb
        · simp [show T.lt p a ∨ T.lt p b from Or.inl (T.lt_trans hpm hma)]
        · simp [show T.lt p a ∨ T.lt p b from Or.inr (T.lt_trans hpm hmb)]
      · subst hma; simp [show T.lt p m ∨ T.lt p b from Or.inl hpm]
      · subst hmb; simp [show T.lt p a ∨ T.lt p m from Or.inr hpm]
      · exact absurd rfl hm
    · dsimp [mkIncompFsFn] at hx
      split_ifs at hx with hlt hxa hxb
      · rcases hlt with hxa | hxb
        · exact ⟨a, by simp, T.le_of_lt hxa⟩
        · exact ⟨b, by simp, T.le_of_lt hxb⟩
      · exact ⟨a, by simp, hxa ▸ T.le_refl a⟩
      · exact ⟨b, by simp, hxb ▸ T.le_refl b⟩
      · exact absurd rfl hx

private theorem mkIncompFs_left {T : NodeStructure N} {a b : N} (hab : T.IndepNodes a b)
    (va vb : FsValue D F E) (d₀ : D) (e₀ : E) : mkIncompFs hab va vb d₀ e₀ a = va := by
  have hnlt : ¬ T.lt a b := fun h ↦ (T.indepNodes_iff.mp hab).1 (T.le_of_lt h)
  change mkIncompFsFn T a b va vb d₀ e₀ a = va; unfold mkIncompFsFn; simp [T.lt_irrefl a, hnlt]

private theorem mkIncompFs_right {T : NodeStructure N} {a b : N} (hab : T.IndepNodes a b)
    (va vb : FsValue D F E) (d₀ : D) (e₀ : E) : mkIncompFs hab va vb d₀ e₀ b = vb := by
  obtain ⟨hn1, hn2⟩ := T.indepNodes_iff.mp hab
  have hne : b ≠ a := fun h ↦ hn1 (h ▸ T.le_refl b)
  have hnlt : ¬ T.lt b a := fun h ↦ hn2 (T.le_of_lt h)
  change mkIncompFsFn T a b va vb d₀ e₀ b = vb; unfold mkIncompFsFn
  simp [T.lt_irrefl b, hnlt, hne]

private theorem mkIncompFs_lt {T : NodeStructure N} {a b k : N} (hab : T.IndepNodes a b)
    (hk : T.lt k a ∨ T.lt k b) (va vb : FsValue D F E) (d₀ : D) (e₀ : E) :
    mkIncompFs hab va vb d₀ e₀ k = .dir d₀ := by
  change mkIncompFsFn T a b va vb d₀ e₀ k = .dir d₀; unfold mkIncompFsFn; simp [hk]

private theorem mkIncompFs_other {T : NodeStructure N} {a b k : N} (hab : T.IndepNodes a b)
    (hk : ¬ (T.lt k a ∨ T.lt k b)) (hka : k ≠ a) (hkb : k ≠ b)
    (va vb : FsValue D F E) (d₀ : D) (e₀ : E) : mkIncompFs hab va vb d₀ e₀ k = .empty e₀ := by
  change mkIncompFsFn T a b va vb d₀ e₀ k = .empty e₀; unfold mkIncompFsFn; simp [hk, hka, hkb]

private noncomputable def mkCompFsFn (T : NodeStructure N) (a b : N) (va vb : FsValue D F E)
    (activeMid : Prop) (d₀ : D) (e₀ : E) (k : N) : FsValue D F E := by
  classical
  exact if k = a then va else if k = b then vb else if T.lt k a then .dir d₀
    else if activeMid ∧ T.lt k b then .dir d₀ else .empty e₀

private noncomputable def mkCompFs {T : NodeStructure N} {a b : N} (hab : T.lt a b)
    (va vb : FsValue D F E) (activeMid : Prop)
    (hvb : vb.tp ≠ .empty → activeMid) (hva : activeMid → va.tp = .dir) (d₀ : D) (e₀ : E) :
    Filesystem T D F E where
  toFun := mkCompFsFn T a b va vb activeMid d₀ e₀
  isTree := by
    classical
    refine NodeStructure.IsTree.of_finite_le_support (fun m p hmp hm ↦ ?_) {a, b} fun x hx ↦ ?_
    · dsimp [mkCompFsFn] at hm ⊢
      have hpm : T.lt p m := T.lt_of_parent hmp
      split_ifs at hm with hma hmb hm_lt_a hm_mid
      · subst hma
        simp [show p ≠ m from fun h ↦ T.lt_irrefl m (h ▸ hpm),
          show p ≠ b from fun h ↦ T.lt_asymm hab (h ▸ hpm), hpm]
      · subst hmb
        have hact : activeMid := hvb hm
        have hpb : p ≠ m := fun h ↦ T.lt_irrefl m (h ▸ hpm)
        by_cases hpa : p = a
        · subst hpa; simp [hva hact]
        · by_cases hplt_a : T.lt p a <;> simp [hpa, hpb, hplt_a, hact, hpm]
      · have hpa_lt : T.lt p a := T.lt_trans hpm hm_lt_a
        have hpb : p ≠ b := by rintro rfl; exact T.lt_irrefl p (T.lt_trans hpa_lt hab)
        simp [show p ≠ a from fun h ↦ T.lt_irrefl a (h ▸ hpa_lt), hpb, hpa_lt]
      · obtain ⟨hact, hm_lt_b⟩ := hm_mid
        have hpb_lt : T.lt p b := T.lt_trans hpm hm_lt_b
        have hpb : p ≠ b := fun h ↦ T.lt_irrefl b (h ▸ hpb_lt)
        by_cases hpa : p = a
        · subst hpa; simp [hva hact]
        · by_cases hplt_a : T.lt p a <;> simp [hpa, hpb, hplt_a, hact, hpb_lt]
      · exact absurd rfl hm
    · dsimp [mkCompFsFn] at hx
      split_ifs at hx with hxa hxb hx_lt_a hx_mid
      · exact ⟨a, by simp, hxa ▸ T.le_refl a⟩
      · exact ⟨b, by simp, hxb ▸ T.le_refl b⟩
      · exact ⟨a, by simp, T.le_of_lt hx_lt_a⟩
      · exact ⟨b, by simp, T.le_of_lt hx_mid.2⟩
      · exact absurd rfl hx

private theorem mkCompFs_anc {T : NodeStructure N} {a b : N} (hab : T.lt a b)
    (va vb : FsValue D F E) (act : Prop) (hvb : vb.tp ≠ .empty → act) (hva : act → va.tp = .dir)
    (d₀ : D) (e₀ : E) : mkCompFs hab va vb act hvb hva d₀ e₀ a = va := by
  change mkCompFsFn T a b va vb act d₀ e₀ a = va; unfold mkCompFsFn; simp

private theorem mkCompFs_desc {T : NodeStructure N} {a b : N} (hab : T.lt a b)
    (va vb : FsValue D F E) (act : Prop) (hvb : vb.tp ≠ .empty → act) (hva : act → va.tp = .dir)
    (d₀ : D) (e₀ : E) : mkCompFs hab va vb act hvb hva d₀ e₀ b = vb := by
  change mkCompFsFn T a b va vb act d₀ e₀ b = vb; unfold mkCompFsFn
  simp [show b ≠ a from fun h ↦ T.lt_irrefl a (h ▸ hab)]

private theorem mkCompFs_lt_anc {T : NodeStructure N} {a b k : N} (hab : T.lt a b)
    (hka : T.lt k a) (va vb : FsValue D F E) (act : Prop) (hvb : vb.tp ≠ .empty → act)
    (hva : act → va.tp = .dir) (d₀ : D) (e₀ : E) :
    mkCompFs hab va vb act hvb hva d₀ e₀ k = .dir d₀ := by
  have hne_b : k ≠ b := by rintro rfl; exact T.lt_irrefl k (T.lt_trans hka hab)
  change mkCompFsFn T a b va vb act d₀ e₀ k = .dir d₀; unfold mkCompFsFn
  simp [show k ≠ a from fun h ↦ T.lt_irrefl a (h ▸ hka), hne_b, hka]

private theorem mkCompFs_parent_desc_dir {T : NodeStructure N} {a b p : N} (hab : T.lt a b)
    (hp : T.parent b = some p) {va vb : FsValue D F E} {act : Prop}
    (hvb : vb.tp ≠ .empty → act) (hva : act → va.tp = .dir) (hact : act) (d₀ : D) (e₀ : E) :
    (mkCompFs hab va vb act hvb hva d₀ e₀ p).tp = .dir := by
  have hpb : T.lt p b := T.lt_of_parent hp
  have hne_b : p ≠ b := fun h ↦ T.lt_irrefl b (h ▸ hpb)
  by_cases hpa : p = a
  · subst hpa; rw [mkCompFs_anc]; exact hva hact
  · change (mkCompFsFn T a b va vb act d₀ e₀ p).tp = .dir; unfold mkCompFsFn
    by_cases hplt_a : T.lt p a <;> simp [hpa, hne_b, hplt_a, hact, hpb]

private theorem mkCompFs_child_desc_empty {T : NodeStructure N} {a b c : N} (hab : T.lt a b)
    (hc : T.parent c = some b) (va vb : FsValue D F E) (act : Prop)
    (hvb : vb.tp ≠ .empty → act) (hva : act → va.tp = .dir) (d₀ : D) (e₀ : E) :
    (mkCompFs hab va vb act hvb hva d₀ e₀ c).tp = .empty := by
  have hbc : T.lt b c := T.lt_of_parent hc
  have hca : c ≠ a := by rintro rfl; exact T.lt_irrefl c (T.lt_trans hab hbc)
  change (mkCompFsFn T a b va vb act d₀ e₀ c).tp = .empty; unfold mkCompFsFn
  simp [hca, show c ≠ b from fun h ↦ T.lt_irrefl b (h ▸ hbc),
    show ¬ T.lt c a from fun h ↦ T.lt_irrefl a (T.lt_trans (T.lt_trans hab hbc) h),
    show ¬ T.lt c b from fun h ↦ T.lt_irrefl b (T.lt_trans hbc h)]

private theorem mkCompFs_child_anc_empty {T : NodeStructure N} {a b c : N} (hab : T.lt a b)
    (hc : T.parent c = some a) {va vb : FsValue D F E} {act : Prop}
    (hvb : vb.tp ≠ .empty → act) (hva : act → va.tp = .dir) (hnact : ¬ act) (d₀ : D) (e₀ : E) :
    (mkCompFs hab va vb act hvb hva d₀ e₀ c).tp = .empty := by
  have hac : T.lt a c := T.lt_of_parent hc
  have hvbe : vb.tp = .empty := by by_contra hne; exact hnact (hvb hne)
  by_cases hcb : c = b
  · subst hcb; rw [mkCompFs_desc]; exact hvbe
  · change (mkCompFsFn T a b va vb act d₀ e₀ c).tp = .empty; unfold mkCompFsFn
    simp [show c ≠ a from fun h ↦ T.lt_irrefl a (h ▸ hac), hcb,
      show ¬ T.lt c a from fun h ↦ T.lt_irrefl a (T.lt_trans hac h), hnact]

end WitnessHelpers

section SameNodePairs

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Proposition ``, contraction rule: any two commands on the same node
satisfy `στ ⊑ ⟨σ.node, σ.inType, τ.outVal⟩`. -/
theorem command_pairs_same_node_extends (T : NodeStructure N) {σ τ : Command N D F E}
    (hnode : σ.node = τ.node) :
    SemExtends T (pairW σ τ) (singleW ⟨σ.node, σ.inType, τ.outVal⟩) := by
  classical
  rw [semExtends_def]
  intro Φ hne
  rw [evalWord_coe_pair] at hne ⊢
  rw [evalWord_coe_of]
  cases hσ : σ.apply T Φ with
  | none => rw [hσ] at hne; exact absurd rfl hne
  | some ψ =>
    rw [hσ, Option.bind_some] at hne
    simp only [Option.bind_some]
    obtain ⟨Φ', hτ⟩ := Option.ne_none_iff_exists'.mp hne
    rw [hτ]; symm; rw [Command.apply_eq_some_iff]
    obtain ⟨hΦ_in, _, _, hψ_other⟩ := Command.apply_eq_some_iff.mp hσ
    obtain ⟨_, hΦ'_tree, hΦ'_self, hΦ'_other⟩ := Command.apply_eq_some_iff.mp hτ
    have hupd_eq : Function.update Φ σ.node τ.outVal = Function.update ψ τ.node τ.outVal := by
      ext m
      by_cases hm : m = σ.node
      · subst hm; simp [hnode, Function.update_self]
      · have hm' : m ≠ τ.node := fun h ↦ hm (h.trans hnode.symm)
        simp [Function.update_of_ne hm, Function.update_of_ne hm', hψ_other m hm]
    refine ⟨hΦ_in, by dsimp; rw [hupd_eq]; exact hΦ'_tree, by dsimp; rw [hnode]; exact hΦ'_self, ?_⟩
    intro m hm; dsimp at hm
    have hm' : m ≠ τ.node := fun h ↦ hm (h.trans hnode.symm)
    rw [hΦ'_other m hm', hψ_other m hm]

/-- Proposition ``, case `σ.outType ≠ τ.inType`: two commands on the same
node with mismatched intermediate type break every filesystem (`στ ≡ 0`). -/
theorem command_pairs_same_node_zero (T : NodeStructure N) {σ τ : Command N D F E}
    (hnode : σ.node = τ.node) (htp : σ.outType ≠ τ.inType) :
    SemEquiv T (pairW σ τ) 0 := by
  rw [semEquiv_def]
  intro Φ
  rw [evalWord_coe_pair, evalWord_zero]
  cases hσ : σ.apply T Φ with
  | none => rfl
  | some ψ =>
    simp only [Option.bind_some]
    rw [Command.apply_eq_none_iff]
    rintro ⟨hψ_in, -⟩
    rw [← hnode, Command.apply_val_self hσ, ← Command.outType_def] at hψ_in
    exact htp hψ_in

/-- When `σ.node = τ.node`, `σ.outType = τ.inType`, `[Nonempty D] [Nonempty E]`, and `σ.inType` is
inhabited, `στ` is non-breaking (`στ ≢ 0`). -/
theorem command_pairs_same_node_nonBreaking [Nonempty D] [Nonempty E] (T : NodeStructure N)
    {σ τ : Command N D F E} (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType)
    {v : FsValue D F E} (hv : v.tp = σ.inType) :
    NonBreaking T (pairW σ τ) := by
  classical
  rw [nonBreaking_iff]
  let Φ := mkSingleFs T σ.node v (Classical.arbitrary D) (Classical.arbitrary E)
  refine ⟨Φ, ?_⟩
  rw [evalWord_coe_pair]
  have hσ_ok : σ.apply T Φ ≠ none := by
    rw [Command.apply_ne_none_iff]
    refine ⟨by rw [mkSingleFs_self]; exact hv, (isTree_update_iff Φ _ _).mpr ⟨?_, ?_⟩⟩
    · intro _ p hp; rw [mkSingleFs_lt (T.lt_of_parent hp)]; rfl
    · intro _ c hc; have hlt := T.lt_of_parent hc
      rw [mkSingleFs_other (T.lt_asymm hlt) (fun h ↦ T.lt_irrefl _ (h ▸ hlt))]; rfl
  obtain ⟨ψ, hσ⟩ := Option.ne_none_iff_exists'.mp hσ_ok
  rw [hσ, Option.bind_some, Command.apply_ne_none_iff]
  obtain ⟨_, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp hσ
  refine ⟨by rw [← hnode, hψ_self, ← Command.outType_def]; exact htp,
    (isTree_update_iff ψ _ _).mpr ⟨?_, ?_⟩⟩
  · intro _ p hp; rw [← hnode] at hp; have hlt := T.lt_of_parent hp
    rw [hψ_other p (fun h ↦ T.lt_irrefl _ (h ▸ hlt)), mkSingleFs_lt hlt]; rfl
  · intro _ c hc; rw [← hnode] at hc; have hlt := T.lt_of_parent hc
    have hne : c ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt)
    rw [hψ_other c hne, mkSingleFs_other (T.lt_asymm hlt) hne]; rfl

/-- Proposition ``: for two commands `σ, τ` on the same node, either
`σ.outType = τ.inType` and `στ ⊑ ⟨σ.node, σ.inType, τ.outVal⟩` (non-breaking under
`[Nonempty D] [Nonempty F] [Nonempty E]`), or `σ.outType ≠ τ.inType` and `στ ≡ 0`. -/
theorem command_pairs_1 [Nonempty D] [Nonempty F] [Nonempty E] (T : NodeStructure N)
    {σ τ : Command N D F E} (hnode : σ.node = τ.node) :
    (σ.outType = τ.inType ∧
      (∃ ω : Command N D F E, ω.node = σ.node ∧ SemExtends T (pairW σ τ) (singleW ω)) ∧
      NonBreaking T (pairW σ τ)) ∨
    (σ.outType ≠ τ.inType ∧ SemEquiv T (pairW σ τ) 0) := by
  by_cases htp : σ.outType = τ.inType
  · obtain ⟨v, hv⟩ := exists_fsValue_of_tp (D := D) (F := F) (E := E) σ.inType
    exact Or.inl ⟨htp, ⟨⟨σ.node, σ.inType, τ.outVal⟩, rfl,
      command_pairs_same_node_extends T hnode⟩,
      command_pairs_same_node_nonBreaking T hnode htp hv⟩
  · exact Or.inr ⟨htp, command_pairs_same_node_zero T hnode htp⟩

end SameNodePairs

section OrderAndIndep

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Ordering relation `σ ≪ τ` on command pairs at consecutive nodes: either a down-command
`⟨n, D/F, E⟩ ≪ ⟨parent(n), D, F/E⟩` or an up-command `⟨parent(n), E/F, D⟩ ≪ ⟨n, E, F/D⟩`. -/
def OrderRel (T : NodeStructure N) (σ τ : Command N D F E) : Prop :=
  (T.parent σ.node = some τ.node ∧
    (σ.inType = .dir ∨ σ.inType = .file) ∧ σ.outType = .empty ∧
    τ.inType = .dir ∧ (τ.outType = .file ∨ τ.outType = .empty)) ∨
  (T.parent τ.node = some σ.node ∧
    (σ.inType = .empty ∨ σ.inType = .file) ∧ σ.outType = .dir ∧
    τ.inType = .empty ∧ (τ.outType = .file ∨ τ.outType = .dir))

theorem orderRel_def (T : NodeStructure N) (σ τ : Command N D F E) :
    OrderRel T σ τ =
      ((T.parent σ.node = some τ.node ∧
        (σ.inType = .dir ∨ σ.inType = .file) ∧ σ.outType = .empty ∧
        τ.inType = .dir ∧ (τ.outType = .file ∨ τ.outType = .empty)) ∨
      (T.parent τ.node = some σ.node ∧
        (σ.inType = .empty ∨ σ.inType = .file) ∧ σ.outType = .dir ∧
        τ.inType = .empty ∧ (τ.outType = .file ∨ τ.outType = .dir))) := by
  unfold OrderRel; rfl

@[simp]
theorem orderRel_iff {T : NodeStructure N} {σ τ : Command N D F E} :
    OrderRel T σ τ ↔
      (T.parent σ.node = some τ.node ∧
        (σ.inType = .dir ∨ σ.inType = .file) ∧ σ.outType = .empty ∧
        τ.inType = .dir ∧ (τ.outType = .file ∨ τ.outType = .empty)) ∨
      (T.parent τ.node = some σ.node ∧
        (σ.inType = .empty ∨ σ.inType = .file) ∧ σ.outType = .dir ∧
        τ.inType = .empty ∧ (τ.outType = .file ∨ τ.outType = .dir)) := by
  unfold OrderRel; rfl

theorem OrderRel.same_direction {T : NodeStructure N} {σ τ : Command N D F E}
    (h : OrderRel T σ τ) :
    (σ.IsDown ∧ τ.IsDown ∧ T.parent σ.node = some τ.node) ∨
      (σ.IsUp ∧ τ.IsUp ∧ T.parent τ.node = some σ.node) := by
  rcases h with ⟨hp, hσi, hσo, hτi, hτo⟩ | ⟨hp, hσi, hσo, hτi, hτo⟩
  · refine Or.inl ⟨?_, ?_, hp⟩
    · rw [Command.isDown_iff, hσo]; rcases hσi with h | h <;> rw [h] <;> decide
    · rw [Command.isDown_iff, hτi]; rcases hτo with h | h <;> rw [h] <;> decide
  · refine Or.inr ⟨?_, ?_, hp⟩
    · rw [Command.isUp_iff, hσo]; rcases hσi with h | h <;> rw [h] <;> decide
    · rw [Command.isUp_iff, hτi]; rcases hτo with h | h <;> rw [h] <;> decide

theorem OrderRel.isStructural_left {T : NodeStructure N} {σ τ : Command N D F E}
    (h : OrderRel T σ τ) : σ.IsStructural := by
  rw [Command.isStructural_iff_isUp_or_isDown]
  exact h.same_direction.elim (fun x ↦ Or.inr x.1) (fun x ↦ Or.inl x.1)

theorem OrderRel.isStructural_right {T : NodeStructure N} {σ τ : Command N D F E}
    (h : OrderRel T σ τ) : τ.IsStructural := by
  rw [Command.isStructural_iff_isUp_or_isDown]
  exact h.same_direction.elim (fun x ↦ Or.inr x.2.1) (fun x ↦ Or.inl x.2.1)

theorem OrderRel.ne_node {T : NodeStructure N} {σ τ : Command N D F E}
    (h : OrderRel T σ τ) : σ.node ≠ τ.node := by
  rcases h.same_direction with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
  · intro heq; have hlt : T.lt τ.node σ.node := T.lt_of_parent hp
    rw [heq] at hlt; exact T.lt_irrefl _ hlt
  · intro heq; have hlt : T.lt σ.node τ.node := T.lt_of_parent hp
    rw [heq] at hlt; exact T.lt_irrefl _ hlt

theorem OrderRel.irrefl {T : NodeStructure N} (σ : Command N D F E) : ¬ OrderRel T σ σ :=
  fun h ↦ h.ne_node rfl

private theorem transGen_orderRel_dir {T : NodeStructure N} {σ τ : Command N D F E}
    (h : Relation.TransGen (OrderRel T) σ τ) :
    (σ.IsDown ∧ τ.IsDown ∧ T.lt τ.node σ.node) ∨ (σ.IsUp ∧ τ.IsUp ∧ T.lt σ.node τ.node) := by
  induction h with
  | single h1 =>
    rcases h1.same_direction with ⟨hd1, hd2, hp⟩ | ⟨hu1, hu2, hp⟩
    · exact Or.inl ⟨hd1, hd2, T.lt_of_parent hp⟩
    · exact Or.inr ⟨hu1, hu2, T.lt_of_parent hp⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hd1, hdb, hlt1⟩ | ⟨hu1, hub, hlt1⟩
    · rcases hbc.same_direction with ⟨_, hdc, hp⟩ | ⟨hub', _, _⟩
      · exact Or.inl ⟨hd1, hdc, T.lt_trans (T.lt_of_parent hp) hlt1⟩
      · exact absurd ⟨hub', hdb⟩ (Command.not_isUp_and_isDown b)
    · rcases hbc.same_direction with ⟨hdb', _, _⟩ | ⟨_, huc, hp⟩
      · exact absurd ⟨hub, hdb'⟩ (Command.not_isUp_and_isDown b)
      · exact Or.inr ⟨hu1, huc, T.lt_trans hlt1 (T.lt_of_parent hp)⟩

/-- There are no `≪`-cycles (`OrderRel` is acyclic). -/
theorem OrderRel.no_cycle {T : NodeStructure N} (σ : Command N D F E) :
    ¬ Relation.TransGen (OrderRel T) σ σ := by
  intro h
  rcases transGen_orderRel_dir h with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ <;> exact T.lt_irrefl σ.node hlt

theorem OrderRel.asymm {T : NodeStructure N} {σ τ : Command N D F E}
    (h : OrderRel T σ τ) : ¬ OrderRel T τ σ :=
  fun h' ↦ OrderRel.no_cycle σ ((Relation.TransGen.single h).tail h')

/-- Symmetric independence relation `σ ∥ τ` on commands at distinct nodes. -/
def Indep (T : NodeStructure N) (σ τ : Command N D F E) : Prop :=
  σ.node ≠ τ.node ∧
    (T.IndepNodes σ.node τ.node ∨
      (T.lt σ.node τ.node ∧
        ((σ.inType = .dir ∧ σ.outType = .dir) ∨ (τ.inType = .empty ∧ τ.outType = .empty))) ∨
      (T.lt τ.node σ.node ∧
        ((τ.inType = .dir ∧ τ.outType = .dir) ∨ (σ.inType = .empty ∧ σ.outType = .empty))))

theorem indep_def (T : NodeStructure N) (σ τ : Command N D F E) :
    Indep T σ τ =
      (σ.node ≠ τ.node ∧
        (T.IndepNodes σ.node τ.node ∨
          (T.lt σ.node τ.node ∧
            ((σ.inType = .dir ∧ σ.outType = .dir) ∨
              (τ.inType = .empty ∧ τ.outType = .empty))) ∨
          (T.lt τ.node σ.node ∧
            ((τ.inType = .dir ∧ τ.outType = .dir) ∨
              (σ.inType = .empty ∧ σ.outType = .empty))))) := by
  unfold Indep; rfl

@[simp]
theorem indep_iff {T : NodeStructure N} {σ τ : Command N D F E} :
    Indep T σ τ ↔
      σ.node ≠ τ.node ∧
        (T.IndepNodes σ.node τ.node ∨
          (T.lt σ.node τ.node ∧
            ((σ.inType = .dir ∧ σ.outType = .dir) ∨
              (τ.inType = .empty ∧ τ.outType = .empty))) ∨
          (T.lt τ.node σ.node ∧
            ((τ.inType = .dir ∧ τ.outType = .dir) ∨
              (σ.inType = .empty ∧ σ.outType = .empty)))) := by
  unfold Indep; rfl

theorem Indep.ne_node {T : NodeStructure N} {σ τ : Command N D F E} (h : Indep T σ τ) :
    σ.node ≠ τ.node := h.1

theorem Indep.symm {T : NodeStructure N} {σ τ : Command N D F E} (h : Indep T σ τ) :
    Indep T τ σ := by
  obtain ⟨hne, hind | h1 | h2⟩ := h
  · exact ⟨hne.symm, Or.inl (T.indepNodes_symm hind)⟩
  · exact ⟨hne.symm, Or.inr (Or.inr h1)⟩
  · exact ⟨hne.symm, Or.inr (Or.inl h2)⟩

theorem not_indep_of_orderRel {T : NodeStructure N} {σ τ : Command N D F E}
    (h : OrderRel T σ τ) : ¬ Indep T σ τ := by
  intro hind
  have hstr_l : σ.inType ≠ σ.outType := Command.isStructural_iff.mp h.isStructural_left
  have hstr_r : τ.inType ≠ τ.outType := Command.isStructural_iff.mp h.isStructural_right
  rcases h.same_direction with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
  · have hlt : T.lt τ.node σ.node := T.lt_of_parent hp
    rcases hind.2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt)
    · exact T.lt_asymm hlt hlt'
    · exact hstr_r (h1.trans h2.symm)
    · exact hstr_l (h1.trans h2.symm)
  · have hlt : T.lt σ.node τ.node := T.lt_of_parent hp
    rcases hind.2 with hinc | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hlt', _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
    · exact hstr_l (h1.trans h2.symm)
    · exact hstr_r (h1.trans h2.symm)
    · exact T.lt_asymm hlt hlt'

private theorem indepNodes_or_lt_or_lt (T : NodeStructure N) {a b : N} (hne : a ≠ b) :
    T.IndepNodes a b ∨ T.lt a b ∨ T.lt b a := by
  by_cases hab : T.le a b
  · exact (T.le_iff_eq_or_lt.mp hab).elim (fun h ↦ absurd h hne) (Or.inr ∘ Or.inl)
  · by_cases hba : T.le b a
    · exact (T.le_iff_eq_or_lt.mp hba).elim (fun h ↦ absurd h.symm hne) (Or.inr ∘ Or.inr)
    · exact Or.inl (T.indepNodes_iff.mpr ⟨hab, hba⟩)

private theorem semEquiv_swap_of_indep {T : NodeStructure N} {σ τ : Command N D F E}
    (hind : Indep T σ τ) : SemEquiv T (pairW σ τ) (pairW τ σ) := by
  classical
  have wlog_dir : ∀ {α β : Command N D F E}, Indep T α β →
      SemExtends T (pairW α β) (pairW β α) := by
    intro α β hαβ
    rw [semExtends_def]
    intro Φ hne_eval
    rw [evalWord_coe_pair] at hne_eval ⊢
    rw [evalWord_coe_pair]
    have hne : α.node ≠ β.node := hαβ.ne_node
    cases hα : α.apply T Φ with
    | none => rw [hα] at hne_eval; exact absurd rfl hne_eval
    | some ψ₁ =>
      rw [hα, Option.bind_some] at hne_eval
      simp only [Option.bind_some]
      obtain ⟨Φ', hβ⟩ := Option.ne_none_iff_exists'.mp hne_eval
      rw [hβ]
      obtain ⟨hΦ_α, hψ₁_tree, hψ₁_self, hψ₁_other⟩ := Command.apply_eq_some_iff.mp hα
      obtain ⟨hψ₁_β, hΦ'_tree, hΦ'_self, hΦ'_other⟩ := Command.apply_eq_some_iff.mp hβ
      rw [isTree_update_iff] at hψ₁_tree hΦ'_tree
      have hΦ_β : (Φ β.node).tp = β.inType := by rw [← hψ₁_other β.node hne.symm]; exact hψ₁_β
      have hβ_tree : T.IsTree (Function.update Φ β.node β.outVal) := by
        rw [isTree_update_iff]
        refine ⟨fun hbo p hp ↦ ?_, fun hbd c hc ↦ ?_⟩
        · by_cases hpa : p = α.node
          · subst hpa
            have hlt : T.lt α.node β.node := T.lt_of_parent hp
            rcases hαβ.2 with hinc | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨hlt', _⟩
            · exact absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp hinc).1
            · rw [hΦ_α]; exact h1
            · rw [← Command.outType_def] at hbo; exact absurd h2 hbo
            · exact absurd hlt' (T.lt_asymm hlt)
          · have h1 := hΦ'_tree.1 hbo p hp; rwa [hψ₁_other p hpa] at h1
        · by_cases hca : c = α.node
          · subst hca
            have hlt : T.lt β.node α.node := T.lt_of_parent hc
            rcases hαβ.2 with hinc | ⟨hlt', _⟩ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · exact absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp hinc).2
            · exact absurd hlt' (T.lt_asymm hlt)
            · rw [← Command.outType_def] at hbd; exact absurd h2 hbd
            · rw [hΦ_α]; exact h1
          · have h1 := hΦ'_tree.2 hbd c hc; rwa [hψ₁_other c hca] at h1
      let ψ₂ : Filesystem T D F E := Φ.update β.node β.outVal hβ_tree
      have hβ_Φ : β.apply T Φ = some ψ₂ :=
        Command.apply_eq_some_iff.mpr ⟨hΦ_β, hβ_tree, by simp [ψ₂], fun m hm ↦ by simp [ψ₂, hm]⟩
      rw [hβ_Φ, Option.bind_some]; symm; rw [Command.apply_eq_some_iff]
      have hupd_eq : Function.update ψ₂ α.node α.outVal = Function.update ψ₁ β.node β.outVal := by
        ext m
        by_cases hma : m = α.node
        · subst hma; simp [Function.update_self, Function.update_of_ne hne, hψ₁_self]
        · by_cases hmb : m = β.node
          · subst hmb; simp [Function.update_of_ne hma, Function.update_self, ψ₂]
          · simp [Function.update_of_ne hma, ψ₂, hmb, hψ₁_other m hma]
      refine ⟨by simp [ψ₂, hne, hΦ_α], by dsimp; rw [hupd_eq, isTree_update_iff]; exact hΦ'_tree,
        by rw [hΦ'_other α.node hne, hψ₁_self], fun m hma ↦ ?_⟩
      by_cases hmb : m = β.node
      · subst hmb; simp [ψ₂, hΦ'_self]
      · rw [hΦ'_other m hmb, hψ₁_other m hma]; simp [ψ₂, hmb]
  exact (semEquiv_iff_semExtends T _ _).mpr ⟨wlog_dir hind, wlog_dir hind.symm⟩

private theorem nonBreaking_of_indep_of_vals [Nonempty D] [Nonempty E] {T : NodeStructure N}
    {σ τ : Command N D F E} (hind : Indep T σ τ)
    {vσ vτ : FsValue D F E} (hvσ : vσ.tp = σ.inType) (hvτ : vτ.tp = τ.inType) :
    NonBreaking T (pairW σ τ) := by
  classical
  let d₀ := Classical.arbitrary D
  let e₀ := Classical.arbitrary E
  have hne : σ.node ≠ τ.node := hind.ne_node
  have exec_comp : ∀ {α β : Command N D F E} (hlt : T.lt α.node β.node)
      (htypes : (α.inType = .dir ∧ α.outType = .dir) ∨ (β.inType = .empty ∧ β.outType = .empty))
      {va vb : FsValue D F E} (hva : va.tp = α.inType) (hvb : vb.tp = β.inType),
      NonBreaking T (pairW α β) := by
    intro α β hlt htypes va vb hva hvb
    rw [nonBreaking_iff]
    let act : Prop := α.inType = .dir ∧ α.outType = .dir
    have hne_ab : α.node ≠ β.node := fun h ↦ T.lt_irrefl α.node (h ▸ hlt)
    have hvb_act : vb.tp ≠ .empty → act := fun hbne ↦
      htypes.elim id fun ⟨hb, _⟩ ↦ absurd (hvb.trans hb) hbne
    have hva_act : act → va.tp = .dir := fun h1 ↦ hva.trans h1.1
    let Φ := mkCompFs hlt va vb act hvb_act hva_act d₀ e₀
    refine ⟨Φ, ?_⟩
    rw [evalWord_coe_pair]
    have hα_ok : α.apply T Φ ≠ none := by
      rw [Command.apply_ne_none_iff]
      refine ⟨by rw [mkCompFs_anc]; exact hva, (isTree_update_iff Φ _ _).mpr ⟨?_, ?_⟩⟩
      · intro _ p hp; rw [mkCompFs_lt_anc hlt (T.lt_of_parent hp)]; rfl
      · intro ha_ndir c hc; rw [← Command.outType_def] at ha_ndir
        exact mkCompFs_child_anc_empty hlt hc hvb_act hva_act (fun h1 ↦ ha_ndir h1.2) d₀ e₀
    obtain ⟨ψ, hα⟩ := Option.ne_none_iff_exists'.mp hα_ok
    rw [hα, Option.bind_some, Command.apply_ne_none_iff]
    obtain ⟨_, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp hα
    refine ⟨by rw [hψ_other β.node hne_ab.symm, mkCompFs_desc]; exact hvb,
      (isTree_update_iff ψ _ _).mpr ⟨?_, ?_⟩⟩
    · intro hb_ne p hp
      rw [← Command.outType_def] at hb_ne
      have hact : act := htypes.elim id fun ⟨_, hbo⟩ ↦ absurd hbo hb_ne
      by_cases hp_eq : p = α.node
      · subst hp_eq; rw [hψ_self, ← Command.outType_def]; exact hact.2
      · rw [hψ_other p hp_eq]; exact mkCompFs_parent_desc_dir hlt hp hvb_act hva_act hact d₀ e₀
    · intro _ c hc
      have hbc := T.lt_of_parent hc
      rw [hψ_other c (fun h ↦ T.lt_irrefl α.node (T.lt_trans hlt (h ▸ hbc)))]
      exact mkCompFs_child_desc_empty hlt hc va vb act hvb_act hva_act d₀ e₀
  rcases hind.2 with hinc | ⟨hlt, htypes⟩ | ⟨hlt, htypes⟩
  · rw [nonBreaking_iff]
    let Φ := mkIncompFs hinc vσ vτ d₀ e₀
    refine ⟨Φ, ?_⟩
    rw [evalWord_coe_pair]
    have hσ_ok : σ.apply T Φ ≠ none := by
      rw [Command.apply_ne_none_iff]
      refine ⟨by rw [mkIncompFs_left]; exact hvσ, (isTree_update_iff Φ _ _).mpr ⟨?_, ?_⟩⟩
      · intro _ p hp; rw [mkIncompFs_lt hinc (Or.inl (T.lt_of_parent hp))]; rfl
      · intro _ c hc
        have hsc := T.lt_of_parent hc
        have hnlt : ¬ (T.lt c σ.node ∨ T.lt c τ.node) := fun h ↦
          h.elim (T.lt_asymm hsc) fun h2 ↦
            (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (T.lt_trans hsc h2))
        rw [mkIncompFs_other hinc hnlt (fun h ↦ T.lt_irrefl _ (h ▸ hsc))
          (fun h ↦ (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (h ▸ hsc)))]; rfl
    obtain ⟨ψ, hσ⟩ := Option.ne_none_iff_exists'.mp hσ_ok
    rw [hσ, Option.bind_some, Command.apply_ne_none_iff]
    obtain ⟨_, _, _, hψ_other⟩ := Command.apply_eq_some_iff.mp hσ
    refine ⟨by rw [hψ_other τ.node hne.symm, mkIncompFs_right]; exact hvτ,
      (isTree_update_iff ψ _ _).mpr ⟨?_, ?_⟩⟩
    · intro _ p hp
      have hpt := T.lt_of_parent hp
      rw [hψ_other p (fun h ↦ (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (h ▸ hpt))),
        mkIncompFs_lt hinc (Or.inr hpt)]; rfl
    · intro _ c hc
      have htc := T.lt_of_parent hc
      have hcs : c ≠ σ.node := fun h ↦ (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (h ▸ htc))
      have hnlt : ¬ (T.lt c σ.node ∨ T.lt c τ.node) := fun h ↦
        h.elim (fun h1 ↦ (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (T.lt_trans htc h1)))
          (T.lt_asymm htc)
      rw [hψ_other c hcs, mkIncompFs_other hinc hnlt hcs (fun h ↦ T.lt_irrefl _ (h ▸ htc))]; rfl
  · exact exec_comp hlt htypes hvσ hvτ
  · have hnb_ts := exec_comp hlt htypes hvτ hvσ
    rw [nonBreaking_def] at hnb_ts ⊢
    exact fun h0 ↦ hnb_ts ((semEquiv_swap_of_indep hind).symm.trans h0)

private theorem orderRel_of_not_indep_of_nonBreaking {T : NodeStructure N}
    {σ τ : Command N D F E} (hne : σ.node ≠ τ.node) (hnind : ¬ Indep T σ τ)
    (hnb : NonBreaking T (pairW σ τ)) : OrderRel T σ τ := by
  classical
  obtain ⟨Φ, hΦ⟩ := (nonBreaking_iff T _).mp hnb
  rw [evalWord_coe_pair] at hΦ
  cases hσ : σ.apply T Φ with
  | none => rw [hσ] at hΦ; exact absurd rfl hΦ
  | some ψ =>
    rw [hσ, Option.bind_some] at hΦ
    obtain ⟨Φ', hτ⟩ := Option.ne_none_iff_exists'.mp hΦ
    obtain ⟨hΦ_σ, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp hσ
    obtain ⟨hψ_τ, hΦ'_tree, hΦ'_self, hΦ'_other⟩ := Command.apply_eq_some_iff.mp hτ
    have hΦ_τ : (Φ τ.node).tp = τ.inType := by rw [← hψ_other τ.node hne.symm]; exact hψ_τ
    rw [isTree_update_iff] at hΦ'_tree
    rcases indepNodes_or_lt_or_lt T hne with hinc | hlt | hlt
    · exact absurd ⟨hne, Or.inl hinc⟩ hnind
    · have hn_types : ¬ ((σ.inType = .dir ∧ σ.outType = .dir) ∨
          (τ.inType = .empty ∧ τ.outType = .empty)) :=
        fun ht ↦ hnind ⟨hne, Or.inr (Or.inl ⟨hlt, ht⟩)⟩
      have hτ_in_empty : τ.inType = .empty := by
        by_contra hτ_ne
        exact hn_types (Or.inl ⟨hΦ_σ ▸ Φ.isTree.tp_eq_dir_of_lt hlt (by rwa [hΦ_τ]),
          (Command.outType_def σ).trans (hψ_self ▸ ψ.isTree.tp_eq_dir_of_lt hlt (by rwa [hψ_τ]))⟩)
      have hτ_out_ne : τ.outType ≠ .empty := fun hτo ↦ hn_types (Or.inr ⟨hτ_in_empty, hτo⟩)
      have hσ_out_dir : σ.outType = .dir := by
        have h1 := Φ'.isTree.tp_eq_dir_of_lt hlt
          (by rw [hΦ'_self, ← Command.outType_def]; exact hτ_out_ne)
        rwa [hΦ'_other σ.node hne, hψ_self, ← Command.outType_def] at h1
      have hσ_in_ndir : σ.inType ≠ .dir := fun hσi ↦ hn_types (Or.inl ⟨hσi, hσ_out_dir⟩)
      have hpar : T.parent τ.node = some σ.node := by
        cases hp : T.parent τ.node with
        | none =>
          exact absurd ((T.isRoot_iff_minimal τ.node).mp (T.isRoot_iff.mpr hp) σ.node
            (T.le_of_lt hlt)) hne
        | some p =>
          congr 1; by_contra hps
          have hψp_dir := hΦ'_tree.1 (by rwa [← Command.outType_def]) p hp
          rw [hψ_other p hps] at hψp_dir
          rcases T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt hp) with rfl | hlt_sp
          · exact hps rfl
          · exact hσ_in_ndir (hΦ_σ.symm.trans
              (Φ.isTree.tp_eq_dir_of_lt hlt_sp (by rw [hψp_dir]; decide)))
      refine orderRel_iff.mpr (Or.inr ⟨hpar, ?_, hσ_out_dir, hτ_in_empty, ?_⟩)
      · cases h : σ.inType <;> simp_all
      · cases h : τ.outType <;> simp_all
    · have hn_types : ¬ ((τ.inType = .dir ∧ τ.outType = .dir) ∨
          (σ.inType = .empty ∧ σ.outType = .empty)) :=
        fun ht ↦ hnind ⟨hne, Or.inr (Or.inr ⟨hlt, ht⟩)⟩
      have hσ_out_empty : σ.outType = .empty := by
        by_contra hσo_ne
        have hτ_in_dir : τ.inType = .dir :=
          hψ_τ ▸ ψ.isTree.tp_eq_dir_of_lt hlt (by rwa [hψ_self, ← Command.outType_def])
        have hτ_out_dir : τ.outType = .dir := by
          rw [Command.outType_def, ← hΦ'_self]
          exact Φ'.isTree.tp_eq_dir_of_lt hlt
            (by rwa [hΦ'_other σ.node hne, hψ_self, ← Command.outType_def])
        exact hn_types (Or.inl ⟨hτ_in_dir, hτ_out_dir⟩)
      have hσ_in_ne : σ.inType ≠ .empty := fun hσi ↦ hn_types (Or.inr ⟨hσi, hσ_out_empty⟩)
      have hτ_in_dir : τ.inType = .dir := hΦ_τ ▸ Φ.isTree.tp_eq_dir_of_lt hlt (by rwa [hΦ_σ])
      have hτ_out_ndir : τ.outType ≠ .dir := fun hτo ↦ hn_types (Or.inl ⟨hτ_in_dir, hτo⟩)
      have hpar : T.parent σ.node = some τ.node := by
        obtain ⟨c, hpc, hcs⟩ := T.exists_child_le_of_lt hlt
        rcases T.le_iff_eq_or_lt.mp hcs with rfl | hlt_cs
        · exact hpc
        · have hΦc_dir := Φ.isTree.tp_eq_dir_of_lt hlt_cs (by rwa [hΦ_σ])
          have hψc_empty := hΦ'_tree.2 (by rwa [← Command.outType_def]) c hpc
          rw [hψ_other c (fun h ↦ T.lt_irrefl c (h ▸ hlt_cs)), hΦc_dir] at hψc_empty
          cases hψc_empty
      refine orderRel_iff.mpr (Or.inl ⟨hpar, ?_, hσ_out_empty, hτ_in_dir, ?_⟩)
      · cases h : σ.inType <;> simp_all
      · cases h : τ.outType <;> simp_all

private theorem nonBreaking_of_orderRel [Nonempty D] [Nonempty E]
    {T : NodeStructure N} {σ τ : Command N D F E} (hord : OrderRel T σ τ)
    (hvσ_ex : ∃ v : FsValue D F E, v.tp = σ.inType) :
    NonBreaking T (pairW σ τ) := by
  classical
  obtain ⟨vσ, hvσ⟩ := hvσ_ex
  rw [nonBreaking_iff]
  let d₀ := Classical.arbitrary D
  let e₀ := Classical.arbitrary E
  have hne : σ.node ≠ τ.node := hord.ne_node
  rcases orderRel_iff.mp hord with ⟨hp, _, hσo, hτi, _⟩ | ⟨hp, _, hσo, hτi, _⟩
  · have hlt : T.lt τ.node σ.node := T.lt_of_parent hp
    let vτ : FsValue D F E := .dir d₀
    have hvb_act : vσ.tp ≠ .empty → True := fun _ ↦ trivial
    have hva_act : True → vτ.tp = .dir := fun _ ↦ rfl
    let Φ := mkCompFs hlt vτ vσ True hvb_act hva_act d₀ e₀
    refine ⟨Φ, ?_⟩
    rw [evalWord_coe_pair]
    have hσ_ok : σ.apply T Φ ≠ none := by
      rw [Command.apply_ne_none_iff]
      refine ⟨by dsimp [Φ]; rw [mkCompFs_desc]; exact hvσ, (isTree_update_iff Φ _ _).mpr ⟨?_, ?_⟩⟩
      · exact fun _ p hps ↦ mkCompFs_parent_desc_dir hlt hps hvb_act hva_act trivial d₀ e₀
      · exact fun _ c hc ↦ mkCompFs_child_desc_empty hlt hc vτ vσ True hvb_act hva_act d₀ e₀
    obtain ⟨ψ, hσ⟩ := Option.ne_none_iff_exists'.mp hσ_ok
    rw [hσ, Option.bind_some, Command.apply_ne_none_iff]
    obtain ⟨_, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp hσ
    refine ⟨by rw [hψ_other τ.node hne.symm]; dsimp [Φ]; rw [mkCompFs_anc]; exact hτi.symm,
      (isTree_update_iff ψ _ _).mpr ⟨?_, ?_⟩⟩
    · intro _ p hpt
      have hpt_lt := T.lt_of_parent hpt
      rw [hψ_other p (fun h ↦ T.lt_irrefl τ.node (T.lt_trans (h ▸ hlt) hpt_lt))]
      dsimp [Φ]; rw [mkCompFs_lt_anc hlt hpt_lt]; rfl
    · intro _ c hc
      by_cases hcs : c = σ.node
      · subst hcs; rw [hψ_self, ← Command.outType_def]; exact hσo
      · rw [hψ_other c hcs]
        have htc := T.lt_of_parent hc
        change (mkCompFsFn T τ.node σ.node vτ vσ True d₀ e₀ c).tp = .empty; unfold mkCompFsFn
        simp [show c ≠ τ.node from fun h ↦ T.lt_irrefl _ (h ▸ htc), hcs, T.lt_asymm htc,
          show ¬ T.lt c σ.node from fun hlt_cs ↦
            T.lt_irrefl τ.node (T.lt_of_lt_of_le htc (T.le_parent_of_lt hlt_cs hp))]
  · have hlt : T.lt σ.node τ.node := T.lt_of_parent hp
    let vτ : FsValue D F E := .empty e₀
    have hvb_act : vτ.tp ≠ .empty → False := fun h ↦ h rfl
    have hva_act : False → vσ.tp = .dir := False.elim
    let Φ := mkCompFs hlt vσ vτ False hvb_act hva_act d₀ e₀
    refine ⟨Φ, ?_⟩
    rw [evalWord_coe_pair]
    have hσ_ok : σ.apply T Φ ≠ none := by
      rw [Command.apply_ne_none_iff]
      refine ⟨by dsimp [Φ]; rw [mkCompFs_anc]; exact hvσ, (isTree_update_iff Φ _ _).mpr ⟨?_, ?_⟩⟩
      · intro _ p hps; dsimp [Φ]; rw [mkCompFs_lt_anc hlt (T.lt_of_parent hps)]; rfl
      · intro hndir _ _; rw [← Command.outType_def] at hndir; exact absurd hσo hndir
    obtain ⟨ψ, hσ⟩ := Option.ne_none_iff_exists'.mp hσ_ok
    rw [hσ, Option.bind_some, Command.apply_ne_none_iff]
    obtain ⟨_, _, hψ_self, hψ_other⟩ := Command.apply_eq_some_iff.mp hσ
    refine ⟨by rw [hψ_other τ.node hne.symm]; dsimp [Φ]; rw [mkCompFs_desc]; exact hτi.symm,
      (isTree_update_iff ψ _ _).mpr ⟨?_, ?_⟩⟩
    · intro _ p hpt; rw [hp, Option.some.injEq] at hpt; subst hpt
      rw [hψ_self, ← Command.outType_def]; exact hσo
    · intro _ c hc; have htc := T.lt_of_parent hc
      rw [hψ_other c (fun h ↦ T.lt_irrefl σ.node (T.lt_trans hlt (h ▸ htc)))]
      exact mkCompFs_child_desc_empty hlt hc vσ vτ False hvb_act hva_act d₀ e₀

/-- Proposition `` (a): for commands `σ, τ` on distinct nodes under the
standing value assumptions `[Nonempty D] [Nonempty F] [Nonempty E]`, `σ ∥ τ` iff `στ ≡ τσ` and
`στ` is non-breaking (`στ ≢ 0`). -/
theorem command_pairs_2_indep [Nonempty D] [Nonempty F] [Nonempty E] (T : NodeStructure N)
    {σ τ : Command N D F E} (hne : σ.node ≠ τ.node) :
    Indep T σ τ ↔ SemEquiv T (pairW σ τ) (pairW τ σ) ∧ NonBreaking T (pairW σ τ) := by
  constructor
  · intro hind
    obtain ⟨vσ, hvσ⟩ := exists_fsValue_of_tp (D := D) (F := F) (E := E) σ.inType
    obtain ⟨vτ, hvτ⟩ := exists_fsValue_of_tp (D := D) (F := F) (E := E) τ.inType
    exact ⟨semEquiv_swap_of_indep hind, nonBreaking_of_indep_of_vals hind hvσ hvτ⟩
  · rintro ⟨heq, hnb⟩
    by_contra hnind
    have hord₁ : OrderRel T σ τ := orderRel_of_not_indep_of_nonBreaking hne hnind hnb
    have hnb₂ : NonBreaking T (pairW τ σ) := by
      rw [nonBreaking_def] at hnb ⊢; exact fun h0 ↦ hnb (heq.trans h0)
    have hord₂ : OrderRel T τ σ :=
      orderRel_of_not_indep_of_nonBreaking hne.symm (fun h ↦ hnind h.symm) hnb₂
    exact hord₁.asymm hord₂

/-- Proposition `` (b): for commands `σ, τ` on distinct nodes with
`¬ Indep T σ τ` under `[Nonempty D] [Nonempty F] [Nonempty E]`, `στ` is non-breaking iff `σ ≪ τ`.
-/
theorem command_pairs_2_not_indep [Nonempty D] [Nonempty F] [Nonempty E] (T : NodeStructure N)
    {σ τ : Command N D F E} (hne : σ.node ≠ τ.node) (hnind : ¬ Indep T σ τ) :
    NonBreaking T (pairW σ τ) ↔ OrderRel T σ τ :=
  ⟨orderRel_of_not_indep_of_nonBreaking hne hnind, fun hord ↦
    nonBreaking_of_orderRel hord (exists_fsValue_of_tp (D := D) (F := F) (E := E) σ.inType)⟩

/-- Unconditional breaking rule for non-independent, non-ordered pairs on distinct nodes: if
`σ.node ≠ τ.node`, `¬ OrderRel T σ τ`, and `¬ Indep T σ τ`, then `στ ≡ 0`. -/
theorem semEquiv_zero_of_not_orderRel_of_not_indep (T : NodeStructure N)
    {σ τ : Command N D F E} (hne : σ.node ≠ τ.node) (hnord : ¬ OrderRel T σ τ)
    (hnind : ¬ Indep T σ τ) :
    SemEquiv T (pairW σ τ) 0 := by
  by_contra hnb
  rw [← nonBreaking_def] at hnb
  exact hnord (orderRel_of_not_indep_of_nonBreaking hne hnind hnb)

/-- Proposition ``: if `σ` and `τ` are on distinct nodes under
`[Nonempty D] [Nonempty F] [Nonempty E]`, then `OrderRel T σ τ`, `OrderRel T τ σ`, and
`στ ≡ τσ` are pairwise mutually exclusive and at least one holds. -/
theorem remark_R1 [Nonempty D] [Nonempty F] [Nonempty E] (T : NodeStructure N)
    {σ τ : Command N D F E} (hne : σ.node ≠ τ.node) :
    (OrderRel T σ τ ∧ ¬ OrderRel T τ σ ∧ ¬ SemEquiv T (pairW σ τ) (pairW τ σ)) ∨
    (¬ OrderRel T σ τ ∧ OrderRel T τ σ ∧ ¬ SemEquiv T (pairW σ τ) (pairW τ σ)) ∨
    (¬ OrderRel T σ τ ∧ ¬ OrderRel T τ σ ∧ SemEquiv T (pairW σ τ) (pairW τ σ)) := by
  have not_eq_of_ord : ∀ {α β : Command N D F E}, α.node ≠ β.node → OrderRel T α β →
      ¬ SemEquiv T (pairW α β) (pairW β α) := by
    intro α β hne' hord heq
    have hnb :=
      nonBreaking_of_orderRel hord (exists_fsValue_of_tp (D := D) (F := F) (E := E) α.inType)
    have h0_ba := semEquiv_zero_of_not_orderRel_of_not_indep T hne'.symm hord.asymm
      (fun h ↦ not_indep_of_orderRel hord h.symm)
    rw [nonBreaking_def] at hnb
    exact hnb (heq.trans h0_ba)
  by_cases h1 : OrderRel T σ τ
  · exact Or.inl ⟨h1, h1.asymm, not_eq_of_ord hne h1⟩
  · by_cases h2 : OrderRel T τ σ
    · exact Or.inr (Or.inl ⟨h1, h2, fun heq ↦ not_eq_of_ord hne.symm h2 heq.symm⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, ?_⟩)
      by_cases hind : Indep T σ τ
      · exact semEquiv_swap_of_indep hind
      · exact (semEquiv_zero_of_not_orderRel_of_not_indep T hne h1 hind).trans
          (semEquiv_zero_of_not_orderRel_of_not_indep T hne.symm h2 (fun h ↦ hind h.symm)).symm

/-- Proposition `` (a): if `σ` and `τ` act on the same node, then either
`στ ≡ 0` or `στ ⊑ ω` for some command `ω` on the same node. -/
theorem prop_rules_same_node (T : NodeStructure N) {σ τ : Command N D F E}
    (hnode : σ.node = τ.node) :
    SemEquiv T (pairW σ τ) 0 ∨
      ∃ ω : Command N D F E, ω.node = σ.node ∧ SemExtends T (pairW σ τ) (singleW ω) := by
  by_cases htp : σ.outType = τ.inType
  · exact Or.inr ⟨⟨σ.node, σ.inType, τ.outVal⟩, rfl, command_pairs_same_node_extends T hnode⟩
  · exact Or.inl (command_pairs_same_node_zero T hnode htp)

/-- Proposition `` (b): if `σ` and `τ` act on distinct nodes with
`¬ OrderRel T σ τ`, then `στ ≡ τσ` when `Indep T σ τ` and `στ ≡ 0` otherwise. -/
theorem prop_rules_diff_nodes (T : NodeStructure N) {σ τ : Command N D F E}
    (hne : σ.node ≠ τ.node) (hnord : ¬ OrderRel T σ τ) :
    (Indep T σ τ → SemEquiv T (pairW σ τ) (pairW τ σ)) ∧
    (¬ Indep T σ τ → SemEquiv T (pairW σ τ) 0) :=
  ⟨semEquiv_swap_of_indep, semEquiv_zero_of_not_orderRel_of_not_indep T hne hnord⟩

end OrderAndIndep

section RewritingRelations

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Single-step semantics-preserving rewrite `EqStep T w₁ w₂` on extended command words, closing
under two-sided context `p * _ * q` the independent swap rule, the breaking-pair rules, and the
zero-absorption rules `0 * w → 0` and `w * 0 → 0`. -/
inductive EqStep (T : NodeStructure N) :
    CommandWord N D F E → CommandWord N D F E → Prop
  | swap (p q : CommandWord N D F E) {σ τ : Command N D F E} (h : Indep T σ τ) :
      EqStep T (p * pairW σ τ * q) (p * pairW τ σ * q)
  | break_same (p q : CommandWord N D F E) {σ τ : Command N D F E}
      (hnode : σ.node = τ.node) (htp : σ.outType ≠ τ.inType) :
      EqStep T (p * pairW σ τ * q) (p * 0 * q)
  | break_diff (p q : CommandWord N D F E) {σ τ : Command N D F E}
      (hne : σ.node ≠ τ.node) (hnord : ¬ OrderRel T σ τ) (hnind : ¬ Indep T σ τ) :
      EqStep T (p * pairW σ τ * q) (p * 0 * q)
  | zero_mul (p q w : CommandWord N D F E) :
      EqStep T (p * (0 * w) * q) (p * 0 * q)
  | mul_zero (p q w : CommandWord N D F E) :
      EqStep T (p * (w * 0) * q) (p * 0 * q)

/-- Single-step semantics-extending rewrite `ExtStep T w₁ w₂`, extending `EqStep T` with the
same-node contraction rule `στ → ⟨σ.node, σ.inType, τ.outVal⟩` when `σ.outType = τ.inType`. -/
inductive ExtStep (T : NodeStructure N) :
    CommandWord N D F E → CommandWord N D F E → Prop
  | of_eqStep {w₁ w₂ : CommandWord N D F E} (h : EqStep T w₁ w₂) :
      ExtStep T w₁ w₂
  | contract (p q : CommandWord N D F E) {σ τ : Command N D F E}
      (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType) :
      ExtStep T (p * pairW σ τ * q) (p * singleW ⟨σ.node, σ.inType, τ.outVal⟩ * q)

/-- Symmetric rewriting equivalence `w₁ ≡ʷ w₂`: either `w₁` rewrites to `w₂` via `EqStep` or both
`w₁` and `w₂` rewrite to `0` (`ε`) via `EqStep`. -/
def Wequiv (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) : Prop :=
  Relation.ReflTransGen (EqStep T) w₁ w₂ ∨
    (Relation.ReflTransGen (EqStep T) w₁ 0 ∧ Relation.ReflTransGen (EqStep T) w₂ 0)

theorem wequiv_def (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    Wequiv T w₁ w₂ =
      (Relation.ReflTransGen (EqStep T) w₁ w₂ ∨
        (Relation.ReflTransGen (EqStep T) w₁ 0 ∧ Relation.ReflTransGen (EqStep T) w₂ 0)) := by
  unfold Wequiv; rfl

/-- Syntactic extension rewriting `w₁ ≤ʷ w₂`: reflexive-transitive closure of `ExtStep`. -/
def Wxle (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) : Prop :=
  Relation.ReflTransGen (ExtStep T) w₁ w₂

theorem wxle_def (T : NodeStructure N) (w₁ w₂ : CommandWord N D F E) :
    Wxle T w₁ w₂ = Relation.ReflTransGen (ExtStep T) w₁ w₂ := by
  unfold Wxle; rfl

theorem EqStep.mul_left {T : NodeStructure N} (r : CommandWord N D F E)
    {w₁ w₂ : CommandWord N D F E} (h : EqStep T w₁ w₂) : EqStep T (r * w₁) (r * w₂) := by
  cases h with
  | swap p q hind => simpa only [mul_assoc] using EqStep.swap (r * p) q hind
  | break_same p q hn ht => simpa only [mul_assoc] using EqStep.break_same (T := T) (r * p) q hn ht
  | break_diff p q hn ho hi => simpa only [mul_assoc] using EqStep.break_diff (r * p) q hn ho hi
  | zero_mul p q w => simpa only [mul_assoc] using EqStep.zero_mul (T := T) (r * p) q w
  | mul_zero p q w => simpa only [mul_assoc] using EqStep.mul_zero (T := T) (r * p) q w

theorem EqStep.mul_right {T : NodeStructure N} (r : CommandWord N D F E)
    {w₁ w₂ : CommandWord N D F E} (h : EqStep T w₁ w₂) : EqStep T (w₁ * r) (w₂ * r) := by
  cases h with
  | swap p q hind => simpa only [mul_assoc] using EqStep.swap p (q * r) hind
  | break_same p q hn ht => simpa only [mul_assoc] using EqStep.break_same (T := T) p (q * r) hn ht
  | break_diff p q hn ho hi => simpa only [mul_assoc] using EqStep.break_diff p (q * r) hn ho hi
  | zero_mul p q w => simpa only [mul_assoc] using EqStep.zero_mul (T := T) p (q * r) w
  | mul_zero p q w => simpa only [mul_assoc] using EqStep.mul_zero (T := T) p (q * r) w

theorem ExtStep.mul_left {T : NodeStructure N} (r : CommandWord N D F E)
    {w₁ w₂ : CommandWord N D F E} (h : ExtStep T w₁ w₂) : ExtStep T (r * w₁) (r * w₂) := by
  cases h with
  | of_eqStep heq => exact ExtStep.of_eqStep (heq.mul_left r)
  | contract p q hn ht => simpa only [mul_assoc] using ExtStep.contract (T := T) (r * p) q hn ht

theorem ExtStep.mul_right {T : NodeStructure N} (r : CommandWord N D F E)
    {w₁ w₂ : CommandWord N D F E} (h : ExtStep T w₁ w₂) : ExtStep T (w₁ * r) (w₂ * r) := by
  cases h with
  | of_eqStep heq => exact ExtStep.of_eqStep (heq.mul_right r)
  | contract p q hn ht => simpa only [mul_assoc] using ExtStep.contract (T := T) p (q * r) hn ht

private theorem reflTransGen_eqStep_mul_left {T : NodeStructure N} (r : CommandWord N D F E)
    {w₁ w₂ : CommandWord N D F E} (h : Relation.ReflTransGen (EqStep T) w₁ w₂) :
    Relation.ReflTransGen (EqStep T) (r * w₁) (r * w₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.mul_left r)

private theorem reflTransGen_eqStep_mul_right {T : NodeStructure N} (r : CommandWord N D F E)
    {w₁ w₂ : CommandWord N D F E} (h : Relation.ReflTransGen (EqStep T) w₁ w₂) :
    Relation.ReflTransGen (EqStep T) (w₁ * r) (w₂ * r) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.mul_right r)

private theorem eqStep_from_zero {T : NodeStructure N} {w : CommandWord N D F E}
    (h : EqStep T 0 w) : w = 0 := by
  have haux : ∀ {u w : CommandWord N D F E}, EqStep T u w → u = 0 → w = 0 := by
    intro u w hstep hu
    cases hstep with
    | swap p q _ =>
      rcases mul_eq_zero.mp hu with hp | rfl
      · rcases mul_eq_zero.mp hp with rfl | hpair
        · simp
        · exact absurd hpair WithZero.coe_ne_zero
      · simp
    | break_same _ _ _ _ | break_diff _ _ _ _ _ | zero_mul _ _ _ | mul_zero _ _ _ => simp
  exact haux h rfl

private theorem eqStep_symm_or_zero {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : EqStep T w₁ w₂) : EqStep T w₂ w₁ ∨ w₂ = 0 := by
  cases h with
  | swap p q hind => exact Or.inl (EqStep.swap p q hind.symm)
  | break_same _ _ _ _ | break_diff _ _ _ _ _ | zero_mul _ _ _ | mul_zero _ _ _ =>
    exact Or.inr (by simp)

private theorem reflTransGen_eqStep_symm_or_zero {T : NodeStructure N}
    {w₁ w₂ : CommandWord N D F E} (h : Relation.ReflTransGen (EqStep T) w₁ w₂) :
    Relation.ReflTransGen (EqStep T) w₂ w₁ ∨
      (Relation.ReflTransGen (EqStep T) w₁ 0 ∧ w₂ = 0) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    rcases ih with hba | ⟨ha0, rfl⟩
    · exact (eqStep_symm_or_zero hbc).elim
        (fun hcb ↦ Or.inl ((Relation.ReflTransGen.single hcb).trans hba))
        fun h0 ↦ Or.inr ⟨h0 ▸ hab.tail hbc, h0⟩
    · obtain rfl := eqStep_from_zero hbc; exact Or.inr ⟨ha0, rfl⟩

theorem Wequiv.refl (T : NodeStructure N) (w : CommandWord N D F E) : Wequiv T w w :=
  Or.inl Relation.ReflTransGen.refl

theorem Wequiv.symm {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : Wequiv T w₁ w₂) : Wequiv T w₂ w₁ := by
  rcases h with h12 | ⟨h10, h20⟩
  · rcases reflTransGen_eqStep_symm_or_zero h12 with h21 | ⟨h10, rfl⟩
    · exact Or.inl h21
    · exact Or.inr ⟨Relation.ReflTransGen.refl, h10⟩
  · exact Or.inr ⟨h20, h10⟩

theorem Wequiv.trans {T : NodeStructure N} {w₁ w₂ w₃ : CommandWord N D F E}
    (h₁₂ : Wequiv T w₁ w₂) (h₂₃ : Wequiv T w₂ w₃) : Wequiv T w₁ w₃ := by
  rcases h₁₂ with h12 | ⟨h10, h20⟩
  · exact h₂₃.elim (Or.inl ∘ h12.trans) fun ⟨h20, h30⟩ ↦ Or.inr ⟨h12.trans h20, h30⟩
  · rcases h₂₃ with h23 | ⟨_, h30⟩
    · rcases reflTransGen_eqStep_symm_or_zero h23 with h32 | ⟨_, rfl⟩
      · exact Or.inr ⟨h10, h32.trans h20⟩
      · exact Or.inr ⟨h10, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨h10, h30⟩

/-- `Wequiv T` is an equivalence relation on `CommandWord N D F E`. -/
theorem Wequiv.equivalence (T : NodeStructure N) :
    Equivalence (Wequiv T (D := D) (F := F) (E := E)) :=
  ⟨Wequiv.refl T, Wequiv.symm, Wequiv.trans⟩

theorem wequiv_zero_iff {T : NodeStructure N} {w : CommandWord N D F E} :
    Wequiv T w 0 ↔ Relation.ReflTransGen (EqStep T) w 0 :=
  ⟨fun h ↦ h.elim id And.left, Or.inl⟩

theorem Wequiv.of_eqStep {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : EqStep T w₁ w₂) : Wequiv T w₁ w₂ :=
  Or.inl (Relation.ReflTransGen.single h)

theorem Wequiv.swap {T : NodeStructure N} {σ τ : Command N D F E} (h : Indep T σ τ) :
    Wequiv T (pairW σ τ) (pairW τ σ) := by
  simpa using Wequiv.of_eqStep (EqStep.swap 1 1 h)

theorem Wequiv.break_same {T : NodeStructure N} {σ τ : Command N D F E}
    (hnode : σ.node = τ.node) (htp : σ.outType ≠ τ.inType) :
    Wequiv T (pairW σ τ) 0 := by
  simpa using Wequiv.of_eqStep (EqStep.break_same (T := T) 1 1 hnode htp)

theorem Wequiv.break_diff {T : NodeStructure N} {σ τ : Command N D F E}
    (hne : σ.node ≠ τ.node) (hnord : ¬ OrderRel T σ τ) (hnind : ¬ Indep T σ τ) :
    Wequiv T (pairW σ τ) 0 := by
  simpa using Wequiv.of_eqStep (EqStep.break_diff 1 1 hne hnord hnind)

theorem Wequiv.mul_congr {T : NodeStructure N} {u₁ u₂ v₁ v₂ : CommandWord N D F E}
    (hu : Wequiv T u₁ u₂) (hv : Wequiv T v₁ v₂) : Wequiv T (u₁ * v₁) (u₂ * v₂) := by
  have hleft : ∀ (r : CommandWord N D F E) {a b : CommandWord N D F E},
      Wequiv T a b → Wequiv T (r * a) (r * b) := fun r _ _ hab ↦
    hab.elim (Or.inl ∘ reflTransGen_eqStep_mul_left r) fun ⟨ha0, hb0⟩ ↦
      Or.inr ⟨by simpa using reflTransGen_eqStep_mul_left r ha0,
        by simpa using reflTransGen_eqStep_mul_left r hb0⟩
  have hright : ∀ (r : CommandWord N D F E) {a b : CommandWord N D F E},
      Wequiv T a b → Wequiv T (a * r) (b * r) := fun r _ _ hab ↦
    hab.elim (Or.inl ∘ reflTransGen_eqStep_mul_right r) fun ⟨ha0, hb0⟩ ↦
      Or.inr ⟨by simpa using reflTransGen_eqStep_mul_right r ha0,
        by simpa using reflTransGen_eqStep_mul_right r hb0⟩
  exact (hright v₁ hu).trans (hleft u₂ hv)

/-- Semantic soundness of `EqStep`: every single-step rewrite preserves semantics (`≡`). -/
theorem EqStep.semEquiv {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : EqStep T w₁ w₂) : SemEquiv T w₁ w₂ := by
  cases h with
  | swap p q hind =>
    exact ((SemEquiv.refl T p).mul_congr (semEquiv_swap_of_indep hind)).mul_congr
      (SemEquiv.refl T q)
  | break_same p q hnode htp =>
    exact ((SemEquiv.refl T p).mul_congr (command_pairs_same_node_zero T hnode htp)).mul_congr
      (SemEquiv.refl T q)
  | break_diff p q hne hnord hnind =>
    exact ((SemEquiv.refl T p).mul_congr
      (semEquiv_zero_of_not_orderRel_of_not_indep T hne hnord hnind)).mul_congr (SemEquiv.refl T q)
  | zero_mul _ _ _ | mul_zero _ _ _ => simp [SemEquiv.refl]

/-- Semantic soundness of `Wequiv`: `w₁ ≡ʷ w₂ → w₁ ≡ w₂`. -/
theorem Wequiv.semEquiv {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : Wequiv T w₁ w₂) : SemEquiv T w₁ w₂ := by
  have hrt : ∀ {a b : CommandWord N D F E},
      Relation.ReflTransGen (EqStep T) a b → SemEquiv T a b := by
    intro a b hab
    induction hab with
    | refl => exact SemEquiv.refl T a
    | tail _ hstep ih => exact ih.trans hstep.semEquiv
  exact h.elim hrt fun ⟨h10, h20⟩ ↦ (hrt h10).trans (hrt h20).symm

theorem Wxle.refl (T : NodeStructure N) (w : CommandWord N D F E) : Wxle T w w :=
  Relation.ReflTransGen.refl

theorem Wxle.trans {T : NodeStructure N} {w₁ w₂ w₃ : CommandWord N D F E}
    (h₁₂ : Wxle T w₁ w₂) (h₂₃ : Wxle T w₂ w₃) : Wxle T w₁ w₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

theorem Wxle.of_extStep {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : ExtStep T w₁ w₂) : Wxle T w₁ w₂ :=
  Relation.ReflTransGen.single h

theorem Wxle.of_eqStep_reflTransGen {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : Relation.ReflTransGen (EqStep T) w₁ w₂) : Wxle T w₁ w₂ := by
  induction h with
  | refl => exact Wxle.refl T w₁
  | tail _ hstep ih => exact ih.tail (ExtStep.of_eqStep hstep)

/-- If `Wequiv T w₁ w₂` and `¬ Wequiv T w₁ 0`, then `Wxle T w₁ w₂`. -/
theorem Wxle.of_wequiv_of_not_zero {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : Wequiv T w₁ w₂) (hnz : ¬ Wequiv T w₁ 0) : Wxle T w₁ w₂ :=
  h.elim Wxle.of_eqStep_reflTransGen fun ⟨h10, _⟩ ↦ absurd (wequiv_zero_iff.mpr h10) hnz

theorem Wxle.contract {T : NodeStructure N} {σ τ : Command N D F E}
    (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType) :
    Wxle T (pairW σ τ) (singleW ⟨σ.node, σ.inType, τ.outVal⟩) := by
  simpa using Wxle.of_extStep (ExtStep.contract (T := T) 1 1 hnode htp)

theorem Wxle.mul_congr {T : NodeStructure N} {u₁ u₂ v₁ v₂ : CommandWord N D F E}
    (hu : Wxle T u₁ u₂) (hv : Wxle T v₁ v₂) : Wxle T (u₁ * v₁) (u₂ * v₂) := by
  have h1 : Wxle T (u₁ * v₁) (u₂ * v₁) := by
    induction hu with
    | refl => exact Wxle.refl T _
    | tail _ hstep ih => exact ih.tail (hstep.mul_right v₁)
  have h2 : Wxle T (u₂ * v₁) (u₂ * v₂) := by
    induction hv with
    | refl => exact Wxle.refl T _
    | tail _ hstep ih => exact ih.tail (hstep.mul_left u₂)
  exact h1.trans h2

/-- Semantic soundness of `ExtStep`: every step extends semantics (`⊑`). -/
theorem ExtStep.semExtends {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : ExtStep T w₁ w₂) : SemExtends T w₁ w₂ := by
  cases h with
  | of_eqStep heq => exact ((semEquiv_iff_semExtends T _ _).mp heq.semEquiv).1
  | contract p q hnode _ =>
    exact ((SemExtends.refl T p).mul_congr (command_pairs_same_node_extends T hnode)).mul_congr
      (SemExtends.refl T q)

/-- Semantic soundness of `Wxle`: `w₁ ≤ʷ w₂ → w₁ ⊑ w₂`. -/
theorem Wxle.semExtends {T : NodeStructure N} {w₁ w₂ : CommandWord N D F E}
    (h : Wxle T w₁ w₂) : SemExtends T w₁ w₂ := by
  induction h with
  | refl => exact SemExtends.refl T _
  | tail _ hstep ih => exact ih.trans hstep.semExtends

private theorem list_len_two_append_eq {α : Type*} {x y a b : α} {l₁ l₂ : List α}
    (h : l₁ ++ ([a] ++ [b]) ++ l₂ = [x] ++ [y]) : a = x ∧ b = y ∧ l₁ = [] ∧ l₂ = [] := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_singleton] at hlen
  have hl₁ : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hl₂ : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hl₁; subst hl₂
  simp only [List.nil_append, List.append_nil, List.singleton_append, List.cons.injEq,
    and_true] at h
  exact ⟨h.1, h.2, rfl, rfl⟩

private theorem mul_pairW_eq_pairW {p q : CommandWord N D F E} {α β σ τ : Command N D F E}
    (hu : p * pairW α β * q = pairW σ τ) : α = σ ∧ β = τ := by
  have h0ne : (0 : CommandWord N D F E) ≠ pairW σ τ := WithZero.coe_ne_zero.symm
  induction p using WithZero.recZeroCoe with
  | zero => rw [zero_mul, zero_mul] at hu; exact False.elim (h0ne hu)
  | coe p' =>
    induction q using WithZero.recZeroCoe with
    | zero => rw [mul_zero] at hu; exact False.elim (h0ne hu)
    | coe q' =>
      rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at hu
      have hl := congrArg FreeMonoid.toList hu
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
      obtain ⟨rfl, rfl, -, -⟩ := list_len_two_append_eq hl
      exact ⟨rfl, rfl⟩

private theorem not_eqStep_of_orderRel {T : NodeStructure N} {σ τ : Command N D F E}
    (hord : OrderRel T σ τ) {w : CommandWord N D F E} : ¬ EqStep T (pairW σ τ) w := by
  have h0ne : (0 : CommandWord N D F E) ≠ pairW σ τ := WithZero.coe_ne_zero.symm
  have haux : ∀ {u w : CommandWord N D F E}, EqStep T u w → u = pairW σ τ → False := by
    intro u w hstep hu
    cases hstep with
    | swap _ _ hind =>
      obtain ⟨rfl, rfl⟩ := mul_pairW_eq_pairW hu
      exact not_indep_of_orderRel hord hind
    | break_same _ _ hn _ => obtain ⟨rfl, rfl⟩ := mul_pairW_eq_pairW hu; exact hord.ne_node hn
    | break_diff _ _ _ ho _ => obtain ⟨rfl, rfl⟩ := mul_pairW_eq_pairW hu; exact ho hord
    | zero_mul _ _ _ => rw [zero_mul, mul_zero, zero_mul] at hu; exact h0ne hu
    | mul_zero _ _ _ => rw [mul_zero, mul_zero, zero_mul] at hu; exact h0ne hu
  exact fun h ↦ haux h rfl

private theorem reflTransGen_eqStep_of_orderRel {T : NodeStructure N} {σ τ : Command N D F E}
    (hord : OrderRel T σ τ) {w : CommandWord N D F E}
    (h : Relation.ReflTransGen (EqStep T) (pairW σ τ) w) : w = pairW σ τ :=
  (Relation.ReflTransGen.cases_head h).elim Eq.symm fun ⟨_, hs, _⟩ ↦
    False.elim (not_eqStep_of_orderRel hord hs)

/-- Proposition ``: if `σ` and `τ` act on distinct nodes, then `OrderRel T σ τ`,
`OrderRel T τ σ`, and `στ ≡ʷ τσ` are pairwise mutually exclusive and at least one holds. -/
theorem remark_R1_rewrite (T : NodeStructure N) {σ τ : Command N D F E} (hne : σ.node ≠ τ.node) :
    (OrderRel T σ τ ∧ ¬ OrderRel T τ σ ∧ ¬ Wequiv T (pairW σ τ) (pairW τ σ)) ∨
    (¬ OrderRel T σ τ ∧ OrderRel T τ σ ∧ ¬ Wequiv T (pairW σ τ) (pairW τ σ)) ∨
    (¬ OrderRel T σ τ ∧ ¬ OrderRel T τ σ ∧ Wequiv T (pairW σ τ) (pairW τ σ)) := by
  have not_weq_of_ord : ∀ {α β : Command N D F E}, α.node ≠ β.node → OrderRel T α β →
      ¬ Wequiv T (pairW α β) (pairW β α) := by
    intro α β hne' hord hweq
    rcases hweq with h12 | ⟨h10, _⟩
    · have heq := reflTransGen_eqStep_of_orderRel hord h12
      rw [WithZero.coe_inj] at heq
      have hl := congrArg FreeMonoid.toList heq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hl
      exact hne' (congrArg Command.node hl.1.symm)
    · exact WithZero.coe_ne_zero (reflTransGen_eqStep_of_orderRel hord h10).symm
  by_cases h1 : OrderRel T σ τ
  · exact Or.inl ⟨h1, h1.asymm, not_weq_of_ord hne h1⟩
  · by_cases h2 : OrderRel T τ σ
    · exact Or.inr (Or.inl ⟨h1, h2, fun hw ↦ not_weq_of_ord hne.symm h2 hw.symm⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, ?_⟩)
      by_cases hind : Indep T σ τ
      · exact Wequiv.swap hind
      · exact (Wequiv.break_diff hne h1 hind).trans
          (Wequiv.break_diff hne.symm h2 (fun h ↦ hind h.symm)).symm

end RewritingRelations

section FunctionalCompleteness

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Given a finite superset `S : Finset N` of the nodes where `Φ₀` and `Φ₁` differ, the canonical
list of difference commands `{ ⟨n, (Φ₀ n).tp, Φ₁ n⟩ | n ∈ S ∧ Φ₀ n ≠ Φ₁ n }` (with no duplicate
nodes). -/
noncomputable def diffCommandsList {T : NodeStructure N} (S : Finset N)
    (Φ₀ Φ₁ : Filesystem T D F E) : List (Command N D F E) := by
  classical
  exact (S.filter (fun n ↦ Φ₀ n ≠ Φ₁ n)).toList.map (fun n ↦ ⟨n, (Φ₀ n).tp, Φ₁ n⟩)

theorem mem_diffCommandsList_iff {T : NodeStructure N} {S : Finset N}
    {Φ₀ Φ₁ : Filesystem T D F E} {σ : Command N D F E} :
    σ ∈ diffCommandsList S Φ₀ Φ₁ ↔
      ∃ n ∈ S, Φ₀ n ≠ Φ₁ n ∧ σ = ⟨n, (Φ₀ n).tp, Φ₁ n⟩ := by
  classical
  unfold diffCommandsList
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun ⟨n, ⟨hnS, hne⟩, hσ⟩ ↦ ⟨n, hnS, hne, hσ.symm⟩,
    fun ⟨n, hnS, hne, hσ⟩ ↦ ⟨n, ⟨hnS, hne⟩, hσ.symm⟩⟩

theorem nodup_nodes_diffCommandsList {T : NodeStructure N} (S : Finset N)
    (Φ₀ Φ₁ : Filesystem T D F E) :
    ((diffCommandsList S Φ₀ Φ₁).map Command.node).Nodup := by
  classical
  unfold diffCommandsList
  rw [List.map_map]
  have hcomp : (Command.node ∘ fun n : N ↦ (⟨n, (Φ₀ n).tp, Φ₁ n⟩ : Command N D F E)) = id := rfl
  rw [hcomp, List.map_id]
  exact Finset.nodup_toList _

private theorem isTree_update_lowest_diff {T : NodeStructure N} (Φ₀ Φ₁ : Filesystem T D F E)
    {n : N} (hlow : ∀ m, T.lt n m → Φ₀ m = Φ₁ m) [DecidableEq N] :
    T.IsTree (Function.update Φ₀ n (Φ₁ n)) ∨ T.IsTree (Function.update Φ₁ n (Φ₀ n)) := by
  rcases le_total (Φ₁ n).tp (Φ₀ n).tp with hle | hle
  · refine Or.inl ((isTree_update_iff Φ₀ _ _).mpr ⟨fun h1ne _ hp ↦
      Φ₀.isTree.parent_tp_eq_dir hp fun h0e ↦ ?_, fun h1nd c hc ↦ ?_⟩)
    · rw [h0e] at hle
      cases ht : (Φ₁ n).tp <;> rw [ht] at hle h1ne <;>
        first | exact absurd hle (by decide) | exact h1ne rfl
    · have hlt_nc := T.lt_of_parent hc
      rw [hlow c hlt_nc]; exact Φ₁.isTree.tp_eq_empty_of_lt hlt_nc h1nd
  · refine Or.inr ((isTree_update_iff Φ₁ _ _).mpr ⟨fun h0ne _ hp ↦
      Φ₁.isTree.parent_tp_eq_dir hp fun h1e ↦ ?_, fun h0nd c hc ↦ ?_⟩)
    · rw [h1e] at hle
      cases ht : (Φ₀ n).tp <;> rw [ht] at hle h0ne <;>
        first | exact absurd hle (by decide) | exact h0ne rfl
    · have hlt_nc := T.lt_of_parent hc
      rw [← hlow c hlt_nc]; exact Φ₀.isTree.tp_eq_empty_of_lt hlt_nc h0nd

private theorem perm_cons_map_erase {α β : Type*} [DecidableEq α] {s : Finset α} {n : α}
    (hn : n ∈ s) (f g : α → β) (hfg : ∀ m ∈ s.erase n, g m = f m) :
    List.Perm (g n :: (s.erase n).toList.map f) (s.toList.map g) := by
  rw [List.map_congr_left fun m hm ↦ (hfg m (Finset.mem_toList.mp hm)).symm]
  have hperm_nodes : List.Perm (n :: (s.erase n).toList) s.toList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)
      (Finset.nodup_toList _)]
    intro x; simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    by_cases hx : x = n <;> simp [hx, hn]
  exact hperm_nodes.map g

/-- Theorem `` (Functional completeness, including the strengthened remark
following the proof): if `Φ₀` and `Φ₁` agree outside a finite set `S : Finset N`, there exists a
command sequence `α : CommandSeq N D F E` whose command list is a permutation of
`diffCommandsList S Φ₀ Φ₁` (hence touches each differing node at most once) and satisfies
`evalSeq T α Φ₀ = some Φ₁`. -/
theorem functional_completeness {T : NodeStructure N} (S : Finset N)
    (Φ₀ Φ₁ : Filesystem T D F E) (hagree : ∀ n, n ∉ S → Φ₀ n = Φ₁ n) :
    ∃ α : CommandSeq N D F E,
      List.Perm α.toList (diffCommandsList S Φ₀ Φ₁) ∧
      evalSeq T α Φ₀ = some Φ₁ := by
  classical
  suffices hmain : ∀ (k : ℕ) (Φ₀ Φ₁ : Filesystem T D F E),
      (∀ n, n ∉ S → Φ₀ n = Φ₁ n) →
      (S.filter (fun n ↦ Φ₀ n ≠ Φ₁ n)).card = k →
      ∃ α : CommandSeq N D F E,
        List.Perm α.toList (diffCommandsList S Φ₀ Φ₁) ∧
        evalSeq T α Φ₀ = some Φ₁ by
    exact hmain _ Φ₀ Φ₁ hagree rfl
  intro k
  induction k with
  | zero =>
    intro Φ₀ Φ₁ hagree hcard
    have hempty : S.filter (fun n ↦ Φ₀ n ≠ Φ₁ n) = ∅ := Finset.card_eq_zero.mp hcard
    have hΦeq : Φ₀ = Φ₁ := by
      ext n
      by_cases hnS : n ∈ S
      · by_contra hne
        have hmem : n ∈ S.filter (fun n ↦ Φ₀ n ≠ Φ₁ n) := Finset.mem_filter.mpr ⟨hnS, hne⟩
        rw [hempty] at hmem; simp at hmem
      · exact hagree n hnS
    subst hΦeq
    refine ⟨1, ?_, evalSeq_one T Φ₀⟩
    unfold diffCommandsList
    have hnil : (∅ : Finset N).toList = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp)
    rw [hempty, hnil]; simp
  | succ k ih =>
    intro Φ₀ Φ₁ hagree hcard
    let diffSet := S.filter (fun n ↦ Φ₀ n ≠ Φ₁ n)
    have hd_card : diffSet.card = k + 1 := hcard
    have hne_diff : diffSet.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨n, hn_mem, hmax⟩ := T.exists_maximal_of_finset hne_diff
    obtain ⟨hnS, _⟩ := Finset.mem_filter.mp hn_mem
    have hlow : ∀ m, T.lt n m → Φ₀ m = Φ₁ m := fun m hnm ↦ by
      by_cases hmS : m ∈ S
      · by_contra hm_diff
        exact T.lt_irrefl n (hmax m (Finset.mem_filter.mpr ⟨hmS, hm_diff⟩) (T.le_of_lt hnm) ▸ hnm)
      · exact hagree m hmS
    let σ : Command N D F E := ⟨n, (Φ₀ n).tp, Φ₁ n⟩
    rcases isTree_update_lowest_diff Φ₀ Φ₁ hlow with htree₀ | htree₁
    · let Φ₀' : Filesystem T D F E := Φ₀.update n (Φ₁ n) htree₀
      have hσ_app : σ.apply T Φ₀ = some Φ₀' :=
        Command.apply_eq_some_iff.mpr
          ⟨rfl, htree₀, by simp [Φ₀', σ], fun m hm ↦ by simp [Φ₀', σ, hm]⟩
      have hagree' : ∀ m, m ∉ S → Φ₀' m = Φ₁ m := fun m hmS ↦ by
        simp [Φ₀', show m ≠ n from fun h ↦ hmS (h ▸ hnS), hagree m hmS]
      have hfilter_eq : S.filter (fun m ↦ Φ₀' m ≠ Φ₁ m) = diffSet.erase n := by
        ext m; simp only [Finset.mem_filter, Finset.mem_erase, diffSet]
        by_cases hmn : m = n <;> simp [hmn, Φ₀']
      have hcard' : (S.filter (fun m ↦ Φ₀' m ≠ Φ₁ m)).card = k := by
        rw [hfilter_eq, Finset.card_erase_of_mem hn_mem, hd_card]; rfl
      obtain ⟨α', hperm', heval'⟩ := ih Φ₀' Φ₁ hagree' hcard'
      refine ⟨FreeMonoid.of σ * α', ?_, by rw [evalSeq_of_mul, hσ_app, Option.bind_some, heval']⟩
      rw [FreeMonoid.toList_of_mul]
      refine (hperm'.cons σ).trans ?_
      unfold diffCommandsList; rw [hfilter_eq]
      exact perm_cons_map_erase hn_mem
        (fun m ↦ (⟨m, (Φ₀' m).tp, Φ₁ m⟩ : Command N D F E))
        (fun m ↦ (⟨m, (Φ₀ m).tp, Φ₁ m⟩ : Command N D F E))
        fun m hm ↦ by simp [Φ₀', (Finset.mem_erase.mp hm).1]
    · let Φ₁' : Filesystem T D F E := Φ₁.update n (Φ₀ n) htree₁
      have hσ_app : σ.apply T Φ₁' = some Φ₁ := by
        rw [Command.apply_eq_some_iff]
        refine ⟨by simp [Φ₁', σ], ?_, by simp [σ], fun m hm ↦ by simp [Φ₁', σ, hm]⟩
        dsimp [σ]
        have hupd : Function.update Φ₁' n (Φ₁ n) = Φ₁ := by
          ext m; by_cases hmn : m = n <;> simp [hmn, Φ₁', Function.update_self]
        rw [hupd]; exact Φ₁.isTree
      have hagree' : ∀ m, m ∉ S → Φ₀ m = Φ₁' m := fun m hmS ↦ by
        simp [Φ₁', show m ≠ n from fun h ↦ hmS (h ▸ hnS), hagree m hmS]
      have hfilter_eq : S.filter (fun m ↦ Φ₀ m ≠ Φ₁' m) = diffSet.erase n := by
        ext m; simp only [Finset.mem_filter, Finset.mem_erase, diffSet]
        by_cases hmn : m = n <;> simp [hmn, Φ₁']
      have hcard' : (S.filter (fun m ↦ Φ₀ m ≠ Φ₁' m)).card = k := by
        rw [hfilter_eq, Finset.card_erase_of_mem hn_mem, hd_card]; rfl
      obtain ⟨α', hperm', heval'⟩ := ih Φ₀ Φ₁' hagree' hcard'
      refine ⟨α' * FreeMonoid.of σ, ?_, by rw [evalSeq_mul_of, heval', Option.bind_some, hσ_app]⟩
      have hlist : (α' * FreeMonoid.of σ).toList = α'.toList ++ [σ] := by
        simp [FreeMonoid.toList_mul]
      rw [hlist]
      refine (List.perm_append_singleton σ α'.toList).trans ((hperm'.cons σ).trans ?_)
      unfold diffCommandsList; rw [hfilter_eq]
      exact perm_cons_map_erase hn_mem
        (fun m ↦ (⟨m, (Φ₀ m).tp, Φ₁' m⟩ : Command N D F E))
        (fun m ↦ (⟨m, (Φ₀ m).tp, Φ₁ m⟩ : Command N D F E))
        fun m hm ↦ by simp [Φ₁', (Finset.mem_erase.mp hm).1]

end FunctionalCompleteness

end

end Papers.arxiv_2110_06313
