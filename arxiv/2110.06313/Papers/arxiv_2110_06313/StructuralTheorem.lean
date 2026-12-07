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

/-!
# Structural Theorem of Simple Sequences and Sequence Independence

This module formalizes Theorem `` and Proposition `` of
Section 5 (``) of *Algebra of Data Reconciliation*
(`arXiv:2110.06313v3`) under standard Lean axioms:
1. **Structural theorem (Theorem ``)**: non-breaking simple sequences honor
   `≪`, are equivalent up to `≡ʷ` across `≪`-honoring permutations, have simple command sets, and
   conversely any `≪`-honoring ordering of a simple set is non-breaking.
2. **Sequence independence and one-command extensions (Proposition ``)**:
   `SeqIndepCmd` (`α ∥ τ`), `SeqIndep` (`α ∥ β`), and necessary and sufficient conditions for
   `α τ` and `τ α` to be non-breaking.

## Main declarations

* `struct_thm_a`, `struct_thm_b`, `struct_thm_c`, `struct_thm_d`.
* `SeqIndepCmd`, `SeqIndep`, `SeqIndep.symm`, `orderRel_or_seqIndep_of_not_wequiv_zero_mul`,
  `not_wequiv_zero_mul_of_iff`, `orderRel_or_seqIndep_of_not_wequiv_zero_of_mul`,
  `not_wequiv_zero_of_mul_iff`, `claim_add_one_counterexample`.

## Source correspondence

* Theorem ``: `struct_thm_a`, `struct_thm_b`, `struct_thm_c`, `struct_thm_d`.
* Section 5 definition (`α ∥ τ`, `α ∥ β`): `SeqIndepCmd`, `SeqIndep`.
* Proposition ``: `orderRel_or_seqIndep_of_not_wequiv_zero_mul`,
  `not_wequiv_zero_mul_of_iff`, `orderRel_or_seqIndep_of_not_wequiv_zero_of_mul`,
  `not_wequiv_zero_of_mul_iff`, `claim_add_one_counterexample`.

## Formalization Notes

Proposition `` omits sibling-compatibility between existing commands in `α`
and the predecessor `σ ≪ τ` in the backward direction; `claim_add_one_counterexample` exhibits a
3-node tree where `α` is non-breaking, `σ ≪ τ`, and `α τ` is simple yet `α τ ≡ʷ 0`, while
`not_wequiv_zero_mul_of_iff` and `not_wequiv_zero_of_mul_iff` prove the exact equivalence under
sibling compatibility.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section StructuralTheorem

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Theorem `` (a): every non-breaking simple sequence honors `≪`. -/
theorem struct_thm_a {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0) :
    HonorsOrder T α :=
  by_contra fun hnhon ↦ hnz (wequiv_zero_of_not_honorsOrder hsim hnhon)

/-- Theorem `` (b): if `α ≢ʷ 0` is simple and `β` is a permutation of `α`
honoring `≪`, then `β ≡ʷ α`. -/
theorem struct_thm_b {T : NodeStructure N} {α β : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hperm : α.toList.Perm β.toList) (hhon : HonorsOrder T β) :
    Wequiv T (↑β : CommandWord N D F E) (↑α : CommandWord N D F E) :=
  (wequiv_of_perm_of_honorsOrder hsim hnz hperm hhon).symm

/-- Theorem `` (c): the commands of a non-breaking simple sequence form a
simple set. -/
theorem struct_thm_c {T : NodeStructure N} {α : CommandSeq N D F E}
    (hsim : Simple α) (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0) :
    IsSimpleSet T { σ | σ ∈ α.toList } := by
  refine isSimpleSet_iff.mpr
    ⟨fun _ _ hσ hτ hnode ↦ hsim.eq_of_mem_of_node_eq hσ hτ hnode, fun σ τ hσ hτ hne ↦ ?_⟩
  have hnode_ne : σ.node ≠ τ.node := fun h ↦ hne (hsim.eq_of_mem_of_node_eq hσ hτ h)
  by_cases hind : Indep T σ τ
  · exact Or.inl hind
  · obtain ⟨l, _, hlmem, hlchain, hlends⟩ :=
      exists_orderChain_of_not_indep hsim hnz hσ hτ hnode_ne hind
    exact Or.inr ⟨l, hlmem, hlchain, hlends⟩

private theorem nodup_precedes_asymm {α : Type*} :
    ∀ {L l₁ l₂ l₃ u₁ u₂ u₃ : List α} {a b : α},
      L.Nodup → L = l₁ ++ a :: l₂ ++ b :: l₃ → L = u₁ ++ b :: u₂ ++ a :: u₃ → False
  | [], _, _, _, _, _, _, _, _, _, h1, _ => by simp at h1
  | hd :: tl, l₁, l₂, l₃, u₁, u₂, u₃, a, b, hnd, h1, h2 => by
    rw [List.nodup_cons] at hnd
    cases l₁ with
    | nil =>
      simp only [List.nil_append] at h1
      obtain ⟨rfl, htl1⟩ := List.cons.inj h1
      cases u₁ with
      | nil =>
        simp only [List.nil_append] at h2
        obtain ⟨rfl, _⟩ := List.cons.inj h2
        have hmem : hd ∈ tl := by rw [htl1]; simp
        exact hnd.1 hmem
      | cons _ us =>
        simp only [List.cons_append] at h2
        obtain ⟨_, htl2⟩ := List.cons.inj h2
        have hmem : hd ∈ tl := by rw [htl2]; simp
        exact hnd.1 hmem
    | cons _ ls =>
      simp only [List.cons_append] at h1
      obtain ⟨_, htl1⟩ := List.cons.inj h1
      cases u₁ with
      | nil =>
        simp only [List.nil_append] at h2
        obtain ⟨rfl, _⟩ := List.cons.inj h2
        have hmem : hd ∈ tl := by rw [htl1]; simp
        exact hnd.1 hmem
      | cons _ us =>
        simp only [List.cons_append] at h2
        obtain ⟨_, htl2⟩ := List.cons.inj h2
        exact nodup_precedes_asymm hnd.2 htl1 htl2

private theorem orderChain_length_ge_two_of_ne
    {l : List (Command N D F E)} {σ τ : Command N D F E}
    (hne : σ ≠ τ)
    (hends : (l.head? = some σ ∧ l.getLast? = some τ) ∨ (l.head? = some τ ∧ l.getLast? = some σ)) :
    2 ≤ l.length := by
  cases l with
  | nil => rcases hends with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  | cons a l' =>
    cases l' with
    | nil =>
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
        exact absurd (h1.symm.trans h2) hne
      · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
        exact absurd (h2.symm.trans h1) hne
    | cons _ _ => simp

private theorem honorsOrder_precedes_of_orderChain {T : NodeStructure N}
    {α : CommandSeq N D F E} (hsim : Simple α) (hhon : HonorsOrder T α) :
    ∀ {l : List (Command N D F E)} {a b : Command N D F E},
      OrderChain T l → 2 ≤ l.length → (∀ x ∈ l, x ∈ α.toList) →
      l.head? = some a → l.getLast? = some b →
      ∃ l₁ l₂ l₃, α.toList = l₁ ++ a :: l₂ ++ b :: l₃ := by
  intro l
  induction l with
  | nil => intro _ _ _ hl2; simp at hl2
  | cons x l' ih =>
    intro a b hchain hl2 hmem hh hl
    simp only [List.head?_cons, Option.some.injEq] at hh; subst x
    cases l' with
    | nil => simp at hl2
    | cons y l'' =>
      rw [orderChain_iff, List.isChain_cons_cons] at hchain
      cases l'' with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        subst y
        exact hhon.precedes_of_orderRel (hmem a (by simp)) (hmem b (by simp)) hchain.1
      | cons z l''' =>
        obtain ⟨u₁, u₂, u₃, heu⟩ := ih (orderChain_iff.mpr hchain.2) (by simp)
          (fun w hw ↦ hmem w (List.mem_cons_of_mem a hw)) rfl (by simpa using hl)
        obtain ⟨v₁, v₂, v₃, hev⟩ := hhon.precedes_of_orderRel
          (hmem a (by simp)) (hmem y (by simp)) hchain.1
        have heu' : α.toList = u₁ ++ y :: (u₂ ++ b :: u₃) := by
          simpa [List.append_assoc] using heu
        have ha_mem : a ∈ u₁ ++ y :: (u₂ ++ b :: u₃) := by rw [← heu', hev]; simp
        simp only [List.mem_append, List.mem_cons] at ha_mem
        rcases ha_mem with hau | rfl | hay | rfl | hab
        · obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hau
          exact ⟨w₁, w₂ ++ y :: u₂, u₃, by simpa [List.append_assoc] using heu⟩
        · exact False.elim (OrderRel.irrefl a hchain.1)
        · obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hay
          have heu_ya : α.toList = u₁ ++ y :: w₁ ++ a :: (w₂ ++ b :: u₃) := by
            simpa [List.append_assoc] using heu
          exact False.elim (nodup_precedes_asymm hsim.nodup_commands hev heu_ya)
        · exact False.elim (nodup_precedes_asymm hsim.nodup_commands hev heu)
        · obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hab
          have heu_ya : α.toList = u₁ ++ y :: (u₂ ++ b :: w₁) ++ a :: w₂ := by
            simpa [List.append_assoc] using heu
          exact False.elim (nodup_precedes_asymm hsim.nodup_commands hev heu_ya)

private theorem list_split_pair_of_mul_eq {p q : CommandWord N D F E}
    {σ τ : Command N D F E} {l : List (Command N D F E)}
    (hu : p * pairW σ τ * q = listW l) :
    ∃ p' q' : List (Command N D F E),
      p = listW p' ∧ q = listW q' ∧ l = p' ++ [σ, τ] ++ q' := by
  have h0ne : (0 : CommandWord N D F E) ≠ listW l := WithZero.coe_ne_zero.symm
  induction p using WithZero.recZeroCoe with
  | zero => rw [zero_mul, zero_mul] at hu; exact False.elim (h0ne hu)
  | coe p0 =>
    induction q using WithZero.recZeroCoe with
    | zero => rw [mul_zero] at hu; exact False.elim (h0ne hu)
    | coe q0 =>
      rw [pairW, ← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at hu
      have hlist := congrArg FreeMonoid.toList hu
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc] at hlist
      exact ⟨p0.toList, q0.toList, by simp [listW], by simp [listW],
        by simpa [List.append_assoc] using hlist.symm⟩

private def SimpleHonorsWord (T : NodeStructure N) : CommandWord N D F E → Prop
  | 0 => False
  | (β : CommandSeq N D F E) => Simple β ∧ HonorsOrder T β ∧ IsSimpleSet T { σ | σ ∈ β.toList }

private theorem eqStep_preserves_simpleHonorsWord {T : NodeStructure N}
    {w₁ w₂ : CommandWord N D F E} (h1 : SimpleHonorsWord T w₁) (hstep : EqStep T w₁ w₂) :
    SimpleHonorsWord T w₂ := by
  rcases w₁ with _ | β
  · exact False.elim h1
  · obtain ⟨hsim, hhon, hset⟩ := h1
    have hne0 : (0 : CommandWord N D F E) ≠ (β : CommandWord N D F E) :=
      WithZero.coe_ne_zero.symm
    have haux : ∀ {u w : CommandWord N D F E}, EqStep T u w →
        u = (β : CommandWord N D F E) → SimpleHonorsWord T w := by
      intro u w hs hu
      have hu' : u = listW β.toList := by simpa [listW] using hu
      cases hs with
      | zero_mul _ _ _ => rw [zero_mul, mul_zero, zero_mul] at hu; exact False.elim (hne0 hu)
      | mul_zero _ _ _ => rw [mul_zero, mul_zero, zero_mul] at hu; exact False.elim (hne0 hu)
      | @break_same p q σ τ hn _ =>
        obtain ⟨p', q', rfl, rfl, hsplit⟩ := list_split_pair_of_mul_eq hu'
        exfalso
        have hsim' : Simple (FreeMonoid.ofList ((p' ++ [σ, τ]) ++ q')) := by
          simpa [hsplit, List.append_assoc] using hsim
        exact Simple.disjoint_nodes_of_append (l₁ := p' ++ [σ]) (l₂ := [τ])
          (by simpa [List.append_assoc] using Simple.of_append_left hsim') (by simp) (by simp) hn
      | @break_diff p q σ τ hne hnord hnind =>
        obtain ⟨p', q', rfl, rfl, hsplit⟩ := list_split_pair_of_mul_eq hu'
        exfalso
        have hσ_mem : σ ∈ β.toList := by rw [hsplit]; simp
        have hτ_mem : τ ∈ β.toList := by rw [hsplit]; simp
        have hcmd_ne : σ ≠ τ := fun h ↦ hne (congrArg Command.node h)
        rcases (isSimpleSet_iff.mp hset).2 hσ_mem hτ_mem hcmd_ne with
          hind | ⟨l, hlmem, hchain, hends⟩
        · exact hnind hind
        · have hl2 := orderChain_length_ge_two_of_ne hcmd_ne hends
          rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
          · cases l with
            | nil => simp at hl2
            | cons a l' =>
              cases l' with
              | nil => simp at hl2
              | cons ω l'' =>
                simp only [List.head?_cons, Option.some.injEq] at hh; subst a
                rw [orderChain_iff, List.isChain_cons_cons] at hchain
                cases l'' with
                | nil =>
                  simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                    Option.some.injEq] at hl
                  subst ω; exact hnord hchain.1
                | cons z l''' =>
                  obtain ⟨l₁, l₂, l₃, he1⟩ := hhon.precedes_of_orderRel hσ_mem
                    (hlmem ω (by simp)) hchain.1
                  obtain ⟨b₁, b₂, b₃, he2⟩ := honorsOrder_precedes_of_orderChain hsim hhon
                    (orderChain_iff.mpr hchain.2) (by simp)
                    (fun x hx ↦ hlmem x (List.mem_cons_of_mem σ hx)) rfl (by simpa using hl)
                  have hsplit' : β.toList = p' ++ σ :: τ :: q' := by
                    simpa [List.append_assoc] using hsplit
                  have hω_in : ω ∈ p' ++ σ :: τ :: q' := by
                    rw [← hsplit']; exact hlmem ω (by simp)
                  simp only [List.mem_append, List.mem_cons] at hω_in
                  rcases hω_in with hp' | hωσ | hωτ | hq'
                  · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hp'
                    have hsplit_u : β.toList = u₁ ++ ω :: u₂ ++ σ :: (τ :: q') := by
                      simpa [List.append_assoc] using hsplit'
                    exact nodup_precedes_asymm hsim.nodup_commands he1 hsplit_u
                  · exact OrderRel.irrefl σ (hωσ ▸ hchain.1)
                  · exact OrderRel.no_cycle τ
                      (OrderChain.transGen_of_ends (orderChain_iff.mpr hchain.2) (by simp)
                        (by simp [hωτ]) (by simpa using hl))
                  · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hq'
                    have hsplit_u : β.toList = (p' ++ [σ]) ++ τ :: u₁ ++ ω :: u₂ := by
                      simpa [List.append_assoc] using hsplit'
                    exact nodup_precedes_asymm hsim.nodup_commands hsplit_u he2
          · obtain ⟨b₁, b₂, b₃, he2⟩ := honorsOrder_precedes_of_orderChain hsim hhon
              hchain hl2 hlmem hh hl
            have hsplit' : β.toList = (p' ++ [σ]) ++ τ :: q' := by
              simpa [List.append_assoc] using hsplit
            exact nodup_precedes_asymm hsim.nodup_commands he2 hsplit'
      | @swap p q σ τ hind =>
        obtain ⟨p', q', rfl, rfl, hsplit⟩ := list_split_pair_of_mul_eq hu'
        have hw₂ : (listW p' * pairW τ σ * listW q' : CommandWord N D F E) =
            listW (p' ++ [τ, σ] ++ q') := by
          rw [listW_append, listW_append]; rfl
        rw [hw₂]
        have hperm : β.toList.Perm (p' ++ [τ, σ] ++ q') := by
          rw [hsplit]
          simpa [List.append_assoc] using
            List.Perm.append_left p' (List.Perm.append_right q' (List.Perm.swap τ σ []))
        refine ⟨hsim.perm (by simpa using hperm), ?_, ?_⟩
        · rw [honorsOrder_ofList_iff]
          have h1 : (p' ++ σ :: τ :: q').Pairwise (fun a b ↦ ¬ OrderRel T b a) := by
            simpa [hsplit, List.append_assoc] using honorsOrder_iff.mp hhon
          have h2 : (p' ++ τ :: σ :: q').Pairwise (fun a b ↦ ¬ OrderRel T b a) := by
            rw [List.pairwise_append] at h1 ⊢
            rcases h1 with ⟨hp, hmid, hcross⟩
            rw [List.pairwise_cons] at hmid ⊢
            rcases hmid with ⟨hσ_tail, hτ_tail⟩
            rw [List.pairwise_cons] at hτ_tail ⊢
            refine ⟨hp, ⟨fun y hy ↦ ?_, fun x hx ↦ hσ_tail x (List.mem_cons_of_mem τ hx),
              hτ_tail.2⟩, fun x hx y hy ↦ hcross x hx y ?_⟩
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact fun hord ↦ not_indep_of_orderRel hord hind
              · exact hτ_tail.1 y hy'
            · simp only [List.mem_cons] at hy ⊢; tauto
          simpa [List.append_assoc] using h2
        · have hmem_iff : ∀ x, x ∈ (FreeMonoid.ofList (p' ++ [τ, σ] ++ q')).toList ↔
              x ∈ β.toList := by
            intro x
            rw [FreeMonoid.toList_ofList]
            exact hperm.symm.mem_iff
          rcases isSimpleSet_iff.mp hset with ⟨huniq, hpair⟩
          refine isSimpleSet_iff.mpr
            ⟨fun x y hx hy hn ↦ huniq ((hmem_iff x).mp hx) ((hmem_iff y).mp hy) hn,
              fun x y hx hy hne ↦ ?_⟩
          rcases hpair ((hmem_iff x).mp hx) ((hmem_iff y).mp hy) hne with
            hind_xy | ⟨l, hlmem, hchain, hends⟩
          · exact Or.inl hind_xy
          · exact Or.inr ⟨l, fun ω hω ↦ (hmem_iff ω).mpr (hlmem ω hω), hchain, hends⟩
    exact haux hstep rfl

/-- Theorem `` (d): if the commands of `β` form a simple set and `β` honors `≪`,
then `β ≢ʷ 0`. -/
theorem struct_thm_d {T : NodeStructure N} {β : CommandSeq N D F E}
    (hset : IsSimpleSet T { σ | σ ∈ β.toList }) (hsim : Simple β) (hhon : HonorsOrder T β) :
    ¬ Wequiv T (↑β : CommandWord N D F E) 0 := by
  intro h0
  have hrt := wequiv_zero_iff.mp h0
  suffices h : ∀ {w₁ w₂ : CommandWord N D F E},
      Relation.ReflTransGen (EqStep T) w₁ w₂ → SimpleHonorsWord T w₁ → SimpleHonorsWord T w₂ from
    h hrt ⟨hsim, hhon, hset⟩
  intro w₁ w₂ hrt' h1
  induction hrt' with
  | refl => exact h1
  | tail _ hstep ih => exact eqStep_preserves_simpleHonorsWord ih hstep

end StructuralTheorem

section SequenceIndependence

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- A sequence `α` is independent of a command `τ` (`α ∥ τ`) when `σ ∥ τ` for all `σ ∈ α`. -/
def SeqIndepCmd (T : NodeStructure N) (α : CommandSeq N D F E)
    (τ : Command N D F E) : Prop :=
  ∀ σ ∈ α.toList, Indep T σ τ

theorem seqIndepCmd_def (T : NodeStructure N) (α : CommandSeq N D F E)
    (τ : Command N D F E) :
    SeqIndepCmd T α τ = (∀ σ ∈ α.toList, Indep T σ τ) := by
  unfold SeqIndepCmd; rfl

@[simp]
theorem seqIndepCmd_iff {T : NodeStructure N} {α : CommandSeq N D F E}
    {τ : Command N D F E} :
    SeqIndepCmd T α τ ↔ ∀ σ ∈ α.toList, Indep T σ τ := by
  unfold SeqIndepCmd; rfl

/-- Two sequences `α, β` are independent (`α ∥ β`) when `σ ∥ τ` for all `σ ∈ α` and `τ ∈ β`. -/
def SeqIndep (T : NodeStructure N) (α β : CommandSeq N D F E) : Prop :=
  ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, Indep T σ τ

theorem seqIndep_def (T : NodeStructure N) (α β : CommandSeq N D F E) :
    SeqIndep T α β = (∀ σ ∈ α.toList, ∀ τ ∈ β.toList, Indep T σ τ) := by
  unfold SeqIndep; rfl

@[simp]
theorem seqIndep_iff {T : NodeStructure N} {α β : CommandSeq N D F E} :
    SeqIndep T α β ↔ ∀ σ ∈ α.toList, ∀ τ ∈ β.toList, Indep T σ τ := by
  unfold SeqIndep; rfl

theorem SeqIndep.symm {T : NodeStructure N} {α β : CommandSeq N D F E}
    (h : SeqIndep T α β) : SeqIndep T β α :=
  fun τ hτ σ hσ ↦ (h σ hσ τ hτ).symm

/-- Proposition `` (a), forward direction: if `α τ` is simple and `α τ ≢ʷ 0`,
then either `α ∥ τ` or `σ ≪ τ` for some `σ ∈ α`. -/
theorem orderRel_or_seqIndep_of_not_wequiv_zero_mul {T : NodeStructure N}
    {α : CommandSeq N D F E} {τ : Command N D F E}
    (hsim : Simple (α * FreeMonoid.of τ))
    (hnz' : ¬ Wequiv T (↑(α * FreeMonoid.of τ) : CommandWord N D F E) 0) :
    SeqIndepCmd T α τ ∨ ∃ σ ∈ α.toList, OrderRel T σ τ := by
  have hτ_ne : ∀ σ ∈ α.toList, σ.node ≠ τ.node := (Simple.mul_of.mp hsim).2
  by_cases hind : SeqIndepCmd T α τ
  · exact Or.inl hind
  · right
    rw [seqIndepCmd_iff] at hind; push Not at hind
    obtain ⟨σ, hσ, hnind⟩ := hind
    obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := exists_orderChain_of_not_indep hsim hnz'
      (by simp [hσ]) (by simp) (hτ_ne σ hσ) hnind
    have hhon' := struct_thm_a hsim hnz'
    rcases hlends with ⟨_, hl⟩ | ⟨hh, _⟩
    · obtain ⟨l_pre, rfl⟩ := list_split_last hl
      cases l_pre using List.reverseRecOn with
      | nil => simp at hl2
      | append_singleton l_init σ' =>
        rw [orderChain_iff] at hlchain
        have hsplit : (l_init ++ σ' :: τ :: []).IsChain (OrderRel T) := by simpa using hlchain
        have hrel := (List.isChain_append_cons_cons.mp hsplit).2.1
        have hσ'_mem : σ' ∈ α.toList := by
          have h1 : σ' ∈ (α * FreeMonoid.of τ).toList := hlmem σ' (by simp)
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
            List.mem_singleton] at h1
          exact h1.elim id (fun h ↦ absurd (congrArg Command.node h) hrel.ne_node)
        exact ⟨σ', hσ'_mem, hrel⟩
    · exfalso
      cases l with
      | nil => simp at hh
      | cons a l' =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst a
        cases l' with
        | nil => simp at hl2
        | cons b l'' =>
          rw [orderChain_iff, List.isChain_cons_cons] at hlchain
          have hb_mem : b ∈ α.toList := by
            have h1 : b ∈ (α * FreeMonoid.of τ).toList := hlmem b (by simp)
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
              List.mem_singleton] at h1
            exact h1.elim id (fun h ↦ absurd (congrArg Command.node h) hlchain.1.ne_node.symm)
          have hhon_l : (α.toList ++ [τ]).Pairwise (fun a b ↦ ¬ OrderRel T b a) := by
            simpa using honorsOrder_iff.mp hhon'
          rw [List.pairwise_append] at hhon_l
          exact hhon_l.2.2 b hb_mem τ (List.mem_singleton.mpr rfl) hlchain.1

private theorem indepNodes_of_same_parent {T : NodeStructure N} {a b p : N}
    (hne : a ≠ b) (ha : T.parent a = some p) (hb : T.parent b = some p) :
    T.IndepNodes a b := by
  rw [T.indepNodes_iff]
  refine ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩
  · rcases T.le_iff_eq_or_lt.mp hab with rfl | hlt
    · exact hne rfl
    · exact T.lt_irrefl p (T.lt_of_lt_of_le (T.lt_of_parent ha) (T.le_parent_of_lt hlt hb))
  · rcases T.le_iff_eq_or_lt.mp hba with rfl | hlt
    · exact hne rfl
    · exact T.lt_irrefl p (T.lt_of_lt_of_le (T.lt_of_parent hb) (T.le_parent_of_lt hlt ha))

private theorem indepNodes_of_indep_of_le_right {T : NodeStructure N} {a b c : N}
    (hind : T.IndepNodes a b) (hbc : T.le b c) :
    T.IndepNodes a c := by
  rw [T.indepNodes_iff] at hind ⊢
  refine ⟨fun hac ↦ ?_, fun hca ↦ hind.2 (T.le_trans hbc hca)⟩
  rcases T.comparable_of_le_of_le hac hbc with hab | hba
  · exact hind.1 hab
  · exact hind.2 hba

/-- Proposition `` (a), repaired equivalence: for a simple sequence `α τ`
with `α ≢ʷ 0` and sibling-compatibility when `σ ≪ τ`, `α τ ≢ʷ 0` iff `α ∥ τ` or `∃ σ ∈ α, σ ≪ τ`. -/
theorem not_wequiv_zero_mul_of_iff {T : NodeStructure N}
    {α : CommandSeq N D F E} {τ : Command N D F E}
    (hsim : Simple (α * FreeMonoid.of τ))
    (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hcompat : ∀ ⦃σ y⦄, σ ∈ α.toList → OrderRel T σ τ → y ∈ α.toList →
      ¬ Indep T y τ → ¬ Indep T y σ) :
    ¬ Wequiv T (↑(α * FreeMonoid.of τ) : CommandWord N D F E) 0 ↔
      SeqIndepCmd T α τ ∨ ∃ σ ∈ α.toList, OrderRel T σ τ := by
  have hsim_α : Simple α := (Simple.mul_of.mp hsim).1
  have hτ_ne : ∀ σ ∈ α.toList, σ.node ≠ τ.node := (Simple.mul_of.mp hsim).2
  refine ⟨orderRel_or_seqIndep_of_not_wequiv_zero_mul hsim, fun hcond ↦ ?_⟩
  have hhon_α := struct_thm_a hsim_α hnz
  have hset_α := struct_thm_c hsim_α hnz
  have hhon' : HonorsOrder T (α * FreeMonoid.of τ) := by
    rw [honorsOrder_iff, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.pairwise_append]
    refine ⟨honorsOrder_iff.mp hhon_α, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy; subst y
    rcases hcond with hind | ⟨σ, hσ, hστ⟩
    · exact fun hτx ↦ not_indep_of_orderRel hτx (hind x hx).symm
    · intro hτx
      have htr : Relation.TransGen (OrderRel T) σ x := (Relation.TransGen.single hστ).tail hτx
      have hbet : (T.lt σ.node τ.node ∧ T.lt τ.node x.node) ∨
          (T.lt x.node τ.node ∧ T.lt τ.node σ.node) := by
        rcases hστ.same_direction with ⟨_, hτd, hp1⟩ | ⟨_, hτu, hp1⟩
        · rcases hτx.same_direction with ⟨_, _, hp2⟩ | ⟨hτu, _, _⟩
          · exact Or.inr ⟨T.lt_of_parent hp2, T.lt_of_parent hp1⟩
          · exact absurd ⟨hτu, hτd⟩ (Command.not_isUp_and_isDown τ)
        · rcases hτx.same_direction with ⟨hτd, _, _⟩ | ⟨_, _, hp2⟩
          · exact absurd ⟨hτu, hτd⟩ (Command.not_isUp_and_isDown τ)
          · exact Or.inl ⟨T.lt_of_parent hp1, T.lt_of_parent hp2⟩
      obtain ⟨_, _, hcov, _⟩ := structural_chain_of_not_indep hsim_α hnz hσ hx
        (transGen_orderRel_prop htr).1 (transGen_orderRel_prop htr).2.2.2.2.1
      obtain ⟨ω, hω, hωn, _⟩ := hcov τ.node hbet
      exact hτ_ne ω hω hωn
  have hset' : IsSimpleSet T { z | z ∈ (α * FreeMonoid.of τ).toList } := by
    refine isSimpleSet_iff.mpr
      ⟨fun _ _ ha hb hn ↦ hsim.eq_of_mem_of_node_eq ha hb hn, fun a b ha hb hab ↦ ?_⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
      List.mem_singleton, Set.mem_ofPred_eq] at ha hb
    have h_one_side : ∀ {y : Command N D F E}, y ∈ α.toList → y ≠ τ →
        Indep T y τ ∨ ∃ l : List (Command N D F E),
          (∀ ω ∈ l, ω ∈ (α * FreeMonoid.of τ).toList) ∧ OrderChain T l ∧
            ((l.head? = some y ∧ l.getLast? = some τ) ∨
              (l.head? = some τ ∧ l.getLast? = some y)) := by
      intro y hy hyτ
      rcases hcond with hind | ⟨σ, hσ, hστ⟩
      · exact Or.inl (hind y hy)
      · by_cases hyσ : y = σ
        · subst hyσ
          exact Or.inr ⟨[y, τ], fun ω hω ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hω
            rcases hω with rfl | rfl <;> simp [hy],
            orderChain_iff.mpr (List.isChain_pair.mpr hστ), Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hind_yτ : Indep T y τ
          · exact Or.inl hind_yτ
          · right
            have hnind_yσ := hcompat hσ hστ hy hind_yτ
            rcases (isSimpleSet_iff.mp hset_α).2 hy hσ hyσ with
              hind_yσ | ⟨l, hlmem, hchain, hends⟩
            · exact absurd hind_yσ hnind_yσ
            · have hl2 := orderChain_length_ge_two_of_ne hyσ hends
              rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
              · obtain ⟨l_pre, rfl⟩ := list_split_last hl
                refine ⟨l_pre ++ [σ, τ], fun ω hω ↦ ?_, hchain.append_singleton hστ,
                  Or.inl ⟨?_, by simp⟩⟩
                · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
                    List.mem_cons, List.not_mem_nil, or_false] at hω ⊢
                  rcases hω with hm | hωσ | hωτ
                  · exact Or.inl (hlmem ω (List.mem_append_left _ hm))
                  · exact Or.inl (hωσ ▸ hlmem σ (by simp))
                  · exact Or.inr hωτ
                · cases l_pre with
                  | nil => simp at hl2
                  | cons _ _ => simpa using hh
              · exfalso
                cases l with
                | nil => simp at hl2
                | cons u l' =>
                  simp only [List.head?_cons, Option.some.injEq] at hh; subst u
                  cases l' with
                  | nil => simp at hl2
                  | cons w l'' =>
                    rw [orderChain_iff, List.isChain_cons_cons] at hchain
                    have hw_mem : w ∈ α.toList := hlmem w (by simp)
                    rcases hστ.same_direction with ⟨hσd, _, hp1⟩ | ⟨hσu, _, hp1⟩
                    · rcases hchain.1.same_direction with ⟨_, _, hp2⟩ | ⟨hσu, _, _⟩
                      · exact hτ_ne w hw_mem (Option.some.inj (hp2.symm.trans hp1))
                      · exact absurd ⟨hσu, hσd⟩ (Command.not_isUp_and_isDown σ)
                    · rcases hchain.1.same_direction with ⟨hσd, _, _⟩ | ⟨_, hwu, hp2⟩
                      · exact absurd ⟨hσu, hσd⟩ (Command.not_isUp_and_isDown σ)
                      · have hwy_le : T.le w.node y.node := by
                          cases l'' with
                          | nil =>
                            simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                              Option.some.injEq] at hl
                            subst w; exact T.le_refl _
                          | cons z l''' =>
                            have htr' := OrderChain.transGen_of_ends (orderChain_iff.mpr hchain.2)
                              (by simp) rfl (by simpa using hl)
                            rcases transGen_orderRel_dir htr' with ⟨hwd, _, _⟩ | ⟨_, _, hlt_wy⟩
                            · exact absurd ⟨hwu, hwd⟩ (Command.not_isUp_and_isDown w)
                            · exact T.le_of_lt hlt_wy
                        have hinc_τw := indepNodes_of_same_parent (hτ_ne w hw_mem).symm hp1 hp2
                        have hinc_τy := indepNodes_of_indep_of_le_right hinc_τw hwy_le
                        exact hind_yτ (indep_iff.mpr ⟨(hτ_ne y hy),
                          Or.inl (T.indepNodes_symm hinc_τy)⟩)
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · rcases (isSimpleSet_iff.mp hset_α).2 ha hb hab with hind | ⟨l, hlmem, hchain, hends⟩
      · exact Or.inl hind
      · exact Or.inr ⟨l, fun ω hω ↦ List.mem_append_left _ (hlmem ω hω), hchain, hends⟩
    · exact h_one_side ha hab
    · exact (h_one_side hb hab.symm).imp Indep.symm (fun ⟨l, hlmem, hchain, hends⟩ ↦
        ⟨l, hlmem, hchain, hends.symm⟩)
    · exact absurd rfl hab
  exact struct_thm_d hset' hsim hhon'

/-- Proposition `` (b), forward direction: if `τ α` is simple and `τ α ≢ʷ 0`,
then either `τ ∥ α` or `τ ≪ σ` for some `σ ∈ α`. -/
theorem orderRel_or_seqIndep_of_not_wequiv_zero_of_mul {T : NodeStructure N}
    {τ : Command N D F E} {α : CommandSeq N D F E}
    (hsim : Simple (FreeMonoid.of τ * α))
    (hnz' : ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0) :
    SeqIndepCmd T α τ ∨ ∃ σ ∈ α.toList, OrderRel T τ σ := by
  have hτ_ne : ∀ σ ∈ α.toList, σ.node ≠ τ.node := (Simple.of_mul.mp hsim).1
  by_cases hind : SeqIndepCmd T α τ
  · exact Or.inl hind
  · right
    rw [seqIndepCmd_iff] at hind; push Not at hind
    obtain ⟨σ, hσ, hnind⟩ := hind
    obtain ⟨l, hl2, hlmem, hlchain, hlends⟩ := exists_orderChain_of_not_indep hsim hnz'
      (by simp [hσ]) (by simp) (hτ_ne σ hσ) hnind
    have hhon' := struct_thm_a hsim hnz'
    rcases hlends with ⟨hh, hl⟩ | ⟨hh, hl⟩
    · exfalso
      obtain ⟨l_pre, rfl⟩ := list_split_last hl
      cases l_pre using List.reverseRecOn with
      | nil => simp at hl2
      | append_singleton l_init σ' =>
        rw [orderChain_iff] at hlchain
        have hsplit : (l_init ++ σ' :: τ :: []).IsChain (OrderRel T) := by simpa using hlchain
        have hrel := (List.isChain_append_cons_cons.mp hsplit).2.1
        have hσ'_mem : σ' ∈ α.toList := by
          have h1 : σ' ∈ (FreeMonoid.of τ * α).toList := hlmem σ' (by simp)
          simp only [FreeMonoid.toList_of_mul, List.mem_cons] at h1
          exact h1.elim (fun h ↦ absurd (congrArg Command.node h) hrel.ne_node) id
        have hhon_l : (τ :: α.toList).Pairwise (fun a b ↦ ¬ OrderRel T b a) := by
          simpa using honorsOrder_iff.mp hhon'
        rw [List.pairwise_cons] at hhon_l
        exact hhon_l.1 σ' hσ'_mem hrel
    · cases l with
      | nil => simp at hh
      | cons a l' =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst a
        cases l' with
        | nil => simp at hl2
        | cons σ' l'' =>
          rw [orderChain_iff, List.isChain_cons_cons] at hlchain
          have hσ'_mem : σ' ∈ α.toList := by
            have h1 : σ' ∈ (FreeMonoid.of τ * α).toList := hlmem σ' (by simp)
            simp only [FreeMonoid.toList_of_mul, List.mem_cons] at h1
            exact h1.elim (fun h ↦ absurd (congrArg Command.node h) hlchain.1.ne_node.symm) id
          exact ⟨σ', hσ'_mem, hlchain.1⟩

/-- Proposition `` (b), repaired equivalence: for a simple sequence `τ α`
with `α ≢ʷ 0` and sibling-compatibility when `τ ≪ σ`, `τ α ≢ʷ 0` iff `τ ∥ α` or `∃ σ ∈ α, τ ≪ σ`. -/
theorem not_wequiv_zero_of_mul_iff {T : NodeStructure N}
    {τ : Command N D F E} {α : CommandSeq N D F E}
    (hsim : Simple (FreeMonoid.of τ * α))
    (hnz : ¬ Wequiv T (↑α : CommandWord N D F E) 0)
    (hcompat : ∀ ⦃σ y⦄, σ ∈ α.toList → OrderRel T τ σ → y ∈ α.toList →
      ¬ Indep T y τ → ¬ Indep T y σ) :
    ¬ Wequiv T (↑(FreeMonoid.of τ * α) : CommandWord N D F E) 0 ↔
      SeqIndepCmd T α τ ∨ ∃ σ ∈ α.toList, OrderRel T τ σ := by
  have hsim_α : Simple α := (Simple.of_mul.mp hsim).2
  have hτ_ne : ∀ σ ∈ α.toList, σ.node ≠ τ.node := (Simple.of_mul.mp hsim).1
  refine ⟨orderRel_or_seqIndep_of_not_wequiv_zero_of_mul hsim, fun hcond ↦ ?_⟩
  have hhon_α := struct_thm_a hsim_α hnz
  have hset_α := struct_thm_c hsim_α hnz
  have hhon' : HonorsOrder T (FreeMonoid.of τ * α) := by
    rw [honorsOrder_iff, FreeMonoid.toList_of_mul, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, honorsOrder_iff.mp hhon_α⟩
    rcases hcond with hind | ⟨σ, hσ, hτσ⟩
    · exact fun hxτ ↦ not_indep_of_orderRel hxτ (hind x hx)
    · intro hxτ
      have htr : Relation.TransGen (OrderRel T) x σ := (Relation.TransGen.single hxτ).tail hτσ
      have hbet : (T.lt x.node τ.node ∧ T.lt τ.node σ.node) ∨
          (T.lt σ.node τ.node ∧ T.lt τ.node x.node) := by
        rcases hxτ.same_direction with ⟨_, hτd, hp1⟩ | ⟨_, hτu, hp1⟩
        · rcases hτσ.same_direction with ⟨_, _, hp2⟩ | ⟨hτu, _, _⟩
          · exact Or.inr ⟨T.lt_of_parent hp2, T.lt_of_parent hp1⟩
          · exact absurd ⟨hτu, hτd⟩ (Command.not_isUp_and_isDown τ)
        · rcases hτσ.same_direction with ⟨hτd, _, _⟩ | ⟨_, _, hp2⟩
          · exact absurd ⟨hτu, hτd⟩ (Command.not_isUp_and_isDown τ)
          · exact Or.inl ⟨T.lt_of_parent hp1, T.lt_of_parent hp2⟩
      obtain ⟨_, _, hcov, _⟩ := structural_chain_of_not_indep hsim_α hnz hx hσ
        (transGen_orderRel_prop htr).1 (transGen_orderRel_prop htr).2.2.2.2.1
      obtain ⟨ω, hω, hωn, _⟩ := hcov τ.node hbet
      exact hτ_ne ω hω hωn
  have hset' : IsSimpleSet T { z | z ∈ (FreeMonoid.of τ * α).toList } := by
    refine isSimpleSet_iff.mpr
      ⟨fun _ _ ha hb hn ↦ hsim.eq_of_mem_of_node_eq ha hb hn, fun a b ha hb hab ↦ ?_⟩
    simp only [FreeMonoid.toList_of_mul, List.mem_cons, Set.mem_ofPred_eq] at ha hb
    have h_one_side : ∀ {y : Command N D F E}, y ∈ α.toList → y ≠ τ →
        Indep T y τ ∨ ∃ l : List (Command N D F E),
          (∀ ω ∈ l, ω ∈ (FreeMonoid.of τ * α).toList) ∧ OrderChain T l ∧
            ((l.head? = some y ∧ l.getLast? = some τ) ∨
              (l.head? = some τ ∧ l.getLast? = some y)) := by
      intro y hy hyτ
      rcases hcond with hind | ⟨σ, hσ, hτσ⟩
      · exact Or.inl (hind y hy)
      · by_cases hyσ : y = σ
        · subst hyσ
          exact Or.inr ⟨[τ, y], fun ω hω ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hω
            rcases hω with rfl | rfl <;> simp [hy],
            orderChain_iff.mpr (List.isChain_pair.mpr hτσ), Or.inr ⟨rfl, rfl⟩⟩
        · by_cases hind_yτ : Indep T y τ
          · exact Or.inl hind_yτ
          · right
            have hnind_yσ := hcompat hσ hτσ hy hind_yτ
            rcases (isSimpleSet_iff.mp hset_α).2 hy hσ hyσ with
              hind_yσ | ⟨l, hlmem, hchain, hends⟩
            · exact absurd hind_yσ hnind_yσ
            · have hl2 := orderChain_length_ge_two_of_ne hyσ hends
              rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
              · exfalso
                obtain ⟨l_pre, rfl⟩ := list_split_last hl
                cases l_pre using List.reverseRecOn with
                | nil => simp at hl2
                | append_singleton l_init w =>
                  rw [orderChain_iff] at hchain
                  have hsplit : (l_init ++ w :: σ :: []).IsChain (OrderRel T) := by
                    simpa using hchain
                  have hrel := (List.isChain_append_cons_cons.mp hsplit).2.1
                  have hw_mem : w ∈ α.toList := hlmem w (by simp)
                  rcases hτσ.same_direction with ⟨_, hσd, hp1⟩ | ⟨_, hσu, hp1⟩
                  · rcases hrel.same_direction with ⟨hwd, _, hp2⟩ | ⟨_, hσu, _⟩
                    · have hwy_le : T.le w.node y.node := by
                        cases l_init with
                        | nil =>
                          simp only [List.nil_append] at hh
                          have hyw : w = y := Option.some.inj hh
                          subst hyw; exact T.le_refl _
                        | cons z l_rest =>
                          have htr' := OrderChain.transGen_of_ends
                            (orderChain_iff.mpr (List.isChain_split.mp hsplit).1)
                            (by simp) (by simpa using hh)
                            (by
                              have hl_eq : (z :: l_rest ++ [w]) = (z :: l_rest) ++ [w] := rfl
                              rw [hl_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                                List.getLast?_singleton])
                          rcases transGen_orderRel_dir htr' with ⟨_, _, hlt_wy⟩ | ⟨_, hwu, _⟩
                          · exact T.le_of_lt hlt_wy
                          · exact absurd ⟨hwu, hwd⟩ (Command.not_isUp_and_isDown w)
                      have hinc_τw := indepNodes_of_same_parent (hτ_ne w hw_mem).symm hp1 hp2
                      have hinc_τy := indepNodes_of_indep_of_le_right hinc_τw hwy_le
                      exact hind_yτ (indep_iff.mpr ⟨hτ_ne y hy,
                        Or.inl (T.indepNodes_symm hinc_τy)⟩)
                    · exact absurd ⟨hσu, hσd⟩ (Command.not_isUp_and_isDown σ)
                  · rcases hrel.same_direction with ⟨_, hσd, _⟩ | ⟨_, _, hp2⟩
                    · exact absurd ⟨hσu, hσd⟩ (Command.not_isUp_and_isDown σ)
                    · exact hτ_ne w hw_mem (Option.some.inj (hp2.symm.trans hp1))
              · cases l with
                | nil => simp at hl2
                | cons u l' =>
                  simp only [List.head?_cons, Option.some.injEq] at hh; subst u
                  refine ⟨τ :: σ :: l', fun ω hω ↦ ?_, hchain.cons_cons hτσ,
                    Or.inr ⟨rfl, by simpa using hl⟩⟩
                  simp only [FreeMonoid.toList_of_mul, List.mem_cons] at hω ⊢
                  rcases hω with hωτ | hωσ | hm
                  · exact Or.inl hωτ
                  · exact Or.inr (hωσ ▸ hlmem σ (by simp))
                  · exact Or.inr (hlmem ω (List.mem_cons_of_mem σ hm))
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (h_one_side hb hab.symm).imp Indep.symm (fun ⟨l, hlmem, hchain, hends⟩ ↦
        ⟨l, hlmem, hchain, hends.symm⟩)
    · exact h_one_side ha hab
    · rcases (isSimpleSet_iff.mp hset_α).2 ha hb hab with hind | ⟨l, hlmem, hchain, hends⟩
      · exact Or.inl hind
      · exact Or.inr ⟨l, fun ω hω ↦ List.mem_cons_of_mem _ (hlmem ω hω), hchain, hends⟩
  exact struct_thm_d hset' hsim hhon'

/-- Counterexample showing the backward implication of Proposition `` (a)
fails without sibling compatibility: on root `0` with children `1, 2`, `α = ⟨2, E, D⟩ ⟨1, D, E⟩`
is simple and `α ≢ʷ 0`, `σ = ⟨1, D, E⟩ ≪ ⟨0, D, E⟩ = τ`, and `α τ` is simple, yet `α τ ≡ʷ 0`. -/
theorem claim_add_one_counterexample :
    ∃ (T : NodeStructure (Fin 3)) (α : CommandSeq (Fin 3) Unit Bool Unit)
      (τ : Command (Fin 3) Unit Bool Unit),
      Simple (α * FreeMonoid.of τ) ∧
      ¬ Wequiv T (↑α : CommandWord (Fin 3) Unit Bool Unit) 0 ∧
      (∃ σ ∈ α.toList, OrderRel T σ τ) ∧
      Wequiv T (↑(α * FreeMonoid.of τ) : CommandWord (Fin 3) Unit Bool Unit) 0 := by
  let T : NodeStructure (Fin 3) :=
    { parent := fun n ↦ if n = 0 then none else some 0
      wf := Subrelation.wf (r := InvImage (· < ·) Fin.val)
        (fun {p c} h ↦ by
          by_cases hc0 : c = 0
          · simp [hc0] at h
          · have hp : some p = some 0 := by simpa [hc0] using h.symm
            obtain rfl := Option.some.inj hp
            change (0 : Fin 3).val < c.val
            exact Nat.pos_of_ne_zero fun h0 ↦ hc0 (Fin.ext h0))
        (InvImage.wf Fin.val Nat.lt_wfRel.wf) }
  let x : Command (Fin 3) Unit Bool Unit := ⟨2, .empty, .dir ()⟩
  let σ : Command (Fin 3) Unit Bool Unit := ⟨1, .dir, .empty ()⟩
  let τ : Command (Fin 3) Unit Bool Unit := ⟨0, .dir, .empty ()⟩
  let α : CommandSeq (Fin 3) Unit Bool Unit := FreeMonoid.of x * FreeMonoid.of σ
  have hT1 : T.parent 1 = some 0 := rfl
  have hT2 : T.parent 2 = some 0 := rfl
  have hT_parent_eq : ∀ {a b : Fin 3}, T.parent a = some b → b = 0 := by
    intro a b ha
    change (if a = 0 then none else some 0) = some b at ha
    by_cases ha0 : a = 0
    · simp [ha0] at ha
    · simp [ha0] at ha; exact ha.symm
  have hT_no_lt_zero : ∀ {a : Fin 3}, ¬ T.lt a 0 := by
    intro a ha
    rw [T.lt_def] at ha
    obtain ⟨k, _, hk⟩ := Relation.TransGen.tail'_iff.mp ha
    rw [T.parentRel_iff] at hk
    have hk' : (if (0 : Fin 3) = 0 then none else some 0) = some k := hk
    simp at hk'
  have hxσ : Indep T x σ := by
    refine indep_iff.mpr ⟨by decide, Or.inl ?_⟩
    rw [T.indepNodes_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases T.le_iff_eq_or_lt.mp h with h1 | h1
      · exact absurd h1 (by decide)
      · have hle := T.le_parent_of_lt h1 hT1
        rcases T.le_iff_eq_or_lt.mp hle with h2 | h2
        · exact absurd h2 (by decide)
        · exact hT_no_lt_zero h2
    · rcases T.le_iff_eq_or_lt.mp h with h1 | h1
      · exact absurd h1 (by decide)
      · have hle := T.le_parent_of_lt h1 hT2
        rcases T.le_iff_eq_or_lt.mp hle with h2 | h2
        · exact absurd h2 (by decide)
        · exact hT_no_lt_zero h2
  have hxτ_nind : ¬ Indep T x τ := by
    intro h
    rcases (indep_iff.mp h).2 with hinc | ⟨hlt, _⟩ | ⟨_, hty⟩
    · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_parent hT2)
    · exact T.lt_asymm hlt (T.lt_of_parent hT2)
    · rcases hty with ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [Command.outType_def] at h1; exact absurd h1 (by decide)
      · rw [Command.outType_def] at h1; exact absurd h1 (by decide)
  have hxτ_nord : ¬ OrderRel T x τ := by
    intro h
    rcases orderRel_iff.mp h with ⟨_, _, h1, _, _⟩ | ⟨hp, _, _, _, _⟩
    · rw [Command.outType_def] at h1; exact absurd h1 (by decide)
    · exact absurd (hT_parent_eq hp) (by decide)
  refine ⟨T, α, τ, ?_, ?_, ⟨σ, by simp [α], ?_⟩, ?_⟩
  · rw [simple_iff]; decide
  · intro h0
    have h0' : Relation.ReflTransGen (EqStep T) (pairW x σ) 0 := by
      simpa [α, pairW, singleW, WithZero.coe_mul] using wequiv_zero_iff.mp h0
    have hlen : ∀ {p q : CommandWord (Fin 3) Unit Bool Unit}
        {c₁ c₂ d₁ d₂ : Command (Fin 3) Unit Bool Unit},
        p * pairW c₁ c₂ * q = pairW d₁ d₂ →
        p = 1 ∧ q = 1 ∧ c₁ = d₁ ∧ c₂ = d₂ := by
      intro p q c₁ c₂ d₁ d₂ heq
      obtain ⟨p', q', rfl, rfl, hl⟩ := list_split_pair_of_mul_eq (l := [d₁, d₂]) heq
      have hlen_eq := congrArg List.length hl
      simp only [List.length_cons, List.length_nil, List.length_append] at hlen_eq
      have hp0 : p' = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq0 : q' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0
      simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hl
      exact ⟨rfl, rfl, hl.1.symm, hl.2.symm⟩
    have hstep_inv : ∀ {u v : CommandWord (Fin 3) Unit Bool Unit},
        EqStep T u v → (u = pairW x σ ∨ u = pairW σ x) →
        (v = pairW x σ ∨ v = pairW σ x) := by
      intro u v hs hu
      cases hs with
      | zero_mul p q w =>
        rw [zero_mul, mul_zero, zero_mul] at hu
        exact hu.elim (fun h ↦ absurd h.symm WithZero.coe_ne_zero)
          (fun h ↦ absurd h.symm WithZero.coe_ne_zero)
      | mul_zero p q w =>
        rw [mul_zero, mul_zero, zero_mul] at hu
        exact hu.elim (fun h ↦ absurd h.symm WithZero.coe_ne_zero)
          (fun h ↦ absurd h.symm WithZero.coe_ne_zero)
      | swap p q _ =>
        rcases hu with hu | hu
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hlen hu; exact Or.inr rfl
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hlen hu; exact Or.inl rfl
      | break_same p q hnode _ =>
        exfalso
        rcases hu with hu | hu
        · obtain ⟨_, _, rfl, rfl⟩ := hlen hu; exact absurd hnode (by decide)
        · obtain ⟨_, _, rfl, rfl⟩ := hlen hu; exact absurd hnode (by decide)
      | break_diff p q _ _ hnind =>
        exfalso
        rcases hu with hu | hu
        · obtain ⟨_, _, rfl, rfl⟩ := hlen hu; exact hnind hxσ
        · obtain ⟨_, _, rfl, rfl⟩ := hlen hu; exact hnind hxσ.symm
    have hinv : ∀ {w₁ w₂ : CommandWord (Fin 3) Unit Bool Unit},
        Relation.ReflTransGen (EqStep T) w₁ w₂ →
        (w₁ = pairW x σ ∨ w₁ = pairW σ x) → (w₂ = pairW x σ ∨ w₂ = pairW σ x) := by
      intro w₁ w₂ hrt hw1
      induction hrt with
      | refl => exact hw1
      | tail _ hs ih => exact hstep_inv hs ih
    rcases hinv h0' (Or.inl rfl) with hz | hz
    · exact WithZero.coe_ne_zero hz.symm
    · exact WithZero.coe_ne_zero hz.symm
  · refine orderRel_iff.mpr (Or.inl ⟨hT1, Or.inl rfl, ?_, rfl, Or.inr ?_⟩) <;>
      · rw [Command.outType_def]; rfl
  · have h1 : Wequiv T (pairW x σ * singleW τ) (pairW σ x * singleW τ) := by
      simpa [mul_assoc] using Wequiv.mul_congr (Wequiv.swap hxσ) (Wequiv.refl T (singleW τ))
    have h2 : Wequiv T (pairW σ x * singleW τ) (singleW σ * pairW x τ) := by
      simp only [pairW, singleW, WithZero.coe_mul, mul_assoc]
      exact Wequiv.refl T _
    have h3 : Wequiv T (singleW σ * pairW x τ) 0 := by
      simpa using Wequiv.mul_congr (Wequiv.refl T (singleW σ))
        (Wequiv.break_diff (by decide) hxτ_nord hxτ_nind)
    simpa [α, pairW, singleW, WithZero.coe_mul, mul_assoc] using (h1.trans h2).trans h3

end SequenceIndependence

end

end Papers.arxiv_2110_06313
