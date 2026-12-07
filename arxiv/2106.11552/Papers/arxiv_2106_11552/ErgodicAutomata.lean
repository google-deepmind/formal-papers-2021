module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2106_11552.AutomataDefs
public import Papers.arxiv_2106_11552.CoreAndStallings
public import Papers.arxiv_2106_11552.CoreAutomata
public import Papers.arxiv_2106_11552.FreeWordConjugacy
public import Papers.arxiv_2106_11552.HatDAutomaton

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.FreeGroup.Centralizer
import TauCeti.GroupTheory.FreeGroup.Commuting
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Product Partial DFAs, Ergodicity of $\widehat{\mathcal{D}}_H$, and Irreducibility of $L_H$

Formalization of the general partial-DFA product construction (§5.1), essentiality of `coreNFA`
(§3.3), and Section 5.4 of Darbinyan, Grigorchuk, and Shaikh, *Finitely generated subgroups of free
groups as formal languages and their cogrowth* (`arXiv:2106.11552v2`):

- **General product of partial DFAs & core essentiality (§3.3, §5.1)**:
  `PartialDFA.prod`, `PartialDFA.prod_toNFA_accepts_eq`, `PartialDFA.prod_toDFA_accepts_eq`,
  `coreNFA_nfaIsEssential`.
- **Ergodicity of $\widehat{\mathcal{D}}_H$ & irreducibility of $L_H$ (§5.4)**:
  `prop_2`, `thm_ergodicity`, `cor_initial_gt_two`, Remark L638 disproof and sharp repair
  (`erratum_remark_initial_two_counterexample`, `start_card_eq_two_of_not_isCyclic`,
  `start_card_eq_two_of_not_isCyclic_symm`, `ergodic_two_start_example`), and
  `prop_when_L_H_is_irreducible`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open TauCeti

/-! ### 1. General Product of Partial DFAs (§5.1) and Essentiality of `coreNFA` (§3.3) -/

section ProductPartialDFA

/-- Direct product `M₁ × M₂` of two `PartialDFA`s over the same alphabet `α` (§5.1, L414–417). -/
def PartialDFA.prod {α Q₁ Q₂ : Type*} (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂) :
    PartialDFA α (Q₁ × Q₂) where
  step q a :=
    match M₁.step q.1 a, M₂.step q.2 a with
    | some q₁', some q₂' => some (q₁', q₂')
    | _, _ => none
  start := (M₁.start, M₂.start)
  accept := M₁.accept ×ˢ M₂.accept

theorem PartialDFA.prod_def {α Q₁ Q₂ : Type*} (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂) :
    M₁.prod M₂ = {
      step := fun q a ↦
        match M₁.step q.1 a, M₂.step q.2 a with
        | some q₁', some q₂' => some (q₁', q₂')
        | _, _ => none
      start := (M₁.start, M₂.start)
      accept := M₁.accept ×ˢ M₂.accept } := by rfl

@[simp]
theorem PartialDFA.prod_start {α Q₁ Q₂ : Type*} (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂) :
    (M₁.prod M₂).start = (M₁.start, M₂.start) := by rfl

@[simp]
theorem PartialDFA.prod_accept {α Q₁ Q₂ : Type*} (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂) :
    (M₁.prod M₂).accept = M₁.accept ×ˢ M₂.accept := by rfl

@[simp]
theorem PartialDFA.prod_step_eq_some_iff {α Q₁ Q₂ : Type*}
    (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂)
    (q q' : Q₁ × Q₂) (a : α) :
    (M₁.prod M₂).step q a = some q' ↔
      M₁.step q.1 a = some q'.1 ∧ M₂.step q.2 a = some q'.2 := by
  rw [PartialDFA.prod_def]; dsimp only
  cases M₁.step q.1 a <;> cases M₂.step q.2 a <;> simp [Prod.ext_iff, eq_comm]

theorem PartialDFA.prod_evalFrom_eq_some_iff {α Q₁ Q₂ : Type*}
    (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂)
    (q q' : Q₁ × Q₂) (w : List α) :
    (M₁.prod M₂).evalFrom q w = some q' ↔
      M₁.evalFrom q.1 w = some q'.1 ∧ M₂.evalFrom q.2 w = some q'.2 := by
  induction w generalizing q with
  | nil => simp [Prod.ext_iff, eq_comm]
  | cons a w ih =>
    rw [PartialDFA.evalFrom_cons, PartialDFA.evalFrom_cons, PartialDFA.evalFrom_cons]
    cases h1 : M₁.step q.1 a <;> cases h2 : M₂.step q.2 a
    · simp [PartialDFA.prod_def, h1, h2]
    · simp [PartialDFA.prod_def, h1, h2]
    · simp [PartialDFA.prod_def, h1, h2]
    · rename_i r₁ r₂
      have hp : (M₁.prod M₂).step q a = some (r₁, r₂) :=
        (PartialDFA.prod_step_eq_some_iff M₁ M₂ q (r₁, r₂) a).mpr ⟨h1, h2⟩
      simpa [hp] using ih (r₁, r₂)

/-- The product `PartialDFA.prod M₁ M₂` recognizes the intersection of the languages recognized by
`M₁` and `M₂` (§5.1, L417). -/
theorem PartialDFA.prod_toNFA_accepts_eq {α Q₁ Q₂ : Type*}
    (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂) :
    (M₁.prod M₂).toNFA.accepts = M₁.toNFA.accepts ⊓ M₂.toNFA.accepts := by
  ext w
  simp only [Language.mem_inf, NFA.mem_accepts, PartialDFA.toNFA_start,
    PartialDFA.toNFA_evalFrom_singleton, PartialDFA.toNFA_accept, Set.mem_ofPred_eq,
    PartialDFA.prod_start, PartialDFA.prod_accept, Set.mem_prod,
    PartialDFA.prod_evalFrom_eq_some_iff]
  exact ⟨fun ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, he₁, he₂⟩ ↦ ⟨⟨t₁, ht₁, he₁⟩, ⟨t₂, ht₂, he₂⟩⟩,
    fun ⟨⟨t₁, ht₁, he₁⟩, ⟨t₂, ht₂, he₂⟩⟩ ↦ ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, he₁, he₂⟩⟩

/-- Completed DFA version of `PartialDFA.prod_toNFA_accepts_eq`. -/
theorem PartialDFA.prod_toDFA_accepts_eq {α Q₁ Q₂ : Type*}
    (M₁ : PartialDFA α Q₁) (M₂ : PartialDFA α Q₂) :
    (M₁.prod M₂).toDFA.accepts = M₁.toDFA.accepts ⊓ M₂.toDFA.accepts := by
  simp [PartialDFA.toDFA_accepts_eq, PartialDFA.prod_toNFA_accepts_eq]

/-- Lemma `lem:properties_core` (6) in `NFAIsEssential` form: `coreNFA H` is essential. -/
theorem coreNFA_nfaIsEssential {α : Type*} (H : Subgroup (FreeGroup α)) :
    NFAIsEssential (coreNFA H) := by
  rw [nfaIsEssential_def]
  intro v
  obtain ⟨⟨w₁, hp₁⟩, ⟨w₂, hp₂⟩⟩ := coreNFA_isEssential H v
  exact ⟨H.subgroupGraph.base, by simp, H.subgroupGraph.base, by simp, w₁, w₂, hp₁, hp₂⟩

end ProductPartialDFA

/-! ### 2. Ergodicity of $\widehat{\mathcal{D}}_H$ and Irreducibility of $L_H$ (§5.4) -/

section ErgodicityAndIrreducibility

variable {α : Type*}

/-- **Proposition `prop-2` (§5.4, L600–603)**: For `H ≠ ⊥`, `H` is conjugacy reduced and cyclic
iff there exist `a ≠ b` such that every nonempty word in `subgroupLanguage H` either starts with
`a⁻¹` and ends with `b` or starts with `b⁻¹` and ends with `a`. Moreover, in that case
`hatDNFA H` has exactly two initial states `(base, a)` and `(base, b)` with no directed paths
between them. -/
theorem prop_2 {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥) :
    ((IsConjugacyReduced H ∧ IsCyclic H) ↔
      ∃ a b : α × Bool, a ≠ b ∧
        ∀ w ∈ subgroupLanguage H, w ≠ [] →
          (w.head? = some (a.1, !a.2) ∧ w.getLast? = some b) ∨
          (w.head? = some (b.1, !b.2) ∧ w.getLast? = some a)) ∧
    ((IsConjugacyReduced H ∧ IsCyclic H) →
      Nat.card (hatDNFA H).start = 2 ∧
      ∃ s_a s_b : CoreDHatState H,
        s_a ≠ s_b ∧ (hatDNFA H).start = {s_a, s_b} ∧
        (¬ ∃ w, Nonempty ((hatDNFA H).Path s_a s_b w)) ∧
        (¬ ∃ w, Nonempty ((hatDNFA H).Path s_b s_a w))) := by
  classical
  have hiff : (IsConjugacyReduced H ∧ IsCyclic H) ↔
      ∃ a b : α × Bool, a ≠ b ∧
        ∀ w ∈ subgroupLanguage H, w ≠ [] →
          (w.head? = some (a.1, !a.2) ∧ w.getLast? = some b) ∨
          (w.head? = some (b.1, !b.2) ∧ w.getLast? = some a) := by
    constructor
    · rintro ⟨hcr, hcyc⟩
      obtain ⟨g, hg⟩ := hcyc
      have hg1 : (g : FreeGroup α) ≠ 1 := by
        intro h1; apply hH; ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ (Subgroup.mem_bot.mp hx) ▸ H.one_mem⟩
        obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
        have hx1 : x = (g : FreeGroup α) ^ k := by simpa using congrArg Subtype.val hk.symm
        simp [hx1, h1]
      set w₀ := (g : FreeGroup α).toWord
      have hw₀_ne : w₀ ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hg1
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp hw₀_ne)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hw₀_ne)
      let a : α × Bool := (c.1, !c.2)
      have hc' : w₀.head? = some (a.1, !a.2) := by
        simpa [a] using hc
      have hab : a ≠ b := by
        intro heq
        rw [isConjugacyReduced_iff_not_exists_conj_letter hH] at hcr
        apply hcr
        refine ⟨b, fun w hw hne ↦ ?_⟩
        obtain ⟨hred, hmem⟩ := mem_subgroupLanguage_iff.mp hw
        obtain ⟨k, hk⟩ := hg ⟨FreeGroup.mk w, hmem⟩
        have hwk : FreeGroup.mk w = (g : FreeGroup α) ^ k := by
          simpa using congrArg Subtype.val hk.symm
        have hw_eq : w = ((g : FreeGroup α) ^ k).toWord := by
          rw [← hwk, FreeGroup.toWord_mk, hred.reduce_eq]
        have hk0 : k ≠ 0 := by
          intro h0; subst h0; rw [zpow_zero, FreeGroup.toWord_one] at hw_eq; exact hne hw_eq
        have hconj_ne : FreeGroup.reduceCyclically.conjugator w₀ ≠ [] := by
          have hdecomp := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically w₀
          cases hcj : FreeGroup.reduceCyclically.conjugator w₀ with
          | nil =>
            have hinv_nil : FreeGroup.invRev ([] : List (α × Bool)) = [] := rfl
            rw [hcj, List.nil_append, hinv_nil, List.append_nil] at hdecomp
            have hcr0 : FreeGroup.IsCyclicallyReduced w₀ := by
              rw [← hdecomp]
              exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
            have hrel := ((FreeGroup.isCyclicallyReduced_iff).mp hcr0).2 b hb c hc
            have hc_eq : c = (b.1, !b.2) := by rw [← heq]; simp [a]
            rw [hc_eq] at hrel; simp at hrel
          | cons _ _ => exact List.cons_ne_nil _ _
        have hconj_head : (FreeGroup.reduceCyclically.conjugator w₀).head? = some (b.1, !b.2) := by
          have hhd := congrArg List.head?
            (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically w₀)
          rw [List.append_assoc, List.head?_append_of_ne_nil _ hconj_ne, hc'] at hhd
          simpa [heq] using hhd
        have hconj_inv_last :
            (FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w₀)).getLast? = some b := by
          cases hcj : FreeGroup.reduceCyclically.conjugator w₀ with
          | nil => exact absurd hcj hconj_ne
          | cons x xs =>
            rw [hcj, List.head?_cons, Option.some.injEq] at hconj_head
            subst hconj_head
            simp [FreeGroup.invRev]
        have hpos_pow : ∀ m : ℕ, m ≠ 0 →
            ((g : FreeGroup α) ^ m).toWord.head? = some (b.1, !b.2) ∧
            ((g : FreeGroup α) ^ m).toWord.getLast? = some b := by
          intro m hm
          have hpow : ((g : FreeGroup α) ^ m).toWord =
              FreeGroup.reduceCyclically.conjugator w₀ ++
                (List.replicate m (FreeGroup.reduceCyclically w₀)).flatten ++
                FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w₀) := by
            rw [FreeGroup.toWord_pow,
              FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord m,
              ite_eq_right_iff.mpr fun h ↦ absurd h hm]
          have hinv_ne : FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w₀) ≠ [] := by
            intro h0; exact hconj_ne (by simpa [FreeGroup.invRev] using h0)
          rw [hpow, List.append_assoc, List.head?_append_of_ne_nil _ hconj_ne,
            List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hinv_ne),
            List.getLast?_append_of_ne_nil _ hinv_ne]
          exact ⟨hconj_head, hconj_inv_last⟩
        rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
        · have hm : m ≠ 0 := by intro h0; subst h0; exact hk0 rfl
          rw [hw_eq, zpow_natCast]; exact hpos_pow m hm
        · have hm : m ≠ 0 := by intro h0; subst h0; exact hk0 rfl
          rw [hw_eq, zpow_neg, zpow_natCast, FreeGroup.toWord_inv]
          obtain ⟨hh, hl⟩ := hpos_pow m hm
          rcases hu_eq : ((g : FreeGroup α) ^ m).toWord with _ | ⟨d, ds⟩
          · rw [hu_eq] at hl; simp at hl
          · rw [hu_eq, List.head?_cons, Option.some.injEq] at hh; subst hh
            rw [hu_eq] at hl
            have hget : ((b.1, !b.2) :: ds).getLast (List.cons_ne_nil _ _) = b :=
              Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans hl)
            constructor
            · rw [← List.dropLast_append_getLast (List.cons_ne_nil (b.1, !b.2) ds),
                FreeGroup.invRev_append, hget]
              simp [FreeGroup.invRev]
            · simp [FreeGroup.invRev]
      have hcr0 : FreeGroup.IsCyclicallyReduced w₀ := by
        rw [FreeGroup.isCyclicallyReduced_iff]
        refine ⟨FreeGroup.isReduced_toWord, fun x hx y hy h1 ↦ ?_⟩
        rw [hb, Option.mem_def, Option.some.injEq] at hx
        rw [hc, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        by_contra h2; apply hab
        rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
        simp only [a, Prod.mk.injEq] at h1 h2 ⊢
        exact ⟨h1.symm, by cases b2 <;> cases c2 <;> simp_all⟩
      refine ⟨a, b, hab, fun w hw hne ↦ ?_⟩
      obtain ⟨hred, hmem⟩ := mem_subgroupLanguage_iff.mp hw
      obtain ⟨k, hk⟩ := hg ⟨FreeGroup.mk w, hmem⟩
      have hwk : FreeGroup.mk w = (g : FreeGroup α) ^ k := by
        simpa using congrArg Subtype.val hk.symm
      have hw_eq : w = ((g : FreeGroup α) ^ k).toWord := by
        rw [← hwk, FreeGroup.toWord_mk, hred.reduce_eq]
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; rw [zpow_zero, FreeGroup.toWord_one] at hw_eq; exact hne hw_eq
      rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
      · have hm : m ≠ 0 := by intro h0; subst h0; exact hk0 rfl
        have hpow : ((g : FreeGroup α) ^ m).toWord = (List.replicate m w₀).flatten := by
          rw [FreeGroup.toWord_pow, (hcr0.flatten_replicate m).isReduced.reduce_eq]
        left
        rw [hw_eq, zpow_natCast, hpow, head?_flatten_replicate hm, getLast?_flatten_replicate hm]
        exact ⟨hc', hb⟩
      · have hm : m ≠ 0 := by intro h0; subst h0; exact hk0 rfl
        have hpow : ((g : FreeGroup α) ^ m).toWord = (List.replicate m w₀).flatten := by
          rw [FreeGroup.toWord_pow, (hcr0.flatten_replicate m).isReduced.reduce_eq]
        right
        rw [hw_eq, zpow_neg, zpow_natCast, FreeGroup.toWord_inv, hpow]
        have hUh : (List.replicate m w₀).flatten.head? = some (a.1, !a.2) :=
          (head?_flatten_replicate hm).trans hc'
        have hUl : (List.replicate m w₀).flatten.getLast? = some b :=
          (getLast?_flatten_replicate hm).trans hb
        rcases hU_eq : (List.replicate m w₀).flatten with _ | ⟨d, ds⟩
        · rw [hU_eq] at hUl; simp at hUl
        · rw [hU_eq, List.head?_cons, Option.some.injEq] at hUh; subst hUh
          rw [hU_eq] at hUl
          have hget : ((a.1, !a.2) :: ds).getLast (List.cons_ne_nil _ _) = b :=
            Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans hUl)
          constructor
          · rw [← List.dropLast_append_getLast (List.cons_ne_nil (a.1, !a.2) ds),
              FreeGroup.invRev_append, hget]
            simp [FreeGroup.invRev]
          · simp [FreeGroup.invRev]
    · rintro ⟨a, b, hab, hall⟩
      have hSb_nonempty : ∃ w ∈ subgroupLanguage H, w.getLast? = some b := by
        obtain ⟨w, hw, hne⟩ := exists_nonempty_word_of_ne_bot hH
        rcases hall w hw hne with ⟨_, hb⟩ | ⟨hb_inv, _⟩
        · exact ⟨w, hw, hb⟩
        · refine ⟨FreeGroup.invRev w, invRev_mem_subgroupLanguage_iff.mpr hw, ?_⟩
          cases w with
          | nil => exact absurd rfl hne
          | cons d ds =>
            rw [List.head?_cons, Option.some.injEq] at hb_inv; subst hb_inv
            simp [FreeGroup.invRev]
      have hSa_nonempty : ∃ w ∈ subgroupLanguage H, w.getLast? = some a := by
        obtain ⟨w, hw, hb⟩ := hSb_nonempty
        have hne : w ≠ [] := by intro h0; simp [h0] at hb
        rcases hall w hw hne with ⟨ha_inv, _⟩ | ⟨_, ha⟩
        · refine ⟨FreeGroup.invRev w, invRev_mem_subgroupLanguage_iff.mpr hw, ?_⟩
          cases w with
          | nil => exact absurd rfl hne
          | cons d ds =>
            rw [List.head?_cons, Option.some.injEq] at ha_inv; subst ha_inv
            simp [FreeGroup.invRev]
        · exact ⟨w, hw, ha⟩
      have hcr : IsConjugacyReduced H := by
        obtain ⟨w₁, hw₁, ha⟩ := hSa_nonempty
        obtain ⟨w₂, hw₂, hb⟩ := hSb_nonempty
        exact (isConjugacyReduced_def H).mpr ⟨w₁, hw₁, w₂, hw₂, a, b, ha, hb, hab⟩
      refine ⟨hcr, ?_⟩
      by_contra hncyc
      classical
      have hex_u : ∃ n, ∃ u ∈ subgroupLanguage H, u.getLast? = some b ∧ u.length = n := by
        obtain ⟨w, hw, hb⟩ := hSb_nonempty; exact ⟨w.length, w, hw, hb, rfl⟩
      let n₁ := Nat.find hex_u
      obtain ⟨u, huL, hub, hu_len⟩ := Nat.find_spec hex_u
      have hu_min : ∀ w ∈ subgroupLanguage H, w.getLast? = some b → u.length ≤ w.length := by
        intro w hw hb; rw [hu_len]; exact Nat.find_min' hex_u ⟨w, hw, hb, rfl⟩
      have hu_ne : u ≠ [] := by intro h0; simp [h0] at hub
      have hu_head : u.head? = some (a.1, !a.2) := by
        rcases hall u huL hu_ne with ⟨hh, _⟩ | ⟨_, hl⟩
        · exact hh
        · exact absurd (Option.some.inj (hl.symm.trans hub)) hab
      let g₁ : FreeGroup α := FreeGroup.mk u
      have hg₁H : g₁ ∈ H := (mem_subgroupLanguage_iff.mp huL).2
      have hex_v_grp : ∃ h ∈ H, h ∉ Subgroup.zpowers g₁ := by
        by_contra h
        push Not at h
        apply hncyc
        refine ⟨⟨g₁, hg₁H⟩, fun ⟨x, hx⟩ ↦ ?_⟩
        obtain ⟨k, hk⟩ := h x hx
        exact ⟨k, Subtype.ext hk⟩
      have hex_v : ∃ n, ∃ v ∈ subgroupLanguage H,
          v.getLast? = some b ∧ FreeGroup.mk v ∉ Subgroup.zpowers g₁ ∧ v.length = n := by
        obtain ⟨h, hhH, hhn⟩ := hex_v_grp
        have hh1 : h ≠ 1 := fun h0 ↦ hhn (h0 ▸ Subgroup.one_mem _)
        have hw_mem : h.toWord ∈ subgroupLanguage H :=
          mem_subgroupLanguage_iff.mpr
            ⟨FreeGroup.isReduced_toWord, by rw [FreeGroup.mk_toWord]; exact hhH⟩
        have hw_ne : h.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hh1
        rcases hall h.toWord hw_mem hw_ne with ⟨_, hb⟩ | ⟨hb_inv, _⟩
        · exact ⟨h.toWord.length, h.toWord, hw_mem, hb,
            by rw [FreeGroup.mk_toWord]; exact hhn, rfl⟩
        · refine ⟨(FreeGroup.invRev h.toWord).length, FreeGroup.invRev h.toWord,
            invRev_mem_subgroupLanguage_iff.mpr hw_mem, ?_, ?_, rfl⟩
          · cases hw_c : h.toWord with
            | nil => exact absurd hw_c hw_ne
            | cons d ds =>
              rw [hw_c, List.head?_cons, Option.some.injEq] at hb_inv; subst hb_inv
              simp [FreeGroup.invRev]
          · rw [← FreeGroup.inv_mk, FreeGroup.mk_toWord, Subgroup.inv_mem_iff]; exact hhn
      let n₂ := Nat.find hex_v
      obtain ⟨v, hvL, hvb, hvn, hv_len⟩ := Nat.find_spec hex_v
      have hv_min : ∀ w ∈ subgroupLanguage H, w.getLast? = some b →
          FreeGroup.mk w ∉ Subgroup.zpowers g₁ → v.length ≤ w.length := by
        intro w hw hb hwn; rw [hv_len]; exact Nat.find_min' hex_v ⟨w, hw, hb, hwn, rfl⟩
      have hv_ne : v ≠ [] := by intro h0; simp [h0] at hvb
      have hv_head : v.head? = some (a.1, !a.2) := by
        rcases hall v hvL hv_ne with ⟨hh, _⟩ | ⟨_, hl⟩
        · exact hh
        · exact absurd (Option.some.inj (hl.symm.trans hvb)) hab
      obtain ⟨p, r, q, hinvv_eq, hu_eq, hpq_red, hpq_red_eq⟩ :=
        exists_split_reduce_append (mem_subgroupLanguage_iff.mp hvL).1.invRev
          (mem_subgroupLanguage_iff.mp huL).1
      set z := p ++ q
      have hz_mk : FreeGroup.mk z = (FreeGroup.mk v)⁻¹ * g₁ := by
        rw [← hpq_red_eq, FreeGroup.reduce.self, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      have hzH : FreeGroup.mk z ∈ H := by
        rw [hz_mk]; exact H.mul_mem (H.inv_mem (mem_subgroupLanguage_iff.mp hvL).2) hg₁H
      have hzL : z ∈ subgroupLanguage H := mem_subgroupLanguage_iff.mpr ⟨hpq_red, hzH⟩
      have hzn : FreeGroup.mk z ∉ Subgroup.zpowers g₁ := by
        intro hz_in
        rw [hz_mk] at hz_in
        have h1 : (FreeGroup.mk v)⁻¹ = ((FreeGroup.mk v)⁻¹ * g₁) * g₁⁻¹ := by simp
        have h2 : (FreeGroup.mk v)⁻¹ ∈ Subgroup.zpowers g₁ :=
          h1 ▸ Subgroup.mul_mem _ hz_in (Subgroup.inv_mem _ (Subgroup.mem_zpowers g₁))
        exact hvn ((Subgroup.inv_mem_iff _).mp h2)
      have hz_ne : z ≠ [] := by
        intro h0; apply hzn; rw [h0, ← FreeGroup.one_eq_mk]; exact Subgroup.one_mem _
      have hr_ne : r ≠ [] := by
        intro hr0
        subst hr0
        rw [List.append_nil] at hinvv_eq
        have hinv_nil : FreeGroup.invRev ([] : List (α × Bool)) = [] := rfl
        rw [hinv_nil, List.nil_append] at hu_eq
        have hp_last : p.getLast? = some a := by
          rw [← hinvv_eq]
          cases v with
          | nil => exact absurd rfl hv_ne
          | cons d ds =>
            rw [List.head?_cons, Option.some.injEq] at hv_head; subst hv_head
            simp [FreeGroup.invRev]
        have hq_head : q.head? = some (a.1, !a.2) := hu_eq ▸ hu_head
        have hp_ne : p ≠ [] := by intro h0; simp [h0] at hp_last
        have hq_ne : q ≠ [] := by intro h0; simp [h0] at hq_head
        have hinf : [a, (a.1, !a.2)] <:+: p ++ q := by
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons d ds =>
            rw [List.head?_cons, Option.some.injEq] at hq_head; subst hq_head
            have hget : p.getLast hp_ne = a :=
              Option.some.inj ((List.getLast?_eq_some_getLast hp_ne).symm.trans hp_last)
            refine ⟨p.dropLast, ds, ?_⟩
            nth_rw 2 [← List.dropLast_append_getLast hp_ne]
            simp [hget, List.append_assoc]
        have hbad := hpq_red.infix hinf
        simp [FreeGroup.IsReduced] at hbad
      have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hr_ne
      by_cases hp0 : p = []
      · subst hp0
        have hq_eq : z = q := rfl
        have hzq_len : z.length = q.length := rfl
        have hq_ne : q ≠ [] := hq_eq ▸ hz_ne
        have hq_last : q.getLast? = some b := by
          rw [← hub, hu_eq, List.getLast?_append_of_ne_nil _ hq_ne]
        have hle := hu_min z hzL (hq_eq ▸ hq_last)
        have hlen_u : u.length = r.length + q.length := by
          have := congrArg List.length hu_eq; simpa [FreeGroup.invRev] using this
        omega
      · by_cases hq0 : q = []
        · subst hq0
          have hp_eq : z = p := List.append_nil p
          have hp_head : p.head? = some (b.1, !b.2) := by
            have hinvv_head : (FreeGroup.invRev v).head? = some (b.1, !b.2) := by
              rw [← List.dropLast_append_getLast hv_ne, FreeGroup.invRev_append]
              have hget : v.getLast hv_ne = b :=
                Option.some.inj ((List.getLast?_eq_some_getLast hv_ne).symm.trans hvb)
              simp [FreeGroup.invRev, hget]
            rw [← hinvv_head, hinvv_eq, List.head?_append_of_ne_nil _ hp0]
          have hinvp_last : (FreeGroup.invRev p).getLast? = some b := by
            cases p with
            | nil => exact absurd rfl hp0
            | cons d ds =>
              rw [List.head?_cons, Option.some.injEq] at hp_head; subst hp_head
              simp [FreeGroup.invRev]
          have hinvp_n : FreeGroup.mk (FreeGroup.invRev p) ∉ Subgroup.zpowers g₁ := by
            rw [← FreeGroup.inv_mk, Subgroup.inv_mem_iff]; exact hp_eq ▸ hzn
          have hle := hv_min (FreeGroup.invRev p)
            (invRev_mem_subgroupLanguage_iff.mpr (hp_eq ▸ hzL)) hinvp_last hinvp_n
          have hlen_v : v.length = p.length + r.length := by
            have := congrArg List.length hinvv_eq; simpa [FreeGroup.invRev] using this
          have hlen_invp : (FreeGroup.invRev p).length = p.length := by simp [FreeGroup.invRev]
          omega
        · have hz_head : z.head? = some (b.1, !b.2) := by
            have hinvv_head : (FreeGroup.invRev v).head? = some (b.1, !b.2) := by
              rw [← List.dropLast_append_getLast hv_ne, FreeGroup.invRev_append]
              have hget : v.getLast hv_ne = b :=
                Option.some.inj ((List.getLast?_eq_some_getLast hv_ne).symm.trans hvb)
              simp [FreeGroup.invRev, hget]
            rw [List.head?_append_of_ne_nil _ hp0, ← hinvv_head, hinvv_eq,
              List.head?_append_of_ne_nil _ hp0]
          have hz_last : z.getLast? = some b := by
            rw [List.getLast?_append_of_ne_nil _ hq0, ← hub, hu_eq,
              List.getLast?_append_of_ne_nil _ hq0]
          rcases hall z hzL hz_ne with ⟨hh, _⟩ | ⟨_, hl⟩
          · have h1 := Option.some.inj (hh.symm.trans hz_head)
            apply hab
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
            simp only [Prod.mk.injEq] at h1 ⊢
            exact ⟨h1.1, by cases a2 <;> cases b2 <;> simp_all⟩
          · exact hab (Option.some.inj (hl.symm.trans hz_last))
  refine ⟨hiff, fun hcc ↦ ?_⟩
  classical
  obtain ⟨a, b, hab, hall⟩ := hiff.mp hcc
  have hSb : (H.subgroupGraph.base, b) ∈ hatDStateSet H := by
    rw [mem_hatDStateSet_base_iff_exists_word]
    obtain ⟨w, hw, hne⟩ := exists_nonempty_word_of_ne_bot hH
    rcases hall w hw hne with ⟨_, hb⟩ | ⟨hb_inv, _⟩
    · exact ⟨w, hw, hb⟩
    · refine ⟨FreeGroup.invRev w, invRev_mem_subgroupLanguage_iff.mpr hw, ?_⟩
      cases w with
      | nil => exact absurd rfl hne
      | cons d ds =>
        rw [List.head?_cons, Option.some.injEq] at hb_inv; subst hb_inv
        simp [FreeGroup.invRev]
  have hSa : (H.subgroupGraph.base, a) ∈ hatDStateSet H := by
    rw [mem_hatDStateSet_base_iff_exists_word]
    obtain ⟨w, hw, hb⟩ := (mem_hatDStateSet_base_iff_exists_word H b).mp hSb
    have hne : w ≠ [] := by intro h0; simp [h0] at hb
    rcases hall w hw hne with ⟨ha_inv, _⟩ | ⟨_, ha⟩
    · refine ⟨FreeGroup.invRev w, invRev_mem_subgroupLanguage_iff.mpr hw, ?_⟩
      cases w with
      | nil => exact absurd rfl hne
      | cons d ds =>
        rw [List.head?_cons, Option.some.injEq] at ha_inv; subst ha_inv
        simp [FreeGroup.invRev]
    · exact ⟨w, hw, ha⟩
  let s_a : CoreDHatState H := ⟨(H.subgroupGraph.base, a), hSa⟩
  let s_b : CoreDHatState H := ⟨(H.subgroupGraph.base, b), hSb⟩
  have hs_ne : s_a ≠ s_b := fun h ↦ hab (congrArg (fun q : CoreDHatState H ↦ q.val.2) h)
  have hsa_start : s_a ∈ (hatDNFA H).start := (hatDNFA_start H).symm ▸ rfl
  have hsb_start : s_b ∈ (hatDNFA H).start := (hatDNFA_start H).symm ▸ rfl
  have hstart_eq : (hatDNFA H).start = {s_a, s_b} := by
    ext q
    simp only [hatDNFA_start, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      have hm : (H.subgroupGraph.base, q.val.2) ∈ hatDStateSet H := hq ▸ q.2
      obtain ⟨w, hw, hl⟩ := (mem_hatDStateSet_base_iff_exists_word H q.val.2).mp hm
      have hne : w ≠ [] := by intro h0; simp [h0] at hl
      rcases hall w hw hne with ⟨_, hb⟩ | ⟨_, ha⟩
      · right; exact CoreDHatState.ext (Prod.ext hq (Option.some.inj (hl.symm.trans hb)))
      · left; exact CoreDHatState.ext (Prod.ext hq (Option.some.inj (hl.symm.trans ha)))
    · rintro (rfl | rfl) <;> rfl
  have hcard : Nat.card (hatDNFA H).start = 2 := by
    rw [hstart_eq]
    have hfin : ({s_a, s_b} : Set (CoreDHatState H)).Finite := Set.toFinite _
    rw [Nat.card_eq_card_finite_toFinset hfin]
    have hfs : hfin.toFinset = ({s_a, s_b} : Finset (CoreDHatState H)) := by ext x; simp
    rw [hfs, Finset.card_pair hs_ne]
  have hnil_eq : ∀ {q₁ q₂ : CoreDHatState H}, (hatDNFA H).Path q₁ q₂ [] → q₁ = q₂ := by
    intro q₁ q₂ p; cases p; rfl
  refine ⟨hcard, s_a, s_b, hs_ne, hstart_eq, ?_, ?_⟩
  · rintro ⟨w, ⟨p⟩⟩
    have hw_ne : w ≠ [] := fun h0 ↦ hs_ne (hnil_eq (h0 ▸ p))
    obtain ⟨hwL, hhead, hlast⟩ := (hatDNFA_start_path_iff hsa_start hsb_start hw_ne).mp ⟨p⟩
    rcases hall w hwL hw_ne with ⟨ha_inv, _⟩ | ⟨_, ha⟩
    · exact hhead ha_inv
    · exact hab (Option.some.inj (ha.symm.trans hlast))
  · rintro ⟨w, ⟨p⟩⟩
    have hw_ne : w ≠ [] := fun h0 ↦ hs_ne.symm (hnil_eq (h0 ▸ p))
    obtain ⟨hwL, hhead, hlast⟩ := (hatDNFA_start_path_iff hsb_start hsa_start hw_ne).mp ⟨p⟩
    rcases hall w hwL hw_ne with ⟨_, hb⟩ | ⟨hb_inv, _⟩
    · exact hab (Option.some.inj (hlast.symm.trans hb))
    · exact hhead hb_inv

private lemma hatDNFA_start_isEmpty_bot :
    IsEmpty (hatDNFA (⊥ : Subgroup (FreeGroup α))).start := by
  classical
  refine ⟨fun ⟨q, _⟩ ↦ ?_⟩
  obtain ⟨e, _, _⟩ := (mem_hatDStateSet_iff ⊥ q.val).mp q.2
  obtain ⟨p, _, _, hp_red, hdarts, _, _⟩ := exists_reduced_closed_path_mem_once ⊥ e
  have hword_red :=
    (⊥ : Subgroup (FreeGroup α)).subgroupGraph_isFolded.isReduced_word _ p hp_red
  have hmem : FreeGroup.mk ((⊥ : Subgroup (FreeGroup α)).subgroupGraph.word p) ∈
      (⊥ : Subgroup (FreeGroup α)) := by
    have hsub := (⊥ : Subgroup (FreeGroup α)).subgroupGraph.read_mem_subgroup p
    rwa [(⊥ : Subgroup (FreeGroup α)).subgroupGraph_subgroup,
      (⊥ : Subgroup (FreeGroup α)).subgroupGraph.read_eq_mk_word] at hsub
  have hw0 : (⊥ : Subgroup (FreeGroup α)).subgroupGraph.word p = [] := by
    have h1 := FreeGroup.toWord_eq_nil_iff.mpr (Subgroup.mem_bot.mp hmem)
    rwa [FreeGroup.toWord_mk, hword_red.reduce_eq] at h1
  cases p with
  | nil => simp at hdarts
  | cons _ _ => simp [(⊥ : Subgroup (FreeGroup α)).subgroupGraph.word_cons] at hw0

/-- **Theorem `thm-ergodicity` (§5.4, L612–616)**: `hatDNFA H` is ergodic iff `H` is conjugacy
reduced and non-cyclic. -/
theorem thm_ergodicity (H : Subgroup (FreeGroup α)) :
    NFAIsErgodic (hatDNFA H) ↔ IsConjugacyReduced H ∧ ¬ IsCyclic H := by
  classical
  have hnil_eq : ∀ {q₁ q₂ : CoreDHatState H}, (hatDNFA H).Path q₁ q₂ [] → q₁ = q₂ := by
    intro q₁ q₂ p; cases p; rfl
  constructor
  · intro herg
    obtain ⟨⟨q_ne⟩, hconn⟩ := (nfaIsErgodic_def (hatDNFA H)).mp herg
    have hH : H ≠ ⊥ := by
      rintro rfl
      obtain ⟨e, _, _⟩ := (mem_hatDStateSet_iff ⊥ q_ne.val).mp q_ne.2
      obtain ⟨p, _, _, hp_red, hdarts, _, _⟩ := exists_reduced_closed_path_mem_once ⊥ e
      have hword_red :=
        (⊥ : Subgroup (FreeGroup α)).subgroupGraph_isFolded.isReduced_word _ p hp_red
      have hmem : FreeGroup.mk ((⊥ : Subgroup (FreeGroup α)).subgroupGraph.word p) ∈
          (⊥ : Subgroup (FreeGroup α)) := by
        have hsub := (⊥ : Subgroup (FreeGroup α)).subgroupGraph.read_mem_subgroup p
        rwa [(⊥ : Subgroup (FreeGroup α)).subgroupGraph_subgroup,
          (⊥ : Subgroup (FreeGroup α)).subgroupGraph.read_eq_mk_word] at hsub
      have hw0 : (⊥ : Subgroup (FreeGroup α)).subgroupGraph.word p = [] := by
        have h1 := FreeGroup.toWord_eq_nil_iff.mpr (Subgroup.mem_bot.mp hmem)
        rwa [FreeGroup.toWord_mk, hword_red.reduce_eq] at h1
      cases p with
      | nil => simp at hdarts
      | cons _ _ => simp [(⊥ : Subgroup (FreeGroup α)).subgroupGraph.word_cons] at hw0
    have hcr : IsConjugacyReduced H := by
      by_contra hncr
      have hcard1 : Nat.card (hatDNFA H).start = 1 := (prop_1 hH).1.mpr hncr
      obtain ⟨s, hs⟩ := hatDNFA_start_nonempty_of_ne_bot hH
      obtain ⟨e, _, hlab_e⟩ := (mem_hatDStateSet_iff H s.val).mp s.2
      let s' := CoreDHatState.mk_dart H (H.subgroupGraph.graph.rev e)
      have hs_ne : s ≠ s' := by
        intro heq
        have hlab := congrArg (fun q : CoreDHatState H ↦ q.val.2.2) heq
        dsimp only [s'] at hlab
        rw [CoreDHatState.val_mk_dart, H.subgroupGraph.label_rev, hlab_e] at hlab
        cases s.val.2.2 <;> simp at hlab
      obtain ⟨w, ⟨pw⟩⟩ := hconn s s'
      cases w with
      | nil => exact hs_ne (hnil_eq pw)
      | cons b u =>
        obtain ⟨⟨r, hr⟩, _⟩ := nfaPathConsEquiv (hatDNFA H) s s' b u pw
        exact (prop_1 hH).2 hcard1 s hs b r hr
    have hncyc : ¬ IsCyclic H := by
      intro hcyc
      obtain ⟨_, s_a, s_b, _, _, hno, _⟩ := (prop_2 hH).2 ⟨hcr, hcyc⟩
      exact hno (hconn s_a s_b)
    exact ⟨hcr, hncyc⟩
  · rintro ⟨hcr, hncyc⟩
    have hess : NFAIsEssential (hatDNFA H) := (lem_essentiality_of_hatD hcr).1
    have hstart_ne : ((hatDNFA H).start).Nonempty := hatDNFA_start_nonempty_of_ne_bot hcr.ne_bot
    obtain ⟨s₀, _⟩ := hstart_ne
    have hstart_conn : ∀ s₁ ∈ (hatDNFA H).start, ∀ s₂ ∈ (hatDNFA H).start,
        ∃ w, Nonempty ((hatDNFA H).Path s₁ s₂ w) := by
      intro s₁ hs₁ s₂ hs₂
      by_cases h12 : s₁ = s₂
      · subst h12; exact ⟨[], ⟨NFA.Path.nil s₁⟩⟩
      · have hne_lab : s₁.val.2 ≠ s₂.val.2 := by
          intro h; apply h12
          rw [hatDNFA_start, Set.mem_ofPred_eq] at hs₁ hs₂
          exact CoreDHatState.ext (Prod.ext (hs₁.trans hs₂.symm) h)
        set b := s₂.val.2
        have hmb : (H.subgroupGraph.base, b) ∈ hatDStateSet H := by
          rw [hatDNFA_start, Set.mem_ofPred_eq] at hs₂; exact hs₂ ▸ s₂.2
        obtain ⟨u_w, huL, hu_last⟩ := (mem_hatDStateSet_base_iff_exists_word H b).mp hmb
        have hu_ne : u_w ≠ [] := by intro h0; simp [h0] at hu_last
        have hbinv_ne : (b.1, !b.2) ≠ (s₁.val.2.1, !s₁.val.2.2) := by
          intro h; apply hne_lab
          have hf := congrArg Prod.fst h
          have hs := congrArg Prod.snd h
          dsimp only at hf hs
          refine Prod.ext hf.symm ?_
          cases hb2 : b.2 <;> cases hs2 : s₁.val.2.2 <;> simp_all
        by_cases hu_head : u_w.head? = some (b.1, !b.2)
        · exact ⟨u_w, (hatDNFA_start_path_iff hs₁ hs₂ hu_ne).mpr
            ⟨huL, fun hh ↦ hbinv_ne (Option.some.inj (hu_head.symm.trans hh)), hu_last⟩⟩
        · let u : FreeGroup α := FreeGroup.mk u_w
          have hu_toWord : u.toWord = u_w := by
            rw [FreeGroup.toWord_mk, (mem_subgroupLanguage_iff.mp huL).1.reduce_eq]
          have hu1 : u ≠ 1 := fun h0 ↦ hu_ne (hu_toWord ▸ FreeGroup.toWord_eq_nil_iff.mpr h0)
          have hu_cr : FreeGroup.IsCyclicallyReduced u.toWord := by
            rw [hu_toWord, FreeGroup.isCyclicallyReduced_iff]
            refine ⟨(mem_subgroupLanguage_iff.mp huL).1, fun x hx y hy h1 ↦ ?_⟩
            rw [hu_last, Option.mem_def, Option.some.injEq] at hx; subst hx
            by_contra h2; apply hu_head
            rw [Option.mem_def] at hy; rw [hy]; congr 1
            refine Prod.ext h1.symm ?_
            cases hb2 : b.2 <;> cases hy2 : y.2 <;> simp_all
          obtain ⟨v, hvH, hnc⟩ : ∃ v ∈ H, ¬ Commute u v := by
            by_contra hall
            push Not at hall
            have _ : IsMulCommutative H := ⟨⟨fun x y ↦ Subtype.ext (by
              have hx : Commute x.1 u := (hall x.1 x.2).symm
              have hy : Commute u y.1 := hall y.1 y.2
              exact IsFreeGroup.commute_of_commute hu1 hx hy)⟩⟩
            exact hncyc (Subgroup.isCyclic_of_isMulCommutative H)
          let n : ℕ := v.toWord.length + 2
          let g : FreeGroup α := u ^ (-(n : ℤ)) * v * u ^ (n : ℤ)
          have hgH : g ∈ H := H.mul_mem
            (H.mul_mem (H.zpow_mem (mem_subgroupLanguage_iff.mp huL).2 _) hvH)
            (H.zpow_mem (mem_subgroupLanguage_iff.mp huL).2 _)
          obtain ⟨hwh, hwl⟩ := conj_word_head_last_of_not_commute hu_cr (hu_toWord ▸ hu_last) hnc
          have hwh_g : g.toWord.head? = some (b.1, !b.2) := hwh
          have hwl_g : g.toWord.getLast? = some b := hwl
          have hw_ne : g.toWord ≠ [] := by intro h0; rw [h0] at hwl_g; simp at hwl_g
          have hwL : g.toWord ∈ subgroupLanguage H :=
            mem_subgroupLanguage_iff.mpr
              ⟨FreeGroup.isReduced_toWord, by rw [FreeGroup.mk_toWord]; exact hgH⟩
          exact ⟨g.toWord, (hatDNFA_start_path_iff hs₁ hs₂ hw_ne).mpr
            ⟨hwL, fun hh ↦ hbinv_ne (Option.some.inj (hwh_g.symm.trans hh)), hwl_g⟩⟩
    refine (nfaIsErgodic_def (hatDNFA H)).mpr ⟨⟨s₀⟩, fun q₁ q₂ ↦ ?_⟩
    obtain ⟨_, _, t₁, ht₁, _, w₁, _, ⟨p₁⟩⟩ := (nfaIsEssential_def (hatDNFA H)).mp hess q₁
    obtain ⟨s₂, hs₂, _, _, w₂, _, ⟨p₂⟩, _⟩ := (nfaIsEssential_def (hatDNFA H)).mp hess q₂
    have ht₁_start : t₁ ∈ (hatDNFA H).start := by
      simpa only [hatDNFA_start, hatDNFA_accept] using ht₁
    obtain ⟨w, ⟨pw⟩⟩ := hstart_conn t₁ ht₁_start s₂ hs₂
    exact ⟨w₁ ++ w ++ w₂, ⟨nfaPathAppend (hatDNFA H) (nfaPathAppend (hatDNFA H) p₁ pw) p₂⟩⟩

/-- **Corollary (§5.4, L633–635)**: If `2 < Nat.card (hatDNFA H).start`, then `hatDNFA H` is
ergodic. -/
theorem cor_initial_gt_two {H : Subgroup (FreeGroup α)}
    (hcard : 2 < Nat.card (hatDNFA H).start) : NFAIsErgodic (hatDNFA H) := by
  have hH : H ≠ ⊥ := by
    rintro rfl
    have _ := hatDNFA_start_isEmpty_bot (α := α)
    rw [Nat.card_of_isEmpty] at hcard; omega
  have hcr : IsConjugacyReduced H := by
    by_contra hncr; have h1 := (prop_1 hH).1.mpr hncr; omega
  have hncyc : ¬ IsCyclic H := by
    intro hcyc; have h2 := ((prop_2 hH).2 ⟨hcr, hcyc⟩).1; omega
  exact (thm_ergodicity H).mpr ⟨hcr, hncyc⟩

/-- Reversible partial core evaluation preserves endpoints under `FreeGroup.invRev`. -/
theorem PartialDFA.evalFrom_invRev_of_reversible {V : Type*}
    (M : PartialDFA (α × Bool) V)
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u) :
    ∀ {w : List (α × Bool)} {u v : V},
      M.evalFrom u w = some v → M.evalFrom v (FreeGroup.invRev w) = some u
  | [], u, v, h => by
    rw [PartialDFA.evalFrom_nil, Option.some.injEq] at h; subst h; rfl
  | x :: xs, u, v, h => by
    rw [PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hxs⟩ := h
    have hih := PartialDFA.evalFrom_invRev_of_reversible M hrev hxs
    have hinv_cons : FreeGroup.invRev (x :: xs) = FreeGroup.invRev xs ++ [(x.1, !x.2)] := by
      simp [FreeGroup.invRev]
    rw [hinv_cons, PartialDFA.evalFrom_append, hih, Option.bind_some, PartialDFA.evalFrom_cons,
      (hrev u m x).mp hm, Option.bind_some, PartialDFA.evalFrom_nil]

/-- Subgroup of `FreeGroup α` recognized at `M.start` by a reversible partial core `M`. -/
def reversibleCoreSubgroup [DecidableEq α] {V : Type*}
    (M : PartialDFA (α × Bool) V)
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u) :
    Subgroup (FreeGroup α) where
  carrier := {g | M.evalFrom M.start g.toWord = some M.start}
  one_mem' := by simp
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, FreeGroup.toWord_inv]
    exact M.evalFrom_invRev_of_reversible hrev hg
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [Set.mem_ofPred_eq] at hg₁ hg₂ ⊢
    obtain ⟨p, r, q, h1, h2, _, hpq_eq⟩ :=
      exists_split_reduce_append (FreeGroup.isReduced_toWord (x := g₁))
        (FreeGroup.isReduced_toWord (x := g₂))
    have hprod_word : (g₁ * g₂).toWord = p ++ q := by
      rw [← FreeGroup.mk_toWord (x := g₁), ← FreeGroup.mk_toWord (x := g₂), FreeGroup.mul_mk,
        FreeGroup.toWord_mk, hpq_eq]
    rw [h1, PartialDFA.evalFrom_append, Option.bind_eq_some_iff] at hg₁
    obtain ⟨m, hp, hr⟩ := hg₁
    have hinv_r := M.evalFrom_invRev_of_reversible hrev hr
    rw [h2, PartialDFA.evalFrom_append, hinv_r, Option.bind_some] at hg₂
    rw [hprod_word, PartialDFA.evalFrom_append, hp, Option.bind_some]
    exact hg₂

@[simp]
theorem mem_reversibleCoreSubgroup_iff [DecidableEq α] {V : Type*}
    (M : PartialDFA (α × Bool) V)
    (hrev : ∀ u v x, M.step u x = some v ↔ M.step v (x.1, !x.2) = some u)
    (g : FreeGroup α) :
    g ∈ reversibleCoreSubgroup M hrev ↔ M.evalFrom M.start g.toWord = some M.start := Iff.rfl

/-- **Sharp Repaired Characterization for Remark §5.4 (L637–639)**:
Whenever `Nat.card (hatDNFA H).start = 2` and `¬ IsCyclic H`, there exist distinct letters
`a ≠ b` in `α × Bool` such that `(hatDNFA H).start` has labels `{a, b}`, every nonempty word in
`subgroupLanguage H` starts in `{a⁻¹, b⁻¹}` and ends in `{a, b}`, and inclusively all four
endpoint pairs `(a⁻¹, a)`, `(a⁻¹, b)`, `(b⁻¹, a)`, `(b⁻¹, b)` occur in `subgroupLanguage H`. -/
theorem start_card_eq_two_of_not_isCyclic {H : Subgroup (FreeGroup α)}
    (hcard : Nat.card (hatDNFA H).start = 2) (hncyc : ¬ IsCyclic H) :
    ∃ a b : α × Bool, a ≠ b ∧
      (∀ w ∈ subgroupLanguage H, w ≠ [] →
        (w.head? = some (a.1, !a.2) ∨ w.head? = some (b.1, !b.2)) ∧
        (w.getLast? = some a ∨ w.getLast? = some b)) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (a.1, !a.2) ∧ w.getLast? = some a) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (a.1, !a.2) ∧ w.getLast? = some b) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (b.1, !b.2) ∧ w.getLast? = some a) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (b.1, !b.2) ∧ w.getLast? = some b) := by
  have hH : H ≠ ⊥ := by
    rintro rfl
    have _ := hatDNFA_start_isEmpty_bot (α := α)
    rw [Nat.card_of_isEmpty] at hcard; omega
  have hcr : IsConjugacyReduced H := by
    by_contra hncr; have h1 := (prop_1 hH).1.mpr hncr; omega
  have herg : NFAIsErgodic (hatDNFA H) := (thm_ergodicity H).mpr ⟨hcr, hncyc⟩
  classical
  have hfin : Finite (hatDNFA H).start := Nat.finite_of_card_ne_zero (by omega)
  have _ := Fintype.ofFinite (hatDNFA H).start
  have hcard_fin : (Finset.univ : Finset (hatDNFA H).start).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨s₁, s₂, hs_ne, huniv_fs⟩ := Finset.card_eq_two.mp hcard_fin
  have huniv : ∀ sc : (hatDNFA H).start, sc = s₁ ∨ sc = s₂ := by
    intro sc
    have hmem : sc ∈ (Finset.univ : Finset (hatDNFA H).start) := Finset.mem_univ sc
    simpa [huniv_fs] using hmem
  set a := s₁.1.val.2
  set b := s₂.1.val.2
  have hab : a ≠ b := by
    intro h; apply hs_ne
    let q₁ : CoreDHatState H := s₁.1
    let q₂ : CoreDHatState H := s₂.1
    have h1 : q₁ ∈ (hatDNFA H).start := s₁.2
    have h2 : q₂ ∈ (hatDNFA H).start := s₂.2
    rw [hatDNFA_start, Set.mem_ofPred_eq] at h1 h2
    exact Subtype.ext (CoreDHatState.ext (Prod.ext (h1.trans h2.symm) h))
  have hlast_ab : ∀ w ∈ subgroupLanguage H, w ≠ [] →
      w.getLast? = some a ∨ w.getLast? = some b := by
    intro w hw hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hne)
    have hmc : (H.subgroupGraph.base, c) ∈ hatDStateSet H :=
      (mem_hatDStateSet_base_iff_exists_word H c).mpr ⟨w, hw, hc⟩
    let sc : (hatDNFA H).start :=
      ⟨⟨(H.subgroupGraph.base, c), hmc⟩, (hatDNFA_start H).symm ▸ rfl⟩
    have hsc_lab : sc.1.val.2 = c := rfl
    rcases huniv sc with h1 | h2
    · left; rw [hc, ← hsc_lab, congrArg (fun z : (hatDNFA H).start ↦ z.1.val.2) h1]
    · right; rw [hc, ← hsc_lab, congrArg (fun z : (hatDNFA H).start ↦ z.1.val.2) h2]
  have hhead_ab : ∀ w ∈ subgroupLanguage H, w ≠ [] →
      w.head? = some (a.1, !a.2) ∨ w.head? = some (b.1, !b.2) := by
    intro w hw hne
    have hinv_ne : FreeGroup.invRev w ≠ [] := by
      intro h0; exact hne (by simpa [FreeGroup.invRev] using h0)
    rcases hlast_ab (FreeGroup.invRev w) (invRev_mem_subgroupLanguage_iff.mpr hw) hinv_ne with
        hl | hl
    · left
      cases w with
      | nil => exact absurd rfl hne
      | cons d ds =>
        have hinv_cons : FreeGroup.invRev (d :: ds) = FreeGroup.invRev ds ++ [(d.1, !d.2)] := by
          simp [FreeGroup.invRev]
        rw [hinv_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hl
        have hf := congrArg Prod.fst hl
        have hs := congrArg Prod.snd hl
        dsimp only at hf hs
        rw [List.head?_cons, Option.some.injEq]
        refine Prod.ext hf ?_
        cases hd2 : d.2 <;> cases ha2 : a.2 <;> simp_all
    · right
      cases w with
      | nil => exact absurd rfl hne
      | cons d ds =>
        have hinv_cons : FreeGroup.invRev (d :: ds) = FreeGroup.invRev ds ++ [(d.1, !d.2)] := by
          simp [FreeGroup.invRev]
        rw [hinv_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hl
        have hf := congrArg Prod.fst hl
        have hs := congrArg Prod.snd hl
        dsimp only at hf hs
        rw [List.head?_cons, Option.some.injEq]
        refine Prod.ext hf ?_
        cases hd2 : d.2 <;> cases hb2 : b.2 <;> simp_all
  have hnil_eq : ∀ {q₁ q₂ : CoreDHatState H}, (hatDNFA H).Path q₁ q₂ [] → q₁ = q₂ := by
    intro q₁ q₂ p; cases p; rfl
  obtain ⟨_, hconn⟩ := (nfaIsErgodic_def (hatDNFA H)).mp herg
  obtain ⟨w₁₂, ⟨p₁₂⟩⟩ := hconn s₁.1 s₂.1
  obtain ⟨w₂₁, ⟨p₂₁⟩⟩ := hconn s₂.1 s₁.1
  have hs12_ne : s₁.1 ≠ s₂.1 := fun h ↦ hs_ne (Subtype.ext h)
  have hw₁₂_ne : w₁₂ ≠ [] := fun h0 ↦ hs12_ne (hnil_eq (h0 ▸ p₁₂))
  have hw₂₁_ne : w₂₁ ≠ [] := fun h0 ↦ hs12_ne.symm (hnil_eq (h0 ▸ p₂₁))
  let p₁₁ := nfaPathAppend (hatDNFA H) p₁₂ p₂₁
  let p₂₂ := nfaPathAppend (hatDNFA H) p₂₁ p₁₂
  have hw₁₁_ne : w₁₂ ++ w₂₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hw₁₂_ne w₂₁
  have hw₂₂_ne : w₂₁ ++ w₁₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hw₂₁_ne w₁₂
  obtain ⟨hL₂₁, hh₂₁, hl₂₁⟩ := (hatDNFA_start_path_iff s₂.2 s₁.2 hw₂₁_ne).mp ⟨p₂₁⟩
  obtain ⟨hL₂₂, hh₂₂, hl₂₂⟩ := (hatDNFA_start_path_iff s₂.2 s₂.2 hw₂₂_ne).mp ⟨p₂₂⟩
  obtain ⟨hL₁₁, hh₁₁, hl₁₁⟩ := (hatDNFA_start_path_iff s₁.2 s₁.2 hw₁₁_ne).mp ⟨p₁₁⟩
  obtain ⟨hL₁₂, hh₁₂, hl₁₂⟩ := (hatDNFA_start_path_iff s₁.2 s₂.2 hw₁₂_ne).mp ⟨p₁₂⟩
  refine ⟨a, b, hab, fun w hw hne ↦ ⟨hhead_ab w hw hne, hlast_ab w hw hne⟩,
    ⟨w₂₁, hL₂₁, (hhead_ab w₂₁ hL₂₁ hw₂₁_ne).resolve_right hh₂₁, hl₂₁⟩,
    ⟨w₂₁ ++ w₁₂, hL₂₂, (hhead_ab _ hL₂₂ hw₂₂_ne).resolve_right hh₂₂, hl₂₂⟩,
    ⟨w₁₂ ++ w₂₁, hL₁₁, (hhead_ab _ hL₁₁ hw₁₁_ne).resolve_left hh₁₁, hl₁₁⟩,
    ⟨w₁₂, hL₁₂, (hhead_ab w₁₂ hL₁₂ hw₁₂_ne).resolve_left hh₁₂, hl₁₂⟩⟩

/-- Symmetric special case of `start_card_eq_two_of_not_isCyclic` when the two initial labels are
inverses `{a, a⁻¹}` (recovering the four endpoint forms of Remark §5.4, L638). -/
theorem start_card_eq_two_of_not_isCyclic_symm {H : Subgroup (FreeGroup α)}
    {a : α × Bool} (ha : (H.subgroupGraph.base, a) ∈ hatDStateSet H)
    (hainv : (H.subgroupGraph.base, (a.1, !a.2)) ∈ hatDStateSet H)
    (hcard : Nat.card (hatDNFA H).start = 2) (hncyc : ¬ IsCyclic H) :
    (∀ w ∈ subgroupLanguage H, w ≠ [] →
      (w.head? = some a ∨ w.head? = some (a.1, !a.2)) ∧
      (w.getLast? = some a ∨ w.getLast? = some (a.1, !a.2))) ∧
    (∃ w ∈ subgroupLanguage H, w.head? = some a ∧ w.getLast? = some a) ∧
    (∃ w ∈ subgroupLanguage H, w.head? = some a ∧ w.getLast? = some (a.1, !a.2)) ∧
    (∃ w ∈ subgroupLanguage H, w.head? = some (a.1, !a.2) ∧ w.getLast? = some (a.1, !a.2)) ∧
    (∃ w ∈ subgroupLanguage H, w.head? = some (a.1, !a.2) ∧ w.getLast? = some a) := by
  obtain ⟨x, y, _, hall, h1, h2, h3, h4⟩ := start_card_eq_two_of_not_isCyclic hcard hncyc
  obtain ⟨w_a, hw_a, hl_a⟩ := (mem_hatDStateSet_base_iff_exists_word H a).mp ha
  obtain ⟨w_i, hw_i, hl_i⟩ := (mem_hatDStateSet_base_iff_exists_word H (a.1, !a.2)).mp hainv
  have hwa_ne : w_a ≠ [] := by intro h0; simp [h0] at hl_a
  have hwi_ne : w_i ≠ [] := by intro h0; simp [h0] at hl_i
  have ha_ne_inv : a ≠ (a.1, !a.2) := by rcases a with ⟨_, _ | _⟩ <;> simp
  have hx_mem := (hall w_a hw_a hwa_ne).2
  have hy_mem := (hall w_i hw_i hwi_ne).2
  rw [hl_a, Option.some.injEq, Option.some.injEq] at hx_mem
  rw [hl_i, Option.some.injEq, Option.some.injEq] at hy_mem
  rcases hx_mem with rfl | rfl <;> rcases hy_mem with hEq | hEq
  · exact absurd hEq.symm ha_ne_inv
  · subst hEq
    refine ⟨fun w hw hne ↦ ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hh, hl⟩ := hall w hw hne
      exact ⟨by simpa [or_comm] using hh, hl⟩
    · simpa using h3
    · simpa using h4
    · simpa using h2
    · simpa using h1
  · subst hEq
    refine ⟨fun w hw hne ↦ ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hh, hl⟩ := hall w hw hne
      exact ⟨by simpa using hh, by simpa [or_comm] using hl⟩
    · simpa using h2
    · simpa using h1
    · simpa using h3
    · simpa using h4
  · exact absurd hEq.symm ha_ne_inv

private def lollipopPairCore : PartialDFA (Fin 2 × Bool) (Fin 3) where
  step
    | 0, (0, false) => some 1
    | 0, (1, false) => some 2
    | 0, _ => none
    | 1, (0, true) => some 0
    | 1, (1, _) => some 1
    | 1, (0, false) => none
    | 2, (1, true) => some 0
    | 2, (0, _) => some 2
    | 2, (1, false) => none
  start := 0
  accept := {0}

private lemma lollipopPairCore_reversible :
    ∀ u v : Fin 3, ∀ x : Fin 2 × Bool,
      lollipopPairCore.step u x = some v ↔ lollipopPairCore.step v (x.1, !x.2) = some u := by
  decide

private lemma lollipopPairCore_step_zero_eq_some {d : Fin 2 × Bool} {m : Fin 3}
    (hm : lollipopPairCore.step 0 d = some m) : d = (0, false) ∨ d = (1, false) := by
  revert d m; decide

/-- **Formalization Note #5 (Remark §5.4, L637–639)**: The subgroup `H = ⟨a⁻¹ b a, b⁻¹ a b⟩ ≤ F₂`
is finitely generated, nontrivial, conjugacy reduced, and non-cyclic, and satisfies
`Nat.card (hatDNFA H).start = 2`, yet no single generator letter `x ∈ α × Bool` has every nonempty
word of `subgroupLanguage H` ending in `{x, x⁻¹}` (since words end in `{a, b}` with `b ∉ {a, a⁻¹}`).
-/
theorem erratum_remark_initial_two_counterexample :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.closure {a⁻¹ * b * a, b⁻¹ * a * b}
    H.FG ∧ H ≠ ⊥ ∧ IsConjugacyReduced H ∧ ¬ IsCyclic H ∧
      Nat.card (hatDNFA H).start = 2 ∧
      ¬ ∃ x : Fin 2 × Bool, ∀ w ∈ subgroupLanguage H, w ≠ [] →
        w.getLast? = some x ∨ w.getLast? = some (x.1, !x.2) := by
  classical
  intro a b H
  let g₁ : FreeGroup (Fin 2) := a⁻¹ * b * a
  let g₂ : FreeGroup (Fin 2) := b⁻¹ * a * b
  have hfg : H.FG := (Subgroup.fg_iff H).mpr ⟨{g₁, g₂}, rfl, Set.toFinite _⟩
  have hg₁_mem : g₁ ∈ H := Subgroup.subset_closure (by simp [g₁])
  have hg₂_mem : g₂ ∈ H := Subgroup.subset_closure (by simp [g₂])
  let w₁ : List (Fin 2 × Bool) := [(0, false), (1, true), (0, true)]
  let w₂ : List (Fin 2 × Bool) := [(1, false), (0, true), (1, true)]
  have hw₁_mk : FreeGroup.mk w₁ = g₁ := by decide
  have hw₂_mk : FreeGroup.mk w₂ = g₂ := by decide
  have hw₁_red : FreeGroup.IsReduced w₁ := FreeGroup.IsReduced.of_reduce_eq (by decide)
  have hw₂_red : FreeGroup.IsReduced w₂ := FreeGroup.IsReduced.of_reduce_eq (by decide)
  have hw₁_L : w₁ ∈ subgroupLanguage H :=
    mem_subgroupLanguage_iff.mpr ⟨hw₁_red, hw₁_mk ▸ hg₁_mem⟩
  have hw₂_L : w₂ ∈ subgroupLanguage H :=
    mem_subgroupLanguage_iff.mpr ⟨hw₂_red, hw₂_mk ▸ hg₂_mem⟩
  have hg₁_word : g₁.toWord = w₁ := by rw [← hw₁_mk, FreeGroup.toWord_mk, hw₁_red.reduce_eq]
  have hg₂_word : g₂.toWord = w₂ := by rw [← hw₂_mk, FreeGroup.toWord_mk, hw₂_red.reduce_eq]
  have hcr : IsConjugacyReduced H :=
    (isConjugacyReduced_def H).mpr ⟨w₁, hw₁_L, w₂, hw₂_L, (0, true), (1, true), rfl, rfl,
      by decide⟩
  have hH : H ≠ ⊥ := hcr.ne_bot
  have hncyc : ¬ IsCyclic H := by
    intro hcyc
    obtain ⟨c, hc⟩ := hcyc
    obtain ⟨m, hm⟩ := hc ⟨g₁, hg₁_mem⟩
    obtain ⟨n, hn⟩ := hc ⟨g₂, hg₂_mem⟩
    have hcomm : g₁ * g₂ = g₂ * g₁ := by
      have hm' : (c : FreeGroup (Fin 2)) ^ m = g₁ := congrArg Subtype.val hm
      have hn' : (c : FreeGroup (Fin 2)) ^ n = g₂ := congrArg Subtype.val hn
      rw [← hm', ← hn', ← zpow_add, ← zpow_add, add_comm]
    have hne_comm : g₁ * g₂ ≠ g₂ * g₁ := by decide
    exact hne_comm hcomm
  have hsub : H ≤ reversibleCoreSubgroup lollipopPairCore lollipopPairCore_reversible := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change lollipopPairCore.evalFrom 0 g₁.toWord = some 0
      rw [hg₁_word]; decide
    · change lollipopPairCore.evalFrom 0 g₂.toWord = some 0
      rw [hg₂_word]; decide
  have hlast_only : ∀ w ∈ subgroupLanguage H, w ≠ [] →
      w.getLast? = some (0, true) ∨ w.getLast? = some (1, true) := by
    intro w hw hne
    obtain ⟨hw_red, hw_mem⟩ := mem_subgroupLanguage_iff.mp hw
    have hev : lollipopPairCore.evalFrom 0 (FreeGroup.mk w).toWord = some 0 := hsub hw_mem
    rw [FreeGroup.toWord_mk, hw_red.reduce_eq] at hev
    have hinv := lollipopPairCore.evalFrom_invRev_of_reversible lollipopPairCore_reversible hev
    have hinv_ne : FreeGroup.invRev w ≠ [] := by
      intro h0; exact hne (by simpa [FreeGroup.invRev] using h0)
    cases hrev_eq : FreeGroup.invRev w with
    | nil => exact absurd hrev_eq hinv_ne
    | cons d ds =>
      rw [hrev_eq, PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at hinv
      obtain ⟨m, hm, _⟩ := hinv
      have hd := lollipopPairCore_step_zero_eq_some hm
      have hlast_w : w.getLast? = some (d.1, !d.2) := by
        have h1 : (FreeGroup.invRev (FreeGroup.invRev w)).getLast? =
            some (d.1, !d.2) := by
          rw [hrev_eq]; simp [FreeGroup.invRev]
        simpa [FreeGroup.invRev_invRev] using h1
      rcases hd with rfl | rfl
      · left; exact hlast_w
      · right; exact hlast_w
  let s₀ : CoreDHatState H := ⟨(H.subgroupGraph.base, (0, true)),
    (mem_hatDStateSet_base_iff_exists_word H (0, true)).mpr ⟨w₁, hw₁_L, rfl⟩⟩
  let s₁ : CoreDHatState H := ⟨(H.subgroupGraph.base, (1, true)),
    (mem_hatDStateSet_base_iff_exists_word H (1, true)).mpr ⟨w₂, hw₂_L, rfl⟩⟩
  have hs_ne : s₀ ≠ s₁ := fun h ↦ by
    have hv : ((0 : Fin 2), true) = (1, true) := congrArg (fun q : CoreDHatState H ↦ q.val.2) h
    exact absurd hv (by decide)
  have hstart_eq : (hatDNFA H).start = {s₀, s₁} := by
    ext q
    simp only [hatDNFA_start, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      have hm : (H.subgroupGraph.base, q.val.2) ∈ hatDStateSet H := hq ▸ q.2
      obtain ⟨w, hw, hl⟩ := (mem_hatDStateSet_base_iff_exists_word H q.val.2).mp hm
      have hne : w ≠ [] := by intro h0; simp [h0] at hl
      rcases hlast_only w hw hne with h0 | h1
      · left; exact CoreDHatState.ext (Prod.ext hq (Option.some.inj (hl.symm.trans h0)))
      · right; exact CoreDHatState.ext (Prod.ext hq (Option.some.inj (hl.symm.trans h1)))
    · rintro (rfl | rfl) <;> rfl
  have hcard : Nat.card (hatDNFA H).start = 2 := by
    rw [hstart_eq]
    have hfin : ({s₀, s₁} : Set (CoreDHatState H)).Finite := Set.toFinite _
    rw [Nat.card_eq_card_finite_toFinset hfin]
    have hfs : hfin.toFinset = ({s₀, s₁} : Finset (CoreDHatState H)) := by ext x; simp
    rw [hfs, Finset.card_pair hs_ne]
  refine ⟨hfg, hH, hcr, hncyc, hcard, ?_⟩
  rintro ⟨x, hx⟩
  have hx₁ := hx w₁ hw₁_L (by decide)
  have hx₂ := hx w₂ hw₂_L (by decide)
  change some (0, true) = some x ∨ some (0, true) = some (x.1, !x.2) at hx₁
  change some (1, true) = some x ∨ some (1, true) = some (x.1, !x.2) at hx₂
  rcases x with ⟨i, bo⟩
  fin_cases i <;> cases bo <;> simp at hx₁ hx₂

private def symmTwoStartCore : PartialDFA (Fin 2 × Bool) (Fin 2) where
  step
    | 0, (0, _) => some 1
    | 0, (1, _) => none
    | 1, (0, _) => some 0
    | 1, (1, _) => some 1
  start := 0
  accept := {0}

private lemma symmTwoStartCore_reversible :
    ∀ u v : Fin 2, ∀ x : Fin 2 × Bool,
      symmTwoStartCore.step u x = some v ↔ symmTwoStartCore.step v (x.1, !x.2) = some u := by
  decide

private lemma symmTwoStartCore_step_zero_eq_some {d : Fin 2 × Bool} {m : Fin 2}
    (hm : symmTwoStartCore.step 0 d = some m) : d = (0, true) ∨ d = (0, false) := by
  revert d m; decide

/-- Concrete example from Remark §5.4 (L638–639): for `H = ⟨a b a⁻¹, a²⟩ ≤ F₂`, `hatDNFA H` is
ergodic with `Nat.card (hatDNFA H).start = 2`, and `subgroupLanguage H` consists of words only,
and inclusively, of the four endpoint forms `(a, a)`, `(a, a⁻¹)`, `(a⁻¹, a⁻¹)`, and `(a⁻¹, a)`. -/
theorem ergodic_two_start_example :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.closure {a * b * a⁻¹, a ^ 2}
    NFAIsErgodic (hatDNFA H) ∧ Nat.card (hatDNFA H).start = 2 ∧
      (∀ w ∈ subgroupLanguage H, w ≠ [] →
        (w.head? = some (0, true) ∨ w.head? = some (0, false)) ∧
        (w.getLast? = some (0, true) ∨ w.getLast? = some (0, false))) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (0, true) ∧ w.getLast? = some (0, true)) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (0, true) ∧ w.getLast? = some (0, false)) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (0, false) ∧ w.getLast? = some (0, false)) ∧
      (∃ w ∈ subgroupLanguage H, w.head? = some (0, false) ∧ w.getLast? = some (0, true)) := by
  classical
  intro a b H
  let g₁ : FreeGroup (Fin 2) := a * b * a⁻¹
  let g₂ : FreeGroup (Fin 2) := a ^ 2
  have hg₁_mem : g₁ ∈ H := Subgroup.subset_closure (by simp [g₁])
  have hg₂_mem : g₂ ∈ H := Subgroup.subset_closure (by simp [g₂])
  let w₁ : List (Fin 2 × Bool) := [(0, true), (1, true), (0, false)]
  let w₂ : List (Fin 2 × Bool) := [(0, true), (0, true)]
  have hw₁_mk : FreeGroup.mk w₁ = g₁ := by decide
  have hw₂_mk : FreeGroup.mk w₂ = g₂ := by decide
  have hw₁_red : FreeGroup.IsReduced w₁ := FreeGroup.IsReduced.of_reduce_eq (by decide)
  have hw₂_red : FreeGroup.IsReduced w₂ := FreeGroup.IsReduced.of_reduce_eq (by decide)
  have hw₁_L : w₁ ∈ subgroupLanguage H :=
    mem_subgroupLanguage_iff.mpr ⟨hw₁_red, hw₁_mk ▸ hg₁_mem⟩
  have hw₂_L : w₂ ∈ subgroupLanguage H :=
    mem_subgroupLanguage_iff.mpr ⟨hw₂_red, hw₂_mk ▸ hg₂_mem⟩
  have hg₁_word : g₁.toWord = w₁ := by rw [← hw₁_mk, FreeGroup.toWord_mk, hw₁_red.reduce_eq]
  have hg₂_word : g₂.toWord = w₂ := by rw [← hw₂_mk, FreeGroup.toWord_mk, hw₂_red.reduce_eq]
  have hcr : IsConjugacyReduced H :=
    (isConjugacyReduced_def H).mpr ⟨w₂, hw₂_L, w₁, hw₁_L, (0, true), (0, false), rfl, rfl,
      by decide⟩
  have hncyc : ¬ IsCyclic H := by
    intro hcyc
    obtain ⟨c, hc⟩ := hcyc
    obtain ⟨m, hm⟩ := hc ⟨g₁, hg₁_mem⟩
    obtain ⟨n, hn⟩ := hc ⟨g₂, hg₂_mem⟩
    have hcomm : g₂ * g₁ = g₁ * g₂ := by
      have hm' : (c : FreeGroup (Fin 2)) ^ m = g₁ := congrArg Subtype.val hm
      have hn' : (c : FreeGroup (Fin 2)) ^ n = g₂ := congrArg Subtype.val hn
      rw [← hm', ← hn', ← zpow_add, ← zpow_add, add_comm]
    have hne_comm : g₂ * g₁ ≠ g₁ * g₂ := by decide
    exact hne_comm hcomm
  have herg : NFAIsErgodic (hatDNFA H) := (thm_ergodicity H).mpr ⟨hcr, hncyc⟩
  have hsub : H ≤ reversibleCoreSubgroup symmTwoStartCore symmTwoStartCore_reversible := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change symmTwoStartCore.evalFrom 0 g₁.toWord = some 0
      rw [hg₁_word]; decide
    · change symmTwoStartCore.evalFrom 0 g₂.toWord = some 0
      rw [hg₂_word]; decide
  have hlast_only : ∀ w ∈ subgroupLanguage H, w ≠ [] →
      w.getLast? = some (0, true) ∨ w.getLast? = some (0, false) := by
    intro w hw hne
    obtain ⟨hw_red, hw_mem⟩ := mem_subgroupLanguage_iff.mp hw
    have hev : symmTwoStartCore.evalFrom 0 (FreeGroup.mk w).toWord = some 0 := hsub hw_mem
    rw [FreeGroup.toWord_mk, hw_red.reduce_eq] at hev
    have hinv := symmTwoStartCore.evalFrom_invRev_of_reversible symmTwoStartCore_reversible hev
    have hinv_ne : FreeGroup.invRev w ≠ [] := by
      intro h0; exact hne (by simpa [FreeGroup.invRev] using h0)
    cases hrev_eq : FreeGroup.invRev w with
    | nil => exact absurd hrev_eq hinv_ne
    | cons d ds =>
      rw [hrev_eq, PartialDFA.evalFrom_cons, Option.bind_eq_some_iff] at hinv
      obtain ⟨m, hm, _⟩ := hinv
      have hd := symmTwoStartCore_step_zero_eq_some hm
      have hlast_w : w.getLast? = some (d.1, !d.2) := by
        have h1 : (FreeGroup.invRev (FreeGroup.invRev w)).getLast? = some (d.1, !d.2) := by
          rw [hrev_eq]; simp [FreeGroup.invRev]
        simpa [FreeGroup.invRev_invRev] using h1
      rcases hd with rfl | rfl
      · right; exact hlast_w
      · left; exact hlast_w
  have ha_mem : (H.subgroupGraph.base, (0, true)) ∈ hatDStateSet H :=
    (mem_hatDStateSet_base_iff_exists_word H (0, true)).mpr ⟨w₂, hw₂_L, rfl⟩
  have hainv_mem : (H.subgroupGraph.base, (0, false)) ∈ hatDStateSet H :=
    (mem_hatDStateSet_base_iff_exists_word H (0, false)).mpr ⟨w₁, hw₁_L, rfl⟩
  let s₀ : CoreDHatState H := ⟨(H.subgroupGraph.base, (0, true)), ha_mem⟩
  let s₁ : CoreDHatState H := ⟨(H.subgroupGraph.base, (0, false)), hainv_mem⟩
  have hs_ne : s₀ ≠ s₁ := fun h ↦ by
    have hv : ((0 : Fin 2), true) = (0, false) := congrArg (fun q : CoreDHatState H ↦ q.val.2) h
    exact absurd hv (by decide)
  have hstart_eq : (hatDNFA H).start = {s₀, s₁} := by
    ext q
    simp only [hatDNFA_start, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      have hm : (H.subgroupGraph.base, q.val.2) ∈ hatDStateSet H := hq ▸ q.2
      obtain ⟨w, hw, hl⟩ := (mem_hatDStateSet_base_iff_exists_word H q.val.2).mp hm
      have hne : w ≠ [] := by intro h0; simp [h0] at hl
      rcases hlast_only w hw hne with h0 | h1
      · left; exact CoreDHatState.ext (Prod.ext hq (Option.some.inj (hl.symm.trans h0)))
      · right; exact CoreDHatState.ext (Prod.ext hq (Option.some.inj (hl.symm.trans h1)))
    · rintro (rfl | rfl) <;> rfl
  have hcard : Nat.card (hatDNFA H).start = 2 := by
    rw [hstart_eq]
    have hfin : ({s₀, s₁} : Set (CoreDHatState H)).Finite := Set.toFinite _
    rw [Nat.card_eq_card_finite_toFinset hfin]
    have hfs : hfin.toFinset = ({s₀, s₁} : Finset (CoreDHatState H)) := by ext x; simp
    rw [hfs, Finset.card_pair hs_ne]
  exact ⟨herg, hcard, start_card_eq_two_of_not_isCyclic_symm ha_mem hainv_mem hcard hncyc⟩

private lemma not_isReduced_append_of_last_head_inv {u v : List (α × Bool)} {b : α × Bool}
    (hu : u.getLast? = some b) (hv : v.head? = some (b.1, !b.2)) :
    ¬ FreeGroup.IsReduced (u ++ v) := by
  intro hred
  have hu_ne : u ≠ [] := by intro h0; simp [h0] at hu
  cases v with
  | nil => simp at hv
  | cons d ds =>
    rw [List.head?_cons, Option.some.injEq] at hv; subst hv
    have hget : u.getLast hu_ne = b :=
      Option.some.inj ((List.getLast?_eq_some_getLast hu_ne).symm.trans hu)
    have hinf : [b, (b.1, !b.2)] <:+: u ++ ((b.1, !b.2) :: ds) := by
      refine ⟨u.dropLast, ds, ?_⟩
      nth_rw 2 [← List.dropLast_append_getLast hu_ne]
      simp [hget, List.append_assoc]
    have hbad := hred.infix hinf
    simp [FreeGroup.IsReduced] at hbad

/-- **Proposition `prop-when-L_H-is-irreducibl` (§5.4, L641–644)**: Under the Section 5.4 standing
hypothesis `H ≠ ⊥`, `subgroupLanguage H` is irreducible iff `H` is conjugacy reduced and
non-cyclic. -/
theorem prop_when_L_H_is_irreducible {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥) :
    LanguageIsIrreducible (subgroupLanguage H) ↔ IsConjugacyReduced H ∧ ¬ IsCyclic H := by
  classical
  constructor
  · intro hirr
    rw [languageIsIrreducible_def] at hirr
    have hmid_mem : ∀ {w₁ v w₂ : List (α × Bool)},
        w₁ ∈ subgroupLanguage H → w₂ ∈ subgroupLanguage H →
        w₁ ++ v ++ w₂ ∈ subgroupLanguage H → v ∈ subgroupLanguage H := by
      intro w₁ v w₂ hw₁ hw₂ hcat
      obtain ⟨hred_cat, hmem_cat⟩ := mem_subgroupLanguage_iff.mp hcat
      have hred_v : FreeGroup.IsReduced v :=
        hred_cat.infix ⟨w₁, w₂, by simp [List.append_assoc]⟩
      have hmk_cat : FreeGroup.mk (w₁ ++ v ++ w₂) =
          FreeGroup.mk w₁ * FreeGroup.mk v * FreeGroup.mk w₂ := by
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      rw [hmk_cat] at hmem_cat
      have hv_eq : FreeGroup.mk v =
          (FreeGroup.mk w₁)⁻¹ * (FreeGroup.mk w₁ * FreeGroup.mk v * FreeGroup.mk w₂) *
            (FreeGroup.mk w₂)⁻¹ := by group
      have hv_mem : FreeGroup.mk v ∈ H := by
        rw [hv_eq]
        exact H.mul_mem (H.mul_mem (H.inv_mem (mem_subgroupLanguage_iff.mp hw₁).2) hmem_cat)
          (H.inv_mem (mem_subgroupLanguage_iff.mp hw₂).2)
      exact mem_subgroupLanguage_iff.mpr ⟨hred_v, hv_mem⟩
    have hcr : IsConjugacyReduced H := by
      by_contra hncr
      rw [isConjugacyReduced_iff_not_exists_conj_letter hH] at hncr
      push Not at hncr
      obtain ⟨a, ha⟩ := hncr
      obtain ⟨w₀, hw₀, hne₀⟩ := exists_nonempty_word_of_ne_bot hH
      obtain ⟨hh₀, hl₀⟩ := ha w₀ hw₀ hne₀
      obtain ⟨v, hv_cat⟩ := hirr w₀ hw₀ w₀ hw₀
      have hv_L : v ∈ subgroupLanguage H := hmid_mem hw₀ hw₀ hv_cat
      have hred_cat := (mem_subgroupLanguage_iff.mp hv_cat).1
      by_cases hv0 : v = []
      · subst hv0
        rw [List.append_nil] at hred_cat
        exact not_isReduced_append_of_last_head_inv hl₀ hh₀ hred_cat
      · obtain ⟨hhv, _⟩ := ha v hv_L hv0
        have hred_left : FreeGroup.IsReduced (w₀ ++ v) := hred_cat.infix ⟨[], w₀, rfl⟩
        exact not_isReduced_append_of_last_head_inv hl₀ hhv hred_left
    refine ⟨hcr, ?_⟩
    intro hcyc
    obtain ⟨a, b, _, hall⟩ := (prop_2 hH).1.mp ⟨hcr, hcyc⟩
    obtain ⟨w₀, hw₀, hne₀⟩ := exists_nonempty_word_of_ne_bot hH
    obtain ⟨u, huL, hu_last⟩ : ∃ u ∈ subgroupLanguage H, u.getLast? = some b := by
      rcases hall w₀ hw₀ hne₀ with ⟨_, hb⟩ | ⟨hb_inv, _⟩
      · exact ⟨w₀, hw₀, hb⟩
      · refine ⟨FreeGroup.invRev w₀, invRev_mem_subgroupLanguage_iff.mpr hw₀, ?_⟩
        cases w₀ with
        | nil => exact absurd rfl hne₀
        | cons d ds =>
          rw [List.head?_cons, Option.some.injEq] at hb_inv; subst hb_inv
          simp [FreeGroup.invRev]
    have hu_ne : u ≠ [] := by intro h0; simp [h0] at hu_last
    let u' := FreeGroup.invRev u
    have hu'L : u' ∈ subgroupLanguage H := invRev_mem_subgroupLanguage_iff.mpr huL
    have hu'_head : u'.head? = some (b.1, !b.2) := by
      dsimp only [u']
      rw [← List.dropLast_append_getLast hu_ne, FreeGroup.invRev_append]
      have hget : u.getLast hu_ne = b :=
        Option.some.inj ((List.getLast?_eq_some_getLast hu_ne).symm.trans hu_last)
      simp [FreeGroup.invRev, hget]
    obtain ⟨v, hv_cat⟩ := hirr u huL u' hu'L
    have hv_L : v ∈ subgroupLanguage H := hmid_mem huL hu'L hv_cat
    have hred_cat := (mem_subgroupLanguage_iff.mp hv_cat).1
    by_cases hv0 : v = []
    · subst hv0
      rw [List.append_nil] at hred_cat
      exact not_isReduced_append_of_last_head_inv hu_last hu'_head hred_cat
    · rcases hall v hv_L hv0 with ⟨_, hv_last⟩ | ⟨hv_head, _⟩
      · have hred_right : FreeGroup.IsReduced (v ++ u') :=
          hred_cat.infix ⟨u, [], by simp [List.append_assoc]⟩
        exact not_isReduced_append_of_last_head_inv hv_last hu'_head hred_right
      · have hred_left : FreeGroup.IsReduced (u ++ v) := hred_cat.infix ⟨[], u', rfl⟩
        exact not_isReduced_append_of_last_head_inv hu_last hv_head hred_left
  · rintro ⟨hcr, hncyc⟩
    rw [← (lem_essentiality_of_hatD hcr).2]
    exact isIrreducible_accepts_of_isErgodic (hatDNFA H) ((thm_ergodicity H).mpr ⟨hcr, hncyc⟩)

end ErgodicityAndIrreducibility

end Papers.arxiv_2106_11552
