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

/-!
# Contraction-Breaking Swap-Permutation Infrastructure

This module provides the shared swap-permutation, bucket-expansion, and direct contraction-breaking
infrastructure used by the contraction-breaking lift for Theorem `` of
*Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `BreakCond`, `wequiv_zero_of_contract_pair_direct`.
* `SwapStep`, `Precedes`, `SwapPerm`, `swapStar_bucket_expand`.
* `exists_swapPerm_of_swapStar`, `swapStar_of_swapPerm`, `wequiv_zero_iff_exists_swap_break`.

## Source correspondence

* Contraction preservation step in Theorem `` (shared swap machinery).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContraction

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem list_split_pair_of_mul_eq {p q : CommandWord N D F E}
    {a b : Command N D F E} {l : List (Command N D F E)}
    (h : p * pairW a b * q = listW l) :
    ∃ p' q' : List (Command N D F E),
      p = listW p' ∧ q = listW q' ∧ l = p' ++ [a, b] ++ q' := by
  have h0ne : (0 : CommandWord N D F E) ≠ listW l := WithZero.coe_ne_zero.symm
  induction p using WithZero.recZeroCoe with
  | zero => rw [zero_mul, zero_mul] at h; exact False.elim (h0ne h)
  | coe p' =>
    induction q using WithZero.recZeroCoe with
    | zero => rw [mul_zero] at h; exact False.elim (h0ne h)
    | coe q' =>
      rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at h
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
      refine ⟨p'.toList, q'.toList,
        congrArg WithZero.coe (FreeMonoid.ofList_toList p').symm,
        congrArg WithZero.coe (FreeMonoid.ofList_toList q').symm, ?_⟩
      simpa [List.append_assoc] using hl.symm

private theorem list_split_single_of_append_eq {α : Type*}
    {p' q' pre post : List α} {a b ω : α}
    (h : p' ++ [a, b] ++ q' = pre ++ [ω] ++ post) :
    (∃ pre₂, pre = p' ++ [a, b] ++ pre₂ ∧ q' = pre₂ ++ [ω] ++ post) ∨
    (∃ pre₁, pre = pre₁ ++ [a] ∧ b = ω ∧ q' = post) ∨
    (∃ post₂, p' = pre ∧ a = ω ∧ post = b :: post₂) ∨
    (∃ post₁, p' = pre ++ [ω] ++ post₁ ∧ post = post₁ ++ [a, b] ++ q') := by
  induction p' generalizing pre with
  | nil =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨q', rfl, h.1, h.2.symm⟩))
    | cons x pre' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h2
        exact Or.inr (Or.inl ⟨[], rfl, h2.1, h2.2⟩)
      | cons y pre'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact Or.inl ⟨pre'', by simp [h2.1], h2.2⟩
  | cons x p'' ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨p'', by simp [h.1], h.2.symm⟩))
    | cons y pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      rcases ih h2 with ⟨pre₂, rfl, rfl⟩ | ⟨pre₁, rfl, rfl, rfl⟩ |
        ⟨post₂, rfl, rfl, rfl⟩ | ⟨post₁, rfl, rfl⟩
      · exact Or.inl ⟨pre₂, by simp, rfl⟩
      · exact Or.inr (Or.inl ⟨x :: pre₁, by simp, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨post₂, rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨post₁, by simp, rfl⟩))

/-- Direct breaking condition for an adjacent command pair `(a, b)`: either same-node type
mismatch or distinct-node non-ordered, non-independent pair. -/
def BreakCond (T : NodeStructure N) (a b : Command N D F E) : Prop :=
  (a.node = b.node ∧ a.outType ≠ b.inType) ∨
    (a.node ≠ b.node ∧ ¬ OrderRel T a b ∧ ¬ Indep T a b)

@[simp]
theorem breakCond_iff {T : NodeStructure N} {a b : Command N D F E} :
    BreakCond T a b ↔
      (a.node = b.node ∧ a.outType ≠ b.inType) ∨
        (a.node ≠ b.node ∧ ¬ OrderRel T a b ∧ ¬ Indep T a b) := by
  unfold BreakCond; rfl

theorem BreakCond.not_indep {T : NodeStructure N} {a b : Command N D F E}
    (h : BreakCond T a b) : ¬ Indep T a b := by
  intro hind
  rcases h with ⟨hn, _⟩ | ⟨_, _, hnind⟩
  · exact hind.ne_node hn
  · exact hnind hind

theorem BreakCond.to_wequiv {T : NodeStructure N} {a b : Command N D F E}
    (h : BreakCond T a b) : Wequiv T (pairW a b) 0 := by
  rcases h with ⟨hn, htp⟩ | ⟨hne, hnord, hnind⟩
  · exact Wequiv.break_same hn htp
  · exact Wequiv.break_diff hne hnord hnind

theorem indep_of_indep_contract_omega {T : NodeStructure N}
    {σ τ b : Command N D F E} (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType)
    (hdd : ¬ (σ.inType = .dir ∧ τ.outType = .dir) ∨ σ.outType = .dir)
    (hee : ¬ (σ.inType = .empty ∧ τ.outType = .empty) ∨ σ.outType = .empty)
    (hind : Indep T ⟨σ.node, σ.inType, τ.outVal⟩ b) :
    Indep T σ b ∧ Indep T τ b := by
  have hωo : (⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E).outType = τ.outType := by
    simp [Command.outType_def]
  rcases indep_iff.mp hind with ⟨hne, hbody⟩
  have hne' : τ.node ≠ b.node := hnode ▸ hne
  rcases hbody with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
  · exact ⟨indep_iff.mpr ⟨hne, Or.inl hinc⟩, indep_iff.mpr ⟨hne', Or.inl (hnode ▸ hinc)⟩⟩
  · rcases hty with ⟨h1, h2⟩ | hb
    · rw [hωo] at h2
      rcases hdd with hdd' | hσd
      · exact absurd ⟨h1, h2⟩ hdd'
      · exact ⟨indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inl ⟨h1, hσd⟩⟩)⟩,
          indep_iff.mpr ⟨hne', Or.inr (Or.inl ⟨hnode ▸ hlt, Or.inl ⟨htp ▸ hσd, h2⟩⟩)⟩⟩
    · exact ⟨indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inr hb⟩)⟩,
        indep_iff.mpr ⟨hne', Or.inr (Or.inl ⟨hnode ▸ hlt, Or.inr hb⟩)⟩⟩
  · rcases hty with hb | ⟨h1, h2⟩
    · exact ⟨indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inl hb⟩)⟩,
        indep_iff.mpr ⟨hne', Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inl hb⟩)⟩⟩
    · rw [hωo] at h2
      rcases hee with hee' | hσe
      · exact absurd ⟨h1, h2⟩ hee'
      · exact ⟨indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inr ⟨h1, hσe⟩⟩)⟩,
          indep_iff.mpr ⟨hne', Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inr ⟨htp ▸ hσe, h2⟩⟩)⟩⟩

theorem wequiv_zero_of_contract_pair_direct {T : NodeStructure N}
    {σ τ : Command N D F E} (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType)
    (hdd : ¬ (σ.inType = .dir ∧ τ.outType = .dir) ∨ σ.outType = .dir)
    (hee : ¬ (σ.inType = .empty ∧ τ.outType = .empty) ∨ σ.outType = .empty)
    {pre post : List (Command N D F E)}
    (h0 : Wequiv T (listW (pre ++ [⟨σ.node, σ.inType, τ.outVal⟩] ++ post)) 0) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  have hωo : ω.outType = τ.outType := by simp [ω, Command.outType_def]
  suffices hmain : ∀ {w₁ w₂ : CommandWord N D F E},
      Relation.ReflTransGen (EqStep T) w₁ w₂ →
      ∀ (pre post : List (Command N D F E)),
        w₁ = listW (pre ++ [ω] ++ post) → w₂ = 0 →
        Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 from
    hmain (wequiv_zero_iff.mp h0) pre post rfl rfl
  intro w₁ w₂ h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _ hw1 hw2; rw [hw1] at hw2; exact absurd hw2 WithZero.coe_ne_zero
  | @head u v hstep _ ih =>
    intro pre post hu hv
    have hbreak_step : ∀ {p q : CommandWord N D F E} {a b : Command N D F E},
        p * pairW a b * q = listW (pre ++ [ω] ++ post) → BreakCond T a b →
        Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
      intro p q a b hm hbc
      obtain ⟨p', q', rfl, rfl, hsplit⟩ := list_split_pair_of_mul_eq hm
      rcases list_split_single_of_append_eq hsplit.symm with
        ⟨pre₂, rfl, rfl⟩ | ⟨pre₁, rfl, hba, rfl⟩ | ⟨post₂, rfl, haω, rfl⟩ | ⟨post₁, rfl, rfl⟩
      · simpa [List.append_assoc] using
          wequiv_zero_of_subword p' [a, b] (pre₂ ++ [σ, τ] ++ post) hbc.to_wequiv
      · suffices hsub : Wequiv T (listW [a, σ, τ]) 0 by
          simpa [List.append_assoc] using wequiv_zero_of_subword pre₁ [a, σ, τ] q' hsub
        rcases hbc with ⟨hn, htp'⟩ | ⟨hne', hnord', hnind'⟩
        · have hn' : a.node = σ.node := by simpa [hba] using hn
          have htp'' : a.outType ≠ σ.inType := fun h ↦ htp' (by rw [hba]; exact h)
          simpa using wequiv_zero_of_subword [] [a, σ] [τ] (Wequiv.break_same hn' htp'')
        · have hne_aσ : a.node ≠ σ.node := by rw [congrArg Command.node hba] at hne'; exact hne'
          have hnord_aσ : ¬ OrderRel T a σ := by
            intro hord; apply hnord'; rw [orderRel_iff] at hord ⊢
            rcases hord with ⟨hp, h1, h2, h3, h4⟩ | ⟨hp, h1, h2, h3, h4⟩
            · refine Or.inl ⟨hba ▸ hp, h1, h2, hba ▸ h3, ?_⟩
              rcases hdd with hdd' | hσd
              · cases h : ω.outType with
                | dir => exact absurd ⟨h3, hωo.symm.trans h⟩ hdd'
                | file => exact Or.inl (by rw [hba]; exact h)
                | empty => exact Or.inr (by rw [hba]; exact h)
              · rw [hσd] at h4; rcases h4 with h | h <;> cases h
            · refine Or.inr ⟨hba ▸ hp, h1, h2, hba ▸ h3, ?_⟩
              rcases hee with hee' | hσe
              · cases h : ω.outType with
                | empty => exact absurd ⟨h3, hωo.symm.trans h⟩ hee'
                | file => exact Or.inl (by rw [hba]; exact h)
                | dir => exact Or.inr (by rw [hba]; exact h)
              · rw [hσe] at h4; rcases h4 with h | h <;> cases h
          by_cases hind_aσ : Indep T a σ
          · have hswap := wequiv_ofList_congr_mid [] [a, σ] [σ, a] [τ] (Wequiv.swap hind_aσ)
            have hτ_eq_ω : τ = ω := by
              have hty_eq : σ.inType = σ.outType := by
                rcases (indep_iff.mp hind_aσ).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
                · exact absurd (indep_iff.mpr ⟨hne', Or.inl (hba ▸ hinc)⟩) hnind'
                · rcases hty with ha | ⟨h1, h2⟩
                  · exact absurd (indep_iff.mpr ⟨hne',
                      Or.inr (Or.inl ⟨hba ▸ hlt, Or.inl ha⟩)⟩) hnind'
                  · exact h1.trans h2.symm
                · rcases hty with ⟨h1, h2⟩ | ha
                  · exact h1.trans h2.symm
                  · exact absurd (indep_iff.mpr ⟨hne',
                      Or.inr (Or.inr ⟨hba ▸ hlt, Or.inr ha⟩)⟩) hnind'
              exact Command.ext hnode.symm (htp.symm.trans hty_eq.symm) rfl
            refine hswap.trans (wequiv_zero_of_subword [σ] [a, τ] [] ?_)
            rw [hτ_eq_ω, ← hba]; exact Wequiv.break_diff hne' hnord' hnind'
          · simpa using
              wequiv_zero_of_subword [] [a, σ] [τ] (Wequiv.break_diff hne_aσ hnord_aσ hind_aσ)
      · suffices hsub : Wequiv T (listW [σ, τ, b]) 0 by
          simpa [List.append_assoc] using wequiv_zero_of_subword p' [σ, τ, b] post₂ hsub
        rcases hbc with ⟨hn, htp'⟩ | ⟨hne', hnord', hnind'⟩
        · have hn' : τ.node = b.node := hnode.symm.trans ((congrArg Command.node haω).symm.trans hn)
          have htp'' : τ.outType ≠ b.inType := fun h ↦
            htp' ((congrArg Command.outType haω).trans (hωo.trans h))
          simpa using wequiv_zero_of_subword [σ] [τ, b] [] (Wequiv.break_same hn' htp'')
        · have hne_ωb : ω.node ≠ b.node := haω ▸ hne'
          have hne_τb : τ.node ≠ b.node := hnode ▸ hne_ωb
          have hnord_ωb : ¬ OrderRel T ω b := haω ▸ hnord'
          have hnind_ωb : ¬ Indep T ω b := haω ▸ hnind'
          have hnord_τb : ¬ OrderRel T τ b := by
            intro hord; apply hnord_ωb; rw [orderRel_iff] at hord ⊢
            rcases hord with ⟨hp, h1, h2, h3, h4⟩ | ⟨hp, h1, h2, h3, h4⟩
            · refine Or.inl ⟨hnode ▸ hp, ?_, hωo.trans h2, h3, h4⟩
              rcases hee with hee' | hσe
              · cases h : ω.inType with
                | empty => exact absurd ⟨h, h2⟩ hee'
                | dir => exact Or.inl rfl
                | file => exact Or.inr rfl
              · rw [← htp, hσe] at h1; rcases h1 with h | h <;> cases h
            · refine Or.inr ⟨hnode ▸ hp, ?_, hωo.trans h2, h3, h4⟩
              rcases hdd with hdd' | hσd
              · cases h : ω.inType with
                | dir => exact absurd ⟨h, h2⟩ hdd'
                | empty => exact Or.inl rfl
                | file => exact Or.inr rfl
              · rw [← htp, hσd] at h1; rcases h1 with h | h <;> cases h
          by_cases hind_τb : Indep T τ b
          · have hswap := wequiv_ofList_congr_mid [σ] [τ, b] [b, τ] [] (Wequiv.swap hind_τb)
            have hσo : σ.outType = ω.outType := by
              have hty_eq : τ.inType = τ.outType := by
                rcases (indep_iff.mp hind_τb).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
                · exact absurd (indep_iff.mpr ⟨hne_ωb, Or.inl (hnode ▸ hinc)⟩) hnind_ωb
                · rcases hty with ⟨h1, h2⟩ | hb
                  · exact h1.trans h2.symm
                  · exact absurd (indep_iff.mpr ⟨hne_ωb,
                      Or.inr (Or.inl ⟨hnode ▸ hlt, Or.inr hb⟩)⟩) hnind_ωb
                · rcases hty with hb | ⟨h1, h2⟩
                  · exact absurd (indep_iff.mpr ⟨hne_ωb,
                      Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inl hb⟩)⟩) hnind_ωb
                  · exact h1.trans h2.symm
              exact htp.trans (hty_eq.trans hωo.symm)
            refine hswap.trans (wequiv_zero_of_subword [] [σ, b] [τ] ?_)
            have hnord_σb : ¬ OrderRel T σ b := by
              intro hord; apply hnord_ωb; rw [orderRel_iff] at hord ⊢
              rcases hord with ⟨hp, h1, h2, h3, h4⟩ | ⟨hp, h1, h2, h3, h4⟩
              · exact Or.inl ⟨hp, h1, hσo ▸ h2, h3, h4⟩
              · exact Or.inr ⟨hp, h1, hσo ▸ h2, h3, h4⟩
            have hnind_σb : ¬ Indep T σ b := by
              intro hind; apply hnind_ωb; rw [indep_iff] at hind ⊢
              rcases hind with ⟨hne'', hbody⟩
              refine ⟨hne'', ?_⟩
              rcases hbody with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
              · exact Or.inl hinc
              · rcases hty with ⟨h1, h2⟩ | hb
                · exact Or.inr (Or.inl ⟨hlt, Or.inl ⟨h1, hσo ▸ h2⟩⟩)
                · exact Or.inr (Or.inl ⟨hlt, Or.inr hb⟩)
              · rcases hty with hb | ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨hlt, Or.inl hb⟩)
                · exact Or.inr (Or.inr ⟨hlt, Or.inr ⟨h1, hσo ▸ h2⟩⟩)
            exact Wequiv.break_diff hne_ωb hnord_σb hnind_σb
          · simpa using
              wequiv_zero_of_subword [σ] [τ, b] [] (Wequiv.break_diff hne_τb hnord_τb hind_τb)
      · simpa [List.append_assoc] using
          wequiv_zero_of_subword (pre ++ [σ, τ] ++ post₁) [a, b] q' hbc.to_wequiv
    cases hstep with
    | zero_mul p q w =>
      rw [zero_mul, mul_zero] at hu; exact absurd hu.symm WithZero.coe_ne_zero
    | mul_zero p q w =>
      rw [mul_zero, mul_zero] at hu; exact absurd hu.symm WithZero.coe_ne_zero
    | break_same p q hn htp' => exact hbreak_step hu (Or.inl ⟨hn, htp'⟩)
    | break_diff p q hne' hnord' hnind' =>
      exact hbreak_step hu (Or.inr ⟨hne', hnord', hnind'⟩)
    | @swap p q a b hind' =>
      obtain ⟨p', q', rfl, rfl, hsplit⟩ := list_split_pair_of_mul_eq hu
      rcases list_split_single_of_append_eq hsplit.symm with
        ⟨pre₂, rfl, rfl⟩ | ⟨pre₁, rfl, hbω, rfl⟩ | ⟨post₂, rfl, haω, rfl⟩ | ⟨post₁, rfl, rfl⟩
      · have hswap : Wequiv T (listW (p' ++ [a, b] ++ (pre₂ ++ [σ, τ] ++ post)))
            (listW (p' ++ [b, a] ++ (pre₂ ++ [σ, τ] ++ post))) :=
          wequiv_ofList_congr_mid p' [a, b] [b, a] (pre₂ ++ [σ, τ] ++ post) (Wequiv.swap hind')
        have ih' := ih (p' ++ [b, a] ++ pre₂) post (by
          change listW p' * listW [b, a] * listW (pre₂ ++ [ω] ++ post) = _
          rw [← listW_append, ← listW_append]
          simp [List.append_assoc]) hv
        simpa [List.append_assoc] using hswap.trans (by simpa [List.append_assoc] using ih')
      · subst hbω
        obtain ⟨hind_aσ, hind_aτ⟩ := indep_of_indep_contract_omega hnode htp hdd hee hind'.symm
        have hswap1 : Wequiv T (listW (pre₁ ++ [a, σ] ++ (τ :: q')))
            (listW (pre₁ ++ [σ, a] ++ (τ :: q'))) :=
          wequiv_ofList_congr_mid pre₁ [a, σ] [σ, a] (τ :: q') (Wequiv.swap hind_aσ.symm)
        have hswap2 : Wequiv T (listW ((pre₁ ++ [σ]) ++ [a, τ] ++ q'))
            (listW ((pre₁ ++ [σ]) ++ [τ, a] ++ q')) :=
          wequiv_ofList_congr_mid (pre₁ ++ [σ]) [a, τ] [τ, a] q' (Wequiv.swap hind_aτ.symm)
        have h12 : Wequiv T (listW (pre₁ ++ [a, σ, τ] ++ q'))
            (listW (pre₁ ++ [σ, τ] ++ (a :: q'))) := by
          simpa [List.append_assoc] using hswap1.trans (by simpa [List.append_assoc] using hswap2)
        have hpre : p' = pre₁ := by
          have hs' := congrArg (List.take p'.length) hsplit
          have hlen_p' : p'.length = pre₁.length := by
            have := congrArg List.length hsplit
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            omega
          simpa [hlen_p', List.append_assoc] using hs'.symm
        have ih' := ih pre₁ (a :: q') (by
          subst hpre
          change listW p' * listW [ω, a] * listW q' = _
          rw [← listW_append, ← listW_append]
          simp [List.append_assoc]) hv
        simpa [List.append_assoc] using h12.trans (by simpa [List.append_assoc] using ih')
      · subst haω
        obtain ⟨hind_σb, hind_τb⟩ := indep_of_indep_contract_omega hnode htp hdd hee hind'
        have hswap1 : Wequiv T (listW ((p' ++ [σ]) ++ [τ, b] ++ post₂))
            (listW ((p' ++ [σ]) ++ [b, τ] ++ post₂)) :=
          wequiv_ofList_congr_mid (p' ++ [σ]) [τ, b] [b, τ] post₂ (Wequiv.swap hind_τb)
        have hswap2 : Wequiv T (listW (p' ++ [σ, b] ++ (τ :: post₂)))
            (listW (p' ++ [b, σ] ++ (τ :: post₂))) :=
          wequiv_ofList_congr_mid p' [σ, b] [b, σ] (τ :: post₂) (Wequiv.swap hind_σb)
        have h12 : Wequiv T (listW (p' ++ [σ, τ, b] ++ post₂))
            (listW ((p' ++ [b]) ++ [σ, τ] ++ post₂)) := by
          simpa [List.append_assoc] using hswap1.trans (by simpa [List.append_assoc] using hswap2)
        have hpost : q' = post₂ := by
          have := congrArg (List.drop (p'.length + 2)) hsplit
          simpa [List.append_assoc] using this.symm
        have ih' := ih (p' ++ [b]) post₂ (by
          subst hpost
          change listW p' * listW [b, ω] * listW q' = _
          rw [← listW_append, ← listW_append]
          simp [List.append_assoc]) hv
        simpa [List.append_assoc] using h12.trans (by simpa [List.append_assoc] using ih')
      · have hswap : Wequiv T (listW ((pre ++ [σ, τ] ++ post₁) ++ [a, b] ++ q'))
            (listW ((pre ++ [σ, τ] ++ post₁) ++ [b, a] ++ q')) :=
          wequiv_ofList_congr_mid (pre ++ [σ, τ] ++ post₁) [a, b] [b, a] q' (Wequiv.swap hind')
        have ih' := ih pre (post₁ ++ [b, a] ++ q') (by
          change listW (pre ++ [ω] ++ post₁) * listW [b, a] * listW q' = _
          rw [← listW_append, ← listW_append]
          simp [List.append_assoc]) hv
        simpa [List.append_assoc] using hswap.trans (by simpa [List.append_assoc] using ih')

/-- Single adjacent swap of independent commands (`Indep`) on lists of commands. -/
inductive SwapStep (T : NodeStructure N) :
    List (Command N D F E) → List (Command N D F E) → Prop
  | swap (pre : List (Command N D F E)) {a b : Command N D F E}
      (post : List (Command N D F E)) (h : Indep T a b) :
      SwapStep T (pre ++ [a, b] ++ post) (pre ++ [b, a] ++ post)

theorem SwapStep.congr_mid {T : NodeStructure N}
    (l₁ l₂ : List (Command N D F E)) {m₁ m₂ : List (Command N D F E)}
    (h : SwapStep T m₁ m₂) : SwapStep T (l₁ ++ m₁ ++ l₂) (l₁ ++ m₂ ++ l₂) := by
  cases h with
  | swap pre post hind =>
    simpa [List.append_assoc] using SwapStep.swap (l₁ ++ pre) (post ++ l₂) hind

theorem swapStar_congr_mid {T : NodeStructure N}
    (l₁ l₂ : List (Command N D F E)) {m₁ m₂ : List (Command N D F E)}
    (h : Relation.ReflTransGen (SwapStep T) m₁ m₂) :
    Relation.ReflTransGen (SwapStep T) (l₁ ++ m₁ ++ l₂) (l₁ ++ m₂ ++ l₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.congr_mid l₁ l₂)

theorem swapStar_pull_left {T : NodeStructure N} {x : Command N D F E}
    (l₁ l₂ : List (Command N D F E)) (hind : ∀ y ∈ l₁, Indep T y x) :
    Relation.ReflTransGen (SwapStep T) (l₁ ++ [x] ++ l₂) (x :: l₁ ++ l₂) := by
  induction l₁ using List.reverseRecOn generalizing l₂ with
  | nil => exact Relation.ReflTransGen.refl
  | append_singleton l₁' y ih =>
    have hy : Indep T y x := hind y (by simp)
    have hl₁' : ∀ z ∈ l₁', Indep T z x := fun z hz ↦ hind z (List.mem_append_left [y] hz)
    have h1 : SwapStep T ((l₁' ++ [y]) ++ [x] ++ l₂) (l₁' ++ [x] ++ (y :: l₂)) := by
      simpa [List.append_assoc] using SwapStep.swap l₁' l₂ hy
    have h2 := ih (y :: l₂) hl₁'
    exact Relation.ReflTransGen.head h1 (by simpa [List.append_assoc] using h2)

theorem swapStar_push_right {T : NodeStructure N} {x : Command N D F E}
    (l₁ l₂ l₃ : List (Command N D F E)) (hind : ∀ y ∈ l₂, Indep T x y) :
    Relation.ReflTransGen (SwapStep T) (l₁ ++ x :: l₂ ++ l₃) (l₁ ++ l₂ ++ [x] ++ l₃) := by
  induction l₂ generalizing l₁ with
  | nil => rw [List.append_nil]
  | cons y l₂' ih =>
    have hy : Indep T x y := hind y (List.mem_cons_self ..)
    have hl₂' : ∀ z ∈ l₂', Indep T x z := fun z hz ↦ hind z (List.mem_cons_of_mem y hz)
    have h1 : SwapStep T (l₁ ++ (x :: y :: l₂') ++ l₃) ((l₁ ++ [y]) ++ (x :: l₂') ++ l₃) := by
      simpa [List.append_assoc] using SwapStep.swap l₁ (l₂' ++ l₃) hy
    have h2 := ih (l₁ ++ [y]) hl₂'
    exact Relation.ReflTransGen.head h1 (by simpa [List.append_assoc] using h2)

theorem wequiv_zero_of_swapStar {T : NodeStructure N} {l₁ l₂ : List (Command N D F E)}
    (h : Relation.ReflTransGen (SwapStep T) l₁ l₂) (h0 : Wequiv T (listW l₂) 0) :
    Wequiv T (listW l₁) 0 := by
  induction h with
  | refl => exact h0
  | tail _ hstep ih =>
    cases hstep with
    | @swap pre a b post hind =>
      exact ih (by simpa [List.append_assoc] using
        (wequiv_ofList_congr_mid pre [a, b] [b, a] post (Wequiv.swap hind)).trans h0)

theorem wequiv_zero_of_swap_break {T : NodeStructure N} {l l' : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l l')
    {p q : List (Command N D F E)} {a b : Command N D F E}
    (hl' : l' = p ++ [a, b] ++ q) (hbc : BreakCond T a b) :
    Wequiv T (listW l) 0 :=
  wequiv_zero_of_swapStar hsw (hl' ▸ wequiv_zero_of_subword p [a, b] q hbc.to_wequiv)

theorem wequiv_zero_iff_exists_swap_break {T : NodeStructure N}
    {l : List (Command N D F E)} (h0 : Wequiv T (listW l) 0) :
    ∃ l' p q a b, Relation.ReflTransGen (SwapStep T) l l' ∧
      l' = p ++ [a, b] ++ q ∧ BreakCond T a b := by
  suffices hmain : ∀ {w₁ w₂ : CommandWord N D F E},
      Relation.ReflTransGen (EqStep T) w₁ w₂ →
      ∀ l : List (Command N D F E), w₁ = listW l → w₂ = 0 →
        ∃ l' p q a b, Relation.ReflTransGen (SwapStep T) l l' ∧
          l' = p ++ [a, b] ++ q ∧ BreakCond T a b from
    hmain (wequiv_zero_iff.mp h0) l rfl rfl
  intro w₁ w₂ h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro l hw1 hw2; rw [hw1] at hw2; exact absurd hw2 WithZero.coe_ne_zero
  | @head u v hstep _ ih =>
    intro l hu hv
    cases hstep with
    | zero_mul _ _ _ =>
      rw [zero_mul, mul_zero] at hu; exact absurd hu.symm WithZero.coe_ne_zero
    | mul_zero _ _ _ =>
      rw [mul_zero, mul_zero] at hu; exact absurd hu.symm WithZero.coe_ne_zero
    | break_same p q hn htp =>
      obtain ⟨p', q', rfl, rfl, rfl⟩ := list_split_pair_of_mul_eq hu
      exact ⟨_, p', q', _, _, Relation.ReflTransGen.refl, rfl, Or.inl ⟨hn, htp⟩⟩
    | break_diff p q hne hnord hnind =>
      obtain ⟨p', q', rfl, rfl, rfl⟩ := list_split_pair_of_mul_eq hu
      exact ⟨_, p', q', _, _, Relation.ReflTransGen.refl, rfl, Or.inr ⟨hne, hnord, hnind⟩⟩
    | swap p q hind =>
      obtain ⟨p', q', rfl, rfl, rfl⟩ := list_split_pair_of_mul_eq hu
      obtain ⟨l', pre', post', a', b', hsw, hl', hbc⟩ := ih (p' ++ [_, _] ++ q') rfl hv
      exact ⟨l', pre', post', a', b',
        Relation.ReflTransGen.head (SwapStep.swap p' q' hind) hsw, hl', hbc⟩

private theorem list_map_split_pair {α β : Type*} {f : α → β} {l : List α}
    {pre post : List β} {a b : β} (h : l.map f = pre ++ [a, b] ++ post) :
    ∃ l₁ l₂ x y, l = l₁ ++ [x, y] ++ l₂ ∧ f x = a ∧ f y = b ∧
      l₁.map f = pre ∧ l₂.map f = post := by
  induction l generalizing pre with
  | nil => cases pre <;> simp at h
  | cons x l' ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      cases l' with
      | nil => simp at h2
      | cons y l'' =>
        simp only [List.map_cons, List.cons.injEq] at h2
        exact ⟨[], l'', x, y, rfl, rfl, h2.1, rfl, h2.2⟩
    | cons z pre' =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      obtain ⟨l₁, l₂, u, v, rfl, hfu, hfv, h1, h2'⟩ := ih h2
      exact ⟨x :: l₁, l₂, u, v, rfl, hfu, hfv, by simp [h1], h2'⟩

/-- List precedence predicate: `a` occurs before `b` inside `l`. -/
def Precedes {α : Type*} (l : List α) (a b : α) : Prop :=
  ∃ p₁ p₂ p₃, l = p₁ ++ a :: p₂ ++ b :: p₃

@[simp]
theorem precedes_iff {α : Type*} {l : List α} {a b : α} :
    Precedes l a b ↔ ∃ p₁ p₂ p₃, l = p₁ ++ a :: p₂ ++ b :: p₃ := by
  unfold Precedes; rfl

theorem Precedes.of_swap_adj {α : Type*} {π₁ π₂ : List α} {u v j i : α}
    (h : Precedes (π₁ ++ [v, u] ++ π₂) j i) :
    (j = v ∧ i = u) ∨ Precedes (π₁ ++ [u, v] ++ π₂) j i := by
  rcases h with ⟨p₁, p₂, p₃, heq⟩
  induction π₁ generalizing p₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append] at heq
    cases p₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, h2⟩
      cases p₂ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        exact Or.inl ⟨rfl, h2.1.symm⟩
      | cons z p₂' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact Or.inr ⟨[u], p₂', p₃, by simp⟩
    | cons z p₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, h2⟩
      cases p₁' with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact Or.inr ⟨[], v :: p₂, p₃, by simp⟩
      | cons w p₁'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact Or.inr ⟨u :: v :: p₁'', p₂, p₃, by simp⟩
  | cons z π₁' ih =>
    cases p₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, h2⟩
      have hmem : i ∈ π₁' ++ [v, u] ++ π₂ := by rw [h2]; simp
      have hmem' : i ∈ π₁' ++ [u, v] ++ π₂ := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        tauto
      obtain ⟨q₁, q₂, hq⟩ := List.append_of_mem hmem'
      exact Or.inr ⟨[], q₁, q₂, by simp [hq]⟩
    | cons w p₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases ih p₁' heq.2 with h1 | ⟨q₁, q₂, q₃, hq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨z :: q₁, q₂, q₃, by simp [heq.1, hq]⟩

theorem Precedes.of_pairwise_lt {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b : ℕ} (h : Precedes l a b) : a < b := by
  rcases h with ⟨p₁, p₂, p₃, rfl⟩
  rw [List.pairwise_append] at hs
  exact hs.2.2 a (by simp) b (by simp)

theorem Precedes.of_mem_append_mid {α : Type*} {p₁ p₂ : List α} {a b : α}
    (ha : a ∈ p₁) (hb : b ∈ p₂) (mid : List α) : Precedes (p₁ ++ mid ++ p₂) a b := by
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hb
  exact ⟨q₁, q₂ ++ mid ++ r₁, r₂, by simp [List.append_assoc]⟩

theorem Precedes.asymm_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {a b : α} (hab : Precedes l a b) (hba : Precedes l b a) : False := by
  induction l with
  | nil => rcases hab with ⟨p₁, p₂, p₃, h⟩; simp at h
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hab with ⟨p₁, p₂, p₃, h1⟩
    rcases hba with ⟨q₁, q₂, q₃, h2⟩
    cases p₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
      cases q₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        have hb_mem : b ∈ xs := by rw [h1.2]; simp
        exact hnd.1 (h2.1 ▸ hb_mem)
      | cons z q₁' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        have ha_mem : a ∈ xs := by rw [h2.2]; simp
        exact hnd.1 (h1.1 ▸ ha_mem)
    | cons y p₁' =>
      simp only [List.cons_append, List.cons.injEq] at h1
      cases q₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        have hb_mem : b ∈ xs := by rw [h1.2]; simp
        exact hnd.1 (h2.1 ▸ hb_mem)
      | cons z q₁' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact ih hnd.2 ⟨p₁', p₂, p₃, h1.2⟩ ⟨q₁', q₂, q₃, h2.2⟩

theorem Precedes.append_left {α : Type*} (l₁ : List α) {l₂ : List α} {a b : α}
    (h : Precedes l₂ a b) : Precedes (l₁ ++ l₂) a b := by
  rcases h with ⟨p₁, p₂, p₃, rfl⟩
  exact ⟨l₁ ++ p₁, p₂, p₃, by simp [List.append_assoc]⟩

theorem Precedes.append_right {α : Type*} {l₁ : List α} (l₂ : List α) {a b : α}
    (h : Precedes l₁ a b) : Precedes (l₁ ++ l₂) a b := by
  rcases h with ⟨p₁, p₂, p₃, rfl⟩
  exact ⟨p₁, p₂, p₃ ++ l₂, by simp [List.append_assoc]⟩

/-- Swap-permutation invariant: `s` is strictly increasing, `π` permutes `s`, and every inverted
pair `(i < j)` with `j` preceding `i` in `π` commutes under `Indep`. -/
def SwapPerm (T : NodeStructure N) (f : ℕ → Command N D F E) (s π : List ℕ) : Prop :=
  s.Pairwise (· < ·) ∧ π.Perm s ∧
    ∀ i j, i < j → Precedes π j i → Indep T (f i) (f j)

@[simp]
theorem swapPerm_iff {T : NodeStructure N} {f : ℕ → Command N D F E} {s π : List ℕ} :
    SwapPerm T f s π ↔
      s.Pairwise (· < ·) ∧ π.Perm s ∧
        ∀ i j, i < j → Precedes π j i → Indep T (f i) (f j) := by
  unfold SwapPerm; rfl

theorem exists_swapPerm_of_swapStar {T : NodeStructure N} (f : ℕ → Command N D F E)
    {s : List ℕ} (hs : s.Pairwise (· < ·)) {l' : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) (s.map f) l') :
    ∃ π : List ℕ, SwapPerm T f s π ∧ π.map f = l' := by
  induction hsw with
  | refl =>
    exact ⟨s, ⟨hs, List.Perm.refl s, fun _ _ hij hp ↦
      absurd (Precedes.of_pairwise_lt hs hp) (Nat.lt_asymm hij)⟩, rfl⟩
  | @tail m l'' _ hstep ih =>
    obtain ⟨π, ⟨_, hperm, hinv⟩, hm⟩ := ih
    cases hstep with
    | swap pre post hind =>
      obtain ⟨π₁, π₂, u, v, rfl, hfu, hfv, h1, h2⟩ := list_map_split_pair hm
      refine ⟨π₁ ++ [v, u] ++ π₂, ⟨hs, ?_, fun i j hij hp ↦ ?_⟩, ?_⟩
      · have hp1 : (π₁ ++ [v, u] ++ π₂).Perm (π₁ ++ [u, v] ++ π₂) := by
          simpa [List.append_assoc] using
            List.Perm.append_left π₁ (List.Perm.append_right π₂ (List.Perm.swap u v []))
        exact hp1.trans hperm
      · rcases Precedes.of_swap_adj hp with ⟨rfl, rfl⟩ | hp'
        · rw [hfu, hfv]; exact hind
        · exact hinv i j hij hp'
      · simp [hfu, hfv, h1, h2, List.append_assoc]

theorem swapStar_of_swapPerm {T : NodeStructure N} {f : ℕ → Command N D F E}
    {s π : List ℕ} (hsp : SwapPerm T f s π) :
    Relation.ReflTransGen (SwapStep T) (s.map f) (π.map f) := by
  rcases hsp with ⟨hs, hperm, hinv⟩
  induction π generalizing s with
  | nil =>
    have hs_nil : s = [] := hperm.nil_eq.symm
    subst hs_nil
    exact Relation.ReflTransGen.refl
  | cons x π' ih =>
    have hx_mem : x ∈ s := hperm.mem_iff.mp (List.mem_cons_self ..)
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hx_mem
    have hs_nodup : (s₁ ++ x :: s₂).Nodup := hs.imp Nat.ne_of_lt
    have hperm' : π'.Perm (s₁ ++ s₂) :=
      List.Perm.cons_inv (a := x)
        (by simpa using hperm.trans (List.perm_cons_append_cons x .rfl).symm)
    have hs' : (s₁ ++ s₂).Pairwise (· < ·) :=
      hs.sublist (List.Sublist.append_left (List.sublist_cons_self x s₂) s₁)
    have hpull : ∀ y ∈ s₁, Indep T (f y) (f x) := fun y hy ↦ by
      have hy_lt : y < x := by
        rw [List.pairwise_append] at hs
        exact hs.2.2 y hy x (List.mem_cons_self ..)
      have hy_π' : y ∈ π' := hperm'.mem_iff.mpr (List.mem_append_left s₂ hy)
      obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hy_π'
      exact hinv y x hy_lt ⟨[], r₁, r₂, by simp [hr]⟩
    have hstep1 : Relation.ReflTransGen (SwapStep T)
        ((s₁ ++ x :: s₂).map f) (f x :: (s₁ ++ s₂).map f) := by
      simpa [List.map_append] using swapStar_pull_left (s₁.map f) (s₂.map f) (by
        intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact hpull y hy)
    have hinv' : ∀ i j, i < j → Precedes π' j i → Indep T (f i) (f j) := by
      intro i j hij ⟨p₁, p₂, p₃, hp⟩
      exact hinv i j hij ⟨x :: p₁, p₂, p₃, by simp [hp]⟩
    exact hstep1.trans (by simpa using swapStar_congr_mid [f x] [] (ih hs' hperm' hinv'))

private theorem mem_flatMap_bucket {bucket : ℕ → ℕ} {s : List ℕ} {K m : ℕ} :
    m ∈ (List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b)) ↔
      m ∈ s ∧ bucket m < K := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, hm, rfl⟩; exact ⟨hm, hb⟩
  · rintro ⟨hm, hlt⟩; exact ⟨bucket m, hlt, hm, rfl⟩

private theorem nodup_flatMap_bucket {bucket : ℕ → ℕ} {s : List ℕ} (hs : s.Nodup) (K : ℕ) :
    ((List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))).Nodup := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine List.Nodup.append ih (hs.filter _) (List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
    have h1 := (mem_flatMap_bucket.mp hx₁).2
    have h2 : bucket x = K := by simpa using (List.mem_filter.mp hx₂).2
    omega

private theorem precedes_append_split {α : Type*} {A B : List α} {x y : α}
    (hdisj : ∀ z ∈ A, z ∉ B) (h : Precedes (A ++ B) x y) :
    Precedes A x y ∨ (x ∈ A ∧ y ∈ B) ∨ Precedes B x y := by
  rcases h with ⟨p₁, p₂, p₃, heq⟩
  induction A generalizing p₁ with
  | nil => exact Or.inr (Or.inr ⟨p₁, p₂, p₃, by simpa using heq⟩)
  | cons a A' ih =>
    cases p₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hy_mem : y ∈ A' ++ B := by rw [heq']; simp
      rcases List.mem_append.mp hy_mem with hyA' | hyB
      · obtain ⟨q₁, q₂, hq⟩ := List.append_of_mem hyA'
        exact Or.inl ⟨[], q₁, q₂, by simp [hq]⟩
      · exact Or.inr (Or.inl ⟨List.mem_cons_self .., hyB⟩)
    | cons z p₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hdisj' : ∀ w ∈ A', w ∉ B := fun w hw ↦ hdisj w (List.mem_cons_of_mem a hw)
      rcases ih hdisj' p₁' heq.2 with ⟨q₁, q₂, q₃, hq⟩ | ⟨hxA', hyB⟩ | hB
      · exact Or.inl ⟨a :: q₁, q₂, q₃, by simp [heq.1, hq]⟩
      · exact Or.inr (Or.inl ⟨List.mem_cons_of_mem a hxA', hyB⟩)
      · exact Or.inr (Or.inr hB)

private theorem precedes_flatMap_bucket {bucket : ℕ → ℕ} {s : List ℕ}
    (hs : s.Pairwise (· < ·)) (K : ℕ) {x y : ℕ}
    (h : Precedes ((List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))) x y) :
    bucket x < bucket y ∨ (bucket x = bucket y ∧ x < y) := by
  induction K with
  | zero =>
    rcases h with ⟨p₁, p₂, p₃, heq⟩; simp at heq
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    have hdisj : ∀ z ∈ (List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b)),
        z ∉ s.filter (fun i ↦ bucket i = K) := fun z hz₁ hz₂ ↦ by
      have h1 := (mem_flatMap_bucket.mp hz₁).2
      have h2 : bucket z = K := by simpa using (List.mem_filter.mp hz₂).2
      omega
    rcases precedes_append_split hdisj h with hL | ⟨hxL, hyR⟩ | hR
    · exact ih hL
    · left
      have h1 := (mem_flatMap_bucket.mp hxL).2
      have h2 : bucket y = K := by simpa using (List.mem_filter.mp hyR).2
      omega
    · right
      have hxb : x ∈ s.filter (fun i ↦ bucket i = K) := by
        rcases hR with ⟨p₁, p₂, p₃, hq⟩; rw [hq]; simp
      have hyb : y ∈ s.filter (fun i ↦ bucket i = K) := by
        rcases hR with ⟨p₁, p₂, p₃, hq⟩; rw [hq]; simp
      have hxK : bucket x = K := by simpa using (List.mem_filter.mp hxb).2
      have hyK : bucket y = K := by simpa using (List.mem_filter.mp hyb).2
      exact ⟨hxK.trans hyK.symm, Precedes.of_pairwise_lt (hs.filter _) hR⟩

private theorem swapStar_bucket {T : NodeStructure N} {f : ℕ → Command N D F E}
    {s π : List ℕ} (hsp : SwapPerm T f s π) (K : ℕ) (bucket : ℕ → ℕ)
    (hb_lt : ∀ m ∈ s, bucket m < K)
    (hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j)) :
    Relation.ReflTransGen (SwapStep T) (s.map f)
      (((List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))).map f) := by
  classical
  rcases hsp with ⟨hs, hperm, hinv⟩
  let π' := (List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))
  have hnodup_s : s.Nodup := hs.imp Nat.ne_of_lt
  have hnodup_π' : π'.Nodup := nodup_flatMap_bucket hnodup_s K
  have hperm' : π'.Perm s := by
    rw [List.perm_ext_iff_of_nodup hnodup_π' hnodup_s]
    intro m
    rw [mem_flatMap_bucket]
    exact ⟨fun ⟨hm, _⟩ ↦ hm, fun hm ↦ ⟨hm, hb_lt m hm⟩⟩
  have hinv' : ∀ i j, i < j → Precedes π' j i → Indep T (f i) (f j) := by
    intro i j hij hp_ji
    have hj_mem : j ∈ s := hperm'.mem_iff.mp (by rcases hp_ji with ⟨p₁, p₂, p₃, hq⟩; rw [hq]; simp)
    have hi_mem : i ∈ s := hperm'.mem_iff.mp (by rcases hp_ji with ⟨p₁, p₂, p₃, hq⟩; rw [hq]; simp)
    rcases precedes_flatMap_bucket hs K hp_ji with hbj | ⟨_, hji⟩
    · have hi_π : i ∈ π := hperm.mem_iff.mpr hi_mem
      have hj_π : j ∈ π := hperm.mem_iff.mpr hj_mem
      rcases list_split_two_of_mem hi_π hj_π (Nat.ne_of_lt hij) with hp_ij | hp_ji_π
      · exact hbucket i hi_mem j hj_mem hij hp_ij hbj
      · exact hinv i j hij hp_ji_π
    · omega
  exact swapStar_of_swapPerm ⟨hs, hperm', hinv'⟩

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i ↦ l.getD i d) = l := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact list_getD_eq_getElem l d hi₂

theorem range_add_eq_append_range' (a b : ℕ) :
    List.range (a + b) = List.range a ++ List.range' a b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + 1) + b by omega, ih (a + 1), List.range_succ,
      List.range'_succ]
    simp [List.append_assoc]

theorem list_pair_adj_of_filter_singletons {β : Type*} (K : ℕ) (bucket : ℕ → ℕ)
    (s : List ℕ) (ins : ℕ → List ℕ) (g : ℕ → β) (B : ℕ) (x y : ℕ)
    (hx : s.filter (fun i ↦ bucket i = B) = [x])
    (hy : s.filter (fun i ↦ bucket i = B + 1) = [y])
    (hBK : B + 1 < K) :
    ∃ L₁ L₂ : List β,
      (((List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))).flatMap ins).map g =
        L₁ ++ (ins x).map g ++ (ins y).map g ++ L₂ := by
  have hK_split :
      List.range K = List.range B ++ [B, B + 1] ++ List.range' (B + 2) (K - (B + 2)) := by
    rw [show K = (B + 2) + (K - (B + 2)) by omega, range_add_eq_append_range',
      List.range_succ, List.range_succ]
    simp [List.append_assoc]
  rw [hK_split]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hx, hy, List.map_append, List.append_assoc]
  exact ⟨_, _, rfl⟩

theorem pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb ↦ by
      simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; subst hb; exact ha⟩

theorem swapStar_bucket_expand {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π : List ℕ}
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (K : ℕ) (bucket : ℕ → ℕ)
    (hb_lt : ∀ m ∈ List.range (pre.length + 1 + post.length), bucket m < K)
    (hbucket : ∀ i ∈ List.range (pre.length + 1 + post.length),
      ∀ j ∈ List.range (pre.length + 1 + post.length),
      i < j → Precedes π i j → bucket j < bucket i →
      Indep T
        ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
        ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD j σ))
    (hk₀_cross : ∀ m ∈ List.range (pre.length + 1 + post.length),
      m ≠ pre.length →
      (m < pre.length ∧ bucket pre.length ≤ bucket m ∨
        pre.length < m ∧ bucket m ≤ bucket pre.length) →
      Indep T σ
        ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD m σ) ∧
      Indep T τ
        ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD m σ)) :
    let k₀ := pre.length
    let s := List.range (pre.length + 1 + post.length)
    let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
    let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
    Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
      ((((List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))).flatMap ins).map g) := by
  classical
  intro k₀ s ins g
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let s' := List.range (pre.length + 2 + post.length)
  let π₀ := (List.range K).flatMap (fun b ↦ s.filter (fun i ↦ bucket i = b))
  let π' := π₀.flatMap ins
  have hs_pw : s.Pairwise (· < ·) := pairwise_lt_range _
  have hs'_pw : s'.Pairwise (· < ·) := pairwise_lt_range _
  have hnodup_π₀ : π₀.Nodup := nodup_flatMap_bucket (hs_pw.imp Nat.ne_of_lt) K
  have hperm₀ : π₀.Perm s := by
    rw [List.perm_ext_iff_of_nodup hnodup_π₀ (hs_pw.imp Nat.ne_of_lt)]
    intro m; rw [mem_flatMap_bucket]
    exact ⟨fun ⟨hm, _⟩ ↦ hm, fun hm ↦ ⟨hm, hb_lt m hm⟩⟩
  have hins_nodup : ∀ m, (ins m).Nodup := fun m ↦ by
    dsimp [ins]; split_ifs with h1 h2
    · exact List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩
    · exact List.nodup_singleton _
    · exact List.nodup_singleton _
  have hins_disj : ∀ a b, a ≠ b → ∀ z ∈ ins a, z ∉ ins b := fun a b hab z hza hzb ↦ by
    dsimp [ins] at hza hzb
    split_ifs at hza <;> split_ifs at hzb <;> simp at hza hzb <;> omega
  have hnodup_π' : π'.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun m _ ↦ hins_nodup m, ?_⟩
    exact hnodup_π₀.imp fun hab z hza hzb ↦ hins_disj _ _ hab z hza hzb
  have hperm' : π'.Perm s' := by
    rw [List.perm_ext_iff_of_nodup hnodup_π' (hs'_pw.imp Nat.ne_of_lt)]
    intro z
    simp only [π', List.mem_flatMap, s', List.mem_range]
    constructor
    · rintro ⟨m, hm, hzm⟩
      have hm_s : m ∈ s := hperm₀.mem_iff.mp hm
      simp only [s, List.mem_range] at hm_s
      dsimp [ins] at hzm; split_ifs at hzm <;> simp at hzm <;> omega
    · intro hz
      by_cases hz_lt : z < k₀
      · refine ⟨z, hperm₀.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
        dsimp [ins]; simp [Nat.ne_of_lt hz_lt, hz_lt]
      · by_cases hz_eq1 : z = k₀
        · refine ⟨k₀, hperm₀.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
          dsimp [ins]; simp [hz_eq1]
        · by_cases hz_eq2 : z = k₀ + 1
          · refine ⟨k₀, hperm₀.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
            dsimp [ins]; simp [hz_eq2]
          · refine ⟨z - 1, hperm₀.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
            dsimp [ins]
            have h1 : z - 1 ≠ k₀ := by omega
            have h2 : ¬ z - 1 < k₀ := by omega
            simp [h1, h2]; omega
  have hg_lt : ∀ m, m < k₀ → g m = f m := fun m hm ↦ by
    dsimp [g, f]
    rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm]
  have hg_gt : ∀ m, k₀ < m → m < pre.length + 1 + post.length →
      g (m + 1) = f m := fun m hm1 hm2 ↦ by
    dsimp [g, f]
    rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem _ _ (by simp; omega)]
    have h1 : (pre ++ [σ, τ]).length ≤ m + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ m := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1; simp
  have hg_k0 : g k₀ = σ := by
    dsimp [g]
    rw [list_getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp [k₀]), List.getElem_append_right (by simp [k₀])]
    simp [k₀]
  have hg_k1 : g (k₀ + 1) = τ := by
    dsimp [g]
    rw [list_getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp [k₀]), List.getElem_append_right (by simp [k₀])]
    simp [k₀]
  have hinv' : ∀ a b, a < b → Precedes π' b a → Indep T (g a) (g b) := by
    intro a b hab hp_ba
    have ha_π' : a ∈ π' := by rcases hp_ba with ⟨_, _, _, hq⟩; rw [hq]; simp
    have hb_π' : b ∈ π' := by rcases hp_ba with ⟨_, _, _, hq⟩; rw [hq]; simp
    obtain ⟨ma, hma, ha_in⟩ := List.mem_flatMap.mp ha_π'
    obtain ⟨mb, hmb, hb_in⟩ := List.mem_flatMap.mp hb_π'
    have hma_s : ma ∈ s := hperm₀.mem_iff.mp hma
    have hmb_s : mb ∈ s := hperm₀.mem_iff.mp hmb
    have hma_lt : ma < pre.length + 1 + post.length := List.mem_range.mp hma_s
    have hmb_lt : mb < pre.length + 1 + post.length := List.mem_range.mp hmb_s
    have hne : ma ≠ mb := by
      intro heq; subst heq
      dsimp [ins] at ha_in hb_in
      split_ifs at ha_in hb_in with hmk <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in hb_in
      · rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
        · omega
        · obtain ⟨p₁, p₂, hp₀⟩ := List.append_of_mem hma
          have hp_ab : Precedes π' k₀ (k₀ + 1) := by
            have hπ'eq : π' = p₁.flatMap ins ++ [k₀, k₀ + 1] ++ p₂.flatMap ins := by
              simp [π', hp₀, ins, hmk, List.flatMap_append, List.append_assoc]
            exact hπ'eq ▸ ⟨p₁.flatMap ins, [], p₂.flatMap ins, by simp⟩
          exact Precedes.asymm_of_nodup hnodup_π' hp_ab hp_ba
        · omega
        · omega
      · omega
      · omega
    have hm_lt : ma < mb := by
      dsimp [ins] at ha_in hb_in
      split_ifs at ha_in hb_in <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in hb_in
      all_goals rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl <;> omega
    have hp_ba₀ : Precedes π₀ mb ma := by
      rcases list_split_two_of_mem hmb hma hne.symm with h1 | ⟨p₁, p₂, p₃, hπ₀⟩
      · exact h1
      · exfalso
        have hp_ab : Precedes π' a b := by
          have hπ'eq : π' = (p₁.flatMap ins ++ ins ma) ++
              (p₂.flatMap ins ++ ins mb ++ p₃.flatMap ins) := by
            simp [π', hπ₀, List.flatMap_append, List.append_assoc]
          have ha_L : a ∈ p₁.flatMap ins ++ ins ma := List.mem_append_right _ ha_in
          have hb_R : b ∈ p₂.flatMap ins ++ ins mb ++ p₃.flatMap ins :=
            List.mem_append_left _ (List.mem_append_right _ hb_in)
          exact hπ'eq ▸ (by simpa [List.append_assoc] using Precedes.of_mem_append_mid ha_L hb_R [])
        exact Precedes.asymm_of_nodup hnodup_π' hp_ab hp_ba
    have hbm : bucket mb < bucket ma := by
      rcases precedes_flatMap_bucket hs_pw K hp_ba₀ with h1 | ⟨_, h2⟩
      · exact h1
      · omega
    have hga : ma = k₀ ∧ (g a = σ ∨ g a = τ) ∨ (ma ≠ k₀ ∧ g a = f ma) := by
      dsimp [ins] at ha_in; split_ifs at ha_in with h1 h2
      · rcases List.mem_cons.mp ha_in with rfl | ha_in'
        · exact Or.inl ⟨h1, Or.inl hg_k0⟩
        · simp only [List.mem_singleton] at ha_in'; rw [ha_in']
          exact Or.inl ⟨h1, Or.inr hg_k1⟩
      · simp only [List.mem_singleton] at ha_in; rw [ha_in]
        exact Or.inr ⟨h1, hg_lt ma h2⟩
      · simp only [List.mem_singleton] at ha_in; rw [ha_in]
        exact Or.inr ⟨h1, hg_gt ma (by omega) hma_lt⟩
    have hgb : mb = k₀ ∧ (g b = σ ∨ g b = τ) ∨ (mb ≠ k₀ ∧ g b = f mb) := by
      dsimp [ins] at hb_in; split_ifs at hb_in with h1 h2
      · rcases List.mem_cons.mp hb_in with rfl | hb_in'
        · exact Or.inl ⟨h1, Or.inl hg_k0⟩
        · simp only [List.mem_singleton] at hb_in'; rw [hb_in']
          exact Or.inl ⟨h1, Or.inr hg_k1⟩
      · simp only [List.mem_singleton] at hb_in; rw [hb_in]
        exact Or.inr ⟨h1, hg_lt mb h2⟩
      · simp only [List.mem_singleton] at hb_in; rw [hb_in]
        exact Or.inr ⟨h1, hg_gt mb (by omega) hmb_lt⟩
    rcases hga with ⟨hma_eq, hga⟩ | ⟨_, hga⟩
    · rcases hgb with ⟨hmb_eq, _⟩ | ⟨hmb_ne, hgb⟩
      · exact absurd (hma_eq.trans hmb_eq.symm) hne
      · have hma_pre : ma = pre.length := hma_eq
        have hk := hk₀_cross mb hmb_s hmb_ne
          (Or.inr ⟨hma_pre ▸ hm_lt, hma_pre ▸ Nat.le_of_lt hbm⟩)
        rw [hgb]
        rcases hga with hga | hga
        · rw [hga]; exact hk.1
        · rw [hga]; exact hk.2
    · rcases hgb with ⟨hmb_eq, hgb⟩ | ⟨_, hgb⟩
      · have hmb_pre : mb = pre.length := hmb_eq
        have hk := hk₀_cross ma hma_s (by omega)
          (Or.inl ⟨hmb_pre ▸ hm_lt, hmb_pre ▸ Nat.le_of_lt hbm⟩)
        rw [hga]
        rcases hgb with hgb | hgb
        · rw [hgb]; exact hk.1.symm
        · rw [hgb]; exact hk.2.symm
      · rw [hga, hgb]
        have hma_π : ma ∈ π := hsp.2.1.mem_iff.mpr hma_s
        have hmb_π : mb ∈ π := hsp.2.1.mem_iff.mpr hmb_s
        rcases list_split_two_of_mem hma_π hmb_π (Nat.ne_of_lt hm_lt) with hp_ij | hp_ji
        · exact hbucket ma hma_s mb hmb_s hm_lt hp_ij hbm
        · exact hsp.2.2 ma mb hm_lt hp_ji
  have hs'_len : pre.length + 2 + post.length = (pre ++ [σ, τ] ++ post).length := by simp; omega
  have hmap_eq : s'.map g = pre ++ [σ, τ] ++ post := by
    simpa [s', g, hs'_len] using map_getD_range (pre ++ [σ, τ] ++ post) σ
  simpa [hmap_eq] using swapStar_of_swapPerm ⟨hs'_pw, hperm', hinv'⟩

theorem SwapPerm.pairwise {T : NodeStructure N} {f : ℕ → Command N D F E} {s π : List ℕ}
    (h : SwapPerm T f s π) : s.Pairwise (· < ·) := (swapPerm_iff.mp h).1

theorem SwapPerm.perm {T : NodeStructure N} {f : ℕ → Command N D F E} {s π : List ℕ}
    (h : SwapPerm T f s π) : π.Perm s := (swapPerm_iff.mp h).2.1

theorem SwapPerm.indep {T : NodeStructure N} {f : ℕ → Command N D F E} {s π : List ℕ}
    (h : SwapPerm T f s π) {i j : ℕ} (hij : i < j) (hp : Precedes π j i) :
    Indep T (f i) (f j) := (swapPerm_iff.mp h).2.2 i j hij hp

theorem u_lt_v_of_swapPerm_break {T : NodeStructure N} {f : ℕ → Command N D F E}
    {s π p₁ p₂ : List ℕ} {u v : ℕ} (hsp : SwapPerm T f s π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (hbc : BreakCond T (f u) (f v)) : u < v := by
  by_contra hnl
  have huv_ne : u ≠ v := by
    intro heq
    have hnd : π.Nodup := hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
    rw [hπ, List.nodup_append, List.nodup_append] at hnd
    simp [heq] at hnd
  have hvu : v < u := lt_of_le_of_ne (Nat.not_lt.mp hnl) huv_ne.symm
  have hp : Precedes π u v := hπ ▸ ⟨p₁, [], p₂, by simp⟩
  exact hbc.not_indep (hsp.indep hvu hp).symm

theorem mem_pair_split {α : Type*} {p₁ p₂ : List α} {u v m : α}
    (hm : m ∈ p₁ ++ [u, v] ++ p₂) (hmu : m ≠ u) (hmv : m ≠ v) : m ∈ p₁ ∨ m ∈ p₂ := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (h | rfl | rfl) | h
  · exact Or.inl h
  · exact absurd rfl hmu
  · exact absurd rfl hmv
  · exact Or.inr h

theorem precedes_left_right {α : Type*} {p₁ p₂ : List α} {u v a b : α}
    (ha : a ∈ p₁) (hb : b ∈ p₂) : Precedes (p₁ ++ [u, v] ++ p₂) a b :=
  Precedes.of_mem_append_mid ha hb [u, v]

theorem precedes_left_u {α : Type*} {p₁ p₂ : List α} {u v a : α}
    (ha : a ∈ p₁) : Precedes (p₁ ++ [u, v] ++ p₂) a u := by
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem ha
  exact ⟨q₁, q₂, v :: p₂, by simp [List.append_assoc]⟩

theorem precedes_left_v {α : Type*} {p₁ p₂ : List α} {u v a : α}
    (ha : a ∈ p₁) : Precedes (p₁ ++ [u, v] ++ p₂) a v := by
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem ha
  exact ⟨q₁, q₂ ++ [u], p₂, by simp [List.append_assoc]⟩

theorem precedes_u_right {α : Type*} {p₁ p₂ : List α} {u v b : α}
    (hb : b ∈ p₂) : Precedes (p₁ ++ [u, v] ++ p₂) u b := by
  obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hb
  exact ⟨p₁, v :: r₁, r₂, by simp [List.append_assoc]⟩

theorem precedes_v_right {α : Type*} {p₁ p₂ : List α} {u v b : α}
    (hb : b ∈ p₂) : Precedes (p₁ ++ [u, v] ++ p₂) v b := by
  obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hb
  exact ⟨p₁ ++ [u], r₁, r₂, by simp [List.append_assoc]⟩

theorem precedes_asymm_of_mem_pair {α : Type*} {p₁ p₂ : List α} {u v a b : α}
    (hnd : (p₁ ++ [u, v] ++ p₂).Nodup) (hp : Precedes (p₁ ++ [u, v] ++ p₂) a b)
    (hb : b ∈ p₁) : a ∈ p₁ := by
  have ha : a ∈ p₁ ++ [u, v] ++ p₂ := by rcases hp with ⟨_, _, _, hq⟩; rw [hq]; simp
  by_cases hau : a = u
  · subst hau; exact absurd hp (fun h ↦ Precedes.asymm_of_nodup hnd h (precedes_left_u hb))
  · by_cases hav : a = v
    · subst hav; exact absurd hp (fun h ↦ Precedes.asymm_of_nodup hnd h (precedes_left_v hb))
    · rcases mem_pair_split ha hau hav with ha1 | ha2
      · exact ha1
      · exact absurd hp (fun h ↦ Precedes.asymm_of_nodup hnd h (precedes_left_right hb ha2))

theorem filter_range_singleton {p : ℕ → Bool} {n x : ℕ} (hx : x < n)
    (hp : ∀ m < n, p m = true ↔ m = x) :
    (List.range n).filter p = [x] := by
  have hnd : ((List.range n).filter p).Nodup := (List.nodup_range (n := n)).filter _
  rw [List.perm_singleton.mp ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton x)).mpr ?_)]
  intro m; simp only [List.mem_filter, List.mem_range, List.mem_singleton]
  exact ⟨fun ⟨hm, hpm⟩ ↦ (hp m hm).mp hpm, fun h ↦ h ▸ ⟨hx, (hp x hx).mpr rfl⟩⟩

theorem filter_range_singleton_prop {p : ℕ → Prop} [DecidablePred p] {n x : ℕ} (hx : x < n)
    (hp : ∀ m < n, p m ↔ m = x) :
    (List.range n).filter (fun i ↦ decide (p i)) = [x] :=
  filter_range_singleton hx fun m hm ↦ by simpa [decide_eq_true_eq] using hp m hm

theorem ite_of_pos {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

theorem ite_of_neg {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split_ifs; rfl

end RewritingContraction

end

end Papers.arxiv_2110_06313
