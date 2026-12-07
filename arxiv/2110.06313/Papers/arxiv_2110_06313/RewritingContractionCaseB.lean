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

public import «Papers».arxiv_2110_06313.RewritingContraction
public import «Papers».arxiv_2110_06313.RewritingContractionBreak

/-!
# Case B (`empty -> ... -> empty`) Base Lemmas and Endpoint Cases

This module formalizes the Case B (`σ.inType = .empty ∧ τ.outType = .empty`) base predicates,
independence/breaking transfer lemmas, and the endpoint cases (`v = k₀` and `u = k₀`) of the
contraction-breaking lift for Theorem `` of *Algebra of Data Reconciliation*
(`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `BadB`, `badB_iff`, `caseB_indep_of_not_badB`, `caseB_break_left`, `caseB_break_right`.
* `caseB_ge_of_break_omega`, `caseB_ge_of_break_omega_left`, `caseB_indep_of_lt_omega`.
* `caseB_vk0`, `caseB_uk0`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B base and endpoint
  cases).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- Ancestor obstruction for Case B: `x` lies strictly above `n` and is not `(D, D)`. -/
def BadB (T : NodeStructure N) (n : N) (x : Command N D F E) : Prop :=
  T.lt x.node n ∧ ¬ (x.inType = .dir ∧ x.outType = .dir)

@[simp]
theorem badB_iff {T : NodeStructure N} {n : N} {x : Command N D F E} :
    BadB T n x ↔ T.lt x.node n ∧ ¬ (x.inType = .dir ∧ x.outType = .dir) := by
  unfold BadB; rfl

theorem caseB_indep_of_not_badB {T : NodeStructure N}
    {σ τ x : Command N D F E} (hnode : σ.node = τ.node) (hσi : σ.inType = .empty)
    (hind : Indep T ⟨σ.node, σ.inType, τ.outVal⟩ x) (hnb : ¬ BadB T σ.node x) :
    Indep T σ x ∧ Indep T τ x := by
  have hωi : (⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E).inType = σ.inType := rfl
  rcases indep_iff.mp hind with ⟨hne, hbody⟩
  have hne' : τ.node ≠ x.node := hnode ▸ hne
  rcases hbody with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
  · exact ⟨indep_iff.mpr ⟨hne, Or.inl hinc⟩, indep_iff.mpr ⟨hne', Or.inl (hnode ▸ hinc)⟩⟩
  · rcases hty with ⟨h1, _⟩ | hxe
    · rw [hωi, hσi] at h1; cases h1
    · exact ⟨indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inr hxe⟩)⟩,
        indep_iff.mpr ⟨hne', Or.inr (Or.inl ⟨hnode ▸ hlt, Or.inr hxe⟩)⟩⟩
  · have hxd : x.inType = .dir ∧ x.outType = .dir := by_contra fun hn ↦ hnb ⟨hlt, hn⟩
    exact ⟨indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inl hxd⟩)⟩,
      indep_iff.mpr ⟨hne', Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inl hxd⟩)⟩⟩

theorem caseB_break_left {T : NodeStructure N}
    {σ τ x : Command N D F E} (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hbc : BreakCond T x ⟨σ.node, σ.inType, τ.outVal⟩) : BreakCond T x σ := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  have hωo : ω.outType = .empty := by
    rw [Command.outType_def]; dsimp [ω]; rw [← Command.outType_def]; exact hτo
  rw [breakCond_iff] at hbc ⊢
  rcases hbc with ⟨hn, htp⟩ | ⟨hne, _, hnind⟩
  · exact Or.inl ⟨hn, htp⟩
  · refine Or.inr ⟨hne, fun hord ↦ ?_, fun hind ↦ hnind ?_⟩
    · rcases orderRel_iff.mp hord with ⟨_, _, _, h3, _⟩ | ⟨hp, _⟩
      · rw [hσi] at h3; cases h3
      · exact hnind (indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨T.lt_of_parent hp, Or.inr ⟨hσi, hωo⟩⟩)⟩)
    · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, hty⟩
      · exact indep_iff.mpr ⟨hne, Or.inl hinc⟩
      · exact indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inr ⟨hσi, hωo⟩⟩)⟩
      · rcases hty with ⟨h1, _⟩ | hxe
        · rw [hσi] at h1; cases h1
        · exact indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inr hxe⟩)⟩

theorem caseB_break_right {T : NodeStructure N}
    {σ τ x : Command N D F E} (hnode : σ.node = τ.node) (hσi : σ.inType = .empty)
    (hτo : τ.outType = .empty) (hbc : BreakCond T ⟨σ.node, σ.inType, τ.outVal⟩ x) :
    BreakCond T τ x := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  have hωo : ω.outType = .empty := by
    rw [Command.outType_def]; dsimp [ω]; rw [← Command.outType_def]; exact hτo
  rw [breakCond_iff] at hbc ⊢
  rcases hbc with ⟨hn, htp⟩ | ⟨hne, _, hnind⟩
  · exact Or.inl ⟨hnode.symm.trans hn, by rwa [hτo, ← hωo]⟩
  · refine Or.inr ⟨hnode ▸ hne, fun hord ↦ ?_, fun hind ↦ hnind ?_⟩
    · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨_, _, h2, _⟩
      · exact hnind (indep_iff.mpr
          ⟨hne, Or.inr (Or.inr ⟨T.lt_of_parent (hnode ▸ hp), Or.inr ⟨hσi, hωo⟩⟩)⟩)
      · rw [hτo] at h2; cases h2
    · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, _⟩
      · exact indep_iff.mpr ⟨hne, Or.inl (hnode ▸ hinc)⟩
      · rcases hty with ⟨_, h2⟩ | hxe
        · rw [hτo] at h2; cases h2
        · exact indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hnode ▸ hlt, Or.inr hxe⟩)⟩
      · exact indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inr ⟨hσi, hωo⟩⟩)⟩

theorem caseB_ge_of_break_omega {T : NodeStructure N}
    {σ τ x : Command N D F E} (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hbc : BreakCond T ⟨σ.node, σ.inType, τ.outVal⟩ x) :
    T.le σ.node x.node ∧ (x.node = σ.node → x.inType ≠ .empty) ∧
      (T.lt σ.node x.node → ¬ (x.inType = .empty ∧ x.outType = .empty)) := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  have hωo : ω.outType = .empty := by
    rw [Command.outType_def]; dsimp [ω]; rw [← Command.outType_def]; exact hτo
  change BreakCond T ω x at hbc
  rw [breakCond_iff] at hbc
  rcases hbc with ⟨hn, htp⟩ | ⟨hne, _, hnind⟩
  · dsimp only [ω] at hn htp
    exact ⟨hn ▸ T.le_refl _, fun _ h ↦ htp (hωo.trans h.symm),
      fun hlt ↦ absurd (hn ▸ hlt) (T.lt_irrefl _)⟩
  · have hne' : σ.node ≠ x.node := hne
    refine ⟨?_, fun h ↦ absurd h.symm hne', fun hlt hee ↦
      hnind (indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inr hee⟩)⟩)⟩
    by_contra hnle
    by_cases hlt : T.lt x.node σ.node
    · exact hnind (indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inr ⟨hσi, hωo⟩⟩)⟩)
    · have hnd : T.IndepNodes σ.node x.node := T.indepNodes_iff.mpr
        ⟨hnle, fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun heq ↦ hne' heq.symm) hlt⟩
      exact hnind (indep_iff.mpr ⟨hne, Or.inl hnd⟩)

theorem caseB_ge_of_break_omega_left {T : NodeStructure N}
    {σ τ x : Command N D F E} (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hbc : BreakCond T x ⟨σ.node, σ.inType, τ.outVal⟩) :
    T.le σ.node x.node ∧ (x.node = σ.node → x.outType ≠ .empty) ∧
      (T.lt σ.node x.node → ¬ (x.inType = .empty ∧ x.outType = .empty)) := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  have hωo : ω.outType = .empty := by
    rw [Command.outType_def]; dsimp [ω]; rw [← Command.outType_def]; exact hτo
  change BreakCond T x ω at hbc
  rw [breakCond_iff] at hbc
  rcases hbc with ⟨hn, htp⟩ | ⟨hne, _, hnind⟩
  · dsimp only [ω] at hn htp
    exact ⟨hn ▸ T.le_refl _, fun _ h ↦ htp (h.trans hσi.symm),
      fun hlt ↦ absurd (hn ▸ hlt) (T.lt_irrefl _)⟩
  · have hne' : x.node ≠ σ.node := hne
    refine ⟨?_, fun h ↦ absurd h hne', fun hlt hee ↦
      hnind (indep_iff.mpr ⟨hne, Or.inr (Or.inr ⟨hlt, Or.inr hee⟩)⟩)⟩
    by_contra hnle
    by_cases hlt : T.lt x.node σ.node
    · exact hnind (indep_iff.mpr ⟨hne, Or.inr (Or.inl ⟨hlt, Or.inr ⟨hσi, hωo⟩⟩)⟩)
    · have hnd : T.IndepNodes x.node σ.node := T.indepNodes_iff.mpr
        ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim hne' hlt, hnle⟩
      exact hnind (indep_iff.mpr ⟨hne, Or.inl hnd⟩)

theorem caseB_indep_of_lt_omega {T : NodeStructure N}
    {σ τ x y : Command N D F E} (hσi : σ.inType = .empty)
    (hind : Indep T x ⟨σ.node, σ.inType, τ.outVal⟩) (hx : T.lt σ.node x.node)
    (hy : ¬ T.le σ.node y.node) : Indep T x y := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  have hωi : ω.inType = .empty := hσi
  change Indep T x ω at hind
  have hxe : x.inType = .empty ∧ x.outType = .empty := by
    rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, hty⟩
    · exact absurd (T.le_of_lt hx) (T.indepNodes_iff.mp hinc).2
    · exact absurd hlt (T.lt_asymm hx)
    · rcases hty with ⟨h1, _⟩ | hee
      · rw [hωi] at h1; cases h1
      · exact hee
  have hne_xy : x.node ≠ y.node := fun h ↦ hy (h ▸ T.le_of_lt hx)
  by_cases hyσ : T.lt y.node σ.node
  · exact indep_iff.mpr ⟨hne_xy, Or.inr (Or.inr ⟨T.lt_trans hyσ hx, Or.inr hxe⟩)⟩
  · have hinc : T.IndepNodes y.node σ.node := T.indepNodes_iff.mpr
      ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun heq ↦ hy (heq ▸ T.le_refl _)) hyσ, hy⟩
    refine indep_iff.mpr ⟨hne_xy, Or.inl (T.indepNodes_iff.mpr ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩)⟩
    · exact hy (T.le_trans (T.le_of_lt hx) hxy)
    · rcases T.comparable_of_le_of_le (T.le_of_lt hx) hyx with h | h
      · exact (T.indepNodes_iff.mp hinc).2 h
      · exact (T.indepNodes_iff.mp hinc).1 h

private theorem caseB_push_right_to_sigma_vk0 {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ : Command N D F E) {x : Command N D F E}
    (hbx : BreakCond T x σ) (hle : T.le σ.node x.node)
    (hx_eq : x.node = σ.node → x.outType ≠ .empty)
    {L₁ mid L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [x] ++ mid ++ [σ, τ] ++ L₂))
    (hmid : ∀ y ∈ mid, ¬ T.le σ.node y.node) :
    Wequiv T (listW l) 0 := by
  induction mid generalizing L₁ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁) (q := τ :: L₂)
      (by simp [List.append_assoc]) hbx
  | cons y mid' ih =>
    by_cases hind : Indep T x y
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [x] ++ mid' ++ [σ, τ] ++ L₂) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap L₁ (mid' ++ [σ, τ] ++ L₂) hind)
      exact ih hsw' fun z hz ↦ hmid z (List.mem_cons_of_mem y hz)
    · have hnle_σy : ¬ T.le σ.node y.node := hmid y (List.mem_cons_self ..)
      have hne_xy : x.node ≠ y.node := fun h ↦ hnle_σy (h ▸ hle)
      have hy_lt : T.lt y.node σ.node := by
        by_contra hnlt
        have hinc : T.IndepNodes y.node σ.node := T.indepNodes_iff.mpr
          ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun heq ↦ hnle_σy (heq ▸ T.le_refl _)) hnlt,
            hnle_σy⟩
        refine hind (indep_iff.mpr ⟨hne_xy, Or.inl (T.indepNodes_iff.mpr ⟨fun hxy ↦ ?_,
          fun hyx ↦ ?_⟩)⟩)
        · exact hnle_σy (T.le_trans hle hxy)
        · rcases T.comparable_of_le_of_le hle hyx with h | h
          · exact (T.indepNodes_iff.mp hinc).2 h
          · exact (T.indepNodes_iff.mp hinc).1 h
      have hlt_yx : T.lt y.node x.node := T.lt_of_lt_of_le hy_lt hle
      have hbc : BreakCond T x y := by
        rw [breakCond_iff]
        refine Or.inr ⟨hne_xy, fun hord ↦ ?_, hind⟩
        rcases orderRel_iff.mp hord with ⟨hp, _, hxo, _, _⟩ | ⟨hp, _⟩
        · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt_σx
          · exact hx_eq heq.symm hxo
          · exact T.lt_irrefl _ (T.lt_of_le_of_lt (T.le_parent_of_lt hlt_σx hp) hy_lt)
        · exact T.lt_asymm hlt_yx (T.lt_of_parent hp)
      exact wequiv_zero_of_swap_break hsw (p := L₁) (q := mid' ++ [σ, τ] ++ L₂)
        (by simp [List.append_assoc]) hbc

private theorem caseB_push_left_to_tau_uk0 {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ : Command N D F E) {x : Command N D F E}
    (hbx : BreakCond T τ x) (hle : T.le τ.node x.node)
    (hx_eq : x.node = τ.node → x.inType ≠ .empty)
    {L₁ mid L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ mid ++ [x] ++ L₂))
    (hmid : ∀ y ∈ mid, ¬ T.le τ.node y.node) :
    Wequiv T (listW l) 0 := by
  induction mid using List.reverseRecOn generalizing L₂ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ]) (q := L₂)
      (by simp [List.append_assoc]) hbx
  | append_singleton mid' y ih =>
    by_cases hind : Indep T y x
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [σ, τ] ++ mid' ++ [x] ++ (y :: L₂)) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [σ, τ] ++ mid') L₂ hind)
      exact ih hsw' fun z hz ↦ hmid z (List.mem_append_left [y] hz)
    · have hnle_τy : ¬ T.le τ.node y.node := hmid y (by simp)
      have hne_yx : y.node ≠ x.node := fun h ↦ hnle_τy (h ▸ hle)
      have hy_lt : T.lt y.node τ.node := by
        by_contra hnlt
        have hinc : T.IndepNodes y.node τ.node := T.indepNodes_iff.mpr
          ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun heq ↦ hnle_τy (heq ▸ T.le_refl _)) hnlt,
            hnle_τy⟩
        refine hind (indep_iff.mpr ⟨hne_yx, Or.inl (T.indepNodes_iff.mpr ⟨fun hyx ↦ ?_,
          fun hxy ↦ ?_⟩)⟩)
        · rcases T.comparable_of_le_of_le hle hyx with h | h
          · exact (T.indepNodes_iff.mp hinc).2 h
          · exact (T.indepNodes_iff.mp hinc).1 h
        · exact hnle_τy (T.le_trans hle hxy)
      have hlt_yx : T.lt y.node x.node := T.lt_of_lt_of_le hy_lt hle
      have hbc : BreakCond T y x := by
        rw [breakCond_iff]
        refine Or.inr ⟨hne_yx, fun hord ↦ ?_, hind⟩
        rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, _, hxi, _⟩
        · exact T.lt_asymm hlt_yx (T.lt_of_parent hp)
        · rcases T.le_iff_eq_or_lt.mp hle with heq | hlt_τx
          · exact hx_eq heq.symm hxi
          · exact T.lt_irrefl _ (T.lt_of_le_of_lt (T.le_parent_of_lt hlt_τx hp) hy_lt)
      exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ, τ] ++ mid') (q := L₂)
        (by simp [List.append_assoc]) hbc

theorem caseB_vk0 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, pre.length] ++ p₂) (huk : u < pre.length)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ⟨σ.node, σ.inType, τ.outVal⟩) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 1
    else if m = k₀ then 3
    else if m < k₀ then if m ∈ p₁ then 0 else if T.lt σ.node (f m).node then 4 else 2
    else 5
  have hb_lt : ∀ m ∈ s, bucket m < 6 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = u
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = k₀
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m < k₀
          · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₁
            · rw [ite_of_pos h5]; decide
            · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
              · rw [ite_of_pos h6]; decide
              · rw [ite_of_neg h6]; decide
          · rw [ite_of_neg h4]; decide
  have hf_k0 : f k₀ = ω := by
    dsimp [f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp
  have hp_mem_p2 : ∀ m ∈ s, u < m → m < k₀ → m ∉ p₁ → m ∈ p₂ := by
    intro m hm hmu hmk hmp1
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hmu.ne' hmk.ne with h | h
    · exact absurd h hmp1
    · exact h
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    have hi_π : i ∈ p₁ ++ [u, k₀] ++ p₂ := hπ ▸ hsp.perm.mem_iff.mpr hi
    have hj_lt : j < k₀ := by
      by_contra hnl
      by_cases hil : i < k₀
      · have hbi_le : bucket i ≤ 4 := by
          dsimp [bucket]
          by_cases h1 : i < u
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : i = u
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2, ite_of_neg hil.ne, ite_of_pos hil]
              by_cases h5 : i ∈ p₁
              · rw [ite_of_pos h5]; decide
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f i).node
                · rw [ite_of_pos h6]
                · rw [ite_of_neg h6]; decide
        by_cases hjk : j = k₀
        · subst j
          have hbi4 : bucket i = 4 := by
            have hbj3 : bucket k₀ = 3 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
            omega
          have hiu_lt : ¬ i < u := fun h ↦ by
            have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos h]
            omega
          have hiu_ne : i ≠ u := fun heq ↦ by
            subst i
            have : bucket u = 1 := by
              dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
            omega
          have hip2 : i ∈ p₂ := by
            by_contra hni
            rcases mem_pair_split hi_π hiu_ne hij.ne with hip1 | h
            · have : bucket i = 0 := by
                dsimp [bucket]; rw [ite_of_neg hiu_lt, ite_of_neg hiu_ne, ite_of_neg hij.ne,
                  ite_of_pos hij, ite_of_pos hip1]
              omega
            · exact hni h
          have hnd : (p₁ ++ [u, k₀] ++ p₂).Nodup := by
            rw [← hπ]; exact hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
          exact absurd (hπ ▸ hp_ij) fun h ↦ Precedes.asymm_of_nodup hnd h (precedes_v_right hip2)
        · have hbj5 : bucket j = 5 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjk,
              ite_of_neg hnl]
          omega
      · by_cases hik : i = k₀
        · subst i
          have hbi3 : bucket k₀ = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
          have hbj5 : bucket j = 5 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hij.ne',
              ite_of_neg hnl]
          omega
        · have hbi5 : bucket i = 5 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hik,
              ite_of_neg hil]
          have hbj5 : bucket j = 5 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg (by omega),
              ite_of_neg hnl]
          omega
    have hiu : u ≤ i := by
      by_contra hlt
      have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (Nat.not_le.mp hlt)]
      omega
    have hj_gt : u < j := by omega
    by_cases hjp1 : j ∈ p₁
    · by_cases hiu_eq : i = u
      · subst i; exact hsp.indep hij (by rw [hπ]; exact precedes_left_u hjp1)
      · have hi_p2 : i ∈ p₂ := hp_mem_p2 i hi (by omega) (by omega) fun hmem ↦ by
          have : bucket i = 0 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_eq, ite_of_neg (by omega),
              ite_of_pos (by omega), ite_of_pos hmem]
          omega
        exact hsp.indep hij (by rw [hπ]; exact precedes_left_right hjp1 hi_p2)
    · have hbj_ge2 : 2 ≤ bucket j := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hj_gt.ne', ite_of_neg hj_lt.ne,
          ite_of_pos hj_lt, ite_of_neg hjp1]
        by_cases h6 : T.lt σ.node (f j).node
        · rw [ite_of_pos h6]; decide
        · rw [ite_of_neg h6]
      have hbj_ne3 : bucket j ≠ 3 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hj_gt.ne', ite_of_neg hj_lt.ne,
          ite_of_pos hj_lt, ite_of_neg hjp1]
        by_cases h6 : T.lt σ.node (f j).node
        · rw [ite_of_pos h6]; decide
        · rw [ite_of_neg h6]; decide
      have hbi4 : bucket i = 4 := by
        have hil : i < k₀ := by omega
        have hbi_le : bucket i ≤ 4 := by
          dsimp [bucket]
          by_cases h1 : i < u
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : i = u
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2, ite_of_neg hil.ne, ite_of_pos hil]
              by_cases h5 : i ∈ p₁
              · rw [ite_of_pos h5]; decide
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f i).node
                · rw [ite_of_pos h6]
                · rw [ite_of_neg h6]; decide
        have hbi_ne3 : bucket i ≠ 3 := by
          dsimp [bucket]
          by_cases h1 : i < u
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : i = u
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2, ite_of_neg hil.ne, ite_of_pos hil]
              by_cases h5 : i ∈ p₁
              · rw [ite_of_pos h5]; decide
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f i).node
                · rw [ite_of_pos h6]; decide
                · rw [ite_of_neg h6]; decide
        omega
      have hbj2 : bucket j = 2 := by omega
      have hnlt_j : ¬ T.lt σ.node (f j).node := fun hltj ↦ by
        have : bucket j = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hj_gt.ne', ite_of_neg hj_lt.ne,
            ite_of_pos hj_lt, ite_of_neg hjp1, ite_of_pos hltj]
        omega
      have hiu_ne : i ≠ u := by
        intro heq; subst i
        have : bucket u = 1 := by dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        omega
      have hip1 : i ∉ p₁ := fun hmem ↦ by
        have : bucket i = 0 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_ne, ite_of_neg (by omega),
            ite_of_pos (by omega), ite_of_pos hmem]
        omega
      have hlt_i : T.lt σ.node (f i).node := by
        by_contra hni
        have : bucket i = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_ne, ite_of_neg (by omega),
            ite_of_pos (by omega), ite_of_neg hip1, ite_of_neg hni]
        omega
      have hi_p2 : i ∈ p₂ := hp_mem_p2 i hi (by omega) (by omega) hip1
      have hj_p2 : j ∈ p₂ := hp_mem_p2 j hj hj_gt hj_lt hjp1
      have hind_iω : Indep T (f i) ω := by
        rw [← hf_k0]; exact hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hi_p2)
      have hind_jω : Indep T (f j) ω := by
        rw [← hf_k0]; exact hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hj_p2)
      have hnle_j : ¬ T.le σ.node (f j).node := fun hle ↦
        (T.le_iff_eq_or_lt.mp hle).elim (fun h ↦ hind_jω.ne_node h.symm) hnlt_j
      exact caseB_indep_of_lt_omega hσi hind_iω hlt_i hnle_j
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m hm hne hcross
    have hk3 : bucket k₀ = 3 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk3] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmu : u < m := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have : bucket m = 1 := by
            subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
      have hmp1 : m ∉ p₁ := fun hmem ↦ by
        have : bucket m = 0 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hne,
            ite_of_pos h1, ite_of_pos hmem]
        omega
      have hlt_m : T.lt σ.node (f m).node := by
        by_contra hnlt
        have : bucket m = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hne,
            ite_of_pos h1, ite_of_neg hmp1, ite_of_neg hnlt]
        omega
      have hmp2 : m ∈ p₂ := hp_mem_p2 m hm hmu h1 hmp1
      have hind_ωm : Indep T ω (f m) := by
        rw [← hf_k0]; exact (hsp.indep h1 (by rw [hπ]; exact precedes_v_right hmp2)).symm
      exact caseB_indep_of_not_badB hnode hσi hind_ωm fun ⟨hlt, _⟩ ↦ T.lt_asymm hlt hlt_m
    · have : bucket m = 5 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
          ite_of_neg (by omega)]
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 6 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 1)) = [u] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = k₀
          · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < k₀
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₁
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfk : s.filter (fun i ↦ decide (bucket i = 3)) = [k₀] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = k₀
          · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < k₀
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₁
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
  let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
  have hgu : g u = f u := by
    dsimp [g, f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_left huk,
      List.getElem_append_left (by simp; omega), List.getElem_append_left huk]
  have hgk0 : g k₀ = σ := by
    dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_refl _)]; simp
  have hgk1 : g (k₀ + 1) = τ := by
    dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_succ _)]
    simp [Nat.add_sub_cancel_left]
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  change Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
    ((((List.range 6).flatMap (fun b ↦ s.filter (fun i ↦ decide (bucket i = b)))).flatMap
      ins).map g) at hsw
  rw [hr6] at hsw
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfu, hfk,
    List.flatMap_append, List.map_append] at hsw
  have hinsu : (ins u).map g = [f u] := by
    dsimp [ins]; rw [ite_of_neg huk.ne, ite_of_pos huk]; simp [hgu]
  have hinsk : (ins k₀).map g = [σ, τ] := by
    dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
  rw [hinsu, hinsk] at hsw
  change BreakCond T (f u) ω at hbc
  obtain ⟨hle, hxeq, _⟩ := caseB_ge_of_break_omega_left hσi hτo hbc
  have hmid : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      ¬ T.le σ.node y.node := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hm_lt_k0 : m < k₀ := by
      by_contra hnl; dsimp [bucket] at hmb
      by_cases h1 : m < u
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg h1] at hmb; by_cases h2 : m = u
        · rw [ite_of_pos h2] at hmb; omega
        · rw [ite_of_neg h2] at hmb; by_cases h3 : m = k₀
          · rw [ite_of_pos h3] at hmb; omega
          · rw [ite_of_neg h3, ite_of_neg hnl] at hmb; omega
    have hmu : u < m := by
      by_contra hle'; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle') with h1 | heq
      · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
        omega
      · have : bucket m = 1 := by
          subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        omega
    have hmp1 : m ∉ p₁ := fun hmem ↦ by
      have : bucket m = 0 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hm_lt_k0.ne,
          ite_of_pos hm_lt_k0, ite_of_pos hmem]
      omega
    have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
      have : bucket m = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hm_lt_k0.ne,
          ite_of_pos hm_lt_k0, ite_of_neg hmp1, ite_of_pos hlt]
      omega
    have hmp2 : m ∈ p₂ := hp_mem_p2 m hmb.1 hmu hm_lt_k0 hmp1
    have hind_mω : Indep T (f m) ω := by
      rw [← hf_k0]; exact hsp.indep hm_lt_k0 (by rw [hπ]; exact precedes_v_right hmp2)
    have hnle_m : ¬ T.le σ.node (f m).node := fun hle' ↦
      (T.le_iff_eq_or_lt.mp hle').elim (fun h ↦ hind_mω.ne_node h.symm) hnlt_m
    dsimp [ins] at hzm; rw [ite_of_neg hm_lt_k0.ne, ite_of_pos hm_lt_k0] at hzm
    simp only [List.mem_singleton] at hzm; rw [hzm]
    have hgm : g m = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt_k0,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt_k0]
    rwa [hgm]
  exact caseB_push_right_to_sigma_vk0 σ τ (caseB_break_left hσi hτo hbc) hle hxeq
    (by simpa [List.append_assoc] using hsw) hmid

theorem caseB_uk0 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [pre.length, v] ++ p₂) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length)
    (hbc : BreakCond T ⟨σ.node, σ.inType, τ.outVal⟩
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < k₀ then 0
    else if m = k₀ then 2
    else if m = v then 4
    else if m < v then if m ∈ p₂ then 5 else if T.lt σ.node (f m).node then 1 else 3
    else 5
  have hb_lt : ∀ m ∈ s, bucket m < 6 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < k₀
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = k₀
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = v
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m < v
          · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₂
            · rw [ite_of_pos h5]; decide
            · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
              · rw [ite_of_pos h6]; decide
              · rw [ite_of_neg h6]; decide
          · rw [ite_of_neg h4]; decide
  have hf_k0 : f k₀ = ω := by
    dsimp [f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp
  have hp_mem_p1 : ∀ m ∈ s, k₀ < m → m < v → m ∉ p₂ → m ∈ p₁ := by
    intro m hm hkm hmv hmp2
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hkm.ne' hmv.ne with h | h
    · exact h
    · exact absurd h hmp2
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    have hi_π : i ∈ p₁ ++ [k₀, v] ++ p₂ := hπ ▸ hsp.perm.mem_iff.mpr hi
    have hj_π : j ∈ p₁ ++ [k₀, v] ++ p₂ := hπ ▸ hsp.perm.mem_iff.mpr hj
    have hki : k₀ < i := by
      by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
      · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
        omega
      · have hbi2 : bucket k₀ = 2 := by
          dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        have hbj1 : bucket j = 1 := by
          have : 1 ≤ bucket j := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hij.ne']
            by_cases h3 : j = v
            · rw [ite_of_pos h3]; decide
            · rw [ite_of_neg h3]; by_cases h4 : j < v
              · rw [ite_of_pos h4]; by_cases h5 : j ∈ p₂
                · rw [ite_of_pos h5]; decide
                · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f j).node
                  · rw [ite_of_pos h6]
                  · rw [ite_of_neg h6]; decide
              · rw [ite_of_neg h4]; decide
          omega
        have hjp2 : j ∉ p₂ := fun hmem ↦ by
          by_cases h3 : j = v
          · have : bucket j = 4 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hij.ne', ite_of_pos h3]
            omega
          · by_cases h4 : j < v
            · have : bucket j = 5 := by
                dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hij.ne', ite_of_neg h3,
                  ite_of_pos h4, ite_of_pos hmem]
              omega
            · have : bucket j = 5 := by
                dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hij.ne', ite_of_neg h3,
                  ite_of_neg h4]
              omega
        have hjv : j ≠ v := fun heq ↦ by
          subst j; have : bucket v = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkv.ne', ite_of_pos rfl]
          omega
        rcases mem_pair_split hj_π hij.ne' hjv with hjp1 | hjp2'
        · have hnd : (p₁ ++ [k₀, v] ++ p₂).Nodup := by
            rw [← hπ]; exact hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
          exact absurd (hπ ▸ hp_ij) fun h ↦ Precedes.asymm_of_nodup hnd h (precedes_left_u hjp1)
        · exact absurd hjp2' hjp2
    by_cases hjv : j = v
    · subst j
      have hbv4 : bucket v = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkv.ne', ite_of_pos rfl]
      have hbi5 : bucket i = 5 := by
        have hle5 : bucket i ≤ 5 := Nat.lt_succ_iff.mp (hb_lt i hi)
        omega
      have hip2 : i ∈ p₂ := by
        by_contra hnp2
        rcases mem_pair_split hi_π hki.ne' hij.ne with hip1 | hip2
        · have : bucket i ≤ 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg hij.ne,
              ite_of_pos hij, ite_of_neg hnp2]
            by_cases h6 : T.lt σ.node (f i).node
            · rw [ite_of_pos h6]; decide
            · rw [ite_of_neg h6]
          omega
        · exact hnp2 hip2
      exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hip2)
    · have hj_lt_v : j < v := by
        by_contra hnv
        have hbj5 : bucket j = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjv,
            ite_of_neg hnv]
        have hle5 : bucket i ≤ 5 := Nat.lt_succ_iff.mp (hb_lt i hi)
        omega
      have hjp2 : j ∉ p₂ := fun hmem ↦ by
        have : bucket j = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjv,
            ite_of_pos hj_lt_v, ite_of_pos hmem]
        have hle5 : bucket i ≤ 5 := Nat.lt_succ_iff.mp (hb_lt i hi)
        omega
      have hjp1 : j ∈ p₁ := hp_mem_p1 j hj (by omega) hj_lt_v hjp2
      by_cases hip2 : i ∈ p₂
      · exact hsp.indep hij (by rw [hπ]; exact precedes_left_right hjp1 hip2)
      · have hbi_le3 : bucket i ≤ 3 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg (by omega),
            ite_of_pos (by omega), ite_of_neg hip2]
          by_cases h6 : T.lt σ.node (f i).node
          · rw [ite_of_pos h6]; decide
          · rw [ite_of_neg h6]
        have hbi_ne2 : bucket i ≠ 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg (by omega),
            ite_of_pos (by omega), ite_of_neg hip2]
          by_cases h6 : T.lt σ.node (f i).node
          · rw [ite_of_pos h6]; decide
          · rw [ite_of_neg h6]; decide
        have hbj1 : bucket j = 1 := by
          have : 1 ≤ bucket j := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjv,
              ite_of_pos hj_lt_v, ite_of_neg hjp2]
            by_cases h6 : T.lt σ.node (f j).node
            · rw [ite_of_pos h6]
            · rw [ite_of_neg h6]; decide
          have hbj_ne2 : bucket j ≠ 2 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjv,
              ite_of_pos hj_lt_v, ite_of_neg hjp2]
            by_cases h6 : T.lt σ.node (f j).node
            · rw [ite_of_pos h6]; decide
            · rw [ite_of_neg h6]; decide
          omega
        have hbi3 : bucket i = 3 := by omega
        have hnlt_i : ¬ T.lt σ.node (f i).node := fun hli ↦ by
          have : bucket i = 1 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg (by omega),
              ite_of_pos (by omega), ite_of_neg hip2, ite_of_pos hli]
          omega
        have hlt_j : T.lt σ.node (f j).node := by
          by_contra hnj
          have : bucket j = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjv,
              ite_of_pos hj_lt_v, ite_of_neg hjp2, ite_of_neg hnj]
          omega
        have hip1 : i ∈ p₁ := hp_mem_p1 i hi hki (by omega) hip2
        have hind_iω : Indep T (f i) ω := by
          rw [← hf_k0]; exact (hsp.indep hki (by rw [hπ]; exact precedes_left_u hip1)).symm
        have hind_jω : Indep T (f j) ω := by
          rw [← hf_k0]; exact (hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hjp1)).symm
        have hnle_i : ¬ T.le σ.node (f i).node := fun hle ↦
          (T.le_iff_eq_or_lt.mp hle).elim (fun h ↦ hind_iω.ne_node h.symm) hnlt_i
        exact (caseB_indep_of_lt_omega hσi hind_jω hlt_j hnle_i).symm
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m hm hne hcross
    have hk2 : bucket k₀ = 2 := by
      dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
    rw [hk2] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
      omega
    · have hmv : m < v := by
        by_contra hnl; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
        · have : bucket m = 5 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_neg hlt.ne',
              ite_of_neg (Nat.not_lt.mpr hlt.le)]
          omega
        · have : bucket v = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_pos rfl]
          omega
      have hmp2 : m ∉ p₂ := fun hmem ↦ by
        have : bucket m = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_neg hmv.ne,
            ite_of_pos hmv, ite_of_pos hmem]
        omega
      have hlt_m : T.lt σ.node (f m).node := by
        by_contra hnlt
        have : bucket m = 3 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_neg hmv.ne,
            ite_of_pos hmv, ite_of_neg hmp2, ite_of_neg hnlt]
        omega
      have hmp1 : m ∈ p₁ := hp_mem_p1 m hm h1 hmv hmp2
      have hind_ωm : Indep T ω (f m) := by
        rw [← hf_k0]; exact hsp.indep h1 (by rw [hπ]; exact precedes_left_u hmp1)
      exact caseB_indep_of_not_badB hnode hσi hind_ωm fun ⟨hlt, _⟩ ↦ T.lt_asymm hlt hlt_m
  have hsw := swapStar_bucket_expand pre post σ τ hsp 6 bucket hb_lt hbucket hk₀_cross
  have hfk : s.filter (fun i ↦ decide (bucket i = 2)) = [k₀] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = v
          · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < v
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₂
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfv : s.filter (fun i ↦ decide (bucket i = 4)) = [v] :=
    filter_range_singleton_prop hv_len fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = v
          · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < v
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₂
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
  let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
  have hgv : g (v + 1) = f v := by
    dsimp [g, f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    have h1 : (pre ++ [σ, τ]).length ≤ v + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ v := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]; congr 1; simp
  have hgk0 : g k₀ = σ := by
    dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_refl _)]; simp
  have hgk1 : g (k₀ + 1) = τ := by
    dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_succ _)]
    simp [Nat.add_sub_cancel_left]
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  change Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
    ((((List.range 6).flatMap (fun b ↦ s.filter (fun i ↦ decide (bucket i = b)))).flatMap
      ins).map g) at hsw
  rw [hr6] at hsw
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfk, hfv,
    List.flatMap_append, List.map_append] at hsw
  have hinsk : (ins k₀).map g = [σ, τ] := by
    dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
  have hinsv : (ins v).map g = [f v] := by
    dsimp [ins]; rw [ite_of_neg hkv.ne', ite_of_neg (Nat.not_lt.mpr hkv.le)]; simp [hgv]
  rw [hinsk, hinsv] at hsw
  change BreakCond T ω (f v) at hbc
  obtain ⟨hle, hxeq, _⟩ := caseB_ge_of_break_omega hσi hτo hbc
  have hmid : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 3))).flatMap ins).map g,
      ¬ T.le τ.node y.node := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 3 := by simpa using hm
    have hkm : k₀ < m := by
      by_contra hnl; dsimp [bucket] at hmb
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hnl) with h1 | rfl
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
    have hmv : m < v := by
      by_contra hnl; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hkm.ne'] at hmb
      by_cases h3 : m = v
      · rw [ite_of_pos h3] at hmb; omega
      · rw [ite_of_neg h3, ite_of_neg hnl] at hmb; omega
    have hmp2 : m ∉ p₂ := fun hmem ↦ by
      have : bucket m = 5 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hmv.ne,
          ite_of_pos hmv, ite_of_pos hmem]
      omega
    have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
      have : bucket m = 1 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hmv.ne,
          ite_of_pos hmv, ite_of_neg hmp2, ite_of_pos hlt]
      omega
    have hmp1 : m ∈ p₁ := hp_mem_p1 m hmb.1 hkm hmv hmp2
    have hind_mω : Indep T (f m) ω := by
      rw [← hf_k0]; exact (hsp.indep hkm (by rw [hπ]; exact precedes_left_u hmp1)).symm
    have hnle_m : ¬ T.le σ.node (f m).node := fun hle' ↦
      (T.le_iff_eq_or_lt.mp hle').elim (fun h ↦ hind_mω.ne_node h.symm) hnlt_m
    dsimp [ins] at hzm; rw [ite_of_neg hkm.ne', ite_of_neg (Nat.not_lt.mpr hkm.le)] at hzm
    simp only [List.mem_singleton] at hzm; subst hzm
    have hgm : g (m + 1) = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      have h1 : (pre ++ [σ, τ]).length ≤ m + 1 := by simp; omega
      have h2 : (pre ++ [ω]).length ≤ m := by simp; omega
      rw [List.getElem_append_right h1, List.getElem_append_right h2]; congr 1; simp
    rw [hgm, ← hnode]; exact hnle_m
  exact caseB_push_left_to_tau_uk0 σ τ (caseB_break_right hnode hσi hτo hbc)
    (hnode ▸ hle) (fun h ↦ hxeq (h.trans hnode.symm))
    (L₁ := ((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g ++
      ((s.filter (fun i ↦ decide (bucket i = 1))).flatMap ins).map g)
    (L₂ := ((s.filter (fun i ↦ decide (bucket i = 5))).flatMap ins).map g)
    (by simpa [List.append_assoc] using hsw) hmid

end RewritingContractionCaseB

end

end Papers.arxiv_2110_06313
