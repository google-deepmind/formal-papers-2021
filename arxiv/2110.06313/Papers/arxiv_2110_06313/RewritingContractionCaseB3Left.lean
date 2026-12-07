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
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB

/-!
# Case B (`u < k₀ < v`, `k₀ ∈ p₂`) Left-Breaking Subcase

This module formalizes the `BadB T σ.node (f v) ∧ BreakCond T (f u) σ` subcase of
`u < k₀ < v` with `k₀ ∈ p₂` in Case B (`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseB_ukv_p2_badB_left`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₂`, left-breaking branch `BreakCond T (f u) σ`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB3Left

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def SafeMidBL (T : NodeStructure N) (n : N) (y : Command N D F E) : Prop :=
  (T.lt n y.node ∧ y.inType = .empty ∧ y.outType = .empty) ∨
    (T.lt y.node n ∧ y.inType = .dir ∧ y.outType = .dir) ∨
    T.IndepNodes n y.node

private def NotSafeMidClassBL (n : N) (y : Command N D F E) : Prop :=
  y.node = n ∧ y.inType = .empty ∧ y.outType = .empty

private def BreakSigmaClass (T : NodeStructure N) (n : N) (y : Command N D F E) : Prop :=
  T.lt y.node n ∧ ¬ (y.inType = .dir ∧ y.outType = .dir) ∧
    ((y.inType = .empty ∧ y.outType = .empty) ∨ ¬ T.parent n = some y.node)

private theorem caseB_safeMidBL_indep_of_node {T : NodeStructure N} {n : N}
    {y z : Command N D F E} (hzn : z.node = n) (hy : SafeMidBL T n y) : Indep T y z := by
  rcases hy with ⟨hlt, hyi, hyo⟩ | ⟨hlt, hyi, hyo⟩ | hinc
  · exact (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hzn ▸ hlt),
      Or.inr (Or.inl ⟨hzn ▸ hlt, Or.inr ⟨hyi, hyo⟩⟩)⟩).symm
  · exact (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hzn ▸ hlt),
      Or.inr (Or.inr ⟨hzn ▸ hlt, Or.inl ⟨hyi, hyo⟩⟩)⟩).symm
  · exact (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1
        (by rw [← hzn, h]; exact T.le_refl _),
      Or.inl (by rw [hzn]; exact hinc)⟩).symm

private theorem caseB_indep_fv_class {T : NodeStructure N} {n : N}
    {fv y : Command N D F E} (hbad : BadB T n fv) (hind : Indep T y fv) :
    SafeMidBL T n y ∨ NotSafeMidClassBL n y ∨ BreakSigmaClass T n y := by
  obtain ⟨hlt_fvn, hfnd⟩ := badB_iff.mp hbad
  rcases (indep_iff.mp hind).2 with hinc | ⟨hlt_yfv, hty⟩ | ⟨hlt_fvy, hty⟩
  · left; right; right
    refine T.indepNodes_iff.mpr ⟨fun hny ↦
      (T.indepNodes_iff.mp hinc).2 (T.le_trans (T.le_of_lt hlt_fvn) hny), fun hyn ↦ ?_⟩
    rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fvn) hyn with h | h
    · exact (T.indepNodes_iff.mp hinc).2 h
    · exact (T.indepNodes_iff.mp hinc).1 h
  · have hlt_yn : T.lt y.node n := T.lt_trans hlt_yfv hlt_fvn
    by_cases hydd : y.inType = .dir ∧ y.outType = .dir
    · exact Or.inl (Or.inr (Or.inl ⟨hlt_yn, hydd⟩))
    · refine Or.inr (Or.inr ⟨hlt_yn, hydd, Or.inr fun hp ↦ ?_⟩)
      exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_yfv (T.le_parent_of_lt hlt_fvn hp))
  · have hye : y.inType = .empty ∧ y.outType = .empty :=
      hty.elim (fun hd ↦ absurd hd hfnd) id
    by_cases hyn : y.node = n
    · exact Or.inr (Or.inl ⟨hyn, hye⟩)
    · rcases node_lt_trichotomy T (fun h ↦ hyn h.symm) with hinc' | hlt_ny | hlt_yn
      · exact Or.inl (Or.inr (Or.inr hinc'))
      · exact Or.inl (Or.inl ⟨hlt_ny, hye⟩)
      · exact Or.inr (Or.inr ⟨hlt_yn, (fun ⟨h1, _⟩ ↦ by rw [hye.1] at h1; cases h1), Or.inl hye⟩)

private theorem caseB_breakSigma_indep_notSafeMidBL {T : NodeStructure N} {n : N}
    {y z : Command N D F E} (h1 : BreakSigmaClass T n y) (h2 : NotSafeMidClassBL n z) :
    Indep T y z :=
  indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h2.1 ▸ h1.1),
    Or.inr (Or.inl ⟨h2.1 ▸ h1.1, Or.inr h2.2⟩)⟩

private theorem caseB_breakSigma_breakCond {T : NodeStructure N} {n : N}
    {σ y : Command N D F E} (hσn : σ.node = n)
    (hσo : σ.outType ≠ .empty) (hy : BreakSigmaClass T n y) : BreakCond T y σ := by
  obtain ⟨hlt_yn, hynd, hrest⟩ := hy
  have hlt_yσ : T.lt y.node σ.node := hσn ▸ hlt_yn
  have hne : y.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_yσ)
  have hni : ¬ Indep T y σ := fun hind ↦ by
    rcases (indep_iff.mp hind).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_yσ)
    · rcases hty with hd | ⟨_, h2⟩
      · exact hynd hd
      · exact hσo h2
    · exact T.lt_asymm hlt_yσ hlt'
  have hno : ¬ OrderRel T y σ := fun hord ↦ by
    rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, hyo, _, _⟩
    · exact T.lt_irrefl _ (T.lt_trans hlt_yσ (T.lt_of_parent hp))
    · rcases hrest with hye | hnp
      · rw [hye.2] at hyo; cases hyo
      · exact hnp (hσn ▸ hp)
  exact breakCond_iff.mpr (Or.inr ⟨hne, hno, hni⟩)

private theorem caseB_push_fu_right_pref {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fu σ τ : Command N D F E}
    (hσn : σ.node = n) (hσi : σ.inType = .empty) (hbx : BreakCond T fu σ)
    (L₁ pref L₂ : List (Command N D F E))
    (hpref : ∀ y ∈ pref, NotSafeMidClassBL n y)
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [fu] ++ pref ++ [σ, τ] ++ L₂)) :
    Wequiv T (listW l) 0 := by
  induction pref generalizing L₁ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁) (q := τ :: L₂)
      (by simp [List.append_assoc]) hbx
  | cons y pref' ih =>
    obtain ⟨hyn, hyi, hyo⟩ := hpref y (List.mem_cons_self ..)
    by_cases hind : Indep T fu y
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [fu] ++ pref' ++ [σ, τ] ++ L₂) :=
        hsw.tail (by
          simpa [List.append_assoc] using
            SwapStep.swap L₁ (pref' ++ [σ, τ] ++ L₂) hind)
      exact ih (L₁ ++ [y]) (fun z hz ↦ hpref z (List.mem_cons_of_mem y hz)) hsw'
    · have hby' : BreakCond T fu y := by
        rw [breakCond_iff]
        by_cases heq : fu.node = y.node
        · exact Or.inl ⟨heq, fun htp ↦ hbx.not_break_same (heq.trans (hyn.trans hσn.symm))
            (htp.trans (hyi.trans hσi.symm))⟩
        · refine Or.inr ⟨heq, fun hord ↦ ?_, hind⟩
          rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨hp, _⟩
          · rw [hyi] at h1; cases h1
          · exact hind (indep_iff.mpr ⟨heq, Or.inr (Or.inl ⟨T.lt_of_parent hp, Or.inr ⟨hyi, hyo⟩⟩)⟩)
      exact wequiv_zero_of_swap_break hsw (p := L₁) (q := pref' ++ [σ, τ] ++ L₂)
        (by simp [List.append_assoc]) hby'

private theorem caseB_peel_safeMidBL {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fu σ τ : Command N D F E}
    (hσn : σ.node = n) (hnode : σ.node = τ.node) (hσi : σ.inType = .empty)
    (hσo : σ.outType ≠ .empty) (hbx : BreakCond T fu σ) :
    ∀ (m : ℕ) (rest pref L₁ L₂ : List (Command N D F E)),
      rest.length = m →
      (∀ y ∈ pref, NotSafeMidClassBL n y) →
      (∀ y ∈ rest, SafeMidBL T n y ∨ NotSafeMidClassBL n y ∨ BreakSigmaClass T n y) →
      Relation.ReflTransGen (SwapStep T) l (L₁ ++ [fu] ++ rest ++ pref ++ [σ, τ] ++ L₂) →
      Wequiv T (listW l) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rest pref L₁ L₂ hlen hpref hrest hsw
    cases rest using List.reverseRecOn with
    | nil =>
      exact caseB_push_fu_right_pref hσn hσi hbx L₁ pref L₂ hpref
        (by simpa [List.append_assoc] using hsw)
    | append_singleton rest' y =>
      have hy := hrest y (by simp)
      have hrest' : ∀ z ∈ rest', SafeMidBL T n z ∨ NotSafeMidClassBL n z ∨ BreakSigmaClass T n z :=
        fun z hz ↦ hrest z (by simp [hz])
      rcases hy with hsafe | hnsafe | hbreak
      · have h_ind_pref : ∀ z ∈ pref, Indep T y z :=
          fun z hz ↦ caseB_safeMidBL_indep_of_node (hpref z hz).1 hsafe
        have hsw0 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [fu] ++ rest') ++ y :: pref ++ ([σ, τ] ++ L₂)) := by
          simpa [List.append_assoc] using hsw
        have hsw1 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [y, σ, τ] ++ L₂) := by
          simpa [List.append_assoc] using hsw0.trans
            (swapStar_push_right (L₁ ++ [fu] ++ rest') pref ([σ, τ] ++ L₂) h_ind_pref)
        have hind_σ : Indep T y σ := caseB_safeMidBL_indep_of_node hσn hsafe
        have hind_τ : Indep T y τ :=
          caseB_safeMidBL_indep_of_node (hnode.symm.trans hσn) hsafe
        have hsw2 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [σ] ++ [y, τ] ++ L₂) :=
          hsw1.tail (by
            simpa [List.append_assoc] using
              SwapStep.swap (L₁ ++ [fu] ++ rest' ++ pref) (τ :: L₂) hind_σ)
        have hsw3 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [σ, τ] ++ (y :: L₂)) :=
          hsw2.tail (by
            simpa [List.append_assoc] using
              SwapStep.swap (L₁ ++ [fu] ++ rest' ++ pref ++ [σ]) L₂ hind_τ)
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' pref L₁ (y :: L₂) rfl hpref hrest' hsw3
      · have hpref' : ∀ z ∈ y :: pref, NotSafeMidClassBL n z := fun z hz ↦ by
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz <;> [exact hnsafe; exact hpref z hz]
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' (y :: pref) L₁ L₂ rfl hpref' hrest'
          (by simpa [List.append_assoc] using hsw)
      · have h_ind_pref : ∀ z ∈ pref, Indep T y z :=
          fun z hz ↦ caseB_breakSigma_indep_notSafeMidBL hbreak (hpref z hz)
        have hsw0 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [fu] ++ rest') ++ y :: pref ++ ([σ, τ] ++ L₂)) := by
          simpa [List.append_assoc] using hsw
        have hsw1 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [y, σ, τ] ++ L₂) := by
          simpa [List.append_assoc] using hsw0.trans
            (swapStar_push_right (L₁ ++ [fu] ++ rest') pref ([σ, τ] ++ L₂) h_ind_pref)
        have hbt : BreakCond T y σ := caseB_breakSigma_breakCond hσn hσo hbreak
        exact wequiv_zero_of_swap_break hsw1 (p := L₁ ++ [fu] ++ rest' ++ pref)
          (q := τ :: L₂) (by simp [List.append_assoc]) hbt

/-- Case B (`u < k₀ < v`, `k₀ ∈ p₂`), left-breaking branch: if `BadB T σ.node (f v)` and `f u`
breaks with `σ`, then `pre ++ [σ, τ] ++ post ≡ʷ 0`. -/
theorem caseB_ukv_p2_badB_left {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hσo : σ.outType ≠ .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hk₀_p2 : pre.length ∈ p₂)
    (hbad : BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbx : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ) σ) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 1
    else if m < k₀ then if m ∈ p₂ then 2 else 0
    else if m = k₀ then 3
    else 4
  have hb_lt : ∀ m ∈ s, bucket m < 5 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = u
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m < k₀
        · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₂
          · rw [ite_of_pos h4]; decide
          · rw [ite_of_neg h4]; decide
        · rw [ite_of_neg h3]; by_cases h5 : m = k₀
          · rw [ite_of_pos h5]; decide
          · rw [ite_of_neg h5]; decide
  have hnd : (p₁ ++ [u, v] ++ p₂).Nodup := by
    rw [← hπ]; exact hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
  have hu_np1 : u ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 u hmem u (by simp) rfl
  have hp1_bucket : ∀ m ∈ p₁, bucket m = if m < k₀ then 0 else 4 := by
    intro m hm
    have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
    have hmk : m ≠ k₀ := fun h ↦ by
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 k₀ (List.mem_append_left [u, v] (h ▸ hm)) k₀ hk₀_p2 rfl
    have hmp2 : m ∉ p₂ := fun hmem ↦ by
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 m (List.mem_append_left [u, v] hm) m hmem rfl
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1, ite_of_pos (by omega : m < k₀)]
    · rw [ite_of_neg h1, ite_of_neg hmu]
      by_cases h3 : m < k₀
      · rw [ite_of_pos h3, ite_of_neg hmp2, ite_of_pos h3]
      · rw [ite_of_neg h3, ite_of_neg hmk, ite_of_neg h3]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    exfalso
    by_cases hjp1 : j ∈ p₁
    · have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      rw [hp1_bucket i hip1, hp1_bucket j hjp1] at hbj
      split_ifs at hbj <;> omega
    · by_cases hju : j < u
      · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hju]
        have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hju)]
        omega
      · by_cases hjeq : j = u
        · have : bucket j = 1 := by
            dsimp [bucket]; rw [ite_of_neg hju, ite_of_pos hjeq]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (hjeq ▸ hij)]
          omega
        · by_cases hjk : j < k₀
          · have hjp2 : j ∈ p₂ := by
              rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hj) hjeq (by omega) with h | h
              · exact absurd h hjp1
              · exact h
            have hbj2 : bucket j = 2 := by
              dsimp [bucket]; rw [ite_of_neg hju, ite_of_neg hjeq, ite_of_pos hjk, ite_of_pos hjp2]
            have hbi_le2 : bucket i ≤ 2 := by
              have hik : i < k₀ := by omega
              dsimp [bucket]; by_cases h1 : i < u
              · rw [ite_of_pos h1]; decide
              · rw [ite_of_neg h1]; by_cases h2 : i = u
                · rw [ite_of_pos h2]; decide
                · rw [ite_of_neg h2, ite_of_pos hik]; split_ifs <;> decide
            omega
          · by_cases hjk_eq : j = k₀
            · have hbj3 : bucket j = 3 := by
                dsimp [bucket]; rw [ite_of_neg hju, ite_of_neg hjeq, ite_of_neg hjk,
                  ite_of_pos hjk_eq]
              have hbi_le2 : bucket i ≤ 2 := by
                have hik : i < k₀ := by omega
                dsimp [bucket]; by_cases h1 : i < u
                · rw [ite_of_pos h1]; decide
                · rw [ite_of_neg h1]; by_cases h2 : i = u
                  · rw [ite_of_pos h2]; decide
                  · rw [ite_of_neg h2, ite_of_pos hik]; split_ifs <;> decide
              omega
            · have hbj4 : bucket j = 4 := by
                dsimp [bucket]; rw [ite_of_neg hju, ite_of_neg hjeq, ite_of_neg hjk,
                  ite_of_neg hjk_eq]
              have := hb_lt i hi; omega
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m _ hne hcross
    have hk3 : bucket k₀ = 3 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne',
        ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
    rw [hk3] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hle2 : bucket m ≤ 2 := by
        dsimp [bucket]; by_cases h1' : m < u
        · rw [ite_of_pos h1']; decide
        · rw [ite_of_neg h1']; by_cases h2' : m = u
          · rw [ite_of_pos h2']; decide
          · rw [ite_of_neg h2', ite_of_pos h1]; split_ifs <;> decide
      omega
    · have : bucket m = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega),
          ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_neg hne]
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 5 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 1)) = [u] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m < k₀
          · rw [ite_of_pos h3]; split_ifs <;> exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h4 : m = k₀
            · rw [ite_of_pos h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfk : s.filter (fun i ↦ decide (bucket i = 3)) = [k₀] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m < k₀
          · rw [ite_of_pos h3]; split_ifs <;> exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
          · rw [ite_of_neg h3]; by_cases h4 : m = k₀
            · rw [ite_of_pos h4]; exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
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
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  change Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
    ((((List.range 5).flatMap (fun b ↦ s.filter (fun i ↦ decide (bucket i = b)))).flatMap
      ins).map g) at hsw
  rw [hr5] at hsw
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfu, hfk,
    List.flatMap_append, List.map_append] at hsw
  have hinsu : (ins u).map g = [f u] := by
    dsimp [ins]; rw [ite_of_neg huk.ne, ite_of_pos huk]; simp [hgu]
  have hinsk : (ins k₀).map g = [σ, τ] := by
    dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
  rw [hinsu, hinsk] at hsw
  have hB₂ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      SafeMidBL T σ.node y ∨ NotSafeMidClassBL σ.node y ∨ BreakSigmaClass T σ.node y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hmu : u < m := by
      by_contra hle; dsimp [bucket] at hmb
      rcases lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | rfl
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
    have hmk : m < k₀ := by
      by_contra hnl; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hnl] at hmb
      by_cases h5 : m = k₀
      · rw [ite_of_pos h5] at hmb; omega
      · rw [ite_of_neg h5] at hmb; omega
    have hmp2 : m ∈ p₂ := by
      by_contra hnp2; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_pos hmk, ite_of_neg hnp2] at hmb
      omega
    dsimp [ins] at hzm; rw [ite_of_neg hmk.ne, ite_of_pos hmk] at hzm
    simp only [List.mem_singleton] at hzm; rw [hzm]
    have hgm : g m = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hmk,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hmk]
    rw [hgm]
    exact caseB_indep_fv_class hbad
      (hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hmp2))
  change BreakCond T (f u) σ at hbx
  exact caseB_peel_safeMidBL rfl hnode hσi hσo hbx _
    (((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g) []
    (((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    rfl (fun _ h ↦ by simp at h) hB₂ (by simpa [List.append_assoc] using hsw)

end RewritingContractionCaseB3Left

end

end Papers.arxiv_2110_06313
