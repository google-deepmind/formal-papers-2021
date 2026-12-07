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
# Case B (`u < k₀ < v`, `k₀ ∈ p₁`) Right-Breaking Subcase

This module formalizes the `BadB T σ.node (f u) ∧ BreakCond T τ (f v)` subcase of
`u < k₀ < v` with `k₀ ∈ p₁` in Case B (`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseB_ukv_p1_badB_right`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₁`, right-breaking branch `BreakCond T τ (f v)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB2Right

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def SafeMidB (T : NodeStructure N) (n : N) (y : Command N D F E) : Prop :=
  (T.lt n y.node ∧ y.inType = .empty ∧ y.outType = .empty) ∨
    (T.lt y.node n ∧ y.inType = .dir ∧ y.outType = .dir) ∨
    T.IndepNodes n y.node

private def NotSafeMidClassB (n : N) (y : Command N D F E) : Prop :=
  y.node = n ∧ y.inType = .empty ∧ y.outType = .empty

private def BreakTauClass (T : NodeStructure N) (n : N) (y : Command N D F E) : Prop :=
  T.lt y.node n ∧ ¬ (y.inType = .dir ∧ y.outType = .dir) ∧
    ((y.inType = .empty ∧ y.outType = .empty) ∨ ¬ T.parent n = some y.node)

private theorem caseB_safeMidB_indep_of_node {T : NodeStructure N} {n : N}
    {z y : Command N D F E} (hzn : z.node = n) (hy : SafeMidB T n y) : Indep T z y := by
  rcases hy with ⟨hlt, hyi, hyo⟩ | ⟨hlt, hyi, hyo⟩ | hinc
  · exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hzn ▸ hlt),
      Or.inr (Or.inl ⟨hzn ▸ hlt, Or.inr ⟨hyi, hyo⟩⟩)⟩
  · exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hzn ▸ hlt),
      Or.inr (Or.inr ⟨hzn ▸ hlt, Or.inl ⟨hyi, hyo⟩⟩)⟩
  · exact indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1 ((hzn ▸ h) ▸ T.le_refl _),
      Or.inl (hzn ▸ hinc)⟩

private theorem caseB_indep_fu_class {T : NodeStructure N} {n : N}
    {fu y : Command N D F E} (hbad : BadB T n fu) (hind : Indep T fu y) :
    SafeMidB T n y ∨ NotSafeMidClassB n y ∨ BreakTauClass T n y := by
  obtain ⟨hlt_fun, hfnd⟩ := badB_iff.mp hbad
  rcases (indep_iff.mp hind).2 with hinc | ⟨hlt_fuy, hty⟩ | ⟨hlt_yfu, hty⟩
  · left; right; right
    refine T.indepNodes_iff.mpr ⟨fun hny ↦
      (T.indepNodes_iff.mp hinc).1 (T.le_trans (T.le_of_lt hlt_fun) hny), fun hyn ↦ ?_⟩
    rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fun) hyn with h | h
    · exact (T.indepNodes_iff.mp hinc).1 h
    · exact (T.indepNodes_iff.mp hinc).2 h
  · have hye : y.inType = .empty ∧ y.outType = .empty :=
      hty.elim (fun hd ↦ absurd hd hfnd) id
    by_cases hyn : y.node = n
    · exact Or.inr (Or.inl ⟨hyn, hye⟩)
    · rcases node_lt_trichotomy T (fun h ↦ hyn h.symm) with hinc' | hlt_ny | hlt_yn
      · exact Or.inl (Or.inr (Or.inr hinc'))
      · exact Or.inl (Or.inl ⟨hlt_ny, hye⟩)
      · exact Or.inr (Or.inr ⟨hlt_yn, (fun ⟨h1, _⟩ ↦ by rw [hye.1] at h1; cases h1), Or.inl hye⟩)
  · have hlt_yn : T.lt y.node n := T.lt_trans hlt_yfu hlt_fun
    by_cases hydd : y.inType = .dir ∧ y.outType = .dir
    · exact Or.inl (Or.inr (Or.inl ⟨hlt_yn, hydd⟩))
    · refine Or.inr (Or.inr ⟨hlt_yn, hydd, Or.inr fun hp ↦ ?_⟩)
      exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_yfu (T.le_parent_of_lt hlt_fun hp))

private theorem caseB_notSafeMidB_indep_breakTau {T : NodeStructure N} {n : N}
    {z y : Command N D F E} (h1 : NotSafeMidClassB n z) (h2 : BreakTauClass T n y) :
    Indep T z y :=
  indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h1.1 ▸ h2.1),
    Or.inr (Or.inr ⟨h1.1 ▸ h2.1, Or.inr h1.2⟩)⟩

private theorem caseB_breakTau_breakCond {T : NodeStructure N} {n : N}
    {τ y : Command N D F E} (hτn : τ.node = n) (hτi : τ.inType ≠ .empty)
    (hy : BreakTauClass T n y) : BreakCond T τ y := by
  obtain ⟨hlt_yn, hynd, hrest⟩ := hy
  have hlt_yτ : T.lt y.node τ.node := hτn ▸ hlt_yn
  have hne : τ.node ≠ y.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_yτ)
  have hni : ¬ Indep T τ y := fun hind ↦ by
    rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
    · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt_yτ)
    · exact T.lt_asymm hlt_yτ hlt'
    · rcases hty with hd | ⟨h1, _⟩
      · exact hynd hd
      · exact hτi h1
  have hno : ¬ OrderRel T τ y := fun hord ↦ by
    rcases orderRel_iff.mp hord with ⟨hp, _, _, hyi, _⟩ | ⟨hp, _⟩
    · rcases hrest with hye | hnp
      · rw [hye.1] at hyi; cases hyi
      · exact hnp (hτn ▸ hp)
    · exact T.lt_irrefl _ (T.lt_trans hlt_yτ (T.lt_of_parent hp))
  exact breakCond_iff.mpr (Or.inr ⟨hne, hno, hni⟩)

private theorem caseB_pull_fv_left {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fv σ τ : Command N D F E}
    (hτn : τ.node = n) (hτo : τ.outType = .empty) (hby : BreakCond T τ fv)
    (L₁ pref L₂ : List (Command N D F E))
    (hpref : ∀ y ∈ pref, NotSafeMidClassB n y)
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ pref ++ [fv] ++ L₂)) :
    Wequiv T (listW l) 0 := by
  induction pref using List.reverseRecOn generalizing L₂ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ]) (q := L₂)
      (by simp [List.append_assoc]) hby
  | append_singleton pref' y ih =>
    obtain ⟨hyn, hyi, hyo⟩ := hpref y (by simp)
    by_cases hind : Indep T y fv
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [σ, τ] ++ pref' ++ [fv] ++ (y :: L₂)) :=
        hsw.tail (by
          simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [σ, τ] ++ pref') L₂ hind)
      exact ih (y :: L₂) (fun z hz ↦ hpref z (List.mem_append_left [y] hz)) hsw'
    · have hby' : BreakCond T y fv := by
        rw [breakCond_iff]
        by_cases heq : y.node = fv.node
        · exact Or.inl ⟨heq, fun htp ↦ hby.not_break_same (hτn.trans (hyn.symm.trans heq))
            (hτo.trans (hyo.symm.trans htp))⟩
        · refine Or.inr ⟨heq, fun hord ↦ ?_, hind⟩
          rcases orderRel_iff.mp hord with ⟨_, h1 | h1, _⟩ | ⟨_, _, h2, _⟩
          · rw [hyi] at h1; cases h1
          · rw [hyi] at h1; cases h1
          · rw [hyo] at h2; cases h2
      exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ, τ] ++ pref') (q := L₂)
        (by simp [List.append_assoc]) hby'

private theorem caseB_peel_safeMidB {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fv σ τ : Command N D F E}
    (hσn : σ.node = n) (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .empty)
    (hτo : τ.outType = .empty) (hby : BreakCond T τ fv) :
    ∀ (m : ℕ) (rest pref L₁ L₂ : List (Command N D F E)),
      rest.length = m →
      (∀ y ∈ pref, NotSafeMidClassB n y) →
      (∀ y ∈ rest, SafeMidB T n y ∨ NotSafeMidClassB n y ∨ BreakTauClass T n y) →
      Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ pref ++ rest ++ [fv] ++ L₂) →
      Wequiv T (listW l) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rest pref L₁ L₂ hlen hpref hrest hsw
    cases rest with
    | nil =>
      exact caseB_pull_fv_left (hnode.symm.trans hσn) hτo hby L₁ pref L₂ hpref
        (by simpa [List.append_assoc] using hsw)
    | cons y rest' =>
      have hy := hrest y (by simp)
      have hrest' : ∀ z ∈ rest', SafeMidB T n z ∨ NotSafeMidClassB n z ∨ BreakTauClass T n z :=
        fun z hz ↦ hrest z (by simp [hz])
      rcases hy with hsafe | hnsafe | hbreak
      · have h_ind_pref : ∀ z ∈ pref, Indep T z y :=
          fun z hz ↦ caseB_safeMidB_indep_of_node (hpref z hz).1 hsafe
        have hsw0 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [σ, τ] ++ (pref ++ [y] ++ []) ++ (rest' ++ [fv] ++ L₂)) := by
          simpa [List.append_assoc] using hsw
        have hsw1 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [σ, τ] ++ [y] ++ pref ++ rest' ++ [fv] ++ L₂) := by
          simpa [List.append_assoc] using hsw0.trans
            (swapStar_congr_mid (L₁ ++ [σ, τ]) (rest' ++ [fv] ++ L₂)
              (swapStar_pull_left pref [] h_ind_pref))
        have hind_σ : Indep T σ y := caseB_safeMidB_indep_of_node hσn hsafe
        have hind_τ : Indep T τ y :=
          caseB_safeMidB_indep_of_node (hnode.symm.trans hσn) hsafe
        have hsw2 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [σ] ++ [y, τ] ++ pref ++ rest' ++ [fv] ++ L₂) :=
          hsw1.tail (by
            simpa [List.append_assoc] using
              SwapStep.swap (L₁ ++ [σ]) (pref ++ rest' ++ [fv] ++ L₂) hind_τ)
        have hsw3 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [y]) ++ [σ, τ] ++ pref ++ rest' ++ [fv] ++ L₂) :=
          hsw2.tail (by
            simpa [List.append_assoc] using
              SwapStep.swap L₁ (τ :: pref ++ rest' ++ [fv] ++ L₂) hind_σ)
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' pref (L₁ ++ [y]) L₂ rfl hpref hrest' hsw3
      · have hpref' : ∀ z ∈ pref ++ [y], NotSafeMidClassB n z := fun z hz ↦ by
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl <;> [exact hpref z hz; exact hnsafe]
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' (pref ++ [y]) L₁ L₂ rfl hpref' hrest'
          (by simpa [List.append_assoc] using hsw)
      · have h_ind_pref : ∀ z ∈ pref, Indep T z y :=
          fun z hz ↦ caseB_notSafeMidB_indep_breakTau (hpref z hz) hbreak
        have hsw0 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [σ, τ]) ++ (pref ++ [y] ++ (rest' ++ [fv] ++ L₂))) := by
          simpa [List.append_assoc] using hsw
        have hsw1 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [σ, τ]) ++ (y :: pref ++ (rest' ++ [fv] ++ L₂))) :=
          hsw0.trans (by
            simpa [List.append_assoc] using
              swapStar_congr_mid (L₁ ++ [σ, τ]) []
                (swapStar_pull_left pref (rest' ++ [fv] ++ L₂) h_ind_pref))
        have hbt : BreakCond T τ y :=
          caseB_breakTau_breakCond (hnode.symm.trans hσn) hτi hbreak
        exact wequiv_zero_of_swap_break hsw1 (p := L₁ ++ [σ])
          (q := pref ++ rest' ++ [fv] ++ L₂) (by simp [List.append_assoc]) hbt

theorem caseB_ukv_p1_badB_right {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .empty) (hτo : τ.outType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p1 : pre.length ∈ p₁)
    (hbad : BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ))
    (hby : BreakCond T τ
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < k₀ then 0
    else if m = k₀ then 1
    else if m < v then if m ∈ p₁ then 2 else 4
    else if m = v then 3
    else 4
  have hb_lt : ∀ m ∈ s, bucket m < 5 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < k₀
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = k₀
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m < v
        · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₁
          · rw [ite_of_pos h4]; decide
          · rw [ite_of_neg h4]; decide
        · rw [ite_of_neg h3]; by_cases h5 : m = v
          · rw [ite_of_pos h5]; decide
          · rw [ite_of_neg h5]; decide
  have hnd : (p₁ ++ [u, v] ++ p₂).Nodup := by
    rw [← hπ]; exact hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
  have hp_mem_p2 : ∀ m ∈ s, m ≠ u → m ≠ v → m ∉ p₁ → m ∈ p₂ := by
    intro m hm hmu hmv hmp1
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hmu hmv with h | h
    · exact absurd h hmp1
    · exact h
  have hv_np1 : v ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 v hmem v (by simp) rfl
  have hp1_bucket : ∀ m ∈ p₁,
      bucket m = if m < k₀ then 0 else if m = k₀ then 1 else if m < v then 2 else 4 := by
    intro m hm
    have hmv : m ≠ v := fun h ↦ hv_np1 (h ▸ hm)
    dsimp [bucket]
    by_cases h1 : m < k₀
    · rw [ite_of_pos h1, ite_of_pos h1]
    · rw [ite_of_neg h1, ite_of_neg h1]
      by_cases h2 : m = k₀
      · rw [ite_of_pos h2, ite_of_pos h2]
      · rw [ite_of_neg h2, ite_of_neg h2]
        by_cases h3 : m < v
        · rw [ite_of_pos h3, ite_of_pos hm, ite_of_pos h3]
        · rw [ite_of_neg h3, ite_of_neg hmv, ite_of_neg h3]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    have hj_np1 : j ∉ p₁ := fun hjp1 ↦ by
      have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      rw [hp1_bucket i hip1, hp1_bucket j hjp1] at hbj
      split_ifs at hbj <;> omega
    have hjk_gt : k₀ < j := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
      · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
        have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
        omega
      · exact hj_np1 hk₀_p1
    by_cases hjv : j = v
    · have hbv3 : bucket j = 3 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hjk_gt.ne',
          ite_of_neg (by omega : ¬ j < v), ite_of_pos hjv]
      have hbi4 : bucket i = 4 := by have := hb_lt i hi; omega
      have hik_gt : k₀ < i := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have : bucket k₀ = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
      have hip1 : i ∉ p₁ := fun hmem ↦ by
        rw [hp1_bucket i hmem, ite_of_neg (by omega), ite_of_neg hik_gt.ne',
          ite_of_pos (by omega : i < v)] at hbi4
        omega
      have hip2 : i ∈ p₂ := hp_mem_p2 i hi (by omega) (by omega) hip1
      exact hsp.indep hij (by rw [hπ, hjv]; exact precedes_v_right hip2)
    · have hbj4 : bucket j = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hjk_gt.ne']
        by_cases h3 : j < v
        · rw [ite_of_pos h3, ite_of_neg hj_np1]
        · rw [ite_of_neg h3, ite_of_neg hjv]
      have := hb_lt i hi; omega
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m _ hne hcross
    have hk1 : bucket k₀ = 1 := by
      dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
    rw [hk1] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
      omega
    · have hge2 : 2 ≤ bucket m := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne]
        by_cases h3 : m < v
        · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₁
          · rw [ite_of_pos h4]
          · rw [ite_of_neg h4]; decide
        · rw [ite_of_neg h3]; by_cases h5 : m = v
          · rw [ite_of_pos h5]; decide
          · rw [ite_of_neg h5]; decide
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 5 bucket hb_lt hbucket hk₀_cross
  have hfk : s.filter (fun i ↦ decide (bucket i = 1)) = [k₀] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m < v
          · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₁
            · rw [ite_of_pos h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h5 : m = v
            · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfv : s.filter (fun i ↦ decide (bucket i = 3)) = [v] :=
    filter_range_singleton_prop hv_len fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m < v
          · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₁
            · rw [ite_of_pos h4]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [ite_of_neg h3]; by_cases h5 : m = v
            · rw [ite_of_pos h5]; exact ⟨fun _ ↦ h5, fun _ ↦ rfl⟩
            · rw [ite_of_neg h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h5⟩
  let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
  let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
  have hgv : g (v + 1) = f v := by
    dsimp [g, f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    have h1 : (pre ++ [σ, τ]).length ≤ v + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ v := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1; simp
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
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfk, hfv,
    List.flatMap_append, List.map_append] at hsw
  have hinsk : (ins k₀).map g = [σ, τ] := by
    dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
  have hinsv : (ins v).map g = [f v] := by
    dsimp [ins]; rw [ite_of_neg hkv.ne', ite_of_neg (Nat.not_lt.mpr hkv.le)]; simp [hgv]
  rw [hinsk, hinsv] at hsw
  have hB₂ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      SafeMidB T σ.node y ∨ NotSafeMidClassB σ.node y ∨ BreakTauClass T σ.node y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hkm : k₀ < m := by
      by_contra hnl; dsimp [bucket] at hmb
      rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
      · rw [ite_of_pos hlt] at hmb; omega
      · rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
    have hmv : m < v := by
      by_contra hnl; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hnl] at hmb
      by_cases h5 : m = v
      · rw [ite_of_pos h5] at hmb; omega
      · rw [ite_of_neg h5] at hmb; omega
    have hmp1 : m ∈ p₁ := by
      by_contra hnp1; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_pos hmv, ite_of_neg hnp1] at hmb
      omega
    dsimp [ins] at hzm; rw [ite_of_neg hkm.ne', ite_of_neg (Nat.not_lt.mpr hkm.le)] at hzm
    simp only [List.mem_singleton] at hzm; subst hzm
    have hgm : g (m + 1) = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      have h1 : (pre ++ [σ, τ]).length ≤ m + 1 := by simp; omega
      have h2 : (pre ++ [ω]).length ≤ m := by simp; omega
      rw [List.getElem_append_right h1, List.getElem_append_right h2]
      congr 1; simp
    rw [hgm]
    exact caseB_indep_fu_class hbad
      (hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1))
  change BreakCond T τ (f v) at hby
  exact caseB_peel_safeMidB rfl hnode hτi hτo hby _
    (((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g) []
    (((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    rfl (fun _ h ↦ by simp at h) hB₂ (by simpa [List.append_assoc] using hsw)

end RewritingContractionCaseB2Right

end

end Papers.arxiv_2110_06313
