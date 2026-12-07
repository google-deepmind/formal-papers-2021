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
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2Empty
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2Left

/-!
# Case A (`u < k₀ < v`, `k₀ ∈ p₁`) Right-Breaking Subcase and Dispatch

This module formalizes the `BadA T σ.node (f u) ∧ ¬ BreakCond T (f u) σ` subcase (via `SafeMid`
peeling and `f v` pull-left) and combines all branches into `caseA_ukv_p1` for Case A
(`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem `` of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `caseA_ukv_p1_badA_right`, `caseA_ukv_p1`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₁`, right-breaking branch and main `caseA_ukv_p1` dispatch).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA2Right

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def SafeMid (T : NodeStructure N) (n fn : N) (y : Command N D F E) : Prop :=
  (y.inType = .empty ∧ y.outType = .empty ∧ T.lt fn y.node) ∨
    (y.inType = .dir ∧ y.outType = .dir ∧ T.lt y.node n) ∨
    T.IndepNodes n y.node

private def NotSafeMidClass (T : NodeStructure N) (n fn : N) (y : Command N D F E) : Prop :=
  (T.lt n y.node ∧ ¬ T.le fn y.node) ∨
    (y.node = n ∧ y.inType = .dir ∧ y.outType = .dir)

private theorem caseA_safeMid_indep_sigma_tau {T : NodeStructure N} {n fn : N}
    {σ τ y : Command N D F E} (hp : T.parent fn = some n)
    (hσn : σ.node = n) (hnode : σ.node = τ.node) (hy : SafeMid T n fn y) :
    Indep T σ y ∧ Indep T τ y := by
  have hn_lt_fn : T.lt n fn := T.lt_of_parent hp
  have hτn : τ.node = n := hnode.symm.trans hσn
  rcases hy with ⟨hyi, hyo, hlt⟩ | ⟨hyi, hyo, hlt⟩ | hinc
  · have hlt' : T.lt n y.node := T.lt_trans hn_lt_fn hlt
    exact ⟨indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hσn ▸ hlt'),
        Or.inr (Or.inl ⟨hσn ▸ hlt', Or.inr ⟨hyi, hyo⟩⟩)⟩,
      indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hτn ▸ hlt'),
        Or.inr (Or.inl ⟨hτn ▸ hlt', Or.inr ⟨hyi, hyo⟩⟩)⟩⟩
  · exact ⟨indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hσn ▸ hlt),
        Or.inr (Or.inr ⟨hσn ▸ hlt, Or.inl ⟨hyi, hyo⟩⟩)⟩,
      indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hτn ▸ hlt),
        Or.inr (Or.inr ⟨hτn ▸ hlt, Or.inl ⟨hyi, hyo⟩⟩)⟩⟩
  · exact ⟨indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1 ((hσn ▸ h) ▸ T.le_refl _),
        Or.inl (hσn ▸ hinc)⟩,
      indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1 ((hτn ▸ h) ▸ T.le_refl _),
        Or.inl (hτn ▸ hinc)⟩⟩

private theorem caseA_indep_fu_class {T : NodeStructure N} {n : N}
    {fu y : Command N D F E} (hp : T.parent fu.node = some n)
    (hfui : fu.inType = .dir ∨ fu.inType = .file) (hfuo : fu.outType = .empty)
    (hind : Indep T fu y) :
    SafeMid T n fu.node y ∨ NotSafeMidClass T n fu.node y := by
  have hn_lt_fn : T.lt n fu.node := T.lt_of_parent hp
  rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
  · by_cases hny : T.IndepNodes n y.node
    · exact Or.inl (Or.inr (Or.inr hny))
    · right; refine Or.inl ⟨?_, fun hle ↦ (T.indepNodes_iff.mp hinc).1 hle⟩
      by_contra hnlt
      have hle_yn : T.le y.node n := by
        by_contra hny'
        exact hny (T.indepNodes_iff.mpr
          ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun heq ↦ by
            exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (heq ▸ hn_lt_fn))) hnlt, hny'⟩)
      exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (T.lt_of_le_of_lt hle_yn hn_lt_fn))
  · rcases hty with ⟨_, h2⟩ | ⟨hyi, hyo⟩
    · rw [hfuo] at h2; cases h2
    · exact Or.inl (Or.inl ⟨hyi, hyo, hlt⟩)
  · rcases hty with ⟨hyi, hyo⟩ | ⟨h1, _⟩
    · have hle_yn : T.le y.node n := T.le_parent_of_lt hlt hp
      rcases T.le_iff_eq_or_lt.mp hle_yn with heq | hlt_yn
      · exact Or.inr (Or.inr ⟨heq, hyi, hyo⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hyi, hyo, hlt_yn⟩))
    · rcases hfui with h | h <;> rw [h] at h1 <;> cases h1

private theorem caseA_notSafeMid_indep_safeMid {T : NodeStructure N} {n fn : N}
    {y₁ y₂ : Command N D F E} (hp : T.parent fn = some n)
    (h1 : NotSafeMidClass T n fn y₁) (h2 : SafeMid T n fn y₂) :
    Indep T y₁ y₂ := by
  have hn_lt_fn : T.lt n fn := T.lt_of_parent hp
  rcases h1 with ⟨hlt_n1, hnle_fn1⟩ | ⟨hy1n, hy1i, hy1o⟩
  · rcases h2 with ⟨hy2i, hy2o, hlt_fn2⟩ | ⟨hy2i, hy2o, hlt_2n⟩ | hinc_n2
    · have hne : y₁.node ≠ y₂.node := fun h ↦ hnle_fn1 (h ▸ T.le_of_lt hlt_fn2)
      refine indep_iff.mpr ⟨hne, ?_⟩
      rcases node_lt_trichotomy T hne with hinc | hlt12 | hlt21
      · exact Or.inl hinc
      · exact Or.inr (Or.inl ⟨hlt12, Or.inr ⟨hy2i, hy2o⟩⟩)
      · exact absurd (T.le_of_lt (T.lt_trans hlt_fn2 hlt21)) hnle_fn1
    · have hlt21 : T.lt y₂.node y₁.node := T.lt_trans hlt_2n hlt_n1
      exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt21),
        Or.inr (Or.inr ⟨hlt21, Or.inl ⟨hy2i, hy2o⟩⟩)⟩
    · have hne : y₁.node ≠ y₂.node := fun h ↦
        (T.indepNodes_iff.mp hinc_n2).1 (h ▸ T.le_of_lt hlt_n1)
      refine indep_iff.mpr ⟨hne, Or.inl (T.indepNodes_iff.mpr ⟨fun hle12 ↦ ?_, fun hle21 ↦ ?_⟩)⟩
      · exact (T.indepNodes_iff.mp hinc_n2).1 (T.le_trans (T.le_of_lt hlt_n1) hle12)
      · rcases T.comparable_of_le_of_le (T.le_of_lt hlt_n1) hle21 with h | h
        · exact (T.indepNodes_iff.mp hinc_n2).1 h
        · exact (T.indepNodes_iff.mp hinc_n2).2 h
  · rcases h2 with ⟨hy2i, hy2o, hlt_fn2⟩ | ⟨hy2i, hy2o, hlt_2n⟩ | hinc_n2
    · have hlt12 : T.lt y₁.node y₂.node := hy1n ▸ T.lt_trans hn_lt_fn hlt_fn2
      exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt12),
        Or.inr (Or.inl ⟨hlt12, Or.inr ⟨hy2i, hy2o⟩⟩)⟩
    · have hlt21 : T.lt y₂.node y₁.node := hy1n ▸ hlt_2n
      exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt21),
        Or.inr (Or.inr ⟨hlt21, Or.inl ⟨hy2i, hy2o⟩⟩)⟩
    · exact indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_n2).1 ((hy1n ▸ h) ▸ T.le_refl _),
        Or.inl (hy1n ▸ hinc_n2)⟩

private theorem caseA_le_fn_of_lt_n_of_break {T : NodeStructure N} {n : N}
    {fu fv : Command N D F E} (hp : T.parent fu.node = some n)
    (hbc : BreakCond T fu fv) (hlt_nfv : T.lt n fv.node) :
    T.le fu.node fv.node := by
  by_contra hnle
  have hne : fu.node ≠ fv.node := fun h ↦ hnle (h ▸ T.le_refl _)
  rcases node_lt_trichotomy T hne with hinc | hlt | hlt
  · exact hbc.not_indep (indep_iff.mpr ⟨hne, Or.inl hinc⟩)
  · exact hnle (T.le_of_lt hlt)
  · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_nfv (T.le_parent_of_lt hlt hp))

private theorem caseA_notSafeMid_indep_or_break_fv {T : NodeStructure N} {n : N}
    {fu fv τ y : Command N D F E} (hp : T.parent fu.node = some n)
    (hτn : τ.node = n) (hτo : τ.outType = .dir)
    (hbc : BreakCond T fu fv) (hby : BreakCond T τ fv)
    (hy : NotSafeMidClass T n fu.node y) :
    Indep T y fv ∨ BreakCond T y fv := by
  by_cases hind : Indep T y fv
  · exact Or.inl hind
  · right
    rw [breakCond_iff]
    rcases hy with ⟨hlt_ny, hnle_fny⟩ | ⟨hyn, hyi, hyo⟩
    · have hne : y.node ≠ fv.node := fun heq ↦
        hnle_fny (heq ▸ caseA_le_fn_of_lt_n_of_break hp hbc (heq ▸ hlt_ny))
      refine Or.inr ⟨hne, fun hord ↦ ?_, hind⟩
      rcases orderRel_iff.mp hord with ⟨hp_y, _, _, hfvi, _⟩ | ⟨hp_fv, _⟩
      · have hle_nfv : T.le n fv.node := T.le_parent_of_lt hlt_ny hp_y
        rcases T.le_iff_eq_or_lt.mp hle_nfv with heq | hlt_nfv
        · exact hby.not_break_same (hτn.trans heq) (hτo.trans hfvi.symm)
        · exact hnle_fny (T.le_trans (caseA_le_fn_of_lt_n_of_break hp hbc hlt_nfv)
            (T.le_of_lt (T.lt_of_parent hp_y)))
      · have hlt_nfv : T.lt n fv.node := T.lt_trans hlt_ny (T.lt_of_parent hp_fv)
        have hle_fn_fv := caseA_le_fn_of_lt_n_of_break hp hbc hlt_nfv
        rcases T.le_iff_eq_or_lt.mp hle_fn_fv with heq | hlt_fn_fv
        · have hne' : n = y.node := Option.some.inj (hp.symm.trans (by rw [heq, hp_fv]))
          exact T.lt_irrefl _ (hne' ▸ hlt_ny)
        · exact hnle_fny (T.le_parent_of_lt hlt_fn_fv hp_fv)
    · by_cases hne : y.node = fv.node
      · refine Or.inl ⟨hne, fun htp ↦ ?_⟩
        exact hby.not_break_same (hτn.trans (hyn.symm.trans hne)) (hτo.trans (hyo.symm.trans htp))
      · refine Or.inr ⟨hne, fun hord ↦ ?_, hind⟩
        rcases orderRel_iff.mp hord with ⟨_, _, h1, _⟩ | ⟨_, h2 | h2, _⟩
        · rw [hyo] at h1; cases h1
        · rw [hyi] at h2; cases h2
        · rw [hyi] at h2; cases h2

private theorem caseA_pull_fv_left {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fu fv σ τ : Command N D F E}
    (hp : T.parent fu.node = some n) (hτn : τ.node = n) (hτo : τ.outType = .dir)
    (hbc : BreakCond T fu fv) (hby : BreakCond T τ fv)
    (L₁ pref L₂ : List (Command N D F E))
    (hpref : ∀ y ∈ pref, NotSafeMidClass T n fu.node y)
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ pref ++ [fv] ++ L₂)) :
    Wequiv T (listW l) 0 := by
  induction pref using List.reverseRecOn generalizing L₂ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ]) (q := L₂)
      (by simp [List.append_assoc]) hby
  | append_singleton pref' y ih =>
    rcases caseA_notSafeMid_indep_or_break_fv hp hτn hτo hbc hby (hpref y (by simp)) with
      hind | hby'
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [σ, τ] ++ pref' ++ [fv] ++ (y :: L₂)) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [σ, τ] ++ pref') L₂ hind)
      exact ih (y :: L₂) (fun z hz ↦ hpref z (List.mem_append_left [y] hz)) hsw'
    · exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ, τ] ++ pref') (q := L₂)
        (by simp [List.append_assoc]) hby'

private theorem caseA_peel_safeMid {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fu fv σ τ : Command N D F E}
    (hp : T.parent fu.node = some n)
    (hσn : σ.node = n) (hnode : σ.node = τ.node) (hτo : τ.outType = .dir)
    (hbc : BreakCond T fu fv) (hby : BreakCond T τ fv) :
    ∀ (m : ℕ) (rest pref L₁ L₂ : List (Command N D F E)),
      rest.length = m →
      (∀ y ∈ pref, NotSafeMidClass T n fu.node y) →
      (∀ y ∈ rest, SafeMid T n fu.node y ∨ NotSafeMidClass T n fu.node y) →
      Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ pref ++ rest ++ [fv] ++ L₂) →
      Wequiv T (listW l) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rest pref L₁ L₂ hlen hpref hrest hsw
    cases rest with
    | nil =>
      exact caseA_pull_fv_left hp (hnode.symm.trans hσn) hτo hbc hby L₁ pref L₂ hpref
        (by simpa [List.append_assoc] using hsw)
    | cons y rest' =>
      have hy := hrest y (by simp)
      have hrest' : ∀ z ∈ rest', SafeMid T n fu.node z ∨ NotSafeMidClass T n fu.node z :=
        fun z hz ↦ hrest z (by simp [hz])
      rcases hy with hsafe | hnsafe
      · have h_ind_pref : ∀ z ∈ pref, Indep T z y :=
          fun z hz ↦ caseA_notSafeMid_indep_safeMid hp (hpref z hz) hsafe
        have hsw0 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [σ, τ] ++ (pref ++ [y] ++ []) ++ (rest' ++ [fv] ++ L₂)) := by
          simpa [List.append_assoc] using hsw
        have hsw1 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [σ, τ] ++ [y] ++ pref ++ rest' ++ [fv] ++ L₂) := by
          simpa [List.append_assoc] using hsw0.trans
            (swapStar_congr_mid (L₁ ++ [σ, τ]) (rest' ++ [fv] ++ L₂)
              (swapStar_pull_left pref [] h_ind_pref))
        obtain ⟨hind_σ, hind_τ⟩ := caseA_safeMid_indep_sigma_tau hp hσn hnode hsafe
        have hsw2 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [σ] ++ [y, τ] ++ pref ++ rest' ++ [fv] ++ L₂) :=
          hsw1.tail (by simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [σ]) (pref ++ rest' ++ [fv] ++ L₂) hind_τ)
        have hsw3 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [y]) ++ [σ, τ] ++ pref ++ rest' ++ [fv] ++ L₂) :=
          hsw2.tail (by simpa [List.append_assoc] using
            SwapStep.swap L₁ (τ :: pref ++ rest' ++ [fv] ++ L₂) hind_σ)
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' pref (L₁ ++ [y]) L₂ rfl hpref hrest' hsw3
      · have hpref' : ∀ z ∈ pref ++ [y], NotSafeMidClass T n fu.node z := fun z hz ↦ by
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl <;> [exact hpref z hz; exact hnsafe]
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' (pref ++ [y]) L₁ L₂ rfl hpref' hrest'
          (by simpa [List.append_assoc] using hsw)

theorem caseA_ukv_p1_badA_right {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσo : σ.outType ≠ .dir) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbad : BadA T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ))
    (hnbx : ¬ BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ) σ)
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
    · subst j
      have hbv3 : bucket v = 3 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkv.ne', ite_of_neg (Nat.lt_irrefl _),
          ite_of_pos rfl]
      have hbi4 : bucket i = 4 := by have := hb_lt i hi; omega
      have hik_gt : k₀ < i := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have : bucket k₀ = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
      have hip1 : i ∉ p₁ := fun hmem ↦ by
        rw [hp1_bucket i hmem, ite_of_neg (by omega), ite_of_neg hik_gt.ne', ite_of_pos hij] at hbi4
        omega
      have hip2 : i ∈ p₂ := hp_mem_p2 i hi (by omega) hij.ne hip1
      exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hip2)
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
        · rw [ite_of_pos h3]; split_ifs <;> decide
        · rw [ite_of_neg h3]; split_ifs <;> decide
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
  obtain ⟨hp_fu, hfu_i, hfu_o⟩ := caseA_order_of_badA_not_break hσo hbad hnbx
  have hB₂ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      SafeMid T σ.node (f u).node y ∨ NotSafeMidClass T σ.node (f u).node y := by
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
      split_ifs at hmb <;> omega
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
    exact caseA_indep_fu_class hp_fu hfu_i hfu_o
      (hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1))
  change BreakCond T (f u) (f v) at hbc
  change BreakCond T τ (f v) at hby
  exact caseA_peel_safeMid hp_fu rfl hnode hτo hbc hby _
    (((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g) []
    (((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    rfl (fun _ h ↦ by simp at h) hB₂ (by simpa [List.append_assoc] using hsw)

theorem caseA_ukv_p1 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσo : σ.outType ≠ .dir)
    (hτi : τ.inType ≠ .dir) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let fu := (pre ++ [ω] ++ post).getD u σ
  by_cases hlt : T.lt σ.node fu.node
  · by_cases hue : fu.inType = .empty ∧ fu.outType = .empty
    · exact caseA_ukv_p1_empty pre post σ τ hnode hτo hsp hπ huk hkv hv_len hk₀_p1 hbc
        hue.1 hue.2
    · have hbad : BadA T σ.node fu := badA_iff.mpr ⟨hlt, hue⟩
      by_cases hbx : BreakCond T fu σ
      · exact caseA_ukv_p1_badA_left pre post σ τ hnode hσo hτo hsp hπ huk hkv hk₀_p1 hbc hbad hbx
      · have hby : BreakCond T τ
            ((pre ++ [ω] ++ post).getD v σ) :=
          (caseA_badA_break_either hnode hσo hτi hτo hbad hbc).resolve_left hbx
        exact caseA_ukv_p1_badA_right pre post σ τ hnode hσo hτo hsp hπ huk hkv hv_len hk₀_p1
          hbc hbad hbx hby
  · exact caseA_ukv_p1_not_lt pre post σ τ hnode hτo hsp hπ huk hkv hv_len hk₀_p1 hbc hlt

end RewritingContractionCaseA2Right

end

end Papers.arxiv_2110_06313
