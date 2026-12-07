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
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2Right
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA3
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA3Empty
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA3Left

/-!
# Case A (`u < k₀ < v`, `k₀ ∈ p₂`) Right-Breaking Subcase and Complete Case A Dispatch

This module formalizes the `BadA T σ.node (f v) ∧ ¬ BreakCond T τ (f v)` subcase (via `SafeMid`
peeling and `f u` push-right), assembles `caseA_ukv_p2`, and dispatches all position cases into
`wequiv_zero_of_contract_caseA` for Case A (`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseA_ukv_p2_badA_right`, `caseA_ukv_p2`, `wequiv_zero_of_contract_caseA`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A complete dispatch).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA3Right

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def SafeMidR (T : NodeStructure N) (n fn : N) (y : Command N D F E) : Prop :=
  (y.inType = .empty ∧ y.outType = .empty ∧ T.lt fn y.node) ∨
    (y.inType = .dir ∧ y.outType = .dir ∧ T.lt y.node n) ∨
    T.IndepNodes n y.node

private def NotSafeMidClassR (T : NodeStructure N) (n fn : N) (y : Command N D F E) : Prop :=
  (T.lt n y.node ∧ ¬ T.le fn y.node) ∨
    (y.node = n ∧ y.inType = .dir ∧ y.outType = .dir)

private theorem caseA_safeMidR_indep_sigma_tau {T : NodeStructure N} {n fn : N}
    {σ τ y : Command N D F E} (hp : T.parent fn = some n)
    (hσn : σ.node = n) (hnode : σ.node = τ.node) (hy : SafeMidR T n fn y) :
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

private theorem caseA_indep_fv_class {T : NodeStructure N} {n : N}
    {fv y : Command N D F E} (hp : T.parent fv.node = some n)
    (hfvi : fv.inType = .empty) (hfvo : fv.outType = .file ∨ fv.outType = .dir)
    (hind : Indep T y fv) :
    SafeMidR T n fv.node y ∨ NotSafeMidClassR T n fv.node y := by
  have hn_lt_fn : T.lt n fv.node := T.lt_of_parent hp
  rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
  · by_cases hny : T.IndepNodes n y.node
    · exact Or.inl (Or.inr (Or.inr hny))
    · right; refine Or.inl ⟨?_, fun hle ↦ (T.indepNodes_iff.mp hinc).2 hle⟩
      by_contra hnlt
      have hle_yn : T.le y.node n := by
        by_contra hny'
        exact hny (T.indepNodes_iff.mpr
          ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun heq ↦
            (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (heq ▸ hn_lt_fn))) hnlt, hny'⟩)
      exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (T.lt_of_le_of_lt hle_yn hn_lt_fn))
  · rcases hty with ⟨hyi, hyo⟩ | ⟨_, h2⟩
    · have hle_yn : T.le y.node n := T.le_parent_of_lt hlt hp
      rcases T.le_iff_eq_or_lt.mp hle_yn with heq | hlt_yn
      · exact Or.inr (Or.inr ⟨heq, hyi, hyo⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hyi, hyo, hlt_yn⟩))
    · rcases hfvo with h | h <;> rw [h] at h2 <;> cases h2
  · rcases hty with ⟨h1, _⟩ | ⟨hyi, hyo⟩
    · rw [hfvi] at h1; cases h1
    · exact Or.inl (Or.inl ⟨hyi, hyo, hlt⟩)

private theorem caseA_notSafeMidR_indep_safeMidR {T : NodeStructure N} {n fn : N}
    {y₁ y₂ : Command N D F E} (hp : T.parent fn = some n)
    (h1 : NotSafeMidClassR T n fn y₁) (h2 : SafeMidR T n fn y₂) :
    Indep T y₂ y₁ := by
  have hn_lt_fn : T.lt n fn := T.lt_of_parent hp
  rcases h1 with ⟨hlt_n1, hnle_fn1⟩ | ⟨hy1n, hy1i, hy1o⟩
  · rcases h2 with ⟨hy2i, hy2o, hlt_fn2⟩ | ⟨hy2i, hy2o, hlt_2n⟩ | hinc_n2
    · have hne : y₂.node ≠ y₁.node := fun h ↦ hnle_fn1 (h ▸ T.le_of_lt hlt_fn2)
      refine indep_iff.mpr ⟨hne, ?_⟩
      rcases node_lt_trichotomy T hne with hinc | hlt21 | hlt12
      · exact Or.inl hinc
      · exact absurd (T.le_of_lt (T.lt_trans hlt_fn2 hlt21)) hnle_fn1
      · exact Or.inr (Or.inr ⟨hlt12, Or.inr ⟨hy2i, hy2o⟩⟩)
    · have hlt21 : T.lt y₂.node y₁.node := T.lt_trans hlt_2n hlt_n1
      exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt21),
        Or.inr (Or.inl ⟨hlt21, Or.inl ⟨hy2i, hy2o⟩⟩)⟩
    · have hne : y₂.node ≠ y₁.node := fun h ↦
        (T.indepNodes_iff.mp hinc_n2).1 (h ▸ T.le_of_lt hlt_n1)
      refine indep_iff.mpr ⟨hne, Or.inl (T.indepNodes_iff.mpr ⟨fun hle21 ↦ ?_, fun hle12 ↦ ?_⟩)⟩
      · rcases T.comparable_of_le_of_le (T.le_of_lt hlt_n1) hle21 with h | h
        · exact (T.indepNodes_iff.mp hinc_n2).1 h
        · exact (T.indepNodes_iff.mp hinc_n2).2 h
      · exact (T.indepNodes_iff.mp hinc_n2).1 (T.le_trans (T.le_of_lt hlt_n1) hle12)
  · rcases h2 with ⟨hy2i, hy2o, hlt_fn2⟩ | ⟨hy2i, hy2o, hlt_2n⟩ | hinc_n2
    · have hlt12 : T.lt y₁.node y₂.node := hy1n ▸ T.lt_trans hn_lt_fn hlt_fn2
      exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt12),
        Or.inr (Or.inr ⟨hlt12, Or.inr ⟨hy2i, hy2o⟩⟩)⟩
    · have hlt21 : T.lt y₂.node y₁.node := hy1n ▸ hlt_2n
      exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt21),
        Or.inr (Or.inl ⟨hlt21, Or.inl ⟨hy2i, hy2o⟩⟩)⟩
    · exact indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_n2).1 ((hy1n ▸ h) ▸ T.le_refl _),
        Or.inl (hy1n ▸ T.indepNodes_iff.mpr (T.indepNodes_iff.mp hinc_n2).symm)⟩

private theorem caseA_le_fn_of_lt_n_of_break_right {T : NodeStructure N} {n : N}
    {fu fv : Command N D F E} (hp : T.parent fv.node = some n)
    (hbc : BreakCond T fu fv) (hlt_nfu : T.lt n fu.node) :
    T.le fv.node fu.node := by
  by_contra hnle
  have hne : fu.node ≠ fv.node := fun h ↦ hnle (h ▸ T.le_refl _)
  rcases node_lt_trichotomy T hne with hinc | hlt | hlt
  · exact hbc.not_indep (indep_iff.mpr ⟨hne, Or.inl hinc⟩)
  · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_nfu (T.le_parent_of_lt hlt hp))
  · exact hnle (T.le_of_lt hlt)

private theorem caseA_notSafeMidR_indep_or_break_fu {T : NodeStructure N} {n : N}
    {fu fv σ y : Command N D F E} (hp : T.parent fv.node = some n)
    (hσn : σ.node = n) (hσi : σ.inType = .dir)
    (hbc : BreakCond T fu fv) (hbx : BreakCond T fu σ)
    (hy : NotSafeMidClassR T n fv.node y) :
    Indep T fu y ∨ BreakCond T fu y := by
  by_cases hind : Indep T fu y
  · exact Or.inl hind
  · right
    rw [breakCond_iff]
    rcases hy with ⟨hlt_ny, hnle_fny⟩ | ⟨hyn, hyi, hyo⟩
    · have hne : fu.node ≠ y.node := fun heq ↦
        hnle_fny (heq ▸ caseA_le_fn_of_lt_n_of_break_right hp hbc (heq ▸ hlt_ny))
      refine Or.inr ⟨hne, fun hord ↦ ?_, hind⟩
      rcases orderRel_iff.mp hord with ⟨hp_fu, _, _, hyi, _⟩ | ⟨hp_y, _, hfuo, _⟩
      · have hlt_nfu : T.lt n fu.node := T.lt_trans hlt_ny (T.lt_of_parent hp_fu)
        have hle_fn_fu := caseA_le_fn_of_lt_n_of_break_right hp hbc hlt_nfu
        rcases T.le_iff_eq_or_lt.mp hle_fn_fu with heq | hlt_fn_fu
        · have hne' : n = y.node := Option.some.inj (hp.symm.trans (by rw [heq, hp_fu]))
          exact T.lt_irrefl _ (hne' ▸ hlt_ny)
        · exact hnle_fny (T.le_parent_of_lt hlt_fn_fu hp_fu)
      · have hle_nfu : T.le n fu.node := T.le_parent_of_lt hlt_ny hp_y
        rcases T.le_iff_eq_or_lt.mp hle_nfu with heq | hlt_nfu
        · exact hbx.not_break_same (heq.symm.trans hσn.symm) (hfuo.trans hσi.symm)
        · exact hnle_fny (T.le_trans (caseA_le_fn_of_lt_n_of_break_right hp hbc hlt_nfu)
            (T.le_of_lt (T.lt_of_parent hp_y)))
    · by_cases hne : fu.node = y.node
      · refine Or.inl ⟨hne, fun htp ↦ ?_⟩
        exact hbx.not_break_same (hne.trans (hyn.trans hσn.symm)) (htp.trans (hyi.trans hσi.symm))
      · refine Or.inr ⟨hne, fun hord ↦ ?_, hind⟩
        rcases orderRel_iff.mp hord with ⟨_, _, _, _, h2 | h2⟩ | ⟨_, _, _, h1, _⟩
        · rw [hyo] at h2; cases h2
        · rw [hyo] at h2; cases h2
        · rw [hyi] at h1; cases h1

private theorem caseA_pull_fu_right {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fu fv σ τ : Command N D F E}
    (hp : T.parent fv.node = some n) (hσn : σ.node = n) (hσi : σ.inType = .dir)
    (hbc : BreakCond T fu fv) (hbx : BreakCond T fu σ)
    (L₁ pref L₂ : List (Command N D F E))
    (hpref : ∀ y ∈ pref, NotSafeMidClassR T n fv.node y)
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [fu] ++ pref ++ [σ, τ] ++ L₂)) :
    Wequiv T (listW l) 0 := by
  induction pref generalizing L₁ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁) (q := τ :: L₂)
      (by simp [List.append_assoc]) hbx
  | cons y pref' ih =>
    rcases caseA_notSafeMidR_indep_or_break_fu hp hσn hσi hbc hbx
        (hpref y (List.mem_cons_self ..)) with hind | hby'
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [fu] ++ pref' ++ [σ, τ] ++ L₂) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap L₁ (pref' ++ [σ, τ] ++ L₂) hind)
      exact ih (L₁ ++ [y]) (fun z hz ↦ hpref z (List.mem_cons_of_mem y hz)) hsw'
    · exact wequiv_zero_of_swap_break hsw (p := L₁) (q := pref' ++ [σ, τ] ++ L₂)
        (by simp [List.append_assoc]) hby'

private theorem caseA_peel_safeMidR {T : NodeStructure N} {l : List (Command N D F E)}
    {n : N} {fu fv σ τ : Command N D F E}
    (hp : T.parent fv.node = some n)
    (hσn : σ.node = n) (hnode : σ.node = τ.node) (hσi : σ.inType = .dir)
    (hbc : BreakCond T fu fv) (hbx : BreakCond T fu σ) :
    ∀ (m : ℕ) (rest pref L₁ L₂ : List (Command N D F E)),
      rest.length = m →
      (∀ y ∈ pref, NotSafeMidClassR T n fv.node y) →
      (∀ y ∈ rest, SafeMidR T n fv.node y ∨ NotSafeMidClassR T n fv.node y) →
      Relation.ReflTransGen (SwapStep T) l (L₁ ++ [fu] ++ rest ++ pref ++ [σ, τ] ++ L₂) →
      Wequiv T (listW l) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rest pref L₁ L₂ hlen hpref hrest hsw
    cases rest using List.reverseRecOn with
    | nil =>
      exact caseA_pull_fu_right hp hσn hσi hbc hbx L₁ pref L₂ hpref
        (by simpa [List.append_assoc] using hsw)
    | append_singleton rest' y =>
      have hy := hrest y (by simp)
      have hrest' : ∀ z ∈ rest', SafeMidR T n fv.node z ∨ NotSafeMidClassR T n fv.node z :=
        fun z hz ↦ hrest z (by simp [hz])
      rcases hy with hsafe | hnsafe
      · have h_ind_pref : ∀ z ∈ pref, Indep T y z :=
          fun z hz ↦ caseA_notSafeMidR_indep_safeMidR hp (hpref z hz) hsafe
        have hsw0 : Relation.ReflTransGen (SwapStep T) l
            ((L₁ ++ [fu] ++ rest') ++ y :: pref ++ ([σ, τ] ++ L₂)) := by
          simpa [List.append_assoc] using hsw
        have hsw1 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [y, σ, τ] ++ L₂) := by
          simpa [List.append_assoc] using hsw0.trans
            (swapStar_push_right (L₁ ++ [fu] ++ rest') pref ([σ, τ] ++ L₂) h_ind_pref)
        obtain ⟨hind_σ, hind_τ⟩ := caseA_safeMidR_indep_sigma_tau hp hσn hnode hsafe
        have hsw2 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [σ] ++ [y, τ] ++ L₂) :=
          hsw1.tail (by simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [fu] ++ rest' ++ pref) (τ :: L₂) hind_σ.symm)
        have hsw3 : Relation.ReflTransGen (SwapStep T) l
            (L₁ ++ [fu] ++ rest' ++ pref ++ [σ, τ] ++ (y :: L₂)) :=
          hsw2.tail (by simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [fu] ++ rest' ++ pref ++ [σ]) L₂ hind_τ.symm)
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' pref L₁ (y :: L₂) rfl hpref hrest' hsw3
      · have hpref' : ∀ z ∈ y :: pref, NotSafeMidClassR T n fv.node z := fun z hz ↦ by
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz <;> [exact hnsafe; exact hpref z hz]
        have hlen_lt : rest'.length < m := by simp at hlen; omega
        exact ih rest'.length hlen_lt rest' (y :: pref) L₁ L₂ rfl hpref' hrest'
          (by simpa [List.append_assoc] using hsw)

theorem caseA_ukv_p2_badA_right {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .dir) (hτi : τ.inType ≠ .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbad : BadA T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hnby : ¬ BreakCond T τ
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
    else if m = k₀ then 3
    else if m < k₀ then if m ∈ p₁ then 0 else 2
    else 4
  have hb_lt : ∀ m ∈ s, bucket m < 5 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = u
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = k₀
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m < k₀
          · rw [ite_of_pos h4]; split_ifs <;> decide
          · rw [ite_of_neg h4]; decide
  have hnd : (p₁ ++ [u, v] ++ p₂).Nodup := by
    rw [← hπ]; exact hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
  have hp_mem_p2 : ∀ m ∈ s, m ≠ u → m ≠ v → m ∉ p₁ → m ∈ p₂ := by
    intro m hm hmu hmv hmp1
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hmu hmv with h | h
    · exact absurd h hmp1
    · exact h
  have hu_np1 : u ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 u hmem u (by simp) rfl
  have hk₀_np1 : k₀ ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 k₀ (List.mem_append_left [u, v] hmem) k₀ hk₀_p2 rfl
  have hp1_bucket : ∀ m ∈ p₁, bucket m = if m < k₀ then 0 else 4 := by
    intro m hm
    have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
    have hmk : m ≠ k₀ := fun h ↦ hk₀_np1 (h ▸ hm)
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1, ite_of_pos (by omega : m < k₀)]
    · rw [ite_of_neg h1, ite_of_neg hmu, ite_of_neg hmk]
      by_cases h4 : m < k₀
      · rw [ite_of_pos h4, ite_of_pos hm, ite_of_pos h4]
      · rw [ite_of_neg h4, ite_of_neg h4]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    by_cases hjp1 : j ∈ p₁
    · have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      rw [hp1_bucket i hip1, hp1_bucket j hjp1] at hbj
      split_ifs at hbj <;> omega
    · have hj_lt_k0 : j < k₀ := by
        by_contra hnl
        by_cases hjk : j = k₀
        · have hbj3 : bucket j = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_pos hjk]
          have hlt_k0 : ∀ m, m < k₀ → bucket m ≤ 2 := fun m hm ↦ by
            dsimp [bucket]; by_cases h1 : m < u
            · rw [ite_of_pos h1]; decide
            · rw [ite_of_neg h1]; by_cases h2 : m = u
              · rw [ite_of_pos h2]; decide
              · rw [ite_of_neg h2, ite_of_neg hm.ne, ite_of_pos hm]; split_ifs <;> decide
          have := hlt_k0 i (by omega)
          omega
        · have hbj4 : bucket j = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjk,
              ite_of_neg hnl]
          have := hb_lt i hi; omega
      have hlt_k0 : ∀ m, m < k₀ → bucket m ≤ 2 := fun m hm ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; decide
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; decide
          · rw [ite_of_neg h2, ite_of_neg hm.ne, ite_of_pos hm]; split_ifs <;> decide
      have hju : u < j := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
          omega
        · have : bucket j = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hij]
          omega
      have hbj2 : bucket j = 2 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju.ne', ite_of_neg hj_lt_k0.ne,
          ite_of_pos hj_lt_k0, ite_of_neg hjp1]
      have := hlt_k0 i (by omega)
      omega
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m _ hne hcross
    have hk3 : bucket k₀ = 3 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk3] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt_k0 : bucket m ≤ 2 := by
        dsimp [bucket]; by_cases h1' : m < u
        · rw [ite_of_pos h1']; decide
        · rw [ite_of_neg h1']; by_cases h2' : m = u
          · rw [ite_of_pos h2']; decide
          · rw [ite_of_neg h2', ite_of_neg hne, ite_of_pos h1]; split_ifs <;> decide
      omega
    · have : bucket m = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
          ite_of_neg (Nat.not_lt.mpr h1.le)]
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 5 bucket hb_lt hbucket hk₀_cross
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
              · rw [ite_of_neg h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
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
              · rw [ite_of_neg h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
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
  rw [hinsk, hinsu] at hsw
  obtain ⟨hp_fv, hfv_i, hfv_o⟩ := caseA_order_of_badA_not_break_right hnode hτi hbad hnby
  have hB₂ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      SafeMidR T σ.node (f v).node y ∨ NotSafeMidClassR T σ.node (f v).node y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hmk : m < k₀ := by
      by_contra hnl; dsimp [bucket] at hmb
      by_cases h1 : m < u
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg h1] at hmb; by_cases h2 : m = u
        · rw [ite_of_pos h2] at hmb; omega
        · rw [ite_of_neg h2] at hmb; by_cases h3 : m = k₀
          · rw [ite_of_pos h3] at hmb; omega
          · rw [ite_of_neg h3, ite_of_neg hnl] at hmb; omega
    have hmu : u < m := by
      by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
        omega
      · have hbu : bucket u = 1 := by
          dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        have : bucket m = 1 := heq ▸ hbu
        omega
    have hmp1 : m ∉ p₁ := fun hmem ↦ by
      rw [hp1_bucket m hmem, ite_of_pos hmk] at hmb; omega
    have hmp2 : m ∈ p₂ := hp_mem_p2 m hmb.1 hmu.ne' (by omega) hmp1
    dsimp [ins] at hzm; rw [ite_of_neg hmk.ne, ite_of_pos hmk] at hzm
    simp only [List.mem_singleton] at hzm; rw [hzm]
    have hgm : g m = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hmk,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hmk]
    rw [hgm]
    exact caseA_indep_fv_class hp_fv hfv_i hfv_o
      (hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hmp2))
  change BreakCond T (f u) (f v) at hbc
  change BreakCond T (f u) σ at hbx
  exact caseA_peel_safeMidR hp_fv rfl hnode hσi hbc hbx _
    (((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g) []
    (((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    rfl (fun _ h ↦ by simp at h) hB₂ (by simpa [List.append_assoc] using hsw)

theorem caseA_ukv_p2 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .dir) (hσo : σ.outType ≠ .dir)
    (hτi : τ.inType ≠ .dir) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let fv := (pre ++ [ω] ++ post).getD v σ
  by_cases hlt : T.lt σ.node fv.node
  · by_cases hve : fv.inType = .empty ∧ fv.outType = .empty
    · exact caseA_ukv_p2_empty pre post σ τ hnode hτo hsp hπ huk hkv hv_len hk₀_p2 hbc
        hve.1 hve.2
    · have hbad : BadA T σ.node fv := badA_iff.mpr ⟨hlt, hve⟩
      by_cases hby : BreakCond T τ fv
      · exact caseA_ukv_p2_badA_left pre post σ τ hnode hτi hτo hsp hπ huk hkv hv_len hk₀_p2
          hbc hbad hby
      · have hbx : BreakCond T
            ((pre ++ [ω] ++ post).getD u σ) σ :=
          (caseA_badA_break_either_right hnode hσi hσo hτi hbad hbc).resolve_left hby
        exact caseA_ukv_p2_badA_right pre post σ τ hnode hσi hτi hsp hπ huk hkv hk₀_p2
          hbc hbad hby hbx
  · exact caseA_ukv_p2_not_lt pre post σ τ hnode hτo hsp hπ huk hkv hv_len hk₀_p2 hbc hlt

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

theorem wequiv_zero_of_contract_caseA {T : NodeStructure N}
    {σ τ : Command N D F E} (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType)
    (hσi : σ.inType = .dir) (hτo : τ.outType = .dir)
    {pre post : List (Command N D F E)}
    (h0 : Wequiv T (listW (pre ++ [⟨σ.node, σ.inType, τ.outVal⟩] ++ post)) 0) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  by_cases hσd : σ.outType = .dir
  · exact wequiv_zero_of_contract_pair_direct hnode htp (Or.inr hσd)
      (Or.inl fun h ↦ by cases hσi ▸ h.1) h0
  · have hτi : τ.inType ≠ .dir := fun h ↦ hσd (htp.trans h)
    let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
    let l := pre ++ [ω] ++ post
    let f := fun i ↦ l.getD i σ
    let k₀ := pre.length
    obtain ⟨l', p', q', a, b, hsw, hl', hbc⟩ := wequiv_zero_iff_exists_swap_break h0
    have hl_map : (List.range (k₀ + 1 + post.length)).map f = l := by
      have hlen : k₀ + 1 + post.length = l.length := by simp [l, k₀]; omega
      rw [hlen]; exact map_getD_range l σ
    have hsw' : Relation.ReflTransGen (SwapStep T)
        ((List.range (k₀ + 1 + post.length)).map f) (p' ++ [a, b] ++ q') := by
      rw [hl_map, ← hl']; exact hsw
    obtain ⟨π, hsp, hmap⟩ := exists_swapPerm_of_swapStar f (pairwise_lt_range _) hsw'
    obtain ⟨p₁, p₂, u, v, hπ, rfl, rfl, _, _⟩ := list_map_split_pair hmap
    have huv : u < v := u_lt_v_of_swapPerm_break hsp hπ hbc
    have hv_mem : v ∈ List.range (k₀ + 1 + post.length) :=
      hsp.perm.mem_iff.mp (by rw [hπ]; simp)
    have hv_len : v < k₀ + 1 + post.length := List.mem_range.mp hv_mem
    have hf_k0 : f k₀ = ω := by
      dsimp [f, l, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp
    by_cases hvk : v < k₀
    · exact wequiv_zero_of_break_lt_k0 pre post σ τ hsp hπ huv hvk hbc
    · by_cases hveq : v = k₀
      · subst hveq
        have hbc' : BreakCond T ((pre ++ [ω] ++ post).getD u σ) ω := by
          change BreakCond T (f u) (f k₀) at hbc; rwa [hf_k0] at hbc
        exact caseA_vk0 pre post σ τ hnode hσi hτo hsp hπ huv hbc'
      · have hkv : k₀ < v := lt_of_le_of_ne (Nat.not_lt.mp hvk) (Ne.symm hveq)
        by_cases hku : k₀ < u
        · exact wequiv_zero_of_break_gt_k0 pre post σ τ hsp hπ huv hku hv_len hbc
        · by_cases hueq : u = k₀
          · subst hueq
            have hbc' : BreakCond T ω ((pre ++ [ω] ++ post).getD v σ) := by
              change BreakCond T (f k₀) (f v) at hbc; rwa [hf_k0] at hbc
            exact caseA_uk0 pre post σ τ hnode hσi hτo hsp hπ hkv hv_len hbc'
          · have huk : u < k₀ := lt_of_le_of_ne (Nat.not_lt.mp hku) hueq
            have hk₀_mem : k₀ ∈ p₁ ++ [u, v] ++ p₂ :=
              hπ ▸ hsp.perm.mem_iff.mpr (List.mem_range.mpr (by omega))
            rcases mem_pair_split hk₀_mem (Ne.symm hueq) (Ne.symm hveq) with hk1 | hk2
            · exact caseA_ukv_p1 pre post σ τ hnode hσd hτi hτo hsp hπ huk hkv hv_len hk1 hbc
            · exact caseA_ukv_p2 pre post σ τ hnode hσi hσd hτi hτo hsp hπ huk hkv hv_len hk2
                hbc

end RewritingContractionCaseA3Right

end

end Papers.arxiv_2110_06313
