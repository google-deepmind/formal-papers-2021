module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/s021919972350013x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06864.Orderings

import Mathlib.Data.List.Sort

/-!
# Fibers, Monomial Word Order Lemmas, and Standard Monomials

Finite fiber/word realizations, word permutation and insertion inequalities, and standard monomials
for arc spaces of determinantal varieties:

1. **Finite fibers and monomial word comparison lemmas**:
   finite fiber realization `elemFiberFinset`, bounded minor/word finsets (`minorSeqFinsetLe`,
   `monWordFinset`), permutation order preservation (Lemma 5.11, `monWord_le_perm`,
   `mergeSort_lt_take_pred`), and insertion order preservation (Lemma 5.12, `monWord_insert_lt`,
   `monWord_insert_le`).
2. **Standard monomials and the combinatorial bijection $\pi_h$**:
   explicit fiber maxima `maxElemOfMinor` (`le_maxElemOfMinor`), standardness predicates
   `IsStandardElemWord` and `IsStandardMinorWord`, uniqueness of the standard lift
   (`IsStandardElemWord.eq_of_map_norm_eq`), and $\pi_h \colon \mathcal{SM}(\mathcal{E}_h)
   \xrightarrow{\sim} \mathcal{SM}(\mathcal{J}_h)$ (`standardMonomialEquiv`).

## Main declarations

- `Papers.«arxiv-2108.06864».elemFiberFinset`, `Papers.«arxiv-2108.06864».minorSeqFinsetLe`,
  `Papers.«arxiv-2108.06864».monWordFinset`
- `Papers.«arxiv-2108.06864».monWord_le_perm`, `Papers.«arxiv-2108.06864».mergeSort_lt_take_pred`,
  `Papers.«arxiv-2108.06864».monWord_insert_lt`, `Papers.«arxiv-2108.06864».monWord_insert_le`
- `Papers.«arxiv-2108.06864».maxElemOfMinor`, `Papers.«arxiv-2108.06864».le_maxElemOfMinor`,
  `Papers.«arxiv-2108.06864».IsStandardElemWord`, `Papers.«arxiv-2108.06864».IsStandardMinorWord`,
  `Papers.«arxiv-2108.06864».IsStandardElemWord.eq_of_map_norm_eq`,
  `Papers.«arxiv-2108.06864».standardMonomialEquiv`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`):
  - Subsections 2.4, 2.5, and Section 5 (`lemma:order1`, `lemma:order2`): `elemFiberFinset`,
    `minorSeqFinsetLe`, `monWordFinset`, `monWord_le_perm`, `mergeSort_lt_take_pred`,
    `monWord_insert_lt`, `monWord_insert_le`.
  - Subsection 2.10 (`def:standard`, bijection $\pi_h$): `maxElemOfMinor`, `le_maxElemOfMinor`,
    `IsStandardElemWord`, `IsStandardMinorWord`, `IsStandardElemWord.eq_of_map_norm_eq`,
    `standardMonomialEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

section WordOrderLemmas

private lemma list_first_diff {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length → l₁ ≠ l₂ →
      ∃ i : ℕ, ∃ hi₁ : i < l₁.length, ∃ hi₂ : i < l₂.length,
        (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) ∧
        l₁[i]'hi₁ ≠ l₂[i]'hi₂
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, hlen, hne => by
    by_cases hxy : x = y
    · subst hxy
      rcases list_first_diff (by simpa using hlen) (fun h ↦ hne (congr_arg (x :: ·) h)) with
        ⟨i, hi₁, hi₂, hpref, hdiff⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi₁, Nat.succ_lt_succ hi₂, fun j hj ↦ by
        cases j with | zero => rfl | succ j => exact hpref j (Nat.lt_of_succ_lt_succ hj), hdiff⟩
    · exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hxy⟩

private lemma list_lex_lt_of_diff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α} (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
      (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) →
      l₁[i]'hi₁ < l₂[i]'hi₂ → l₁ < l₂
  | _ :: _, _ :: _, 0, _, _, _, hlt => List.Lex.rel hlt
  | x :: xs, y :: ys, i + 1, hi₁, hi₂, hpref, hlt => by
    have hxy : x = y := hpref 0 (Nat.succ_pos _)
    subst hxy
    exact List.Lex.cons (list_lex_lt_of_diff i (Nat.lt_of_succ_lt_succ hi₁)
      (Nat.lt_of_succ_lt_succ hi₂) (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)


/-- Finite set realizing the fiber $\mathcal{E}(J) = \{E \in \mathcal{E} \mid \|E\| = J\}$. -/
noncomputable def elemFiberFinset {p q : ℕ} (J : ArcMinorSeq p q) : Finset (ArcElemSeq p q) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin J.sz))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin J.sz))) ×ˢ
    (Finset.antidiagonal J.wt).biUnion fun w ↦
      Finset.piAntidiag (Finset.univ : Finset (Fin J.sz)) w.1 ×ˢ
      Finset.piAntidiag (Finset.univ : Finset (Fin J.sz)) w.2).image
    fun x ↦ ⟨J.sz, J.sz_pos, x.1.toEmbedding.trans J.u.toEmbedding, x.2.2.1,
      x.2.1.toEmbedding.trans J.v.toEmbedding, x.2.2.2⟩

@[simp, grind =]
theorem mem_elemFiberFinset {p q : ℕ} {J : ArcMinorSeq p q} {E : ArcElemSeq p q} :
    E ∈ elemFiberFinset J ↔ E.norm = J := by
  classical
  constructor
  · intro hmem
    simp only [elemFiberFinset, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_piAntidiag, true_and] at hmem
    rcases hmem with ⟨⟨σu, σv, kf, lf⟩, ⟨w, hsum, ⟨hksum, _⟩, ⟨hlsum, _⟩⟩, rfl⟩
    ext
    · rfl
    · change (∑ i : Fin J.sz, kf i) + ∑ i : Fin J.sz, lf i = J.wt; rw [hksum, hlsum, hsum]
    · refine heq_of_eq ?_
      change sortFinEmbedding (σu.toEmbedding.trans J.u.toEmbedding) = J.u
      rw [sortFinEmbedding_comp_perm, sortFinEmbedding_toEmbedding]
    · refine heq_of_eq ?_
      change sortFinEmbedding (σv.toEmbedding.trans J.v.toEmbedding) = J.v
      rw [sortFinEmbedding_comp_perm, sortFinEmbedding_toEmbedding]
  · intro heq
    have hsz : E.sz = J.sz := by simpa using congr_arg ArcMinorSeq.sz heq
    have hwt : E.wt = J.wt := by simpa using congr_arg ArcMinorSeq.wt heq
    have hlists := ArcMinorSeq.eq_of_u_v_eq heq
    rcases E with ⟨sz, hpos, u, k, v, l⟩; dsimp only at hsz hwt; subst hsz
    have hu_sort : sortFinEmbedding u = J.u := sortFinEmbedding_eq_of_list_eq hlists.1
    have hv_sort : sortFinEmbedding v = J.v := sortFinEmbedding_eq_of_list_eq hlists.2
    let σu : Equiv.Perm (Fin J.sz) := (sortPerm u).symm
    let σv : Equiv.Perm (Fin J.sz) := (sortPerm v).symm
    have hu_eq : u = σu.toEmbedding.trans J.u.toEmbedding := by
      ext i; have h1 := apply_sortPerm u (σu i)
      rw [show sortPerm u (σu i) = i from Equiv.apply_symm_apply _ i, hu_sort] at h1
      exact congr_arg Fin.val h1
    have hv_eq : v = σv.toEmbedding.trans J.v.toEmbedding := by
      ext i; have h1 := apply_sortPerm v (σv i)
      rw [show sortPerm v (σv i) = i from Equiv.apply_symm_apply _ i, hv_sort] at h1
      exact congr_arg Fin.val h1
    simp only [elemFiberFinset, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_piAntidiag, true_and]
    refine ⟨(σu, σv, k, l), ⟨(∑ i, k i, ∑ i, l i), hwt, ⟨rfl, fun _ _ ↦ by simp⟩,
      ⟨rfl, fun _ _ ↦ by simp⟩⟩, ?_⟩
    change ArcElemSeq.mk J.sz _ (σu.toEmbedding.trans J.u.toEmbedding) k
      (σv.toEmbedding.trans J.v.toEmbedding) l = ⟨J.sz, hpos, u, k, v, l⟩
    congr 1
    · exact hu_eq.symm
    · exact hv_eq.symm

/-- Finite set of all minor sequences $J \in \mathcal{J}$ with weight $\mathrm{wt}(J) \le W$. -/
noncomputable def minorSeqFinsetLe (p q W : ℕ) : Finset (ArcMinorSeq p q) :=
  ((Finset.range (min p q + 1)).filter (1 ≤ ·)).biUnion fun h ↦
    if hh : 1 ≤ h then
      (Finset.range (W + 1) ×ˢ (Finset.univ : Finset (Fin h ↪o Fin p)) ×ˢ
        (Finset.univ : Finset (Fin h ↪o Fin q))).image fun x ↦ ⟨h, hh, x.1, x.2.1, x.2.2⟩
    else ∅

theorem mem_minorSeqFinsetLe {p q W : ℕ} {J : ArcMinorSeq p q} :
    J ∈ minorSeqFinsetLe p q W ↔ J.wt ≤ W := by
  classical
  simp only [minorSeqFinsetLe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, ⟨_, hh⟩, hmem⟩
    simp only [hh, ↓reduceDIte, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, Prod.exists] at hmem
    rcases hmem with ⟨wt, _, _, hwt, rfl⟩; change wt ≤ W; omega
  · intro hwt; refine ⟨J.sz, ⟨Nat.lt_succ_of_le J.sz_le_min, J.sz_pos⟩, ?_⟩
    simp only [J.sz_pos, ↓reduceDIte, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, Prod.exists]
    exact ⟨J.wt, J.u, J.v, Nat.lt_succ_of_le hwt, by rcases J with ⟨sz, _, wt, u, v⟩; rfl⟩

/-- Finite set of monomial words $w \in \mathcal{M}(\mathcal{J})$ of total size $D$ and weight
$W$. -/
noncomputable def monWordFinset (p q D W : ℕ) : Finset (List (ArcMinorSeq p q)) :=
  (Finset.range (D + 1)).biUnion fun len ↦
    ((Fintype.piFinset fun _ : Fin len ↦ minorSeqFinsetLe p q W).filter
      (fun f ↦ (∑ i, (f i).sz = D) ∧ (∑ i, (f i).wt = W))).image List.ofFn

theorem mem_monWordFinset {p q D W : ℕ} {w : List (ArcMinorSeq p q)} :
    w ∈ monWordFinset p q D W ↔
      (w.map ArcMinorSeq.sz).sum = D ∧ (w.map ArcMinorSeq.wt).sum = W := by
  classical
  constructor
  · intro hmem
    simp only [monWordFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_filter, Fintype.mem_piFinset] at hmem
    rcases hmem with ⟨len, _, f, ⟨_, hD, hW⟩, rfl⟩
    simp only [List.map_ofFn, List.sum_ofFn]; exact ⟨hD, hW⟩
  · rintro ⟨hD, hW⟩
    have hlen : w.length ≤ D := by
      have h1 : ∀ l : List (ArcMinorSeq p q), l.length ≤ (l.map ArcMinorSeq.sz).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons J ws ih =>
          have := J.sz_pos; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact (h1 w).trans hD.le
    have hmem_minor : ∀ J ∈ w, J ∈ minorSeqFinsetLe p q W := fun J hJ ↦
      mem_minorSeqFinsetLe.mpr <| le_trans
        (List.single_le_sum (fun x _ ↦ Nat.zero_le x) J.wt (List.mem_map_of_mem hJ)) hW.le
    simp only [monWordFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨w.length, Nat.lt_succ_of_le hlen, fun i : Fin w.length ↦ w[i.1],
      ⟨fun i ↦ hmem_minor _ (List.getElem_mem i.2), ?_, ?_⟩, List.ofFn_getElem⟩
    · simpa [List.sum_ofFn] using hD
    · simpa [List.sum_ofFn] using hW

private lemma lex_lt_of_first_diff_or_prefix {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁ < l₂ ↔
      ∃ i : ℕ, (∀ j (_ : j < i), ∃ (h1 : j < l₁.length) (h2 : j < l₂.length),
          l₁[j]'h1 = l₂[j]'h2) ∧
        ((∃ (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 < l₂[i]'h2) ∨
          (i = l₁.length ∧ l₁.length < l₂.length))
  | [], [] => by simp
  | [], _ :: _ => ⟨fun _ ↦ ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _), Or.inr ⟨rfl, by simp⟩⟩,
      fun _ ↦ List.Lex.nil⟩
  | _ :: _, [] => ⟨fun h ↦ absurd h (by simp), by
      rintro ⟨i, _, ⟨_, h2, _⟩ | ⟨rfl, hlt⟩⟩
      · exact absurd h2 (Nat.not_lt_zero _)
      · simp at hlt⟩
  | x :: xs, y :: ys => by
    change List.Lex (· < ·) (x :: xs) (y :: ys) ↔ _; constructor
    · intro h; cases h with
      | rel hxy =>
        exact ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _), Or.inl ⟨by simp, by simp, hxy⟩⟩
      | cons htail =>
        rcases (lex_lt_of_first_diff_or_prefix (l₁ := xs) (l₂ := ys)).mp htail with ⟨i, hp, ht'⟩
        refine ⟨i + 1, fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero => exact ⟨by simp, by simp, rfl⟩
          | succ j =>
            rcases hp j (Nat.lt_of_succ_lt_succ hj) with ⟨h1, h2, e⟩
            exact ⟨Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, e⟩
        · rcases ht' with ⟨h1, h2, hlt⟩ | ⟨rfl, hlen⟩
          · exact Or.inl ⟨Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, hlt⟩
          · exact Or.inr ⟨rfl, Nat.succ_lt_succ hlen⟩
    · rintro ⟨i, hp, hm⟩; cases i with
      | zero =>
        rcases hm with ⟨_, _, hlt⟩ | ⟨he, _⟩
        · exact List.Lex.rel hlt
        · simp at he
      | succ i =>
        rcases hp 0 (Nat.succ_pos _) with ⟨_, _, hxy⟩; have hxy' : x = y := hxy; subst hxy'
        refine List.Lex.cons ((lex_lt_of_first_diff_or_prefix (l₁ := xs) (l₂ := ys)).mpr
          ⟨i, ?_, ?_⟩)
        · intro j hj; rcases hp (j + 1) (Nat.succ_lt_succ hj) with ⟨h1, h2, e⟩
          exact ⟨Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, e⟩
        · rcases hm with ⟨h1, h2, hlt⟩ | ⟨he, hl⟩
          · exact Or.inl ⟨Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, hlt⟩
          · exact Or.inr ⟨by simpa using he, Nat.lt_of_succ_lt_succ hl⟩

/-- Lemma 5.11 (`lemma:order1`): if $J_0 \preceq J_1 \preceq \cdots \preceq J_{n-1}$ is monotone,
then $J_0 \cdots J_{n-1} \preceq J_{\sigma(0)} \cdots J_{\sigma(n-1)}$ for $\sigma \in S_n$. -/
theorem monWord_le_perm {p q n : ℕ} {J : Fin n → ArcMinorSeq p q}
    (hmono : Monotone J) (σ : Equiv.Perm (Fin n)) :
    List.ofFn J ≤ List.ofFn (J ∘ σ) := by
  by_contra hlt; rw [not_le] at hlt
  rcases (lex_lt_of_first_diff_or_prefix (l₁ := List.ofFn (J ∘ σ))
      (l₂ := List.ofFn J)).mp hlt with ⟨i, hpref, ⟨h1, h2, hlt_i⟩ | ⟨_, hlen⟩⟩
  · simp only [List.length_ofFn] at h1 h2
    have hlt_val : J (σ ⟨i, h1⟩) < J ⟨i, h2⟩ := by simpa using hlt_i
    let S_all : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ J k < J ⟨i, h2⟩
    let S_pref : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 < i
    have hS_sub : S_all ⊆ S_pref := fun k hk ↦ by
      rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hk_ge
      exact absurd hk.2 (not_lt_of_ge (hmono (Fin.mk_le_mk.mpr (not_lt.mp hk_ge))))
    have hinj : ∀ k : Fin n, k.1 < i → J (σ k) = J k := fun k hk ↦ by
      rcases hpref k.1 hk with ⟨_, _, heq⟩; simpa using heq
    let S_img : Finset (Fin n) := S_pref.filter fun k ↦ J (σ k) < J ⟨i, h2⟩
    have h_eq1 : S_img = S_all := by
      ext k; simp only [S_img, S_all, S_pref, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, hlt'⟩; rwa [hinj k hk] at hlt'
      · intro hlt'
        have hk : k.1 < i := (Finset.mem_filter.mp (hS_sub (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt'⟩))).2
        exact ⟨hk, by rwa [hinj k hk]⟩
    have hσ_mem : σ ⟨i, h1⟩ ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_val⟩
    have h_img_sub : S_img.image σ ⊆ S_all := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    have hcard_lt : (S_img.image σ).card < S_all.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h_img_sub, fun heq ↦ ?_⟩)
      have hmem_img : σ ⟨i, h1⟩ ∈ S_img.image σ := heq.symm ▸ hσ_mem
      rw [Finset.mem_image] at hmem_img; rcases hmem_img with ⟨k, hk, hkeq⟩
      have hk_pref : k.1 < i := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      rw [σ.injective hkeq] at hk_pref; exact Nat.lt_irrefl i hk_pref
    rw [Finset.card_image_of_injective _ σ.injective, h_eq1] at hcard_lt
    exact Nat.lt_irrefl _ hcard_lt
  · simp at hlen

private lemma take_of_pref_eq {α : Type*} :
    ∀ {l₁ l₂ : List α} {i : ℕ} (hi₁ : i ≤ l₁.length) (hi₂ : i ≤ l₂.length),
      (∀ j (hj : j < i), l₁[j]'(lt_of_lt_of_le hj hi₁) = l₂[j]'(lt_of_lt_of_le hj hi₂)) →
      l₁.take i = l₂.take i := by
  intro l₁ l₂ i hi₁ hi₂ hpref
  refine List.ext_getElem (by simp [hi₁, hi₂]) fun j hj1 _ ↦ ?_
  have hj : j < i := by simp only [List.length_take] at hj1; omega
  simpa using hpref j hj

/-- Sharp prefix-strictness corollary of Lemma 5.11: if $\neg w.\mathrm{Pairwise}\,(\cdot \le
\cdot)$, then $w.\mathrm{mergeSort}\,(\cdot \le \cdot) \prec w.\mathrm{take}\,(w.\mathrm{length}
- 1)$. -/
theorem mergeSort_lt_take_pred {p q : ℕ} {w : List (ArcMinorSeq p q)}
    (hnot : ¬ w.Pairwise (· ≤ ·)) :
    w.mergeSort (· ≤ ·) < w.take (w.length - 1) := by
  let s := w.mergeSort (· ≤ ·)
  have hperm : s.Perm w := List.mergeSort_perm w (· ≤ ·)
  have hlen : s.length = w.length := hperm.length_eq
  have hpw : s.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) w
  have hne : s ≠ w := fun heq ↦ hnot (heq ▸ hpw)
  have hw2 : 2 ≤ w.length := by
    cases w with
    | nil => exact absurd List.Pairwise.nil hnot
    | cons a l => cases l with
      | nil => exact absurd (List.pairwise_singleton (· ≤ ·) a) hnot
      | cons _ _ => simp
  rcases list_first_diff hlen hne with ⟨i, hi₁, hi₂, hpref, hdiff⟩
  have hpref_take : s.take i = w.take i := take_of_pref_eq (by omega) (by omega) hpref
  have hperm_drop : (s.drop i).Perm (w.drop i) := by
    have h1 : (s.take i ++ s.drop i).Perm (w.take i ++ w.drop i) := by
      simpa [List.take_append_drop] using hperm
    rw [hpref_take] at h1; exact (List.perm_append_left_iff _).mp h1
  have hi_lt : i < w.length - 1 := by
    by_contra hi_ge; have hi_eq : i = w.length - 1 := by omega
    have hdrop_s : s.drop i = [s[i]'hi₁] := List.ext_getElem (by simp; omega) fun j hj1 _ ↦ by
      have hj0 : j = 0 := by simp at hj1; omega
      subst hj0; simp
    have hdrop_w : w.drop i = [w[i]'hi₂] := List.ext_getElem (by simp; omega) fun j hj1 _ ↦ by
      have hj0 : j = 0 := by simp at hj1; omega
      subst hj0; simp
    rw [hdrop_s, hdrop_w] at hperm_drop
    exact hdiff (List.singleton_perm_singleton.mp hperm_drop)
  have hlt_i : s[i]'hi₁ < w[i]'hi₂ := by
    by_contra hge
    have hgt : w[i]'hi₂ < s[i]'hi₁ := lt_of_le_of_ne (not_lt.mp hge) hdiff.symm
    have hmem_drop : w[i]'hi₂ ∈ s.drop i := by
      rw [hperm_drop.mem_iff]
      have hwi : (w.drop i)[0]'(by simp; omega) = w[i]'hi₂ := by simp
      rw [← hwi]; exact List.getElem_mem _
    rcases List.mem_iff_getElem.mp hmem_drop with ⟨k, hk, hsk⟩
    have hk_lt : i + k < s.length := by simp at hk; omega
    have hle_pw : s[i]'hi₁ ≤ s[i + k]'hk_lt := by
      cases k with
      | zero => simp
      | succ k' => exact List.pairwise_iff_getElem.mp hpw i (i + (k' + 1)) hi₁ hk_lt (by omega)
    have hsk' : s[i + k]'hk_lt = w[i]'hi₂ := by simpa using hsk
    rw [hsk'] at hle_pw; exact absurd hgt (not_lt_of_ge hle_pw)
  exact (lex_lt_of_first_diff_or_prefix (l₁ := s) (l₂ := w.take (w.length - 1))).mpr
    ⟨i, fun j hj ↦ ⟨lt_trans hj hi₁, by simp; omega, by simp [hpref j hj]⟩,
      Or.inl ⟨hi₁, by simp; omega, by simp [hlt_i]⟩⟩

/-- Lemma 5.12 (`lemma:order2`), strict version: inserting `J` at position `r` preserves `<`. -/
theorem monWord_insert_lt {p q : ℕ} {K L : List (ArcMinorSeq p q)}
    (hKL : K < L) (J : ArcMinorSeq p q) {r : ℕ} (hrK : r ≤ K.length) (hrL : r ≤ L.length) :
    K.take r ++ J :: K.drop r < L.take r ++ J :: L.drop r := by
  rcases (lex_lt_of_first_diff_or_prefix (l₁ := K) (l₂ := L)).mp hKL with ⟨i, hpref, hmain⟩
  by_cases hir : i < r
  · rw [lex_lt_of_first_diff_or_prefix]; refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · rcases hpref j hj with ⟨h1, h2, heq⟩; refine ⟨by simp; omega, by simp; omega, ?_⟩
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_take]; exact heq
    · rcases hmain with ⟨h1, h2, hlt⟩ | ⟨rfl, _⟩
      · refine Or.inl ⟨by simp; omega, by simp; omega, ?_⟩
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_take, List.getElem_take]; exact hlt
      · omega
  · have htake : K.take r = L.take r := take_of_pref_eq hrK hrL fun t ht ↦ by
      rcases hpref t (lt_of_lt_of_le ht (not_lt.mp hir)) with ⟨_, _, heq⟩; exact heq
    rw [htake]; refine List.Lex.append_left _ ?_ (L.take r)
    have hdrop_pref : ∀ t (ht : t < i - r), ∃ (h1 : t < (K.drop r).length)
        (h2 : t < (L.drop r).length), (K.drop r)[t]'h1 = (L.drop r)[t]'h2 := fun t ht ↦ by
      rcases hpref (r + t) (by omega) with ⟨h1, h2, heq⟩
      exact ⟨by simp; omega, by simp; omega, by simpa using heq⟩
    have hdrop_lt : K.drop r < L.drop r := by
      rw [lex_lt_of_first_diff_or_prefix]; refine ⟨i - r, hdrop_pref, ?_⟩
      rcases hmain with ⟨h1, h2, hlt⟩ | ⟨rfl, hlen⟩
      · exact Or.inl ⟨by simp; omega, by simp; omega, by
          simpa [show r + (i - r) = i by omega] using hlt⟩
      · exact Or.inr ⟨by simp, by simp; omega⟩
    exact List.Lex.cons hdrop_lt

/-- Lemma 5.12 (`lemma:order2`), non-strict version: inserting `J` at position `r` preserves `≤`. -/
theorem monWord_insert_le {p q : ℕ} {K L : List (ArcMinorSeq p q)}
    (hKL : K ≤ L) (J : ArcMinorSeq p q) {r : ℕ} (hrK : r ≤ K.length) (hrL : r ≤ L.length) :
    K.take r ++ J :: K.drop r ≤ L.take r ++ J :: L.drop r := by
  rcases eq_or_lt_of_le hKL with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (monWord_insert_lt hlt J hrK hrL)

end WordOrderLemmas

/-! ### 2. Standard monomials and the bijection $\pi_h$ -/

section StandardMonomials

/-- Explicit maximum element in $\mathcal{E}(J)$ under $\prec$, placing $\mathrm{wt}(J)$ at
$k_{\mathrm{sz}(J) - 1}$ and $0$ elsewhere, with sorted row/column tuples $J.u$ and $J.v$. -/
def maxElemOfMinor {p q : ℕ} (J : ArcMinorSeq p q) : ArcElemSeq p q where
  sz := J.sz
  sz_pos := J.sz_pos
  u := J.u.toEmbedding
  k := fun i ↦ if i.1 = J.sz - 1 then J.wt else 0
  v := J.v.toEmbedding
  l := fun _ ↦ 0

@[simp, grind =]
theorem maxElemOfMinor_norm {p q : ℕ} (J : ArcMinorSeq p q) : (maxElemOfMinor J).norm = J := by
  ext
  · rfl
  · change (∑ i : Fin J.sz, if i.1 = J.sz - 1 then J.wt else 0) + ∑ _ : Fin J.sz, 0 = J.wt
    have hsum : (∑ i : Fin J.sz, if i.1 = J.sz - 1 then J.wt else 0) =
        ∑ i : Fin J.sz, if i = ⟨J.sz - 1, Nat.sub_lt J.sz_pos Nat.one_pos⟩ then J.wt else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; simp [Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq']; simp
  · exact heq_of_eq (sortFinEmbedding_toEmbedding J.u)
  · exact heq_of_eq (sortFinEmbedding_toEmbedding J.v)

theorem maxElemOfMinor_mem_fiber {p q : ℕ} (J : ArcMinorSeq p q) :
    maxElemOfMinor J ∈ elemFiberFinset J :=
  mem_elemFiberFinset.mpr (maxElemOfMinor_norm J)

private lemma embedding_val_le_of_suffix_eq {h n : ℕ} {f : Fin h ↪ Fin n}
    {g : Fin h ↪o Fin n} (hsort : sortFinEmbedding f = g) {idx : ℕ} (hidx : idx < h)
    (hsuf : ∀ t < idx, (f ⟨h - 1 - t, by omega⟩ : ℕ) = (g ⟨h - 1 - t, by omega⟩ : ℕ)) :
    (f ⟨h - 1 - idx, by omega⟩ : ℕ) ≤ (g ⟨h - 1 - idx, by omega⟩ : ℕ) := by
  have hin : f ⟨h - 1 - idx, by omega⟩ ∈ Finset.univ.image g := by
    rw [← hsort, image_univ_sortFinEmbedding]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases Finset.mem_image.mp hin with ⟨m, _, hm⟩
  by_cases hm_gt : h - 1 - idx < m.1
  · exfalso; let t : ℕ := h - 1 - m.1; have h1 := hsuf t (by omega)
    have hm_eq : (⟨h - 1 - t, by omega⟩ : Fin h) = m := Fin.ext (by dsimp; omega)
    rw [hm_eq] at h1
    have hinj := f.injective (hm.symm.trans (Fin.ext (by simpa [hm_eq] using h1.symm)))
    have hval := congr_arg Fin.val hinj; dsimp at hval; omega
  · have hm_le : m ≤ (⟨h - 1 - idx, by omega⟩ : Fin h) := Fin.mk_le_mk.mpr (not_lt.mp hm_gt)
    have hmon := g.monotone hm_le; rw [hm] at hmon; exact hmon

private lemma le_maxElemOfMinor_word_aux {p q : ℕ} {J : ArcMinorSeq p q} {E : ArcElemSeq p q}
    (hE : E.norm = J) : E.word ≤ (maxElemOfMinor J).word := by
  have hsz : E.sz = J.sz := by simpa using congr_arg ArcMinorSeq.sz hE
  have hwt : E.wt = J.wt := by simpa using congr_arg ArcMinorSeq.wt hE
  have hlists := ArcMinorSeq.eq_of_u_v_eq hE
  rcases eq_or_ne E.word (maxElemOfMinor J).word with heq | hne
  · exact heq.le
  refine le_of_lt ?_
  have hlen : E.word.length = (maxElemOfMinor J).word.length := by
    simp [maxElemOfMinor, hsz]
  rcases list_first_diff hlen hne with ⟨idx, hidx₁, hidx₂, hpref, hdiff⟩
  refine list_lex_lt_of_diff idx hidx₁ hidx₂ hpref ?_
  have hpos : 0 < J.sz := J.sz_pos
  rcases E with ⟨sz, hposE, u, k, v, l⟩; dsimp only at hsz hwt; subst hsz
  have hu_sort : sortFinEmbedding u = J.u := sortFinEmbedding_eq_of_list_eq hlists.1
  have hv_sort : sortFinEmbedding v = J.v := sortFinEmbedding_eq_of_list_eq hlists.2
  let E' : ArcElemSeq p q := ⟨J.sz, hposE, u, k, v, l⟩
  have hidx_lt : idx < J.sz + J.sz := by
    have hwl : E'.word.length = J.sz + J.sz := by simp [E']
    have h1 : idx < E'.word.length := hidx₁; rw [hwl] at h1; exact h1
  have hlast_of_pos : 0 < idx → k ⟨J.sz - 1, by omega⟩ = J.wt := fun h0 ↦ by
    have h0eq := hpref 0 h0
    rw [ArcElemSeq.word_get_left E' hpos, ArcElemSeq.word_get_left (maxElemOfMinor J) hpos] at h0eq
    simpa [E', maxElemOfMinor] using congr_arg Prod.fst (congr_arg ofLex h0eq)
  have hrest_zero : 0 < idx →
      (∑ i ∈ Finset.univ.erase ⟨J.sz - 1, by omega⟩, k i) + ∑ i : Fin J.sz, l i = 0 :=
    fun h0 ↦ by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin J.sz)) k
        (Finset.mem_univ ⟨J.sz - 1, by omega⟩)
      change (∑ i, k i) + ∑ i, l i = J.wt at hwt; rw [← hadd, hlast_of_pos h0] at hwt; omega
  by_cases hleft : idx < J.sz
  · cases idx with
    | zero =>
      have hk0 : k ⟨J.sz - 1, by omega⟩ ≤ J.wt := by
        change (∑ i, k i) + ∑ i, l i = J.wt at hwt
        exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
          (by omega)
      have hu0 := embedding_val_le_of_suffix_eq hu_sort (Nat.zero_lt_of_ne_zero (by omega))
        fun _ h ↦ absurd h (Nat.not_lt_zero _)
      have hlt_or : toLex (k ⟨J.sz - 1, by omega⟩, (u ⟨J.sz - 1, by omega⟩ : ℕ)) ≤
          toLex (J.wt, (J.u ⟨J.sz - 1, by omega⟩ : ℕ)) := by
        rcases lt_or_eq_of_le hk0 with hlt | heq
        · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt))
        · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨heq, hu0⟩)
      change E'.word[0]'hidx₁ < (maxElemOfMinor J).word[0]'hidx₂
      change E'.word[0]'hidx₁ ≠ (maxElemOfMinor J).word[0]'hidx₂ at hdiff
      rw [ArcElemSeq.word_get_left E' hleft,
        ArcElemSeq.word_get_left (maxElemOfMinor J) hleft] at hdiff ⊢
      simp only [E', maxElemOfMinor, Nat.sub_zero, ↓reduceIte] at hdiff ⊢
      exact lt_of_le_of_ne hlt_or hdiff
    | succ idx' =>
      have hsum0 := hrest_zero (Nat.succ_pos _)
      have hk_zero : k ⟨J.sz - 1 - (idx' + 1), by omega⟩ = 0 := by
        have hne_idx : (⟨J.sz - 1 - (idx' + 1), by omega⟩ : Fin J.sz) ≠ ⟨J.sz - 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hmem : (⟨J.sz - 1 - (idx' + 1), by omega⟩ : Fin J.sz) ∈
            Finset.univ.erase ⟨J.sz - 1, by omega⟩ :=
          Finset.mem_erase.mpr ⟨hne_idx, Finset.mem_univ _⟩
        have hle0 : k ⟨J.sz - 1 - (idx' + 1), by omega⟩ ≤
            ∑ i ∈ Finset.univ.erase ⟨J.sz - 1, by omega⟩, k i :=
          Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) hmem
        have hsum_k0 : (∑ i ∈ Finset.univ.erase ⟨J.sz - 1, by omega⟩, k i) = 0 :=
          Nat.eq_zero_of_le_zero (by rw [← hsum0]; exact Nat.le_add_right _ _)
        rw [hsum_k0] at hle0; exact Nat.eq_zero_of_le_zero hle0
      have hsuf : ∀ t < idx' + 1, (u ⟨J.sz - 1 - t, by omega⟩ : ℕ) =
          (J.u ⟨J.sz - 1 - t, by omega⟩ : ℕ) := fun t ht ↦ by
        have hteq := hpref t ht
        rw [ArcElemSeq.word_get_left E' (by change t < J.sz; omega),
          ArcElemSeq.word_get_left (maxElemOfMinor J) (by change t < J.sz; omega)] at hteq
        exact congr_arg Prod.snd (congr_arg ofLex hteq)
      have hu_le := embedding_val_le_of_suffix_eq hu_sort hleft hsuf
      change E'.word[idx' + 1]'hidx₁ < (maxElemOfMinor J).word[idx' + 1]'hidx₂
      change E'.word[idx' + 1]'hidx₁ ≠ (maxElemOfMinor J).word[idx' + 1]'hidx₂ at hdiff
      have hne : J.sz - 1 - (idx' + 1) ≠ J.sz - 1 := by omega
      rw [ArcElemSeq.word_get_left E' hleft,
        ArcElemSeq.word_get_left (maxElemOfMinor J) hleft] at hdiff ⊢
      simp only [E', maxElemOfMinor, hk_zero, hne, ↓reduceIte] at hdiff ⊢
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, lt_of_le_of_ne hu_le
        fun hval ↦ hdiff (congr_arg toLex (Prod.ext rfl hval))⟩)
  · have hidx_ge : J.sz ≤ idx := not_lt.mp hleft
    have hsum0 := hrest_zero (lt_of_lt_of_le hpos hidx_ge)
    let r : ℕ := idx - J.sz; have hr_lt : r < J.sz := by omega
    have hl_zero : l ⟨J.sz - 1 - r, by omega⟩ = 0 := by
      have hle0 : l ⟨J.sz - 1 - r, by omega⟩ ≤ ∑ i : Fin J.sz, l i :=
        Finset.single_le_sum (f := l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      have hsum_l0 : ∑ i : Fin J.sz, l i = 0 :=
        Nat.eq_zero_of_le_zero (by rw [← hsum0]; exact Nat.le_add_left _ _)
      rw [hsum_l0] at hle0; exact Nat.eq_zero_of_le_zero hle0
    have hsuf : ∀ t < r, (v ⟨J.sz - 1 - t, by omega⟩ : ℕ) =
        (J.v ⟨J.sz - 1 - t, by omega⟩ : ℕ) := fun t ht ↦ by
      have hteq := hpref (J.sz + t) (by omega)
      have hm_eq : (maxElemOfMinor J).word[J.sz + t]'(by simp [maxElemOfMinor]; omega) =
        (maxElemOfMinor J).word[(maxElemOfMinor J).sz + t]'(by simp [maxElemOfMinor]; omega) := rfl
      rw [ArcElemSeq.word_get_right E' (by change t < J.sz; omega), hm_eq,
        ArcElemSeq.word_get_right (maxElemOfMinor J) (by change t < J.sz; omega)] at hteq
      exact congr_arg Prod.snd (congr_arg ofLex hteq)
    have hv_le := embedding_val_le_of_suffix_eq hv_sort hr_lt hsuf
    have hidx_eq : J.sz + r = idx := by omega
    have h1_lt : E'.sz + r < E'.word.length := by simp [E']; omega
    have h2_lt : (maxElemOfMinor J).sz + r < (maxElemOfMinor J).word.length := by
      simp [maxElemOfMinor]; omega
    have hdiff' : E'.word[E'.sz + r]'h1_lt ≠
        (maxElemOfMinor J).word[(maxElemOfMinor J).sz + r]'h2_lt := by
      have heq1 : E'.sz + r = idx := hidx_eq; have heq2 : (maxElemOfMinor J).sz + r = idx := hidx_eq
      simp only [heq1, heq2]; exact hdiff
    have hgoal : E'.word[E'.sz + r]'h1_lt <
        (maxElemOfMinor J).word[(maxElemOfMinor J).sz + r]'h2_lt →
        E'.word[idx]'hidx₁ < (maxElemOfMinor J).word[idx]'hidx₂ := by
      intro hlt'; have heq1 : E'.sz + r = idx := hidx_eq
      have heq2 : (maxElemOfMinor J).sz + r = idx := hidx_eq
      simpa only [heq1, heq2] using hlt'
    refine hgoal ?_
    rw [ArcElemSeq.word_get_right E' hr_lt,
      ArcElemSeq.word_get_right (maxElemOfMinor J) hr_lt] at hdiff' ⊢
    simp only [E', maxElemOfMinor, hl_zero] at hdiff' ⊢
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, lt_of_le_of_ne hv_le
      fun hval ↦ hdiff' (congr_arg toLex (Prod.ext rfl hval))⟩)

/-- Every $E \in \mathcal{E}(J)$ satisfies $E \preceq \mathrm{maxElemOfMinor}(J)$ under the
linear order $\prec$. -/
theorem le_maxElemOfMinor {p q : ℕ} {J : ArcMinorSeq p q} {E : ArcElemSeq p q}
    (hE : E.norm = J) : E ≤ maxElemOfMinor J := by
  have hsz : E.sz = J.sz := by simpa using congr_arg ArcMinorSeq.sz hE
  have hwt : E.wt = J.wt := by simpa using congr_arg ArcMinorSeq.wt hE
  have hwt_max : (maxElemOfMinor J).wt = J.wt := congr_arg ArcMinorSeq.wt (maxElemOfMinor_norm J)
  rw [ArcElemSeq.le_iff]
  exact Or.inr (Or.inr ⟨hsz.symm, hwt.trans hwt_max.symm, le_maxElemOfMinor_word_aux hE⟩)

/-- Definition 2.11 (`def:standard`) for element-sequence words $\mathcal{SM}(\mathcal{E})$:
adjacent terms satisfy $E_a \le E_{a+1}$, $E_0$ is greatest in $\mathcal{E}(\|E_0\|)$, and
$E_{a+1}$ is greatest in $\{E \in \mathcal{E}(\|E_{a+1}\|) \mid E_a \le E\}$ under $\prec$. -/
def IsStandardElemWord {p q : ℕ} (es : List (ArcElemSeq p q)) : Prop :=
  (∀ (a : ℕ) (ha : a + 1 < es.length), (es[a]).DomLE (es[a + 1])) ∧
  (∀ (h0 : 0 < es.length), es[0] = maxElemOfMinor (es[0]).norm) ∧
  (∀ (a : ℕ) (ha : a + 1 < es.length),
    ∀ E' : ArcElemSeq p q, E'.norm = (es[a + 1]).norm → (es[a]).DomLE E' → E' ≤ es[a + 1])

@[simp] theorem isStandardElemWord_nil {p q : ℕ} :
    IsStandardElemWord ([] : List (ArcElemSeq p q)) :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (lt_irrefl 0),
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- Definition 2.11 (`def:standard`) for minor-sequence words $\mathcal{SM}(\mathcal{J})$. -/
def IsStandardMinorWord {p q : ℕ} (js : List (ArcMinorSeq p q)) : Prop :=
  ∃ es : List (ArcElemSeq p q), IsStandardElemWord es ∧ es.map ArcElemSeq.norm = js

/-- Uniqueness of the standard element-sequence lift: two standard words in
$\mathcal{SM}(\mathcal{E})$ with the same norm sequence are equal. -/
theorem IsStandardElemWord.eq_of_map_norm_eq {p q : ℕ} {es₁ es₂ : List (ArcElemSeq p q)}
    (hs₁ : IsStandardElemWord es₁) (hs₂ : IsStandardElemWord es₂)
    (hmap : es₁.map ArcElemSeq.norm = es₂.map ArcElemSeq.norm) : es₁ = es₂ := by
  have hlen : es₁.length = es₂.length := by have h := congr_arg List.length hmap; simpa using h
  refine List.ext_getElem hlen fun i h1 h2 ↦ ?_
  induction i with
  | zero =>
    have hnorm : (es₁[0]'h1).norm = (es₂[0]'h2).norm := by
      have h0 := congr_arg (fun l : List (ArcMinorSeq p q) ↦ l[0]?) hmap; simpa [h1, h2] using h0
    rw [hs₁.2.1 h1, hs₂.2.1 h2, hnorm]
  | succ i ih =>
    have hprev := ih (Nat.lt_of_succ_lt h1) (Nat.lt_of_succ_lt h2)
    have hnorm : (es₁[i + 1]'h1).norm = (es₂[i + 1]'h2).norm := by
      have hi := congr_arg (fun l : List (ArcMinorSeq p q) ↦ l[i + 1]?) hmap
      simpa [h1, h2] using hi
    have hle₁ := hs₁.2.2 i h1 (es₂[i + 1]'h2) hnorm.symm (hprev ▸ hs₂.1 i h2)
    have hle₂ := hs₂.2.2 i h2 (es₁[i + 1]'h1) hnorm (hprev.symm ▸ hs₁.1 i h1)
    exact le_antisymm hle₂ hle₁

/-- Bijection $\pi_h \colon \mathcal{SM}(\mathcal{E}_h) \xrightarrow{\sim}
\mathcal{SM}(\mathcal{J}_h)$ sending $E_0 \cdots E_{m-1}$ to $\|E_0\| \cdots \|E_{m-1}\|$. -/
noncomputable def standardMonomialEquiv (p q h : ℕ) :
    {es : List (ArcElemSeq p q) // IsStandardElemWord es ∧ ∀ E ∈ es, E.sz ≤ h} ≃
      {js : List (ArcMinorSeq p q) // IsStandardMinorWord js ∧ ∀ J ∈ js, J.sz ≤ h} :=
  Equiv.ofBijective
    (fun ⟨es, hes, hsz⟩ ↦
      ⟨es.map ArcElemSeq.norm, ⟨es, hes, rfl⟩, fun J hJ ↦ by
        rcases List.mem_map.mp hJ with ⟨E, hE, rfl⟩; exact hsz E hE⟩)
    ⟨by
      rintro ⟨es₁, hs₁, _⟩ ⟨es₂, hs₂, _⟩ heq
      have hmap : es₁.map ArcElemSeq.norm = es₂.map ArcElemSeq.norm := congr_arg Subtype.val heq
      exact Subtype.ext (hs₁.eq_of_map_norm_eq hs₂ hmap),
    by
      rintro ⟨js, ⟨es, hes, hmap⟩, hsz⟩
      exact ⟨⟨es, hes, fun E hE ↦ by
        have hJ := hsz E.norm (hmap ▸ List.mem_map_of_mem hE); simpa using hJ⟩, Subtype.ext hmap⟩⟩

end StandardMonomials

end Papers.arxiv_2108_06864
