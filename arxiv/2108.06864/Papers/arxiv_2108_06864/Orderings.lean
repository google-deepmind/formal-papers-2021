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

public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2108_06864.Basic

/-!
# Linear and Dominance Orderings on Minor and Element Sequences

Partial and linear orderings on $\mathcal{J}$ and $\mathcal{E}$ for standard monomial theory on arc
spaces of determinantal varieties:

1. **Reverse-word linear orders $\prec$**:
   `ArcMinorSeq.instLinearOrder` and `ArcElemSeq.instLinearOrder`, ordering larger size before
   smaller size, breaking ties by smaller weight, and then lexicographically on reverse index/pair
   words.
2. **Dominance partial ordering and norm monotonicity**:
   `pairLE`, `ArcElemSeq.DomLE`, compatibility with prefix truncation `ArcElemSeq.trunc`, and
   Lemma 2.6 (`ArcElemSeq.norm_le_of_domLE`, `ArcElemSeq.norm_lt_of_domLT`).

## Main declarations

- `Papers.«arxiv-2108.06864».ArcMinorSeq.instLinearOrder`,
  `Papers.«arxiv-2108.06864».ArcElemSeq.instLinearOrder`
- `Papers.«arxiv-2108.06864».pairLE`, `Papers.«arxiv-2108.06864».ArcElemSeq.DomLE`
- `Papers.«arxiv-2108.06864».ArcElemSeq.norm_le_of_domLE`,
  `Papers.«arxiv-2108.06864».ArcElemSeq.norm_lt_of_domLT`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`):
  - Subsection 2.5 (`lemma:compare2`): `ArcMinorSeq.instLinearOrder`, `pairLE`,
    `ArcElemSeq.DomLE`, `ArcElemSeq.instLinearOrder`, `ArcElemSeq.norm_le_of_domLE`,
    `ArcElemSeq.norm_lt_of_domLT`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

section Orderings

private lemma orderKey_lt_iff {α : Type*} [LinearOrder α] {p q sz₁ sz₂ wt₁ wt₂ : ℕ}
    {w₁ w₂ : List α} (h₁ : sz₁ ≤ p + q) (h₂ : sz₂ ≤ p + q) :
    toLex (p + q - sz₁, toLex (wt₁, w₁)) < toLex (p + q - sz₂, toLex (wt₂, w₂)) ↔
      sz₂ < sz₁ ∨ (sz₂ = sz₁ ∧ wt₁ < wt₂) ∨ (sz₂ = sz₁ ∧ wt₁ = wt₂ ∧ w₁ < w₂) := by
  simp only [Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2 | ⟨h2, h3⟩⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2, h3⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inl h2⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨h2, h3⟩⟩

private lemma orderKey_le_iff {α β : Type*} [LinearOrder β] (key : α → ℕ ×ₗ ℕ ×ₗ List β)
    (hinj : Function.Injective key) (sz wt : α → ℕ) (word : α → List β)
    {p q : ℕ} (hsz : ∀ x, sz x ≤ p + q)
    (hkey' : ∀ x, key x = toLex (p + q - sz x, toLex (wt x, word x))) (a b : α) :
    let _ := LinearOrder.lift' key hinj
    a ≤ b ↔ sz b < sz a ∨ (sz b = sz a ∧ wt a < wt b) ∨
      (sz b = sz a ∧ wt a = wt b ∧ word a ≤ word b) := by
  let inst : LinearOrder α := LinearOrder.lift' key hinj
  change a ≤ b ↔ _
  have hlt : a < b ↔ sz b < sz a ∨ (sz b = sz a ∧ wt a < wt b) ∨
      (sz b = sz a ∧ wt a = wt b ∧ word a < word b) := by
    change key a < key b ↔ _; rw [hkey' a, hkey' b]; exact orderKey_lt_iff (hsz a) (hsz b)
  rw [le_iff_lt_or_eq, hlt]; refine ⟨?_, ?_⟩
  · rintro (h | rfl)
    · exact h.imp id (Or.imp id fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.le⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · rcases eq_or_lt_of_le h3 with heq | hlt'
      · refine Or.inr (hinj ?_); rw [hkey' a, hkey' b, h1, h2, heq]
      · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, hlt'⟩))

/-- Reverse-index word $u_h \cdots u_1 v_h \cdots v_1$ associated to $J \in \mathcal{J}$. -/
def ArcMinorSeq.word {p q : ℕ} (J : ArcMinorSeq p q) : List ℕ :=
  (List.ofFn fun i : Fin J.sz ↦ (J.u i : ℕ)).reverse ++
    (List.ofFn fun i : Fin J.sz ↦ (J.v i : ℕ)).reverse

/-- Definitional unfolding of `ArcMinorSeq.word`. -/
theorem ArcMinorSeq.word_def {p q : ℕ} (J : ArcMinorSeq p q) :
    J.word = (List.ofFn fun i : Fin J.sz ↦ (J.u i : ℕ)).reverse ++
      (List.ofFn fun i : Fin J.sz ↦ (J.v i : ℕ)).reverse := rfl

@[simp, grind =]
theorem ArcMinorSeq.word_length {p q : ℕ} (J : ArcMinorSeq p q) :
    J.word.length = J.sz + J.sz := by
  simp [ArcMinorSeq.word]

private lemma ArcMinorSeq.word_injective {p q : ℕ} {J₁ J₂ : ArcMinorSeq p q}
    (hsz : J₁.sz = J₂.sz) (hwt : J₁.wt = J₂.wt) (hw : J₁.word = J₂.word) : J₁ = J₂ := by
  rcases J₁ with ⟨sz₁, _, _, u₁, v₁⟩; rcases J₂ with ⟨sz₂, _, _, u₂, v₂⟩
  dsimp only at hsz hwt; subst hsz; subst hwt
  have hsplit := List.append_inj hw (by simp)
  have hu : u₁ = u₂ := DFunLike.coe_injective <| funext fun i ↦ Fin.ext <| by
    have h := congr_arg (fun l : List ℕ ↦ l[i.1]?) (List.reverse_injective hsplit.1); simpa using h
  have hv : v₁ = v₂ := DFunLike.coe_injective <| funext fun i ↦ Fin.ext <| by
    have h := congr_arg (fun l : List ℕ ↦ l[i.1]?) (List.reverse_injective hsplit.2); simpa using h
  subst hu; subst hv; rfl

/-- Order key encoding the linear order $\prec$ on $\mathcal{J}$ into `ℕ ×ₗ ℕ ×ₗ List ℕ`. -/
def ArcMinorSeq.orderKey {p q : ℕ} (J : ArcMinorSeq p q) : ℕ ×ₗ ℕ ×ₗ List ℕ :=
  toLex (p + q - J.sz, toLex (J.wt, J.word))

theorem ArcMinorSeq.orderKey_injective {p q : ℕ} :
    Function.Injective (ArcMinorSeq.orderKey (p := p) (q := q)) := by
  intro J₁ J₂ h
  have h' : (p + q - J₁.sz, J₁.wt, J₁.word) = (p + q - J₂.sz, J₂.wt, J₂.word) := by
    simpa [ArcMinorSeq.orderKey] using h
  have h1 : p + q - J₁.sz = p + q - J₂.sz := congr_arg Prod.fst h'
  have h23 : (J₁.wt, J₁.word) = (J₂.wt, J₂.word) := congr_arg Prod.snd h'
  have hle₁ : J₁.sz ≤ p + q := Nat.le_add_right_of_le J₁.sz_le_left
  have hle₂ : J₂.sz ≤ p + q := Nat.le_add_right_of_le J₂.sz_le_left
  exact ArcMinorSeq.word_injective (by omega) (congr_arg Prod.fst h23) (congr_arg Prod.snd h23)

/-- Total linear order $\prec$ on $\mathcal{J}$: larger size precedes smaller size, ties break by
smaller weight, then lexicographically on the reverse index word $u_h \cdots u_1 v_h \cdots v_1$. -/
noncomputable instance ArcMinorSeq.instLinearOrder {p q : ℕ} : LinearOrder (ArcMinorSeq p q) :=
  LinearOrder.lift' ArcMinorSeq.orderKey ArcMinorSeq.orderKey_injective

theorem ArcMinorSeq.lt_iff {p q : ℕ} (J₁ J₂ : ArcMinorSeq p q) :
    J₁ < J₂ ↔ J₂.sz < J₁.sz ∨ (J₂.sz = J₁.sz ∧ J₁.wt < J₂.wt) ∨
      (J₂.sz = J₁.sz ∧ J₁.wt = J₂.wt ∧ J₁.word < J₂.word) :=
  orderKey_lt_iff (Nat.le_add_right_of_le J₁.sz_le_left) (Nat.le_add_right_of_le J₂.sz_le_left)

theorem ArcMinorSeq.le_iff {p q : ℕ} (J₁ J₂ : ArcMinorSeq p q) :
    J₁ ≤ J₂ ↔ J₂.sz < J₁.sz ∨ (J₂.sz = J₁.sz ∧ J₁.wt < J₂.wt) ∨
      (J₂.sz = J₁.sz ∧ J₁.wt = J₂.wt ∧ J₁.word ≤ J₂.word) :=
  orderKey_le_iff ArcMinorSeq.orderKey ArcMinorSeq.orderKey_injective ArcMinorSeq.sz ArcMinorSeq.wt
    ArcMinorSeq.word (fun x ↦ Nat.le_add_right_of_le x.sz_le_left) (fun _ ↦ rfl) J₁ J₂

/-- Pair ordering $(u, k) \le (u', k')$: $k < k'$ or ($k = k'$ and $u \le u'$). -/
def pairLE {n : ℕ} (a b : Fin n × ℕ) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

@[simp, grind =] theorem pairLE_iff {n : ℕ} (a b : Fin n × ℕ) :
    pairLE a b ↔ a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1) := Iff.rfl

instance instDecidableRelPairLE {n : ℕ} : DecidableRel (pairLE (n := n)) :=
  fun a b ↦ inferInstanceAs (Decidable (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))

theorem pairLE_refl {n : ℕ} (a : Fin n × ℕ) : pairLE a a := Or.inr ⟨rfl, le_rfl⟩

theorem pairLE_trans {n : ℕ} {a b c : Fin n × ℕ} (hab : pairLE a b) (hbc : pairLE b c) :
    pairLE a c := by
  rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hbc1 ▸ hab)
  · exact Or.inl (hab1.symm ▸ hbc)
  · exact Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2⟩

theorem pairLE_antisymm {n : ℕ} {a b : Fin n × ℕ} (hab : pairLE a b) (hba : pairLE b a) :
    a = b := by
  rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hba with hba | ⟨hba1, hba2⟩
  · exact absurd (hab.trans hba) (lt_irrefl _)
  · exact absurd hab (by omega)
  · exact absurd hba (by omega)
  · exact Prod.ext (le_antisymm hab2 hba2) hab1

/-- Dominance partial ordering $E \le E'$ on $\mathcal{E}$: $\mathrm{sz}(E') \le \mathrm{sz}(E)$
and $(u_i, k_i) \le (u'_i, k'_i)$, $(v_i, l_i) \le (v'_i, l'_i)$ for all $i < \mathrm{sz}(E')$. -/
def ArcElemSeq.DomLE {p q : ℕ} (E E' : ArcElemSeq p q) : Prop :=
  ∃ hsz : E'.sz ≤ E.sz, ∀ i : Fin E'.sz,
    pairLE (E.u (Fin.castLE hsz i), E.k (Fin.castLE hsz i)) (E'.u i, E'.k i) ∧
    pairLE (E.v (Fin.castLE hsz i), E.l (Fin.castLE hsz i)) (E'.v i, E'.l i)

@[simp, grind =] theorem ArcElemSeq.domLE_iff {p q : ℕ} (E E' : ArcElemSeq p q) :
    E.DomLE E' ↔ ∃ hsz : E'.sz ≤ E.sz, ∀ i : Fin E'.sz,
      pairLE (E.u (Fin.castLE hsz i), E.k (Fin.castLE hsz i)) (E'.u i, E'.k i) ∧
      pairLE (E.v (Fin.castLE hsz i), E.l (Fin.castLE hsz i)) (E'.v i, E'.l i) :=
  Iff.rfl

instance ArcElemSeq.instDecidableRelDomLE {p q : ℕ} :
    DecidableRel (ArcElemSeq.DomLE (p := p) (q := q)) := fun E E' ↦
  if hsz : E'.sz ≤ E.sz then
    if hall : ∀ i : Fin E'.sz,
        pairLE (E.u (Fin.castLE hsz i), E.k (Fin.castLE hsz i)) (E'.u i, E'.k i) ∧
        pairLE (E.v (Fin.castLE hsz i), E.l (Fin.castLE hsz i)) (E'.v i, E'.l i) then
      isTrue ⟨hsz, hall⟩
    else isFalse fun ⟨_, h⟩ ↦ hall h
  else isFalse fun ⟨h, _⟩ ↦ hsz h

theorem ArcElemSeq.domLE_refl {p q : ℕ} (E : ArcElemSeq p q) : E.DomLE E :=
  ⟨le_rfl, fun _ ↦ ⟨pairLE_refl _, pairLE_refl _⟩⟩

theorem ArcElemSeq.domLE_trans {p q : ℕ} {E₁ E₂ E₃ : ArcElemSeq p q}
    (h₁₂ : E₁.DomLE E₂) (h₂₃ : E₂.DomLE E₃) : E₁.DomLE E₃ := by
  rcases h₁₂ with ⟨hsz₁₂, hall₁₂⟩; rcases h₂₃ with ⟨hsz₂₃, hall₂₃⟩
  exact ⟨hsz₂₃.trans hsz₁₂, fun i ↦ ⟨pairLE_trans (hall₁₂ (Fin.castLE hsz₂₃ i)).1 (hall₂₃ i).1,
    pairLE_trans (hall₁₂ (Fin.castLE hsz₂₃ i)).2 (hall₂₃ i).2⟩⟩

theorem ArcElemSeq.domLE_antisymm {p q : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (h₁₂ : E₁.DomLE E₂) (h₂₁ : E₂.DomLE E₁) : E₁ = E₂ := by
  rcases h₁₂ with ⟨hsz₁₂, hall₁₂⟩; rcases h₂₁ with ⟨hsz₂₁, hall₂₁⟩
  have hsz : E₁.sz = E₂.sz := le_antisymm hsz₂₁ hsz₁₂
  rcases E₁ with ⟨sz₁, _, u₁, k₁, v₁, l₁⟩; rcases E₂ with ⟨sz₂, _, u₂, k₂, v₂, l₂⟩
  dsimp only at hsz; subst hsz
  have hu : u₁ = u₂ := Function.Embedding.ext fun i ↦
    congr_arg Prod.fst (pairLE_antisymm (hall₁₂ i).1 (hall₂₁ i).1)
  have hk : k₁ = k₂ := funext fun i ↦
    congr_arg Prod.snd (pairLE_antisymm (hall₁₂ i).1 (hall₂₁ i).1)
  have hv : v₁ = v₂ := Function.Embedding.ext fun i ↦
    congr_arg Prod.fst (pairLE_antisymm (hall₁₂ i).2 (hall₂₁ i).2)
  have hl : l₁ = l₂ := funext fun i ↦
    congr_arg Prod.snd (pairLE_antisymm (hall₁₂ i).2 (hall₂₁ i).2)
  subst hu; subst hk; subst hv; subst hl; rfl

theorem ArcElemSeq.domLE_trunc {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s ≤ E.sz) : E.DomLE (E.trunc s hs1 hs) :=
  ⟨hs, fun _ ↦ ⟨pairLE_refl _, pairLE_refl _⟩⟩

theorem ArcElemSeq.domLE_trunc_iff {p q : ℕ} {E E' : ArcElemSeq p q} (hsz : E'.sz ≤ E.sz) :
    E.DomLE E' ↔ (E.trunc E'.sz E'.sz_pos hsz).DomLE E' :=
  ⟨fun ⟨_, hall⟩ ↦ ⟨le_rfl, fun i ↦ hall i⟩, fun ⟨_, hall⟩ ↦ ⟨hsz, fun i ↦ hall i⟩⟩

/-- Reverse-index pair word $(k_h, u_h)\cdots(k_1, u_1)(l_h, v_h)\cdots(l_1, v_1)$ of $E \in
\mathcal{E}$. -/
def ArcElemSeq.word {p q : ℕ} (E : ArcElemSeq p q) : List (ℕ ×ₗ ℕ) :=
  (List.ofFn fun i : Fin E.sz ↦ toLex (E.k i, (E.u i : ℕ))).reverse ++
    (List.ofFn fun i : Fin E.sz ↦ toLex (E.l i, (E.v i : ℕ))).reverse

/-- Definitional unfolding of `ArcElemSeq.word`. -/
theorem ArcElemSeq.word_def {p q : ℕ} (E : ArcElemSeq p q) :
    E.word = (List.ofFn fun i : Fin E.sz ↦ toLex (E.k i, (E.u i : ℕ))).reverse ++
      (List.ofFn fun i : Fin E.sz ↦ toLex (E.l i, (E.v i : ℕ))).reverse := rfl

@[simp, grind =]
theorem ArcElemSeq.word_length {p q : ℕ} (E : ArcElemSeq p q) :
    E.word.length = E.sz + E.sz := by
  simp [ArcElemSeq.word]

/-- Left-half entry of `ArcElemSeq.word` at position `t < E.sz`. -/
theorem ArcElemSeq.word_get_left {p q : ℕ} (E : ArcElemSeq p q) {t : ℕ} (ht : t < E.sz) :
    E.word[t]'(by simp; omega) =
      toLex (E.k ⟨E.sz - 1 - t, by omega⟩, (E.u ⟨E.sz - 1 - t, by omega⟩ : ℕ)) := by
  simp only [ArcElemSeq.word]
  rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]; simp

/-- Right-half entry of `ArcElemSeq.word` at position `E.sz + t` (`t < E.sz`). -/
theorem ArcElemSeq.word_get_right {p q : ℕ} (E : ArcElemSeq p q) {t : ℕ} (ht : t < E.sz) :
    E.word[E.sz + t]'(by simp; omega) =
      toLex (E.l ⟨E.sz - 1 - t, by omega⟩, (E.v ⟨E.sz - 1 - t, by omega⟩ : ℕ)) := by
  simp only [ArcElemSeq.word]
  rw [List.getElem_append_right (by simp), List.getElem_reverse]; simp

private lemma ArcElemSeq.word_injective {p q : ℕ} {E₁ E₂ : ArcElemSeq p q}
    (hsz : E₁.sz = E₂.sz) (hw : E₁.word = E₂.word) : E₁ = E₂ := by
  rcases E₁ with ⟨sz₁, _, u₁, k₁, v₁, l₁⟩; rcases E₂ with ⟨sz₂, _, u₂, k₂, v₂, l₂⟩
  dsimp only at hsz; subst hsz
  have hsplit := List.append_inj hw (by simp)
  have hku_i : ∀ i : Fin sz₁, (k₁ i, (u₁ i : ℕ)) = (k₂ i, (u₂ i : ℕ)) := fun i ↦ by
    have hi := congr_arg (fun l : List (ℕ ×ₗ ℕ) ↦ l[i.1]?) (List.reverse_injective hsplit.1)
    simpa [List.getElem?_ofFn] using hi
  have hlv_i : ∀ i : Fin sz₁, (l₁ i, (v₁ i : ℕ)) = (l₂ i, (v₂ i : ℕ)) := fun i ↦ by
    have hi := congr_arg (fun l : List (ℕ ×ₗ ℕ) ↦ l[i.1]?) (List.reverse_injective hsplit.2)
    simpa [List.getElem?_ofFn] using hi
  have hu : u₁ = u₂ := Function.Embedding.ext fun i ↦ Fin.ext (congr_arg Prod.snd (hku_i i))
  have hk : k₁ = k₂ := funext fun i ↦ congr_arg Prod.fst (hku_i i)
  have hv : v₁ = v₂ := Function.Embedding.ext fun i ↦ Fin.ext (congr_arg Prod.snd (hlv_i i))
  have hl : l₁ = l₂ := funext fun i ↦ congr_arg Prod.fst (hlv_i i)
  subst hu; subst hk; subst hv; subst hl; rfl

private lemma ArcElemSeq.sz_le_left {p q : ℕ} (E : ArcElemSeq p q) : E.sz ≤ p := by
  simpa using Fintype.card_le_of_injective E.u E.u.injective

/-- Order key encoding the linear order $\prec$ on $\mathcal{E}$. -/
def ArcElemSeq.orderKey {p q : ℕ} (E : ArcElemSeq p q) : ℕ ×ₗ ℕ ×ₗ List (ℕ ×ₗ ℕ) :=
  toLex (p + q - E.sz, toLex (E.wt, E.word))

theorem ArcElemSeq.orderKey_injective {p q : ℕ} :
    Function.Injective (ArcElemSeq.orderKey (p := p) (q := q)) := by
  intro E₁ E₂ h
  have h' : (p + q - E₁.sz, E₁.wt, E₁.word) = (p + q - E₂.sz, E₂.wt, E₂.word) := by
    simpa [ArcElemSeq.orderKey] using h
  have h1 : p + q - E₁.sz = p + q - E₂.sz := congr_arg Prod.fst h'
  have h23 : (E₁.wt, E₁.word) = (E₂.wt, E₂.word) := congr_arg Prod.snd h'
  have hle₁ : E₁.sz ≤ p + q := Nat.le_add_right_of_le E₁.sz_le_left
  have hle₂ : E₂.sz ≤ p + q := Nat.le_add_right_of_le E₂.sz_le_left
  exact ArcElemSeq.word_injective (by omega) (congr_arg Prod.snd h23)

/-- Total linear order $\prec$ on $\mathcal{E}$: larger size precedes smaller size, ties break by
smaller weight, then lexicographically on the reverse pair word. -/
noncomputable instance ArcElemSeq.instLinearOrder {p q : ℕ} : LinearOrder (ArcElemSeq p q) :=
  LinearOrder.lift' ArcElemSeq.orderKey ArcElemSeq.orderKey_injective

theorem ArcElemSeq.lt_iff {p q : ℕ} (E₁ E₂ : ArcElemSeq p q) :
    E₁ < E₂ ↔ E₂.sz < E₁.sz ∨ (E₂.sz = E₁.sz ∧ E₁.wt < E₂.wt) ∨
      (E₂.sz = E₁.sz ∧ E₁.wt = E₂.wt ∧ E₁.word < E₂.word) :=
  orderKey_lt_iff (Nat.le_add_right_of_le E₁.sz_le_left) (Nat.le_add_right_of_le E₂.sz_le_left)

theorem ArcElemSeq.le_iff {p q : ℕ} (E₁ E₂ : ArcElemSeq p q) :
    E₁ ≤ E₂ ↔ E₂.sz < E₁.sz ∨ (E₂.sz = E₁.sz ∧ E₁.wt < E₂.wt) ∨
      (E₂.sz = E₁.sz ∧ E₁.wt = E₂.wt ∧ E₁.word ≤ E₂.word) :=
  orderKey_le_iff ArcElemSeq.orderKey ArcElemSeq.orderKey_injective ArcElemSeq.sz ArcElemSeq.wt
    ArcElemSeq.word (fun x ↦ Nat.le_add_right_of_le x.sz_le_left) (fun _ ↦ rfl) E₁ E₂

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

private lemma list_lex_le_of_pointwise {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (hle : ∀ (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), l₁[i]'hi₁ ≤ l₂[i]'hi₂) :
    l₁ ≤ l₂ := by
  rcases eq_or_ne l₁ l₂ with rfl | hne
  · exact le_rfl
  · rcases list_first_diff hlen hne with ⟨i, hi₁, hi₂, hpref, hdiff⟩
    exact le_of_lt (list_lex_lt_of_diff i hi₁ hi₂ hpref (lt_of_le_of_ne (hle i hi₁ hi₂) hdiff))

private lemma list_append_lex_lt_aux {α : Type*} [LinearOrder α] (b d : List α) :
    ∀ {x y : List α}, List.Lex (· < ·) x y → x.length = y.length →
      List.Lex (· < ·) (x ++ b) (y ++ d)
  | [], _, .nil, h => by simp at h
  | _ :: _, _ :: _, .rel hxy, _ => List.Lex.rel hxy
  | _ :: _, _ :: _, .cons hxs, hlen =>
    List.Lex.cons (list_append_lex_lt_aux b d hxs (by simpa using hlen))

private lemma list_append_lex_le {α : Type*} [LinearOrder α]
    {a b c d : List α} (hac : a ≤ c) (hbd : b ≤ d) (hlen : a.length = c.length) :
    a ++ b ≤ c ++ d := by
  rcases eq_or_lt_of_le hac with rfl | hlt
  · rcases eq_or_lt_of_le hbd with rfl | hltb
    · exact le_rfl
    · exact le_of_lt (List.Lex.append_left _ hltb a)
  · exact le_of_lt (list_append_lex_lt_aux b d hlt hlen)

private lemma sortFinEmbedding_prefix_card {h n : ℕ} (f : Fin h ↪ Fin n) (k : ℕ) (hk : k < h) :
    (Finset.univ.filter fun j : Fin h ↦ f j < sortFinEmbedding f ⟨k, hk⟩).card = k ∧
    (Finset.univ.filter fun j : Fin h ↦ f j ≤ sortFinEmbedding f ⟨k, hk⟩).card = k + 1 := by
  have card_fn : ∀ {m : ℕ} (_ : m ≤ h) (S : Finset (Fin h)),
      S.image f = Finset.univ.image (fun j : Fin m ↦ sortFinEmbedding f ⟨j.1, by omega⟩) →
      S.card = m := fun {m} _ S himg ↦ by
    have hc := congr_arg Finset.card himg
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_image_of_injective _
      fun a b hab ↦ Fin.ext (Fin.mk.inj ((sortFinEmbedding f).injective hab))] at hc
    simpa using hc
  refine ⟨card_fn (le_of_lt hk) _ ?_, card_fn hk _ ?_⟩ <;> ext x <;>
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] <;> constructor
  · rintro ⟨j, hj, rfl⟩
    have hx : f j ∈ Finset.univ.image (sortFinEmbedding f) := by
      rw [image_univ_sortFinEmbedding]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rcases Finset.mem_image.mp hx with ⟨m, _, hm⟩
    exact ⟨⟨m.1, (sortFinEmbedding f).lt_iff_lt.mp (hm ▸ hj)⟩, hm⟩
  · rintro ⟨m, rfl⟩
    rcases exists_preimage_sortFinEmbedding f ⟨m.1, by omega⟩ with ⟨j, hj⟩
    exact ⟨j, hj ▸ (sortFinEmbedding f).strictMono m.2, hj⟩
  · rintro ⟨j, hj, rfl⟩
    have hx : f j ∈ Finset.univ.image (sortFinEmbedding f) := by
      rw [image_univ_sortFinEmbedding]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rcases Finset.mem_image.mp hx with ⟨m, _, hm⟩
    exact ⟨⟨m.1, Nat.lt_succ_of_le ((sortFinEmbedding f).le_iff_le.mp (hm ▸ hj))⟩, hm⟩
  · rintro ⟨m, rfl⟩
    rcases exists_preimage_sortFinEmbedding f ⟨m.1, by omega⟩ with ⟨j, hj⟩
    exact ⟨j, hj ▸ (sortFinEmbedding f).monotone (Fin.mk_le_mk.mpr (by omega)), hj⟩

private lemma sortFinEmbedding_le_of_pointwise {h n : ℕ} {f₁ f₂ : Fin h ↪ Fin n}
    (hle : ∀ i : Fin h, f₁ i ≤ f₂ i) (i : Fin h) :
    sortFinEmbedding f₁ i ≤ sortFinEmbedding f₂ i := by
  by_contra hlt; have hgt : sortFinEmbedding f₂ i < sortFinEmbedding f₁ i := Nat.lt_of_not_ge hlt
  have hs₂ := (sortFinEmbedding_prefix_card f₂ i.1 i.2).2
  have hs₁ := (sortFinEmbedding_prefix_card f₁ i.1 i.2).1
  have hle_card := Finset.card_le_card
    (s := Finset.univ.filter fun j ↦ f₂ j ≤ sortFinEmbedding f₂ i)
    (t := Finset.univ.filter fun j ↦ f₁ j < sortFinEmbedding f₁ i) fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt ((hle j).trans hj.2) hgt⟩
  have heq₂ : (Finset.univ.filter fun j ↦ f₂ j ≤ sortFinEmbedding f₂ ⟨i.1, i.2⟩) =
      Finset.univ.filter fun j ↦ f₂ j ≤ sortFinEmbedding f₂ i := rfl
  have heq₁ : (Finset.univ.filter fun j ↦ f₁ j < sortFinEmbedding f₁ ⟨i.1, i.2⟩) =
      Finset.univ.filter fun j ↦ f₁ j < sortFinEmbedding f₁ i := rfl
  rw [heq₂] at hs₂; rw [heq₁] at hs₁; omega

private lemma list_ofFn_reverse_lex_le {n : ℕ} {f g : Fin n → ℕ} (hle : ∀ i, f i ≤ g i) :
    (List.ofFn f).reverse ≤ (List.ofFn g).reverse := by
  refine list_lex_le_of_pointwise (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_reverse, List.length_ofFn] at hi₁ hi₂
  rw [List.getElem_reverse, List.getElem_reverse]
  simpa [List.length_ofFn, List.getElem_ofFn] using hle _

/-- Lemma 2.6 (`lemma:compare2`): if $E \le E'$ in the dominance partial order on $\mathcal{E}$,
then $\|E\| \preceq \|E'\|$ in $\mathcal{J}$. -/
theorem ArcElemSeq.norm_le_of_domLE {p q : ℕ} {E E' : ArcElemSeq p q} (h : E.DomLE E') :
    E.norm ≤ E'.norm := by
  rcases h with ⟨hsz, hall⟩; rw [ArcMinorSeq.le_iff]
  rcases Nat.lt_or_eq_of_le hsz with hlt_sz | heq_sz
  · exact Or.inl hlt_sz
  · have hk_le : ∀ i : Fin E'.sz, E.k (Fin.castLE hsz i) ≤ E'.k i := fun i ↦ by
      rcases (hall i).1 with hk | ⟨hk, _⟩ <;> omega
    have hl_le : ∀ i : Fin E'.sz, E.l (Fin.castLE hsz i) ≤ E'.l i := fun i ↦ by
      rcases (hall i).2 with hl | ⟨hl, _⟩ <;> omega
    have hk_cast : ∑ i : Fin E.sz, E.k i = ∑ i : Fin E'.sz, E.k (Fin.castLE hsz i) :=
      Fintype.sum_equiv (Fin.castOrderIso heq_sz).symm _ _ fun _ ↦ rfl
    have hl_cast : ∑ i : Fin E.sz, E.l i = ∑ i : Fin E'.sz, E.l (Fin.castLE hsz i) :=
      Fintype.sum_equiv (Fin.castOrderIso heq_sz).symm _ _ fun _ ↦ rfl
    have hsum_k : ∑ i : Fin E.sz, E.k i ≤ ∑ i : Fin E'.sz, E'.k i := by
      rw [hk_cast]; exact Finset.sum_le_sum fun i _ ↦ hk_le i
    have hsum_l : ∑ i : Fin E.sz, E.l i ≤ ∑ i : Fin E'.sz, E'.l i := by
      rw [hl_cast]; exact Finset.sum_le_sum fun i _ ↦ hl_le i
    have hsum_le : E.wt ≤ E'.wt := add_le_add hsum_k hsum_l
    rcases Nat.lt_or_eq_of_le hsum_le with hlt_wt | heq_wt
    · exact Or.inr (Or.inl ⟨heq_sz, hlt_wt⟩)
    · right; right; refine ⟨heq_sz, heq_wt, ?_⟩
      have hwt' : E.wt = E'.wt := heq_wt; rw [ArcElemSeq.wt_def, ArcElemSeq.wt_def] at hwt'
      have hk_eq : ∀ i, E.k (Fin.castLE hsz i) = E'.k i := fun i ↦
        (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hk_le j)).mp
          (by rw [← hk_cast]; omega) i (Finset.mem_univ i)
      have hl_eq : ∀ i, E.l (Fin.castLE hsz i) = E'.l i := fun i ↦
        (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hl_le j)).mp
          (by rw [← hl_cast]; omega) i (Finset.mem_univ i)
      have hu_le : ∀ i : Fin E'.sz, E.u (Fin.castLE hsz i) ≤ E'.u i := fun i ↦ by
        rcases (hall i).1 with hk | ⟨_, hu⟩
        · exact absurd (hk_eq i) hk.ne
        · exact hu
      have hv_le : ∀ i : Fin E'.sz, E.v (Fin.castLE hsz i) ≤ E'.v i := fun i ↦ by
        rcases (hall i).2 with hl | ⟨_, hv⟩
        · exact absurd (hl_eq i) hl.ne
        · exact hv
      rcases E with ⟨sz, _, u, k, v, l⟩; rcases E' with ⟨sz', _, u', k', v', l'⟩
      dsimp only at heq_sz; subst heq_sz
      exact list_append_lex_le
        (list_ofFn_reverse_lex_le fun i ↦ sortFinEmbedding_le_of_pointwise hu_le i)
        (list_ofFn_reverse_lex_le fun i ↦ sortFinEmbedding_le_of_pointwise hv_le i) (by simp)

/-- Equal minor sequences have equal row and column value lists. -/
theorem ArcMinorSeq.eq_of_u_v_eq {p q : ℕ} {J₁ J₂ : ArcMinorSeq p q} (h : J₁ = J₂) :
    (List.ofFn fun i : Fin J₁.sz ↦ (J₁.u i : ℕ)) =
      (List.ofFn fun i : Fin J₂.sz ↦ (J₂.u i : ℕ)) ∧
    (List.ofFn fun i : Fin J₁.sz ↦ (J₁.v i : ℕ)) =
      (List.ofFn fun i : Fin J₂.sz ↦ (J₂.v i : ℕ)) := by
  subst h; exact ⟨rfl, rfl⟩

/-- Equality of sorted value lists determines `sortFinEmbedding`. -/
theorem sortFinEmbedding_eq_of_list_eq {h n : ℕ} {f : Fin h ↪ Fin n} {g : Fin h ↪o Fin n}
    (hl : (List.ofFn fun i : Fin h ↦ ((sortFinEmbedding f) i : ℕ)) =
      (List.ofFn fun i : Fin h ↦ (g i : ℕ))) : sortFinEmbedding f = g := by
  apply DFunLike.coe_injective; ext i
  have hget := congr_arg (fun l : List ℕ ↦ l[i.1]?) hl; simpa using hget

private lemma embedding_eq_of_le_and_sort_eq {sz n : ℕ} {f f' : Fin sz ↪ Fin n}
    (hle : ∀ i : Fin sz, f i ≤ f' i) (hsort : sortFinEmbedding f = sortFinEmbedding f') :
    f = f' := by
  have sum_eq : ∀ g : Fin sz ↪ Fin n,
      ∑ i : Fin sz, (g i : ℕ) = ∑ i : Fin sz, (sortFinEmbedding g i : ℕ) := fun g ↦
    Fintype.sum_equiv (sortPerm g).symm _ _ fun i ↦ by
      have h1 := apply_sortPerm g ((sortPerm g).symm i)
      rw [Equiv.apply_symm_apply] at h1; exact congr_arg Fin.val h1
  have hsum : ∑ i : Fin sz, (f i : ℕ) = ∑ i : Fin sz, (f' i : ℕ) := by
    rw [sum_eq f, sum_eq f', hsort]
  exact Function.Embedding.ext fun i ↦ Fin.ext <|
    (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) ↦
      Fin.val_le_of_le (hle j))).mp hsum i (Finset.mem_univ i)

/-- Strict variant of Lemma 2.6: if $E \le E'$ and $E \ne E'$, then $\|E\| \prec \|E'\|$. -/
theorem ArcElemSeq.norm_lt_of_domLT {p q : ℕ} {E E' : ArcElemSeq p q}
    (h : E.DomLE E') (hne : E ≠ E') : E.norm < E'.norm := by
  refine lt_of_le_of_ne (E.norm_le_of_domLE h) fun heq ↦ hne ?_
  have hsz_eq : E.sz = E'.sz := by simpa using congr_arg ArcMinorSeq.sz heq
  have hwt_eq : E.wt = E'.wt := by simpa using congr_arg ArcMinorSeq.wt heq
  have hlists := ArcMinorSeq.eq_of_u_v_eq heq; rcases h with ⟨hsz, hall⟩
  rcases E with ⟨sz, _, u, k, v, l⟩; rcases E' with ⟨sz', _, u', k', v', l'⟩
  dsimp only at hsz_eq hwt_eq; subst hsz_eq
  have hk_le : ∀ i : Fin sz, k i ≤ k' i := fun i ↦ by
    have hi := (hall i).1; simp only [pairLE_iff, Fin.castLE_refl] at hi
    rcases hi with hk | ⟨hk, _⟩ <;> omega
  have hl_le : ∀ i : Fin sz, l i ≤ l' i := fun i ↦ by
    have hi := (hall i).2; simp only [pairLE_iff, Fin.castLE_refl] at hi
    rcases hi with hl | ⟨hl, _⟩ <;> omega
  have hk_sum_le : ∑ i, k i ≤ ∑ i, k' i := Finset.sum_le_sum fun i _ ↦ hk_le i
  have hl_sum_le : ∑ i, l i ≤ ∑ i, l' i := Finset.sum_le_sum fun i _ ↦ hl_le i
  change (∑ i, k i) + ∑ i, l i = (∑ i, k' i) + ∑ i, l' i at hwt_eq
  have hk_eq : k = k' := funext fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hk_le j)).mp (by omega) i (Finset.mem_univ i)
  have hl_eq : l = l' := funext fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hl_le j)).mp (by omega) i (Finset.mem_univ i)
  subst hk_eq; subst hl_eq
  have hu_le : ∀ i : Fin sz, u i ≤ u' i := fun i ↦ by
    have hi := (hall i).1; simp only [pairLE_iff, Fin.castLE_refl] at hi
    rcases hi with hk | ⟨_, hu⟩
    · exact absurd hk (lt_irrefl _)
    · exact hu
  have hv_le : ∀ i : Fin sz, v i ≤ v' i := fun i ↦ by
    have hi := (hall i).2; simp only [pairLE_iff, Fin.castLE_refl] at hi
    rcases hi with hl | ⟨_, hv⟩
    · exact absurd hl (lt_irrefl _)
    · exact hv
  have hu_eq := embedding_eq_of_le_and_sort_eq hu_le (sortFinEmbedding_eq_of_list_eq hlists.1)
  have hv_eq := embedding_eq_of_le_and_sort_eq hv_le (sortFinEmbedding_eq_of_list_eq hlists.2)
  subst hu_eq; subst hv_eq; rfl


end Orderings

end Papers.arxiv_2108_06864
